module

public import PaperLib.Analysis.Matrix.SparsityNorm
public import PaperLib.LinearAlgebra.Matrix.FactorizationRank
public import Mathlib.Basic.NNReal.Basic

import Mathlib.Tactic.Positivity

/-!
# Nonnegative Rank, Nonnegative Integer Rank, and Low-Rank Equality

Theory of nonnegative real rank (`PaperLib.LinearAlgebra.Matrix.nonnegRank`, `\mathrm{rank}^+(A)`)
and nonnegative integer rank (`Matrix.nonnegIntRank`, `\mathrm{rank}_{\mathbb{Z}}^+(A)`), ambient
factorizations over `ℝ` and `ℤ` with entrywise-nonnegative factors, outer-product and block
identities for the matrix entry sum (`Matrix.entrySum`), the semiring rank hierarchy
`\mathrm{rank}_{\mathbb{R}}(A) ≤ \mathrm{rank}^+(A) ≤ \mathrm{rank}_{\mathbb{Z}}^+(A)`, identity
matrix evaluations, the Beasley–Laffey and Cohen–Rothblum low-rank equality
`\mathrm{rank}^+(A) = \mathrm{rank}_{\mathbb{R}}(A)` whenever `\mathrm{rank}_{\mathbb{R}}(A) ≤ 2`,
and the `4 × 4` unit-square slack matrix (`Matrix.squareSlackMatrix`) witnessing the strict gap
`3 < 4` between real rank and nonnegative rank.

## Main declarations

* `PaperLib.LinearAlgebra.Matrix.nonnegRank`, `Matrix.nonnegIntRank`: nonnegative rank over `ℝ≥0`
  and nonnegative integer rank over `ℕ`, with order, rank-one, multiplication, submatrix,
  reindexing, transpose, subadditivity, and `2 × 2` block APIs.
* `Matrix.nonnegRank_le_iff_exists_real_mul`, `Matrix.nonnegRank_le_iff_exists_real_factorization`,
  `Matrix.nonnegRank_map_toNNReal_le_iff_exists_real_factorization`,
  `Matrix.nonnegIntRank_le_iff_exists_int_mul`,
  `Matrix.nonnegIntRank_le_iff_exists_int_factorization`,
  `Matrix.nonnegIntRank_map_toNat_le_iff_exists_int_factorization`: characterizations via
  entrywise-nonnegative factors `B * C` and `Bᵀ * C` over `ℝ` and `ℤ`.
* `Matrix.entrySum_sum`, `Matrix.entrySum_vecMulVec`, `Matrix.entrySum_submatrix_equiv`,
  `Matrix.entrySum_reindex`, `Matrix.entrySum_fromBlocks`, `Matrix.entrySum_eq_zero_iff`,
  `Matrix.entrySum_pos_iff`: finite-sum, outer-product, reindexing, `2 × 2` block, and
  natural-number vanishing/positivity laws for `Matrix.entrySum`.
* `Matrix.rank_map_toReal_le_nonnegRank`, `Matrix.nonnegRank_map_natCast_le_nonnegIntRank`,
  `Matrix.rank_map_natCast_le_nonnegRank`, `Matrix.rank_map_natCast_le_nonnegIntRank`,
  `Matrix.nonnegRank_one`, `Matrix.nonnegRank_one_fin`, `Matrix.nonnegIntRank_one`,
  `Matrix.nonnegIntRank_one_fin`: comparison hierarchy among real rank, nonnegative rank, and
  nonnegative integer rank, together with identity-matrix evaluations.
* `Matrix.nonnegRank_eq_rank_of_rank_le_two`: Beasley–Laffey / Cohen–Rothblum theorem asserting
  `nonnegRank A = (A.map NNReal.toReal).rank` whenever `(A.map NNReal.toReal).rank ≤ 2`.
* `Matrix.squareSlackMatrix`, `Matrix.rank_map_toReal_squareSlackMatrix`,
  `Matrix.nonnegRank_squareSlackMatrix`: the `4 × 4` unit-square slack matrix satisfying
  `\mathrm{rank}_{\mathbb{R}} = 3 < 4 = \mathrm{rank}^+`.
-/

public section

open scoped NNReal

namespace PaperLib.LinearAlgebra.Matrix

open _root_.Matrix

/-! ### Nonnegative rank over `ℝ≥0` (scoped under `PaperLib.Matrix`) -/

section NonnegRankScoped

variable {m m' n n' : Type*} [Finite n]

/-- The nonnegative rank `\mathrm{rank}^+(A)` of a nonnegative real matrix `A : Matrix m n ℝ≥0`,
defined as its semiring factorization rank over `ℝ≥0`. -/
@[expose]
noncomputable def nonnegRank (A : Matrix m n ℝ≥0) : ℕ := A.factorizationRank

theorem nonnegRank_le_iff {A : Matrix m n ℝ≥0} {r : ℕ} :
    nonnegRank A ≤ r ↔ A.HasFactorizationOfSize r := factorizationRank_le_iff

theorem le_nonnegRank_iff {A : Matrix m n ℝ≥0} {r : ℕ} :
    r ≤ nonnegRank A ↔ ∀ s, A.HasFactorizationOfSize s → r ≤ s := le_factorizationRank_iff

@[simp, grind =]
theorem nonnegRank_zero : nonnegRank (0 : Matrix m n ℝ≥0) = 0 :=
  factorizationRank_zero

@[simp, grind =]
theorem nonnegRank_eq_zero_iff {A : Matrix m n ℝ≥0} :
    nonnegRank A = 0 ↔ A = 0 := factorizationRank_eq_zero_iff

/-- Monotonicity of nonnegative rank under arbitrary submatrix extraction. -/
theorem nonnegRank_submatrix_le [Finite n'] (A : Matrix m n ℝ≥0) (f : m' → m) (g : n' → n) :
    nonnegRank (A.submatrix f g) ≤ nonnegRank A := factorizationRank_submatrix_le A f g

@[simp, grind =]
theorem nonnegRank_transpose [Finite m] (A : Matrix m n ℝ≥0) :
    nonnegRank Aᵀ = nonnegRank A := factorizationRank_transpose A

end NonnegRankScoped

end PaperLib.LinearAlgebra.Matrix

namespace Matrix

open PaperLib.LinearAlgebra.Matrix

/-! ### Nonnegative rank over `ℝ≥0` -/

section NonnegRank

variable {m m' n n' l : Type*} [Finite n]

theorem nonnegRank_def (A : Matrix m n ℝ≥0) : nonnegRank A = A.factorizationRank := rfl

/-- Every nonnegative real matrix admits a factorization over `ℝ≥0` of size `nonnegRank A`. -/
theorem hasFactorizationOfSize_nonnegRank (A : Matrix m n ℝ≥0) :
    A.HasFactorizationOfSize (nonnegRank A) := hasFactorizationOfSize_factorizationRank A

theorem nonnegRank_pos_iff {A : Matrix m n ℝ≥0} : 0 < nonnegRank A ↔ A ≠ 0 :=
  factorizationRank_pos_iff

theorem nonnegRank_eq_one_iff {A : Matrix m n ℝ≥0} :
    nonnegRank A = 1 ↔ A ≠ 0 ∧ ∃ (u : m → ℝ≥0) (v : n → ℝ≥0), vecMulVec u v = A :=
  factorizationRank_eq_one_iff

/-- The nonnegative rank of `A : Matrix m n ℝ≥0` is at most the number of rows `Fintype.card m`. -/
theorem nonnegRank_le_card_left [Fintype m] (A : Matrix m n ℝ≥0) :
    nonnegRank A ≤ Fintype.card m := factorizationRank_le_card_left A

/-- Nonnegative rank is nonincreasing under right matrix multiplication. -/
theorem nonnegRank_mul_le_left [Fintype l] (A : Matrix m l ℝ≥0) (B : Matrix l n ℝ≥0) :
    nonnegRank (A * B) ≤ nonnegRank A := factorizationRank_mul_le_left A B

/-- Nonnegative rank is nonincreasing under left matrix multiplication. -/
theorem nonnegRank_mul_le_right [Fintype l] (A : Matrix m l ℝ≥0) (B : Matrix l n ℝ≥0) :
    nonnegRank (A * B) ≤ nonnegRank B := factorizationRank_mul_le_right A B

@[simp, grind =]
theorem nonnegRank_submatrix [Finite n'] (e₁ : m' ≃ m) (e₂ : n' ≃ n)
    (A : Matrix m n ℝ≥0) : nonnegRank (A.submatrix e₁ e₂) = nonnegRank A :=
  factorizationRank_submatrix e₁ e₂ A

/-- Invariance of nonnegative rank under `Matrix.reindex` along row and column equivalences. -/
theorem nonnegRank_reindex [Finite n'] (e₁ : m ≃ m') (e₂ : n ≃ n') (A : Matrix m n ℝ≥0) :
    nonnegRank (reindex e₁ e₂ A) = nonnegRank A := factorizationRank_reindex e₁ e₂ A

/-- Subadditivity of nonnegative rank under matrix addition. -/
theorem nonnegRank_add_le (A₁ A₂ : Matrix m n ℝ≥0) :
    nonnegRank (A₁ + A₂) ≤ nonnegRank A₁ + nonnegRank A₂ := factorizationRank_add_le A₁ A₂

end NonnegRank

section NonnegRankCardRight

variable {m n : Type*} [Fintype n]

/-- The nonnegative rank of `A : Matrix m n ℝ≥0` is at most the number of columns
`Fintype.card n`. -/
theorem nonnegRank_le_card_right (A : Matrix m n ℝ≥0) : nonnegRank A ≤ Fintype.card n :=
  factorizationRank_le_card_right A

/-- For finite row and column index types, `nonnegRank A ≤ min (card m) (card n)`. -/
theorem nonnegRank_le_min_card [Fintype m] (A : Matrix m n ℝ≥0) :
    nonnegRank A ≤ min (Fintype.card m) (Fintype.card n) := factorizationRank_le_min_card A

end NonnegRankCardRight

section NonnegRankBlocks

variable {m₁ m₂ n₁ n₂ : Type*} [Finite n₁] [Finite n₂]

/-- The upper-left block `A₁` of a `2 × 2` nonnegative real block matrix has nonnegative rank at
most that of the ambient block matrix. -/
theorem le_nonnegRank_fromBlocks₁₁
    (A₁ : Matrix m₁ n₁ ℝ≥0) (B₁ : Matrix m₁ n₂ ℝ≥0)
    (B₂ : Matrix m₂ n₁ ℝ≥0) (A₂ : Matrix m₂ n₂ ℝ≥0) :
    nonnegRank A₁ ≤ nonnegRank (fromBlocks A₁ B₁ B₂ A₂) :=
  le_factorizationRank_fromBlocks₁₁ A₁ B₁ B₂ A₂

/-- The lower-right block `A₂` of a `2 × 2` nonnegative real block matrix has nonnegative rank at
most that of the ambient block matrix. -/
theorem le_nonnegRank_fromBlocks₂₂
    (A₁ : Matrix m₁ n₁ ℝ≥0) (B₁ : Matrix m₁ n₂ ℝ≥0)
    (B₂ : Matrix m₂ n₁ ℝ≥0) (A₂ : Matrix m₂ n₂ ℝ≥0) :
    nonnegRank A₂ ≤ nonnegRank (fromBlocks A₁ B₁ B₂ A₂) :=
  le_factorizationRank_fromBlocks₂₂ A₁ B₁ B₂ A₂

/-- Block-diagonal `2 × 2` upper bound for nonnegative rank. -/
theorem nonnegRank_fromBlocks_zero_le
    (A₁ : Matrix m₁ n₁ ℝ≥0) (A₂ : Matrix m₂ n₂ ℝ≥0) :
    nonnegRank (fromBlocks A₁ (0 : Matrix m₁ n₂ ℝ≥0) (0 : Matrix m₂ n₁ ℝ≥0) A₂) ≤
      nonnegRank A₁ + nonnegRank A₂ :=
  factorizationRank_fromBlocks_zero_le A₁ A₂

end NonnegRankBlocks

/-! ### Nonnegative integer rank over `ℕ` -/

section NonnegIntRank

variable {m m' n n' l : Type*} [Finite n]

/-- The nonnegative integer rank `\mathrm{rank}_{\mathbb{Z}}^+(A)` of a nonnegative integer matrix
`A : Matrix m n ℕ`, defined as its semiring factorization rank over `ℕ`. -/
@[expose]
noncomputable def nonnegIntRank (A : Matrix m n ℕ) : ℕ := A.factorizationRank

theorem nonnegIntRank_def (A : Matrix m n ℕ) : A.nonnegIntRank = A.factorizationRank := rfl

/-- Every nonnegative integer matrix admits a factorization over `ℕ` of size `A.nonnegIntRank`. -/
theorem hasFactorizationOfSize_nonnegIntRank (A : Matrix m n ℕ) :
    A.HasFactorizationOfSize A.nonnegIntRank := hasFactorizationOfSize_factorizationRank A

theorem nonnegIntRank_le_iff {A : Matrix m n ℕ} {r : ℕ} :
    A.nonnegIntRank ≤ r ↔ A.HasFactorizationOfSize r := factorizationRank_le_iff

theorem le_nonnegIntRank_iff {A : Matrix m n ℕ} {r : ℕ} :
    r ≤ A.nonnegIntRank ↔ ∀ s, A.HasFactorizationOfSize s → r ≤ s := le_factorizationRank_iff

@[simp, grind =]
theorem nonnegIntRank_zero : (0 : Matrix m n ℕ).nonnegIntRank = 0 :=
  factorizationRank_zero

@[simp, grind =]
theorem nonnegIntRank_eq_zero_iff {A : Matrix m n ℕ} :
    A.nonnegIntRank = 0 ↔ A = 0 := factorizationRank_eq_zero_iff

theorem nonnegIntRank_pos_iff {A : Matrix m n ℕ} : 0 < A.nonnegIntRank ↔ A ≠ 0 :=
  factorizationRank_pos_iff

theorem nonnegIntRank_eq_one_iff {A : Matrix m n ℕ} :
    A.nonnegIntRank = 1 ↔ A ≠ 0 ∧ ∃ (u : m → ℕ) (v : n → ℕ), vecMulVec u v = A :=
  factorizationRank_eq_one_iff

/-- The nonnegative integer rank of `A : Matrix m n ℕ` is at most `Fintype.card m`. -/
theorem nonnegIntRank_le_card_left [Fintype m] (A : Matrix m n ℕ) :
    A.nonnegIntRank ≤ Fintype.card m := factorizationRank_le_card_left A

/-- Nonnegative integer rank is nonincreasing under right matrix multiplication. -/
theorem nonnegIntRank_mul_le_left [Fintype l] (A : Matrix m l ℕ) (B : Matrix l n ℕ) :
    (A * B).nonnegIntRank ≤ A.nonnegIntRank := factorizationRank_mul_le_left A B

/-- Nonnegative integer rank is nonincreasing under left matrix multiplication. -/
theorem nonnegIntRank_mul_le_right [Fintype l] (A : Matrix m l ℕ) (B : Matrix l n ℕ) :
    (A * B).nonnegIntRank ≤ B.nonnegIntRank := factorizationRank_mul_le_right A B

/-- Monotonicity of nonnegative integer rank under arbitrary submatrix extraction. -/
theorem nonnegIntRank_submatrix_le [Finite n'] (A : Matrix m n ℕ) (f : m' → m) (g : n' → n) :
    (A.submatrix f g).nonnegIntRank ≤ A.nonnegIntRank := factorizationRank_submatrix_le A f g

@[simp, grind =]
theorem nonnegIntRank_submatrix [Finite n'] (e₁ : m' ≃ m) (e₂ : n' ≃ n)
    (A : Matrix m n ℕ) : (A.submatrix e₁ e₂).nonnegIntRank = A.nonnegIntRank :=
  factorizationRank_submatrix e₁ e₂ A

/-- Invariance of nonnegative integer rank under `Matrix.reindex` along equivalences. -/
theorem nonnegIntRank_reindex [Finite n'] (e₁ : m ≃ m') (e₂ : n ≃ n') (A : Matrix m n ℕ) :
    (reindex e₁ e₂ A).nonnegIntRank = A.nonnegIntRank := factorizationRank_reindex e₁ e₂ A

@[simp, grind =]
theorem nonnegIntRank_transpose [Finite m] (A : Matrix m n ℕ) :
    Aᵀ.nonnegIntRank = A.nonnegIntRank := factorizationRank_transpose A

/-- Subadditivity of nonnegative integer rank under matrix addition. -/
theorem nonnegIntRank_add_le (A₁ A₂ : Matrix m n ℕ) :
    (A₁ + A₂).nonnegIntRank ≤ A₁.nonnegIntRank + A₂.nonnegIntRank :=
  factorizationRank_add_le A₁ A₂

end NonnegIntRank

section NonnegIntRankCardAndBlocks

variable {m m₁ m₂ n n₁ n₂ : Type*}

/-- The nonnegative integer rank of `A : Matrix m n ℕ` is at most `Fintype.card n`. -/
theorem nonnegIntRank_le_card_right [Fintype n] (A : Matrix m n ℕ) :
    A.nonnegIntRank ≤ Fintype.card n := factorizationRank_le_card_right A

/-- For finite row and column index types, `A.nonnegIntRank ≤ min (card m) (card n)`. -/
theorem nonnegIntRank_le_min_card [Fintype m] [Fintype n] (A : Matrix m n ℕ) :
    A.nonnegIntRank ≤ min (Fintype.card m) (Fintype.card n) := factorizationRank_le_min_card A

/-- The upper-left block `A₁` of a `2 × 2` nonnegative integer block matrix has nonnegative integer
rank at most that of the ambient block matrix. -/
theorem le_nonnegIntRank_fromBlocks₁₁ [Finite n₁] [Finite n₂]
    (A₁ : Matrix m₁ n₁ ℕ) (B₁ : Matrix m₁ n₂ ℕ) (B₂ : Matrix m₂ n₁ ℕ) (A₂ : Matrix m₂ n₂ ℕ) :
    A₁.nonnegIntRank ≤ (fromBlocks A₁ B₁ B₂ A₂).nonnegIntRank :=
  le_factorizationRank_fromBlocks₁₁ A₁ B₁ B₂ A₂

/-- The lower-right block `A₂` of a `2 × 2` nonnegative integer block matrix has nonnegative
integer rank at most that of the ambient block matrix. -/
theorem le_nonnegIntRank_fromBlocks₂₂ [Finite n₁] [Finite n₂]
    (A₁ : Matrix m₁ n₁ ℕ) (B₁ : Matrix m₁ n₂ ℕ) (B₂ : Matrix m₂ n₁ ℕ) (A₂ : Matrix m₂ n₂ ℕ) :
    A₂.nonnegIntRank ≤ (fromBlocks A₁ B₁ B₂ A₂).nonnegIntRank :=
  le_factorizationRank_fromBlocks₂₂ A₁ B₁ B₂ A₂

/-- Block-diagonal `2 × 2` upper bound for nonnegative integer rank. -/
theorem nonnegIntRank_fromBlocks_zero_le [Finite n₁] [Finite n₂]
    (A₁ : Matrix m₁ n₁ ℕ) (A₂ : Matrix m₂ n₂ ℕ) :
    (fromBlocks A₁ (0 : Matrix m₁ n₂ ℕ) (0 : Matrix m₂ n₁ ℕ) A₂).nonnegIntRank ≤
      A₁.nonnegIntRank + A₂.nonnegIntRank :=
  factorizationRank_fromBlocks_zero_le A₁ A₂

end NonnegIntRankCardAndBlocks

/-! ### Ambient real and integer factorization characterizations -/

section AmbientFactorizations

variable {m n : Type*} [Finite n]

/-- Characterization of `nonnegRank A ≤ r` via entrywise-nonnegative real factors `B * C`. -/
theorem nonnegRank_le_iff_exists_real_mul (A : Matrix m n ℝ≥0) (r : ℕ) :
    nonnegRank A ≤ r ↔
      ∃ (B : Matrix m (Fin r) ℝ) (C : Matrix (Fin r) n ℝ),
        (∀ i k, 0 ≤ B i k) ∧ (∀ k j, 0 ≤ C k j) ∧ B * C = A.map NNReal.toReal := by
  rw [nonnegRank_le_iff, hasFactorizationOfSize_def]
  constructor
  · rintro ⟨B, C, rfl⟩
    refine ⟨B.map NNReal.toReal, C.map NNReal.toReal, fun i k ↦ (B i k).coe_nonneg,
      fun k j ↦ (C k j).coe_nonneg, ?_⟩
    ext i j; simp [Matrix.mul_apply]
  · rintro ⟨B, C, hB, hC, hBC⟩
    refine ⟨B.map Real.toNNReal, C.map Real.toNNReal, ?_⟩
    ext i j
    simpa [Matrix.mul_apply, Real.coe_toNNReal _ (hB i _), Real.coe_toNNReal _ (hC _ j)] using
      congr_fun (congr_fun hBC i) j

/-- Characterization of `nonnegRank A ≤ r` via transposed entrywise-nonnegative real factors
`Bᵀ * C`. -/
theorem nonnegRank_le_iff_exists_real_factorization (A : Matrix m n ℝ≥0) (r : ℕ) :
    nonnegRank A ≤ r ↔
      ∃ (B : Matrix (Fin r) m ℝ) (C : Matrix (Fin r) n ℝ),
        (∀ k i, 0 ≤ B k i) ∧ (∀ k j, 0 ≤ C k j) ∧ Bᵀ * C = A.map NNReal.toReal := by
  rw [nonnegRank_le_iff_exists_real_mul]
  exact ⟨fun ⟨B, C, hB, hC, h⟩ ↦ ⟨Bᵀ, C, fun k i ↦ hB i k, hC, by simpa using h⟩,
    fun ⟨B, C, hB, hC, h⟩ ↦ ⟨Bᵀ, C, fun i k ↦ hB k i, hC, h⟩⟩

/-- For an entrywise-nonnegative real matrix `M : Matrix m n ℝ`,
`nonnegRank (M.map Real.toNNReal) ≤ r` holds if and only if `M = Bᵀ * C` for entrywise-nonnegative
real matrices `B` and `C`. -/
theorem nonnegRank_map_toNNReal_le_iff_exists_real_factorization
    {M : Matrix m n ℝ} (hM : ∀ i j, 0 ≤ M i j) (r : ℕ) :
    nonnegRank (M.map Real.toNNReal) ≤ r ↔
      ∃ (B : Matrix (Fin r) m ℝ) (C : Matrix (Fin r) n ℝ),
        (∀ k i, 0 ≤ B k i) ∧ (∀ k j, 0 ≤ C k j) ∧ Bᵀ * C = M := by
  have hmap : (M.map Real.toNNReal).map NNReal.toReal = M :=
    Matrix.ext fun i j ↦ Real.coe_toNNReal (M i j) (hM i j)
  rw [nonnegRank_le_iff_exists_real_factorization, hmap]

/-- Characterization of `A.nonnegIntRank ≤ r` via entrywise-nonnegative integer factors `B * C`. -/
theorem nonnegIntRank_le_iff_exists_int_mul (A : Matrix m n ℕ) (r : ℕ) :
    A.nonnegIntRank ≤ r ↔
      ∃ (B : Matrix m (Fin r) ℤ) (C : Matrix (Fin r) n ℤ),
        (∀ i k, 0 ≤ B i k) ∧ (∀ k j, 0 ≤ C k j) ∧ B * C = A.map (Nat.cast : ℕ → ℤ) := by
  rw [nonnegIntRank_le_iff, hasFactorizationOfSize_def]
  constructor
  · rintro ⟨B, C, rfl⟩
    refine ⟨B.map Nat.cast, C.map Nat.cast, fun _ _ ↦ Int.natCast_nonneg _,
      fun _ _ ↦ Int.natCast_nonneg _, ?_⟩
    ext i j; simp [Matrix.mul_apply]
  · rintro ⟨B, C, hB, hC, hBC⟩
    refine ⟨B.map Int.toNat, C.map Int.toNat, ?_⟩
    ext i j
    apply Int.ofNat.inj
    simpa [Matrix.mul_apply, Int.toNat_of_nonneg (hB i _), Int.toNat_of_nonneg (hC _ j)] using
      congr_fun (congr_fun hBC i) j

/-- Characterization of `A.nonnegIntRank ≤ r` via transposed entrywise-nonnegative integer factors
`Bᵀ * C = A.map Nat.cast`. -/
theorem nonnegIntRank_le_iff_exists_int_factorization (A : Matrix m n ℕ) (r : ℕ) :
    A.nonnegIntRank ≤ r ↔
      ∃ (B : Matrix (Fin r) m ℤ) (C : Matrix (Fin r) n ℤ),
        (∀ k i, 0 ≤ B k i) ∧ (∀ k j, 0 ≤ C k j) ∧ Bᵀ * C = A.map (Nat.cast : ℕ → ℤ) := by
  rw [nonnegIntRank_le_iff_exists_int_mul]
  exact ⟨fun ⟨B, C, hB, hC, h⟩ ↦ ⟨Bᵀ, C, fun k i ↦ hB i k, hC, by simpa using h⟩,
    fun ⟨B, C, hB, hC, h⟩ ↦ ⟨Bᵀ, C, fun i k ↦ hB k i, hC, h⟩⟩

/-- For an entrywise-nonnegative integer matrix `M : Matrix m n ℤ`,
`(M.map Int.toNat).nonnegIntRank ≤ r` holds if and only if `M = Bᵀ * C` for entrywise-nonnegative
integer matrices `B` and `C`. -/
theorem nonnegIntRank_map_toNat_le_iff_exists_int_factorization
    {M : Matrix m n ℤ} (hM : ∀ i j, 0 ≤ M i j) (r : ℕ) :
    (M.map Int.toNat).nonnegIntRank ≤ r ↔
      ∃ (B : Matrix (Fin r) m ℤ) (C : Matrix (Fin r) n ℤ),
        (∀ k i, 0 ≤ B k i) ∧ (∀ k j, 0 ≤ C k j) ∧ Bᵀ * C = M := by
  have hmap : (M.map Int.toNat).map (Nat.cast : ℕ → ℤ) = M :=
    Matrix.ext fun i j ↦ Int.toNat_of_nonneg (hM i j)
  rw [nonnegIntRank_le_iff_exists_int_factorization, hmap]

end AmbientFactorizations

/-! ### Outer-product, block, and positivity identities for `Matrix.entrySum` -/

section EntrySum

variable {m m' m₁ m₂ n n' n₁ n₂ R : Type*}

/-- Finite-sum additivity of `Matrix.entrySum`. -/
theorem entrySum_sum [Fintype m] [Fintype n] [AddCommMonoid R] {ι : Type*}
    (s : Finset ι) (f : ι → Matrix m n R) :
    (∑ k ∈ s, f k).entrySum = ∑ k ∈ s, (f k).entrySum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, entrySum_add, ih]

/-- The entry sum of an outer product `vecMulVec u v` factors as `(∑ i, u i) * (∑ j, v j)`. -/
@[simp, grind =]
theorem entrySum_vecMulVec [Fintype m] [Fintype n] [Semiring R] (u : m → R) (v : n → R) :
    (vecMulVec u v).entrySum = (∑ i, u i) * ∑ j, v j := by
  simp [entrySum_def, vecMulVec_apply, ← Finset.mul_sum, ← Finset.sum_mul]

@[simp, grind =]
theorem entrySum_submatrix_equiv [Fintype m] [Fintype m'] [Fintype n] [Fintype n']
    [AddCommMonoid R] (e₁ : m' ≃ m) (e₂ : n' ≃ n) (A : Matrix m n R) :
    (A.submatrix e₁ e₂).entrySum = A.entrySum := by
  simp only [entrySum_def, submatrix_apply]
  rw [Equiv.sum_comp e₁ fun i ↦ ∑ j, A i (e₂ j)]
  exact Fintype.sum_congr _ _ fun i ↦ Equiv.sum_comp e₂ fun j ↦ A i j

/-- Invariance of `Matrix.entrySum` under `Matrix.reindex` along row and column equivalences. -/
theorem entrySum_reindex [Fintype m] [Fintype m'] [Fintype n] [Fintype n']
    [AddCommMonoid R] (e₁ : m ≃ m') (e₂ : n ≃ n') (A : Matrix m n R) :
    (reindex e₁ e₂ A).entrySum = A.entrySum := by simp

/-- The entry sum of a `2 × 2` block matrix equals the sum of the entry sums of its four blocks. -/
@[simp, grind =]
theorem entrySum_fromBlocks [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂] [AddCommMonoid R]
    (A₁ : Matrix m₁ n₁ R) (B₁ : Matrix m₁ n₂ R) (B₂ : Matrix m₂ n₁ R) (A₂ : Matrix m₂ n₂ R) :
    (fromBlocks A₁ B₁ B₂ A₂).entrySum =
      A₁.entrySum + B₁.entrySum + B₂.entrySum + A₂.entrySum := by
  simp only [entrySum_def, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, Finset.sum_add_distrib]
  abel

@[simp, grind =]
theorem entrySum_eq_zero_iff [Fintype m] [Fintype n] {A : Matrix m n ℕ} :
    A.entrySum = 0 ↔ A = 0 := by simp [entrySum_def, ← Matrix.ext_iff]

/-- A nonnegative integer matrix has positive entry sum if and only if it is nonzero. -/
theorem entrySum_pos_iff [Fintype m] [Fintype n] {A : Matrix m n ℕ} :
    0 < A.entrySum ↔ A ≠ 0 := by rw [Nat.pos_iff_ne_zero, not_iff_not, entrySum_eq_zero_iff]

end EntrySum

/-! ### Semiring rank hierarchy, identity benchmarks, and Beasley–Laffey low-rank equality -/

section HierarchyAndBeasleyLaffey

variable {m n : Type*}

/-- For any nonnegative real matrix `A : Matrix m n ℝ≥0`, its linear-algebraic real rank is at most
its nonnegative rank: `(A.map NNReal.toReal).rank ≤ nonnegRank A`. -/
theorem rank_map_toReal_le_nonnegRank [Fintype n] (A : Matrix m n ℝ≥0) :
    (A.map NNReal.toReal).rank ≤ nonnegRank A := by
  rw [← factorizationRank_eq_rank, nonnegRank_def]
  exact factorizationRank_map_le A NNReal.toRealHom

/-- For any nonnegative integer matrix `A : Matrix m n ℕ`, its nonnegative real rank is at most its
nonnegative integer rank. -/
theorem nonnegRank_map_natCast_le_nonnegIntRank [Finite n] (A : Matrix m n ℕ) :
    nonnegRank (A.map (Nat.cast : ℕ → ℝ≥0)) ≤ A.nonnegIntRank :=
  factorizationRank_map_le A (Nat.castRingHom ℝ≥0)

/-- For any nonnegative integer matrix `A : Matrix m n ℕ`, its real rank is at most its nonnegative
real rank. -/
theorem rank_map_natCast_le_nonnegRank [Fintype n] (A : Matrix m n ℕ) :
    (A.map (Nat.cast : ℕ → ℝ)).rank ≤ nonnegRank (A.map (Nat.cast : ℕ → ℝ≥0)) := by
  have hcast : (A.map (Nat.cast : ℕ → ℝ≥0)).map NNReal.toReal = A.map (Nat.cast : ℕ → ℝ) := by
    ext i j; simp
  rw [← hcast]
  exact rank_map_toReal_le_nonnegRank (A.map (Nat.cast : ℕ → ℝ≥0))

/-- For any nonnegative integer matrix `A : Matrix m n ℕ`, its real rank is at most its nonnegative
integer rank. -/
theorem rank_map_natCast_le_nonnegIntRank [Fintype n] (A : Matrix m n ℕ) :
    (A.map (Nat.cast : ℕ → ℝ)).rank ≤ A.nonnegIntRank :=
  (rank_map_natCast_le_nonnegRank A).trans (nonnegRank_map_natCast_le_nonnegIntRank A)

/-- The identity matrix on a finite index type `n` over `ℝ≥0` has nonnegative rank
`Fintype.card n`. -/
@[simp, grind =]
theorem nonnegRank_one [Fintype n] [DecidableEq n] :
    nonnegRank (1 : Matrix n n ℝ≥0) = Fintype.card n := by
  apply le_antisymm (nonnegRank_le_card_right 1)
  have hmap : (1 : Matrix n n ℝ≥0).map NNReal.toReal = (1 : Matrix n n ℝ) := by
    ext i j
    rcases eq_or_ne i j with rfl | h
    · simp
    · simp [h]
  have hrk := rank_map_toReal_le_nonnegRank (1 : Matrix n n ℝ≥0)
  simpa [hmap, Matrix.rank_one] using hrk

/-- The `k × k` identity matrix over `ℝ≥0` has nonnegative rank `k`. -/
theorem nonnegRank_one_fin (k : ℕ) :
    nonnegRank (1 : Matrix (Fin k) (Fin k) ℝ≥0) = k := by
  simp

/-- The identity matrix on a finite index type `n` over `ℕ` has nonnegative integer rank
`Fintype.card n`. -/
@[simp, grind =]
theorem nonnegIntRank_one [Fintype n] [DecidableEq n] :
    (1 : Matrix n n ℕ).nonnegIntRank = Fintype.card n := by
  apply le_antisymm (nonnegIntRank_le_card_right 1)
  have hmap : (1 : Matrix n n ℕ).map (Nat.cast : ℕ → ℝ) = (1 : Matrix n n ℝ) := by
    ext i j
    rcases eq_or_ne i j with rfl | h
    · simp
    · simp [h]
  have hrk := rank_map_natCast_le_nonnegIntRank (1 : Matrix n n ℕ)
  simpa [hmap, Matrix.rank_one] using hrk

/-- The `k × k` identity matrix over `ℕ` has nonnegative integer rank `k`. -/
theorem nonnegIntRank_one_fin (k : ℕ) :
    (1 : Matrix (Fin k) (Fin k) ℕ).nonnegIntRank = k := by
  simp

private lemma col_mem_range_mulVecLin [Fintype n] {R : Type*} [CommSemiring R]
    (M : Matrix m n R) (j : n) : M.col j ∈ LinearMap.range M.mulVecLin := by
  classical
  exact ⟨Pi.single j 1, by ext i; simp⟩

/-- Beasley–Laffey and Cohen–Rothblum theorem: if a nonnegative real matrix `A : Matrix m n ℝ≥0`
has real rank at most `2`, then its nonnegative rank equals its real rank. -/
theorem nonnegRank_eq_rank_of_rank_le_two [Finite m] [Fintype n] (A : Matrix m n ℝ≥0)
    (hA : (A.map NNReal.toReal).rank ≤ 2) :
    nonnegRank A = (A.map NNReal.toReal).rank := by
  cases nonempty_fintype m
  apply le_antisymm _ (rank_map_toReal_le_nonnegRank A)
  set Aᵣ : Matrix m n ℝ := A.map NNReal.toReal
  set W : Submodule ℝ (m → ℝ) := LinearMap.range Aᵣ.mulVecLin
  have hfinW : Module.Finite ℝ W := Module.Finite.range Aᵣ.mulVecLin
  have hrk : Aᵣ.rank = Module.finrank ℝ W := rfl
  interval_cases hd : Aᵣ.rank
  · have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp hrk.symm
    have hA0 : A = 0 := by
      ext i j
      have hmem : Aᵣ.col j ∈ W := col_mem_range_mulVecLin Aᵣ j
      rw [hbot, Submodule.mem_bot] at hmem
      simpa [Aᵣ] using congr_fun hmem i
    simp [hA0]
  · have hne0 : A ≠ 0 := by
      intro h0
      have hAᵣ0 : Aᵣ = 0 := by ext i j; simp [Aᵣ, h0]
      simp [hAᵣ0] at hd
    have hex : ∃ i₀ j₀, A i₀ j₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hne0 (Matrix.ext hall)
    rcases hex with ⟨i₀, j₀, hij₀⟩
    have hpos : (0 : ℝ) < Aᵣ i₀ j₀ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hij₀)
    let w₀ : W := ⟨Aᵣ.col j₀, col_mem_range_mulVecLin Aᵣ j₀⟩
    have hw₀ : w₀ ≠ 0 := fun h0 ↦ hpos.ne' (congr_fun (congr_arg Subtype.val h0) i₀)
    have hspan : Submodule.span ℝ ({w₀} : Set W) = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hw₀).trans hrk)
    have hcol : ∀ j : n, ∃ t : ℝ, 0 ≤ t ∧ ∀ i : m, Aᵣ i j = t * Aᵣ i j₀ := by
      intro j
      have hj : (⟨Aᵣ.col j, col_mem_range_mulVecLin Aᵣ j⟩ : W) ∈
          Submodule.span ℝ ({w₀} : Set W) := by rw [hspan]; trivial
      rcases Submodule.mem_span_singleton.mp hj with ⟨t, ht⟩
      have hti : ∀ i : m, Aᵣ i j = t * Aᵣ i j₀ := fun i ↦
        (congr_fun (congr_arg Subtype.val ht) i).symm
      exact ⟨t, nonneg_of_mul_nonneg_left (hti i₀ ▸ (A i₀ j).coe_nonneg) hpos, hti⟩
    choose t ht_nonneg hti using hcol
    rw [nonnegRank_le_iff, hasFactorizationOfSize_one_iff]
    refine ⟨fun i ↦ A i j₀, fun j ↦ Real.toNNReal (t j), ?_⟩
    ext i j
    simpa [vecMulVec_apply, Real.coe_toNNReal (t j) (ht_nonneg j), Aᵣ, mul_comm] using
      (hti j i).symm
  · classical
    let σ : W →ₗ[ℝ] ℝ :=
      { toFun := fun w ↦ ∑ i : m, (w : m → ℝ) i
        map_add' := fun x y ↦ by simp [Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by simp [Finset.mul_sum] }
    let colW : n → W := fun j ↦ ⟨Aᵣ.col j, col_mem_range_mulVecLin Aᵣ j⟩
    have hσ_nonneg : ∀ j : n, 0 ≤ σ (colW j) := fun j ↦
      Finset.sum_nonneg fun i _ ↦ (A i j).coe_nonneg
    have hσ_pos_iff : ∀ j : n, colW j ≠ 0 ↔ 0 < σ (colW j) := by
      intro j
      refine ⟨fun hj ↦ lt_of_le_of_ne (hσ_nonneg j) fun h0 ↦ hj ?_,
        fun hp h0 ↦ by simp [h0] at hp⟩
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ (A i j).coe_nonneg).mp h0.symm
      ext i; exact hall i (Finset.mem_univ i)
    let S : Finset n := Finset.univ.filter fun j ↦ colW j ≠ 0
    have hS : S.Nonempty := by
      by_contra hS0
      rw [Finset.not_nonempty_iff_eq_empty] at hS0
      have hA0 : Aᵣ = 0 := by
        ext i j
        have hj : colW j = 0 := by
          by_contra hne
          have : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
          simp [hS0] at this
        exact congr_fun (congr_arg Subtype.val hj) i
      simp [hA0] at hd
    rcases hS with ⟨j₀, hj₀S⟩
    have hj₀_pos : 0 < σ (colW j₀) := (hσ_pos_iff j₀).mp (Finset.mem_filter.mp hj₀S).2
    let p₀ : W := (σ (colW j₀))⁻¹ • colW j₀
    have hσp₀ : σ p₀ = 1 := by simp [p₀, inv_mul_cancel₀ hj₀_pos.ne']
    have hrangeσ : LinearMap.range σ = ⊤ :=
      LinearMap.range_eq_top.mpr fun r ↦ ⟨r • p₀, by simp [hσp₀]⟩
    have hker_dim : Module.finrank ℝ (LinearMap.ker σ) = 1 := by
      have hdim := LinearMap.finrank_range_add_finrank_ker σ
      rw [hrangeσ, finrank_top, Module.finrank_self, hrk.symm] at hdim
      omega
    let bker := Module.finBasis ℝ (LinearMap.ker σ)
    let d : W := (bker ⟨0, by omega⟩ : W)
    have hker_span : ∀ z : W, σ z = 0 → ∃ c : ℝ, z = c • d := by
      intro z hz
      let z' : LinearMap.ker σ := ⟨z, LinearMap.mem_ker.mpr hz⟩
      refine ⟨bker.repr z' ⟨0, by omega⟩, ?_⟩
      have hrepr := congr_arg Subtype.val (bker.sum_repr z')
      have huniv : (Finset.univ : Finset (Fin (Module.finrank ℝ (LinearMap.ker σ)))) =
          {⟨0, by omega⟩} := by
        ext k; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext; omega
      simpa [Submodule.coe_sum, huniv, d] using hrepr.symm
    let q : n → W := fun j ↦ (σ (colW j))⁻¹ • colW j
    have hq_line : ∀ j : n, ∃ t : ℝ, j ∈ S → q j = p₀ + t • d := by
      intro j
      by_cases hj : j ∈ S
      · have hj_pos : 0 < σ (colW j) := (hσ_pos_iff j).mp (Finset.mem_filter.mp hj).2
        have hdiff : σ (q j - p₀) = 0 := by simp [q, hσp₀, inv_mul_cancel₀ hj_pos.ne']
        rcases hker_span (q j - p₀) hdiff with ⟨t, ht⟩
        exact ⟨t, fun _ ↦ by rw [sub_eq_iff_eq_add.mp ht, add_comm]⟩
      · exact ⟨0, fun h ↦ False.elim (hj h)⟩
    choose t ht using hq_line
    rcases Finset.exists_min_image S t ⟨j₀, hj₀S⟩ with ⟨j₁, hj₁S, hj₁_min⟩
    rcases Finset.exists_max_image S t ⟨j₀, hj₀S⟩ with ⟨j₂, hj₂S, hj₂_max⟩
    have hlt : t j₁ < t j₂ := by
      apply lt_of_le_of_ne (hj₁_min j₂ hj₂S)
      intro heq
      have hAᵣ_vec :
          vecMulVec (q j₁ : m → ℝ) (fun j ↦ if j ∈ S then σ (colW j) else 0) = Aᵣ := by
        ext i j
        by_cases hj : j ∈ S
        · have htj : t j = t j₁ := le_antisymm ((hj₂_max j hj).trans heq.symm.le) (hj₁_min j hj)
          have hqj : q j = q j₁ := by rw [ht j hj, ht j₁ hj₁S, htj]
          have hj_pos : 0 < σ (colW j) := (hσ_pos_iff j).mp (Finset.mem_filter.mp hj).2
          have hcolj : colW j = σ (colW j) • q j₁ := by
            rw [← hqj]; simp [q, smul_smul, mul_inv_cancel₀ hj_pos.ne']
          simpa [vecMulVec_apply, hj, colW, mul_comm] using
            (congr_fun (congr_arg Subtype.val hcolj) i).symm
        · have hj0 : colW j = 0 := by
            by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
          simpa [vecMulVec_apply, hj, colW] using (congr_fun (congr_arg Subtype.val hj0) i).symm
      have hrk_le : Aᵣ.rank ≤ 1 := by
        rw [← factorizationRank_eq_rank, ← hAᵣ_vec]
        exact factorizationRank_vecMulVec_le_one _ _
      omega
    have hden_pos : 0 < t j₂ - t j₁ := sub_pos.mpr hlt
    have hj₁_pos : 0 < σ (colW j₁) := (hσ_pos_iff j₁).mp (Finset.mem_filter.mp hj₁S).2
    have hj₂_pos : 0 < σ (colW j₂) := (hσ_pos_iff j₂).mp (Finset.mem_filter.mp hj₂S).2
    let c₁ : n → ℝ := fun j ↦
      if j ∈ S then σ (colW j) * ((t j₂ - t j) / (t j₂ - t j₁)) / σ (colW j₁) else 0
    let c₂ : n → ℝ := fun j ↦
      if j ∈ S then σ (colW j) * ((t j - t j₁) / (t j₂ - t j₁)) / σ (colW j₂) else 0
    have hc₁_nonneg : ∀ j : n, 0 ≤ c₁ j := fun j ↦ by
      dsimp [c₁]; split_ifs with hj
      · have hnum : 0 ≤ t j₂ - t j := sub_nonneg.mpr (hj₂_max j hj)
        have hσj := hσ_nonneg j; positivity
      · rfl
    have hc₂_nonneg : ∀ j : n, 0 ≤ c₂ j := fun j ↦ by
      dsimp [c₂]; split_ifs with hj
      · have hnum : 0 ≤ t j - t j₁ := sub_nonneg.mpr (hj₁_min j hj)
        have hσj := hσ_nonneg j; positivity
      · rfl
    have hcomb : ∀ j : n, colW j = c₁ j • colW j₁ + c₂ j • colW j₂ := by
      intro j
      by_cases hj : j ∈ S
      · have hj_pos : 0 < σ (colW j) := (hσ_pos_iff j).mp (Finset.mem_filter.mp hj).2
        let α : ℝ := (t j₂ - t j) / (t j₂ - t j₁)
        let β : ℝ := (t j - t j₁) / (t j₂ - t j₁)
        have hαβ1 : α + β = 1 := by dsimp [α, β]; field_simp [hden_pos.ne']; ring
        have hαβt : α * t j₁ + β * t j₂ = t j := by dsimp [α, β]; field_simp [hden_pos.ne']; ring
        have hq_comb : q j = α • q j₁ + β • q j₂ := by
          rw [ht j hj, ht j₁ hj₁S, ht j₂ hj₂S]
          ext i
          simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]
          calc
            (p₀ : m → ℝ) i + t j * (d : m → ℝ) i
                = (α + β) * (p₀ : m → ℝ) i + (α * t j₁ + β * t j₂) * (d : m → ℝ) i := by
                  rw [hαβ1, hαβt, one_mul]
            _ = α * ((p₀ : m → ℝ) i + t j₁ * (d : m → ℝ) i) +
                  β * ((p₀ : m → ℝ) i + t j₂ * (d : m → ℝ) i) := by ring
        have hcol_eq : colW j = σ (colW j) • q j := by
          simp [q, smul_smul, mul_inv_cancel₀ hj_pos.ne']
        rw [hcol_eq, hq_comb, smul_add]
        simp only [c₁, c₂, hj, ↓reduceIte, q, smul_smul, div_eq_mul_inv]
        congr 2 <;> ring
      · have hj0 : colW j = 0 := by
          by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
        simp [c₁, c₂, hj, hj0]
    rw [nonnegRank_le_iff_exists_real_mul]
    refine ⟨of fun i (k : Fin 2) ↦ if k = 0 then Aᵣ i j₁ else Aᵣ i j₂,
      of fun (k : Fin 2) j ↦ if k = 0 then c₁ j else c₂ j, ?_, ?_, ?_⟩
    · intro i k; dsimp only [of_apply]; split_ifs <;> exact (A i _).coe_nonneg
    · intro k j; dsimp only [of_apply]; split_ifs
      · exact hc₁_nonneg j
      · exact hc₂_nonneg j
    · ext i j
      have hij := congr_fun (congr_arg Subtype.val (hcomb j)) i
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, of_apply, ↓reduceIte,
        Fin.one_eq_zero_iff]
      simpa [colW, Aᵣ, mul_comm] using hij.symm

end HierarchyAndBeasleyLaffey

/-! ### Separating witness at rank `3`: the unit-square slack matrix (`3 < 4`) -/

section SquareSlackMatrix

/-- The `4 × 4` slack matrix of the unit square, with entry `1` when `j = i` or `j = i + 1`
(modulo `4`) and `0` otherwise. -/
@[expose]
def squareSlackMatrix : Matrix (Fin 4) (Fin 4) ℝ≥0 :=
  of fun i j ↦ if j = i ∨ j = i + 1 then 1 else 0

theorem squareSlackMatrix_def :
    squareSlackMatrix = of fun i j : Fin 4 ↦ if j = i ∨ j = i + 1 then (1 : ℝ≥0) else 0 := rfl

@[simp, grind =]
theorem squareSlackMatrix_apply (i j : Fin 4) :
    squareSlackMatrix i j = if j = i ∨ j = i + 1 then 1 else 0 := rfl

/-- The `4 × 4` unit-square slack matrix has real rank `3`. -/
theorem rank_map_toReal_squareSlackMatrix :
    (squareSlackMatrix.map NNReal.toReal).rank = 3 := by
  apply le_antisymm
  · rw [← factorizationRank_eq_rank, factorizationRank_le_iff]
    let B : Matrix (Fin 4) (Fin 3) ℝ := of fun i k ↦ (squareSlackMatrix i k.castSucc : ℝ)
    let C : Matrix (Fin 3) (Fin 4) ℝ :=
      of fun k j ↦
        match k, j with
        | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 1
        | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => -1
        | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 1
    refine ⟨B, C, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, C, Matrix.mul_apply, Fin.sum_univ_three]
  · let M : Matrix (Fin 3) (Fin 3) ℝ :=
      (squareSlackMatrix.map NNReal.toReal).submatrix Fin.castSucc Fin.castSucc
    have hdet : M.det ≠ 0 := by rw [Matrix.det_fin_three]; simp [M]
    have hrkM : M.rank = 3 := by simpa using Matrix.rank_of_det_ne_zero hdet
    exact hrkM ▸ Matrix.rank_submatrix_le _ Fin.castSucc Fin.castSucc

private lemma card_product_le_two_of_subset_squareSlack (R C : Finset (Fin 4))
    (hRC : ∀ i ∈ R, ∀ j ∈ C, j = i ∨ j = i + 1) :
    (R ×ˢ C).card ≤ 2 := by
  rw [Finset.card_product]
  by_cases hR : R.card ≤ 1
  · rcases Nat.eq_zero_or_pos R.card with hR0 | hRpos
    · simp [hR0]
    · rcases Finset.card_eq_one.mp (by omega : R.card = 1) with ⟨i, rfl⟩
      have hsub : C ⊆ {i, i + 1} := fun j hj ↦
        by simpa using hRC i (Finset.mem_singleton_self i) j hj
      simpa using (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  · push Not at hR
    rcases Finset.one_lt_card.mp hR with ⟨i₁, hi₁, i₂, hi₂, hi₁₂⟩
    have hC : C.card ≤ 1 := by
      by_contra hC; push Not at hC
      rcases Finset.one_lt_card.mp hC with ⟨j₁, hj₁, j₂, hj₂, hj₁₂⟩
      have h11 := hRC i₁ hi₁ j₁ hj₁; have h12 := hRC i₁ hi₁ j₂ hj₂
      have h21 := hRC i₂ hi₂ j₁ hj₁; have h22 := hRC i₂ hi₂ j₂ hj₂
      revert hi₁₂ hj₁₂ h11 h12 h21 h22
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> decide
    rcases Nat.eq_zero_or_pos C.card with hC0 | hCpos
    · simp [hC0]
    · rcases Finset.card_eq_one.mp (by omega : C.card = 1) with ⟨j, rfl⟩
      have hsub : R ⊆ {j, j - 1} := by
        intro i hi
        have hij := hRC i hi j (Finset.mem_singleton_self j)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        revert hij; fin_cases i <;> fin_cases j <;> decide
      simpa using (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- The `4 × 4` unit-square slack matrix has nonnegative rank `4`, strictly exceeding its real
rank `3`. -/
theorem nonnegRank_squareSlackMatrix :
    nonnegRank squareSlackMatrix = 4 := by
  apply le_antisymm (by simpa using nonnegRank_le_card_right squareSlackMatrix)
  rw [← not_lt, Nat.lt_succ_iff, nonnegRank_le_iff, hasFactorizationOfSize_iff_sum_vecMulVec]
  rintro ⟨u, v, hsum⟩
  classical
  let R : Fin 3 → Finset (Fin 4) := fun k ↦ Finset.univ.filter fun i ↦ u k i ≠ 0
  let C : Fin 3 → Finset (Fin 4) := fun k ↦ Finset.univ.filter fun j ↦ v k j ≠ 0
  have hRC : ∀ k : Fin 3, ∀ i ∈ R k, ∀ j ∈ C k, j = i ∨ j = i + 1 := by
    intro k i hi j hj
    by_contra hnot
    have hentry := congr_fun (congr_fun hsum i) j
    rw [Matrix.sum_apply, show squareSlackMatrix i j = 0 by simp [hnot],
      Finset.sum_eq_zero_iff] at hentry
    have hk0 := hentry k (Finset.mem_univ k)
    rw [vecMulVec_apply, mul_eq_zero] at hk0
    exact hk0.elim (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  let supp : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun p ↦ p.2 = p.1 ∨ p.2 = p.1 + 1
  have hsupp_sub : supp ⊆ Finset.univ.biUnion fun k : Fin 3 ↦ R k ×ˢ C k := by
    intro p hp
    have hp1 : squareSlackMatrix p.1 p.2 = 1 :=
      ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (Finset.mem_filter.mp hp).2)
    have hentry := congr_fun (congr_fun hsum p.1) p.2
    rw [Matrix.sum_apply, hp1] at hentry
    have hex : ∃ k : Fin 3, u k p.1 * v k p.2 ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : ∑ k : Fin 3, vecMulVec (u k) (v k) p.1 p.2 = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simpa [vecMulVec_apply] using hall k
      exact zero_ne_one (h0 ▸ hentry)
    rcases hex with ⟨k, hk⟩
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, left_ne_zero_of_mul hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, right_ne_zero_of_mul hk⟩⟩⟩
  have hcard8 : supp.card = 8 := by decide
  have hle6 : supp.card ≤ 6 := by
    calc
      supp.card ≤ (Finset.univ.biUnion fun k : Fin 3 ↦ R k ×ˢ C k).card :=
        Finset.card_le_card hsupp_sub
      _ ≤ ∑ k : Fin 3, (R k ×ˢ C k).card := Finset.card_biUnion_le
      _ ≤ ∑ _ : Fin 3, 2 :=
        Finset.sum_le_sum fun k _ ↦ card_product_le_two_of_subset_squareSlack (R k) (C k) (hRC k)
      _ = 6 := by decide
  omega

end SquareSlackMatrix

end Matrix
