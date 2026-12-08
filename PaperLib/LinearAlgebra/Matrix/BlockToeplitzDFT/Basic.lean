/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.BlockCyclicBand
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Block Lower-Triangular, Block Toeplitz, Block Circulant, and Block-Circulant Embeddings

Block lower-triangular matrices, block Toeplitz and block lower-Toeplitz matrices, block circulant
matrices, and rectangular `2N × 2N` block-circulant embeddings.

## Main declarations

1. **Block lower-triangular**: `Matrix.IsBlockLowerTriangular`,
   `Matrix.isBlockLowerTriangular_iff_blockTriangular`, closure under `0`, `1`, `+`, `-`, `•`, `*`,
   `map`, and `(1 : Matrix (Fin N) (Fin N) R) ⊗ₖ P`.
2. **Block Toeplitz**: `Matrix.IsBlockToeplitz`, `Matrix.isBlockToeplitz_iff_firstCol_firstRow`,
   closure under `0`, `1`, `+`, `-`, `•`, `ᵀ`, `ᴴ`, `map`, `(1 ⊗ₖ P)` factors, and causal product
   closure `Matrix.IsBlockToeplitz.mul_of_isBlockLowerTriangular`; constructors
   `Matrix.blockToeplitz` and `Matrix.blockLowerToeplitz`.
3. **Block circulant**: `Matrix.blockCirculant`, `Matrix.isBlockCirculant_blockCirculant`,
   `Matrix.isBlockCirculant_iff_eq_blockCirculant`, `Matrix.transpose_blockCirculant`,
   `Matrix.conjTranspose_blockCirculant`, and `Matrix.blockCirculant_mul`.
4. **Block-circulant embedding**: `Matrix.blockToeplitzEmbedBlocks`,
   `Matrix.blockToeplitzEmbed`, `Matrix.zeroPadBlock`,
   `Matrix.isBlockCirculant_blockToeplitzEmbed`, `Matrix.blockToeplitzEmbed_upperLeft`,
   `Matrix.conjTranspose_blockToeplitzEmbed`,
   `Matrix.mulVec_blockToeplitz_eq_sub_blockToeplitzEmbed`,
   and `Matrix.conjTranspose_mulVec_blockToeplitz_eq_sub_blockToeplitzEmbed`.
-/

@[expose] public section

open scoped BigOperators Kronecker

namespace Matrix

private lemma fin_val_sub_of_le {n : ℕ} {i j : Fin n} (h : (j : ℕ) ≤ i) :
    ((i - j : Fin n) : ℕ) = (i : ℕ) - j := by
  have hi := i.isLt
  rw [Fin.val_sub, show n - j.val + i.val = (i.val - j.val) + n by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma fin_val_sub_of_lt {n : ℕ} {i j : Fin n} (h : (i : ℕ) < j) :
    ((i - j : Fin n) : ℕ) = n + (i : ℕ) - j := by
  have hj := j.isLt
  rw [Fin.val_sub, show n - j.val + i.val = n + i.val - j.val by omega,
    Nat.mod_eq_of_lt (by omega)]

private lemma fin_neg_sub {n : ℕ} (i j : Fin n) : -(i - j) = j - i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact i.elim0
  · have : NeZero n := ⟨hn.ne'⟩; exact neg_sub i j

private lemma fin_add_sub_add_right {n : ℕ} (i j k : Fin n) : (i + k) - (j + k) = i - j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact i.elim0
  · have : NeZero n := ⟨hn.ne'⟩; exact add_sub_add_right_eq_sub i j k

/-! ### 1. Block lower-triangular matrices -/

section BlockLowerTriangular

/-- A block matrix `A : Matrix (Fin N × α) (Fin N × β) R` is **block lower-triangular** if every
block strictly above the main block diagonal vanishes (`i < j → A (i, a) (j, c) = 0`). -/
def IsBlockLowerTriangular {N : ℕ} {α β R : Type*} [Zero R]
    (A : Matrix (Fin N × α) (Fin N × β) R) : Prop :=
  ∀ (i j : Fin N) (a : α) (c : β), i < j → A (i, a) (j, c) = 0

theorem isBlockLowerTriangular_def {N : ℕ} {α β R : Type*} [Zero R]
    (A : Matrix (Fin N × α) (Fin N × β) R) :
    IsBlockLowerTriangular A ↔ ∀ (i j : Fin N) (a : α) (c : β), i < j → A (i, a) (j, c) = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isBlockLowerTriangular_iff {N : ℕ} {α β R : Type*} [Zero R]
    {A : Matrix (Fin N × α) (Fin N × β) R} :
    IsBlockLowerTriangular A ↔ ∀ (i j : Fin N) (a : α) (c : β), i < j → A (i, a) (j, c) = 0 :=
  Iff.rfl

/-- Extract vanishing of a strictly upper block entry from `IsBlockLowerTriangular A`. -/
theorem IsBlockLowerTriangular.apply_of_lt {N : ℕ} {α β R : Type*} [Zero R]
    {A : Matrix (Fin N × α) (Fin N × β) R} (hA : IsBlockLowerTriangular A)
    {i j : Fin N} (a : α) (c : β) (hij : i < j) : A (i, a) (j, c) = 0 :=
  hA i j a c hij

/-- Square block lower-triangularity coincides with `Matrix.BlockTriangular` for
`OrderDual.toDual ∘ Prod.fst`. -/
theorem isBlockLowerTriangular_iff_blockTriangular {N : ℕ} {α R : Type*} [Zero R]
    (A : Matrix (Fin N × α) (Fin N × α) R) :
    IsBlockLowerTriangular A ↔ A.BlockTriangular (OrderDual.toDual ∘ Prod.fst) :=
  ⟨fun hA ⟨i, a⟩ ⟨j, c⟩ hij ↦ hA i j a c (OrderDual.toDual_lt_toDual.mp hij),
   fun hA _ _ _ _ hij ↦ hA (OrderDual.toDual_lt_toDual.mpr hij)⟩

/-- The zero block matrix is block lower-triangular. -/
theorem isBlockLowerTriangular_zero {N : ℕ} {α β R : Type*} [Zero R] :
    IsBlockLowerTriangular (0 : Matrix (Fin N × α) (Fin N × β) R) :=
  fun _ _ _ _ _ ↦ rfl

/-- The identity block matrix is block lower-triangular. -/
theorem isBlockLowerTriangular_one {N : ℕ} {α R : Type*} [DecidableEq α] [Zero R] [One R] :
    IsBlockLowerTriangular (1 : Matrix (Fin N × α) (Fin N × α) R) := fun _ _ _ _ hij ↦
  Matrix.one_apply_ne fun h ↦ hij.ne (congrArg Prod.fst h)

/-- Sum of two block lower-triangular matrices is block lower-triangular. -/
theorem IsBlockLowerTriangular.add {N : ℕ} {α β R : Type*} [AddZeroClass R]
    {A B : Matrix (Fin N × α) (Fin N × β) R}
    (hA : IsBlockLowerTriangular A) (hB : IsBlockLowerTriangular B) :
    IsBlockLowerTriangular (A + B) := fun i j a c hij ↦ by
  simp [hA i j a c hij, hB i j a c hij]

/-- Negation of a block lower-triangular matrix is block lower-triangular. -/
theorem IsBlockLowerTriangular.neg {N : ℕ} {α β R : Type*} [NegZeroClass R]
    {A : Matrix (Fin N × α) (Fin N × β) R} (hA : IsBlockLowerTriangular A) :
    IsBlockLowerTriangular (-A) := fun i j a c hij ↦ by simp [hA i j a c hij]

/-- Difference of two block lower-triangular matrices is block lower-triangular. -/
theorem IsBlockLowerTriangular.sub {N : ℕ} {α β R : Type*} [SubNegZeroMonoid R]
    {A B : Matrix (Fin N × α) (Fin N × β) R}
    (hA : IsBlockLowerTriangular A) (hB : IsBlockLowerTriangular B) :
    IsBlockLowerTriangular (A - B) := fun i j a c hij ↦ by
  simp [hA i j a c hij, hB i j a c hij]

/-- Scalar multiple of a block lower-triangular matrix is block lower-triangular. -/
theorem IsBlockLowerTriangular.smul {N : ℕ} {α β R S : Type*} [Zero R] [SMulZeroClass S R]
    (s : S) {A : Matrix (Fin N × α) (Fin N × β) R} (hA : IsBlockLowerTriangular A) :
    IsBlockLowerTriangular (s • A) := fun i j a c hij ↦ by simp [hA i j a c hij]

/-- Product of two compatible block lower-triangular matrices is block lower-triangular. -/
theorem IsBlockLowerTriangular.mul {N : ℕ} {α β γ R : Type*} [Fintype β]
    [NonUnitalNonAssocSemiring R] {A : Matrix (Fin N × α) (Fin N × β) R}
    {B : Matrix (Fin N × β) (Fin N × γ) R}
    (hA : IsBlockLowerTriangular A) (hB : IsBlockLowerTriangular B) :
    IsBlockLowerTriangular (A * B) := by
  intro i j a c hij
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  by_cases hik : i < k
  · rw [hA i k a b hik, zero_mul]
  · rw [hB k j b c (lt_of_le_of_lt (not_lt.mp hik) hij), mul_zero]

/-- Entrywise image of a block lower-triangular matrix under a zero-preserving map is block
lower-triangular. -/
theorem IsBlockLowerTriangular.map {N : ℕ} {α β R S : Type*} [Zero R] [Zero S]
    {A : Matrix (Fin N × α) (Fin N × β) R} (hA : IsBlockLowerTriangular A)
    {f : R → S} (hf : f 0 = 0) :
    IsBlockLowerTriangular (A.map f) := fun i j a c hij ↦ by simp [hA i j a c hij, hf]

/-- Block-diagonal Kronecker matrix `(1 : Matrix (Fin N) (Fin N) R) ⊗ₖ P` is block
lower-triangular. -/
theorem isBlockLowerTriangular_one_kronecker {N : ℕ} {α β R : Type*} [MulZeroClass R] [One R]
    (P : Matrix α β R) :
    IsBlockLowerTriangular ((1 : Matrix (Fin N) (Fin N) R) ⊗ₖ P) := fun _ _ _ _ hij ↦ by
  simp [Matrix.one_apply_ne hij.ne]

end BlockLowerTriangular

/-! ### 2. Block Toeplitz and block lower-Toeplitz matrices -/

section BlockToeplitz

/-- A block matrix `A : Matrix (Fin N × α) (Fin N × β) R` is **block Toeplitz** if its blocks
depend only on `i - j` (`(i₁ : ℕ) + j₂ = i₂ + j₁ → A (i₁, a) (j₁, c) = A (i₂, a) (j₂, c)`). -/
def IsBlockToeplitz {N : ℕ} {α β R : Type*} (A : Matrix (Fin N × α) (Fin N × β) R) : Prop :=
  ∀ (i₁ j₁ i₂ j₂ : Fin N) (a : α) (c : β),
    (i₁ : ℕ) + (j₂ : ℕ) = (i₂ : ℕ) + (j₁ : ℕ) → A (i₁, a) (j₁, c) = A (i₂, a) (j₂, c)

theorem isBlockToeplitz_def {N : ℕ} {α β R : Type*} (A : Matrix (Fin N × α) (Fin N × β) R) :
    IsBlockToeplitz A ↔
      ∀ (i₁ j₁ i₂ j₂ : Fin N) (a : α) (c : β),
        (i₁ : ℕ) + (j₂ : ℕ) = (i₂ : ℕ) + (j₁ : ℕ) → A (i₁, a) (j₁, c) = A (i₂, a) (j₂, c) :=
  Iff.rfl

@[simp, grind =]
theorem isBlockToeplitz_iff {N : ℕ} {α β R : Type*} {A : Matrix (Fin N × α) (Fin N × β) R} :
    IsBlockToeplitz A ↔
      ∀ (i₁ j₁ i₂ j₂ : Fin N) (a : α) (c : β),
        (i₁ : ℕ) + (j₂ : ℕ) = (i₂ : ℕ) + (j₁ : ℕ) → A (i₁, a) (j₁, c) = A (i₂, a) (j₂, c) :=
  Iff.rfl

/-- Signed integer-difference equivalence `(j₁ : ℤ) - i₁ = j₂ - i₂` for `IsBlockToeplitz`. -/
theorem isBlockToeplitz_iff_int_sub {N : ℕ} {α β R : Type*}
    {A : Matrix (Fin N × α) (Fin N × β) R} :
    IsBlockToeplitz A ↔
      ∀ (i₁ j₁ i₂ j₂ : Fin N) (a : α) (c : β),
        (j₁ : ℤ) - (i₁ : ℤ) = (j₂ : ℤ) - (i₂ : ℤ) → A (i₁, a) (j₁, c) = A (i₂, a) (j₂, c) :=
  ⟨fun h i₁ j₁ i₂ j₂ a c heq ↦ h i₁ j₁ i₂ j₂ a c (by omega),
   fun h i₁ j₁ i₂ j₂ a c heq ↦ h i₁ j₁ i₂ j₂ a c (by omega)⟩

/-- For `j ≤ i`, a block Toeplitz entry `(i, a), (j, c)` reduces to the first block column
`A (i - j, a) (0, c)`. -/
theorem IsBlockToeplitz.apply_eq_firstCol {N : ℕ} [NeZero N] {α β R : Type*}
    {A : Matrix (Fin N × α) (Fin N × β) R} (hA : IsBlockToeplitz A)
    {i j : Fin N} (a : α) (c : β) (hij : (j : ℕ) ≤ i) :
    A (i, a) (j, c) = A (i - j, a) (0, c) :=
  hA i j (i - j) 0 a c (by rw [fin_val_sub_of_le hij]; simp; omega)

/-- For `i ≤ j`, a block Toeplitz entry `(i, a), (j, c)` reduces to the first block row
`A (0, a) (j - i, c)`. -/
theorem IsBlockToeplitz.apply_eq_firstRow {N : ℕ} [NeZero N] {α β R : Type*}
    {A : Matrix (Fin N × α) (Fin N × β) R} (hA : IsBlockToeplitz A)
    {i j : Fin N} (a : α) (c : β) (hij : (i : ℕ) ≤ j) :
    A (i, a) (j, c) = A (0, a) (j - i, c) :=
  hA i j 0 (j - i) a c (by rw [fin_val_sub_of_le hij]; simp; omega)

/-- Characterization of `IsBlockToeplitz` (`N ≠ 0`) via the `(·, 0)` first block column and
`(0, ·)` first block row. -/
theorem isBlockToeplitz_iff_firstCol_firstRow {N : ℕ} [NeZero N] {α β R : Type*}
    {A : Matrix (Fin N × α) (Fin N × β) R} :
    IsBlockToeplitz A ↔
      (∀ (i j : Fin N) (a : α) (c : β), (j : ℕ) ≤ i → A (i, a) (j, c) = A (i - j, a) (0, c)) ∧
      (∀ (i j : Fin N) (a : α) (c : β), (i : ℕ) ≤ j → A (i, a) (j, c) = A (0, a) (j - i, c)) := by
  refine ⟨fun hA ↦ ⟨fun _ _ a c hij ↦ hA.apply_eq_firstCol a c hij,
    fun _ _ a c hij ↦ hA.apply_eq_firstRow a c hij⟩, fun ⟨hcol, hrow⟩ i₁ j₁ i₂ j₂ a c heq ↦ ?_⟩
  rcases le_or_gt (j₁ : ℕ) i₁ with h1 | h1
  · have h2 : (j₂ : ℕ) ≤ i₂ := by omega
    rw [hcol i₁ j₁ a c h1, hcol i₂ j₂ a c h2, show i₁ - j₁ = i₂ - j₂ from Fin.ext (by
      rw [fin_val_sub_of_le h1, fin_val_sub_of_le h2]; omega)]
  · have h1' : (i₁ : ℕ) ≤ j₁ := h1.le
    have h2 : (i₂ : ℕ) ≤ j₂ := by omega
    rw [hrow i₁ j₁ a c h1', hrow i₂ j₂ a c h2, show j₁ - i₁ = j₂ - i₂ from Fin.ext (by
      rw [fin_val_sub_of_le h1', fin_val_sub_of_le h2]; omega)]

/-- The zero block matrix is block Toeplitz. -/
theorem isBlockToeplitz_zero {N : ℕ} {α β R : Type*} [Zero R] :
    IsBlockToeplitz (0 : Matrix (Fin N × α) (Fin N × β) R) :=
  fun _ _ _ _ _ _ _ ↦ rfl

/-- The identity block matrix is block Toeplitz. -/
theorem isBlockToeplitz_one {N : ℕ} {α R : Type*} [DecidableEq α] [Zero R] [One R] :
    IsBlockToeplitz (1 : Matrix (Fin N × α) (Fin N × α) R) := by
  intro i₁ j₁ i₂ j₂ a c heq
  have hiff : (i₁, a) = (j₁, c) ↔ (i₂, a) = (j₂, c) := by
    simp only [Prod.mk.injEq, Fin.ext_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩⟩
  simp only [Matrix.one_apply, hiff]

/-- Sum of two block Toeplitz matrices is block Toeplitz. -/
theorem IsBlockToeplitz.add {N : ℕ} {α β R : Type*} [Add R]
    {A B : Matrix (Fin N × α) (Fin N × β) R} (hA : IsBlockToeplitz A) (hB : IsBlockToeplitz B) :
    IsBlockToeplitz (A + B) := fun i₁ j₁ i₂ j₂ a c heq ↦ by
  simp [hA i₁ j₁ i₂ j₂ a c heq, hB i₁ j₁ i₂ j₂ a c heq]

/-- Negation of a block Toeplitz matrix is block Toeplitz. -/
theorem IsBlockToeplitz.neg {N : ℕ} {α β R : Type*} [Neg R]
    {A : Matrix (Fin N × α) (Fin N × β) R} (hA : IsBlockToeplitz A) :
    IsBlockToeplitz (-A) := fun i₁ j₁ i₂ j₂ a c heq ↦ by simp [hA i₁ j₁ i₂ j₂ a c heq]

/-- Difference of two block Toeplitz matrices is block Toeplitz. -/
theorem IsBlockToeplitz.sub {N : ℕ} {α β R : Type*} [Sub R]
    {A B : Matrix (Fin N × α) (Fin N × β) R} (hA : IsBlockToeplitz A) (hB : IsBlockToeplitz B) :
    IsBlockToeplitz (A - B) := fun i₁ j₁ i₂ j₂ a c heq ↦ by
  simp [hA i₁ j₁ i₂ j₂ a c heq, hB i₁ j₁ i₂ j₂ a c heq]

/-- Scalar multiple of a block Toeplitz matrix is block Toeplitz. -/
theorem IsBlockToeplitz.smul {N : ℕ} {α β R S : Type*} [SMul S R] (s : S)
    {A : Matrix (Fin N × α) (Fin N × β) R} (hA : IsBlockToeplitz A) :
    IsBlockToeplitz (s • A) := fun i₁ j₁ i₂ j₂ a c heq ↦ by simp [hA i₁ j₁ i₂ j₂ a c heq]

/-- Transpose of a block Toeplitz matrix is block Toeplitz. -/
theorem IsBlockToeplitz.transpose {N : ℕ} {α β R : Type*}
    {A : Matrix (Fin N × α) (Fin N × β) R} (hA : IsBlockToeplitz A) :
    IsBlockToeplitz Aᵀ := fun i₁ j₁ i₂ j₂ a c heq ↦ hA j₁ i₁ j₂ i₂ c a (by omega)

theorem isBlockToeplitz_transpose_iff {N : ℕ} {α β R : Type*}
    {A : Matrix (Fin N × α) (Fin N × β) R} : IsBlockToeplitz Aᵀ ↔ IsBlockToeplitz A :=
  ⟨fun h ↦ by simpa using h.transpose, IsBlockToeplitz.transpose⟩

/-- Conjugate transpose of a block Toeplitz matrix is block Toeplitz. -/
theorem IsBlockToeplitz.conjTranspose {N : ℕ} {α β R : Type*} [Star R]
    {A : Matrix (Fin N × α) (Fin N × β) R} (hA : IsBlockToeplitz A) :
    IsBlockToeplitz Aᴴ := fun i₁ j₁ i₂ j₂ a c heq ↦ by
  simp [Matrix.conjTranspose_apply, hA j₁ i₁ j₂ i₂ c a (by omega)]

theorem isBlockToeplitz_conjTranspose_iff {N : ℕ} {α β R : Type*} [InvolutiveStar R]
    {A : Matrix (Fin N × α) (Fin N × β) R} : IsBlockToeplitz Aᴴ ↔ IsBlockToeplitz A :=
  ⟨fun h ↦ by simpa using h.conjTranspose, IsBlockToeplitz.conjTranspose⟩

/-- Entrywise image of a block Toeplitz matrix under an arbitrary function `f` is block Toeplitz. -/
theorem IsBlockToeplitz.map {N : ℕ} {α β R S : Type*}
    {A : Matrix (Fin N × α) (Fin N × β) R} (hA : IsBlockToeplitz A) (f : R → S) :
    IsBlockToeplitz (A.map f) := fun i₁ j₁ i₂ j₂ a c heq ↦ by simp [hA i₁ j₁ i₂ j₂ a c heq]

/-- Block-diagonal Kronecker matrix `(1 : Matrix (Fin N) (Fin N) R) ⊗ₖ P` is block Toeplitz. -/
theorem isBlockToeplitz_one_kronecker {N : ℕ} {α β R : Type*} [MulZeroClass R] [One R]
    (P : Matrix α β R) :
    IsBlockToeplitz ((1 : Matrix (Fin N) (Fin N) R) ⊗ₖ P) := by
  intro i₁ j₁ i₂ j₂ _ _ heq
  have hiff : i₁ = j₁ ↔ i₂ = j₂ := by simp only [Fin.ext_iff]; omega
  by_cases h1 : i₁ = j₁
  · have h2 : i₂ = j₂ := hiff.mp h1; subst h1 h2; simp
  · simp [Matrix.one_apply_ne h1, Matrix.one_apply_ne fun h ↦ h1 (hiff.mpr h)]

private theorem one_kronecker_mul_apply {N : ℕ} {α β γ R : Type*} [Fintype α] [Semiring R]
    (P : Matrix γ α R) (A : Matrix (Fin N × α) (Fin N × β) R)
    (i : Fin N) (g : γ) (j : Fin N) (b : β) :
    (((1 : Matrix (Fin N) (Fin N) R) ⊗ₖ P) * A) (i, g) (j, b) =
      ∑ a : α, P g a * A (i, a) (j, b) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [Matrix.one_apply_ne hk.symm]
  · exact fun hm ↦ absurd (Finset.mem_univ i) hm

theorem mul_one_kronecker_apply {N : ℕ} {α β γ R : Type*} [Fintype β] [Semiring R]
    (A : Matrix (Fin N × α) (Fin N × β) R) (Q : Matrix β γ R)
    (i : Fin N) (a : α) (j : Fin N) (g : γ) :
    (A * ((1 : Matrix (Fin N) (Fin N) R) ⊗ₖ Q)) (i, a) (j, g) =
      ∑ b : β, A (i, a) (j, b) * Q b g := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [Matrix.one_apply_ne hk]
  · exact fun hm ↦ absurd (Finset.mem_univ j) hm

/-- Left multiplication by `1 ⊗ₖ P` preserves block lower-triangularity. -/
theorem IsBlockLowerTriangular.one_kronecker_mul {N : ℕ} {α β γ R : Type*} [Fintype α]
    [Semiring R] (P : Matrix γ α R) {A : Matrix (Fin N × α) (Fin N × β) R}
    (hA : IsBlockLowerTriangular A) :
    IsBlockLowerTriangular (((1 : Matrix (Fin N) (Fin N) R) ⊗ₖ P) * A) :=
  (isBlockLowerTriangular_one_kronecker P).mul hA

/-- Right multiplication by `1 ⊗ₖ Q` preserves block lower-triangularity. -/
theorem IsBlockLowerTriangular.mul_one_kronecker {N : ℕ} {α β γ R : Type*} [Fintype β]
    [Semiring R] {A : Matrix (Fin N × α) (Fin N × β) R}
    (hA : IsBlockLowerTriangular A) (Q : Matrix β γ R) :
    IsBlockLowerTriangular (A * ((1 : Matrix (Fin N) (Fin N) R) ⊗ₖ Q)) :=
  hA.mul (isBlockLowerTriangular_one_kronecker Q)

/-- Left multiplication by `1 ⊗ₖ P` preserves the block Toeplitz property. -/
theorem IsBlockToeplitz.one_kronecker_mul {N : ℕ} {α β γ R : Type*} [Fintype α] [Semiring R]
    (P : Matrix γ α R) {A : Matrix (Fin N × α) (Fin N × β) R} (hA : IsBlockToeplitz A) :
    IsBlockToeplitz (((1 : Matrix (Fin N) (Fin N) R) ⊗ₖ P) * A) := by
  intro i₁ j₁ i₂ j₂ g b heq
  rw [one_kronecker_mul_apply, one_kronecker_mul_apply]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [hA i₁ j₁ i₂ j₂ a b heq]

/-- Right multiplication by `1 ⊗ₖ Q` preserves the block Toeplitz property. -/
theorem IsBlockToeplitz.mul_one_kronecker {N : ℕ} {α β γ R : Type*} [Fintype β] [Semiring R]
    {A : Matrix (Fin N × α) (Fin N × β) R} (hA : IsBlockToeplitz A) (Q : Matrix β γ R) :
    IsBlockToeplitz (A * ((1 : Matrix (Fin N) (Fin N) R) ⊗ₖ Q)) := by
  intro i₁ j₁ i₂ j₂ a g heq
  rw [mul_one_kronecker_apply, mul_one_kronecker_apply]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [hA i₁ j₁ i₂ j₂ a b heq]

/-- The product of two block lower-triangular block Toeplitz matrices is again block Toeplitz. -/
theorem IsBlockToeplitz.mul_of_isBlockLowerTriangular {N : ℕ} {α β γ R : Type*} [Fintype β]
    [NonUnitalNonAssocSemiring R] {A : Matrix (Fin N × α) (Fin N × β) R}
    {B : Matrix (Fin N × β) (Fin N × γ) R}
    (hAT : IsBlockToeplitz A) (hAL : IsBlockLowerTriangular A)
    (hBT : IsBlockToeplitz B) (hBL : IsBlockLowerTriangular B) :
    IsBlockToeplitz (A * B) := by
  intro i₁ j₁ i₂ j₂ a c heq
  rcases lt_or_ge i₁ j₁ with hlt | hle
  · rw [hAL.mul hBL i₁ j₁ a c hlt, hAL.mul hBL i₂ j₂ a c (Fin.lt_def.mpr (by omega))]
  · have hsum (i j : Fin N) :
        (A * B) (i, a) (j, c) =
          ∑ k ∈ Finset.Icc j i, ∑ b : β, A (i, a) (k, b) * B (k, b) (j, c) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rcases hk with hkj | hik
      · rw [hBL k j b c hkj, mul_zero]
      · rw [hAL i k a b hik, zero_mul]
    rw [hsum i₁ j₁, hsum i₂ j₂]
    refine Finset.sum_bij (fun k hk ↦ ⟨(k : ℕ) - j₁ + j₂, by
      have hi₂ := i₂.isLt; simp only [Finset.mem_Icc, Fin.le_def] at hk; omega⟩)
      ?_ ?_ ?_ fun k hk ↦ ?_
    · intro k hk; simp only [Finset.mem_Icc, Fin.le_def] at hk ⊢; exact ⟨by omega, by omega⟩
    · intro k₁ hk₁ k₂ hk₂ hkd
      simp only [Finset.mem_Icc, Fin.le_def] at hk₁ hk₂
      exact Fin.ext (by have hval := congrArg (Fin.val : Fin N → ℕ) hkd; simp at hval; omega)
    · intro k₂ hk₂; simp only [Finset.mem_Icc, Fin.le_def] at hk₂
      refine ⟨⟨(k₂ : ℕ) - j₂ + j₁, by have := i₁.isLt; omega⟩, ?_, Fin.ext (by simp; omega)⟩
      simp only [Finset.mem_Icc, Fin.le_def]; exact ⟨by omega, by omega⟩
    · simp only [Finset.mem_Icc, Fin.le_def] at hk
      have hk1 : (j₁ : ℕ) ≤ k := hk.1
      have hk2 : (k : ℕ) ≤ i₁ := hk.2
      have hji1 : (j₁ : ℕ) ≤ i₁ := Fin.le_def.mp hle
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have h1 := hAT i₁ k i₂ ⟨(k : ℕ) - j₁ + j₂, by have := i₂.isLt; omega⟩ a b (by simp; omega)
      have h2 := hBT k j₁ ⟨(k : ℕ) - j₁ + j₂, by have := i₂.isLt; omega⟩
        j₂ b c (by simp; omega)
      rw [h1, h2]

/-- Construct a `Fin N`-block Toeplitz matrix from lower blocks `c` and strictly upper
blocks `r`. -/
def blockToeplitz {N : ℕ} {α β R : Type*} (c r : Fin N → Matrix α β R) :
    Matrix (Fin N × α) (Fin N × β) R :=
  Matrix.of fun p q ↦ if (q.1 : ℕ) ≤ p.1 then c (p.1 - q.1) p.2 q.2 else r (q.1 - p.1) p.2 q.2

theorem blockToeplitz_def {N : ℕ} {α β R : Type*} (c r : Fin N → Matrix α β R) :
    blockToeplitz c r = Matrix.of fun p q ↦
      if (q.1 : ℕ) ≤ p.1 then c (p.1 - q.1) p.2 q.2 else r (q.1 - p.1) p.2 q.2 := rfl

@[simp, grind =]
theorem blockToeplitz_apply {N : ℕ} {α β R : Type*} (c r : Fin N → Matrix α β R)
    (i j : Fin N) (a : α) (b : β) :
    blockToeplitz c r (i, a) (j, b) = if (j : ℕ) ≤ i then c (i - j) a b else r (j - i) a b :=
  rfl

/-- Zero-th block column of `blockToeplitz c r` recovers `c`. -/
theorem blockToeplitz_firstCol {N : ℕ} [NeZero N] {α β R : Type*} (c r : Fin N → Matrix α β R)
    (i : Fin N) (a : α) (b : β) : blockToeplitz c r (i, a) (0, b) = c i a b := by simp

/-- Strictly upper blocks of the zero-th block row of `blockToeplitz c r` recover `r`. -/
theorem blockToeplitz_firstRow {N : ℕ} [NeZero N] {α β R : Type*} (c r : Fin N → Matrix α β R)
    {j : Fin N} (hj : 0 < (j : ℕ)) (a : α) (b : β) :
    blockToeplitz c r (0, a) (j, b) = r j a b := by
  rw [blockToeplitz_apply]
  split_ifs with h
  · exfalso; rw [Fin.val_zero] at h; omega
  · simp

/-- Any `blockToeplitz c r` matrix satisfies `IsBlockToeplitz`. -/
theorem isBlockToeplitz_blockToeplitz {N : ℕ} {α β R : Type*} (c r : Fin N → Matrix α β R) :
    IsBlockToeplitz (blockToeplitz c r) := by
  intro i₁ j₁ i₂ j₂ a b heq
  rw [blockToeplitz_apply, blockToeplitz_apply]
  rcases le_or_gt (j₁ : ℕ) i₁ with h1 | h1
  · have h2 : (j₂ : ℕ) ≤ i₂ := by omega
    simp [h1, h2, show i₁ - j₁ = i₂ - j₂ from Fin.ext (by
      rw [fin_val_sub_of_le h1, fin_val_sub_of_le h2]; omega)]
  · have h2 : (i₂ : ℕ) < j₂ := by omega
    simp [not_le.mpr h1, not_le.mpr h2, show j₁ - i₁ = j₂ - i₂ from Fin.ext (by
      rw [fin_val_sub_of_le h1.le, fin_val_sub_of_le h2.le]; omega)]

/-- Any `N ≠ 0` block Toeplitz matrix equals `blockToeplitz` built from its first column and
first row. -/
theorem eq_blockToeplitz_of_isBlockToeplitz {N : ℕ} [NeZero N] {α β R : Type*}
    {A : Matrix (Fin N × α) (Fin N × β) R} (hA : IsBlockToeplitz A) :
    A = blockToeplitz (fun k ↦ Matrix.of fun a b ↦ A (k, a) (0, b))
      (fun k ↦ Matrix.of fun a b ↦ A (0, a) (k, b)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [blockToeplitz_apply]
  split_ifs with h
  · exact hA.apply_eq_firstCol a b h
  · exact hA.apply_eq_firstRow a b (le_of_not_ge h)

/-- Characterization of `IsBlockToeplitz` as existence of generators `c, r` with
`A = blockToeplitz c r`. -/
theorem isBlockToeplitz_iff_exists_blockToeplitz {N : ℕ} {α β R : Type*}
    {A : Matrix (Fin N × α) (Fin N × β) R} :
    IsBlockToeplitz A ↔ ∃ c r : Fin N → Matrix α β R, A = blockToeplitz c r := by
  refine ⟨fun hA ↦ ?_, fun ⟨c, r, h⟩ ↦ h ▸ isBlockToeplitz_blockToeplitz c r⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨Fin.elim0, Fin.elim0, by ext ⟨i, _⟩; exact i.elim0⟩
  · have : NeZero N := ⟨hN.ne'⟩; exact ⟨_, _, eq_blockToeplitz_of_isBlockToeplitz hA⟩

/-- Construct a block lower-triangular Toeplitz matrix from its impulse-response blocks
`h : Fin N → Matrix α β R`. -/
def blockLowerToeplitz {N : ℕ} {α β R : Type*} [Zero R] (h : Fin N → Matrix α β R) :
    Matrix (Fin N × α) (Fin N × β) R :=
  Matrix.of fun p q ↦ if (q.1 : ℕ) ≤ p.1 then h (p.1 - q.1) p.2 q.2 else 0

theorem blockLowerToeplitz_def {N : ℕ} {α β R : Type*} [Zero R] (h : Fin N → Matrix α β R) :
    blockLowerToeplitz h =
      Matrix.of fun p q ↦ if (q.1 : ℕ) ≤ p.1 then h (p.1 - q.1) p.2 q.2 else 0 := rfl

@[simp, grind =]
theorem blockLowerToeplitz_apply {N : ℕ} {α β R : Type*} [Zero R] (h : Fin N → Matrix α β R)
    (i j : Fin N) (a : α) (b : β) :
    blockLowerToeplitz h (i, a) (j, b) = if (j : ℕ) ≤ i then h (i - j) a b else 0 := rfl

/-- `blockLowerToeplitz h` coincides with `blockToeplitz h 0`. -/
theorem blockLowerToeplitz_eq_blockToeplitz_zero {N : ℕ} {α β R : Type*} [Zero R]
    (h : Fin N → Matrix α β R) : blockLowerToeplitz h = blockToeplitz h 0 := by
  ext ⟨i, a⟩ ⟨j, b⟩; rfl

/-- Every `blockLowerToeplitz h` matrix is block Toeplitz. -/
theorem isBlockToeplitz_blockLowerToeplitz {N : ℕ} {α β R : Type*} [Zero R]
    (h : Fin N → Matrix α β R) : IsBlockToeplitz (blockLowerToeplitz h) := by
  rw [blockLowerToeplitz_eq_blockToeplitz_zero]; exact isBlockToeplitz_blockToeplitz h 0

/-- Every `blockLowerToeplitz h` matrix is block lower-triangular. -/
theorem isBlockLowerTriangular_blockLowerToeplitz {N : ℕ} {α β R : Type*} [Zero R]
    (h : Fin N → Matrix α β R) : IsBlockLowerTriangular (blockLowerToeplitz h) :=
  fun i j a b hij ↦ by simp [blockLowerToeplitz_apply, not_le.mpr hij]

/-- `blockLowerToeplitz` is injective on `Fin N → Matrix α β R` for `N ≠ 0`. -/
theorem blockLowerToeplitz_injective {N : ℕ} [NeZero N] {α β R : Type*} [Zero R] :
    Function.Injective (blockLowerToeplitz : (Fin N → Matrix α β R) → _) := by
  intro g h hgh; ext k a b
  simpa [blockLowerToeplitz_apply] using congrFun (congrFun hgh (k, a)) (0, b)

@[simp]
theorem blockLowerToeplitz_inj {N : ℕ} [NeZero N] {α β R : Type*} [Zero R]
    {g h : Fin N → Matrix α β R} : blockLowerToeplitz g = blockLowerToeplitz h ↔ g = h :=
  blockLowerToeplitz_injective.eq_iff

/-- Any `N ≠ 0` block lower-triangular Toeplitz matrix equals `blockLowerToeplitz` of its first
block column. -/
theorem eq_blockLowerToeplitz_of_isBlockToeplitz_of_isBlockLowerTriangular {N : ℕ} [NeZero N]
    {α β R : Type*} [Zero R] {A : Matrix (Fin N × α) (Fin N × β) R}
    (hT : IsBlockToeplitz A) (hL : IsBlockLowerTriangular A) :
    A = blockLowerToeplitz (fun k ↦ Matrix.of fun a b ↦ A (k, a) (0, b)) := by
  ext ⟨i, a⟩ ⟨j, b⟩; rw [blockLowerToeplitz_apply]
  split_ifs with h
  · exact hT.apply_eq_firstCol a b h
  · exact hL i j a b (not_le.mp h)

/-- Characterization of simultaneous block Toeplitz and block lower-triangular matrices as
`∃ h, A = blockLowerToeplitz h`. -/
theorem isBlockToeplitz_and_isBlockLowerTriangular_iff_exists_blockLowerToeplitz {N : ℕ}
    {α β R : Type*} [Zero R] {A : Matrix (Fin N × α) (Fin N × β) R} :
    IsBlockToeplitz A ∧ IsBlockLowerTriangular A ↔
      ∃ h : Fin N → Matrix α β R, A = blockLowerToeplitz h := by
  refine ⟨fun ⟨hT, hL⟩ ↦ ?_, fun ⟨h, hA⟩ ↦
    hA ▸ ⟨isBlockToeplitz_blockLowerToeplitz h, isBlockLowerTriangular_blockLowerToeplitz h⟩⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨Fin.elim0, by ext ⟨i, _⟩; exact i.elim0⟩
  · have : NeZero N := ⟨hN.ne'⟩
    exact ⟨_, eq_blockLowerToeplitz_of_isBlockToeplitz_of_isBlockLowerTriangular hT hL⟩

@[simp]
theorem blockLowerToeplitz_zero {N : ℕ} {α β R : Type*} [Zero R] :
    blockLowerToeplitz (0 : Fin N → Matrix α β R) = 0 := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp [blockLowerToeplitz_apply]

/-- Additivity of `blockLowerToeplitz`. -/
theorem blockLowerToeplitz_add {N : ℕ} {α β R : Type*} [AddZeroClass R]
    (g h : Fin N → Matrix α β R) :
    blockLowerToeplitz (g + h) = blockLowerToeplitz g + blockLowerToeplitz h := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp only [blockLowerToeplitz_apply, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> simp

/-- Scalar-multiplication compatibility of `blockLowerToeplitz`. -/
theorem blockLowerToeplitz_smul {N : ℕ} {α β R S : Type*} [Zero R] [SMulZeroClass S R]
    (s : S) (h : Fin N → Matrix α β R) :
    blockLowerToeplitz (s • h) = s • blockLowerToeplitz h := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp only [blockLowerToeplitz_apply, Matrix.smul_apply, Pi.smul_apply]
  split_ifs <;> simp

/-- Negation compatibility of `blockLowerToeplitz`. -/
theorem blockLowerToeplitz_neg {N : ℕ} {α β R : Type*} [NegZeroClass R]
    (h : Fin N → Matrix α β R) :
    blockLowerToeplitz (-h) = -blockLowerToeplitz h := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp only [blockLowerToeplitz_apply, Matrix.neg_apply, Pi.neg_apply]
  split_ifs <;> simp

/-- Subtraction compatibility of `blockLowerToeplitz`. -/
theorem blockLowerToeplitz_sub {N : ℕ} {α β R : Type*} [SubNegZeroMonoid R]
    (g h : Fin N → Matrix α β R) :
    blockLowerToeplitz (g - h) = blockLowerToeplitz g - blockLowerToeplitz h := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp only [blockLowerToeplitz_apply, Matrix.sub_apply, Pi.sub_apply]
  split_ifs <;> simp

/-- Entrywise map compatibility of `blockLowerToeplitz` for zero-preserving maps. -/
theorem map_blockLowerToeplitz {N : ℕ} {α β R S : Type*} [Zero R] [Zero S]
    (h : Fin N → Matrix α β R) {f : R → S} (hf : f 0 = 0) :
    (blockLowerToeplitz h).map f = blockLowerToeplitz (fun k ↦ (h k).map f) := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp only [Matrix.map_apply, blockLowerToeplitz_apply]
  split_ifs <;> simp [hf]

/-- Causal block-convolution action of `blockLowerToeplitz h` on a block vector `x`. -/
theorem blockLowerToeplitz_mulVec {N : ℕ} {α β R : Type*} [Fintype β]
    [NonUnitalNonAssocSemiring R] (h : Fin N → Matrix α β R) (x : Fin N × β → R)
    (i : Fin N) (a : α) :
    (blockLowerToeplitz h *ᵥ x) (i, a) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) ≤ i),
        (h (i - j) *ᵥ fun b ↦ x (j, b)) a := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hij
  · simp [Matrix.mulVec, dotProduct, blockLowerToeplitz_apply, hij]
  · simp [blockLowerToeplitz_apply, hij]

end BlockToeplitz

/-! ### 3. Block circulant matrices -/

section BlockCirculant

/-- Construct a `Fin N`-block circulant matrix from its `0`-th block column `B`. -/
def blockCirculant {N : ℕ} {α β R : Type*} (B : Fin N → Matrix α β R) :
    Matrix (Fin N × α) (Fin N × β) R :=
  Matrix.of fun p q ↦ B (p.1 - q.1) p.2 q.2

theorem blockCirculant_def {N : ℕ} {α β R : Type*} (B : Fin N → Matrix α β R) :
    blockCirculant B = Matrix.of fun p q ↦ B (p.1 - q.1) p.2 q.2 := rfl

@[simp, grind =]
theorem blockCirculant_apply {N : ℕ} {α β R : Type*} (B : Fin N → Matrix α β R)
    (i j : Fin N) (a : α) (c : β) : blockCirculant B (i, a) (j, c) = B (i - j) a c := rfl

/-- Zero-th block column of `blockCirculant B` equals `B`. -/
theorem blockCirculant_col_zero {N : ℕ} [NeZero N] {α β R : Type*}
    (B : Fin N → Matrix α β R) (i : Fin N) (a : α) (c : β) :
    blockCirculant B (i, a) (0, c) = B i a c := by simp

/-- `blockCirculant` is injective on `Fin N → Matrix α β R` for `N ≠ 0`. -/
theorem blockCirculant_injective {N : ℕ} [NeZero N] {α β R : Type*} :
    Function.Injective (blockCirculant : (Fin N → Matrix α β R) → _) := by
  intro B C hBC; ext k a c
  simpa [blockCirculant_apply] using congrFun (congrFun hBC (k, a)) (0, c)

@[simp]
theorem blockCirculant_inj {N : ℕ} [NeZero N] {α β R : Type*} {B C : Fin N → Matrix α β R} :
    blockCirculant B = blockCirculant C ↔ B = C := blockCirculant_injective.eq_iff

/-- Every `blockCirculant B` matrix satisfies `IsBlockCirculant`. -/
theorem isBlockCirculant_blockCirculant {N : ℕ} {α β R : Type*} (B : Fin N → Matrix α β R) :
    IsBlockCirculant (blockCirculant B) := by
  rw [isBlockCirculant_iff]; intro i j k a c
  simp only [blockCirculant_apply, fin_add_sub_add_right]

/-- Any `N ≠ 0` block circulant matrix equals `blockCirculant` of its zero-th block column. -/
theorem eq_blockCirculant_of_isBlockCirculant {N : ℕ} [NeZero N] {α β R : Type*}
    {A : Matrix (Fin N × α) (Fin N × β) R} (hA : IsBlockCirculant A) :
    A = blockCirculant (fun k ↦ Matrix.of fun a c ↦ A (k, a) (0, c)) := by
  ext ⟨i, a⟩ ⟨j, c⟩; rw [blockCirculant_apply]; exact (isBlockCirculant_iff_sub.mp hA) i j a c

/-- Characterization of `IsBlockCirculant` (`N ≠ 0`) as existence of a generating block tuple
`B` with `A = blockCirculant B`. -/
theorem isBlockCirculant_iff_eq_blockCirculant {N : ℕ} [NeZero N] {α β R : Type*}
    {A : Matrix (Fin N × α) (Fin N × β) R} :
    IsBlockCirculant A ↔ ∃ B : Fin N → Matrix α β R, A = blockCirculant B :=
  ⟨fun hA ↦ ⟨_, eq_blockCirculant_of_isBlockCirculant hA⟩,
   fun ⟨B, h⟩ ↦ h ▸ isBlockCirculant_blockCirculant B⟩

/-- Transpose of `blockCirculant B` is `blockCirculant` of reversed-index transposed blocks. -/
@[simp]
theorem transpose_blockCirculant {N : ℕ} {α β R : Type*} (B : Fin N → Matrix α β R) :
    (blockCirculant B)ᵀ = blockCirculant (fun k ↦ (B (-k))ᵀ) := by
  ext ⟨i, a⟩ ⟨j, c⟩; simp [blockCirculant_apply, fin_neg_sub]

/-- Conjugate transpose of `blockCirculant B` is `blockCirculant` of reversed-index conjugate
transposed blocks. -/
@[simp]
theorem conjTranspose_blockCirculant {N : ℕ} {α β R : Type*} [Star R]
    (B : Fin N → Matrix α β R) :
    (blockCirculant B)ᴴ = blockCirculant (fun k ↦ (B (-k))ᴴ) := by
  ext ⟨i, a⟩ ⟨j, c⟩; simp [blockCirculant_apply, fin_neg_sub]

@[simp]
theorem blockCirculant_zero {N : ℕ} {α β R : Type*} [Zero R] :
    blockCirculant (0 : Fin N → Matrix α β R) = 0 := by ext ⟨i, a⟩ ⟨j, c⟩; rfl

/-- `blockCirculant` applied to a unit impulse at `0` recovers the identity matrix. -/
theorem blockCirculant_one {N : ℕ} [NeZero N] {α R : Type*} [DecidableEq α] [Zero R] [One R] :
    blockCirculant (Pi.single (0 : Fin N) (1 : Matrix α α R)) = 1 := by
  ext ⟨i, a⟩ ⟨j, c⟩
  simp only [blockCirculant_apply, Pi.single_apply, sub_eq_zero, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : i = j
  · subst h1; by_cases h2 : a = c <;> simp [h2, Matrix.one_apply]
  · simp [h1]

/-- Additivity of `blockCirculant`. -/
theorem blockCirculant_add {N : ℕ} {α β R : Type*} [Add R] (B C : Fin N → Matrix α β R) :
    blockCirculant (B + C) = blockCirculant B + blockCirculant C := rfl

/-- Negation compatibility of `blockCirculant`. -/
theorem blockCirculant_neg {N : ℕ} {α β R : Type*} [Neg R] (B : Fin N → Matrix α β R) :
    blockCirculant (-B) = -blockCirculant B := rfl

/-- Subtraction compatibility of `blockCirculant`. -/
theorem blockCirculant_sub {N : ℕ} {α β R : Type*} [Sub R] (B C : Fin N → Matrix α β R) :
    blockCirculant (B - C) = blockCirculant B - blockCirculant C := rfl

/-- Scalar-multiplication compatibility of `blockCirculant`. -/
theorem blockCirculant_smul {N : ℕ} {α β R S : Type*} [SMul S R]
    (s : S) (B : Fin N → Matrix α β R) :
    blockCirculant (s • B) = s • blockCirculant B := rfl

/-- Entrywise map compatibility of `blockCirculant`. -/
theorem map_blockCirculant {N : ℕ} {α β R S : Type*} (B : Fin N → Matrix α β R) (f : R → S) :
    (blockCirculant B).map f = blockCirculant (fun k ↦ (B k).map f) := rfl

/-- Multiplication of two block circulant matrices computes circular matrix convolution. -/
theorem blockCirculant_mul {N : ℕ} {α β γ R : Type*} [Fintype β] [NonUnitalNonAssocSemiring R]
    (B : Fin N → Matrix α β R) (C : Fin N → Matrix β γ R) :
    blockCirculant B * blockCirculant C =
      blockCirculant (fun m ↦ ∑ d : Fin N, B (m - d) * C d) := by
  ext ⟨i, a⟩ ⟨j, c⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact i.elim0
  · have : NeZero N := ⟨hN.ne'⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, blockCirculant_apply, Matrix.sum_apply]
    refine (Fintype.sum_equiv (Equiv.addRight j) _ _ fun d ↦ ?_).symm
    simp [Matrix.mul_apply, blockCirculant_apply, sub_add_eq_sub_sub_swap]

end BlockCirculant

/-! ### 4. Rectangular `2N × 2N` block-circulant embedding -/

section BlockToeplitzEmbed

/-- The `2N` blocks defining `blockToeplitzEmbed T` from the first column and row of `T`. -/
def blockToeplitzEmbedBlocks {N : ℕ} {α β R : Type*} [Zero R]
    (T : Matrix (Fin N × α) (Fin N × β) R) (k : Fin (2 * N)) : Matrix α β R :=
  if hk : (k : ℕ) < N then
    Matrix.of fun a c ↦ T (⟨k, hk⟩, a) (⟨0, Nat.zero_lt_of_lt hk⟩, c)
  else if hk' : N < (k : ℕ) then
    Matrix.of fun a c ↦
      T (⟨0, by have := k.isLt; omega⟩, a) (⟨2 * N - k, by have := k.isLt; omega⟩, c)
  else 0

theorem blockToeplitzEmbedBlocks_def {N : ℕ} {α β R : Type*} [Zero R]
    (T : Matrix (Fin N × α) (Fin N × β) R) (k : Fin (2 * N)) :
    blockToeplitzEmbedBlocks T k =
      if hk : (k : ℕ) < N then
        Matrix.of fun a c ↦ T (⟨k, hk⟩, a) (⟨0, Nat.zero_lt_of_lt hk⟩, c)
      else if hk' : N < (k : ℕ) then
        Matrix.of fun a c ↦
          T (⟨0, by have := k.isLt; omega⟩, a) (⟨2 * N - k, by have := k.isLt; omega⟩, c)
      else 0 := rfl

@[simp, grind =]
theorem blockToeplitzEmbedBlocks_of_lt {N : ℕ} {α β R : Type*} [Zero R]
    (T : Matrix (Fin N × α) (Fin N × β) R) {k : Fin (2 * N)} (hk : (k : ℕ) < N) :
    blockToeplitzEmbedBlocks T k =
      Matrix.of fun a c ↦ T (⟨k, hk⟩, a) (⟨0, Nat.zero_lt_of_lt hk⟩, c) := by
  rw [blockToeplitzEmbedBlocks_def]; split_ifs; rfl

@[simp, grind =]
theorem blockToeplitzEmbedBlocks_of_eq {N : ℕ} {α β R : Type*} [Zero R]
    (T : Matrix (Fin N × α) (Fin N × β) R) {k : Fin (2 * N)} (hk : (k : ℕ) = N) :
    blockToeplitzEmbedBlocks T k = 0 := by
  rw [blockToeplitzEmbedBlocks_def]; split_ifs <;> first | omega | rfl

@[simp, grind =]
theorem blockToeplitzEmbedBlocks_of_gt {N : ℕ} {α β R : Type*} [Zero R]
    (T : Matrix (Fin N × α) (Fin N × β) R) {k : Fin (2 * N)} (hk : N < (k : ℕ)) :
    blockToeplitzEmbedBlocks T k =
      Matrix.of fun a c ↦
        T (⟨0, by have := k.isLt; omega⟩, a) (⟨2 * N - k, by have := k.isLt; omega⟩, c) := by
  rw [blockToeplitzEmbedBlocks_def]; split_ifs <;> first | omega | rfl

private lemma blockToeplitzEmbedBlocks_neg {N : ℕ} {α β R : Type*} [Zero R]
    (T : Matrix (Fin N × α) (Fin N × β) R) (k : Fin (2 * N)) (c : β) (a : α) :
    blockToeplitzEmbedBlocks T (-k) a c = blockToeplitzEmbedBlocks Tᵀ k c a := by
  have hk_isLt := k.isLt
  have h2N : 0 < 2 * N := Nat.zero_lt_of_lt hk_isLt
  have : NeZero (2 * N) := ⟨h2N.ne'⟩
  rcases lt_trichotomy (k : ℕ) N with hlt | heq | hgt
  · by_cases hk0 : (k : ℕ) = 0
    · have hnegz : ((-k : Fin (2 * N)) : ℕ) = 0 := by rw [Fin.val_neg' k, hk0]; simp
      rw [blockToeplitzEmbedBlocks_of_lt T (by omega), blockToeplitzEmbedBlocks_of_lt Tᵀ hlt]
      simp [hk0, hnegz]
    · have hnk : ((-k : Fin (2 * N)) : ℕ) = 2 * N - k := by
        rw [Fin.val_neg' k, Nat.mod_eq_of_lt (by omega)]
      rw [blockToeplitzEmbedBlocks_of_gt T (by omega), blockToeplitzEmbedBlocks_of_lt Tᵀ hlt]
      simp [hnk, show 2 * N - (2 * N - (k : ℕ)) = (k : ℕ) by omega]
  · have hnk : ((-k : Fin (2 * N)) : ℕ) = N := by
      rw [Fin.val_neg' k, heq, show 2 * N - N = N by omega, Nat.mod_eq_of_lt (by omega)]
    rw [blockToeplitzEmbedBlocks_of_eq T hnk, blockToeplitzEmbedBlocks_of_eq Tᵀ heq]; rfl
  · have hnk : ((-k : Fin (2 * N)) : ℕ) = 2 * N - k := by
      rw [Fin.val_neg' k, Nat.mod_eq_of_lt (by omega)]
    rw [blockToeplitzEmbedBlocks_of_lt T (by omega), blockToeplitzEmbedBlocks_of_gt Tᵀ hgt]
    simp [hnk]

/-- Entrywise map functoriality of `blockToeplitzEmbedBlocks` for zero-preserving maps. -/
theorem blockToeplitzEmbedBlocks_map {N : ℕ} {α β R S : Type*} [Zero R] [Zero S]
    (T : Matrix (Fin N × α) (Fin N × β) R) {f : R → S} (hf : f 0 = 0) :
    (fun k ↦ (blockToeplitzEmbedBlocks T k).map f) = blockToeplitzEmbedBlocks (T.map f) := by
  ext k a c
  rw [Matrix.map_apply, blockToeplitzEmbedBlocks_def, blockToeplitzEmbedBlocks_def]
  split_ifs <;> simp [hf]

/-- Rectangular `2N × 2N` block-circulant embedding of `T : Matrix (Fin N × α) (Fin N × β) R`. -/
def blockToeplitzEmbed {N : ℕ} {α β R : Type*} [Zero R]
    (T : Matrix (Fin N × α) (Fin N × β) R) : Matrix (Fin (2 * N) × α) (Fin (2 * N) × β) R :=
  blockCirculant (blockToeplitzEmbedBlocks T)

theorem blockToeplitzEmbed_def {N : ℕ} {α β R : Type*} [Zero R]
    (T : Matrix (Fin N × α) (Fin N × β) R) :
    blockToeplitzEmbed T = blockCirculant (blockToeplitzEmbedBlocks T) := rfl

@[simp, grind =]
theorem blockToeplitzEmbed_apply {N : ℕ} {α β R : Type*} [Zero R]
    (T : Matrix (Fin N × α) (Fin N × β) R) (p q : Fin (2 * N)) (a : α) (c : β) :
    blockToeplitzEmbed T (p, a) (q, c) = blockToeplitzEmbedBlocks T (p - q) a c := rfl

/-- The `2N × 2N` embedding `blockToeplitzEmbed T` is block circulant. -/
theorem isBlockCirculant_blockToeplitzEmbed {N : ℕ} {α β R : Type*} [Zero R]
    (T : Matrix (Fin N × α) (Fin N × β) R) :
    IsBlockCirculant (blockToeplitzEmbed T) :=
  isBlockCirculant_blockCirculant (blockToeplitzEmbedBlocks T)

/-- Upper-left `(p, q)` entries (`p, q < N`) of `blockToeplitzEmbed T` agree with `T` when `T` is
block Toeplitz. -/
theorem blockToeplitzEmbed_apply_of_lt {N : ℕ} {α β R : Type*} [Zero R]
    {T : Matrix (Fin N × α) (Fin N × β) R} (hT : IsBlockToeplitz T)
    {p q : Fin (2 * N)} (hp : (p : ℕ) < N) (hq : (q : ℕ) < N) (a : α) (c : β) :
    blockToeplitzEmbed T (p, a) (q, c) = T (⟨p, hp⟩, a) (⟨q, hq⟩, c) := by
  rw [blockToeplitzEmbed_apply]
  rcases le_or_gt (q : ℕ) p with hle | hlt
  · have hd : ((p - q : Fin (2 * N)) : ℕ) < N := by rw [fin_val_sub_of_le hle]; omega
    rw [blockToeplitzEmbedBlocks_of_lt T hd, Matrix.of_apply]
    exact hT _ _ _ _ a c (by dsimp; rw [fin_val_sub_of_le hle]; omega)
  · have hd : N < ((p - q : Fin (2 * N)) : ℕ) := by rw [fin_val_sub_of_lt hlt]; omega
    rw [blockToeplitzEmbedBlocks_of_gt T hd, Matrix.of_apply]
    exact hT _ _ _ _ a c (by dsimp; rw [fin_val_sub_of_lt hlt]; omega)

/-- Upper-left `Fin N × α` by `Fin N × β` subblock of `blockToeplitzEmbed T` equals `T`. -/
theorem blockToeplitzEmbed_upperLeft {N : ℕ} {α β R : Type*} [Zero R]
    {T : Matrix (Fin N × α) (Fin N × β) R} (hT : IsBlockToeplitz T)
    (i j : Fin N) (a : α) (c : β) :
    blockToeplitzEmbed T (Fin.castLE (Nat.le_mul_of_pos_left N two_pos) i, a)
      (Fin.castLE (Nat.le_mul_of_pos_left N two_pos) j, c) = T (i, a) (j, c) :=
  blockToeplitzEmbed_apply_of_lt hT i.isLt j.isLt a c

/-- Transposing `blockToeplitzEmbed T` equals embedding `Tᵀ`. -/
@[simp]
theorem transpose_blockToeplitzEmbed {N : ℕ} {α β R : Type*} [Zero R]
    (T : Matrix (Fin N × α) (Fin N × β) R) :
    (blockToeplitzEmbed T)ᵀ = blockToeplitzEmbed Tᵀ := by
  rw [blockToeplitzEmbed_def, blockToeplitzEmbed_def, transpose_blockCirculant]
  ext ⟨i, c⟩ ⟨j, a⟩
  exact blockToeplitzEmbedBlocks_neg T (i - j) c a

/-- Conjugate-transposing `blockToeplitzEmbed T` equals embedding `Tᴴ`. -/
@[simp]
theorem conjTranspose_blockToeplitzEmbed {N : ℕ} {α β R : Type*} [AddMonoid R] [StarAddMonoid R]
    (T : Matrix (Fin N × α) (Fin N × β) R) :
    (blockToeplitzEmbed T)ᴴ = blockToeplitzEmbed Tᴴ := by
  rw [blockToeplitzEmbed_def, blockToeplitzEmbed_def, conjTranspose_blockCirculant]
  ext ⟨i, c⟩ ⟨j, a⟩
  simp only [blockCirculant_apply, Matrix.conjTranspose_apply, blockToeplitzEmbedBlocks_neg]
  rw [blockToeplitzEmbedBlocks_def, blockToeplitzEmbedBlocks_def]
  split_ifs <;> simp

/-- Entrywise map compatibility of `blockToeplitzEmbed` for zero-preserving maps. -/
theorem map_blockToeplitzEmbed {N : ℕ} {α β R S : Type*} [Zero R] [Zero S]
    (T : Matrix (Fin N × α) (Fin N × β) R) {f : R → S} (hf : f 0 = 0) :
    (blockToeplitzEmbed T).map f = blockToeplitzEmbed (T.map f) := by
  rw [blockToeplitzEmbed_def, blockToeplitzEmbed_def, map_blockCirculant,
    blockToeplitzEmbedBlocks_map T hf]

/-- Zero-pad `x : Fin N × α → R` from `Fin N` to `Fin (2 * N)` by appending `0` on `N ≤ p`. -/
def zeroPadBlock {N : ℕ} {α R : Type*} [Zero R] (x : Fin N × α → R) : Fin (2 * N) × α → R :=
  fun p ↦ if h : (p.1 : ℕ) < N then x (⟨p.1, h⟩, p.2) else 0

theorem zeroPadBlock_def {N : ℕ} {α R : Type*} [Zero R] (x : Fin N × α → R) :
    zeroPadBlock x = fun p ↦ if h : (p.1 : ℕ) < N then x (⟨p.1, h⟩, p.2) else 0 := rfl

@[simp, grind =]
theorem zeroPadBlock_apply_of_lt {N : ℕ} {α R : Type*} [Zero R] (x : Fin N × α → R)
    {p : Fin (2 * N)} (hp : (p : ℕ) < N) (a : α) :
    zeroPadBlock x (p, a) = x (⟨p, hp⟩, a) := by
  rw [zeroPadBlock_def]; dsimp only; split_ifs; rfl

/-- Evaluating `zeroPadBlock x` at embedded `Fin.castLE` indices recovers `x`. -/
theorem zeroPadBlock_castLE {N : ℕ} {α R : Type*} [Zero R] (x : Fin N × α → R)
    (i : Fin N) (a : α) :
    zeroPadBlock x (Fin.castLE (Nat.le_mul_of_pos_left N two_pos) i, a) = x (i, a) :=
  zeroPadBlock_apply_of_lt x i.isLt a

@[simp, grind =]
theorem zeroPadBlock_apply_of_le {N : ℕ} {α R : Type*} [Zero R] (x : Fin N × α → R)
    {p : Fin (2 * N)} (hp : N ≤ (p : ℕ)) (a : α) :
    zeroPadBlock x (p, a) = 0 := by
  rw [zeroPadBlock_def]; dsimp only; split_ifs with h
  · exfalso; omega
  · rfl

/-- Computing `T *ᵥ x` for `IsBlockToeplitz T` via `blockToeplitzEmbed T *ᵥ zeroPadBlock x`. -/
theorem mulVec_blockToeplitz_eq_sub_blockToeplitzEmbed {N : ℕ} {α β R : Type*} [Fintype β]
    [NonUnitalNonAssocSemiring R] {T : Matrix (Fin N × α) (Fin N × β) R}
    (hT : IsBlockToeplitz T) (x : Fin N × β → R) (i : Fin N) (a : α) :
    (T *ᵥ x) (i, a) =
      (blockToeplitzEmbed T *ᵥ zeroPadBlock x)
        (Fin.castLE (Nat.le_mul_of_pos_left N two_pos) i, a) := by
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  symm
  have hcast : ∑ q : Fin (2 * N), ∑ c : β,
      blockToeplitzEmbed T (Fin.castLE (Nat.le_mul_of_pos_left N two_pos) i, a) (q, c) *
        zeroPadBlock x (q, c) =
      ∑ q ∈ Finset.univ.filter (fun q : Fin (2 * N) ↦ (q : ℕ) < N), ∑ c : β,
        blockToeplitzEmbed T (Fin.castLE (Nat.le_mul_of_pos_left N two_pos) i, a) (q, c) *
          zeroPadBlock x (q, c) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    rw [Finset.mem_filter, not_and, not_lt] at hq
    rw [zeroPadBlock_apply_of_le x (hq (Finset.mem_univ _)) c, mul_zero]
  rw [hcast]
  refine Finset.sum_bij (fun q hq ↦ ⟨q, (Finset.mem_filter.mp hq).2⟩) ?_ ?_ ?_ fun q hq ↦ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro _ _ _ _ hq; exact Fin.ext (congrArg (Fin.val : Fin N → ℕ) hq)
  · intro j _; refine ⟨Fin.castLE (Nat.le_mul_of_pos_left N two_pos) j, ?_, Fin.ext rfl⟩
    rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, j.isLt⟩
  · have hq' := (Finset.mem_filter.mp hq).2
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [zeroPadBlock_apply_of_lt x hq' c, blockToeplitzEmbed_apply_of_lt hT i.isLt hq' a c]; rfl

/-- Adjoint block-Toeplitz matvec `Tᴴ *ᵥ y` via `(blockToeplitzEmbed T)ᴴ *ᵥ zeroPadBlock y`. -/
theorem conjTranspose_mulVec_blockToeplitz_eq_sub_blockToeplitzEmbed {N : ℕ} {α β R : Type*}
    [Fintype α] [NonUnitalNonAssocSemiring R] [StarAddMonoid R]
    {T : Matrix (Fin N × α) (Fin N × β) R} (hT : IsBlockToeplitz T)
    (y : Fin N × α → R) (j : Fin N) (b : β) :
    (Tᴴ *ᵥ y) (j, b) =
      ((blockToeplitzEmbed T)ᴴ *ᵥ zeroPadBlock y)
        (Fin.castLE (Nat.le_mul_of_pos_left N two_pos) j, b) := by
  rw [conjTranspose_blockToeplitzEmbed]
  exact mulVec_blockToeplitz_eq_sub_blockToeplitzEmbed hT.conjTranspose y j b

end BlockToeplitzEmbed

end Matrix
