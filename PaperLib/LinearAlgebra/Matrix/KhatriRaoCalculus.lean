/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Analysis.Matrix.Frobenius
import PaperLib.LinearAlgebra.Matrix.FaceSplit

/-!
# Structural Calculus, Rank Bounds, Orthonormal Closure, and Recursion for Khatri–Rao Products

This module develops the structural, rank-theoretic, metric, block-partitioned, and recursive
calculus of column-wise Khatri–Rao products (`Matrix.khatriRao`) and iterated Khatri–Rao products
(`Matrix.piKhatriRao`) inside `namespace Matrix`, building on
`PaperLib.LinearAlgebra.Matrix.CrossApproximation`,
`PaperLib.LinearAlgebra.Matrix.FaceSplit`,
`PaperLib.LinearAlgebra.Matrix.KhatriRao`,
`PaperLib.LinearAlgebra.Matrix.Kronecker`, and
`PaperLib.LinearAlgebra.TensorProduct.ModeProduct`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `Matrix.unitColsFinTwo`: concrete rank-one `2 × 2` real matrix with unit-norm, non-orthogonal
  columns, used for asymmetric orthonormal-column and sharpness witnesses.

## Main results

- `Matrix.khatriRao_submatrix_cols`, `Matrix.khatriRao_eq_submatrix_kronecker`,
  `Matrix.khatriRao_assoc`, `Matrix.reindex_khatriRao_assoc`, `Matrix.submatrix_prodComm_khatriRao`,
  `Matrix.one_kronecker_mul_khatriRao`, `Matrix.kronecker_one_mul_khatriRao_left`,
  `Matrix.khatriRao_fromCols`: structural submatrix, diagonal-Kronecker, associativity,
  commutation, and block-column laws.
- `Matrix.rank_khatriRao_le_mul`, `Matrix.rank_khatriRao_le_card_cols`,
  `Matrix.rank_khatriRao_le_min`, `Matrix.rank_piKhatriRao_le_prod`,
  `Matrix.rank_piKhatriRao_le_min`: multiplicative and column-count rank bounds for pairwise and
  iterated Khatri–Rao products.
- `Matrix.IsOrthonormalCols.khatriRao_of_diag_gram_one_right`,
  `Matrix.IsOrthonormalCols.khatriRao_of_diag_gram_one_left`, `Matrix.IsOrthonormalCols.khatriRao`,
  `Matrix.IsOrthonormalCols.piKhatriRao_of_exists`, `Matrix.IsOrthonormalCols.piKhatriRao`,
  `Matrix.frobenius_inner_khatriRao`, `Matrix.frobenius_norm_sq_khatriRao`,
  `Matrix.frobenius_norm_sq_piKhatriRao`: asymmetric and symmetric orthonormal-column closure and
  Frobenius inner-product and norm factorizations.
- `Matrix.piKhatriRao_submatrix_cols`, `Matrix.piKhatriRao_fromCols`,
  `Matrix.mul_piKhatriRao_apply`, `Matrix.frobenius_norm_sq_mul_piKhatriRao`,
  `Matrix.piKhatriRao_fin_zero`, `Matrix.piKhatriRao_fin_succ`, `Matrix.piKhatriRao_snoc`:
  iterated block columns, matricized multilinear Khatri–Rao sketches, and `Fin` recursion.
- `Matrix.rank_khatriRao_lt_rank_kronecker_one_fin_two`,
  `Matrix.isOrthonormalCols_givensFinTwo_khatriRao_unitColsFinTwo`,
  `Matrix.not_isOrthonormalCols_piKhatriRao_fin_zero`,
  `Matrix.exists_khatriRao_isOrthonormalCols_fin_two_witnesses`: `Fin 2` witnesses and sharpness.

## References

- T. G. Kolda and B. W. Bader, *Tensor Decompositions and Applications*, SIAM Review 51 (2009),
  455–500 (`doi:10.1137/07070111x`).
- S. Liu, *Matrix results on the Khatri-Rao and Tracy-Singh products*, Linear Algebra and its
  Applications (1999) (`doi:10.1016/s0024-3795(98)10209-4`).

## Tags

Khatri-Rao product, Kronecker product, matrix rank, orthonormal columns, Frobenius norm
-/

public section

namespace Matrix

open scoped Kronecker

/-! ### 1. Submatrices, Kronecker embedding, associativity, commutation, and block columns -/

section NegAndSub

/-- Negating the left factor negates `Matrix.khatriRao`. -/
@[simp, grind =]
theorem khatriRao_neg_left {m n k R : Type*} [Mul R] [HasDistribNeg R]
    (A : Matrix m k R) (B : Matrix n k R) :
    (-A).khatriRao B = -(A.khatriRao B) := by
  ext p c; simp

/-- Negating the right factor negates `Matrix.khatriRao`. -/
@[simp, grind =]
theorem khatriRao_neg_right {m n k R : Type*} [Mul R] [HasDistribNeg R]
    (A : Matrix m k R) (B : Matrix n k R) :
    A.khatriRao (-B) = -(A.khatriRao B) := by
  ext p c; simp

/-- Left subtraction distributes over `Matrix.khatriRao`. -/
theorem khatriRao_sub_left {m n k R : Type*} [NonUnitalNonAssocRing R]
    (A₁ A₂ : Matrix m k R) (B : Matrix n k R) :
    (A₁ - A₂).khatriRao B = A₁.khatriRao B - A₂.khatriRao B := by
  ext p c; simp [sub_mul]

/-- Right subtraction distributes over `Matrix.khatriRao`. -/
theorem khatriRao_sub_right {m n k R : Type*} [NonUnitalNonAssocRing R]
    (A : Matrix m k R) (B₁ B₂ : Matrix n k R) :
    A.khatriRao (B₁ - B₂) = A.khatriRao B₁ - A.khatriRao B₂ := by
  ext p c; simp [mul_sub]

end NegAndSub

section SubmatrixAndPartition

/-- Column-slicing `Matrix.khatriRao` along `f : k' → k` slices both factors along `f`. -/
@[simp, grind =]
theorem khatriRao_submatrix_cols {m n k k' R : Type*} [Mul R]
    (A : Matrix m k R) (B : Matrix n k R) (f : k' → k) :
    (A.khatriRao B).submatrix id f = (A.submatrix id f).khatriRao (B.submatrix id f) := by
  ext p c; simp

/-- **Diagonal-column Kronecker embedding**: `A.khatriRao B` is the submatrix of `A ⊗ₖ B` obtained
by restricting columns to the diagonal `j ↦ (j, j)`. -/
theorem khatriRao_eq_submatrix_kronecker {m n k R : Type*} [Mul R]
    (A : Matrix m k R) (B : Matrix n k R) :
    A.khatriRao B = (A ⊗ₖ B).submatrix id (fun j ↦ (j, j)) := by
  ext ⟨i, j⟩ c; simp

/-- **Associativity of `Matrix.khatriRao`** up to `(Equiv.prodAssoc m p q).symm` on row indices. -/
@[simp, grind =]
theorem khatriRao_assoc {m p q k R : Type*} [Semigroup R]
    (A : Matrix m k R) (B : Matrix p k R) (C : Matrix q k R) :
    ((A.khatriRao B).khatriRao C).submatrix (Equiv.prodAssoc m p q).symm id =
      A.khatriRao (B.khatriRao C) := by
  ext ⟨i, j, l⟩ c; simp [mul_assoc]

/-- `Matrix.reindex` formulation of `Matrix.khatriRao` associativity along `Equiv.prodAssoc`. -/
theorem reindex_khatriRao_assoc {m p q k R : Type*} [Semigroup R]
    (A : Matrix m k R) (B : Matrix p k R) (C : Matrix q k R) :
    ((A.khatriRao B).khatriRao C).reindex (Equiv.prodAssoc m p q) (Equiv.refl k) =
      A.khatriRao (B.khatriRao C) := by
  ext ⟨i, j, l⟩ c; simp [mul_assoc]

/-- Swapping row factors of `Matrix.khatriRao` along `Equiv.prodComm n m` yields `B.khatriRao A`. -/
theorem submatrix_prodComm_khatriRao {m n k R : Type*} [CommMagma R]
    (A : Matrix m k R) (B : Matrix n k R) :
    (A.khatriRao B).submatrix (Equiv.prodComm n m) id = B.khatriRao A :=
  submatrix_swap_khatriRao A B

/-- **Right-slot Kronecker–Khatri–Rao action**: over a commutative semiring `R`,
`((1 : Matrix m m R) ⊗ₖ B) * (C.khatriRao D) = C.khatriRao (B * D)`. -/
theorem one_kronecker_mul_khatriRao {m n p k R : Type*} [CommSemiring R]
    [Fintype m] [DecidableEq m] [Fintype p]
    (B : Matrix n p R) (C : Matrix m k R) (D : Matrix p k R) :
    ((1 : Matrix m m R) ⊗ₖ B) * (C.khatriRao D) = C.khatriRao (B * D) := by
  rw [kronecker_mul_khatriRao, Matrix.one_mul]

/-- **Left-slot Kronecker–Khatri–Rao action**: over any semiring `R`,
`(A ⊗ₖ (1 : Matrix p p R)) * (C.khatriRao D) = (A * C).khatriRao D`. -/
theorem kronecker_one_mul_khatriRao_left {l m p k R : Type*} [Semiring R]
    [Fintype m] [Fintype p] [DecidableEq p]
    (A : Matrix l m R) (C : Matrix m k R) (D : Matrix p k R) :
    (A ⊗ₖ (1 : Matrix p p R)) * (C.khatriRao D) = (A * C).khatriRao D := by
  ext ⟨i, j⟩ c
  simp only [Matrix.mul_apply, kroneckerMap_apply, khatriRao_apply, Fintype.sum_prod_type,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single j
    (fun b _ hbj ↦ by simp [Matrix.one_apply_ne (Ne.symm hbj)])
    (fun hj ↦ False.elim (hj (Finset.mem_univ j)))]
  simp [mul_assoc]

/-- **Block-column partitioning for `Matrix.khatriRao`**: concatenating columns via `fromCols`
commutes with `Matrix.khatriRao`. -/
@[simp, grind =]
theorem khatriRao_fromCols {m n k₁ k₂ R : Type*} [Mul R]
    (A₁ : Matrix m k₁ R) (A₂ : Matrix m k₂ R) (B₁ : Matrix n k₁ R) (B₂ : Matrix n k₂ R) :
    (fromCols A₁ A₂).khatriRao (fromCols B₁ B₂) =
      fromCols (A₁.khatriRao B₁) (A₂.khatriRao B₂) := by
  ext p (c | c) <;> simp

/-- Extracting the left column block `toCols₁` distributes over `Matrix.khatriRao`. -/
@[simp, grind =]
theorem toCols₁_khatriRao {m n k₁ k₂ R : Type*} [Mul R]
    (A : Matrix m (k₁ ⊕ k₂) R) (B : Matrix n (k₁ ⊕ k₂) R) :
    (A.khatriRao B).toCols₁ = A.toCols₁.khatriRao B.toCols₁ := by
  ext p c; simp

/-- Extracting the right column block `toCols₂` distributes over `Matrix.khatriRao`. -/
@[simp, grind =]
theorem toCols₂_khatriRao {m n k₁ k₂ R : Type*} [Mul R]
    (A : Matrix m (k₁ ⊕ k₂) R) (B : Matrix n (k₁ ⊕ k₂) R) :
    (A.khatriRao B).toCols₂ = A.toCols₂.khatriRao B.toCols₂ := by
  ext p c; simp

end SubmatrixAndPartition

/-! ### 2. Iterated `piKhatriRao` block columns, multilinear sketching, and `Fin` recursion -/

section PiKhatriRaoRecursion

/-- Simultaneous modewise-row and shared-column submatrix functoriality for `Matrix.piKhatriRao`. -/
theorem submatrix_piKhatriRao {ι : Type*} [Fintype ι] {α α' : ι → Type*} {k k' R : Type*}
    [CommMonoid R] (F : (j : ι) → Matrix (α j) k R)
    (r : (j : ι) → α' j → α j) (f : k' → k) :
    (piKhatriRao F).submatrix (fun idx j ↦ r j (idx j)) f =
      piKhatriRao (fun j ↦ (F j).submatrix (r j) f) := by
  ext idx c; simp

/-- Column-slicing `Matrix.piKhatriRao` along `f : k' → k` slices every factor matrix along `f`. -/
@[simp, grind =]
theorem piKhatriRao_submatrix_cols {ι : Type*} [Fintype ι] {α : ι → Type*} {k k' R : Type*}
    [CommMonoid R] (F : (j : ι) → Matrix (α j) k R) (f : k' → k) :
    (piKhatriRao F).submatrix id f = piKhatriRao (fun j ↦ (F j).submatrix id f) := by
  ext idx c; simp

/-- **Block-column partitioning for `Matrix.piKhatriRao`**: modewise `fromCols` commutes with
`Matrix.piKhatriRao`. -/
@[simp]
theorem piKhatriRao_fromCols {ι : Type*} [Fintype ι] {α : ι → Type*} {k₁ k₂ R : Type*}
    [CommMonoid R] (F₁ : (j : ι) → Matrix (α j) k₁ R) (F₂ : (j : ι) → Matrix (α j) k₂ R) :
    piKhatriRao (fun j ↦ fromCols (F₁ j) (F₂ j)) =
      fromCols (piKhatriRao F₁) (piKhatriRao F₂) := by
  ext idx (c | c) <;> simp

/-- Extracting the left column block `toCols₁` distributes into every factor of `piKhatriRao`. -/
@[simp, grind =]
theorem toCols₁_piKhatriRao {ι : Type*} [Fintype ι] {α : ι → Type*} {k₁ k₂ R : Type*}
    [CommMonoid R] (F : (j : ι) → Matrix (α j) (k₁ ⊕ k₂) R) :
    (piKhatriRao F).toCols₁ = piKhatriRao (fun j ↦ (F j).toCols₁) := by
  ext idx c; simp

/-- Extracting the right column block `toCols₂` distributes into every factor of `piKhatriRao`. -/
@[simp, grind =]
theorem toCols₂_piKhatriRao {ι : Type*} [Fintype ι] {α : ι → Type*} {k₁ k₂ R : Type*}
    [CommMonoid R] (F : (j : ι) → Matrix (α j) (k₁ ⊕ k₂) R) :
    (piKhatriRao F).toCols₂ = piKhatriRao (fun j ↦ (F j).toCols₂) := by
  ext idx c; simp

/-- **Multilinear Khatri–Rao sketch evaluation**: multiplying a matricized tensor
`A : Matrix m ((k : ι) → α k) R` on the right by `piKhatriRao Ω` contracts each row `A r` against
the rank-one outer product of column `c` across all modes. -/
theorem mul_piKhatriRao_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ k, Fintype (α k)] {m ℓ R : Type*} [CommSemiring R]
    (A : Matrix m ((k : ι) → α k) R) (Ω : (k : ι) → Matrix (α k) ℓ R) (r : m) (c : ℓ) :
    (A * piKhatriRao Ω) r c = ∑ idx, A r idx * ∏ k, Ω k (idx k) c := by
  simp only [Matrix.mul_apply, piKhatriRao_apply]

/-- Base case of `Matrix.piKhatriRao` over `Fin 0`: every entry equals `1`. -/
@[grind =]
theorem piKhatriRao_fin_zero_apply {α : Fin 0 → Type*} {k R : Type*} [CommMonoid R]
    (F : (i : Fin 0) → Matrix (α i) k R) (idx : (i : Fin 0) → α i) (c : k) :
    piKhatriRao F idx c = 1 := by
  simp

/-- Base case of `Matrix.piKhatriRao` over `Fin 0` as the all-ones matrix. -/
theorem piKhatriRao_fin_zero {α : Fin 0 → Type*} {k R : Type*} [CommMonoid R]
    (F : (i : Fin 0) → Matrix (α i) k R) :
    piKhatriRao F = Matrix.of fun _ _ ↦ 1 := by
  ext idx c; simp

/-- **Head–tail recursion for `Matrix.piKhatriRao` on `Fin (d + 1)`**: reindexing rows along
`Fin.consEquiv α` splits `piKhatriRao F` into `(F 0).khatriRao (piKhatriRao fun i ↦ F i.succ)`. -/
theorem piKhatriRao_fin_succ {d : ℕ} {α : Fin (d + 1) → Type*} {k R : Type*} [CommMonoid R]
    (F : (i : Fin (d + 1)) → Matrix (α i) k R) :
    (piKhatriRao F).submatrix (Fin.consEquiv α) id =
      (F 0).khatriRao (piKhatriRao fun i : Fin d ↦ F i.succ) := by
  ext ⟨x₀, xs⟩ c
  simp [Fin.prod_univ_succ]

/-- Explicit expression for `piKhatriRao F` on `Fin (d + 1)` via `(Fin.consEquiv α).symm`. -/
theorem piKhatriRao_eq_submatrix_consEquiv {d : ℕ} {α : Fin (d + 1) → Type*} {k R : Type*}
    [CommMonoid R] (F : (i : Fin (d + 1)) → Matrix (α i) k R) :
    piKhatriRao F =
      ((F 0).khatriRao (piKhatriRao fun i : Fin d ↦ F i.succ)).submatrix
        (Fin.consEquiv α).symm id := by
  ext idx c
  simp [← piKhatriRao_fin_succ]

/-- `Fin.cons` specialization of head–tail splitting for uniform row type `m`. -/
theorem piKhatriRao_cons {d : ℕ} {m k R : Type*} [CommMonoid R]
    (M : Matrix m k R) (G : Fin d → Matrix m k R) :
    (piKhatriRao (Fin.cons (α := fun _ ↦ Matrix m k R) M G)).submatrix
        (fun p : m × (Fin d → m) ↦ Fin.cons (α := fun _ ↦ m) p.1 p.2) id =
      M.khatriRao (piKhatriRao G) := by
  ext ⟨x₀, xs⟩ c
  simp [Fin.prod_univ_succ]

/-- **Prefix–last (`snoc`) splitting for `Matrix.piKhatriRao` on `Fin (d + 1)`**: reindexing rows
along `p ↦ Fin.snoc p.1 p.2` splits `piKhatriRao F` into the Khatri–Rao product of its initial
`d`-mode prefix with its last mode `F (Fin.last d)`. -/
theorem piKhatriRao_submatrix_snoc {d : ℕ} {α : Fin (d + 1) → Type*} {k R : Type*} [CommMonoid R]
    (F : (i : Fin (d + 1)) → Matrix (α i) k R) :
    (piKhatriRao F).submatrix
        (fun p : ((i : Fin d) → α i.castSucc) × α (Fin.last d) ↦ Fin.snoc p.1 p.2) id =
      (piKhatriRao fun i : Fin d ↦ F i.castSucc).khatriRao (F (Fin.last d)) := by
  ext ⟨xs, xlast⟩ c
  simp [Fin.prod_univ_castSucc]

/-- Explicit expression for `piKhatriRao F` on `Fin (d + 1)` via `(Fin.init x, x (Fin.last d))`. -/
theorem piKhatriRao_eq_submatrix_init_last {d : ℕ} {α : Fin (d + 1) → Type*} {k R : Type*}
    [CommMonoid R] (F : (i : Fin (d + 1)) → Matrix (α i) k R) :
    piKhatriRao F =
      ((piKhatriRao fun i : Fin d ↦ F i.castSucc).khatriRao (F (Fin.last d))).submatrix
        (fun x ↦ (Fin.init x, x (Fin.last d))) id := by
  ext idx c
  simpa [Fin.snoc_init_self] using
    congr_fun (congr_fun (piKhatriRao_submatrix_snoc F) (Fin.init idx, idx (Fin.last d))) c

/-- **`Fin.snoc` recursion for `Matrix.piKhatriRao`**: appending a factor matrix `M` via `Fin.snoc`
corresponds under `p ↦ Fin.snoc p.1 p.2` to `(piKhatriRao G).khatriRao M`. -/
theorem piKhatriRao_snoc {d : ℕ} {m k R : Type*} [CommMonoid R]
    (G : Fin d → Matrix m k R) (M : Matrix m k R) :
    (piKhatriRao (Fin.snoc (α := fun _ ↦ Matrix m k R) G M)).submatrix
        (fun p : (Fin d → m) × m ↦ Fin.snoc (α := fun _ ↦ m) p.1 p.2) id =
      (piKhatriRao G).khatriRao M := by
  ext ⟨xs, xlast⟩ c
  simp [Fin.prod_univ_castSucc]

end PiKhatriRaoRecursion

/-! ### 3. Rank bounds for binary and iterated Khatri–Rao products -/

section RankBounds

/-- **Submultiplicativity of matrix rank under `Matrix.khatriRao`**: over any field `K` and finite
column index type `ℓ`, `(A.khatriRao B).rank ≤ A.rank * B.rank`. -/
theorem rank_khatriRao_le_mul {K m n ℓ : Type*} [Field K] [Fintype ℓ]
    (A : Matrix m ℓ K) (B : Matrix n ℓ K) :
    (A.khatriRao B).rank ≤ A.rank * B.rank := by
  rw [khatriRao_eq_submatrix_kronecker]
  exact (rank_submatrix_le (A ⊗ₖ B) id fun j ↦ (j, j)).trans_eq
    (PaperLib.LinearAlgebra.Matrix.rank_kronecker A B)

/-- **Column-count rank bound for `Matrix.khatriRao`**: over any commutative semiring satisfying
`StrongRankCondition`, `(A.khatriRao B).rank ≤ Fintype.card ℓ`. -/
theorem rank_khatriRao_le_card_cols {R m n ℓ : Type*} [CommSemiring R] [StrongRankCondition R]
    [Fintype ℓ] (A : Matrix m ℓ R) (B : Matrix n ℓ R) :
    (A.khatriRao B).rank ≤ Fintype.card ℓ :=
  (A.khatriRao B).rank_le_card_width

/-- Combined sharp rank bound `(A.khatriRao B).rank ≤ min (A.rank * B.rank) (Fintype.card ℓ)` over
any field `K`. -/
theorem rank_khatriRao_le_min {K m n ℓ : Type*} [Field K] [Fintype ℓ]
    (A : Matrix m ℓ K) (B : Matrix n ℓ K) :
    (A.khatriRao B).rank ≤ min (A.rank * B.rank) (Fintype.card ℓ) :=
  le_min (rank_khatriRao_le_mul A B) (rank_khatriRao_le_card_cols A B)

/-- **Iterated rank submultiplicativity on `Fin d`**: over any field `K` and finite column index
type `ℓ`, `(piKhatriRao F).rank ≤ ∏ i : Fin d, (F i).rank`. -/
theorem rank_piKhatriRao_fin_le_prod.{u, v, w} {K : Type v} {ℓ : Type w} [Field K] [Fintype ℓ] :
    ∀ {d : ℕ} {α : Fin d → Type u} (F : (i : Fin d) → Matrix (α i) ℓ K),
      (piKhatriRao F).rank ≤ ∏ i : Fin d, (F i).rank
  | 0, α, F => by
    let e : PUnit.{u + 1} ≃ ((i : Fin 0) → α i) :=
      { toFun := fun _ i ↦ i.elim0
        invFun := fun _ ↦ PUnit.unit
        left_inv := fun ⟨⟩ ↦ rfl
        right_inv := fun f ↦ funext fun i ↦ i.elim0 }
    rw [← rank_submatrix (piKhatriRao F) e (Equiv.refl ℓ)]
    exact (((piKhatriRao F).submatrix e (Equiv.refl ℓ)).rank_le_card_height).trans_eq (by simp)
  | d + 1, α, F => by
    rw [piKhatriRao_eq_submatrix_consEquiv F,
      show (id : ℓ → ℓ) = ⇑(Equiv.refl ℓ) from rfl, rank_submatrix, Fin.prod_univ_succ]
    exact (rank_khatriRao_le_mul (F 0) (piKhatriRao fun i : Fin d ↦ F i.succ)).trans
      (Nat.mul_le_mul_left _ (rank_piKhatriRao_fin_le_prod fun i : Fin d ↦ F i.succ))

/-- **Iterated rank submultiplicativity for `Matrix.piKhatriRao`**: over any field `K`, finite mode
index type `ι`, and finite column index type `ℓ`,
`(piKhatriRao F).rank ≤ ∏ t : ι, (F t).rank`. -/
theorem rank_piKhatriRao_le_prod {K ι ℓ : Type*} [Field K] [Fintype ι] [Fintype ℓ]
    {α : ι → Type*} (F : (t : ι) → Matrix (α t) ℓ K) :
    (piKhatriRao F).rank ≤ ∏ t : ι, (F t).rank := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let E : ((t : ι) → α t) ≃ ((i : Fin (Fintype.card ι)) → α (e.symm i)) :=
    Equiv.piCongrLeft' α e
  have hsub :
      (piKhatriRao (fun i ↦ F (e.symm i))).submatrix E (Equiv.refl ℓ) = piKhatriRao F := by
    ext idx c
    simp only [submatrix_apply, Equiv.refl_apply, piKhatriRao_apply]
    exact e.symm.prod_comp (fun t ↦ F t (idx t) c)
  calc (piKhatriRao F).rank
      = ((piKhatriRao (fun i ↦ F (e.symm i))).submatrix E (Equiv.refl ℓ)).rank := by rw [hsub]
    _ = (piKhatriRao (fun i ↦ F (e.symm i))).rank :=
        rank_submatrix (piKhatriRao (fun i ↦ F (e.symm i))) E (Equiv.refl ℓ)
    _ ≤ ∏ i : Fin (Fintype.card ι), (F (e.symm i)).rank :=
        rank_piKhatriRao_fin_le_prod (fun i ↦ F (e.symm i))
    _ = ∏ t : ι, (F t).rank := e.symm.prod_comp (fun t ↦ (F t).rank)

/-- **Column-count rank bound for `Matrix.piKhatriRao`** over commutative semirings satisfying
`StrongRankCondition`. -/
theorem rank_piKhatriRao_le_card_cols {R ι ℓ : Type*} [CommSemiring R] [StrongRankCondition R]
    [Fintype ι] [Fintype ℓ] {α : ι → Type*} (F : (t : ι) → Matrix (α t) ℓ R) :
    (piKhatriRao F).rank ≤ Fintype.card ℓ :=
  (piKhatriRao F).rank_le_card_width

/-- Combined sharp rank bound for `Matrix.piKhatriRao` over fields:
`(piKhatriRao F).rank ≤ min (∏ t : ι, (F t).rank) (Fintype.card ℓ)`. -/
theorem rank_piKhatriRao_le_min {K ι ℓ : Type*} [Field K] [Fintype ι] [Fintype ℓ]
    {α : ι → Type*} (F : (t : ι) → Matrix (α t) ℓ K) :
    (piKhatriRao F).rank ≤ min (∏ t : ι, (F t).rank) (Fintype.card ℓ) :=
  le_min (rank_piKhatriRao_le_prod F) (rank_piKhatriRao_le_card_cols F)

end RankBounds

/-! ### 4. Entrywise Gram formulas, `IsOrthonormalCols` closure, and Frobenius norms -/

section GramAndOrthonormalCols

/-- Entrywise evaluation of the bilinear Gram–Hadamard product `(A₁.khatriRao B₁)ᵀ *
(A₂.khatriRao B₂)`. -/
theorem transpose_khatriRao_mul_khatriRao_of_apply {m n k l R : Type*} [CommSemiring R]
    [Fintype m] [Fintype n] (A₁ : Matrix m k R) (B₁ : Matrix n k R)
    (A₂ : Matrix m l R) (B₂ : Matrix n l R) (i : k) (j : l) :
    ((A₁.khatriRao B₁)ᵀ * (A₂.khatriRao B₂)) i j = (A₁ᵀ * A₂) i j * (B₁ᵀ * B₂) i j := by
  rw [transpose_khatriRao_mul_khatriRao_of, of_apply]

/-- Entrywise evaluation of the Gram matrix `(A.khatriRao B)ᵀ * (A.khatriRao B)`. -/
@[grind =]
theorem transpose_khatriRao_mul_khatriRao_apply {m n k R : Type*} [CommSemiring R]
    [Fintype m] [Fintype n] (A : Matrix m k R) (B : Matrix n k R) (i j : k) :
    ((A.khatriRao B)ᵀ * (A.khatriRao B)) i j = (Aᵀ * A) i j * (Bᵀ * B) i j := by
  rw [transpose_khatriRao_mul_khatriRao, of_apply]

/-- Entrywise evaluation of the Hermitian Gram matrix `(A.khatriRao B)ᴴ * (A.khatriRao B)`. -/
@[grind =]
theorem conjTranspose_khatriRao_mul_khatriRao_apply {m n k R : Type*} [CommSemiring R] [StarRing R]
    [Fintype m] [Fintype n] (A : Matrix m k R) (B : Matrix n k R) (i j : k) :
    ((A.khatriRao B)ᴴ * (A.khatriRao B)) i j = (Aᴴ * A) i j * (Bᴴ * B) i j := by
  rw [conjTranspose_khatriRao_mul_khatriRao, of_apply]

/-- Entrywise evaluation of the bilinear iterated Gram–Hadamard product
`(piKhatriRao F)ᵀ * piKhatriRao G`. -/
theorem transpose_piKhatriRao_mul_piKhatriRao_of_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ t, Fintype (α t)] {k l R : Type*} [CommSemiring R]
    (F : (t : ι) → Matrix (α t) k R) (G : (t : ι) → Matrix (α t) l R) (i : k) (j : l) :
    ((piKhatriRao F)ᵀ * piKhatriRao G) i j = ∏ t, ((F t)ᵀ * G t) i j := by
  rw [transpose_piKhatriRao_mul_piKhatriRao_of, of_apply]

/-- Entrywise evaluation of the iterated Gram matrix `(piKhatriRao F)ᵀ * piKhatriRao F`. -/
@[grind =]
theorem transpose_piKhatriRao_mul_piKhatriRao_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ t, Fintype (α t)] {k R : Type*} [CommSemiring R]
    (F : (t : ι) → Matrix (α t) k R) (i j : k) :
    ((piKhatriRao F)ᵀ * piKhatriRao F) i j = ∏ t, ((F t)ᵀ * F t) i j := by
  rw [transpose_piKhatriRao_mul_piKhatriRao, of_apply]

/-- Entrywise evaluation of the Hermitian iterated Gram matrix
`(piKhatriRao F)ᴴ * piKhatriRao F`. -/
@[grind =]
theorem conjTranspose_piKhatriRao_mul_piKhatriRao_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ t, Fintype (α t)] {k R : Type*} [CommSemiring R] [StarRing R]
    (F : (t : ι) → Matrix (α t) k R) (i j : k) :
    ((piKhatriRao F)ᴴ * piKhatriRao F) i j = ∏ t, ((F t)ᴴ * F t) i j := by
  rw [conjTranspose_piKhatriRao_mul_piKhatriRao, of_apply]

/-- **Right-relaxed orthonormal-column closure**: if `A` has orthonormal columns and every column
of `B` has unit Gram diagonal `(Bᵀ * B) c c = 1`, then `A.khatriRao B` has orthonormal columns
(even if distinct columns of `B` are not orthogonal). -/
theorem IsOrthonormalCols.khatriRao_of_diag_gram_one_right
    {m n k R : Type*} [Fintype m] [Fintype n] [DecidableEq k] [CommSemiring R]
    {A : Matrix m k R} {B : Matrix n k R}
    (hA : A.IsOrthonormalCols) (hB : ∀ c : k, (Bᵀ * B) c c = 1) :
    (A.khatriRao B).IsOrthonormalCols := by
  rw [isOrthonormalCols_iff]
  ext i j
  rw [transpose_khatriRao_mul_khatriRao_apply, isOrthonormalCols_iff.mp hA]
  obtain rfl | hij := eq_or_ne i j
  · simp [hB i]
  · simp [hij]

/-- **Left-relaxed orthonormal-column closure**: if every column of `A` has unit Gram diagonal
`(Aᵀ * A) c c = 1` and `B` has orthonormal columns, then `A.khatriRao B` has orthonormal
columns. -/
theorem IsOrthonormalCols.khatriRao_of_diag_gram_one_left
    {m n k R : Type*} [Fintype m] [Fintype n] [DecidableEq k] [CommSemiring R]
    {A : Matrix m k R} {B : Matrix n k R}
    (hA : ∀ c : k, (Aᵀ * A) c c = 1) (hB : B.IsOrthonormalCols) :
    (A.khatriRao B).IsOrthonormalCols := by
  rw [isOrthonormalCols_iff]
  ext i j
  rw [transpose_khatriRao_mul_khatriRao_apply, isOrthonormalCols_iff.mp hB]
  obtain rfl | hij := eq_or_ne i j
  · simp [hA i]
  · simp [hij]

/-- **Closure of `Matrix.IsOrthonormalCols` under `Matrix.khatriRao`**: if `A` and `B` have
orthonormal columns over a commutative semiring `R`, then so does `A.khatriRao B`. -/
theorem IsOrthonormalCols.khatriRao
    {m n k R : Type*} [Fintype m] [Fintype n] [DecidableEq k] [CommSemiring R]
    {A : Matrix m k R} {B : Matrix n k R}
    (hA : A.IsOrthonormalCols) (hB : B.IsOrthonormalCols) :
    (A.khatriRao B).IsOrthonormalCols :=
  hA.khatriRao_of_diag_gram_one_right fun c ↦ by rw [isOrthonormalCols_iff.mp hB, one_apply_eq]

/-- **Single-mode orthonormal closure for `Matrix.piKhatriRao`**: if at least one mode `t₀ : ι`
satisfies `(F t₀).IsOrthonormalCols` and every mode has unit Gram diagonal
`((F t)ᵀ * F t) c c = 1`, then `piKhatriRao F` has orthonormal columns. -/
theorem IsOrthonormalCols.piKhatriRao_of_exists
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ t, Fintype (α t)]
    {k R : Type*} [DecidableEq k] [CommSemiring R] {F : (t : ι) → Matrix (α t) k R}
    {t₀ : ι} (ht₀ : (F t₀).IsOrthonormalCols) (hdiag : ∀ (t : ι) (c : k), ((F t)ᵀ * F t) c c = 1) :
    (piKhatriRao F).IsOrthonormalCols := by
  rw [isOrthonormalCols_iff]
  ext i j
  rw [transpose_piKhatriRao_mul_piKhatriRao_apply]
  obtain rfl | hij := eq_or_ne i j
  · simp [hdiag]
  · rw [Matrix.one_apply_ne hij]
    refine Finset.prod_eq_zero (Finset.mem_univ t₀) ?_
    rw [isOrthonormalCols_iff.mp ht₀, Matrix.one_apply_ne hij]

/-- **Closure of `Matrix.IsOrthonormalCols` under `Matrix.piKhatriRao`**: over a nonempty finite
mode set `ι`, if every factor `F t` has orthonormal columns, then `piKhatriRao F` has orthonormal
columns. -/
theorem IsOrthonormalCols.piKhatriRao
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {α : ι → Type*} [∀ t, Fintype (α t)]
    {k R : Type*} [DecidableEq k] [CommSemiring R] {F : (t : ι) → Matrix (α t) k R}
    (hF : ∀ t : ι, (F t).IsOrthonormalCols) :
    (piKhatriRao F).IsOrthonormalCols := by
  obtain ⟨t₀⟩ := ‹Nonempty ι›
  exact IsOrthonormalCols.piKhatriRao_of_exists (hF t₀) fun t c ↦ by
    rw [isOrthonormalCols_iff.mp (hF t), one_apply_eq]

end GramAndOrthonormalCols

section Frobenius

open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Frobenius

private lemma frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : ‖M‖ ^ 2 = ∑ c, ∑ r, M r c ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  simp only [sq]

/-- **Frobenius inner product of Khatri–Rao products**: over `𝕜` (`ℝ` or `ℂ`),
`⟪A₁.khatriRao B₁, A₂.khatriRao B₂⟫_𝕜` sums the products of the columnwise inner products across
columns `c : k`. -/
theorem frobenius_inner_khatriRao {𝕜 m n k : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [Fintype k]
    (A₁ A₂ : Matrix m k 𝕜) (B₁ B₂ : Matrix n k 𝕜) :
    ⟪A₁.khatriRao B₁, A₂.khatriRao B₂⟫_𝕜 =
      ∑ c, (∑ i, conj (A₁ i c) * A₂ i c) * (∑ j, conj (B₁ j c) * B₂ j c) := by
  rw [frobenius_inner_eq_sum_conj_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [khatriRao_apply, map_mul, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Squared real Frobenius norm of `Matrix.khatriRao`**: the squared Frobenius norm of
`A.khatriRao B` equals the sum over columns `c` of the product of the squared column norms of `A`
and `B`. -/
theorem frobenius_norm_sq_khatriRao {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m k ℝ) (B : Matrix n k ℝ) :
    ‖A.khatriRao B‖ ^ 2 = ∑ c, (∑ i, A i c ^ 2) * (∑ j, B j c ^ 2) := by
  rw [frobenius_norm_sq_eq_sum_sq]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [khatriRao_apply, Fintype.sum_prod_type, mul_pow, Finset.sum_mul_sum]

/-- **Squared real Frobenius norm of `Matrix.piKhatriRao`**: the squared Frobenius norm of
`piKhatriRao F` factors columnwise into the product of the squared column norms across all modes. -/
theorem frobenius_norm_sq_piKhatriRao {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ t, Fintype (α t)] {k : Type*} [Fintype k]
    (F : (t : ι) → Matrix (α t) k ℝ) :
    ‖piKhatriRao F‖ ^ 2 = ∑ c, ∏ t, ∑ a, F t a c ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [piKhatriRao_apply, ← Finset.prod_pow]
  exact (Fintype.prod_sum fun t a ↦ F t a c ^ 2).symm

/-- **Squared real Frobenius norm of a multilinear Khatri–Rao sketch `A * piKhatriRao Ω`**. -/
theorem frobenius_norm_sq_mul_piKhatriRao {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ k, Fintype (α k)] {m ℓ : Type*} [Fintype m] [Fintype ℓ]
    (A : Matrix m ((k : ι) → α k) ℝ) (Ω : (k : ι) → Matrix (α k) ℓ ℝ) :
    ‖A * piKhatriRao Ω‖ ^ 2 =
      ∑ c, ∑ r, (∑ idx, A r idx * ∏ k, Ω k (idx k) c) ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq]
  simp only [mul_piKhatriRao_apply]

end Frobenius

/-! ### 5. Concrete `Fin 2` witnesses: strict rank gap and `IsOrthonormalCols` sharpness -/

section Witnesses

/-- Over `ℝ`, the Khatri–Rao product of `(1 : Matrix (Fin 2) (Fin 2) ℝ)` with itself
has rank `2`. -/
theorem rank_khatriRao_one_fin_two :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ).khatriRao (1 : Matrix (Fin 2) (Fin 2) ℝ)).rank = 2 :=
  (isOrthonormalCols_one.khatriRao isOrthonormalCols_one).rank_eq_card.trans (Fintype.card_fin 2)

/-- Over `ℝ`, the Kronecker product of `(1 : Matrix (Fin 2) (Fin 2) ℝ)` with itself
has rank `4`. -/
theorem rank_kronecker_one_fin_two :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)).rank = 4 := by
  rw [PaperLib.LinearAlgebra.Matrix.rank_kronecker, rank_one, Fintype.card_fin]

/-- **Strict rank gap between Khatri–Rao and Kronecker products on `Fin 2` over `ℝ`**:
`(I₂.khatriRao I₂).rank = 2 < 4 = (I₂ ⊗ₖ I₂).rank`, demonstrating that `rank_khatriRao_le_mul` can
be a strict inequality while `rank_khatriRao_le_card_cols` is attained. -/
theorem rank_khatriRao_lt_rank_kronecker_one_fin_two :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ).khatriRao (1 : Matrix (Fin 2) (Fin 2) ℝ)).rank <
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)).rank := by
  rw [rank_khatriRao_one_fin_two, rank_kronecker_one_fin_two]
  omega

/-- Concrete rank-one `2 × 2` real matrix `[[3/5, 3/5], [4/5, 4/5]]` whose columns have unit
Euclidean norm (`(3/5)^2 + (4/5)^2 = 1`) without being orthogonal. -/
@[expose] noncomputable def unitColsFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then (3 : ℝ) / 5 else (4 : ℝ) / 5

/-- Definitional expansion of `Matrix.unitColsFinTwo`. -/
theorem unitColsFinTwo_def :
    unitColsFinTwo = Matrix.of fun i _ ↦ if i = 0 then (3 : ℝ) / 5 else (4 : ℝ) / 5 := rfl

/-- Entrywise evaluation of `Matrix.unitColsFinTwo`. -/
@[simp, grind =]
theorem unitColsFinTwo_apply (i j : Fin 2) :
    unitColsFinTwo i j = if i = 0 then (3 : ℝ) / 5 else (4 : ℝ) / 5 := rfl

private lemma unitColsFinTwo_gram_apply (i j : Fin 2) :
    (unitColsFinTwoᵀ * unitColsFinTwo) i j = 1 := by
  simp only [Matrix.mul_apply, transpose_apply, unitColsFinTwo_apply, Fin.sum_univ_two,
    Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff]
  norm_num

/-- Every column of `Matrix.unitColsFinTwo` has unit Euclidean norm. -/
theorem diag_gram_unitColsFinTwo (c : Fin 2) :
    (unitColsFinTwoᵀ * unitColsFinTwo) c c = 1 :=
  unitColsFinTwo_gram_apply c c

/-- `Matrix.unitColsFinTwo` does not have orthonormal columns because its two columns coincide. -/
theorem not_isOrthonormalCols_unitColsFinTwo : ¬ unitColsFinTwo.IsOrthonormalCols := by
  rw [isOrthonormalCols_iff]
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  rw [unitColsFinTwo_gram_apply] at h01
  norm_num at h01

/-- **Asymmetric positive witness on `Fin 2` over `ℝ`**: `givensFinTwo.khatriRao unitColsFinTwo`
has orthonormal columns even though `unitColsFinTwo` does not. -/
theorem isOrthonormalCols_givensFinTwo_khatriRao_unitColsFinTwo :
    (givensFinTwo.khatriRao unitColsFinTwo).IsOrthonormalCols :=
  isOrthonormalCols_givensFinTwo.khatriRao_of_diag_gram_one_right diag_gram_unitColsFinTwo

/-- `givensFinTwo.khatriRao unitColsFinTwo` has a nonzero off-column entry at `((0, 0), 1)`. -/
theorem givensFinTwo_khatriRao_unitColsFinTwo_ne_zero :
    (givensFinTwo.khatriRao unitColsFinTwo) (0, 0) 1 ≠ 0 := by
  simp only [khatriRao_apply, unitColsFinTwo_apply, ↓reduceIte]
  exact mul_ne_zero givensFinTwo_offDiag_ne_zero (by norm_num)

/-- Positive witness for `IsOrthonormalCols.piKhatriRao` on `Fin 2` using `givensFinTwo`. -/
theorem isOrthonormalCols_piKhatriRao_givensFinTwo :
    (piKhatriRao fun _ : Fin 2 ↦ givensFinTwo).IsOrthonormalCols :=
  IsOrthonormalCols.piKhatriRao fun _ ↦ isOrthonormalCols_givensFinTwo

/-- **Negative sharpness witness on `Fin 2` over `ℝ`**: unit-norm columns in both factors alone do
not imply orthonormal columns of `A.khatriRao B` when neither factor has orthogonal columns. -/
theorem not_isOrthonormalCols_unitColsFinTwo_khatriRao_self :
    ¬ (unitColsFinTwo.khatriRao unitColsFinTwo).IsOrthonormalCols := by
  rw [isOrthonormalCols_iff]
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  rw [transpose_khatriRao_mul_khatriRao_apply, unitColsFinTwo_gram_apply] at h01
  norm_num at h01

/-- Negative witness: `0.khatriRao B` never has orthonormal columns over a nontrivial semiring and
nonempty column index type. -/
theorem not_isOrthonormalCols_zero_khatriRao {m n k R : Type*} [Fintype m] [Fintype n]
    [Nonempty k] [DecidableEq k] [Semiring R] [Nontrivial R] (B : Matrix n k R) :
    ¬ ((0 : Matrix m k R).khatriRao B).IsOrthonormalCols := by
  rw [khatriRao_zero_left]
  exact not_isOrthonormalCols_zero

/-- **Sharpness of `[Nonempty ι]` in `IsOrthonormalCols.piKhatriRao`**: over `ι = Fin 0` and
`k = Fin 2`, every factor vacuously has orthonormal columns, yet `piKhatriRao` is the `1 × 2`
all-ones matrix and fails `IsOrthonormalCols`. -/
theorem not_isOrthonormalCols_piKhatriRao_fin_zero :
    let F : Fin 0 → Matrix (Fin 2) (Fin 2) ℝ := Fin.elim0
    (∀ t : Fin 0, (F t).IsOrthonormalCols) ∧ ¬ (piKhatriRao F).IsOrthonormalCols := by
  refine ⟨fun t ↦ t.elim0, ?_⟩
  rw [isOrthonormalCols_iff]
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  rw [transpose_piKhatriRao_mul_piKhatriRao_apply] at h01
  simp at h01

/-- Combined non-vacuity and sharpness witnesses on `Fin 2` over `ℝ` for `Matrix.khatriRao` and
`Matrix.IsOrthonormalCols`. -/
theorem exists_khatriRao_isOrthonormalCols_fin_two_witnesses :
    (∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsOrthonormalCols ∧ ¬ B.IsOrthonormalCols ∧
        (A.khatriRao B).IsOrthonormalCols ∧ (A.khatriRao B) (0, 0) 1 ≠ 0) ∧
    (∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ c, (Aᵀ * A) c c = 1) ∧ (∀ c, (Bᵀ * B) c c = 1) ∧
        ¬ (A.khatriRao B).IsOrthonormalCols) :=
  ⟨⟨givensFinTwo, unitColsFinTwo, isOrthonormalCols_givensFinTwo,
      not_isOrthonormalCols_unitColsFinTwo,
      isOrthonormalCols_givensFinTwo_khatriRao_unitColsFinTwo,
      givensFinTwo_khatriRao_unitColsFinTwo_ne_zero⟩,
    ⟨unitColsFinTwo, unitColsFinTwo, diag_gram_unitColsFinTwo, diag_gram_unitColsFinTwo,
      not_isOrthonormalCols_unitColsFinTwo_khatriRao_self⟩⟩

end Witnesses

end Matrix
