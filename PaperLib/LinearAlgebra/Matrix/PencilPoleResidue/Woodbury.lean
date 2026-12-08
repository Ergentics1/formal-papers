module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import PaperLib.LinearAlgebra.Matrix.Adjugate
public import PaperLib.LinearAlgebra.Matrix.Woodbury

/-!
# Sherman–Morrison–Woodbury Identity and Low-Rank Parameterized Pole-Residue Expansions

This module develops the general Sherman–Morrison–Woodbury inversion formula, rank-deficiency
criteria for low-rank matrix products, and the parameterized pole-residue expansion with a
constant feedthrough term for affine matrix pencils `A₁ + p • (U * V)` whose perturbation is
factored through a smaller index type `k`.

1. **General Sherman–Morrison–Woodbury identity**: over any commutative ring `R`, for an
   invertible `A : Matrix n n R` and rectangular factors `U : Matrix n k R`, `V : Matrix k n R`,
   `A + U * V` is a unit iff the capacitance matrix `1 + V * A⁻¹ * U` is a unit
   (`Matrix.isUnit_add_mul_iff` from `PaperLib.LinearAlgebra.Matrix.Woodbury`), with inverse
   `(A + U * V)⁻¹ = A⁻¹ - A⁻¹ * U * (1 + V * A⁻¹ * U)⁻¹ * V * A⁻¹`
   (`Matrix.inv_add_mul_eq_woodbury`), specializing `Matrix.det_add_mul` and
   `Matrix.add_mul_mul_inv_eq_sub`. Includes scalar-parameterized (`A + p • (U * V)`), transpose
   (`U * Vᵀ`), and conjugate-transpose (`U * Vᴴ`) variants.
2. **Rank-deficiency criteria**: over a field `K`, if `Fintype.card k < Fintype.card n`, then
   `U * V` has rank at most `Fintype.card k` and cannot be invertible
   (`Matrix.not_isUnit_mul_of_card_lt`, `Matrix.det_mul_eq_zero_of_card_lt` from
   `PaperLib.LinearAlgebra.Matrix.Adjugate`,
   `Matrix.not_isUnit_mul_transpose_of_card_lt`,
   `Matrix.not_isUnit_mul_conjTranspose_of_card_lt`).
3. **Parameterized Woodbury pole-residue expansion with feedthrough**: for
   `C * (A₁ + p • (U * V))⁻¹ * B` with `IsUnit A₁`, Woodbury yields
   `C * A₁⁻¹ * B - p • (C * A₁⁻¹ * U * (1 + p • (V * A₁⁻¹ * U))⁻¹ * V * A₁⁻¹ * B)`.
   When `V * A₁⁻¹ * U = T * diagonal d * T⁻¹` with `IsUnit T` and `∀ i, d i ≠ 0`, the pencil
   `A₁ + p • (U * V)` is invertible iff `∀ i, p ≠ -(d i)⁻¹`, and the transfer expression expands
   as a constant feedthrough `Matrix.woodburyFeedthrough` plus a sum of rank-one simple-pole
   terms `Matrix.woodburyResidue` at poles `νᵢ = -(d i)⁻¹`.
4. **Field-homomorphism and real-to-complex lifting**: compatibility of inversion,
   `Matrix.woodburyFeedthrough`, and the Woodbury expansion with field homomorphisms and `ℝ → ℂ`.
5. **Non-vacuity witnesses**: an explicit `Fin 3` rank-2 (`Fin 2`) rational witness with
   rank-deficient `U * V`, nonzero feedthrough `Φ₀ ≠ 0`, verified pole-residue evaluation away
   from the poles, and verified singularity at `p = -(d 0)⁻¹`.

## Main declarations

* `Matrix.isUnit_add_smul_mul_iff_one_add`: commutative-ring unit criterion for scalar-parameterized
  additive factored updates `A + p • (U * V)` in terms of `1 + p • (V * A⁻¹ * U)`.
* `Matrix.inv_add_mul_eq_woodbury`, `Matrix.inv_add_smul_mul_eq_woodbury`: general
  Sherman–Morrison–Woodbury inverse identities over a commutative ring.
* `Matrix.not_isUnit_mul_of_card_lt`, `Matrix.not_isUnit_mul_transpose_of_card_lt`,
  `Matrix.not_isUnit_mul_conjTranspose_of_card_lt`:
  rank-deficiency singularity criteria for low-rank factored matrices over a field.
* `Matrix.woodburyFeedthrough`, `Matrix.woodburyResidue`: constant feedthrough matrix and
  rank-one pole residues of the low-rank Woodbury expansion.
* `Matrix.mul_inv_add_smul_mul_mul`: parameterized Woodbury transfer identity.
* `Matrix.mul_diagonal_mul_eq_sum_vecMulVec`: outer-product decomposition of `P * diagonal d * Q`.
* `Matrix.isUnit_add_smul_mul_iff_forall_ne_of_diag`: invertibility criterion via poles `-(d i)⁻¹`.
* `Matrix.woodbury_pole_residue_expansion`, `Matrix.woodbury_pole_residue_expansion_transpose`,
  `Matrix.woodbury_pole_residue_expansion_conjTranspose`: pole-residue expansion with feedthrough.
* `Matrix.map_ofReal_mul_inv_add_smul_mul_mul`, `Matrix.woodbury_pole_residue_expansion_ofReal`:
  real-to-complex lifting of the Woodbury transfer identity and pole-residue expansion.
* `Matrix.exists_woodbury_fin3_fin2_witness`: concrete `Fin 3` rank-2 (`Fin 2`) witness.
-/

@[expose] public section

namespace Matrix

/-! ### 1. General Sherman–Morrison–Woodbury Identity -/

section WoodburyCommRing

variable {n k R : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] [CommRing R]

/-- A scalar-parameterized factored update `A + p • (U * V)` of an invertible matrix `A` is a unit
if and only if `1 + p • (V * A⁻¹ * U)` is a unit. -/
theorem isUnit_add_smul_mul_iff_one_add (A : Matrix n n R) (hA : IsUnit A)
    (p : R) (U : Matrix n k R) (V : Matrix k n R) :
    IsUnit (A + p • (U * V)) ↔ IsUnit (1 + p • (V * A⁻¹ * U)) := by
  simpa only [Matrix.smul_mul, Matrix.mul_smul] using isUnit_add_mul_iff (p • U) V hA

/-- **Sherman–Morrison–Woodbury identity**: over any commutative ring, if `A` and
`1 + V * A⁻¹ * U` are units, then
`(A + U * V)⁻¹ = A⁻¹ - A⁻¹ * U * (1 + V * A⁻¹ * U)⁻¹ * V * A⁻¹`. -/
theorem inv_add_mul_eq_woodbury (A : Matrix n n R) (hA : IsUnit A)
    (U : Matrix n k R) (V : Matrix k n R) (hC : IsUnit (1 + V * A⁻¹ * U)) :
    (A + U * V)⁻¹ = A⁻¹ - A⁻¹ * U * (1 + V * A⁻¹ * U)⁻¹ * V * A⁻¹ := by
  have h := add_mul_mul_inv_eq_sub A U 1 V hA isUnit_one (by simpa only [inv_one] using hC)
  simpa only [Matrix.mul_one, inv_one] using h

/-- Variant of `Matrix.inv_add_mul_eq_woodbury` assuming `IsUnit (A + U * V)` directly. -/
theorem inv_add_mul_eq_woodbury_of_isUnit (A : Matrix n n R) (hA : IsUnit A)
    (U : Matrix n k R) (V : Matrix k n R) (hUV : IsUnit (A + U * V)) :
    (A + U * V)⁻¹ = A⁻¹ - A⁻¹ * U * (1 + V * A⁻¹ * U)⁻¹ * V * A⁻¹ :=
  inv_add_mul_eq_woodbury A hA U V ((isUnit_add_mul_iff U V hA).1 hUV)

/-- Parameterized **Sherman–Morrison–Woodbury identity** for `A + p • (U * V)`. -/
theorem inv_add_smul_mul_eq_woodbury (A : Matrix n n R) (hA : IsUnit A)
    (p : R) (U : Matrix n k R) (V : Matrix k n R) (hC : IsUnit (1 + p • (V * A⁻¹ * U))) :
    (A + p • (U * V))⁻¹ =
      A⁻¹ - p • (A⁻¹ * U * (1 + p • (V * A⁻¹ * U))⁻¹ * V * A⁻¹) := by
  have hC' : IsUnit (1 + V * A⁻¹ * (p • U)) := by simpa only [Matrix.mul_smul] using hC
  simpa only [Matrix.smul_mul, Matrix.mul_smul] using inv_add_mul_eq_woodbury A hA (p • U) V hC'

/-- Transpose form of the Sherman–Morrison–Woodbury identity for `A + U * Vᵀ`. -/
theorem inv_add_mul_transpose_eq_woodbury (A : Matrix n n R) (hA : IsUnit A)
    (U V : Matrix n k R) (hC : IsUnit (1 + Vᵀ * A⁻¹ * U)) :
    (A + U * Vᵀ)⁻¹ = A⁻¹ - A⁻¹ * U * (1 + Vᵀ * A⁻¹ * U)⁻¹ * Vᵀ * A⁻¹ :=
  inv_add_mul_eq_woodbury A hA U Vᵀ hC

/-- Parameterized transpose form of the Sherman–Morrison–Woodbury identity for
`A + p • (U * Vᵀ)`. -/
theorem inv_add_smul_mul_transpose_eq_woodbury (A : Matrix n n R) (hA : IsUnit A)
    (p : R) (U V : Matrix n k R) (hC : IsUnit (1 + p • (Vᵀ * A⁻¹ * U))) :
    (A + p • (U * Vᵀ))⁻¹ =
      A⁻¹ - p • (A⁻¹ * U * (1 + p • (Vᵀ * A⁻¹ * U))⁻¹ * Vᵀ * A⁻¹) :=
  inv_add_smul_mul_eq_woodbury A hA p U Vᵀ hC

/-- Conjugate-transpose form of the Sherman–Morrison–Woodbury identity for `A + U * Vᴴ`. -/
theorem inv_add_mul_conjTranspose_eq_woodbury [StarRing R] (A : Matrix n n R) (hA : IsUnit A)
    (U V : Matrix n k R) (hC : IsUnit (1 + Vᴴ * A⁻¹ * U)) :
    (A + U * Vᴴ)⁻¹ = A⁻¹ - A⁻¹ * U * (1 + Vᴴ * A⁻¹ * U)⁻¹ * Vᴴ * A⁻¹ :=
  inv_add_mul_eq_woodbury A hA U Vᴴ hC

/-- Parameterized conjugate-transpose form of the Sherman–Morrison–Woodbury identity for
`A + p • (U * Vᴴ)`. -/
theorem inv_add_smul_mul_conjTranspose_eq_woodbury [StarRing R] (A : Matrix n n R) (hA : IsUnit A)
    (p : R) (U V : Matrix n k R) (hC : IsUnit (1 + p • (Vᴴ * A⁻¹ * U))) :
    (A + p • (U * Vᴴ))⁻¹ =
      A⁻¹ - p • (A⁻¹ * U * (1 + p • (Vᴴ * A⁻¹ * U))⁻¹ * Vᴴ * A⁻¹) :=
  inv_add_smul_mul_eq_woodbury A hA p U Vᴴ hC

/-- Parameterized Woodbury transfer identity over a commutative ring:
`C * (A₁ + p • (U * V))⁻¹ * B` expands into `C * A₁⁻¹ * B` minus a rank-`k` correction. -/
theorem mul_inv_add_smul_mul_mul {nIn nOut : Type*}
    (A₁ : Matrix n n R) (hA₁ : IsUnit A₁) (p : R)
    (U : Matrix n k R) (V : Matrix k n R) (B : Matrix n nIn R) (C : Matrix nOut n R)
    (hC : IsUnit (1 + p • (V * A₁⁻¹ * U))) :
    C * (A₁ + p • (U * V))⁻¹ * B =
      C * A₁⁻¹ * B -
        p • (C * A₁⁻¹ * U * (1 + p • (V * A₁⁻¹ * U))⁻¹ * V * A₁⁻¹ * B) := by
  rw [inv_add_smul_mul_eq_woodbury A₁ hA₁ p U V hC]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- Outer-product expansion of a sandwiched diagonal matrix `P * diagonal d * Q`:
each diagonal entry `d i` weights the rank-one outer product of column `i` of `P` and
row `i` of `Q`. -/
theorem mul_diagonal_mul_eq_sum_vecMulVec {nIn nOut : Type*}
    (P : Matrix nOut k R) (d : k → R) (Q : Matrix k nIn R) :
    P * diagonal d * Q = ∑ i : k, d i • vecMulVec (P.col i) (Q.row i) := by
  ext r c
  rw [Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_diagonal, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, col_apply, row_apply]
  ring

end WoodburyCommRing

/-! ### 2. Rank-Deficiency Criterion for Low-Rank Factored Matrices -/

section RankDeficiency

variable {n k m K : Type*} [Fintype k] [Field K]

/-- The rank of a matrix product `U * V` is at most the inner dimension `Fintype.card k`. -/
theorem rank_mul_le_card [Fintype m] (U : Matrix n k K) (V : Matrix k m K) :
    (U * V).rank ≤ Fintype.card k :=
  (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_card_width U)

/-- A square matrix `U * V` factoring through a strictly smaller index type `k` is never
invertible over a field. -/
theorem not_isUnit_mul_of_card_lt [Fintype n] [DecidableEq n]
    (U : Matrix n k K) (V : Matrix k n K) (hcard : Fintype.card k < Fintype.card n) :
    ¬ IsUnit (U * V) :=
  fun hU ↦ ((isUnit_iff_isUnit_det _).1 hU).ne_zero (det_mul_eq_zero_of_card_lt U V hcard)

/-- Transpose rank-deficiency criterion: if `Fintype.card k < Fintype.card n`, then `U * Vᵀ` is
not invertible over a field. -/
theorem not_isUnit_mul_transpose_of_card_lt [Fintype n] [DecidableEq n]
    (U V : Matrix n k K) (hcard : Fintype.card k < Fintype.card n) :
    ¬ IsUnit (U * Vᵀ) :=
  not_isUnit_mul_of_card_lt U Vᵀ hcard

/-- Conjugate-transpose rank-deficiency criterion: if `Fintype.card k < Fintype.card n`, then
`U * Vᴴ` is not invertible over a field with star involution. -/
theorem not_isUnit_mul_conjTranspose_of_card_lt [Fintype n] [DecidableEq n] [StarRing K]
    (U V : Matrix n k K) (hcard : Fintype.card k < Fintype.card n) :
    ¬ IsUnit (U * Vᴴ) :=
  not_isUnit_mul_of_card_lt U Vᴴ hcard

end RankDeficiency

/-! ### 3. Feedthrough Matrix, Pole Residues, and Woodbury Expansion -/

section FeedthroughDefs

variable {n k nIn nOut R : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
  [CommRing R]

/-- The constant feedthrough matrix
`Φ₀ = C * A₁⁻¹ * B - C * A₁⁻¹ * U * (V * A₁⁻¹ * U)⁻¹ * V * A₁⁻¹ * B`
arising in the pole-residue expansion of `C * (A₁ + p • (U * V))⁻¹ * B`. -/
noncomputable def woodburyFeedthrough (A₁ : Matrix n n R) (U : Matrix n k R) (V : Matrix k n R)
    (B : Matrix n nIn R) (C : Matrix nOut n R) : Matrix nOut nIn R :=
  C * A₁⁻¹ * B - C * A₁⁻¹ * U * (V * A₁⁻¹ * U)⁻¹ * V * A₁⁻¹ * B

/-- Definitional equation for `Matrix.woodburyFeedthrough`. -/
theorem woodburyFeedthrough_def (A₁ : Matrix n n R) (U : Matrix n k R) (V : Matrix k n R)
    (B : Matrix n nIn R) (C : Matrix nOut n R) :
    woodburyFeedthrough A₁ U V B C =
      C * A₁⁻¹ * B - C * A₁⁻¹ * U * (V * A₁⁻¹ * U)⁻¹ * V * A₁⁻¹ * B :=
  rfl

/-- Entrywise formula for `Matrix.woodburyFeedthrough`. -/
theorem woodburyFeedthrough_apply (A₁ : Matrix n n R) (U : Matrix n k R) (V : Matrix k n R)
    (B : Matrix n nIn R) (C : Matrix nOut n R) (r : nOut) (c : nIn) :
    woodburyFeedthrough A₁ U V B C r c =
      (C * A₁⁻¹ * B) r c - (C * A₁⁻¹ * U * (V * A₁⁻¹ * U)⁻¹ * V * A₁⁻¹ * B) r c :=
  rfl

@[simp, grind =]
theorem woodburyFeedthrough_zero_B (A₁ : Matrix n n R) (U : Matrix n k R) (V : Matrix k n R)
    (C : Matrix nOut n R) :
    woodburyFeedthrough A₁ U V (0 : Matrix n nIn R) C = 0 := by
  simp [woodburyFeedthrough]

@[simp, grind =]
theorem woodburyFeedthrough_zero_C (A₁ : Matrix n n R) (U : Matrix n k R) (V : Matrix k n R)
    (B : Matrix n nIn R) :
    woodburyFeedthrough A₁ U V B (0 : Matrix nOut n R) = 0 := by
  simp [woodburyFeedthrough]

@[simp, grind =]
theorem woodburyFeedthrough_zero_U (A₁ : Matrix n n R) (V : Matrix k n R)
    (B : Matrix n nIn R) (C : Matrix nOut n R) :
    woodburyFeedthrough A₁ (0 : Matrix n k R) V B C = C * A₁⁻¹ * B := by
  simp [woodburyFeedthrough]

@[simp, grind =]
theorem woodburyFeedthrough_zero_V (A₁ : Matrix n n R) (U : Matrix n k R)
    (B : Matrix n nIn R) (C : Matrix nOut n R) :
    woodburyFeedthrough A₁ U (0 : Matrix k n R) B C = C * A₁⁻¹ * B := by
  simp [woodburyFeedthrough]

/-- The `i`-th rank-one residue matrix
`Φᵢ = (d i ^ 2)⁻¹ • vecMulVec ((C * A₁⁻¹ * U * T).col i) (fun j ↦ (T⁻¹ * V * A₁⁻¹ * B) i j)`
for the Woodbury pole-residue expansion over a field `K`. -/
noncomputable def woodburyResidue {K : Type*} [Field K]
    (A₁ : Matrix n n K) (U : Matrix n k K) (V : Matrix k n K)
    (B : Matrix n nIn K) (C : Matrix nOut n K)
    (T : Matrix k k K) (d : k → K) (i : k) : Matrix nOut nIn K :=
  ((d i) ^ 2)⁻¹ • vecMulVec ((C * A₁⁻¹ * U * T).col i) (fun j ↦ (T⁻¹ * V * A₁⁻¹ * B) i j)

/-- Definitional equation for `Matrix.woodburyResidue`. -/
theorem woodburyResidue_def {K : Type*} [Field K]
    (A₁ : Matrix n n K) (U : Matrix n k K) (V : Matrix k n K)
    (B : Matrix n nIn K) (C : Matrix nOut n K)
    (T : Matrix k k K) (d : k → K) (i : k) :
    woodburyResidue A₁ U V B C T d i =
      ((d i) ^ 2)⁻¹ •
        vecMulVec ((C * A₁⁻¹ * U * T).col i) (fun j ↦ (T⁻¹ * V * A₁⁻¹ * B) i j) :=
  rfl

/-- Entrywise formula for `Matrix.woodburyResidue`. -/
theorem woodburyResidue_apply {K : Type*} [Field K]
    (A₁ : Matrix n n K) (U : Matrix n k K) (V : Matrix k n K)
    (B : Matrix n nIn K) (C : Matrix nOut n K)
    (T : Matrix k k K) (d : k → K) (i : k) (r : nOut) (c : nIn) :
    woodburyResidue A₁ U V B C T d i r c =
      ((d i) ^ 2)⁻¹ * ((C * A₁⁻¹ * U * T) r i * (T⁻¹ * V * A₁⁻¹ * B) i c) :=
  rfl

@[simp, grind =]
theorem woodburyResidue_zero_B {K : Type*} [Field K]
    (A₁ : Matrix n n K) (U : Matrix n k K) (V : Matrix k n K)
    (C : Matrix nOut n K) (T : Matrix k k K) (d : k → K) (i : k) :
    woodburyResidue A₁ U V (0 : Matrix n nIn K) C T d i = 0 := by
  ext r c
  simp [woodburyResidue, vecMulVec_apply]

@[simp, grind =]
theorem woodburyResidue_zero_C {K : Type*} [Field K]
    (A₁ : Matrix n n K) (U : Matrix n k K) (V : Matrix k n K)
    (B : Matrix n nIn K) (T : Matrix k k K) (d : k → K) (i : k) :
    woodburyResidue A₁ U V B (0 : Matrix nOut n K) T d i = 0 := by
  ext r c
  simp [woodburyResidue]

end FeedthroughDefs

section WoodburyPoleResidue

variable {n k nIn nOut K : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
  [Field K]

private lemma scalar_partial_fraction {p d : K} (hd : d ≠ 0) (hp : 1 + p * d ≠ 0) :
    p * (1 + p * d)⁻¹ = d⁻¹ - (p - (-d⁻¹))⁻¹ * (d ^ 2)⁻¹ := by
  have hden : p - (-d⁻¹) = (1 + p * d) * d⁻¹ := by
    field_simp [hd]
    ring
  rw [hden, mul_inv, inv_inv]
  have hd2 : (d ^ 2)⁻¹ = d⁻¹ * d⁻¹ := by rw [sq, mul_inv]
  rw [hd2]
  field_simp [hd, hp]
  ring

private lemma det_eq_det_diagonal_of_sim {M T : Matrix k k K} {d : k → K}
    (hT : IsUnit T) (hM : M = T * diagonal d * T⁻¹) :
    M.det = (diagonal d).det := by
  have hTT : T.det * (T⁻¹).det = 1 := by
    rw [← det_mul, Matrix.mul_nonsing_inv T ((isUnit_iff_isUnit_det T).1 hT), det_one]
  rw [hM, det_mul, det_mul, mul_right_comm, hTT, one_mul]

private lemma isUnit_of_eq_mul_diagonal_mul_inv {M T : Matrix k k K} {d : k → K}
    (hT : IsUnit T) (hM : M = T * diagonal d * T⁻¹) :
    IsUnit M ↔ ∀ i, d i ≠ 0 := by
  rw [isUnit_iff_isUnit_det, det_eq_det_diagonal_of_sim hT hM, det_diagonal, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, true_implies]

private lemma inv_mul_diagonal_mul_inv {T : Matrix k k K} {d : k → K}
    (hT : IsUnit T) (hd : ∀ i, d i ≠ 0) :
    (T * diagonal d * T⁻¹)⁻¹ = T * diagonal (fun i ↦ (d i)⁻¹) * T⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  have hTT : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T ((isUnit_iff_isUnit_det T).1 hT)
  have hTT' : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T ((isUnit_iff_isUnit_det T).1 hT)
  have hDD : diagonal d * diagonal (fun i ↦ (d i)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (hd i)]
    · simp [hij]
  calc
    (T * diagonal d * T⁻¹) * (T * diagonal (fun i ↦ (d i)⁻¹) * T⁻¹)
        = T * (diagonal d * ((T⁻¹ * T) * diagonal (fun i ↦ (d i)⁻¹))) * T⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = T * (diagonal d * diagonal (fun i ↦ (d i)⁻¹)) * T⁻¹ := by rw [hTT, Matrix.one_mul]
    _ = T * T⁻¹ := by rw [hDD, Matrix.mul_one]
    _ = 1 := hTT'

private lemma one_add_smul_eq_mul_diagonal_mul_inv {M T : Matrix k k K} {d : k → K} {p : K}
    (hT : IsUnit T) (hM : M = T * diagonal d * T⁻¹) :
    1 + p • M = T * diagonal (fun i ↦ 1 + p * d i) * T⁻¹ := by
  have hTT' : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T ((isUnit_iff_isUnit_det T).1 hT)
  have hdiag : (1 : Matrix k k K) + p • diagonal d = diagonal (fun i ↦ 1 + p * d i) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  calc
    1 + p • M = T * 1 * T⁻¹ + T * (p • diagonal d) * T⁻¹ := by
          rw [Matrix.mul_one, hTT', hM, Matrix.mul_smul, Matrix.smul_mul]
    _ = T * (1 + p • diagonal d) * T⁻¹ := by rw [Matrix.mul_add, Matrix.add_mul]
    _ = T * diagonal (fun i ↦ 1 + p * d i) * T⁻¹ := by rw [hdiag]

/-- Invertibility criterion for `A₁ + p • (U * V)` when the capacitance kernel `V * A₁⁻¹ * U` is
diagonalizable with nonzero eigenvalues `d i`: the pencil is invertible if and only if `p` avoids
every pole `-(d i)⁻¹`. -/
theorem isUnit_add_smul_mul_iff_forall_ne_of_diag
    {A₁ : Matrix n n K} {U : Matrix n k K} {V : Matrix k n K}
    {T : Matrix k k K} {d : k → K} {p : K}
    (hA₁ : IsUnit A₁) (hT : IsUnit T)
    (hdiag : V * A₁⁻¹ * U = T * diagonal d * T⁻¹) (hd : ∀ i, d i ≠ 0) :
    IsUnit (A₁ + p • (U * V)) ↔ ∀ i, p ≠ -(d i)⁻¹ := by
  rw [isUnit_add_smul_mul_iff_one_add A₁ hA₁ p U V,
    isUnit_of_eq_mul_diagonal_mul_inv hT (one_add_smul_eq_mul_diagonal_mul_inv hT hdiag)]
  refine forall_congr' fun i ↦ ?_
  constructor
  · intro hp heq
    apply hp
    rw [heq]
    field_simp [hd i]
    ring
  · intro hp hzero
    apply hp
    have : p * d i = -1 := eq_neg_of_add_eq_zero_right hzero
    simpa [mul_assoc, mul_inv_cancel₀ (hd i)] using congrArg (· * (d i)⁻¹) this

/-- **Parameterized Woodbury pole-residue expansion with feedthrough**: given invertible `A₁` and a
diagonalization `V * A₁⁻¹ * U = T * diagonal d * T⁻¹` with `IsUnit T` and nonzero eigenvalues
`d i ≠ 0`, whenever `1 + p * d i ≠ 0` for all `i`,
`C * (A₁ + p • (U * V))⁻¹ * B = Φ₀ + ∑ i, (p - (-(d i)⁻¹))⁻¹ • Φᵢ`,
where `Φ₀ = C * A₁⁻¹ * B - C * A₁⁻¹ * U * (V * A₁⁻¹ * U)⁻¹ * V * A₁⁻¹ * B` and
`Φᵢ = (d i ^ 2)⁻¹ • vecMulVec ((C * A₁⁻¹ * U * T).col i) (fun j ↦ (T⁻¹ * V * A₁⁻¹ * B) i j)`. -/
theorem woodbury_pole_residue_expansion
    {A₁ : Matrix n n K} {U : Matrix n k K} {V : Matrix k n K}
    {B : Matrix n nIn K} {C : Matrix nOut n K} {T : Matrix k k K} {d : k → K} {p : K}
    (hA₁ : IsUnit A₁) (hT : IsUnit T)
    (hdiag : V * A₁⁻¹ * U = T * diagonal d * T⁻¹)
    (hd : ∀ i, d i ≠ 0) (hp : ∀ i, 1 + p * d i ≠ 0) :
    C * (A₁ + p • (U * V))⁻¹ * B =
      (C * A₁⁻¹ * B - C * A₁⁻¹ * U * (V * A₁⁻¹ * U)⁻¹ * V * A₁⁻¹ * B) +
        ∑ i : k, (p - (-(d i)⁻¹))⁻¹ •
          (((d i) ^ 2)⁻¹ •
            vecMulVec ((C * A₁⁻¹ * U * T).col i) (fun j ↦ (T⁻¹ * V * A₁⁻¹ * B) i j)) := by
  have h1p := one_add_smul_eq_mul_diagonal_mul_inv (p := p) hT hdiag
  have hunit : IsUnit (1 + p • (V * A₁⁻¹ * U)) :=
    (isUnit_of_eq_mul_diagonal_mul_inv hT h1p).2 hp
  have hinv_p : (1 + p • (V * A₁⁻¹ * U))⁻¹ = T * diagonal (fun i ↦ (1 + p * d i)⁻¹) * T⁻¹ := by
    rw [h1p, inv_mul_diagonal_mul_inv hT hp]
  have hinv_M : (V * A₁⁻¹ * U)⁻¹ = T * diagonal (fun i ↦ (d i)⁻¹) * T⁻¹ := by
    rw [hdiag, inv_mul_diagonal_mul_inv hT hd]
  rw [mul_inv_add_smul_mul_mul A₁ hA₁ p U V B C hunit, hinv_p, hinv_M]
  set P : Matrix nOut k K := C * A₁⁻¹ * U * T
  set Q : Matrix k nIn K := T⁻¹ * V * A₁⁻¹ * B
  have hP1 : C * A₁⁻¹ * U * (T * diagonal (fun i ↦ (1 + p * d i)⁻¹) * T⁻¹) * V * A₁⁻¹ * B =
      P * diagonal (fun i ↦ (1 + p * d i)⁻¹) * Q := by simp only [P, Q, Matrix.mul_assoc]
  have hP2 : C * A₁⁻¹ * U * (T * diagonal (fun i ↦ (d i)⁻¹) * T⁻¹) * V * A₁⁻¹ * B =
      P * diagonal (fun i ↦ (d i)⁻¹) * Q := by simp only [P, Q, Matrix.mul_assoc]
  rw [hP1, hP2]
  have hsmul : p • (P * diagonal (fun i ↦ (1 + p * d i)⁻¹) * Q) =
      P * diagonal (fun i ↦ p * (1 + p * d i)⁻¹) * Q := by
    have hdp : p • diagonal (fun i ↦ (1 + p * d i)⁻¹) =
        diagonal (fun i ↦ p * (1 + p * d i)⁻¹) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, hdp]
  rw [hsmul, mul_diagonal_mul_eq_sum_vecMulVec P (fun i ↦ p * (1 + p * d i)⁻¹) Q,
    mul_diagonal_mul_eq_sum_vecMulVec P (fun i ↦ (d i)⁻¹) Q]
  have hsum :
      ∑ i : k, (p * (1 + p * d i)⁻¹) • vecMulVec (P.col i) (Q.row i) =
        ∑ i : k, (d i)⁻¹ • vecMulVec (P.col i) (Q.row i) -
          ∑ i : k, (p - (-(d i)⁻¹))⁻¹ •
            (((d i) ^ 2)⁻¹ • vecMulVec (P.col i) (Q.row i)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [scalar_partial_fraction (hd i) (hp i), sub_smul, smul_smul]
  rw [hsum]
  change C * A₁⁻¹ * B - _ = (C * A₁⁻¹ * B - _) +
    ∑ i : k, (p - (-(d i)⁻¹))⁻¹ • (((d i) ^ 2)⁻¹ • vecMulVec (P.col i) (Q.row i))
  abel

/-- Named form of `Matrix.woodbury_pole_residue_expansion` in terms of
`Matrix.woodburyFeedthrough` and `Matrix.woodburyResidue`. -/
theorem woodbury_pole_residue_expansion_eq_feedthrough_add_sum
    {A₁ : Matrix n n K} {U : Matrix n k K} {V : Matrix k n K}
    {B : Matrix n nIn K} {C : Matrix nOut n K} {T : Matrix k k K} {d : k → K} {p : K}
    (hA₁ : IsUnit A₁) (hT : IsUnit T)
    (hdiag : V * A₁⁻¹ * U = T * diagonal d * T⁻¹)
    (hd : ∀ i, d i ≠ 0) (hp : ∀ i, 1 + p * d i ≠ 0) :
    C * (A₁ + p • (U * V))⁻¹ * B =
      woodburyFeedthrough A₁ U V B C +
        ∑ i : k, (p - (-(d i)⁻¹))⁻¹ • woodburyResidue A₁ U V B C T d i :=
  woodbury_pole_residue_expansion hA₁ hT hdiag hd hp

/-- Transpose form of the Woodbury pole-residue expansion for `A₁ + p • (U * Vᵀ)`. -/
theorem woodbury_pole_residue_expansion_transpose
    {A₁ : Matrix n n K} {U V : Matrix n k K}
    {B : Matrix n nIn K} {C : Matrix nOut n K} {T : Matrix k k K} {d : k → K} {p : K}
    (hA₁ : IsUnit A₁) (hT : IsUnit T)
    (hdiag : Vᵀ * A₁⁻¹ * U = T * diagonal d * T⁻¹)
    (hd : ∀ i, d i ≠ 0) (hp : ∀ i, 1 + p * d i ≠ 0) :
    C * (A₁ + p • (U * Vᵀ))⁻¹ * B =
      (C * A₁⁻¹ * B - C * A₁⁻¹ * U * (Vᵀ * A₁⁻¹ * U)⁻¹ * Vᵀ * A₁⁻¹ * B) +
        ∑ i : k, (p - (-(d i)⁻¹))⁻¹ •
          (((d i) ^ 2)⁻¹ •
            vecMulVec ((C * A₁⁻¹ * U * T).col i) (fun j ↦ (T⁻¹ * Vᵀ * A₁⁻¹ * B) i j)) :=
  woodbury_pole_residue_expansion hA₁ hT hdiag hd hp

/-- Conjugate-transpose form of the Woodbury pole-residue expansion for `A₁ + p • (U * Vᴴ)`. -/
theorem woodbury_pole_residue_expansion_conjTranspose [StarRing K]
    {A₁ : Matrix n n K} {U V : Matrix n k K}
    {B : Matrix n nIn K} {C : Matrix nOut n K} {T : Matrix k k K} {d : k → K} {p : K}
    (hA₁ : IsUnit A₁) (hT : IsUnit T)
    (hdiag : Vᴴ * A₁⁻¹ * U = T * diagonal d * T⁻¹)
    (hd : ∀ i, d i ≠ 0) (hp : ∀ i, 1 + p * d i ≠ 0) :
    C * (A₁ + p • (U * Vᴴ))⁻¹ * B =
      (C * A₁⁻¹ * B - C * A₁⁻¹ * U * (Vᴴ * A₁⁻¹ * U)⁻¹ * Vᴴ * A₁⁻¹ * B) +
        ∑ i : k, (p - (-(d i)⁻¹))⁻¹ •
          (((d i) ^ 2)⁻¹ •
            vecMulVec ((C * A₁⁻¹ * U * T).col i) (fun j ↦ (T⁻¹ * Vᴴ * A₁⁻¹ * B) i j)) :=
  woodbury_pole_residue_expansion hA₁ hT hdiag hd hp

end WoodburyPoleResidue

/-! ### 4. Field-Homomorphism and Real-to-Complex Lifting -/

section Lifting

variable {n k nIn nOut : Type*} [Fintype n] [DecidableEq n] [Fintype k]

private lemma map_mul_hom {p q r : Type*} [Fintype q] {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (A : Matrix p q K) (B : Matrix q r K) :
    (A * B).map f = A.map f * B.map f := by
  ext i j
  simp [Matrix.mul_apply, map_sum, map_mul]

private lemma map_nonsing_inv_of_fieldHom {p : Type*} [Fintype p] [DecidableEq p]
    {K L : Type*} [Field K] [Field L] (f : K →+* L) (M : Matrix p p K) :
    M⁻¹.map f = (M.map f)⁻¹ := by
  by_cases hM : IsUnit M.det
  · refine (Matrix.inv_eq_right_inv ?_).symm
    calc
      M.map f * M⁻¹.map f = (M * M⁻¹).map f := (map_mul_hom f M M⁻¹).symm
      _ = (1 : Matrix p p K).map f := by rw [Matrix.mul_nonsing_inv M hM]
      _ = 1 := by ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · have hM' : ¬ IsUnit (M.map f).det := by
      have hdet : (M.map f).det = f M.det := (RingHom.map_det f M).symm
      rw [hdet]
      intro hu
      exact hM (isUnit_iff_ne_zero.2 fun hz ↦ (isUnit_iff_ne_zero.1 hu) (by rw [hz, map_zero]))
    rw [nonsing_inv_apply_not_isUnit _ hM, nonsing_inv_apply_not_isUnit _ hM']
    ext i j
    simp

/-- A field homomorphism commutes with `Matrix.woodburyFeedthrough`. -/
theorem map_woodburyFeedthrough [DecidableEq k] {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (A₁ : Matrix n n K) (U : Matrix n k K) (V : Matrix k n K)
    (B : Matrix n nIn K) (C : Matrix nOut n K) :
    (woodburyFeedthrough A₁ U V B C).map f =
      woodburyFeedthrough (A₁.map f) (U.map f) (V.map f) (B.map f) (C.map f) := by
  have hsub (X Y : Matrix nOut nIn K) : (X - Y).map f = X.map f - Y.map f := by
    ext r c; simp
  simp only [woodburyFeedthrough, hsub, map_mul_hom f, map_nonsing_inv_of_fieldHom f]

/-- Real-to-complex lifting of the parameterized Woodbury transfer expression. -/
theorem map_ofReal_mul_inv_add_smul_mul_mul
    (A₁ : Matrix n n ℝ) (U : Matrix n k ℝ) (V : Matrix k n ℝ)
    (B : Matrix n nIn ℝ) (C : Matrix nOut n ℝ) (p : ℝ) :
    (C * (A₁ + p • (U * V))⁻¹ * B).map Complex.ofReal =
      C.map Complex.ofReal *
        (A₁.map Complex.ofReal + (p : ℂ) • (U.map Complex.ofReal * V.map Complex.ofReal))⁻¹ *
        B.map Complex.ofReal := by
  have h1 : (C * (A₁ + p • (U * V))⁻¹ * B).map Complex.ofRealHom =
      C.map Complex.ofRealHom *
        ((A₁ + p • (U * V)).map Complex.ofRealHom)⁻¹ * B.map Complex.ofRealHom := by
    rw [map_mul_hom Complex.ofRealHom, map_mul_hom Complex.ofRealHom,
      map_nonsing_inv_of_fieldHom Complex.ofRealHom]
  have h2 : (A₁ + p • (U * V)).map Complex.ofRealHom =
      A₁.map Complex.ofReal + (p : ℂ) • (U.map Complex.ofReal * V.map Complex.ofReal) := by
    ext i j
    have hUV : (U.map Complex.ofReal * V.map Complex.ofReal) i j =
        Complex.ofRealHom ((U * V) i j) := by
      change (U.map Complex.ofRealHom * V.map Complex.ofRealHom) i j = _
      rw [← map_mul_hom Complex.ofRealHom U V]
      rfl
    simp [hUV, smul_eq_mul]
  exact h1.trans (by rw [h2]; rfl)

/-- Complex Woodbury pole-residue expansion for real system matrices `(A₁, U, V, B, C)` whose
lifted capacitance kernel `(V * A₁⁻¹ * U).map Complex.ofReal` is diagonalized over `ℂ`. -/
theorem woodbury_pole_residue_expansion_ofReal [DecidableEq k]
    {A₁ : Matrix n n ℝ} {U : Matrix n k ℝ} {V : Matrix k n ℝ}
    {B : Matrix n nIn ℝ} {C : Matrix nOut n ℝ}
    {T : Matrix k k ℂ} {d : k → ℂ} {p : ℂ}
    (hA₁ : IsUnit A₁) (hT : IsUnit T)
    (hdiag : (V * A₁⁻¹ * U).map Complex.ofReal = T * diagonal d * T⁻¹)
    (hd : ∀ i, d i ≠ 0) (hp : ∀ i, 1 + p * d i ≠ 0) :
    C.map Complex.ofReal *
      (A₁.map Complex.ofReal + p • (U.map Complex.ofReal * V.map Complex.ofReal))⁻¹ *
      B.map Complex.ofReal =
      (woodburyFeedthrough A₁ U V B C).map Complex.ofReal +
        ∑ i : k, (p - (-(d i)⁻¹))⁻¹ •
          woodburyResidue (A₁.map Complex.ofReal) (U.map Complex.ofReal) (V.map Complex.ofReal)
            (B.map Complex.ofReal) (C.map Complex.ofReal) T d i := by
  have hA₁C : IsUnit (A₁.map Complex.ofReal) := by
    rw [isUnit_iff_isUnit_det] at hA₁ ⊢
    have hdet : (A₁.map Complex.ofReal).det = Complex.ofReal A₁.det :=
      (RingHom.map_det Complex.ofRealHom A₁).symm
    rw [hdet]
    exact hA₁.map Complex.ofRealHom
  have hdiagC : V.map Complex.ofReal * (A₁.map Complex.ofReal)⁻¹ * U.map Complex.ofReal =
      T * diagonal d * T⁻¹ := by
    have hker : (V * A₁⁻¹ * U).map Complex.ofRealHom =
        V.map Complex.ofRealHom * (A₁.map Complex.ofRealHom)⁻¹ * U.map Complex.ofRealHom := by
      rw [map_mul_hom, map_mul_hom, map_nonsing_inv_of_fieldHom]
    exact hker.symm.trans hdiag
  have hfeed : (woodburyFeedthrough A₁ U V B C).map Complex.ofReal =
      woodburyFeedthrough (A₁.map Complex.ofReal) (U.map Complex.ofReal) (V.map Complex.ofReal)
        (B.map Complex.ofReal) (C.map Complex.ofReal) :=
    map_woodburyFeedthrough Complex.ofRealHom A₁ U V B C
  rw [hfeed]
  exact woodbury_pole_residue_expansion_eq_feedthrough_add_sum hA₁C hT hdiagC hd hp

end Lifting

/-! ### 5. Concrete `Fin 3` Rank-2 (`Fin 2`) Positive and Negative Witnesses -/

section Witnesses

/-- Active positive and negative witnesses on `Fin 3` with inner rank `Fin 2` over `ℚ`:
* `A₁ = 1` is invertible, while `U * V` is rank-deficient (`2 < 3`, so `¬ IsUnit (U * V)`);
* `V * A₁⁻¹ * U = diagonal ![2, 3]` has distinct nonzero eigenvalues `d = ![2, 3]`;
* `woodburyFeedthrough A₁ U V 1 1 ≠ 0` (the `(2, 2)` entry equals `1`);
* at `p = 1`, `A₁ + p • (U * V)` is invertible and matches the Woodbury pole-residue expansion;
* at the pole `p = -1/2 = -(d 0)⁻¹`, `¬ IsUnit (A₁ + p • (U * V))`. -/
theorem exists_woodbury_fin3_fin2_witness :
    ∃ (A₁ : Matrix (Fin 3) (Fin 3) ℚ) (U : Matrix (Fin 3) (Fin 2) ℚ)
      (V : Matrix (Fin 2) (Fin 3) ℚ) (T : Matrix (Fin 2) (Fin 2) ℚ) (d : Fin 2 → ℚ),
      IsUnit A₁ ∧ ¬ IsUnit (U * V) ∧ IsUnit T ∧
      V * A₁⁻¹ * U = T * diagonal d * T⁻¹ ∧ (∀ i, d i ≠ 0) ∧
      woodburyFeedthrough A₁ U V (1 : Matrix (Fin 3) (Fin 3) ℚ)
        (1 : Matrix (Fin 3) (Fin 3) ℚ) ≠ 0 ∧
      IsUnit (A₁ + (1 : ℚ) • (U * V)) ∧
      (1 : Matrix (Fin 3) (Fin 3) ℚ) * (A₁ + (1 : ℚ) • (U * V))⁻¹ *
        (1 : Matrix (Fin 3) (Fin 3) ℚ) =
        woodburyFeedthrough A₁ U V 1 1 +
          ∑ i : Fin 2, ((1 : ℚ) - (-(d i)⁻¹))⁻¹ • woodburyResidue A₁ U V 1 1 T d i ∧
      ¬ IsUnit (A₁ + (-(d 0)⁻¹) • (U * V)) := by
  let A₁ : Matrix (Fin 3) (Fin 3) ℚ := 1
  let U : Matrix (Fin 3) (Fin 2) ℚ := Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
  let d : Fin 2 → ℚ := ![2, 3]
  let V : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of fun i j ↦ if i.val = j.val then d i else 0
  let T : Matrix (Fin 2) (Fin 2) ℚ := 1
  have hA₁ : IsUnit A₁ := isUnit_one
  have hT : IsUnit T := isUnit_one
  have hUV : ¬ IsUnit (U * V) := not_isUnit_mul_of_card_lt U V (by simp)
  have hd : ∀ i, d i ≠ 0 := by intro i; fin_cases i <;> norm_num [d]
  have hdiag : V * A₁⁻¹ * U = T * diagonal d * T⁻¹ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A₁, U, V, T, d, Matrix.mul_apply, Fin.sum_univ_three]
  have hp1 : ∀ i, 1 + (1 : ℚ) * d i ≠ 0 := by intro i; fin_cases i <;> norm_num [d]
  have hunit1 : IsUnit (A₁ + (1 : ℚ) • (U * V)) := by
    rw [isUnit_add_smul_mul_iff_forall_ne_of_diag hA₁ hT hdiag hd]
    intro i; fin_cases i <;> norm_num [d]
  have hpole : ¬ IsUnit (A₁ + (-(d 0)⁻¹) • (U * V)) := by
    rw [isUnit_add_smul_mul_iff_forall_ne_of_diag hA₁ hT hdiag hd]
    push Not
    exact ⟨0, rfl⟩
  have hfeed_ne :
      woodburyFeedthrough A₁ U V (1 : Matrix (Fin 3) (Fin 3) ℚ)
        (1 : Matrix (Fin 3) (Fin 3) ℚ) ≠ 0 := by
    intro h0
    have h22 := congrFun (congrFun h0 2) 2
    have hU2 : ∀ j : Fin 2, U 2 j = 0 := by intro j; fin_cases j <;> simp [U]
    have hzero : (U * ((V * A₁⁻¹ * U)⁻¹ * V * A₁⁻¹)) 2 2 = 0 := by
      simp [Matrix.mul_apply, hU2]
    rw [woodburyFeedthrough_apply] at h22
    simp only [A₁, inv_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc] at h22 hzero
    rw [hzero] at h22
    simp at h22
  have hexp :=
    woodbury_pole_residue_expansion_eq_feedthrough_add_sum
      (B := (1 : Matrix (Fin 3) (Fin 3) ℚ)) (C := (1 : Matrix (Fin 3) (Fin 3) ℚ))
      hA₁ hT hdiag hd hp1
  exact ⟨A₁, U, V, T, d, hA₁, hUV, hT, hdiag, hd, hfeed_ne, hunit1, hexp, hpole⟩

end Witnesses

end Matrix
