module

public import PaperLib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.OfReal

/-!
# Coupled Block Generalized Eigenpairs, Schur Condensation, and Real-to-Complex Lifting

This module develops reusable linear-algebraic infrastructure for coupled `2 × 2` block generalized
eigenvalue problems and real-to-complex lifting of positive (semi)definiteness, building directly on
`PaperLib.LinearAlgebra.Matrix.SchurComplement`, `TauCeti.LinearAlgebra.Matrix.OfReal`,
`TauCeti.LinearAlgebra.Eigenspace.Matrix`, and `PaperLib.NumericalAnalysis.SaddlePoint.Spectral`:

1. **Coupled block generalized eigenpairs and sign invariance**:
   `Matrix.IsBlockGeneralizedEigenpair K S L G H lam x y` models the coupled system
   `x ≠ 0`, `K *ᵥ x + L *ᵥ y = lam • (S *ᵥ x)`, `G *ᵥ y = H *ᵥ x` over any semiring `R`. It
   provides definitional/projection APIs, scalar invariance, `RingHom` / `Complex.ofReal` lifting,
   equivalence with kernel vectors of the `2 × 2` block pencil `fromBlocks (K - lam • S) L (-H) G`,
   and sign invariance under negating the auxiliary equation `(G, H) ↦ (-G, -H)`.
2. **Block Schur condensation matrix and determinant factorization**:
   `Matrix.blockSchurMatrix K L G H := K + L * G⁻¹ * H`, its identification with the generalized
   `(2,2)` Schur complement `genSchurComplement₂₂ K L (-H) G⁻¹` (and
   `genSchurComplement₂₂ K L H (-G⁻¹)`), unconditional sign invariance `blockSchurMatrix_neg`,
   transpose/conjugate-transpose and complexification equivariance (`blockSchurMatrix_map_ofReal`),
   and the Schur determinant factorizations `det_fromBlocks_neg_eq_det_mul_blockSchurMatrix` and
   `det_fromBlocks_eq_det_mul_blockSchurMatrix`.
3. **Schur condensation, standard eigenproblem reduction, and spectral existence**:
   when `G` is invertible, eliminating `y = G⁻¹ *ᵥ (H *ᵥ x)` reduces `IsBlockGeneralizedEigenpair`
   to the condensed generalized eigenproblem `blockSchurMatrix K L G H *ᵥ x = lam • (S *ᵥ x)`
   (`isBlockGeneralizedEigenpair_iff_condensed`,
   `exists_isBlockGeneralizedEigenpair_iff_condensed`). When `S` is also invertible, it reduces to
   the standard eigenproblem for `S⁻¹ * blockSchurMatrix K L G H` (`condensed_mulVec_iff_standard`,
   `exists_isBlockGeneralizedEigenpair_iff_standard`,
   `exists_isBlockGeneralizedEigenpair_iff_hasEigenvector`,
   `exists_isBlockGeneralizedEigenpair_iff_mem_spectrum`). Over a field with `G` invertible alone,
   existence of an eigenpair at `lam` is equivalent to determinant vanishing
   (`exists_isBlockGeneralizedEigenpair_iff_det_eq_zero`,
   `exists_isBlockGeneralizedEigenpair_iff_det_fromBlocks_eq_zero`), and over any algebraically
   closed field on a nonempty index type `m` with `IsUnit G` and `IsUnit S`, at least one coupled
   eigenpair exists unconditionally (`exists_isBlockGeneralizedEigenpair_of_isAlgClosed`, and over
   `ℂ` for real matrices `exists_isBlockGeneralizedEigenpair_map_ofReal`).
4. **Real-to-complex `PosSemidef`/`PosDef` lifting and shifted positive-definiteness**:
   exact equivalences `(A.map Complex.ofReal).PosSemidef ↔ A.PosSemidef` and
   `(A.map Complex.ofReal).PosDef ↔ A.PosDef` (together with `PosSemidef.map_re`,
   `PosSemidef.map_ofReal`, `PosDef.map_ofReal`, `PosDef.isUnit_map_ofReal`,
   `PosDef.isUnit_det_map_ofReal`), non-definiteness of `-A` for positive-semidefinite `A` on a
   nonempty index type (`not_posDef_neg_of_posSemidef`), positive-definiteness of `c • M + D`
   (`posDef_smul_add_of_posDef_of_posSemidef`, `posDef_smul_add_iff_pos`), and sharp shifted
   positive-definiteness characterizations `(α ^ 2 • M + D).PosDef ↔ α ≠ 0` over `ℝ` and lifted to
   `ℂ` (`posDef_sq_smul_add_iff`, `posDef_sq_smul_add_map_ofReal_iff`,
   `posDef_ofReal_sq_smul_add_map_ofReal_iff`, `isUnit_sq_smul_add_map_ofReal`).
5. **Non-vacuity and sharpness witnesses**:
   explicit `Fin 2` witnesses covering positive/negative coupled block eigenpairs, sign invariance,
   real-to-complex `PosDef` lifting, `not_posDef_neg_of_posSemidef`, and the `2 × 2` graph Laplacian
   sharpness witness separating `α ≠ 0` from the singular case `α = 0`.

## Main declarations

* `Matrix.IsBlockGeneralizedEigenpair`, `Matrix.isBlockGeneralizedEigenpair_def`,
  `Matrix.isBlockGeneralizedEigenpair_iff`, `Matrix.isBlockGeneralizedEigenpair_neg_iff`,
  `Matrix.isBlockGeneralizedEigenpair_iff_fromBlocks_mulVec_eq_zero`,
  `Matrix.IsBlockGeneralizedEigenpair.smul_of_isUnit`,
  `Matrix.IsBlockGeneralizedEigenpair.smul`,
  `Matrix.IsBlockGeneralizedEigenpair.map_ringHom`,
  `Matrix.IsBlockGeneralizedEigenpair.map_ofReal`.
* `Matrix.blockSchurMatrix`, `Matrix.blockSchurMatrix_def`, `Matrix.blockSchurMatrix_apply`,
  `Matrix.blockSchurMatrix_zero_left`, `Matrix.blockSchurMatrix_zero_right`,
  `Matrix.blockSchurMatrix_eq_genSchurComplement₂₂`,
  `Matrix.blockSchurMatrix_eq_genSchurComplement₂₂_neg_inv`,
  `Matrix.blockSchurMatrix_neg`, `Matrix.transpose_blockSchurMatrix`,
  `Matrix.conjTranspose_blockSchurMatrix`, `Matrix.blockSchurMatrix_map_ofReal`,
  `Matrix.det_fromBlocks_neg_eq_det_mul_blockSchurMatrix`,
  `Matrix.det_fromBlocks_eq_det_mul_blockSchurMatrix`.
* `Matrix.isBlockGeneralizedEigenpair_iff_condensed`,
  `Matrix.exists_isBlockGeneralizedEigenpair_iff_condensed`,
  `Matrix.condensed_mulVec_iff_standard`,
  `Matrix.exists_isBlockGeneralizedEigenpair_iff_standard`,
  `Matrix.exists_isBlockGeneralizedEigenpair_iff_hasEigenvector`,
  `Matrix.exists_isBlockGeneralizedEigenpair_iff_mem_spectrum`,
  `Matrix.exists_isBlockGeneralizedEigenpair_iff_det_eq_zero`,
  `Matrix.exists_isBlockGeneralizedEigenpair_iff_det_fromBlocks_eq_zero`,
  `Matrix.exists_isBlockGeneralizedEigenpair_of_isAlgClosed`,
  `Matrix.exists_isBlockGeneralizedEigenpair_map_ofReal`.
* `Matrix.PosSemidef.map_re`, `Matrix.PosSemidef.map_ofReal`,
  `Matrix.posSemidef_map_ofReal_iff`, `Matrix.PosDef.map_ofReal`,
  `Matrix.posDef_map_ofReal_iff`, `Matrix.PosDef.isUnit_map_ofReal`,
  `Matrix.PosDef.isUnit_det_map_ofReal`, `Matrix.not_posDef_neg_of_posSemidef`,
  `Matrix.posDef_smul_add_of_posDef_of_posSemidef`, `Matrix.posDef_smul_add_iff_pos`,
  `Matrix.posDef_sq_smul_add_iff`, `Matrix.posDef_sq_smul_add_map_ofReal_iff`,
  `Matrix.posDef_ofReal_sq_smul_add_map_ofReal_iff`, `Matrix.isUnit_sq_smul_add_map_ofReal`.
* `Matrix.exists_isBlockGeneralizedEigenpair_fin_two`,
  `Matrix.exists_posDef_map_ofReal_witness_fin_two`,
  `Matrix.exists_posDef_sq_smul_add_witness_fin_two`.
-/

public section

open scoped ComplexOrder Matrix

namespace Matrix

/-! ### 1. Coupled block generalized eigenpairs -/

section BlockEigenpairBasic

variable {m n R : Type*} [Semiring R] [Fintype m] [Fintype n]

/-- A coupled block generalized eigenpair `(lam, x, y)` for the block system
`K *ᵥ x + L *ᵥ y = lam • (S *ᵥ x)` and `G *ᵥ y = H *ᵥ x` with primary eigenvector `x ≠ 0`. -/
def IsBlockGeneralizedEigenpair (K S : Matrix m m R) (L : Matrix m n R) (G : Matrix n n R)
    (H : Matrix n m R) (lam : R) (x : m → R) (y : n → R) : Prop :=
  x ≠ 0 ∧ K *ᵥ x + L *ᵥ y = lam • (S *ᵥ x) ∧ G *ᵥ y = H *ᵥ x

/-- Definitional expansion of `Matrix.IsBlockGeneralizedEigenpair`. -/
theorem isBlockGeneralizedEigenpair_def (K S : Matrix m m R) (L : Matrix m n R)
    (G : Matrix n n R) (H : Matrix n m R) (lam : R) (x : m → R) (y : n → R) :
    IsBlockGeneralizedEigenpair K S L G H lam x y ↔
      x ≠ 0 ∧ K *ᵥ x + L *ᵥ y = lam • (S *ᵥ x) ∧ G *ᵥ y = H *ᵥ x :=
  Iff.rfl

@[simp, grind =]
theorem isBlockGeneralizedEigenpair_iff (K S : Matrix m m R) (L : Matrix m n R)
    (G : Matrix n n R) (H : Matrix n m R) (lam : R) (x : m → R) (y : n → R) :
    IsBlockGeneralizedEigenpair K S L G H lam x y ↔
      x ≠ 0 ∧ K *ᵥ x + L *ᵥ y = lam • (S *ᵥ x) ∧ G *ᵥ y = H *ᵥ x :=
  Iff.rfl

/-- The primary component `x` of a coupled block generalized eigenpair is nonzero. -/
theorem IsBlockGeneralizedEigenpair.ne_zero {K S : Matrix m m R} {L : Matrix m n R}
    {G : Matrix n n R} {H : Matrix n m R} {lam : R} {x : m → R} {y : n → R}
    (h : IsBlockGeneralizedEigenpair K S L G H lam x y) : x ≠ 0 :=
  h.1

/-- First block equation `K *ᵥ x + L *ᵥ y = lam • (S *ᵥ x)` of a coupled eigenpair. -/
theorem IsBlockGeneralizedEigenpair.eq_first {K S : Matrix m m R} {L : Matrix m n R}
    {G : Matrix n n R} {H : Matrix n m R} {lam : R} {x : m → R} {y : n → R}
    (h : IsBlockGeneralizedEigenpair K S L G H lam x y) : K *ᵥ x + L *ᵥ y = lam • (S *ᵥ x) :=
  h.2.1

/-- Auxiliary block equation `G *ᵥ y = H *ᵥ x` of a coupled eigenpair. -/
theorem IsBlockGeneralizedEigenpair.eq_second {K S : Matrix m m R} {L : Matrix m n R}
    {G : Matrix n n R} {H : Matrix n m R} {lam : R} {x : m → R} {y : n → R}
    (h : IsBlockGeneralizedEigenpair K S L G H lam x y) : G *ᵥ y = H *ᵥ x :=
  h.2.2

/-- An injective ring homomorphism lifts coupled block generalized eigenpairs entrywise. -/
theorem IsBlockGeneralizedEigenpair.map_ringHom {R' : Type*} [Semiring R'] (f : R →+* R')
    (hf : Function.Injective f) {K S : Matrix m m R} {L : Matrix m n R} {G : Matrix n n R}
    {H : Matrix n m R} {lam : R} {x : m → R} {y : n → R}
    (h : IsBlockGeneralizedEigenpair K S L G H lam x y) :
    IsBlockGeneralizedEigenpair (K.map f) (S.map f) (L.map f) (G.map f) (H.map f) (f lam)
      (f ∘ x) (f ∘ y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hx0
    apply h.ne_zero
    ext i
    exact hf (by simpa [Function.comp_def, map_zero] using congrFun hx0 i)
  · ext i
    have h1 := congrArg f (congrFun h.eq_first i)
    simpa [Function.comp_def, f.map_mulVec, map_add, map_mul] using h1
  · ext j
    have h2 := congrArg f (congrFun h.eq_second j)
    simpa [Function.comp_def, f.map_mulVec] using h2

end BlockEigenpairBasic

section BlockEigenpairCommSemiring

variable {m n R : Type*} [CommSemiring R] [Fintype m] [Fintype n]

/-- Scaling `(x, y)` by a unit scalar preserves `IsBlockGeneralizedEigenpair`. -/
theorem IsBlockGeneralizedEigenpair.smul_of_isUnit {K S : Matrix m m R} {L : Matrix m n R}
    {G : Matrix n n R} {H : Matrix n m R} {lam c : R} {x : m → R} {y : n → R}
    (h : IsBlockGeneralizedEigenpair K S L G H lam x y) (hc : IsUnit c) :
    IsBlockGeneralizedEigenpair K S L G H lam (c • x) (c • y) := by
  obtain ⟨u, rfl⟩ := hc
  refine ⟨?_, ?_, ?_⟩
  · intro hcx
    apply h.ne_zero
    have := congrArg ((↑u⁻¹ : R) • ·) hcx
    simpa [smul_smul] using this
  · rw [mulVec_smul, mulVec_smul, ← smul_add, h.eq_first, mulVec_smul, smul_comm]
  · rw [mulVec_smul, mulVec_smul, h.eq_second]

end BlockEigenpairCommSemiring

section BlockEigenpairRing

variable {m n R : Type*} [Ring R] [Fintype m] [Fintype n]

/-- Negating both sides of the auxiliary equation `G *ᵥ y = H *ᵥ x` leaves the coupled block
generalized eigenpair predicate invariant. -/
theorem isBlockGeneralizedEigenpair_neg_iff (K S : Matrix m m R) (L : Matrix m n R)
    (G : Matrix n n R) (H : Matrix n m R) (lam : R) (x : m → R) (y : n → R) :
    IsBlockGeneralizedEigenpair K S L (-G) (-H) lam x y ↔
      IsBlockGeneralizedEigenpair K S L G H lam x y := by
  simp only [isBlockGeneralizedEigenpair_iff, neg_mulVec, neg_inj]

/-- Over a ring, `(lam, x, y)` is a coupled block generalized eigenpair if and only if `x ≠ 0` and
`Sum.elim x y` lies in the kernel of the `2 × 2` block matrix pencil
`fromBlocks (K - lam • S) L (-H) G`. -/
theorem isBlockGeneralizedEigenpair_iff_fromBlocks_mulVec_eq_zero (K S : Matrix m m R)
    (L : Matrix m n R) (G : Matrix n n R) (H : Matrix n m R) (lam : R) (x : m → R) (y : n → R) :
    IsBlockGeneralizedEigenpair K S L G H lam x y ↔
      x ≠ 0 ∧ fromBlocks (K - lam • S) L (-H) G *ᵥ Sum.elim x y = 0 := by
  rw [isBlockGeneralizedEigenpair_iff]
  refine and_congr_right fun _ ↦ ?_
  have hzero : fromBlocks (K - lam • S) L (-H) G *ᵥ Sum.elim x y = 0 ↔
      ((K - lam • S) *ᵥ x + L *ᵥ y = 0 ∧ (-H) *ᵥ x + G *ᵥ y = 0) := by
    rw [fromBlocks_mulVec, funext_iff, Sum.forall]
    simp [funext_iff]
  rw [hzero]
  simp only [sub_mulVec, smul_mulVec, neg_mulVec]
  refine and_congr ?_ ?_
  · constructor
    · intro h
      rw [sub_add_eq_add_sub, h, sub_self]
    · intro h
      rw [sub_add_eq_add_sub, sub_eq_zero] at h
      exact h
  · constructor
    · intro h
      rw [← h, neg_add_cancel]
    · intro h
      rw [neg_add_eq_zero] at h
      exact h.symm

end BlockEigenpairRing

section BlockEigenpairFieldSmul

variable {m n F : Type*} [Field F] [Fintype m] [Fintype n]

/-- Scaling `(x, y)` by a nonzero field element preserves `IsBlockGeneralizedEigenpair`. -/
theorem IsBlockGeneralizedEigenpair.smul {K S : Matrix m m F} {L : Matrix m n F}
    {G : Matrix n n F} {H : Matrix n m F} {lam c : F} {x : m → F} {y : n → F}
    (h : IsBlockGeneralizedEigenpair K S L G H lam x y) (hc : c ≠ 0) :
    IsBlockGeneralizedEigenpair K S L G H lam (c • x) (c • y) :=
  h.smul_of_isUnit (isUnit_iff_ne_zero.mpr hc)

end BlockEigenpairFieldSmul

section BlockEigenpairComplexLift

variable {m n : Type*} [Fintype m] [Fintype n]

/-- A real coupled block generalized eigenpair lifts entrywise to `ℂ` via `Complex.ofReal`. -/
theorem IsBlockGeneralizedEigenpair.map_ofReal {K S : Matrix m m ℝ} {L : Matrix m n ℝ}
    {G : Matrix n n ℝ} {H : Matrix n m ℝ} {lam : ℝ} {x : m → ℝ} {y : n → ℝ}
    (h : IsBlockGeneralizedEigenpair K S L G H lam x y) :
    IsBlockGeneralizedEigenpair (K.map Complex.ofReal) (S.map Complex.ofReal)
      (L.map Complex.ofReal) (G.map Complex.ofReal) (H.map Complex.ofReal) (lam : ℂ)
      (Complex.ofReal ∘ x) (Complex.ofReal ∘ y) :=
  h.map_ringHom Complex.ofRealHom Complex.ofReal_injective

end BlockEigenpairComplexLift

/-! ### 2. Block Schur condensation matrix -/

section BlockSchurMatrix

variable {m n R : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- The condensed Schur matrix `K + L * G⁻¹ * H` obtained by eliminating `y = G⁻¹ *ᵥ (H *ᵥ x)`
from the coupled block system `K *ᵥ x + L *ᵥ y = lam • (S *ᵥ x)`, `G *ᵥ y = H *ᵥ x`. -/
noncomputable def blockSchurMatrix (K : Matrix m m R) (L : Matrix m n R) (G : Matrix n n R)
    (H : Matrix n m R) : Matrix m m R :=
  K + L * G⁻¹ * H

/-- Definitional equation for `Matrix.blockSchurMatrix`: `K + L * G⁻¹ * H`. -/
theorem blockSchurMatrix_def (K : Matrix m m R) (L : Matrix m n R) (G : Matrix n n R)
    (H : Matrix n m R) :
    blockSchurMatrix K L G H = K + L * G⁻¹ * H := by
  rfl

/-- Entrywise formula for `Matrix.blockSchurMatrix`. -/
@[simp, grind =]
theorem blockSchurMatrix_apply (K : Matrix m m R) (L : Matrix m n R) (G : Matrix n n R)
    (H : Matrix n m R) (i j : m) :
    blockSchurMatrix K L G H i j = K i j + (L * G⁻¹ * H) i j := by
  rfl

/-- When the coupling block `L` vanishes, `blockSchurMatrix K 0 G H` simplifies to `K`. -/
@[simp, grind =]
theorem blockSchurMatrix_zero_left (K : Matrix m m R) (G : Matrix n n R) (H : Matrix n m R) :
    blockSchurMatrix K (0 : Matrix m n R) G H = K := by
  simp [blockSchurMatrix_def]

/-- When the coupling block `H` vanishes, `blockSchurMatrix K L G 0` simplifies to `K`. -/
@[simp, grind =]
theorem blockSchurMatrix_zero_right (K : Matrix m m R) (L : Matrix m n R) (G : Matrix n n R) :
    blockSchurMatrix K L G (0 : Matrix n m R) = K := by
  simp [blockSchurMatrix_def]

/-- Identification of `blockSchurMatrix K L G H` with the generalized `(2,2)` Schur complement of
`fromBlocks K L (-H) G` with respect to `G⁻¹`. -/
theorem blockSchurMatrix_eq_genSchurComplement₂₂ (K : Matrix m m R) (L : Matrix m n R)
    (G : Matrix n n R) (H : Matrix n m R) :
    blockSchurMatrix K L G H = genSchurComplement₂₂ K L (-H) G⁻¹ := by
  rw [blockSchurMatrix_def, genSchurComplement₂₂_def, Matrix.mul_neg, sub_neg_eq_add]

/-- Dual sign identification of `blockSchurMatrix K L G H` with `genSchurComplement₂₂ K L H (-G⁻¹)`.
-/
theorem blockSchurMatrix_eq_genSchurComplement₂₂_neg_inv (K : Matrix m m R) (L : Matrix m n R)
    (G : Matrix n n R) (H : Matrix n m R) :
    blockSchurMatrix K L G H = genSchurComplement₂₂ K L H (-G⁻¹) := by
  rw [blockSchurMatrix_def, genSchurComplement₂₂_def, Matrix.mul_neg, Matrix.neg_mul,
    sub_neg_eq_add]

private theorem nonsing_inv_neg_eq (G : Matrix n n R) : (-G)⁻¹ = -G⁻¹ := by
  by_cases hG : IsUnit G
  · refine inv_eq_right_inv ?_
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      mul_nonsing_inv G ((isUnit_iff_isUnit_det G).mp hG)]
  · have hnu : ¬ IsUnit (-G) := fun h ↦ hG (by simpa using h.neg)
    rw [nonsing_inv_eq_ringInverse, nonsing_inv_eq_ringInverse,
      Ring.inverse_non_unit _ hG, Ring.inverse_non_unit _ hnu, neg_zero]

/-- Unconditional sign invariance of `blockSchurMatrix` under negating `(G, H)`:
`blockSchurMatrix K L (-G) (-H) = blockSchurMatrix K L G H`. -/
@[simp, grind =]
theorem blockSchurMatrix_neg (K : Matrix m m R) (L : Matrix m n R) (G : Matrix n n R)
    (H : Matrix n m R) :
    blockSchurMatrix K L (-G) (-H) = blockSchurMatrix K L G H := by
  rw [blockSchurMatrix_def, blockSchurMatrix_def, nonsing_inv_neg_eq, Matrix.mul_neg,
    Matrix.mul_neg, Matrix.neg_mul, neg_neg]

/-- Transposition reverses the coupling blocks in `blockSchurMatrix`. -/
theorem transpose_blockSchurMatrix (K : Matrix m m R) (L : Matrix m n R) (G : Matrix n n R)
    (H : Matrix n m R) :
    (blockSchurMatrix K L G H)ᵀ = blockSchurMatrix Kᵀ Hᵀ Gᵀ Lᵀ := by
  rw [blockSchurMatrix_def, blockSchurMatrix_def, transpose_add, transpose_mul, transpose_mul,
    transpose_nonsing_inv, Matrix.mul_assoc]

/-- Conjugate transposition reverses the coupling blocks in `blockSchurMatrix` when `G` is a unit.
-/
theorem conjTranspose_blockSchurMatrix [StarRing R] (K : Matrix m m R) (L : Matrix m n R)
    {G : Matrix n n R} (H : Matrix n m R) (hG : IsUnit G) :
    (blockSchurMatrix K L G H)ᴴ = blockSchurMatrix Kᴴ Hᴴ Gᴴ Lᴴ := by
  have hGdet : IsUnit G.det := (isUnit_iff_isUnit_det G).mp hG
  have hinv : (G⁻¹)ᴴ = (Gᴴ)⁻¹ := by
    refine (inv_eq_right_inv ?_).symm
    rw [← conjTranspose_mul, nonsing_inv_mul G hGdet, conjTranspose_one]
  rw [blockSchurMatrix_def, blockSchurMatrix_def, conjTranspose_add, conjTranspose_mul,
    conjTranspose_mul, hinv, Matrix.mul_assoc]

end BlockSchurMatrix

section BlockSchurComplex

variable {m n : Type*} [Fintype n] [DecidableEq n]

/-- Over `ℝ`, complexification commutes with `blockSchurMatrix` whenever `G` is invertible. -/
theorem blockSchurMatrix_map_ofReal (K : Matrix m m ℝ) (L : Matrix m n ℝ) {G : Matrix n n ℝ}
    (H : Matrix n m ℝ) (hG : IsUnit G) :
    (blockSchurMatrix K L G H).map Complex.ofReal =
      blockSchurMatrix (K.map Complex.ofReal) (L.map Complex.ofReal) (G.map Complex.ofReal)
        (H.map Complex.ofReal) := by
  rw [blockSchurMatrix_def, blockSchurMatrix_def, inv_map_ofReal hG]
  ext i j
  simp [Matrix.mul_apply]

end BlockSchurComplex

section BlockSchurDet

variable {m n R : Type*} [CommRing R] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Schur determinant factorization for `fromBlocks K L (-H) G` with invertible `(2,2)` block `G`.
-/
theorem det_fromBlocks_neg_eq_det_mul_blockSchurMatrix (K : Matrix m m R) (L : Matrix m n R)
    {G : Matrix n n R} (H : Matrix n m R) (hG : IsUnit G) :
    (fromBlocks K L (-H) G).det = G.det * (blockSchurMatrix K L G H).det := by
  have hGdet : IsUnit G.det := (isUnit_iff_isUnit_det G).mp hG
  have hmul : L * G⁻¹ * G = L := nonsing_inv_mul_cancel_right G L hGdet
  rw [det_fromBlocks_of_mul_eq_left₂₂ K (-H) hmul, Matrix.mul_neg, sub_neg_eq_add,
    blockSchurMatrix_def]

/-- Schur determinant factorization for the block eigenvalue pencil
`fromBlocks (K - lam • S) L (-H) G` with invertible `(2,2)` block `G`. -/
theorem det_fromBlocks_eq_det_mul_blockSchurMatrix (K S : Matrix m m R) (L : Matrix m n R)
    {G : Matrix n n R} (H : Matrix n m R) (lam : R) (hG : IsUnit G) :
    (fromBlocks (K - lam • S) L (-H) G).det =
      G.det * (blockSchurMatrix K L G H - lam • S).det := by
  rw [det_fromBlocks_neg_eq_det_mul_blockSchurMatrix (K - lam • S) L H hG, blockSchurMatrix_def,
    blockSchurMatrix_def, sub_add_eq_add_sub]

end BlockSchurDet

/-! ### 3. Schur condensation, standard eigenproblem reduction, and spectral existence -/

section CondensationCommRing

variable {m n R : Type*} [CommRing R] [Fintype m] [Fintype n] [DecidableEq n]

private theorem mulVec_eq_iff_eq_inv_mulVec {A : Matrix n n R} (hA : IsUnit A) {y z : n → R} :
    A *ᵥ y = z ↔ y = A⁻¹ *ᵥ z := by
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA
  constructor
  · intro h
    rw [← h, mulVec_mulVec, nonsing_inv_mul A hdet, one_mulVec]
  · intro h
    rw [h, mulVec_mulVec, mul_nonsing_inv A hdet, one_mulVec]

/-- **Schur condensation equivalence**: when `G` is invertible, `(lam, x, y)` is a coupled block
generalized eigenpair if and only if `x ≠ 0`, `blockSchurMatrix K L G H *ᵥ x = lam • (S *ᵥ x)`,
and `y = G⁻¹ *ᵥ (H *ᵥ x)`. -/
theorem isBlockGeneralizedEigenpair_iff_condensed {K S : Matrix m m R} {L : Matrix m n R}
    {G : Matrix n n R} {H : Matrix n m R} {lam : R} {x : m → R} {y : n → R} (hG : IsUnit G) :
    IsBlockGeneralizedEigenpair K S L G H lam x y ↔
      x ≠ 0 ∧ blockSchurMatrix K L G H *ᵥ x = lam • (S *ᵥ x) ∧ y = G⁻¹ *ᵥ (H *ᵥ x) := by
  rw [isBlockGeneralizedEigenpair_iff, mulVec_eq_iff_eq_inv_mulVec hG]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨h1, rfl⟩
    refine ⟨?_, rfl⟩
    rw [blockSchurMatrix_def, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    exact h1
  · rintro ⟨h1, rfl⟩
    refine ⟨?_, rfl⟩
    rw [blockSchurMatrix_def, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at h1
    exact h1

/-- Existential Schur condensation: when `G` is invertible, there exists an auxiliary component `y`
completing `(lam, x)` to a coupled block generalized eigenpair if and only if `x ≠ 0` and
`blockSchurMatrix K L G H *ᵥ x = lam • (S *ᵥ x)`. -/
theorem exists_isBlockGeneralizedEigenpair_iff_condensed {K S : Matrix m m R} {L : Matrix m n R}
    {G : Matrix n n R} {H : Matrix n m R} {lam : R} {x : m → R} (hG : IsUnit G) :
    (∃ y, IsBlockGeneralizedEigenpair K S L G H lam x y) ↔
      x ≠ 0 ∧ blockSchurMatrix K L G H *ᵥ x = lam • (S *ᵥ x) := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨((isBlockGeneralizedEigenpair_iff_condensed hG).mp hy).1,
      ((isBlockGeneralizedEigenpair_iff_condensed hG).mp hy).2.1⟩
  · rintro ⟨hx, hcond⟩
    exact ⟨G⁻¹ *ᵥ (H *ᵥ x), (isBlockGeneralizedEigenpair_iff_condensed hG).mpr ⟨hx, hcond, rfl⟩⟩

/-- Reduction of the condensed generalized eigenproblem to a standard matrix eigenproblem when `S`
is invertible: `blockSchurMatrix K L G H *ᵥ x = lam • (S *ᵥ x)` if and only if
`(S⁻¹ * blockSchurMatrix K L G H) *ᵥ x = lam • x`. -/
theorem condensed_mulVec_iff_standard [DecidableEq m] {K S : Matrix m m R} {L : Matrix m n R}
    {G : Matrix n n R} {H : Matrix n m R} {lam : R} {x : m → R} (hS : IsUnit S) :
    blockSchurMatrix K L G H *ᵥ x = lam • (S *ᵥ x) ↔
      (S⁻¹ * blockSchurMatrix K L G H) *ᵥ x = lam • x := by
  have hSdet : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hS
  constructor
  · intro h
    rw [← mulVec_mulVec, h, mulVec_smul, mulVec_mulVec, nonsing_inv_mul S hSdet, one_mulVec]
  · intro h
    have hmul := congrArg (S *ᵥ ·) h
    rw [mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv S hSdet, Matrix.one_mul,
      mulVec_smul] at hmul
    exact hmul

/-- Combined reduction to a standard eigenvector problem over a commutative ring when both `G` and
`S` are invertible. -/
theorem exists_isBlockGeneralizedEigenpair_iff_standard [DecidableEq m] {K S : Matrix m m R}
    {L : Matrix m n R} {G : Matrix n n R} {H : Matrix n m R} {lam : R} {x : m → R}
    (hG : IsUnit G) (hS : IsUnit S) :
    (∃ y, IsBlockGeneralizedEigenpair K S L G H lam x y) ↔
      x ≠ 0 ∧ (S⁻¹ * blockSchurMatrix K L G H) *ᵥ x = lam • x := by
  rw [exists_isBlockGeneralizedEigenpair_iff_condensed hG, condensed_mulVec_iff_standard hS]

end CondensationCommRing

section CondensationField

variable {m n F : Type*} [Field F] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Over a field, when `G` and `S` are invertible, `(lam, x)` admits a coupled auxiliary vector `y`
if and only if `x` is an eigenvector of `Matrix.toLin' (S⁻¹ * blockSchurMatrix K L G H)` with
eigenvalue `lam`. -/
theorem exists_isBlockGeneralizedEigenpair_iff_hasEigenvector {K S : Matrix m m F}
    {L : Matrix m n F} {G : Matrix n n F} {H : Matrix n m F} {lam : F} {x : m → F}
    (hG : IsUnit G) (hS : IsUnit S) :
    (∃ y, IsBlockGeneralizedEigenpair K S L G H lam x y) ↔
      Module.End.HasEigenvector (Matrix.toLin' (S⁻¹ * blockSchurMatrix K L G H)) lam x := by
  rw [exists_isBlockGeneralizedEigenpair_iff_standard hG hS, Module.End.hasEigenvector_iff,
    Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  exact and_comm

/-- Over a field, when `G` and `S` are invertible, a coupled block generalized eigenpair with
eigenvalue `lam` exists if and only if `lam ∈ spectrum F (S⁻¹ * blockSchurMatrix K L G H)`. -/
theorem exists_isBlockGeneralizedEigenpair_iff_mem_spectrum {K S : Matrix m m F}
    {L : Matrix m n F} {G : Matrix n n F} {H : Matrix n m F} {lam : F}
    (hG : IsUnit G) (hS : IsUnit S) :
    (∃ x y, IsBlockGeneralizedEigenpair K S L G H lam x y) ↔
      lam ∈ spectrum F (S⁻¹ * blockSchurMatrix K L G H) := by
  rw [mem_spectrum_iff_exists_mulVec_eq_smul]
  exact exists_congr fun x ↦ exists_isBlockGeneralizedEigenpair_iff_standard hG hS

/-- **Determinant characterization of coupled block eigenvalues**: over a field, assuming only
`IsUnit G` (with no invertibility hypothesis on `S`), a coupled block generalized eigenpair exists
for `lam` if and only if `(blockSchurMatrix K L G H - lam • S).det = 0`. -/
theorem exists_isBlockGeneralizedEigenpair_iff_det_eq_zero {K S : Matrix m m F}
    {L : Matrix m n F} {G : Matrix n n F} {H : Matrix n m F} {lam : F} (hG : IsUnit G) :
    (∃ x y, IsBlockGeneralizedEigenpair K S L G H lam x y) ↔
      (blockSchurMatrix K L G H - lam • S).det = 0 := by
  have hcond : (∃ x y, IsBlockGeneralizedEigenpair K S L G H lam x y) ↔
      ∃ x : m → F, x ≠ 0 ∧ (blockSchurMatrix K L G H - lam • S) *ᵥ x = 0 := by
    refine exists_congr fun x ↦ ?_
    rw [exists_isBlockGeneralizedEigenpair_iff_condensed hG, sub_mulVec, smul_mulVec, sub_eq_zero]
  rw [hcond, Matrix.exists_mulVec_eq_zero_iff]

/-- Full `2 × 2` block determinant characterization over a field: when `G` is invertible, a coupled
block generalized eigenpair exists at `lam` if and only if
`(fromBlocks (K - lam • S) L (-H) G).det = 0`. -/
theorem exists_isBlockGeneralizedEigenpair_iff_det_fromBlocks_eq_zero {K S : Matrix m m F}
    {L : Matrix m n F} {G : Matrix n n F} {H : Matrix n m F} {lam : F} (hG : IsUnit G) :
    (∃ x y, IsBlockGeneralizedEigenpair K S L G H lam x y) ↔
      (fromBlocks (K - lam • S) L (-H) G).det = 0 := by
  have hGdet : G.det ≠ 0 := ((isUnit_iff_isUnit_det G).mp hG).ne_zero
  rw [det_fromBlocks_eq_det_mul_blockSchurMatrix K S L H lam hG, mul_eq_zero,
    exists_isBlockGeneralizedEigenpair_iff_det_eq_zero hG]
  simp [hGdet]

/-- **Unconditional existence over an algebraically closed field**: whenever `F` is algebraically
closed, `m` is nonempty, and both `G` and `S` are invertible, the coupled block generalized
eigenvalue problem admits at least one eigenpair `(lam, x, y)`. -/
theorem exists_isBlockGeneralizedEigenpair_of_isAlgClosed [IsAlgClosed F] [Nonempty m]
    (K : Matrix m m F) {S : Matrix m m F} (L : Matrix m n F) {G : Matrix n n F}
    (H : Matrix n m F) (hG : IsUnit G) (hS : IsUnit S) :
    ∃ (lam : F) (x : m → F) (y : n → F), IsBlockGeneralizedEigenpair K S L G H lam x y := by
  let T : Matrix m m F := S⁻¹ * blockSchurMatrix K L G H
  have hdeg : T.charpoly.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (charpoly_monic T).ne_zero, charpoly_natDegree_eq_dim]
    exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  obtain ⟨lam, hlam⟩ := (IsAlgClosed.splits T.charpoly).exists_eval_eq_zero hdeg
  have hmem : lam ∈ spectrum F T := mem_spectrum_iff_isRoot_charpoly.mpr hlam
  obtain ⟨x, y, hxy⟩ := (exists_isBlockGeneralizedEigenpair_iff_mem_spectrum hG hS).mpr hmem
  exact ⟨lam, x, y, hxy⟩

end CondensationField

section ComplexExistence

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Complex spectral existence for real coupled block systems**: whenever `m` is nonempty and
both real blocks `G` and `S` are invertible over `ℝ`, the complexified coupled block system admits
a complex generalized eigenpair `(lam, x, y)`. -/
theorem exists_isBlockGeneralizedEigenpair_map_ofReal [Nonempty m]
    (K : Matrix m m ℝ) {S : Matrix m m ℝ} (L : Matrix m n ℝ) {G : Matrix n n ℝ}
    (H : Matrix n m ℝ) (hG : IsUnit G) (hS : IsUnit S) :
    ∃ (lam : ℂ) (x : m → ℂ) (y : n → ℂ),
      IsBlockGeneralizedEigenpair (K.map Complex.ofReal) (S.map Complex.ofReal)
        (L.map Complex.ofReal) (G.map Complex.ofReal) (H.map Complex.ofReal) lam x y :=
  exists_isBlockGeneralizedEigenpair_of_isAlgClosed _ _ _
    (isUnit_map_ofReal_iff.mpr hG) (isUnit_map_ofReal_iff.mpr hS)

end ComplexExistence

/-! ### 4. Real-to-complex `PosSemidef`/`PosDef` lifting and shifted positive-definiteness -/

section ComplexPosDefLift

variable {I : Type*}

/-- The entrywise real part of a complex positive-semidefinite matrix is positive semidefinite. -/
theorem PosSemidef.map_re [Finite I] {K : Matrix I I ℂ} (hK : K.PosSemidef) :
    (K.map Complex.re).PosSemidef := by
  have := Fintype.ofFinite I
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    have hij := congrFun (congrFun hK.isHermitian.eq i) j
    simp only [conjTranspose_apply, RCLike.star_def] at hij
    simp only [conjTranspose_apply, map_apply, star_trivial, ← hij, Complex.conj_re]
  · let xc : I → ℂ := fun i ↦ (x i : ℂ)
    have hre : (star xc ⬝ᵥ (K *ᵥ xc)).re = star x ⬝ᵥ (K.map Complex.re *ᵥ x) := by
      simp [xc, dotProduct, mulVec, Complex.re_sum, Finset.mul_sum]
    rw [← hre]
    exact (Complex.nonneg_iff.mp (hK.dotProduct_mulVec_nonneg xc)).1

/-- Complexifying a real positive-semidefinite matrix via `Complex.ofReal` preserves `PosSemidef`.
-/
theorem PosSemidef.map_ofReal {A : Matrix I I ℝ} (hA : A.PosSemidef) :
    (A.map Complex.ofReal).PosSemidef := by
  refine ⟨hA.isHermitian.map_ofReal, fun x ↦ ?_⟩
  let u : I →₀ ℝ := x.mapRange Complex.re rfl
  let v : I →₀ ℝ := x.mapRange Complex.im rfl
  have hsym (i j : I) : A j i = A i j := by
    have := congrFun (congrFun hA.isHermitian.eq i) j
    simpa [conjTranspose_apply] using this
  have hu_supp : u.support ⊆ x.support := Finsupp.support_mapRange
  have hv_supp : v.support ⊆ x.support := Finsupp.support_mapRange
  have hu_eval (i : I) : u i = (x i).re := rfl
  have hv_eval (i : I) : v i = (x i).im := rfl
  have hquad_u : (u.sum fun i ui ↦ u.sum fun j uj ↦ star ui * A i j * uj) =
      ∑ i ∈ x.support, ∑ j ∈ x.support, (x i).re * A i j * (x j).re := by
    rw [Finsupp.sum_of_support_subset u hu_supp _ (fun _ _ ↦ by simp)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum_of_support_subset u hu_supp _ (fun _ _ ↦ by simp)]
    simp only [star_trivial, hu_eval]
  have hquad_v : (v.sum fun i vi ↦ v.sum fun j vj ↦ star vi * A i j * vj) =
      ∑ i ∈ x.support, ∑ j ∈ x.support, (x i).im * A i j * (x j).im := by
    rw [Finsupp.sum_of_support_subset v hv_supp _ (fun _ _ ↦ by simp)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum_of_support_subset v hv_supp _ (fun _ _ ↦ by simp)]
    simp only [star_trivial, hv_eval]
  have hcross :
      ∑ i ∈ x.support, ∑ j ∈ x.support, (x i).re * A i j * (x j).im =
        ∑ i ∈ x.support, ∑ j ∈ x.support, (x i).im * A i j * (x j).re := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsym i j]; ring
  have hquad_x :
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (A.map Complex.ofReal) i j * xj) =
        (((u.sum fun i ui ↦ u.sum fun j uj ↦ star ui * A i j * uj) +
          (v.sum fun i vi ↦ v.sum fun j vj ↦ star vi * A i j * vj) : ℝ) : ℂ) := by
    rw [hquad_u, hquad_v]
    simp only [Finsupp.sum, map_apply]
    apply Complex.ext
    · rw [Complex.re_sum, Complex.ofReal_re, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.re_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    · rw [Complex.im_sum, Complex.ofReal_im]
      have hterm :
          (∑ i ∈ x.support, (∑ j ∈ x.support, star (x i) * ↑(A i j) * x j).im) =
            (∑ i ∈ x.support, ∑ j ∈ x.support, (x i).re * A i j * (x j).im) -
              ∑ i ∈ x.support, ∑ j ∈ x.support, (x i).im * A i j * (x j).re := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Complex.im_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Complex.mul_im, Complex.mul_re, Complex.star_def, Complex.conj_re,
          Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hterm, hcross, sub_self]
  rw [hquad_x]
  exact Complex.zero_le_real.mpr (add_nonneg (hA.2 u) (hA.2 v))

/-- Complexification preserves and reflects positive semidefiniteness for real matrices. -/
@[simp, grind =]
theorem posSemidef_map_ofReal_iff [Finite I] {A : Matrix I I ℝ} :
    (A.map Complex.ofReal).PosSemidef ↔ A.PosSemidef := by
  refine ⟨fun h ↦ ?_, PosSemidef.map_ofReal⟩
  have hmap : (A.map Complex.ofReal).map Complex.re = A := by
    ext i j; simp
  simpa only [hmap] using h.map_re

/-- Complexifying a real positive-definite matrix via `Complex.ofReal` preserves `PosDef`. -/
theorem PosDef.map_ofReal [Finite I] {A : Matrix I I ℝ} (hA : A.PosDef) :
    (A.map Complex.ofReal).PosDef := by
  have := Fintype.ofFinite I
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hA.isHermitian.map_ofReal fun x hx ↦ ?_
  rw [hA.isHermitian.isSymm.star_dotProduct_map_ofReal_mulVec_eq_ofReal x]
  exact Complex.zero_lt_real.mpr (hA.complexQuadForm_pos hx)

/-- Complexification preserves and reflects positive definiteness for real matrices. -/
@[simp, grind =]
theorem posDef_map_ofReal_iff [Finite I] {A : Matrix I I ℝ} :
    (A.map Complex.ofReal).PosDef ↔ A.PosDef := by
  refine ⟨fun h ↦ ?_, PosDef.map_ofReal⟩
  have hmap : (A.map Complex.ofReal).map Complex.re = A := by
    ext i j; simp
  simpa only [hmap] using h.map_re

/-- The complexification of a real positive-definite matrix is a unit in `Matrix I I ℂ`. -/
theorem PosDef.isUnit_map_ofReal [Fintype I] [DecidableEq I] {A : Matrix I I ℝ} (hA : A.PosDef) :
    IsUnit (A.map Complex.ofReal) :=
  isUnit_map_ofReal_iff.mpr hA.isUnit

/-- The determinant of the complexification of a real positive-definite matrix is a unit in `ℂ`. -/
theorem PosDef.isUnit_det_map_ofReal [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}
    (hA : A.PosDef) :
    IsUnit (A.map Complex.ofReal).det :=
  (isUnit_iff_isUnit_det _).mp hA.isUnit_map_ofReal

end ComplexPosDefLift

section NegPosSemidef

variable {I R : Type*} [Ring R] [PartialOrder R] [StarRing R] [IsOrderedAddMonoid R] [Nontrivial R]

/-- On a nonempty index type, the negation `-A` of a positive-semidefinite matrix `A` cannot be
positive definite (over any nontrivial ordered `*`-ring, including `ℝ` and `ℂ`). -/
theorem not_posDef_neg_of_posSemidef [Nonempty I] {A : Matrix I I R} (hA : A.PosSemidef) :
    ¬ (-A).PosDef := by
  intro hneg
  obtain ⟨i⟩ := ‹Nonempty I›
  have h1 : (0 : R) ≤ A i i := hA.diag_nonneg
  have h2 : (0 : R) < -A i i := hneg.diag_pos
  have hsum : (0 : R) + 0 < A i i + -A i i := add_lt_add_of_le_of_lt h1 h2
  rw [add_zero, add_neg_cancel] at hsum
  exact lt_irrefl (0 : R) hsum

end NegPosSemidef

section ShiftedPosDef

variable {I : Type*}

/-- If `M` is positive definite, `D` is positive semidefinite, and `0 < c`, then `c • M + D` is
positive definite. -/
theorem posDef_smul_add_of_posDef_of_posSemidef {M D : Matrix I I ℝ} (hM : M.PosDef)
    (hD : D.PosSemidef) {c : ℝ} (hc : 0 < c) : (c • M + D).PosDef :=
  (hM.smul hc).add_posSemidef hD

private theorem map_ofReal_smul_add (M D : Matrix I I ℝ) (c : ℝ) :
    (c • M + D).map Complex.ofReal = (c : ℂ) • M.map Complex.ofReal + D.map Complex.ofReal := by
  ext i j
  simp

variable [Fintype I]

/-- For positive-definite `M`, positive-semidefinite `D` admitting a nonzero null vector, and
nonnegative scalar `c ≥ 0`, the pencil `c • M + D` is positive definite if and only if `0 < c`. -/
theorem posDef_smul_add_iff_pos {M D : Matrix I I ℝ} (hM : M.PosDef) (hD : D.PosSemidef)
    (hker : ∃ v : I → ℝ, v ≠ 0 ∧ D *ᵥ v = 0) {c : ℝ} (hc : 0 ≤ c) :
    (c • M + D).PosDef ↔ 0 < c := by
  refine ⟨fun hpd ↦ ?_, posDef_smul_add_of_posDef_of_posSemidef hM hD⟩
  by_contra hle
  have hc0 : c = 0 := le_antisymm (not_lt.mp hle) hc
  rw [hc0, zero_smul, zero_add] at hpd
  obtain ⟨v, hv, hDv⟩ := hker
  exact hv (hpd.mulVec_injective (by rw [hDv, mulVec_zero]))

/-- **Sharp shifted positive-definiteness over `ℝ`**: if `M` is positive definite and `D` is
positive semidefinite with a nontrivial kernel, then `α ^ 2 • M + D` is positive definite if and
only if `α ≠ 0`. -/
theorem posDef_sq_smul_add_iff {M D : Matrix I I ℝ} (hM : M.PosDef) (hD : D.PosSemidef)
    (hker : ∃ v : I → ℝ, v ≠ 0 ∧ D *ᵥ v = 0) (α : ℝ) :
    (α ^ 2 • M + D).PosDef ↔ α ≠ 0 := by
  rw [posDef_smul_add_iff_pos hM hD hker (sq_nonneg α), sq_pos_iff]

/-- Complexified sharp shifted positive-definiteness: `((α ^ 2 • M + D).map Complex.ofReal).PosDef`
holds if and only if `α ≠ 0`. -/
theorem posDef_sq_smul_add_map_ofReal_iff {M D : Matrix I I ℝ} (hM : M.PosDef) (hD : D.PosSemidef)
    (hker : ∃ v : I → ℝ, v ≠ 0 ∧ D *ᵥ v = 0) (α : ℝ) :
    ((α ^ 2 • M + D).map Complex.ofReal).PosDef ↔ α ≠ 0 :=
  posDef_map_ofReal_iff.trans (posDef_sq_smul_add_iff hM hD hker α)

/-- Expanded complexified sharp shifted positive-definiteness:
`((↑(α ^ 2) : ℂ) • M.map Complex.ofReal + D.map Complex.ofReal).PosDef ↔ α ≠ 0`. -/
theorem posDef_ofReal_sq_smul_add_map_ofReal_iff {M D : Matrix I I ℝ} (hM : M.PosDef)
    (hD : D.PosSemidef) (hker : ∃ v : I → ℝ, v ≠ 0 ∧ D *ᵥ v = 0) (α : ℝ) :
    ((↑(α ^ 2) : ℂ) • M.map Complex.ofReal + D.map Complex.ofReal).PosDef ↔ α ≠ 0 := by
  rw [← map_ofReal_smul_add]
  exact posDef_sq_smul_add_map_ofReal_iff hM hD hker α

/-- For `α ≠ 0`, the complexified shifted matrix
`(↑(α ^ 2) : ℂ) • M.map Complex.ofReal + D.map Complex.ofReal` is invertible. -/
theorem isUnit_sq_smul_add_map_ofReal [DecidableEq I] {M D : Matrix I I ℝ} (hM : M.PosDef)
    (hD : D.PosSemidef) {α : ℝ} (hα : α ≠ 0) :
    IsUnit ((↑(α ^ 2) : ℂ) • M.map Complex.ofReal + D.map Complex.ofReal) := by
  rw [← map_ofReal_smul_add]
  exact (posDef_smul_add_of_posDef_of_posSemidef hM hD (sq_pos_of_ne_zero hα)).isUnit_map_ofReal

end ShiftedPosDef

/-! ### 5. Non-vacuity and sharpness witnesses on `Fin 2` -/

section Witnesses

/-- **Concrete `Fin 2` witness for coupled block generalized eigenpairs and sign invariance**:
for `K = 1`, `S = diag(1, 2)`, `L = diag(2, 1)`, `G = diag(2, 1)`, and `H = diag(1, 2)` over `ℝ`:
- `G` and `S` are units and
  `blockSchurMatrix K L (-G) (-H) = blockSchurMatrix K L G H = diag(2, 3)`;
- `(2, ![1, 0], ![1/2, 0])` and `(3/2, ![0, 1], ![0, 2])` are coupled block generalized eigenpairs
  for both `(G, H)` and `(-G, -H)`;
- the full `4 × 4` block pencil vanishes in determinant at `lam = 2`;
- no coupled block generalized eigenpair exists at `lam = 0` (negative witness). -/
theorem exists_isBlockGeneralizedEigenpair_fin_two :
    let K : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
    let L : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
    let G : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
    let H : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
    IsUnit G ∧ IsUnit S ∧
      blockSchurMatrix K L (-G) (-H) = blockSchurMatrix K L G H ∧
      blockSchurMatrix K L G H = diagonal ![2, 3] ∧
      IsBlockGeneralizedEigenpair K S L G H 2 ![1, 0] ![1 / 2, 0] ∧
      IsBlockGeneralizedEigenpair K S L (-G) (-H) 2 ![1, 0] ![1 / 2, 0] ∧
      IsBlockGeneralizedEigenpair K S L G H (3 / 2) ![0, 1] ![0, 2] ∧
      (fromBlocks (K - (2 : ℝ) • S) L (-H) G).det = 0 ∧
      ¬ ∃ x y, IsBlockGeneralizedEigenpair K S L G H 0 x y := by
  dsimp only
  set K : Matrix (Fin 2) (Fin 2) ℝ := 1
  set S : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
  set L : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
  set G : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
  set H : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
  have hGdet : G.det = 2 := by simp [G, Fin.prod_univ_two]
  have hSdet : S.det = 2 := by simp [S, Fin.prod_univ_two]
  have hG : IsUnit G := (isUnit_iff_isUnit_det G).mpr (by rw [hGdet]; norm_num)
  have hS : IsUnit S := (isUnit_iff_isUnit_det S).mpr (by rw [hSdet]; norm_num)
  have hGinv : G⁻¹ = diagonal ![1 / 2, 1] := by
    refine inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [G, Matrix.mul_apply, Fin.sum_univ_two]
  have hschur : blockSchurMatrix K L G H = diagonal ![2, 3] := by
    rw [blockSchurMatrix_def, hGinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K, L, H] <;> norm_num
  have h1 : IsBlockGeneralizedEigenpair K S L G H 2 ![1, 0] ![1 / 2, 0] := by
    refine ⟨fun h0 ↦ by simpa using congrFun h0 0, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [K, S, L, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    · ext i; fin_cases i <;> simp [G, H, mulVec, dotProduct, Fin.sum_univ_two]
  have h1_neg : IsBlockGeneralizedEigenpair K S L (-G) (-H) 2 ![1, 0] ![1 / 2, 0] :=
    (isBlockGeneralizedEigenpair_neg_iff K S L G H 2 ![1, 0] ![1 / 2, 0]).mpr h1
  have h2 : IsBlockGeneralizedEigenpair K S L G H (3 / 2) ![0, 1] ![0, 2] := by
    refine ⟨fun h0 ↦ by simpa using congrFun h0 1, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [K, S, L, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    · ext i; fin_cases i <;> simp [G, H, mulVec, dotProduct, Fin.sum_univ_two]
  have hdet2 : (fromBlocks (K - (2 : ℝ) • S) L (-H) G).det = 0 :=
    (exists_isBlockGeneralizedEigenpair_iff_det_fromBlocks_eq_zero hG).mp ⟨_, _, h1⟩
  have hno0 : ¬ ∃ x y, IsBlockGeneralizedEigenpair K S L G H 0 x y := by
    rw [exists_isBlockGeneralizedEigenpair_iff_det_eq_zero hG, zero_smul, sub_zero, hschur,
      det_diagonal, Fin.prod_univ_two]
    norm_num
  exact ⟨hG, hS, blockSchurMatrix_neg K L G H, hschur, h1, h1_neg, h2, hdet2, hno0⟩

/-- **Concrete `Fin 2` witnesses for real-to-complex `PosDef` lifting and negation**:
`A = diag(1, 4)` is positive definite over `ℝ` and `ℂ` with unit complexification and unit
determinant, while `-A` and `-(A.map Complex.ofReal)` are not positive definite; `B = diag(1, 0)`
is positive semidefinite but not positive definite over `ℝ` or `ℂ`, and `-B` is not positive
definite. -/
theorem exists_posDef_map_ofReal_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 4]
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
    A.PosDef ∧ (A.map Complex.ofReal).PosDef ∧
      IsUnit (A.map Complex.ofReal) ∧ IsUnit (A.map Complex.ofReal).det ∧
      ¬ (-A).PosDef ∧ ¬ (-(A.map Complex.ofReal)).PosDef ∧
      B.PosSemidef ∧ ¬ B.PosDef ∧ ¬ (B.map Complex.ofReal).PosDef ∧ ¬ (-B).PosDef := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 4]
  set B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
  have hA : A.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hB_psd : B.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hB_npd : ¬ B.PosDef := by
    rw [posDef_diagonal_iff]
    intro h
    have h1 := h 1
    norm_num at h1
  refine ⟨hA, hA.map_ofReal, hA.isUnit_map_ofReal, hA.isUnit_det_map_ofReal,
    not_posDef_neg_of_posSemidef hA.posSemidef,
    not_posDef_neg_of_posSemidef hA.posSemidef.map_ofReal,
    hB_psd, hB_npd, ?_, not_posDef_neg_of_posSemidef hB_psd⟩
  rwa [posDef_map_ofReal_iff]

/-- **Concrete `Fin 2` graph-Laplacian sharpness witness for `posDef_sq_smul_add_iff`**:
for `M = 1` and the non-diagonal `2 × 2` graph Laplacian `D = [[1, -1], [-1, 1]]` with null vector
`v = ![1, 1] ≠ 0`:
- `M.PosDef`, `D.PosSemidef`, `D *ᵥ ![1, 1] = 0`;
- at `α = 2 ≠ 0`, `α ^ 2 • M + D` is positive definite over both `ℝ` and `ℂ` and invertible over
  `ℂ`;
- at `α = 0`, `α ^ 2 • M + D = D` is not positive definite over either `ℝ` or `ℂ`, and `-D` is not
  positive definite. -/
theorem exists_posDef_sq_smul_add_witness_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1
    let D : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else -1
    M.PosDef ∧ D.PosSemidef ∧ (![1, 1] : Fin 2 → ℝ) ≠ 0 ∧ D *ᵥ ![1, 1] = 0 ∧
      ((2 : ℝ) ^ 2 • M + D).PosDef ∧
      (((2 : ℝ) ^ 2 • M + D).map Complex.ofReal).PosDef ∧
      ((↑((2 : ℝ) ^ 2) : ℂ) • M.map Complex.ofReal + D.map Complex.ofReal).PosDef ∧
      IsUnit ((↑((2 : ℝ) ^ 2) : ℂ) • M.map Complex.ofReal + D.map Complex.ofReal) ∧
      ¬ ((0 : ℝ) ^ 2 • M + D).PosDef ∧
      ¬ (((0 : ℝ) ^ 2 • M + D).map Complex.ofReal).PosDef ∧
      ¬ ((↑((0 : ℝ) ^ 2) : ℂ) • M.map Complex.ofReal + D.map Complex.ofReal).PosDef ∧
      ¬ (-D).PosDef := by
  dsimp only
  set M : Matrix (Fin 2) (Fin 2) ℝ := 1
  set D : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else -1
  have hM : M.PosDef := PosDef.one
  have hDsym : D.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, conjTranspose_apply]
  have hD : D.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg hDsym fun x ↦ ?_
    have hq : star x ⬝ᵥ (D *ᵥ x) = (x 0 - x 1) ^ 2 := by
      simp [D, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rw [hq]
    exact sq_nonneg _
  have hv_ne : (![1, 1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by simpa using congrFun h0 0
  have hDv : D *ᵥ ![1, 1] = 0 := by
    ext i
    fin_cases i <;> simp [D, mulVec, dotProduct, Fin.sum_univ_two]
  have hker : ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ D *ᵥ v = 0 := ⟨![1, 1], hv_ne, hDv⟩
  refine ⟨hM, hD, hv_ne, hDv,
    (posDef_sq_smul_add_iff hM hD hker 2).mpr (by norm_num),
    (posDef_sq_smul_add_map_ofReal_iff hM hD hker 2).mpr (by norm_num),
    (posDef_ofReal_sq_smul_add_map_ofReal_iff hM hD hker 2).mpr (by norm_num),
    isUnit_sq_smul_add_map_ofReal hM hD (by norm_num),
    mt (posDef_sq_smul_add_iff hM hD hker 0).mp (by norm_num),
    mt (posDef_sq_smul_add_map_ofReal_iff hM hD hker 0).mp (by norm_num),
    mt (posDef_ofReal_sq_smul_add_map_ofReal_iff hM hD hker 0).mp (by norm_num),
    not_posDef_neg_of_posSemidef hD⟩

end Witnesses

end Matrix
