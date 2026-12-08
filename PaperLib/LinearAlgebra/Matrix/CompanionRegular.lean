module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import TauCeti.Algebra.Lie.AdjointAction.Regular

import PaperLib.LinearAlgebra.Matrix.BlockDeterminant
import Mathlib.Algebra.Lie.Matrix
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Kostant Companion Matrices, Upper-Bidiagonal Regular Matrices, and Block Centralizer Transfer

Theory of Kostant companion matrices `Matrix.kostantCompanion`, unit-superdiagonal upper-bidiagonal
matrices `Matrix.upperBidiagOne`, and the off-diagonal block embedding
`blockTau A = [[0, A], [1, 0]]`, bridged directly to `LieAlgebra.IsCentralizerRegular`
(`TauCeti.Algebra.Lie.AdjointAction.Regular`), with characteristic polynomials, ring-general
centralizer equivalences, universal centralizer lower bounds over arbitrary fields,
parity-interleaving conjugation, and diagonal torus scaling.

## Main declarations

* Constructions (`Matrix`): `kostantCompanion`, `upperBidiagOne`, `blockTau`,
  `finSumFinTwoMulEquiv`, `blockTauFin`, `interleaveZero`, `interleaveEquiv`, `interleavePerm`.
* Characteristic polynomials (`Matrix`): `charpoly_upperBidiagOne`, `charpoly_kostantCompanion`,
  `charpoly_blockTau`, `charpoly_blockTauFin`.
* Centralizer equivalences and dimensions (`Matrix`): `commute_blockTau_iff`,
  `centralizerBlockTauEquiv`, `finrank_ker_ad_blockTau`, `finrank_ker_ad_blockTauFin`,
  `centralizerKostantCompanionEquiv`, `finrank_ker_ad_kostantCompanion`,
  `centralizerUpperBidiagOneEquiv`, `finrank_ker_ad_upperBidiagOne`.
* Centralizer regularity (`Matrix`): `le_finrank_ker_ad`,
  `isCentralizerRegular_iff_finrank_ker_ad_eq`, `isCentralizerRegular_kostantCompanion`,
  `isCentralizerRegular_upperBidiagOne`, `isCentralizerRegular_blockTau_iff`,
  `isCentralizerRegular_blockTauFin_iff`.
* Interleaving conjugation, diagonal scaling, and witnesses (`Matrix`):
  `reindex_interleaveEquiv_blockTau_kostantCompanion`,
  `permMatrix_conj_blockTauFin_kostantCompanion`, `diagonal_pow_mul_upperBidiagOne`,
  `diagonal_pow_rev_mul_upperBidiagOne`, `diagonal_zpow_conj_smul_upperBidiagOne`,
  `diagonal_zpow_conj_upperBidiagOne`, `diagonal_pow_mul_upperBidiagOne_order_sharp_fin2_int`,
  `isCentralizerRegular_kostantCompanion_fin2_rat`, `charpoly_kostantCompanion_fin2_rat`,
  `isCentralizerRegular_zero_iff_le_one`, `not_isCentralizerRegular_zero_fin2_rat`.
-/

public section

open scoped Matrix DirectSum
open Polynomial

namespace Matrix

/-! ### 1. Matrix constructions and parity interleaving -/

section CompanionDefs

variable {n m : ℕ} {R : Type*} [Zero R] [One R] [Neg R]

/-- The **Kostant companion matrix** associated to `c : Fin n → R`, carrying `1` on the
superdiagonal (`i.val + 1 = j.val`), `-c (Fin.rev j)` along the bottom row (`i.val + 1 = n`), and
`0` elsewhere. -/
@[expose] def kostantCompanion (c : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if i.val + 1 = j.val then 1 else if i.val + 1 = n then -c (Fin.rev j) else 0

theorem kostantCompanion_def (c : Fin n → R) :
    kostantCompanion c = Matrix.of fun i j ↦
      if i.val + 1 = j.val then 1 else if i.val + 1 = n then -c (Fin.rev j) else 0 := rfl

/-- Entry formula for `Matrix.kostantCompanion`. -/
theorem kostantCompanion_apply (c : Fin n → R) (i j : Fin n) :
    kostantCompanion c i j =
      if i.val + 1 = j.val then 1 else if i.val + 1 = n then -c (Fin.rev j) else 0 := rfl

@[simp, grind =] theorem kostantCompanion_apply_castSucc_succ (c : Fin (m + 1) → R) (i : Fin m) :
    kostantCompanion c i.castSucc i.succ = 1 := by simp [kostantCompanion_apply]

theorem kostantCompanion_apply_of_val_succ_eq (c : Fin n → R) {i j : Fin n}
    (h : i.val + 1 = j.val) : kostantCompanion c i j = 1 := by simp [kostantCompanion_apply, h]

@[simp, grind =] theorem kostantCompanion_apply_last (c : Fin (m + 1) → R) (j : Fin (m + 1)) :
    kostantCompanion c (Fin.last m) j = -c (Fin.rev j) := by
  simp [kostantCompanion_apply, Nat.ne_of_gt j.isLt]

theorem kostantCompanion_apply_of_val_succ_lt (c : Fin n → R) {i j : Fin n} (hi : i.val + 1 < n)
    (hij : i.val + 1 ≠ j.val) : kostantCompanion c i j = 0 := by
  simp [kostantCompanion_apply, hij, Nat.ne_of_lt hi]

@[simp] theorem submatrix_succ_kostantCompanion (c : Fin (m + 1) → R) :
    (kostantCompanion c).submatrix Fin.succ Fin.succ = kostantCompanion (c ∘ Fin.castSucc) := by
  ext i j
  simp only [submatrix_apply, kostantCompanion_apply, Fin.val_succ, Function.comp_apply]
  by_cases h1 : i.val + 1 = j.val
  · simp [h1]
  · by_cases h2 : i.val + 1 = m
    · have hrev : Fin.rev j.succ = (Fin.rev j).castSucc := by
        ext; simp only [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]; omega
      simp [h2, hrev]
    · simp [h1, h2]

end CompanionDefs

section BidiagAndBlockDefs

variable {n m : ℕ} {R : Type*} [Zero R] [One R]

/-- The **unit-superdiagonal upper-bidiagonal matrix** with diagonal `d : Fin n → R`, superdiagonal
`1` (`i.val + 1 = j.val`), and `0` elsewhere. -/
@[expose] def upperBidiagOne (d : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i = j then d i else if i.val + 1 = j.val then 1 else 0

theorem upperBidiagOne_def (d : Fin n → R) :
    upperBidiagOne d =
      Matrix.of fun i j ↦ if i = j then d i else if i.val + 1 = j.val then 1 else 0 := rfl

/-- Entry formula for `Matrix.upperBidiagOne`. -/
theorem upperBidiagOne_apply (d : Fin n → R) (i j : Fin n) :
    upperBidiagOne d i j = if i = j then d i else if i.val + 1 = j.val then 1 else 0 := rfl

@[simp, grind =] theorem upperBidiagOne_apply_self (d : Fin n → R) (i : Fin n) :
    upperBidiagOne d i i = d i := by simp [upperBidiagOne_apply]

@[simp, grind =] theorem upperBidiagOne_apply_castSucc_succ (d : Fin (m + 1) → R) (i : Fin m) :
    upperBidiagOne d i.castSucc i.succ = 1 := by
  have hne : i.castSucc ≠ i.succ := fun h ↦ by simpa using congrArg Fin.val h
  simp [upperBidiagOne_apply, hne]

theorem upperBidiagOne_apply_of_val_succ_eq (d : Fin n → R) {i j : Fin n} (h : i.val + 1 = j.val) :
    upperBidiagOne d i j = 1 := by
  have hne : i ≠ j := fun hij ↦ by subst hij; omega
  simp [upperBidiagOne_apply, hne, h]

theorem upperBidiagOne_apply_of_ne (d : Fin n → R) {i j : Fin n} (hd : i ≠ j)
    (hs : i.val + 1 ≠ j.val) : upperBidiagOne d i j = 0 := by simp [upperBidiagOne_apply, hd, hs]

/-- Every `upperBidiagOne d` matrix is upper triangular. -/
theorem isUpperTriangular_upperBidiagOne (d : Fin n → R) : (upperBidiagOne d).IsUpperTriangular :=
  fun i j hij ↦ by
    have hij_val : j.val < i.val := hij
    exact upperBidiagOne_apply_of_ne d (fun h ↦ by subst h; omega) (by omega)

/-- The off-diagonal `2 × 2` block embedding `[[0, A], [1, 0]]` on `Fin n ⊕ Fin n`. -/
@[expose] def blockTau (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  Matrix.fromBlocks 0 A 1 0

theorem blockTau_def (A : Matrix (Fin n) (Fin n) R) : blockTau A = Matrix.fromBlocks 0 A 1 0 := rfl

@[simp, grind =] theorem blockTau_inl_inl (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    blockTau A (Sum.inl i) (Sum.inl j) = 0 := rfl

@[simp, grind =] theorem blockTau_inl_inr (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    blockTau A (Sum.inl i) (Sum.inr j) = A i j := rfl

@[simp, grind =] theorem blockTau_inr_inl (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    blockTau A (Sum.inr i) (Sum.inl j) = (1 : Matrix (Fin n) (Fin n) R) i j := rfl

@[simp, grind =] theorem blockTau_inr_inr (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    blockTau A (Sum.inr i) (Sum.inr j) = 0 := rfl

@[simp] theorem toBlocks11_blockTau (A : Matrix (Fin n) (Fin n) R) :
    (blockTau A).toBlocks₁₁ = 0 := rfl

@[simp] theorem toBlocks12_blockTau (A : Matrix (Fin n) (Fin n) R) :
    (blockTau A).toBlocks₁₂ = A := rfl

@[simp] theorem toBlocks21_blockTau (A : Matrix (Fin n) (Fin n) R) :
    (blockTau A).toBlocks₂₁ = 1 := rfl

@[simp] theorem toBlocks22_blockTau (A : Matrix (Fin n) (Fin n) R) :
    (blockTau A).toBlocks₂₂ = 0 := rfl

/-- Standard block concatenation `Fin n ⊕ Fin n ≃ Fin (2 * n)` obtained from `finSumFinEquiv` and
`2 * n = n + n`. -/
@[expose] def finSumFinTwoMulEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (two_mul n).symm)

theorem finSumFinTwoMulEquiv_def (n : ℕ) :
    finSumFinTwoMulEquiv n = finSumFinEquiv.trans (finCongr (two_mul n).symm) := rfl

@[simp, grind =] theorem val_finSumFinTwoMulEquiv_inl (i : Fin n) :
    (finSumFinTwoMulEquiv n (Sum.inl i)).val = i.val := by simp [finSumFinTwoMulEquiv]

@[simp, grind =] theorem val_finSumFinTwoMulEquiv_inr (i : Fin n) :
    (finSumFinTwoMulEquiv n (Sum.inr i)).val = n + i.val := by
  simp [finSumFinTwoMulEquiv, Nat.add_comm]

/-- The `Fin (2 * n)`-indexed block embedding obtained by reindexing `blockTau A` along
`finSumFinTwoMulEquiv n` (i.e., `finSumFinEquiv` cast along `n + n = 2 * n`). -/
@[expose] def blockTauFin (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
  Matrix.reindex (finSumFinTwoMulEquiv n) (finSumFinTwoMulEquiv n) (blockTau A)

theorem blockTauFin_def (A : Matrix (Fin n) (Fin n) R) :
    blockTauFin A =
      Matrix.reindex (finSumFinTwoMulEquiv n) (finSumFinTwoMulEquiv n) (blockTau A) := rfl

@[simp, grind =] theorem blockTauFin_apply_finSumFinTwoMulEquiv (A : Matrix (Fin n) (Fin n) R)
    (x y : Fin n ⊕ Fin n) :
    blockTauFin A (finSumFinTwoMulEquiv n x) (finSumFinTwoMulEquiv n y) = blockTau A x y := by
  simp [blockTauFin]

theorem reindex_symm_blockTauFin (A : Matrix (Fin n) (Fin n) R) :
    Matrix.reindex (finSumFinTwoMulEquiv n).symm (finSumFinTwoMulEquiv n).symm (blockTauFin A) =
      blockTau A := by simp [blockTauFin]

end BidiagAndBlockDefs

section InterleaveDefs

/-- Zero-interleaved tuple `Fin (2 * n) → R` mapping even indices `2 * k` to `0` and odd indices
`2 * k + 1` to `c ⟨k, _⟩`. -/
@[expose] def interleaveZero {n : ℕ} {R : Type*} [Zero R] (c : Fin n → R) : Fin (2 * n) → R :=
  fun m ↦ if m.val % 2 = 0 then 0 else c ⟨m.val / 2, by omega⟩

theorem interleaveZero_def {n : ℕ} {R : Type*} [Zero R] (c : Fin n → R) (m : Fin (2 * n)) :
    interleaveZero c m = if m.val % 2 = 0 then 0 else c ⟨m.val / 2, by omega⟩ := rfl

@[simp, grind =] theorem interleaveZero_even {n : ℕ} {R : Type*} [Zero R] (c : Fin n → R)
    (k : Fin n) : interleaveZero c ⟨2 * k.val, by omega⟩ = 0 := by simp [interleaveZero]

@[simp, grind =] theorem interleaveZero_odd {n : ℕ} {R : Type*} [Zero R] (c : Fin n → R)
    (k : Fin n) : interleaveZero c ⟨2 * k.val + 1, by omega⟩ = c k := by
  have hmod : (2 * k.val + 1) % 2 = 1 := by omega
  have hdiv : (2 * k.val + 1) / 2 = k.val := by omega
  simp [interleaveZero, hmod, hdiv]

/-- Parity-interleaving equivalence `Fin n ⊕ Fin n ≃ Fin (2 * n)` sending `Sum.inr k ↦ 2 * k` and
`Sum.inl k ↦ 2 * k + 1`. -/
@[expose] def interleaveEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) where
  toFun
    | Sum.inr k => ⟨2 * k.val, by omega⟩
    | Sum.inl k => ⟨2 * k.val + 1, by omega⟩
  invFun m :=
    if m.val % 2 = 0 then Sum.inr ⟨m.val / 2, by omega⟩ else Sum.inl ⟨m.val / 2, by omega⟩
  left_inv x := by
    rcases x with k | k
    · have hm : (2 * k.val + 1) % 2 = 1 := by omega
      have hd : (2 * k.val + 1) / 2 = k.val := by omega
      simp [hm, hd]
    · have hd : (2 * k.val) / 2 = k.val := by omega
      simp [hd]
  right_inv m := by
    by_cases hm : m.val % 2 = 0 <;> simp only [hm, ↓reduceIte] <;> ext <;> simp <;> omega

@[simp, grind =] theorem interleaveEquiv_inr {n : ℕ} (k : Fin n) :
    interleaveEquiv n (Sum.inr k) = ⟨2 * k.val, by omega⟩ := rfl

@[simp, grind =] theorem interleaveEquiv_inl {n : ℕ} (k : Fin n) :
    interleaveEquiv n (Sum.inl k) = ⟨2 * k.val + 1, by omega⟩ := rfl

@[simp] theorem interleaveEquiv_symm_even {n : ℕ} (k : Fin n) :
    (interleaveEquiv n).symm ⟨2 * k.val, by omega⟩ = Sum.inr k :=
  (interleaveEquiv n).symm_apply_apply (Sum.inr k)

@[simp] theorem interleaveEquiv_symm_odd {n : ℕ} (k : Fin n) :
    (interleaveEquiv n).symm ⟨2 * k.val + 1, by omega⟩ = Sum.inl k :=
  (interleaveEquiv n).symm_apply_apply (Sum.inl k)

/-- The permutation of `Fin (2 * n)` relating `interleaveEquiv n` and `finSumFinTwoMulEquiv n`. -/
@[expose] def interleavePerm (n : ℕ) : Equiv.Perm (Fin (2 * n)) :=
  (interleaveEquiv n).symm.trans (finSumFinTwoMulEquiv n)

theorem interleavePerm_def (n : ℕ) :
    interleavePerm n = (interleaveEquiv n).symm.trans (finSumFinTwoMulEquiv n) := rfl

@[simp] theorem interleavePerm_apply {n : ℕ} (i : Fin (2 * n)) :
    interleavePerm n i = finSumFinTwoMulEquiv n ((interleaveEquiv n).symm i) := rfl

@[simp] theorem interleavePerm_symm_apply {n : ℕ} (i : Fin (2 * n)) :
    (interleavePerm n).symm i = interleaveEquiv n ((finSumFinTwoMulEquiv n).symm i) := rfl

end InterleaveDefs

/-! ### 2. Characteristic polynomials -/

section Charpoly

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The characteristic polynomial of `upperBidiagOne d` factors into linear terms
`∏ i, (X - C (d i))` over any commutative ring. -/
theorem charpoly_upperBidiagOne (d : Fin n → R) :
    (upperBidiagOne d).charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (d i)) := by
  rw [Matrix.charpoly_of_isUpperTriangular _ (isUpperTriangular_upperBidiagOne d)]; simp

private lemma det_submatrix_castSucc_succ_charmatrix_kostantCompanion {m : ℕ}
    (c : Fin (m + 2) → R) :
    (((kostantCompanion c).charmatrix).submatrix Fin.castSucc Fin.succ).det = (-1) ^ (m + 1) := by
  let S := ((kostantCompanion c).charmatrix).submatrix Fin.castSucc Fin.succ
  have hlow : S.IsLowerTriangular := fun i j hij ↦ by
    have hij_val : i.val < j.val := hij
    have hne : i.castSucc ≠ j.succ := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv; omega
    simp only [S, submatrix_apply, charmatrix_apply_ne _ _ _ hne]
    rw [kostantCompanion_apply_of_val_succ_lt c (by simp; omega) (by simp; omega), map_zero,
      neg_zero]
  rw [det_of_isLowerTriangular S hlow]
  have hdiag : ∀ i : Fin (m + 1), S i i = -1 := fun i ↦ by
    have hne : i.castSucc ≠ i.succ := fun h ↦ by simpa using congrArg Fin.val h
    simp [S, charmatrix_apply_ne _ _ _ hne]
  simp [hdiag]

/-- The characteristic polynomial of the Kostant companion matrix `kostantCompanion c` is
`X ^ n + ∑ j : Fin n, C (c (Fin.rev j)) * X ^ j.val` over any commutative ring. -/
theorem charpoly_kostantCompanion (c : Fin n → R) :
    (kostantCompanion c).charpoly =
      Polynomial.X ^ n + ∑ j : Fin n, Polynomial.C (c (Fin.rev j)) * Polynomial.X ^ j.val := by
  induction n with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero =>
      rw [Matrix.charpoly, Matrix.det_fin_one, charmatrix_apply_eq,
        show kostantCompanion c 0 0 = -c 0 from kostantCompanion_apply_last c 0,
        map_neg, sub_neg_eq_add]
      simp
    | succ d =>
      rw [Matrix.charpoly, Matrix.det_succ_column_zero, Fin.sum_univ_castSucc]
      have hlast :
          (-1 : R[X]) ^ (Fin.last (d + 1) : ℕ) *
              (kostantCompanion c).charmatrix (Fin.last (d + 1)) 0 *
              (((kostantCompanion c).charmatrix).submatrix
                (Fin.last (d + 1)).succAbove Fin.succ).det =
            Polynomial.C (c (Fin.rev 0)) := by
        rw [charmatrix_apply_ne _ _ _ Fin.last_pos.ne', kostantCompanion_apply_last, map_neg,
          neg_neg, Fin.succAbove_last, det_submatrix_castSucc_succ_charmatrix_kostantCompanion,
          Fin.val_last, mul_right_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
      have hfirst :
          ∑ i : Fin (d + 1),
              (-1 : R[X]) ^ (i.castSucc : ℕ) *
                (kostantCompanion c).charmatrix i.castSucc 0 *
                (((kostantCompanion c).charmatrix).submatrix
                  i.castSucc.succAbove Fin.succ).det =
            Polynomial.X * (kostantCompanion (c ∘ Fin.castSucc)).charpoly := by
        rw [Fin.sum_univ_succ, Fintype.sum_eq_zero _ fun k ↦ by
          have hk0 : k.succ.castSucc ≠ (0 : Fin (d + 2)) := fun h ↦ by
            simpa using congrArg Fin.val h
          rw [charmatrix_apply_ne _ _ _ hk0,
            kostantCompanion_apply_of_val_succ_lt c (by simp) (by simp),
            map_zero, neg_zero, mul_zero, zero_mul], add_zero]
        have hc0 : (0 : Fin (d + 1)).castSucc = (0 : Fin (d + 2)) := rfl
        have hsub : ((kostantCompanion c).charmatrix).submatrix Fin.succ Fin.succ =
            (kostantCompanion (c ∘ Fin.castSucc)).charmatrix := by
          ext i j : 2
          have hentry := congrFun (congrFun (submatrix_succ_kostantCompanion c) i) j
          simp only [submatrix_apply] at hentry
          by_cases hij : i = j
          · subst hij; simp [charmatrix_apply_eq, hentry]
          · simp [charmatrix_apply_ne, hij, hentry]
        rw [hc0, Fin.succAbove_zero, Fin.val_zero, pow_zero, one_mul, charmatrix_apply_eq,
          kostantCompanion_apply_of_val_succ_lt c (by simp) (by simp), map_zero, sub_zero, hsub,
          Matrix.charpoly]
      rw [hfirst, hlast, ih (c ∘ Fin.castSucc), mul_add, Finset.mul_sum]
      conv_rhs => rw [Fin.sum_univ_succ]
      have hpow : Polynomial.X * (Polynomial.X : R[X]) ^ (d + 1) = Polynomial.X ^ (d + 2) := by ring
      have hsum :
          (∑ x : Fin (d + 1),
              Polynomial.X * (Polynomial.C ((c ∘ Fin.castSucc) (Fin.rev x)) *
                Polynomial.X ^ x.val)) =
            ∑ x : Fin (d + 1), Polynomial.C (c (Fin.rev x.succ)) * Polynomial.X ^ x.succ.val :=
        Finset.sum_congr rfl fun x _ ↦ by
          have hrev : (c ∘ Fin.castSucc) (Fin.rev x) = c (Fin.rev x.succ) := by
            simp only [Function.comp_apply]; congr 1; ext
            simp only [Fin.val_castSucc, Fin.val_rev, Fin.val_succ]; omega
          rw [hrev, Fin.val_succ]; ring
      rw [hpow, hsum, Fin.val_zero, pow_zero, mul_one]; abel

/-- The characteristic polynomial of the off-diagonal block matrix `blockTau A = [[0, A], [1, 0]]`
is `A.charpoly.comp (X ^ 2)` over any commutative ring. -/
theorem charpoly_blockTau (A : Matrix (Fin n) (Fin n) R) :
    (blockTau A).charpoly = A.charpoly.comp (Polynomial.X ^ 2) := by
  rw [Matrix.charpoly, blockTau_def, charmatrix_fromBlocks, charmatrix_zero]
  have h1 : (1 : Matrix (Fin n) (Fin n) R).map (Polynomial.C : R →+* R[X]) = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  rw [h1, det_fromBlocks_of_commute_bottom ((Commute.one_left _).neg_left)]
  have hmat :
      Matrix.scalar (Fin n) (Polynomial.X : R[X]) * Matrix.scalar (Fin n) Polynomial.X -
          (-A.map Polynomial.C) * (-1) =
        (Polynomial.compRingHom (Polynomial.X ^ 2 : R[X])).mapMatrix A.charmatrix := by
    ext i j : 2; by_cases hij : i = j <;> simp [charmatrix, hij, sq]
  rw [hmat, ← RingHom.map_det]; rfl

/-- The characteristic polynomial of `blockTauFin A` is `A.charpoly.comp (X ^ 2)`. -/
theorem charpoly_blockTauFin (A : Matrix (Fin n) (Fin n) R) :
    (blockTauFin A).charpoly = A.charpoly.comp (Polynomial.X ^ 2) := by
  rw [blockTauFin_def, Matrix.charpoly_reindex, charpoly_blockTau]

end Charpoly

/-! ### 3. Block centralizer characterization and ring-general centralizer equivalences -/

section Centralizer

/-- Block commutator criterion: over any semiring `R`, a partitioned matrix `fromBlocks B C D E`
commutes with `blockTau A = fromBlocks 0 A 1 0` if and only if `E = B`, `C = A * D`,
`Commute B A`, and `Commute D A`. -/
theorem commute_blockTau_iff {n : ℕ} {R : Type*} [Semiring R]
    {A B C D E : Matrix (Fin n) (Fin n) R} :
    Commute (Matrix.fromBlocks B C D E) (blockTau A) ↔
      E = B ∧ C = A * D ∧ Commute B A ∧ Commute D A := by
  rw [Commute, SemiconjBy, blockTau_def, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add,
    fromBlocks_inj, Commute, SemiconjBy]
  exact ⟨fun ⟨hC, hBA, hE, hDA⟩ ↦ ⟨hE, hC, hBA.trans (hE ▸ rfl), hDA.trans hC⟩,
    fun ⟨rfl, rfl, hBA, hDA⟩ ↦ ⟨rfl, hBA, rfl, hDA⟩⟩

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma mem_ker_ad_matrix_iff {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    {X Y : Matrix m m R} :
    Y ∈ LinearMap.ker (LieAlgebra.ad R (Matrix m m R) X) ↔ Commute Y X := by
  rw [LinearMap.mem_ker, LieAlgebra.ad_apply, LieRing.of_associative_ring_bracket, sub_eq_zero,
    Commute, SemiconjBy, eq_comm]

/-- Explicit `R`-linear equivalence between the Lie centralizer of `blockTau A` and the product of
two copies of the Lie centralizer of `A`, mapping `[[B, C], [D, E]] ↦ (B, D)` with inverse
`(B, D) ↦ [[B, A * D], [D, B]]`. -/
def centralizerBlockTauEquiv {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    LinearMap.ker (LieAlgebra.ad R (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (blockTau A)) ≃ₗ[R]
      LinearMap.ker (LieAlgebra.ad R (Matrix (Fin n) (Fin n) R) A) ×
        LinearMap.ker (LieAlgebra.ad R (Matrix (Fin n) (Fin n) R) A) where
  toFun M :=
    have hM : Commute (fromBlocks M.1.toBlocks₁₁ M.1.toBlocks₁₂ M.1.toBlocks₂₁ M.1.toBlocks₂₂)
        (blockTau A) := by rw [fromBlocks_toBlocks]; exact mem_ker_ad_matrix_iff.mp M.2
    have h := commute_blockTau_iff.mp hM
    (⟨M.1.toBlocks₁₁, mem_ker_ad_matrix_iff.mpr h.2.2.1⟩,
      ⟨M.1.toBlocks₂₁, mem_ker_ad_matrix_iff.mpr h.2.2.2⟩)
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl
  invFun BD :=
    ⟨fromBlocks BD.1.1 (A * BD.2.1) BD.2.1 BD.1.1, mem_ker_ad_matrix_iff.mpr <|
      commute_blockTau_iff.mpr
        ⟨rfl, rfl, mem_ker_ad_matrix_iff.mp BD.1.2, mem_ker_ad_matrix_iff.mp BD.2.2⟩⟩
  left_inv M := by
    have hM : Commute (fromBlocks M.1.toBlocks₁₁ M.1.toBlocks₁₂ M.1.toBlocks₂₁ M.1.toBlocks₂₂)
        (blockTau A) := by rw [fromBlocks_toBlocks]; exact mem_ker_ad_matrix_iff.mp M.2
    obtain ⟨hE, hC, -, -⟩ := commute_blockTau_iff.mp hM
    ext : 1
    exact (by rw [← hC, ← hE] :
      fromBlocks M.1.toBlocks₁₁ (A * M.1.toBlocks₂₁) M.1.toBlocks₂₁ M.1.toBlocks₁₁ =
        fromBlocks M.1.toBlocks₁₁ M.1.toBlocks₁₂ M.1.toBlocks₂₁ M.1.toBlocks₂₂).trans
      (fromBlocks_toBlocks M.1)
  right_inv _ := by ext <;> rfl

@[simp, grind =] theorem centralizerBlockTauEquiv_apply_fst_coe {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R)
    (M : LinearMap.ker (LieAlgebra.ad R (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (blockTau A))) :
    ((centralizerBlockTauEquiv A M).1 : Matrix (Fin n) (Fin n) R) = M.1.toBlocks₁₁ := by rfl

@[simp, grind =] theorem centralizerBlockTauEquiv_apply_snd_coe {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R)
    (M : LinearMap.ker (LieAlgebra.ad R (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (blockTau A))) :
    ((centralizerBlockTauEquiv A M).2 : Matrix (Fin n) (Fin n) R) = M.1.toBlocks₂₁ := by rfl

@[simp, grind =] theorem centralizerBlockTauEquiv_symm_apply_coe {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R)
    (BD : LinearMap.ker (LieAlgebra.ad R (Matrix (Fin n) (Fin n) R) A) ×
      LinearMap.ker (LieAlgebra.ad R (Matrix (Fin n) (Fin n) R) A)) :
    ((centralizerBlockTauEquiv A).symm BD : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) =
      Matrix.fromBlocks BD.1.1 (A * BD.2.1) BD.2.1 BD.1.1 := by rfl

private def kerAdReindexEquiv {l m R : Type*} [Fintype l] [DecidableEq l]
    [Fintype m] [DecidableEq m] [CommRing R] (e : l ≃ m) (M : Matrix l l R) :
    LinearMap.ker (LieAlgebra.ad R (Matrix l l R) M) ≃ₗ[R]
      LinearMap.ker (LieAlgebra.ad R (Matrix m m R) (Matrix.reindex e e M)) where
  toFun X := ⟨Matrix.reindex e e X.1, by
    change ⁅Matrix.reindexLieEquiv e M, Matrix.reindexLieEquiv e X.1⁆ = 0
    have hX : ⁅M, X.1⁆ = 0 := X.2
    rw [← LieEquiv.map_lie, hX, map_zero]⟩
  map_add' _ _ := by ext : 1; rfl
  map_smul' _ _ := by ext : 1; rfl
  invFun Y := ⟨Matrix.reindex e.symm e.symm Y.1, by
    have hY : ⁅Matrix.reindexLieEquiv e M, Y.1⁆ = 0 := Y.2
    have h := congrArg (Matrix.reindexLieEquiv e).symm hY
    rw [LieEquiv.map_lie, LieEquiv.symm_apply_apply, map_zero] at h; exact h⟩
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp

/-- Over a field `K`, the Lie centralizer of `blockTau A` has dimension twice that of `A`. -/
theorem finrank_ker_ad_blockTau {n : ℕ} {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K) :
    Module.finrank K
        (LinearMap.ker (LieAlgebra.ad K (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) (blockTau A))) =
      2 * Module.finrank K (LinearMap.ker (LieAlgebra.ad K (Matrix (Fin n) (Fin n) K) A)) := by
  rw [(centralizerBlockTauEquiv A).finrank_eq, Module.finrank_prod, two_mul]

/-- Over a field `K`, the Lie centralizer of `blockTauFin A` has dimension twice that of `A`. -/
theorem finrank_ker_ad_blockTauFin {n : ℕ} {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K) :
    Module.finrank K
        (LinearMap.ker (LieAlgebra.ad K (Matrix (Fin (2 * n)) (Fin (2 * n)) K) (blockTauFin A))) =
      2 * Module.finrank K (LinearMap.ker (LieAlgebra.ad K (Matrix (Fin n) (Fin n) K) A)) := by
  rw [blockTauFin_def, ← (kerAdReindexEquiv (finSumFinTwoMulEquiv n) (blockTau A)).finrank_eq,
    finrank_ker_ad_blockTau]

private def rowCyclicNewton {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R)
    (d : Fin n → R) : (k : ℕ) → k ≤ n → Matrix (Fin n) (Fin n) R
  | 0, _ => 1
  | m + 1, hm =>
    rowCyclicNewton M d m (by omega) * (M - d ⟨m, hm⟩ • (1 : Matrix (Fin n) (Fin n) R))

private lemma commute_rowCyclicNewton {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (d : Fin n → R) :
    ∀ (k : ℕ) (hk : k ≤ n), Commute (rowCyclicNewton M d k hk) M
  | 0, _ => Commute.one_left _
  | m + 1, hm => (commute_rowCyclicNewton M d m (by omega)).mul_left <|
      (Commute.refl M).sub_left ((Commute.one_left M).smul_left _)

private abbrev IsRowCyclic {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (d : Fin n → R) : Prop :=
  ∀ (k : ℕ) (hk : k + 1 < n) (j : Fin n),
    (M - d ⟨k, by omega⟩ • (1 : Matrix (Fin n) (Fin n) R)) ⟨k, by omega⟩ j =
      if k + 1 = j.val then 1 else 0

private lemma row_zero_rowCyclicNewton {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (d : Fin n → R) (hrow : IsRowCyclic M d)
    {k : ℕ} (hk : k < n) (j : Fin n) :
    rowCyclicNewton M d k hk.le ⟨0, by omega⟩ j = if k = j.val then 1 else 0 := by
  induction k generalizing j with
  | zero => simp [rowCyclicNewton, Matrix.one_apply, Fin.ext_iff]
  | succ m ih =>
    have hm : m < n := by omega
    simp only [rowCyclicNewton]
    rw [Matrix.mul_apply, Fintype.sum_eq_single ⟨m, hm⟩]
    · rw [show rowCyclicNewton M d m hm.le ⟨0, by omega⟩ ⟨m, hm⟩ = 1 by simpa using ih hm ⟨m, hm⟩,
        one_mul, hrow m hk j]
    · intro l hl
      rw [show rowCyclicNewton M d m hm.le ⟨0, by omega⟩ l = 0 by
          simpa [show m ≠ l.val from fun h ↦ hl (Fin.ext h.symm)] using ih hm l, zero_mul]

private lemma eq_of_commute_rowCyclic_of_row_zero_eq {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (d : Fin n → R) (hrow : IsRowCyclic M d)
    {X Y : Matrix (Fin n) (Fin n) R} (hX : Commute X M) (hY : Commute Y M)
    (h0 : ∀ j : Fin n, X ⟨0, Nat.zero_lt_of_lt j.isLt⟩ j = Y ⟨0, Nat.zero_lt_of_lt j.isLt⟩ j) :
    X = Y := by
  have hmul : ∀ (Z : Matrix (Fin n) (Fin n) R) (k : ℕ) (hk : k + 1 < n) (j : Fin n),
      ((M - d ⟨k, by omega⟩ • (1 : Matrix (Fin n) (Fin n) R)) * Z) ⟨k, by omega⟩ j =
        Z ⟨k + 1, hk⟩ j := fun Z k hk j ↦ by
    rw [Matrix.mul_apply, Fintype.sum_eq_single ⟨k + 1, hk⟩]
    · rw [show (M - d ⟨k, by omega⟩ • (1 : Matrix (Fin n) (Fin n) R)) ⟨k, by omega⟩ ⟨k + 1, hk⟩ = 1
          by simpa using hrow k hk ⟨k + 1, hk⟩, one_mul]
    · intro l hl
      rw [show (M - d ⟨k, by omega⟩ • (1 : Matrix (Fin n) (Fin n) R)) ⟨k, by omega⟩ l = 0 by
          simpa [show k + 1 ≠ l.val from fun h ↦ hl (Fin.ext h.symm)] using hrow k hk l, zero_mul]
  suffices ∀ (k : ℕ) (hk : k < n) (j : Fin n), X ⟨k, hk⟩ j = Y ⟨k, hk⟩ j by
    ext i j; exact this i.val i.isLt j
  intro k; induction k with
  | zero => intro _ j; exact h0 j
  | succ m ih =>
    intro hk j; have hm : m < n := by omega
    have hcX : Commute X (M - d ⟨m, hm⟩ • (1 : Matrix (Fin n) (Fin n) R)) :=
      hX.sub_right ((Commute.one_right X).smul_right _)
    have hcY : Commute Y (M - d ⟨m, hm⟩ • (1 : Matrix (Fin n) (Fin n) R)) :=
      hY.sub_right ((Commute.one_right Y).smul_right _)
    rw [← hmul X m hk j, ← hmul Y m hk j, ← hcX.eq, ← hcY.eq, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [ih hm l]

private lemma row_zero_sum_rowCyclicNewton {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (d : Fin n → R) (hrow : IsRowCyclic M d)
    (b : Fin n → R) (j : Fin n) :
    (∑ k : Fin n, b k • rowCyclicNewton M d k.val k.isLt.le)
      ⟨0, Nat.zero_lt_of_lt j.isLt⟩ j = b j := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Fintype.sum_eq_single j]
  · simp [row_zero_rowCyclicNewton M d hrow j.isLt j]
  · intro k hk
    simp [row_zero_rowCyclicNewton M d hrow k.isLt j,
      show k.val ≠ j.val from fun h ↦ hk (Fin.ext h)]

private def rowCyclicCentralizerEquiv {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (d : Fin n → R) (hrow : IsRowCyclic M d) :
    (Fin n → R) ≃ₗ[R] LinearMap.ker (LieAlgebra.ad R (Matrix (Fin n) (Fin n) R) M) where
  toFun a := ⟨∑ k : Fin n, a k • rowCyclicNewton M d k.val k.isLt.le,
    mem_ker_ad_matrix_iff.mpr <| Commute.sum_left _ _ _ fun (k : Fin n) _ ↦
      (commute_rowCyclicNewton M d k.val k.isLt.le).smul_left (a k)⟩
  map_add' a b := by ext : 1; simp [add_smul, Finset.sum_add_distrib]
  map_smul' r a := by ext : 1; simp [Finset.smul_sum, smul_smul]
  invFun X j := X.1 ⟨0, Nat.zero_lt_of_lt j.isLt⟩ j
  left_inv a := funext (row_zero_sum_rowCyclicNewton M d hrow a)
  right_inv X := by
    ext : 1; dsimp only
    exact eq_of_commute_rowCyclic_of_row_zero_eq M d hrow
      (Commute.sum_left _ _ _ fun (k : Fin n) _ ↦
        (commute_rowCyclicNewton M d k.val k.isLt.le).smul_left _)
      (mem_ker_ad_matrix_iff.mp X.2) (row_zero_sum_rowCyclicNewton M d hrow _)

private lemma rowCyclicNewton_zero {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) :
    ∀ (k : ℕ) (hk : k ≤ n), rowCyclicNewton M 0 k hk = M ^ k
  | 0, _ => rfl
  | m + 1, hm => by simp [rowCyclicNewton, rowCyclicNewton_zero M m (by omega), pow_succ]

/-- Explicit `R`-linear equivalence `(Fin n → R) ≃ₗ[R] ker (ad R _ (kostantCompanion c))` sending
`a ↦ ∑ k : Fin n, a k • (kostantCompanion c) ^ k.val` with inverse reading row `0`. -/
def centralizerKostantCompanionEquiv {n : ℕ} {R : Type*} [CommRing R] (c : Fin n → R) :
    (Fin n → R) ≃ₗ[R]
      LinearMap.ker (LieAlgebra.ad R (Matrix (Fin n) (Fin n) R) (kostantCompanion c)) :=
  rowCyclicCentralizerEquiv (kostantCompanion c) 0 fun k hk j ↦ by
    simp only [Pi.zero_apply, zero_smul, sub_zero, kostantCompanion_apply]
    by_cases hkj : k + 1 = j.val
    · simp [hkj]
    · simp [hkj, Nat.ne_of_lt hk]

@[simp] theorem centralizerKostantCompanionEquiv_apply_coe {n : ℕ} {R : Type*} [CommRing R]
    (c a : Fin n → R) :
    (centralizerKostantCompanionEquiv c a : Matrix (Fin n) (Fin n) R) =
      ∑ k : Fin n, a k • (kostantCompanion c) ^ k.val := by
  change ∑ k : Fin n, a k • rowCyclicNewton (kostantCompanion c) 0 k.val k.isLt.le = _
  exact Finset.sum_congr rfl fun k _ ↦ by rw [rowCyclicNewton_zero]

@[simp] theorem centralizerKostantCompanionEquiv_symm_apply {n : ℕ} {R : Type*} [CommRing R]
    (c : Fin n → R)
    (X : LinearMap.ker (LieAlgebra.ad R (Matrix (Fin n) (Fin n) R) (kostantCompanion c)))
    (j : Fin n) :
    (centralizerKostantCompanionEquiv c).symm X j = X.1 ⟨0, Nat.zero_lt_of_lt j.isLt⟩ j := by rfl

/-- Over any field `K`, the Lie centralizer of `kostantCompanion c` has dimension `n`. -/
theorem finrank_ker_ad_kostantCompanion {n : ℕ} {K : Type*} [Field K] (c : Fin n → K) :
    Module.finrank K
        (LinearMap.ker (LieAlgebra.ad K (Matrix (Fin n) (Fin n) K) (kostantCompanion c))) = n := by
  rw [← (centralizerKostantCompanionEquiv c).finrank_eq, Module.finrank_fin_fun]

/-- Explicit `R`-linear equivalence `(Fin n → R) ≃ₗ[R] ker (ad R _ (upperBidiagOne d))` expanding
commuting matrices in the Newton basis of `upperBidiagOne d` with inverse reading row `0`. -/
def centralizerUpperBidiagOneEquiv {n : ℕ} {R : Type*} [CommRing R] (d : Fin n → R) :
    (Fin n → R) ≃ₗ[R]
      LinearMap.ker (LieAlgebra.ad R (Matrix (Fin n) (Fin n) R) (upperBidiagOne d)) :=
  rowCyclicCentralizerEquiv (upperBidiagOne d) d fun k _ j ↦ by
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, upperBidiagOne_apply,
      Matrix.one_apply]
    split_ifs with h1 h2
    · exfalso; have hv := congrArg Fin.val h1; dsimp at hv; omega
    · ring
    · ring
    · ring

@[simp] theorem centralizerUpperBidiagOneEquiv_symm_apply {n : ℕ} {R : Type*} [CommRing R]
    (d : Fin n → R)
    (X : LinearMap.ker (LieAlgebra.ad R (Matrix (Fin n) (Fin n) R) (upperBidiagOne d)))
    (j : Fin n) :
    (centralizerUpperBidiagOneEquiv d).symm X j =
      X.1 ⟨0, Nat.zero_lt_of_lt j.isLt⟩ j := by rfl

/-- Over any field `K`, the Lie centralizer of `upperBidiagOne d` has dimension `n`. -/
theorem finrank_ker_ad_upperBidiagOne {n : ℕ} {K : Type*} [Field K] (d : Fin n → K) :
    Module.finrank K
        (LinearMap.ker (LieAlgebra.ad K (Matrix (Fin n) (Fin n) K) (upperBidiagOne d))) = n := by
  rw [← (centralizerUpperBidiagOneEquiv d).finrank_eq, Module.finrank_fin_fun]

end Centralizer

/-! ### 4. Universal centralizer lower bound and centralizer regularity -/

section Regular

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {K : Type*} [Field K]

/-- Over any field `K` and any `A : Matrix (Fin n) (Fin n) K`, the Lie centralizer
`ker (ad K _ A)` has dimension at least `n`. -/
theorem le_finrank_ker_ad (A : Matrix (Fin n) (Fin n) K) :
    n ≤ Module.finrank K (LinearMap.ker (LieAlgebra.ad K (Matrix (Fin n) (Fin n) K) A)) := by
  let φ : Module.End K (Fin n → K) := Matrix.toLin' A
  have hTors : Module.IsTorsion K[X] (Module.AEval' φ) := fun m ↦ by
    obtain ⟨v, rfl⟩ := (Module.AEval'.of φ).surjective m
    refine ⟨⟨A.charpoly, mem_nonZeroDivisors_of_ne_zero (Matrix.charpoly_monic A).ne_zero⟩, ?_⟩
    change A.charpoly • Module.AEval'.of φ v = 0
    rw [← Module.AEval.of_aeval_smul]
    have hch : Polynomial.aeval φ A.charpoly = 0 := by
      change Polynomial.aeval (Matrix.toLinAlgEquiv' A) A.charpoly = 0
      rw [Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly, map_zero]
    simp [hch]
  obtain ⟨ι, hFin, p, -, e, ⟨ψ⟩⟩ := Module.equiv_directSum_of_isTorsion hTors
  let _ : Fintype ι := hFin
  classical
  let I : ι → Ideal K[X] := fun i ↦ Ideal.span {p i ^ e i}
  let ψIdeal : (⨁ i : ι, K[X] ⧸ (K[X] ∙ p i ^ e i)) ≃ₗ[K[X]] ⨁ i : ι, (K[X] ⧸ I i) :=
    DFinsupp.mapRange.linearEquiv fun i ↦ Submodule.quotEquivOfEq _ (I i) rfl
  let ψProd : Module.AEval' φ ≃ₗ[K[X]] ∀ i : ι, (K[X] ⧸ I i) :=
    (ψ.trans ψIdeal).trans (DirectSum.linearEquivFunOnFintype K[X] ι fun i ↦ K[X] ⧸ I i)
  let E : (Fin n → K) ≃ₗ[K] ∀ i : ι, (K[X] ⧸ I i) :=
    (Module.AEval'.of φ).trans (ψProd.restrictScalars K)
  have hEX : ∀ v : Fin n → K, E (φ v) = (Polynomial.X : K[X]) • E v := fun v ↦ by
    change ψProd (Module.AEval'.of φ (φ v)) = (Polynomial.X : K[X]) • ψProd (Module.AEval'.of φ v)
    rw [← Module.AEval'.X_smul_of, LinearEquiv.map_smul]
  let mulMap : (∀ i : ι, K[X] ⧸ I i) → (∀ i : ι, K[X] ⧸ I i) →ₗ[K] (∀ i : ι, K[X] ⧸ I i) :=
    fun s ↦ { toFun := fun x i ↦ s i * x i
              map_add' := fun x y ↦ funext fun i ↦ mul_add (s i) (x i) (y i)
              map_smul' := fun c x ↦ funext fun i ↦ mul_smul_comm c (s i) (x i) }
  let embedEnd : (∀ i : ι, K[X] ⧸ I i) →ₗ[K] Module.End K (Fin n → K) :=
    { toFun := fun s ↦ E.symm.toLinearMap ∘ₗ mulMap s ∘ₗ E.toLinearMap
      map_add' := fun s t ↦ LinearMap.ext fun v ↦ E.injective <| by
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
          E.apply_symm_apply, map_add, mulMap, LinearMap.coe_mk, AddHom.coe_mk]
        ext i; exact add_mul (s i) (t i) (E v i)
      map_smul' := fun c s ↦ LinearMap.ext fun v ↦ E.injective <| by
        simp only [LinearMap.smul_apply, RingHom.id_apply, LinearMap.comp_apply,
          LinearEquiv.coe_coe, E.apply_symm_apply, map_smul, mulMap, LinearMap.coe_mk,
          AddHom.coe_mk]
        ext i; exact smul_mul_assoc c (s i) (E v i) }
  let embedKer :
      (∀ i : ι, K[X] ⧸ I i) →ₗ[K] LinearMap.ker (LieAlgebra.ad K (Matrix (Fin n) (Fin n) K) A) :=
    { toFun := fun s ↦ ⟨LinearMap.toMatrix' (embedEnd s), by
        rw [mem_ker_ad_matrix_iff, Commute, SemiconjBy]
        apply Matrix.toLin'.injective
        rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
        refine LinearMap.ext fun v ↦ E.injective ?_
        simp only [embedEnd, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
          LinearEquiv.coe_coe, E.apply_symm_apply, φ, hEX]
        ext i; exact mul_smul_comm (Polynomial.X : K[X]) (s i) (E v i)⟩
      map_add' := fun s t ↦ by ext : 1; dsimp only; rw [map_add, map_add]; rfl
      map_smul' := fun c s ↦ by ext : 1; dsimp only; rw [map_smul, map_smul]; rfl }
  have hinj : Function.Injective embedKer := fun s t hst ↦ by
    have hend : embedEnd s = embedEnd t :=
      LinearMap.toMatrix'.injective (congrArg Subtype.val hst)
    have heval := congrArg (fun f : Module.End K (Fin n → K) ↦ E (f (E.symm 1))) hend
    ext i; simpa [embedEnd, mulMap] using congrFun heval i
  have hfin : Module.finrank K (∀ i : ι, K[X] ⧸ I i) = n := by
    rw [← E.finrank_eq, Module.finrank_fin_fun]
  exact hfin.symm.trans_le (LinearMap.finrank_le_finrank_of_injective hinj)

/-- A matrix `A : Matrix (Fin n) (Fin n) K` over a field `K` is centralizer-regular if and only if
its Lie centralizer `ker (ad K _ A)` has dimension `n`. -/
theorem isCentralizerRegular_iff_finrank_ker_ad_eq {A : Matrix (Fin n) (Fin n) K} :
    LieAlgebra.IsCentralizerRegular K A ↔
      Module.finrank K (LinearMap.ker (LieAlgebra.ad K (Matrix (Fin n) (Fin n) K) A)) = n := by
  rw [LieAlgebra.isCentralizerRegular_iff_forall_finrank_ker_le]
  exact ⟨fun h ↦ le_antisymm
      (by simpa [finrank_ker_ad_kostantCompanion] using h (kostantCompanion (0 : Fin n → K)))
      (le_finrank_ker_ad A),
    fun h B ↦ h.trans_le (le_finrank_ker_ad B)⟩

/-- Every Kostant companion matrix `kostantCompanion c` over a field `K` is centralizer-regular. -/
theorem isCentralizerRegular_kostantCompanion (c : Fin n → K) :
    LieAlgebra.IsCentralizerRegular K (kostantCompanion c) :=
  isCentralizerRegular_iff_finrank_ker_ad_eq.mpr (finrank_ker_ad_kostantCompanion c)

/-- Every upper-bidiagonal matrix `upperBidiagOne d` over a field `K` is centralizer-regular. -/
theorem isCentralizerRegular_upperBidiagOne (d : Fin n → K) :
    LieAlgebra.IsCentralizerRegular K (upperBidiagOne d) :=
  isCentralizerRegular_iff_finrank_ker_ad_eq.mpr (finrank_ker_ad_upperBidiagOne d)

/-- `blockTauFin A` is centralizer-regular in `Matrix (Fin (2 * n)) (Fin (2 * n)) K` if and only if
`A` is centralizer-regular in `Matrix (Fin n) (Fin n) K`. -/
theorem isCentralizerRegular_blockTauFin_iff {A : Matrix (Fin n) (Fin n) K} :
    LieAlgebra.IsCentralizerRegular K (blockTauFin A) ↔ LieAlgebra.IsCentralizerRegular K A := by
  rw [isCentralizerRegular_iff_finrank_ker_ad_eq, isCentralizerRegular_iff_finrank_ker_ad_eq,
    finrank_ker_ad_blockTauFin]; omega

/-- `blockTau A` is centralizer-regular in `Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K` if and only
if `A` is centralizer-regular in `Matrix (Fin n) (Fin n) K`. -/
theorem isCentralizerRegular_blockTau_iff {A : Matrix (Fin n) (Fin n) K} :
    LieAlgebra.IsCentralizerRegular K (blockTau A) ↔ LieAlgebra.IsCentralizerRegular K A := by
  have heq : blockTauFin A = Matrix.reindexLieEquiv (finSumFinTwoMulEquiv n) (blockTau A) := rfl
  rw [← isCentralizerRegular_blockTauFin_iff, heq, LieEquiv.isCentralizerRegular_apply_iff]

end Regular

/-! ### 5. Parity-interleaving conjugation and diagonal scaling -/

section InterleaveAndScaling

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Reindexing `blockTau (kostantCompanion c)` along `interleaveEquiv n` yields the `2 * n`
Kostant companion matrix `kostantCompanion (interleaveZero c)`. -/
theorem reindex_interleaveEquiv_blockTau_kostantCompanion (c : Fin n → R) :
    Matrix.reindex (interleaveEquiv n) (interleaveEquiv n) (blockTau (kostantCompanion c)) =
      kostantCompanion (interleaveZero c) := by
  ext i j
  obtain ⟨x, rfl⟩ := (interleaveEquiv n).surjective i
  obtain ⟨y, rfl⟩ := (interleaveEquiv n).surjective j
  rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases x with p | p <;> rcases y with q | q
  · simp only [blockTau_inl_inl, interleaveEquiv_inl, kostantCompanion_apply]
    have eq1 : (2 * p.val + 1 + 1 = 2 * q.val + 1) ↔ False := (iff_false _).mpr (by omega)
    have hrev : Fin.rev (⟨2 * q.val + 1, by omega⟩ : Fin (2 * n)) =
        ⟨2 * (n - 1 - q.val), by omega⟩ := by ext; simp only [Fin.val_rev]; omega
    simp only [eq1, ↓reduceIte, hrev, interleaveZero_even c ⟨n - 1 - q.val, by
      have := p.isLt; omega⟩, neg_zero, ite_self]
  · simp only [blockTau_inl_inr, interleaveEquiv_inl, interleaveEquiv_inr, kostantCompanion_apply]
    have eq1 : (2 * p.val + 1 + 1 = 2 * q.val) ↔ (p.val + 1 = q.val) := by omega
    have eq2 : (2 * p.val + 1 + 1 = 2 * n) ↔ (p.val + 1 = n) := by omega
    have hrev : Fin.rev (⟨2 * q.val, by omega⟩ : Fin (2 * n)) =
        ⟨2 * (Fin.rev q).val + 1, by omega⟩ := by ext; simp only [Fin.val_rev]; omega
    simp only [eq1, eq2, hrev, interleaveZero_odd]
  · simp only [blockTau_inr_inl, interleaveEquiv_inr, interleaveEquiv_inl, kostantCompanion_apply,
      Matrix.one_apply]
    have eq1 : (2 * p.val + 1 = 2 * q.val + 1) ↔ (p = q) := by simp [Fin.ext_iff]
    have eq2 : (2 * p.val + 1 = 2 * n) ↔ False := (iff_false _).mpr (by omega)
    simp only [eq1, eq2, ↓reduceIte]
  · simp only [blockTau_inr_inr, interleaveEquiv_inr, kostantCompanion_apply]
    have eq1 : (2 * p.val + 1 = 2 * q.val) ↔ False := (iff_false _).mpr (by omega)
    have eq2 : (2 * p.val + 1 = 2 * n) ↔ False := (iff_false _).mpr (by omega)
    simp only [eq1, eq2, ↓reduceIte]

@[simp] private lemma inv_permMatrix {m : Type*} [Fintype m] [DecidableEq m] (σ : Equiv.Perm m) :
    (σ.permMatrix R)⁻¹ = (σ⁻¹).permMatrix R :=
  Matrix.inv_eq_right_inv <| by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]

/-- Explicit permutation-matrix conjugation transforming `blockTauFin (kostantCompanion c)` into
`kostantCompanion (interleaveZero c)` via `P = (interleavePerm n).permMatrix R`. -/
theorem permMatrix_conj_blockTauFin_kostantCompanion (c : Fin n → R) :
    (interleavePerm n).permMatrix R * blockTauFin (kostantCompanion c) *
        ((interleavePerm n).permMatrix R)⁻¹ =
      kostantCompanion (interleaveZero c) := by
  rw [inv_permMatrix, Equiv.Perm.permMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
    PEquiv.mul_toMatrix_toPEquiv]
  have hsub : ((blockTauFin (kostantCompanion c)).submatrix (interleavePerm n) id).submatrix id
      (interleavePerm n)⁻¹.symm =
        Matrix.reindex (interleaveEquiv n) (interleaveEquiv n) (blockTau (kostantCompanion c)) := by
    ext i j; simp [blockTauFin_def, interleavePerm_def, Equiv.Perm.inv_def]
  rw [hsub, reindex_interleaveEquiv_blockTau_kostantCompanion]

/-- Diagonal power intertwining: `diagonal (s ^ i) * (s • upperBidiagOne d) =
upperBidiagOne (s * d i) * diagonal (s ^ i)`. -/
theorem diagonal_pow_mul_upperBidiagOne (s : R) (d : Fin n → R) :
    Matrix.diagonal (fun i : Fin n ↦ s ^ i.val) * (s • upperBidiagOne d) =
      upperBidiagOne (fun i ↦ s * d i) * Matrix.diagonal (fun i : Fin n ↦ s ^ i.val) := by
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul,
    upperBidiagOne_apply, upperBidiagOne_apply]
  split_ifs with hij hs
  · subst hij; ring
  · rw [← hs]; ring
  · ring

/-- Reversed-exponent diagonal power intertwining:
`diagonal (s ^ rev i) * upperBidiagOne (s * d i) =
(s • upperBidiagOne d) * diagonal (s ^ rev i)`. -/
theorem diagonal_pow_rev_mul_upperBidiagOne (s : R) (d : Fin n → R) :
    Matrix.diagonal (fun i : Fin n ↦ s ^ (Fin.rev i).val) * upperBidiagOne (fun i ↦ s * d i) =
      (s • upperBidiagOne d) * Matrix.diagonal (fun i : Fin n ↦ s ^ (Fin.rev i).val) := by
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul,
    upperBidiagOne_apply, upperBidiagOne_apply]
  split_ifs with hij hs
  · subst hij; ring
  · rw [show (Fin.rev i).val = (Fin.rev j).val + 1 by simp only [Fin.val_rev]; omega, pow_succ]
    ring
  · ring

private lemma inv_diagonal_units (u : Fin n → Rˣ) :
    (Matrix.diagonal fun i ↦ (u i : R))⁻¹ = Matrix.diagonal fun i ↦ (((u i)⁻¹ : Rˣ) : R) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2; ext i; exact Units.mul_inv (u i)

/-- Unit `ℤ`-power diagonal torus conjugation scaling `((x ^ k : Rˣ) : R) • upperBidiagOne d` to
`upperBidiagOne (fun i ↦ ((x ^ k : Rˣ) : R) * d i)`. -/
theorem diagonal_zpow_conj_smul_upperBidiagOne (x : Rˣ) (k : ℤ) (d : Fin n → R) :
    Matrix.diagonal (fun i : Fin n ↦ ((x ^ (k * (i.val : ℤ)) : Rˣ) : R)) *
        (((x ^ k : Rˣ) : R) • upperBidiagOne d) *
        (Matrix.diagonal (fun i : Fin n ↦ ((x ^ (k * (i.val : ℤ)) : Rˣ) : R)))⁻¹ =
      upperBidiagOne (fun i ↦ ((x ^ k : Rˣ) : R) * d i) := by
  have hpow : (fun i : Fin n ↦ ((x ^ (k * (i.val : ℤ)) : Rˣ) : R)) =
      fun i : Fin n ↦ (((x ^ k : Rˣ) : R)) ^ i.val := by
    ext i; rw [_root_.zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]
  rw [hpow, diagonal_pow_mul_upperBidiagOne, ← hpow, Matrix.mul_assoc, inv_diagonal_units,
    Matrix.diagonal_mul_diagonal]
  have h1 : (fun i : Fin n ↦
      ((x ^ (k * (i.val : ℤ)) : Rˣ) : R) * (((x ^ (k * (i.val : ℤ)))⁻¹ : Rˣ) : R)) =
        fun _ ↦ 1 := funext fun i ↦ Units.mul_inv (x ^ (k * (i.val : ℤ)))
  rw [h1, Matrix.diagonal_one, Matrix.mul_one]

/-- Unit `ℤ`-power diagonal torus conjugation transforming
`upperBidiagOne (fun i ↦ ((x ^ k : Rˣ) : R) * d i)` into `((x ^ k : Rˣ) : R) • upperBidiagOne d`. -/
theorem diagonal_zpow_conj_upperBidiagOne (x : Rˣ) (k : ℤ) (d : Fin n → R) :
    Matrix.diagonal (fun i : Fin n ↦ ((x ^ (-(k * (i.val : ℤ))) : Rˣ) : R)) *
        upperBidiagOne (fun i ↦ ((x ^ k : Rˣ) : R) * d i) *
        (Matrix.diagonal (fun i : Fin n ↦ ((x ^ (-(k * (i.val : ℤ))) : Rˣ) : R)))⁻¹ =
      ((x ^ k : Rˣ) : R) • upperBidiagOne d := by
  have h := diagonal_zpow_conj_smul_upperBidiagOne x (-k) (fun i ↦ ((x ^ k : Rˣ) : R) * d i)
  simp only [neg_mul] at h
  have hd : (fun i : Fin n ↦ ((x ^ (-k) : Rˣ) : R) * (((x ^ k : Rˣ) : R) * d i)) = d :=
    funext fun i ↦ by
      rw [← mul_assoc, ← Units.val_mul, ← _root_.zpow_add, neg_add_cancel, zpow_zero,
        Units.val_one, one_mul]
  rw [hd] at h
  have hsmul := congrArg (fun M : Matrix (Fin n) (Fin n) R ↦ ((x ^ k : Rˣ) : R) • M) h
  simpa [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Units.val_mul] using hsmul

/-- Sharpness witness over `ℤ` showing that left and right diagonal factors in
`diagonal_pow_mul_upperBidiagOne` cannot be swapped. -/
theorem diagonal_pow_mul_upperBidiagOne_order_sharp_fin2_int :
    Matrix.diagonal (fun i : Fin 2 ↦ (2 : ℤ) ^ i.val) * upperBidiagOne (0 : Fin 2 → ℤ) ≠
      ((2 : ℤ) • upperBidiagOne (0 : Fin 2 → ℤ)) *
        Matrix.diagonal (fun i : Fin 2 ↦ (2 : ℤ) ^ i.val) := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply] at h01
  simp [upperBidiagOne_apply] at h01

end InterleaveAndScaling

/-! ### 6. Concrete witnesses and hypothesis-sharpness counterexamples -/

section Witnesses

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Concrete positive witness: `kostantCompanion ![1, 0] : Matrix (Fin 2) (Fin 2) ℚ` is
centralizer-regular. -/
theorem isCentralizerRegular_kostantCompanion_fin2_rat :
    LieAlgebra.IsCentralizerRegular ℚ (kostantCompanion (![1, 0] : Fin 2 → ℚ)) :=
  isCentralizerRegular_kostantCompanion (![1, 0] : Fin 2 → ℚ)

/-- Characteristic polynomial evaluation for the witness `kostantCompanion ![1, 0]` over `ℚ`:
`(kostantCompanion ![1, 0]).charpoly = X ^ 2 + X`. -/
theorem charpoly_kostantCompanion_fin2_rat :
    (kostantCompanion (![1, 0] : Fin 2 → ℚ)).charpoly = Polynomial.X ^ 2 + Polynomial.X := by
  rw [charpoly_kostantCompanion, Fin.sum_univ_two]
  simp [show Fin.rev (0 : Fin 2) = 1 from rfl, show Fin.rev (1 : Fin 2) = 0 from rfl]

/-- Over any field `K`, the zero matrix `0 : Matrix (Fin n) (Fin n) K` is centralizer-regular if
and only if `n ≤ 1`. -/
theorem isCentralizerRegular_zero_iff_le_one {n : ℕ} {K : Type*} [Field K] :
    LieAlgebra.IsCentralizerRegular K (0 : Matrix (Fin n) (Fin n) K) ↔ n ≤ 1 := by
  rw [isCentralizerRegular_iff_finrank_ker_ad_eq, map_zero, LinearMap.ker_zero, finrank_top,
    Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]
  exact ⟨fun h ↦ by nlinarith, fun hn ↦ by interval_cases n <;> rfl⟩

/-- Concrete negative witness: `(0 : Matrix (Fin 2) (Fin 2) ℚ)` is not centralizer-regular. -/
theorem not_isCentralizerRegular_zero_fin2_rat :
    ¬ LieAlgebra.IsCentralizerRegular ℚ (0 : Matrix (Fin 2) (Fin 2) ℚ) := by
  rw [isCentralizerRegular_zero_iff_le_one]; omega

end Witnesses

end Matrix
