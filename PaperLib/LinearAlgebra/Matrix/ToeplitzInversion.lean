/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.Diagonals
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lv–Huang Toeplitz Matrix Inversion and All-Ones Identity Perturbations

This module develops two algebraic matrix-inversion theories over general commutative rings and
fields under standard Lean axioms:

1. **Lv–Huang circulant-triangular Toeplitz inversion** (Lv and Huang, *Appl. Math. Lett.*
   20(12), 2007, 1189–1193, Theorem 1): whenever the two `n × n` linear systems
   `diagToeplitz n c *ᵥ x = toeplitzLvHuangVec n c` and `diagToeplitz n c *ᵥ y = Pi.single 0 1`
   admit solutions over an arbitrary commutative ring `R` (`[NeZero n]`), the Toeplitz matrix
   `diagToeplitz n c` is invertible and its inverse is expressed directly as the sum of two products
   of circulant and upper-triangular circulant-slice matrices,
   `circulant y * unitUpperSubCirculant x + circulant x * upperCirculant y`, with no auxiliary
   component non-vanishing side conditions. Row-minus-column wrappers are also provided for
   matrices of the form `of fun i j ↦ a ((i : ℤ) - (j : ℤ))`.
2. **Determinant and inverse of scalar-identity plus all-ones perturbations**: closed-form
   determinant, unit characterization, polynomial product identity, and nonsingular inverse
   formulas for `a • 1 + b • of (fun _ _ ↦ 1)` on arbitrary finite index types, together with
   concrete witnesses and boundary counterexamples over `ℚ`.

## Main declarations

- **Circulant-slice and Lv–Huang components (`Matrix`)**: `Matrix.upperCirculant`,
  `Matrix.unitUpperSubCirculant`, `Matrix.toeplitzLvHuangVec`, `Matrix.toeplitzLvHuangInv`.
- **Toeplitz persymmetry and Lv–Huang inversion (`Matrix`)**: `Matrix.toeplitz_rev_rev`,
  `Matrix.dotProduct_comp_rev_mulVec_toeplitz`, `Matrix.toeplitz_mul_toeplitzLvHuangInv`,
  `Matrix.toeplitzLvHuangInv_mul_toeplitz`, `Matrix.isUnit_toeplitz_of_lvHuang`,
  `Matrix.toeplitz_inv_eq_toeplitzLvHuangInv`.
- **Row-minus-column Toeplitz wrappers (`Matrix`)**: `Matrix.transpose_toeplitz`,
  `Matrix.of_sub_eq_toeplitz_neg`, `Matrix.of_sub_mul_toeplitzLvHuangInv`,
  `Matrix.toeplitzLvHuangInv_mul_of_sub`, `Matrix.isUnit_of_sub_of_lvHuang`,
  `Matrix.of_sub_inv_eq_toeplitzLvHuangInv`.
- **All-ones identity perturbations (`Matrix`)**: `Matrix.det_smul_one_add_smul_ones`,
  `Matrix.det_one_add_smul_ones`, `Matrix.smul_one_add_smul_ones_mul_sub`,
  `Matrix.sub_mul_smul_one_add_smul_ones`, `Matrix.isUnit_smul_one_add_smul_ones_iff`,
  `Matrix.isUnit_smul_one_add_smul_ones_iff_ne_zero`,
  `Matrix.inv_smul_one_add_smul_ones_of_ne_zero`, `Matrix.inv_one_add_smul_ones_of_ne_zero`,
  `Matrix.inv_smul_one_add_smul_ones_of_isUnit_of_ne_zero`,
  `Matrix.inv_smul_one_add_smul_ones_of_isUnit`.
- **Concrete witnesses and sharpness counterexamples (`Matrix`)**:
  `Matrix.exists_lvHuang_fin_two_witness`, `Matrix.exists_lvHuang_fin_three_witness`,
  `Matrix.exists_smul_one_add_smul_ones_fin_two_witness`,
  `Matrix.exists_smul_one_add_smul_ones_fin_three_witness`,
  `Matrix.exists_smul_one_add_smul_ones_singular_witness`,
  `Matrix.exists_smul_one_add_smul_ones_subsingleton_counterexample`.
-/

public section

namespace Matrix

/-! ### 1. Lv–Huang Circulant-Triangular Toeplitz Matrix Inversion -/

section LvHuangComponents

/-- The strict upper-triangular slice of the circulant matrix `Matrix.circulant v` on `Fin n`,
with `(i, j)`-entry `v (i - j)` for `i.val < j.val` and `0` otherwise. -/
def upperCirculant {n : ℕ} {R : Type*} [Zero R] (v : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  of fun i j ↦ if i.val < j.val then v (i - j) else 0

theorem upperCirculant_def {n : ℕ} {R : Type*} [Zero R] (v : Fin n → R) :
    upperCirculant v = of fun i j ↦ if i.val < j.val then v (i - j) else 0 := by rfl

@[simp, grind =]
theorem upperCirculant_apply {n : ℕ} {R : Type*} [Zero R] (v : Fin n → R) (i j : Fin n) :
    upperCirculant v i j = if i.val < j.val then v (i - j) else 0 := by rfl

@[simp]
theorem upperCirculant_zero {n : ℕ} {R : Type*} [Zero R] :
    upperCirculant (0 : Fin n → R) = 0 := by
  ext i j
  simp

/-- The unit upper-triangular partner `1 - upperCirculant v` on `Fin n`, with `1` on the main
diagonal, `-v (i - j)` strictly above the main diagonal, and `0` strictly below. -/
def unitUpperSubCirculant {n : ℕ} {R : Type*} [AddGroupWithOne R] (v : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  1 - upperCirculant v

theorem unitUpperSubCirculant_def {n : ℕ} {R : Type*} [AddGroupWithOne R] (v : Fin n → R) :
    unitUpperSubCirculant v = 1 - upperCirculant v := by rfl

@[simp, grind =]
theorem unitUpperSubCirculant_apply {n : ℕ} {R : Type*} [AddGroupWithOne R] (v : Fin n → R)
    (i j : Fin n) :
    unitUpperSubCirculant v i j =
      if i = j then 1 else if i.val < j.val then -v (i - j) else 0 := by
  rw [unitUpperSubCirculant_def, Matrix.sub_apply, Matrix.one_apply, upperCirculant_apply]
  split_ifs with hij hlt
  · exact absurd hij (Fin.ne_of_lt hlt)
  · simp
  · simp
  · simp

@[simp]
theorem unitUpperSubCirculant_zero {n : ℕ} {R : Type*} [AddGroupWithOne R] :
    unitUpperSubCirculant (0 : Fin n → R) = 1 := by
  simp [unitUpperSubCirculant_def]

/-- The Lv–Huang right-hand side vector associated to `Matrix.diagToeplitz n c`
(`T i j = c (j - i)`), equal to `0` at index `0` and `c (n - k) - c (-k)` at nonzero indices
`k : Fin n`. -/
def toeplitzLvHuangVec (n : ℕ) {R : Type*} [Zero R] [Sub R] (c : ℤ → R) : Fin n → R :=
  fun k ↦ if k.val = 0 then 0 else c ((n - k.val : ℕ) : ℤ) - c (-(k.val : ℤ))

theorem toeplitzLvHuangVec_def (n : ℕ) {R : Type*} [Zero R] [Sub R] (c : ℤ → R) :
    toeplitzLvHuangVec n c =
      fun k ↦ if k.val = 0 then 0 else c ((n - k.val : ℕ) : ℤ) - c (-(k.val : ℤ)) := by rfl

@[simp, grind =]
theorem toeplitzLvHuangVec_apply (n : ℕ) {R : Type*} [Zero R] [Sub R] (c : ℤ → R) (k : Fin n) :
    toeplitzLvHuangVec n c k =
      if k.val = 0 then 0 else c ((n - k.val : ℕ) : ℤ) - c (-(k.val : ℤ)) := by rfl

@[grind =]
theorem toeplitzLvHuangVec_zero (n : ℕ) [NeZero n] {R : Type*} [Zero R] [Sub R] (c : ℤ → R) :
    toeplitzLvHuangVec n c 0 = 0 := by
  simp

theorem toeplitzLvHuangVec_apply_of_ne_zero {n : ℕ} {R : Type*} [Zero R] [Sub R] (c : ℤ → R)
    {k : Fin n} (hk : k.val ≠ 0) :
    toeplitzLvHuangVec n c k = c ((n - k.val : ℕ) : ℤ) - c (-(k.val : ℤ)) := by
  simp [hk]

theorem toeplitzLvHuangVec_comp_neg_apply (n : ℕ) {R : Type*} [Zero R] [Sub R] (a : ℤ → R)
    (k : Fin n) :
    toeplitzLvHuangVec n (fun m ↦ a (-m)) k =
      if k.val = 0 then 0 else a ((k.val : ℤ) - (n : ℤ)) - a (k.val : ℤ) := by
  rw [toeplitzLvHuangVec_apply]
  split_ifs with hk
  · rfl
  · have hkn : k.val ≤ n := Nat.le_of_lt k.isLt
    have h1 : -(((n - k.val : ℕ) : ℤ)) = (k.val : ℤ) - (n : ℤ) := by omega
    rw [h1, neg_neg]

/-- The Lv–Huang candidate inverse matrix constructed from solutions `x, y : Fin n → R` via
circulant and upper-triangular circulant-slice factors. -/
def toeplitzLvHuangInv {n : ℕ} {R : Type*} [CommRing R] (x y : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  circulant y * unitUpperSubCirculant x + circulant x * upperCirculant y

theorem toeplitzLvHuangInv_def {n : ℕ} {R : Type*} [CommRing R] (x y : Fin n → R) :
    toeplitzLvHuangInv x y =
      circulant y * unitUpperSubCirculant x + circulant x * upperCirculant y := by rfl

end LvHuangComponents

section LvHuangInversion

/-- Persymmetry of a Toeplitz matrix with respect to the order-reversing involution `Fin.rev`. -/
theorem toeplitz_rev_rev {R : Type*} (n : ℕ) (c : ℤ → R) (i j : Fin n) :
    diagToeplitz n c (Fin.rev i) (Fin.rev j) = diagToeplitz n c j i := by
  simp only [diagToeplitz_apply, Fin.val_rev]
  congr 1
  omega

/-- Bilinear persymmetry identity for `Matrix.diagToeplitz` against `Fin.rev`. -/
theorem dotProduct_comp_rev_mulVec_toeplitz {R : Type*} [CommRing R] (n : ℕ) (c : ℤ → R)
    (u v : Fin n → R) :
    (u ∘ Fin.rev) ⬝ᵥ (diagToeplitz n c *ᵥ v) = (diagToeplitz n c *ᵥ u) ⬝ᵥ (v ∘ Fin.rev) := by
  simp only [dotProduct, mulVec, Function.comp_apply]
  rw [← Equiv.sum_comp Fin.revPerm]
  simp only [Fin.revPerm_apply, Fin.rev_rev, Finset.mul_sum]
  have hinner : ∀ i : Fin n,
      ∑ j : Fin n, u i * (diagToeplitz n c (Fin.rev i) j * v j) =
        ∑ j : Fin n, (diagToeplitz n c j i * u i) * v (Fin.rev j) := by
    intro i
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.revPerm_apply, toeplitz_rev_rev]
    ring
  simp_rw [hinner]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_mul]

private lemma dotProduct_comp_rev_left {n : ℕ} {R : Type*} [Semiring R] (f g : Fin n → R) :
    (f ∘ Fin.rev) ⬝ᵥ g = f ⬝ᵥ (g ∘ Fin.rev) := by
  simp only [dotProduct, Function.comp_apply]
  rw [← Equiv.sum_comp Fin.revPerm]
  simp

private lemma rev_zero_sub {n : ℕ} [NeZero n] (k : Fin n) :
    Fin.rev (0 : Fin n) - k = Fin.rev k := by
  rw [sub_eq_iff_eq_add]
  ext
  rw [Fin.val_add, Fin.val_rev, Fin.val_rev, Fin.val_zero]
  have hlt : n - (k.val + 1) + k.val < n := by omega
  rw [Nat.mod_eq_of_lt hlt]
  omega

private lemma zero_sub_succ_eq_rev {n : ℕ} [NeZero n] (j : Fin n) (hj : j.val + 1 < n) :
    (0 : Fin n) - ⟨j.val + 1, hj⟩ = Fin.rev j := by
  rw [sub_eq_iff_eq_add]
  ext
  rw [Fin.val_zero, Fin.val_add, Fin.val_rev]
  have hsum : n - (j.val + 1) + (j.val + 1) = n := by omega
  rw [hsum, Nat.mod_self]

private lemma rev_flip_add_eq {n : ℕ} {j k : Fin n} (hk : k.val < j.val) :
    Fin.rev (⟨j.val - 1 - k.val, by omega⟩ : Fin n) + j = k := by
  ext
  rw [Fin.val_add, Fin.val_rev]
  have hsum : n - (j.val - 1 - k.val + 1) + j.val = n + k.val := by omega
  rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt k.isLt]

private lemma toeplitzLvHuangInv_rev_zero_apply {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    (x y : Fin n → R) (j : Fin n) :
    toeplitzLvHuangInv x y (Fin.rev 0) j = y (Fin.rev j) := by
  rw [toeplitzLvHuangInv_def, unitUpperSubCirculant_def, mul_sub, mul_one, Matrix.add_apply,
    Matrix.sub_apply, circulant_apply, rev_zero_sub, Matrix.mul_apply, Matrix.mul_apply]
  suffices hsum :
      (∑ k : Fin n, circulant y (Fin.rev 0) k * upperCirculant x k j) =
        ∑ k : Fin n, circulant x (Fin.rev 0) k * upperCirculant y k j by
    rw [hsum, sub_add_cancel]
  simp only [circulant_apply, upperCirculant_apply, rev_zero_sub, mul_ite, mul_zero,
    ← Finset.sum_filter]
  refine Finset.sum_bij (fun k hk ↦ ⟨j.val - 1 - k.val, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      omega⟩) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    omega
  · intro k₁ hk₁ k₂ hk₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
    have hval := congrArg Fin.val h
    ext
    dsimp at hval
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨⟨j.val - 1 - k.val, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · ext
      dsimp
      omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have h1 : Fin.rev (⟨j.val - 1 - k.val, by omega⟩ : Fin n) = k - j :=
      eq_sub_iff_add_eq.mpr (rev_flip_add_eq hk)
    have hk' : (⟨j.val - 1 - k.val, by omega⟩ : Fin n).val < j.val := by
      dsimp
      omega
    have h2 : (⟨j.val - 1 - k.val, by omega⟩ : Fin n) - j = Fin.rev k := by
      symm
      rw [eq_sub_iff_add_eq]
      convert rev_flip_add_eq hk' using 2
      ext
      dsimp
      omega
    rw [h1, h2, mul_comm]

private lemma circulant_single_one_shift_mulVec {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    (h1 : 1 < n) (v : Fin n → R) (i : Fin n) :
    (circulant (Pi.single (⟨1, h1⟩ : Fin n) (1 : R)) *ᵥ v) i = v (i - ⟨1, h1⟩) := by
  simp only [mulVec, dotProduct, circulant_apply]
  rw [Finset.sum_eq_single (i - ⟨1, h1⟩)]
  · simp
  · intro k _ hk
    have hne : i - k ≠ (⟨1, h1⟩ : Fin n) := by
      intro heq
      apply hk
      rw [← heq]
      abel
    simp [Pi.single_eq_of_ne hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma col_upperCirculant_succ {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    (v : Fin n → R) (j : Fin n) (hj : j.val + 1 < n) :
    (fun k ↦ upperCirculant v k ⟨j.val + 1, hj⟩) =
      circulant (Pi.single ⟨1, by omega⟩ (1 : R)) *ᵥ (fun k ↦ upperCirculant v k j) +
        v (Fin.rev j) • Pi.single 0 1 := by
  have h1 : 1 < n := by omega
  let s1 : Fin n := ⟨1, h1⟩
  have hj' : j + s1 = ⟨j.val + 1, hj⟩ := by
    ext
    rw [Fin.val_add, Nat.mod_eq_of_lt hj]
  ext k
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, circulant_single_one_shift_mulVec h1]
  by_cases hk0 : k = 0
  · subst hk0
    have h0s : (0 : Fin n) - s1 = Fin.rev 0 := by
      rw [sub_eq_iff_eq_add]
      ext
      rw [Fin.val_zero, Fin.val_add, Fin.val_rev, Fin.val_zero]
      have hn : n - 1 + 1 = n := by omega
      rw [hn, Nat.mod_self]
    rw [h0s, upperCirculant_apply, upperCirculant_apply, zero_sub_succ_eq_rev j hj]
    simp only [Fin.val_zero, Fin.val_rev, zero_add, Nat.zero_lt_succ, ↓reduceIte,
      Pi.single_eq_same, mul_one]
    split_ifs with hlt
    · exfalso; omega
    · exact (zero_add _).symm
  · have hkpos : 1 ≤ k.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hk0)
    have hks : k - (⟨1, h1⟩ : Fin n) = ⟨k.val - 1, by omega⟩ := by
      rw [sub_eq_iff_eq_add]
      ext
      rw [Fin.val_add]
      have hlt : k.val - 1 + 1 < n := by omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
    have hsub : k - (⟨1, h1⟩ : Fin n) - j = k - ⟨j.val + 1, hj⟩ := by
      rw [← hj', sub_sub, add_comm s1 j]
    rw [upperCirculant_apply, upperCirculant_apply, hsub, Pi.single_eq_of_ne hk0, mul_zero,
      add_zero]
    have hiff : (k - (⟨1, h1⟩ : Fin n)).val < j.val ↔ k.val < j.val + 1 := by
      rw [hks]
      dsimp
      omega
    simp only [hiff]

private lemma col_mul_eq_mulVec {n : ℕ} {R : Type*} [Semiring R]
    (A B : Matrix (Fin n) (Fin n) R) (j : Fin n) :
    (fun i ↦ (A * B) i j) = A *ᵥ fun k ↦ B k j := by
  ext i
  simp [Matrix.mul_apply, mulVec, dotProduct]

private lemma circulant_mulVec_single_zero {n : ℕ} [NeZero n] {R : Type*} [Semiring R]
    (v : Fin n → R) :
    circulant v *ᵥ (Pi.single 0 1 : Fin n → R) = v := by
  ext i
  simp [mulVec, circulant_apply]

private lemma circulant_single_one_mulVec_single {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    (h1 : 1 < n) (j : Fin n) (hj : j.val + 1 < n) :
    circulant (Pi.single (⟨1, h1⟩ : Fin n) (1 : R)) *ᵥ (Pi.single j 1 : Fin n → R) =
      Pi.single ⟨j.val + 1, hj⟩ 1 := by
  ext k
  rw [circulant_single_one_shift_mulVec h1]
  have hj' : j + (⟨1, h1⟩ : Fin n) = ⟨j.val + 1, hj⟩ := by
    ext
    rw [Fin.val_add, Nat.mod_eq_of_lt hj]
  have hiff : k - (⟨1, h1⟩ : Fin n) = j ↔ k = ⟨j.val + 1, hj⟩ := by
    rw [sub_eq_iff_eq_add, hj']
  simp only [Pi.single_apply, hiff]

private lemma col_toeplitzLvHuangInv_eq {n : ℕ} {R : Type*} [CommRing R]
    (x y : Fin n → R) (m : Fin n) :
    (fun i ↦ toeplitzLvHuangInv x y i m) =
      circulant y *ᵥ ((fun k ↦ (1 : Matrix (Fin n) (Fin n) R) k m) -
          fun k ↦ upperCirculant x k m) +
        circulant x *ᵥ fun k ↦ upperCirculant y k m := by
  have hsub : (fun k ↦ unitUpperSubCirculant x k m) =
      (fun k ↦ (1 : Matrix (Fin n) (Fin n) R) k m) - fun k ↦ upperCirculant x k m := by
    ext k
    rw [unitUpperSubCirculant_def, Matrix.sub_apply, Pi.sub_apply]
  calc (fun i ↦ toeplitzLvHuangInv x y i m)
      = (fun i ↦ (circulant y * unitUpperSubCirculant x) i m) +
          fun i ↦ (circulant x * upperCirculant y) i m := by
        ext i
        rw [toeplitzLvHuangInv_def, Matrix.add_apply, Pi.add_apply]
    _ = circulant y *ᵥ ((fun k ↦ (1 : Matrix (Fin n) (Fin n) R) k m) -
          fun k ↦ upperCirculant x k m) +
          circulant x *ᵥ fun k ↦ upperCirculant y k m := by
        rw [col_mul_eq_mulVec, col_mul_eq_mulVec, hsub]

private lemma col_toeplitzLvHuangInv_zero {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    (x y : Fin n → R) :
    (fun i ↦ toeplitzLvHuangInv x y i 0) = y := by
  have hu : ∀ v : Fin n → R, (fun k ↦ upperCirculant v k 0) = 0 := by
    intro v
    ext k
    simp [upperCirculant_apply]
  have h1 : (fun k : Fin n ↦ (1 : Matrix (Fin n) (Fin n) R) k 0) = Pi.single 0 1 := by
    ext k
    simp [Matrix.one_apply, Pi.single_apply]
  rw [col_toeplitzLvHuangInv_eq, hu x, hu y, sub_zero, mulVec_zero, add_zero, h1,
    circulant_mulVec_single_zero]

private lemma col_toeplitzLvHuangInv_succ {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    (x y : Fin n → R) (j : Fin n) (hj : j.val + 1 < n) :
    (fun i ↦ toeplitzLvHuangInv x y i ⟨j.val + 1, hj⟩) =
      circulant (Pi.single ⟨1, by omega⟩ (1 : R)) *ᵥ (fun i ↦ toeplitzLvHuangInv x y i j) -
        x (Fin.rev j) • y + y (Fin.rev j) • x := by
  have h1 : 1 < n := by omega
  let s1 : Fin n := ⟨1, h1⟩
  let Z : Matrix (Fin n) (Fin n) R := circulant (Pi.single s1 1)
  have hcomm : ∀ (v u : Fin n → R), circulant v *ᵥ (Z *ᵥ u) = Z *ᵥ (circulant v *ᵥ u) := by
    intro v u
    rw [mulVec_mulVec, Fin.circulant_mul_comm, ← mulVec_mulVec]
  have hcol1 : ∀ m : Fin n,
      (fun k : Fin n ↦ (1 : Matrix (Fin n) (Fin n) R) k m) = Pi.single m 1 := by
    intro m
    ext k
    simp [Matrix.one_apply, Pi.single_apply]
  have hZsingle : Z *ᵥ (Pi.single j 1 : Fin n → R) = Pi.single ⟨j.val + 1, hj⟩ 1 :=
    circulant_single_one_mulVec_single h1 j hj
  rw [col_toeplitzLvHuangInv_eq x y ⟨j.val + 1, hj⟩, col_toeplitzLvHuangInv_eq x y j,
    hcol1 ⟨j.val + 1, hj⟩, hcol1 j, ← hZsingle, col_upperCirculant_succ x j hj,
    col_upperCirculant_succ y j hj]
  change circulant y *ᵥ (Z *ᵥ Pi.single j 1 -
        (Z *ᵥ (fun k ↦ upperCirculant x k j) + x (Fin.rev j) • Pi.single 0 1)) +
      circulant x *ᵥ (Z *ᵥ (fun k ↦ upperCirculant y k j) + y (Fin.rev j) • Pi.single 0 1) =
    Z *ᵥ (circulant y *ᵥ (Pi.single j 1 - fun k ↦ upperCirculant x k j) +
        circulant x *ᵥ fun k ↦ upperCirculant y k j) -
      x (Fin.rev j) • y + y (Fin.rev j) • x
  have hsub :
      Z *ᵥ (Pi.single j 1 : Fin n → R) -
        (Z *ᵥ (fun k ↦ upperCirculant x k j) + x (Fin.rev j) • Pi.single 0 1) =
        Z *ᵥ (Pi.single j 1 - fun k ↦ upperCirculant x k j) - x (Fin.rev j) • Pi.single 0 1 := by
    rw [mulVec_sub, sub_add_eq_sub_sub]
  rw [hsub, mulVec_sub, mulVec_add, mulVec_smul, mulVec_smul, circulant_mulVec_single_zero,
    circulant_mulVec_single_zero, hcomm, hcomm, mulVec_add]
  abel

private lemma toeplitz_mulVec_shift {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    (h1 : 1 < n) (c : ℤ → R) (w : Fin n → R) :
    diagToeplitz n c *ᵥ (circulant (Pi.single ⟨1, h1⟩ (1 : R)) *ᵥ w) =
      circulant (Pi.single ⟨1, h1⟩ (1 : R)) *ᵥ (diagToeplitz n c *ᵥ w) +
        ((toeplitzLvHuangVec n c ∘ Fin.rev) ⬝ᵥ w) • Pi.single 0 1 -
        w (Fin.rev 0) • toeplitzLvHuangVec n c := by
  let s1 : Fin n := ⟨1, h1⟩
  have hsum_shift : ∀ i : Fin n,
      (diagToeplitz n c *ᵥ (circulant (Pi.single (⟨1, h1⟩ : Fin n) (1 : R)) *ᵥ w)) i =
        ∑ m : Fin n, c (((m + s1 : Fin n) : ℤ) - (i : ℤ)) * w m := by
    intro i
    rw [mulVec, dotProduct]
    simp only [diagToeplitz_apply, circulant_single_one_shift_mulVec h1]
    refine Fintype.sum_equiv (Equiv.subRight s1) _ _ fun k ↦ ?_
    simp [s1]
  have hm_succ : ∀ {m : Fin n}, m ≠ Fin.rev 0 → ((m + s1 : Fin n) : ℤ) = (m : ℤ) + 1 := by
    intro m hm
    have hlt : m.val + 1 < n := by
      have hne : m.val ≠ n - 1 := fun hv ↦ hm (Fin.ext (by simp [Fin.val_rev, hv]))
      omega
    have hval : (m + s1).val = m.val + 1 := by
      rw [Fin.val_add, Nat.mod_eq_of_lt hlt]
    exact congrArg Nat.cast hval
  have hm_last : ((Fin.rev (0 : Fin n) + s1 : Fin n) : ℤ) = 0 := by
    have hval : (Fin.rev (0 : Fin n) + s1).val = 0 := by
      rw [Fin.val_add, Fin.val_rev, Fin.val_zero]
      have hn : n - 1 + 1 = n := by omega
      rw [hn, Nat.mod_self]
    exact congrArg Nat.cast hval
  ext i
  rw [hsum_shift i, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, circulant_single_one_shift_mulVec h1]
  by_cases hi0 : i = 0
  · subst hi0
    have h0s : (0 : Fin n) - s1 = Fin.rev 0 := by
      rw [sub_eq_iff_eq_add]
      ext
      rw [Fin.val_zero, Fin.val_add, Fin.val_rev, Fin.val_zero]
      have hn : n - 1 + 1 = n := by omega
      rw [hn, Nat.mod_self]
    rw [h0s, toeplitzLvHuangVec_zero, mul_zero, sub_zero, Pi.single_eq_same, mul_one]
    simp only [mulVec, dotProduct, diagToeplitz_apply, Function.comp_apply, Fin.val_zero,
      Nat.cast_zero, sub_zero]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : m = Fin.rev 0
    · subst hm
      rw [hm_last, Fin.rev_rev, toeplitzLvHuangVec_zero, zero_mul, add_zero, sub_self]
    · rw [hm_succ hm]
      have hrev_ne : (Fin.rev m).val ≠ 0 := by
        rw [Fin.val_rev]
        have hne : m.val ≠ n - 1 := fun hv ↦ hm (Fin.ext (by simp [Fin.val_rev, hv]))
        omega
      rw [toeplitzLvHuangVec_apply_of_ne_zero c hrev_ne]
      have h1z : (((n - (Fin.rev m).val : ℕ) : ℤ)) = (m : ℤ) + 1 := by
        rw [Fin.val_rev]
        omega
      have h2z : -(((Fin.rev m).val : ℤ)) = (m : ℤ) - ((Fin.rev (0 : Fin n) : ℤ)) := by
        rw [Fin.val_rev, Fin.val_rev, Fin.val_zero]
        omega
      rw [h1z, h2z]
      ring
  · have hipos : 1 ≤ i.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi0)
    have his : ((i - (⟨1, h1⟩ : Fin n) : Fin n) : ℤ) = (i : ℤ) - 1 := by
      have hval : (i - (⟨1, h1⟩ : Fin n)).val = i.val - 1 := by
        have heq : i - (⟨1, h1⟩ : Fin n) = ⟨i.val - 1, by omega⟩ := by
          rw [sub_eq_iff_eq_add]
          ext
          rw [Fin.val_add]
          have hlt : i.val - 1 + 1 < n := by omega
          rw [Nat.mod_eq_of_lt hlt]
          omega
        rw [heq]
      rw [hval]
      omega
    rw [Pi.single_eq_of_ne hi0, mul_zero, add_zero,
      toeplitzLvHuangVec_apply_of_ne_zero c (Fin.val_ne_of_ne hi0)]
    simp only [mulVec, dotProduct, diagToeplitz_apply, his]
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ (Fin.rev (0 : Fin n))),
      ← Finset.sum_erase_add Finset.univ (fun m : Fin n ↦ c ((m : ℤ) - ((i : ℤ) - 1)) * w m)
        (Finset.mem_univ (Fin.rev (0 : Fin n)))]
    have herase :
        (∑ m ∈ Finset.univ.erase (Fin.rev (0 : Fin n)),
            c (((m + s1 : Fin n) : ℤ) - (i : ℤ)) * w m) =
          ∑ m ∈ Finset.univ.erase (Fin.rev (0 : Fin n)),
            c ((m : ℤ) - ((i : ℤ) - 1)) * w m := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [hm_succ (Finset.ne_of_mem_erase hm)]
      congr 2
      ring
    rw [herase, hm_last]
    have hni : (((n - i.val : ℕ) : ℤ)) = (n : ℤ) - (i : ℤ) := by omega
    have hrev0 : ((Fin.rev (0 : Fin n) : ℤ)) = (n : ℤ) - 1 := by
      rw [Fin.val_rev, Fin.val_zero]
      omega
    have hsubn : (n : ℤ) - 1 - ((i : ℤ) - 1) = (n : ℤ) - (i : ℤ) := by ring
    rw [hni, hrev0, zero_sub, hsubn]
    ring

/-- **Lv–Huang Toeplitz right-inverse theorem** over an arbitrary commutative ring: if
`diagToeplitz n c *ᵥ x = toeplitzLvHuangVec n c` and `diagToeplitz n c *ᵥ y = Pi.single 0 1`, then
`toeplitzLvHuangInv x y` is a right inverse of `diagToeplitz n c`. -/
theorem toeplitz_mul_toeplitzLvHuangInv {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    (c : ℤ → R) {x y : Fin n → R}
    (hx : diagToeplitz n c *ᵥ x = toeplitzLvHuangVec n c)
    (hy : diagToeplitz n c *ᵥ y = Pi.single 0 1) :
    diagToeplitz n c * toeplitzLvHuangInv x y = 1 := by
  have hcol : ∀ (k : ℕ) (hk : k < n),
      diagToeplitz n c *ᵥ (fun i ↦ toeplitzLvHuangInv x y i ⟨k, hk⟩) = Pi.single ⟨k, hk⟩ 1 := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hz : (⟨0, hk⟩ : Fin n) = 0 := rfl
      rw [hz, col_toeplitzLvHuangInv_zero, hy]
    | succ k ih =>
      intro hk
      let j : Fin n := ⟨k, by omega⟩
      have h1 : 1 < n := by omega
      have hj_ih : diagToeplitz n c *ᵥ (fun i ↦ toeplitzLvHuangInv x y i j) = Pi.single j 1 :=
        ih (by omega)
      have hZsingle := circulant_single_one_mulVec_single (R := R) h1 j hk
      have hdot :
          (toeplitzLvHuangVec n c ∘ Fin.rev) ⬝ᵥ (fun i ↦ toeplitzLvHuangInv x y i j) =
            x (Fin.rev j) := by
        rw [← hx, dotProduct_comp_rev_left, ← dotProduct_comp_rev_mulVec_toeplitz, hj_ih]
        simp
      rw [col_toeplitzLvHuangInv_succ x y j hk, mulVec_add, mulVec_sub, mulVec_smul, mulVec_smul,
        toeplitz_mulVec_shift h1 c, hj_ih, hZsingle, hdot,
        toeplitzLvHuangInv_rev_zero_apply x y j, hx, hy]
      abel
  ext i j
  have hij := congrFun (hcol j.val j.isLt) i
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [mulVec, dotProduct, Pi.single_apply] at hij
  exact hij

/-- **Lv–Huang Toeplitz left-inverse theorem** over an arbitrary commutative ring. -/
theorem toeplitzLvHuangInv_mul_toeplitz {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    (c : ℤ → R) {x y : Fin n → R}
    (hx : diagToeplitz n c *ᵥ x = toeplitzLvHuangVec n c)
    (hy : diagToeplitz n c *ᵥ y = Pi.single 0 1) :
    toeplitzLvHuangInv x y * diagToeplitz n c = 1 :=
  mul_eq_one_comm.mp (toeplitz_mul_toeplitzLvHuangInv c hx hy)

/-- Solvability of the two Lv–Huang fundamental linear systems implies invertibility of
`Matrix.diagToeplitz n c` over any commutative ring. -/
theorem isUnit_toeplitz_of_lvHuang {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    (c : ℤ → R) {x y : Fin n → R}
    (hx : diagToeplitz n c *ᵥ x = toeplitzLvHuangVec n c)
    (hy : diagToeplitz n c *ᵥ y = Pi.single 0 1) :
    IsUnit (diagToeplitz n c) :=
  ⟨⟨diagToeplitz n c, toeplitzLvHuangInv x y,
    toeplitz_mul_toeplitzLvHuangInv c hx hy,
    toeplitzLvHuangInv_mul_toeplitz c hx hy⟩, rfl⟩

/-- **Lv–Huang Toeplitz inversion formula**: over any commutative ring `R`, the nonsingular
inverse of `Matrix.diagToeplitz n c` equals `Matrix.toeplitzLvHuangInv x y`. -/
theorem toeplitz_inv_eq_toeplitzLvHuangInv {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    (c : ℤ → R) {x y : Fin n → R}
    (hx : diagToeplitz n c *ᵥ x = toeplitzLvHuangVec n c)
    (hy : diagToeplitz n c *ᵥ y = Pi.single 0 1) :
    (diagToeplitz n c)⁻¹ = toeplitzLvHuangInv x y :=
  inv_eq_right_inv (toeplitz_mul_toeplitzLvHuangInv c hx hy)

end LvHuangInversion

/-! ### 2. Row-Minus-Column Toeplitz Convention Wrappers -/

section RowToeplitzWrappers

/-- Transposing `Matrix.diagToeplitz n c` negates the symbol index. -/
theorem transpose_toeplitz {R : Type*} (n : ℕ) (c : ℤ → R) :
    (diagToeplitz n c)ᵀ = diagToeplitz n (fun k ↦ c (-k)) := by
  ext i j
  simp only [transpose_apply, diagToeplitz_apply]
  congr 1
  omega

/-- Bridge from row-minus-column Toeplitz matrices `of fun i j ↦ a ((i : ℤ) - (j : ℤ))` to
`Matrix.diagToeplitz` with reflected symbol `fun k ↦ a (-k)`. -/
theorem of_sub_eq_toeplitz_neg {R : Type*} (n : ℕ) (a : ℤ → R) :
    (of fun i j : Fin n ↦ a ((i : ℤ) - (j : ℤ))) = diagToeplitz n (fun k ↦ a (-k)) := by
  ext i j
  simp only [of_apply, diagToeplitz_apply]
  congr 1
  omega

/-- Right-inverse Lv–Huang identity for row-minus-column Toeplitz matrices
`T i j = a ((i : ℤ) - (j : ℤ))`. -/
theorem of_sub_mul_toeplitzLvHuangInv {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    (a : ℤ → R) {x y : Fin n → R}
    (hx : (of fun i j : Fin n ↦ a ((i : ℤ) - (j : ℤ))) *ᵥ x =
      fun k ↦ if k.val = 0 then 0 else a ((k.val : ℤ) - (n : ℤ)) - a (k.val : ℤ))
    (hy : (of fun i j : Fin n ↦ a ((i : ℤ) - (j : ℤ))) *ᵥ y = Pi.single 0 1) :
    (of fun i j : Fin n ↦ a ((i : ℤ) - (j : ℤ))) * toeplitzLvHuangInv x y = 1 := by
  rw [of_sub_eq_toeplitz_neg] at hx hy ⊢
  refine toeplitz_mul_toeplitzLvHuangInv (fun k ↦ a (-k)) ?_ hy
  rw [hx]
  ext k
  exact (toeplitzLvHuangVec_comp_neg_apply n a k).symm

/-- Left-inverse Lv–Huang identity for row-minus-column Toeplitz matrices
`T i j = a ((i : ℤ) - (j : ℤ))`. -/
theorem toeplitzLvHuangInv_mul_of_sub {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    (a : ℤ → R) {x y : Fin n → R}
    (hx : (of fun i j : Fin n ↦ a ((i : ℤ) - (j : ℤ))) *ᵥ x =
      fun k ↦ if k.val = 0 then 0 else a ((k.val : ℤ) - (n : ℤ)) - a (k.val : ℤ))
    (hy : (of fun i j : Fin n ↦ a ((i : ℤ) - (j : ℤ))) *ᵥ y = Pi.single 0 1) :
    toeplitzLvHuangInv x y * (of fun i j : Fin n ↦ a ((i : ℤ) - (j : ℤ))) = 1 :=
  mul_eq_one_comm.mp (of_sub_mul_toeplitzLvHuangInv a hx hy)

/-- Unit criterion via Lv–Huang linear systems for row-minus-column Toeplitz matrices. -/
theorem isUnit_of_sub_of_lvHuang {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    (a : ℤ → R) {x y : Fin n → R}
    (hx : (of fun i j : Fin n ↦ a ((i : ℤ) - (j : ℤ))) *ᵥ x =
      fun k ↦ if k.val = 0 then 0 else a ((k.val : ℤ) - (n : ℤ)) - a (k.val : ℤ))
    (hy : (of fun i j : Fin n ↦ a ((i : ℤ) - (j : ℤ))) *ᵥ y = Pi.single 0 1) :
    IsUnit (of fun i j : Fin n ↦ a ((i : ℤ) - (j : ℤ))) :=
  ⟨⟨_, toeplitzLvHuangInv x y,
    of_sub_mul_toeplitzLvHuangInv a hx hy,
    toeplitzLvHuangInv_mul_of_sub a hx hy⟩, rfl⟩

/-- Nonsingular inverse formula for row-minus-column Toeplitz matrices
`T i j = a ((i : ℤ) - (j : ℤ))`. -/
theorem of_sub_inv_eq_toeplitzLvHuangInv {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    (a : ℤ → R) {x y : Fin n → R}
    (hx : (of fun i j : Fin n ↦ a ((i : ℤ) - (j : ℤ))) *ᵥ x =
      fun k ↦ if k.val = 0 then 0 else a ((k.val : ℤ) - (n : ℤ)) - a (k.val : ℤ))
    (hy : (of fun i j : Fin n ↦ a ((i : ℤ) - (j : ℤ))) *ᵥ y = Pi.single 0 1) :
    (of fun i j : Fin n ↦ a ((i : ℤ) - (j : ℤ)))⁻¹ = toeplitzLvHuangInv x y :=
  inv_eq_right_inv (of_sub_mul_toeplitzLvHuangInv a hx hy)

end RowToeplitzWrappers

/-! ### 3. Determinant and Inverse of Scalar-Identity Plus All-Ones Perturbations -/

section SmulOneAddSmulOnes

/-- Determinant of `a • 1 + b • of (fun _ _ ↦ 1)` on a nonempty finite index type over any
commutative ring `R`. -/
theorem det_smul_one_add_smul_ones {ι R : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [CommRing R] (a b : R) :
    (a • (1 : Matrix ι ι R) + b • of (fun _ _ ↦ (1 : R))).det =
      a ^ (Fintype.card ι - 1) * (a + Fintype.card ι • b) := by
  have hmat :
      a • (1 : Matrix ι ι R) + b • of (fun _ _ ↦ (1 : R)) =
        diagonal (fun _ : ι ↦ a) + vecMulVec (fun _ : ι ↦ b) (fun _ : ι ↦ (1 : R)) := by
    ext i j
    simp [Matrix.one_apply, diagonal_apply, vecMulVec_apply]
  have hpos : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hpow : a ^ Fintype.card ι = a ^ (Fintype.card ι - 1) * a := by
    rw [← pow_succ, Nat.sub_add_cancel hpos]
  rw [hmat, det_diagonal_add_vecMulVec_prod_erase]
  simp only [Finset.prod_const, Finset.card_univ, Finset.card_erase_of_mem (Finset.mem_univ _),
    mul_one, Finset.sum_const, nsmul_eq_mul, hpow]
  ring

/-- Determinant of `1 + b • of (fun _ _ ↦ 1)` on a finite index type over any commutative ring. -/
theorem det_one_add_smul_ones {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (b : R) :
    ((1 : Matrix ι ι R) + b • of (fun _ _ ↦ (1 : R))).det = 1 + Fintype.card ι • b := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    simp [Fintype.card_eq_zero]
  | inr h =>
    simpa using det_smul_one_add_smul_ones (ι := ι) (1 : R) b

/-- Polynomial right-product identity for `a • 1 + b • of (fun _ _ ↦ 1)` over any commutative
ring `R` and any finite index type `ι`. -/
theorem smul_one_add_smul_ones_mul_sub {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (a b : R) :
    (a • (1 : Matrix ι ι R) + b • of (fun _ _ ↦ (1 : R))) *
        ((a + Fintype.card ι • b) • (1 : Matrix ι ι R) - b • of (fun _ _ ↦ (1 : R))) =
      (a * (a + Fintype.card ι • b)) • (1 : Matrix ι ι R) := by
  have hJ : (of (fun _ _ : ι ↦ (1 : R)) * of (fun _ _ : ι ↦ (1 : R))) =
      Fintype.card ι • of (fun _ _ : ι ↦ (1 : R)) := by
    ext i j
    simp [Matrix.mul_apply]
  ext i j
  simp only [add_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hJ,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, of_apply]
  simp only [nsmul_eq_mul, smul_eq_mul]
  split_ifs <;> ring

/-- Polynomial left-product identity for `a • 1 + b • of (fun _ _ ↦ 1)` over any commutative
ring `R` and any finite index type `ι`. -/
theorem sub_mul_smul_one_add_smul_ones {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (a b : R) :
    ((a + Fintype.card ι • b) • (1 : Matrix ι ι R) - b • of (fun _ _ ↦ (1 : R))) *
        (a • (1 : Matrix ι ι R) + b • of (fun _ _ ↦ (1 : R))) =
      (a * (a + Fintype.card ι • b)) • (1 : Matrix ι ι R) := by
  have hJ : (of (fun _ _ : ι ↦ (1 : R)) * of (fun _ _ : ι ↦ (1 : R))) =
      Fintype.card ι • of (fun _ _ : ι ↦ (1 : R)) := by
    ext i j
    simp [Matrix.mul_apply]
  ext i j
  simp only [sub_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hJ,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, of_apply]
  simp only [nsmul_eq_mul, smul_eq_mul]
  split_ifs <;> ring

/-- Over any commutative ring `R` and nontrivial finite index type `ι`, the perturbation
`a • 1 + b • of (fun _ _ ↦ 1)` is a unit iff both `a` and `a + Fintype.card ι • b` are units. -/
theorem isUnit_smul_one_add_smul_ones_iff {ι R : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [CommRing R] (a b : R) :
    IsUnit (a • (1 : Matrix ι ι R) + b • of (fun _ _ ↦ (1 : R))) ↔
      IsUnit a ∧ IsUnit (a + Fintype.card ι • b) := by
  have hcard : 1 < Fintype.card ι := Fintype.one_lt_card
  have hne : Fintype.card ι - 1 ≠ 0 := by omega
  rw [isUnit_iff_isUnit_det, det_smul_one_add_smul_ones, IsUnit.mul_iff, isUnit_pow_iff hne]

/-- Over a field `K` and nontrivial finite index type `ι`, `a • 1 + b • of (fun _ _ ↦ 1)` is
invertible iff `a ≠ 0` and `a + (Fintype.card ι : K) * b ≠ 0`. -/
theorem isUnit_smul_one_add_smul_ones_iff_ne_zero {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] [Field K] (a b : K) :
    IsUnit (a • (1 : Matrix ι ι K) + b • of (fun _ _ ↦ (1 : K))) ↔
      a ≠ 0 ∧ a + (Fintype.card ι : K) * b ≠ 0 := by
  rw [isUnit_smul_one_add_smul_ones_iff, isUnit_iff_ne_zero, isUnit_iff_ne_zero, nsmul_eq_mul]

/-- Explicit inverse of `a • 1 + b • of (fun _ _ ↦ 1)` over a field `K` when `a ≠ 0` and
`a + (Fintype.card ι : K) * b ≠ 0`. -/
theorem inv_smul_one_add_smul_ones_of_ne_zero {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    {a b : K} (ha : a ≠ 0) (hab : a + (Fintype.card ι : K) * b ≠ 0) :
    (a • (1 : Matrix ι ι K) + b • of (fun _ _ ↦ (1 : K)))⁻¹ =
      (a * (a + (Fintype.card ι : K) * b))⁻¹ •
        ((a + (Fintype.card ι : K) * b) • (1 : Matrix ι ι K) -
          b • of (fun _ _ ↦ (1 : K))) := by
  refine inv_eq_right_inv ?_
  have hprod := smul_one_add_smul_ones_mul_sub (ι := ι) a b
  rw [nsmul_eq_mul] at hprod
  rw [Matrix.mul_smul, hprod, smul_smul, inv_mul_cancel₀ (mul_ne_zero ha hab), one_smul]

/-- Explicit inverse of `1 + b • of (fun _ _ ↦ 1)` over a field `K` when
`1 + (Fintype.card ι : K) * b ≠ 0`. -/
theorem inv_one_add_smul_ones_of_ne_zero {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    {b : K} (hb : 1 + (Fintype.card ι : K) * b ≠ 0) :
    ((1 : Matrix ι ι K) + b • of (fun _ _ ↦ (1 : K)))⁻¹ =
      (1 : Matrix ι ι K) - (b / (1 + (Fintype.card ι : K) * b)) • of (fun _ _ ↦ (1 : K)) := by
  have h := inv_smul_one_add_smul_ones_of_ne_zero (ι := ι) one_ne_zero hb
  rw [one_smul, one_mul] at h
  rw [h, smul_sub, smul_smul, inv_mul_cancel₀ hb, one_smul, smul_smul, inv_mul_eq_div]

/-- Explicit inverse of `a • 1 + b • of (fun _ _ ↦ 1)` on a nonempty finite index type `ι` from
`IsUnit` and `a ≠ 0`. -/
theorem inv_smul_one_add_smul_ones_of_isUnit_of_ne_zero {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Field K] {a b : K}
    (hM : IsUnit (a • (1 : Matrix ι ι K) + b • of (fun _ _ ↦ (1 : K)))) (ha : a ≠ 0) :
    (a • (1 : Matrix ι ι K) + b • of (fun _ _ ↦ (1 : K)))⁻¹ =
      (a * (a + (Fintype.card ι : K) * b))⁻¹ •
        ((a + (Fintype.card ι : K) * b) • (1 : Matrix ι ι K) -
          b • of (fun _ _ ↦ (1 : K))) := by
  have hdet : (a • (1 : Matrix ι ι K) + b • of (fun _ _ ↦ (1 : K))).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hM)
  rw [det_smul_one_add_smul_ones, nsmul_eq_mul] at hdet
  exact inv_smul_one_add_smul_ones_of_ne_zero ha (right_ne_zero_of_mul hdet)

/-- Explicit inverse of `a • 1 + b • of (fun _ _ ↦ 1)` on a nontrivial finite index type `ι`
solely from `IsUnit`, since `2 ≤ Fintype.card ι` forces both `a ≠ 0` and
`a + (Fintype.card ι : K) * b ≠ 0`. -/
theorem inv_smul_one_add_smul_ones_of_isUnit {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] [Field K] {a b : K}
    (hM : IsUnit (a • (1 : Matrix ι ι K) + b • of (fun _ _ ↦ (1 : K)))) :
    (a • (1 : Matrix ι ι K) + b • of (fun _ _ ↦ (1 : K)))⁻¹ =
      (a * (a + (Fintype.card ι : K) * b))⁻¹ •
        ((a + (Fintype.card ι : K) * b) • (1 : Matrix ι ι K) -
          b • of (fun _ _ ↦ (1 : K))) := by
  obtain ⟨ha, hab⟩ := (isUnit_smul_one_add_smul_ones_iff_ne_zero a b).mp hM
  exact inv_smul_one_add_smul_ones_of_ne_zero ha hab

end SmulOneAddSmulOnes

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete `2 × 2` asymmetric Toeplitz non-vacuity witness over `ℚ`: for `c 0 = 2`, `c 1 = 1`,
and `c (-1) = 3`, the Lv–Huang right-hand side `toeplitzLvHuangVec 2 c = ![0, -2]` is nonzero and
`toeplitz_inv_eq_toeplitzLvHuangInv` recovers the exact inverse `of ![![2, -1], ![-3, 2]]`. -/
theorem exists_lvHuang_fin_two_witness :
    ∃ (c : ℤ → ℚ) (x y : Fin 2 → ℚ),
      toeplitzLvHuangVec 2 c ≠ 0 ∧
      diagToeplitz 2 c *ᵥ x = toeplitzLvHuangVec 2 c ∧
      diagToeplitz 2 c *ᵥ y = Pi.single 0 1 ∧
      IsUnit (diagToeplitz 2 c) ∧
      (diagToeplitz 2 c)⁻¹ = toeplitzLvHuangInv x y ∧
      (diagToeplitz 2 c)⁻¹ = of ![![2, -1], ![-3, 2]] := by
  let c : ℤ → ℚ := fun k ↦ if k = 0 then 2 else if k = 1 then 1 else if k = -1 then 3 else 0
  let x : Fin 2 → ℚ := ![2, -4]
  let y : Fin 2 → ℚ := ![2, -3]
  have hx : diagToeplitz 2 c *ᵥ x = toeplitzLvHuangVec 2 c := by
    ext i
    fin_cases i <;> simp [c, x, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hy : diagToeplitz 2 c *ᵥ y = Pi.single 0 1 := by
    ext i
    fin_cases i <;> simp [c, y, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hb : toeplitzLvHuangVec 2 c ≠ 0 := by
    intro h
    have h1 := congrFun h 1
    simp [c] at h1
    norm_num at h1
  have hW : toeplitzLvHuangInv x y = of ![![(2 : ℚ), -1], ![-3, 2]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [toeplitzLvHuangInv_def, x, y, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  refine ⟨c, x, y, hb, hx, hy, isUnit_toeplitz_of_lvHuang c hx hy,
    toeplitz_inv_eq_toeplitzLvHuangInv c hx hy, ?_⟩
  rw [toeplitz_inv_eq_toeplitzLvHuangInv c hx hy, hW]

/-- Concrete `3 × 3` non-circulant tridiagonal Toeplitz witness over `ℚ`: for `c 0 = 1`,
`c 1 = 1`, `c (-1) = 1`, and `0` elsewhere, `toeplitzLvHuangVec 3 c = ![0, -1, 1] ≠ 0` and
`toeplitz_inv_eq_toeplitzLvHuangInv` recovers `of ![![0, 1, -1], ![1, -1, 1], ![-1, 1, 0]]`. -/
theorem exists_lvHuang_fin_three_witness :
    ∃ (c : ℤ → ℚ) (x y : Fin 3 → ℚ),
      toeplitzLvHuangVec 3 c ≠ 0 ∧
      diagToeplitz 3 c *ᵥ x = toeplitzLvHuangVec 3 c ∧
      diagToeplitz 3 c *ᵥ y = Pi.single 0 1 ∧
      IsUnit (diagToeplitz 3 c) ∧
      (diagToeplitz 3 c)⁻¹ = toeplitzLvHuangInv x y ∧
      (diagToeplitz 3 c)⁻¹ = of ![![0, 1, -1], ![1, -1, 1], ![-1, 1, 0]] := by
  let c : ℤ → ℚ := fun k ↦ if k = 0 ∨ k = 1 ∨ k = -1 then 1 else 0
  let x : Fin 3 → ℚ := ![-2, 2, -1]
  let y : Fin 3 → ℚ := ![0, 1, -1]
  have hx : diagToeplitz 3 c *ᵥ x = toeplitzLvHuangVec 3 c := by
    ext i
    fin_cases i <;> simp [c, x, mulVec, dotProduct, Fin.sum_univ_three]
    norm_num
  have hy : diagToeplitz 3 c *ᵥ y = Pi.single 0 1 := by
    ext i
    fin_cases i <;> simp [c, y, mulVec, dotProduct, Fin.sum_univ_three]
  have hb : toeplitzLvHuangVec 3 c ≠ 0 := by
    intro h
    have h1 := congrFun h 1
    simp [c] at h1
  have hW : toeplitzLvHuangInv x y = of ![![(0 : ℚ), 1, -1], ![1, -1, 1], ![-1, 1, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [toeplitzLvHuangInv_def, x, y, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  refine ⟨c, x, y, hb, hx, hy, isUnit_toeplitz_of_lvHuang c hx hy,
    toeplitz_inv_eq_toeplitzLvHuangInv c hx hy, ?_⟩
  rw [toeplitz_inv_eq_toeplitzLvHuangInv c hx hy, hW]

/-- Concrete `Fin 2` witness over `ℚ` for `det_smul_one_add_smul_ones` and
`inv_smul_one_add_smul_ones_of_isUnit` (`a = 2`, `b = 3`, determinant `16`). -/
theorem exists_smul_one_add_smul_ones_fin_two_witness :
    let M : Matrix (Fin 2) (Fin 2) ℚ := (2 : ℚ) • 1 + (3 : ℚ) • of (fun _ _ ↦ 1)
    M.det = 16 ∧ IsUnit M ∧ M⁻¹ = of ![![5 / 16, -3 / 16], ![-3 / 16, 5 / 16]] := by
  dsimp only
  have hdet :
      ((2 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) + (3 : ℚ) • of (fun _ _ ↦ 1)).det = 16 := by
    rw [det_smul_one_add_smul_ones]
    norm_num
  have hunit :
      IsUnit ((2 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) + (3 : ℚ) • of (fun _ _ ↦ 1)) := by
    rw [isUnit_smul_one_add_smul_ones_iff_ne_zero]
    norm_num
  refine ⟨hdet, hunit, ?_⟩
  rw [inv_smul_one_add_smul_ones_of_isUnit hunit]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Concrete `Fin 3` witness over `ℚ` for `det_smul_one_add_smul_ones` and
`inv_smul_one_add_smul_ones_of_isUnit` (`a = 1`, `b = 2`, determinant `7`). -/
theorem exists_smul_one_add_smul_ones_fin_three_witness :
    let M : Matrix (Fin 3) (Fin 3) ℚ := (1 : ℚ) • 1 + (2 : ℚ) • of (fun _ _ ↦ 1)
    M.det = 7 ∧ IsUnit M ∧
      M⁻¹ =
        of ![![5 / 7, -2 / 7, -2 / 7], ![-2 / 7, 5 / 7, -2 / 7], ![-2 / 7, -2 / 7, 5 / 7]] := by
  dsimp only
  have hdet :
      ((1 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ) + (2 : ℚ) • of (fun _ _ ↦ 1)).det = 7 := by
    rw [det_smul_one_add_smul_ones]
    norm_num
  have hunit :
      IsUnit ((1 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ) + (2 : ℚ) • of (fun _ _ ↦ 1)) := by
    rw [isUnit_smul_one_add_smul_ones_iff_ne_zero]
    norm_num
  refine ⟨hdet, hunit, ?_⟩
  rw [inv_smul_one_add_smul_ones_of_isUnit hunit]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Sharpness witness on `Fin 3` over `ℚ`: `a = 3 ≠ 0` and `b = -1` satisfy the critical shift
relation `a + 3 * b = 0`, making `a • 1 + b • of (fun _ _ ↦ 1)` singular despite `a ≠ 0`. -/
theorem exists_smul_one_add_smul_ones_singular_witness :
    ∃ a b : ℚ, a ≠ 0 ∧
      (a • (1 : Matrix (Fin 3) (Fin 3) ℚ) + b • of (fun _ _ ↦ 1)).det = 0 ∧
      ¬ IsUnit (a • (1 : Matrix (Fin 3) (Fin 3) ℚ) + b • of (fun _ _ ↦ 1)) := by
  refine ⟨3, -1, by norm_num, ?_, ?_⟩
  · rw [det_smul_one_add_smul_ones]
    norm_num
  · rw [isUnit_smul_one_add_smul_ones_iff_ne_zero]
    norm_num

/-- Sharpness counterexample on `Fin 1` over `ℚ` showing `[Nontrivial ι]` cannot be weakened to
`[Nonempty ι]` in `inv_smul_one_add_smul_ones_of_isUnit`: at `a = 0, b = 1`, the `1 × 1` matrix
`a • 1 + b • of (fun _ _ ↦ 1) = 1` is invertible whereas `(a * (a + 1 * b))⁻¹` vanishes. -/
theorem exists_smul_one_add_smul_ones_subsingleton_counterexample :
    ∃ a b : ℚ,
      IsUnit (a • (1 : Matrix (Fin 1) (Fin 1) ℚ) + b • of (fun _ _ ↦ 1)) ∧
      (a • (1 : Matrix (Fin 1) (Fin 1) ℚ) + b • of (fun _ _ ↦ 1))⁻¹ ≠
        (a * (a + (Fintype.card (Fin 1) : ℚ) * b))⁻¹ •
          ((a + (Fintype.card (Fin 1) : ℚ) * b) • (1 : Matrix (Fin 1) (Fin 1) ℚ) -
            b • of (fun _ _ ↦ 1)) := by
  refine ⟨0, 1, ?_, ?_⟩
  · have hmat : (0 : ℚ) • (1 : Matrix (Fin 1) (Fin 1) ℚ) + (1 : ℚ) • of (fun _ _ ↦ 1) = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      simp
    rw [hmat]
    exact isUnit_one
  · intro h
    have h00 := congrArg (fun M ↦ M 0 0) h
    have hmat : (0 : ℚ) • (1 : Matrix (Fin 1) (Fin 1) ℚ) + (1 : ℚ) • of (fun _ _ ↦ 1) = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      simp
    rw [hmat, inv_one] at h00
    simp at h00

end Witnesses

end Matrix
