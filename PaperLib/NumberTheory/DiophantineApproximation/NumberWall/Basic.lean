module

public import PaperLib.LinearAlgebra.Determinant.Condensation
public import PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.Diagonals

import Mathlib.LinearAlgebra.Vandermonde

/-!
# Number Walls, Toeplitz Determinants, and the First Frame Constraint

This module develops the foundational theory of number walls for doubly infinite sequences
`S : ℤ → R` over arbitrary commutative rings `R` (and fields `K` for division forms), building
directly on `Matrix.det_interiorCore_mul_det` (Desnanot–Jacobi condensation) and
`Matrix.IsToeplitz`:

1. **Toeplitz submatrices**: `PaperLib.NumberWall.toeplitzMatrix` and
   `PaperLib.NumberWall.toeplitzSquare`, their Toeplitz property, ring-homomorphism
   naturality, scalar and shift identities, `Matrix.interiorCore` reduction, and the four
   corner submatrix identities for `toeplitzSquare S n (m + 2)`.
2. **The Number Wall**: `PaperLib.NumberWall.entry S m n`, matching `(toeplitzSquare S n k).det`
   for `m = k ≥ 0`, `1` for `m = -1`, and `0` for `m < -1`, together with ring-homomorphism
   naturality, shift invariance, and scalar homogeneity.
3. **First Frame Constraint**: `PaperLib.NumberWall.firstFrameConstraint` over every commutative
   ring `R`, together with the field division form `PaperLib.NumberWall.entry_eq_div_of_ne_zero`.
4. **Zero squares, inner/outer frames, and windows**: `PaperLib.NumberWall.IsZeroSquare`, the
   eight frame edge indexing functions (`innerTop`/`innerLeft`/`innerRight`/`innerBottom` and
   `outerTop`/`outerLeft`/`outerRight`/`outerBottom`), corner equalities,
   `PaperLib.NumberWall.IsWindow`, `PaperLib.NumberWall.HasBoundedWindowsOn`, and concrete
   `[Nontrivial]` witnesses over `ℤ` and `ℚ`.

## Main declarations

* `PaperLib.NumberWall.toeplitzMatrix`, `PaperLib.NumberWall.toeplitzSquare`,
  `PaperLib.NumberWall.isToeplitz_toeplitzSquare`,
  `PaperLib.NumberWall.interiorCore_toeplitzSquare`
* `PaperLib.NumberWall.entry`, `PaperLib.NumberWall.entry_comp_ringHom`,
  `PaperLib.NumberWall.entry_shift`, `PaperLib.NumberWall.entry_smul`
* `PaperLib.NumberWall.firstFrameConstraint`, `PaperLib.NumberWall.entry_eq_div_of_ne_zero`
* `PaperLib.NumberWall.IsZeroSquare`, `PaperLib.NumberWall.innerTop`,
  `PaperLib.NumberWall.innerLeft`, `PaperLib.NumberWall.innerRight`,
  `PaperLib.NumberWall.innerBottom`, `PaperLib.NumberWall.outerTop`,
  `PaperLib.NumberWall.outerLeft`, `PaperLib.NumberWall.outerRight`,
  `PaperLib.NumberWall.outerBottom`, `PaperLib.NumberWall.IsWindow`,
  `PaperLib.NumberWall.HasBoundedWindowsOn`

## References

* J. H. Conway and R. K. Guy, *The Book of Numbers*, Springer, 1996,
  DOI: `10.1007/978-1-4612-4072-3`.
* C. Krattenthaler, *Advanced Determinant Calculus*, The Andrews Festschrift, 2001,
  DOI: `10.1007/978-3-642-56513-7_17`; and *Advanced determinant calculus: A complement*,
  Linear Algebra and its Applications (2005), DOI: `10.1016/j.laa.2005.06.042`.
* W. B. Gragg, *The Padé Table and Its Relation to Certain Algorithms of Numerical Analysis*,
  SIAM Review (1972), DOI: `10.1137/1014001`.
-/

public section

namespace PaperLib.NumberWall

/-! ### 1. Toeplitz submatrices of a doubly infinite sequence -/

section Toeplitz

variable {R : Type*}

/-- The `(m + 1) × (v + 1)` Toeplitz submatrix `T_S(n, m, v)` of a doubly infinite sequence
`S : ℤ → R`, whose `(i, j)`-entry is `S (n + (j : ℤ) - (i : ℤ))`. -/
@[expose]
def toeplitzMatrix (S : ℤ → R) (n : ℤ) (m v : ℕ) : Matrix (Fin (m + 1)) (Fin (v + 1)) R :=
  Matrix.of fun (i : Fin (m + 1)) (j : Fin (v + 1)) ↦ S (n + (j : ℤ) - (i : ℤ))

/-- Definitional equation for `PaperLib.NumberWall.toeplitzMatrix`. -/
theorem toeplitzMatrix_def (S : ℤ → R) (n : ℤ) (m v : ℕ) :
    toeplitzMatrix S n m v =
      Matrix.of fun (i : Fin (m + 1)) (j : Fin (v + 1)) ↦ S (n + (j : ℤ) - (i : ℤ)) := rfl

/-- Entrywise evaluation of `PaperLib.NumberWall.toeplitzMatrix`. -/
@[simp, grind =]
theorem toeplitzMatrix_apply (S : ℤ → R) (n : ℤ) (m v : ℕ)
    (i : Fin (m + 1)) (j : Fin (v + 1)) :
    toeplitzMatrix S n m v i j = S (n + (j : ℤ) - (i : ℤ)) := rfl

/-- The `(m + 1) × (m + 1)` square Toeplitz submatrix `T_S(n, m) = T_S(n, m, m)` of a doubly
infinite sequence `S : ℤ → R`. -/
@[expose]
def toeplitzSquare (S : ℤ → R) (n : ℤ) (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  toeplitzMatrix S n m m

/-- Definitional equation for `PaperLib.NumberWall.toeplitzSquare`. -/
theorem toeplitzSquare_def (S : ℤ → R) (n : ℤ) (m : ℕ) :
    toeplitzSquare S n m = toeplitzMatrix S n m m := rfl

/-- Entrywise evaluation of `PaperLib.NumberWall.toeplitzSquare`. -/
@[simp, grind =]
theorem toeplitzSquare_apply (S : ℤ → R) (n : ℤ) (m : ℕ) (i j : Fin (m + 1)) :
    toeplitzSquare S n m i j = S (n + (j : ℤ) - (i : ℤ)) := rfl

/-- Identification of `PaperLib.NumberWall.toeplitzSquare S n m` with `Matrix.diagToeplitz (m + 1)`
applied to the shifted sequence `k ↦ S (n + k)`. -/
theorem toeplitzSquare_eq_toeplitz (S : ℤ → R) (n : ℤ) (m : ℕ) :
    toeplitzSquare S n m = Matrix.diagToeplitz (m + 1) (fun k ↦ S (n + k)) := by
  ext i j
  simp only [toeplitzSquare_apply, Matrix.diagToeplitz_apply, add_sub_assoc]

/-- Every square submatrix `PaperLib.NumberWall.toeplitzSquare S n m` satisfies
`Matrix.IsToeplitz`. -/
theorem isToeplitz_toeplitzSquare (S : ℤ → R) (n : ℤ) (m : ℕ) :
    Matrix.IsToeplitz (toeplitzSquare S n m) := by
  rw [toeplitzSquare_eq_toeplitz]
  exact Matrix.isToeplitz_diagToeplitz (m + 1) (fun k ↦ S (n + k))

/-- Mapping matrix entries by `f : R → R'` commutes with `PaperLib.NumberWall.toeplitzMatrix`. -/
@[simp, grind =]
theorem map_toeplitzMatrix {R' : Type*} (f : R → R') (S : ℤ → R) (n : ℤ) (m v : ℕ) :
    (toeplitzMatrix S n m v).map f = toeplitzMatrix (f ∘ S) n m v := rfl

/-- Mapping matrix entries by `f : R → R'` commutes with `PaperLib.NumberWall.toeplitzSquare`. -/
@[simp, grind =]
theorem map_toeplitzSquare {R' : Type*} (f : R → R') (S : ℤ → R) (n : ℤ) (m : ℕ) :
    (toeplitzSquare S n m).map f = toeplitzSquare (f ∘ S) n m := rfl

/-- Pointwise scalar action on `S` pulls out of `PaperLib.NumberWall.toeplitzSquare`. -/
theorem toeplitzSquare_smul {α : Type*} [SMul α R] (a : α) (S : ℤ → R) (n : ℤ) (m : ℕ) :
    toeplitzSquare (fun k ↦ a • S k) n m = a • toeplitzSquare S n m := rfl

/-- Shifting the sequence index by `c : ℤ` shifts the column parameter `n` in
`PaperLib.NumberWall.toeplitzMatrix`. -/
theorem toeplitzMatrix_shift (S : ℤ → R) (c n : ℤ) (m v : ℕ) :
    toeplitzMatrix (fun k ↦ S (k + c)) n m v = toeplitzMatrix S (n + c) m v := by
  ext i j
  simp only [toeplitzMatrix_apply]
  congr 1
  omega

/-- Shifting the sequence index by `c : ℤ` shifts the column parameter `n` in
`PaperLib.NumberWall.toeplitzSquare`. -/
theorem toeplitzSquare_shift (S : ℤ → R) (c n : ℤ) (m : ℕ) :
    toeplitzSquare (fun k ↦ S (k + c)) n m = toeplitzSquare S (n + c) m :=
  toeplitzMatrix_shift S c n m m

/-- The `Matrix.interiorCore` of `toeplitzSquare S n (m + 2)` is `toeplitzSquare S n m`. -/
@[simp, grind =]
theorem interiorCore_toeplitzSquare (S : ℤ → R) (n : ℤ) (m : ℕ) :
    Matrix.interiorCore (toeplitzSquare S n (m + 2)) = toeplitzSquare S n m := by
  ext i j
  simp only [Matrix.interiorCore_apply, toeplitzSquare_apply, Fin.val_succ, Fin.val_castSucc,
    Nat.cast_add, Nat.cast_one]
  congr 1
  omega

/-- Deleting the last row and last column of `toeplitzSquare S n (m + 2)` yields
`toeplitzSquare S n (m + 1)`. -/
theorem toeplitzSquare_submatrix_last_last (S : ℤ → R) (n : ℤ) (m : ℕ) :
    (toeplitzSquare S n (m + 2)).submatrix
      (Fin.last (m + 2)).succAbove (Fin.last (m + 2)).succAbove =
      toeplitzSquare S n (m + 1) := by
  ext i j
  simp only [Matrix.submatrix_apply, Fin.succAbove_last, toeplitzSquare_apply, Fin.val_castSucc]

/-- Deleting the first row and first column of `toeplitzSquare S n (m + 2)` yields
`toeplitzSquare S n (m + 1)`. -/
theorem toeplitzSquare_submatrix_zero_zero (S : ℤ → R) (n : ℤ) (m : ℕ) :
    (toeplitzSquare S n (m + 2)).submatrix
      (0 : Fin (m + 3)).succAbove (0 : Fin (m + 3)).succAbove =
      toeplitzSquare S n (m + 1) := by
  ext i j
  simp only [Matrix.submatrix_apply, Fin.zero_succAbove, toeplitzSquare_apply, Fin.val_succ,
    Nat.cast_add, Nat.cast_one]
  congr 1
  omega

/-- Deleting the last row and first column of `toeplitzSquare S n (m + 2)` yields
`toeplitzSquare S (n + 1) (m + 1)`. -/
theorem toeplitzSquare_submatrix_last_zero (S : ℤ → R) (n : ℤ) (m : ℕ) :
    (toeplitzSquare S n (m + 2)).submatrix
      (Fin.last (m + 2)).succAbove (0 : Fin (m + 3)).succAbove =
      toeplitzSquare S (n + 1) (m + 1) := by
  ext i j
  simp only [Matrix.submatrix_apply, Fin.succAbove_last, Fin.zero_succAbove, toeplitzSquare_apply,
    Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  congr 1
  omega

/-- Deleting the first row and last column of `toeplitzSquare S n (m + 2)` yields
`toeplitzSquare S (n - 1) (m + 1)`. -/
theorem toeplitzSquare_submatrix_zero_last (S : ℤ → R) (n : ℤ) (m : ℕ) :
    (toeplitzSquare S n (m + 2)).submatrix
      (0 : Fin (m + 3)).succAbove (Fin.last (m + 2)).succAbove =
      toeplitzSquare S (n - 1) (m + 1) := by
  ext i j
  simp only [Matrix.submatrix_apply, Fin.zero_succAbove, Fin.succAbove_last, toeplitzSquare_apply,
    Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  congr 1
  omega

end Toeplitz

/-! ### 2. The Number Wall -/

section Entry

variable {R : Type*} [CommRing R]

/-- The `(m, n)`-entry of the number wall of a doubly infinite sequence `S : ℤ → R`:
`(toeplitzSquare S n k).det` for `m = k ≥ 0`, `1` for `m = -1`, and `0` for `m < -1`. -/
@[expose]
def entry (S : ℤ → R) (m n : ℤ) : R :=
  match m with
  | Int.ofNat k => (toeplitzSquare S n k).det
  | Int.negSucc 0 => 1
  | Int.negSucc (_ + 1) => 0

/-- Definitional piecewise characterization of `PaperLib.NumberWall.entry`. -/
theorem entry_def (S : ℤ → R) (m n : ℤ) :
    entry S m n =
      if 0 ≤ m then (toeplitzSquare S n m.toNat).det
      else if m = -1 then 1 else 0 := by
  cases m with
  | ofNat k => simp [entry]
  | negSucc k =>
    cases k with
    | zero => simp [entry]
    | succ k =>
      have hlt : Int.negSucc (k + 1) < 0 := Int.negSucc_lt_zero _
      have hne : Int.negSucc (k + 1) ≠ -1 := by omega
      simp [entry, hlt.not_ge, hne]

/-- At a nonnegative row `m = k : ℕ`, `PaperLib.NumberWall.entry S k n` is
`(toeplitzSquare S n k).det`. -/
@[simp, grind =]
theorem entry_ofNat (S : ℤ → R) (k : ℕ) (n : ℤ) :
    entry S k n = (toeplitzSquare S n k).det := rfl

/-- Row `0` of the number wall recovers the sequence `S`. -/
@[simp, grind =]
theorem entry_zero (S : ℤ → R) (n : ℤ) : entry S 0 n = S n := by
  change (toeplitzSquare S n 0).det = S n
  rw [Matrix.det_fin_one]
  simp

/-- Row `-1` of the number wall is identically `1`. -/
@[simp, grind =]
theorem entry_neg_one (S : ℤ → R) (n : ℤ) : entry S (-1) n = 1 := rfl

/-- All rows strictly above row `-1` (`m < -1`) vanish identically. -/
theorem entry_of_lt_neg_one (S : ℤ → R) {m : ℤ} (hm : m < -1) (n : ℤ) :
    entry S m n = 0 := by
  cases m with
  | ofNat k => simp only [Int.ofNat_eq_natCast] at hm; omega
  | negSucc k =>
    cases k with
    | zero => simp at hm
    | succ k => rfl

/-- Row `1` of the number wall equals `S n ^ 2 - S (n - 1) * S (n + 1)`. -/
theorem entry_one (S : ℤ → R) (n : ℤ) :
    entry S 1 n = S n ^ 2 - S (n - 1) * S (n + 1) := by
  change (toeplitzSquare S n 1).det = S n ^ 2 - S (n - 1) * S (n + 1)
  rw [Matrix.det_fin_two]
  simp only [toeplitzSquare_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
    add_zero, sub_zero]
  rw [add_sub_cancel_right]
  ring

/-- Ring-homomorphism naturality: applying a ring homomorphism `f : R →+* R'` to a sequence `S`
applies `f` to every entry of its number wall. -/
theorem entry_comp_ringHom {R' : Type*} [CommRing R'] (f : R →+* R')
    (S : ℤ → R) (m n : ℤ) :
    entry (f ∘ S) m n = f (entry S m n) := by
  cases m with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast, entry_ofNat, f.map_det, RingHom.mapMatrix_apply,
      map_toeplitzSquare]
  | negSucc k =>
    cases k with
    | zero => simp [entry]
    | succ k =>
      have hm : Int.negSucc (k + 1) < -1 := by omega
      rw [entry_of_lt_neg_one (f ∘ S) hm n, entry_of_lt_neg_one S hm n, map_zero]

/-- Shift invariance: shifting the sequence `S` by `c : ℤ` shifts column indices by `c`. -/
theorem entry_shift (S : ℤ → R) (c m n : ℤ) :
    entry (fun k ↦ S (k + c)) m n = entry S m (n + c) := by
  cases m with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast, entry_ofNat, toeplitzSquare_shift]
  | negSucc k =>
    cases k with
    | zero => rfl
    | succ k =>
      have hm : Int.negSucc (k + 1) < -1 := by omega
      rw [entry_of_lt_neg_one _ hm n, entry_of_lt_neg_one _ hm (n + c)]

/-- Scalar homogeneity: scaling `S` by `a : R` multiplies row `m : ℕ` by `a ^ (m + 1)`. -/
theorem entry_smul (a : R) (S : ℤ → R) (m : ℕ) (n : ℤ) :
    entry (fun k ↦ a * S k) m n = a ^ (m + 1) * entry S m n := by
  have hsmul : (fun k ↦ a * S k) = (fun k ↦ a • S k) := rfl
  rw [entry_ofNat, entry_ofNat, hsmul, toeplitzSquare_smul, Matrix.det_smul, Fintype.card_fin]

end Entry

/-! ### 3. The First Frame Constraint (Dodgson / Desnanot–Jacobi condensation) -/

section FirstFrameConstraint

/-- **First Frame Constraint (Dodgson / Desnanot–Jacobi condensation).** Over any commutative
ring `R`, every entry `entry S m n` at row `m ≥ 0` satisfies the cleared quadratic recurrence
`entry S m n * entry S (m - 2) n =`
`entry S (m - 1) n ^ 2 - entry S (m - 1) (n - 1) * entry S (m - 1) (n + 1)`. -/
theorem firstFrameConstraint {R : Type*} [CommRing R] (S : ℤ → R) {m : ℤ} (hm : 0 ≤ m)
    (n : ℤ) :
    entry S m n * entry S (m - 2) n =
      entry S (m - 1) n ^ 2 - entry S (m - 1) (n - 1) * entry S (m - 1) (n + 1) := by
  lift m to ℕ using hm
  rcases m with _ | _ | k
  · simp [entry_of_lt_neg_one S (by omega : (-2 : ℤ) < -1)]
  · norm_num
    rw [entry_one]
  · have hm2 : ((k + 2 : ℕ) : ℤ) - 2 = (k : ℤ) := by omega
    have hm1 : ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) := by omega
    rw [hm2, hm1, entry_ofNat, entry_ofNat, entry_ofNat, entry_ofNat, entry_ofNat]
    have hdj := Matrix.det_interiorCore_mul_det (toeplitzSquare S n (k + 2))
    rw [interiorCore_toeplitzSquare, toeplitzSquare_submatrix_last_last,
      toeplitzSquare_submatrix_zero_zero, toeplitzSquare_submatrix_last_zero,
      toeplitzSquare_submatrix_zero_last] at hdj
    rw [mul_comm, hdj, sq]
    ring

/-- Field division form of the First Frame Constraint: whenever `entry S (m - 2) n ≠ 0`,
`entry S m n` is uniquely recovered from row `m - 1` and row `m - 2`. -/
theorem entry_eq_div_of_ne_zero {K : Type*} [Field K] (S : ℤ → K) {m n : ℤ}
    (h : entry S (m - 2) n ≠ 0) :
    entry S m n =
      (entry S (m - 1) n ^ 2 - entry S (m - 1) (n - 1) * entry S (m - 1) (n + 1)) /
        entry S (m - 2) n := by
  have hm : 0 ≤ m := by
    by_contra hm_neg
    exact h (entry_of_lt_neg_one S (by omega) n)
  exact eq_div_of_mul_eq h (firstFrameConstraint S hm n)

end FirstFrameConstraint

/-! ### 4. Zero squares, inner/outer frames, windows, and bounded windows -/

section Windows

variable {R : Type*} [CommRing R]

/-- The `l × l` axis-aligned square `[m₀, m₀ + l - 1] × [n₀, n₀ + l - 1]` (with `0 ≤ m₀` and
`1 ≤ l`) is a zero square in the number wall of `S` if every entry inside it vanishes. -/
@[expose]
def IsZeroSquare (S : ℤ → R) (m₀ n₀ : ℤ) (l : ℕ) : Prop :=
  0 ≤ m₀ ∧ 1 ≤ l ∧ ∀ i j : ℕ, i < l → j < l → entry S (m₀ + i) (n₀ + j) = 0

/-- Definitional equation for `PaperLib.NumberWall.IsZeroSquare`. -/
theorem isZeroSquare_def (S : ℤ → R) (m₀ n₀ : ℤ) (l : ℕ) :
    IsZeroSquare S m₀ n₀ l ↔
      0 ≤ m₀ ∧ 1 ≤ l ∧ ∀ i j : ℕ, i < l → j < l → entry S (m₀ + i) (n₀ + j) = 0 := Iff.rfl

/-- Characterization of `PaperLib.NumberWall.IsZeroSquare`. -/
@[grind =]
theorem isZeroSquare_iff {S : ℤ → R} {m₀ n₀ : ℤ} {l : ℕ} :
    IsZeroSquare S m₀ n₀ l ↔
      0 ≤ m₀ ∧ 1 ≤ l ∧ ∀ i j : ℕ, i < l → j < l → entry S (m₀ + i) (n₀ + j) = 0 := Iff.rfl

/-- Top inner-frame entry `A_i = entry S (m₀ - 1) (n₀ - 1 + i)` above
`[m₀, m₀ + l - 1] × [n₀, n₀ + l - 1]`. -/
@[expose]
def innerTop (S : ℤ → R) (m₀ n₀ : ℤ) (i : ℕ) : R :=
  entry S (m₀ - 1) (n₀ - 1 + i)

/-- Definitional equation for `PaperLib.NumberWall.innerTop`. -/
theorem innerTop_def (S : ℤ → R) (m₀ n₀ : ℤ) (i : ℕ) :
    innerTop S m₀ n₀ i = entry S (m₀ - 1) (n₀ - 1 + i) := rfl

/-- Evaluation lemma for `PaperLib.NumberWall.innerTop`. -/
@[simp, grind =]
theorem innerTop_apply (S : ℤ → R) (m₀ n₀ : ℤ) (i : ℕ) :
    innerTop S m₀ n₀ i = entry S (m₀ - 1) (n₀ - 1 + i) := rfl

/-- Left inner-frame entry `B_i = entry S (m₀ - 1 + i) (n₀ - 1)` to the left of
`[m₀, m₀ + l - 1] × [n₀, n₀ + l - 1]`. -/
@[expose]
def innerLeft (S : ℤ → R) (m₀ n₀ : ℤ) (i : ℕ) : R :=
  entry S (m₀ - 1 + i) (n₀ - 1)

/-- Definitional equation for `PaperLib.NumberWall.innerLeft`. -/
theorem innerLeft_def (S : ℤ → R) (m₀ n₀ : ℤ) (i : ℕ) :
    innerLeft S m₀ n₀ i = entry S (m₀ - 1 + i) (n₀ - 1) := rfl

/-- Evaluation lemma for `PaperLib.NumberWall.innerLeft`. -/
@[simp, grind =]
theorem innerLeft_apply (S : ℤ → R) (m₀ n₀ : ℤ) (i : ℕ) :
    innerLeft S m₀ n₀ i = entry S (m₀ - 1 + i) (n₀ - 1) := rfl

/-- Right inner-frame entry `C_i = entry S (m₀ + l - i) (n₀ + l)` (indexed bottom-to-top from the
bottom-right corner) to the right of `[m₀, m₀ + l - 1] × [n₀, n₀ + l - 1]`. -/
@[expose]
def innerRight (S : ℤ → R) (m₀ n₀ : ℤ) (l i : ℕ) : R :=
  entry S (m₀ + l - i) (n₀ + l)

/-- Definitional equation for `PaperLib.NumberWall.innerRight`. -/
theorem innerRight_def (S : ℤ → R) (m₀ n₀ : ℤ) (l i : ℕ) :
    innerRight S m₀ n₀ l i = entry S (m₀ + l - i) (n₀ + l) := rfl

/-- Evaluation lemma for `PaperLib.NumberWall.innerRight`. -/
@[simp, grind =]
theorem innerRight_apply (S : ℤ → R) (m₀ n₀ : ℤ) (l i : ℕ) :
    innerRight S m₀ n₀ l i = entry S (m₀ + l - i) (n₀ + l) := rfl

/-- Bottom inner-frame entry `D_i = entry S (m₀ + l) (n₀ + l - i)` (indexed right-to-left from
the bottom-right corner) below `[m₀, m₀ + l - 1] × [n₀, n₀ + l - 1]`. -/
@[expose]
def innerBottom (S : ℤ → R) (m₀ n₀ : ℤ) (l i : ℕ) : R :=
  entry S (m₀ + l) (n₀ + l - i)

/-- Definitional equation for `PaperLib.NumberWall.innerBottom`. -/
theorem innerBottom_def (S : ℤ → R) (m₀ n₀ : ℤ) (l i : ℕ) :
    innerBottom S m₀ n₀ l i = entry S (m₀ + l) (n₀ + l - i) := rfl

/-- Evaluation lemma for `PaperLib.NumberWall.innerBottom`. -/
@[simp, grind =]
theorem innerBottom_apply (S : ℤ → R) (m₀ n₀ : ℤ) (l i : ℕ) :
    innerBottom S m₀ n₀ l i = entry S (m₀ + l) (n₀ + l - i) := rfl

/-- Top outer-frame entry `E_i = entry S (m₀ - 2) (n₀ - 1 + i)`. -/
@[expose]
def outerTop (S : ℤ → R) (m₀ n₀ : ℤ) (i : ℕ) : R :=
  entry S (m₀ - 2) (n₀ - 1 + i)

/-- Definitional equation for `PaperLib.NumberWall.outerTop`. -/
theorem outerTop_def (S : ℤ → R) (m₀ n₀ : ℤ) (i : ℕ) :
    outerTop S m₀ n₀ i = entry S (m₀ - 2) (n₀ - 1 + i) := rfl

/-- Evaluation lemma for `PaperLib.NumberWall.outerTop`. -/
@[simp, grind =]
theorem outerTop_apply (S : ℤ → R) (m₀ n₀ : ℤ) (i : ℕ) :
    outerTop S m₀ n₀ i = entry S (m₀ - 2) (n₀ - 1 + i) := rfl

/-- Left outer-frame entry `F_i = entry S (m₀ - 1 + i) (n₀ - 2)`. -/
@[expose]
def outerLeft (S : ℤ → R) (m₀ n₀ : ℤ) (i : ℕ) : R :=
  entry S (m₀ - 1 + i) (n₀ - 2)

/-- Definitional equation for `PaperLib.NumberWall.outerLeft`. -/
theorem outerLeft_def (S : ℤ → R) (m₀ n₀ : ℤ) (i : ℕ) :
    outerLeft S m₀ n₀ i = entry S (m₀ - 1 + i) (n₀ - 2) := rfl

/-- Evaluation lemma for `PaperLib.NumberWall.outerLeft`. -/
@[simp, grind =]
theorem outerLeft_apply (S : ℤ → R) (m₀ n₀ : ℤ) (i : ℕ) :
    outerLeft S m₀ n₀ i = entry S (m₀ - 1 + i) (n₀ - 2) := rfl

/-- Right outer-frame entry `G_i = entry S (m₀ + l - i) (n₀ + l + 1)`. -/
@[expose]
def outerRight (S : ℤ → R) (m₀ n₀ : ℤ) (l i : ℕ) : R :=
  entry S (m₀ + l - i) (n₀ + l + 1)

/-- Definitional equation for `PaperLib.NumberWall.outerRight`. -/
theorem outerRight_def (S : ℤ → R) (m₀ n₀ : ℤ) (l i : ℕ) :
    outerRight S m₀ n₀ l i = entry S (m₀ + l - i) (n₀ + l + 1) := rfl

/-- Evaluation lemma for `PaperLib.NumberWall.outerRight`. -/
@[simp, grind =]
theorem outerRight_apply (S : ℤ → R) (m₀ n₀ : ℤ) (l i : ℕ) :
    outerRight S m₀ n₀ l i = entry S (m₀ + l - i) (n₀ + l + 1) := rfl

/-- Bottom outer-frame entry `H_i = entry S (m₀ + l + 1) (n₀ + l - i)`. -/
@[expose]
def outerBottom (S : ℤ → R) (m₀ n₀ : ℤ) (l i : ℕ) : R :=
  entry S (m₀ + l + 1) (n₀ + l - i)

/-- Definitional equation for `PaperLib.NumberWall.outerBottom`. -/
theorem outerBottom_def (S : ℤ → R) (m₀ n₀ : ℤ) (l i : ℕ) :
    outerBottom S m₀ n₀ l i = entry S (m₀ + l + 1) (n₀ + l - i) := rfl

/-- Evaluation lemma for `PaperLib.NumberWall.outerBottom`. -/
@[simp, grind =]
theorem outerBottom_apply (S : ℤ → R) (m₀ n₀ : ℤ) (l i : ℕ) :
    outerBottom S m₀ n₀ l i = entry S (m₀ + l + 1) (n₀ + l - i) := rfl

/-- Top-left inner-frame corner compatibility: `B_0 = A_0`. -/
theorem innerLeft_zero_eq_innerTop_zero (S : ℤ → R) (m₀ n₀ : ℤ) :
    innerLeft S m₀ n₀ 0 = innerTop S m₀ n₀ 0 := by
  simp

/-- Top-right inner-frame corner compatibility: `C_{l+1} = A_{l+1}`. -/
theorem innerRight_succ_eq_innerTop_succ (S : ℤ → R) (m₀ n₀ : ℤ) (l : ℕ) :
    innerRight S m₀ n₀ l (l + 1) = innerTop S m₀ n₀ (l + 1) := by
  simp only [innerRight_apply, innerTop_apply, Nat.cast_add, Nat.cast_one]
  congr 1 <;> omega

/-- Bottom-right inner-frame corner compatibility: `D_0 = C_0`. -/
theorem innerBottom_zero_eq_innerRight_zero (S : ℤ → R) (m₀ n₀ : ℤ) (l : ℕ) :
    innerBottom S m₀ n₀ l 0 = innerRight S m₀ n₀ l 0 := by
  simp

/-- Bottom-left inner-frame corner compatibility: `D_{l+1} = B_{l+1}`. -/
theorem innerBottom_succ_eq_innerLeft_succ (S : ℤ → R) (m₀ n₀ : ℤ) (l : ℕ) :
    innerBottom S m₀ n₀ l (l + 1) = innerLeft S m₀ n₀ (l + 1) := by
  simp only [innerBottom_apply, innerLeft_apply, Nat.cast_add, Nat.cast_one]
  congr 1 <;> omega

/-- An `l × l` zero square `[m₀, m₀ + l - 1] × [n₀, n₀ + l - 1]` is a *window* in the number
wall of `S` if every entry of its inner frame (`innerTop`, `innerLeft`, `innerRight`, and
`innerBottom` for `0 ≤ i ≤ l + 1`) is nonzero. -/
@[expose]
def IsWindow (S : ℤ → R) (m₀ n₀ : ℤ) (l : ℕ) : Prop :=
  IsZeroSquare S m₀ n₀ l ∧
    ∀ i : ℕ, i ≤ l + 1 →
      innerTop S m₀ n₀ i ≠ 0 ∧ innerLeft S m₀ n₀ i ≠ 0 ∧
        innerRight S m₀ n₀ l i ≠ 0 ∧ innerBottom S m₀ n₀ l i ≠ 0

/-- Definitional equation for `PaperLib.NumberWall.IsWindow`. -/
theorem isWindow_def (S : ℤ → R) (m₀ n₀ : ℤ) (l : ℕ) :
    IsWindow S m₀ n₀ l ↔
      IsZeroSquare S m₀ n₀ l ∧
        ∀ i : ℕ, i ≤ l + 1 →
          innerTop S m₀ n₀ i ≠ 0 ∧ innerLeft S m₀ n₀ i ≠ 0 ∧
            innerRight S m₀ n₀ l i ≠ 0 ∧ innerBottom S m₀ n₀ l i ≠ 0 := Iff.rfl

/-- Characterization of `PaperLib.NumberWall.IsWindow`. -/
@[grind =]
theorem isWindow_iff {S : ℤ → R} {m₀ n₀ : ℤ} {l : ℕ} :
    IsWindow S m₀ n₀ l ↔
      IsZeroSquare S m₀ n₀ l ∧
        ∀ i : ℕ, i ≤ l + 1 →
          innerTop S m₀ n₀ i ≠ 0 ∧ innerLeft S m₀ n₀ i ≠ 0 ∧
            innerRight S m₀ n₀ l i ≠ 0 ∧ innerBottom S m₀ n₀ l i ≠ 0 := Iff.rfl

/-- Every window is in particular a zero square. -/
theorem IsWindow.isZeroSquare {S : ℤ → R} {m₀ n₀ : ℤ} {l : ℕ} (h : IsWindow S m₀ n₀ l) :
    IsZeroSquare S m₀ n₀ l := h.1

/-- The number wall of `S` has bounded windows on `[nMin, ∞)` with bound `L` if every zero
square starting at `m₀ ≥ 0` and `n₀ ≥ nMin` has side length `l ≤ L`. -/
@[expose]
def HasBoundedWindowsOn (S : ℤ → R) (nMin : ℤ) (L : ℕ) : Prop :=
  ∀ m₀ n₀ l, 0 ≤ m₀ → nMin ≤ n₀ → IsZeroSquare S m₀ n₀ l → l ≤ L

/-- Definitional equation for `PaperLib.NumberWall.HasBoundedWindowsOn`. -/
theorem hasBoundedWindowsOn_def (S : ℤ → R) (nMin : ℤ) (L : ℕ) :
    HasBoundedWindowsOn S nMin L ↔
      ∀ m₀ n₀ l, 0 ≤ m₀ → nMin ≤ n₀ → IsZeroSquare S m₀ n₀ l → l ≤ L := Iff.rfl

/-- Characterization of `PaperLib.NumberWall.HasBoundedWindowsOn`. -/
@[grind =]
theorem hasBoundedWindowsOn_iff {S : ℤ → R} {nMin : ℤ} {L : ℕ} :
    HasBoundedWindowsOn S nMin L ↔
      ∀ m₀ n₀ l, 0 ≤ m₀ → nMin ≤ n₀ → IsZeroSquare S m₀ n₀ l → l ≤ L := Iff.rfl

/-- Monotonicity of `PaperLib.NumberWall.HasBoundedWindowsOn` in the starting column and window
bound. -/
theorem HasBoundedWindowsOn.mono {S : ℤ → R} {nMin₁ nMin₂ : ℤ} {L₁ L₂ : ℕ}
    (h : HasBoundedWindowsOn S nMin₁ L₁) (hn : nMin₁ ≤ nMin₂) (hL : L₁ ≤ L₂) :
    HasBoundedWindowsOn S nMin₂ L₂ :=
  fun m₀ n₀ l hm₀ hn₀ hsq ↦ (h m₀ n₀ l hm₀ (hn.trans hn₀) hsq).trans hL

/-! ### 5. Non-vacuity and separation witnesses -/

/-- Positive witness for `PaperLib.NumberWall.IsWindow` and `PaperLib.NumberWall.IsZeroSquare`:
over any nontrivial commutative ring `R`, the single-zero impulse sequence
`k ↦ if k = 0 then 0 else 1` has a `1 × 1` window at `(0, 0)`. -/
theorem exists_isWindow_nontrivial [Nontrivial R] :
    ∃ S : ℤ → R, IsWindow S 0 0 1 := by
  let S : ℤ → R := fun k ↦ if k = 0 then 0 else 1
  refine ⟨S, ?_, ?_⟩
  · refine ⟨le_rfl, le_rfl, fun i j hi hj ↦ ?_⟩
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0 hj0
    simp [S]
  · intro i hi
    have hi_le : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi_le with rfl | rfl | rfl
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simp
      · simp
      · simp [innerRight_apply, entry_one, S]
      · simp [innerBottom_apply, entry_one, S]
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simp
      · simp [innerLeft_apply, S]
      · simp [innerRight_apply, S]
      · simp [innerBottom_apply, entry_one, S]
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simp
      · simp [innerLeft_apply, entry_one, S]
      · simp [innerRight_apply]
      · simp [innerBottom_apply, entry_one, S]

/-- Negative witness for `PaperLib.NumberWall.IsZeroSquare` and `PaperLib.NumberWall.IsWindow`:
over any nontrivial commutative ring `R`, the constant-one sequence has no zero square at
`(0, 0)`. -/
theorem exists_not_isZeroSquare_nontrivial [Nontrivial R] :
    ∃ S : ℤ → R, ¬ IsZeroSquare S 0 0 1 ∧ ¬ IsWindow S 0 0 1 := by
  refine ⟨fun _ ↦ 1, fun hsq ↦ ?_, fun hw ↦ ?_⟩
  · have h0 := hsq.2.2 0 0 Nat.zero_lt_one Nat.zero_lt_one
    simp at h0
  · have h0 := hw.1.2.2 0 0 Nat.zero_lt_one Nat.zero_lt_one
    simp at h0

private theorem entry_pow_sq_rat_ne_zero (m : ℕ) (n : ℤ) :
    entry (fun k : ℤ ↦ (2 : ℚ) ^ (k ^ 2)) (m : ℤ) n ≠ 0 := by
  rw [entry_ofNat]
  let r : Fin (m + 1) → ℚ := fun i ↦ (2 : ℚ) ^ ((i : ℤ) ^ 2 - 2 * n * (i : ℤ))
  let v : Fin (m + 1) → ℚ := fun i ↦ (2 : ℚ) ^ (-2 * (i : ℤ))
  let c : Fin (m + 1) → ℚ := fun j ↦ (2 : ℚ) ^ (n ^ 2 + 2 * n * (j : ℤ) + (j : ℤ) ^ 2)
  have hfac :
      toeplitzSquare (fun k : ℤ ↦ (2 : ℚ) ^ (k ^ 2)) n m =
        Matrix.diagonal r * (Matrix.vandermonde v * Matrix.diagonal c) := by
    ext i j
    simp only [toeplitzSquare_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.vandermonde_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq']
    have h2 : (2 : ℚ) ≠ 0 := by norm_num
    rw [← zpow_natCast ((2 : ℚ) ^ (-2 * (i : ℤ))) (j : ℕ), ← zpow_mul, ← zpow_add₀ h2,
      ← zpow_add₀ h2]
    congr 1
    ring
  rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ zpow_ne_zero _ (by norm_num))
    (mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ ↦ zpow_ne_zero _ (by norm_num)))
  rw [Matrix.det_vandermonde_ne_zero_iff]
  intro i j hij
  have hinj : Function.Injective (fun t : ℤ ↦ (2 : ℚ) ^ t) :=
    (zpow_right_strictMono₀ (by norm_num : (1 : ℚ) < 2)).injective
  have heq : (-2 : ℤ) * (i : ℤ) = (-2 : ℤ) * (j : ℤ) := hinj hij
  have hcast : (i : ℤ) = (j : ℤ) := by
    have hmul : (-2 : ℤ) * (i : ℤ) = (-2 : ℤ) * (j : ℤ) := heq
    linarith
  exact Fin.ext (Int.ofNat.inj hcast)

/-- Positive witness for `PaperLib.NumberWall.HasBoundedWindowsOn` over `ℚ`: the
Gaussian-decay/growth sequence `k ↦ (2 : ℚ) ^ (k ^ 2)` has no zero entries on `m ≥ 0`, hence
bounded windows (`L = 0`). -/
theorem exists_hasBoundedWindowsOn_rat :
    ∃ S : ℤ → ℚ, ∀ nMin : ℤ, HasBoundedWindowsOn S nMin 0 := by
  refine ⟨fun k : ℤ ↦ (2 : ℚ) ^ (k ^ 2), fun nMin m₀ n₀ l hm₀ _ hsq ↦ ?_⟩
  lift m₀ to ℕ using hm₀
  exfalso
  have h0 := hsq.2.2 0 0 (Nat.lt_of_lt_of_le Nat.zero_lt_one hsq.2.1)
    (Nat.lt_of_lt_of_le Nat.zero_lt_one hsq.2.1)
  simp only [Nat.cast_zero, add_zero] at h0
  exact entry_pow_sq_rat_ne_zero m₀ n₀ h0

/-- Positive witness for `PaperLib.NumberWall.HasBoundedWindowsOn` over `ℤ`: the integer sequence
`k ↦ (2 : ℤ) ^ (k.natAbs ^ 2)` embeds into `ℚ` as `k ↦ (2 : ℚ) ^ (k ^ 2)` via
`entry_comp_ringHom`, hence has no zero entries on `m ≥ 0`. -/
theorem exists_hasBoundedWindowsOn_int :
    ∃ S : ℤ → ℤ, ∀ nMin : ℤ, HasBoundedWindowsOn S nMin 0 := by
  let S : ℤ → ℤ := fun k ↦ (2 : ℤ) ^ (k.natAbs ^ 2)
  refine ⟨S, fun nMin m₀ n₀ l hm₀ _ hsq ↦ ?_⟩
  lift m₀ to ℕ using hm₀
  exfalso
  have h0 := hsq.2.2 0 0 (Nat.lt_of_lt_of_le Nat.zero_lt_one hsq.2.1)
    (Nat.lt_of_lt_of_le Nat.zero_lt_one hsq.2.1)
  simp only [Nat.cast_zero, add_zero] at h0
  have hcast : ((Int.castRingHom ℚ) ∘ S) = fun k : ℤ ↦ (2 : ℚ) ^ (k ^ 2) := by
    ext k
    simp only [Function.comp_apply, Int.coe_castRingHom, S, Int.cast_pow, Int.cast_ofNat]
    rw [← zpow_natCast (2 : ℚ) (k.natAbs ^ 2), Nat.cast_pow, Int.natAbs_sq]
  have hq : entry (fun k : ℤ ↦ (2 : ℚ) ^ (k ^ 2)) (m₀ : ℤ) n₀ = 0 := by
    rw [← hcast, entry_comp_ringHom, h0, map_zero]
  exact entry_pow_sq_rat_ne_zero m₀ n₀ hq

/-- Negative witness for `PaperLib.NumberWall.HasBoundedWindowsOn` over any nontrivial commutative
ring `R`: the constant `1` sequence is nonzero yet admits zero squares of every side length
`l ≥ 1` starting at row `1`. -/
theorem exists_not_hasBoundedWindowsOn_nontrivial [Nontrivial R] :
    ∃ S : ℤ → R, S 0 ≠ 0 ∧ ∀ nMin : ℤ, ∀ L : ℕ, ¬ HasBoundedWindowsOn S nMin L := by
  refine ⟨fun _ ↦ 1, one_ne_zero, fun nMin L hbound ↦ ?_⟩
  have hsq : IsZeroSquare (fun _ : ℤ ↦ (1 : R)) 1 nMin (L + 1) := by
    refine ⟨zero_le_one, by omega, fun i j _ _ ↦ ?_⟩
    rw [show (1 : ℤ) + (i : ℤ) = ((i + 1 : ℕ) : ℤ) by omega, entry_ofNat]
    refine Matrix.det_zero_of_row_eq (i := (0 : Fin (i + 2))) (j := (1 : Fin (i + 2)))
      (by simp) ?_
    ext c
    rfl
  have hle := hbound 1 nMin (L + 1) zero_le_one le_rfl hsq
  omega

end Windows

end PaperLib.NumberWall
