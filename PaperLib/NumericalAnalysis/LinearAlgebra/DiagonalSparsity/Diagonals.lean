module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import PaperLib.Analysis.Toeplitz.Basic

/-!
# Diagonal Sparsity Patterns, Banded and Toeplitz Matrices, Convolution, and Bit Propagation

Numerical linear algebra infrastructure for diagonal sparsity structures on square matrices
`Matrix (Fin n) (Fin n) R`:

1. **Diagonal index sets and nonzero diagonal patterns**: `Matrix.diagIndices n` ($\mathcal{D}_n$)
   and `Matrix.nonzeroDiagSet A` ($\mathrm{ND}(A)$), with algebraic propagation under transpose,
   conjugate transpose, scaling, addition, multiplication, and powers.
2. **Banded and Toeplitz matrices**: `Matrix.IsBanded A l u` (closed under sums, products, powers,
   `Polynomial.aeval`, transposes) and `Matrix.diagToeplitz n c` (reusing `Matrix.IsToeplitz`
   from `PaperLib.Analysis.Toeplitz.Basic`).
3. **Order-preserving submatrices and clipping**: `Matrix.orderPos`, `Matrix.indSubmatrix`,
   `Matrix.prinSubmatrix`, and `Matrix.clipToFin`, including Hermitian/symmetric preservation and
   Toeplitz shift invariance (`Matrix.IsToeplitz.prinSubmatrix_shift`).
4. **Discrete integer convolution, Fourier transform, and bit propagation**: `Finsupp.intConv`,
   `Finsupp.intConvPow`, `Finsupp.intFourier` (`Finsupp.intFourier_intConv`),
   `Matrix.clippedSumsetIter`, and Boolean shift-OR-mask propagation `Matrix.bitPropagate`.
5. **Non-vacuity and separation witnesses** on `Fin 3`.

## Main declarations

- `Matrix.diagIndices`, `Matrix.nonzeroDiagSet`, `Matrix.nonzeroDiagSet_mul_subset`,
  `Matrix.nonzeroDiagSet_pow_subset`.
- `Matrix.IsBanded`, `Matrix.isBanded_iff_nonzeroDiagSet_subset`, `Matrix.IsBanded.mul`,
  `Matrix.IsBanded.pow`, `Matrix.IsBanded.aeval`.
- `Matrix.diagToeplitz`, `Matrix.isToeplitz_diagToeplitz`,
  `Matrix.isToeplitz_iff_exists_diagToeplitz`.
- `Matrix.orderPos`, `Matrix.indSubmatrix`, `Matrix.prinSubmatrix`, `Matrix.clipToFin`,
  `Matrix.IsHermitian.prinSubmatrix`, `Matrix.IsSymm.prinSubmatrix`,
  `Matrix.IsToeplitz.prinSubmatrix_shift`.
- `Finsupp.intConv`, `Finsupp.intConv_assoc`, `Finsupp.intConv_comm`,
  `Finsupp.support_intConv_subset`, `Finsupp.support_intConv_eq_of_nat`,
  `Finsupp.intConvPow`, `Finsupp.intFourier`, `Finsupp.intFourier_intConv`.
- `Matrix.clippedSumsetIter`, `Matrix.finsetIndicator`, `Matrix.bitShiftOrMask`,
  `Matrix.bitPropagate`, `Matrix.bitPropagate_eq_true_iff`,
  `Matrix.bitPropagate_eq_finsetIndicator`.
-/

@[expose] public section

open scoped Pointwise

namespace Matrix

/-! ### Diagonal index sets -/

/-- The finite set $\mathcal{D}_n$ of admissible diagonal indices `(j : ℤ) - (i : ℤ)` for an
`n × n` matrix: `∅` when `n = 0`, and `{-(n - 1), ..., n - 1}` when `n > 0`. -/
def diagIndices (n : ℕ) : Finset ℤ := Finset.Ioo (-(n : ℤ)) (n : ℤ)

theorem diagIndices_def (n : ℕ) : diagIndices n = Finset.Ioo (-(n : ℤ)) (n : ℤ) := rfl

@[simp, grind =]
theorem mem_diagIndices_iff {n : ℕ} {k : ℤ} :
    k ∈ diagIndices n ↔ -(n : ℤ) < k ∧ k < (n : ℤ) := by simp [diagIndices]

theorem mem_diagIndices_iff_abs {n : ℕ} {k : ℤ} : k ∈ diagIndices n ↔ |k| < (n : ℤ) := by
  rw [mem_diagIndices_iff, abs_lt]

@[simp]
theorem diagIndices_zero : diagIndices 0 = ∅ := by
  ext k; simp only [mem_diagIndices_iff, Nat.cast_zero, neg_zero, Finset.notMem_empty, iff_false]
  omega

/-- For `0 < n`, `diagIndices n` equals the closed integer interval `[-(n - 1), n - 1]`. -/
theorem diagIndices_eq_Icc {n : ℕ} (hn : 0 < n) :
    diagIndices n = Finset.Icc (-((n - 1 : ℕ) : ℤ)) ((n - 1 : ℕ) : ℤ) := by
  ext k; simp only [mem_diagIndices_iff, Finset.mem_Icc]; omega

/-- The number of admissible diagonals of an `n × n` matrix is `2 * n - 1` (giving `0` at `0`). -/
@[simp]
theorem card_diagIndices (n : ℕ) : (diagIndices n).card = 2 * n - 1 := by
  rw [diagIndices, Int.card_Ioo]; omega

/-- The diagonal index `(j : ℤ) - (i : ℤ)` of any entry `(i, j)` lies in `diagIndices n`. -/
theorem sub_mem_diagIndices {n : ℕ} (i j : Fin n) : (j : ℤ) - (i : ℤ) ∈ diagIndices n := by
  rw [mem_diagIndices_iff]; omega

theorem neg_mem_diagIndices_iff {n : ℕ} {k : ℤ} : -k ∈ diagIndices n ↔ k ∈ diagIndices n := by
  simp only [mem_diagIndices_iff]; omega

theorem zero_mem_diagIndices_iff {n : ℕ} : (0 : ℤ) ∈ diagIndices n ↔ 0 < n := by
  simp only [mem_diagIndices_iff]; omega

/-- Every `k ∈ diagIndices n` is realized as `(j : ℤ) - (i : ℤ)` for some `i, j : Fin n`. -/
theorem exists_fin_sub_eq_of_mem_diagIndices {n : ℕ} {k : ℤ} (hk : k ∈ diagIndices n) :
    ∃ i j : Fin n, (j : ℤ) - (i : ℤ) = k := by
  rw [mem_diagIndices_iff] at hk
  by_cases h0 : 0 ≤ k
  · exact ⟨⟨0, by omega⟩, ⟨k.toNat, by omega⟩, by simp; omega⟩
  · exact ⟨⟨(-k).toNat, by omega⟩, ⟨0, by omega⟩, by simp; omega⟩

/-! ### Nonzero diagonal sets -/

section NonzeroDiagSet

variable {R : Type*}

/-- The finite set $\mathrm{ND}(A) \subseteq \mathcal{D}_n$ of diagonal indices
`k = (j : ℤ) - (i : ℤ)` on which `A` has at least one nonzero entry `A i j ≠ 0`. -/
noncomputable def nonzeroDiagSet [Zero R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : Finset ℤ := by
  classical
  exact (Finset.univ.filter fun p : Fin n × Fin n ↦ A p.1 p.2 ≠ 0).image
    fun p ↦ (p.2 : ℤ) - (p.1 : ℤ)

@[simp, grind =]
theorem mem_nonzeroDiagSet_iff [Zero R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R} {k : ℤ} :
    k ∈ A.nonzeroDiagSet ↔ ∃ i j : Fin n, (j : ℤ) - (i : ℤ) = k ∧ A i j ≠ 0 := by
  classical
  simp only [nonzeroDiagSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists]
  exact ⟨fun ⟨i, j, hne, hsub⟩ ↦ ⟨i, j, hsub, hne⟩, fun ⟨i, j, hsub, hne⟩ ↦ ⟨i, j, hne, hsub⟩⟩

theorem nonzeroDiagSet_def [Zero R] [DecidableEq R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    A.nonzeroDiagSet =
      (Finset.univ.filter fun p : Fin n × Fin n ↦ A p.1 p.2 ≠ 0).image
        (fun p ↦ (p.2 : ℤ) - (p.1 : ℤ)) := by
  ext k; simp [and_comm]

/-- Every nonzero diagonal index of `A` belongs to `diagIndices n`. -/
theorem nonzeroDiagSet_subset_diagIndices [Zero R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    A.nonzeroDiagSet ⊆ diagIndices n := fun _ hk ↦ by
  rcases mem_nonzeroDiagSet_iff.mp hk with ⟨i, j, rfl, -⟩
  exact sub_mem_diagIndices i j

/-- If `A i j ≠ 0`, then `(j : ℤ) - (i : ℤ) ∈ A.nonzeroDiagSet`. -/
theorem sub_mem_nonzeroDiagSet_of_ne_zero [Zero R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    {i j : Fin n} (h : A i j ≠ 0) : (j : ℤ) - (i : ℤ) ∈ A.nonzeroDiagSet :=
  mem_nonzeroDiagSet_iff.mpr ⟨i, j, rfl, h⟩

/-- If `(j : ℤ) - (i : ℤ) ∉ A.nonzeroDiagSet`, then `A i j = 0`. -/
theorem eq_zero_of_sub_notMem_nonzeroDiagSet [Zero R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    {i j : Fin n} (h : (j : ℤ) - (i : ℤ) ∉ A.nonzeroDiagSet) : A i j = 0 :=
  by_contra fun hne ↦ h (sub_mem_nonzeroDiagSet_of_ne_zero hne)

@[simp]
theorem nonzeroDiagSet_zero [Zero R] (n : ℕ) :
    (0 : Matrix (Fin n) (Fin n) R).nonzeroDiagSet = ∅ := by ext k; simp

/-- The nonzero diagonal set of the identity matrix lies in `{0} ∩ diagIndices n`. -/
theorem nonzeroDiagSet_one_subset [Zero R] [One R] (n : ℕ) :
    (1 : Matrix (Fin n) (Fin n) R).nonzeroDiagSet ⊆ {0} ∩ diagIndices n := fun _ hk ↦ by
  rcases mem_nonzeroDiagSet_iff.mp hk with ⟨i, j, rfl, hne⟩
  have hij : i = j := by_contra fun h ↦ hne (one_apply_ne h)
  subst hij; simpa [sub_self] using i.pos

/-- For `0 < n` over a nontrivial semiring, the identity matrix has nonzero diagonal set `{0}`. -/
theorem nonzeroDiagSet_one [Semiring R] [Nontrivial R] {n : ℕ} (hn : 0 < n) :
    (1 : Matrix (Fin n) (Fin n) R).nonzeroDiagSet = {0} := by
  ext k; simp only [mem_nonzeroDiagSet_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨i, j, rfl, hne⟩
    have hij : i = j := by_contra fun h ↦ hne (one_apply_ne h)
    subst hij; simp
  · rintro rfl; exact ⟨⟨0, hn⟩, ⟨0, hn⟩, by simp, by simp⟩

/-- Transposing a matrix negates its set of nonzero diagonal indices. -/
@[simp]
theorem nonzeroDiagSet_transpose [Zero R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    Aᵀ.nonzeroDiagSet = -A.nonzeroDiagSet := by
  ext k; rw [Finset.mem_neg, mem_nonzeroDiagSet_iff]; simp only [mem_nonzeroDiagSet_iff]
  exact ⟨fun ⟨i, j, hk, hne⟩ ↦ ⟨(i : ℤ) - (j : ℤ), ⟨j, i, rfl, hne⟩, by omega⟩,
    fun ⟨_, ⟨i, j, hy, hne⟩, hk⟩ ↦ ⟨j, i, by omega, hne⟩⟩

/-- Taking the conjugate transpose negates the set of nonzero diagonal indices. -/
@[simp]
theorem nonzeroDiagSet_conjTranspose [AddMonoid R] [StarAddMonoid R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) : Aᴴ.nonzeroDiagSet = -A.nonzeroDiagSet := by
  ext k; rw [Finset.mem_neg, mem_nonzeroDiagSet_iff]
  simp only [mem_nonzeroDiagSet_iff, conjTranspose_apply, ne_eq, star_eq_zero]
  exact ⟨fun ⟨i, j, hk, hne⟩ ↦ ⟨(i : ℤ) - (j : ℤ), ⟨j, i, rfl, hne⟩, by omega⟩,
    fun ⟨_, ⟨i, j, hy, hne⟩, hk⟩ ↦ ⟨j, i, by omega, hne⟩⟩

/-- Scalar multiplication never introduces new nonzero diagonals. -/
theorem nonzeroDiagSet_smul_subset {S : Type*} [Zero R] [SMulZeroClass S R] {n : ℕ} (c : S)
    (A : Matrix (Fin n) (Fin n) R) : (c • A).nonzeroDiagSet ⊆ A.nonzeroDiagSet := fun _ hk ↦ by
  rcases mem_nonzeroDiagSet_iff.mp hk with ⟨i, j, rfl, hne⟩
  exact mem_nonzeroDiagSet_iff.mpr ⟨i, j, rfl, fun h0 ↦ hne (by simp [Matrix.smul_apply, h0])⟩

/-- Scaling by a nonzero scalar preserves `nonzeroDiagSet` when there are no zero smul divisors. -/
theorem nonzeroDiagSet_smul {S : Type*} [Zero S] [Zero R] [SMulZeroClass S R]
    [NoZeroSMulDivisors S R] {n : ℕ} {c : S} (hc : c ≠ 0) (A : Matrix (Fin n) (Fin n) R) :
    (c • A).nonzeroDiagSet = A.nonzeroDiagSet := by
  refine Finset.Subset.antisymm (nonzeroDiagSet_smul_subset c A) fun k hk ↦ ?_
  rcases mem_nonzeroDiagSet_iff.mp hk with ⟨i, j, rfl, hne⟩
  exact mem_nonzeroDiagSet_iff.mpr ⟨i, j, rfl, fun h0 ↦
    (eq_zero_or_eq_zero_of_smul_eq_zero h0).elim hc hne⟩

/-- The nonzero diagonals of `A + B` lie in `A.nonzeroDiagSet ∪ B.nonzeroDiagSet`. -/
theorem nonzeroDiagSet_add_subset [AddZeroClass R] {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    (A + B).nonzeroDiagSet ⊆ A.nonzeroDiagSet ∪ B.nonzeroDiagSet := fun _ hk ↦ by
  rcases mem_nonzeroDiagSet_iff.mp hk with ⟨i, j, rfl, hne⟩
  rw [Finset.mem_union, mem_nonzeroDiagSet_iff, mem_nonzeroDiagSet_iff]
  by_cases hA : A i j = 0
  · exact Or.inr ⟨i, j, rfl, fun hB ↦ hne (by simp [hA, hB])⟩
  · exact Or.inl ⟨i, j, rfl, hA⟩

/-- The nonzero diagonals of `A * B` lie in the clipped Minkowski sumset
`(A.nonzeroDiagSet + B.nonzeroDiagSet) ∩ diagIndices n`. -/
theorem nonzeroDiagSet_mul_subset [Semiring R] {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    (A * B).nonzeroDiagSet ⊆ (A.nonzeroDiagSet + B.nonzeroDiagSet) ∩ diagIndices n :=
  fun _ hk ↦ by
  refine Finset.mem_inter.mpr ⟨?_, nonzeroDiagSet_subset_diagIndices (A * B) hk⟩
  rcases mem_nonzeroDiagSet_iff.mp hk with ⟨i, j, rfl, hne⟩
  rw [Matrix.mul_apply] at hne
  obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Finset.mem_add]
  exact ⟨(l : ℤ) - (i : ℤ), sub_mem_nonzeroDiagSet_of_ne_zero (left_ne_zero_of_mul hl),
    (j : ℤ) - (l : ℤ), sub_mem_nonzeroDiagSet_of_ne_zero (right_ne_zero_of_mul hl), by ring⟩

end NonzeroDiagSet

/-! ### Banded matrices -/

section Banded

variable {R : Type*}

/-- A square matrix `A` is `(l, u)`-banded if `A i j = 0` whenever `(i : ℤ) - (j : ℤ) > l` or
`(j : ℤ) - (i : ℤ) > u`. -/
def IsBanded [Zero R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (l u : ℕ) : Prop :=
  ∀ i j : Fin n, ((i : ℤ) - (j : ℤ) > l ∨ (j : ℤ) - (i : ℤ) > u) → A i j = 0

theorem isBanded_def [Zero R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (l u : ℕ) :
    A.IsBanded l u ↔
      ∀ i j : Fin n, ((i : ℤ) - (j : ℤ) > l ∨ (j : ℤ) - (i : ℤ) > u) → A i j = 0 := Iff.rfl

/-- `A` is `(l, u)`-banded if and only if `A.nonzeroDiagSet ⊆ Finset.Icc (-l) u`. -/
theorem isBanded_iff_nonzeroDiagSet_subset [Zero R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    {l u : ℕ} : A.IsBanded l u ↔ A.nonzeroDiagSet ⊆ Finset.Icc (-(l : ℤ)) (u : ℤ) := by
  refine ⟨fun hA k hk ↦ ?_, fun hsub i j hgt ↦ by_contra fun hne ↦ ?_⟩
  · rcases mem_nonzeroDiagSet_iff.mp hk with ⟨i, j, rfl, hne⟩
    rw [Finset.mem_Icc]; by_contra hnot; exact hne (hA i j (by omega))
  · have hk := Finset.mem_Icc.mp (hsub (sub_mem_nonzeroDiagSet_of_ne_zero hne)); omega

theorem IsBanded.mono [Zero R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R} {l₁ l₂ u₁ u₂ : ℕ}
    (hA : A.IsBanded l₁ u₁) (hl : l₁ ≤ l₂) (hu : u₁ ≤ u₂) : A.IsBanded l₂ u₂ :=
  fun i j hgt ↦ hA i j (by omega)

/-- The zero matrix is `(l, u)`-banded for all `l, u`. -/
theorem IsBanded.zero [Zero R] (n l u : ℕ) :
    (0 : Matrix (Fin n) (Fin n) R).IsBanded l u := fun _ _ _ ↦ rfl

/-- The identity matrix is `(l, u)`-banded for all `l, u`. -/
theorem IsBanded.one [Zero R] [One R] (n l u : ℕ) :
    (1 : Matrix (Fin n) (Fin n) R).IsBanded l u := fun _ _ hgt ↦
  one_apply_ne fun h ↦ by subst h; omega

/-- The sum of two `(l, u)`-banded matrices is `(l, u)`-banded. -/
theorem IsBanded.add [AddZeroClass R] {n : ℕ} {A B : Matrix (Fin n) (Fin n) R} {l u : ℕ}
    (hA : A.IsBanded l u) (hB : B.IsBanded l u) : (A + B).IsBanded l u :=
  fun i j hgt ↦ by simp [hA i j hgt, hB i j hgt]

/-- Scalar multiples of an `(l, u)`-banded matrix are `(l, u)`-banded. -/
theorem IsBanded.smul {S : Type*} [Zero R] [SMulZeroClass S R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} {l u : ℕ} (c : S) (hA : A.IsBanded l u) :
    (c • A).IsBanded l u := fun i j hgt ↦ by simp [Matrix.smul_apply, hA i j hgt]

/-- The product of an `(l₁, u₁)`-banded matrix and an `(l₂, u₂)`-banded matrix is
`(l₁ + l₂, u₁ + u₂)`-banded. -/
theorem IsBanded.mul [Semiring R] {n : ℕ} {A B : Matrix (Fin n) (Fin n) R} {l₁ u₁ l₂ u₂ : ℕ}
    (hA : A.IsBanded l₁ u₁) (hB : B.IsBanded l₂ u₂) : (A * B).IsBanded (l₁ + l₂) (u₁ + u₂) := by
  rw [isBanded_iff_nonzeroDiagSet_subset] at hA hB ⊢
  intro k hk
  rcases Finset.mem_add.mp (Finset.mem_inter.mp (nonzeroDiagSet_mul_subset A B hk)).1 with
    ⟨a, ha, b, hb, rfl⟩
  have ha' := Finset.mem_Icc.mp (hA ha); have hb' := Finset.mem_Icc.mp (hB hb)
  rw [Finset.mem_Icc]; push_cast; omega

/-- The `k`-th power of an `(l, u)`-banded matrix is `(k * l, k * u)`-banded. -/
theorem IsBanded.pow [Semiring R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R} {l u : ℕ}
    (hA : A.IsBanded l u) (k : ℕ) : (A ^ k).IsBanded (k * l) (k * u) := by
  induction k with
  | zero => simpa using IsBanded.one (R := R) n 0 0
  | succ k ih => rw [pow_succ, Nat.succ_mul, Nat.succ_mul]; exact ih.mul hA

/-- Evaluating a polynomial `p` at an `(l, u)`-banded matrix yields a
`(p.natDegree * l, p.natDegree * u)`-banded matrix. -/
theorem IsBanded.aeval [CommSemiring R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R} {l u : ℕ}
    (hA : A.IsBanded l u) (p : Polynomial R) :
    (Polynomial.aeval A p).IsBanded (p.natDegree * l) (p.natDegree * u) := by
  rw [Polynomial.aeval_eq_sum_range]
  have hsum : ∀ s : Finset ℕ, (∀ m ∈ s, m ≤ p.natDegree) →
      (∑ m ∈ s, p.coeff m • A ^ m).IsBanded (p.natDegree * l) (p.natDegree * u) := by
    intro s hs; classical
    induction s using Finset.induction_on with
    | empty => simpa using IsBanded.zero (R := R) n (p.natDegree * l) (p.natDegree * u)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have ha_le := hs a (Finset.mem_insert_self a s)
      exact (((hA.pow a).smul (p.coeff a)).mono (Nat.mul_le_mul_right l ha_le)
        (Nat.mul_le_mul_right u ha_le)).add (ih fun m hm ↦ hs m (Finset.mem_insert_of_mem hm))
  exact hsum (Finset.range (p.natDegree + 1)) fun m hm ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)

/-- Transposing an `(l, u)`-banded matrix yields a `(u, l)`-banded matrix. -/
theorem IsBanded.transpose [Zero R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R} {l u : ℕ}
    (hA : A.IsBanded l u) : Aᵀ.IsBanded u l := fun i j hgt ↦ hA j i (by omega)

/-- Taking the conjugate transpose of an `(l, u)`-banded matrix yields a `(u, l)`-banded matrix. -/
theorem IsBanded.conjTranspose [AddMonoid R] [StarAddMonoid R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} {l u : ℕ} (hA : A.IsBanded l u) : Aᴴ.IsBanded u l :=
  fun i j hgt ↦ by simp [conjTranspose_apply, hA j i (by omega)]

end Banded

/-! ### Toeplitz matrices -/

section Toeplitz

variable {R : Type*}

/-- The `n × n` Toeplitz matrix generated by diagonal symbol `c : ℤ → R`, with `(i, j)`-entry
`c ((j : ℤ) - (i : ℤ))`. -/
def diagToeplitz (n : ℕ) (c : ℤ → R) : Matrix (Fin n) (Fin n) R :=
  of fun (i j : Fin n) ↦ c ((j : ℤ) - (i : ℤ))

theorem diagToeplitz_def (n : ℕ) (c : ℤ → R) :
    diagToeplitz n c = of fun (i j : Fin n) ↦ c ((j : ℤ) - (i : ℤ)) := rfl

@[simp, grind =]
theorem diagToeplitz_apply (n : ℕ) (c : ℤ → R) (i j : Fin n) :
    diagToeplitz n c i j = c ((j : ℤ) - (i : ℤ)) := rfl

/-- Every matrix constructed via `Matrix.diagToeplitz` satisfies `Matrix.IsToeplitz`. -/
theorem isToeplitz_diagToeplitz (n : ℕ) (c : ℤ → R) : (diagToeplitz n c).IsToeplitz :=
  fun _ _ _ _ h ↦ by simp only [diagToeplitz_apply]; congr 1; omega

/-- A matrix over a type with `0` is Toeplitz iff it equals `Matrix.diagToeplitz n c` for some
diagonal symbol `c : ℤ → R`. -/
theorem isToeplitz_iff_exists_diagToeplitz [Zero R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R} :
    A.IsToeplitz ↔ ∃ c : ℤ → R, A = diagToeplitz n c := by
  refine ⟨fun hA ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ isToeplitz_diagToeplitz n c⟩
  classical
  refine ⟨fun k ↦ if h : ∃ p : Fin n × Fin n, (p.2 : ℤ) - (p.1 : ℤ) = k then
      A h.choose.1 h.choose.2 else 0, ?_⟩
  ext i j
  have hex : ∃ p : Fin n × Fin n, (p.2 : ℤ) - (p.1 : ℤ) = (j : ℤ) - (i : ℤ) := ⟨(i, j), rfl⟩
  simp only [diagToeplitz_apply, hex, ↓reduceDIte]
  exact hA i j hex.choose.1 hex.choose.2 (by have := hex.choose_spec; omega)

end Toeplitz

/-! ### Order positions, induced and principal submatrices, and index clipping -/

section Submatrices

variable {R : Type*}

/-- The 0-based sorted position of `i ∈ I` inside a finite subset `I ⊆ Fin n`. -/
def orderPos {n : ℕ} (I : Finset (Fin n)) (i : Fin n) (hi : i ∈ I) : Fin I.card :=
  (I.orderIsoOfFin rfl).symm ⟨i, hi⟩

theorem orderPos_def {n : ℕ} (I : Finset (Fin n)) (i : Fin n) (hi : i ∈ I) :
    orderPos I i hi = (I.orderIsoOfFin rfl).symm ⟨i, hi⟩ := rfl

@[simp, grind =]
theorem orderEmbOfFin_orderPos {n : ℕ} (I : Finset (Fin n)) (i : Fin n) (hi : i ∈ I) :
    I.orderEmbOfFin rfl (orderPos I i hi) = i := by
  change ((I.orderIsoOfFin rfl ((I.orderIsoOfFin rfl).symm ⟨i, hi⟩) : I) : Fin n) = i; simp

@[simp, grind =]
theorem orderPos_orderEmbOfFin {n : ℕ} (I : Finset (Fin n)) (k : Fin I.card) :
    orderPos I (I.orderEmbOfFin rfl k) (I.orderEmbOfFin_mem rfl k) = k := by
  have h : (⟨I.orderEmbOfFin rfl k, I.orderEmbOfFin_mem rfl k⟩ : I) = I.orderIsoOfFin rfl k := by
    ext; rfl
  rw [orderPos, h, OrderIso.symm_apply_apply]

theorem orderPos_inj {n : ℕ} (I : Finset (Fin n)) {i j : Fin n} (hi : i ∈ I) (hj : j ∈ I) :
    orderPos I i hi = orderPos I j hj ↔ i = j :=
  ⟨fun h ↦ by simpa using congrArg (I.orderEmbOfFin rfl) h, fun h ↦ by subst h; rfl⟩

/-- The induced submatrix `A[I, J]` restricting rows to `I` and columns to `J` in order. -/
def indSubmatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (I J : Finset (Fin n)) :
    Matrix (Fin I.card) (Fin J.card) R :=
  A.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)

theorem indSubmatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (I J : Finset (Fin n)) :
    A.indSubmatrix I J = A.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl) := rfl

@[simp, grind =]
theorem indSubmatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (I J : Finset (Fin n))
    (a : Fin I.card) (b : Fin J.card) :
    A.indSubmatrix I J a b = A (I.orderEmbOfFin rfl a) (J.orderEmbOfFin rfl b) := rfl

/-- The principal submatrix `A[I, I]` indexed by `Fin I.card` in increasing order of `I`. -/
def prinSubmatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (I : Finset (Fin n)) :
    Matrix (Fin I.card) (Fin I.card) R := A.indSubmatrix I I

theorem prinSubmatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (I : Finset (Fin n)) :
    A.prinSubmatrix I = A.submatrix (I.orderEmbOfFin rfl) (I.orderEmbOfFin rfl) := rfl

@[simp, grind =]
theorem prinSubmatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (I : Finset (Fin n))
    (a b : Fin I.card) :
    A.prinSubmatrix I a b = A (I.orderEmbOfFin rfl a) (I.orderEmbOfFin rfl b) := rfl

theorem prinSubmatrix_orderPos_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (I : Finset (Fin n))
    {i j : Fin n} (hi : i ∈ I) (hj : j ∈ I) :
    A.prinSubmatrix I (orderPos I i hi) (orderPos I j hj) = A i j := by simp [prinSubmatrix_apply]

@[simp]
theorem prinSubmatrix_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (I : Finset (Fin n)) :
    Aᵀ.prinSubmatrix I = (A.prinSubmatrix I)ᵀ := rfl

@[simp]
theorem prinSubmatrix_conjTranspose [Star R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (I : Finset (Fin n)) : Aᴴ.prinSubmatrix I = (A.prinSubmatrix I)ᴴ := rfl

/-- Every principal submatrix of a Hermitian matrix is Hermitian. -/
theorem IsHermitian.prinSubmatrix [Star R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsHermitian) (I : Finset (Fin n)) : (A.prinSubmatrix I).IsHermitian := by
  rw [IsHermitian, ← prinSubmatrix_conjTranspose, hA]

/-- Every principal submatrix of a symmetric matrix is symmetric. -/
theorem IsSymm.prinSubmatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) R} (hA : A.IsSymm)
    (I : Finset (Fin n)) : (A.prinSubmatrix I).IsSymm := by
  rw [IsSymm, ← prinSubmatrix_transpose, hA]

/-- Integer-shifted subsets of `Fin n` have equal cardinality. -/
theorem card_eq_of_image_val_eq_shift {n : ℕ} {I₁ I₂ : Finset (Fin n)} {s : ℤ}
    (hshift : I₂.image (fun j : Fin n ↦ (j : ℤ)) = I₁.image (fun i : Fin n ↦ (i : ℤ) + s)) :
    I₁.card = I₂.card := by
  have hinj₁ : Function.Injective (fun i : Fin n ↦ (i : ℤ) + s) := fun a b h ↦
    Fin.ext (Int.ofNat.inj (add_right_cancel h))
  have hinj₂ : Function.Injective (fun j : Fin n ↦ (j : ℤ)) := fun a b h ↦
    Fin.ext (Int.ofNat.inj h)
  have hc := congrArg Finset.card hshift
  rw [Finset.card_image_of_injective _ hinj₂, Finset.card_image_of_injective _ hinj₁] at hc
  exact hc.symm

/-- If `I₂` is an integer-shifted copy of `I₁` by `s`, the `k`-th sorted element of `I₂` equals
the `k`-th sorted element of `I₁` plus `s`. -/
theorem orderEmbOfFin_shift {n : ℕ} {I₁ I₂ : Finset (Fin n)} {s : ℤ}
    (hshift : I₂.image (fun j : Fin n ↦ (j : ℤ)) = I₁.image (fun i : Fin n ↦ (i : ℤ) + s))
    (hcard : I₁.card = I₂.card) (k : Fin I₁.card) :
    ((I₂.orderEmbOfFin rfl (k.cast hcard) : Fin n) : ℤ) =
      ((I₁.orderEmbOfFin rfl k : Fin n) : ℤ) + s := by
  set S : Finset ℤ := I₂.image (fun j : Fin n ↦ (j : ℤ))
  have hinj₂ : Function.Injective (fun j : Fin n ↦ (j : ℤ)) := fun a b h ↦
    Fin.ext (Int.ofNat.inj h)
  have hScard : S.card = I₁.card := by rw [Finset.card_image_of_injective _ hinj₂, ← hcard]
  have hf : ∀ m : Fin I₁.card, ((I₂.orderEmbOfFin rfl (m.cast hcard) : Fin n) : ℤ) ∈ S :=
    fun m ↦ Finset.mem_image_of_mem _ (I₂.orderEmbOfFin_mem rfl _)
  have hg : ∀ m : Fin I₁.card, ((I₁.orderEmbOfFin rfl m : Fin n) : ℤ) + s ∈ S := fun m ↦ by
    rw [show S = I₁.image (fun i : Fin n ↦ (i : ℤ) + s) from hshift]
    exact Finset.mem_image_of_mem _ (I₁.orderEmbOfFin_mem rfl m)
  have hmono_f : StrictMono (fun m : Fin I₁.card ↦
      ((I₂.orderEmbOfFin rfl (m.cast hcard) : Fin n) : ℤ)) := fun a b hab ↦
    Int.ofNat_lt.mpr ((I₂.orderEmbOfFin rfl).strictMono (by simpa using hab))
  have hmono_g : StrictMono (fun m : Fin I₁.card ↦
      ((I₁.orderEmbOfFin rfl m : Fin n) : ℤ) + s) := fun a b hab ↦ by
    dsimp only
    have hlt := Int.ofNat_lt.mpr ((I₁.orderEmbOfFin rfl).strictMono hab)
    omega
  exact congrFun ((Finset.orderEmbOfFin_unique hScard hf hmono_f).trans
    (Finset.orderEmbOfFin_unique hScard hg hmono_g).symm) k

/-- Shift invariance of principal submatrices of a Toeplitz matrix: if `I₂` is an integer-shifted
copy of `I₁`, then `A.prinSubmatrix I₂` coincides with `A.prinSubmatrix I₁` under `Fin.cast`. -/
theorem IsToeplitz.prinSubmatrix_shift {n : ℕ} {A : Matrix (Fin n) (Fin n) R} (hT : A.IsToeplitz)
    {I₁ I₂ : Finset (Fin n)} {s : ℤ}
    (hshift : I₂.image (fun j : Fin n ↦ (j : ℤ)) = I₁.image (fun i : Fin n ↦ (i : ℤ) + s))
    (hcard : I₁.card = I₂.card := card_eq_of_image_val_eq_shift hshift) :
    (A.prinSubmatrix I₂).submatrix (Fin.cast hcard) (Fin.cast hcard) = A.prinSubmatrix I₁ := by
  ext a b; simp only [submatrix_apply, prinSubmatrix_apply]
  have ha := orderEmbOfFin_shift hshift hcard a
  have hb := orderEmbOfFin_shift hshift hcard b
  exact hT _ _ _ _ (by omega)

/-- The subset of `Fin n` obtained by clipping an integer finset `S` to `{0, ..., n - 1}`. -/
def clipToFin (n : ℕ) (S : Finset ℤ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ (i : ℤ) ∈ S

theorem clipToFin_def (n : ℕ) (S : Finset ℤ) :
    clipToFin n S = Finset.univ.filter fun i : Fin n ↦ (i : ℤ) ∈ S := rfl

@[simp, grind =]
theorem mem_clipToFin_iff (n : ℕ) (S : Finset ℤ) (i : Fin n) :
    i ∈ clipToFin n S ↔ (i : ℤ) ∈ S := by simp [clipToFin]

theorem clipToFin_mono {n : ℕ} {S T : Finset ℤ} (h : S ⊆ T) : clipToFin n S ⊆ clipToFin n T :=
  fun i hi ↦ (mem_clipToFin_iff n T i).mpr (h ((mem_clipToFin_iff n S i).mp hi))

@[simp]
theorem clipToFin_empty (n : ℕ) : clipToFin n ∅ = ∅ := by ext i; simp

end Submatrices

end Matrix

/-! ### Discrete integer convolution and Fourier transform -/

namespace Finsupp

section IntConv

variable {R : Type*}

/-- Discrete convolution of two finitely supported sequences `u, v : ℤ →₀ R`, defined by
`(u.intConv v) k = ∑_{j ∈ ℤ} u j * v (k - j)`. -/
noncomputable def intConv [NonUnitalNonAssocSemiring R] (u v : ℤ →₀ R) : ℤ →₀ R :=
  u.sum fun a x ↦ v.sum fun b y ↦ Finsupp.single (a + b) (x * y)

theorem intConv_def [NonUnitalNonAssocSemiring R] (u v : ℤ →₀ R) :
    u.intConv v = u.sum fun a x ↦ v.sum fun b y ↦ Finsupp.single (a + b) (x * y) := rfl

@[simp]
theorem intConv_zero_left [NonUnitalNonAssocSemiring R] (v : ℤ →₀ R) :
    (0 : ℤ →₀ R).intConv v = 0 := by simp [intConv]

@[simp]
theorem intConv_zero_right [NonUnitalNonAssocSemiring R] (u : ℤ →₀ R) :
    u.intConv (0 : ℤ →₀ R) = 0 := by simp [intConv]

theorem intConv_add_left [NonUnitalNonAssocSemiring R] (u₁ u₂ v : ℤ →₀ R) :
    (u₁ + u₂).intConv v = u₁.intConv v + u₂.intConv v := by
  simp only [intConv]
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ ?_
  simp only [add_mul, Finsupp.single_add, Finsupp.sum_add]

theorem intConv_add_right [NonUnitalNonAssocSemiring R] (u v₁ v₂ : ℤ →₀ R) :
    u.intConv (v₁ + v₂) = u.intConv v₁ + u.intConv v₂ := by
  simp only [intConv]
  have hstep : ∀ a x, (v₁ + v₂).sum (fun b y ↦ Finsupp.single (a + b) (x * y)) =
      v₁.sum (fun b y ↦ Finsupp.single (a + b) (x * y)) +
      v₂.sum (fun b y ↦ Finsupp.single (a + b) (x * y)) := fun a x ↦
    Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [mul_add, single_add])
  simp only [hstep, Finsupp.sum_add]

@[simp]
theorem intConv_single_single [NonUnitalNonAssocSemiring R] (a b : ℤ) (x y : R) :
    (Finsupp.single a x).intConv (Finsupp.single b y) = Finsupp.single (a + b) (x * y) := by
  simp [intConv]

/-- Pointwise evaluation formula `(u.intConv v) k = u.sum fun j a ↦ a * v (k - j)`. -/
theorem intConv_apply [NonUnitalNonAssocSemiring R] (u v : ℤ →₀ R) (k : ℤ) :
    (u.intConv v) k = u.sum fun j a ↦ a * v (k - j) := by
  classical
  simp only [intConv, Finsupp.sum_apply, Finsupp.single_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [Finsupp.sum]
  by_cases hmem : k - j ∈ v.support
  · rw [Finset.sum_eq_single (k - j) (fun b _ _ ↦ by simp [show j + b ≠ k by omega])
      (fun hnot ↦ (hnot hmem).elim)]
    simp [add_sub_cancel]
  · rw [Finsupp.notMem_support_iff.mp hmem, mul_zero]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hne : j + b ≠ k := fun heq ↦ hmem (by rwa [show k - j = b by omega])
    simp [hne]

@[simp]
theorem intConv_single_zero_one_left [Semiring R] (u : ℤ →₀ R) :
    (Finsupp.single (0 : ℤ) (1 : R)).intConv u = u := by ext k; simp [intConv_apply]

@[simp]
theorem intConv_single_zero_one_right [Semiring R] (u : ℤ →₀ R) :
    u.intConv (Finsupp.single (0 : ℤ) (1 : R)) = u := by
  ext k; classical
  rw [intConv_apply, Finsupp.sum]
  by_cases hk : k ∈ u.support
  · rw [Finset.sum_eq_single k (fun j _ _ ↦ by simp [show (0 : ℤ) ≠ k - j by omega])
      (fun hnot ↦ (hnot hk).elim)]
    simp
  · rw [Finsupp.notMem_support_iff.mp hk]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hne : (0 : ℤ) ≠ k - j := fun _ ↦ hk ((show j = k by omega) ▸ hj)
    simp [hne]

/-- Discrete integer convolution is associative over any non-unital semiring. -/
theorem intConv_assoc [NonUnitalSemiring R] (u v w : ℤ →₀ R) :
    (u.intConv v).intConv w = u.intConv (v.intConv w) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ ih₁ ih₂ => simp only [intConv_add_left, ih₁, ih₂]
  | single a x =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v₁ v₂ ih₁ ih₂ => simp only [intConv_add_left, intConv_add_right, ih₁, ih₂]
    | single b y =>
      induction w using Finsupp.induction_linear with
      | zero => simp
      | add w₁ w₂ ih₁ ih₂ => simp only [intConv_add_right, ih₁, ih₂]
      | single c z => simp [add_assoc, mul_assoc]

/-- Discrete integer convolution is commutative over any commutative non-unital semiring. -/
theorem intConv_comm [NonUnitalCommSemiring R] (u v : ℤ →₀ R) : u.intConv v = v.intConv u := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ ih₁ ih₂ => simp only [intConv_add_left, intConv_add_right, ih₁, ih₂]
  | single a x =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v₁ v₂ ih₁ ih₂ => simp only [intConv_add_left, intConv_add_right, ih₁, ih₂]
    | single b y => simp [add_comm, mul_comm]

/-- The support of `u.intConv v` is contained in the Minkowski sumset `u.support + v.support`. -/
theorem support_intConv_subset [NonUnitalNonAssocSemiring R] (u v : ℤ →₀ R) :
    (u.intConv v).support ⊆ u.support + v.support := fun k hk ↦ by
  rw [Finsupp.mem_support_iff, intConv_apply, Finsupp.sum] at hk
  obtain ⟨j, hj, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  rw [Finset.mem_add]
  exact ⟨j, hj, k - j, Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hterm), add_sub_cancel j k⟩

/-- Over `ℕ`, there is no cancellation, so `(u.intConv v).support = u.support + v.support`. -/
theorem support_intConv_eq_of_nat (u v : ℤ →₀ ℕ) :
    (u.intConv v).support = u.support + v.support := by
  refine Finset.Subset.antisymm (support_intConv_subset u v) fun k hk ↦ ?_
  rcases Finset.mem_add.mp hk with ⟨a, ha, b, hb, rfl⟩
  rw [Finsupp.mem_support_iff, intConv_apply, Finsupp.sum]
  have hpos : 0 < u a * v (a + b - a) := by
    simpa [add_sub_cancel_left] using Nat.mul_pos
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha))
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hb))
  have hle : u a * v (a + b - a) ≤ ∑ j ∈ u.support, u j * v (a + b - j) :=
    Finset.single_le_sum (f := fun j ↦ u j * v (a + b - j)) (fun _ _ ↦ Nat.zero_le _) ha
  omega

/-- Iterated discrete integer convolution `u^{*k}` starting from `single 0 1`. -/
noncomputable def intConvPow [Semiring R] (u : ℤ →₀ R) : ℕ → (ℤ →₀ R)
  | 0 => Finsupp.single 0 1
  | k + 1 => (intConvPow u k).intConv u

@[simp]
theorem intConvPow_zero [Semiring R] (u : ℤ →₀ R) : u.intConvPow 0 = Finsupp.single 0 1 := rfl

@[simp]
theorem intConvPow_succ [Semiring R] (u : ℤ →₀ R) (k : ℕ) :
    u.intConvPow (k + 1) = (u.intConvPow k).intConv u := rfl

theorem intConvPow_one [Semiring R] (u : ℤ →₀ R) : u.intConvPow 1 = u := by simp [intConvPow]

theorem intConvPow_add [Semiring R] (u : ℤ →₀ R) (m k : ℕ) :
    u.intConvPow (m + k) = (u.intConvPow m).intConv (u.intConvPow k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [← Nat.add_assoc, intConvPow_succ, ih, intConvPow_succ, intConv_assoc]

/-- The discrete-time Fourier transform of `u : ℤ →₀ ℂ` evaluated at frequency `θ : ℝ`. -/
noncomputable def intFourier (u : ℤ →₀ ℂ) (θ : ℝ) : ℂ :=
  u.sum fun k a ↦ a * Complex.exp (-Complex.I * k * θ)

theorem intFourier_def (u : ℤ →₀ ℂ) (θ : ℝ) :
    u.intFourier θ = u.sum fun k a ↦ a * Complex.exp (-Complex.I * k * θ) := rfl

@[simp]
theorem intFourier_zero (θ : ℝ) : (0 : ℤ →₀ ℂ).intFourier θ = 0 := by simp [intFourier]

@[simp]
theorem intFourier_single (k : ℤ) (a : ℂ) (θ : ℝ) :
    (Finsupp.single k a).intFourier θ = a * Complex.exp (-Complex.I * k * θ) := by
  simp [intFourier]

theorem intFourier_add (u v : ℤ →₀ ℂ) (θ : ℝ) :
    (u + v).intFourier θ = u.intFourier θ + v.intFourier θ :=
  Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ add_mul _ _ _)

/-- Exact discrete Fourier convolution theorem: `intFourier` sends `intConv` to pointwise
multiplication in frequency space. -/
theorem intFourier_intConv (u v : ℤ →₀ ℂ) (θ : ℝ) :
    (u.intConv v).intFourier θ = u.intFourier θ * v.intFourier θ := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ ih₁ ih₂ => rw [intConv_add_left, intFourier_add, intFourier_add, ih₁, ih₂, add_mul]
  | single a x =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v₁ v₂ ih₁ ih₂ => rw [intConv_add_right, intFourier_add, intFourier_add, ih₁, ih₂, mul_add]
    | single b y =>
      simp only [intConv_single_single, intFourier_single, Int.cast_add]
      have hexp : Complex.exp (-Complex.I * ((a : ℂ) + (b : ℂ)) * (θ : ℂ)) =
          Complex.exp (-Complex.I * (a : ℂ) * (θ : ℂ)) *
          Complex.exp (-Complex.I * (b : ℂ) * (θ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [hexp]; ring

/-- The Fourier transform of an iterated convolution equals the `k`-th power of the transform. -/
theorem intFourier_intConvPow (u : ℤ →₀ ℂ) (k : ℕ) (θ : ℝ) :
    (u.intConvPow k).intFourier θ = (u.intFourier θ) ^ k := by
  induction k with
  | zero => simp [intFourier_single]
  | succ k ih => rw [intConvPow_succ, intFourier_intConv, ih, pow_succ]

end IntConv

end Finsupp

/-! ### Iterated clipped diagonal sumsets and bit-vector propagation -/

namespace Matrix

section BitPropagation

/-- Iterated clipped diagonal sumsets $\mathcal{S}_k(S)$ inside $\mathcal{D}_n$:
$\mathcal{S}_0(S) = \{0\} \cap \mathcal{D}_n$ and
$\mathcal{S}_{k+1}(S) = (\mathcal{S}_k(S) + S) \cap \mathcal{D}_n$. -/
def clippedSumsetIter (n : ℕ) (S : Finset ℤ) : ℕ → Finset ℤ
  | 0 => {0} ∩ diagIndices n
  | k + 1 => (clippedSumsetIter n S k + S) ∩ diagIndices n

@[simp]
theorem clippedSumsetIter_zero (n : ℕ) (S : Finset ℤ) :
    clippedSumsetIter n S 0 = {0} ∩ diagIndices n := rfl

@[simp]
theorem clippedSumsetIter_succ (n : ℕ) (S : Finset ℤ) (k : ℕ) :
    clippedSumsetIter n S (k + 1) = (clippedSumsetIter n S k + S) ∩ diagIndices n := rfl

theorem clippedSumsetIter_subset_diagIndices (n : ℕ) (S : Finset ℤ) (k : ℕ) :
    clippedSumsetIter n S k ⊆ diagIndices n := by cases k <;> exact Finset.inter_subset_right

/-- The nonzero diagonal set of `A ^ k` is contained in `clippedSumsetIter n A.nonzeroDiagSet k`. -/
theorem nonzeroDiagSet_pow_subset {R : Type*} [Semiring R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    (A ^ k).nonzeroDiagSet ⊆ clippedSumsetIter n A.nonzeroDiagSet k := by
  induction k with
  | zero => simpa [pow_zero] using nonzeroDiagSet_one_subset (R := R) n
  | succ k ih =>
    rw [pow_succ, clippedSumsetIter_succ]
    intro r hr
    rcases Finset.mem_inter.mp (nonzeroDiagSet_mul_subset (A ^ k) A hr) with ⟨hadd, hd⟩
    rcases Finset.mem_add.mp hadd with ⟨a, ha, b, hb, rfl⟩
    exact Finset.mem_inter.mpr ⟨Finset.mem_add.mpr ⟨a, ih ha, b, hb, rfl⟩, hd⟩

/-- Boolean indicator function of a finite integer set `S : Finset ℤ`. -/
def finsetIndicator (S : Finset ℤ) (r : ℤ) : Bool := decide (r ∈ S)

theorem finsetIndicator_def (S : Finset ℤ) (r : ℤ) : finsetIndicator S r = decide (r ∈ S) := rfl

@[simp, grind =]
theorem finsetIndicator_eq_true_iff (S : Finset ℤ) (r : ℤ) :
    finsetIndicator S r = true ↔ r ∈ S := by simp [finsetIndicator]

/-- One step of shift-OR-mask bit-vector propagation on `ℤ → Bool`, shifting `b` by every offset
`s ∈ S`, taking the Boolean disjunction, and masking to `diagIndices n`. -/
def bitShiftOrMask (n : ℕ) (S : Finset ℤ) (b : ℤ → Bool) (r : ℤ) : Bool :=
  decide (r ∈ diagIndices n) && decide (∃ s ∈ S, b (r - s) = true)

theorem bitShiftOrMask_def (n : ℕ) (S : Finset ℤ) (b : ℤ → Bool) (r : ℤ) :
    bitShiftOrMask n S b r =
      (decide (r ∈ diagIndices n) && decide (∃ s ∈ S, b (r - s) = true)) := rfl

@[simp, grind =]
theorem bitShiftOrMask_eq_true_iff (n : ℕ) (S : Finset ℤ) (b : ℤ → Bool) (r : ℤ) :
    bitShiftOrMask n S b r = true ↔ r ∈ diagIndices n ∧ ∃ s ∈ S, b (r - s) = true := by
  simp [bitShiftOrMask]

/-- Iterated shift-OR-mask bit-vector recurrence initialized at `{0} ∩ diagIndices n`. -/
def bitPropagate (n : ℕ) (S : Finset ℤ) : ℕ → (ℤ → Bool)
  | 0 => finsetIndicator ({0} ∩ diagIndices n)
  | k + 1 => bitShiftOrMask n S (bitPropagate n S k)

@[simp]
theorem bitPropagate_zero (n : ℕ) (S : Finset ℤ) :
    bitPropagate n S 0 = finsetIndicator ({0} ∩ diagIndices n) := rfl

@[simp]
theorem bitPropagate_succ (n : ℕ) (S : Finset ℤ) (k : ℕ) :
    bitPropagate n S (k + 1) = bitShiftOrMask n S (bitPropagate n S k) := rfl

/-- Exact pointwise equivalence between shift-OR-mask bit propagation and iterated clipped diagonal
sumsets. -/
theorem bitPropagate_eq_true_iff (n : ℕ) (S : Finset ℤ) (k : ℕ) (r : ℤ) :
    bitPropagate n S k r = true ↔ r ∈ clippedSumsetIter n S k := by
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    simp only [bitPropagate_succ, bitShiftOrMask_eq_true_iff, clippedSumsetIter_succ,
      Finset.mem_inter, Finset.mem_add]
    exact ⟨fun ⟨hr, s, hs, hb⟩ ↦ ⟨⟨r - s, (ih (r - s)).mp hb, s, hs, sub_add_cancel r s⟩, hr⟩,
      fun ⟨⟨a, ha, s, hs, heq⟩, hr⟩ ↦
        ⟨hr, s, hs, (ih (r - s)).mpr (by rwa [← heq, add_sub_cancel_right])⟩⟩

/-- Functional equivalence identifying `bitPropagate n S k` with `finsetIndicator` of
`clippedSumsetIter n S k`. -/
theorem bitPropagate_eq_finsetIndicator (n : ℕ) (S : Finset ℤ) (k : ℕ) :
    bitPropagate n S k = finsetIndicator (clippedSumsetIter n S k) := by
  funext r; exact Bool.eq_iff_iff.mpr (by simp [bitPropagate_eq_true_iff])

end BitPropagation

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Concrete `Fin 3` witness: `diagIndices 3 = {-2, -1, 0, 1, 2}` has cardinality `5`. -/
theorem diagIndices_three_witness :
    diagIndices 3 = {-2, -1, 0, 1, 2} ∧ (diagIndices 3).card = 5 := by
  refine ⟨?_, by simp⟩
  ext k; simp only [mem_diagIndices_iff, Finset.mem_insert, Finset.mem_singleton]; omega

/-- Positive `Fin 3` witness for `Matrix.IsBanded` and `Matrix.nonzeroDiagSet`. -/
theorem exists_isBanded_fin_three :
    ∃ A : Matrix (Fin 3) (Fin 3) ℤ, A.IsBanded 0 0 ∧ A.nonzeroDiagSet = {0} :=
  ⟨1, IsBanded.one 3 0 0, nonzeroDiagSet_one (by omega)⟩

/-- Negative `Fin 3` witness for `Matrix.IsBanded`: the corner matrix `E_{0, 2}` has
`nonzeroDiagSet = {2}` and is not `(1, 1)`-banded. -/
theorem exists_not_isBanded_fin_three :
    ∃ A : Matrix (Fin 3) (Fin 3) ℤ, ¬ A.IsBanded 1 1 ∧ A.nonzeroDiagSet = {2} := by
  let A : Matrix (Fin 3) (Fin 3) ℤ := of fun i j ↦ if i = 0 ∧ j = 2 then 1 else 0
  refine ⟨A, fun hB ↦ ?_, ?_⟩
  · have h0 : A 0 2 = 0 := hB 0 2 (Or.inr (by decide)); simp [A] at h0
  · ext k
    simp only [mem_nonzeroDiagSet_iff, Finset.mem_singleton, A, of_apply, ne_eq,
      ite_eq_right_iff, one_ne_zero, imp_false, not_not]
    exact ⟨fun ⟨_, _, hsub, hi, hj⟩ ↦ by subst hi hj; simpa using hsub.symm,
      fun hk ↦ ⟨0, 2, by subst hk; decide, rfl, rfl⟩⟩

/-- Positive `Fin 3` witness for `Matrix.IsToeplitz`. -/
theorem exists_isToeplitz_fin_three :
    ∃ A : Matrix (Fin 3) (Fin 3) ℤ, A.IsToeplitz ∧ A ≠ 0 := by
  refine ⟨diagToeplitz 3 id, isToeplitz_diagToeplitz 3 id, fun h ↦ ?_⟩
  have h01 : diagToeplitz 3 id (0 : Fin 3) (1 : Fin 3) = 0 := congrFun (congrFun h 0) 1
  simp [diagToeplitz_apply] at h01

/-- Negative `Fin 3` witness for `Matrix.IsToeplitz`: `E_{0, 0}` has unequal main-diagonal
entries. -/
theorem exists_not_isToeplitz_fin_three :
    ∃ A : Matrix (Fin 3) (Fin 3) ℤ, ¬ A.IsToeplitz := by
  let A : Matrix (Fin 3) (Fin 3) ℤ := of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  refine ⟨A, fun hT ↦ ?_⟩
  have h := hT 0 0 1 1 (by decide); simp [A] at h

end Witnesses

end Matrix
