module

public import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
public import PaperLib.LinearAlgebra.Matrix.Substochastic

/-!
# Primitive Perron Projections, Strict Collatz–Wielandt Bounds, and Power Norm Growth

Refines the cyclic and substochastic Perron–Frobenius theory of
`PaperLib.LinearAlgebra.Matrix.Substochastic` and `TauCeti`'s irreducible Perron–Frobenius
infrastructure (`TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible`):

1. **Primitive Perron–Frobenius projection**: `Matrix.exists_perronProjection_of_isPrimitive`
   extracts the strictly positive Perron root `perronRoot A`, strictly positive right and left
   Perron eigenvectors `u, v` normalized by `v ⬝ᵥ u = 1`, and matrix power convergence
   `((perronRoot A)⁻¹ ^ t) • A ^ t → vecMulVec u v`.
2. **Strict Collatz–Wielandt inequalities for irreducible nonnegative matrices**:
   for an irreducible real matrix `A` on a nonempty finite index type and any strictly positive
   vector `w`, non-constant quotient vectors `(A *ᵥ w) i / w i` and `(w ᵥ* A) i / w i`
   strictly bracket `perronRoot A` between their minimum and maximum
   (`perronRoot_lt_sup'_div_mulVec`, `inf'_div_mulVec_lt_perronRoot`, and their `vecMul`
   counterparts), yielding sharp strict row-sum and column-sum inequalities
   (`lt_perronRoot_of_le_rowSum_of_exists_lt`, `perronRoot_lt_of_rowSum_le_of_exists_lt`, and
   column-sum counterparts).
3. **Primitive power norm sandwich and asymptotic limit**: for a primitive real matrix `A` and
   any strictly positive vector `u`, the `ℓ¹`-sums `∑ j, (u ᵥ* A ^ t) j` and
   `∑ i, (A ^ t *ᵥ u) i` are globally sandwiched between `c⁻¹ * perronRoot A ^ t` and
   `c * perronRoot A ^ t` for some `c > 1` (`exists_vecMul_pow_sum_between`,
   `exists_mulVec_pow_sum_between`), and the normalized sums
   `(perronRoot A)⁻¹ ^ t * ∑ j, (u ᵥ* A ^ t) j` converge to a strictly positive limit given
   explicitly by `(u ⬝ᵥ r) * ∑ j, l j` in terms of the normalized Perron eigenvectors `r, l`
   (`tendsto_inv_pow_mul_sum_vecMul_pow_eq`, `tendsto_inv_pow_mul_sum_vecMul_pow`, and
   right-multiplication counterparts).
4. **Concrete `Fin 2` witnesses**: `finTwoPrimitive` witnesses strict Collatz–Wielandt bounds and
   primitive power norm growth, while `finTwoDiagSharpness` shows that irreducibility cannot be
   omitted from the strict Collatz–Wielandt inequalities.

## Main declarations

* `Matrix.exists_perronProjection_of_isPrimitive`
* `Matrix.IsIrreducible.inf'_div_mulVec_le_perronRoot`,
  `Matrix.IsIrreducible.perronRoot_le_sup'_div_mulVec`,
  `Matrix.IsIrreducible.inf'_div_vecMul_le_perronRoot`,
  `Matrix.IsIrreducible.perronRoot_le_sup'_div_vecMul`,
  `Matrix.IsIrreducible.perronRoot_lt_sup'_div_mulVec`,
  `Matrix.IsIrreducible.inf'_div_mulVec_lt_perronRoot`,
  `Matrix.IsIrreducible.perronRoot_lt_sup'_div_vecMul`,
  `Matrix.IsIrreducible.inf'_div_vecMul_lt_perronRoot`
* `Matrix.IsIrreducible.lt_perronRoot_of_le_rowSum_of_exists_lt`,
  `Matrix.IsIrreducible.perronRoot_lt_of_rowSum_le_of_exists_lt`,
  `Matrix.IsIrreducible.lt_perronRoot_of_le_colSum_of_exists_lt`,
  `Matrix.IsIrreducible.perronRoot_lt_of_colSum_le_of_exists_lt`
* `Matrix.IsPrimitive.exists_vecMul_pow_sum_between`,
  `Matrix.IsPrimitive.exists_mulVec_pow_sum_between`,
  `Matrix.IsPrimitive.tendsto_inv_pow_mul_sum_vecMul_pow_eq`,
  `Matrix.IsPrimitive.tendsto_inv_pow_mul_sum_vecMul_pow`,
  `Matrix.IsPrimitive.tendsto_inv_pow_mul_sum_mulVec_pow_eq`,
  `Matrix.IsPrimitive.tendsto_inv_pow_mul_sum_mulVec_pow`
* `Matrix.finTwoPrimitive`, `Matrix.finTwoPrimitive_properties`,
  `Matrix.finTwoDiagSharpness`, `Matrix.finTwoDiagSharpness_properties`
-/

@[expose] public section

open Filter
open scoped Matrix Topology

namespace Matrix

/-! ### 1. Primitive Perron–Frobenius projection and transpose invariance -/

section PrimitiveProjection

variable {ι : Type*} [Fintype ι]

/-- The real Perron root is invariant under matrix transposition. -/
@[simp]
theorem perronRoot_transpose (A : Matrix ι ι ℝ) : perronRoot Aᵀ = perronRoot A := by
  have hmap : Aᵀ.map Complex.ofReal = (A.map Complex.ofReal)ᵀ := by ext i j; rfl
  rw [perronRoot_def, perronRoot_def, hmap, spectralRadius_transpose]

/-- Primitivity over a linearly ordered commutative ring is invariant under transposition. -/
@[simp]
theorem isPrimitive_transpose_iff [DecidableEq ι] {R : Type*} [CommRing R] [LinearOrder R]
    (A : Matrix ι ι R) : Aᵀ.IsPrimitive ↔ A.IsPrimitive :=
  ⟨fun h ↦ by simpa using h.transpose, IsPrimitive.transpose⟩

/-- **Primitive Perron–Frobenius projection**: every primitive real matrix `A` on a nonempty
finite index type has strictly positive Perron root `perronRoot A`, strictly positive right and
left Perron eigenvectors `u` and `v` with `v ⬝ᵥ u = 1`, and rank-one power convergence
`((perronRoot A)⁻¹ ^ t) • A ^ t → vecMulVec u v`. -/
theorem exists_perronProjection_of_isPrimitive [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsPrimitive) :
    ∃ u v : ι → ℝ, 0 < perronRoot A ∧ (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧
      v ⬝ᵥ u = 1 ∧ A *ᵥ u = perronRoot A • u ∧ v ᵥ* A = perronRoot A • v ∧
      Tendsto (fun t : ℕ ↦ ((perronRoot A)⁻¹ ^ t) • A ^ t) atTop
        (𝓝 (vecMulVec u v)) := by
  obtain ⟨hirr, hper⟩ := isPrimitive_iff_isIrreducible_and_matrixPeriod_eq_one.mp hA
  exact exists_perronProjection_of_isIrreducible_of_matrixPeriod_eq_one hirr hper

end PrimitiveProjection

/-! ### 2. Strict Collatz–Wielandt inequalities for irreducible nonnegative matrices -/

section CollatzWielandt

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private lemma exists_pos_left_perron_vec {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ v ᵥ* A = perronRoot A • v := by
  obtain ⟨r, u, v, hr, hu, hv, hAu, hvA, _⟩ := exists_left_right_perron_eigenvectors hA
  rw [perronRoot_eq_of_isIrreducible_mulVec hA hr.le hu hAu]
  exact ⟨v, hv, hvA⟩

private lemma lt_perronRoot_of_forall_smul_le_of_exists_lt {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) {w : ι → ℝ} (hw : ∀ i, 0 < w i) {c : ℝ}
    (hle : ∀ i, c * w i ≤ (A *ᵥ w) i) (hlt : ∃ i, c * w i < (A *ᵥ w) i) :
    c < perronRoot A := by
  obtain ⟨v, hv, hvA⟩ := exists_pos_left_perron_vec hA
  have hvw_pos : 0 < v ⬝ᵥ w :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hv i) (hw i)) Finset.univ_nonempty
  obtain ⟨i₀, hi₀⟩ := hlt
  have hsum_lt : c * (v ⬝ᵥ w) < perronRoot A * (v ⬝ᵥ w) := by
    calc c * (v ⬝ᵥ w) = ∑ i, v i * (c * w i) := by
          simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ < ∑ i, v i * (A *ᵥ w) i := Finset.sum_lt_sum
          (fun i _ ↦ mul_le_mul_of_nonneg_left (hle i) (hv i).le)
          ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left hi₀ (hv i₀)⟩
      _ = v ⬝ᵥ (A *ᵥ w) := rfl
      _ = (v ᵥ* A) ⬝ᵥ w := dotProduct_mulVec v A w
      _ = perronRoot A * (v ⬝ᵥ w) := by rw [hvA, smul_dotProduct, smul_eq_mul]
  exact lt_of_mul_lt_mul_right hsum_lt hvw_pos.le

private lemma perronRoot_lt_of_forall_le_smul_of_exists_lt {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) {w : ι → ℝ} (hw : ∀ i, 0 < w i) {c : ℝ}
    (hle : ∀ i, (A *ᵥ w) i ≤ c * w i) (hlt : ∃ i, (A *ᵥ w) i < c * w i) :
    perronRoot A < c := by
  obtain ⟨v, hv, hvA⟩ := exists_pos_left_perron_vec hA
  have hvw_pos : 0 < v ⬝ᵥ w :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hv i) (hw i)) Finset.univ_nonempty
  obtain ⟨i₀, hi₀⟩ := hlt
  have hsum_lt : perronRoot A * (v ⬝ᵥ w) < c * (v ⬝ᵥ w) := by
    calc perronRoot A * (v ⬝ᵥ w)
        = (v ᵥ* A) ⬝ᵥ w := by rw [hvA, smul_dotProduct, smul_eq_mul]
      _ = v ⬝ᵥ (A *ᵥ w) := (dotProduct_mulVec v A w).symm
      _ < ∑ i, v i * (c * w i) := Finset.sum_lt_sum
          (fun i _ ↦ mul_le_mul_of_nonneg_left (hle i) (hv i).le)
          ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left hi₀ (hv i₀)⟩
      _ = c * (v ⬝ᵥ w) := by
          simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  exact lt_of_mul_lt_mul_right hsum_lt hvw_pos.le

/-- **Collatz–Wielandt lower bound**: for an irreducible real matrix `A` on a nonempty finite
index type and any strictly positive vector `w`, the minimum quotient `(A *ᵥ w) i / w i` is at
most `perronRoot A`. -/
theorem IsIrreducible.inf'_div_mulVec_le_perronRoot {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (A *ᵥ w) i / w i) ≤ perronRoot A := by
  obtain ⟨v, hv, hvA⟩ := exists_pos_left_perron_vec hA
  have hvw_pos : 0 < v ⬝ᵥ w :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hv i) (hw i)) Finset.univ_nonempty
  set m := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (A *ᵥ w) i / w i)
  have hle : ∀ i, m * w i ≤ (A *ᵥ w) i := fun i ↦
    (le_div_iff₀ (hw i)).mp (Finset.inf'_le (fun j ↦ (A *ᵥ w) j / w j) (Finset.mem_univ i))
  have hsum_le : m * (v ⬝ᵥ w) ≤ perronRoot A * (v ⬝ᵥ w) := by
    calc m * (v ⬝ᵥ w) = ∑ i, v i * (m * w i) := by
          simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i, v i * (A *ᵥ w) i :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hle i) (hv i).le
      _ = (v ᵥ* A) ⬝ᵥ w := dotProduct_mulVec v A w
      _ = perronRoot A * (v ⬝ᵥ w) := by rw [hvA, smul_dotProduct, smul_eq_mul]
  exact le_of_mul_le_mul_right hsum_le hvw_pos

/-- **Collatz–Wielandt upper bound**: for an irreducible real matrix `A` on a nonempty finite
index type and any strictly positive vector `w`, `perronRoot A` is at most the maximum quotient
`(A *ᵥ w) i / w i`. -/
theorem IsIrreducible.perronRoot_le_sup'_div_mulVec {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    perronRoot A ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (A *ᵥ w) i / w i) := by
  obtain ⟨v, hv, hvA⟩ := exists_pos_left_perron_vec hA
  have hvw_pos : 0 < v ⬝ᵥ w :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hv i) (hw i)) Finset.univ_nonempty
  set M := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (A *ᵥ w) i / w i)
  have hle : ∀ i, (A *ᵥ w) i ≤ M * w i := fun i ↦
    (div_le_iff₀ (hw i)).mp (Finset.le_sup' (fun j ↦ (A *ᵥ w) j / w j) (Finset.mem_univ i))
  have hsum_le : perronRoot A * (v ⬝ᵥ w) ≤ M * (v ⬝ᵥ w) := by
    calc perronRoot A * (v ⬝ᵥ w)
        = (v ᵥ* A) ⬝ᵥ w := by rw [hvA, smul_dotProduct, smul_eq_mul]
      _ = v ⬝ᵥ (A *ᵥ w) := (dotProduct_mulVec v A w).symm
      _ ≤ ∑ i, v i * (M * w i) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hle i) (hv i).le
      _ = M * (v ⬝ᵥ w) := by
          simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  exact le_of_mul_le_mul_right hsum_le hvw_pos

/-- **Collatz–Wielandt lower bound (left multiplication)**: for an irreducible real matrix `A` on
a nonempty finite index type and any strictly positive vector `w`, the minimum quotient
`(w ᵥ* A) i / w i` is at most `perronRoot A`. -/
theorem IsIrreducible.inf'_div_vecMul_le_perronRoot {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (w ᵥ* A) i / w i) ≤ perronRoot A := by
  rw [← perronRoot_transpose]
  simpa only [mulVec_transpose] using hA.transpose.inf'_div_mulVec_le_perronRoot hw

/-- **Collatz–Wielandt upper bound (left multiplication)**: for an irreducible real matrix `A` on
a nonempty finite index type and any strictly positive vector `w`, `perronRoot A` is at most the
maximum quotient `(w ᵥ* A) i / w i`. -/
theorem IsIrreducible.perronRoot_le_sup'_div_vecMul {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    perronRoot A ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (w ᵥ* A) i / w i) := by
  rw [← perronRoot_transpose]
  simpa only [mulVec_transpose] using hA.transpose.perronRoot_le_sup'_div_mulVec hw

/-- **Strict Collatz–Wielandt upper bound**: if `A` is irreducible, `w` is strictly positive, and
the quotients `(A *ᵥ w) i / w i` are not all equal, then `perronRoot A` is strictly less than
their maximum. -/
theorem IsIrreducible.perronRoot_lt_sup'_div_mulVec {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hne : ∃ i j, (A *ᵥ w) i / w i < (A *ᵥ w) j / w j) :
    perronRoot A < Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (A *ᵥ w) i / w i) := by
  obtain ⟨i, j, hij⟩ := hne
  set M := Finset.univ.sup' Finset.univ_nonempty (fun k ↦ (A *ᵥ w) k / w k)
  refine perronRoot_lt_of_forall_le_smul_of_exists_lt hA hw (c := M)
    (fun k ↦ (div_le_iff₀ (hw k)).mp
      (Finset.le_sup' (fun k ↦ (A *ᵥ w) k / w k) (Finset.mem_univ k)))
    ⟨i, (div_lt_iff₀ (hw i)).mp (hij.trans_le
      (Finset.le_sup' (fun k ↦ (A *ᵥ w) k / w k) (Finset.mem_univ j)))⟩

/-- **Strict Collatz–Wielandt lower bound**: if `A` is irreducible, `w` is strictly positive, and
the quotients `(A *ᵥ w) i / w i` are not all equal, then their minimum is strictly less than
`perronRoot A`. -/
theorem IsIrreducible.inf'_div_mulVec_lt_perronRoot {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hne : ∃ i j, (A *ᵥ w) i / w i < (A *ᵥ w) j / w j) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (A *ᵥ w) i / w i) < perronRoot A := by
  obtain ⟨i, j, hij⟩ := hne
  set m := Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (A *ᵥ w) k / w k)
  refine lt_perronRoot_of_forall_smul_le_of_exists_lt hA hw (c := m)
    (fun k ↦ (le_div_iff₀ (hw k)).mp
      (Finset.inf'_le (fun k ↦ (A *ᵥ w) k / w k) (Finset.mem_univ k)))
    ⟨j, (lt_div_iff₀ (hw j)).mp ((Finset.inf'_le (fun k ↦ (A *ᵥ w) k / w k)
      (Finset.mem_univ i)).trans_lt hij)⟩

/-- **Strict Collatz–Wielandt upper bound (left multiplication)**: if `A` is irreducible, `w` is
strictly positive, and the quotients `(w ᵥ* A) i / w i` are not all equal, then `perronRoot A` is
strictly less than their maximum. -/
theorem IsIrreducible.perronRoot_lt_sup'_div_vecMul {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hne : ∃ i j, (w ᵥ* A) i / w i < (w ᵥ* A) j / w j) :
    perronRoot A < Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (w ᵥ* A) i / w i) := by
  rw [← perronRoot_transpose]
  simpa only [mulVec_transpose] using
    hA.transpose.perronRoot_lt_sup'_div_mulVec hw (by simpa only [mulVec_transpose] using hne)

/-- **Strict Collatz–Wielandt lower bound (left multiplication)**: if `A` is irreducible, `w` is
strictly positive, and the quotients `(w ᵥ* A) i / w i` are not all equal, then their minimum is
strictly less than `perronRoot A`. -/
theorem IsIrreducible.inf'_div_vecMul_lt_perronRoot {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hne : ∃ i j, (w ᵥ* A) i / w i < (w ᵥ* A) j / w j) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (w ᵥ* A) i / w i) < perronRoot A := by
  rw [← perronRoot_transpose]
  simpa only [mulVec_transpose] using
    hA.transpose.inf'_div_mulVec_lt_perronRoot hw (by simpa only [mulVec_transpose] using hne)

/-- If `A` is irreducible and every row sum is at least `c : ℝ` with at least one row sum
strictly greater than `c`, then `c < perronRoot A`. -/
theorem IsIrreducible.lt_perronRoot_of_le_rowSum_of_exists_lt {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) {c : ℝ}
    (hle : ∀ i, c ≤ ∑ j, A i j) (hlt : ∃ i, c < ∑ j, A i j) :
    c < perronRoot A :=
  lt_perronRoot_of_forall_smul_le_of_exists_lt hA (w := 1) (fun _ ↦ one_pos)
    (fun i ↦ by simpa [mulVec, dotProduct] using hle i)
    (by simpa [mulVec, dotProduct] using hlt)

/-- If `A` is irreducible and every row sum is at most `c : ℝ` with at least one row sum
strictly less than `c`, then `perronRoot A < c`. -/
theorem IsIrreducible.perronRoot_lt_of_rowSum_le_of_exists_lt {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) {c : ℝ}
    (hle : ∀ i, ∑ j, A i j ≤ c) (hlt : ∃ i, ∑ j, A i j < c) :
    perronRoot A < c :=
  perronRoot_lt_of_forall_le_smul_of_exists_lt hA (w := 1) (fun _ ↦ one_pos)
    (fun i ↦ by simpa [mulVec, dotProduct] using hle i)
    (by simpa [mulVec, dotProduct] using hlt)

/-- If `A` is irreducible and every column sum is at least `c : ℝ` with at least one column sum
strictly greater than `c`, then `c < perronRoot A`. -/
theorem IsIrreducible.lt_perronRoot_of_le_colSum_of_exists_lt {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) {c : ℝ}
    (hle : ∀ j, c ≤ ∑ i, A i j) (hlt : ∃ j, c < ∑ i, A i j) :
    c < perronRoot A := by
  rw [← perronRoot_transpose]
  exact hA.transpose.lt_perronRoot_of_le_rowSum_of_exists_lt
    (fun j ↦ by simpa only [transpose_apply] using hle j)
    (by simpa only [transpose_apply] using hlt)

/-- If `A` is irreducible and every column sum is at most `c : ℝ` with at least one column sum
strictly less than `c`, then `perronRoot A < c`. -/
theorem IsIrreducible.perronRoot_lt_of_colSum_le_of_exists_lt {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) {c : ℝ}
    (hle : ∀ j, ∑ i, A i j ≤ c) (hlt : ∃ j, ∑ i, A i j < c) :
    perronRoot A < c := by
  rw [← perronRoot_transpose]
  exact hA.transpose.perronRoot_lt_of_rowSum_le_of_exists_lt
    (fun j ↦ by simpa only [transpose_apply] using hle j)
    (by simpa only [transpose_apply] using hlt)

end CollatzWielandt

/-! ### 3. Primitive power norm sandwich and asymptotic limit -/

section PrimitiveNormGrowth

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [Nonempty ι] in
private lemma vecMul_pow_eq_pow_smul {A : Matrix ι ι ℝ} {v : ι → ℝ} {r : ℝ}
    (h : v ᵥ* A = r • v) (t : ℕ) : v ᵥ* A ^ t = r ^ t • v := by
  rw [← mulVec_transpose, transpose_pow]
  exact pow_mulVec_eq_pow_smul (by rwa [mulVec_transpose]) t

/-- **Primitive power norm sandwich (left multiplication)**: for a primitive real matrix `A` on a
nonempty finite index type and any strictly positive vector `u`, there exists `c > 1` such that
`c⁻¹ * perronRoot A ^ t ≤ ∑ j, (u ᵥ* A ^ t) j ≤ c * perronRoot A ^ t` for every `t`. -/
theorem IsPrimitive.exists_vecMul_pow_sum_between {A : Matrix ι ι ℝ} (hA : A.IsPrimitive)
    {u : ι → ℝ} (hu : ∀ i, 0 < u i) :
    ∃ c > 1, ∀ t : ℕ,
      c⁻¹ * perronRoot A ^ t ≤ ∑ j, (u ᵥ* A ^ t) j ∧
        ∑ j, (u ᵥ* A ^ t) j ≤ c * perronRoot A ^ t := by
  obtain ⟨_, v, _, _, hv, _, _, hvA, _⟩ := exists_perronProjection_of_isPrimitive hA
  set α := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ u i / v i)
  set β := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ u i / v i)
  have hα_pos : 0 < α := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
    div_pos (hu i) (hv i)
  have hβ_pos : 0 < β := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact hα_pos.trans_le ((Finset.inf'_le (fun i ↦ u i / v i) (Finset.mem_univ i₀)).trans
      (Finset.le_sup' (fun i ↦ u i / v i) (Finset.mem_univ i₀)))
  have hα_le : α • v ≤ u := fun i ↦ by
    simpa only [Pi.smul_apply, smul_eq_mul] using
      (le_div_iff₀ (hv i)).mp (Finset.inf'_le (fun j ↦ u j / v j) (Finset.mem_univ i))
  have hle_β : u ≤ β • v := fun i ↦ by
    simpa only [Pi.smul_apply, smul_eq_mul] using
      (div_le_iff₀ (hv i)).mp (Finset.le_sup' (fun j ↦ u j / v j) (Finset.mem_univ i))
  set S : ℝ := ∑ j, v j
  have hS_pos : 0 < S := Finset.sum_pos (fun j _ ↦ hv j) Finset.univ_nonempty
  set a : ℝ := α * S
  set b : ℝ := β * S
  have ha_pos : 0 < a := mul_pos hα_pos hS_pos
  have hb_pos : 0 < b := mul_pos hβ_pos hS_pos
  set c : ℝ := max b a⁻¹ + 1
  have hc_gt_one : 1 < c := by
    have : 0 < max b a⁻¹ := lt_of_lt_of_le hb_pos (le_max_left _ _)
    linarith
  have hc_inv_le : c⁻¹ ≤ a := by
    have ha_inv_lt : a⁻¹ < c := (le_max_right b a⁻¹).trans_lt (lt_add_one _)
    exact ((inv_lt_comm₀ ha_pos (zero_lt_one.trans hc_gt_one)).mp ha_inv_lt).le
  have hb_le_c : b ≤ c := (le_max_left b a⁻¹).trans (lt_add_one _).le
  refine ⟨c, hc_gt_one, fun t ↦ ?_⟩
  have hpow_nn : ∀ i j, 0 ≤ (A ^ t) i j := pow_apply_nonneg hA.nonneg t
  have hpowT_nn : ∀ i j, 0 ≤ ((A ^ t)ᵀ) i j := fun i j ↦ hpow_nn j i
  have hlo : (α • v) ᵥ* A ^ t ≤ u ᵥ* A ^ t := by
    rw [← mulVec_transpose, ← mulVec_transpose]
    exact mulVec_mono hpowT_nn hα_le
  have hhi : u ᵥ* A ^ t ≤ (β • v) ᵥ* A ^ t := by
    rw [← mulVec_transpose, ← mulVec_transpose]
    exact mulVec_mono hpowT_nn hle_β
  have hv_pow : v ᵥ* A ^ t = perronRoot A ^ t • v := vecMul_pow_eq_pow_smul hvA t
  have hsum_lo : a * perronRoot A ^ t ≤ ∑ j, (u ᵥ* A ^ t) j := by
    calc a * perronRoot A ^ t = ∑ j, ((α • v) ᵥ* A ^ t) j := by
          rw [smul_vecMul, hv_pow, smul_smul]
          simp only [Pi.smul_apply, smul_eq_mul, a, S, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ ∑ j, (u ᵥ* A ^ t) j := Finset.sum_le_sum fun j _ ↦ hlo j
  have hsum_hi : ∑ j, (u ᵥ* A ^ t) j ≤ b * perronRoot A ^ t := by
    calc ∑ j, (u ᵥ* A ^ t) j ≤ ∑ j, ((β • v) ᵥ* A ^ t) j :=
          Finset.sum_le_sum fun j _ ↦ hhi j
      _ = b * perronRoot A ^ t := by
          rw [smul_vecMul, hv_pow, smul_smul]
          simp only [Pi.smul_apply, smul_eq_mul, b, S, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hρ_pow_nn : 0 ≤ perronRoot A ^ t := pow_nonneg (perronRoot_nonneg A) t
  exact ⟨(mul_le_mul_of_nonneg_right hc_inv_le hρ_pow_nn).trans hsum_lo,
    hsum_hi.trans (mul_le_mul_of_nonneg_right hb_le_c hρ_pow_nn)⟩

/-- **Primitive power norm sandwich (right multiplication)**: for a primitive real matrix `A` on a
nonempty finite index type and any strictly positive vector `u`, there exists `c > 1` such that
`c⁻¹ * perronRoot A ^ t ≤ ∑ i, (A ^ t *ᵥ u) i ≤ c * perronRoot A ^ t` for every `t`. -/
theorem IsPrimitive.exists_mulVec_pow_sum_between {A : Matrix ι ι ℝ} (hA : A.IsPrimitive)
    {u : ι → ℝ} (hu : ∀ i, 0 < u i) :
    ∃ c > 1, ∀ t : ℕ,
      c⁻¹ * perronRoot A ^ t ≤ ∑ i, (A ^ t *ᵥ u) i ∧
        ∑ i, (A ^ t *ᵥ u) i ≤ c * perronRoot A ^ t := by
  have hT := hA.transpose.exists_vecMul_pow_sum_between hu
  rw [perronRoot_transpose] at hT
  simpa only [← transpose_pow, ← mulVec_transpose, transpose_transpose] using hT

/-- **Explicit primitive power norm limit (left multiplication)**: for a primitive real matrix `A`
with normalized positive right and left Perron eigenvectors `r, l` (`l ⬝ᵥ r = 1`), and any
vector `u : ι → ℝ`, the sum `(perronRoot A)⁻¹ ^ t * ∑ j, (u ᵥ* A ^ t) j` converges to
`(u ⬝ᵥ r) * ∑ j, l j`. -/
theorem IsPrimitive.tendsto_inv_pow_mul_sum_vecMul_pow_eq {A : Matrix ι ι ℝ}
    (hA : A.IsPrimitive) {u r l : ι → ℝ} (hr : ∀ i, 0 < r i) (hl : ∀ i, 0 < l i)
    (hlr : l ⬝ᵥ r = 1) (hAr : A *ᵥ r = perronRoot A • r)
    (hlA : l ᵥ* A = perronRoot A • l) :
    Tendsto (fun t : ℕ ↦ (perronRoot A)⁻¹ ^ t * ∑ j, (u ᵥ* A ^ t) j) atTop
      (𝓝 ((u ⬝ᵥ r) * ∑ j, l j)) := by
  obtain ⟨hirr, hper⟩ := isPrimitive_iff_isIrreducible_and_matrixPeriod_eq_one.mp hA
  have hρ_pos : 0 < perronRoot A := perronRoot_pos_of_isIrreducible hirr
  have hmat := tendsto_inv_pow_smul_pow_of_matrixPeriod_eq_one hirr hper hρ_pos hr hl hAr hlA hlr
  have hcont : Continuous fun M : Matrix ι ι ℝ ↦ ∑ j, (u ᵥ* M) j :=
    continuous_finsetSum _ fun j _ ↦
      continuous_finsetSum _ fun i _ ↦ continuous_const.mul ((continuous_apply j).comp
        (continuous_apply i))
  have hlim :
      Tendsto (fun t : ℕ ↦ ∑ j, (u ᵥ* (((perronRoot A)⁻¹ ^ t) • A ^ t)) j) atTop
        (𝓝 (∑ j, (u ᵥ* vecMulVec r l) j)) :=
    (hcont.tendsto (vecMulVec r l)).comp hmat
  have hfun : (fun t : ℕ ↦ ∑ j, (u ᵥ* (((perronRoot A)⁻¹ ^ t) • A ^ t)) j) =
      fun t : ℕ ↦ (perronRoot A)⁻¹ ^ t * ∑ j, (u ᵥ* A ^ t) j := by
    ext t; simp only [vecMul_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  have htarget : ∑ j, (u ᵥ* vecMulVec r l) j = (u ⬝ᵥ r) * ∑ j, l j := by
    simp only [vecMul, dotProduct, vecMulVec_apply]
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    rw [← Finset.mul_sum]
  rwa [hfun, htarget] at hlim

/-- **Primitive power norm limit (left multiplication)**: for a primitive real matrix `A` on a
nonempty finite index type and any strictly positive vector `u`, the normalized power sum
`(perronRoot A)⁻¹ ^ t * ∑ j, (u ᵥ* A ^ t) j` converges to a positive limit `L > 0`. -/
theorem IsPrimitive.tendsto_inv_pow_mul_sum_vecMul_pow {A : Matrix ι ι ℝ} (hA : A.IsPrimitive)
    {u : ι → ℝ} (hu : ∀ i, 0 < u i) :
    ∃ L > 0, Tendsto (fun t : ℕ ↦ (perronRoot A)⁻¹ ^ t * ∑ j, (u ᵥ* A ^ t) j)
        atTop (𝓝 L) := by
  obtain ⟨r, l, _, hr, hl, hlr, hAr, hlA, _⟩ := exists_perronProjection_of_isPrimitive hA
  refine ⟨(u ⬝ᵥ r) * ∑ j, l j, mul_pos
    (Finset.sum_pos (fun i _ ↦ mul_pos (hu i) (hr i)) Finset.univ_nonempty)
    (Finset.sum_pos (fun j _ ↦ hl j) Finset.univ_nonempty),
    hA.tendsto_inv_pow_mul_sum_vecMul_pow_eq hr hl hlr hAr hlA⟩

/-- **Explicit primitive power norm limit (right multiplication)**: for a primitive real matrix
`A` with normalized positive right and left Perron eigenvectors `r, l` (`l ⬝ᵥ r = 1`), and
any vector `u : ι → ℝ`, the normalized sum `(perronRoot A)⁻¹ ^ t * ∑ i, (A ^ t *ᵥ u) i`
converges to `(l ⬝ᵥ u) * ∑ i, r i`. -/
theorem IsPrimitive.tendsto_inv_pow_mul_sum_mulVec_pow_eq {A : Matrix ι ι ℝ}
    (hA : A.IsPrimitive) {u r l : ι → ℝ} (hr : ∀ i, 0 < r i) (hl : ∀ i, 0 < l i)
    (hlr : l ⬝ᵥ r = 1) (hAr : A *ᵥ r = perronRoot A • r)
    (hlA : l ᵥ* A = perronRoot A • l) :
    Tendsto (fun t : ℕ ↦ (perronRoot A)⁻¹ ^ t * ∑ i, (A ^ t *ᵥ u) i) atTop
      (𝓝 ((l ⬝ᵥ u) * ∑ i, r i)) := by
  have hlAT : Aᵀ *ᵥ l = perronRoot Aᵀ • l := by
    rw [perronRoot_transpose, mulVec_transpose]; exact hlA
  have hrAT : r ᵥ* Aᵀ = perronRoot Aᵀ • r := by
    rw [perronRoot_transpose, ← mulVec_transpose]; exact hAr
  have hdot : r ⬝ᵥ l = 1 := by rwa [dotProduct_comm]
  have hlim := hA.transpose.tendsto_inv_pow_mul_sum_vecMul_pow_eq
    (u := u) (r := l) (l := r) hl hr hdot hlAT hrAT
  rw [perronRoot_transpose, dotProduct_comm u l] at hlim
  simp_rw [← transpose_pow, ← mulVec_transpose, transpose_transpose] at hlim
  exact hlim

/-- **Primitive power norm limit (right multiplication)**: for a primitive real matrix `A` on a
nonempty finite index type and any strictly positive vector `u`, the normalized power sum
`(perronRoot A)⁻¹ ^ t * ∑ i, (A ^ t *ᵥ u) i` converges to a positive limit `L > 0`. -/
theorem IsPrimitive.tendsto_inv_pow_mul_sum_mulVec_pow {A : Matrix ι ι ℝ} (hA : A.IsPrimitive)
    {u : ι → ℝ} (hu : ∀ i, 0 < u i) :
    ∃ L > 0, Tendsto (fun t : ℕ ↦ (perronRoot A)⁻¹ ^ t * ∑ i, (A ^ t *ᵥ u) i)
        atTop (𝓝 L) := by
  obtain ⟨r, l, _, hr, hl, hlr, hAr, hlA, _⟩ := exists_perronProjection_of_isPrimitive hA
  refine ⟨(l ⬝ᵥ u) * ∑ i, r i, mul_pos
    (Finset.sum_pos (fun i _ ↦ mul_pos (hl i) (hu i)) Finset.univ_nonempty)
    (Finset.sum_pos (fun i _ ↦ hr i) Finset.univ_nonempty),
    hA.tendsto_inv_pow_mul_sum_mulVec_pow_eq hr hl hlr hAr hlA⟩

end PrimitiveNormGrowth

/-! ### 4. Concrete `Fin 2` witnesses -/

section Witnesses

/-- Strictly positive primitive `2 × 2` matrix `[[1, 1], [1, 2]]`. -/
noncomputable def finTwoPrimitive : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 : ℝ), 1], ![1, 2]]

/-- Positive witness for strict Collatz–Wielandt bounds and primitive norm growth on
`finTwoPrimitive`: entrywise positivity, primitivity, strict Collatz–Wielandt bracketing
`2 < perronRoot finTwoPrimitive < 3` on `w = ![1, 1]`, global power norm sandwich, and strictly
positive scaled power sum limit. -/
theorem finTwoPrimitive_properties :
    finTwoPrimitive.IsPrimitive ∧ finTwoPrimitive.IsIrreducible ∧
      (2 : ℝ) < perronRoot finTwoPrimitive ∧ perronRoot finTwoPrimitive < 3 ∧
      (∃ c > 1, ∀ t : ℕ,
        c⁻¹ * perronRoot finTwoPrimitive ^ t ≤
            ∑ j, (![(1 : ℝ), 1] ᵥ* finTwoPrimitive ^ t) j ∧
          ∑ j, (![(1 : ℝ), 1] ᵥ* finTwoPrimitive ^ t) j ≤
            c * perronRoot finTwoPrimitive ^ t) ∧
      (∃ L > 0, Tendsto
        (fun t : ℕ ↦ (perronRoot finTwoPrimitive)⁻¹ ^ t *
          ∑ j, (![(1 : ℝ), 1] ᵥ* finTwoPrimitive ^ t) j)
        atTop (𝓝 L)) := by
  have hpos : ∀ i j : Fin 2, 0 < finTwoPrimitive i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [finTwoPrimitive]
  have hprim : finTwoPrimitive.IsPrimitive :=
    ⟨fun i j ↦ (hpos i j).le, 1, Nat.one_pos, fun i j ↦ by simpa using hpos i j⟩
  have hirr : finTwoPrimitive.IsIrreducible := hprim.isIrreducible
  let w : Fin 2 → ℝ := ![(1 : ℝ), 1]
  have hw : ∀ i : Fin 2, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hne : ∃ i j : Fin 2, (finTwoPrimitive *ᵥ w) i / w i < (finTwoPrimitive *ᵥ w) j / w j :=
    ⟨0, 1, by norm_num [w, finTwoPrimitive, mulVec, dotProduct, Fin.sum_univ_two]⟩
  have hinf : Finset.univ.inf' Finset.univ_nonempty
      (fun i ↦ (finTwoPrimitive *ᵥ w) i / w i) = 2 := by
    refine le_antisymm (Finset.inf'_le (fun i ↦ (finTwoPrimitive *ᵥ w) i / w i)
      (Finset.mem_univ (0 : Fin 2)) |>.trans_eq (by
        norm_num [w, finTwoPrimitive, mulVec, dotProduct, Fin.sum_univ_two])) ?_
    rw [Finset.le_inf'_iff]
    intro i _
    fin_cases i <;> norm_num [w, finTwoPrimitive, mulVec, dotProduct, Fin.sum_univ_two]
  have hsup : Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ (finTwoPrimitive *ᵥ w) i / w i) = 3 := by
    refine le_antisymm ?_ (le_trans (by
        norm_num [w, finTwoPrimitive, mulVec, dotProduct, Fin.sum_univ_two])
      (Finset.le_sup' (fun i ↦ (finTwoPrimitive *ᵥ w) i / w i) (Finset.mem_univ (1 : Fin 2))))
    rw [Finset.sup'_le_iff]
    intro i _
    fin_cases i <;> norm_num [w, finTwoPrimitive, mulVec, dotProduct, Fin.sum_univ_two]
  have hlt_lo : (2 : ℝ) < perronRoot finTwoPrimitive :=
    hinf ▸ hirr.inf'_div_mulVec_lt_perronRoot hw hne
  have hlt_hi : perronRoot finTwoPrimitive < 3 :=
    hsup ▸ hirr.perronRoot_lt_sup'_div_mulVec hw hne
  exact ⟨hprim, hirr, hlt_lo, hlt_hi,
    hprim.exists_vecMul_pow_sum_between hw, hprim.tendsto_inv_pow_mul_sum_vecMul_pow hw⟩

/-- Reducible diagonal `2 × 2` matrix `[[2, 0], [0, 1]]` witnessing the sharpness of
irreducibility in the strict Collatz–Wielandt inequalities. -/
noncomputable def finTwoDiagSharpness : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(2 : ℝ), 0], ![0, 1]]

/-- Sharpness witness for strict Collatz–Wielandt: `finTwoDiagSharpness` is entrywise
nonnegative and reducible, and for `w = ![1, 1]` the quotients `(A *ᵥ w) i / w i` are `2` and
`1` (so `inf' < sup'`), yet `perronRoot finTwoDiagSharpness = 2 = sup'`, showing that
irreducibility cannot be omitted from `perronRoot_lt_sup'_div_mulVec`. -/
theorem finTwoDiagSharpness_properties :
    (∀ i j : Fin 2, 0 ≤ finTwoDiagSharpness i j) ∧ ¬ finTwoDiagSharpness.IsIrreducible ∧
      Finset.univ.inf' Finset.univ_nonempty
          (fun i ↦ (finTwoDiagSharpness *ᵥ ![(1 : ℝ), 1]) i / ![(1 : ℝ), 1] i) <
        Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ (finTwoDiagSharpness *ᵥ ![(1 : ℝ), 1]) i / ![(1 : ℝ), 1] i) ∧
      perronRoot finTwoDiagSharpness =
        Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ (finTwoDiagSharpness *ᵥ ![(1 : ℝ), 1]) i / ![(1 : ℝ), 1] i) := by
  have hnn : ∀ i j : Fin 2, 0 ≤ finTwoDiagSharpness i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [finTwoDiagSharpness]
  have hdiag : finTwoDiagSharpness = diagonal ![(2 : ℝ), 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [finTwoDiagSharpness, Matrix.diagonal]
  have hpow (k : ℕ) : finTwoDiagSharpness ^ k = diagonal ![(2 : ℝ) ^ k, 1 ^ k] := by
    rw [hdiag, diagonal_pow]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  have hnot_irr : ¬ finTwoDiagSharpness.IsIrreducible := fun hirr ↦ by
    obtain ⟨k, _, hk⟩ := hirr.hasAccess 0 1
    rw [hpow] at hk
    simp [Matrix.diagonal] at hk
  let w : Fin 2 → ℝ := ![(1 : ℝ), 1]
  have hinf : Finset.univ.inf' Finset.univ_nonempty
      (fun i ↦ (finTwoDiagSharpness *ᵥ w) i / w i) = 1 := by
    refine le_antisymm (Finset.inf'_le (fun i ↦ (finTwoDiagSharpness *ᵥ w) i / w i)
      (Finset.mem_univ (1 : Fin 2)) |>.trans_eq (by
        norm_num [w, finTwoDiagSharpness, mulVec, dotProduct, Fin.sum_univ_two])) ?_
    rw [Finset.le_inf'_iff]
    intro i _
    fin_cases i <;> norm_num [w, finTwoDiagSharpness, mulVec, dotProduct, Fin.sum_univ_two]
  have hsup : Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ (finTwoDiagSharpness *ᵥ w) i / w i) = 2 := by
    refine le_antisymm ?_ (le_trans (by
        norm_num [w, finTwoDiagSharpness, mulVec, dotProduct, Fin.sum_univ_two])
      (Finset.le_sup' (fun i ↦ (finTwoDiagSharpness *ᵥ w) i / w i)
        (Finset.mem_univ (0 : Fin 2))))
    rw [Finset.sup'_le_iff]
    intro i _
    fin_cases i <;> norm_num [w, finTwoDiagSharpness, mulVec, dotProduct, Fin.sum_univ_two]
  have hρ_le : perronRoot finTwoDiagSharpness ≤ 2 := by
    refine le_of_forall_gt_imp_ge_of_dense fun M hM ↦ ?_
    have hpow_lt := perronRoot_lt_of_pow_rowSum_lt hnn Nat.one_pos (M := M) fun i ↦ by
      rw [pow_one]
      fin_cases i <;> norm_num [finTwoDiagSharpness, Fin.sum_univ_two] <;> linarith
    simpa using hpow_lt.le
  have hρ_ge : 2 ≤ perronRoot finTwoDiagSharpness := by
    let S : Set (Fin 2) := {0}
    have _ : Nonempty S := ⟨⟨0, rfl⟩⟩
    have hsub_nn : ∀ i j : S, 0 ≤ submatrixClass finTwoDiagSharpness S i j :=
      fun i j ↦ hnn i.1 j.1
    have hsub_irr : (submatrixClass finTwoDiagSharpness S).IsIrreducible := by
      rw [isIrreducible_iff_forall_hasAccess hsub_nn]
      intro i j
      obtain rfl : i = ⟨0, rfl⟩ := Subtype.ext i.2
      obtain rfl : j = ⟨0, rfl⟩ := Subtype.ext j.2
      refine ⟨1, le_rfl, ?_⟩
      rw [pow_one, submatrixClass_apply]
      norm_num [finTwoDiagSharpness]
    have hsub_eig : submatrixClass finTwoDiagSharpness S *ᵥ (fun _ : S ↦ (1 : ℝ)) =
        (2 : ℝ) • (fun _ : S ↦ (1 : ℝ)) := by
      ext i
      obtain rfl : i = ⟨0, rfl⟩ := Subtype.ext i.2
      have huniv : (Finset.univ : Finset S) = {⟨0, rfl⟩} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subtype.ext x.2
      simp only [mulVec, dotProduct, huniv, Finset.sum_singleton, submatrixClass_apply,
        Pi.smul_apply, smul_eq_mul, mul_one]
      norm_num [finTwoDiagSharpness]
    have hsub_eq : perronRoot (submatrixClass finTwoDiagSharpness S) = 2 :=
      perronRoot_eq_of_isIrreducible_mulVec hsub_irr (by norm_num) (fun _ ↦ one_pos) hsub_eig
    exact hsub_eq ▸ perronRoot_submatrixClass_le hnn S
  exact ⟨hnn, hnot_irr, by rw [hinf, hsup]; norm_num,
    by rw [hsup]; exact le_antisymm hρ_le hρ_ge⟩

end Witnesses

end Matrix
