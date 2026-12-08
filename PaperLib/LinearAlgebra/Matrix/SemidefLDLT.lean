module

public import PaperLib.NumericalAnalysis.LinearAlgebra.InPlaceLU
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Matrix.Order
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Semidefinite `LDLT` Factorization, Iterative Bordering, and Gram Orthogonal Projections

Real symmetric positive-semidefinite unit-lower-triangular `LDLT` factorization with zero-pivot
normalization, exact soundness and completeness of iterative symmetric bordering (including
singular pivots), and the associated projection matrix and orthogonal-complement Gram calculus
in real inner product spaces.

## Main declarations

* `Matrix.IsUnitLowerTriangular.submatrix`, `Matrix.IsUnitLowerTriangular.det_eq_one`,
  `Matrix.IsUnitLowerTriangular.inv`: submatrix preservation, determinant, and inversion for
  unit-lower-triangular matrices (extending `Matrix.IsUnitLowerTriangular` from `InPlaceLU`).
* `Matrix.IsSemidefLDLT`, `Matrix.IsSemidefLDLT.unique`,
  `Matrix.IsSemidefLDLT.inv_mul_mul_inv_transpose`,
  `Matrix.IsSemidefLDLT.diag_eq_zero_iff_mulVec_inv_eq_zero`,
  `Matrix.IsSemidefLDLT.rank_eq_card_ne_zero`, `Matrix.posSemidef_iff_exists_isSemidefLDLT`:
  canonical semidefinite `LDLT` factorization, uniqueness, radical/rank characterization, and
  existence.
* `Matrix.borderSymm`, `Matrix.borderLower`, `Matrix.ldltBorderRow`,
  `Matrix.inv_mulVec_apply_eq_sub_sum`, `Matrix.ldltBorderRow_apply_eq_recursive`,
  `Matrix.IsSemidefLDLT.not_posSemidef_borderSymm_of_inconsistent`,
  `Matrix.IsSemidefLDLT.not_posSemidef_borderSymm_of_first_inconsistent`,
  `Matrix.IsSemidefLDLT.not_posSemidef_borderSymm_of_pivot_neg`,
  `Matrix.IsSemidefLDLT.borderSymm_isSemidefLDLT`,
  `Matrix.IsSemidefLDLT.posSemidef_borderSymm_iff`: soundness and completeness of iterative
  `LDLT` bordering.
* `Matrix.ldltProjMatrix`, `Matrix.ldltProjMatrix_eq_sum`,
  `Matrix.IsSemidefLDLT.mul_ldltProjMatrix_mul`, `Matrix.IsSemidefLDLT.ldltProjMatrix_mul_mul`,
  `Matrix.rank_gram_eq_finrank_span`, `Matrix.IsSemidefLDLT.inner_sum_ldltProjMatrix_smul`,
  `Matrix.IsSemidefLDLT.dotProduct_vecMul_ldltProjMatrix_le`,
  `Matrix.IsSemidefLDLT.sq_inner_sub_dotProduct_le`: projection matrix, Gram orthogonal
  projection, length bound, and pairwise Cauchy–Schwarz compatibility.
* `Matrix.ldltOrthGram`, `Matrix.IsSemidefLDLT.ldltOrthGram_eq_gram_sub_proj`,
  `Matrix.IsSemidefLDLT.posSemidef_ldltOrthGram`,
  `Matrix.IsSemidefLDLT.det_submatrix_ldltOrthGram_nonneg`,
  `Matrix.IsSemidefLDLT.rank_gram_add_rank_ldltOrthGram_eq_finrank_span`,
  `Matrix.IsSemidefLDLT.rank_gram_add_rank_ldltOrthGram_le_finrank`: orthogonal-complement Gram
  matrix and rank additivity.
* `Matrix.exists_semidefLDLT_singular_witnesses`: concrete rank-1 singular `3 × 3` witnesses.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Matrix

/-! ### 1. Unit-lower-triangular matrices -/

section UnitLowerTriangular

variable {m R : Type*}

/-- Selecting rows and columns by a strictly monotone map preserves unit lower triangularity. -/
theorem IsUnitLowerTriangular.submatrix {k : Type*} [Preorder m] [Preorder k] [Zero R] [One R]
    {L : Matrix m m R} (hL : L.IsUnitLowerTriangular) {f : k → m} (hf : StrictMono f) :
    (L.submatrix f f).IsUnitLowerTriangular :=
  ⟨fun _ _ hij ↦ hL.1 (hf hij), fun i ↦ hL.2 (f i)⟩

section CommRing

variable [Fintype m] [LinearOrder m] [CommRing R] {L : Matrix m m R}

/-- The determinant of a unit-lower-triangular matrix over a commutative ring is `1`. -/
theorem IsUnitLowerTriangular.det_eq_one (hL : L.IsUnitLowerTriangular) : L.det = 1 := by
  rw [det_of_isLowerTriangular L hL.1]; exact Finset.prod_eq_one fun i _ ↦ hL.2 i

/-- The determinant of a unit-lower-triangular matrix is a unit. -/
theorem IsUnitLowerTriangular.isUnit_det (hL : L.IsUnitLowerTriangular) : IsUnit L.det :=
  hL.det_eq_one ▸ isUnit_one

/-- A unit-lower-triangular matrix over a commutative ring is a unit. -/
theorem IsUnitLowerTriangular.isUnit (hL : L.IsUnitLowerTriangular) : IsUnit L :=
  (isUnit_iff_isUnit_det L).2 hL.isUnit_det

/-- Right-inverse identity `L * L⁻¹ = 1` for a unit-lower-triangular matrix. -/
theorem IsUnitLowerTriangular.mul_inv (hL : L.IsUnitLowerTriangular) : L * L⁻¹ = 1 :=
  mul_nonsing_inv L hL.isUnit_det

/-- Left-inverse identity `L⁻¹ * L = 1` for a unit-lower-triangular matrix. -/
theorem IsUnitLowerTriangular.inv_mul (hL : L.IsUnitLowerTriangular) : L⁻¹ * L = 1 :=
  nonsing_inv_mul L hL.isUnit_det

/-- The inverse of a unit-lower-triangular matrix is unit lower triangular. -/
theorem IsUnitLowerTriangular.inv (hL : L.IsUnitLowerTriangular) : L⁻¹.IsUnitLowerTriangular := by
  let _ : Invertible L := L.invertibleOfIsUnitDet hL.isUnit_det
  have htri : L⁻¹.IsLowerTriangular := blockTriangular_inv_of_blockTriangular hL.1
  refine ⟨htri, fun i ↦ ?_⟩
  have hdiag := congrFun (congrFun hL.inv_mul i) i
  rwa [mul_apply_diag_of_isLowerTriangular htri hL.1 i, hL.2 i, mul_one, one_apply_eq] at hdiag

end CommRing

end UnitLowerTriangular

/-! ### 2. Semidefinite `LDLT` factorization, uniqueness, radical, and rank -/

section SemidefLDLT

variable {n : ℕ}

private theorem mul_diagonal_mul_apply {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ)
    (d : Fin p → ℝ) (i j : Fin p) :
    (A * diagonal d * B) i j = ∑ k : Fin p, A i k * d k * B k j := by
  rw [Matrix.mul_apply]; simp only [mul_diagonal]

private theorem inv_mul_ldlt_mul_inv_transpose {p : ℕ} {M L : Matrix (Fin p) (Fin p) ℝ}
    {d : Fin p → ℝ} (hL : L.IsUnitLowerTriangular) (hM : M = L * diagonal d * Lᵀ) :
    L⁻¹ * M * (L⁻¹)ᵀ = diagonal d := by
  have h1 : L⁻¹ * L = 1 := hL.inv_mul
  have h2 : Lᵀ * (L⁻¹)ᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
  calc
    L⁻¹ * M * (L⁻¹)ᵀ = (L⁻¹ * L) * diagonal d * (Lᵀ * (L⁻¹)ᵀ) := by
      rw [hM]; simp only [Matrix.mul_assoc]
    _ = diagonal d := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]

/-- A real matrix `M : Matrix (Fin n) (Fin n) ℝ` has canonical semidefinite `LDLT` factorization
`(L, d)` if `L` is unit lower triangular, `d` is entrywise nonnegative, strictly sub-diagonal
entries of `L` in zero-pivot columns vanish (`d j = 0 → j < i → L i j = 0`), and
`M = L * diagonal d * Lᵀ`. -/
def IsSemidefLDLT (M L : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) : Prop :=
  L.IsUnitLowerTriangular ∧ (∀ i, 0 ≤ d i) ∧
    (∀ i j, d j = 0 → j < i → L i j = 0) ∧ M = L * diagonal d * Lᵀ

theorem isSemidefLDLT_def (M L : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    M.IsSemidefLDLT L d ↔ L.IsUnitLowerTriangular ∧ (∀ i, 0 ≤ d i) ∧
      (∀ i j, d j = 0 → j < i → L i j = 0) ∧ M = L * diagonal d * Lᵀ := Iff.rfl

section BasicProps

variable {M L : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}

theorem IsSemidefLDLT.isUnitLowerTriangular (h : M.IsSemidefLDLT L d) :
    L.IsUnitLowerTriangular := h.1

theorem IsSemidefLDLT.diag_nonneg (h : M.IsSemidefLDLT L d) (i : Fin n) : 0 ≤ d i := h.2.1 i

theorem IsSemidefLDLT.apply_eq_zero_of_diag_eq_zero (h : M.IsSemidefLDLT L d) {i j : Fin n}
    (hd : d j = 0) (hji : j < i) : L i j = 0 := h.2.2.1 i j hd hji

theorem IsSemidefLDLT.eq_mul_diagonal_mul_transpose (h : M.IsSemidefLDLT L d) :
    M = L * diagonal d * Lᵀ := h.2.2.2

/-- Any matrix admitting a semidefinite `LDLT` factorization is positive semidefinite. -/
theorem IsSemidefLDLT.posSemidef (h : M.IsSemidefLDLT L d) : M.PosSemidef := by
  rw [h.eq_mul_diagonal_mul_transpose]
  simpa [conjTranspose_eq_transpose_of_trivial] using
    (PosSemidef.diagonal (fun i ↦ h.diag_nonneg i)).mul_mul_conjTranspose_same L

/-- Any matrix admitting a semidefinite `LDLT` factorization is symmetric. -/
theorem IsSemidefLDLT.isSymm (h : M.IsSemidefLDLT L d) : M.IsSymm := by
  rw [IsSymm, ← conjTranspose_eq_transpose_of_trivial]; exact h.posSemidef.isHermitian

/-- Congruence by `R := L⁻¹` diagonalizes `M`: `L⁻¹ * M * (L⁻¹)ᵀ = diagonal d`. -/
theorem IsSemidefLDLT.inv_mul_mul_inv_transpose (h : M.IsSemidefLDLT L d) :
    L⁻¹ * M * (L⁻¹)ᵀ = diagonal d :=
  inv_mul_ldlt_mul_inv_transpose h.isUnitLowerTriangular h.eq_mul_diagonal_mul_transpose

/-- The quadratic form of `M` on the `i`-th row `L⁻¹ i` of `L⁻¹` equals the `i`-th pivot `d i`. -/
theorem IsSemidefLDLT.dotProduct_mulVec_inv_row (h : M.IsSemidefLDLT L d) (i : Fin n) :
    L⁻¹ i ⬝ᵥ (M *ᵥ L⁻¹ i) = d i := by
  have hdiag := congrFun (congrFun h.inv_mul_mul_inv_transpose i) i
  simp only [Matrix.mul_apply, transpose_apply, diagonal_apply_eq] at hdiag
  rw [← hdiag]
  simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Radical characterization**: the `i`-th pivot vanishes if and only if the `i`-th row `L⁻¹ i`
lies in the null space of `M`. -/
theorem IsSemidefLDLT.diag_eq_zero_iff_mulVec_inv_eq_zero (h : M.IsSemidefLDLT L d) (i : Fin n) :
    d i = 0 ↔ M *ᵥ L⁻¹ i = 0 := by
  rw [← h.dotProduct_mulVec_inv_row i]
  simpa using h.posSemidef.dotProduct_mulVec_zero_iff (x := L⁻¹ i)

/-- **Rank characterization**: the rank of `M` equals the number of nonzero pivots in `d`. -/
theorem IsSemidefLDLT.rank_eq_card_ne_zero (h : M.IsSemidefLDLT L d) :
    M.rank = Fintype.card {i : Fin n // d i ≠ 0} := by
  have hL : IsUnit L.det := h.isUnitLowerTriangular.isUnit_det
  have hLT : IsUnit Lᵀ.det := by rwa [det_transpose]
  rw [h.eq_mul_diagonal_mul_transpose, rank_mul_eq_left_of_isUnit_det Lᵀ _ hLT,
    rank_mul_eq_right_of_isUnit_det L _ hL, rank_diagonal]

end BasicProps

private theorem mul_diagonal_mul_transpose_apply {L : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hL : L.IsUnitLowerTriangular) (i k : Fin n) :
    (L * diagonal d * Lᵀ) i k =
      L i k * d k + ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < k), L i j * d j * L k j := by
  rw [mul_diagonal_mul_apply]
  simp only [transpose_apply]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun j : Fin n ↦ j < k)]
  have hge : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j < k), L i j * d j * L k j =
      L i k * d k := by
    rw [Finset.sum_eq_single k]
    · rw [hL.apply_diag k, mul_one]
    · intro j hj hjk
      rw [hL.apply_of_lt (lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hj).2) hjk.symm),
        mul_zero]
    · exact fun hk ↦ False.elim (hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, lt_irrefl k⟩))
  rw [hge, add_comm]

/-- **Uniqueness of canonical semidefinite `LDLT` factorization**: two canonical factorizations of
the same matrix have identical unit-lower-triangular factors and pivot vectors. -/
theorem IsSemidefLDLT.unique {M L₁ L₂ : Matrix (Fin n) (Fin n) ℝ} {d₁ d₂ : Fin n → ℝ}
    (h₁ : M.IsSemidefLDLT L₁ d₁) (h₂ : M.IsSemidefLDLT L₂ d₂) : L₁ = L₂ ∧ d₁ = d₂ := by
  have hcol : ∀ m : ℕ, ∀ (hm : m < n),
      d₁ ⟨m, hm⟩ = d₂ ⟨m, hm⟩ ∧ ∀ i : Fin n, L₁ i ⟨m, hm⟩ = L₂ i ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      let k : Fin n := ⟨m, hm⟩
      have hsum (a : Fin n) :
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < k), L₁ a j * d₁ j * L₁ k j =
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < k), L₂ a j * d₂ j * L₂ k j :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hjk := ih j.1 (Finset.mem_filter.mp hj).2 j.2
          rw [hjk.1, hjk.2 a, hjk.2 k]
      have hdk : d₁ k = d₂ k := by
        have h1 := congrFun (congrFun h₁.eq_mul_diagonal_mul_transpose k) k
        have h2 := congrFun (congrFun h₂.eq_mul_diagonal_mul_transpose k) k
        rw [mul_diagonal_mul_transpose_apply h₁.isUnitLowerTriangular k k,
          h₁.isUnitLowerTriangular.apply_diag k, one_mul] at h1
        rw [mul_diagonal_mul_transpose_apply h₂.isUnitLowerTriangular k k,
          h₂.isUnitLowerTriangular.apply_diag k, one_mul] at h2
        linarith [hsum k]
      refine ⟨hdk, fun i ↦ ?_⟩
      rcases lt_trichotomy i k with hik | hik | hki
      · rw [h₁.isUnitLowerTriangular.apply_of_lt hik, h₂.isUnitLowerTriangular.apply_of_lt hik]
      · rw [hik, h₁.isUnitLowerTriangular.apply_diag k, h₂.isUnitLowerTriangular.apply_diag k]
      · by_cases hd0 : d₁ k = 0
        · rw [h₁.apply_eq_zero_of_diag_eq_zero hd0 hki,
            h₂.apply_eq_zero_of_diag_eq_zero (hdk ▸ hd0) hki]
        · have h1 := congrFun (congrFun h₁.eq_mul_diagonal_mul_transpose i) k
          have h2 := congrFun (congrFun h₂.eq_mul_diagonal_mul_transpose i) k
          rw [mul_diagonal_mul_transpose_apply h₁.isUnitLowerTriangular i k] at h1
          rw [mul_diagonal_mul_transpose_apply h₂.isUnitLowerTriangular i k, ← hdk] at h2
          exact mul_right_cancel₀ hd0 (by linarith [hsum i])
  exact ⟨Matrix.ext fun i j ↦ (hcol j.1 j.2).2 i, funext fun j ↦ (hcol j.1 j.2).1⟩

end SemidefLDLT

/-! ### 3. Iterative symmetric bordering and existence of semidefinite `LDLT` -/

section Bordering

variable {n : ℕ}

/-- Symmetric one-row/one-column border of `M₀ : Matrix (Fin n) (Fin n) ℝ` by vector `r : Fin n → ℝ`
and corner entry `a : ℝ`, producing a matrix on `Fin (n + 1)`. -/
def borderSymm (M₀ : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) (a : ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.lastCases (Fin.lastCases a r j) (fun i' ↦ Fin.lastCases (r i') (fun j' ↦ M₀ i' j') j) i

theorem borderSymm_def (M₀ : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) (a : ℝ) :
    borderSymm M₀ r a = Matrix.of fun i j ↦
      Fin.lastCases (Fin.lastCases a r j)
        (fun i' ↦ Fin.lastCases (r i') (fun j' ↦ M₀ i' j') j) i := rfl

@[simp, grind =] theorem borderSymm_castSucc_castSucc (M₀ : Matrix (Fin n) (Fin n) ℝ)
    (r : Fin n → ℝ) (a : ℝ) (i j : Fin n) :
    borderSymm M₀ r a i.castSucc j.castSucc = M₀ i j := by simp [borderSymm]

@[simp, grind =] theorem borderSymm_last_castSucc (M₀ : Matrix (Fin n) (Fin n) ℝ)
    (r : Fin n → ℝ) (a : ℝ) (j : Fin n) :
    borderSymm M₀ r a (Fin.last n) j.castSucc = r j := by simp [borderSymm]

@[simp, grind =] theorem borderSymm_castSucc_last (M₀ : Matrix (Fin n) (Fin n) ℝ)
    (r : Fin n → ℝ) (a : ℝ) (i : Fin n) :
    borderSymm M₀ r a i.castSucc (Fin.last n) = r i := by simp [borderSymm]

@[simp, grind =] theorem borderSymm_last_last (M₀ : Matrix (Fin n) (Fin n) ℝ)
    (r : Fin n → ℝ) (a : ℝ) : borderSymm M₀ r a (Fin.last n) (Fin.last n) = a := by
  simp [borderSymm]

@[simp, grind =] theorem borderSymm_submatrix_castSucc (M₀ : Matrix (Fin n) (Fin n) ℝ)
    (r : Fin n → ℝ) (a : ℝ) : (borderSymm M₀ r a).submatrix Fin.castSucc Fin.castSucc = M₀ := by
  ext i j; simp

/-- Bordering a symmetric matrix produces a symmetric matrix. -/
theorem isSymm_borderSymm {M₀ : Matrix (Fin n) (Fin n) ℝ} (hM₀ : M₀.IsSymm) (r : Fin n → ℝ)
    (a : ℝ) : (borderSymm M₀ r a).IsSymm := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
    simp [hM₀.apply]

/-- Every symmetric `(n + 1) × (n + 1)` matrix is the symmetric border of its leading `n × n`
principal submatrix. -/
theorem eq_borderSymm_of_isSymm {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : M.IsSymm) :
    M = borderSymm (M.submatrix Fin.castSucc Fin.castSucc) (fun i ↦ M (Fin.last n) i.castSucc)
      (M (Fin.last n) (Fin.last n)) := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
    simp [hM.apply]

/-- Lower unitriangular extension of `L₀ : Matrix (Fin n) (Fin n) ℝ` by bottom row `ℓ : Fin n → ℝ`,
zero right column, and bottom-right entry `1`. -/
def borderLower (L₀ : Matrix (Fin n) (Fin n) ℝ) (ℓ : Fin n → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.lastCases (Fin.lastCases 1 ℓ j) (fun i' ↦ Fin.lastCases 0 (fun j' ↦ L₀ i' j') j) i

theorem borderLower_def (L₀ : Matrix (Fin n) (Fin n) ℝ) (ℓ : Fin n → ℝ) :
    borderLower L₀ ℓ = Matrix.of fun i j ↦
      Fin.lastCases (Fin.lastCases 1 ℓ j)
        (fun i' ↦ Fin.lastCases 0 (fun j' ↦ L₀ i' j') j) i := rfl

@[simp, grind =] theorem borderLower_castSucc_castSucc (L₀ : Matrix (Fin n) (Fin n) ℝ)
    (ℓ : Fin n → ℝ) (i j : Fin n) :
    borderLower L₀ ℓ i.castSucc j.castSucc = L₀ i j := by simp [borderLower]

@[simp, grind =] theorem borderLower_last_castSucc (L₀ : Matrix (Fin n) (Fin n) ℝ)
    (ℓ : Fin n → ℝ) (j : Fin n) :
    borderLower L₀ ℓ (Fin.last n) j.castSucc = ℓ j := by simp [borderLower]

@[simp, grind =] theorem borderLower_castSucc_last (L₀ : Matrix (Fin n) (Fin n) ℝ)
    (ℓ : Fin n → ℝ) (i : Fin n) :
    borderLower L₀ ℓ i.castSucc (Fin.last n) = 0 := by simp [borderLower]

@[simp, grind =] theorem borderLower_last_last (L₀ : Matrix (Fin n) (Fin n) ℝ)
    (ℓ : Fin n → ℝ) : borderLower L₀ ℓ (Fin.last n) (Fin.last n) = 1 := by simp [borderLower]

/-- Extending a unit-lower-triangular matrix by `borderLower` preserves unit lower triangularity. -/
theorem IsUnitLowerTriangular.borderLower {L₀ : Matrix (Fin n) (Fin n) ℝ}
    (hL₀ : L₀.IsUnitLowerTriangular) (ℓ : Fin n → ℝ) :
    (Matrix.borderLower L₀ ℓ).IsUnitLowerTriangular := by
  refine ⟨fun i j hij ↦ ?_,
    fun i ↦ Fin.lastCases (by simp) (fun i' ↦ by simp [hL₀.apply_diag i']) i⟩
  revert hij
  refine Fin.lastCases (fun hlt ↦ False.elim ((Fin.le_last j).not_gt hlt)) (fun i' ↦ ?_) i
  refine Fin.lastCases (fun _ ↦ by simp) (fun j' hlt ↦ ?_) j
  simp only [borderLower_castSucc_castSucc]
  exact hL₀.apply_of_lt (Fin.castSucc_lt_castSucc_iff.mp hlt)

/-- Explicit inverse update for `borderLower`: the last row of `(borderLower L₀ ℓ)⁻¹` is
`-(ℓ ᵥ* L₀⁻¹)` on the first `n` entries and `1` at the last entry. -/
theorem IsUnitLowerTriangular.borderLower_inv {L₀ : Matrix (Fin n) (Fin n) ℝ}
    (hL₀ : L₀.IsUnitLowerTriangular) (ℓ : Fin n → ℝ) :
    (Matrix.borderLower L₀ ℓ)⁻¹ = Matrix.borderLower L₀⁻¹ (-(ℓ ᵥ* L₀⁻¹)) := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp [Matrix.mul_apply, Fin.sum_univ_castSucc]
  · simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, borderLower_last_castSucc,
      borderLower_castSucc_castSucc, borderLower_last_last, one_mul, Pi.neg_apply, neg_mul,
      Finset.sum_neg_distrib, one_apply_ne (Fin.castSucc_lt_last j').ne']
    have hcancel : (ℓ ᵥ* L₀⁻¹) ᵥ* L₀ = ℓ := by rw [vecMul_vecMul, hL₀.inv_mul, vecMul_one]
    have hj := congrFun hcancel j'
    rw [vecMul, dotProduct] at hj; linarith
  · simp [Matrix.mul_apply, Fin.sum_univ_castSucc, one_apply_ne (Fin.castSucc_lt_last i').ne]
  · simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, borderLower_castSucc_castSucc,
      borderLower_castSucc_last, zero_mul, add_zero]
    simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castSucc_inj] using
      congrFun (congrFun hL₀.inv_mul i') j'

/-- The new sub-diagonal row `ℓ : Fin n → ℝ` appended to `L₀` when bordering by `r`, defined by
`ℓ j = 0` when `d₀ j = 0` and `ℓ j = (L₀⁻¹ *ᵥ r) j / d₀ j` otherwise. -/
noncomputable def ldltBorderRow (L₀ : Matrix (Fin n) (Fin n) ℝ) (d₀ : Fin n → ℝ) (r : Fin n → ℝ) :
    Fin n → ℝ :=
  fun j ↦ if d₀ j = 0 then 0 else (L₀⁻¹ *ᵥ r) j / d₀ j

theorem ldltBorderRow_def (L₀ : Matrix (Fin n) (Fin n) ℝ) (d₀ : Fin n → ℝ) (r : Fin n → ℝ) :
    ldltBorderRow L₀ d₀ r = fun j ↦ if d₀ j = 0 then 0 else (L₀⁻¹ *ᵥ r) j / d₀ j := rfl

@[simp, grind =] theorem ldltBorderRow_apply (L₀ : Matrix (Fin n) (Fin n) ℝ) (d₀ : Fin n → ℝ)
    (r : Fin n → ℝ) (j : Fin n) :
    ldltBorderRow L₀ d₀ r j = if d₀ j = 0 then 0 else (L₀⁻¹ *ᵥ r) j / d₀ j := rfl

theorem ldltBorderRow_mul_diag_eq (L₀ : Matrix (Fin n) (Fin n) ℝ) (d₀ : Fin n → ℝ) (r : Fin n → ℝ)
    {j : Fin n} (hj : d₀ j = 0 → (L₀⁻¹ *ᵥ r) j = 0) :
    ldltBorderRow L₀ d₀ r j * d₀ j = (L₀⁻¹ *ᵥ r) j := by
  by_cases hd : d₀ j = 0
  · simp [ldltBorderRow, hd, hj hd]
  · simp [ldltBorderRow, hd, div_mul_cancel₀ _ hd]

/-- Forward-substitution identity: whenever zero-pivot consistency holds for all `j < i`,
`(L₀⁻¹ *ᵥ r) i` equals the recursive residual
`r i - ∑ j < i, ldltBorderRow L₀ d₀ r j * L₀ i j * d₀ j`. -/
theorem inv_mulVec_apply_eq_sub_sum {L₀ : Matrix (Fin n) (Fin n) ℝ}
    (hL₀ : L₀.IsUnitLowerTriangular) (d₀ : Fin n → ℝ) (r : Fin n → ℝ) {i : Fin n}
    (hprev : ∀ j : Fin n, j < i → d₀ j = 0 → (L₀⁻¹ *ᵥ r) j = 0) :
    (L₀⁻¹ *ᵥ r) i =
      r i - ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i),
        ldltBorderRow L₀ d₀ r j * L₀ i j * d₀ j := by
  have hLr : L₀ *ᵥ (L₀⁻¹ *ᵥ r) = r := by rw [mulVec_mulVec, hL₀.mul_inv, one_mulVec]
  have hri : r i = ∑ j : Fin n, L₀ i j * (L₀⁻¹ *ᵥ r) j := by
    simpa [mulVec, dotProduct] using (congrFun hLr i).symm
  rw [hri, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun j : Fin n ↦ j < i)]
  have hge : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j < i), L₀ i j * (L₀⁻¹ *ᵥ r) j =
      (L₀⁻¹ *ᵥ r) i := by
    rw [Finset.sum_eq_single i]
    · rw [hL₀.apply_diag i, one_mul]
    · intro j hj hji
      rw [hL₀.apply_of_lt (lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hj).2) hji.symm),
        zero_mul]
    · exact fun hi ↦ False.elim (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_irrefl i⟩))
  have hlt : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), L₀ i j * (L₀⁻¹ *ᵥ r) j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i),
        ldltBorderRow L₀ d₀ r j * L₀ i j * d₀ j :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [← ldltBorderRow_mul_diag_eq L₀ d₀ r (hprev j (Finset.mem_filter.mp hj).2)]; ring
  rw [hge, hlt]; ring

/-- Recursive evaluation formula for `ldltBorderRow`: whenever zero-pivot consistency holds for all
`j < i`, `ldltBorderRow L₀ d₀ r i` is computed from the strictly earlier entries `j < i`. -/
theorem ldltBorderRow_apply_eq_recursive {L₀ : Matrix (Fin n) (Fin n) ℝ}
    (hL₀ : L₀.IsUnitLowerTriangular) (d₀ : Fin n → ℝ) (r : Fin n → ℝ) {i : Fin n}
    (hprev : ∀ j : Fin n, j < i → d₀ j = 0 → (L₀⁻¹ *ᵥ r) j = 0) :
    ldltBorderRow L₀ d₀ r i =
      if d₀ i = 0 then 0
      else (r i - ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i),
        ldltBorderRow L₀ d₀ r j * L₀ i j * d₀ j) / d₀ i := by
  rw [ldltBorderRow_apply, inv_mulVec_apply_eq_sub_sum hL₀ d₀ r hprev]

section BorderStep

variable {M₀ L₀ : Matrix (Fin n) (Fin n) ℝ} {d₀ : Fin n → ℝ}

/-- **Soundness of the zero-pivot consistency check**: if some zero pivot `d₀ i = 0` has nonzero
transformed border coordinate `(L₀⁻¹ *ᵥ r) i ≠ 0`, then `borderSymm M₀ r a` is not positive
semidefinite (for any corner entry `a`). -/
theorem IsSemidefLDLT.not_posSemidef_borderSymm_of_inconsistent (h₀ : M₀.IsSemidefLDLT L₀ d₀)
    {r : Fin n → ℝ} {a : ℝ} (hfail : ∃ i : Fin n, d₀ i = 0 ∧ (L₀⁻¹ *ᵥ r) i ≠ 0) :
    ¬ (borderSymm M₀ r a).PosSemidef := by
  intro hM
  obtain ⟨i, hdi, hri⟩ := hfail
  have hker : M₀ *ᵥ L₀⁻¹ i = 0 := (h₀.diag_eq_zero_iff_mulVec_inv_eq_zero i).mp hdi
  let z : Fin (n + 1) → ℝ := Fin.snoc (L₀⁻¹ i) 0
  have hquad : star z ⬝ᵥ (borderSymm M₀ r a *ᵥ z) = 0 := by
    have hmul : ∀ j : Fin n, (borderSymm M₀ r a *ᵥ z) j.castSucc = 0 := fun j ↦ by
      simp only [mulVec, dotProduct, Fin.sum_univ_castSucc, borderSymm_castSucc_castSucc,
        borderSymm_castSucc_last, z, Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero]
      simpa [mulVec, dotProduct] using congrFun hker j
    simp [dotProduct, Fin.sum_univ_castSucc, hmul, z]
  have hlast := congrFun (hM.dotProduct_mulVec_zero_iff.mp hquad) (Fin.last n)
  simp only [mulVec, dotProduct, Fin.sum_univ_castSucc, borderSymm_last_castSucc,
    borderSymm_last_last, z, Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero,
    Pi.zero_apply] at hlast
  exact hri (by simpa [mulVec, dotProduct, mul_comm] using hlast)

/-- **Recursive first-failure soundness**: if `d₀ i = 0`, zero-pivot consistency holds for all
`j < i`, and `r i ≠ ∑ j < i, ldltBorderRow L₀ d₀ r j * L₀ i j * d₀ j`, then `borderSymm M₀ r a`
is not positive semidefinite. -/
theorem IsSemidefLDLT.not_posSemidef_borderSymm_of_first_inconsistent
    (h₀ : M₀.IsSemidefLDLT L₀ d₀) {r : Fin n → ℝ} {a : ℝ} {i : Fin n} (hdi : d₀ i = 0)
    (hprev : ∀ j : Fin n, j < i → d₀ j = 0 → (L₀⁻¹ *ᵥ r) j = 0)
    (hne : r i ≠ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i),
      ldltBorderRow L₀ d₀ r j * L₀ i j * d₀ j) :
    ¬ (borderSymm M₀ r a).PosSemidef := by
  refine h₀.not_posSemidef_borderSymm_of_inconsistent ⟨i, hdi, ?_⟩
  rw [inv_mulVec_apply_eq_sub_sum h₀.isUnitLowerTriangular d₀ r hprev]
  exact sub_ne_zero.mpr hne

/-- Under zero-pivot consistency, `borderSymm M₀ r a` factors identically as
`borderLower L₀ ℓ * diagonal (Fin.snoc d₀ d_new) * (borderLower L₀ ℓ)ᵀ` regardless of the sign
of `d_new := a - ∑ j, (ℓ j) ^ 2 * d₀ j`. -/
theorem IsSemidefLDLT.borderSymm_eq_mul_diagonal_mul_transpose (h₀ : M₀.IsSemidefLDLT L₀ d₀)
    {r : Fin n → ℝ} (a : ℝ) (hcons : ∀ i : Fin n, d₀ i = 0 → (L₀⁻¹ *ᵥ r) i = 0) :
    borderSymm M₀ r a =
      borderLower L₀ (ldltBorderRow L₀ d₀ r) *
        diagonal (Fin.snoc d₀ (a - ∑ j : Fin n, (ldltBorderRow L₀ d₀ r j) ^ 2 * d₀ j)) *
        (borderLower L₀ (ldltBorderRow L₀ d₀ r))ᵀ := by
  let ℓ := ldltBorderRow L₀ d₀ r
  have hℓd : ∀ j : Fin n, ℓ j * d₀ j = (L₀⁻¹ *ᵥ r) j :=
    fun j ↦ ldltBorderRow_mul_diag_eq L₀ d₀ r (hcons j)
  have hLr : L₀ *ᵥ (L₀⁻¹ *ᵥ r) = r := by
    rw [mulVec_mulVec, h₀.isUnitLowerTriangular.mul_inv, one_mulVec]
  ext i j
  rw [mul_diagonal_mul_apply]
  simp only [transpose_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp only [borderSymm_last_last, borderLower_last_castSucc, borderLower_last_last,
      one_mul, mul_one]
    have hsq : ∑ x : Fin n, ℓ x * d₀ x * ℓ x = ∑ x : Fin n, (ℓ x) ^ 2 * d₀ x :=
      Finset.sum_congr rfl fun x _ ↦ by ring
    change a = (∑ x : Fin n, ℓ x * d₀ x * ℓ x) + (a - ∑ x : Fin n, (ℓ x) ^ 2 * d₀ x); linarith
  · simp only [borderSymm_last_castSucc, borderLower_last_castSucc, borderLower_castSucc_castSucc,
      borderLower_last_last, borderLower_castSucc_last, mul_zero, add_zero]
    have hj := congrFun hLr j'; rw [mulVec, dotProduct] at hj; rw [← hj]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [← hℓd x]; ring
  · simp only [borderSymm_castSucc_last, borderLower_castSucc_castSucc, borderLower_last_castSucc,
      borderLower_castSucc_last, borderLower_last_last, zero_mul, add_zero]
    have hi := congrFun hLr i'; rw [mulVec, dotProduct] at hi; rw [← hi]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [← hℓd x]; ring
  · simp only [borderSymm_castSucc_castSucc, borderLower_castSucc_castSucc,
      borderLower_castSucc_last, zero_mul, add_zero]
    have hij := congrFun (congrFun h₀.eq_mul_diagonal_mul_transpose i') j'
    rwa [mul_diagonal_mul_apply] at hij

/-- **Soundness of the negative-pivot check**: under zero-pivot consistency, if the new Schur pivot
`a - ∑ j, (ldltBorderRow L₀ d₀ r j) ^ 2 * d₀ j` is negative, then `borderSymm M₀ r a` is not
positive semidefinite. -/
theorem IsSemidefLDLT.not_posSemidef_borderSymm_of_pivot_neg (h₀ : M₀.IsSemidefLDLT L₀ d₀)
    {r : Fin n → ℝ} {a : ℝ} (hcons : ∀ i : Fin n, d₀ i = 0 → (L₀⁻¹ *ᵥ r) i = 0)
    (hneg : a - ∑ j : Fin n, (ldltBorderRow L₀ d₀ r j) ^ 2 * d₀ j < 0) :
    ¬ (borderSymm M₀ r a).PosSemidef := by
  intro hM
  let L := borderLower L₀ (ldltBorderRow L₀ d₀ r)
  let d : Fin (n + 1) → ℝ :=
    Fin.snoc d₀ (a - ∑ j : Fin n, (ldltBorderRow L₀ d₀ r j) ^ 2 * d₀ j)
  have hdiag : L⁻¹ * borderSymm M₀ r a * (L⁻¹)ᵀ = diagonal d :=
    inv_mul_ldlt_mul_inv_transpose (h₀.isUnitLowerTriangular.borderLower _)
      (h₀.borderSymm_eq_mul_diagonal_mul_transpose a hcons)
  have hDpsd : (diagonal d).PosSemidef := by
    rw [← hdiag]
    simpa [conjTranspose_eq_transpose_of_trivial] using hM.mul_mul_conjTranspose_same L⁻¹
  have hnn : 0 ≤ d (Fin.last n) := (posSemidef_diagonal_iff.mp hDpsd) (Fin.last n)
  simp only [d, Fin.snoc_last] at hnn; linarith

/-- **Completeness of the iterative bordering step**: under zero-pivot consistency and nonnegative
Schur pivot `0 ≤ a - ∑ j, (ldltBorderRow L₀ d₀ r j) ^ 2 * d₀ j`, extending `(L₀, d₀)` by
`borderLower` and `Fin.snoc` yields a canonical semidefinite `LDLT` factorization of
`borderSymm M₀ r a`. -/
theorem IsSemidefLDLT.borderSymm_isSemidefLDLT (h₀ : M₀.IsSemidefLDLT L₀ d₀)
    {r : Fin n → ℝ} {a : ℝ} (hcons : ∀ i : Fin n, d₀ i = 0 → (L₀⁻¹ *ᵥ r) i = 0)
    (hnonneg : 0 ≤ a - ∑ j : Fin n, (ldltBorderRow L₀ d₀ r j) ^ 2 * d₀ j) :
    (borderSymm M₀ r a).IsSemidefLDLT (borderLower L₀ (ldltBorderRow L₀ d₀ r))
      (Fin.snoc d₀ (a - ∑ j : Fin n, (ldltBorderRow L₀ d₀ r j) ^ 2 * d₀ j)) := by
  refine ⟨h₀.isUnitLowerTriangular.borderLower _,
    fun i ↦ Fin.lastCases (by simpa using hnonneg) (fun i' ↦ by simpa using h₀.diag_nonneg i') i,
    fun i j hd hji ↦ ?_, h₀.borderSymm_eq_mul_diagonal_mul_transpose a hcons⟩
  revert hd hji
  refine Fin.lastCases (fun _ hlt ↦ False.elim ((Fin.le_last i).not_gt hlt)) (fun j' ↦ ?_) j
  refine Fin.lastCases (fun hdj _ ↦ ?_) (fun i' hdj hlt ↦ ?_) i
  · simp only [Fin.snoc_castSucc] at hdj
    simp [borderLower_last_castSucc, ldltBorderRow_apply, hdj]
  · simp only [Fin.snoc_castSucc] at hdj; simp only [borderLower_castSucc_castSucc]
    exact h₀.apply_eq_zero_of_diag_eq_zero hdj (Fin.castSucc_lt_castSucc_iff.mp hlt)

/-- **Exact characterization of positive semidefiniteness of a symmetric border**:
`borderSymm M₀ r a` is positive semidefinite if and only if zero-pivot consistency holds and the
new Schur pivot is nonnegative. -/
theorem IsSemidefLDLT.posSemidef_borderSymm_iff (h₀ : M₀.IsSemidefLDLT L₀ d₀) (r : Fin n → ℝ)
    (a : ℝ) :
    (borderSymm M₀ r a).PosSemidef ↔
      (∀ i : Fin n, d₀ i = 0 → (L₀⁻¹ *ᵥ r) i = 0) ∧
        0 ≤ a - ∑ j : Fin n, (ldltBorderRow L₀ d₀ r j) ^ 2 * d₀ j := by
  refine ⟨fun hM ↦ ?_, fun ⟨hc, hn⟩ ↦ (h₀.borderSymm_isSemidefLDLT hc hn).posSemidef⟩
  have hcons : ∀ i : Fin n, d₀ i = 0 → (L₀⁻¹ *ᵥ r) i = 0 := fun i hdi ↦ by
    by_contra hne; exact h₀.not_posSemidef_borderSymm_of_inconsistent ⟨i, hdi, hne⟩ hM
  refine ⟨hcons, by_contra fun hlt ↦ h₀.not_posSemidef_borderSymm_of_pivot_neg hcons
    (not_le.mp hlt) hM⟩

end BorderStep

/-- **Existence and characterization of semidefinite `LDLT` factorization**: a real `n × n` matrix
is positive semidefinite if and only if it admits a canonical semidefinite `LDLT` factorization. -/
theorem posSemidef_iff_exists_isSemidefLDLT {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M.PosSemidef ↔ ∃ L d, M.IsSemidefLDLT L d := by
  refine ⟨?_, fun ⟨L, d, h⟩ ↦ h.posSemidef⟩
  induction n with
  | zero =>
    intro _
    exact ⟨1, Fin.elim0, isUnitLowerTriangular_one, fun i ↦ i.elim0, fun i _ ↦ i.elim0,
      Matrix.ext fun i ↦ i.elim0⟩
  | succ m ih =>
    intro hM
    have hsymm : M.IsSymm := by
      rw [IsSymm, ← conjTranspose_eq_transpose_of_trivial]; exact hM.isHermitian
    let M₀ : Matrix (Fin m) (Fin m) ℝ := M.submatrix Fin.castSucc Fin.castSucc
    let r : Fin m → ℝ := fun i ↦ M (Fin.last m) i.castSucc
    let a : ℝ := M (Fin.last m) (Fin.last m)
    have hMeq : M = borderSymm M₀ r a := eq_borderSymm_of_isSymm hsymm
    obtain ⟨L₀, d₀, h₀⟩ := ih M₀ (hM.submatrix Fin.castSucc)
    obtain ⟨hcons, hnonneg⟩ := (h₀.posSemidef_borderSymm_iff r a).mp (hMeq ▸ hM)
    exact ⟨borderLower L₀ (ldltBorderRow L₀ d₀ r),
      Fin.snoc d₀ (a - ∑ j : Fin m, (ldltBorderRow L₀ d₀ r j) ^ 2 * d₀ j),
      hMeq ▸ h₀.borderSymm_isSemidefLDLT hcons hnonneg⟩

end Bordering

/-! ### 4. Projection matrix, Gram orthogonal projection, Cauchy–Schwarz, and orthogonal Gram -/

section ProjMatrix

variable {n : ℕ}

/-- The symmetric `LDLT` projection / generalized-inverse matrix
`P = (L⁻¹)ᵀ * diagonal d⁺ * L⁻¹`, where `d⁺ i = 0` if `d i = 0` and `(d i)⁻¹` otherwise. -/
noncomputable def ldltProjMatrix (L : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (L⁻¹)ᵀ * diagonal (fun i ↦ if d i = 0 then 0 else (d i)⁻¹) * L⁻¹

theorem ldltProjMatrix_def (L : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    ldltProjMatrix L d = (L⁻¹)ᵀ * diagonal (fun i ↦ if d i = 0 then 0 else (d i)⁻¹) * L⁻¹ := rfl

theorem ldltProjMatrix_apply (L : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (a b : Fin n) :
    ldltProjMatrix L d a b =
      ∑ i : Fin n, (if d i = 0 then 0 else (d i)⁻¹) * L⁻¹ i a * L⁻¹ i b := by
  rw [ldltProjMatrix_def, mul_diagonal_mul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [transpose_apply]; ring

/-- Rank-one sum representation of `Matrix.ldltProjMatrix`:
`ldltProjMatrix L d = ∑ i with d i ≠ 0, (d i)⁻¹ • vecMulVec (L⁻¹ i) (L⁻¹ i)`. -/
theorem ldltProjMatrix_eq_sum (L : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    ldltProjMatrix L d =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ d i ≠ 0),
        (d i)⁻¹ • vecMulVec (L⁻¹ i) (L⁻¹ i) := by
  ext a b
  rw [ldltProjMatrix_apply, Matrix.sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hd : d i = 0 <;> simp [hd, vecMulVec_apply, mul_assoc]

@[simp, grind =] theorem transpose_ldltProjMatrix (L : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    (ldltProjMatrix L d)ᵀ = ldltProjMatrix L d := by
  simp [ldltProjMatrix, transpose_mul, Matrix.mul_assoc]

/-- Whenever `d` is entrywise nonnegative, `ldltProjMatrix L d` is positive semidefinite. -/
theorem posSemidef_ldltProjMatrix (L : Matrix (Fin n) (Fin n) ℝ) {d : Fin n → ℝ}
    (hd : ∀ i, 0 ≤ d i) : (ldltProjMatrix L d).PosSemidef := by
  have hdiag : (diagonal (fun i : Fin n ↦ if d i = 0 then 0 else (d i)⁻¹)).PosSemidef :=
    PosSemidef.diagonal fun i ↦ by split_ifs with h0; exacts [le_rfl, inv_nonneg.mpr (hd i)]
  simpa [ldltProjMatrix, conjTranspose_eq_transpose_of_trivial] using
    hdiag.conjTranspose_mul_mul_same L⁻¹

section GenInv

variable {M L : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}

private theorem IsSemidefLDLT.ldltProjMatrix_mul_eq (h : M.IsSemidefLDLT L d) :
    ldltProjMatrix L d * M = (L⁻¹)ᵀ * diagonal (fun i ↦ if d i = 0 then 0 else (1 : ℝ)) * Lᵀ := by
  have h1 : L⁻¹ * L = 1 := h.isUnitLowerTriangular.inv_mul
  have hd : diagonal (fun i ↦ if d i = 0 then 0 else (d i)⁻¹) * diagonal d =
      diagonal (fun i ↦ if d i = 0 then 0 else (1 : ℝ)) := by
    rw [diagonal_mul_diagonal]; congr 1; funext i; by_cases h0 : d i = 0 <;> simp [h0]
  calc
    ldltProjMatrix L d * M
        = (L⁻¹)ᵀ * (diagonal (fun i ↦ if d i = 0 then 0 else (d i)⁻¹) * (L⁻¹ * L) * diagonal d) *
            Lᵀ := by
          rw [ldltProjMatrix_def, h.eq_mul_diagonal_mul_transpose]; simp only [Matrix.mul_assoc]
    _ = (L⁻¹)ᵀ * diagonal (fun i ↦ if d i = 0 then 0 else (1 : ℝ)) * Lᵀ := by
          rw [h1, Matrix.mul_one, hd]

/-- Generalized-inverse identity `M * P * M = M` for `P = ldltProjMatrix L d`. -/
theorem IsSemidefLDLT.mul_ldltProjMatrix_mul (h : M.IsSemidefLDLT L d) :
    M * ldltProjMatrix L d * M = M := by
  have h2 : Lᵀ * (L⁻¹)ᵀ = 1 := by
    rw [← transpose_mul, h.isUnitLowerTriangular.inv_mul, transpose_one]
  have hd : diagonal d * diagonal (fun i ↦ if d i = 0 then 0 else (1 : ℝ)) = diagonal d := by
    rw [diagonal_mul_diagonal]; congr 1; funext i; by_cases h0 : d i = 0 <;> simp [h0]
  calc
    M * ldltProjMatrix L d * M = M * (ldltProjMatrix L d * M) := Matrix.mul_assoc ..
    _ = L * (diagonal d * (Lᵀ * (L⁻¹)ᵀ) * diagonal (fun i ↦ if d i = 0 then 0 else (1 : ℝ))) *
          Lᵀ := by
          rw [h.ldltProjMatrix_mul_eq, h.eq_mul_diagonal_mul_transpose]
          simp only [Matrix.mul_assoc]
    _ = M := by rw [h2, Matrix.mul_one, hd, ← h.eq_mul_diagonal_mul_transpose]

/-- Reflexive generalized-inverse identity `P * M * P = P` for `P = ldltProjMatrix L d`. -/
theorem IsSemidefLDLT.ldltProjMatrix_mul_mul (h : M.IsSemidefLDLT L d) :
    ldltProjMatrix L d * M * ldltProjMatrix L d = ldltProjMatrix L d := by
  have h2 : Lᵀ * (L⁻¹)ᵀ = 1 := by
    rw [← transpose_mul, h.isUnitLowerTriangular.inv_mul, transpose_one]
  have hd : diagonal (fun i ↦ if d i = 0 then 0 else (1 : ℝ)) *
      diagonal (fun i ↦ if d i = 0 then 0 else (d i)⁻¹) =
      diagonal (fun i ↦ if d i = 0 then 0 else (d i)⁻¹) := by
    rw [diagonal_mul_diagonal]; congr 1; funext i; by_cases h0 : d i = 0 <;> simp [h0]
  calc
    ldltProjMatrix L d * M * ldltProjMatrix L d
        = (L⁻¹)ᵀ * (diagonal (fun i ↦ if d i = 0 then 0 else (1 : ℝ)) * (Lᵀ * (L⁻¹)ᵀ) *
            diagonal (fun i ↦ if d i = 0 then 0 else (d i)⁻¹)) * L⁻¹ := by
          rw [h.ldltProjMatrix_mul_eq, ldltProjMatrix_def]; simp only [Matrix.mul_assoc]
    _ = ldltProjMatrix L d := by rw [h2, Matrix.mul_one, hd, ldltProjMatrix_def]

/-- For any vector `r` orthogonal to the zero-pivot rows of `L⁻¹`, `p := r ᵥ* ldltProjMatrix L d`
solves the row linear system `p ᵥ* M = r`. -/
theorem IsSemidefLDLT.vecMul_ldltProjMatrix_mul (h : M.IsSemidefLDLT L d) {r : Fin n → ℝ}
    (hcons : ∀ i : Fin n, d i = 0 → r ⬝ᵥ L⁻¹ i = 0) :
    (r ᵥ* ldltProjMatrix L d) ᵥ* M = r := by
  have h2 : (L⁻¹)ᵀ * Lᵀ = 1 := by
    rw [← transpose_mul, h.isUnitLowerTriangular.mul_inv, transpose_one]
  rw [vecMul_vecMul, h.ldltProjMatrix_mul_eq, ← vecMul_vecMul, ← vecMul_vecMul]
  have hfix : (r ᵥ* (L⁻¹)ᵀ) ᵥ* diagonal (fun i ↦ if d i = 0 then 0 else (1 : ℝ)) =
      r ᵥ* (L⁻¹)ᵀ := by
    funext i; simp only [vecMul_diagonal]
    by_cases h0 : d i = 0
    · simp [h0, show (r ᵥ* (L⁻¹)ᵀ) i = 0 by simpa [vecMul, dotProduct] using hcons i h0]
    · simp [h0]
  rw [hfix, vecMul_vecMul, h2, vecMul_one]

/-- Column form: `M *ᵥ (r ᵥ* ldltProjMatrix L d) = r`. -/
theorem IsSemidefLDLT.mulVec_vecMul_ldltProjMatrix (h : M.IsSemidefLDLT L d) {r : Fin n → ℝ}
    (hcons : ∀ i : Fin n, d i = 0 → r ⬝ᵥ L⁻¹ i = 0) :
    M *ᵥ (r ᵥ* ldltProjMatrix L d) = r := by
  rw [← h.isSymm.eq, ← vecMul_transpose, transpose_transpose]
  exact h.vecMul_ldltProjMatrix_mul hcons

end GenInv

/-- The Schur-pivot decrement `∑ j, (ldltBorderRow L d r j) ^ 2 * d j` equals the projection
quadratic form `r ⬝ᵥ (r ᵥ* ldltProjMatrix L d)`. -/
theorem sum_sq_ldltBorderRow_mul_eq_dotProduct_vecMul_ldltProjMatrix
    (L : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (r : Fin n → ℝ) :
    ∑ j : Fin n, (ldltBorderRow L d r j) ^ 2 * d j = r ⬝ᵥ (r ᵥ* ldltProjMatrix L d) := by
  have hrhs : r ⬝ᵥ (r ᵥ* ldltProjMatrix L d) =
      ∑ z : Fin n, (if d z = 0 then 0 else (d z)⁻¹) * ((L⁻¹ *ᵥ r) z) ^ 2 := by
    simp only [dotProduct, vecMul, ldltProjMatrix_apply, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [mulVec, dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrhs]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h0 : d j = 0
  · simp [ldltBorderRow, h0]
  · simp only [ldltBorderRow, h0, ↓reduceIte]; field_simp [h0]

end ProjMatrix

section InnerProductProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Rank of a real Gram matrix**: for any finite family `v : ι → E` in a real inner product space,
`(gram ℝ v).rank` equals the dimension of `Submodule.span ℝ (Set.range v)`. -/
theorem rank_gram_eq_finrank_span {ι : Type*} [Fintype ι] (v : ι → E) :
    (gram ℝ v).rank = Module.finrank ℝ (Submodule.span ℝ (Set.range v)) := by
  let T : (ι → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ v
  have hker : LinearMap.ker (gram ℝ v).mulVecLin = LinearMap.ker T := by
    ext x
    simp only [LinearMap.mem_ker, mulVecLin_apply, T, Fintype.linearCombination_apply]
    rw [← (posSemidef_gram ℝ v).dotProduct_mulVec_zero_iff, star_dotProduct_gram_mulVec,
      inner_self_eq_zero]
  have h1 := LinearMap.finrank_range_add_finrank_ker (gram ℝ v).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker T
  rw [hker] at h1; rw [Fintype.range_linearCombination ℝ v] at h2
  change Module.finrank ℝ (LinearMap.range (gram ℝ v).mulVecLin) =
    Module.finrank ℝ (Submodule.span ℝ (Set.range v))
  linarith

variable {n : ℕ} {t : Fin n → E} {L : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}

/-- Every zero-pivot row `L⁻¹ i` of an `LDLT` factorization of `gram ℝ t` gives a linear dependence
`∑ j, L⁻¹ i j • t j = 0`. -/
theorem IsSemidefLDLT.sum_inv_smul_eq_zero (h : (gram ℝ t).IsSemidefLDLT L d) {i : Fin n}
    (hdi : d i = 0) : ∑ j : Fin n, L⁻¹ i j • t j = 0 := by
  rw [← inner_self_eq_zero (𝕜 := ℝ)]
  simpa [h.dotProduct_mulVec_inv_row i, hdi] using
    (star_dotProduct_gram_mulVec (𝕜 := ℝ) t (L⁻¹ i) (L⁻¹ i)).symm

/-- For any vector `u : E`, its inner-product vector `r j = ⟪u, t j⟫_ℝ` is orthogonal to every
zero-pivot row `L⁻¹ i`. -/
theorem IsSemidefLDLT.inner_dotProduct_inv_eq_zero (h : (gram ℝ t).IsSemidefLDLT L d) (u : E)
    {i : Fin n} (hdi : d i = 0) : (fun j ↦ ⟪u, t j⟫_ℝ) ⬝ᵥ L⁻¹ i = 0 := by
  have hlin : (fun j ↦ ⟪u, t j⟫_ℝ) ⬝ᵥ L⁻¹ i = ⟪u, ∑ j : Fin n, L⁻¹ i j • t j⟫_ℝ := by
    simp only [dotProduct, inner_sum, inner_smul_right, mul_comm]
  rw [hlin, h.sum_inv_smul_eq_zero hdi, inner_zero_right]

/-- The projected coefficient vector `p = r ᵥ* ldltProjMatrix L d` solves `p ᵥ* gram ℝ t = r`. -/
theorem IsSemidefLDLT.vecMul_ldltProjMatrix_mul_gram (h : (gram ℝ t).IsSemidefLDLT L d) (u : E) :
    ((fun j ↦ ⟪u, t j⟫_ℝ) ᵥ* ldltProjMatrix L d) ᵥ* gram ℝ t = fun j ↦ ⟪u, t j⟫_ℝ :=
  h.vecMul_ldltProjMatrix_mul fun _ hdi ↦ h.inner_dotProduct_inv_eq_zero u hdi

/-- Column form: `gram ℝ t *ᵥ (r ᵥ* ldltProjMatrix L d) = r`. -/
theorem IsSemidefLDLT.gram_mulVec_vecMul_ldltProjMatrix (h : (gram ℝ t).IsSemidefLDLT L d)
    (u : E) :
    gram ℝ t *ᵥ ((fun j ↦ ⟪u, t j⟫_ℝ) ᵥ* ldltProjMatrix L d) = fun j ↦ ⟪u, t j⟫_ℝ :=
  h.mulVec_vecMul_ldltProjMatrix fun _ hdi ↦ h.inner_dotProduct_inv_eq_zero u hdi

/-- The projected vector `w = ∑ i, p i • t i` lies in `W = Submodule.span ℝ (Set.range t)`. -/
theorem sum_ldltProjMatrix_smul_mem_span (L : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (t : Fin n → E) (u : E) :
    ∑ i : Fin n, ((fun j ↦ ⟪u, t j⟫_ℝ) ᵥ* ldltProjMatrix L d) i • t i ∈
      Submodule.span ℝ (Set.range t) :=
  Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **Orthogonal projection property**: `w = ∑ i, (r ᵥ* P) i • t i` has the same inner product
with every `v ∈ Submodule.span ℝ (Set.range t)` as `u`. -/
theorem IsSemidefLDLT.inner_sum_ldltProjMatrix_smul (h : (gram ℝ t).IsSemidefLDLT L d) (u : E)
    {v : E} (hv : v ∈ Submodule.span ℝ (Set.range t)) :
    ⟪∑ i : Fin n, ((fun j ↦ ⟪u, t j⟫_ℝ) ᵥ* ldltProjMatrix L d) i • t i, v⟫_ℝ = ⟪u, v⟫_ℝ := by
  let p : Fin n → ℝ := (fun j ↦ ⟪u, t j⟫_ℝ) ᵥ* ldltProjMatrix L d
  have hgen : ∀ j : Fin n, ⟪∑ i : Fin n, p i • t i, t j⟫_ℝ = ⟪u, t j⟫_ℝ := fun j ↦ by
    simpa [p, sum_inner, inner_smul_left, vecMul, dotProduct, gram_apply] using
      congrFun (h.vecMul_ldltProjMatrix_mul_gram u) j
  refine Submodule.span_induction (p := fun v _ ↦ ⟪∑ i : Fin n, p i • t i, v⟫_ℝ = ⟪u, v⟫_ℝ)
    (by rintro _ ⟨j, rfl⟩; exact hgen j) (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [inner_add_right, inner_add_right, hx, hy])
    (fun _ _ _ hx ↦ by rw [inner_smul_right, inner_smul_right, hx]) hv

/-- Inner product of two `LDLT`-projected vectors: `⟪w, w'⟫_ℝ = r ⬝ᵥ p'`. -/
theorem IsSemidefLDLT.inner_sum_ldltProjMatrix_smul_pair (h : (gram ℝ t).IsSemidefLDLT L d)
    (u u' : E) :
    ⟪∑ i : Fin n, ((fun j ↦ ⟪u, t j⟫_ℝ) ᵥ* ldltProjMatrix L d) i • t i,
        ∑ i : Fin n, ((fun j ↦ ⟪u', t j⟫_ℝ) ᵥ* ldltProjMatrix L d) i • t i⟫_ℝ =
      (fun j ↦ ⟪u, t j⟫_ℝ) ⬝ᵥ ((fun j ↦ ⟪u', t j⟫_ℝ) ᵥ* ldltProjMatrix L d) := by
  rw [h.inner_sum_ldltProjMatrix_smul u (sum_ldltProjMatrix_smul_mem_span L d t u')]
  simp [inner_sum, inner_smul_right, dotProduct, mul_comm]

/-- Squared norm of the `LDLT` orthogonal projection: `⟪w, w⟫_ℝ = r ⬝ᵥ p`. -/
theorem IsSemidefLDLT.inner_sum_ldltProjMatrix_smul_self (h : (gram ℝ t).IsSemidefLDLT L d)
    (u : E) :
    ⟪∑ i : Fin n, ((fun j ↦ ⟪u, t j⟫_ℝ) ᵥ* ldltProjMatrix L d) i • t i,
        ∑ i : Fin n, ((fun j ↦ ⟪u, t j⟫_ℝ) ᵥ* ldltProjMatrix L d) i • t i⟫_ℝ =
      (fun j ↦ ⟪u, t j⟫_ℝ) ⬝ᵥ ((fun j ↦ ⟪u, t j⟫_ℝ) ᵥ* ldltProjMatrix L d) :=
  h.inner_sum_ldltProjMatrix_smul_pair u u

/-- Inner product of orthogonal-complement residuals:
`⟪u - w, u' - w'⟫_ℝ = ⟪u, u'⟫_ℝ - r ⬝ᵥ p'`. -/
theorem IsSemidefLDLT.inner_sub_sum_ldltProjMatrix_smul_pair (h : (gram ℝ t).IsSemidefLDLT L d)
    (u u' : E) :
    ⟪u - ∑ i : Fin n, ((fun j ↦ ⟪u, t j⟫_ℝ) ᵥ* ldltProjMatrix L d) i • t i,
        u' - ∑ i : Fin n, ((fun j ↦ ⟪u', t j⟫_ℝ) ᵥ* ldltProjMatrix L d) i • t i⟫_ℝ =
      ⟪u, u'⟫_ℝ - (fun j ↦ ⟪u, t j⟫_ℝ) ⬝ᵥ ((fun j ↦ ⟪u', t j⟫_ℝ) ᵥ* ldltProjMatrix L d) := by
  set w := ∑ i : Fin n, ((fun j ↦ ⟪u, t j⟫_ℝ) ᵥ* ldltProjMatrix L d) i • t i
  set w' := ∑ i : Fin n, ((fun j ↦ ⟪u', t j⟫_ℝ) ᵥ* ldltProjMatrix L d) i • t i
  have h1 : ⟪u, w'⟫_ℝ = ⟪w, w'⟫_ℝ :=
    (h.inner_sum_ldltProjMatrix_smul u (sum_ldltProjMatrix_smul_mem_span L d t u')).symm
  have h2 : ⟪w, u'⟫_ℝ = ⟪w, w'⟫_ℝ := by
    rw [real_inner_comm u' w,
      ← h.inner_sum_ldltProjMatrix_smul u' (sum_ldltProjMatrix_smul_mem_span L d t u),
      real_inner_comm w w']
  rw [inner_sub_left, inner_sub_right, inner_sub_right, h1, h2,
    h.inner_sum_ldltProjMatrix_smul_pair u u']; ring

/-- **Orthogonal projection length bound**: `r ⬝ᵥ p ≤ ⟪u, u⟫_ℝ`. -/
theorem IsSemidefLDLT.dotProduct_vecMul_ldltProjMatrix_le (h : (gram ℝ t).IsSemidefLDLT L d)
    (u : E) :
    (fun j ↦ ⟪u, t j⟫_ℝ) ⬝ᵥ ((fun j ↦ ⟪u, t j⟫_ℝ) ᵥ* ldltProjMatrix L d) ≤ ⟪u, u⟫_ℝ := by
  have hnn : 0 ≤ ⟪u - ∑ i : Fin n, ((fun j ↦ ⟪u, t j⟫_ℝ) ᵥ* ldltProjMatrix L d) i • t i,
      u - ∑ i : Fin n, ((fun j ↦ ⟪u, t j⟫_ℝ) ᵥ* ldltProjMatrix L d) i • t i⟫_ℝ :=
    real_inner_self_nonneg
  rw [h.inner_sub_sum_ldltProjMatrix_smul_pair u u] at hnn; linarith

/-- **Pairwise Cauchy–Schwarz compatibility inequality**: for any `u, u' : E`,
`(⟪u, u'⟫_ℝ - r ⬝ᵥ p') ^ 2 ≤ (⟪u, u⟫_ℝ - r ⬝ᵥ p) * (⟪u', u'⟫_ℝ - r' ⬝ᵥ p')`. -/
theorem IsSemidefLDLT.sq_inner_sub_dotProduct_le (h : (gram ℝ t).IsSemidefLDLT L d) (u u' : E) :
    (⟪u, u'⟫_ℝ - (fun j ↦ ⟪u, t j⟫_ℝ) ⬝ᵥ ((fun j ↦ ⟪u', t j⟫_ℝ) ᵥ* ldltProjMatrix L d)) ^ 2 ≤
      (⟪u, u⟫_ℝ - (fun j ↦ ⟪u, t j⟫_ℝ) ⬝ᵥ ((fun j ↦ ⟪u, t j⟫_ℝ) ᵥ* ldltProjMatrix L d)) *
        (⟪u', u'⟫_ℝ - (fun j ↦ ⟪u', t j⟫_ℝ) ⬝ᵥ ((fun j ↦ ⟪u', t j⟫_ℝ) ᵥ* ldltProjMatrix L d)) := by
  set v := u - ∑ i : Fin n, ((fun j ↦ ⟪u, t j⟫_ℝ) ᵥ* ldltProjMatrix L d) i • t i
  set v' := u' - ∑ i : Fin n, ((fun j ↦ ⟪u', t j⟫_ℝ) ᵥ* ldltProjMatrix L d) i • t i
  rw [← h.inner_sub_sum_ldltProjMatrix_smul_pair u u',
    ← h.inner_sub_sum_ldltProjMatrix_smul_pair u u,
    ← h.inner_sub_sum_ldltProjMatrix_smul_pair u' u']
  simpa [sq] using real_inner_mul_inner_self_le v v'

/-! ### 5. Orthogonal-complement Gram matrix and rank additivity -/

/-- The orthogonal-complement Gram matrix `N_{ab} = ⟪c a, c b⟫_ℝ - r_a ⬝ᵥ p_b` of a family
`c : Fin m → E` relative to a base family `t : Fin n → E` and `LDLT` data `(L, d)`. -/
noncomputable def ldltOrthGram {m : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (t : Fin n → E) (c : Fin m → E) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a b ↦
    ⟪c a, c b⟫_ℝ - (fun i ↦ ⟪c a, t i⟫_ℝ) ⬝ᵥ ((fun i ↦ ⟪c b, t i⟫_ℝ) ᵥ* ldltProjMatrix L d)

theorem ldltOrthGram_def {m : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (t : Fin n → E) (c : Fin m → E) :
    ldltOrthGram L d t c = Matrix.of fun a b ↦
      ⟪c a, c b⟫_ℝ - (fun i ↦ ⟪c a, t i⟫_ℝ) ⬝ᵥ ((fun i ↦ ⟪c b, t i⟫_ℝ) ᵥ* ldltProjMatrix L d) :=
  rfl

@[simp, grind =] theorem ldltOrthGram_apply {m : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (t : Fin n → E) (c : Fin m → E) (a b : Fin m) :
    ldltOrthGram L d t c a b =
      ⟪c a, c b⟫_ℝ - (fun i ↦ ⟪c a, t i⟫_ℝ) ⬝ᵥ ((fun i ↦ ⟪c b, t i⟫_ℝ) ᵥ* ldltProjMatrix L d) :=
  rfl

/-- `ldltOrthGram L d t c` is the Gram matrix of the orthogonal-complement residuals `c a - w_a`. -/
theorem IsSemidefLDLT.ldltOrthGram_eq_gram_sub_proj {m : ℕ} (h : (gram ℝ t).IsSemidefLDLT L d)
    (c : Fin m → E) :
    ldltOrthGram L d t c =
      gram ℝ (fun a ↦
        c a - ∑ i : Fin n, ((fun j ↦ ⟪c a, t j⟫_ℝ) ᵥ* ldltProjMatrix L d) i • t i) := by
  ext a b
  rw [ldltOrthGram_apply, gram_apply, h.inner_sub_sum_ldltProjMatrix_smul_pair (c a) (c b)]

/-- The orthogonal-complement Gram matrix `ldltOrthGram L d t c` is positive semidefinite. -/
theorem IsSemidefLDLT.posSemidef_ldltOrthGram {m : ℕ} (h : (gram ℝ t).IsSemidefLDLT L d)
    (c : Fin m → E) : (ldltOrthGram L d t c).PosSemidef := by
  rw [h.ldltOrthGram_eq_gram_sub_proj c]; exact posSemidef_gram ℝ _

/-- Every principal minor of `ldltOrthGram L d t c` is nonnegative. -/
theorem IsSemidefLDLT.det_submatrix_ldltOrthGram_nonneg {m : ℕ} {κ : Type*} [Fintype κ]
    [DecidableEq κ] (h : (gram ℝ t).IsSemidefLDLT L d) (c : Fin m → E) (f : κ → Fin m) :
    0 ≤ ((ldltOrthGram L d t c).submatrix f f).det :=
  ((h.posSemidef_ldltOrthGram c).submatrix f).det_nonneg

/-- **Exact orthogonal-complement rank additivity**: the sum of the ranks of `gram ℝ t` and
`ldltOrthGram L d t c` equals the dimension of `Submodule.span ℝ (Set.range t ∪ Set.range c)`. -/
theorem IsSemidefLDLT.rank_gram_add_rank_ldltOrthGram_eq_finrank_span {m : ℕ}
    (h : (gram ℝ t).IsSemidefLDLT L d) (c : Fin m → E) :
    (gram ℝ t).rank + (ldltOrthGram L d t c).rank =
      Module.finrank ℝ (Submodule.span ℝ (Set.range t ∪ Set.range c)) := by
  let w : Fin m → E := fun a ↦ ∑ i : Fin n, ((fun j ↦ ⟪c a, t j⟫_ℝ) ᵥ* ldltProjMatrix L d) i • t i
  let v : Fin m → E := fun a ↦ c a - w a
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range t)
  let U : Submodule ℝ E := Submodule.span ℝ (Set.range v)
  have _ : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range t)
  have _ : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  have horth : ∀ x ∈ W, ∀ y ∈ U, ⟪x, y⟫_ℝ = 0 := fun x hx y hy ↦ by
    refine Submodule.span_induction (p := fun y _ ↦ ⟪x, y⟫_ℝ = 0) ?_ (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [inner_add_right, h₁, h₂, add_zero])
      (fun _ _ _ h₁ ↦ by rw [inner_smul_right, h₁, mul_zero]) hy
    rintro _ ⟨a, rfl⟩
    rw [inner_sub_right, real_inner_comm (c a) x, real_inner_comm (w a) x,
      h.inner_sum_ldltProjMatrix_smul (c a) hx, sub_self]
  have hdisj : W ⊓ U = ⊥ :=
    eq_bot_iff.mpr fun x hx ↦ inner_self_eq_zero.mp (horth x hx.1 x hx.2)
  have hsup : W ⊔ U = Submodule.span ℝ (Set.range t ∪ Set.range c) := by
    rw [Submodule.span_union]
    refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
    · rw [Submodule.span_le]; rintro _ ⟨a, rfl⟩
      exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.subset_span ⟨a, rfl⟩))
        (Submodule.mem_sup_left (sum_ldltProjMatrix_smul_mem_span L d t (c a)))
    · rw [Submodule.span_le]; rintro _ ⟨a, rfl⟩
      rw [show c a = w a + v a by simp [v]]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (sum_ldltProjMatrix_smul_mem_span L d t (c a)))
        (Submodule.mem_sup_right (Submodule.subset_span ⟨a, rfl⟩))
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W U
  rw [hdisj, hsup, finrank_bot, add_zero] at hsum
  rw [h.ldltOrthGram_eq_gram_sub_proj c, rank_gram_eq_finrank_span t, rank_gram_eq_finrank_span v]
  exact hsum.symm

/-- **Ambient-dimension rank bound**: in a finite-dimensional real inner product space `E`,
`(gram ℝ t).rank + (ldltOrthGram L d t c).rank ≤ Module.finrank ℝ E`. -/
theorem IsSemidefLDLT.rank_gram_add_rank_ldltOrthGram_le_finrank {m : ℕ} [FiniteDimensional ℝ E]
    (h : (gram ℝ t).IsSemidefLDLT L d) (c : Fin m → E) :
    (gram ℝ t).rank + (ldltOrthGram L d t c).rank ≤ Module.finrank ℝ E := by
  rw [h.rank_gram_add_rank_ldltOrthGram_eq_finrank_span c]; exact Submodule.finrank_le _

end InnerProductProjection

/-! ### 6. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Concrete singular `3 × 3` witnesses**: on the nontrivial index type `Fin 3`, the rank-1
all-ones matrix `M₃ = Matrix.of fun _ _ ↦ 1` admits an explicit canonical semidefinite `LDLT`
factorization with zero pivots at indices `1, 2`, has rank `1`, explicit projection matrix
`single 0 0 1`, fails `PosSemidef` upon bordering by the inconsistent vector `![1, 2, 1]` (for any
corner `a`), fails `PosSemidef` upon bordering by `![1, 1, 1]` with corner `0` (negative Schur
pivot), and is complemented by negative witnesses for `IsUnitLowerTriangular` and
`IsSemidefLDLT`. -/
theorem exists_semidefLDLT_singular_witnesses :
    let M₃ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    let L₃ : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if j = 0 then 1 else if i = j then 1 else 0
    let d₃ : Fin 3 → ℝ := ![1, 0, 0]
    M₃.IsSemidefLDLT L₃ d₃ ∧ M₃.rank = 1 ∧
      ldltProjMatrix L₃ d₃ = Matrix.single (0 : Fin 3) 0 (1 : ℝ) ∧
      (∀ a : ℝ, ¬ (borderSymm M₃ ![1, 2, 1] a).PosSemidef) ∧
      ¬ (borderSymm M₃ ![1, 1, 1] 0).PosSemidef ∧
      ¬ (0 : Matrix (Fin 3) (Fin 3) ℝ).IsUnitLowerTriangular ∧
      ¬ (-1 : Matrix (Fin 3) (Fin 3) ℝ).IsSemidefLDLT 1 (fun _ ↦ 1) := by
  let M₃ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let L₃ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if j = 0 then 1 else if i = j then 1 else 0
  let R₃ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if i = j then 1 else if j = 0 then -1 else 0
  let d₃ : Fin 3 → ℝ := ![1, 0, 0]
  have hL₃ : L₃.IsUnitLowerTriangular := by
    refine ⟨fun i j hij ↦ ?_, fun i ↦ by fin_cases i <;> simp [L₃]⟩
    simp only [OrderDual.toDual_lt_toDual] at hij
    fin_cases i <;> fin_cases j <;> simp_all [L₃]
  have hldlt : M₃.IsSemidefLDLT L₃ d₃ := by
    refine ⟨hL₃, fun i ↦ by fin_cases i <;> simp [d₃],
      fun i j hd hji ↦ by fin_cases i <;> fin_cases j <;> simp_all [L₃, d₃], ?_⟩
    ext i j; rw [mul_diagonal_mul_apply]
    fin_cases i <;> fin_cases j <;> simp [M₃, L₃, d₃, Fin.sum_univ_three]
  have hR₃ : L₃⁻¹ = R₃ := Matrix.inv_eq_left_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R₃, L₃, Matrix.mul_apply, Fin.sum_univ_three]
  have hrank : M₃.rank = 1 := by
    rw [hldlt.rank_eq_card_ne_zero]
    have hcard : Fintype.card {i : Fin 3 // d₃ i ≠ 0} = Fintype.card {i : Fin 3 // i = 0} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ by fin_cases i <;> simp [d₃])
    rw [hcard]; decide
  have hP : ldltProjMatrix L₃ d₃ = Matrix.single (0 : Fin 3) 0 (1 : ℝ) := by
    ext i j; rw [ldltProjMatrix_apply, hR₃]
    fin_cases i <;> fin_cases j <;> simp [R₃, d₃, Fin.sum_univ_three]
  have hfail1 : ∀ a : ℝ, ¬ (borderSymm M₃ ![1, 2, 1] a).PosSemidef := fun a ↦ by
    refine hldlt.not_posSemidef_borderSymm_of_inconsistent ⟨1, by simp [d₃], ?_⟩
    rw [hR₃]; norm_num [R₃, mulVec, dotProduct, Fin.sum_univ_three]
  have hfail2 : ¬ (borderSymm M₃ ![1, 1, 1] 0).PosSemidef := by
    refine hldlt.not_posSemidef_borderSymm_of_pivot_neg (fun i hdi ↦ ?_) ?_
    · rw [hR₃]; fin_cases i <;> simp [d₃, R₃, mulVec, dotProduct, Fin.sum_univ_three] at hdi ⊢
    · rw [Fin.sum_univ_three]
      simp [ldltBorderRow, hR₃, d₃, R₃, mulVec, dotProduct, Fin.sum_univ_three]
  have hnotUnit : ¬ (0 : Matrix (Fin 3) (Fin 3) ℝ).IsUnitLowerTriangular := fun h ↦ by
    simpa using h.apply_diag 0
  have hnotLDLT : ¬ (-1 : Matrix (Fin 3) (Fin 3) ℝ).IsSemidefLDLT 1 (fun _ ↦ 1) := fun h ↦ by
    have h00 := congrFun (congrFun h.eq_mul_diagonal_mul_transpose 0) 0
    rw [mul_diagonal_mul_apply] at h00; norm_num [Fin.sum_univ_three] at h00
  exact ⟨hldlt, hrank, hP, hfail1, hfail2, hnotUnit, hnotLDLT⟩

end Witnesses

end Matrix
