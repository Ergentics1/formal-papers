module

public import PaperLib.Optimization.LinearProgramming.StandardForm
public import Mathlib.Data.List.Chain
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith

/-!
# Basis Theory, Pivot Directions, and Classical Pivot Rules for the Simplex Method

Finite-dimensional linear-algebraic and combinatorial foundations of the primal simplex method for
standard-form maximization linear programs $\max \{c^\top x \mid A x = b,\; x \ge 0\}$
(equivalently minimizing $(-c)^\top x$ in the convention of
`PaperLib.Optimization.LinearProgramming.StandardForm`), under standard Lean axioms:

1. **Bases and basic solutions**: `basisMap`, `IsLPBasis`, `IsLPBasis.card_eq`,
   `IsLPBasis.equiv`, `basicSolution`, `IsFeasibleBasis`, and `IsNondegenerateBasis`.
2. **Simplex multipliers, reduced costs, and optimality**:
   `IsLPBasis.transpose_mulVecLin_bijective`, `simplexDual`, `simplexReducedCost`, and
   `IsFeasibleBasis.isPrimalOptimal_neg_of_forall_le_zero`.
3. **Entering variables, pivot directions, and nondegenerate uniqueness**: `IsEnteringVar`,
   `pivotDirection`, `IsSimplexPivot`, `IsNondegenerateBasis.dotProduct_lt_of_isSimplexPivot`, and
   `eq_of_isSimplexPivot_of_isNondegenerateBasis`.
4. **Classical pivot rules and execution traces**: `IsBlandSimplexPivot`, `IsDantzigSimplexPivot`,
   `IsLargestIncreaseSimplexPivot`, `IsCombinedSimplexPivot`, and `IsSimplexRun`.
5. **Concrete `Fin 1` / `Fin 2` witnesses**: `exists_nondegenerate_simplex_pivot_witness_fin2` and
   `exists_not_isLPBasis_fin2`.
-/

public section

open scoped Matrix

namespace LinearProgramming

/-! ### 1. Bases and basic solutions -/

section Bases

variable {m n : Type*}

/-- The linear map `(B → ℝ) →ₗ[ℝ] (m → ℝ)` given by the columns of `A` indexed by `B`. -/
def basisMap (A : Matrix m n ℝ) (B : Finset n) : (B → ℝ) →ₗ[ℝ] (m → ℝ) :=
  Matrix.mulVecLin (A.submatrix id Subtype.val)

lemma basisMap_def (A : Matrix m n ℝ) (B : Finset n) :
    basisMap A B = Matrix.mulVecLin (A.submatrix id Subtype.val) := by rfl

@[simp, grind =] lemma basisMap_apply (A : Matrix m n ℝ) (B : Finset n) (v : B → ℝ) :
    basisMap A B v = (A.submatrix id Subtype.val) *ᵥ v := by rfl

/-- A column subset `B : Finset n` is an LP basis for `A` when `basisMap A B` is bijective. -/
def IsLPBasis (A : Matrix m n ℝ) (B : Finset n) : Prop :=
  Function.Bijective (basisMap A B)

lemma isLPBasis_def (A : Matrix m n ℝ) (B : Finset n) :
    IsLPBasis A B = Function.Bijective (basisMap A B) := by rfl

@[grind =] lemma isLPBasis_iff {A : Matrix m n ℝ} {B : Finset n} :
    IsLPBasis A B ↔ Function.Bijective (basisMap A B) := by rfl

/-- The linear equivalence `(B → ℝ) ≃ₗ[ℝ] (m → ℝ)` induced by an LP basis `B`. -/
noncomputable def IsLPBasis.equiv {A : Matrix m n ℝ} {B : Finset n} (hB : IsLPBasis A B) :
    (B → ℝ) ≃ₗ[ℝ] (m → ℝ) :=
  LinearEquiv.ofBijective (basisMap A B) hB

@[simp] lemma IsLPBasis.equiv_apply {A : Matrix m n ℝ} {B : Finset n} (hB : IsLPBasis A B)
    (v : B → ℝ) : hB.equiv v = basisMap A B v := by rfl

theorem IsLPBasis.basisMap_equiv_symm {A : Matrix m n ℝ} {B : Finset n}
    (hB : IsLPBasis A B) (v : m → ℝ) : basisMap A B (hB.equiv.symm v) = v :=
  hB.equiv.apply_symm_apply v

theorem IsLPBasis.equiv_symm_basisMap {A : Matrix m n ℝ} {B : Finset n}
    (hB : IsLPBasis A B) (v : B → ℝ) : hB.equiv.symm (basisMap A B v) = v :=
  hB.equiv.symm_apply_apply v

/-- Every LP basis `B` of `A : Matrix m n ℝ` has cardinality `Fintype.card m`. -/
theorem IsLPBasis.card_eq [Fintype m] {A : Matrix m n ℝ} {B : Finset n} (hB : IsLPBasis A B) :
    B.card = Fintype.card m := by
  simpa [Module.finrank_pi, Fintype.card_coe] using hB.equiv.finrank_eq

/-- The basic solution associated with `B` and right-hand side `b`, set to `0` off `B` (and `0`
everywhere when `B` is not an LP basis). -/
noncomputable def basicSolution (A : Matrix m n ℝ) (b : m → ℝ) (B : Finset n) : n → ℝ := by
  classical
  exact if hB : IsLPBasis A B then
    fun j ↦ if hj : j ∈ B then hB.equiv.symm b ⟨j, hj⟩ else 0
  else 0

lemma basicSolution_def (A : Matrix m n ℝ) (b : m → ℝ) (B : Finset n) :
    basicSolution A b B = by
      classical
      exact if hB : IsLPBasis A B then
        fun j ↦ if hj : j ∈ B then hB.equiv.symm b ⟨j, hj⟩ else 0
      else 0 := by rfl

@[simp, grind =] lemma basicSolution_apply_of_mem {A : Matrix m n ℝ} {b : m → ℝ} {B : Finset n}
    (hB : IsLPBasis A B) {j : n} (hj : j ∈ B) :
    basicSolution A b B j = hB.equiv.symm b ⟨j, hj⟩ := by
  classical
  change (if h : IsLPBasis A B then
    fun k ↦ if hk : k ∈ B then h.equiv.symm b ⟨k, hk⟩ else 0 else 0) j = _
  simp [hB, hj]

@[simp, grind =] lemma basicSolution_eq_zero_of_notMem (A : Matrix m n ℝ) (b : m → ℝ)
    {B : Finset n} {j : n} (hj : j ∉ B) :
    basicSolution A b B j = 0 := by
  classical
  change (if h : IsLPBasis A B then
    fun k ↦ if hk : k ∈ B then h.equiv.symm b ⟨k, hk⟩ else 0 else 0) j = 0
  split_ifs <;> simp [hj]

private lemma mulVec_eq_basisMap_of_support [Fintype n] (A : Matrix m n ℝ) {B : Finset n}
    {x : n → ℝ} (hsupp : ∀ j ∉ B, x j = 0) :
    A *ᵥ x = basisMap A B (fun j : B ↦ x j.1) := by
  ext i
  rw [basisMap_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
    ← Finset.sum_subset (Finset.subset_univ B) fun j _ hj ↦ by simp [hsupp j hj],
    ← Finset.sum_coe_sort B fun j ↦ A i j * x j]
  rfl

/-- For an LP basis `B`, the basic solution satisfies `A *ᵥ basicSolution A b B = b`. -/
theorem IsLPBasis.mulVec_basicSolution [Fintype n] {A : Matrix m n ℝ} {B : Finset n}
    (hB : IsLPBasis A B) (b : m → ℝ) :
    A *ᵥ basicSolution A b B = b := by
  rw [mulVec_eq_basisMap_of_support A fun j hj ↦ basicSolution_eq_zero_of_notMem A b hj]
  have hv : (fun j : B ↦ basicSolution A b B j.1) = hB.equiv.symm b :=
    funext fun j ↦ basicSolution_apply_of_mem hB j.2
  rw [hv, hB.basisMap_equiv_symm]

/-- Any solution `x` to `A *ᵥ x = b` supported on an LP basis `B` equals `basicSolution A b B`. -/
theorem IsLPBasis.eq_basicSolution_of_support [Fintype n] {A : Matrix m n ℝ} {B : Finset n}
    (hB : IsLPBasis A B) {b : m → ℝ} {x : n → ℝ} (hx : A *ᵥ x = b)
    (hsupp : ∀ j ∉ B, x j = 0) :
    x = basicSolution A b B := by
  have hbm : basisMap A B (fun j : B ↦ x j.1) = b := by
    rw [← mulVec_eq_basisMap_of_support A hsupp, hx]
  have hv : (fun j : B ↦ x j.1) = hB.equiv.symm b := by rw [← hbm, hB.equiv_symm_basisMap]
  ext j
  by_cases hj : j ∈ B
  · rw [basicSolution_apply_of_mem hB hj]; exact congrFun hv ⟨j, hj⟩
  · rw [basicSolution_eq_zero_of_notMem A b hj, hsupp j hj]

/-- A column subset `B` is a feasible basis when it is an LP basis with nonnegative basic
solution. -/
def IsFeasibleBasis (A : Matrix m n ℝ) (b : m → ℝ) (B : Finset n) : Prop :=
  IsLPBasis A B ∧ ∀ j, 0 ≤ basicSolution A b B j

lemma isFeasibleBasis_def (A : Matrix m n ℝ) (b : m → ℝ) (B : Finset n) :
    IsFeasibleBasis A b B = (IsLPBasis A B ∧ ∀ j, 0 ≤ basicSolution A b B j) := by rfl

@[simp, grind =] lemma isFeasibleBasis_iff {A : Matrix m n ℝ} {b : m → ℝ} {B : Finset n} :
    IsFeasibleBasis A b B ↔ IsLPBasis A B ∧ ∀ j, 0 ≤ basicSolution A b B j := by rfl

/-- A feasible basis is an LP basis. -/
theorem IsFeasibleBasis.isLPBasis {A : Matrix m n ℝ} {b : m → ℝ} {B : Finset n}
    (hB : IsFeasibleBasis A b B) : IsLPBasis A B := hB.1

/-- Every coordinate of the basic solution of a feasible basis is nonnegative. -/
theorem IsFeasibleBasis.basicSolution_nonneg {A : Matrix m n ℝ} {b : m → ℝ} {B : Finset n}
    (hB : IsFeasibleBasis A b B) (j : n) : 0 ≤ basicSolution A b B j := hB.2 j

/-- The basic solution of a feasible basis is primal feasible. -/
theorem IsFeasibleBasis.isPrimalFeasible [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {B : Finset n} (hB : IsFeasibleBasis A b B) :
    IsPrimalFeasible A b (basicSolution A b B) :=
  ⟨hB.isLPBasis.mulVec_basicSolution b, hB.basicSolution_nonneg⟩

/-- A column subset `B` is a nondegenerate feasible basis when it is a feasible basis whose basic
variables are all strictly positive. -/
def IsNondegenerateBasis (A : Matrix m n ℝ) (b : m → ℝ) (B : Finset n) : Prop :=
  IsFeasibleBasis A b B ∧ ∀ j ∈ B, 0 < basicSolution A b B j

lemma isNondegenerateBasis_def (A : Matrix m n ℝ) (b : m → ℝ) (B : Finset n) :
    IsNondegenerateBasis A b B =
      (IsFeasibleBasis A b B ∧ ∀ j ∈ B, 0 < basicSolution A b B j) := by rfl

@[simp, grind =] lemma isNondegenerateBasis_iff {A : Matrix m n ℝ} {b : m → ℝ} {B : Finset n} :
    IsNondegenerateBasis A b B ↔
      IsFeasibleBasis A b B ∧ ∀ j ∈ B, 0 < basicSolution A b B j := by rfl

/-- A nondegenerate basis is a feasible basis. -/
theorem IsNondegenerateBasis.isFeasibleBasis {A : Matrix m n ℝ} {b : m → ℝ} {B : Finset n}
    (hB : IsNondegenerateBasis A b B) : IsFeasibleBasis A b B := hB.1

/-- Every basic variable of a nondegenerate basis is strictly positive. -/
theorem IsNondegenerateBasis.basicSolution_pos {A : Matrix m n ℝ} {b : m → ℝ} {B : Finset n}
    (hB : IsNondegenerateBasis A b B) {j : n} (hj : j ∈ B) :
    0 < basicSolution A b B j := hB.2 j hj

end Bases

/-! ### 2. Simplex multipliers, reduced costs, and optimality -/

section DualAndReducedCost

variable {m n : Type*}

/-- For an LP basis `B`, the transposed basis map
`(A.submatrix id (Subtype.val : B → n))ᵀ.mulVecLin` is also bijective. -/
theorem IsLPBasis.transpose_mulVecLin_bijective [Fintype m] {A : Matrix m n ℝ} {B : Finset n}
    (hB : IsLPBasis A B) :
    Function.Bijective (Matrix.mulVecLin (A.submatrix id (Subtype.val : B → n))ᵀ) := by
  classical
  let M₀ : Matrix m B ℝ := A.submatrix id Subtype.val
  have hcard : Fintype.card m = Fintype.card B := by rw [Fintype.card_coe, hB.card_eq]
  let e : m ≃ B := Fintype.equivOfCardEq hcard
  let S : Matrix m m ℝ := M₀.submatrix id e
  let pe : (m → ℝ) ≃ (B → ℝ) := Equiv.arrowCongr e (Equiv.refl ℝ)
  have hS_eq : ∀ v : m → ℝ, S *ᵥ v = basisMap A B (pe v) := fun v ↦ by
    ext i
    rw [basisMap_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    exact Fintype.sum_equiv e (fun k ↦ S i k * v k)
      (fun j ↦ A.submatrix id Subtype.val i j * pe v j) fun k ↦ by simp [S, M₀, pe]
  have hS_bij : Function.Bijective S.mulVecLin := by
    have hfun : (S.mulVecLin : (m → ℝ) → (m → ℝ)) = basisMap A B ∘ pe := funext hS_eq
    rw [hfun]; exact (isLPBasis_iff.mp hB).comp pe.bijective
  let E : (m → ℝ) ≃ₗ[ℝ] (m → ℝ) := LinearEquiv.ofBijective S.mulVecLin hS_bij
  have hS_lin_unit : IsUnit S.mulVecLin :=
    ⟨⟨S.mulVecLin, E.symm.toLinearMap, LinearMap.ext E.apply_symm_apply,
      LinearMap.ext E.symm_apply_apply⟩, rfl⟩
  have halg : ∀ M : Matrix m m ℝ, Matrix.toLinAlgEquiv' M = M.mulVecLin := fun M ↦ by
    ext v i; simp [Matrix.toLinAlgEquiv'_apply]
  have hS_unit : IsUnit S :=
    (MulEquiv.isUnit_map (Matrix.toLinAlgEquiv' (n := m) (R := ℝ)).toMulEquiv).mp
      (halg S ▸ hS_lin_unit)
  have hST_lin_unit : IsUnit Sᵀ.mulVecLin :=
    halg Sᵀ ▸ (MulEquiv.isUnit_map (Matrix.toLinAlgEquiv' (n := m) (R := ℝ)).toMulEquiv).mpr
      ((Matrix.isUnit_transpose (A := S)).mpr hS_unit)
  obtain ⟨u, hu⟩ := hST_lin_unit
  have hST_bij : Function.Bijective Sᵀ.mulVecLin := by
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨u.inv y, ?_⟩⟩
    · have h1 : u.inv (u.val x) = u.inv (u.val y) := by rw [hu]; exact congrArg u.inv hxy
      exact (congrFun (congrArg DFunLike.coe u.inv_mul) x).symm.trans
        (h1.trans (congrFun (congrArg DFunLike.coe u.inv_mul) y))
    · rw [← hu]; exact congrFun (congrArg DFunLike.coe u.mul_inv) y
  have hM0T : (M₀ᵀ.mulVecLin : (m → ℝ) → (B → ℝ)) = pe ∘ Sᵀ.mulVecLin := funext fun y ↦ by
    ext j
    change (M₀ᵀ *ᵥ y) j = (Sᵀ *ᵥ y) (e.symm j)
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [S, M₀]
  change Function.Bijective M₀ᵀ.mulVecLin
  rw [hM0T]; exact pe.bijective.comp hST_bij

/-- The simplex multiplier (dual vector) `y : m → ℝ` associated with basis `B` and cost `c`,
solving `(Aᵀ *ᵥ y) j = c j` for `j ∈ B` when `B` is an LP basis, and `0` otherwise. -/
noncomputable def simplexDual [Fintype m] (A : Matrix m n ℝ) (c : n → ℝ) (B : Finset n) :
    m → ℝ := by
  classical
  exact if hB : IsLPBasis A B then
    (LinearEquiv.ofBijective (Matrix.mulVecLin (A.submatrix id (Subtype.val : B → n))ᵀ)
      hB.transpose_mulVecLin_bijective).symm (fun j : B ↦ c j.1)
  else 0

lemma simplexDual_def [Fintype m] (A : Matrix m n ℝ) (c : n → ℝ) (B : Finset n) :
    simplexDual A c B = by
      classical
      exact if hB : IsLPBasis A B then
        (LinearEquiv.ofBijective (Matrix.mulVecLin (A.submatrix id (Subtype.val : B → n))ᵀ)
          hB.transpose_mulVecLin_bijective).symm (fun j : B ↦ c j.1)
      else 0 := by rfl

/-- For an LP basis `B`, `(Aᵀ *ᵥ simplexDual A c B) j = c j` for every basic index `j ∈ B`. -/
theorem IsLPBasis.transpose_mulVec_simplexDual [Fintype m] {A : Matrix m n ℝ} {B : Finset n}
    (hB : IsLPBasis A B) (c : n → ℝ) {j : n} (hj : j ∈ B) :
    (Aᵀ *ᵥ simplexDual A c B) j = c j := by
  classical
  let L := LinearEquiv.ofBijective (Matrix.mulVecLin (A.submatrix id (Subtype.val : B → n))ᵀ)
    hB.transpose_mulVecLin_bijective
  have hsd : simplexDual A c B = L.symm (fun k : B ↦ c k.1) := by
    change (if h : IsLPBasis A B then
      (LinearEquiv.ofBijective (Matrix.mulVecLin (A.submatrix id (Subtype.val : B → n))ᵀ)
        h.transpose_mulVecLin_bijective).symm (fun k : B ↦ c k.1)
      else 0) = L.symm (fun k : B ↦ c k.1)
    simp [hB, L]
  have happ : L (simplexDual A c B) ⟨j, hj⟩ = c j := by
    rw [hsd]; exact congrFun (L.apply_symm_apply (fun k : B ↦ c k.1)) ⟨j, hj⟩
  simpa [L, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using happ

/-- Uniqueness of the simplex dual vector: any `y` agreeing with `c` on `Aᵀ *ᵥ y` over `B`
equals `simplexDual A c B`. -/
theorem IsLPBasis.eq_simplexDual [Fintype m] {A : Matrix m n ℝ} {B : Finset n}
    (hB : IsLPBasis A B) {c : n → ℝ} {y : m → ℝ} (hy : ∀ j ∈ B, (Aᵀ *ᵥ y) j = c j) :
    y = simplexDual A c B := by
  apply hB.transpose_mulVecLin_bijective.injective
  ext j
  have h1 : (Aᵀ *ᵥ y) j.1 = c j.1 := hy j.1 j.2
  have h2 : (Aᵀ *ᵥ simplexDual A c B) j.1 = c j.1 := hB.transpose_mulVec_simplexDual c j.2
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using h1.trans h2.symm

/-- The maximization reduced cost vector `c - Aᵀ *ᵥ simplexDual A c B` at basis `B`. -/
noncomputable def simplexReducedCost [Fintype m] (A : Matrix m n ℝ) (c : n → ℝ) (B : Finset n) :
    n → ℝ :=
  dualSlack A c (simplexDual A c B)

lemma simplexReducedCost_def [Fintype m] (A : Matrix m n ℝ) (c : n → ℝ) (B : Finset n) :
    simplexReducedCost A c B = dualSlack A c (simplexDual A c B) := by rfl

@[simp, grind =] lemma simplexReducedCost_apply [Fintype m] (A : Matrix m n ℝ) (c : n → ℝ)
    (B : Finset n) (j : n) :
    simplexReducedCost A c B j = c j - (Aᵀ *ᵥ simplexDual A c B) j := by rfl

/-- Every basic variable `j ∈ B` has zero reduced cost. -/
theorem IsLPBasis.simplexReducedCost_eq_zero_of_mem [Fintype m] {A : Matrix m n ℝ}
    {B : Finset n} (hB : IsLPBasis A B) (c : n → ℝ) {j : n} (hj : j ∈ B) :
    simplexReducedCost A c B j = 0 := by
  rw [simplexReducedCost_apply, hB.transpose_mulVec_simplexDual c hj, sub_self]

/-- Objective equality `c ⬝ᵥ basicSolution A b B = b ⬝ᵥ simplexDual A c B` at an LP basis. -/
theorem IsLPBasis.dotProduct_basicSolution_eq [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    {B : Finset n} (hB : IsLPBasis A B) (b : m → ℝ) (c : n → ℝ) :
    c ⬝ᵥ basicSolution A b B = b ⬝ᵥ simplexDual A c B := by
  have hb : b ⬝ᵥ simplexDual A c B = (Aᵀ *ᵥ simplexDual A c B) ⬝ᵥ basicSolution A b B := by
    nth_rw 1 [← hB.mulVec_basicSolution b]
    rw [dotProduct_comm (A *ᵥ basicSolution A b B), Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
  rw [hb, dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ B
  · rw [hB.transpose_mulVec_simplexDual c hj]
  · simp [basicSolution_eq_zero_of_notMem A b hj]

/-- Reduced-cost objective difference identity: for any `x` with `A *ᵥ x = b`,
`c ⬝ᵥ x - c ⬝ᵥ basicSolution A b B = simplexReducedCost A c B ⬝ᵥ x`. -/
theorem IsLPBasis.dotProduct_sub_basicSolution_eq [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    {B : Finset n} (hB : IsLPBasis A B) {b : m → ℝ} (c : n → ℝ) {x : n → ℝ} (hx : A *ᵥ x = b) :
    c ⬝ᵥ x - c ⬝ᵥ basicSolution A b B = simplexReducedCost A c B ⬝ᵥ x := by
  rw [hB.dotProduct_basicSolution_eq b c, ← hx, dotProduct_comm (A *ᵥ x),
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← sub_dotProduct,
    ← dualSlack_def, ← simplexReducedCost_def]

/-- If all reduced costs at a feasible basis `B` are nonpositive, then `basicSolution A b B`
maximizes `c ⬝ᵥ x` over all primal feasible vectors. -/
theorem IsFeasibleBasis.le_dotProduct_basicSolution_of_forall_le_zero [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {B : Finset n} (hB : IsFeasibleBasis A b B) {c : n → ℝ}
    (hrc : ∀ j, simplexReducedCost A c B j ≤ 0) {x : n → ℝ} (hx : IsPrimalFeasible A b x) :
    c ⬝ᵥ x ≤ c ⬝ᵥ basicSolution A b B := by
  rw [← sub_nonpos, hB.isLPBasis.dotProduct_sub_basicSolution_eq c hx.mulVec_eq]
  exact Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonpos_of_nonneg (hrc j) (hx.nonneg j)

/-- Nonpositive reduced costs at a feasible basis certify `IsPrimalOptimal A b (-c)` in the
minimization convention of `StandardForm`. -/
theorem IsFeasibleBasis.isPrimalOptimal_neg_of_forall_le_zero [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {B : Finset n} (hB : IsFeasibleBasis A b B) {c : n → ℝ}
    (hrc : ∀ j, simplexReducedCost A c B j ≤ 0) :
    IsPrimalOptimal A b (-c) (basicSolution A b B) :=
  ⟨hB.isPrimalFeasible, fun x hx ↦ by
    simpa [neg_dotProduct] using hB.le_dotProduct_basicSolution_of_forall_le_zero hrc hx⟩

end DualAndReducedCost

/-! ### 3. Entering variables, pivot directions, and nondegenerate uniqueness -/

section PivotAndUniqueness

variable {m n : Type*}

/-- A variable `e : n` is an entering variable at basis `B` when its reduced cost is strictly
positive. -/
def IsEnteringVar [Fintype m] (A : Matrix m n ℝ) (c : n → ℝ) (B : Finset n) (e : n) : Prop :=
  0 < simplexReducedCost A c B e

lemma isEnteringVar_def [Fintype m] (A : Matrix m n ℝ) (c : n → ℝ) (B : Finset n) (e : n) :
    IsEnteringVar A c B e = (0 < simplexReducedCost A c B e) := by rfl

@[simp, grind =] lemma isEnteringVar_iff [Fintype m] {A : Matrix m n ℝ} {c : n → ℝ}
    {B : Finset n} {e : n} :
    IsEnteringVar A c B e ↔ 0 < simplexReducedCost A c B e := by rfl

/-- Every entering variable at an LP basis `B` is nonbasic (`e ∉ B`). -/
theorem IsLPBasis.notMem_of_isEnteringVar [Fintype m] {A : Matrix m n ℝ} {B : Finset n}
    (hB : IsLPBasis A B) {c : n → ℝ} {e : n} (he : IsEnteringVar A c B e) : e ∉ B := fun hm ↦
  (lt_irrefl (0 : ℝ)) (hB.simplexReducedCost_eq_zero_of_mem c hm ▸ isEnteringVar_iff.mp he)

/-- Basic pivot direction associated with entering column `e ∉ B` at LP basis `B`: equal to `1` at
`e`, `-hB.equiv.symm (A · e)` on `B`, and `0` elsewhere. -/
noncomputable def pivotDirection (A : Matrix m n ℝ) (B : Finset n) (e : n) : n → ℝ := by
  classical
  exact if hB : IsLPBasis A B then
    if e ∉ B then
      fun j ↦ if j = e then 1
        else if hj : j ∈ B then -hB.equiv.symm (fun i ↦ A i e) ⟨j, hj⟩ else 0
    else 0
  else 0

lemma pivotDirection_def (A : Matrix m n ℝ) (B : Finset n) (e : n) :
    pivotDirection A B e = by
      classical
      exact if hB : IsLPBasis A B then
        if e ∉ B then
          fun j ↦ if j = e then 1
            else if hj : j ∈ B then -hB.equiv.symm (fun i ↦ A i e) ⟨j, hj⟩ else 0
        else 0
      else 0 := by rfl

@[simp, grind =] lemma IsLPBasis.pivotDirection_self {A : Matrix m n ℝ} {B : Finset n}
    (hB : IsLPBasis A B) {e : n} (he : e ∉ B) :
    pivotDirection A B e e = 1 := by
  classical
  change (if h : IsLPBasis A B then
    if e ∉ B then
      fun j ↦ if j = e then 1
        else if hj : j ∈ B then -h.equiv.symm (fun i ↦ A i e) ⟨j, hj⟩ else 0
    else 0 else 0) e = 1
  simp [hB, he]

@[simp, grind =] lemma IsLPBasis.pivotDirection_of_mem {A : Matrix m n ℝ} {B : Finset n}
    (hB : IsLPBasis A B) {e j : n} (he : e ∉ B) (hj : j ∈ B) :
    pivotDirection A B e j = -hB.equiv.symm (fun i ↦ A i e) ⟨j, hj⟩ := by
  classical
  have hje : j ≠ e := fun h ↦ he (h ▸ hj)
  change (if h : IsLPBasis A B then
    if e ∉ B then
      fun k ↦ if k = e then 1
        else if hk : k ∈ B then -h.equiv.symm (fun i ↦ A i e) ⟨k, hk⟩ else 0
    else 0 else 0) j = -hB.equiv.symm (fun i ↦ A i e) ⟨j, hj⟩
  simp [hB, he, hje, hj]

@[simp, grind =] lemma IsLPBasis.pivotDirection_eq_zero_of_notMem {A : Matrix m n ℝ}
    {B : Finset n} (hB : IsLPBasis A B) {e j : n} (he : e ∉ B) (hj : j ∉ B) (hje : j ≠ e) :
    pivotDirection A B e j = 0 := by
  classical
  change (if h : IsLPBasis A B then
    if e ∉ B then
      fun k ↦ if k = e then 1
        else if hk : k ∈ B then -h.equiv.symm (fun i ↦ A i e) ⟨k, hk⟩ else 0
    else 0 else 0) j = 0
  simp [hB, he, hje, hj]

/-- The pivot direction lies in the nullspace of `A`: `A *ᵥ pivotDirection A B e = 0`. -/
theorem IsLPBasis.mulVec_pivotDirection [Fintype n] {A : Matrix m n ℝ} {B : Finset n}
    (hB : IsLPBasis A B) {e : n} (he : e ∉ B) :
    A *ᵥ pivotDirection A B e = 0 := by
  classical
  ext i
  rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
  have hsplit : ∑ j : n, A i j * pivotDirection A B e j =
      A i e * pivotDirection A B e e + ∑ j ∈ B, A i j * pivotDirection A B e j := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e)]
    congr 1
    refine (Finset.sum_subset (Finset.subset_erase.mpr ⟨Finset.subset_univ B, he⟩) ?_).symm
    intro j hj hjB
    simp [hB.pivotDirection_eq_zero_of_notMem he hjB (Finset.mem_erase.mp hj).1]
  rw [hsplit, hB.pivotDirection_self he, mul_one]
  have hsumB : ∑ j ∈ B, A i j * pivotDirection A B e j =
      -basisMap A B (hB.equiv.symm (fun r ↦ A r e)) i := by
    rw [← Finset.sum_coe_sort B fun j ↦ A i j * pivotDirection A B e j, basisMap_apply,
      Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [hB.pivotDirection_of_mem he j.2, Matrix.submatrix_apply, id_eq, mul_neg]
  rw [hsumB, hB.basisMap_equiv_symm, add_neg_cancel]

/-- Pairing `c` with the pivot direction recovers the reduced cost `simplexReducedCost A c B e`. -/
theorem IsLPBasis.dotProduct_pivotDirection [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    {B : Finset n} (hB : IsLPBasis A B) (c : n → ℝ) {e : n} (he : e ∉ B) :
    c ⬝ᵥ pivotDirection A B e = simplexReducedCost A c B e := by
  classical
  have hdual : (Aᵀ *ᵥ simplexDual A c B) ⬝ᵥ pivotDirection A B e = 0 := by
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hB.mulVec_pivotDirection he,
      dotProduct_zero]
  rw [show c ⬝ᵥ pivotDirection A B e = simplexReducedCost A c B ⬝ᵥ pivotDirection A B e by
    rw [simplexReducedCost_def, dualSlack_def, sub_dotProduct, hdual, sub_zero],
    dotProduct, Finset.sum_eq_single e]
  · rw [hB.pivotDirection_self he, mul_one]
  · intro j _ hje
    by_cases hj : j ∈ B
    · rw [hB.simplexReducedCost_eq_zero_of_mem c hj, zero_mul]
    · rw [hB.pivotDirection_eq_zero_of_notMem he hj hje, mul_zero]
  · intro hm; exact False.elim (hm (Finset.mem_univ e))

/-- Any vector `x` satisfying `A *ᵥ x = b` and supported on `B ∪ {e}` decomposes uniquely as
`basicSolution A b B + (x e) • pivotDirection A B e`. -/
theorem IsLPBasis.eq_add_smul_pivotDirection [Fintype n] {A : Matrix m n ℝ} {B : Finset n}
    (hB : IsLPBasis A B) {b : m → ℝ} {e : n} (he : e ∉ B) {x : n → ℝ} (hx : A *ᵥ x = b)
    (hsupp : ∀ j, j ∉ B → j ≠ e → x j = 0) :
    x = basicSolution A b B + (x e) • pivotDirection A B e := by
  classical
  let x' : n → ℝ := x - (x e) • pivotDirection A B e
  have hx' : A *ᵥ x' = b := by
    change A *ᵥ (x - (x e) • pivotDirection A B e) = b
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hx, hB.mulVec_pivotDirection he, smul_zero,
      sub_zero]
  have hsupp' : ∀ j ∉ B, x' j = 0 := fun j hj ↦ by
    simp only [x', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hje : j = e
    · subst hje; rw [hB.pivotDirection_self he, mul_one, sub_self]
    · rw [hsupp j hj hje, hB.pivotDirection_eq_zero_of_notMem he hj hje, mul_zero, sub_zero]
  have hbas : x' = basicSolution A b B := hB.eq_basicSolution_of_support hx' hsupp'
  ext j
  simpa [x', sub_eq_iff_eq_add] using congrFun hbas j

/-- An adjacent feasible basis pivot `B → B'` along entering variable `e`: `B` and `B'` are
feasible bases, `e` is an entering variable at `B`, and `B' = insert e (B.erase l)` for some
leaving variable `l ∈ B`. -/
def IsSimplexPivot [Fintype m] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (B : Finset n) (e : n) (B' : Finset n) : Prop :=
  IsFeasibleBasis A b B ∧ IsEnteringVar A c B e ∧
    ∃ l ∈ B, B' = insert e (B.erase l) ∧ IsFeasibleBasis A b B'

lemma isSimplexPivot_def [Fintype m] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (B : Finset n) (e : n) (B' : Finset n) :
    IsSimplexPivot A b c B e B' =
      (IsFeasibleBasis A b B ∧ IsEnteringVar A c B e ∧
        ∃ l ∈ B, B' = insert e (B.erase l) ∧ IsFeasibleBasis A b B') := by rfl

@[simp, grind =] lemma isSimplexPivot_iff [Fintype m] [DecidableEq n] {A : Matrix m n ℝ}
    {b : m → ℝ} {c : n → ℝ} {B : Finset n} {e : n} {B' : Finset n} :
    IsSimplexPivot A b c B e B' ↔
      IsFeasibleBasis A b B ∧ IsEnteringVar A c B e ∧
        ∃ l ∈ B, B' = insert e (B.erase l) ∧ IsFeasibleBasis A b B' := by rfl

/-- The source basis of a simplex pivot is feasible. -/
theorem IsSimplexPivot.isFeasibleBasis_left [Fintype m] [DecidableEq n] {A : Matrix m n ℝ}
    {b : m → ℝ} {c : n → ℝ} {B B' : Finset n} {e : n} (hpiv : IsSimplexPivot A b c B e B') :
    IsFeasibleBasis A b B := hpiv.1

/-- The entering variable of a simplex pivot has strictly positive reduced cost. -/
theorem IsSimplexPivot.isEnteringVar [Fintype m] [DecidableEq n] {A : Matrix m n ℝ}
    {b : m → ℝ} {c : n → ℝ} {B B' : Finset n} {e : n} (hpiv : IsSimplexPivot A b c B e B') :
    IsEnteringVar A c B e := hpiv.2.1

/-- The target basis of a simplex pivot is feasible. -/
theorem IsSimplexPivot.isFeasibleBasis_right [Fintype m] [DecidableEq n] {A : Matrix m n ℝ}
    {b : m → ℝ} {c : n → ℝ} {B B' : Finset n} {e : n} (hpiv : IsSimplexPivot A b c B e B') :
    IsFeasibleBasis A b B' := hpiv.2.2.choose_spec.2.2

/-- Strict objective improvement: pivoting along an entering variable into a nondegenerate basis
`B'` strictly increases `c ⬝ᵥ basicSolution A b ·`. -/
theorem IsNondegenerateBasis.dotProduct_lt_of_isSimplexPivot [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {B B' : Finset n} {e : n}
    (hB' : IsNondegenerateBasis A b B') (hpiv : IsSimplexPivot A b c B e B') :
    c ⬝ᵥ basicSolution A b B < c ⬝ᵥ basicSolution A b B' := by
  obtain ⟨hB, he_enter, l, _, hB'_eq, _⟩ := hpiv
  have he : e ∉ B := hB.isLPBasis.notMem_of_isEnteringVar he_enter
  have hθ : 0 < basicSolution A b B' e :=
    hB'.basicSolution_pos (hB'_eq ▸ Finset.mem_insert_self e (B.erase l))
  have hsupp : ∀ j, j ∉ B → j ≠ e → basicSolution A b B' j = 0 := fun j hjB hje ↦
    basicSolution_eq_zero_of_notMem A b (by
      rw [hB'_eq, Finset.mem_insert, Finset.mem_erase]
      rintro (rfl | ⟨_, hjB'⟩) <;> contradiction)
  have hdecomp := hB.isLPBasis.eq_add_smul_pivotDirection he
    (hB'.isFeasibleBasis.isLPBasis.mulVec_basicSolution b) hsupp
  calc c ⬝ᵥ basicSolution A b B
      < c ⬝ᵥ basicSolution A b B + basicSolution A b B' e * simplexReducedCost A c B e :=
        lt_add_of_pos_right _ (mul_pos hθ (isEnteringVar_iff.mp he_enter))
    _ = c ⬝ᵥ (basicSolution A b B + basicSolution A b B' e • pivotDirection A B e) := by
        rw [← hB.isLPBasis.dotProduct_pivotDirection c he, dotProduct_add, dotProduct_smul,
          smul_eq_mul]
    _ = c ⬝ᵥ basicSolution A b B' := by rw [← hdecomp]

/-- Uniqueness of the leaving variable under nondegeneracy: if `B` and `B₁ = insert e (B.erase l₁)`
are nondegenerate feasible bases, then any simplex pivot `B → B₂` along `e` must satisfy
`B₂ = B₁`. -/
theorem eq_of_isSimplexPivot_of_isNondegenerateBasis [Fintype m] [Finite n] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {B B₁ B₂ : Finset n} {e l₁ : n}
    (hB : IsNondegenerateBasis A b B) (hl₁ : l₁ ∈ B) (hB₁_eq : B₁ = insert e (B.erase l₁))
    (hB₁ : IsNondegenerateBasis A b B₁) (hpiv₂ : IsSimplexPivot A b c B e B₂) :
    B₂ = B₁ := by
  let _ : Fintype n := Fintype.ofFinite n
  let x₀ := basicSolution A b B
  let x₁ := basicSolution A b B₁
  let x₂ := basicSolution A b B₂
  let d := pivotDirection A B e
  have he : e ∉ B := hB.isFeasibleBasis.isLPBasis.notMem_of_isEnteringVar hpiv₂.isEnteringVar
  obtain ⟨l₂, hl₂, hB₂_eq, hB₂⟩ := hpiv₂.2.2
  by_cases hl : l₂ = l₁
  · rw [hB₂_eq, hB₁_eq, hl]
  · exfalso
    have hsupp : ∀ { l : n } { B' : Finset n }, B' = insert e (B.erase l) →
        ∀ j, j ∉ B → j ≠ e → basicSolution A b B' j = 0 := fun hEq j hjB hje ↦
      basicSolution_eq_zero_of_notMem A b (by
        rw [hEq, Finset.mem_insert, Finset.mem_erase]
        rintro (rfl | ⟨_, hjB'⟩) <;> contradiction)
    have hx₁_eq : x₁ = x₀ + (x₁ e) • d :=
      hB.isFeasibleBasis.isLPBasis.eq_add_smul_pivotDirection he
        (hB₁.isFeasibleBasis.isLPBasis.mulVec_basicSolution b) (hsupp hB₁_eq)
    have hx₂_eq : x₂ = x₀ + (x₂ e) • d :=
      hB.isFeasibleBasis.isLPBasis.eq_add_smul_pivotDirection he
        (hB₂.isLPBasis.mulVec_basicSolution b) (hsupp hB₂_eq)
    have hx₁l₁ : x₁ l₁ = 0 := basicSolution_eq_zero_of_notMem A b (by
      rw [hB₁_eq, Finset.mem_insert, Finset.mem_erase]
      rintro (rfl | ⟨hneq, _⟩)
      · exact he hl₁
      · exact hneq rfl)
    have hx₂l₂ : x₂ l₂ = 0 := basicSolution_eq_zero_of_notMem A b (by
      rw [hB₂_eq, Finset.mem_insert, Finset.mem_erase]
      rintro (rfl | ⟨hneq, _⟩)
      · exact he hl₂
      · exact hneq rfl)
    have hx₁e_pos : 0 < x₁ e :=
      hB₁.basicSolution_pos (hB₁_eq ▸ Finset.mem_insert_self e (B.erase l₁))
    have hx₁l₂_pos : 0 < x₁ l₂ :=
      hB₁.basicSolution_pos (hB₁_eq ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hl, hl₂⟩))
    have hx₂e_nonneg : 0 ≤ x₂ e := hB₂.basicSolution_nonneg e
    have hx₂l₁_nonneg : 0 ≤ x₂ l₁ := hB₂.basicSolution_nonneg l₁
    have hx₀l₁_pos : 0 < x₀ l₁ := hB.basicSolution_pos hl₁
    have hx₀l₂_pos : 0 < x₀ l₂ := hB.basicSolution_pos hl₂
    have eq₁₁ : x₀ l₁ + x₁ e * d l₁ = 0 := by simpa [hx₁l₁] using (congrFun hx₁_eq l₁).symm
    have eq₂₁ : x₀ l₁ + x₂ e * d l₁ = x₂ l₁ := (congrFun hx₂_eq l₁).symm
    have eq₁₂ : x₀ l₂ + x₁ e * d l₂ = x₁ l₂ := (congrFun hx₁_eq l₂).symm
    have eq₂₂ : x₀ l₂ + x₂ e * d l₂ = 0 := by simpa [hx₂l₂] using (congrFun hx₂_eq l₂).symm
    have hdl₁_neg : d l₁ < 0 := by nlinarith
    have hθ_le : x₂ e ≤ x₁ e := by nlinarith
    have hdl₂_neg : d l₂ < 0 := by nlinarith
    nlinarith

end PivotAndUniqueness

/-! ### 4. Classical simplex pivot rules and execution traces -/

section PivotRules

variable {m n : Type*}

/-- Bland's least-index pivot rule: `B → B'` is a simplex pivot along an entering variable `e`
that minimizes `order e` among all entering variables at `B`. -/
def IsBlandSimplexPivot [Fintype m] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ)
    (c : n → ℝ) (order : n → ℕ) (B B' : Finset n) : Prop :=
  ∃ e, IsSimplexPivot A b c B e B' ∧ ∀ e', IsEnteringVar A c B e' → order e ≤ order e'

lemma isBlandSimplexPivot_def [Fintype m] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ)
    (c : n → ℝ) (order : n → ℕ) (B B' : Finset n) :
    IsBlandSimplexPivot A b c order B B' =
      (∃ e, IsSimplexPivot A b c B e B' ∧ ∀ e', IsEnteringVar A c B e' → order e ≤ order e') :=
  by rfl

@[simp, grind =] lemma isBlandSimplexPivot_iff [Fintype m] [DecidableEq n] {A : Matrix m n ℝ}
    {b : m → ℝ} {c : n → ℝ} {order : n → ℕ} {B B' : Finset n} :
    IsBlandSimplexPivot A b c order B B' ↔
      ∃ e, IsSimplexPivot A b c B e B' ∧ ∀ e', IsEnteringVar A c B e' → order e ≤ order e' :=
  by rfl

/-- Dantzig's maximum-reduced-cost pivot rule: `B → B'` is a simplex pivot along an entering
variable `e` maximizing `simplexReducedCost A c B e`. -/
def IsDantzigSimplexPivot [Fintype m] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ)
    (c : n → ℝ) (B B' : Finset n) : Prop :=
  ∃ e, IsSimplexPivot A b c B e B' ∧
    ∀ e', IsEnteringVar A c B e' → simplexReducedCost A c B e' ≤ simplexReducedCost A c B e

lemma isDantzigSimplexPivot_def [Fintype m] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ)
    (c : n → ℝ) (B B' : Finset n) :
    IsDantzigSimplexPivot A b c B B' =
      (∃ e, IsSimplexPivot A b c B e B' ∧
        ∀ e', IsEnteringVar A c B e' →
          simplexReducedCost A c B e' ≤ simplexReducedCost A c B e) := by rfl

@[simp, grind =] lemma isDantzigSimplexPivot_iff [Fintype m] [DecidableEq n] {A : Matrix m n ℝ}
    {b : m → ℝ} {c : n → ℝ} {B B' : Finset n} :
    IsDantzigSimplexPivot A b c B B' ↔
      ∃ e, IsSimplexPivot A b c B e B' ∧
        ∀ e', IsEnteringVar A c B e' →
          simplexReducedCost A c B e' ≤ simplexReducedCost A c B e := by rfl

/-- Largest-increase pivot rule: `B → B'` is a simplex pivot achieving the largest objective
value `c ⬝ᵥ basicSolution A b B'` among all valid simplex pivots from `B`. -/
def IsLargestIncreaseSimplexPivot [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (b : m → ℝ) (c : n → ℝ) (B B' : Finset n) : Prop :=
  (∃ e, IsSimplexPivot A b c B e B') ∧
    ∀ e'' B'', IsSimplexPivot A b c B e'' B'' →
      c ⬝ᵥ basicSolution A b B'' ≤ c ⬝ᵥ basicSolution A b B'

lemma isLargestIncreaseSimplexPivot_def [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (B B' : Finset n) :
    IsLargestIncreaseSimplexPivot A b c B B' =
      ((∃ e, IsSimplexPivot A b c B e B') ∧
        ∀ e'' B'', IsSimplexPivot A b c B e'' B'' →
          c ⬝ᵥ basicSolution A b B'' ≤ c ⬝ᵥ basicSolution A b B') := by rfl

@[simp, grind =] lemma isLargestIncreaseSimplexPivot_iff [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {B B' : Finset n} :
    IsLargestIncreaseSimplexPivot A b c B B' ↔
      (∃ e, IsSimplexPivot A b c B e B') ∧
        ∀ e'' B'', IsSimplexPivot A b c B e'' B'' →
          c ⬝ᵥ basicSolution A b B'' ≤ c ⬝ᵥ basicSolution A b B' := by rfl

/-- Combined simplex pivot rule admitting Bland, Dantzig, or largest-increase pivots. -/
def IsCombinedSimplexPivot [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (b : m → ℝ) (c : n → ℝ) (order : n → ℕ) (B B' : Finset n) : Prop :=
  IsBlandSimplexPivot A b c order B B' ∨ IsDantzigSimplexPivot A b c B B' ∨
    IsLargestIncreaseSimplexPivot A b c B B'

lemma isCombinedSimplexPivot_def [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (b : m → ℝ) (c : n → ℝ) (order : n → ℕ) (B B' : Finset n) :
    IsCombinedSimplexPivot A b c order B B' =
      (IsBlandSimplexPivot A b c order B B' ∨ IsDantzigSimplexPivot A b c B B' ∨
        IsLargestIncreaseSimplexPivot A b c B B') := by rfl

@[simp, grind =] lemma isCombinedSimplexPivot_iff [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {order : n → ℕ} {B B' : Finset n} :
    IsCombinedSimplexPivot A b c order B B' ↔
      IsBlandSimplexPivot A b c order B B' ∨ IsDantzigSimplexPivot A b c B B' ∨
        IsLargestIncreaseSimplexPivot A b c B B' := by rfl

/-- A Bland simplex pivot is a combined simplex pivot. -/
theorem IsBlandSimplexPivot.to_isCombinedSimplexPivot [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {order : n → ℕ} {B B' : Finset n}
    (h : IsBlandSimplexPivot A b c order B B') :
    IsCombinedSimplexPivot A b c order B B' := Or.inl h

/-- A Dantzig simplex pivot is a combined simplex pivot. -/
theorem IsDantzigSimplexPivot.to_isCombinedSimplexPivot [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {order : n → ℕ} {B B' : Finset n}
    (h : IsDantzigSimplexPivot A b c B B') :
    IsCombinedSimplexPivot A b c order B B' := Or.inr (Or.inl h)

/-- A largest-increase simplex pivot is a combined simplex pivot. -/
theorem IsLargestIncreaseSimplexPivot.to_isCombinedSimplexPivot [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {order : n → ℕ}
    {B B' : Finset n} (h : IsLargestIncreaseSimplexPivot A b c B B') :
    IsCombinedSimplexPivot A b c order B B' := Or.inr (Or.inr h)

/-- A finite terminating simplex execution trace starting at `B₀` along step relation `step`,
ending at a basis with no entering variables. The number of pivots is `trace.length - 1`. -/
def IsSimplexRun [Fintype m] (A : Matrix m n ℝ) (c : n → ℝ)
    (step : Finset n → Finset n → Prop) (B₀ : Finset n) (trace : List (Finset n)) : Prop :=
  ∃ hne : trace ≠ [], trace.head hne = B₀ ∧ trace.IsChain step ∧
    ∀ e, ¬ IsEnteringVar A c (trace.getLast hne) e

lemma isSimplexRun_def [Fintype m] (A : Matrix m n ℝ) (c : n → ℝ)
    (step : Finset n → Finset n → Prop) (B₀ : Finset n) (trace : List (Finset n)) :
    IsSimplexRun A c step B₀ trace =
      (∃ hne : trace ≠ [], trace.head hne = B₀ ∧ trace.IsChain step ∧
        ∀ e, ¬ IsEnteringVar A c (trace.getLast hne) e) := by rfl

@[simp, grind =] lemma isSimplexRun_iff [Fintype m] {A : Matrix m n ℝ} {c : n → ℝ}
    {step : Finset n → Finset n → Prop} {B₀ : Finset n} {trace : List (Finset n)} :
    IsSimplexRun A c step B₀ trace ↔
      ∃ hne : trace ≠ [], trace.head hne = B₀ ∧ trace.IsChain step ∧
        ∀ e, ¬ IsEnteringVar A c (trace.getLast hne) e := by rfl

/-- At the terminal basis of a simplex run, all reduced costs are nonpositive. -/
theorem IsSimplexRun.simplexReducedCost_getLast_le_zero [Fintype m] {A : Matrix m n ℝ}
    {c : n → ℝ} {step : Finset n → Finset n → Prop} {B₀ : Finset n} {trace : List (Finset n)}
    (hrun : IsSimplexRun A c step B₀ trace) (hne : trace ≠ []) (e : n) :
    simplexReducedCost A c (trace.getLast hne) e ≤ 0 := by
  obtain ⟨_, _, _, hterm⟩ := hrun
  exact not_lt.mp fun hlt ↦ hterm e (isEnteringVar_iff.mpr hlt)

/-- If the terminal basis of a simplex run is feasible, its basic solution is primal optimal for
minimizing `(-c) ⬝ᵥ x`. -/
theorem IsSimplexRun.isPrimalOptimal_neg_getLast [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    {b : m → ℝ} {c : n → ℝ} {step : Finset n → Finset n → Prop} {B₀ : Finset n}
    {trace : List (Finset n)} (hrun : IsSimplexRun A c step B₀ trace) (hne : trace ≠ [])
    (hfeas : IsFeasibleBasis A b (trace.getLast hne)) :
    IsPrimalOptimal A b (-c) (basicSolution A b (trace.getLast hne)) :=
  hfeas.isPrimalOptimal_neg_of_forall_le_zero (hrun.simplexReducedCost_getLast_le_zero hne)

end PivotRules

/-! ### 5. Concrete nondegenerate `Fin 1` / `Fin 2` witness -/

section Witnesses

private noncomputable def witnessA : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)

private lemma isLPBasis_singleton_witnessA (j₀ : Fin 2) :
    IsLPBasis witnessA {j₀} := by
  rw [isLPBasis_iff]
  have happ : ∀ w : ({j₀} : Finset (Fin 2)) → ℝ,
      basisMap witnessA {j₀} w 0 = w ⟨j₀, Finset.mem_singleton_self j₀⟩ := fun w ↦ by
    rw [basisMap_apply, Matrix.mulVec, dotProduct, Finset.univ_unique
      (α := ({j₀} : Finset (Fin 2))), Finset.sum_singleton]
    have hdef : (default : ({j₀} : Finset (Fin 2))) = ⟨j₀, Finset.mem_singleton_self j₀⟩ :=
      Subsingleton.elim _ _
    rw [hdef]; simp [witnessA]
  refine ⟨fun u v huv ↦ ?_, fun y ↦ ⟨fun _ ↦ y 0, ?_⟩⟩
  · ext j
    have hj : j = ⟨j₀, Finset.mem_singleton_self j₀⟩ :=
      Subtype.ext (Finset.mem_singleton.mp j.2)
    rw [hj, ← happ u, ← happ v, congrFun huv 0]
  · ext i; rw [Fin.eq_zero i, happ]

private lemma basicSolution_witness_zero :
    basicSolution witnessA (fun _ ↦ (1 : ℝ)) {0} = ![1, 0] :=
  ((isLPBasis_singleton_witnessA 0).eq_basicSolution_of_support
    (by ext i; rw [Fin.eq_zero i]; simp [witnessA, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    (fun j hj ↦ by
      fin_cases j
      · exact (hj (Finset.mem_singleton_self 0)).elim
      · simp)).symm

private lemma basicSolution_witness_one :
    basicSolution witnessA (fun _ ↦ (1 : ℝ)) {1} = ![0, 1] :=
  ((isLPBasis_singleton_witnessA 1).eq_basicSolution_of_support
    (by ext i; rw [Fin.eq_zero i]; simp [witnessA, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    (fun j hj ↦ by
      fin_cases j
      · simp
      · exact (hj (Finset.mem_singleton_self 1)).elim)).symm

private lemma simplexDual_witness (j₀ : Fin 2) (c : Fin 2 → ℝ) :
    simplexDual witnessA c {j₀} = fun _ ↦ c j₀ :=
  ((isLPBasis_singleton_witnessA j₀).eq_simplexDual fun j hj ↦ by
    rw [Finset.mem_singleton.mp hj]; simp [witnessA, Matrix.mulVec, dotProduct]).symm

/-- Concrete nondegenerate `Fin 1` / `Fin 2` witness realizing `IsNondegenerateBasis`,
`IsBlandSimplexPivot`, `IsDantzigSimplexPivot`, `IsLargestIncreaseSimplexPivot`,
`IsSimplexRun`, and `IsPrimalOptimal` at the terminal basis `{1}`. -/
theorem exists_nondegenerate_simplex_pivot_witness_fin2 :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 1 → ℝ) (c : Fin 2 → ℝ) (B₀ B₁ : Finset (Fin 2)),
      IsNondegenerateBasis A b B₀ ∧ IsNondegenerateBasis A b B₁ ∧
        IsBlandSimplexPivot A b c Fin.val B₀ B₁ ∧ IsDantzigSimplexPivot A b c B₀ B₁ ∧
        IsLargestIncreaseSimplexPivot A b c B₀ B₁ ∧
        IsSimplexRun A c (IsCombinedSimplexPivot A b c Fin.val) B₀ [B₀, B₁] ∧
        IsPrimalOptimal A b (-c) (basicSolution A b B₁) := by
  let b : Fin 1 → ℝ := fun _ ↦ 1
  let c : Fin 2 → ℝ := ![1, 2]
  have hB0 : IsNondegenerateBasis witnessA b {0} := by
    rw [isNondegenerateBasis_iff, isFeasibleBasis_iff]
    refine ⟨⟨isLPBasis_singleton_witnessA 0, fun j ↦ ?_⟩, fun j hj ↦ ?_⟩ <;>
      rw [basicSolution_witness_zero]
    · fin_cases j <;> norm_num
    · rw [Finset.mem_singleton.mp hj]; norm_num
  have hB1 : IsNondegenerateBasis witnessA b {1} := by
    rw [isNondegenerateBasis_iff, isFeasibleBasis_iff]
    refine ⟨⟨isLPBasis_singleton_witnessA 1, fun j ↦ ?_⟩, fun j hj ↦ ?_⟩ <;>
      rw [basicSolution_witness_one]
    · fin_cases j <;> norm_num
    · rw [Finset.mem_singleton.mp hj]; norm_num
  have hrc0 : ∀ j : Fin 2, simplexReducedCost witnessA c {0} j = if j = 1 then 1 else 0 := by
    intro j; rw [simplexReducedCost_apply, simplexDual_witness 0 c]
    fin_cases j
    · simp [c, witnessA, Matrix.mulVec, dotProduct]
    · simp [c, witnessA, Matrix.mulVec, dotProduct]; norm_num
  have hrc1 : ∀ j : Fin 2, simplexReducedCost witnessA c {1} j ≤ 0 := fun j ↦ by
    rw [simplexReducedCost_apply, simplexDual_witness 1 c]
    fin_cases j <;> simp [c, witnessA, Matrix.mulVec, dotProduct]
  have hpiv1 : IsSimplexPivot witnessA b c {0} 1 {1} :=
    isSimplexPivot_iff.mpr ⟨hB0.isFeasibleBasis,
      isEnteringVar_iff.mpr (by rw [hrc0 1]; norm_num), 0, Finset.mem_singleton_self 0, by simp,
      hB1.isFeasibleBasis⟩
  have honly1 : ∀ {e' : Fin 2}, IsEnteringVar witnessA c {0} e' → e' = 1 := fun {e'} he' ↦ by
    rw [isEnteringVar_iff, hrc0] at he'
    fin_cases e'
    · simp at he'
    · rfl
  have hbland : IsBlandSimplexPivot witnessA b c Fin.val {0} {1} :=
    isBlandSimplexPivot_iff.mpr ⟨1, hpiv1, fun _ he' ↦ by rw [honly1 he']⟩
  have hdantzig : IsDantzigSimplexPivot witnessA b c {0} {1} :=
    isDantzigSimplexPivot_iff.mpr ⟨1, hpiv1, fun _ he' ↦ by rw [honly1 he']⟩
  have hlargest : IsLargestIncreaseSimplexPivot witnessA b c {0} {1} :=
    isLargestIncreaseSimplexPivot_iff.mpr ⟨⟨1, hpiv1⟩, fun _ _ hpiv'' ↦ by
      have he'' := honly1 hpiv''.isEnteringVar; subst he''
      rw [eq_of_isSimplexPivot_of_isNondegenerateBasis hB0 (Finset.mem_singleton_self 0)
        (by simp) hB1 hpiv'']⟩
  have hrun : IsSimplexRun witnessA c (IsCombinedSimplexPivot witnessA b c Fin.val) {0}
      [{0}, {1}] :=
    isSimplexRun_iff.mpr ⟨List.cons_ne_nil _ _, rfl,
      List.isChain_pair.mpr hbland.to_isCombinedSimplexPivot,
      fun e he ↦ (not_lt.mpr (hrc1 e)) (isEnteringVar_iff.mp he)⟩
  exact ⟨witnessA, b, c, {0}, {1}, hB0, hB1, hbland, hdantzig, hlargest, hrun,
    hB1.isFeasibleBasis.isPrimalOptimal_neg_of_forall_le_zero hrc1⟩

/-- Negative `Fin 1` / `Fin 2` non-tautology witness: `{0, 1}` is not an LP basis for the
1-by-2 all-ones matrix. -/
theorem exists_not_isLPBasis_fin2 :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (B : Finset (Fin 2)), ¬ IsLPBasis A B :=
  ⟨witnessA, Finset.univ, fun hB ↦ by have hcard := hB.card_eq; simp at hcard⟩

end Witnesses

end LinearProgramming
