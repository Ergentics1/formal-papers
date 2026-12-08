module

public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT.Basic
public import PaperLib.LinearAlgebra.Matrix.BlockTriangularRank
public import PaperLib.Optimization.LinearProgramming.RobustDuality

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Finite-Horizon Output-Feedback Q-Parameterization and Block-Causal Matrix Algebra

This module develops finite-horizon control-theoretic infrastructure for linear
discrete-time plants with causal affine output feedback, block lower-triangular matrices, the
exact Youla / Q-parameterization bijection $(F, f) \leftrightarrow (Q, r)$ over commutative rings,
Hennet's polyhedral containment characterization (including nonemptiness sharpness), and Big-$M$
zero-indicator linearizations:

1. **Block lower-triangular and strictly block lower-triangular matrices**:
   builds on `Matrix.IsBlockLowerTriangular` (from `BlockToeplitzDFT.Basic`) and defines
   `Matrix.IsStrictBlockLowerTriangular` on `Matrix (Fin T × m) (Fin T × n) R`, connected to
   `Matrix.IsLowerBlockTriangularBy Prod.fst Prod.fst`, with nilpotency (`N ^ T = 0`) and explicit
   Neumann-series invertibility (`IsUnit (1 - N)` and `IsUnit (1 + N)`) for every strictly block
   lower-triangular matrix `N`.
2. **Finite-horizon lifted system matrices**:
   - State propagation `Matrix.statePropMatrix` ($J : \mathrm{Fin}\,(T+1) \times n_x \times n_x$),
   - Process-noise Toeplitz matrix `Matrix.disturbanceToeplitzMatrix` ($H$),
   - Input Toeplitz matrix `Matrix.inputToeplitzMatrix` ($S = H (I_T \otimes B)$),
   - Output lifting `Matrix.outputLiftMatrix` ($\bar{C} = [I_T \otimes C \;\; 0]$),
   - Performance lifting `Matrix.perfLiftMatrix` ($\bar{D} = I_{T+1} \otimes D$),
   and the fundamental strict-causality property
   `Matrix.isStrictBlockLowerTriangular_outputLift_mul_inputToeplitz`
   ($\bar{C} S$ is strictly block lower triangular).
3. **Exact finite-horizon Q-parameterization**:
   - `Matrix.qParamGain` ($Q = F (1 - \bar{C} S F)^{-1}$),
   - `Matrix.qParamOffset` ($r = (1 + Q \bar{C} S) f$),
   - `Matrix.qParamInvGain` ($F = (1 + Q \bar{C} S)^{-1} Q$),
   - `Matrix.qParamInvOffset` ($f = (1 + Q \bar{C} S)^{-1} r$),
   preserving block lower triangularity and satisfying exact mutual-inverse identities over any
   commutative ring `R`, together with the closed-loop trajectory unwinding
   $x = (H + S Q \bar{C} H) w + S Q v + (I + S Q \bar{C}) J x_0 + S r$ and
   $u = Q \bar{C} H w + Q v + Q \bar{C} J x_0 + r$.
4. **Hennet's polyhedral containment lemma**:
   `Matrix.matrixPolyhedron_subset_iff` over linearly ordered fields assuming nonemptiness of the
   inner polyhedron, plus an explicit empty-polyhedron counterexample proving sharpness of
   nonemptiness.
5. **Big-$M$ zero-indicator equivalence**:
   `Matrix.eq_zero_of_binary_abs_le` and `Matrix.indicator_zero_iff_exists_bigM` over linearly
   ordered rings.

## Main declarations

- `Matrix.IsStrictBlockLowerTriangular`,
  `Matrix.isBlockLowerTriangular_iff_isLowerBlockTriangularBy`,
  `Matrix.IsStrictBlockLowerTriangular.pow_eq_zero`,
  `Matrix.IsStrictBlockLowerTriangular.isUnit_one_sub`,
  `Matrix.IsStrictBlockLowerTriangular.isUnit_one_add`,
  `Matrix.IsStrictBlockLowerTriangular.isBlockLowerTriangular_one_sub_inv`,
  `Matrix.IsStrictBlockLowerTriangular.isBlockLowerTriangular_one_add_inv`.
- `Matrix.statePropMatrix`, `Matrix.disturbanceToeplitzMatrix`, `Matrix.inputToeplitzMatrix`,
  `Matrix.outputLiftMatrix`, `Matrix.perfLiftMatrix`,
  `Matrix.isStrictBlockLowerTriangular_outputLift_mul_inputToeplitz`.
- `Matrix.qParamGain`, `Matrix.qParamOffset`, `Matrix.qParamInvGain`, `Matrix.qParamInvOffset`,
  `Matrix.isBlockLowerTriangular_qParamGain`, `Matrix.isBlockLowerTriangular_qParamInvGain`,
  `Matrix.qParamInvGain_qParamGain`, `Matrix.qParamGain_qParamInvGain`,
  `Matrix.qParamInvOffset_qParamOffset`, `Matrix.qParamOffset_qParamInvOffset`,
  `Matrix.closedLoopState_eq_qParam`, `Matrix.closedLoopInput_eq_qParam`.
- `Matrix.matrixPolyhedron_subset_iff`, `Matrix.exists_matrixPolyhedron_subset_not_exists_lambda`.
- `Matrix.indicator_zero_iff_exists_bigM`, `Matrix.exists_qParam_fin_two_witness`.
-/

@[expose] public section

namespace Matrix

/-! ### 1. Block lower-triangular and strictly block lower-triangular matrices -/

section BlockLowerTriangular

variable {T : ℕ} {m n p R : Type*}

/-- `Matrix.IsBlockLowerTriangular` coincides with `Matrix.IsLowerBlockTriangularBy Prod.fst
Prod.fst`. -/
theorem isBlockLowerTriangular_iff_isLowerBlockTriangularBy [Zero R]
    {M : Matrix (Fin T × m) (Fin T × n) R} :
    M.IsBlockLowerTriangular ↔ M.IsLowerBlockTriangularBy Prod.fst Prod.fst := by
  constructor
  · intro h ⟨t, i⟩ ⟨τ, j⟩ hlt
    exact h t τ i j hlt
  · intro h t τ i j hlt
    exact h (t, i) (τ, j) hlt

/-- A block matrix `M : Matrix (Fin T × m) (Fin T × n) R` is *strictly block lower triangular* if
`M (t, i) (τ, j) = 0` whenever `t ≤ τ` (strict causality across `Fin T`). -/
def IsStrictBlockLowerTriangular [Zero R] (M : Matrix (Fin T × m) (Fin T × n) R) : Prop :=
  ∀ (t τ : Fin T) (i : m) (j : n), t ≤ τ → M (t, i) (τ, j) = 0

/-- Definitional unfolding of `Matrix.IsStrictBlockLowerTriangular`. -/
lemma isStrictBlockLowerTriangular_def [Zero R] (M : Matrix (Fin T × m) (Fin T × n) R) :
    M.IsStrictBlockLowerTriangular =
      ∀ (t τ : Fin T) (i : m) (j : n), t ≤ τ → M (t, i) (τ, j) = 0 :=
  rfl

/-- Characterization of `Matrix.IsStrictBlockLowerTriangular`. -/
@[simp, grind =]
lemma isStrictBlockLowerTriangular_iff [Zero R] {M : Matrix (Fin T × m) (Fin T × n) R} :
    M.IsStrictBlockLowerTriangular ↔
      ∀ (t τ : Fin T) (i : m) (j : n), t ≤ τ → M (t, i) (τ, j) = 0 :=
  Iff.rfl

/-- Every strictly block lower-triangular matrix is block lower triangular. -/
theorem IsStrictBlockLowerTriangular.isBlockLowerTriangular [Zero R]
    {M : Matrix (Fin T × m) (Fin T × n) R} (hM : M.IsStrictBlockLowerTriangular) :
    M.IsBlockLowerTriangular :=
  fun t τ i j hlt ↦ hM t τ i j hlt.le

/-- The zero matrix is strictly block lower triangular. -/
lemma isStrictBlockLowerTriangular_zero [Zero R] :
    (0 : Matrix (Fin T × m) (Fin T × n) R).IsStrictBlockLowerTriangular :=
  fun _ _ _ _ _ ↦ rfl

/-- Strictly block lower-triangular matrices are closed under addition. -/
lemma IsStrictBlockLowerTriangular.add [AddZeroClass R] {A B : Matrix (Fin T × m) (Fin T × n) R}
    (hA : A.IsStrictBlockLowerTriangular) (hB : B.IsStrictBlockLowerTriangular) :
    (A + B).IsStrictBlockLowerTriangular := by
  intro t τ i j hle
  simp [hA t τ i j hle, hB t τ i j hle]

/-- Strictly block lower-triangular matrices are closed under negation. -/
lemma IsStrictBlockLowerTriangular.neg [AddGroup R] {A : Matrix (Fin T × m) (Fin T × n) R}
    (hA : A.IsStrictBlockLowerTriangular) : (-A).IsStrictBlockLowerTriangular := by
  intro t τ i j hle
  simp [hA t τ i j hle]

/-- Product of a strictly block lower-triangular matrix on the left and a block lower-triangular
matrix on the right is strictly block lower triangular. -/
theorem IsStrictBlockLowerTriangular.mul_left [Semiring R] [Fintype n]
    {A : Matrix (Fin T × m) (Fin T × n) R} {B : Matrix (Fin T × n) (Fin T × p) R}
    (hA : A.IsStrictBlockLowerTriangular) (hB : B.IsBlockLowerTriangular) :
    (A * B).IsStrictBlockLowerTriangular := by
  intro t τ i j hle
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun ⟨s, k⟩ _ ↦ ?_
  by_cases hts : t ≤ s
  · rw [hA t s i k hts, zero_mul]
  · have hsτ : s < τ := lt_of_lt_of_le (not_le.mp hts) hle
    rw [hB s τ k j hsτ, mul_zero]

/-- Product of a block lower-triangular matrix on the left and a strictly block lower-triangular
matrix on the right is strictly block lower triangular. -/
theorem IsStrictBlockLowerTriangular.mul_right [Semiring R] [Fintype n]
    {A : Matrix (Fin T × m) (Fin T × n) R} {B : Matrix (Fin T × n) (Fin T × p) R}
    (hA : A.IsBlockLowerTriangular) (hB : B.IsStrictBlockLowerTriangular) :
    (A * B).IsStrictBlockLowerTriangular := by
  intro t τ i j hle
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun ⟨s, k⟩ _ ↦ ?_
  by_cases hts : t < s
  · rw [hA t s i k hts, zero_mul]
  · have hsτ : s ≤ τ := le_trans (not_lt.mp hts) hle
    rw [hB s τ k j hsτ, mul_zero]

/-- Every power of a block lower-triangular matrix is block lower triangular. -/
theorem IsBlockLowerTriangular.pow [Semiring R] [Fintype m] [DecidableEq m]
    {A : Matrix (Fin T × m) (Fin T × m) R} (hA : A.IsBlockLowerTriangular) (k : ℕ) :
    (A ^ k).IsBlockLowerTriangular := by
  induction k with
  | zero => exact isBlockLowerTriangular_one
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul hA

/-- For a strictly block lower-triangular matrix `N`, the entry `(N ^ k) (t, i) (τ, j)` vanishes
whenever `t.val < τ.val + k`. -/
theorem IsStrictBlockLowerTriangular.pow_apply_eq_zero [Semiring R] [Fintype m] [DecidableEq m]
    {N : Matrix (Fin T × m) (Fin T × m) R} (hN : N.IsStrictBlockLowerTriangular) :
    ∀ k (t τ : Fin T) (i j : m), t.val < τ.val + k → (N ^ k) (t, i) (τ, j) = 0
  | 0, t, τ, i, j, hlt => by
    rw [pow_zero, Matrix.one_apply]
    have hne : (t, i) ≠ (τ, j) := fun h ↦ by
      have : t.val = τ.val := congrArg (fun p : Fin T × m ↦ p.1.val) h
      omega
    simp [hne]
  | k + 1, t, τ, i, j, hlt => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun ⟨s, l⟩ _ ↦ ?_
    by_cases hs : s.val ≤ τ.val
    · rw [hN s τ l j (Fin.le_def.mpr hs), mul_zero]
    · have hts : t.val < s.val + k := by omega
      rw [hN.pow_apply_eq_zero k t s i l hts, zero_mul]

/-- Every strictly block lower-triangular matrix on `Fin T × m` is nilpotent of index at most `T`:
`N ^ T = 0`. -/
theorem IsStrictBlockLowerTriangular.pow_eq_zero [Semiring R] [Fintype m] [DecidableEq m]
    {N : Matrix (Fin T × m) (Fin T × m) R} (hN : N.IsStrictBlockLowerTriangular) :
    N ^ T = 0 := by
  ext ⟨t, i⟩ ⟨τ, j⟩
  exact hN.pow_apply_eq_zero T t τ i j (by omega)

/-- Finite Neumann series $\sum_{k=0}^{T-1} N^k$ for a block matrix on `Fin T × m`. -/
def neumannSum [Semiring R] [Fintype m] [DecidableEq m]
    (N : Matrix (Fin T × m) (Fin T × m) R) : Matrix (Fin T × m) (Fin T × m) R :=
  ∑ k ∈ Finset.range T, N ^ k

/-- Definitional unfolding of `Matrix.neumannSum`. -/
lemma neumannSum_def [Semiring R] [Fintype m] [DecidableEq m]
    (N : Matrix (Fin T × m) (Fin T × m) R) :
    neumannSum N = ∑ k ∈ Finset.range T, N ^ k :=
  rfl

/-- `Matrix.neumannSum N` is block lower triangular whenever `N` is strictly block lower
triangular. -/
theorem IsStrictBlockLowerTriangular.isBlockLowerTriangular_neumannSum [Semiring R] [Fintype m]
    [DecidableEq m] {N : Matrix (Fin T × m) (Fin T × m) R}
    (hN : N.IsStrictBlockLowerTriangular) :
    (neumannSum N).IsBlockLowerTriangular := by
  intro t τ i j hlt
  rw [neumannSum_def, Matrix.sum_apply]
  exact Finset.sum_eq_zero fun k _ ↦ hN.isBlockLowerTriangular.pow k t τ i j hlt

/-- Left Neumann-series inverse identity `(1 - N) * neumannSum N = 1` for strictly block
lower-triangular `N`. -/
theorem IsStrictBlockLowerTriangular.one_sub_mul_neumannSum [Ring R] [Fintype m] [DecidableEq m]
    {N : Matrix (Fin T × m) (Fin T × m) R} (hN : N.IsStrictBlockLowerTriangular) :
    (1 - N) * neumannSum N = 1 := by
  have htel : ∀ d : ℕ, (1 - N) * ∑ k ∈ Finset.range d, N ^ k = 1 - N ^ d := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, mul_add, ih, sub_mul, Matrix.one_mul, ← pow_succ']
      abel
  rw [neumannSum_def, htel T, hN.pow_eq_zero, sub_zero]

/-- Right Neumann-series inverse identity `neumannSum N * (1 - N) = 1` for strictly block
lower-triangular `N`. -/
theorem IsStrictBlockLowerTriangular.neumannSum_mul_one_sub [Ring R] [Fintype m] [DecidableEq m]
    {N : Matrix (Fin T × m) (Fin T × m) R} (hN : N.IsStrictBlockLowerTriangular) :
    neumannSum N * (1 - N) = 1 := by
  have hcomm : N * neumannSum N = neumannSum N * N := by
    rw [neumannSum_def, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← pow_succ', ← pow_succ]
  calc
    neumannSum N * (1 - N) = neumannSum N - neumannSum N * N := by rw [mul_sub, Matrix.mul_one]
    _ = neumannSum N - N * neumannSum N := by rw [hcomm]
    _ = (1 - N) * neumannSum N := by rw [sub_mul, Matrix.one_mul]
    _ = 1 := hN.one_sub_mul_neumannSum

/-- For strictly block lower-triangular `N` over a ring, `1 - N` is a unit. -/
theorem IsStrictBlockLowerTriangular.isUnit_one_sub [Ring R] [Fintype m] [DecidableEq m]
    {N : Matrix (Fin T × m) (Fin T × m) R} (hN : N.IsStrictBlockLowerTriangular) :
    IsUnit (1 - N) :=
  ⟨⟨1 - N, neumannSum N, hN.one_sub_mul_neumannSum, hN.neumannSum_mul_one_sub⟩, rfl⟩

/-- For strictly block lower-triangular `N` over a ring, `1 + N` is a unit. -/
theorem IsStrictBlockLowerTriangular.isUnit_one_add [Ring R] [Fintype m] [DecidableEq m]
    {N : Matrix (Fin T × m) (Fin T × m) R} (hN : N.IsStrictBlockLowerTriangular) :
    IsUnit (1 + N) := by
  simpa [sub_neg_eq_add] using hN.neg.isUnit_one_sub

/-- Over a commutative ring, `(1 - N)⁻¹ = neumannSum N` for strictly block lower-triangular `N`. -/
theorem IsStrictBlockLowerTriangular.one_sub_inv_eq_neumannSum [CommRing R] [Fintype m]
    [DecidableEq m] {N : Matrix (Fin T × m) (Fin T × m) R}
    (hN : N.IsStrictBlockLowerTriangular) :
    (1 - N)⁻¹ = neumannSum N := by
  have hdet : IsUnit (1 - N).det := (isUnit_iff_isUnit_det (1 - N)).mp hN.isUnit_one_sub
  calc
    (1 - N)⁻¹ = (1 - N)⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = (1 - N)⁻¹ * ((1 - N) * neumannSum N) := by rw [hN.one_sub_mul_neumannSum]
    _ = ((1 - N)⁻¹ * (1 - N)) * neumannSum N := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * neumannSum N := by rw [nonsing_inv_mul _ hdet]
    _ = neumannSum N := Matrix.one_mul _

/-- Over a commutative ring, `(1 + N)⁻¹ = neumannSum (-N)` for strictly block lower-triangular
`N`. -/
theorem IsStrictBlockLowerTriangular.one_add_inv_eq_neumannSum [CommRing R] [Fintype m]
    [DecidableEq m] {N : Matrix (Fin T × m) (Fin T × m) R}
    (hN : N.IsStrictBlockLowerTriangular) :
    (1 + N)⁻¹ = neumannSum (-N) := by
  simpa [sub_neg_eq_add] using hN.neg.one_sub_inv_eq_neumannSum

/-- Over a commutative ring, `(1 - N)⁻¹` is block lower triangular for strictly block
lower-triangular `N`. -/
theorem IsStrictBlockLowerTriangular.isBlockLowerTriangular_one_sub_inv [CommRing R] [Fintype m]
    [DecidableEq m] {N : Matrix (Fin T × m) (Fin T × m) R}
    (hN : N.IsStrictBlockLowerTriangular) :
    ((1 - N)⁻¹).IsBlockLowerTriangular := by
  rw [hN.one_sub_inv_eq_neumannSum]
  exact hN.isBlockLowerTriangular_neumannSum

/-- Over a commutative ring, `(1 + N)⁻¹` is block lower triangular for strictly block
lower-triangular `N`. -/
theorem IsStrictBlockLowerTriangular.isBlockLowerTriangular_one_add_inv [CommRing R] [Fintype m]
    [DecidableEq m] {N : Matrix (Fin T × m) (Fin T × m) R}
    (hN : N.IsStrictBlockLowerTriangular) :
    ((1 + N)⁻¹).IsBlockLowerTriangular := by
  rw [hN.one_add_inv_eq_neumannSum]
  exact hN.neg.isBlockLowerTriangular_neumannSum

end BlockLowerTriangular

/-! ### 2. Finite-horizon lifted system matrices -/

section LiftedMatrices

variable {T : ℕ} {n_x n_u n_y n_z R : Type*}

/-- State propagation matrix $J \in R^{((T+1) \times n_x) \times n_x}$ with block $t$ equal to
$A^t$. -/
def statePropMatrix [Semiring R] [Fintype n_x] [DecidableEq n_x] (T : ℕ)
    (A : Matrix n_x n_x R) : Matrix (Fin (T + 1) × n_x) n_x R :=
  Matrix.of fun ⟨t, i⟩ j ↦ (A ^ t.val) i j

/-- Definitional unfolding of `Matrix.statePropMatrix`. -/
lemma statePropMatrix_def [Semiring R] [Fintype n_x] [DecidableEq n_x] (T : ℕ)
    (A : Matrix n_x n_x R) :
    statePropMatrix T A = Matrix.of fun ⟨t, i⟩ j ↦ (A ^ t.val) i j :=
  rfl

/-- Entry evaluation of `Matrix.statePropMatrix`. -/
@[simp, grind =]
lemma statePropMatrix_apply [Semiring R] [Fintype n_x] [DecidableEq n_x] (T : ℕ)
    (A : Matrix n_x n_x R) (p : Fin (T + 1) × n_x) (j : n_x) :
    statePropMatrix T A p j = (A ^ p.1.val) p.2 j :=
  rfl

/-- Process-noise lower block-Toeplitz matrix $H \in R^{((T+1) \times n_x) \times (T \times n_x)}$
whose $(t, \tau)$-block is $A^{t - 1 - \tau}$ for $\tau < t$ and $0$ otherwise. -/
def disturbanceToeplitzMatrix [Semiring R] [Fintype n_x] [DecidableEq n_x] (T : ℕ)
    (A : Matrix n_x n_x R) : Matrix (Fin (T + 1) × n_x) (Fin T × n_x) R :=
  Matrix.of fun ⟨t, i⟩ ⟨τ, j⟩ ↦ if τ.val < t.val then (A ^ (t.val - 1 - τ.val)) i j else 0

/-- Definitional unfolding of `Matrix.disturbanceToeplitzMatrix`. -/
lemma disturbanceToeplitzMatrix_def [Semiring R] [Fintype n_x] [DecidableEq n_x] (T : ℕ)
    (A : Matrix n_x n_x R) :
    disturbanceToeplitzMatrix T A =
      Matrix.of fun ⟨t, i⟩ ⟨τ, j⟩ ↦ if τ.val < t.val then (A ^ (t.val - 1 - τ.val)) i j else 0 :=
  rfl

/-- Entry evaluation of `Matrix.disturbanceToeplitzMatrix`. -/
@[simp, grind =]
lemma disturbanceToeplitzMatrix_apply [Semiring R] [Fintype n_x] [DecidableEq n_x] (T : ℕ)
    (A : Matrix n_x n_x R) (p : Fin (T + 1) × n_x) (q : Fin T × n_x) :
    disturbanceToeplitzMatrix T A p q =
      if q.1.val < p.1.val then (A ^ (p.1.val - 1 - q.1.val)) p.2 q.2 else 0 :=
  rfl

/-- Input lower block-Toeplitz matrix $S \in R^{((T+1) \times n_x) \times (T \times n_u)}$ whose
$(t, \tau)$-block is $A^{t - 1 - \tau} B$ for $\tau < t$ and $0$ otherwise. -/
def inputToeplitzMatrix [Semiring R] [Fintype n_x] [DecidableEq n_x] (T : ℕ)
    (A : Matrix n_x n_x R) (B : Matrix n_x n_u R) : Matrix (Fin (T + 1) × n_x) (Fin T × n_u) R :=
  Matrix.of fun ⟨t, i⟩ ⟨τ, j⟩ ↦ if τ.val < t.val then (A ^ (t.val - 1 - τ.val) * B) i j else 0

/-- Definitional unfolding of `Matrix.inputToeplitzMatrix`. -/
lemma inputToeplitzMatrix_def [Semiring R] [Fintype n_x] [DecidableEq n_x] (T : ℕ)
    (A : Matrix n_x n_x R) (B : Matrix n_x n_u R) :
    inputToeplitzMatrix T A B =
      Matrix.of fun ⟨t, i⟩ ⟨τ, j⟩ ↦
        if τ.val < t.val then (A ^ (t.val - 1 - τ.val) * B) i j else 0 :=
  rfl

/-- Entry evaluation of `Matrix.inputToeplitzMatrix`. -/
@[simp, grind =]
lemma inputToeplitzMatrix_apply [Semiring R] [Fintype n_x] [DecidableEq n_x] (T : ℕ)
    (A : Matrix n_x n_x R) (B : Matrix n_x n_u R) (p : Fin (T + 1) × n_x) (q : Fin T × n_u) :
    inputToeplitzMatrix T A B p q =
      if q.1.val < p.1.val then (A ^ (p.1.val - 1 - q.1.val) * B) p.2 q.2 else 0 :=
  rfl

/-- Output lifting matrix $\bar{C} = [I_T \otimes C \;\; 0] \in R^{(T \times n_y) \times
((T+1) \times n_x)}$ mapping a state trajectory $(x_0, \dots, x_T)$ to $(C x_0, \dots,
C x_{T-1})$. -/
def outputLiftMatrix [Zero R] (T : ℕ) (C : Matrix n_y n_x R) :
    Matrix (Fin T × n_y) (Fin (T + 1) × n_x) R :=
  Matrix.of fun ⟨t, i⟩ ⟨τ, j⟩ ↦ if t.val = τ.val then C i j else 0

/-- Definitional unfolding of `Matrix.outputLiftMatrix`. -/
lemma outputLiftMatrix_def [Zero R] (T : ℕ) (C : Matrix n_y n_x R) :
    outputLiftMatrix T C = Matrix.of fun ⟨t, i⟩ ⟨τ, j⟩ ↦ if t.val = τ.val then C i j else 0 :=
  rfl

/-- Entry evaluation of `Matrix.outputLiftMatrix`. -/
@[simp, grind =]
lemma outputLiftMatrix_apply [Zero R] (T : ℕ) (C : Matrix n_y n_x R)
    (p : Fin T × n_y) (q : Fin (T + 1) × n_x) :
    outputLiftMatrix T C p q = if p.1.val = q.1.val then C p.2 q.2 else 0 :=
  rfl

/-- Performance lifting matrix $\bar{D} = I_{T+1} \otimes D \in R^{((T+1) \times n_z) \times
((T+1) \times n_x)}$. -/
def perfLiftMatrix [Zero R] (T : ℕ) (D : Matrix n_z n_x R) :
    Matrix (Fin (T + 1) × n_z) (Fin (T + 1) × n_x) R :=
  blockDiagRepeat (κ := Fin (T + 1)) D

/-- Definitional unfolding of `Matrix.perfLiftMatrix`. -/
lemma perfLiftMatrix_def [Zero R] (T : ℕ) (D : Matrix n_z n_x R) :
    perfLiftMatrix T D = blockDiagRepeat (κ := Fin (T + 1)) D :=
  rfl

/-- Entry evaluation of `Matrix.perfLiftMatrix`. -/
@[simp, grind =]
lemma perfLiftMatrix_apply [Zero R] (T : ℕ) (D : Matrix n_z n_x R)
    (p : Fin (T + 1) × n_z) (q : Fin (T + 1) × n_x) :
    perfLiftMatrix T D p q = if p.1 = q.1 then D p.2 q.2 else 0 :=
  rfl

/-- Action of `outputLiftMatrix T C` on a stacked state trajectory `stackVec x`. -/
theorem outputLiftMatrix_mulVec_stackVec [Semiring R] [Fintype n_x] (T : ℕ)
    (C : Matrix n_y n_x R) (x : Fin (T + 1) → n_x → R) :
    outputLiftMatrix T C *ᵥ stackVec x = stackVec fun t : Fin T ↦ C *ᵥ x t.castSucc := by
  ext ⟨t, i⟩
  simp only [mulVec, dotProduct, outputLiftMatrix_apply, stackVec_apply, Fintype.sum_prod_type,
    ite_mul, zero_mul]
  rw [Finset.sum_eq_single t.castSucc]
  · simp [Fin.val_castSucc]
  · intro τ _ hτ
    have hne : t.val ≠ τ.val := fun h ↦ hτ (Fin.ext (by simpa [Fin.val_castSucc] using h.symm))
    simp [hne]
  · intro ht
    exact False.elim (ht (Finset.mem_univ _))

/-- Action of `perfLiftMatrix T D` on a stacked state trajectory `stackVec x`. -/
theorem perfLiftMatrix_mulVec_stackVec [Semiring R] [Fintype n_x] (T : ℕ)
    (D : Matrix n_z n_x R) (x : Fin (T + 1) → n_x → R) :
    perfLiftMatrix T D *ᵥ stackVec x = stackVec fun t : Fin (T + 1) ↦ D *ᵥ x t :=
  blockDiagRepeat_mulVec_stackVec D x

/-- The input-to-output Toeplitz product $\bar{C} S$ has $(t, \tau)$-block $C A^{t - 1 - \tau} B$
for $\tau < t$ and $0$ otherwise. -/
theorem outputLiftMatrix_mul_inputToeplitzMatrix_apply [Semiring R] [Fintype n_x] [DecidableEq n_x]
    (T : ℕ) (A : Matrix n_x n_x R) (B : Matrix n_x n_u R) (C : Matrix n_y n_x R)
    (t τ : Fin T) (i : n_y) (j : n_u) :
    (outputLiftMatrix T C * inputToeplitzMatrix T A B) (t, i) (τ, j) =
      if τ.val < t.val then (C * (A ^ (t.val - 1 - τ.val) * B)) i j else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [outputLiftMatrix_apply, inputToeplitzMatrix_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single t.castSucc]
  · simp only [Fin.val_castSucc, ↓reduceIte]
    by_cases hlt : τ.val < t.val
    · simp [hlt, Matrix.mul_apply]
    · simp [hlt]
  · intro s _ hs
    have hne : t.val ≠ s.val := fun h ↦ hs (Fin.ext (by simpa [Fin.val_castSucc] using h.symm))
    simp [hne]
  · intro ht
    exact False.elim (ht (Finset.mem_univ _))

/-- **Strict causality of $\bar{C} S$**: the matrix
`outputLiftMatrix T C * inputToeplitzMatrix T A B` is strictly block lower triangular. -/
theorem isStrictBlockLowerTriangular_outputLift_mul_inputToeplitz [Semiring R] [Fintype n_x]
    [DecidableEq n_x] (T : ℕ) (A : Matrix n_x n_x R) (B : Matrix n_x n_u R)
    (C : Matrix n_y n_x R) :
    (outputLiftMatrix T C * inputToeplitzMatrix T A B).IsStrictBlockLowerTriangular := by
  intro t τ i j hle
  rw [outputLiftMatrix_mul_inputToeplitzMatrix_apply]
  have hnot : ¬ τ.val < t.val := Nat.not_lt.mpr (Fin.le_def.mp hle)
  simp [hnot]

/-- Finite-horizon state trajectory equation: if $x_0$ is given and
$x_{t+1} = A x_t + B u_t + w_t$ for all $t : \mathrm{Fin}\,T$, then the stacked trajectory
satisfies $x = J x_0 + S u + H w$. -/
theorem stackVec_state_eq_lifted [CommSemiring R] [Fintype n_x] [DecidableEq n_x] [Fintype n_u]
    (T : ℕ) (A : Matrix n_x n_x R) (B : Matrix n_x n_u R)
    (x : Fin (T + 1) → n_x → R) (u : Fin T → n_u → R) (w : Fin T → n_x → R)
    (hdyn : ∀ t : Fin T, x t.succ = A *ᵥ x t.castSucc + B *ᵥ u t + w t) :
    stackVec x =
      statePropMatrix T A *ᵥ x 0 + inputToeplitzMatrix T A B *ᵥ stackVec u +
        disturbanceToeplitzMatrix T A *ᵥ stackVec w := by
  have hrec : ∀ k (hk : k < T + 1),
      x ⟨k, hk⟩ =
        (A ^ k) *ᵥ x 0 +
          ∑ τ : Fin T,
            if τ.val < k then (A ^ (k - 1 - τ.val) * B) *ᵥ u τ + (A ^ (k - 1 - τ.val)) *ᵥ w τ
            else 0 := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp [show (⟨0, hk⟩ : Fin (T + 1)) = 0 from rfl]
    | succ k ih =>
      intro hk
      have hkT : k < T := Nat.lt_of_succ_lt_succ hk
      have hstep := hdyn ⟨k, hkT⟩
      have hsucc : (⟨k, hkT⟩ : Fin T).succ = ⟨k + 1, hk⟩ := rfl
      have hcast : (⟨k, hkT⟩ : Fin T).castSucc = ⟨k, Nat.lt_of_succ_lt hk⟩ := rfl
      rw [hsucc, hcast] at hstep
      rw [hstep, ih (Nat.lt_of_succ_lt hk), mulVec_add, mulVec_mulVec, ← pow_succ']
      have hmulSum :
          A *ᵥ (∑ τ : Fin T,
            if τ.val < k then (A ^ (k - 1 - τ.val) * B) *ᵥ u τ + (A ^ (k - 1 - τ.val)) *ᵥ w τ
            else 0) =
          ∑ τ : Fin T,
            if τ.val < k then
              (A ^ (k - τ.val) * B) *ᵥ u τ + (A ^ (k - τ.val)) *ᵥ w τ
            else 0 := by
        rw [show A *ᵥ _ = ∑ τ : Fin T, A *ᵥ _ from map_sum A.mulVecLin _ _]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        by_cases hτ : τ.val < k
        · simp only [hτ, ↓reduceIte, mulVec_add, mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ']
          rw [show k - 1 - τ.val + 1 = k - τ.val by omega]
        · simp [hτ]
      rw [hmulSum]
      have hsplit :
          ∑ τ : Fin T,
            (if τ.val < k + 1 then (A ^ (k - τ.val) * B) *ᵥ u τ + (A ^ (k - τ.val)) *ᵥ w τ
              else 0) =
          (∑ τ : Fin T,
            if τ.val < k then (A ^ (k - τ.val) * B) *ᵥ u τ + (A ^ (k - τ.val)) *ᵥ w τ
            else 0) + (B *ᵥ u ⟨k, hkT⟩ + w ⟨k, hkT⟩) := by
        have hdecomp :
            ∀ τ : Fin T,
              (if τ.val < k + 1 then (A ^ (k - τ.val) * B) *ᵥ u τ + (A ^ (k - τ.val)) *ᵥ w τ
                else 0) =
              (if τ.val < k then (A ^ (k - τ.val) * B) *ᵥ u τ + (A ^ (k - τ.val)) *ᵥ w τ
                else 0) +
              (if τ = ⟨k, hkT⟩ then B *ᵥ u ⟨k, hkT⟩ + w ⟨k, hkT⟩ else 0) := by
          intro τ
          by_cases hlt : τ.val < k
          · have hne : τ ≠ ⟨k, hkT⟩ := fun h ↦ by simp [h] at hlt
            simp [hlt, Nat.lt_succ_of_lt hlt, hne]
          · by_cases heq : τ = ⟨k, hkT⟩
            · subst heq
              simp
            · have hnot : ¬ τ.val < k + 1 := by
                have hne : τ.val ≠ k := fun h ↦ heq (Fin.ext h)
                omega
              simp [hlt, heq, hnot]
        simp_rw [hdecomp, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp only [Nat.add_sub_cancel]
      rw [hsplit]
      ac_rfl
  ext ⟨t, i⟩
  have ht := congrFun (hrec t.val t.isLt) i
  simp only [stackVec_apply, Pi.add_apply, mulVec, dotProduct, statePropMatrix_apply,
    inputToeplitzMatrix_apply, disturbanceToeplitzMatrix_apply, Fintype.sum_prod_type] at ht ⊢
  rw [Finset.sum_apply] at ht
  have hS :
      (∑ τ : Fin T, ∑ j : n_u,
        (if τ.val < t.val then (A ^ (t.val - 1 - τ.val) * B) i j else 0) * u τ j) =
      ∑ τ : Fin T, if τ.val < t.val then ((A ^ (t.val - 1 - τ.val) * B) *ᵥ u τ) i else 0 := by
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    by_cases hτ : τ.val < t.val <;> simp [hτ, mulVec, dotProduct]
  have hH :
      (∑ τ : Fin T, ∑ j : n_x,
        (if τ.val < t.val then (A ^ (t.val - 1 - τ.val)) i j else 0) * w τ j) =
      ∑ τ : Fin T, if τ.val < t.val then ((A ^ (t.val - 1 - τ.val)) *ᵥ w τ) i else 0 := by
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    by_cases hτ : τ.val < t.val <;> simp [hτ, mulVec, dotProduct]
  rw [hS, hH, add_assoc, ← Finset.sum_add_distrib]
  refine ht.trans ?_
  congr 1
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  by_cases hτ : τ.val < t.val <;> simp [hτ]

end LiftedMatrices

/-! ### 3. Exact finite-horizon Q-parameterization -/

section QParameterization

variable {T : ℕ} {n_x n_u n_y R : Type*}
  [CommRing R] [Fintype n_x] [DecidableEq n_x] [Fintype n_u] [Fintype n_y]

/-- Forward Q-parameterization gain map: $Q(F) = F (I - \bar{C} S F)^{-1}$. -/
noncomputable def qParamGain [DecidableEq n_y] (T : ℕ) (A : Matrix n_x n_x R)
    (B : Matrix n_x n_u R) (C : Matrix n_y n_x R) (F : Matrix (Fin T × n_u) (Fin T × n_y) R) :
    Matrix (Fin T × n_u) (Fin T × n_y) R :=
  F * (1 - outputLiftMatrix T C * inputToeplitzMatrix T A B * F)⁻¹

/-- Definitional unfolding of `Matrix.qParamGain`. -/
lemma qParamGain_def [DecidableEq n_y] (T : ℕ) (A : Matrix n_x n_x R) (B : Matrix n_x n_u R)
    (C : Matrix n_y n_x R) (F : Matrix (Fin T × n_u) (Fin T × n_y) R) :
    qParamGain T A B C F = F * (1 - outputLiftMatrix T C * inputToeplitzMatrix T A B * F)⁻¹ :=
  rfl

/-- Forward Q-parameterization offset map: $r(F, f) = (I + Q(F) \bar{C} S) f$. -/
noncomputable def qParamOffset [DecidableEq n_u] [DecidableEq n_y] (T : ℕ) (A : Matrix n_x n_x R)
    (B : Matrix n_x n_u R) (C : Matrix n_y n_x R) (F : Matrix (Fin T × n_u) (Fin T × n_y) R)
    (f : Fin T × n_u → R) : Fin T × n_u → R :=
  (1 + qParamGain T A B C F * (outputLiftMatrix T C * inputToeplitzMatrix T A B)) *ᵥ f

/-- Definitional unfolding of `Matrix.qParamOffset`. -/
lemma qParamOffset_def [DecidableEq n_u] [DecidableEq n_y] (T : ℕ) (A : Matrix n_x n_x R)
    (B : Matrix n_x n_u R) (C : Matrix n_y n_x R) (F : Matrix (Fin T × n_u) (Fin T × n_y) R)
    (f : Fin T × n_u → R) :
    qParamOffset T A B C F f =
      (1 + qParamGain T A B C F * (outputLiftMatrix T C * inputToeplitzMatrix T A B)) *ᵥ f :=
  rfl

/-- Inverse Q-parameterization gain map: $F(Q) = (I + Q \bar{C} S)^{-1} Q$. -/
noncomputable def qParamInvGain [DecidableEq n_u] (T : ℕ) (A : Matrix n_x n_x R)
    (B : Matrix n_x n_u R) (C : Matrix n_y n_x R) (Q : Matrix (Fin T × n_u) (Fin T × n_y) R) :
    Matrix (Fin T × n_u) (Fin T × n_y) R :=
  (1 + Q * (outputLiftMatrix T C * inputToeplitzMatrix T A B))⁻¹ * Q

/-- Definitional unfolding of `Matrix.qParamInvGain`. -/
lemma qParamInvGain_def [DecidableEq n_u] (T : ℕ) (A : Matrix n_x n_x R) (B : Matrix n_x n_u R)
    (C : Matrix n_y n_x R) (Q : Matrix (Fin T × n_u) (Fin T × n_y) R) :
    qParamInvGain T A B C Q =
      (1 + Q * (outputLiftMatrix T C * inputToeplitzMatrix T A B))⁻¹ * Q :=
  rfl

/-- Inverse Q-parameterization offset map: $f(Q, r) = (I + Q \bar{C} S)^{-1} r$. -/
noncomputable def qParamInvOffset [DecidableEq n_u] (T : ℕ) (A : Matrix n_x n_x R)
    (B : Matrix n_x n_u R) (C : Matrix n_y n_x R) (Q : Matrix (Fin T × n_u) (Fin T × n_y) R)
    (r : Fin T × n_u → R) : Fin T × n_u → R :=
  (1 + Q * (outputLiftMatrix T C * inputToeplitzMatrix T A B))⁻¹ *ᵥ r

/-- Definitional unfolding of `Matrix.qParamInvOffset`. -/
lemma qParamInvOffset_def [DecidableEq n_u] (T : ℕ) (A : Matrix n_x n_x R) (B : Matrix n_x n_u R)
    (C : Matrix n_y n_x R) (Q : Matrix (Fin T × n_u) (Fin T × n_y) R)
    (r : Fin T × n_u → R) :
    qParamInvOffset T A B C Q r =
      (1 + Q * (outputLiftMatrix T C * inputToeplitzMatrix T A B))⁻¹ *ᵥ r :=
  rfl

/-- For any block lower-triangular `F`, `1 - \bar{C} S F` is invertible. -/
theorem isUnit_one_sub_outputLift_mul_inputToeplitz_mul [DecidableEq n_y] (T : ℕ)
    (A : Matrix n_x n_x R) (B : Matrix n_x n_u R) (C : Matrix n_y n_x R)
    {F : Matrix (Fin T × n_u) (Fin T × n_y) R} (hF : F.IsBlockLowerTriangular) :
    IsUnit (1 - outputLiftMatrix T C * inputToeplitzMatrix T A B * F) :=
  ((isStrictBlockLowerTriangular_outputLift_mul_inputToeplitz T A B C).mul_left hF).isUnit_one_sub

/-- For any block lower-triangular `Q`, `1 + Q \bar{C} S` is invertible. -/
theorem isUnit_one_add_mul_outputLift_mul_inputToeplitz [DecidableEq n_u] (T : ℕ)
    (A : Matrix n_x n_x R) (B : Matrix n_x n_u R) (C : Matrix n_y n_x R)
    {Q : Matrix (Fin T × n_u) (Fin T × n_y) R} (hQ : Q.IsBlockLowerTriangular) :
    IsUnit (1 + Q * (outputLiftMatrix T C * inputToeplitzMatrix T A B)) :=
  ((isStrictBlockLowerTriangular_outputLift_mul_inputToeplitz T A B C).mul_right hQ).isUnit_one_add

/-- For any block lower-triangular `F`, `1 - F \bar{C} S` is invertible. -/
theorem isUnit_one_sub_mul_outputLift_mul_inputToeplitz [DecidableEq n_u] (T : ℕ)
    (A : Matrix n_x n_x R) (B : Matrix n_x n_u R) (C : Matrix n_y n_x R)
    {F : Matrix (Fin T × n_u) (Fin T × n_y) R} (hF : F.IsBlockLowerTriangular) :
    IsUnit (1 - F * (outputLiftMatrix T C * inputToeplitzMatrix T A B)) :=
  ((isStrictBlockLowerTriangular_outputLift_mul_inputToeplitz T A B C).mul_right hF).isUnit_one_sub

/-- The forward map `qParamGain` preserves block lower triangularity. -/
theorem isBlockLowerTriangular_qParamGain [DecidableEq n_y] (T : ℕ) (A : Matrix n_x n_x R)
    (B : Matrix n_x n_u R) (C : Matrix n_y n_x R)
    {F : Matrix (Fin T × n_u) (Fin T × n_y) R} (hF : F.IsBlockLowerTriangular) :
    (qParamGain T A B C F).IsBlockLowerTriangular := by
  rw [qParamGain_def]
  exact hF.mul
    ((isStrictBlockLowerTriangular_outputLift_mul_inputToeplitz T A B C).mul_left
      hF).isBlockLowerTriangular_one_sub_inv

/-- The inverse map `qParamInvGain` preserves block lower triangularity. -/
theorem isBlockLowerTriangular_qParamInvGain [DecidableEq n_u] (T : ℕ) (A : Matrix n_x n_x R)
    (B : Matrix n_x n_u R) (C : Matrix n_y n_x R)
    {Q : Matrix (Fin T × n_u) (Fin T × n_y) R} (hQ : Q.IsBlockLowerTriangular) :
    (qParamInvGain T A B C Q).IsBlockLowerTriangular := by
  rw [qParamInvGain_def]
  exact (((isStrictBlockLowerTriangular_outputLift_mul_inputToeplitz T A B C).mul_right
    hQ).isBlockLowerTriangular_one_add_inv).mul hQ

/-- Push-through identity: `(1 - F \bar{C} S) * (1 + Q \bar{C} S) = 1` where `Q = qParamGain F`. -/
theorem one_sub_mul_one_add_qParamGain [DecidableEq n_u] [DecidableEq n_y] (T : ℕ)
    (A : Matrix n_x n_x R) (B : Matrix n_x n_u R) (C : Matrix n_y n_x R)
    {F : Matrix (Fin T × n_u) (Fin T × n_y) R} (hF : F.IsBlockLowerTriangular) :
    (1 - F * (outputLiftMatrix T C * inputToeplitzMatrix T A B)) *
      (1 + qParamGain T A B C F * (outputLiftMatrix T C * inputToeplitzMatrix T A B)) = 1 := by
  set M := outputLiftMatrix T C * inputToeplitzMatrix T A B
  set K := (1 - M * F)⁻¹
  have hdet : IsUnit (1 - M * F).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_one_sub_outputLift_mul_inputToeplitz_mul T A B C hF)
  have hinv : (1 - M * F) * K = 1 := mul_nonsing_inv _ hdet
  have hKM : K - M * F * K = 1 := by
    simpa [sub_mul, Matrix.one_mul] using hinv
  have hFK : F * K = qParamGain T A B C F := rfl
  rw [← hFK, mul_add, Matrix.mul_one, sub_mul, Matrix.one_mul]
  have hrearr :
      F * K * M - F * M * (F * K * M) = F * (K - M * F * K) * M := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [hrearr, hKM, Matrix.mul_one]
  abel

/-- Reverse push-through identity: `(1 + Q \bar{C} S) * (1 - F \bar{C} S) = 1` where
`Q = qParamGain F`. -/
theorem one_add_qParamGain_mul_one_sub [DecidableEq n_u] [DecidableEq n_y] (T : ℕ)
    (A : Matrix n_x n_x R) (B : Matrix n_x n_u R) (C : Matrix n_y n_x R)
    {F : Matrix (Fin T × n_u) (Fin T × n_y) R} (hF : F.IsBlockLowerTriangular) :
    (1 + qParamGain T A B C F * (outputLiftMatrix T C * inputToeplitzMatrix T A B)) *
      (1 - F * (outputLiftMatrix T C * inputToeplitzMatrix T A B)) = 1 := by
  set M := outputLiftMatrix T C * inputToeplitzMatrix T A B
  set K := (1 - M * F)⁻¹
  have hdet : IsUnit (1 - M * F).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_one_sub_outputLift_mul_inputToeplitz_mul T A B C hF)
  have hinv : K * (1 - M * F) = 1 := nonsing_inv_mul _ hdet
  have hKM : K - K * M * F = 1 := by
    simpa [mul_sub, Matrix.mul_one, Matrix.mul_assoc] using hinv
  have hFK : F * K = qParamGain T A B C F := rfl
  rw [← hFK, add_mul, Matrix.one_mul, mul_sub, Matrix.mul_one]
  have hrearr :
      F * K * M - F * K * M * (F * M) = F * (K - K * M * F) * M := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [hrearr, hKM, Matrix.mul_one]
  abel

/-- Alternative formula $Q(F) = (I - F \bar{C} S)^{-1} F$ for block lower-triangular `F`. -/
theorem qParamGain_eq_inv_mul [DecidableEq n_u] [DecidableEq n_y] (T : ℕ)
    (A : Matrix n_x n_x R) (B : Matrix n_x n_u R) (C : Matrix n_y n_x R)
    {F : Matrix (Fin T × n_u) (Fin T × n_y) R} (hF : F.IsBlockLowerTriangular) :
    qParamGain T A B C F =
      (1 - F * (outputLiftMatrix T C * inputToeplitzMatrix T A B))⁻¹ * F := by
  set M := outputLiftMatrix T C * inputToeplitzMatrix T A B
  have hdetL : IsUnit (1 - F * M).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_one_sub_mul_outputLift_mul_inputToeplitz T A B C hF)
  have hdetR : IsUnit (1 - M * F).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_one_sub_outputLift_mul_inputToeplitz_mul T A B C hF)
  have hcomm : (1 - F * M) * F = F * (1 - M * F) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  calc
    qParamGain T A B C F = 1 * (F * (1 - M * F)⁻¹) := (Matrix.one_mul _).symm
    _ = ((1 - F * M)⁻¹ * (1 - F * M)) * (F * (1 - M * F)⁻¹) := by
          rw [nonsing_inv_mul _ hdetL]
    _ = (1 - F * M)⁻¹ * ((1 - F * M) * F) * (1 - M * F)⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = (1 - F * M)⁻¹ * (F * (1 - M * F)) * (1 - M * F)⁻¹ := by rw [hcomm]
    _ = (1 - F * M)⁻¹ * F * ((1 - M * F) * (1 - M * F)⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = (1 - F * M)⁻¹ * F := by rw [mul_nonsing_inv _ hdetR, Matrix.mul_one]

/-- Left inverse identity: `qParamInvGain (qParamGain F) = F` for block lower-triangular `F`. -/
theorem qParamInvGain_qParamGain [DecidableEq n_u] [DecidableEq n_y] (T : ℕ)
    (A : Matrix n_x n_x R) (B : Matrix n_x n_u R) (C : Matrix n_y n_x R)
    {F : Matrix (Fin T × n_u) (Fin T × n_y) R} (hF : F.IsBlockLowerTriangular) :
    qParamInvGain T A B C (qParamGain T A B C F) = F := by
  set M := outputLiftMatrix T C * inputToeplitzMatrix T A B
  set Q := qParamGain T A B C F
  have hQ : Q.IsBlockLowerTriangular := isBlockLowerTriangular_qParamGain T A B C hF
  have hdetQ : IsUnit (1 + Q * M).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_one_add_mul_outputLift_mul_inputToeplitz T A B C hQ)
  have hpush : (1 - F * M) * (1 + Q * M) = 1 := one_sub_mul_one_add_qParamGain T A B C hF
  have hinv_eq : (1 + Q * M)⁻¹ = 1 - F * M := by
    calc
      (1 + Q * M)⁻¹ = 1 * (1 + Q * M)⁻¹ := (Matrix.one_mul _).symm
      _ = ((1 - F * M) * (1 + Q * M)) * (1 + Q * M)⁻¹ := by rw [hpush]
      _ = (1 - F * M) * ((1 + Q * M) * (1 + Q * M)⁻¹) := Matrix.mul_assoc _ _ _
      _ = (1 - F * M) * 1 := by rw [mul_nonsing_inv _ hdetQ]
      _ = 1 - F * M := Matrix.mul_one _
  have hdetL : IsUnit (1 - F * M).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_one_sub_mul_outputLift_mul_inputToeplitz T A B C hF)
  rw [qParamInvGain_def]
  change (1 + Q * M)⁻¹ * Q = F
  rw [hinv_eq, show Q = (1 - F * M)⁻¹ * F from qParamGain_eq_inv_mul T A B C hF,
    ← Matrix.mul_assoc, mul_nonsing_inv _ hdetL, Matrix.one_mul]

/-- Right inverse identity: `qParamGain (qParamInvGain Q) = Q` for block lower-triangular `Q`. -/
theorem qParamGain_qParamInvGain [DecidableEq n_u] [DecidableEq n_y] (T : ℕ)
    (A : Matrix n_x n_x R) (B : Matrix n_x n_u R) (C : Matrix n_y n_x R)
    {Q : Matrix (Fin T × n_u) (Fin T × n_y) R} (hQ : Q.IsBlockLowerTriangular) :
    qParamGain T A B C (qParamInvGain T A B C Q) = Q := by
  set M := outputLiftMatrix T C * inputToeplitzMatrix T A B
  set F := qParamInvGain T A B C Q
  have hF : F.IsBlockLowerTriangular := isBlockLowerTriangular_qParamInvGain T A B C hQ
  have hdetQ : IsUnit (1 + Q * M).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_one_add_mul_outputLift_mul_inputToeplitz T A B C hQ)
  have h1mFM : 1 - F * M = (1 + Q * M)⁻¹ := by
    have hmul : (1 + Q * M) * (1 - F * M) = 1 := by
      have hFM : (1 + Q * M) * (F * M) = Q * M := by
        calc
          (1 + Q * M) * (F * M)
            = ((1 + Q * M) * (1 + Q * M)⁻¹) * Q * M := by
                simp only [F, qParamInvGain_def, M, Matrix.mul_assoc]
          _ = (1 : Matrix (Fin T × n_u) (Fin T × n_u) R) * Q * M := by rw [mul_nonsing_inv _ hdetQ]
          _ = Q * M := by rw [Matrix.one_mul]
      rw [mul_sub, Matrix.mul_one, hFM]
      abel
    calc
      1 - F * M = ((1 + Q * M)⁻¹ * (1 + Q * M)) * (1 - F * M) := by
            rw [nonsing_inv_mul _ hdetQ, Matrix.one_mul]
      _ = (1 + Q * M)⁻¹ * ((1 + Q * M) * (1 - F * M)) := Matrix.mul_assoc _ _ _
      _ = (1 + Q * M)⁻¹ := by rw [hmul, Matrix.mul_one]
  have hinv_inv : (1 - F * M)⁻¹ = 1 + Q * M := by
    have hdetF : IsUnit (1 - F * M).det :=
      (isUnit_iff_isUnit_det _).mp (isUnit_one_sub_mul_outputLift_mul_inputToeplitz T A B C hF)
    calc
      (1 - F * M)⁻¹ = (1 - F * M)⁻¹ * ((1 - F * M) * (1 + Q * M)) := by
            rw [h1mFM, nonsing_inv_mul _ hdetQ, Matrix.mul_one]
      _ = ((1 - F * M)⁻¹ * (1 - F * M)) * (1 + Q * M) := (Matrix.mul_assoc _ _ _).symm
      _ = 1 + Q * M := by rw [nonsing_inv_mul _ hdetF, Matrix.one_mul]
  rw [qParamGain_eq_inv_mul T A B C hF]
  change (1 - F * M)⁻¹ * F = Q
  rw [hinv_inv]
  change (1 + Q * M) * ((1 + Q * M)⁻¹ * Q) = Q
  rw [← Matrix.mul_assoc, mul_nonsing_inv _ hdetQ, Matrix.one_mul]

/-- Left inverse identity on offsets: `qParamInvOffset (qParamGain F) (qParamOffset F f) = f`. -/
theorem qParamInvOffset_qParamOffset [DecidableEq n_u] [DecidableEq n_y] (T : ℕ)
    (A : Matrix n_x n_x R) (B : Matrix n_x n_u R) (C : Matrix n_y n_x R)
    {F : Matrix (Fin T × n_u) (Fin T × n_y) R} (hF : F.IsBlockLowerTriangular)
    (f : Fin T × n_u → R) :
    qParamInvOffset T A B C (qParamGain T A B C F) (qParamOffset T A B C F f) = f := by
  have hQ := isBlockLowerTriangular_qParamGain T A B C hF
  have hdetQ : IsUnit (1 + qParamGain T A B C F *
      (outputLiftMatrix T C * inputToeplitzMatrix T A B)).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_one_add_mul_outputLift_mul_inputToeplitz T A B C hQ)
  rw [qParamInvOffset_def, qParamOffset_def, mulVec_mulVec, nonsing_inv_mul _ hdetQ, one_mulVec]

/-- Right inverse identity on offsets: `qParamOffset (qParamInvGain Q) (qParamInvOffset Q r) = r`.
-/
theorem qParamOffset_qParamInvOffset [DecidableEq n_u] [DecidableEq n_y] (T : ℕ)
    (A : Matrix n_x n_x R) (B : Matrix n_x n_u R) (C : Matrix n_y n_x R)
    {Q : Matrix (Fin T × n_u) (Fin T × n_y) R} (hQ : Q.IsBlockLowerTriangular)
    (r : Fin T × n_u → R) :
    qParamOffset T A B C (qParamInvGain T A B C Q) (qParamInvOffset T A B C Q r) = r := by
  have hdetQ : IsUnit (1 + Q * (outputLiftMatrix T C * inputToeplitzMatrix T A B)).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_one_add_mul_outputLift_mul_inputToeplitz T A B C hQ)
  rw [qParamOffset_def, qParamInvOffset_def, qParamGain_qParamInvGain T A B C hQ,
    mulVec_mulVec, mul_nonsing_inv _ hdetQ, one_mulVec]

/-- **Closed-loop input trajectory in Q-coordinates**: if $x = J x_0 + S u + H w$ and
$u = f + F (\bar{C} x + v)$ with block lower-triangular $F$, then
$u = Q \bar{C} H w + Q v + Q \bar{C} J x_0 + r$ for $(Q, r) = (\mathrm{qParamGain}\,F,
\mathrm{qParamOffset}\,F\,f)$. -/
theorem closedLoopInput_eq_qParam [DecidableEq n_u] [DecidableEq n_y] (T : ℕ)
    (A : Matrix n_x n_x R) (B : Matrix n_x n_u R) (C : Matrix n_y n_x R)
    {F : Matrix (Fin T × n_u) (Fin T × n_y) R} (hF : F.IsBlockLowerTriangular)
    (f : Fin T × n_u → R) (x₀ : n_x → R) (w : Fin T × n_x → R) (v : Fin T × n_y → R)
    (x : Fin (T + 1) × n_x → R) (u : Fin T × n_u → R)
    (hx : x = statePropMatrix T A *ᵥ x₀ + inputToeplitzMatrix T A B *ᵥ u +
      disturbanceToeplitzMatrix T A *ᵥ w)
    (hu : u = f + F *ᵥ (outputLiftMatrix T C *ᵥ x + v)) :
    u =
      qParamGain T A B C F *ᵥ (outputLiftMatrix T C *ᵥ (disturbanceToeplitzMatrix T A *ᵥ w)) +
      qParamGain T A B C F *ᵥ v +
      qParamGain T A B C F *ᵥ (outputLiftMatrix T C *ᵥ (statePropMatrix T A *ᵥ x₀)) +
      qParamOffset T A B C F f := by
  set J := statePropMatrix T A
  set H := disturbanceToeplitzMatrix T A
  set S := inputToeplitzMatrix T A B
  set Cb := outputLiftMatrix T C
  set Q := qParamGain T A B C F
  have h1m : (1 - F * (Cb * S)) *ᵥ u =
      f + F *ᵥ (Cb *ᵥ (J *ᵥ x₀)) + F *ᵥ (Cb *ᵥ (H *ᵥ w)) + F *ᵥ v := by
    have hS : F *ᵥ (Cb *ᵥ (S *ᵥ u)) = (F * (Cb * S)) *ᵥ u := by
      rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
    have hexp : u =
        f + F *ᵥ (Cb *ᵥ (J *ᵥ x₀)) + (F * (Cb * S)) *ᵥ u +
          F *ᵥ (Cb *ᵥ (H *ᵥ w)) + F *ᵥ v := by
      calc
        u = f + F *ᵥ (Cb *ᵥ (J *ᵥ x₀ + S *ᵥ u + H *ᵥ w) + v) := by
              rw [← hx]
              exact hu
        _ = f + F *ᵥ (Cb *ᵥ (J *ᵥ x₀)) + F *ᵥ (Cb *ᵥ (S *ᵥ u)) +
              F *ᵥ (Cb *ᵥ (H *ᵥ w)) + F *ᵥ v := by
              simp only [mulVec_add, add_assoc]
        _ = f + F *ᵥ (Cb *ᵥ (J *ᵥ x₀)) + (F * (Cb * S)) *ᵥ u +
              F *ᵥ (Cb *ᵥ (H *ᵥ w)) + F *ᵥ v := by rw [hS]
    have hsub : u - (F * (Cb * S)) *ᵥ u =
        f + F *ᵥ (Cb *ᵥ (J *ᵥ x₀)) + F *ᵥ (Cb *ᵥ (H *ᵥ w)) + F *ᵥ v := by
      calc
        u - (F * (Cb * S)) *ᵥ u
          = (f + F *ᵥ (Cb *ᵥ (J *ᵥ x₀)) + (F * (Cb * S)) *ᵥ u +
              F *ᵥ (Cb *ᵥ (H *ᵥ w)) + F *ᵥ v) - (F * (Cb * S)) *ᵥ u := by
              exact congrArg (· - (F * (Cb * S)) *ᵥ u) hexp
        _ = f + F *ᵥ (Cb *ᵥ (J *ᵥ x₀)) + F *ᵥ (Cb *ᵥ (H *ᵥ w)) + F *ᵥ v := by abel
    simpa [sub_mulVec, one_mulVec] using hsub
  have hdetL : IsUnit (1 - F * (Cb * S)).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_one_sub_mul_outputLift_mul_inputToeplitz T A B C hF)
  have hQeq : (1 - F * (Cb * S))⁻¹ * F = Q := (qParamGain_eq_inv_mul T A B C hF).symm
  have hinv_eq : (1 - F * (Cb * S))⁻¹ = 1 + Q * (Cb * S) := by
    calc
      (1 - F * (Cb * S))⁻¹
        = (1 - F * (Cb * S))⁻¹ * ((1 - F * (Cb * S)) * (1 + Q * (Cb * S))) := by
            rw [one_sub_mul_one_add_qParamGain T A B C hF, Matrix.mul_one]
      _ = ((1 - F * (Cb * S))⁻¹ * (1 - F * (Cb * S))) * (1 + Q * (Cb * S)) :=
            (Matrix.mul_assoc _ _ _).symm
      _ = 1 + Q * (Cb * S) := by rw [nonsing_inv_mul _ hdetL, Matrix.one_mul]
  have hu_sol : u = (1 - F * (Cb * S))⁻¹ *ᵥ
      (f + F *ᵥ (Cb *ᵥ (J *ᵥ x₀)) + F *ᵥ (Cb *ᵥ (H *ᵥ w)) + F *ᵥ v) := by
    rw [← h1m, mulVec_mulVec, nonsing_inv_mul _ hdetL, one_mulVec]
  rw [hu_sol]
  simp only [mulVec_add]
  have hJ : (1 - F * (Cb * S))⁻¹ *ᵥ (F *ᵥ (Cb *ᵥ (J *ᵥ x₀))) = Q *ᵥ (Cb *ᵥ (J *ᵥ x₀)) := by
    rw [mulVec_mulVec, hQeq]
  have hH : (1 - F * (Cb * S))⁻¹ *ᵥ (F *ᵥ (Cb *ᵥ (H *ᵥ w))) = Q *ᵥ (Cb *ᵥ (H *ᵥ w)) := by
    rw [mulVec_mulVec, hQeq]
  have hv : (1 - F * (Cb * S))⁻¹ *ᵥ (F *ᵥ v) = Q *ᵥ v := by
    rw [mulVec_mulVec, hQeq]
  have hf : (1 - F * (Cb * S))⁻¹ *ᵥ f = qParamOffset T A B C F f := by
    rw [hinv_eq, qParamOffset_def]
  rw [hJ, hH, hv, hf]
  abel

/-- **Closed-loop state trajectory in Q-coordinates**: under the hypotheses of
`Matrix.closedLoopInput_eq_qParam`,
$x = (H + S Q \bar{C} H) w + S Q v + (I + S Q \bar{C}) J x_0 + S r$. -/
theorem closedLoopState_eq_qParam [DecidableEq n_u] [DecidableEq n_y] (T : ℕ)
    (A : Matrix n_x n_x R) (B : Matrix n_x n_u R) (C : Matrix n_y n_x R)
    {F : Matrix (Fin T × n_u) (Fin T × n_y) R} (hF : F.IsBlockLowerTriangular)
    (f : Fin T × n_u → R) (x₀ : n_x → R) (w : Fin T × n_x → R) (v : Fin T × n_y → R)
    (x : Fin (T + 1) × n_x → R) (u : Fin T × n_u → R)
    (hx : x = statePropMatrix T A *ᵥ x₀ + inputToeplitzMatrix T A B *ᵥ u +
      disturbanceToeplitzMatrix T A *ᵥ w)
    (hu : u = f + F *ᵥ (outputLiftMatrix T C *ᵥ x + v)) :
    x =
      (disturbanceToeplitzMatrix T A +
        inputToeplitzMatrix T A B * qParamGain T A B C F * outputLiftMatrix T C *
          disturbanceToeplitzMatrix T A) *ᵥ w +
      (inputToeplitzMatrix T A B * qParamGain T A B C F) *ᵥ v +
      ((1 + inputToeplitzMatrix T A B * qParamGain T A B C F * outputLiftMatrix T C) *
        statePropMatrix T A) *ᵥ x₀ +
      inputToeplitzMatrix T A B *ᵥ qParamOffset T A B C F f := by
  have huQ := closedLoopInput_eq_qParam T A B C hF f x₀ w v x u hx hu
  rw [hx, huQ]
  simp only [add_mulVec, mulVec_add, Matrix.add_mul, Matrix.one_mul, mulVec_mulVec,
    Matrix.mul_assoc]
  abel

end QParameterization

/-! ### 4. Hennet's polyhedral containment lemma and sharpness -/

section HennetContainment

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Hennet's polyhedral containment lemma (1989)**: for two H-polyhedra
$\mathcal{A} = \{x \mid H_{\mathcal{A}} x \le h_{\mathcal{A}}\}$ and
$\mathcal{B} = \{x \mid H_{\mathcal{B}} x \le h_{\mathcal{B}}\}$ in $K^n$ with $\mathcal{A}$
nonempty, $\mathcal{A} \subseteq \mathcal{B}$ holds if and only if there exists an entrywise
nonnegative matrix $\Lambda \in K_+^{n_{\mathcal{B}} \times n_{\mathcal{A}}}$ satisfying
$\Lambda H_{\mathcal{A}} = H_{\mathcal{B}}$ and $\Lambda h_{\mathcal{A}} \le h_{\mathcal{B}}$. -/
theorem matrixPolyhedron_subset_iff {n_A n_B n : Type*} [Fintype n_A] [Fintype n]
    {H_A : Matrix n_A n K} {h_A : n_A → K} (hne : (matrixPolyhedron H_A h_A).Nonempty)
    (H_B : Matrix n_B n K) (h_B : n_B → K) :
    matrixPolyhedron H_A h_A ⊆ matrixPolyhedron H_B h_B ↔
      ∃ Λ : Matrix n_B n_A K, (∀ i j, 0 ≤ Λ i j) ∧ Λ * H_A = H_B ∧ Λ *ᵥ h_A ≤ h_B := by
  have hsub :
      (matrixPolyhedron H_A h_A ⊆ matrixPolyhedron H_B h_B) ↔
        ∀ x ∈ matrixPolyhedron H_A h_A, H_B *ᵥ x + 0 ≤ h_B := by
    simp [Set.subset_def, mem_matrixPolyhedron_iff]
  rw [hsub, forall_mem_matrixPolyhedron_mulVec_add_le_iff hne H_B 0 h_B]
  simp

/-- **Sharpness of nonemptiness in Hennet's polyhedral containment lemma**: when
`matrixPolyhedron H_A h_A = ∅`, the inclusion `matrixPolyhedron H_A h_A ⊆ matrixPolyhedron H_B h_B`
holds vacuously, yet no nonnegative matrix `Λ` satisfies `Λ * H_A = H_B` and `Λ *ᵥ h_A ≤ h_B`. -/
theorem exists_matrixPolyhedron_subset_not_exists_lambda :
    ∃ (H_A : Matrix (Fin 2) (Fin 2) ℚ) (h_A : Fin 2 → ℚ)
      (H_B : Matrix (Fin 1) (Fin 2) ℚ) (h_B : Fin 1 → ℚ),
      matrixPolyhedron H_A h_A = ∅ ∧
      matrixPolyhedron H_A h_A ⊆ matrixPolyhedron H_B h_B ∧
      ¬ ∃ Λ : Matrix (Fin 1) (Fin 2) ℚ,
          (∀ i j, 0 ≤ Λ i j) ∧ Λ * H_A = H_B ∧ Λ *ᵥ h_A ≤ h_B := by
  let H_A : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  let h_A : Fin 2 → ℚ := fun i ↦ if i = 0 then 0 else -1
  let H_B : Matrix (Fin 1) (Fin 2) ℚ := Matrix.of fun _ j ↦ if j = 1 then 1 else 0
  let h_B : Fin 1 → ℚ := fun _ ↦ 0
  have hempty : matrixPolyhedron H_A h_A = ∅ := by
    ext s
    simp only [Set.mem_empty_iff_false, iff_false, mem_matrixPolyhedron_iff]
    intro hs
    have h0 := hs 0
    have h1 := hs 1
    simp [H_A, h_A, mulVec, dotProduct] at h0 h1
    linarith
  refine ⟨H_A, h_A, H_B, h_B, hempty, by simp [hempty], ?_⟩
  rintro ⟨Λ, _, hΛH, _⟩
  have h01 := congrFun (congrFun hΛH 0) 1
  simp [H_A, H_B, Matrix.mul_apply] at h01

end HennetContainment

/-! ### 5. Big-$M$ zero-indicator equivalence and concrete non-vacuity witness -/

section BigMIndicator

/-- If `σ ∈ {0, 1}` and `-σ * M ≤ x ≤ σ * M`, then `σ = 0 → x = 0`. -/
theorem eq_zero_of_binary_abs_le {R : Type*} [Ring R] [PartialOrder R]
    {σ M x : R} (hlo : -(σ * M) ≤ x) (hhi : x ≤ σ * M) (h0 : σ = 0) : x = 0 := by
  subst h0
  simp only [zero_mul, neg_zero] at hlo hhi
  exact le_antisymm hhi hlo

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Exact Big-$M$ equivalence for a zero-indicator constraint**: for a binary variable
$\sigma \in \{0, 1\}$ and scalar $x \in R$, the implication $\sigma = 0 \Rightarrow x = 0$ holds
if and only if there exists $\bar{M} \ge 0$ such that $-\sigma \bar{M} \le x \le \sigma \bar{M}$.
-/
theorem indicator_zero_iff_exists_bigM {σ : R} (hbin : σ = 0 ∨ σ = 1) (x : R) :
    (σ = 0 → x = 0) ↔ ∃ M : R, 0 ≤ M ∧ -(σ * M) ≤ x ∧ x ≤ σ * M := by
  constructor
  · intro himp
    rcases hbin with rfl | rfl
    · exact ⟨0, le_rfl, by simp [himp rfl], by simp [himp rfl]⟩
    · refine ⟨|x|, abs_nonneg x, ?_, ?_⟩
      · simpa using neg_abs_le x
      · simpa using le_abs_self x
  · rintro ⟨M, _, hlo, hhi⟩ h0
    exact eq_zero_of_binary_abs_le hlo hhi h0

/-- Vector Big-$M$ equivalence over any finite index type `ι`: for binary $\sigma \in \{0, 1\}$,
$\sigma = 0 \Rightarrow v = 0$ if and only if there exists a uniform bound $\bar{M} \ge 0$ with
$-\sigma \bar{M} \le v_i \le \sigma \bar{M}$ for all $i \in \iota$. -/
theorem indicator_vec_zero_iff_exists_bigM {ι : Type*} [Finite ι] {σ : R}
    (hbin : σ = 0 ∨ σ = 1) (v : ι → R) :
    (σ = 0 → v = 0) ↔ ∃ M : R, 0 ≤ M ∧ ∀ i, -(σ * M) ≤ v i ∧ v i ≤ σ * M := by
  have : Fintype ι := Fintype.ofFinite ι
  constructor
  · intro himp
    rcases hbin with rfl | rfl
    · exact ⟨0, le_rfl, fun i ↦ by simp [himp rfl]⟩
    · refine ⟨∑ i : ι, |v i|, Finset.sum_nonneg fun i _ ↦ abs_nonneg (v i), fun i ↦ ?_⟩
      have hle : |v i| ≤ ∑ j : ι, |v j| :=
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j)) (Finset.mem_univ i)
      rw [one_mul]
      exact ⟨le_trans (neg_le_neg hle) (neg_abs_le (v i)), le_trans (le_abs_self (v i)) hle⟩
  · rintro ⟨M, _, hbound⟩ h0
    ext i
    exact eq_zero_of_binary_abs_le (hbound i).1 (hbound i).2 h0

end BigMIndicator

section Witness

/-- Concrete nontrivial horizon-`2` witness of Q-parameterization over `ℚ`: for $A = 1$, $B = 1$,
$C = 1$ in scalar dimension `Fin 1`, with nonzero block lower-triangular gain
$F = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$, we have `Q = qParamGain F ≠ F` (demonstrating
nontrivial feedback coupling $\bar{C} S F \ne 0$), `Q` is block lower triangular, and
`qParamInvGain Q = F`. -/
theorem exists_qParam_fin_two_witness :
    ∃ (A B C : Matrix (Fin 1) (Fin 1) ℚ) (F : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℚ),
      F.IsBlockLowerTriangular ∧
      (qParamGain 2 A B C F).IsBlockLowerTriangular ∧
      qParamGain 2 A B C F ≠ F ∧
      qParamInvGain 2 A B C (qParamGain 2 A B C F) = F := by
  let A : Matrix (Fin 1) (Fin 1) ℚ := 1
  let B : Matrix (Fin 1) (Fin 1) ℚ := 1
  let C : Matrix (Fin 1) (Fin 1) ℚ := 1
  let F : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℚ :=
    Matrix.of fun p q ↦ if q.1 ≤ p.1 then 1 else 0
  have hF : F.IsBlockLowerTriangular := by
    intro t τ i j hlt
    simp [F, not_le.mpr hlt]
  have hQ : (qParamGain 2 A B C F).IsBlockLowerTriangular :=
    isBlockLowerTriangular_qParamGain 2 A B C hF
  have hinv : qParamInvGain 2 A B C (qParamGain 2 A B C F) = F :=
    qParamInvGain_qParamGain 2 A B C hF
  have hne : qParamGain 2 A B C F ≠ F := by
    intro heq
    set N : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℚ :=
      outputLiftMatrix 2 C * inputToeplitzMatrix 2 A B * F
    have hM := isStrictBlockLowerTriangular_outputLift_mul_inputToeplitz 2 A B C
    have hN : N.IsStrictBlockLowerTriangular := hM.mul_left hF
    rw [qParamGain_def, show outputLiftMatrix 2 C * inputToeplitzMatrix 2 A B * F = N from rfl,
      hN.one_sub_inv_eq_neumannSum, neumannSum_def] at heq
    have h10 := congrFun (congrFun heq (1, 0)) (0, 0)
    have hN10 : N (1, 0) (0, 0) = 1 := by
      rw [show N = outputLiftMatrix 2 C * inputToeplitzMatrix 2 A B * F from rfl,
        Matrix.mul_apply, Fintype.sum_prod_type]
      simp [outputLiftMatrix_mul_inputToeplitzMatrix_apply, A, B, C, F]
    have hN00 : N (0, 0) (0, 0) = 0 := hN 0 0 0 0 le_rfl
    have hFmul : (F * (1 + N)) (1, 0) (0, 0) = 2 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two, Fin.sum_univ_one, Matrix.add_apply, Matrix.one_apply]
      simp only [F, of_apply, le_refl, ↓reduceIte, Fin.zero_le, one_mul, Fin.isValue,
        Prod.mk.injEq, and_true, one_ne_zero]
      rw [hN00, hN10]
      norm_num
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one] at h10
    rw [hFmul] at h10
    simp [F] at h10
  exact ⟨A, B, C, F, hF, hQ, hne, hinv⟩

end Witness

end Matrix
