module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Frobenius Distance to Identity for Rank-One Outer Products and Squares

This module develops closed-form Frobenius norm identities, exact inner-product decompositions,
and global minimizer characterizations for rank-one approximations of the identity matrix
`‖1 - (x yᵀ)^2‖_F^2 = ‖1 - vecMulVec x y * vecMulVec x y‖_F^2` over finite index types.

## Main declarations

- **Frobenius trace and outer-product identities**:
  - `Matrix.frobenius_norm_sq_eq_sum_real`,
    `Matrix.frobenius_norm_sq_eq_trace_transpose_mul_real`,
    `Matrix.frobenius_norm_sq_eq_trace_mul_transpose_real`: entrywise sum-of-squares and trace
    expressions for the squared real Frobenius norm.
  - `Matrix.frobenius_norm_sq_vecMulVec`: squared Frobenius norm `(x ⬝ᵥ x) * (y ⬝ᵥ y)` of a
    real rank-one outer product `Matrix.vecMulVec x y`.
- **Rank-one update and rank-one square decompositions**:
  - `Matrix.frobenius_norm_sq_one_sub_smul_vecMulVec`: exact formula for
    `‖1 - α • vecMulVec x y‖ ^ 2`.
  - `Matrix.frobenius_norm_sq_one_sub_vecMulVec_mul_self` and
    `Matrix.frobenius_norm_sq_one_sub_vecMulVec_mul_self_decomp`: identity and non-negative
    sum-of-squares decomposition for `‖1 - vecMulVec x y * vecMulVec x y‖ ^ 2`.
- **Euclidean formulation, lower bound, and minimizers**:
  - `Matrix.frobenius_norm_sq_one_sub_vecMulVec_mul_self_euclidean_eq`: Euclidean inner-product
    form on `EuclideanSpace ℝ ι`.
  - `Matrix.card_sub_one_le_frobenius_norm_sq_one_sub_vecMulVec_mul_self`: universal lower bound
    `(Fintype.card ι : ℝ) - 1 ≤ ‖1 - vecMulVec x.ofLp y.ofLp * vecMulVec x.ofLp y.ofLp‖ ^ 2`.
  - `Matrix.frobenius_norm_sq_one_sub_vecMulVec_mul_self_eq_card_sub_one_iff` and
    `Matrix.frobenius_norm_sq_one_sub_vecMulVec_mul_self_eq_card_sub_one_iff_right`: equality
    characterizations `(∃ c : ℝ, x = c • y) ∧ ‖x‖ * ‖y‖ = 1` (and symmetric `y = c • x`).
  - `Matrix.isMinOn_frobenius_norm_sq_one_sub_vecMulVec_mul_self_iff`,
    `Matrix.isMinOn_frobenius_norm_sq_one_sub_vecMulVec_mul_self_iff_right`, and
    `Matrix.isLeast_frobenius_norm_sq_one_sub_vecMulVec_mul_self`: global `IsMinOn` and `IsLeast`
    characterizations under `[Nonempty ι]`.
- **Non-vacuity and sharpness witnesses**:
  - `Matrix.rankOneFrobenius_fin2_witness`: explicit non-unit minimizer in
    `EuclideanSpace ℝ (Fin 2)` attaining minimum `1`.
  - `Matrix.rankOneFrobenius_empty_sharpness`: empty-index counterexample showing `[Nonempty ι]`
    cannot be omitted from the `IsMinOn` characterization.
-/

public section

open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Matrix

/-! ### 1. Private Helpers -/

section Helpers

private lemma vecMulVec_mul_self {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    vecMulVec x y * vecMulVec x y = (x ⬝ᵥ y) • vecMulVec x y := by
  rw [vecMulVec_mul_vecMulVec, vecMulVec_smul, dotProduct_comm]

private lemma dotProduct_ofLp_eq_inner {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    x.ofLp ⬝ᵥ y.ofLp = ⟪x, y⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma dotProduct_ofLp_self_eq_norm_sq {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
  rw [dotProduct_ofLp_eq_inner, real_inner_self_eq_norm_sq]

private lemma inner_sq_le_norm_sq_mul_norm_sq {ι : Type*} [Fintype ι]
    (x y : EuclideanSpace ℝ ι) : ⟪x, y⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  have hsq := pow_le_pow_left₀ (abs_nonneg ⟪x, y⟫_ℝ) (abs_real_inner_le_norm x y) 2
  simpa only [sq_abs, mul_pow] using hsq

private lemma exists_smul_and_norm_mul_eq_one_comm {ι : Type*} [Fintype ι]
    {x y : EuclideanSpace ℝ ι} :
    ((∃ c : ℝ, x = c • y) ∧ ‖x‖ * ‖y‖ = 1) ↔
      ((∃ c : ℝ, y = c • x) ∧ ‖x‖ * ‖y‖ = 1) := by
  constructor <;> rintro ⟨⟨c, h⟩, hnorm⟩
  · have hc : c ≠ 0 := by
      rintro rfl
      simp [h] at hnorm
    refine ⟨⟨c⁻¹, ?_⟩, hnorm⟩
    rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · have hc : c ≠ 0 := by
      rintro rfl
      simp [h] at hnorm
    refine ⟨⟨c⁻¹, ?_⟩, hnorm⟩
    rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul]

private lemma exists_unit_euclidean {ι : Type*} [Fintype ι] [Nonempty ι] :
    ∃ e : EuclideanSpace ℝ ι, ‖e‖ = 1 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let e : EuclideanSpace ℝ ι := WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℝ) i₀ 1)
  refine ⟨e, ?_⟩
  have hsq : ‖e‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [e, Pi.single_apply]
  exact (sq_eq_sq₀ (norm_nonneg e) zero_le_one).mp hsq

end Helpers

/-! ### 2. Frobenius Trace and Algebraic Outer-Product Identities -/

section TraceAndAlgebra

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Under `Matrix.Norms.Frobenius`, the squared Frobenius norm of a real matrix `A` equals
the double sum of squared entries `∑ i, ∑ j, (A i j) ^ 2`. -/
theorem frobenius_norm_sq_eq_sum_real (A : Matrix ι κ ℝ) :
    ‖A‖ ^ 2 = ∑ i : ι, ∑ j : κ, (A i j) ^ 2 := by
  have hsum : 0 ≤ ∑ i : ι, ∑ j : κ, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt hsum]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- Under `Matrix.Norms.Frobenius`, the squared Frobenius norm of a real matrix `A` equals
`(Aᵀ * A).trace`. -/
theorem frobenius_norm_sq_eq_trace_transpose_mul_real (A : Matrix ι κ ℝ) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [frobenius_norm_sq_eq_sum_real A, Finset.sum_comm]
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, sq]

/-- Under `Matrix.Norms.Frobenius`, the squared Frobenius norm of a real matrix `A` equals
`(A * Aᵀ).trace`. -/
theorem frobenius_norm_sq_eq_trace_mul_transpose_real (A : Matrix ι κ ℝ) :
    ‖A‖ ^ 2 = (A * Aᵀ).trace := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul_real, trace_mul_comm]

/-- Under `Matrix.Norms.Frobenius`, the squared Frobenius norm of the rank-one outer product
`vecMulVec x y` equals `(x ⬝ᵥ x) * (y ⬝ᵥ y)`. -/
theorem frobenius_norm_sq_vecMulVec (x : ι → ℝ) (y : κ → ℝ) :
    ‖vecMulVec x y‖ ^ 2 = (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  rw [frobenius_norm_sq_eq_sum_real, dotProduct, dotProduct, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [vecMulVec_apply]
  ring

end TraceAndAlgebra

section RankOneAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact Frobenius norm-squared identity for a rank-one update of the identity matrix:
`‖1 - α • vecMulVec x y‖ ^ 2 = card ι - 2 * α * (x ⬝ᵥ y) + α ^ 2 * (x ⬝ᵥ x) * (y ⬝ᵥ y)`. -/
theorem frobenius_norm_sq_one_sub_smul_vecMulVec (α : ℝ) (x y : ι → ℝ) :
    ‖(1 : Matrix ι ι ℝ) - α • vecMulVec x y‖ ^ 2 =
      (Fintype.card ι : ℝ) - 2 * α * (x ⬝ᵥ y) + α ^ 2 * (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  let M : Matrix ι ι ℝ := 1 - α • vecMulVec x y
  have hMt : Mᵀ = 1 - α • vecMulVec y x := by
    simp only [M, transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]
  have hprod : Mᵀ * M =
      1 - α • vecMulVec y x - α • vecMulVec x y +
        (α ^ 2 * (x ⬝ᵥ x)) • vecMulVec y y := by
    rw [hMt]
    dsimp only [M]
    rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one,
      Matrix.smul_mul, Matrix.mul_smul,
      vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_smul, sq, smul_smul]
    abel
  rw [frobenius_norm_sq_eq_trace_transpose_mul_real, hprod]
  simp only [trace_add, trace_sub, trace_smul, trace_one, trace_vecMulVec, smul_eq_mul,
    dotProduct_comm y x]
  ring

/-- Exact Frobenius norm-squared identity for `1 - vecMulVec x y * vecMulVec x y`:
`‖1 - vecMulVec x y * vecMulVec x y‖ ^ 2 =
card ι - 2 * (x ⬝ᵥ y) ^ 2 + (x ⬝ᵥ y) ^ 2 * (x ⬝ᵥ x) * (y ⬝ᵥ y)`. -/
theorem frobenius_norm_sq_one_sub_vecMulVec_mul_self (x y : ι → ℝ) :
    ‖(1 : Matrix ι ι ℝ) - vecMulVec x y * vecMulVec x y‖ ^ 2 =
      (Fintype.card ι : ℝ) - 2 * (x ⬝ᵥ y) ^ 2 + (x ⬝ᵥ y) ^ 2 * (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  rw [vecMulVec_mul_self, frobenius_norm_sq_one_sub_smul_vecMulVec]
  ring

/-- Non-negative algebraic decomposition of `‖1 - vecMulVec x y * vecMulVec x y‖ ^ 2` around
`(Fintype.card ι : ℝ) - 1`. -/
theorem frobenius_norm_sq_one_sub_vecMulVec_mul_self_decomp (x y : ι → ℝ) :
    ‖(1 : Matrix ι ι ℝ) - vecMulVec x y * vecMulVec x y‖ ^ 2 =
      ((Fintype.card ι : ℝ) - 1) + ((x ⬝ᵥ y) ^ 2 - 1) ^ 2 +
        (x ⬝ᵥ y) ^ 2 * ((x ⬝ᵥ x) * (y ⬝ᵥ y) - (x ⬝ᵥ y) ^ 2) := by
  rw [frobenius_norm_sq_one_sub_vecMulVec_mul_self]
  ring

end RankOneAlgebra

/-! ### 3. EuclideanSpace Lower Bound and Minimizer Characterization -/

section EuclideanMinimizers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Euclidean inner-product decomposition of `‖1 - vecMulVec x.ofLp y.ofLp * ...‖ ^ 2` for
vectors `x y : EuclideanSpace ℝ ι`. -/
theorem frobenius_norm_sq_one_sub_vecMulVec_mul_self_euclidean_eq (x y : EuclideanSpace ℝ ι) :
    ‖(1 : Matrix ι ι ℝ) - vecMulVec x.ofLp y.ofLp * vecMulVec x.ofLp y.ofLp‖ ^ 2 =
      ((Fintype.card ι : ℝ) - 1) + (⟪x, y⟫_ℝ ^ 2 - 1) ^ 2 +
        ⟪x, y⟫_ℝ ^ 2 * (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫_ℝ ^ 2) := by
  rw [frobenius_norm_sq_one_sub_vecMulVec_mul_self_decomp, dotProduct_ofLp_eq_inner,
    dotProduct_ofLp_self_eq_norm_sq, dotProduct_ofLp_self_eq_norm_sq]

/-- Universal lower bound `(Fintype.card ι : ℝ) - 1 ≤ ‖1 - (vecMulVec x.ofLp y.ofLp)^2‖ ^ 2`.
This holds for every finite index type `ι`, including `IsEmpty ι` (where the bound is `-1 ≤ 0`). -/
theorem card_sub_one_le_frobenius_norm_sq_one_sub_vecMulVec_mul_self (x y : EuclideanSpace ℝ ι) :
    (Fintype.card ι : ℝ) - 1 ≤
      ‖(1 : Matrix ι ι ℝ) - vecMulVec x.ofLp y.ofLp * vecMulVec x.ofLp y.ofLp‖ ^ 2 := by
  rw [frobenius_norm_sq_one_sub_vecMulVec_mul_self_euclidean_eq]
  have h1 : 0 ≤ (⟪x, y⟫_ℝ ^ 2 - 1) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ⟪x, y⟫_ℝ ^ 2 * (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫_ℝ ^ 2) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (inner_sq_le_norm_sq_mul_norm_sq x y))
  linarith

/-- Characterization of equality in the rank-one Frobenius lower bound:
`‖1 - vecMulVec x.ofLp y.ofLp * vecMulVec x.ofLp y.ofLp‖ ^ 2 = card ι - 1` if and only if
`x` is a scalar multiple of `y` and `‖x‖ * ‖y‖ = 1`. -/
theorem frobenius_norm_sq_one_sub_vecMulVec_mul_self_eq_card_sub_one_iff
    (x y : EuclideanSpace ℝ ι) :
    ‖(1 : Matrix ι ι ℝ) - vecMulVec x.ofLp y.ofLp * vecMulVec x.ofLp y.ofLp‖ ^ 2 =
        (Fintype.card ι : ℝ) - 1 ↔
      (∃ c : ℝ, x = c • y) ∧ ‖x‖ * ‖y‖ = 1 := by
  constructor
  · intro heq
    rw [frobenius_norm_sq_one_sub_vecMulVec_mul_self_euclidean_eq] at heq
    have h1 : 0 ≤ (⟪x, y⟫_ℝ ^ 2 - 1) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ⟪x, y⟫_ℝ ^ 2 * (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫_ℝ ^ 2) :=
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (inner_sq_le_norm_sq_mul_norm_sq x y))
    have h1_zero : (⟪x, y⟫_ℝ ^ 2 - 1) ^ 2 = 0 := by linarith
    have h2_zero : ⟪x, y⟫_ℝ ^ 2 * (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫_ℝ ^ 2) = 0 := by linarith
    have hinner_sq : ⟪x, y⟫_ℝ ^ 2 = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp h1_zero)
    have hnorm_sq : ‖x‖ ^ 2 * ‖y‖ ^ 2 = 1 := by
      rw [hinner_sq, one_mul, sub_eq_zero] at h2_zero
      exact h2_zero
    have hnorm : ‖x‖ * ‖y‖ = 1 := by
      have hsq : (‖x‖ * ‖y‖) ^ 2 = 1 ^ 2 := by
        rw [mul_pow, hnorm_sq, one_pow]
      exact (sq_eq_sq₀ (mul_nonneg (norm_nonneg x) (norm_nonneg y)) zero_le_one).mp hsq
    have habs : |⟪x, y⟫_ℝ| = 1 := by
      rcases sq_eq_one_iff.mp hinner_sq with h | h <;> simp [h]
    have hcs : |⟪y, x⟫_ℝ / (‖y‖ * ‖x‖)| = 1 := by
      rw [real_inner_comm, mul_comm ‖y‖ ‖x‖, hnorm, div_one, habs]
    obtain ⟨_, c, _, hxy⟩ := (abs_real_inner_div_norm_mul_norm_eq_one_iff y x).mp hcs
    exact ⟨⟨c, hxy⟩, hnorm⟩
  · rintro ⟨⟨c, rfl⟩, hnorm⟩
    rw [frobenius_norm_sq_one_sub_vecMulVec_mul_self_euclidean_eq]
    have hnorm_sq : (‖c • y‖ * ‖y‖) ^ 2 = 1 := by rw [hnorm, one_pow]
    have hmul : ‖c • y‖ ^ 2 * ‖y‖ ^ 2 = 1 := by
      rw [← mul_pow]
      exact hnorm_sq
    have hinner : ⟪c • y, y⟫_ℝ ^ 2 = 1 := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, mul_pow]
      have hsmul : ‖c • y‖ ^ 2 = c ^ 2 * ‖y‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      linear_combination hmul - (‖y‖ ^ 2) * hsmul
    rw [hinner, hmul]
    ring

/-- Symmetric characterization of equality in the rank-one Frobenius lower bound with `y = c • x`.
-/
theorem frobenius_norm_sq_one_sub_vecMulVec_mul_self_eq_card_sub_one_iff_right
    (x y : EuclideanSpace ℝ ι) :
    ‖(1 : Matrix ι ι ℝ) - vecMulVec x.ofLp y.ofLp * vecMulVec x.ofLp y.ofLp‖ ^ 2 =
        (Fintype.card ι : ℝ) - 1 ↔
      (∃ c : ℝ, y = c • x) ∧ ‖x‖ * ‖y‖ = 1 := by
  rw [frobenius_norm_sq_one_sub_vecMulVec_mul_self_eq_card_sub_one_iff,
    exists_smul_and_norm_mul_eq_one_comm]

/-- Global minimizer characterization on a nonempty finite index type `ι`: a pair `(x, y)`
minimizes `‖1 - vecMulVec p.1.ofLp p.2.ofLp * vecMulVec p.1.ofLp p.2.ofLp‖ ^ 2` over `Set.univ`
if and only if `x = c • y` for some `c : ℝ` and `‖x‖ * ‖y‖ = 1`. -/
theorem isMinOn_frobenius_norm_sq_one_sub_vecMulVec_mul_self_iff [Nonempty ι]
    (x y : EuclideanSpace ℝ ι) :
    IsMinOn
        (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          ‖(1 : Matrix ι ι ℝ) -
            vecMulVec p.1.ofLp p.2.ofLp * vecMulVec p.1.ofLp p.2.ofLp‖ ^ 2)
        Set.univ (x, y) ↔
      (∃ c : ℝ, x = c • y) ∧ ‖x‖ * ‖y‖ = 1 := by
  obtain ⟨e₀, he₀_norm⟩ := exists_unit_euclidean (ι := ι)
  have he₀_val :
      ‖(1 : Matrix ι ι ℝ) - vecMulVec e₀.ofLp e₀.ofLp * vecMulVec e₀.ofLp e₀.ofLp‖ ^ 2 =
        (Fintype.card ι : ℝ) - 1 :=
    (frobenius_norm_sq_one_sub_vecMulVec_mul_self_eq_card_sub_one_iff e₀ e₀).mpr
      ⟨⟨1, (one_smul ℝ e₀).symm⟩, by rw [he₀_norm, mul_one]⟩
  rw [← frobenius_norm_sq_one_sub_vecMulVec_mul_self_eq_card_sub_one_iff x y]
  constructor
  · intro hmin
    have hle := hmin (Set.mem_univ (e₀, e₀))
    simp only [Set.mem_ofPred_eq] at hle
    rw [he₀_val] at hle
    exact le_antisymm hle (card_sub_one_le_frobenius_norm_sq_one_sub_vecMulVec_mul_self x y)
  · intro heq p _
    dsimp only
    rw [heq]
    exact card_sub_one_le_frobenius_norm_sq_one_sub_vecMulVec_mul_self p.1 p.2

/-- Symmetric global minimizer characterization on a nonempty finite index type `ι` with
`y = c • x`. -/
theorem isMinOn_frobenius_norm_sq_one_sub_vecMulVec_mul_self_iff_right [Nonempty ι]
    (x y : EuclideanSpace ℝ ι) :
    IsMinOn
        (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          ‖(1 : Matrix ι ι ℝ) -
            vecMulVec p.1.ofLp p.2.ofLp * vecMulVec p.1.ofLp p.2.ofLp‖ ^ 2)
        Set.univ (x, y) ↔
      (∃ c : ℝ, y = c • x) ∧ ‖x‖ * ‖y‖ = 1 := by
  rw [isMinOn_frobenius_norm_sq_one_sub_vecMulVec_mul_self_iff,
    exists_smul_and_norm_mul_eq_one_comm]

/-- On a nonempty finite index type `ι`, the global minimum of
`‖1 - vecMulVec x.ofLp y.ofLp * vecMulVec x.ofLp y.ofLp‖ ^ 2` over `EuclideanSpace ℝ ι` is
`(Fintype.card ι : ℝ) - 1`. -/
theorem isLeast_frobenius_norm_sq_one_sub_vecMulVec_mul_self [Nonempty ι] :
    IsLeast
      (Set.range fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        ‖(1 : Matrix ι ι ℝ) - vecMulVec p.1.ofLp p.2.ofLp * vecMulVec p.1.ofLp p.2.ofLp‖ ^ 2)
      ((Fintype.card ι : ℝ) - 1) := by
  obtain ⟨e₀, he₀_norm⟩ := exists_unit_euclidean (ι := ι)
  refine ⟨⟨(e₀, e₀), ?_⟩, ?_⟩
  · exact (frobenius_norm_sq_one_sub_vecMulVec_mul_self_eq_card_sub_one_iff e₀ e₀).mpr
      ⟨⟨1, (one_smul ℝ e₀).symm⟩, by rw [he₀_norm, mul_one]⟩
  · rintro _ ⟨p, rfl⟩
    exact card_sub_one_le_frobenius_norm_sq_one_sub_vecMulVec_mul_self p.1 p.2

end EuclideanMinimizers

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness in `EuclideanSpace ℝ (Fin 2)`: the non-unit collinear vectors
`x = !₂[2, 0]` and `y = !₂[1 / 2, 0]` satisfy `‖x‖ * ‖y‖ = 1` and attain the global minimum
`‖1 - vecMulVec x.ofLp y.ofLp * vecMulVec x.ofLp y.ofLp‖ ^ 2 = 1`. -/
theorem rankOneFrobenius_fin2_witness :
    let x : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
    let y : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 0]
    IsMinOn
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) -
            vecMulVec p.1.ofLp p.2.ofLp * vecMulVec p.1.ofLp p.2.ofLp‖ ^ 2)
        Set.univ (x, y) ∧
      ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) -
        vecMulVec x.ofLp y.ofLp * vecMulVec x.ofLp y.ofLp‖ ^ 2 = 1 := by
  intro x y
  have hcol : ∃ c : ℝ, x = c • y := ⟨4, by
    ext i
    fin_cases i <;> simp [x, y]
    norm_num⟩
  have hx_norm : ‖x‖ = 2 := by
    have hsq : ‖x‖ ^ 2 = (2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [x]
    exact (sq_eq_sq₀ (norm_nonneg x) (by norm_num)).mp hsq
  have hy_norm : ‖y‖ = 1 / 2 := by
    have hsq : ‖y‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [y]
    exact (sq_eq_sq₀ (norm_nonneg y) (by norm_num)).mp hsq
  have hprod : ‖x‖ * ‖y‖ = 1 := by rw [hx_norm, hy_norm]; norm_num
  refine ⟨(isMinOn_frobenius_norm_sq_one_sub_vecMulVec_mul_self_iff x y).mpr ⟨hcol, hprod⟩, ?_⟩
  have heq := (frobenius_norm_sq_one_sub_vecMulVec_mul_self_eq_card_sub_one_iff x y).mpr
    ⟨hcol, hprod⟩
  have hsub : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  rwa [Fintype.card_fin, hsub] at heq

/-- Empty-index sharpness witness: on `ι = Empty`, `(0, 0)` is a global minimizer with minimum
value `0 ≠ (Fintype.card Empty : ℝ) - 1`, whereas the scaling condition `‖x‖ * ‖y‖ = 1` fails,
proving `[Nonempty ι]` cannot be omitted from
`isMinOn_frobenius_norm_sq_one_sub_vecMulVec_mul_self_iff`. -/
theorem rankOneFrobenius_empty_sharpness :
    let obj : EuclideanSpace ℝ Empty × EuclideanSpace ℝ Empty → ℝ := fun p ↦
      ‖(1 : Matrix Empty Empty ℝ) -
        vecMulVec p.1.ofLp p.2.ofLp * vecMulVec p.1.ofLp p.2.ofLp‖ ^ 2
    IsMinOn obj Set.univ (0, 0) ∧
      obj (0, 0) = 0 ∧
      obj (0, 0) ≠ (Fintype.card Empty : ℝ) - 1 ∧
      ¬ ((∃ c : ℝ, (0 : EuclideanSpace ℝ Empty) = c • (0 : EuclideanSpace ℝ Empty)) ∧
        ‖(0 : EuclideanSpace ℝ Empty)‖ * ‖(0 : EuclideanSpace ℝ Empty)‖ = 1) := by
  intro obj
  have hzero : obj (0, 0) = 0 := by
    simp [obj, frobenius_norm_sq_one_sub_vecMulVec_mul_self_euclidean_eq]
  refine ⟨fun p _ ↦ ?_, hzero, ?_, ?_⟩
  · rw [hzero]
    exact sq_nonneg _
  · rw [hzero]
    simp
  · simp

end Witnesses

end Matrix
