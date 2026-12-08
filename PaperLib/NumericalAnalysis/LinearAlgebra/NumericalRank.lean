module

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm
public import TauCeti.Analysis.Matrix.Frobenius

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Numerical Rank, Two-Sided Low-Rank Approximation, and Factored Generalized Eigenproblems

This module develops four interconnected topics in numerical linear algebra inside
`namespace Matrix`:

1. **Numerical $\varepsilon$-rank (`Matrix.numericalRank`)**: for `A : Matrix m n 𝕜` (`[RCLike 𝕜]`)
   and `ε : ℝ`, `A.numericalRank ε := sInf {k : ℕ | ∃ Q, Q.rank ≤ k ∧ ‖A - Q‖ ≤ ε}` in the
   Euclidean spectral operator norm (`Matrix.Norms.L2Operator`). We prove the spectral
   Mirsky–Eckart–Young lower bound, exact characterization via `Matrix.truncatedSVD`, explicit
   negative-tolerance guard (`sInf ∅ = 0`), antitonicity on `[0, ∞)`, `A.numericalRank 0 = A.rank`,
   the singular-value counting formula `#{j | ε < σ_j(A)}`, diagonal specialization, and concrete
   `Fin 2` witnesses on `diag(2, 1)`.
2. **Factored Moore–Penrose pseudoinverse**: over any star-ordered field `R`, we connect column
   linear independence `LinearIndependent R Lᵀ`, `Function.Injective L.mulVec`, and Gram
   invertibility `IsUnit (Lᴴ * L)`; prove the universal rank-free Gram pseudoinverse identities
   `(Zᴴ * Z).pinv = Z.pinv * Z.pinvᴴ`, `(Z * Zᴴ).pinv = Z.pinvᴴ * Z.pinv`, and
   `Z * (Zᴴ * Z).pinv * Zᴴ = Z * Z.pinv`; and establish the triple-product reverse-order law
   `(L * S * R₀).pinv = R₀.pinv * S⁻¹ * L.pinv` together with its spectral factorization corollary
   `(Wᴴ * P * W).pinv = (Uᴴ * W).pinv * (diagonal s)⁻¹ * (Wᴴ * U).pinv`.
3. **Two-sided low-rank approximation (`Matrix.twoSidedApprox`, `Matrix.sketchNystromApprox`,
   `Matrix.gramCore`, `Matrix.gramLowRankApprox`)**: the ansatz `Z * B * Zᴴ`, the sketched Nyström
   approximant `Z * (Wᴴ * Z).pinv * Zᴴ` (named `sketchNystromApprox` to complement the
   column-submatrix `Matrix.nystromApprox` in
   `PaperLib.LinearAlgebra.Matrix.CrossApproximation`), and the Gram-projected approximant
   `Z * ((Zᴴ * Z).pinv * (Zᴴ * P * Z) * (Zᴴ * Z).pinv) * Zᴴ = (Z * Z.pinv) * P * (Z * Z.pinv)`.
   We establish compressed reproduction, cyclic trace formulas, exact Frobenius Pythagorean
   orthogonality and global optimality of `gramLowRankApprox P Z`, and exact recovery for both
   approximants under full column rank of `Wᴴ * U`.
4. **Factored generalized eigenvalue and trace correspondence**: for `P = U * diagonal s * Uᴴ` with
   `Uᴴ * U = 1`, we prove forward existence at `C = (Uᴴ * W).pinv`, quadratic/linear reduction,
   converse permutation recovery under `IsUnit (Uᴴ * W * C)` via the Leibniz determinant expansion,
   trace equality `(diagonal ξ).trace = (diagonal s).trace = P.trace`, the factored pseudoinverse
   trace identity `((Wᴴ * P * W).pinv * (Wᴴ * P ^ 2 * W)).trace = P.trace`, and a sharpness
   counterexample (`exists_rank_deficient_generalizedEigenvalue_ne`).

## Main declarations

- `Matrix.numericalRank`, `Matrix.singularValues_le_l2_opNorm_self_sub_of_rank_le`,
  `Matrix.numericalRank_of_neg`, `Matrix.numericalRank_zero`, `Matrix.numericalRank_anti`,
  `Matrix.numericalRank_eq_card_singularValues_gt`, `Matrix.numericalRank_diagonal_of_antitone`.
- `Matrix.linearIndependent_transpose_iff_mulVec_injective`,
  `Matrix.isUnit_conjTranspose_mul_self_iff_linearIndependent_transpose`,
  `Matrix.pinv_conjTranspose_mul_self`, `Matrix.pinv_self_mul_conjTranspose`,
  `Matrix.pinv_mul_mul_of_full_rank`, `Matrix.pinv_conjTranspose_mul_diagonal_mul_of_isUnit`.
- `Matrix.twoSidedApprox`, `Matrix.sketchNystromApprox`, `Matrix.gramCore`,
  `Matrix.gramLowRankApprox`, `Matrix.gramLowRankApprox_eq_rangeProj_mul`,
  `Matrix.frobenius_inner_sub_gramLowRankApprox_twoSidedApprox`,
  `Matrix.frobenius_norm_sq_sub_twoSidedApprox`, `Matrix.frobenius_norm_sub_gramLowRankApprox_le`,
  `Matrix.sketchNystromApprox_eq_of_isUnit`, `Matrix.gramLowRankApprox_eq_of_isUnit`.
- `Matrix.generalizedEigenvalue_pinv_of_isUnit`, `Matrix.diagonal_mul_eq_of_generalizedEigenvalue`,
  `Matrix.exists_perm_eq_of_diagonal_mul_eq_mul_diagonal`,
  `Matrix.exists_perm_generalizedEigenvalue_eq_of_isUnit`,
  `Matrix.trace_diagonal_eq_trace_of_generalizedEigenvalue`,
  `Matrix.trace_pinv_conjTranspose_mul_sq_eq_trace`,
  `Matrix.exists_rank_deficient_generalizedEigenvalue_ne`.
-/

@[expose] public section

open scoped Matrix ComplexOrder InnerProductSpace

namespace Matrix

/-! ### Numerical `ε`-rank and Mirsky–Eckart–Young characterization -/

section NumericalRank

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator in
/-- The *numerical `ε`-rank* of `A : Matrix m n 𝕜` in the Euclidean spectral operator norm:
`sInf {k : ℕ | ∃ Q : Matrix m n 𝕜, Q.rank ≤ k ∧ ‖A - Q‖ ≤ ε}`. For `ε < 0`, the defining set is
empty and the totalized `sInf` on `ℕ` returns `0` (`Matrix.numericalRank_of_neg`). -/
noncomputable def numericalRank (A : Matrix m n 𝕜) (ε : ℝ) : ℕ :=
  sInf {k : ℕ | ∃ Q : Matrix m n 𝕜, Q.rank ≤ k ∧ ‖A - Q‖ ≤ ε}

open scoped Matrix.Norms.L2Operator in
/-- Definitional unfolding of `Matrix.numericalRank`. -/
theorem numericalRank_def (A : Matrix m n 𝕜) (ε : ℝ) :
    A.numericalRank ε = sInf {k : ℕ | ∃ Q : Matrix m n 𝕜, Q.rank ≤ k ∧ ‖A - Q‖ ≤ ε} := rfl

open scoped Matrix.Norms.L2Operator in
/-- **Spectral Mirsky–Eckart–Young lower bound.** For every `Q` with `Q.rank ≤ k`,
`(toEuclideanLin A).singularValues k ≤ ‖A - Q‖`. -/
theorem singularValues_le_l2_opNorm_self_sub_of_rank_le (A : Matrix m n 𝕜) {Q : Matrix m n 𝕜}
    {k : ℕ} (hQ : Q.rank ≤ k) : (toEuclideanLin A).singularValues k ≤ ‖A - Q‖ := by
  have hQ0 : (toEuclideanLin Q).singularValues k = 0 := by
    rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← rank_eq_finrank_range_toEuclideanLin]
    exact hQ
  have hweyl := LinearMap.abs_singularValues_sub_singularValues_le
    (toEuclideanLin A) (toEuclideanLin Q) k
  rw [hQ0, sub_zero, abs_of_nonneg (LinearMap.singularValues_nonneg _ _), ← map_sub] at hweyl
  simpa only [Matrix.l2_opNorm_def, LinearEquiv.trans_apply] using hweyl

open scoped Matrix.Norms.L2Operator in
/-- `A` admits a rank-at-most-`k` approximation within spectral distance `ε` iff
`(toEuclideanLin A).singularValues k ≤ ε`. Holds for every `ε : ℝ`. -/
theorem exists_rank_le_and_l2_opNorm_sub_le_iff (A : Matrix m n 𝕜) (k : ℕ) (ε : ℝ) :
    (∃ Q : Matrix m n 𝕜, Q.rank ≤ k ∧ ‖A - Q‖ ≤ ε) ↔
      (toEuclideanLin A).singularValues k ≤ ε :=
  ⟨fun ⟨_, hQr, hQn⟩ ↦ (singularValues_le_l2_opNorm_self_sub_of_rank_le A hQr).trans hQn,
    fun h ↦ ⟨A.truncatedSVD k, A.rank_truncatedSVD_le k,
      (A.l2_opNorm_sub_truncatedSVD k).trans_le h⟩⟩

/-- `A.numericalRank ε = sInf {k : ℕ | (toEuclideanLin A).singularValues k ≤ ε}`. -/
theorem numericalRank_eq_sInf_singularValues_le (A : Matrix m n 𝕜) (ε : ℝ) :
    A.numericalRank ε = sInf {k : ℕ | (toEuclideanLin A).singularValues k ≤ ε} := by
  rw [numericalRank_def]; congr 1; ext k
  exact exists_rank_le_and_l2_opNorm_sub_le_iff A k ε

/-- Totalized-value guard: for `ε < 0`, the defining set is empty, so `A.numericalRank ε = 0`. -/
theorem numericalRank_of_neg (A : Matrix m n 𝕜) {ε : ℝ} (hε : ε < 0) :
    A.numericalRank ε = 0 := by
  rw [numericalRank_eq_sInf_singularValues_le]
  have hempty : {k : ℕ | (toEuclideanLin A).singularValues k ≤ ε} = ∅ := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact hε.trans_le (LinearMap.singularValues_nonneg _ _)
  rw [hempty, Nat.sInf_empty]

/-- The zero matrix has numerical `ε`-rank `0` for every `ε : ℝ`. -/
@[simp, grind =]
theorem numericalRank_zero_matrix (ε : ℝ) : (0 : Matrix m n 𝕜).numericalRank ε = 0 := by
  by_cases hε : ε < 0
  · exact numericalRank_of_neg 0 hε
  · rw [numericalRank_def]; refine Nat.eq_zero_of_le_zero (Nat.sInf_le ?_)
    open scoped Matrix.Norms.L2Operator in
    exact ⟨0, by simp, by simpa only [sub_self, norm_zero] using not_lt.mp hε⟩

open scoped Matrix.Norms.L2Operator in
/-- If `Q.rank ≤ k` and `‖A - Q‖ ≤ ε`, then `A.numericalRank ε ≤ k`. -/
theorem numericalRank_le_of_rank_le {A Q : Matrix m n 𝕜} {k : ℕ} {ε : ℝ}
    (hQ : Q.rank ≤ k) (hnorm : ‖A - Q‖ ≤ ε) : A.numericalRank ε ≤ k :=
  Nat.sInf_le ⟨Q, hQ, hnorm⟩

open scoped Matrix.Norms.L2Operator in
/-- If `‖A - Q‖ ≤ ε`, then `A.numericalRank ε ≤ Q.rank`. -/
theorem numericalRank_le_of_l2_opNorm_sub_le {A Q : Matrix m n 𝕜} {ε : ℝ}
    (hnorm : ‖A - Q‖ ≤ ε) : A.numericalRank ε ≤ Q.rank :=
  numericalRank_le_of_rank_le le_rfl hnorm

/-- For every `ε : ℝ`, `A.numericalRank ε ≤ A.rank` (when `ε < 0`, the LHS is `0`). -/
theorem numericalRank_le_rank (A : Matrix m n 𝕜) (ε : ℝ) : A.numericalRank ε ≤ A.rank := by
  by_cases hε : ε < 0
  · rw [numericalRank_of_neg A hε]; exact Nat.zero_le _
  · refine numericalRank_le_of_l2_opNorm_sub_le (Q := A) ?_
    open scoped Matrix.Norms.L2Operator in
    simpa only [sub_self, norm_zero] using not_lt.mp hε

/-- For every `ε : ℝ`, `A.numericalRank ε ≤ min (Fintype.card m) (Fintype.card n)`. -/
theorem numericalRank_le_min_card (A : Matrix m n 𝕜) (ε : ℝ) :
    A.numericalRank ε ≤ min (Fintype.card m) (Fintype.card n) :=
  (numericalRank_le_rank A ε).trans (le_min A.rank_le_card_height A.rank_le_card_width)

private lemma singularValues_set_nonempty (A : Matrix m n 𝕜) {ε : ℝ} (hε : 0 ≤ ε) :
    {k : ℕ | (toEuclideanLin A).singularValues k ≤ ε}.Nonempty := by
  refine ⟨A.rank, ?_⟩
  have h0 : (toEuclideanLin A).singularValues A.rank = 0 := by
    rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← rank_eq_finrank_range_toEuclideanLin]
  simpa only [Set.mem_ofPred_eq, h0] using hε

/-- For `0 ≤ ε`, `A.numericalRank ε ≤ k ↔ (toEuclideanLin A).singularValues k ≤ ε`. -/
theorem numericalRank_le_iff (A : Matrix m n 𝕜) {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ) :
    A.numericalRank ε ≤ k ↔ (toEuclideanLin A).singularValues k ≤ ε := by
  rw [numericalRank_eq_sInf_singularValues_le]
  exact ⟨fun hle ↦ ((toEuclideanLin A).singularValues_antitone hle).trans
    (Nat.sInf_mem (singularValues_set_nonempty A hε)), fun hk ↦ Nat.sInf_le hk⟩

/-- For `0 ≤ ε`, `k < A.numericalRank ε ↔ ε < (toEuclideanLin A).singularValues k`. -/
theorem lt_numericalRank_iff (A : Matrix m n 𝕜) {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ) :
    k < A.numericalRank ε ↔ ε < (toEuclideanLin A).singularValues k := by
  rw [← not_le, ← not_le, numericalRank_le_iff A hε k]

open scoped Matrix.Norms.L2Operator in
/-- For `0 ≤ ε`, `A.numericalRank ε = 0 ↔ ‖A‖ ≤ ε`. -/
theorem numericalRank_eq_zero_iff (A : Matrix m n 𝕜) {ε : ℝ} (hε : 0 ≤ ε) :
    A.numericalRank ε = 0 ↔ ‖A‖ ≤ ε := by
  rw [← Nat.le_zero, numericalRank_le_iff A hε 0,
    ← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
  rfl

/-- At `ε = 0`, numerical rank equals algebraic matrix rank: `A.numericalRank 0 = A.rank`. -/
@[simp, grind =]
theorem numericalRank_zero (A : Matrix m n 𝕜) : A.numericalRank 0 = A.rank := by
  refine le_antisymm (numericalRank_le_rank A 0) ?_
  by_contra hlt
  have heq : (toEuclideanLin A).singularValues (A.numericalRank 0) = 0 :=
    le_antisymm ((numericalRank_le_iff A le_rfl _).mp le_rfl)
      (LinearMap.singularValues_nonneg _ _)
  rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
    ← rank_eq_finrank_range_toEuclideanLin] at heq
  exact (Nat.lt_of_not_ge hlt).not_ge heq

/-- **Tolerance monotonicity.** If `0 ≤ ε₁ ≤ ε₂`, then `A.numericalRank ε₂ ≤ A.numericalRank ε₁`. -/
theorem numericalRank_anti (A : Matrix m n 𝕜) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hle : ε₁ ≤ ε₂) :
    A.numericalRank ε₂ ≤ A.numericalRank ε₁ := by
  rw [numericalRank_le_iff A (hε₁.trans hle)]
  exact ((numericalRank_le_iff A hε₁ _).mp le_rfl).trans hle

open scoped Matrix.Norms.L2Operator in
/-- For `0 ≤ ε`, `A.truncatedSVD (A.numericalRank ε)` explicitly attains spectral error `≤ ε`. -/
theorem l2_opNorm_sub_truncatedSVD_numericalRank_le (A : Matrix m n 𝕜) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖A - A.truncatedSVD (A.numericalRank ε)‖ ≤ ε := by
  rw [A.l2_opNorm_sub_truncatedSVD]
  exact (numericalRank_le_iff A hε _).mp le_rfl

/-- **Mirsky–Eckart–Young characterization of numerical rank.** For `0 ≤ ε`, `A.numericalRank ε`
equals the number of singular values of `A` strictly greater than `ε`. -/
theorem numericalRank_eq_card_singularValues_gt (A : Matrix m n 𝕜) {ε : ℝ} (hε : 0 ≤ ε) :
    A.numericalRank ε =
      (Finset.univ.filter (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦
        ε < (toEuclideanLin A).singularValues j)).card := by
  have hfilt :
      Finset.univ.filter (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦
          ε < (toEuclideanLin A).singularValues j) =
        Finset.univ.filter (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦
          (j : ℕ) < A.numericalRank ε) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (lt_numericalRank_iff A hε j).symm
  rw [hfilt, Fin.card_filter_val_lt]
  exact (min_eq_right ((numericalRank_le_min_card A ε).trans_eq (min_comm _ _))).symm

/-- For `diagonal d : Matrix (Fin k) (Fin k) 𝕜` with nonincreasing entry norms and `0 ≤ ε`,
`(diagonal d).numericalRank ε = #{i | ε < ‖d i‖}`. -/
theorem numericalRank_diagonal_of_antitone {k : ℕ} (d : Fin k → 𝕜)
    (hd : Antitone fun i ↦ ‖d i‖) {ε : ℝ} (hε : 0 ≤ ε) :
    (diagonal d).numericalRank ε = (Finset.univ.filter fun i : Fin k ↦ ε < ‖d i‖).card := by
  rw [numericalRank_eq_card_singularValues_gt _ hε]
  have hcard : min (Fintype.card (Fin k)) (Fintype.card (Fin k)) = k := by
    rw [Fintype.card_fin, min_self]
  let e := EuclideanSpace.basisFun (Fin k) 𝕜
  have hdiag (j : Fin k) : (toEuclideanLin (diagonal d)).singularValues j = ‖d j‖ := by
    rw [toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.singularValues_toLin_diagonal e d (Equiv.refl (Fin k)) hd j
  refine Finset.card_bij (fun j _ ↦ Fin.cast hcard j) ?_
    (fun _ _ _ _ h ↦ Fin.cast_injective hcard h) fun i hi ↦ ?_
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simpa only [Fin.val_cast, ← hdiag (Fin.cast hcard j)] using hj
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨Fin.cast hcard.symm i, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_cast]; rwa [hdiag i]

end NumericalRank

section NumericalRankWitnesses

private lemma antitone_norm_two_one :
    Antitone (fun i : Fin 2 ↦ ‖(![(2 : ℝ), 1] : Fin 2 → ℝ) i‖) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- Concrete `Fin 2` witness: `diag(2, 1)` has numerical `(1 / 2)`-rank equal to `2`. -/
theorem numericalRank_diag_two_one_half : (diagonal ![(2 : ℝ), 1]).numericalRank (1 / 2) = 2 := by
  rw [numericalRank_diagonal_of_antitone _ antitone_norm_two_one (by norm_num)]
  have hfilt : Finset.univ.filter
      (fun i : Fin 2 ↦ (1 / 2 : ℝ) < ‖(![(2 : ℝ), 1] : Fin 2 → ℝ) i‖) = Finset.univ := by
    ext i; fin_cases i <;> simp <;> norm_num
  rw [hfilt, Finset.card_univ, Fintype.card_fin]

/-- Concrete `Fin 2` witness: `diag(2, 1)` has numerical `(3 / 2)`-rank equal to `1`. -/
theorem numericalRank_diag_two_one_three_halves :
    (diagonal ![(2 : ℝ), 1]).numericalRank (3 / 2) = 1 := by
  rw [numericalRank_diagonal_of_antitone _ antitone_norm_two_one (by norm_num)]
  have hfilt : Finset.univ.filter
      (fun i : Fin 2 ↦ (3 / 2 : ℝ) < ‖(![(2 : ℝ), 1] : Fin 2 → ℝ) i‖) = {0} := by
    ext i; fin_cases i <;> simp <;> norm_num
  rw [hfilt, Finset.card_singleton]

/-- Concrete `Fin 2` witness: `diag(2, 1)` has numerical `3`-rank equal to `0`. -/
theorem numericalRank_diag_two_one_three : (diagonal ![(2 : ℝ), 1]).numericalRank 3 = 0 := by
  rw [numericalRank_diagonal_of_antitone _ antitone_norm_two_one (by norm_num)]
  have hfilt : Finset.univ.filter
      (fun i : Fin 2 ↦ (3 : ℝ) < ‖(![(2 : ℝ), 1] : Fin 2 → ℝ) i‖) = ∅ := by
    ext i; fin_cases i <;> simp; norm_num
  rw [hfilt, Finset.card_empty]

/-- Negative-tolerance guard witness: `diag(2, 1)` returns the totalized value `0` at `ε = -1`. -/
theorem numericalRank_diag_two_one_neg : (diagonal ![(2 : ℝ), 1]).numericalRank (-1) = 0 :=
  numericalRank_of_neg _ (by norm_num)

end NumericalRankWitnesses

/-! ### Factored Moore–Penrose pseudoinverse identities -/

section FieldHelpers

variable {R : Type*} [Field R]

/-- Over a field `R`, linear independence of the columns of `L : Matrix m n R`
(`LinearIndependent R Lᵀ`) is equivalent to injectivity of `L.mulVec`. -/
theorem linearIndependent_transpose_iff_mulVec_injective {m n : Type*} [Fintype n]
    (L : Matrix m n R) : LinearIndependent R Lᵀ ↔ Function.Injective L.mulVec := by
  have hsum (v : n → R) : ∑ j : n, v j • (Lᵀ j : m → R) = L *ᵥ v := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, transpose_apply, smul_eq_mul, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hli : LinearIndependent R (fun j : n ↦ (Lᵀ j : m → R)) ↔
      ∀ v : n → R, ∑ j : n, v j • (Lᵀ j : m → R) = 0 → ∀ j, v j = 0 :=
    Fintype.linearIndependent_iff
  have hinj : Function.Injective L.mulVec ↔ ∀ v : n → R, L *ᵥ v = 0 → v = 0 := by
    change Function.Injective L.mulVecLin ↔ _; rw [injective_iff_map_eq_zero]; rfl
  change LinearIndependent R (fun j : n ↦ (Lᵀ j : m → R)) ↔ _
  rw [hli, hinj]; simp_rw [hsum, funext_iff, Pi.zero_apply]

/-- Over a field `R`, if `∀ i, s i ≠ 0`, then `(diagonal s)⁻¹ = diagonal fun i ↦ (s i)⁻¹`. -/
theorem inv_diagonal_eq_diagonal_inv {r : Type*} [Fintype r] [DecidableEq r] {s : r → R}
    (hs : ∀ i, s i ≠ 0) : (diagonal s)⁻¹ = diagonal fun i ↦ (s i)⁻¹ := by
  refine inv_eq_right_inv ?_; rw [diagonal_mul_diagonal]
  have h1 : (fun i ↦ s i * (s i)⁻¹) = fun _ ↦ 1 := funext fun i ↦ mul_inv_cancel₀ (hs i)
  rw [h1, diagonal_one]

private lemma isUnit_diagonal_of_ne_zero {r : Type*} [Fintype r] [DecidableEq r] {s : r → R}
    (hs : ∀ i, s i ≠ 0) : IsUnit (diagonal s) :=
  isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ isUnit_iff_ne_zero.mpr (hs i))

end FieldHelpers

section FactoredPinv

variable {R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]

/-- Over a star-ordered field `R`, `IsUnit (Lᴴ * L) ↔ LinearIndependent R Lᵀ`. -/
theorem isUnit_conjTranspose_mul_self_iff_linearIndependent_transpose {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (L : Matrix m n R) :
    IsUnit (Lᴴ * L) ↔ LinearIndependent R Lᵀ :=
  (isUnit_conjTranspose_mul_self_iff_mulVec_injective L).trans
    (linearIndependent_transpose_iff_mulVec_injective L).symm

/-- If the columns of `L` are linearly independent, then `Lᴴ * L` is a unit. -/
theorem isUnit_conjTranspose_mul_self_of_linearIndependent {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] {L : Matrix m n R}
    (hL : LinearIndependent R Lᵀ) : IsUnit (Lᴴ * L) :=
  (isUnit_conjTranspose_mul_self_iff_linearIndependent_transpose L).mpr hL

private lemma isUnit_gram_of_linearIndependent_mul {n p r : Type*}
    [Fintype n] [Fintype p] [Fintype r] [DecidableEq r] {U : Matrix n r R} {W : Matrix n p R}
    (hlin : LinearIndependent R (Wᴴ * U)ᵀ) : IsUnit ((Uᴴ * W) * (Wᴴ * U)) := by
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using
    isUnit_conjTranspose_mul_self_of_linearIndependent hlin

/-- Full-column-rank left-inverse identity: `Function.Injective L.mulVec → L.pinv * L = 1`. -/
theorem pinv_mul_self_eq_one_of_mulVec_injective {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] {L : Matrix m n R}
    (hL : Function.Injective L.mulVec) : L.pinv * L = 1 := by
  have hdet : IsUnit (Lᴴ * L).det :=
    (isUnit_iff_isUnit_det _).mp ((isUnit_conjTranspose_mul_self_iff_mulVec_injective L).mpr hL)
  rw [pinv_eq_of_mulVec_injective hL, Matrix.mul_assoc, (Lᴴ * L).nonsing_inv_mul hdet]

/-- Left-inverse identity from Gram invertibility: `IsUnit (Lᴴ * L) → L.pinv * L = 1`. -/
theorem pinv_mul_self_eq_one_of_isUnit_gram {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] {L : Matrix m n R}
    (hL : IsUnit (Lᴴ * L)) : L.pinv * L = 1 :=
  pinv_mul_self_eq_one_of_mulVec_injective
    ((isUnit_conjTranspose_mul_self_iff_mulVec_injective L).mp hL)

/-- Full-row-rank right-inverse identity: `Function.Injective R₀.vecMul → R₀ * R₀.pinv = 1`. -/
theorem self_mul_pinv_eq_one_of_vecMul_injective {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] {R₀ : Matrix m n R}
    (hR₀ : Function.Injective R₀.vecMul) : R₀ * R₀.pinv = 1 := by
  have hdet : IsUnit (R₀ * R₀ᴴ).det :=
    (isUnit_iff_isUnit_det _).mp ((isUnit_self_mul_conjTranspose_iff_vecMul_injective R₀).mpr hR₀)
  rw [pinv_eq_of_vecMul_injective hR₀, ← Matrix.mul_assoc, (R₀ * R₀ᴴ).mul_nonsing_inv hdet]

/-- Right-inverse identity from dual Gram invertibility: `IsUnit (R₀ * R₀ᴴ) → R₀ * R₀.pinv = 1`. -/
theorem self_mul_pinv_eq_one_of_isUnit_gram {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] {R₀ : Matrix m n R}
    (hR₀ : IsUnit (R₀ * R₀ᴴ)) : R₀ * R₀.pinv = 1 :=
  self_mul_pinv_eq_one_of_vecMul_injective
    ((isUnit_self_mul_conjTranspose_iff_vecMul_injective R₀).mp hR₀)

private lemma pinv_conjTranspose_mul_left {n p r : Type*}
    [Fintype n] [Fintype p] [Fintype r] [DecidableEq r] {U : Matrix n r R} {W : Matrix n p R}
    (hUW : IsUnit ((Uᴴ * W) * (Wᴴ * U))) : (Wᴴ * U).pinv * (Wᴴ * U) = 1 :=
  pinv_mul_self_eq_one_of_isUnit_gram (by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using hUW)

private lemma conjTranspose_mul_pinv_right {n p r : Type*}
    [Fintype n] [Fintype p] [Fintype r] [DecidableEq r] {U : Matrix n r R} {W : Matrix n p R}
    (hUW : IsUnit ((Uᴴ * W) * (Wᴴ * U))) : (Uᴴ * W) * (Uᴴ * W).pinv = 1 :=
  self_mul_pinv_eq_one_of_isUnit_gram (by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using hUW)

/-- **Universal Gram pseudoinverse identity.** For every `Z : Matrix m n R` (with no rank
assumption), `(Zᴴ * Z).pinv = Z.pinv * Z.pinvᴴ`. -/
theorem pinv_conjTranspose_mul_self {m n : Type*} [Fintype m] [Fintype n] (Z : Matrix m n R) :
    (Zᴴ * Z).pinv = Z.pinv * Z.pinvᴴ := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  have h1 : (Zᴴ * Z) * (Z.pinv * Z.pinvᴴ) = Z.pinv * Z := by
    calc (Zᴴ * Z) * (Z.pinv * Z.pinvᴴ)
        = (Zᴴ * Z * Z.pinv) * Z.pinvᴴ := by simp only [Matrix.mul_assoc]
      _ = Zᴴ * Z.pinvᴴ := by rw [conjTranspose_mul_self_mul_pinv]
      _ = (Z.pinv * Z)ᴴ := (conjTranspose_mul Z.pinv Z).symm
      _ = Z.pinv * Z := (isHermitian_pinv_mul Z).eq
  have h2 : (Z.pinv * Z.pinvᴴ) * (Zᴴ * Z) = Z.pinv * Z := by
    calc (Z.pinv * Z.pinvᴴ) * (Zᴴ * Z)
        = Z.pinv * (Z * Z.pinv)ᴴ * Z := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = (Z.pinv * Z * Z.pinv) * Z := by
            rw [(isHermitian_mul_pinv Z).eq]; simp only [Matrix.mul_assoc]
      _ = Z.pinv * Z := by rw [pinv_mul_self_mul_pinv]
  refine ⟨?_, ?_, h1 ▸ isHermitian_pinv_mul Z, h2 ▸ isHermitian_pinv_mul Z⟩
  · calc (Zᴴ * Z) * (Z.pinv * Z.pinvᴴ) * (Zᴴ * Z)
        = (Z.pinv * Z)ᴴ * (Zᴴ * Z) := by rw [h1, (isHermitian_pinv_mul Z).eq]
      _ = Zᴴ * (Z * Z.pinv)ᴴ * Z := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = Zᴴ * (Z * Z.pinv * Z) := by
            rw [(isHermitian_mul_pinv Z).eq]; simp only [Matrix.mul_assoc]
      _ = Zᴴ * Z := by rw [mul_pinv_mul_self]
  · calc (Z.pinv * Z.pinvᴴ) * (Zᴴ * Z) * (Z.pinv * Z.pinvᴴ)
        = (Z.pinv * Z * Z.pinv) * Z.pinvᴴ := by rw [h2]; simp only [Matrix.mul_assoc]
      _ = Z.pinv * Z.pinvᴴ := by rw [pinv_mul_self_mul_pinv]

/-- **Universal dual Gram pseudoinverse identity:** `(Z * Zᴴ).pinv = Z.pinvᴴ * Z.pinv`. -/
theorem pinv_self_mul_conjTranspose {m n : Type*} [Fintype m] [Fintype n] (Z : Matrix m n R) :
    (Z * Zᴴ).pinv = Z.pinvᴴ * Z.pinv := by
  simpa only [conjTranspose_conjTranspose, pinv_conjTranspose] using
    pinv_conjTranspose_mul_self Zᴴ

/-- **Triple-product reverse-order law for the Moore–Penrose pseudoinverse.** If `L.mulVec` is
injective, `IsUnit S`, and `R₀.vecMul` is injective, then
`(L * S * R₀).pinv = R₀.pinv * S⁻¹ * L.pinv`. -/
theorem pinv_mul_mul_of_full_rank {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] {L : Matrix m r R} {S : Matrix r r R} {R₀ : Matrix r n R}
    (hL : Function.Injective L.mulVec) (hS : IsUnit S) (hR₀ : Function.Injective R₀.vecMul) :
    (L * S * R₀).pinv = R₀.pinv * S⁻¹ * L.pinv := by
  have hLp : L.pinv * L = 1 := pinv_mul_self_eq_one_of_mulVec_injective hL
  have hRp : R₀ * R₀.pinv = 1 := self_mul_pinv_eq_one_of_vecMul_injective hR₀
  have hdet : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hS
  have hAG : (L * S * R₀) * (R₀.pinv * S⁻¹ * L.pinv) = L * L.pinv := by
    calc (L * S * R₀) * (R₀.pinv * S⁻¹ * L.pinv)
        = L * (S * ((R₀ * R₀.pinv) * S⁻¹)) * L.pinv := by simp only [Matrix.mul_assoc]
      _ = L * (S * S⁻¹) * L.pinv := by rw [hRp, Matrix.one_mul]
      _ = L * L.pinv := by rw [S.mul_nonsing_inv hdet, Matrix.mul_one]
  have hGA : (R₀.pinv * S⁻¹ * L.pinv) * (L * S * R₀) = R₀.pinv * R₀ := by
    calc (R₀.pinv * S⁻¹ * L.pinv) * (L * S * R₀)
        = R₀.pinv * (S⁻¹ * ((L.pinv * L) * S)) * R₀ := by simp only [Matrix.mul_assoc]
      _ = R₀.pinv * (S⁻¹ * S) * R₀ := by rw [hLp, Matrix.one_mul]
      _ = R₀.pinv * R₀ := by rw [S.nonsing_inv_mul hdet, Matrix.mul_one]
  refine pinv_eq_iff_isMoorePenroseInverse.mpr
    ⟨?_, ?_, hAG ▸ isHermitian_mul_pinv L, hGA ▸ isHermitian_pinv_mul R₀⟩
  · calc (L * S * R₀) * (R₀.pinv * S⁻¹ * L.pinv) * (L * S * R₀)
        = (L * L.pinv * L) * S * R₀ := by rw [hAG]; simp only [Matrix.mul_assoc]
      _ = L * S * R₀ := by rw [mul_pinv_mul_self]
  · calc (R₀.pinv * S⁻¹ * L.pinv) * (L * S * R₀) * (R₀.pinv * S⁻¹ * L.pinv)
        = (R₀.pinv * R₀ * R₀.pinv) * S⁻¹ * L.pinv := by rw [hGA]; simp only [Matrix.mul_assoc]
      _ = R₀.pinv * S⁻¹ * L.pinv := by rw [pinv_mul_self_mul_pinv]

/-- Triple-product reverse-order law from Gram matrix invertibility. -/
theorem pinv_mul_mul_of_isUnit_gram {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] {L : Matrix m r R} {S : Matrix r r R} {R₀ : Matrix r n R}
    (hL : IsUnit (Lᴴ * L)) (hS : IsUnit S) (hR₀ : IsUnit (R₀ * R₀ᴴ)) :
    (L * S * R₀).pinv = R₀.pinv * S⁻¹ * L.pinv :=
  pinv_mul_mul_of_full_rank ((isUnit_conjTranspose_mul_self_iff_mulVec_injective L).mp hL) hS
    ((isUnit_self_mul_conjTranspose_iff_vecMul_injective R₀).mp hR₀)

/-- Full-rank product reverse-order law: `(L * R₀).pinv = R₀.pinv * L.pinv`. -/
theorem pinv_mul_of_full_rank {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    {L : Matrix m r R} {R₀ : Matrix r n R}
    (hL : Function.Injective L.mulVec) (hR₀ : Function.Injective R₀.vecMul) :
    (L * R₀).pinv = R₀.pinv * L.pinv := by
  classical
  simpa only [Matrix.mul_one, inv_one] using
    pinv_mul_mul_of_full_rank hL (isUnit_one : IsUnit (1 : Matrix r r R)) hR₀

/-- **Factored pseudoinverse specialization.** If `P = U * diagonal s * Uᴴ`, `∀ i, s i ≠ 0`, and
`IsUnit ((Uᴴ * W) * (Wᴴ * U))`, then
`(Wᴴ * P * W).pinv = (Uᴴ * W).pinv * (diagonal s)⁻¹ * (Wᴴ * U).pinv`. -/
theorem pinv_conjTranspose_mul_diagonal_mul_of_isUnit {n p r : Type*}
    [Fintype n] [Fintype p] [Fintype r] [DecidableEq r]
    {P : Matrix n n R} {U : Matrix n r R} {W : Matrix n p R} {s : r → R}
    (hP : P = U * diagonal s * Uᴴ) (hs : ∀ i, s i ≠ 0)
    (hUW : IsUnit ((Uᴴ * W) * (Wᴴ * U))) :
    (Wᴴ * P * W).pinv = (Uᴴ * W).pinv * (diagonal s)⁻¹ * (Wᴴ * U).pinv := by
  have hfact : Wᴴ * P * W = (Wᴴ * U) * diagonal s * (Uᴴ * W) := by
    rw [hP]; simp only [Matrix.mul_assoc]
  have hL : IsUnit ((Wᴴ * U)ᴴ * (Wᴴ * U)) := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using hUW
  have hR : IsUnit ((Uᴴ * W) * (Uᴴ * W)ᴴ) := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using hUW
  rw [hfact]
  exact pinv_mul_mul_of_isUnit_gram hL (isUnit_diagonal_of_ne_zero hs) hR

/-- Factored pseudoinverse specialization under column linear independence of `Wᴴ * U`. -/
theorem pinv_conjTranspose_mul_diagonal_mul_of_linearIndependent {n p r : Type*}
    [Fintype n] [Fintype p] [Fintype r] [DecidableEq r]
    {P : Matrix n n R} {U : Matrix n r R} {W : Matrix n p R} {s : r → R}
    (hP : P = U * diagonal s * Uᴴ) (hs : ∀ i, s i ≠ 0)
    (hlin : LinearIndependent R (Wᴴ * U)ᵀ) :
    (Wᴴ * P * W).pinv = (Uᴴ * W).pinv * (diagonal s)⁻¹ * (Wᴴ * U).pinv :=
  pinv_conjTranspose_mul_diagonal_mul_of_isUnit hP hs (isUnit_gram_of_linearIndependent_mul hlin)

end FactoredPinv

/-! ### Two-sided low-rank approximation: sketched Nyström and Frobenius-optimal Gram core -/

section TwoSidedAlgebra

variable {R n p : Type*} [Fintype p]

/-- The *two-sided low-rank approximation* `Z * B * Zᴴ` formed from sketch `Z : Matrix n p R` and
core matrix `B : Matrix p p R`. -/
def twoSidedApprox [Semiring R] [StarRing R] (Z : Matrix n p R) (B : Matrix p p R) : Matrix n n R :=
  Z * B * Zᴴ

/-- Definitional expansion of `Matrix.twoSidedApprox`. -/
theorem twoSidedApprox_def [Semiring R] [StarRing R] (Z : Matrix n p R) (B : Matrix p p R) :
    twoSidedApprox Z B = Z * B * Zᴴ := rfl

/-- `twoSidedApprox` vanishes when the sketch `Z` is zero. -/
@[simp, grind =]
theorem twoSidedApprox_zero_left [Semiring R] [StarRing R] (B : Matrix p p R) :
    twoSidedApprox (0 : Matrix n p R) B = 0 := by simp [twoSidedApprox_def]

/-- `twoSidedApprox` vanishes when the core `B` is zero. -/
@[simp, grind =]
theorem twoSidedApprox_zero_right [Semiring R] [StarRing R] (Z : Matrix n p R) :
    twoSidedApprox Z (0 : Matrix p p R) = 0 := by simp [twoSidedApprox_def]

/-- `twoSidedApprox` preserves subtraction in the core matrix `B`. -/
theorem twoSidedApprox_sub_right [Ring R] [StarRing R] (Z : Matrix n p R)
    (B₁ B₂ : Matrix p p R) :
    twoSidedApprox Z (B₁ - B₂) = twoSidedApprox Z B₁ - twoSidedApprox Z B₂ := by
  simp only [twoSidedApprox_def, Matrix.mul_sub, Matrix.sub_mul]

/-- `(twoSidedApprox Z B)ᴴ = twoSidedApprox Z Bᴴ`. -/
theorem conjTranspose_twoSidedApprox [Semiring R] [StarRing R] (Z : Matrix n p R)
    (B : Matrix p p R) : (twoSidedApprox Z B)ᴴ = twoSidedApprox Z Bᴴ := by
  simp only [twoSidedApprox_def, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- If `B` is Hermitian, then `twoSidedApprox Z B` is Hermitian. -/
theorem isHermitian_twoSidedApprox [Semiring R] [StarRing R] (Z : Matrix n p R) {B : Matrix p p R}
    (hB : B.IsHermitian) : (twoSidedApprox Z B).IsHermitian := by
  rw [IsHermitian, conjTranspose_twoSidedApprox, hB.eq]

/-- **Cyclic trace identity:** `(twoSidedApprox Z B).trace = (B * (Zᴴ * Z)).trace`. -/
theorem trace_twoSidedApprox [CommSemiring R] [StarRing R] [Fintype n] (Z : Matrix n p R)
    (B : Matrix p p R) : (twoSidedApprox Z B).trace = (B * (Zᴴ * Z)).trace := by
  rw [twoSidedApprox_def, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]

/-- Rank bound: `(twoSidedApprox Z B).rank ≤ Z.rank`. -/
theorem rank_twoSidedApprox_le_left [CommSemiring R] [StarRing R] [StrongRankCondition R]
    [Fintype n] (Z : Matrix n p R) (B : Matrix p p R) : (twoSidedApprox Z B).rank ≤ Z.rank := by
  rw [twoSidedApprox_def, Matrix.mul_assoc]; exact rank_mul_le_left Z (B * Zᴴ)

end TwoSidedAlgebra

section TwoSidedStarOrderedField

variable {R n p : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype n] [Fintype p]

/-- The *sketched Nyström approximation* `Z * (Wᴴ * Z).pinv * Zᴴ` determined by a test matrix `W`
and sketch `Z`. Named `sketchNystromApprox` to complement the column-submatrix
`Matrix.nystromApprox` in `PaperLib.LinearAlgebra.Matrix.CrossApproximation`. -/
noncomputable def sketchNystromApprox (W Z : Matrix n p R) : Matrix n n R :=
  Z * (Wᴴ * Z).pinv * Zᴴ

/-- Definitional expansion of `Matrix.sketchNystromApprox`. -/
theorem sketchNystromApprox_def (W Z : Matrix n p R) :
    sketchNystromApprox W Z = Z * (Wᴴ * Z).pinv * Zᴴ := rfl

/-- `sketchNystromApprox` vanishes when the test matrix `W` is zero. -/
@[simp, grind =]
theorem sketchNystromApprox_zero_left (Z : Matrix n p R) :
    sketchNystromApprox (0 : Matrix n p R) Z = 0 := by simp [sketchNystromApprox_def]

/-- `sketchNystromApprox` vanishes when the sketch `Z` is zero. -/
@[simp, grind =]
theorem sketchNystromApprox_zero_right (W : Matrix n p R) :
    sketchNystromApprox W (0 : Matrix n p R) = 0 := by simp [sketchNystromApprox_def]

/-- `(sketchNystromApprox W Z)ᴴ = twoSidedApprox Z (Wᴴ * Z)ᴴ.pinv`. -/
theorem conjTranspose_sketchNystromApprox (W Z : Matrix n p R) :
    (sketchNystromApprox W Z)ᴴ = twoSidedApprox Z (Wᴴ * Z)ᴴ.pinv := by
  rw [sketchNystromApprox_def, ← twoSidedApprox_def, conjTranspose_twoSidedApprox,
    pinv_conjTranspose]

/-- If `Wᴴ * Z` is Hermitian, then `sketchNystromApprox W Z` is Hermitian. -/
theorem isHermitian_sketchNystromApprox {W Z : Matrix n p R} (hWZ : (Wᴴ * Z).IsHermitian) :
    (sketchNystromApprox W Z).IsHermitian := by
  rw [IsHermitian, conjTranspose_sketchNystromApprox, hWZ.eq]; rfl

/-- **Exact compressed reproduction:** if `P` is Hermitian and `Z = P * W`, then
`Wᴴ * sketchNystromApprox W Z * W = Wᴴ * P * W`. -/
theorem conjTranspose_mul_sketchNystromApprox_mul {P : Matrix n n R} {W Z : Matrix n p R}
    (hP : P.IsHermitian) (hZ : Z = P * W) : Wᴴ * sketchNystromApprox W Z * W = Wᴴ * P * W := by
  have hZW : Zᴴ * W = Wᴴ * Z := by rw [hZ, conjTranspose_mul, hP.eq, Matrix.mul_assoc]
  calc Wᴴ * sketchNystromApprox W Z * W
      = (Wᴴ * Z) * (Wᴴ * Z).pinv * (Zᴴ * W) := by
          rw [sketchNystromApprox_def]; simp only [Matrix.mul_assoc]
    _ = Wᴴ * Z := by rw [hZW, mul_pinv_mul_self]
    _ = Wᴴ * P * W := by rw [hZ, Matrix.mul_assoc]

/-- Cyclic trace identity: `(sketchNystromApprox W Z).trace = ((Wᴴ * Z).pinv * (Zᴴ * Z)).trace`. -/
theorem trace_sketchNystromApprox (W Z : Matrix n p R) :
    (sketchNystromApprox W Z).trace = ((Wᴴ * Z).pinv * (Zᴴ * Z)).trace :=
  trace_twoSidedApprox Z (Wᴴ * Z).pinv

/-- Under `P.IsHermitian` and `Z = P * W`,
`(sketchNystromApprox W Z).trace = ((Wᴴ * P * W).pinv * (Wᴴ * P ^ 2 * W)).trace`. -/
theorem trace_sketchNystromApprox_eq_trace_pinv_mul_sq [DecidableEq n]
    {P : Matrix n n R} {W Z : Matrix n p R} (hP : P.IsHermitian) (hZ : Z = P * W) :
    (sketchNystromApprox W Z).trace = ((Wᴴ * P * W).pinv * (Wᴴ * P ^ 2 * W)).trace := by
  rw [trace_sketchNystromApprox]
  have hWZ : Wᴴ * Z = Wᴴ * P * W := by rw [hZ, Matrix.mul_assoc]
  have hZZ : Zᴴ * Z = Wᴴ * P ^ 2 * W := by
    rw [hZ, conjTranspose_mul, hP.eq, sq]; simp only [Matrix.mul_assoc]
  rw [hWZ, hZZ]

/-- The *Frobenius-optimal Gram core* `(Zᴴ * Z).pinv * (Zᴴ * P * Z) * (Zᴴ * Z).pinv`. -/
noncomputable def gramCore (P : Matrix n n R) (Z : Matrix n p R) : Matrix p p R :=
  (Zᴴ * Z).pinv * (Zᴴ * P * Z) * (Zᴴ * Z).pinv

/-- Definitional expansion of `Matrix.gramCore`. -/
theorem gramCore_def (P : Matrix n n R) (Z : Matrix n p R) :
    gramCore P Z = (Zᴴ * Z).pinv * (Zᴴ * P * Z) * (Zᴴ * Z).pinv := rfl

/-- `gramCore` vanishes when the target matrix `P` is zero. -/
@[simp, grind =]
theorem gramCore_zero_left (Z : Matrix n p R) : gramCore (0 : Matrix n n R) Z = 0 := by
  simp [gramCore_def]

/-- `gramCore` vanishes when the sketch `Z` is zero. -/
@[simp, grind =]
theorem gramCore_zero_right (P : Matrix n n R) : gramCore P (0 : Matrix n p R) = 0 := by
  simp [gramCore_def]

/-- If `P` is Hermitian, then `gramCore P Z` is Hermitian. -/
theorem isHermitian_gramCore {P : Matrix n n R} (hP : P.IsHermitian) (Z : Matrix n p R) :
    (gramCore P Z).IsHermitian := by
  have hG : (Zᴴ * Z).pinv.IsHermitian := by
    rw [IsHermitian, ← pinv_conjTranspose, (isHermitian_conjTranspose_mul_self Z).eq]
  rw [IsHermitian, gramCore_def]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, hG.eq, hP.eq, Matrix.mul_assoc]

/-- The *Gram-projected two-sided low-rank approximation* `Z * gramCore P Z * Zᴴ`. -/
noncomputable def gramLowRankApprox (P : Matrix n n R) (Z : Matrix n p R) : Matrix n n R :=
  Z * gramCore P Z * Zᴴ

/-- Definitional expansion of `Matrix.gramLowRankApprox`. -/
theorem gramLowRankApprox_def (P : Matrix n n R) (Z : Matrix n p R) :
    gramLowRankApprox P Z = Z * gramCore P Z * Zᴴ := rfl

/-- `gramLowRankApprox` vanishes when the target matrix `P` is zero. -/
@[simp, grind =]
theorem gramLowRankApprox_zero_left (Z : Matrix n p R) :
    gramLowRankApprox (0 : Matrix n n R) Z = 0 := by simp [gramLowRankApprox_def]

/-- `gramLowRankApprox` vanishes when the sketch `Z` is zero. -/
@[simp, grind =]
theorem gramLowRankApprox_zero_right (P : Matrix n n R) :
    gramLowRankApprox P (0 : Matrix n p R) = 0 := by simp [gramLowRankApprox_def]

/-- **Orthogonal-projection characterization:** for every `P` and `Z` (with no rank assumption),
`gramLowRankApprox P Z = (Z * Z.pinv) * P * (Z * Z.pinv)`. -/
theorem gramLowRankApprox_eq_rangeProj_mul (P : Matrix n n R) (Z : Matrix n p R) :
    gramLowRankApprox P Z = (Z * Z.pinv) * P * (Z * Z.pinv) := by
  calc gramLowRankApprox P Z
      = (Z * (Zᴴ * Z).pinv * Zᴴ) * P * (Z * (Zᴴ * Z).pinv * Zᴴ) := by
          rw [gramLowRankApprox_def, gramCore_def]; simp only [Matrix.mul_assoc]
    _ = (Z * Z.pinv) * P * (Z * Z.pinv) := by
          rw [mul_pinv_conjTranspose_mul_self_mul_conjTranspose]

/-- If `P` is Hermitian, then `gramLowRankApprox P Z` is Hermitian. -/
theorem isHermitian_gramLowRankApprox {P : Matrix n n R} (hP : P.IsHermitian) (Z : Matrix n p R) :
    (gramLowRankApprox P Z).IsHermitian :=
  isHermitian_twoSidedApprox Z (isHermitian_gramCore hP Z)

private lemma conjTranspose_mul_rangeProj (Z : Matrix n p R) : Zᴴ * (Z * Z.pinv) = Zᴴ := by
  calc Zᴴ * (Z * Z.pinv) = Zᴴ * (Z * Z.pinv)ᴴ := by rw [(isHermitian_mul_pinv Z).eq]
    _ = (Z * Z.pinv * Z)ᴴ := (conjTranspose_mul (Z * Z.pinv) Z).symm
    _ = Zᴴ := congrArg conjTranspose (mul_pinv_mul_self Z)

/-- **Exact Gram reproduction:** `(Zᴴ * Z) * gramCore P Z * (Zᴴ * Z) = Zᴴ * P * Z`. -/
theorem conjTranspose_mul_self_mul_gramCore_mul (P : Matrix n n R) (Z : Matrix n p R) :
    (Zᴴ * Z) * gramCore P Z * (Zᴴ * Z) = Zᴴ * P * Z := by
  calc (Zᴴ * Z) * gramCore P Z * (Zᴴ * Z)
      = Zᴴ * gramLowRankApprox P Z * Z := by
          rw [gramLowRankApprox_def]; simp only [Matrix.mul_assoc]
    _ = (Zᴴ * (Z * Z.pinv)) * P * (Z * Z.pinv * Z) := by
          rw [gramLowRankApprox_eq_rangeProj_mul]; simp only [Matrix.mul_assoc]
    _ = Zᴴ * P * Z := by rw [conjTranspose_mul_rangeProj, mul_pinv_mul_self]

/-- Compressing `gramLowRankApprox P Z` by `Zᴴ` and `Z` reproduces `Zᴴ * P * Z`. -/
theorem conjTranspose_mul_gramLowRankApprox_mul (P : Matrix n n R) (Z : Matrix n p R) :
    Zᴴ * gramLowRankApprox P Z * Z = Zᴴ * P * Z := by
  calc Zᴴ * gramLowRankApprox P Z * Z
      = (Zᴴ * Z) * gramCore P Z * (Zᴴ * Z) := by
          rw [gramLowRankApprox_def]; simp only [Matrix.mul_assoc]
    _ = Zᴴ * P * Z := conjTranspose_mul_self_mul_gramCore_mul P Z

/-- Idempotence on the two-sided subspace `{Z * B * Zᴴ}`. -/
@[simp]
theorem gramLowRankApprox_twoSidedApprox (Z : Matrix n p R) (B : Matrix p p R) :
    gramLowRankApprox (twoSidedApprox Z B) Z = twoSidedApprox Z B := by
  calc gramLowRankApprox (twoSidedApprox Z B) Z
      = (Z * Z.pinv * Z) * B * (Zᴴ * (Z * Z.pinv)) := by
          rw [gramLowRankApprox_eq_rangeProj_mul, twoSidedApprox_def]
          simp only [Matrix.mul_assoc]
    _ = twoSidedApprox Z B := by
          rw [mul_pinv_mul_self, conjTranspose_mul_rangeProj, twoSidedApprox_def]

/-- **Exact low-rank recovery for `sketchNystromApprox`.** If `P = U * diagonal s * Uᴴ` is
Hermitian with `∀ i, s i ≠ 0`, `IsUnit ((Uᴴ * W) * (Wᴴ * U))`, and `Z = P * W`, then
`sketchNystromApprox W Z = P`. -/
theorem sketchNystromApprox_eq_of_isUnit {r : Type*} [Fintype r] [DecidableEq r]
    {P : Matrix n n R} {U : Matrix n r R} {W Z : Matrix n p R} {s : r → R}
    (hP : P = U * diagonal s * Uᴴ) (hPherm : P.IsHermitian) (hs : ∀ i, s i ≠ 0)
    (hUW : IsUnit ((Uᴴ * W) * (Wᴴ * U))) (hZ : Z = P * W) :
    sketchNystromApprox W Z = P := by
  have hWZ : Wᴴ * Z = Wᴴ * P * W := by rw [hZ, Matrix.mul_assoc]
  have hSdet : IsUnit (diagonal s).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_diagonal_of_ne_zero hs)
  have hZfact : Z = U * diagonal s * (Uᴴ * W) := by rw [hZ, hP]; simp only [Matrix.mul_assoc]
  have hZhfact : Zᴴ = (Wᴴ * U) * diagonal s * Uᴴ := by
    rw [hZ, conjTranspose_mul, hPherm.eq, hP]; simp only [Matrix.mul_assoc]
  calc sketchNystromApprox W Z
      = Z * (Wᴴ * P * W).pinv * Zᴴ := by rw [sketchNystromApprox_def, hWZ]
    _ = (U * diagonal s * (Uᴴ * W)) *
          ((Uᴴ * W).pinv * (diagonal s)⁻¹ * (Wᴴ * U).pinv) *
          ((Wᴴ * U) * diagonal s * Uᴴ) := by
          rw [hZhfact, hZfact, pinv_conjTranspose_mul_diagonal_mul_of_isUnit hP hs hUW]
    _ = U * diagonal s * ((Uᴴ * W) * (Uᴴ * W).pinv) * (diagonal s)⁻¹ *
          ((Wᴴ * U).pinv * (Wᴴ * U)) * diagonal s * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (diagonal s * (diagonal s)⁻¹) * diagonal s * Uᴴ := by
          rw [conjTranspose_mul_pinv_right hUW, pinv_conjTranspose_mul_left hUW,
            Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = P := by rw [(diagonal s).mul_nonsing_inv hSdet, Matrix.mul_one, ← hP]

/-- Exact recovery for `sketchNystromApprox` under `LinearIndependent R (Wᴴ * U)ᵀ`. -/
theorem sketchNystromApprox_eq_of_linearIndependent {r : Type*} [Fintype r] [DecidableEq r]
    {P : Matrix n n R} {U : Matrix n r R} {W Z : Matrix n p R} {s : r → R}
    (hP : P = U * diagonal s * Uᴴ) (hPherm : P.IsHermitian) (hs : ∀ i, s i ≠ 0)
    (hlin : LinearIndependent R (Wᴴ * U)ᵀ) (hZ : Z = P * W) :
    sketchNystromApprox W Z = P :=
  sketchNystromApprox_eq_of_isUnit hP hPherm hs (isUnit_gram_of_linearIndependent_mul hlin) hZ

/-- **Exact low-rank recovery for `gramLowRankApprox`.** Follows directly from
`sketchNystromApprox_eq_of_isUnit` and idempotence on `{Z * B * Zᴴ}`. -/
theorem gramLowRankApprox_eq_of_isUnit {r : Type*} [Fintype r] [DecidableEq r]
    {P : Matrix n n R} {U : Matrix n r R} {W Z : Matrix n p R} {s : r → R}
    (hP : P = U * diagonal s * Uᴴ) (hPherm : P.IsHermitian) (hs : ∀ i, s i ≠ 0)
    (hUW : IsUnit ((Uᴴ * W) * (Wᴴ * U))) (hZ : Z = P * W) :
    gramLowRankApprox P Z = P := by
  have hN : twoSidedApprox Z (Wᴴ * Z).pinv = P :=
    sketchNystromApprox_eq_of_isUnit hP hPherm hs hUW hZ
  calc gramLowRankApprox P Z
      = gramLowRankApprox (twoSidedApprox Z (Wᴴ * Z).pinv) Z := by rw [hN]
    _ = P := (gramLowRankApprox_twoSidedApprox Z _).trans hN

/-- Exact recovery for `gramLowRankApprox` under `LinearIndependent R (Wᴴ * U)ᵀ`. -/
theorem gramLowRankApprox_eq_of_linearIndependent {r : Type*} [Fintype r] [DecidableEq r]
    {P : Matrix n n R} {U : Matrix n r R} {W Z : Matrix n p R} {s : r → R}
    (hP : P = U * diagonal s * Uᴴ) (hPherm : P.IsHermitian) (hs : ∀ i, s i ≠ 0)
    (hlin : LinearIndependent R (Wᴴ * U)ᵀ) (hZ : Z = P * W) :
    gramLowRankApprox P Z = P :=
  gramLowRankApprox_eq_of_isUnit hP hPherm hs (isUnit_gram_of_linearIndependent_mul hlin) hZ

end TwoSidedStarOrderedField

section TwoSidedFrobenius

variable {𝕜 n p : Type*} [RCLike 𝕜] [Fintype n] [Fintype p]

open scoped Matrix.Norms.Frobenius

/-- **Frobenius orthogonality.** The residual `P - gramLowRankApprox P Z` is Frobenius-orthogonal
to every two-sided approximation `twoSidedApprox Z B`. -/
theorem frobenius_inner_sub_gramLowRankApprox_twoSidedApprox (P : Matrix n n 𝕜)
    (Z : Matrix n p 𝕜) (B : Matrix p p 𝕜) :
    ⟪P - gramLowRankApprox P Z, twoSidedApprox Z B⟫_𝕜 = 0 := by
  set Q := Z * Z.pinv with hQ_def
  have hQH : Qᴴ = Q := (isHermitian_mul_pinv Z).eq
  have hQQ : Q * Q = Q := by
    calc Q * Q = (Z * Z.pinv * Z) * Z.pinv := by simp only [hQ_def, Matrix.mul_assoc]
      _ = Q := by rw [mul_pinv_mul_self, ← hQ_def]
  have hG : gramLowRankApprox P Z = Q * P * Q := gramLowRankApprox_eq_rangeProj_mul P Z
  have hY : Q * twoSidedApprox Z B * Q = twoSidedApprox Z B := by
    calc Q * twoSidedApprox Z B * Q
        = (Z * Z.pinv * Z) * B * (Zᴴ * (Z * Z.pinv)) := by
            rw [twoSidedApprox_def, hQ_def]; simp only [Matrix.mul_assoc]
      _ = twoSidedApprox Z B := by
            rw [mul_pinv_mul_self, conjTranspose_mul_rangeProj, twoSidedApprox_def]
  have hzero : Q * (P - Q * P * Q)ᴴ * Q = 0 := by
    rw [conjTranspose_sub, conjTranspose_mul (Q * P) Q, conjTranspose_mul Q P, hQH]
    calc Q * (Pᴴ - Q * (Pᴴ * Q)) * Q
        = Q * Pᴴ * Q - (Q * Q) * Pᴴ * (Q * Q) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hQQ, sub_self]
  rw [frobenius_inner_eq_trace_conjTranspose_mul, hG]
  calc ((P - Q * P * Q)ᴴ * twoSidedApprox Z B).trace
      = ((P - Q * P * Q)ᴴ * (Q * twoSidedApprox Z B * Q)).trace := by rw [hY]
    _ = (((P - Q * P * Q)ᴴ * Q * twoSidedApprox Z B) * Q).trace := by
          simp only [Matrix.mul_assoc]
    _ = (Q * ((P - Q * P * Q)ᴴ * Q * twoSidedApprox Z B)).trace := trace_mul_comm _ Q
    _ = ((Q * (P - Q * P * Q)ᴴ * Q) * twoSidedApprox Z B).trace := by
          simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hzero, Matrix.zero_mul, trace_zero]

/-- **Exact Pythagorean Frobenius identity.** For every `P`, `Z`, and `B`,
`‖P - twoSidedApprox Z B‖ ^ 2 = ‖P - gramLowRankApprox P Z‖ ^ 2 +`
`‖twoSidedApprox Z (B - gramCore P Z)‖ ^ 2`. -/
theorem frobenius_norm_sq_sub_twoSidedApprox (P : Matrix n n 𝕜) (Z : Matrix n p 𝕜)
    (B : Matrix p p 𝕜) :
    ‖P - twoSidedApprox Z B‖ ^ 2 =
      ‖P - gramLowRankApprox P Z‖ ^ 2 + ‖twoSidedApprox Z (B - gramCore P Z)‖ ^ 2 := by
  have hsplit : P - twoSidedApprox Z B =
      (P - gramLowRankApprox P Z) + -(twoSidedApprox Z (B - gramCore P Z)) := by
    rw [twoSidedApprox_sub_right, show twoSidedApprox Z (gramCore P Z) = gramLowRankApprox P Z
      from rfl]
    abel
  have horth :
      ⟪P - gramLowRankApprox P Z, -(twoSidedApprox Z (B - gramCore P Z))⟫_𝕜 = 0 := by
    rw [inner_neg_right, frobenius_inner_sub_gramLowRankApprox_twoSidedApprox, neg_zero]
  rw [hsplit, sq,
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) _ _ horth,
    norm_neg, ← sq, ← sq]

/-- **Global Frobenius optimality:** for every `B`,
`‖P - gramLowRankApprox P Z‖ ≤ ‖P - twoSidedApprox Z B‖`. -/
theorem frobenius_norm_sub_gramLowRankApprox_le (P : Matrix n n 𝕜) (Z : Matrix n p 𝕜)
    (B : Matrix p p 𝕜) :
    ‖P - gramLowRankApprox P Z‖ ≤ ‖P - twoSidedApprox Z B‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_sub_twoSidedApprox P Z B]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Equality holds in the global Frobenius bound iff
`twoSidedApprox Z B = gramLowRankApprox P Z`. -/
theorem frobenius_norm_sub_twoSidedApprox_eq_iff (P : Matrix n n 𝕜) (Z : Matrix n p 𝕜)
    (B : Matrix p p 𝕜) :
    ‖P - twoSidedApprox Z B‖ = ‖P - gramLowRankApprox P Z‖ ↔
      twoSidedApprox Z B = gramLowRankApprox P Z := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hsq := frobenius_norm_sq_sub_twoSidedApprox P Z B
  rw [heq] at hsq
  have hzero : twoSidedApprox Z (B - gramCore P Z) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  rw [twoSidedApprox_sub_right, sub_eq_zero] at hzero
  exact hzero

/-- Concrete `Fin 2` non-vacuity witness showing exact recovery by both `sketchNystromApprox` and
`gramLowRankApprox` and strict Frobenius excess for `B = 0`. -/
theorem exists_twoSidedApprox_exact_and_strict_excess_fin_two :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (W : Matrix (Fin 2) (Fin 1) ℝ),
      P ≠ 0 ∧
      sketchNystromApprox W (P * W) = P ∧
      gramLowRankApprox P (P * W) = P ∧
      ‖P - gramLowRankApprox P (P * W)‖ < ‖P - twoSidedApprox (P * W) 0‖ := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
  let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let W : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  have hP0 : P ≠ 0 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h; simp [P] at h00
  have hP : P = U * diagonal ![(1 : ℝ)] * Uᴴ := by
    have hd : diagonal ![(1 : ℝ)] = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext a b; fin_cases a; fin_cases b; simp
    rw [hd, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, U, Matrix.mul_apply]
  have hPherm : P.IsHermitian :=
    IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [P]
  have hs : ∀ i : Fin 1, (![(1 : ℝ)] : Fin 1 → ℝ) i ≠ 0 := fun i ↦ by fin_cases i; norm_num
  have hUW_eq : (Uᴴ * W) * (Wᴴ * U) = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [U, W, Matrix.mul_apply, Fin.sum_univ_two]
  have hUW : IsUnit ((Uᴴ * W) * (Wᴴ * U)) := hUW_eq ▸ isUnit_one
  have hN := sketchNystromApprox_eq_of_isUnit hP hPherm hs hUW (Z := P * W) rfl
  have hG := gramLowRankApprox_eq_of_isUnit hP hPherm hs hUW (Z := P * W) rfl
  refine ⟨P, W, hP0, hN, hG, ?_⟩
  rw [hG, sub_self, norm_zero, twoSidedApprox_zero_right, sub_zero]
  exact norm_pos_iff.mpr hP0

end TwoSidedFrobenius

/-! ### Factored generalized eigenvalue spectral and trace correspondence -/

section DiagonalIntertwining

variable {K r : Type*} [CommRing K] [IsDomain K] [Fintype r] [DecidableEq r]

/-- **Diagonal-intertwining permutation recovery via Leibniz expansion.** Over an integral domain
`K`, if `M.det ≠ 0` and `diagonal s * M = M * diagonal ξ`, then there exists `π : Equiv.Perm r`
such that `M (π i) i ≠ 0` and `ξ i = s (π i)` for every `i : r`. -/
theorem exists_perm_eq_of_diagonal_mul_eq_mul_diagonal {M : Matrix r r K} {s ξ : r → K}
    (hdet : M.det ≠ 0) (hcomm : diagonal s * M = M * diagonal ξ) :
    ∃ π : Equiv.Perm r, ∀ i : r, M (π i) i ≠ 0 ∧ ξ i = s (π i) := by
  have hex : ∃ π : Equiv.Perm r, Equiv.Perm.sign π • ∏ i : r, M (π i) i ≠ 0 := by
    by_contra hall; push Not at hall
    exact hdet (by rw [det_apply]; exact Finset.sum_eq_zero fun π _ ↦ hall π)
  obtain ⟨π, hπ⟩ := hex
  have hprod : ∏ i : r, M (π i) i ≠ 0 := fun h0 ↦ hπ (by rw [h0, smul_zero])
  refine ⟨π, fun i ↦ ?_⟩
  have hne : M (π i) i ≠ 0 := fun hi ↦ hprod (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  have hentry := congrArg (fun A : Matrix r r K ↦ A (π i) i) hcomm
  simp only [diagonal_mul, mul_diagonal] at hentry
  exact ⟨hne, mul_left_cancel₀ hne (by rw [← hentry, mul_comm])⟩

end DiagonalIntertwining

section FactoredSquareTrace

variable {R n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]

/-- If `P = U * diagonal s * Uᴴ` with `Uᴴ * U = 1`, then `P ^ 2 = U * diagonal s ^ 2 * Uᴴ`. -/
theorem sq_eq_mul_diagonal_sq_mul_conjTranspose [Semiring R] [StarRing R] [DecidableEq n]
    {P : Matrix n n R} {U : Matrix n r R} {s : r → R}
    (hP : P = U * diagonal s * Uᴴ) (hU : Uᴴ * U = 1) : P ^ 2 = U * diagonal s ^ 2 * Uᴴ := by
  calc P ^ 2 = (U * diagonal s * Uᴴ) * (U * diagonal s * Uᴴ) := by rw [sq, hP]
    _ = U * diagonal s * (Uᴴ * U) * diagonal s * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * diagonal s ^ 2 * Uᴴ := by
          rw [hU, Matrix.mul_one, sq]; simp only [Matrix.mul_assoc]

/-- If `P = U * diagonal s * Uᴴ` with `Uᴴ * U = 1`, then `P.trace = (diagonal s).trace`. -/
theorem trace_eq_trace_diagonal_of_mul_conjTranspose [CommSemiring R] [StarRing R]
    {P : Matrix n n R} {U : Matrix n r R} {s : r → R}
    (hP : P = U * diagonal s * Uᴴ) (hU : Uᴴ * U = 1) : P.trace = (diagonal s).trace := by
  calc P.trace = (U * (diagonal s * Uᴴ)).trace := by rw [hP, Matrix.mul_assoc]
    _ = ((diagonal s * Uᴴ) * U).trace := trace_mul_comm _ _
    _ = (diagonal s * (Uᴴ * U)).trace := by rw [Matrix.mul_assoc]
    _ = (diagonal s).trace := by rw [hU, Matrix.mul_one]

end FactoredSquareTrace

section GeneralizedEigenvalue

variable {R n p r : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype n] [Fintype p] [Fintype r] [DecidableEq r] [DecidableEq n]

omit [PartialOrder R] [StarOrderedRing R] in
private lemma conjTranspose_mul_sq_mul_mul {P : Matrix n n R} {U : Matrix n r R}
    {W : Matrix n p R} (C : Matrix p r R) {s : r → R}
    (hP : P = U * diagonal s * Uᴴ) (hU : Uᴴ * U = 1) :
    (Wᴴ * P ^ 2 * W) * C = (Wᴴ * U) * diagonal s ^ 2 * (Uᴴ * W * C) := by
  rw [sq_eq_mul_diagonal_sq_mul_conjTranspose hP hU]; simp only [Matrix.mul_assoc]

/-- **Forward generalized eigenvalue existence.** If `P = U * diagonal s * Uᴴ`, `Uᴴ * U = 1`, and
`IsUnit ((Uᴴ * W) * (Wᴴ * U))`, then `C = (Uᴴ * W).pinv` satisfies `(Uᴴ * W) * C = 1` and
`(Wᴴ * P ^ 2 * W) * C = (Wᴴ * P * W) * C * diagonal s`. -/
theorem generalizedEigenvalue_pinv_of_isUnit {P : Matrix n n R} {U : Matrix n r R}
    {W : Matrix n p R} {s : r → R} (hP : P = U * diagonal s * Uᴴ) (hU : Uᴴ * U = 1)
    (hUW : IsUnit ((Uᴴ * W) * (Wᴴ * U))) :
    (Uᴴ * W) * (Uᴴ * W).pinv = 1 ∧
      (Wᴴ * P ^ 2 * W) * (Uᴴ * W).pinv = (Wᴴ * P * W) * (Uᴴ * W).pinv * diagonal s := by
  have hR := conjTranspose_mul_pinv_right hUW
  refine ⟨hR, ?_⟩
  calc (Wᴴ * P ^ 2 * W) * (Uᴴ * W).pinv
      = (Wᴴ * U) * diagonal s ^ 2 * ((Uᴴ * W) * (Uᴴ * W).pinv) :=
          conjTranspose_mul_sq_mul_mul _ hP hU
    _ = (Wᴴ * U) * diagonal s * diagonal s := by
          rw [hR, Matrix.mul_one, sq]; simp only [Matrix.mul_assoc]
    _ = (Wᴴ * U) * diagonal s * ((Uᴴ * W) * (Uᴴ * W).pinv) * diagonal s := by
          rw [hR, Matrix.mul_one]
    _ = (Wᴴ * P * W) * (Uᴴ * W).pinv * diagonal s := by rw [hP]; simp only [Matrix.mul_assoc]

/-- Forward generalized eigenvalue existence under `LinearIndependent R (Wᴴ * U)ᵀ`. -/
theorem generalizedEigenvalue_pinv_of_linearIndependent {P : Matrix n n R} {U : Matrix n r R}
    {W : Matrix n p R} {s : r → R} (hP : P = U * diagonal s * Uᴴ) (hU : Uᴴ * U = 1)
    (hlin : LinearIndependent R (Wᴴ * U)ᵀ) :
    (Uᴴ * W) * (Uᴴ * W).pinv = 1 ∧
      (Wᴴ * P ^ 2 * W) * (Uᴴ * W).pinv = (Wᴴ * P * W) * (Uᴴ * W).pinv * diagonal s :=
  generalizedEigenvalue_pinv_of_isUnit hP hU (isUnit_gram_of_linearIndependent_mul hlin)

/-- **Quadratic reduction.** Left-multiplying `(Wᴴ * P ^ 2 * W) * C = (Wᴴ * P * W) * C * diagonal ξ`
by `(Wᴴ * U).pinv` gives
`diagonal s ^ 2 * (Uᴴ * W * C) = diagonal s * (Uᴴ * W * C) * diagonal ξ`. -/
theorem diagonal_sq_mul_eq_of_generalizedEigenvalue {P : Matrix n n R} {U : Matrix n r R}
    {W : Matrix n p R} {C : Matrix p r R} {s ξ : r → R}
    (hP : P = U * diagonal s * Uᴴ) (hU : Uᴴ * U = 1) (hUW : IsUnit ((Uᴴ * W) * (Wᴴ * U)))
    (heig : (Wᴴ * P ^ 2 * W) * C = (Wᴴ * P * W) * C * diagonal ξ) :
    diagonal s ^ 2 * (Uᴴ * W * C) = diagonal s * (Uᴴ * W * C) * diagonal ξ := by
  have hL := pinv_conjTranspose_mul_left hUW
  have hmul := congrArg ((Wᴴ * U).pinv * ·) heig
  rw [conjTranspose_mul_sq_mul_mul C hP hU] at hmul
  have hrhs : (Wᴴ * P * W) * C * diagonal ξ =
      (Wᴴ * U) * diagonal s * (Uᴴ * W * C) * diagonal ξ := by rw [hP]; simp only [Matrix.mul_assoc]
  rw [hrhs] at hmul
  calc diagonal s ^ 2 * (Uᴴ * W * C)
      = ((Wᴴ * U).pinv * (Wᴴ * U)) * diagonal s ^ 2 * (Uᴴ * W * C) := by rw [hL, Matrix.one_mul]
    _ = (Wᴴ * U).pinv * ((Wᴴ * U) * diagonal s ^ 2 * (Uᴴ * W * C)) := by
          simp only [Matrix.mul_assoc]
    _ = (Wᴴ * U).pinv * ((Wᴴ * U) * diagonal s * (Uᴴ * W * C) * diagonal ξ) := hmul
    _ = ((Wᴴ * U).pinv * (Wᴴ * U)) * diagonal s * (Uᴴ * W * C) * diagonal ξ := by
          simp only [Matrix.mul_assoc]
    _ = diagonal s * (Uᴴ * W * C) * diagonal ξ := by rw [hL, Matrix.one_mul]

/-- **Linear reduction.** When in addition `∀ i, s i ≠ 0`, canceling `diagonal s` yields
`diagonal s * (Uᴴ * W * C) = (Uᴴ * W * C) * diagonal ξ`. -/
theorem diagonal_mul_eq_of_generalizedEigenvalue {P : Matrix n n R} {U : Matrix n r R}
    {W : Matrix n p R} {C : Matrix p r R} {s ξ : r → R}
    (hP : P = U * diagonal s * Uᴴ) (hU : Uᴴ * U = 1) (hs : ∀ i, s i ≠ 0)
    (hUW : IsUnit ((Uᴴ * W) * (Wᴴ * U)))
    (heig : (Wᴴ * P ^ 2 * W) * C = (Wᴴ * P * W) * C * diagonal ξ) :
    diagonal s * (Uᴴ * W * C) = (Uᴴ * W * C) * diagonal ξ := by
  have hSdet : IsUnit (diagonal s).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_diagonal_of_ne_zero hs)
  have hmul := congrArg ((diagonal s)⁻¹ * ·)
    (diagonal_sq_mul_eq_of_generalizedEigenvalue hP hU hUW heig)
  calc diagonal s * (Uᴴ * W * C)
      = ((diagonal s)⁻¹ * diagonal s) * diagonal s * (Uᴴ * W * C) := by
          rw [(diagonal s).nonsing_inv_mul hSdet, Matrix.one_mul]
    _ = (diagonal s)⁻¹ * (diagonal s ^ 2 * (Uᴴ * W * C)) := by
          rw [sq]; simp only [Matrix.mul_assoc]
    _ = (diagonal s)⁻¹ * (diagonal s * (Uᴴ * W * C) * diagonal ξ) := hmul
    _ = ((diagonal s)⁻¹ * diagonal s) * (Uᴴ * W * C) * diagonal ξ := by
          simp only [Matrix.mul_assoc]
    _ = (Uᴴ * W * C) * diagonal ξ := by rw [(diagonal s).nonsing_inv_mul hSdet, Matrix.one_mul]

/-- **Converse generalized eigenvalue correspondence (sharp form).** Under
`IsUnit ((Uᴴ * W) * (Wᴴ * U))` and `IsUnit (Uᴴ * W * C)`, every solution `(C, diagonal ξ)` of
`(Wᴴ * P ^ 2 * W) * C = (Wᴴ * P * W) * C * diagonal ξ` recovers `s` up to a permutation `π` with
`(Uᴴ * W * C) (π i) i ≠ 0` and `ξ i = s (π i)`. -/
theorem exists_perm_generalizedEigenvalue_eq_of_isUnit {P : Matrix n n R} {U : Matrix n r R}
    {W : Matrix n p R} {C : Matrix p r R} {s ξ : r → R}
    (hP : P = U * diagonal s * Uᴴ) (hU : Uᴴ * U = 1) (hs : ∀ i, s i ≠ 0)
    (hUW : IsUnit ((Uᴴ * W) * (Wᴴ * U)))
    (heig : (Wᴴ * P ^ 2 * W) * C = (Wᴴ * P * W) * C * diagonal ξ)
    (hUWC : IsUnit (Uᴴ * W * C)) :
    ∃ π : Equiv.Perm r, ∀ i : r, (Uᴴ * W * C) (π i) i ≠ 0 ∧ ξ i = s (π i) :=
  exists_perm_eq_of_diagonal_mul_eq_mul_diagonal ((isUnit_iff_isUnit_det _).mp hUWC).ne_zero
    (diagonal_mul_eq_of_generalizedEigenvalue hP hU hs hUW heig)

/-- Converse generalized eigenvalue correspondence under `LinearIndependent R (Wᴴ * U)ᵀ`. -/
theorem exists_perm_generalizedEigenvalue_eq_of_linearIndependent {P : Matrix n n R}
    {U : Matrix n r R} {W : Matrix n p R} {C : Matrix p r R} {s ξ : r → R}
    (hP : P = U * diagonal s * Uᴴ) (hU : Uᴴ * U = 1) (hs : ∀ i, s i ≠ 0)
    (hlin : LinearIndependent R (Wᴴ * U)ᵀ)
    (heig : (Wᴴ * P ^ 2 * W) * C = (Wᴴ * P * W) * C * diagonal ξ)
    (hUWC : IsUnit (Uᴴ * W * C)) :
    ∃ π : Equiv.Perm r, ∀ i : r, (Uᴴ * W * C) (π i) i ≠ 0 ∧ ξ i = s (π i) :=
  exists_perm_generalizedEigenvalue_eq_of_isUnit hP hU hs
    (isUnit_gram_of_linearIndependent_mul hlin) heig hUWC

/-- Trace equality `(diagonal ξ).trace = (diagonal s).trace` under `IsUnit (Uᴴ * W * C)`. -/
theorem trace_diagonal_eq_of_generalizedEigenvalue {P : Matrix n n R} {U : Matrix n r R}
    {W : Matrix n p R} {C : Matrix p r R} {s ξ : r → R}
    (hP : P = U * diagonal s * Uᴴ) (hU : Uᴴ * U = 1) (hs : ∀ i, s i ≠ 0)
    (hUW : IsUnit ((Uᴴ * W) * (Wᴴ * U)))
    (heig : (Wᴴ * P ^ 2 * W) * C = (Wᴴ * P * W) * C * diagonal ξ)
    (hUWC : IsUnit (Uᴴ * W * C)) : (diagonal ξ).trace = (diagonal s).trace := by
  obtain ⟨π, hπ⟩ := exists_perm_generalizedEigenvalue_eq_of_isUnit hP hU hs hUW heig hUWC
  simp only [trace_diagonal, funext fun i ↦ (hπ i).2]
  exact Equiv.sum_comp π s

/-- Full trace equality `(diagonal ξ).trace = P.trace` under `IsUnit (Uᴴ * W * C)`. -/
theorem trace_diagonal_eq_trace_of_generalizedEigenvalue {P : Matrix n n R} {U : Matrix n r R}
    {W : Matrix n p R} {C : Matrix p r R} {s ξ : r → R}
    (hP : P = U * diagonal s * Uᴴ) (hU : Uᴴ * U = 1) (hs : ∀ i, s i ≠ 0)
    (hUW : IsUnit ((Uᴴ * W) * (Wᴴ * U)))
    (heig : (Wᴴ * P ^ 2 * W) * C = (Wᴴ * P * W) * C * diagonal ξ)
    (hUWC : IsUnit (Uᴴ * W * C)) : (diagonal ξ).trace = P.trace :=
  (trace_diagonal_eq_of_generalizedEigenvalue hP hU hs hUW heig hUWC).trans
    (trace_eq_trace_diagonal_of_mul_conjTranspose hP hU).symm

/-- **Factored pseudoinverse trace identity (diagonal form):**
`((Wᴴ * P * W).pinv * (Wᴴ * P ^ 2 * W)).trace = (diagonal s).trace`. -/
theorem trace_pinv_conjTranspose_mul_sq_eq_trace_diagonal {P : Matrix n n R} {U : Matrix n r R}
    {W : Matrix n p R} {s : r → R} (hP : P = U * diagonal s * Uᴴ) (hU : Uᴴ * U = 1)
    (hs : ∀ i, s i ≠ 0) (hUW : IsUnit ((Uᴴ * W) * (Wᴴ * U))) :
    ((Wᴴ * P * W).pinv * (Wᴴ * P ^ 2 * W)).trace = (diagonal s).trace := by
  have hSdet : IsUnit (diagonal s).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_diagonal_of_ne_zero hs)
  have hprod : (Wᴴ * P * W).pinv * (Wᴴ * P ^ 2 * W) = (Uᴴ * W).pinv * diagonal s * (Uᴴ * W) := by
    rw [pinv_conjTranspose_mul_diagonal_mul_of_isUnit hP hs hUW,
      sq_eq_mul_diagonal_sq_mul_conjTranspose hP hU, sq]
    calc (Uᴴ * W).pinv * (diagonal s)⁻¹ * (Wᴴ * U).pinv *
          (Wᴴ * (U * (diagonal s * diagonal s) * Uᴴ) * W)
        = (Uᴴ * W).pinv * (diagonal s)⁻¹ * ((Wᴴ * U).pinv * (Wᴴ * U)) *
            diagonal s * diagonal s * (Uᴴ * W) := by simp only [Matrix.mul_assoc]
      _ = (Uᴴ * W).pinv * ((diagonal s)⁻¹ * diagonal s) * diagonal s * (Uᴴ * W) := by
            rw [pinv_conjTranspose_mul_left hUW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Uᴴ * W).pinv * diagonal s * (Uᴴ * W) := by
            rw [(diagonal s).nonsing_inv_mul hSdet, Matrix.mul_one]
  rw [hprod, trace_mul_comm, ← Matrix.mul_assoc, conjTranspose_mul_pinv_right hUW, Matrix.one_mul]

/-- **Factored pseudoinverse trace identity:**
`((Wᴴ * P * W).pinv * (Wᴴ * P ^ 2 * W)).trace = P.trace`. -/
theorem trace_pinv_conjTranspose_mul_sq_eq_trace {P : Matrix n n R} {U : Matrix n r R}
    {W : Matrix n p R} {s : r → R} (hP : P = U * diagonal s * Uᴴ) (hU : Uᴴ * U = 1)
    (hs : ∀ i, s i ≠ 0) (hUW : IsUnit ((Uᴴ * W) * (Wᴴ * U))) :
    ((Wᴴ * P * W).pinv * (Wᴴ * P ^ 2 * W)).trace = P.trace :=
  (trace_pinv_conjTranspose_mul_sq_eq_trace_diagonal hP hU hs hUW).trans
    (trace_eq_trace_diagonal_of_mul_conjTranspose hP hU).symm

/-- Factored pseudoinverse trace identity under `LinearIndependent R (Wᴴ * U)ᵀ`. -/
theorem trace_pinv_conjTranspose_mul_sq_eq_trace_of_linearIndependent {P : Matrix n n R}
    {U : Matrix n r R} {W : Matrix n p R} {s : r → R}
    (hP : P = U * diagonal s * Uᴴ) (hU : Uᴴ * U = 1) (hs : ∀ i, s i ≠ 0)
    (hlin : LinearIndependent R (Wᴴ * U)ᵀ) :
    ((Wᴴ * P * W).pinv * (Wᴴ * P ^ 2 * W)).trace = P.trace :=
  trace_pinv_conjTranspose_mul_sq_eq_trace hP hU hs (isUnit_gram_of_linearIndependent_mul hlin)

end GeneralizedEigenvalue

section SharpnessWitness

/-- **Sharpness counterexample (genuine erratum in converse generalized eigenvalue recovery).**
Taking `P = U = (1 : Matrix (Fin 1) (Fin 1) ℂ)`, `s = ![1]`, `W = [1, 0]`, `C = [0, 1]ᵀ ≠ 0`,
and `ξ = ![0]`, the columns of `Wᴴ * U` are linearly independent, `C ≠ 0`, and
`(Wᴴ * P ^ 2 * W) * C = (Wᴴ * P * W) * C * diagonal ξ`, yet `Uᴴ * W * C = 0` is not a unit,
`ξ 0 = 0 ≠ 1 = s 0`, and `(diagonal ξ).trace ≠ P.trace`. -/
theorem exists_rank_deficient_generalizedEigenvalue_ne :
    ∃ (P U : Matrix (Fin 1) (Fin 1) ℂ) (W : Matrix (Fin 1) (Fin 2) ℂ)
      (C : Matrix (Fin 2) (Fin 1) ℂ) (s ξ : Fin 1 → ℂ),
      P = U * diagonal s * Uᴴ ∧
      Uᴴ * U = 1 ∧
      (∀ i, s i ≠ 0) ∧
      LinearIndependent ℂ (Wᴴ * U)ᵀ ∧
      IsUnit ((Uᴴ * W) * (Wᴴ * U)) ∧
      C ≠ 0 ∧
      (Wᴴ * P ^ 2 * W) * C = (Wᴴ * P * W) * C * diagonal ξ ∧
      Uᴴ * W * C = 0 ∧
      ¬ IsUnit (Uᴴ * W * C) ∧
      ξ 0 ≠ s 0 ∧
      (diagonal ξ).trace ≠ P.trace := by
  let P : Matrix (Fin 1) (Fin 1) ℂ := 1
  let U : Matrix (Fin 1) (Fin 1) ℂ := 1
  let s : Fin 1 → ℂ := ![1]
  let W : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![1, 0]]
  let C : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![0], ![1]]
  let ξ : Fin 1 → ℂ := ![0]
  have hP : P = U * diagonal s * Uᴴ := by
    ext i j; fin_cases i; fin_cases j; simp [P, U, s, diagonal]
  have hU : Uᴴ * U = 1 := by simp [U]
  have hs : ∀ i : Fin 1, s i ≠ 0 := fun i ↦ by fin_cases i; simp [s]
  have hUW_eq : (Uᴴ * W) * (Wᴴ * U) = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [U, W, Matrix.mul_apply, Fin.sum_univ_two]
  have hUW : IsUnit ((Uᴴ * W) * (Wᴴ * U)) := hUW_eq ▸ isUnit_one
  have hlin : LinearIndependent ℂ (Wᴴ * U)ᵀ := by
    rw [← isUnit_conjTranspose_mul_self_iff_linearIndependent_transpose]
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using hUW
  have hC0 : C ≠ 0 := fun h ↦ by
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 1) ℂ ↦ M 1 0) h; simp [C] at h10
  have hUWC0 : Uᴴ * W * C = 0 := by
    ext i j; fin_cases i; fin_cases j; simp [U, W, C, Matrix.mul_apply, Fin.sum_univ_two]
  have hWC0 : W * C = 0 := by simpa only [U, conjTranspose_one, Matrix.one_mul] using hUWC0
  have heig : (Wᴴ * P ^ 2 * W) * C = (Wᴴ * P * W) * C * diagonal ξ := by
    simp only [P, one_pow, Matrix.mul_one, Matrix.mul_assoc, hWC0, Matrix.mul_zero,
      Matrix.zero_mul]
  have hnotUnit : ¬ IsUnit (Uᴴ * W * C) := by rw [hUWC0]; exact not_isUnit_zero
  exact ⟨P, U, W, C, s, ξ, hP, hU, hs, hlin, hUW, hC0, heig, hUWC0, hnotUnit,
    by simp [ξ, s], by simp [ξ, P]⟩

end SharpnessWitness

end Matrix
