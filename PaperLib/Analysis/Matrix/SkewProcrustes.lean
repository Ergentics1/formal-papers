module

public import PaperLib.Analysis.Matrix.BlockSVD
public import PaperLib.Analysis.Matrix.PosSemidefProjection
public import PaperLib.Geometry.Riemannian.WeightedStiefel

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Matrix Pseudoinverse Least Squares, Semidefinite-Skew Splitting, and Skew-Symmetric Procrustes

This module develops three interconnected Frobenius-norm matrix approximation theorems over `ℝ`:

1. **Matrix Frobenius least-squares and minimum-norm optimality of `Z₁ * Z₀.pinv`**:
   for rectangular real matrices `Z₁ : Matrix m k ℝ` and `Z₀ : Matrix n k ℝ`, orthogonal residual
   splitting around `Z₁ * Z₀.pinv`, global least-squares optimality and minimizer characterizations,
   minimum-Frobenius-norm optimality among least-squares minimizers, the sharp uniqueness criterion
   `IsEmpty m ∨ Z₀.rank = Fintype.card n`, and the full-row-rank left-pseudoinverse identity and
   Frobenius stability bound.
2. **General-matrix positive-semidefinite cone projection (`Matrix.posSemidefProj`) and
   Gillis–Sharma `(Skew, PosSemidef)` Frobenius splitting**:
   projection `A.posSemidefProj = (isHermitian_symPart A).posSemidefPart` of an arbitrary real
   square matrix via its symmetric part, Jordan splitting of `symPart`, orthogonal conjugation
   equivariance, spectral squared-Frobenius norm formulas, and unique global Frobenius best
   approximation of any `Z : Matrix n n ℝ` by `J - R` with `Jᵀ = -J` and `R.PosSemidef`.
3. **Deng–Hu–Zhang skew-symmetric Procrustes problem**:
   minimizer predicate `Matrix.IsSkewProcrustesMin`, Cauchy–Sylvester Hadamard multiplier
   `Matrix.skewProcrustesMultiplier`, rank-partitioned SVD solution family
   `Matrix.skewProcrustesSol`, exact block-Pythagorean residual identity, complete affine-block
   minimizer characterization, unique minimum-Frobenius-norm solution at `J₄ = 0`, universal
   existence, sharp rank threshold `Fintype.card n ≤ T.rank + 1` for uniqueness, and `Fin 2`
   rank-1 uniqueness and rank-0 non-uniqueness witnesses.

## Main declarations

- **Frobenius least-squares and `pinv` optimality**:
  `Matrix.pinv_transpose`, `Matrix.frobenius_norm_sub_mul_sq_eq_add_pinv`,
  `Matrix.frobenius_norm_sub_pinv_mul_le`, `Matrix.frobenius_norm_sub_mul_eq_iff`,
  `Matrix.forall_frobenius_norm_sub_mul_le_iff`,
  `Matrix.forall_frobenius_norm_sub_mul_le_iff_norm_eq`,
  `Matrix.frobenius_norm_sq_eq_add_of_mul_eq_mul_pinv`,
  `Matrix.frobenius_norm_mul_pinv_le_of_mul_eq`,
  `Matrix.frobenius_norm_eq_mul_pinv_iff_of_mul_eq`,
  `Matrix.forall_frobenius_norm_sub_mul_eq_imp_eq_iff`,
  `Matrix.forall_frobenius_norm_sub_mul_eq_imp_eq_iff_rank_eq_card`,
  `Matrix.mul_pinv_eq_one_of_rank_eq_card`,
  `Matrix.pinv_transpose_mul_transpose_of_rank_eq_card`,
  `Matrix.eq_pinv_transpose_mul_transpose_mul_of_rank_eq_card`,
  `Matrix.frobenius_norm_le_pinv_mul_transpose_mul_of_rank_eq_card`.
- **General-matrix PSD projection and Gillis–Sharma splitting**:
  `Matrix.posSemidefProj`, `Matrix.posSemidefProj_def`,
  `Matrix.posSemidef_posSemidefProj`, `Matrix.isSymm_posSemidefProj`,
  `Matrix.transpose_posSemidefProj`, `Matrix.posSemidefProj_of_isSymm`,
  `Matrix.posSemidefProj_eq_self_iff`, `Matrix.posSemidefProj_zero`,
  `Matrix.posSemidefProj_diagonal`, `Matrix.posSemidefProj_symPart`,
  `Matrix.posSemidefProj_transpose`, `Matrix.symPart_eq_posSemidefProj_sub_posSemidefProj_neg`,
  `Matrix.posSemidefProj_conj_orthogonal`,
  `Matrix.frobenius_norm_sq_posSemidefProj_eq_sum_eigenvalues`,
  `Matrix.frobenius_norm_sq_posSemidefProj_eq_sum_eigenvalues₀`,
  `Matrix.frobenius_norm_sq_sub_skew_sub_posSemidef`,
  `Matrix.sub_skewPart_sub_posSemidefProj_neg`,
  `Matrix.frobenius_norm_sq_posSemidefProj_add_le_sub_skew_sub_posSemidef`,
  `Matrix.frobenius_norm_sub_skewPart_sub_posSemidefProj_neg_le`,
  `Matrix.frobenius_norm_sub_skew_sub_posSemidef_eq_iff`,
  `Matrix.forall_frobenius_norm_sub_skew_sub_posSemidef_le_iff`,
  `Matrix.frobenius_norm_sq_sub_skewPart_sub_posSemidefProj_neg`.
- **Deng–Hu–Zhang skew-symmetric Procrustes theory and witnesses**:
  `Matrix.IsSkewProcrustesMin`, `Matrix.isSkewProcrustesMin_def`,
  `Matrix.isSkewProcrustesMin_iff`, `Matrix.IsSkewProcrustesMin.transpose_eq_neg`,
  `Matrix.IsSkewProcrustesMin.norm_sub_mul_le`, `Matrix.skewProcrustesMultiplier`,
  `Matrix.skewProcrustesMultiplier_def`, `Matrix.skewProcrustesMultiplier_apply`,
  `Matrix.transpose_skewProcrustesMultiplier`, `Matrix.isSymm_skewProcrustesMultiplier`,
  `Matrix.skewProcrustesSol`, `Matrix.skewProcrustesSol_def`,
  `Matrix.transpose_skewProcrustesSol_of_transpose_eq_neg`,
  `Matrix.transpose_skewProcrustesSol_zero`,
  `Matrix.IsBlockSVD.frobenius_norm_sub_mul_sq_skewProcrustesSol_add`,
  `Matrix.IsBlockSVD.isSkewProcrustesMin_skewProcrustesSol`,
  `Matrix.IsBlockSVD.isSkewProcrustesMin_iff`,
  `Matrix.IsBlockSVD.frobenius_norm_sq_eq_skewProcrustesSol_zero_add`,
  `Matrix.IsBlockSVD.frobenius_norm_skewProcrustesSol_zero_le`,
  `Matrix.IsBlockSVD.frobenius_norm_eq_skewProcrustesSol_zero_iff`,
  `Matrix.exists_isSkewProcrustesMin`, `Matrix.existsUnique_isSkewProcrustesMin_iff`,
  `Matrix.isSkewProcrustesMin_fin_two_rank_one_witness`,
  `Matrix.not_existsUnique_isSkewProcrustesMin_fin_two_zero`.
-/

public section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius MatrixOrder

namespace Matrix

section PrivateHelpers

private lemma frobenius_norm_sq_real {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma frobenius_norm_sq_trace_real {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial]

private lemma frobenius_inner_real_eq_trace_mul_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : ⟪A, B⟫_ℝ = (A * Bᵀ).trace := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
    ← trace_transpose, transpose_mul, transpose_transpose, trace_mul_comm]

private lemma mem_orthogonalGroup_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℝ} (hU : U ∈ orthogonalGroup n ℝ) : Uᵀ ∈ orthogonalGroup n ℝ :=
  (mem_orthogonalGroup_iff _ _).mpr <| by
    rw [transpose_transpose]; exact (mem_orthogonalGroup_iff' _ _).mp hU

private lemma frobenius_norm_mul_left_orthogonal {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] {U : Matrix m m ℝ} (hU : U ∈ orthogonalGroup m ℝ) (A : Matrix m n ℝ) :
    ‖U * A‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_trace_real, frobenius_norm_sq_trace_real, transpose_mul]
  have hmul : Aᵀ * Uᵀ * (U * A) = Aᵀ * (Uᵀ * U) * A := by simp only [Matrix.mul_assoc]
  rw [hmul, (mem_orthogonalGroup_iff' _ _).mp hU, Matrix.mul_one]

private lemma frobenius_norm_mul_right_orthogonal {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {V : Matrix n n ℝ} (hV : V ∈ orthogonalGroup n ℝ) (A : Matrix m n ℝ) :
    ‖A * V‖ = ‖A‖ := by
  rw [← frobenius_norm_transpose (A * V), transpose_mul,
    frobenius_norm_mul_left_orthogonal (mem_orthogonalGroup_transpose hV), frobenius_norm_transpose]

private lemma frobenius_norm_conj_orthogonal_both {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {U : Matrix m m ℝ} {V : Matrix n n ℝ}
    (hU : U ∈ orthogonalGroup m ℝ) (hV : V ∈ orthogonalGroup n ℝ) (A : Matrix m n ℝ) :
    ‖U * A * Vᵀ‖ = ‖A‖ := by
  rw [frobenius_norm_mul_right_orthogonal (mem_orthogonalGroup_transpose hV),
    frobenius_norm_mul_left_orthogonal hU]

private lemma frobenius_norm_sq_reindex {a b a' b' : Type*} [Fintype a] [Fintype b]
    [Fintype a'] [Fintype b'] (e₁ : a ≃ a') (e₂ : b ≃ b') (M : Matrix a b ℝ) :
    ‖reindex e₁ e₂ M‖ ^ 2 = ‖M‖ ^ 2 := by
  rw [frobenius_norm_sq_real, frobenius_norm_sq_real, ← e₁.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← e₂.sum_comp]; exact Finset.sum_congr rfl fun j _ ↦ by simp

private lemma frobenius_norm_sq_fromBlocks {a₁ a₂ b₁ b₂ : Type*} [Fintype a₁] [Fintype a₂]
    [Fintype b₁] [Fintype b₂] (A₁₁ : Matrix a₁ b₁ ℝ) (A₁₂ : Matrix a₁ b₂ ℝ)
    (A₂₁ : Matrix a₂ b₁ ℝ) (A₂₂ : Matrix a₂ b₂ ℝ) :
    ‖fromBlocks A₁₁ A₁₂ A₂₁ A₂₂‖ ^ 2 = ‖A₁₁‖ ^ 2 + ‖A₁₂‖ ^ 2 + ‖A₂₁‖ ^ 2 + ‖A₂₂‖ ^ 2 := by
  simp only [frobenius_norm_sq_real, Fintype.sum_sum_type, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Finset.sum_add_distrib]
  ac_rfl

private lemma reindex_neg_eq {a b a' b' : Type*} (e₁ : a ≃ a') (e₂ : b ≃ b') (M : Matrix a b ℝ) :
    reindex e₁ e₂ (-M) = -reindex e₁ e₂ M := by ext i j; simp

private lemma reindex_sub_eq {a b a' b' : Type*} (e₁ : a ≃ a') (e₂ : b ≃ b')
    (M N : Matrix a b ℝ) : reindex e₁ e₂ (M - N) = reindex e₁ e₂ M - reindex e₁ e₂ N := by
  ext i j; simp

end PrivateHelpers

/-! ### 1. Matrix Frobenius Least-Squares, Minimum-Norm `pinv` Optimality, and Row-Rank Bound -/

section FrobeniusLeastSquares

variable {m n k l : Type*} [Fintype m] [Fintype n] [Fintype k]

/-- Over `ℝ`, transposition commutes with the Moore–Penrose pseudoinverse: `Aᵀ.pinv = A.pinvᵀ`. -/
@[simp, grind =] theorem pinv_transpose (A : Matrix m n ℝ) : Aᵀ.pinv = A.pinvᵀ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using pinv_conjTranspose A

private lemma pinv_mul_self_mul_transpose (Z₀ : Matrix n k ℝ) : Z₀.pinv * Z₀ * Z₀ᵀ = Z₀ᵀ := by
  calc Z₀.pinv * Z₀ * Z₀ᵀ = (Z₀.pinv * Z₀)ᵀ * Z₀ᵀ := by rw [(isHermitian_pinv_mul Z₀).isSymm]
    _ = (Z₀ * Z₀.pinv * Z₀)ᵀ := by rw [← transpose_mul, Matrix.mul_assoc]
    _ = Z₀ᵀ := by rw [mul_pinv_mul_self]

/-- **Orthogonal Pythagorean residual decomposition for matrix Frobenius least squares**:
for all `Z₁ : Matrix m k ℝ`, `Z₀ : Matrix n k ℝ`, and `A : Matrix m n ℝ`,
`‖Z₁ - A * Z₀‖ ^ 2 = ‖Z₁ - (Z₁ * Z₀.pinv) * Z₀‖ ^ 2 + ‖(Z₁ * Z₀.pinv - A) * Z₀‖ ^ 2`. -/
theorem frobenius_norm_sub_mul_sq_eq_add_pinv (Z₁ : Matrix m k ℝ) (Z₀ : Matrix n k ℝ)
    (A : Matrix m n ℝ) :
    ‖Z₁ - A * Z₀‖ ^ 2 = ‖Z₁ - (Z₁ * Z₀.pinv) * Z₀‖ ^ 2 + ‖(Z₁ * Z₀.pinv - A) * Z₀‖ ^ 2 := by
  set U : Matrix m k ℝ := Z₁ - (Z₁ * Z₀.pinv) * Z₀
  set V : Matrix m k ℝ := (Z₁ * Z₀.pinv - A) * Z₀
  have hsplit : Z₁ - A * Z₀ = U + V := by simp only [U, V, Matrix.sub_mul]; abel
  have hUZ₀ : U * Z₀ᵀ = 0 := by
    calc U * Z₀ᵀ = Z₁ * Z₀ᵀ - Z₁ * (Z₀.pinv * Z₀ * Z₀ᵀ) := by
          simp only [U, Matrix.sub_mul, Matrix.mul_assoc]
      _ = 0 := by rw [pinv_mul_self_mul_transpose, sub_self]
  have horth : ⟪U, V⟫_ℝ = 0 := by
    rw [frobenius_inner_real_eq_trace_mul_transpose]
    simp only [V, transpose_mul, ← Matrix.mul_assoc U Z₀ᵀ, hUZ₀, Matrix.zero_mul, trace_zero]
  rw [hsplit, norm_add_sq_real, horth]; ring

/-- **Global Frobenius least-squares optimality of `Z₁ * Z₀.pinv`**:
`‖Z₁ - (Z₁ * Z₀.pinv) * Z₀‖ ≤ ‖Z₁ - A * Z₀‖` for every `A : Matrix m n ℝ`. -/
theorem frobenius_norm_sub_pinv_mul_le (Z₁ : Matrix m k ℝ) (Z₀ : Matrix n k ℝ)
    (A : Matrix m n ℝ) : ‖Z₁ - (Z₁ * Z₀.pinv) * Z₀‖ ≤ ‖Z₁ - A * Z₀‖ :=
  le_of_sq_le_sq
    (by linarith [frobenius_norm_sub_mul_sq_eq_add_pinv Z₁ Z₀ A,
      sq_nonneg ‖(Z₁ * Z₀.pinv - A) * Z₀‖]) (norm_nonneg _)

/-- **Characterization of matrix Frobenius least-squares minimizers (residual equality form)**:
`‖Z₁ - A * Z₀‖ = ‖Z₁ - (Z₁ * Z₀.pinv) * Z₀‖` holds iff `A * Z₀ = (Z₁ * Z₀.pinv) * Z₀`. -/
theorem frobenius_norm_sub_mul_eq_iff {Z₁ : Matrix m k ℝ} {Z₀ : Matrix n k ℝ}
    {A : Matrix m n ℝ} :
    ‖Z₁ - A * Z₀‖ = ‖Z₁ - (Z₁ * Z₀.pinv) * Z₀‖ ↔ A * Z₀ = (Z₁ * Z₀.pinv) * Z₀ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hpyth := frobenius_norm_sub_mul_sq_eq_add_pinv Z₁ Z₀ A
  rw [heq] at hpyth
  have hsq0 : ‖(Z₁ * Z₀.pinv - A) * Z₀‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  have hmul0 : (Z₁ * Z₀.pinv - A) * Z₀ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  rw [Matrix.sub_mul, sub_eq_zero] at hmul0; exact hmul0.symm

/-- **Characterization of global matrix Frobenius least-squares minimizers**:
`A` minimizes `B ↦ ‖Z₁ - B * Z₀‖` if and only if `A * Z₀ = (Z₁ * Z₀.pinv) * Z₀`. -/
theorem forall_frobenius_norm_sub_mul_le_iff {Z₁ : Matrix m k ℝ} {Z₀ : Matrix n k ℝ}
    {A : Matrix m n ℝ} :
    (∀ B : Matrix m n ℝ, ‖Z₁ - A * Z₀‖ ≤ ‖Z₁ - B * Z₀‖) ↔ A * Z₀ = (Z₁ * Z₀.pinv) * Z₀ := by
  rw [← frobenius_norm_sub_mul_eq_iff]
  exact ⟨fun h ↦ le_antisymm (h (Z₁ * Z₀.pinv)) (frobenius_norm_sub_pinv_mul_le Z₁ Z₀ A),
    fun h B ↦ h ▸ frobenius_norm_sub_pinv_mul_le Z₁ Z₀ B⟩

/-- Global minimization of `B ↦ ‖Z₁ - B * Z₀‖` is equivalent to attaining the optimal residual
norm `‖Z₁ - (Z₁ * Z₀.pinv) * Z₀‖`. -/
theorem forall_frobenius_norm_sub_mul_le_iff_norm_eq {Z₁ : Matrix m k ℝ} {Z₀ : Matrix n k ℝ}
    {A : Matrix m n ℝ} :
    (∀ B : Matrix m n ℝ, ‖Z₁ - A * Z₀‖ ≤ ‖Z₁ - B * Z₀‖) ↔
      ‖Z₁ - A * Z₀‖ = ‖Z₁ - (Z₁ * Z₀.pinv) * Z₀‖ :=
  forall_frobenius_norm_sub_mul_le_iff.trans frobenius_norm_sub_mul_eq_iff.symm

/-- **Pythagorean Frobenius-norm identity among least-squares minimizers**:
if `A * Z₀ = (Z₁ * Z₀.pinv) * Z₀`, then `‖A‖ ^ 2 = ‖Z₁ * Z₀.pinv‖ ^ 2 + ‖A - Z₁ * Z₀.pinv‖ ^ 2`. -/
theorem frobenius_norm_sq_eq_add_of_mul_eq_mul_pinv {Z₁ : Matrix m k ℝ} {Z₀ : Matrix n k ℝ}
    {A : Matrix m n ℝ} (hA : A * Z₀ = (Z₁ * Z₀.pinv) * Z₀) :
    ‖A‖ ^ 2 = ‖Z₁ * Z₀.pinv‖ ^ 2 + ‖A - Z₁ * Z₀.pinv‖ ^ 2 := by
  set P : Matrix m n ℝ := Z₁ * Z₀.pinv
  set D : Matrix m n ℝ := A - P
  have hDZ₀ : D * Z₀ = 0 := by simp [D, P, Matrix.sub_mul, hA]
  have hPproj : P = P * (Z₀ * Z₀.pinv) := by
    calc P = Z₁ * (Z₀.pinv * Z₀ * Z₀.pinv) := by rw [pinv_mul_self_mul_pinv]
      _ = P * (Z₀ * Z₀.pinv) := by simp only [P, Matrix.mul_assoc]
  have horth : ⟪P, D⟫_ℝ = 0 := by
    rw [real_inner_comm, frobenius_inner_real_eq_trace_mul_transpose, hPproj, transpose_mul,
      (isHermitian_mul_pinv Z₀).isSymm]
    have hmul : D * (Z₀ * Z₀.pinv * Pᵀ) = (D * Z₀) * (Z₀.pinv * Pᵀ) := by
      simp only [Matrix.mul_assoc]
    rw [hmul, hDZ₀, Matrix.zero_mul, trace_zero]
  have hsplit : A = P + D := by simp [D]
  rw [hsplit, norm_add_sq_real, horth]; ring

/-- **Minimum-Frobenius-norm optimality of `Z₁ * Z₀.pinv`**:
for every least-squares minimizer `A` (`A * Z₀ = (Z₁ * Z₀.pinv) * Z₀`), `‖Z₁ * Z₀.pinv‖ ≤ ‖A‖`. -/
theorem frobenius_norm_mul_pinv_le_of_mul_eq {Z₁ : Matrix m k ℝ} {Z₀ : Matrix n k ℝ}
    {A : Matrix m n ℝ} (hA : A * Z₀ = (Z₁ * Z₀.pinv) * Z₀) : ‖Z₁ * Z₀.pinv‖ ≤ ‖A‖ :=
  le_of_sq_le_sq
    (by linarith [frobenius_norm_sq_eq_add_of_mul_eq_mul_pinv hA,
      sq_nonneg ‖A - Z₁ * Z₀.pinv‖]) (norm_nonneg _)

/-- **Uniqueness of the minimum-Frobenius-norm least-squares minimizer**:
among matrices satisfying `A * Z₀ = (Z₁ * Z₀.pinv) * Z₀`, one has `‖A‖ = ‖Z₁ * Z₀.pinv‖` if
and only if `A = Z₁ * Z₀.pinv`. -/
theorem frobenius_norm_eq_mul_pinv_iff_of_mul_eq {Z₁ : Matrix m k ℝ} {Z₀ : Matrix n k ℝ}
    {A : Matrix m n ℝ} (hA : A * Z₀ = (Z₁ * Z₀.pinv) * Z₀) :
    ‖A‖ = ‖Z₁ * Z₀.pinv‖ ↔ A = Z₁ * Z₀.pinv := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hpyth := frobenius_norm_sq_eq_add_of_mul_eq_mul_pinv hA
  rw [heq] at hpyth
  have hsq0 : ‖A - Z₁ * Z₀.pinv‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))

/-- **Sharp rank characterization of least-squares uniqueness**:
`Z₁ * Z₀.pinv` is the unique minimizer of `A ↦ ‖Z₁ - A * Z₀‖` if and only if `IsEmpty m` or
`Z₀` has full row rank `Z₀.rank = Fintype.card n`. -/
theorem forall_frobenius_norm_sub_mul_eq_imp_eq_iff (Z₁ : Matrix m k ℝ) (Z₀ : Matrix n k ℝ) :
    (∀ A : Matrix m n ℝ, ‖Z₁ - A * Z₀‖ = ‖Z₁ - (Z₁ * Z₀.pinv) * Z₀‖ → A = Z₁ * Z₀.pinv) ↔
      IsEmpty m ∨ Z₀.rank = Fintype.card n := by
  rcases isEmpty_or_nonempty m with hm | hne
  · exact ⟨fun _ ↦ Or.inl hm, fun _ A _ ↦ Subsingleton.elim A _⟩
  · obtain ⟨i₀⟩ := hne
    rw [or_iff_right (fun h : IsEmpty m ↦ h.false i₀), rank_eq_card_iff_vecMul_injective]
    refine ⟨fun huniq u v huv ↦ ?_, fun hinj A hnorm ↦ ?_⟩
    · let D : Matrix m n ℝ := Matrix.of fun _ j ↦ u j - v j
      have hDZ₀ : D * Z₀ = 0 := by
        ext i r₀
        have hr₀ := congrFun huv r₀
        simp only [vecMul, dotProduct] at hr₀
        simp only [D, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, sub_mul,
          Finset.sum_sub_distrib, hr₀, sub_self]
      have hnorm : ‖Z₁ - (Z₁ * Z₀.pinv + D) * Z₀‖ = ‖Z₁ - (Z₁ * Z₀.pinv) * Z₀‖ :=
        frobenius_norm_sub_mul_eq_iff.mpr (by rw [Matrix.add_mul, hDZ₀, add_zero])
      have hD0 : D = 0 := by simpa using huniq (Z₁ * Z₀.pinv + D) hnorm
      funext j
      have hj := congrFun (congrFun hD0 i₀) j
      simp only [D, Matrix.of_apply, Matrix.zero_apply] at hj
      exact sub_eq_zero.mp hj
    · have hmul : A * Z₀ = (Z₁ * Z₀.pinv) * Z₀ := frobenius_norm_sub_mul_eq_iff.mp hnorm
      ext i j
      exact congrFun (hinj (funext fun r₀ ↦ congrFun (congrFun hmul i) r₀)) j

/-- When `m` is nonempty, `Z₁ * Z₀.pinv` is the unique least-squares minimizer of
`A ↦ ‖Z₁ - A * Z₀‖` if and only if `Z₀.rank = Fintype.card n`. -/
theorem forall_frobenius_norm_sub_mul_eq_imp_eq_iff_rank_eq_card [Nonempty m]
    (Z₁ : Matrix m k ℝ) (Z₀ : Matrix n k ℝ) :
    (∀ A : Matrix m n ℝ, ‖Z₁ - A * Z₀‖ = ‖Z₁ - (Z₁ * Z₀.pinv) * Z₀‖ → A = Z₁ * Z₀.pinv) ↔
      Z₀.rank = Fintype.card n := by
  rw [forall_frobenius_norm_sub_mul_eq_imp_eq_iff]; simp

/-- **Full-row-rank right-pseudoinverse identity**: if `T : Matrix n k ℝ` has full row rank
`T.rank = Fintype.card n`, then `T * T.pinv = 1`. -/
theorem mul_pinv_eq_one_of_rank_eq_card [DecidableEq n] {T : Matrix n k ℝ}
    (hT : T.rank = Fintype.card n) : T * T.pinv = 1 := by
  have hinj : Function.Injective T.vecMul := T.rank_eq_card_iff_vecMul_injective.mp hT
  have hdet : IsUnit (T * Tᴴ).det :=
    (isUnit_iff_isUnit_det _).mp ((isUnit_self_mul_conjTranspose_iff_rank_eq_card T).mpr hT)
  rw [pinv_eq_of_vecMul_injective hinj, ← Matrix.mul_assoc, (T * Tᴴ).mul_nonsing_inv hdet]

/-- **Full-row-rank transposed left-pseudoinverse identity**: if `T : Matrix n k ℝ` has full row
rank `T.rank = Fintype.card n`, then `Tᵀ.pinv * Tᵀ = 1`. -/
theorem pinv_transpose_mul_transpose_of_rank_eq_card [DecidableEq n] {T : Matrix n k ℝ}
    (hT : T.rank = Fintype.card n) : Tᵀ.pinv * Tᵀ = 1 := by
  rw [pinv_transpose, ← transpose_mul, mul_pinv_eq_one_of_rank_eq_card hT, transpose_one]

/-- If `T : Matrix n k ℝ` has full row rank `T.rank = Fintype.card n`, then every
`M : Matrix n l ℝ` satisfies `M = Tᵀ.pinv * (Tᵀ * M)`. -/
theorem eq_pinv_transpose_mul_transpose_mul_of_rank_eq_card {T : Matrix n k ℝ}
    (hT : T.rank = Fintype.card n) (M : Matrix n l ℝ) : M = Tᵀ.pinv * (Tᵀ * M) := by
  classical
  rw [← Matrix.mul_assoc, pinv_transpose_mul_transpose_of_rank_eq_card hT, Matrix.one_mul]

/-- **Full-row-rank Frobenius stability bound**: if `T : Matrix n k ℝ` has full row rank
`T.rank = Fintype.card n`, then `‖M‖ ≤ ‖T.pinv‖ * ‖Tᵀ * M‖` for every `M : Matrix n l ℝ`. -/
theorem frobenius_norm_le_pinv_mul_transpose_mul_of_rank_eq_card [Fintype l] {T : Matrix n k ℝ}
    (hT : T.rank = Fintype.card n) (M : Matrix n l ℝ) : ‖M‖ ≤ ‖T.pinv‖ * ‖Tᵀ * M‖ := by
  calc ‖M‖ = ‖Tᵀ.pinv * (Tᵀ * M)‖ :=
        congrArg norm (eq_pinv_transpose_mul_transpose_mul_of_rank_eq_card hT M)
    _ ≤ ‖Tᵀ.pinv‖ * ‖Tᵀ * M‖ := frobenius_norm_mul _ _
    _ = ‖T.pinv‖ * ‖Tᵀ * M‖ := by rw [pinv_transpose, frobenius_norm_transpose]

end FrobeniusLeastSquares

/-! ### 2. General-Matrix PSD Cone Projection and Gillis–Sharma `(Skew, PosSemidef)` Splitting -/

section GillisSharmaSplitting

/-- Orthogonal Frobenius residual splitting for any skew-symmetric `J` (`Jᵀ = -J`) and positive
semidefinite `R`: `‖Z - (J - R)‖ ^ 2 = ‖Z.skewPart - J‖ ^ 2 + ‖Z.symPart + R‖ ^ 2`. -/
theorem frobenius_norm_sq_sub_skew_sub_posSemidef {n : Type*} [Fintype n]
    (Z : Matrix n n ℝ) {J R : Matrix n n ℝ} (hJ : Jᵀ = -J) (hR : R.PosSemidef) :
    ‖Z - (J - R)‖ ^ 2 = ‖Z.skewPart - J‖ ^ 2 + ‖Z.symPart + R‖ ^ 2 := by
  have hsym : (Z - (J - R)).symPart = Z.symPart + R := by
    rw [symPart_sub, symPart_sub, (symPart_eq_zero_iff J).mpr hJ,
      (symPart_eq_self_iff R).mpr hR.isHermitian.isSymm, zero_sub, sub_neg_eq_add]
  have hskew : (Z - (J - R)).skewPart = Z.skewPart - J := by
    rw [skewPart_sub, skewPart_sub, (skewPart_eq_self_iff J).mpr hJ,
      (skewPart_eq_zero_iff R).mpr hR.isHermitian.isSymm, sub_zero]
  rw [frobenius_norm_sq_eq_symPart_add_skewPart (Z - (J - R)), hsym, hskew, add_comm]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **General-matrix positive-semidefinite cone projection**: maps an arbitrary real square matrix
`A : Matrix n n ℝ` to the spectral positive part of its symmetric part `A.symPart`. -/
noncomputable def posSemidefProj (A : Matrix n n ℝ) : Matrix n n ℝ :=
  (isHermitian_symPart A).posSemidefPart

/-- Definitional expansion of `Matrix.posSemidefProj` via `Matrix.symPart` and
`Matrix.IsHermitian.posSemidefPart`. -/
theorem posSemidefProj_def (A : Matrix n n ℝ) :
    A.posSemidefProj = (isHermitian_symPart A).posSemidefPart := by
  rw [posSemidefProj]

/-- For every `A : Matrix n n ℝ`, `A.posSemidefProj` is positive semidefinite. -/
@[simp] theorem posSemidef_posSemidefProj (A : Matrix n n ℝ) : A.posSemidefProj.PosSemidef :=
  (isHermitian_symPart A).posSemidef_posSemidefPart

/-- For every `A : Matrix n n ℝ`, `A.posSemidefProj` is symmetric. -/
theorem isSymm_posSemidefProj (A : Matrix n n ℝ) : A.posSemidefProj.IsSymm :=
  (posSemidef_posSemidefProj A).isHermitian.isSymm

/-- Transposing `A.posSemidefProj` leaves it unchanged. -/
@[simp] theorem transpose_posSemidefProj (A : Matrix n n ℝ) :
    A.posSemidefProjᵀ = A.posSemidefProj := (isSymm_posSemidefProj A).eq

/-- On symmetric matrices, `Matrix.posSemidefProj` agrees with
`Matrix.IsHermitian.posSemidefPart`. -/
theorem posSemidefProj_of_isSymm {A : Matrix n n ℝ} (hA : A.IsSymm) :
    A.posSemidefProj = (isHermitian_iff_isSymm.mpr hA).posSemidefPart := by
  rw [posSemidefProj_def, IsHermitian.posSemidefPart_eq_posPart,
    IsHermitian.posSemidefPart_eq_posPart, (symPart_eq_self_iff A).mpr hA]

/-- Fixed-point characterization of `Matrix.posSemidefProj`: `A.posSemidefProj = A` holds if and
only if `A` is positive semidefinite. -/
@[simp] theorem posSemidefProj_eq_self_iff (A : Matrix n n ℝ) :
    A.posSemidefProj = A ↔ A.PosSemidef := by
  refine ⟨fun h ↦ h ▸ posSemidef_posSemidefProj A, fun hA ↦ ?_⟩
  rw [posSemidefProj_of_isSymm hA.isHermitian.isSymm]
  exact IsHermitian.posSemidefPart_eq_self_of_posSemidef hA

/-- The positive-semidefinite projection of the zero matrix is `0`. -/
@[simp] theorem posSemidefProj_zero : (0 : Matrix n n ℝ).posSemidefProj = 0 :=
  (posSemidefProj_eq_self_iff 0).mpr PosSemidef.zero

/-- The positive-semidefinite projection of a real diagonal matrix applies `max · 0` entrywise. -/
@[simp] theorem posSemidefProj_diagonal (d : n → ℝ) :
    (diagonal d).posSemidefProj = diagonal (fun i ↦ max (d i) 0) := by
  rw [posSemidefProj_of_isSymm (isSymm_diagonal d)]
  exact IsHermitian.posSemidefPart_diagonal d (isHermitian_iff_isSymm.mpr (isSymm_diagonal d))

/-- Projecting `A.symPart` onto the positive-semidefinite cone yields `A.posSemidefProj`. -/
@[simp] theorem posSemidefProj_symPart (A : Matrix n n ℝ) :
    A.symPart.posSemidefProj = A.posSemidefProj := by
  rw [posSemidefProj_of_isSymm (isSymm_symPart A), posSemidefProj_def]

/-- Transposing the input matrix preserves `Matrix.posSemidefProj`. -/
@[simp] theorem posSemidefProj_transpose (A : Matrix n n ℝ) :
    Aᵀ.posSemidefProj = A.posSemidefProj := by
  rw [posSemidefProj_def, posSemidefProj_def, IsHermitian.posSemidefPart_eq_posPart,
    IsHermitian.posSemidefPart_eq_posPart, symPart_transpose]

private lemma posSemidefProj_neg_eq_neg_posSemidefPart (A : Matrix n n ℝ) :
    (-A).posSemidefProj = (isHermitian_symPart A).neg.posSemidefPart := by
  rw [posSemidefProj_def, IsHermitian.posSemidefPart_eq_posPart,
    IsHermitian.posSemidefPart_eq_posPart, symPart_neg]

/-- **Jordan decomposition of the symmetric part** via `Matrix.posSemidefProj`:
`A.symPart = A.posSemidefProj - (-A).posSemidefProj`. -/
theorem symPart_eq_posSemidefProj_sub_posSemidefProj_neg (A : Matrix n n ℝ) :
    A.symPart = A.posSemidefProj - (-A).posSemidefProj := by
  rw [posSemidefProj_def, posSemidefProj_neg_eq_neg_posSemidefPart]
  exact (isHermitian_symPart A).posSemidefPart_sub_neg.symm

/-- **Orthogonal conjugation equivariance of `Matrix.posSemidefProj`**: for every orthogonal matrix
`U ∈ orthogonalGroup n ℝ`, `(U * A * Uᵀ).posSemidefProj = U * A.posSemidefProj * Uᵀ`. -/
theorem posSemidefProj_conj_orthogonal {U : Matrix n n ℝ} (hU : U ∈ orthogonalGroup n ℝ)
    (A : Matrix n n ℝ) : (U * A * Uᵀ).posSemidefProj = U * A.posSemidefProj * Uᵀ := by
  have hsym_conj : (U * A * Uᵀ).symPart = U * A.symPart * Uᵀ := by
    rw [symPart_def, symPart_def, transpose_mul, transpose_mul, transpose_transpose,
      ← Matrix.mul_assoc U Aᵀ Uᵀ, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.mul_smul,
      Matrix.smul_mul]
  let hS : A.symPart.IsHermitian := isHermitian_symPart A
  let hS' : (U * A * Uᵀ).symPart.IsHermitian := isHermitian_symPart (U * A * Uᵀ)
  let B : Matrix n n ℝ := U * hS.posSemidefPart * Uᵀ
  have hB_psd : B.PosSemidef := by
    simpa only [B, conjTranspose_eq_transpose_of_trivial] using
      hS.posSemidef_posSemidefPart.mul_mul_conjTranspose_same U
  have hS'_sub_B : ‖(U * A * Uᵀ).symPart - B‖ = ‖A.symPart - hS.posSemidefPart‖ := by
    have hdiff : (U * A * Uᵀ).symPart - B = U * (A.symPart - hS.posSemidefPart) * Uᵀ := by
      simp only [B, hsym_conj, Matrix.mul_sub, Matrix.sub_mul]
    rw [hdiff, frobenius_norm_conj_orthogonal_both hU hU]
  let C : Matrix n n ℝ := Uᵀ * hS'.posSemidefPart * U
  have hC_psd : C.PosSemidef := by
    simpa only [C, conjTranspose_eq_transpose_of_trivial] using
      hS'.posSemidef_posSemidefPart.conjTranspose_mul_mul_same U
  have hS_sub_C : ‖A.symPart - C‖ = ‖(U * A * Uᵀ).symPart - hS'.posSemidefPart‖ := by
    have hdiff : (U * A * Uᵀ).symPart - hS'.posSemidefPart = U * (A.symPart - C) * Uᵀ := by
      nth_rw 1 [hsym_conj]
      simp only [C, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      rw [(mem_orthogonalGroup_iff _ _).mp hU, Matrix.mul_one, ← Matrix.mul_assoc U Uᵀ,
        (mem_orthogonalGroup_iff _ _).mp hU, Matrix.one_mul]
    rw [hdiff, frobenius_norm_conj_orthogonal_both hU hU]
  have hle1 := hS'.frobenius_norm_sub_posSemidefPart_le hB_psd
  have hle2 := hS.frobenius_norm_sub_posSemidefPart_le hC_psd
  have heq : ‖(U * A * Uᵀ).symPart - B‖ = ‖(U * A * Uᵀ).symPart - hS'.posSemidefPart‖ := by
    linarith
  rw [posSemidefProj_def, posSemidefProj_def]
  exact ((hS'.frobenius_norm_sub_posSemidefPart_eq_iff hB_psd).mp heq).symm

/-- **Spectral squared-Frobenius norm formula for `Matrix.posSemidefProj` (unsorted eigenvalues)**:
`‖A.posSemidefProj‖ ^ 2 = ∑ i, (max ((isHermitian_symPart A).eigenvalues i) 0) ^ 2`. -/
theorem frobenius_norm_sq_posSemidefProj_eq_sum_eigenvalues (A : Matrix n n ℝ) :
    ‖A.posSemidefProj‖ ^ 2 =
      ∑ i : n, (max ((isHermitian_symPart A).eigenvalues i) 0) ^ 2 := by
  let hS := isHermitian_symPart A
  let U : Matrix n n ℝ := hS.eigenvectorUnitary
  have hU : U ∈ orthogonalGroup n ℝ := (mem_orthogonalGroup_iff _ _).mpr <| by
    simpa only [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff.mp hS.eigenvectorUnitary.prop
  have hdiag : A.posSemidefProj =
      U * diagonal (fun i : n ↦ max (hS.eigenvalues i) 0) * Uᵀ := by
    rw [posSemidefProj_def, hS.posSemidefPart_eq_conjStarAlgAut]
    simp [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def]
  rw [hdiag, frobenius_norm_conj_orthogonal_both hU hU, frobenius_norm_diagonal,
    EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-- **Spectral squared-Frobenius norm formula for `Matrix.posSemidefProj` (ordered eigenvalues)**:
`‖A.posSemidefProj‖ ^ 2 = ∑ i, (max ((isHermitian_symPart A).eigenvalues₀ i) 0) ^ 2`. -/
theorem frobenius_norm_sq_posSemidefProj_eq_sum_eigenvalues₀ (A : Matrix n n ℝ) :
    ‖A.posSemidefProj‖ ^ 2 =
      ∑ i : Fin (Fintype.card n), (max ((isHermitian_symPart A).eigenvalues₀ i) 0) ^ 2 := by
  rw [frobenius_norm_sq_posSemidefProj_eq_sum_eigenvalues]
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [IsHermitian.eigenvalues, e]

/-- **Gillis–Sharma optimal residual identity**: subtracting `Z.skewPart - (-Z).posSemidefProj`
from `Z` leaves `Z.posSemidefProj`. -/
theorem sub_skewPart_sub_posSemidefProj_neg (Z : Matrix n n ℝ) :
    Z - (Z.skewPart - (-Z).posSemidefProj) = Z.posSemidefProj := by
  calc Z - (Z.skewPart - (-Z).posSemidefProj)
      = (Z.symPart + Z.skewPart) - (Z.skewPart - (-Z).posSemidefProj) := by
        nth_rw 1 [← symPart_add_skewPart Z]
    _ = Z.symPart + (-Z).posSemidefProj := by abel
    _ = Z.posSemidefProj := by
        rw [symPart_eq_posSemidefProj_sub_posSemidefProj_neg Z]; abel

/-- **Gillis–Sharma joint Pythagorean inequality**: for all `Z, J, R : Matrix n n ℝ` with
`Jᵀ = -J` and `R.PosSemidef`,
`‖Z.posSemidefProj‖ ^ 2 + ‖Z.skewPart - J‖ ^ 2 + ‖(-Z).posSemidefProj - R‖ ^ 2 ≤
‖Z - (J - R)‖ ^ 2`. -/
theorem frobenius_norm_sq_posSemidefProj_add_le_sub_skew_sub_posSemidef
    (Z : Matrix n n ℝ) {J R : Matrix n n ℝ} (hJ : Jᵀ = -J) (hR : R.PosSemidef) :
    ‖Z.posSemidefProj‖ ^ 2 + ‖Z.skewPart - J‖ ^ 2 + ‖(-Z).posSemidefProj - R‖ ^ 2 ≤
      ‖Z - (J - R)‖ ^ 2 := by
  have hpyth := (isHermitian_symPart (-Z)).frobenius_norm_sq_add_le_of_posSemidef hR
  rw [← posSemidefProj_def (-Z)] at hpyth
  have hres : ‖(-Z).symPart - (-Z).posSemidefProj‖ = ‖Z.posSemidefProj‖ := by
    have heq : (-Z).symPart - (-Z).posSemidefProj = -Z.posSemidefProj := by
      rw [symPart_neg, symPart_eq_posSemidefProj_sub_posSemidefProj_neg Z]; abel
    rw [heq, norm_neg]
  have hrhs : ‖(-Z).symPart - R‖ = ‖Z.symPart + R‖ := by
    have heq2 : (-Z).symPart - R = -(Z.symPart + R) := by rw [symPart_neg]; abel
    rw [heq2, norm_neg]
  rw [hres, hrhs] at hpyth
  linarith [frobenius_norm_sq_sub_skew_sub_posSemidef Z hJ hR]

/-- **Gillis–Sharma global `(Skew, PosSemidef)` best approximation inequality**:
for any `J` with `Jᵀ = -J` and `R` with `R.PosSemidef`,
`‖Z - (Z.skewPart - (-Z).posSemidefProj)‖ ≤ ‖Z - (J - R)‖`. -/
theorem frobenius_norm_sub_skewPart_sub_posSemidefProj_neg_le
    (Z : Matrix n n ℝ) {J R : Matrix n n ℝ} (hJ : Jᵀ = -J) (hR : R.PosSemidef) :
    ‖Z - (Z.skewPart - (-Z).posSemidefProj)‖ ≤ ‖Z - (J - R)‖ := by
  rw [sub_skewPart_sub_posSemidefProj_neg]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  linarith [frobenius_norm_sq_posSemidefProj_add_le_sub_skew_sub_posSemidef Z hJ hR,
    sq_nonneg ‖Z.skewPart - J‖, sq_nonneg ‖(-Z).posSemidefProj - R‖]

/-- **Uniqueness of the Gillis–Sharma `(Skew, PosSemidef)` best approximation (norm equality
form)**: for `Jᵀ = -J` and `R.PosSemidef`, `‖Z - (J - R)‖ = ‖Z.posSemidefProj‖` holds if and only
if `J = Z.skewPart ∧ R = (-Z).posSemidefProj`. -/
theorem frobenius_norm_sub_skew_sub_posSemidef_eq_iff
    (Z : Matrix n n ℝ) {J R : Matrix n n ℝ} (hJ : Jᵀ = -J) (hR : R.PosSemidef) :
    ‖Z - (J - R)‖ = ‖Z.posSemidefProj‖ ↔ J = Z.skewPart ∧ R = (-Z).posSemidefProj := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hpyth := frobenius_norm_sq_posSemidefProj_add_le_sub_skew_sub_posSemidef Z hJ hR
    rw [heq] at hpyth
    have hJ0 : ‖Z.skewPart - J‖ ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg ‖(-Z).posSemidefProj - R‖]) (sq_nonneg _)
    have hR0 : ‖(-Z).posSemidefProj - R‖ ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg ‖Z.skewPart - J‖]) (sq_nonneg _)
    exact ⟨(sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hJ0))).symm,
      (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hR0))).symm⟩
  · rintro ⟨rfl, rfl⟩; rw [sub_skewPart_sub_posSemidefProj_neg]

/-- **Global minimizer characterization for Gillis–Sharma `(Skew, PosSemidef)` approximation**:
a feasible pair `(J, R)` (`Jᵀ = -J`, `R.PosSemidef`) minimizes `(J', R') ↦ ‖Z - (J' - R')‖` if
and only if `J = Z.skewPart ∧ R = (-Z).posSemidefProj`. -/
theorem forall_frobenius_norm_sub_skew_sub_posSemidef_le_iff
    (Z : Matrix n n ℝ) {J R : Matrix n n ℝ} (hJ : Jᵀ = -J) (hR : R.PosSemidef) :
    (∀ J' R' : Matrix n n ℝ, J'ᵀ = -J' → R'.PosSemidef →
      ‖Z - (J - R)‖ ≤ ‖Z - (J' - R')‖) ↔
      J = Z.skewPart ∧ R = (-Z).posSemidefProj := by
  rw [← frobenius_norm_sub_skew_sub_posSemidef_eq_iff Z hJ hR]
  refine ⟨fun hmin ↦ le_antisymm ?_ ?_, fun heq J' R' hJ' hR' ↦ ?_⟩
  · simpa only [sub_skewPart_sub_posSemidefProj_neg] using
      hmin Z.skewPart (-Z).posSemidefProj (transpose_skewPart Z) (posSemidef_posSemidefProj (-Z))
  · simpa only [sub_skewPart_sub_posSemidefProj_neg] using
      frobenius_norm_sub_skewPart_sub_posSemidefProj_neg_le Z hJ hR
  · rw [heq, ← sub_skewPart_sub_posSemidefProj_neg]
    exact frobenius_norm_sub_skewPart_sub_posSemidefProj_neg_le Z hJ' hR'

/-- **Spectral minimum residual formula for Gillis–Sharma `(Skew, PosSemidef)` approximation**:
`‖Z - (Z.skewPart - (-Z).posSemidefProj)‖ ^ 2 =
∑ i, (max ((isHermitian_symPart Z).eigenvalues₀ i) 0) ^ 2`. -/
theorem frobenius_norm_sq_sub_skewPart_sub_posSemidefProj_neg (Z : Matrix n n ℝ) :
    ‖Z - (Z.skewPart - (-Z).posSemidefProj)‖ ^ 2 =
      ∑ i : Fin (Fintype.card n), (max ((isHermitian_symPart Z).eigenvalues₀ i) 0) ^ 2 := by
  rw [sub_skewPart_sub_posSemidefProj_neg, frobenius_norm_sq_posSemidefProj_eq_sum_eigenvalues₀]

end GillisSharmaSplitting

/-! ### 3. Deng–Hu–Zhang Skew-Symmetric Procrustes Problem -/

section SkewProcrustesDefs

/-- **Skew-symmetric Procrustes minimizer predicate**: `J : Matrix n n ℝ` solves
`min_{J'ᵀ = -J'} ‖Z - J' * T‖_F` for `T, Z : Matrix n m ℝ`. -/
def IsSkewProcrustesMin {n m : Type*} [Fintype n] [Fintype m]
    (T Z : Matrix n m ℝ) (J : Matrix n n ℝ) : Prop :=
  Jᵀ = -J ∧ ∀ J' : Matrix n n ℝ, J'ᵀ = -J' → ‖Z - J * T‖ ≤ ‖Z - J' * T‖

/-- Definitional unfolding of `Matrix.IsSkewProcrustesMin`. -/
theorem isSkewProcrustesMin_def {n m : Type*} [Fintype n] [Fintype m]
    (T Z : Matrix n m ℝ) (J : Matrix n n ℝ) :
    IsSkewProcrustesMin T Z J ↔
      Jᵀ = -J ∧ ∀ J' : Matrix n n ℝ, J'ᵀ = -J' → ‖Z - J * T‖ ≤ ‖Z - J' * T‖ := Iff.rfl

/-- Logical equivalence characterization of `Matrix.IsSkewProcrustesMin`. -/
theorem isSkewProcrustesMin_iff {n m : Type*} [Fintype n] [Fintype m]
    {T Z : Matrix n m ℝ} {J : Matrix n n ℝ} :
    IsSkewProcrustesMin T Z J ↔
      Jᵀ = -J ∧ ∀ J' : Matrix n n ℝ, J'ᵀ = -J' → ‖Z - J * T‖ ≤ ‖Z - J' * T‖ := Iff.rfl

/-- Every skew-symmetric Procrustes minimizer is skew-symmetric. -/
theorem IsSkewProcrustesMin.transpose_eq_neg {n m : Type*} [Fintype n] [Fintype m]
    {T Z : Matrix n m ℝ} {J : Matrix n n ℝ} (h : IsSkewProcrustesMin T Z J) : Jᵀ = -J := h.1

/-- Optimality inequality unpacked from `Matrix.IsSkewProcrustesMin`. -/
theorem IsSkewProcrustesMin.norm_sub_mul_le {n m : Type*} [Fintype n] [Fintype m]
    {T Z : Matrix n m ℝ} {J : Matrix n n ℝ} (h : IsSkewProcrustesMin T Z J)
    {J' : Matrix n n ℝ} (hJ' : J'ᵀ = -J') : ‖Z - J * T‖ ≤ ‖Z - J' * T‖ := h.2 J' hJ'

/-- **Cauchy–Sylvester Hadamard multiplier** `Φ(d)_{i,j} = 1 / (d i ^ 2 + d j ^ 2)` governing the
active `r × r` block of the skew-symmetric Procrustes solution. -/
noncomputable def skewProcrustesMultiplier {r : Type*} (d : r → ℝ) : Matrix r r ℝ :=
  Matrix.of fun i j ↦ 1 / (d i ^ 2 + d j ^ 2)

/-- Definitional expansion of `Matrix.skewProcrustesMultiplier`. -/
theorem skewProcrustesMultiplier_def {r : Type*} (d : r → ℝ) :
    skewProcrustesMultiplier d = Matrix.of fun i j ↦ 1 / (d i ^ 2 + d j ^ 2) := by
  rw [skewProcrustesMultiplier]

/-- Entrywise evaluation of `Matrix.skewProcrustesMultiplier`. -/
@[simp, grind =] theorem skewProcrustesMultiplier_apply {r : Type*} (d : r → ℝ) (i j : r) :
    skewProcrustesMultiplier d i j = 1 / (d i ^ 2 + d j ^ 2) := by
  rw [skewProcrustesMultiplier, Matrix.of_apply]

/-- Transposing `Matrix.skewProcrustesMultiplier d` leaves it unchanged. -/
@[simp] theorem transpose_skewProcrustesMultiplier {r : Type*} (d : r → ℝ) :
    (skewProcrustesMultiplier d)ᵀ = skewProcrustesMultiplier d := by ext i j; simp [add_comm]

/-- The Cauchy–Sylvester Hadamard multiplier `Matrix.skewProcrustesMultiplier d` is symmetric. -/
theorem isSymm_skewProcrustesMultiplier {r : Type*} (d : r → ℝ) :
    (skewProcrustesMultiplier d).IsSymm := transpose_skewProcrustesMultiplier d

/-- **Deng–Hu–Zhang SVD block solution family** for the skew-symmetric Procrustes problem:
given `(eRow, eCol, V, d, W)` and target `Z : Matrix n m ℝ`, reconstructs a `n × n` matrix from the
Cauchy–Sylvester Hadamard active block, off-diagonal blocks `-(diagonal d⁻¹ * Z₃ᵀ)` and
`Z₃ * diagonal d⁻¹`, and free null-space block `J₄ : Matrix n₂ n₂ ℝ`. -/
noncomputable def skewProcrustesSol {n m r n₂ m₂ : Type*} [Fintype n] [Fintype m]
    [Fintype r] [DecidableEq r] (eRow : r ⊕ n₂ ≃ n) (eCol : r ⊕ m₂ ≃ m)
    (V : Matrix n n ℝ) (d : r → ℝ) (W : Matrix m m ℝ) (Z : Matrix n m ℝ)
    (J₄ : Matrix n₂ n₂ ℝ) : Matrix n n ℝ :=
  V * reindex eRow eRow (fromBlocks
    (skewProcrustesMultiplier d ⊙ ((2 : ℝ) • (blockX eCol eRow W V Z * diagonal d).skewPart))
    (-(diagonal d⁻¹ * (blockZ eCol eRow W V Z)ᵀ))
    (blockZ eCol eRow W V Z * diagonal d⁻¹) J₄) * Vᵀ

/-- Definitional unfolding of `Matrix.skewProcrustesSol`. -/
theorem skewProcrustesSol_def {n m r n₂ m₂ : Type*} [Fintype n] [Fintype m]
    [Fintype r] [DecidableEq r] (eRow : r ⊕ n₂ ≃ n) (eCol : r ⊕ m₂ ≃ m)
    (V : Matrix n n ℝ) (d : r → ℝ) (W : Matrix m m ℝ) (Z : Matrix n m ℝ)
    (J₄ : Matrix n₂ n₂ ℝ) :
    skewProcrustesSol eRow eCol V d W Z J₄ =
      V * reindex eRow eRow (fromBlocks
        (skewProcrustesMultiplier d ⊙ ((2 : ℝ) • (blockX eCol eRow W V Z * diagonal d).skewPart))
        (-(diagonal d⁻¹ * (blockZ eCol eRow W V Z)ᵀ))
        (blockZ eCol eRow W V Z * diagonal d⁻¹) J₄) * Vᵀ := by
  rw [skewProcrustesSol]

end SkewProcrustesDefs

section DengHuZhang

private lemma transpose_reindex_fromBlocks_eq {a₁ a₂ b₁ b₂ a b : Type*}
    (e₁ : a₁ ⊕ a₂ ≃ a) (e₂ : b₁ ⊕ b₂ ≃ b) (A₁₁ : Matrix a₁ b₁ ℝ) (A₁₂ : Matrix a₁ b₂ ℝ)
    (A₂₁ : Matrix a₂ b₁ ℝ) (A₂₂ : Matrix a₂ b₂ ℝ) :
    (reindex e₁ e₂ (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂))ᵀ =
      reindex e₂ e₁ (fromBlocks A₁₁ᵀ A₂₁ᵀ A₁₂ᵀ A₂₂ᵀ) := by
  ext i j
  rcases hi : e₂.symm i with i₁ | i₂ <;> rcases hj : e₁.symm j with j₁ | j₂ <;> simp [hi, hj]

private lemma reindex_mul_reindex_real {a b c a' b' c' : Type*} [Fintype b] [Fintype b']
    (e₁ : a ≃ a') (e₂ : b ≃ b') (e₃ : c ≃ c') (M : Matrix a b ℝ) (N : Matrix b c ℝ) :
    reindex e₁ e₂ M * reindex e₂ e₃ N = reindex e₁ e₃ (M * N) := by
  ext i j
  simp only [Matrix.mul_apply, reindex_apply, submatrix_apply]
  rw [← e₂.sum_comp]; exact Finset.sum_congr rfl fun k _ ↦ by simp

private lemma transpose_skewProcrustesActiveBlock {r : Type*} [Fintype r] [DecidableEq r]
    (d : r → ℝ) (Z₁ : Matrix r r ℝ) :
    (skewProcrustesMultiplier d ⊙ ((2 : ℝ) • (Z₁ * diagonal d).skewPart))ᵀ =
      -(skewProcrustesMultiplier d ⊙ ((2 : ℝ) • (Z₁ * diagonal d).skewPart)) := by
  ext i j
  simp only [transpose_apply, Matrix.neg_apply, hadamard_apply, skewProcrustesMultiplier_apply,
    Matrix.smul_apply, smul_eq_mul, skewPart_apply]
  ring

/-- Whenever `J₄` is skew-symmetric (`J₄ᵀ = -J₄`), `Matrix.skewProcrustesSol eRow eCol V d W Z J₄`
is skew-symmetric. -/
theorem transpose_skewProcrustesSol_of_transpose_eq_neg {n m r n₂ m₂ : Type*}
    [Fintype n] [Fintype m] [Fintype r] [DecidableEq r]
    (eRow : r ⊕ n₂ ≃ n) (eCol : r ⊕ m₂ ≃ m)
    (V : Matrix n n ℝ) (d : r → ℝ) (W : Matrix m m ℝ) (Z : Matrix n m ℝ)
    {J₄ : Matrix n₂ n₂ ℝ} (hJ₄ : J₄ᵀ = -J₄) :
    (skewProcrustesSol eRow eCol V d W Z J₄)ᵀ = -skewProcrustesSol eRow eCol V d W Z J₄ := by
  rw [skewProcrustesSol_def, transpose_mul, transpose_mul, transpose_transpose,
    transpose_reindex_fromBlocks_eq, transpose_skewProcrustesActiveBlock, hJ₄]
  have hoff₁ : (blockZ eCol eRow W V Z * diagonal d⁻¹)ᵀ =
      diagonal d⁻¹ * (blockZ eCol eRow W V Z)ᵀ := by rw [transpose_mul, diagonal_transpose]
  have hoff₂ : (-(diagonal d⁻¹ * (blockZ eCol eRow W V Z)ᵀ))ᵀ =
      -(blockZ eCol eRow W V Z * diagonal d⁻¹) := by
    rw [transpose_neg, transpose_mul, transpose_transpose, diagonal_transpose]
  have hneg : fromBlocks
      (-(skewProcrustesMultiplier d ⊙ ((2 : ℝ) • (blockX eCol eRow W V Z * diagonal d).skewPart)))
      (diagonal d⁻¹ * (blockZ eCol eRow W V Z)ᵀ)
      (-(blockZ eCol eRow W V Z * diagonal d⁻¹)) (-J₄) =
      -fromBlocks
        (skewProcrustesMultiplier d ⊙ ((2 : ℝ) • (blockX eCol eRow W V Z * diagonal d).skewPart))
        (-(diagonal d⁻¹ * (blockZ eCol eRow W V Z)ᵀ))
        (blockZ eCol eRow W V Z * diagonal d⁻¹) J₄ := by ext (i | i) (j | j) <;> simp
  rw [hoff₁, hoff₂, hneg, reindex_neg_eq, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

/-- At `J₄ = 0`, `Matrix.skewProcrustesSol` is skew-symmetric. -/
@[simp] theorem transpose_skewProcrustesSol_zero {n m r n₂ m₂ : Type*}
    [Fintype n] [Fintype m] [Fintype r] [DecidableEq r]
    (eRow : r ⊕ n₂ ≃ n) (eCol : r ⊕ m₂ ≃ m)
    (V : Matrix n n ℝ) (d : r → ℝ) (W : Matrix m m ℝ) (Z : Matrix n m ℝ) :
    (skewProcrustesSol eRow eCol V d W Z 0)ᵀ = -skewProcrustesSol eRow eCol V d W Z 0 :=
  transpose_skewProcrustesSol_of_transpose_eq_neg eRow eCol V d W Z (by simp)

private lemma active_block_norm_sq_decomp {r : Type*} [Fintype r] [DecidableEq r]
    {d : r → ℝ} (hd : ∀ i, 0 < d i) (Z₁ J₁ : Matrix r r ℝ) (hJ₁ : J₁ᵀ = -J₁) :
    let J₁₀ := skewProcrustesMultiplier d ⊙ ((2 : ℝ) • (Z₁ * diagonal d).skewPart)
    ‖Z₁ - J₁ * diagonal d‖ ^ 2 =
      ‖Z₁ - J₁₀ * diagonal d‖ ^ 2 +
        (2 : ℝ)⁻¹ * ∑ i : r, ∑ j : r, (d i ^ 2 + d j ^ 2) * (J₁ i j - J₁₀ i j) ^ 2 := by
  intro J₁₀
  have hJ₁₀_skew : J₁₀ᵀ = -J₁₀ := transpose_skewProcrustesActiveBlock d Z₁
  have hsym_sum (M : Matrix r r ℝ) :
      2 * ‖M‖ ^ 2 = ∑ i : r, ∑ j : r, (M i j ^ 2 + M j i ^ 2) := by
    have htr : ∑ i : r, ∑ j : r, M i j ^ 2 = ∑ i : r, ∑ j : r, M j i ^ 2 := Finset.sum_comm
    rw [frobenius_norm_sq_real, two_mul]; nth_rw 2 [htr]; simp_rw [← Finset.sum_add_distrib]
  have hpair (i j : r) :
      ((Z₁ - J₁ * diagonal d) i j ^ 2 + (Z₁ - J₁ * diagonal d) j i ^ 2) =
        ((Z₁ - J₁₀ * diagonal d) i j ^ 2 + (Z₁ - J₁₀ * diagonal d) j i ^ 2) +
          (d i ^ 2 + d j ^ 2) * (J₁ i j - J₁₀ i j) ^ 2 := by
    have hji : J₁ j i = -J₁ i j := by
      simpa only [transpose_apply, Matrix.neg_apply] using congrFun (congrFun hJ₁ i) j
    have hji₀ : J₁₀ j i = -J₁₀ i j := by
      simpa only [transpose_apply, Matrix.neg_apply] using congrFun (congrFun hJ₁₀_skew i) j
    have hs_pos : 0 < d i ^ 2 + d j ^ 2 := by have hdi := hd i; have hdj := hd j; positivity
    have hJ₁₀_eq : (d i ^ 2 + d j ^ 2) * J₁₀ i j = Z₁ i j * d j - Z₁ j i * d i := by
      simp only [J₁₀, hadamard_apply, skewProcrustesMultiplier_apply, Matrix.smul_apply,
        smul_eq_mul, skewPart_apply, mul_diagonal]
      field_simp [hs_pos.ne']
    simp only [Matrix.sub_apply, mul_diagonal, hji, hji₀]
    linear_combination 2 * (J₁ i j - J₁₀ i j) * hJ₁₀_eq
  have h2 := hsym_sum (Z₁ - J₁ * diagonal d)
  have h2₀ := hsym_sum (Z₁ - J₁₀ * diagonal d)
  have hsum : ∑ i : r, ∑ j : r, ((Z₁ - J₁ * diagonal d) i j ^ 2 + (Z₁ - J₁ * diagonal d) j i ^ 2) =
      (∑ i : r, ∑ j : r, ((Z₁ - J₁₀ * diagonal d) i j ^ 2 + (Z₁ - J₁₀ * diagonal d) j i ^ 2)) +
        ∑ i : r, ∑ j : r, (d i ^ 2 + d j ^ 2) * (J₁ i j - J₁₀ i j) ^ 2 := by
    simp_rw [hpair, Finset.sum_add_distrib]
  linarith

section WithBlockSVD

variable {n m r n₂ m₂ : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype r] [DecidableEq r] {eRow : r ⊕ n₂ ≃ n} {eCol : r ⊕ m₂ ≃ m}
  {T : Matrix n m ℝ} {V : Matrix n n ℝ} {d : r → ℝ} {W : Matrix m m ℝ}

private lemma IsBlockSVD.residual_norm_sq_blocks [Fintype n₂] [Fintype m₂]
    (hSVD : IsBlockSVD eRow eCol T V d W) (Z : Matrix n m ℝ) (J : Matrix n n ℝ) :
    ‖Z - J * T‖ ^ 2 =
      ‖blockX eCol eRow W V Z - blockX eRow eRow V V J * diagonal d‖ ^ 2 +
      ‖blockY eCol eRow W V Z‖ ^ 2 +
      ‖blockZ eCol eRow W V Z - blockZ eRow eRow V V J * diagonal d‖ ^ 2 +
      ‖blockW eCol eRow W V Z‖ ^ 2 := by
  have hZ : Z = blockReconstruct eCol eRow W V
      (blockX eCol eRow W V Z) (blockY eCol eRow W V Z)
      (blockZ eCol eRow W V Z) (blockW eCol eRow W V Z) :=
    (blockReconstruct_blocks hSVD.mem_orthogonalGroup_right hSVD.mem_orthogonalGroup_left Z).symm
  have hJ : J = blockReconstruct eRow eRow V V
      (blockX eRow eRow V V J) (blockY eRow eRow V V J)
      (blockZ eRow eRow V V J) (blockW eRow eRow V V J) :=
    (blockReconstruct_blocks hSVD.mem_orthogonalGroup_left hSVD.mem_orthogonalGroup_left J).symm
  have hJT : J * T = V * reindex eRow eCol (fromBlocks
      (blockX eRow eRow V V J * diagonal d) 0
      (blockZ eRow eRow V V J * diagonal d) 0) * Wᵀ := by
    conv_lhs => rw [hJ, hSVD.eq_mul]
    rw [blockReconstruct_def]
    calc V * reindex eRow eRow (fromBlocks (blockX eRow eRow V V J) (blockY eRow eRow V V J)
            (blockZ eRow eRow V V J) (blockW eRow eRow V V J)) * Vᵀ *
          (V * reindex eRow eCol (fromBlocks (diagonal d) 0 0 0) * Wᵀ)
        = V * (reindex eRow eRow (fromBlocks (blockX eRow eRow V V J) (blockY eRow eRow V V J)
            (blockZ eRow eRow V V J) (blockW eRow eRow V V J)) * (Vᵀ * V) *
          reindex eRow eCol (fromBlocks (diagonal d) 0 0 0)) * Wᵀ := by
          simp only [Matrix.mul_assoc]
      _ = V * reindex eRow eCol (fromBlocks
            (blockX eRow eRow V V J * diagonal d) 0
            (blockZ eRow eRow V V J * diagonal d) 0) * Wᵀ := by
          rw [hSVD.transpose_mul_left, Matrix.mul_one, reindex_mul_reindex_real]
          simp [fromBlocks_multiply]
  have hdiff : Z - J * T = V * reindex eRow eCol (fromBlocks
      (blockX eCol eRow W V Z - blockX eRow eRow V V J * diagonal d)
      (blockY eCol eRow W V Z)
      (blockZ eCol eRow W V Z - blockZ eRow eRow V V J * diagonal d)
      (blockW eCol eRow W V Z)) * Wᵀ := by
    conv_lhs => rw [hZ, hJT]
    rw [blockReconstruct_def, ← Matrix.sub_mul, ← Matrix.mul_sub, ← reindex_sub_eq]
    congr 2; apply congrArg (reindex _ _); ext (i | i) (j | j) <;> simp
  rw [hdiff, frobenius_norm_conj_orthogonal_both hSVD.mem_orthogonalGroup_left
    hSVD.mem_orthogonalGroup_right, frobenius_norm_sq_reindex, frobenius_norm_sq_fromBlocks]

/-- **Exact block-Pythagorean residual identity for the skew-symmetric Procrustes problem**:
for any skew-symmetric `J : Matrix n n ℝ` (`Jᵀ = -J`) and any `J₄ : Matrix n₂ n₂ ℝ`,
`‖Z - J * T‖ ^ 2` exceeds `‖Z - skewProcrustesSol eRow eCol V d W Z J₄ * T‖ ^ 2` by the
nonnegative off-diagonal residual `‖(J₃ - Z₃ * diagonal d⁻¹) * diagonal d‖ ^ 2` plus the
Cauchy–Sylvester active-block quadratic form. -/
theorem IsBlockSVD.frobenius_norm_sub_mul_sq_skewProcrustesSol_add [Fintype n₂]
    (hSVD : IsBlockSVD eRow eCol T V d W) (Z : Matrix n m ℝ)
    {J : Matrix n n ℝ} (hJ : Jᵀ = -J) (J₄ : Matrix n₂ n₂ ℝ) :
    let J₁₀ := skewProcrustesMultiplier d ⊙
      ((2 : ℝ) • (blockX eCol eRow W V Z * diagonal d).skewPart)
    let J₃₀ := blockZ eCol eRow W V Z * diagonal d⁻¹
    ‖Z - J * T‖ ^ 2 =
      ‖Z - skewProcrustesSol eRow eCol V d W Z J₄ * T‖ ^ 2 +
      ‖(blockZ eRow eRow V V J - J₃₀) * diagonal d‖ ^ 2 +
      (2 : ℝ)⁻¹ * ∑ i : r, ∑ j : r,
        (d i ^ 2 + d j ^ 2) * (blockX eRow eRow V V J i j - J₁₀ i j) ^ 2 := by
  intro J₁₀ J₃₀
  let _ : Fintype m₂ := Fintype.ofInjective (eCol ∘ Sum.inr) (eCol.injective.comp Sum.inr_injective)
  set J₀ := skewProcrustesSol eRow eCol V d W Z J₄
  have hV := hSVD.mem_orthogonalGroup_left
  have hJ₀_rec : J₀ = blockReconstruct eRow eRow V V J₁₀
      (-(diagonal d⁻¹ * (blockZ eCol eRow W V Z)ᵀ)) J₃₀ J₄ := rfl
  have hX₀ : blockX eRow eRow V V J₀ = J₁₀ := by rw [hJ₀_rec, blockX_blockReconstruct hV hV]
  have hZ₀ : blockZ eRow eRow V V J₀ = J₃₀ := by rw [hJ₀_rec, blockZ_blockReconstruct hV hV]
  have hJ₁_skew : (blockX eRow eRow V V J)ᵀ = -blockX eRow eRow V V J := by
    rw [← blockX_transpose, hJ]; ext i j; simp [blockX_apply]
  have hdd : diagonal d⁻¹ * diagonal d = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; exact inv_mul_cancel₀ (hSVD.pos i).ne'
  have hJ₃₀_cancel : blockZ eCol eRow W V Z - J₃₀ * diagonal d = 0 := by
    simp only [J₃₀, Matrix.mul_assoc, hdd, Matrix.mul_one, sub_self]
  have hZ₃_eq : blockZ eCol eRow W V Z - blockZ eRow eRow V V J * diagonal d =
      -(blockZ eRow eRow V V J - J₃₀) * diagonal d := by
    calc blockZ eCol eRow W V Z - blockZ eRow eRow V V J * diagonal d
        = J₃₀ * diagonal d - blockZ eRow eRow V V J * diagonal d := by
          simp only [J₃₀, Matrix.mul_assoc, hdd, Matrix.mul_one]
      _ = -(blockZ eRow eRow V V J - J₃₀) * diagonal d := by rw [neg_sub, Matrix.sub_mul]
  rw [hSVD.residual_norm_sq_blocks Z J, hSVD.residual_norm_sq_blocks Z J₀, hX₀, hZ₀, hJ₃₀_cancel,
    norm_zero, zero_pow two_ne_zero, add_zero, hZ₃_eq, Matrix.neg_mul, norm_neg,
    active_block_norm_sq_decomp hSVD.pos (blockX eCol eRow W V Z) (blockX eRow eRow V V J) hJ₁_skew]
  ring

/-- Every member `Matrix.skewProcrustesSol eRow eCol V d W Z J₄` with skew-symmetric `J₄` solves
the skew-symmetric Procrustes problem `Matrix.IsSkewProcrustesMin T Z`. -/
theorem IsBlockSVD.isSkewProcrustesMin_skewProcrustesSol
    (hSVD : IsBlockSVD eRow eCol T V d W) (Z : Matrix n m ℝ)
    {J₄ : Matrix n₂ n₂ ℝ} (hJ₄ : J₄ᵀ = -J₄) :
    IsSkewProcrustesMin T Z (skewProcrustesSol eRow eCol V d W Z J₄) := by
  let _ : Fintype n₂ := Fintype.ofInjective (eRow ∘ Sum.inr) (eRow.injective.comp Sum.inr_injective)
  refine ⟨transpose_skewProcrustesSol_of_transpose_eq_neg eRow eCol V d W Z hJ₄, fun J' hJ' ↦ ?_⟩
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have hpyth := hSVD.frobenius_norm_sub_mul_sq_skewProcrustesSol_add Z hJ' J₄
  have hsum_nn : 0 ≤ ∑ i : r, ∑ j : r, (d i ^ 2 + d j ^ 2) *
      (blockX eRow eRow V V J' i j -
        (skewProcrustesMultiplier d ⊙
          ((2 : ℝ) • (blockX eCol eRow W V Z * diagonal d).skewPart)) i j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
  linarith [sq_nonneg ‖(blockZ eRow eRow V V J' -
    blockZ eCol eRow W V Z * diagonal d⁻¹) * diagonal d‖]

/-- **Deng–Hu–Zhang complete characterization of skew-symmetric Procrustes minimizers**:
under `hSVD : IsBlockSVD eRow eCol T V d W`, `IsSkewProcrustesMin T Z J` holds if and only if
`J = skewProcrustesSol eRow eCol V d W Z J₄` for some skew-symmetric `J₄ : Matrix n₂ n₂ ℝ`. -/
theorem IsBlockSVD.isSkewProcrustesMin_iff
    (hSVD : IsBlockSVD eRow eCol T V d W) (Z : Matrix n m ℝ) (J : Matrix n n ℝ) :
    IsSkewProcrustesMin T Z J ↔
      ∃ J₄ : Matrix n₂ n₂ ℝ, J₄ᵀ = -J₄ ∧ J = skewProcrustesSol eRow eCol V d W Z J₄ := by
  let _ : Fintype n₂ := Fintype.ofInjective (eRow ∘ Sum.inr) (eRow.injective.comp Sum.inr_injective)
  refine ⟨fun hmin ↦ ?_, fun ⟨J₄, hJ₄, hJ⟩ ↦ hJ ▸ hSVD.isSkewProcrustesMin_skewProcrustesSol Z hJ₄⟩
  set J₁₀ := skewProcrustesMultiplier d ⊙
    ((2 : ℝ) • (blockX eCol eRow W V Z * diagonal d).skewPart)
  set J₃₀ := blockZ eCol eRow W V Z * diagonal d⁻¹
  have hsq_le : ‖Z - J * T‖ ^ 2 ≤ ‖Z - skewProcrustesSol eRow eCol V d W Z 0 * T‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (hmin.norm_sub_mul_le (transpose_skewProcrustesSol_zero eRow eCol V d W Z)) 2
  have hpyth := hSVD.frobenius_norm_sub_mul_sq_skewProcrustesSol_add Z hmin.transpose_eq_neg 0
  have hsum_nn : 0 ≤ ∑ i : r, ∑ j : r,
      (d i ^ 2 + d j ^ 2) * (blockX eRow eRow V V J i j - J₁₀ i j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
  have hZ₃_sq : ‖(blockZ eRow eRow V V J - J₃₀) * diagonal d‖ ^ 2 = 0 :=
    le_antisymm (by linarith) (sq_nonneg _)
  have hsum0 : ∑ i : r, ∑ j : r,
      (d i ^ 2 + d j ^ 2) * (blockX eRow eRow V V J i j - J₁₀ i j) ^ 2 = 0 :=
    le_antisymm (by linarith [sq_nonneg ‖(blockZ eRow eRow V V J - J₃₀) * diagonal d‖]) hsum_nn
  have hX_eq : blockX eRow eRow V V J = J₁₀ := by
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ by positivity)).mp hsum0 i (Finset.mem_univ i)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦ by positivity)).mp hi j
      (Finset.mem_univ j)
    have hs_pos : 0 < d i ^ 2 + d j ^ 2 := by
      have hdi := hSVD.pos i; have hdj := hSVD.pos j; positivity
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hij).resolve_left hs_pos.ne'))
  have hZ_eq : blockZ eRow eRow V V J = J₃₀ := by
    have hmul0 : (blockZ eRow eRow V V J - J₃₀) * diagonal d = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hZ₃_sq)
    have hdd' : diagonal d * diagonal d⁻¹ = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext i; exact mul_inv_cancel₀ (hSVD.pos i).ne'
    refine sub_eq_zero.mp ?_
    calc blockZ eRow eRow V V J - J₃₀
        = ((blockZ eRow eRow V V J - J₃₀) * diagonal d) * diagonal d⁻¹ := by
          rw [Matrix.mul_assoc, hdd', Matrix.mul_one]
      _ = 0 := by rw [hmul0, Matrix.zero_mul]
  have hY_eq : blockY eRow eRow V V J = -(diagonal d⁻¹ * (blockZ eCol eRow W V Z)ᵀ) := by
    have hYT : (blockZ eRow eRow V V J)ᵀ = -blockY eRow eRow V V J := by
      rw [← blockY_transpose, hmin.transpose_eq_neg]; ext i j; simp [blockY_apply]
    have hneg := congrArg Neg.neg hYT
    rw [neg_neg, hZ_eq] at hneg; rw [← hneg, transpose_mul, diagonal_transpose]
  have hW_skew : (blockW eRow eRow V V J)ᵀ = -blockW eRow eRow V V J := by
    rw [← blockW_transpose, hmin.transpose_eq_neg]; ext i j; simp [blockW_apply]
  refine ⟨blockW eRow eRow V V J, hW_skew, ?_⟩
  rw [skewProcrustesSol_def, ← blockReconstruct_def]
  exact (eq_blockReconstruct_iff hSVD.mem_orthogonalGroup_left hSVD.mem_orthogonalGroup_left).mpr
    ⟨hX_eq, hY_eq, hZ_eq, rfl⟩

/-- **Pythagorean Frobenius-norm identity for skew-symmetric Procrustes minimizers**:
every `J` satisfying `IsSkewProcrustesMin T Z J` obeys
`‖J‖ ^ 2 = ‖skewProcrustesSol eRow eCol V d W Z 0‖ ^ 2 +
‖J - skewProcrustesSol eRow eCol V d W Z 0‖ ^ 2`. -/
theorem IsBlockSVD.frobenius_norm_sq_eq_skewProcrustesSol_zero_add
    (hSVD : IsBlockSVD eRow eCol T V d W) {Z : Matrix n m ℝ} {J : Matrix n n ℝ}
    (hJ : IsSkewProcrustesMin T Z J) :
    ‖J‖ ^ 2 =
      ‖skewProcrustesSol eRow eCol V d W Z 0‖ ^ 2 +
        ‖J - skewProcrustesSol eRow eCol V d W Z 0‖ ^ 2 := by
  let _ : Fintype n₂ := Fintype.ofInjective (eRow ∘ Sum.inr) (eRow.injective.comp Sum.inr_injective)
  obtain ⟨J₄, -, rfl⟩ := (hSVD.isSkewProcrustesMin_iff Z J).mp hJ
  have hV := hSVD.mem_orthogonalGroup_left
  have hdiff : skewProcrustesSol eRow eCol V d W Z J₄ - skewProcrustesSol eRow eCol V d W Z 0 =
      V * reindex eRow eRow (fromBlocks (0 : Matrix r r ℝ) 0 0 J₄) * Vᵀ := by
    rw [skewProcrustesSol_def, skewProcrustesSol_def, ← Matrix.sub_mul, ← Matrix.mul_sub,
      ← reindex_sub_eq]
    congr 2; apply congrArg (reindex _ _); ext (i | i) (j | j) <;> simp
  rw [hdiff, skewProcrustesSol_def, skewProcrustesSol_def,
    frobenius_norm_conj_orthogonal_both hV hV, frobenius_norm_conj_orthogonal_both hV hV,
    frobenius_norm_conj_orthogonal_both hV hV, frobenius_norm_sq_reindex,
    frobenius_norm_sq_reindex, frobenius_norm_sq_reindex, frobenius_norm_sq_fromBlocks,
    frobenius_norm_sq_fromBlocks, frobenius_norm_sq_fromBlocks]
  simp only [norm_zero, zero_pow two_ne_zero, add_zero, zero_add]

/-- **Minimum-Frobenius-norm optimality of `skewProcrustesSol eRow eCol V d W Z 0`**:
for every skew-symmetric Procrustes minimizer `J`,
`‖skewProcrustesSol eRow eCol V d W Z 0‖ ≤ ‖J‖`. -/
theorem IsBlockSVD.frobenius_norm_skewProcrustesSol_zero_le
    (hSVD : IsBlockSVD eRow eCol T V d W) {Z : Matrix n m ℝ} {J : Matrix n n ℝ}
    (hJ : IsSkewProcrustesMin T Z J) : ‖skewProcrustesSol eRow eCol V d W Z 0‖ ≤ ‖J‖ :=
  le_of_sq_le_sq
    (by linarith [hSVD.frobenius_norm_sq_eq_skewProcrustesSol_zero_add hJ,
      sq_nonneg ‖J - skewProcrustesSol eRow eCol V d W Z 0‖]) (norm_nonneg _)

/-- **Uniqueness of the minimum-Frobenius-norm skew-symmetric Procrustes minimizer**:
among all `J` satisfying `IsSkewProcrustesMin T Z J`, one has
`‖J‖ = ‖skewProcrustesSol eRow eCol V d W Z 0‖` iff `J = skewProcrustesSol eRow eCol V d W Z 0`. -/
theorem IsBlockSVD.frobenius_norm_eq_skewProcrustesSol_zero_iff
    (hSVD : IsBlockSVD eRow eCol T V d W) {Z : Matrix n m ℝ} {J : Matrix n n ℝ}
    (hJ : IsSkewProcrustesMin T Z J) :
    ‖J‖ = ‖skewProcrustesSol eRow eCol V d W Z 0‖ ↔
      J = skewProcrustesSol eRow eCol V d W Z 0 := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hpyth := hSVD.frobenius_norm_sq_eq_skewProcrustesSol_zero_add hJ
  rw [heq] at hpyth
  have hsq0 : ‖J - skewProcrustesSol eRow eCol V d W Z 0‖ ^ 2 = 0 :=
    le_antisymm (by linarith) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))

end WithBlockSVD

/-- **Universal existence of a skew-symmetric Procrustes minimizer**: for all finite index types
`n, m` and all real matrices `T, Z : Matrix n m ℝ`, there exists `J : Matrix n n ℝ` satisfying
`Matrix.IsSkewProcrustesMin T Z J`. -/
theorem exists_isSkewProcrustesMin {n m : Type*} [Fintype n] [Fintype m]
    (T Z : Matrix n m ℝ) : ∃ J : Matrix n n ℝ, IsSkewProcrustesMin T Z J := by
  classical
  obtain ⟨eRow, eCol, V, d, W, hSVD⟩ := exists_isBlockSVD T
  exact ⟨skewProcrustesSol eRow eCol V d W Z 0,
    hSVD.isSkewProcrustesMin_skewProcrustesSol Z (by simp)⟩

/-- **Sharp rank threshold for skew-symmetric Procrustes uniqueness**:
for all `T, Z : Matrix n m ℝ`, a unique skew-symmetric Procrustes minimizer exists if and only if
`Fintype.card n ≤ T.rank + 1`. -/
theorem existsUnique_isSkewProcrustesMin_iff {n m : Type*} [Fintype n] [Fintype m]
    (T Z : Matrix n m ℝ) :
    (∃! J : Matrix n n ℝ, IsSkewProcrustesMin T Z J) ↔ Fintype.card n ≤ T.rank + 1 := by
  classical
  obtain ⟨eRow, eCol, V, d, W, hSVD⟩ := exists_isBlockSVD T
  let J₀ := skewProcrustesSol eRow eCol V d W Z 0
  have hJ₀ : IsSkewProcrustesMin T Z J₀ :=
    hSVD.isSkewProcrustesMin_skewProcrustesSol Z (by simp)
  have hV := hSVD.mem_orthogonalGroup_left
  refine ⟨fun ⟨J, _, huniq⟩ ↦ ?_, fun hcard ↦ ⟨J₀, hJ₀, fun J hJ ↦ ?_⟩⟩
  · by_contra! hgt
    have hlt : 1 < Fintype.card n - T.rank := by omega
    have hnt : Nontrivial (Fin (Fintype.card n - T.rank)) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by simpa only [Fintype.card_fin] using hlt)
    obtain ⟨a₀, a₁, hne⟩ := hnt
    let J₄ : Matrix (Fin (Fintype.card n - T.rank)) (Fin (Fintype.card n - T.rank)) ℝ :=
      Matrix.of fun a b ↦ if a = a₀ ∧ b = a₁ then 1 else if a = a₁ ∧ b = a₀ then -1 else 0
    have hJ₄_skew : J₄ᵀ = -J₄ := by
      ext a b
      simp only [J₄, transpose_apply, Matrix.neg_apply, Matrix.of_apply]
      by_cases h1 : b = a₀ ∧ a = a₁
      · rcases h1 with ⟨rfl, rfl⟩; simp [hne.symm]
      · by_cases h2 : b = a₁ ∧ a = a₀
        · rcases h2 with ⟨rfl, rfl⟩; simp [hne]
        · have h1' : ¬ (a = a₁ ∧ b = a₀) := fun ⟨ha, hb⟩ ↦ h1 ⟨hb, ha⟩
          have h2' : ¬ (a = a₀ ∧ b = a₁) := fun ⟨ha, hb⟩ ↦ h2 ⟨hb, ha⟩
          simp [h1, h2, h1', h2']
    have heq : skewProcrustesSol eRow eCol V d W Z J₄ = J₀ :=
      (huniq _ (hSVD.isSkewProcrustesMin_skewProcrustesSol Z hJ₄_skew)).trans (huniq _ hJ₀).symm
    have hW_eq : J₄ = 0 := by
      have h1 : blockW eRow eRow V V (skewProcrustesSol eRow eCol V d W Z J₄) = J₄ := by
        rw [skewProcrustesSol_def, ← blockReconstruct_def, blockW_blockReconstruct hV hV]
      have h2 : blockW eRow eRow V V J₀ = 0 := by
        rw [show J₀ = skewProcrustesSol eRow eCol V d W Z 0 from rfl, skewProcrustesSol_def,
          ← blockReconstruct_def, blockW_blockReconstruct hV hV]
      rw [← h1, heq, h2]
    have h10 := congrFun (congrFun hW_eq a₀) a₁
    simp [J₄] at h10
  · obtain ⟨J₄, hJ₄_skew, rfl⟩ := (hSVD.isSkewProcrustesMin_iff Z J).mp hJ
    have hsub : Subsingleton (Fin (Fintype.card n - T.rank)) :=
      Fintype.card_le_one_iff_subsingleton.mp (by rw [Fintype.card_fin]; omega)
    have hJ₄_zero : J₄ = 0 := by
      ext a b
      cases Subsingleton.elim a b
      have haa := congrFun (congrFun hJ₄_skew a) a
      simp only [transpose_apply, Matrix.neg_apply] at haa
      simp only [Matrix.zero_apply]; linarith
    rw [hJ₄_zero]

end DengHuZhang

/-! ### 4. Nontrivial `Fin 2` Uniqueness and Non-Uniqueness Witnesses -/

section Witnesses

private lemma finSumFinEquiv_symm_zero_aux :
    (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm 0 = Sum.inl 0 := rfl

private lemma finSumFinEquiv_symm_one_aux :
    (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm 1 = Sum.inr 0 := rfl

/-- **Rank-1 `Fin 2` uniqueness and non-tautology witness**: the rank-deficient matrix
`T = diag(1, 0) : Matrix (Fin 2) (Fin 2) ℝ` satisfies `T.rank = 1 < 2 = Fintype.card (Fin 2)` yet
still admits a unique skew-symmetric Procrustes minimizer `J` for `Z = E_{1,0}`, while both `0`
(which is skew-symmetric) and `1` fail `IsSkewProcrustesMin T Z`. -/
theorem isSkewProcrustesMin_fin_two_rank_one_witness :
    let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    let Z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
    T.rank = 1 ∧
      (∃! J : Matrix (Fin 2) (Fin 2) ℝ, IsSkewProcrustesMin T Z J) ∧
      (0 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = -(0 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ¬ IsSkewProcrustesMin T Z 0 ∧
      ¬ IsSkewProcrustesMin T Z 1 := by
  intro T Z
  let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv
  let d : Fin 1 → ℝ := fun _ ↦ 1
  have hSVD : IsBlockSVD e e T 1 d 1 := by
    refine ⟨Submonoid.one_mem _, Submonoid.one_mem _, fun _ ↦ one_pos, ?_⟩
    rw [Matrix.one_mul, transpose_one, Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T, e, d, finSumFinEquiv_symm_zero_aux, finSumFinEquiv_symm_one_aux]
  have hrank : T.rank = 1 := by simpa using hSVD.rank_eq
  have huniq : ∃! J : Matrix (Fin 2) (Fin 2) ℝ, IsSkewProcrustesMin T Z J :=
    (existsUnique_isSkewProcrustesMin_iff T Z).mpr (by rw [hrank, Fintype.card_fin])
  let Jstar : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
  have hJstar_skew : Jstarᵀ = -Jstar := by ext i j; fin_cases i <;> fin_cases j <;> simp [Jstar]
  have hJstarT : Jstar * T = Z := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Jstar, T, Z, Matrix.mul_apply]
  have hnot0 : ¬ IsSkewProcrustesMin T Z 0 := by
    intro h0
    have hle := h0.norm_sub_mul_le hJstar_skew
    rw [Matrix.zero_mul, sub_zero, hJstarT, sub_self, norm_zero] at hle
    have hZ0 : Z = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg Z))
    have h10 := congrFun (congrFun hZ0 1) 0; simp [Z] at h10
  have hnot1 : ¬ IsSkewProcrustesMin T Z 1 := by
    intro h1
    have h00 := congrFun (congrFun h1.transpose_eq_neg 0) 0; simp at h00; norm_num at h00
  exact ⟨hrank, huniq, by simp, hnot0, hnot1⟩

/-- **Rank-0 `Fin 2` sharpness witness**: at `T = 0 : Matrix (Fin 2) (Fin 2) ℝ`, `T.rank = 0`
violates `Fintype.card (Fin 2) ≤ T.rank + 1`, so skew-symmetric Procrustes uniqueness fails for
every target `Z : Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem not_existsUnique_isSkewProcrustesMin_fin_two_zero (Z : Matrix (Fin 2) (Fin 2) ℝ) :
    ¬ ∃! J : Matrix (Fin 2) (Fin 2) ℝ,
      IsSkewProcrustesMin (0 : Matrix (Fin 2) (Fin 2) ℝ) Z J := by
  rw [existsUnique_isSkewProcrustesMin_iff, rank_zero, Fintype.card_fin]; omega

end Witnesses

end Matrix
