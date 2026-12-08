module

public import PaperLib.LinearAlgebra.TensorProduct.TensorTrain
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import PaperLib.NumericalAnalysis.LinearAlgebra.SketchedLeastSquares
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Analysis.Matrix.Frobenius

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Matrix Frobenius Gradients, Optimal Spectral Lipschitz Constants, and Barzilai–Borwein Step Sizes

Frobenius-space Fréchet gradients, sharp spectral Lipschitz moduli, Kronecker column
orthonormality, and general Hilbert-space and matrix Barzilai–Borwein (`BB1`, `BB2`) spectral
step-size bounds.

## Main declarations

* `Matrix.hasGradientAt_frobenius_norm_sq_sub_mul_right`,
  `Matrix.hasGradientAt_frobenius_norm_sq_sub_mul_left`,
  `Matrix.hasGradientAt_sum_frobenius_norm_sq_sub_mul_left`.
* `Matrix.lipschitzWith_two_smul_gram_mul`, `Matrix.isLeast_lipschitz_two_smul_gram_mul`,
  `Matrix.lipschitzWith_two_smul_mul_gram`, `Matrix.isLeast_lipschitz_two_smul_mul_gram`,
  `Matrix.lipschitzWith_two_smul_mul_right`, `Matrix.isLeast_lipschitz_two_smul_mul_right`,
  `Matrix.IsOrthonormalCols.kronecker_one_right`.
* `InnerProductSpace.bb1Stepsize`, `InnerProductSpace.bb2Stepsize`,
  `InnerProductSpace.spectralStepsize`, `InnerProductSpace.clampedSpectralStepsize`,
  `InnerProductSpace.bb2Stepsize_le_bb1Stepsize`,
  `InnerProductSpace.inv_le_bb2Stepsize_of_isSymmetric`,
  `InnerProductSpace.bb2Stepsize_le_inv_of_isSymmetric`,
  `InnerProductSpace.bb1Stepsize_le_inv_of_mem_orthogonal_ker`,
  `InnerProductSpace.exists_gt_bb1Stepsize_of_mem_ker`.
* `Matrix.minPosSingularValue_transpose`, `Matrix.inv_two_opNorm_sq_le_bb2Stepsize_gram_mul`,
  `Matrix.bb2Stepsize_gram_mul_le_bb1Stepsize`,
  `Matrix.bb2Stepsize_gram_mul_le_inv_two_minPosSingularValue_sq`,
  `Matrix.bb1Stepsize_gram_mul_le_inv_two_minPosSingularValue_sq_of_mem_orthogonal_ker`,
  `Matrix.inv_two_opNorm_sq_le_bb2Stepsize_mul_gram`,
  `Matrix.bb2Stepsize_mul_gram_le_bb1Stepsize`,
  `Matrix.bb2Stepsize_mul_gram_le_inv_two_minPosSingularValue_sq`,
  `Matrix.bb1Stepsize_mul_gram_le_inv_two_minPosSingularValue_sq_of_mem_orthogonal_ker`,
  `Matrix.exists_gt_bb1Stepsize_gram_mul_of_mem_ker`,
  `Matrix.exists_bb1Stepsize_gram_mul_gt_inv_two_minPosSingularValue_sq_fin2`.
-/

@[expose] public section

open scoped InnerProductSpace Kronecker NNReal

/-! ### 1. Kronecker preservation of orthonormal columns -/

namespace Matrix

section KroneckerOrthonormal

/-- Right tensoring with an identity matrix preserves `Matrix.IsOrthonormalCols`. -/
theorem IsOrthonormalCols.kronecker_one_right {m n p R : Type*} [Fintype m] [DecidableEq n]
    [Fintype p] [DecidableEq p] [CommSemiring R] {Q : Matrix m n R} (hQ : Q.IsOrthonormalCols) :
    (Q ⊗ₖ (1 : Matrix p p R)).IsOrthonormalCols :=
  hQ.kronecker isOrthonormalCols_one

end KroneckerOrthonormal

/-! ### 2. Frobenius gradients and optimal spectral Lipschitz constants -/

section FrobeniusGradientsAndLipschitz

open scoped Matrix.Norms.Frobenius

private lemma frobenius_real_inner_eq_trace {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  simpa [conjTranspose_eq_transpose_of_trivial] using
    frobenius_inner_eq_trace_conjTranspose_mul A B

private lemma frobenius_real_inner_smul_left {m n : Type*} [Fintype m] [Fintype n]
    (r : ℝ) (A B : Matrix m n ℝ) : ⟪r • A, B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  simpa [conj_trivial] using frobenius_inner_smul_left r A B

private lemma frobenius_real_inner_smul_right {m n : Type*} [Fintype m] [Fintype n]
    (r : ℝ) (A B : Matrix m n ℝ) : ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, frobenius_real_inner_smul_left, real_inner_comm]

private lemma frobenius_inner_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : ⟪Aᵀ, Bᵀ⟫_ℝ = ⟪A, B⟫_ℝ := by
  rw [frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  rfl

private lemma frobenius_norm_transpose_eq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  have hsq : ‖Aᵀ‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, frobenius_inner_transpose]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma frobenius_norm_sq_eq_sum_col {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ j : n, ‖(WithLp.toLp 2 (A.col j) : EuclideanSpace ℝ m)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [sq, Matrix.col_apply]

private lemma norm_toContinuousLinearMap_toEuclideanLin_eq_singularValues_zero {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) :
    ‖A.toEuclideanLin.toContinuousLinearMap‖ = A.toEuclideanLin.singularValues 0 :=
  A.toEuclideanLin.norm_toContinuousLinearMap_eq_singularValues_zero

/-- Transpose invariance of the Euclidean operator norm
`‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖ = ‖A.toEuclideanLin.toContinuousLinearMap‖`. -/
theorem norm_toContinuousLinearMap_toEuclideanLin_transpose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖ = ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  rw [norm_toContinuousLinearMap_toEuclideanLin_eq_singularValues_zero,
    norm_toContinuousLinearMap_toEuclideanLin_eq_singularValues_zero,
    ← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.singularValues_adjoint]

/-- The $C^*$-identity for the Gram operator:
`‖(Aᵀ * A).toEuclideanLin.toContinuousLinearMap‖ = ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2`. -/
theorem norm_toContinuousLinearMap_toEuclideanLin_transpose_mul_self {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) :
    ‖(Aᵀ * A).toEuclideanLin.toContinuousLinearMap‖ =
      ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
  have hcomp : (Aᵀ * A).toEuclideanLin.toContinuousLinearMap =
      A.toEuclideanLin.toContinuousLinearMap.adjoint.comp
        A.toEuclideanLin.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
    simp only [LinearMap.coe_toContinuousLinearMap', PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, toEuclideanLin, ofLp_toLpLin, toLin'_apply, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Matrix.transpose_apply]
    calc ∑ j : n, y.ofLp j * ∑ k : n, (∑ i : m, A i j * A i k) * x.ofLp k
        = ∑ j : n, ∑ i : m, ∑ k : n, y.ofLp j * (A i j * A i k * x.ofLp k) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_comm
      _ = ∑ i : m, ∑ j : n, ∑ k : n, A i j * y.ofLp j * (A i k * x.ofLp k) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ i : m, (∑ j : n, A i j * y.ofLp j) * ∑ k : n, A i k * x.ofLp k := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [hcomp, ContinuousLinearMap.norm_adjoint_comp_self, sq]

private lemma isLittleO_sub_of_le_mul_norm_sq {E : Type*} [SeminormedAddCommGroup E]
    (x₀ : E) (C : ℝ) (hC : 0 ≤ C) {r : E → ℝ}
    (hr : ∀ x, 0 ≤ r x ∧ r x ≤ C * ‖x - x₀‖ ^ 2) :
    r =o[nhds x₀] (fun x ↦ x - x₀) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  by_cases hC0 : C = 0
  · filter_upwards with x
    have h0 : r x = 0 := le_antisymm (by simpa [hC0] using (hr x).2) (hr x).1
    simp [h0, mul_nonneg hc.le (norm_nonneg _)]
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    filter_upwards [Metric.ball_mem_nhds x₀ (div_pos hc hCpos)] with x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    rw [Real.norm_of_nonneg (hr x).1]
    calc r x ≤ C * ‖x - x₀‖ ^ 2 := (hr x).2
      _ = (C * ‖x - x₀‖) * ‖x - x₀‖ := by ring
      _ ≤ c * ‖x - x₀‖ :=
        mul_le_mul_of_nonneg_right ((lt_div_iff₀' hCpos).mp hx).le (norm_nonneg _)

/-- Exact Frobenius Fréchet gradient of $X \mapsto \|Y - A X\|_F^2$ at $X$, equal to
$2 A^\top (A X - Y)$. -/
theorem hasGradientAt_frobenius_norm_sq_sub_mul_right {m n p : Type*} [Fintype m] [Fintype n]
    [Fintype p] (Y : Matrix m p ℝ) (A : Matrix m n ℝ) (X : Matrix n p ℝ) :
    HasGradientAt (fun X' : Matrix n p ℝ ↦ ‖Y - A * X'‖ ^ 2)
      ((2 : ℝ) • (Aᵀ * (A * X - Y))) X := by
  classical
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (@hasFDerivAt_iff_isLittleO ℝ _ (Matrix n p ℝ) _
    frobeniusInnerProductSpace.toNormedSpace ℝ _ _ _ _ _).mpr ?_
  have hrem : (fun X' : Matrix n p ℝ ↦ ‖Y - A * X'‖ ^ 2 - ‖Y - A * X‖ ^ 2 -
      (InnerProductSpace.toDual ℝ (Matrix n p ℝ) ((2 : ℝ) • (Aᵀ * (A * X - Y)))) (X' - X)) =
      fun X' : Matrix n p ℝ ↦ ‖A * (X' - X)‖ ^ 2 := by
    ext X'
    have hsub : Y - A * X' = (Y - A * X) - A * (X' - X) := by rw [Matrix.mul_sub]; abel
    have hlin : (InnerProductSpace.toDual ℝ (Matrix n p ℝ)
        ((2 : ℝ) • (Aᵀ * (A * X - Y)))) (X' - X) = -2 * ⟪Y - A * X, A * (X' - X)⟫_ℝ := by
      rw [InnerProductSpace.toDual_apply_apply, frobenius_real_inner_smul_left,
        frobenius_real_inner_eq_trace, frobenius_real_inner_eq_trace,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        show A * X - Y = -(Y - A * X) by abel, Matrix.transpose_neg, Matrix.neg_mul,
        Matrix.trace_neg]
      ring
    rw [hsub, norm_sub_sq_real, hlin]; ring
  rw [hrem]
  refine isLittleO_sub_of_le_mul_norm_sq X (‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2)
    (by positivity) fun X' ↦ ⟨sq_nonneg _, ?_⟩
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (frobenius_norm_mul_le_opNorm_mul A (X' - X)) 2

/-- Exact Frobenius Fréchet gradient of $D \mapsto \|Y - D X\|_F^2$ at $D$, equal to
$2 (D X - Y) X^\top$. -/
theorem hasGradientAt_frobenius_norm_sq_sub_mul_left {m n p : Type*} [Fintype m] [Fintype n]
    [Fintype p] (Y : Matrix m p ℝ) (D : Matrix m n ℝ) (X : Matrix n p ℝ) :
    HasGradientAt (fun D' : Matrix m n ℝ ↦ ‖Y - D' * X‖ ^ 2)
      ((2 : ℝ) • ((D * X - Y) * Xᵀ)) D := by
  classical
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (@hasFDerivAt_iff_isLittleO ℝ _ (Matrix m n ℝ) _
    frobeniusInnerProductSpace.toNormedSpace ℝ _ _ _ _ _).mpr ?_
  have hrem : (fun D' : Matrix m n ℝ ↦ ‖Y - D' * X‖ ^ 2 - ‖Y - D * X‖ ^ 2 -
      (InnerProductSpace.toDual ℝ (Matrix m n ℝ) ((2 : ℝ) • ((D * X - Y) * Xᵀ))) (D' - D)) =
      fun D' : Matrix m n ℝ ↦ ‖(D' - D) * X‖ ^ 2 := by
    ext D'
    have hsub : Y - D' * X = (Y - D * X) - (D' - D) * X := by rw [Matrix.sub_mul]; abel
    have hlin : (InnerProductSpace.toDual ℝ (Matrix m n ℝ)
        ((2 : ℝ) • ((D * X - Y) * Xᵀ))) (D' - D) = -2 * ⟪Y - D * X, (D' - D) * X⟫_ℝ := by
      rw [InnerProductSpace.toDual_apply_apply, frobenius_real_inner_smul_left,
        frobenius_real_inner_eq_trace, frobenius_real_inner_eq_trace,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        Matrix.trace_mul_comm X ((D * X - Y)ᵀ * (D' - D)), Matrix.mul_assoc,
        show D * X - Y = -(Y - D * X) by abel, Matrix.transpose_neg, Matrix.neg_mul,
        Matrix.trace_neg]
      ring
    rw [hsub, norm_sub_sq_real, hlin]; ring
  rw [hrem]
  refine isLittleO_sub_of_le_mul_norm_sq D (‖X.toEuclideanLin.toContinuousLinearMap‖ ^ 2)
    (by positivity) fun D' ↦ ⟨sq_nonneg _, ?_⟩
  rw [mul_comm, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (frobenius_norm_mul_le_mul_opNorm (D' - D) X) 2

/-- Exact Frobenius Fréchet gradient of a finite sum $G \mapsto \sum_i \|Y_i - G A_i\|_F^2$ at $G$,
equal to $2 \sum_i (G A_i - Y_i) A_i^\top$. -/
theorem hasGradientAt_sum_frobenius_norm_sq_sub_mul_left {ι m n p : Type*} [Fintype ι] [Fintype m]
    [Fintype n] [Fintype p] (Y : ι → Matrix m p ℝ) (A : ι → Matrix n p ℝ) (G : Matrix m n ℝ) :
    HasGradientAt (fun G' : Matrix m n ℝ ↦ ∑ i : ι, ‖Y i - G' * A i‖ ^ 2)
      ((2 : ℝ) • ∑ i : ι, (G * A i - Y i) * (A i)ᵀ) G := by
  classical
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (@hasFDerivAt_iff_isLittleO ℝ _ (Matrix m n ℝ) _
    frobeniusInnerProductSpace.toNormedSpace ℝ _ _ _ _ _).mpr ?_
  have hrem : (fun G' : Matrix m n ℝ ↦ (∑ i : ι, ‖Y i - G' * A i‖ ^ 2) -
      (∑ i : ι, ‖Y i - G * A i‖ ^ 2) -
      (InnerProductSpace.toDual ℝ (Matrix m n ℝ)
        ((2 : ℝ) • ∑ i : ι, (G * A i - Y i) * (A i)ᵀ)) (G' - G)) =
      fun G' : Matrix m n ℝ ↦ ∑ i : ι, ‖(G' - G) * A i‖ ^ 2 := by
    ext G'
    have hlin : (InnerProductSpace.toDual ℝ (Matrix m n ℝ)
        ((2 : ℝ) • ∑ i : ι, (G * A i - Y i) * (A i)ᵀ)) (G' - G) =
        ∑ i : ι, (-2 * ⟪Y i - G * A i, (G' - G) * A i⟫_ℝ) := by
      rw [InnerProductSpace.toDual_apply_apply, frobenius_real_inner_smul_left, sum_inner,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [frobenius_real_inner_eq_trace, frobenius_real_inner_eq_trace, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.mul_assoc,
        Matrix.trace_mul_comm (A i) ((G * A i - Y i)ᵀ * (G' - G)), Matrix.mul_assoc,
        show G * A i - Y i = -(Y i - G * A i) by abel, Matrix.transpose_neg, Matrix.neg_mul,
        Matrix.trace_neg]
      ring
    rw [hlin, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub : Y i - G' * A i = (Y i - G * A i) - (G' - G) * A i := by rw [Matrix.sub_mul]; abel
    rw [hsub, norm_sub_sq_real]; ring
  rw [hrem]
  refine isLittleO_sub_of_le_mul_norm_sq G
    (∑ i : ι, ‖(A i).toEuclideanLin.toContinuousLinearMap‖ ^ 2)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun G' ↦
      ⟨Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mul_comm, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (frobenius_norm_mul_le_mul_opNorm (G' - G) (A i)) 2

/-- Optimal Lipschitz continuity of $X \mapsto 2 (A^\top A) X$ in Frobenius norm with constant
$2 \|A\|_{2 \to 2}^2$. -/
theorem lipschitzWith_two_smul_gram_mul {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] (A : Matrix m n ℝ) :
    LipschitzWith (Real.toNNReal (2 * ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2))
      (fun X : Matrix n p ℝ ↦ (2 : ℝ) • ((Aᵀ * A) * X)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro X₁ X₂
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, ← Matrix.mul_sub, norm_smul,
    Real.norm_of_nonneg zero_le_two, Real.coe_toNNReal _ (by positivity)]
  calc 2 * ‖(Aᵀ * A) * (X₁ - X₂)‖
      ≤ 2 * (‖(Aᵀ * A).toEuclideanLin.toContinuousLinearMap‖ * ‖X₁ - X₂‖) :=
        mul_le_mul_of_nonneg_left (frobenius_norm_mul_le_opNorm_mul _ _) zero_le_two
    _ = 2 * ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2 * ‖X₁ - X₂‖ := by
        rw [norm_toContinuousLinearMap_toEuclideanLin_transpose_mul_self, mul_assoc]

/-- Exact optimality (`IsLeast`) of the spectral Lipschitz constant $2 \|A\|_{2 \to 2}^2$ for
$X \mapsto 2 (A^\top A) X$ whenever $p$ is nonempty. -/
theorem isLeast_lipschitz_two_smul_gram_mul {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] [Nonempty p] (A : Matrix m n ℝ) :
    IsLeast {L : ℝ | 0 ≤ L ∧ ∀ X₁ X₂ : Matrix n p ℝ,
        ‖(2 : ℝ) • ((Aᵀ * A) * X₁) - (2 : ℝ) • ((Aᵀ * A) * X₂)‖ ≤ L * ‖X₁ - X₂‖}
      (2 * ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2) := by
  refine ⟨⟨by positivity, fun X₁ X₂ ↦ ?_⟩, ?_⟩
  · have h := (lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_two_smul_gram_mul (p := p) A)) X₁ X₂
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)] at h
    exact h
  · rintro L ⟨hL, hbound⟩
    rw [← norm_toContinuousLinearMap_toEuclideanLin_transpose_mul_self]
    have hhalf : ‖(Aᵀ * A).toEuclideanLin.toContinuousLinearMap‖ ≤ L / 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun v ↦ ?_
      classical
      obtain ⟨j₀⟩ := ‹Nonempty p›
      let X₁ : Matrix n p ℝ := Matrix.of fun i j ↦ if j = j₀ then v.ofLp i else 0
      have hX₁ : ‖X₁‖ = ‖v‖ := by
        have hsq : ‖X₁‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [frobenius_norm_sq_eq_sum_col, Finset.sum_eq_single j₀]
          · congr 2; ext i; simp [X₁]
          · intro j _ hj
            have hcol0 : X₁.col j = 0 := by ext i; simp [X₁, hj]
            simp [hcol0]
          · exact fun h ↦ (h (Finset.mem_univ j₀)).elim
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      have hAX₁ : ‖(Aᵀ * A) * X₁‖ = ‖(Aᵀ * A).toEuclideanLin.toContinuousLinearMap v‖ := by
        have hsq : ‖(Aᵀ * A) * X₁‖ ^ 2 = ‖(Aᵀ * A).toEuclideanLin.toContinuousLinearMap v‖ ^ 2 := by
          rw [frobenius_norm_sq_eq_sum_col, Finset.sum_eq_single j₀]
          · congr 2; ext i
            simp only [Matrix.col_apply, Matrix.mul_apply, X₁, Matrix.of_apply, ↓reduceIte,
              LinearMap.coe_toContinuousLinearMap', toEuclideanLin, ofLp_toLpLin, toLin'_apply,
              Matrix.mulVec, dotProduct]
          · intro j _ hj
            have hcol0 : ((Aᵀ * A) * X₁).col j = 0 := by ext i; simp [X₁, hj, Matrix.mul_apply]
            simp [hcol0]
          · exact fun h ↦ (h (Finset.mem_univ j₀)).elim
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      have hineq := hbound X₁ 0
      simp only [Matrix.mul_zero, smul_zero, sub_zero, norm_smul,
        Real.norm_of_nonneg zero_le_two, hX₁, hAX₁] at hineq
      linarith
    linarith

/-- Optimal Lipschitz continuity of $G \mapsto 2 G M$ in Frobenius norm with constant
$2 \|M\|_{2 \to 2}$. -/
theorem lipschitzWith_two_smul_mul_right {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) :
    LipschitzWith (Real.toNNReal (2 * ‖M.toEuclideanLin.toContinuousLinearMap‖))
      (fun G : Matrix m n ℝ ↦ (2 : ℝ) • (G * M)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro G₁ G₂
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, ← Matrix.sub_mul, norm_smul,
    Real.norm_of_nonneg zero_le_two, Real.coe_toNNReal _ (by positivity)]
  calc 2 * ‖(G₁ - G₂) * M‖
      ≤ 2 * (‖G₁ - G₂‖ * ‖M.toEuclideanLin.toContinuousLinearMap‖) :=
        mul_le_mul_of_nonneg_left (frobenius_norm_mul_le_mul_opNorm _ _) zero_le_two
    _ = 2 * ‖M.toEuclideanLin.toContinuousLinearMap‖ * ‖G₁ - G₂‖ := by ring

/-- Exact optimality (`IsLeast`) of the spectral Lipschitz constant $2 \|M\|_{2 \to 2}$ for
$G \mapsto 2 G M$ whenever $m$ is nonempty. -/
theorem isLeast_lipschitz_two_smul_mul_right {m n : Type*} [Fintype m] [Nonempty m] [Fintype n]
    [DecidableEq n] (M : Matrix n n ℝ) :
    IsLeast {L : ℝ | 0 ≤ L ∧ ∀ G₁ G₂ : Matrix m n ℝ,
        ‖(2 : ℝ) • (G₁ * M) - (2 : ℝ) • (G₂ * M)‖ ≤ L * ‖G₁ - G₂‖}
      (2 * ‖M.toEuclideanLin.toContinuousLinearMap‖) := by
  refine ⟨⟨by positivity, fun G₁ G₂ ↦ ?_⟩, ?_⟩
  · have h := (lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_two_smul_mul_right (m := m) M)) G₁ G₂
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)] at h
    exact h
  · rintro L ⟨hL, hbound⟩
    rw [← norm_toContinuousLinearMap_toEuclideanLin_transpose]
    have hhalf : ‖Mᵀ.toEuclideanLin.toContinuousLinearMap‖ ≤ L / 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun v ↦ ?_
      classical
      obtain ⟨i₀⟩ := ‹Nonempty m›
      let G₁ : Matrix m n ℝ := Matrix.of fun i j ↦ if i = i₀ then v.ofLp j else 0
      have hG₁ : ‖G₁‖ = ‖v‖ := by
        rw [← frobenius_norm_transpose_eq G₁]
        have hsq : ‖G₁ᵀ‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [frobenius_norm_sq_eq_sum_col, Finset.sum_eq_single i₀]
          · congr 2; ext j; simp [G₁]
          · intro i _ hi
            have hcol0 : G₁ᵀ.col i = 0 := by ext j; simp [G₁, hi]
            simp [hcol0]
          · exact fun h ↦ (h (Finset.mem_univ i₀)).elim
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      have hG₁M : ‖G₁ * M‖ = ‖Mᵀ.toEuclideanLin.toContinuousLinearMap v‖ := by
        rw [← frobenius_norm_transpose_eq (G₁ * M), Matrix.transpose_mul]
        have hsq : ‖Mᵀ * G₁ᵀ‖ ^ 2 = ‖Mᵀ.toEuclideanLin.toContinuousLinearMap v‖ ^ 2 := by
          rw [frobenius_norm_sq_eq_sum_col, Finset.sum_eq_single i₀]
          · congr 2; ext j
            simp only [Matrix.col_apply, Matrix.mul_apply, Matrix.transpose_apply, G₁,
              Matrix.of_apply, ↓reduceIte, LinearMap.coe_toContinuousLinearMap', toEuclideanLin,
              ofLp_toLpLin, toLin'_apply, Matrix.mulVec, dotProduct]
          · intro i _ hi
            have hcol0 : (Mᵀ * G₁ᵀ).col i = 0 := by ext j; simp [G₁, hi, Matrix.mul_apply]
            simp [hcol0]
          · exact fun h ↦ (h (Finset.mem_univ i₀)).elim
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      have hineq := hbound G₁ 0
      simp only [Matrix.zero_mul, smul_zero, sub_zero, norm_smul,
        Real.norm_of_nonneg zero_le_two, hG₁, hG₁M] at hineq
      linarith
    linarith

/-- Optimal Lipschitz continuity of $D \mapsto 2 D (X X^\top)$ in Frobenius norm with constant
$2 \|X\|_{2 \to 2}^2$. -/
theorem lipschitzWith_two_smul_mul_gram {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq p] (X : Matrix n p ℝ) :
    LipschitzWith (Real.toNNReal (2 * ‖X.toEuclideanLin.toContinuousLinearMap‖ ^ 2))
      (fun D : Matrix m n ℝ ↦ (2 : ℝ) • (D * (X * Xᵀ))) := by
  classical
  have hnorm : ‖(X * Xᵀ).toEuclideanLin.toContinuousLinearMap‖ =
      ‖X.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
    have h1 := norm_toContinuousLinearMap_toEuclideanLin_transpose_mul_self Xᵀ
    rw [Matrix.transpose_transpose, norm_toContinuousLinearMap_toEuclideanLin_transpose] at h1
    exact h1
  rw [← hnorm]
  exact lipschitzWith_two_smul_mul_right (m := m) (X * Xᵀ)

/-- Exact optimality (`IsLeast`) of the spectral Lipschitz constant $2 \|X\|_{2 \to 2}^2$ for
$D \mapsto 2 D (X X^\top)$ whenever $m$ is nonempty. -/
theorem isLeast_lipschitz_two_smul_mul_gram {m n p : Type*} [Fintype m] [Nonempty m] [Fintype n]
    [Fintype p] [DecidableEq p] (X : Matrix n p ℝ) :
    IsLeast {L : ℝ | 0 ≤ L ∧ ∀ D₁ D₂ : Matrix m n ℝ,
        ‖(2 : ℝ) • (D₁ * (X * Xᵀ)) - (2 : ℝ) • (D₂ * (X * Xᵀ))‖ ≤ L * ‖D₁ - D₂‖}
      (2 * ‖X.toEuclideanLin.toContinuousLinearMap‖ ^ 2) := by
  classical
  have hnorm : ‖(X * Xᵀ).toEuclideanLin.toContinuousLinearMap‖ =
      ‖X.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
    have h1 := norm_toContinuousLinearMap_toEuclideanLin_transpose_mul_self Xᵀ
    rw [Matrix.transpose_transpose, norm_toContinuousLinearMap_toEuclideanLin_transpose] at h1
    exact h1
  rw [← hnorm]
  exact isLeast_lipschitz_two_smul_mul_right (m := m) (X * Xᵀ)

end FrobeniusGradientsAndLipschitz

end Matrix

/-! ### 3. General Hilbert-space Barzilai–Borwein (`BB1`, `BB2`) step sizes and bounds -/

namespace InnerProductSpace

section BarzilaiBorwein

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First Barzilai–Borwein step size
$\alpha^{\mathrm{BB1}}(s, g) = \langle s, s \rangle / \langle s, g \rangle$. -/
noncomputable def bb1Stepsize (s g : E) : ℝ :=
  ⟪s, s⟫_ℝ / ⟪s, g⟫_ℝ

/-- Definitional expansion of `InnerProductSpace.bb1Stepsize`. -/
theorem bb1Stepsize_def (s g : E) : bb1Stepsize s g = ⟪s, s⟫_ℝ / ⟪s, g⟫_ℝ := rfl

/-- `bb1Stepsize` vanishes when $s = 0$. -/
@[simp]
theorem bb1Stepsize_zero_left (g : E) : bb1Stepsize (0 : E) g = 0 := by
  simp [bb1Stepsize_def]

/-- `bb1Stepsize` of a nonzero vector with itself equals $1$. -/
@[simp]
theorem bb1Stepsize_self {s : E} (hs : s ≠ 0) : bb1Stepsize s s = 1 := by
  rw [bb1Stepsize_def, div_self]
  rw [real_inner_self_eq_norm_sq]; exact (sq_pos_of_pos (norm_pos_iff.mpr hs)).ne'

/-- Second Barzilai–Borwein step size
$\alpha^{\mathrm{BB2}}(s, g) = \langle s, g \rangle / \langle g, g \rangle$. -/
noncomputable def bb2Stepsize (s g : E) : ℝ :=
  ⟪s, g⟫_ℝ / ⟪g, g⟫_ℝ

/-- Definitional expansion of `InnerProductSpace.bb2Stepsize`. -/
theorem bb2Stepsize_def (s g : E) : bb2Stepsize s g = ⟪s, g⟫_ℝ / ⟪g, g⟫_ℝ := rfl

/-- `bb2Stepsize` vanishes when $s = 0$. -/
@[simp]
theorem bb2Stepsize_zero_left (g : E) : bb2Stepsize (0 : E) g = 0 := by
  simp [bb2Stepsize_def]

/-- `bb2Stepsize` of a nonzero vector with itself equals $1$. -/
@[simp]
theorem bb2Stepsize_self {s : E} (hs : s ≠ 0) : bb2Stepsize s s = 1 := by
  rw [bb2Stepsize_def, div_self]
  rw [real_inner_self_eq_norm_sq]; exact (sq_pos_of_pos (norm_pos_iff.mpr hs)).ne'

/-- Alternating safeguarded spectral step size (defaulting to $1$ when
$\langle s, g \rangle \le 0$): uses `bb1Stepsize` on odd $k$ and `bb2Stepsize` on even $k$, clipped
to $[\alpha_{\min}, \alpha_{\max}]$. -/
noncomputable def spectralStepsize (k : ℕ) (αmin αmax : ℝ) (s g : E) : ℝ :=
  if 0 < ⟪s, g⟫_ℝ then
    max αmin (min (if Odd k then bb1Stepsize s g else bb2Stepsize s g) αmax)
  else 1

/-- Definitional expansion of `InnerProductSpace.spectralStepsize`. -/
theorem spectralStepsize_def (k : ℕ) (αmin αmax : ℝ) (s g : E) :
    spectralStepsize k αmin αmax s g =
      if 0 < ⟪s, g⟫_ℝ then
        max αmin (min (if Odd k then bb1Stepsize s g else bb2Stepsize s g) αmax)
      else 1 := rfl

/-- When $\langle s, g \rangle \le 0$, `spectralStepsize` defaults to $1$. -/
@[simp]
theorem spectralStepsize_of_inner_nonpos (k : ℕ) (αmin αmax : ℝ) {s g : E} (h : ⟪s, g⟫_ℝ ≤ 0) :
    spectralStepsize k αmin αmax s g = 1 := by
  simp [spectralStepsize_def, not_lt.mpr h]

/-- Clamped alternating safeguarded spectral step size, defaulting to
$\max(\alpha_{\min}, \min(1, \alpha_{\max}))$ when $\langle s, g \rangle \le 0$ so that it lies in
$[\alpha_{\min}, \alpha_{\max}]$ whenever $\alpha_{\min} \le \alpha_{\max}$. -/
noncomputable def clampedSpectralStepsize (k : ℕ) (αmin αmax : ℝ) (s g : E) : ℝ :=
  if 0 < ⟪s, g⟫_ℝ then
    max αmin (min (if Odd k then bb1Stepsize s g else bb2Stepsize s g) αmax)
  else max αmin (min 1 αmax)

/-- Definitional expansion of `InnerProductSpace.clampedSpectralStepsize`. -/
theorem clampedSpectralStepsize_def (k : ℕ) (αmin αmax : ℝ) (s g : E) :
    clampedSpectralStepsize k αmin αmax s g =
      if 0 < ⟪s, g⟫_ℝ then
        max αmin (min (if Odd k then bb1Stepsize s g else bb2Stepsize s g) αmax)
      else max αmin (min 1 αmax) := rfl

/-- When $\langle s, g \rangle \le 0$, `clampedSpectralStepsize` returns
$\max(\alpha_{\min}, \min(1, \alpha_{\max}))$. -/
@[simp]
theorem clampedSpectralStepsize_of_inner_nonpos (k : ℕ) (αmin αmax : ℝ) {s g : E}
    (h : ⟪s, g⟫_ℝ ≤ 0) :
    clampedSpectralStepsize k αmin αmax s g = max αmin (min 1 αmax) := by
  simp [clampedSpectralStepsize_def, not_lt.mpr h]

/-- Whenever $\alpha_{\min} \le 1 \le \alpha_{\max}$, `spectralStepsize` and
`clampedSpectralStepsize` coincide identically. -/
theorem spectralStepsize_eq_clampedSpectralStepsize {αmin αmax : ℝ} (hmin : αmin ≤ 1)
    (hmax : 1 ≤ αmax) (k : ℕ) (s g : E) :
    spectralStepsize k αmin αmax s g = clampedSpectralStepsize k αmin αmax s g := by
  rw [spectralStepsize_def, clampedSpectralStepsize_def]
  by_cases h : 0 < ⟪s, g⟫_ℝ
  · simp [h]
  · simp [h, min_eq_left hmax, max_eq_right hmin]

/-- Whenever $\alpha_{\min} \le \alpha_{\max}$, `clampedSpectralStepsize` always lies in
$[\alpha_{\min}, \alpha_{\max}]$. -/
theorem clampedSpectralStepsize_mem_Icc {αmin αmax : ℝ} (h : αmin ≤ αmax) (k : ℕ) (s g : E) :
    clampedSpectralStepsize k αmin αmax s g ∈ Set.Icc αmin αmax := by
  rw [clampedSpectralStepsize_def]
  split_ifs <;> exact ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

/-- Whenever $\alpha_{\min} \le 1 \le \alpha_{\max}$, `spectralStepsize` lies in
$[\alpha_{\min}, \alpha_{\max}]$. -/
theorem spectralStepsize_mem_Icc {αmin αmax : ℝ} (hmin : αmin ≤ 1) (hmax : 1 ≤ αmax) (k : ℕ)
    (s g : E) :
    spectralStepsize k αmin αmax s g ∈ Set.Icc αmin αmax := by
  rw [spectralStepsize_eq_clampedSpectralStepsize hmin hmax]
  exact clampedSpectralStepsize_mem_Icc (hmin.trans hmax) k s g

/-- **Cauchy–Schwarz ordering of Barzilai–Borwein step sizes**: whenever $\langle s, g \rangle > 0$,
$\alpha^{\mathrm{BB2}}(s, g) \le \alpha^{\mathrm{BB1}}(s, g)$. -/
theorem bb2Stepsize_le_bb1Stepsize {s g : E} (hpos : 0 < ⟪s, g⟫_ℝ) :
    bb2Stepsize s g ≤ bb1Stepsize s g := by
  have hg_ne : g ≠ 0 := fun h0 ↦ by rw [h0, inner_zero_right] at hpos; exact lt_irrefl 0 hpos
  have hgg_pos : 0 < ⟪g, g⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hg_ne)
  rw [bb2Stepsize_def, bb1Stepsize_def, div_le_div_iff₀ hgg_pos hpos]
  have hcs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm s g) 2
  rw [sq_abs, mul_pow, ← real_inner_self_eq_norm_sq s, ← real_inner_self_eq_norm_sq g] at hcs
  nlinarith

/-- Whenever $\langle s, g \rangle > 0$, $\alpha^{\mathrm{BB2}}(s, g) > 0$. -/
theorem bb2Stepsize_pos {s g : E} (hpos : 0 < ⟪s, g⟫_ℝ) : 0 < bb2Stepsize s g := by
  have hg_ne : g ≠ 0 := fun h0 ↦ by rw [h0, inner_zero_right] at hpos; exact lt_irrefl 0 hpos
  have hgg_pos : 0 < ⟪g, g⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hg_ne)
  exact div_pos hpos hgg_pos

/-- **Rayleigh lower bound for `bb2Stepsize`**: for a symmetric positive semidefinite linear
operator $T$ bounded above by $L > 0$ ($\langle x, T x \rangle \le L \|x\|^2$), one has
$1 / L \le \alpha^{\mathrm{BB2}}(s, T s)$ whenever $\langle s, T s \rangle > 0$. -/
theorem inv_le_bb2Stepsize_of_isSymmetric {T : E →ₗ[ℝ] E} (hSymm : T.IsSymmetric)
    (hPSD : ∀ x : E, 0 ≤ ⟪x, T x⟫_ℝ) {L : ℝ} (hL : 0 < L)
    (hUp : ∀ x : E, ⟪x, T x⟫_ℝ ≤ L * ‖x‖ ^ 2) {s : E} (hs : 0 < ⟪s, T s⟫_ℝ) :
    1 / L ≤ bb2Stepsize s (T s) := by
  have hTs_ne : T s ≠ 0 := fun h0 ↦ by rw [h0, inner_zero_right] at hs; exact lt_irrefl 0 hs
  have hTs_sq_pos : 0 < ‖T s‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hTs_ne)
  have hBcs : ⟪s, T (T s)⟫_ℝ ^ 2 ≤ ⟪s, T s⟫_ℝ * ⟪T s, T (T s)⟫_ℝ := by
    let t : ℝ := ⟪s, T (T s)⟫_ℝ / ⟪s, T s⟫_ℝ
    have hnn := hPSD (T s - t • s)
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right] at hnn
    have hsym_cross : ⟪T s, T s⟫_ℝ = ⟪s, T (T s)⟫_ℝ := hSymm s (T s)
    have hcalc : t * ⟪s, T s⟫_ℝ = ⟪s, T (T s)⟫_ℝ := div_mul_cancel₀ _ hs.ne'
    have hmul_nn : 0 ≤ ⟪s, T s⟫_ℝ * (⟪T s, T (T s)⟫_ℝ - t * ⟪s, T (T s)⟫_ℝ -
        (t * ⟪T s, T s⟫_ℝ - t * (t * ⟪s, T s⟫_ℝ))) := mul_nonneg hs.le hnn
    rw [hsym_cross, hcalc] at hmul_nn
    have h1 : ⟪s, T s⟫_ℝ * (t * ⟪s, T (T s)⟫_ℝ) = ⟪s, T (T s)⟫_ℝ ^ 2 := by
      calc ⟪s, T s⟫_ℝ * (t * ⟪s, T (T s)⟫_ℝ) = (t * ⟪s, T s⟫_ℝ) * ⟪s, T (T s)⟫_ℝ := by ring
        _ = ⟪s, T (T s)⟫_ℝ ^ 2 := by rw [hcalc, sq]
    linarith
  have hTs_inner : ⟪s, T (T s)⟫_ℝ = ‖T s‖ ^ 2 := by
    rw [← hSymm s (T s), real_inner_self_eq_norm_sq]
  rw [hTs_inner] at hBcs
  have hle_L : ‖T s‖ ^ 2 ≤ L * ⟪s, T s⟫_ℝ := by
    have hup := hUp (T s)
    have hprod : (‖T s‖ ^ 2) ^ 2 ≤ (L * ⟪s, T s⟫_ℝ) * ‖T s‖ ^ 2 := by
      calc (‖T s‖ ^ 2) ^ 2 ≤ ⟪s, T s⟫_ℝ * ⟪T s, T (T s)⟫_ℝ := hBcs
        _ ≤ ⟪s, T s⟫_ℝ * (L * ‖T s‖ ^ 2) := mul_le_mul_of_nonneg_left hup hs.le
        _ = (L * ⟪s, T s⟫_ℝ) * ‖T s‖ ^ 2 := by ring
    exact le_of_mul_le_mul_right (by simpa [sq] using hprod) hTs_sq_pos
  rw [bb2Stepsize_def, real_inner_self_eq_norm_sq, div_le_div_iff₀ hL hTs_sq_pos]
  linarith

/-- **Unconditional Rayleigh upper bound for `bb2Stepsize`**: on a finite-dimensional real inner
product space, if $T$ is symmetric and $\mu \|x\|^2 \le \langle x, T x \rangle$ on $(\ker T)^\perp$
with $\mu > 0$, then $\alpha^{\mathrm{BB2}}(s, T s) \le 1 / \mu$ whenever
$\langle s, T s \rangle > 0$ (even if $s$ has a nonzero component in $\ker T$). -/
theorem bb2Stepsize_le_inv_of_isSymmetric [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] E}
    (hSymm : T.IsSymmetric) {μ : ℝ} (hμ : 0 < μ)
    (hLow : ∀ x ∈ (LinearMap.ker T)ᗮ, μ * ‖x‖ ^ 2 ≤ ⟪x, T x⟫_ℝ) {s : E}
    (hs : 0 < ⟪s, T s⟫_ℝ) :
    bb2Stepsize s (T s) ≤ 1 / μ := by
  obtain ⟨s₀, hs₀, s₁, hs₁, rfl⟩ := (LinearMap.ker T).exists_add_mem_mem_orthogonal s
  have hTs₀ : T s₀ = 0 := LinearMap.mem_ker.mp hs₀
  have hTs : T (s₀ + s₁) = T s₁ := by rw [map_add, hTs₀, zero_add]
  have hinner : ⟪s₀ + s₁, T (s₀ + s₁)⟫_ℝ = ⟪s₁, T s₁⟫_ℝ := by
    rw [hTs, inner_add_left, ← hSymm s₀ s₁, hTs₀, inner_zero_left, zero_add]
  have hTs₁_ne : T s₁ ≠ 0 := fun h0 ↦ by
    rw [hinner, h0, inner_zero_right] at hs; exact lt_irrefl 0 hs
  have hTs₁_sq_pos : 0 < ‖T s₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hTs₁_ne)
  have hcs : ⟪s₁, T s₁⟫_ℝ ≤ ‖s₁‖ * ‖T s₁‖ := real_inner_le_norm s₁ (T s₁)
  have hμs₁ : μ * ‖s₁‖ ≤ ‖T s₁‖ := by
    by_cases hs₁0 : s₁ = 0
    · simp [hs₁0]
    · have hnorm_pos : 0 < ‖s₁‖ := norm_pos_iff.mpr hs₁0
      have h1 : μ * ‖s₁‖ ^ 2 ≤ ‖s₁‖ * ‖T s₁‖ := (hLow s₁ hs₁).trans hcs
      nlinarith
  have hkey : μ * ⟪s₁, T s₁⟫_ℝ ≤ ‖T s₁‖ ^ 2 := by
    calc μ * ⟪s₁, T s₁⟫_ℝ ≤ μ * (‖s₁‖ * ‖T s₁‖) := mul_le_mul_of_nonneg_left hcs hμ.le
      _ = (μ * ‖s₁‖) * ‖T s₁‖ := by ring
      _ ≤ ‖T s₁‖ * ‖T s₁‖ := mul_le_mul_of_nonneg_right hμs₁ (norm_nonneg _)
      _ = ‖T s₁‖ ^ 2 := (sq _).symm
  rw [bb2Stepsize_def, hinner, hTs, real_inner_self_eq_norm_sq, div_le_div_iff₀ hTs₁_sq_pos hμ]
  linarith

/-- **Guarded Rayleigh upper bound for `bb1Stepsize`**: if $\mu \|x\|^2 \le \langle x, T x \rangle$
on $(\ker T)^\perp$ with $\mu > 0$, then $\alpha^{\mathrm{BB1}}(s, T s) \le 1 / \mu$ for every
$s \in (\ker T)^\perp$ with $\langle s, T s \rangle > 0$. -/
theorem bb1Stepsize_le_inv_of_mem_orthogonal_ker {T : E →ₗ[ℝ] E} {μ : ℝ} (hμ : 0 < μ)
    (hLow : ∀ x ∈ (LinearMap.ker T)ᗮ, μ * ‖x‖ ^ 2 ≤ ⟪x, T x⟫_ℝ) {s : E}
    (hs_orth : s ∈ (LinearMap.ker T)ᗮ) (hs : 0 < ⟪s, T s⟫_ℝ) :
    bb1Stepsize s (T s) ≤ 1 / μ := by
  rw [bb1Stepsize_def, real_inner_self_eq_norm_sq, div_le_div_iff₀ hs hμ]
  linarith [hLow s hs_orth]

/-- **Unboundedness of `bb1Stepsize` without kernel-orthogonality**: if $T$ is symmetric,
$u \in \ker T$ is nonzero, and $\langle v, T v \rangle > 0$, then along $s_t = t u + v$ one has
$\langle s_t, T s_t \rangle = \langle v, T v \rangle > 0$ while $\alpha^{\mathrm{BB1}}(s_t, T s_t)$
exceeds any prescribed real bound $M$. -/
theorem exists_gt_bb1Stepsize_of_mem_ker {T : E →ₗ[ℝ] E} (hSymm : T.IsSymmetric)
    {u v : E} (hu_ker : u ∈ LinearMap.ker T) (hu_ne : u ≠ 0) (hv : 0 < ⟪v, T v⟫_ℝ) (M : ℝ) :
    ∃ t : ℝ, 0 < ⟪t • u + v, T (t • u + v)⟫_ℝ ∧ M < bb1Stepsize (t • u + v) (T (t • u + v)) := by
  have hTu : T u = 0 := LinearMap.mem_ker.mp hu_ker
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  let c : ℝ := max (|M| * ⟪v, T v⟫_ℝ + 1) 1
  let t : ℝ := (Real.sqrt c + ‖v‖) / ‖u‖
  have ht_nonneg : 0 ≤ t := by positivity
  have hT : T (t • u + v) = T v := by rw [map_add, map_smul, hTu, smul_zero, zero_add]
  have hinner : ⟪t • u + v, T (t • u + v)⟫_ℝ = ⟪v, T v⟫_ℝ := by
    rw [hT, inner_add_left, real_inner_smul_left, ← hSymm u v, hTu, inner_zero_left, mul_zero,
      zero_add]
  refine ⟨t, by rwa [hinner], ?_⟩
  have hnorm : Real.sqrt c ≤ ‖t • u + v‖ := by
    have htri := norm_sub_norm_le (t • u) (-v)
    rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_of_nonneg ht_nonneg] at htri
    have htu : t * ‖u‖ = Real.sqrt c + ‖v‖ := div_mul_cancel₀ _ hu_pos.ne'
    linarith
  have hsq : c ≤ ‖t • u + v‖ ^ 2 := by
    have hc0 : 0 ≤ c := by positivity
    calc c = (Real.sqrt c) ^ 2 := (Real.sq_sqrt hc0).symm
      _ ≤ ‖t • u + v‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm 2
  have hMc : M * ⟪v, T v⟫_ℝ < c := by
    have h1 : M * ⟪v, T v⟫_ℝ ≤ |M| * ⟪v, T v⟫_ℝ :=
      mul_le_mul_of_nonneg_right (le_abs_self M) hv.le
    have h2 : |M| * ⟪v, T v⟫_ℝ + 1 ≤ c := le_max_left _ _
    linarith
  rw [bb1Stepsize_def, hinner, real_inner_self_eq_norm_sq, lt_div_iff₀ hv]
  linarith

end BarzilaiBorwein

end InnerProductSpace

/-! ### 4. Matrix Gram Barzilai–Borwein step-size bounds and counterexamples -/

namespace Matrix

section MatrixBarzilaiBorwein

open scoped Matrix.Norms.Frobenius
open InnerProductSpace

/-- Transpose invariance of `Matrix.minPosSingularValue`:
$\sigma_{\min}^+(A^\top) = \sigma_{\min}^+(A)$. -/
theorem minPosSingularValue_transpose {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (A : Matrix m n ℝ) :
    Aᵀ.minPosSingularValue = A.minPosSingularValue := by
  rw [minPosSingularValue_def, minPosSingularValue_def, Matrix.rank_transpose,
    ← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.singularValues_adjoint]

private noncomputable def toEuc {n p : Type*} (S : Matrix n p ℝ) : EuclideanSpace ℝ (n × p) :=
  WithLp.toLp 2 (Function.uncurry S)

private def fromEuc {n p : Type*} (x : EuclideanSpace ℝ (n × p)) : Matrix n p ℝ :=
  Matrix.of (Function.curry x.ofLp)

private lemma fromEuc_toEuc {n p : Type*} (S : Matrix n p ℝ) : fromEuc (toEuc S) = S := by
  ext i j; rfl

private lemma toEuc_fromEuc {n p : Type*} (x : EuclideanSpace ℝ (n × p)) :
    toEuc (fromEuc x) = x := by
  ext ⟨i, j⟩; rfl

private lemma inner_toEuc {n p : Type*} [Fintype n] [Fintype p] (A B : Matrix n p ℝ) :
    ⟪toEuc A, toEuc B⟫_ℝ = ⟪A, B⟫_ℝ := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [toEuc, RCLike.inner_apply, Function.uncurry, mul_comm]

private lemma norm_toEuc {n p : Type*} [Fintype n] [Fintype p] (A : Matrix n p ℝ) :
    ‖toEuc A‖ = ‖A‖ := by
  have hsq : ‖toEuc A‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_toEuc]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma norm_fromEuc {n p : Type*} [Fintype n] [Fintype p]
    (x : EuclideanSpace ℝ (n × p)) : ‖fromEuc x‖ = ‖x‖ := by
  rw [← norm_toEuc, toEuc_fromEuc]

private lemma bb1Stepsize_toEuc {n p : Type*} [Fintype n] [Fintype p] (S G : Matrix n p ℝ) :
    bb1Stepsize (toEuc S) (toEuc G) = bb1Stepsize S G := by
  rw [bb1Stepsize_def, bb1Stepsize_def, inner_toEuc, inner_toEuc]

private lemma bb2Stepsize_toEuc {n p : Type*} [Fintype n] [Fintype p] (S G : Matrix n p ℝ) :
    bb2Stepsize (toEuc S) (toEuc G) = bb2Stepsize S G := by
  rw [bb2Stepsize_def, bb2Stepsize_def, inner_toEuc, inner_toEuc]

private noncomputable def gramLeftEuc {m n p : Type*} [Fintype m] [Fintype n]
    (D : Matrix m n ℝ) : EuclideanSpace ℝ (n × p) →ₗ[ℝ] EuclideanSpace ℝ (n × p) where
  toFun x := toEuc ((2 : ℝ) • ((Dᵀ * D) * fromEuc x))
  map_add' x y := by
    ext ⟨i, j⟩
    have hadd : fromEuc (x + y) = fromEuc x + fromEuc y := rfl
    rw [hadd, Matrix.mul_add, smul_add]; rfl
  map_smul' c x := by
    ext ⟨i, j⟩
    have hsmul : fromEuc (c • x) = c • fromEuc x := rfl
    rw [hsmul, Matrix.mul_smul, smul_comm]; rfl

private lemma gramLeftEuc_toEuc {m n p : Type*} [Fintype m] [Fintype n]
    (D : Matrix m n ℝ) (S : Matrix n p ℝ) :
    gramLeftEuc D (toEuc S) = toEuc ((2 : ℝ) • ((Dᵀ * D) * S)) := by
  simp [gramLeftEuc, fromEuc_toEuc]

private lemma gramLeftEuc_isSymmetric {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (D : Matrix m n ℝ) : (gramLeftEuc (p := p) D).IsSymmetric := by
  intro x y
  obtain ⟨A, rfl⟩ : ∃ A, x = toEuc A := ⟨fromEuc x, (toEuc_fromEuc x).symm⟩
  obtain ⟨B, rfl⟩ : ∃ B, y = toEuc B := ⟨fromEuc y, (toEuc_fromEuc y).symm⟩
  rw [gramLeftEuc_toEuc, gramLeftEuc_toEuc, inner_toEuc, inner_toEuc,
    frobenius_real_inner_smul_left, frobenius_real_inner_smul_right,
    frobenius_real_inner_eq_trace, frobenius_real_inner_eq_trace]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

private lemma inner_gramLeftEuc_eq {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (D : Matrix m n ℝ) (x : EuclideanSpace ℝ (n × p)) :
    ⟪x, gramLeftEuc D x⟫_ℝ = 2 * ‖D * fromEuc x‖ ^ 2 := by
  obtain ⟨A, rfl⟩ : ∃ A, x = toEuc A := ⟨fromEuc x, (toEuc_fromEuc x).symm⟩
  rw [gramLeftEuc_toEuc, fromEuc_toEuc, inner_toEuc, frobenius_real_inner_smul_right,
    frobenius_real_inner_eq_trace, ← real_inner_self_eq_norm_sq (D * A),
    frobenius_real_inner_eq_trace, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

private lemma mem_ker_gramLeftEuc_iff {m n p : Type*} [Fintype m] [Fintype n]
    (D : Matrix m n ℝ) (x : EuclideanSpace ℝ (n × p)) :
    x ∈ LinearMap.ker (gramLeftEuc (p := p) D) ↔ D * fromEuc x = 0 := by
  constructor
  · intro h
    ext i j
    have hmul : (Dᵀ * D) *ᵥ (fromEuc x).col j = 0 := by
      ext r
      have hrc : (gramLeftEuc (p := p) D x).ofLp (r, j) = 0 := by
        rw [LinearMap.mem_ker.mp h]; rfl
      change (2 : ℝ) * ((Dᵀ * D) * fromEuc x) r j = 0 at hrc
      change ((Dᵀ * D) * fromEuc x) r j = 0
      linarith
    have hsum : ∑ k : m, ((D * fromEuc x) k j) ^ 2 = 0 := by
      have hdot : dotProduct (D *ᵥ (fromEuc x).col j) (D *ᵥ (fromEuc x).col j) = 0 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hmul,
          zero_dotProduct]
      simpa only [dotProduct, sq, Matrix.mulVec, Matrix.mul_apply, Matrix.col_apply] using hdot
    have hi :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  · intro h
    rw [LinearMap.mem_ker]
    change toEuc ((2 : ℝ) • ((Dᵀ * D) * fromEuc x)) = 0
    rw [Matrix.mul_assoc, h, Matrix.mul_zero, smul_zero]; rfl

private lemma mem_orthogonal_ker_gramLeftEuc_iff {m n p : Type*} [Fintype m] [Fintype n]
    [Fintype p] [DecidableEq n] (D : Matrix m n ℝ) (x : EuclideanSpace ℝ (n × p)) :
    x ∈ (LinearMap.ker (gramLeftEuc (p := p) D))ᗮ ↔
      ∀ j : p, (WithLp.toLp 2 ((fromEuc x).col j) : EuclideanSpace ℝ n) ∈
        (LinearMap.ker D.toEuclideanLin)ᗮ := by
  classical
  constructor
  · intro hx j v hv
    let U : Matrix n p ℝ := Matrix.of fun i l ↦ if l = j then v.ofLp i else 0
    have hUker : toEuc U ∈ LinearMap.ker (gramLeftEuc (p := p) D) := by
      rw [mem_ker_gramLeftEuc_iff, fromEuc_toEuc]
      ext r l
      by_cases hl : l = j
      · subst hl
        have hDv := congr_fun (congrArg WithLp.ofLp (LinearMap.mem_ker.mp hv)) r
        simpa [U, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hDv
      · simp [U, hl, Matrix.mul_apply]
    have h0 := (Submodule.mem_orthogonal _ _).mp hx (toEuc U) hUker
    rw [← toEuc_fromEuc x, inner_toEuc, frobenius_real_inner_eq_sum_mul, Finset.sum_comm,
      Finset.sum_eq_single j] at h0
    · rw [PiLp.inner_apply]
      simpa [U, RCLike.inner_apply, mul_comm, Matrix.col_apply] using h0
    · intro l _ hl; simp [U, hl]
    · exact fun h ↦ (h (Finset.mem_univ j)).elim
  · intro hcol u hu
    rw [mem_ker_gramLeftEuc_iff] at hu
    rw [← toEuc_fromEuc u, ← toEuc_fromEuc x, inner_toEuc, frobenius_real_inner_eq_sum_mul,
      Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hUj : (WithLp.toLp 2 ((fromEuc u).col j) : EuclideanSpace ℝ n) ∈
        LinearMap.ker D.toEuclideanLin := by
      rw [LinearMap.mem_ker]; ext r
      have hr := congr_fun (congr_fun hu r) j
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hr
    have h0 := (Submodule.mem_orthogonal _ _).mp (hcol j) _ hUj
    rw [PiLp.inner_apply] at h0
    simpa [RCLike.inner_apply, mul_comm, Matrix.col_apply] using h0

/-- Sharp spectral lower bound for the left-Gram BB2 step size:
$(2 \|D\|_{2 \to 2}^2)^{-1} \le \alpha^{\mathrm{BB2}}(S, 2 (D^\top D) S)$ whenever
$\langle S, (D^\top D) S \rangle_F > 0$. -/
theorem inv_two_opNorm_sq_le_bb2Stepsize_gram_mul {m n p : Type*} [Fintype m] [Fintype n]
    [Fintype p] [DecidableEq n] {D : Matrix m n ℝ} {S : Matrix n p ℝ}
    (hpos : 0 < ⟪S, (Dᵀ * D) * S⟫_ℝ) :
    1 / (2 * ‖D.toEuclideanLin.toContinuousLinearMap‖ ^ 2) ≤
      bb2Stepsize S ((2 : ℝ) • ((Dᵀ * D) * S)) := by
  have hD_ne : D ≠ 0 := fun h0 ↦ by simp [h0] at hpos
  have hD_pos : 0 < ‖D.toEuclideanLin.toContinuousLinearMap‖ := by
    rw [norm_pos_iff]; intro h0
    exact hD_ne (toEuclideanLin.injective (LinearMap.ext fun x ↦ by
      simpa using congr_arg (fun f : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m ↦ f x) h0))
  have hL : 0 < 2 * ‖D.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by positivity
  have h2pos : 0 < ⟪toEuc S, gramLeftEuc (p := p) D (toEuc S)⟫_ℝ := by
    rw [gramLeftEuc_toEuc, inner_toEuc, frobenius_real_inner_smul_right]; linarith
  rw [← bb2Stepsize_toEuc, ← gramLeftEuc_toEuc]
  exact inv_le_bb2Stepsize_of_isSymmetric (T := gramLeftEuc (p := p) D)
    (gramLeftEuc_isSymmetric D)
    (fun x ↦ by rw [inner_gramLeftEuc_eq]; positivity) hL
    (fun x ↦ by
      rw [inner_gramLeftEuc_eq, ← norm_fromEuc x]
      have hmul := pow_le_pow_left₀ (norm_nonneg _)
        (frobenius_norm_mul_le_opNorm_mul D (fromEuc x)) 2
      rw [mul_pow] at hmul; linarith) h2pos

/-- Ordering $\alpha^{\mathrm{BB2}}(S, 2 (D^\top D) S) \le \alpha^{\mathrm{BB1}}(S, 2 (D^\top D) S)$
whenever $\langle S, (D^\top D) S \rangle_F > 0$. -/
theorem bb2Stepsize_gram_mul_le_bb1Stepsize {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {D : Matrix m n ℝ} {S : Matrix n p ℝ} (hpos : 0 < ⟪S, (Dᵀ * D) * S⟫_ℝ) :
    bb2Stepsize S ((2 : ℝ) • ((Dᵀ * D) * S)) ≤ bb1Stepsize S ((2 : ℝ) • ((Dᵀ * D) * S)) :=
  bb2Stepsize_le_bb1Stepsize (by rw [frobenius_real_inner_smul_right]; linarith)

/-- **Unconditional upper bound for `bb2Stepsize`**:
$\alpha^{\mathrm{BB2}}(S, 2 (D^\top D) S) \le (2 \sigma_{\min}^+(D)^2)^{-1}$ whenever
$\langle S, (D^\top D) S \rangle_F > 0$ (valid even when $D$ is rank-deficient). -/
theorem bb2Stepsize_gram_mul_le_inv_two_minPosSingularValue_sq {m n p : Type*} [Fintype m]
    [Fintype n] [Fintype p] [DecidableEq n] {D : Matrix m n ℝ} {S : Matrix n p ℝ}
    (hpos : 0 < ⟪S, (Dᵀ * D) * S⟫_ℝ) :
    bb2Stepsize S ((2 : ℝ) • ((Dᵀ * D) * S)) ≤ 1 / (2 * D.minPosSingularValue ^ 2) := by
  have hD_ne : D ≠ 0 := fun h0 ↦ by simp [h0] at hpos
  have hσ_pos : 0 < D.minPosSingularValue := minPosSingularValue_pos_iff.mpr hD_ne
  have hμ : 0 < 2 * D.minPosSingularValue ^ 2 := by positivity
  have h2pos : 0 < ⟪toEuc S, gramLeftEuc (p := p) D (toEuc S)⟫_ℝ := by
    rw [gramLeftEuc_toEuc, inner_toEuc, frobenius_real_inner_smul_right]; linarith
  rw [← bb2Stepsize_toEuc, ← gramLeftEuc_toEuc]
  refine bb2Stepsize_le_inv_of_isSymmetric (T := gramLeftEuc (p := p) D)
    (gramLeftEuc_isSymmetric D) hμ (fun x hx ↦ ?_) h2pos
  have hcol := (mem_orthogonal_ker_gramLeftEuc_iff D x).mp hx
  rw [inner_gramLeftEuc_eq, ← norm_fromEuc x,
    frobenius_norm_sq_eq_sum_col (D * fromEuc x), frobenius_norm_sq_eq_sum_col (fromEuc x),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hDXj : (WithLp.toLp 2 ((D * fromEuc x).col j) : EuclideanSpace ℝ m) =
      D.toEuclideanLin (WithLp.toLp 2 ((fromEuc x).col j)) := by
    ext i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hDXj]
  linarith [D.sq_minPosSingularValue_mul_norm_sq_le_of_mem_orthogonal_ker (hcol j)]

/-- **Guarded upper bound for `bb1Stepsize`**:
$\alpha^{\mathrm{BB1}}(S, 2 (D^\top D) S) \le (2 \sigma_{\min}^+(D)^2)^{-1}$ whenever
$\langle S, (D^\top D) S \rangle_F > 0$ and every column of $S$ lies in $(\ker D)^\perp$. -/
theorem bb1Stepsize_gram_mul_le_inv_two_minPosSingularValue_sq_of_mem_orthogonal_ker
    {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] [DecidableEq n]
    {D : Matrix m n ℝ} {S : Matrix n p ℝ} (hpos : 0 < ⟪S, (Dᵀ * D) * S⟫_ℝ)
    (horth : ∀ j : p, (WithLp.toLp 2 (S.col j) : EuclideanSpace ℝ n) ∈
      (LinearMap.ker D.toEuclideanLin)ᗮ) :
    bb1Stepsize S ((2 : ℝ) • ((Dᵀ * D) * S)) ≤ 1 / (2 * D.minPosSingularValue ^ 2) := by
  have hD_ne : D ≠ 0 := fun h0 ↦ by simp [h0] at hpos
  have hσ_pos : 0 < D.minPosSingularValue := minPosSingularValue_pos_iff.mpr hD_ne
  have hμ : 0 < 2 * D.minPosSingularValue ^ 2 := by positivity
  have h2pos : 0 < ⟪toEuc S, gramLeftEuc (p := p) D (toEuc S)⟫_ℝ := by
    rw [gramLeftEuc_toEuc, inner_toEuc, frobenius_real_inner_smul_right]; linarith
  rw [← bb1Stepsize_toEuc, ← gramLeftEuc_toEuc]
  refine bb1Stepsize_le_inv_of_mem_orthogonal_ker (T := gramLeftEuc (p := p) D) hμ
    (fun x hx ↦ ?_) ((mem_orthogonal_ker_gramLeftEuc_iff D (toEuc S)).mpr (by
      simpa [fromEuc_toEuc] using horth)) h2pos
  have hcol := (mem_orthogonal_ker_gramLeftEuc_iff D x).mp hx
  rw [inner_gramLeftEuc_eq, ← norm_fromEuc x,
    frobenius_norm_sq_eq_sum_col (D * fromEuc x), frobenius_norm_sq_eq_sum_col (fromEuc x),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hDXj : (WithLp.toLp 2 ((D * fromEuc x).col j) : EuclideanSpace ℝ m) =
      D.toEuclideanLin (WithLp.toLp 2 ((fromEuc x).col j)) := by
    ext i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hDXj]
  linarith [D.sq_minPosSingularValue_mul_norm_sq_le_of_mem_orthogonal_ker (hcol j)]

/-- Full-column-rank specialization: when $0 < \sigma_{\min}(D)$ and $S \ne 0$, one has
$\alpha^{\mathrm{BB1}}(S, 2 (D^\top D) S) \le (2 \sigma_{\min}(D)^2)^{-1}$. -/
theorem bb1Stepsize_gram_mul_le_inv_two_minSingularValue_sq {m n p : Type*} [Fintype m]
    [Fintype n] [Fintype p] [DecidableEq n] {D : Matrix m n ℝ} {S : Matrix n p ℝ}
    (hmin : 0 < D.minSingularValue) (hS : S ≠ 0) :
    bb1Stepsize S ((2 : ℝ) • ((Dᵀ * D) * S)) ≤ 1 / (2 * D.minSingularValue ^ 2) := by
  have hinj : Function.Injective D.toEuclideanLin := (minSingularValue_pos_iff D).mp hmin |>.2
  have hker : LinearMap.ker D.toEuclideanLin = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hDS : D * S ≠ 0 := by
    intro h0; refine hS ?_; ext i j
    have hcol : D.toEuclideanLin (WithLp.toLp 2 (S.col j)) = 0 := by
      ext r; have := congr_fun (congr_fun h0 r) j
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
    have := congr_fun (congrArg WithLp.ofLp (hinj (hcol.trans (map_zero _).symm))) i
    simpa using this
  have hpos : 0 < ⟪S, (Dᵀ * D) * S⟫_ℝ := by
    have h2 := inner_gramLeftEuc_eq D (toEuc S)
    rw [gramLeftEuc_toEuc, fromEuc_toEuc, inner_toEuc, frobenius_real_inner_smul_right] at h2
    have hsq : 0 < ‖D * S‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hDS)
    linarith
  rw [← minPosSingularValue_eq_minSingularValue_of_injective hinj]
  exact bb1Stepsize_gram_mul_le_inv_two_minPosSingularValue_sq_of_mem_orthogonal_ker hpos
    fun j ↦ by rw [hker, Submodule.bot_orthogonal_eq_top]; exact Submodule.mem_top

private lemma bb1Stepsize_mul_gram_eq_transpose {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (T : Matrix m n ℝ) (X : Matrix n p ℝ) :
    bb1Stepsize T ((2 : ℝ) • (T * (X * Xᵀ))) =
      bb1Stepsize Tᵀ ((2 : ℝ) • ((Xᵀᵀ * Xᵀ) * Tᵀ)) := by
  rw [bb1Stepsize_def, bb1Stepsize_def, ← frobenius_inner_transpose T T,
    ← frobenius_inner_transpose T ((2 : ℝ) • (T * (X * Xᵀ)))]
  simp [Matrix.transpose_smul, Matrix.transpose_mul]

private lemma bb2Stepsize_mul_gram_eq_transpose {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (T : Matrix m n ℝ) (X : Matrix n p ℝ) :
    bb2Stepsize T ((2 : ℝ) • (T * (X * Xᵀ))) =
      bb2Stepsize Tᵀ ((2 : ℝ) • ((Xᵀᵀ * Xᵀ) * Tᵀ)) := by
  rw [bb2Stepsize_def, bb2Stepsize_def,
    ← frobenius_inner_transpose T ((2 : ℝ) • (T * (X * Xᵀ))),
    ← frobenius_inner_transpose ((2 : ℝ) • (T * (X * Xᵀ))) ((2 : ℝ) • (T * (X * Xᵀ)))]
  simp [Matrix.transpose_smul, Matrix.transpose_mul]

/-- Sharp spectral lower bound for the right-Gram BB2 step size:
$(2 \|X\|_{2 \to 2}^2)^{-1} \le \alpha^{\mathrm{BB2}}(T, 2 T (X X^\top))$ whenever
$\langle T, T (X X^\top) \rangle_F > 0$. -/
theorem inv_two_opNorm_sq_le_bb2Stepsize_mul_gram {m n p : Type*} [Fintype m] [Fintype n]
    [Fintype p] [DecidableEq p] {T : Matrix m n ℝ} {X : Matrix n p ℝ}
    (hpos : 0 < ⟪T, T * (X * Xᵀ)⟫_ℝ) :
    1 / (2 * ‖X.toEuclideanLin.toContinuousLinearMap‖ ^ 2) ≤
      bb2Stepsize T ((2 : ℝ) • (T * (X * Xᵀ))) := by
  classical
  have htr : 0 < ⟪Tᵀ, (Xᵀᵀ * Xᵀ) * Tᵀ⟫_ℝ := by
    rw [← frobenius_inner_transpose T (T * (X * Xᵀ))] at hpos
    simpa [Matrix.transpose_mul] using hpos
  rw [bb2Stepsize_mul_gram_eq_transpose, ← norm_toContinuousLinearMap_toEuclideanLin_transpose X]
  exact inv_two_opNorm_sq_le_bb2Stepsize_gram_mul htr

/-- Ordering $\alpha^{\mathrm{BB2}}(T, 2 T (X X^\top)) \le \alpha^{\mathrm{BB1}}(T, 2 T (X X^\top))$
whenever $\langle T, T (X X^\top) \rangle_F > 0$. -/
theorem bb2Stepsize_mul_gram_le_bb1Stepsize {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {T : Matrix m n ℝ} {X : Matrix n p ℝ} (hpos : 0 < ⟪T, T * (X * Xᵀ)⟫_ℝ) :
    bb2Stepsize T ((2 : ℝ) • (T * (X * Xᵀ))) ≤ bb1Stepsize T ((2 : ℝ) • (T * (X * Xᵀ))) :=
  bb2Stepsize_le_bb1Stepsize (by rw [frobenius_real_inner_smul_right]; linarith)

/-- Unconditional upper bound for the right-Gram BB2 step size:
$\alpha^{\mathrm{BB2}}(T, 2 T (X X^\top)) \le (2 \sigma_{\min}^+(X)^2)^{-1}$ whenever
$\langle T, T (X X^\top) \rangle_F > 0$. -/
theorem bb2Stepsize_mul_gram_le_inv_two_minPosSingularValue_sq {m n p : Type*} [Fintype m]
    [Fintype n] [Fintype p] [DecidableEq p] {T : Matrix m n ℝ} {X : Matrix n p ℝ}
    (hpos : 0 < ⟪T, T * (X * Xᵀ)⟫_ℝ) :
    bb2Stepsize T ((2 : ℝ) • (T * (X * Xᵀ))) ≤ 1 / (2 * X.minPosSingularValue ^ 2) := by
  classical
  have htr : 0 < ⟪Tᵀ, (Xᵀᵀ * Xᵀ) * Tᵀ⟫_ℝ := by
    rw [← frobenius_inner_transpose T (T * (X * Xᵀ))] at hpos
    simpa [Matrix.transpose_mul] using hpos
  rw [bb2Stepsize_mul_gram_eq_transpose, ← minPosSingularValue_transpose X]
  exact bb2Stepsize_gram_mul_le_inv_two_minPosSingularValue_sq htr

/-- Guarded upper bound for the right-Gram BB1 step size:
$\alpha^{\mathrm{BB1}}(T, 2 T (X X^\top)) \le (2 \sigma_{\min}^+(X)^2)^{-1}$ whenever
$\langle T, T (X X^\top) \rangle_F > 0$ and every row of $T$ lies in $(\ker X^\top)^\perp$. -/
theorem bb1Stepsize_mul_gram_le_inv_two_minPosSingularValue_sq_of_mem_orthogonal_ker
    {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
    {T : Matrix m n ℝ} {X : Matrix n p ℝ} (hpos : 0 < ⟪T, T * (X * Xᵀ)⟫_ℝ)
    (horth : ∀ i : m, (WithLp.toLp 2 (T.row i) : EuclideanSpace ℝ n) ∈
      (LinearMap.ker Xᵀ.toEuclideanLin)ᗮ) :
    bb1Stepsize T ((2 : ℝ) • (T * (X * Xᵀ))) ≤ 1 / (2 * X.minPosSingularValue ^ 2) := by
  have htr : 0 < ⟪Tᵀ, (Xᵀᵀ * Xᵀ) * Tᵀ⟫_ℝ := by
    rw [← frobenius_inner_transpose T (T * (X * Xᵀ))] at hpos
    simpa [Matrix.transpose_mul] using hpos
  rw [bb1Stepsize_mul_gram_eq_transpose, ← minPosSingularValue_transpose X]
  exact bb1Stepsize_gram_mul_le_inv_two_minPosSingularValue_sq_of_mem_orthogonal_ker htr
    fun i ↦ horth i

/-- **Unboundedness of matrix `bb1Stepsize` without kernel-orthogonality**: whenever $D$ has a
nonzero kernel vector $u$ and a vector $v$ with $D v \ne 0$, for any real bound $M$ there exists a
matrix $S$ with $\langle S, (D^\top D) S \rangle_F > 0$ and
$M < \alpha^{\mathrm{BB1}}(S, 2 (D^\top D) S)$. -/
theorem exists_gt_bb1Stepsize_gram_mul_of_mem_ker {m n p : Type*} [Fintype m] [Fintype n]
    [Fintype p] [DecidableEq n] [Nonempty p] {D : Matrix m n ℝ}
    {u v : EuclideanSpace ℝ n} (hu_ker : u ∈ LinearMap.ker D.toEuclideanLin) (hu_ne : u ≠ 0)
    (hv_ne : D.toEuclideanLin v ≠ 0) (M : ℝ) :
    ∃ S : Matrix n p ℝ,
      0 < ⟪S, (Dᵀ * D) * S⟫_ℝ ∧ M < bb1Stepsize S ((2 : ℝ) • ((Dᵀ * D) * S)) := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty p›
  let U : Matrix n p ℝ := Matrix.of fun i j ↦ if j = j₀ then u.ofLp i else 0
  let V : Matrix n p ℝ := Matrix.of fun i j ↦ if j = j₀ then v.ofLp i else 0
  have hU_ker : toEuc U ∈ LinearMap.ker (gramLeftEuc (p := p) D) := by
    rw [mem_ker_gramLeftEuc_iff, fromEuc_toEuc]
    ext r j
    by_cases hj : j = j₀
    · subst hj
      have hDu := congr_fun (congrArg WithLp.ofLp (LinearMap.mem_ker.mp hu_ker)) r
      simpa [U, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hDu
    · simp [U, hj, Matrix.mul_apply]
  have hU_ne : toEuc U ≠ 0 := by
    intro h0; apply hu_ne; ext i
    have h1 : U = 0 := by
      have := congrArg fromEuc h0
      rwa [fromEuc_toEuc] at this
    simpa [U] using congr_fun (congr_fun h1 i) j₀
  have hV_pos : 0 < ⟪toEuc V, gramLeftEuc D (toEuc V)⟫_ℝ := by
    rw [inner_gramLeftEuc_eq, fromEuc_toEuc]
    have hDV : D * V ≠ 0 := by
      intro h0; apply hv_ne; ext r
      have hr := congr_fun (congr_fun h0 r) j₀
      simpa [V, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hr
    exact mul_pos zero_lt_two (sq_pos_of_pos (norm_pos_iff.mpr hDV))
  obtain ⟨t, ht_pos, ht_gt⟩ :=
    exists_gt_bb1Stepsize_of_mem_ker (gramLeftEuc_isSymmetric (p := p) D) hU_ker hU_ne hV_pos M
  have hlin : t • toEuc U + toEuc V = toEuc (t • U + V) := by ext ⟨i, j⟩; rfl
  rw [hlin, gramLeftEuc_toEuc, inner_toEuc] at ht_pos
  rw [hlin, gramLeftEuc_toEuc, bb1Stepsize_toEuc] at ht_gt
  refine ⟨t • U + V, ?_, ht_gt⟩
  rw [frobenius_real_inner_smul_right] at ht_pos
  linarith

/-- Concrete $2 \times 2$ sharpness counterexample: for $D = \mathrm{diag}(1, 0)$ and
$S = \begin{psmallmatrix} 1 & 0 \\ 1 & 0 \end{psmallmatrix}$, one has
$\langle S, (D^\top D) S \rangle_F = 1 > 0$,
$\alpha^{\mathrm{BB2}} = \frac{1}{2} = (2 \sigma_{\min}^+(D)^2)^{-1} < 1 = \alpha^{\mathrm{BB1}}$,
refuting both $\alpha^{\mathrm{BB1}} \le \alpha^{\mathrm{BB2}}$ and the unguarded bound
$\alpha^{\mathrm{BB1}} \le (2 \sigma_{\min}^+(D)^2)^{-1}$. -/
theorem exists_bb1Stepsize_gram_mul_gt_inv_two_minPosSingularValue_sq_fin2 :
    ∃ (D S : Matrix (Fin 2) (Fin 2) ℝ),
      0 < ⟪S, (Dᵀ * D) * S⟫_ℝ ∧
      bb2Stepsize S ((2 : ℝ) • ((Dᵀ * D) * S)) < bb1Stepsize S ((2 : ℝ) • ((Dᵀ * D) * S)) ∧
      1 / (2 * D.minPosSingularValue ^ 2) < bb1Stepsize S ((2 : ℝ) • ((Dᵀ * D) * S)) := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun | 0, 0 => 1 | _, _ => 0
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun | 0, 0 => 1 | 1, 0 => 1 | _, _ => 0
  have hDtD : Dᵀ * D = D := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
  have hDtDS : (Dᵀ * D) * S = D := by
    rw [hDtD]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [D, S, Matrix.mul_apply, Fin.sum_univ_two]
  have hSS : ⟪S, S⟫_ℝ = 2 := by
    rw [frobenius_real_inner_eq_sum_mul]; simp [S, Fin.sum_univ_two]; norm_num
  have hSD : ⟪S, D⟫_ℝ = 1 := by
    rw [frobenius_real_inner_eq_sum_mul]; simp [S, D, Fin.sum_univ_two]
  have hDD : ⟪D, D⟫_ℝ = 1 := by
    rw [frobenius_real_inner_eq_sum_mul]; simp [D, Fin.sum_univ_two]
  have hbb1 : bb1Stepsize S ((2 : ℝ) • ((Dᵀ * D) * S)) = 1 := by
    rw [bb1Stepsize_def, hDtDS, frobenius_real_inner_smul_right, hSS, hSD]; norm_num
  have hbb2 : bb2Stepsize S ((2 : ℝ) • ((Dᵀ * D) * S)) = 1 / 2 := by
    rw [bb2Stepsize_def, hDtDS, frobenius_real_inner_smul_right, frobenius_real_inner_smul_left,
      frobenius_real_inner_smul_right, hSD, hDD]; norm_num
  have hpos : 0 < ⟪S, (Dᵀ * D) * S⟫_ℝ := by rw [hDtDS, hSD]; exact zero_lt_one
  have hσ_le : D.minPosSingularValue ≤ 1 := by
    have hD_le : ‖D.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [one_mul]
      have hsq : ‖D.toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
          Fin.sum_univ_two]
        have h0 : (D.toEuclideanLin x).ofLp 0 = x.ofLp 0 := by
          simp [D, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        have h1 : (D.toEuclideanLin x).ofLp 1 = 0 := by
          simp [D, Matrix.mulVec, dotProduct]
        rw [h0, h1]
        nlinarith [sq_nonneg (x.ofLp 1)]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    calc D.minPosSingularValue
        ≤ ‖D.toEuclideanLin.toContinuousLinearMap‖ := by
          rw [norm_toContinuousLinearMap_toEuclideanLin_eq_singularValues_zero,
            minPosSingularValue_def]
          exact D.toEuclideanLin.singularValues_antitone (Nat.zero_le _)
      _ ≤ 1 := hD_le
  have hσ_ge : 1 ≤ D.minPosSingularValue := by
    have hrank : D.rank = 1 := by
      have hrange : LinearMap.range D.toEuclideanLin =
          Submodule.span ℝ {(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))} := by
        apply le_antisymm
        · rintro _ ⟨x, rfl⟩
          rw [Submodule.mem_span_singleton]
          refine ⟨x.ofLp 0, ?_⟩
          ext i; fin_cases i <;> simp [D, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · rw [Submodule.span_singleton_le_iff_mem]
          refine ⟨EuclideanSpace.single (0 : Fin 2) (1 : ℝ), ?_⟩
          ext i; fin_cases i <;> simp [D, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [D.rank_eq_finrank_range_toEuclideanLin, hrange, finrank_span_singleton (by simp)]
    rw [minPosSingularValue_def, hrank, Nat.sub_self,
      ← norm_toContinuousLinearMap_toEuclideanLin_eq_singularValues_zero]
    have hunit : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp
    have hle := D.toEuclideanLin.toContinuousLinearMap.le_opNorm
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have himg : D.toEuclideanLin.toContinuousLinearMap
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      ext i; fin_cases i <;> simp [D, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [himg, hunit, mul_one] at hle
    exact hle
  have hσ_eq : D.minPosSingularValue = 1 := le_antisymm hσ_le hσ_ge
  refine ⟨D, S, hpos, ?_, ?_⟩
  · rw [hbb2, hbb1]; norm_num
  · rw [hσ_eq, hbb1]; norm_num

end MatrixBarzilaiBorwein

end Matrix
