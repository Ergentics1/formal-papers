module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Matrix.CovariancePseudoInverse
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.SampleSecondMoment

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Multivariate Matrix Regression, Constrained Ridge, and Non-Asymptotic Generalization

Finite-dimensional multivariate linear regression for `K : Matrix m n ℝ` (`EuclideanSpace ℝ n →
EuclideanSpace ℝ m`): Frobenius/`ℓ²` operator-norm bounds; empirical & population moments
(`TauCeti.sampleSecondMoment`) with trace expansions; convexity, strict convexity, constrained
Ridge existence/uniqueness, and variational optimality; normal equations, minimal-norm
Moore–Penrose solutions (`Matrix.covariancePseudoInverse` / `LinearMap.moorePenroseInverse`), and
Ridge closed form; Gram coercivity, perturbation stability, first-order error bounds, and
witnesses; dimension-free `O(M^{-1/2})` concentration under pairwise independence, unconditional
uniform generalization gap `(Ry + B * Rx)² / √M`, sharp `O(M^{-1/2})` (`L¹`) / `O(M⁻¹)` (`L²`)
estimation rates, and `O(M⁻¹)` consistency in probability.

## Main declarations
- Moments & risk: `Matrix.frobenius_norm_sq_eq_sum_sq`,
  `Matrix.norm_toEuclideanLin_clm_le_frobenius`, `Matrix.norm_toEuclideanCLM_le_frobeniusNorm`,
  `Matrix.empGram`, `Matrix.empCross`, `Matrix.empEnergy`, `Matrix.empiricalMatrixRisk`,
  `Matrix.empiricalMatrixRidgeObj`, `Matrix.empiricalMatrixRisk_eq_trace`.
- Convexity, Ridge & normal equations: `Matrix.convexOn_empiricalMatrixRisk`,
  `Matrix.strictConvexOn_empiricalMatrixRidgeObj`,
  `Matrix.existsUnique_isMinOn_empiricalMatrixRidgeObj`,
  `Matrix.isMinOn_empiricalMatrixRidgeObj_iff_variational`, `Matrix.moorePenroseLeastSquares`,
  `Matrix.moorePenroseLeastSquares_minimal_norm`, `Matrix.ridgeLeastSquares`,
  `Matrix.isMinOn_empiricalMatrixRidgeObj_univ_iff_eq_ridgeLeastSquares`.
- Coercivity & witnesses: `Matrix.IsGramCoercive`, `Matrix.isGramCoercive_one`,
  `Matrix.norm_sub_le_of_variational_of_isGramCoercive`, `Matrix.singularDiagTwo`,
  `Matrix.not_isGramCoercive_singularDiagTwo`, `Matrix.singularDiagTwo_nonidentifiable`.
- Population, concentration & estimation: `ProbabilityTheory.popGram`,
  `ProbabilityTheory.popCross`, `ProbabilityTheory.popEnergy`, `ProbabilityTheory.popMatrixRisk`,
  `ProbabilityTheory.popMatrixRisk_eq_trace`, `ProbabilityTheory.integral_frobenius_empGram_sub_le`,
  `ProbabilityTheory.integral_frobenius_empCross_sub_le`,
  `ProbabilityTheory.integral_empEnergy_sub_le`, `ProbabilityTheory.unifRiskGapBound`,
  `ProbabilityTheory.abs_empiricalMatrixRisk_sub_popMatrixRisk_le`,
  `ProbabilityTheory.integral_unifRiskGapBound_le`,
  `ProbabilityTheory.integral_norm_sub_sq_le_of_uniform_gap`,
  `ProbabilityTheory.integral_norm_sub_le_of_empirical_coercive`,
  `ProbabilityTheory.integral_norm_sub_sq_le_of_empirical_coercive`,
  `ProbabilityTheory.measure_ge_norm_sub_le_of_pop_coercive`,
  `ProbabilityTheory.tendsto_measure_norm_sub_zero`.
-/

@[expose] public section

open Filter Finset MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace Topology ENNReal

namespace Matrix

/-! ### Frobenius Geometry & Empirical Moments -/
section GeomAndMoments
variable {m n : Type*} [Fintype m] [Fintype n]
/-- Squared Frobenius norm of a real matrix as sum of squared entries. -/
theorem frobenius_norm_sq_eq_sum_sq (A : Matrix m n ℝ) : ‖A‖ ^ 2 = ∑ i, ∑ j, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]; simp_rw [sq]

private lemma frob_inner_eq_tr (A B : Matrix m n ℝ) : ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  simpa [conjTranspose_eq_transpose_of_trivial] using frobenius_inner_eq_trace_conjTranspose_mul A B

private lemma frob_smul_l (r : ℝ) (A B : Matrix m n ℝ) : ⟪r • A, B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [frobenius_inner_smul_left, conj_trivial]

private lemma frob_smul_r (r : ℝ) (A B : Matrix m n ℝ) : ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, frob_smul_l, real_inner_comm]

private lemma frob_inner_mul {G : Matrix n n ℝ} (hG : G.IsHermitian) (A B : Matrix m n ℝ) :
    ⟪A * G, B⟫_ℝ = (B * G * Aᵀ).trace := by
  have hGt : Gᵀ = G := by simpa [conjTranspose_eq_transpose_of_trivial] using hG.eq
  rw [frob_inner_eq_tr, transpose_mul, hGt, Matrix.mul_assoc, trace_mul_comm G, Matrix.mul_assoc,
    trace_mul_comm Aᵀ]

/-- `‖A.toEuclideanLin x‖ ≤ ‖A‖_F * ‖x‖` for every `x : EuclideanSpace ℝ n`. -/
theorem norm_toEuclideanLin_le_frobenius_mul [DecidableEq n] (A : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) : ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, frobenius_norm_sq_eq_sum_sq, EuclideanSpace.norm_sq_eq,
    sum_mul]; refine sum_le_sum fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, show (A.toEuclideanLin x) i = ∑ j, A i j * x j by
    simp [toLpLin_apply, mulVec, dotProduct]]
  simpa [Real.norm_eq_abs, sq_abs] using sum_mul_sq_le_sq_mul_sq univ (fun j ↦ A i j) (fun j ↦ x j)

/-- Euclidean `ℓ²` operator norm of a rectangular real matrix is at most its Frobenius norm. -/
theorem norm_toEuclideanLin_clm_le_frobenius [DecidableEq n] (A : Matrix m n ℝ) :
    ‖(toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans LinearMap.toContinuousLinearMap A‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ by
    simpa using norm_toEuclideanLin_le_frobenius_mul A x

/-- For square real matrices, `‖A.toEuclideanCLM‖ ≤ ‖A‖_F`. -/
theorem norm_toEuclideanCLM_le_frobeniusNorm [DecidableEq n] (A : Matrix n n ℝ) :
    ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ by
    rw [← ContinuousLinearMap.coe_coe, coe_toEuclideanCLM_eq_toEuclideanLin]
    exact norm_toEuclideanLin_le_frobenius_mul A x

private lemma frobenius_norm_vecMulVec (y : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    ‖vecMulVec (fun i ↦ y i) (fun j ↦ x j)‖ = ‖y‖ * ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [frobenius_norm_sq_eq_sum_sq, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    sum_mul]; exact sum_congr rfl fun i _ ↦ by
    rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by
      simp only [vecMulVec_apply, Real.norm_eq_abs, sq_abs]; ring

private lemma trace_quad_add {G : Matrix n n ℝ} (hG : G.IsHermitian) (C K Δ : Matrix m n ℝ) :
    (-2 * ((K + Δ)ᵀ * C).trace + ((K + Δ) * G * (K + Δ)ᵀ).trace) =
      (-2 * (Kᵀ * C).trace + (K * G * Kᵀ).trace) + 2 * ⟪K * G - C, Δ⟫_ℝ + (Δ * G * Δᵀ).trace := by
  have hGt : Gᵀ = G := by simpa [conjTranspose_eq_transpose_of_trivial] using hG.eq
  have hcross : (K * G * Δᵀ).trace = (Δ * G * Kᵀ).trace :=
    (trace_transpose _).symm.trans (by simp [transpose_mul, hGt, Matrix.mul_assoc])
  have hC : (Cᵀ * Δ).trace = (Δᵀ * C).trace :=
    (trace_transpose _).symm.trans (by simp [transpose_mul])
  rw [transpose_add, Matrix.add_mul, trace_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.add_mul, trace_add, trace_add, trace_add, inner_sub_left, frob_inner_mul hG,
    frob_inner_eq_tr, hC, hcross]; ring
end GeomAndMoments

section EmpiricalMoments
variable {m n : Type*} {M : ℕ} (X : Fin M → EuclideanSpace ℝ n) (Y : Fin M → EuclideanSpace ℝ m)
/-- Empirical second-moment (Gram) matrix `M⁻¹ ∑ k, X_k X_kᵀ` (`0` when `M = 0`). -/
noncomputable def empGram : Matrix n n ℝ := TauCeti.sampleSecondMoment fun k i ↦ X k i

lemma empGram_def : empGram X = TauCeti.sampleSecondMoment fun k i ↦ X k i := rfl

@[simp] lemma empGram_apply (i j : n) : empGram X i j = (M : ℝ)⁻¹ * ∑ k, X k i * X k j := by
  simp [empGram, TauCeti.sampleSecondMoment_apply, TauCeti.finiteMean_eq_inv_smul_sum]

@[simp] lemma empGram_zero (X : Fin 0 → EuclideanSpace ℝ n) : empGram X = 0 := by ext i j; simp

theorem isHermitian_empGram : (empGram X).IsHermitian := TauCeti.isHermitian_sampleSecondMoment _

theorem posSemidef_empGram [Finite n] : (empGram X).PosSemidef :=
  TauCeti.posSemidef_sampleSecondMoment _

/-- Empirical cross-covariance matrix `M⁻¹ ∑ k, Y_k X_kᵀ` (`0` when `M = 0`). -/
noncomputable def empCross : Matrix m n ℝ :=
  TauCeti.finiteMean ℝ fun k ↦ vecMulVec (fun i ↦ Y k i) (fun j ↦ X k j)

lemma empCross_def : empCross X Y =
    TauCeti.finiteMean ℝ fun k ↦ vecMulVec (fun i ↦ Y k i) (fun j ↦ X k j) := rfl

@[simp] lemma empCross_apply (i : m) (j : n) :
    empCross X Y i j = (M : ℝ)⁻¹ * ∑ k, Y k i * X k j := by
  simp [empCross, TauCeti.finiteMean_eq_inv_smul_sum, Matrix.sum_apply, vecMulVec_apply]

@[simp] lemma empCross_zero (X : Fin 0 → EuclideanSpace ℝ n) (Y : Fin 0 → EuclideanSpace ℝ m) :
    empCross X Y = 0 := by ext i j; simp

/-- Empirical target energy `M⁻¹ ∑ k, ‖Y_k‖²` (`0` when `M = 0`). -/
noncomputable def empEnergy [Fintype m] : ℝ := (M : ℝ)⁻¹ * ∑ k : Fin M, ‖Y k‖ ^ 2

lemma empEnergy_def [Fintype m] : empEnergy Y = (M : ℝ)⁻¹ * ∑ k : Fin M, ‖Y k‖ ^ 2 := rfl

@[simp] lemma empEnergy_zero [Fintype m] (Y : Fin 0 → EuclideanSpace ℝ m) : empEnergy Y = 0 := by
  simp [empEnergy]

private lemma posDef_add_of_posSemidef_posDef {p : Type*} [Finite p] {A B : Matrix p p ℝ}
    (hA : A.PosSemidef) (hB : B.PosDef) : (A + B).PosDef := by
  have := Fintype.ofFinite p; rw [posDef_iff_dotProduct_mulVec]
  exact ⟨hA.isHermitian.add hB.isHermitian, fun x hx ↦ by
    rw [Matrix.add_mulVec, dotProduct_add]
    exact add_pos_of_nonneg_of_pos (hA.dotProduct_mulVec_nonneg x) (hB.dotProduct_mulVec_pos hx)⟩

/-- Adding `lam • 1` (`lam > 0`) to `empGram X` produces a symmetric positive definite matrix. -/
theorem posDef_empGram_add_smul_one [Finite n] [DecidableEq n] {lam : ℝ} (hlam : 0 < lam) :
    (empGram X + lam • (1 : Matrix n n ℝ)).PosDef :=
  posDef_add_of_posSemidef_posDef (posSemidef_empGram X) (PosDef.one.smul hlam)

/-- Every vector in the kernel of `empGram X` lies in the kernel of `empCross X Y`. -/
theorem empCross_mulVec_eq_zero_of_empGram_mulVec_eq_zero [Fintype n] {v : n → ℝ}
    (hv : empGram X *ᵥ v = 0) : empCross X Y *ᵥ v = 0 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    have hquad : v ⬝ᵥ (empGram X *ᵥ v) = (M : ℝ)⁻¹ * ∑ k : Fin M, (∑ j : n, X k j * v j) ^ 2 := by
      have hL : v ⬝ᵥ (empGram X *ᵥ v) =
          ∑ i : n, ∑ j : n, ∑ k : Fin M, (M : ℝ)⁻¹ * ((X k i * v i) * (X k j * v j)) := by
        simp only [dotProduct, mulVec, empGram_apply, mul_sum, sum_mul]
        exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
      rw [hL, show (∑ i : n, ∑ j : n, ∑ k : Fin M, (M : ℝ)⁻¹ * ((X k i * v i) * (X k j * v j))) =
          ∑ i, ∑ k, ∑ j, (M : ℝ)⁻¹ * ((X k i * v i) * (X k j * v j)) from
        sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm, mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [sq, sum_mul, mul_sum]; refine sum_congr rfl fun i _ ↦ ?_
      rw [mul_sum, mul_sum]
    have hsum0 : ∑ k : Fin M, (∑ j : n, X k j * v j) ^ 2 = 0 :=
      (mul_eq_zero.mp (by rw [← hquad, hv, dotProduct_zero])).resolve_left (inv_ne_zero hMpos.ne')
    have hk0 : ∀ k : Fin M, ∑ j : n, X k j * v j = 0 := fun k ↦
      sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 k (mem_univ k))
    ext i; simp only [mulVec, dotProduct, empCross_apply, Pi.zero_apply]
    calc ∑ j : n, ((M : ℝ)⁻¹ * ∑ k : Fin M, Y k i * X k j) * v j
        = ∑ k : Fin M, (M : ℝ)⁻¹ * (Y k i * ∑ j : n, X k j * v j) := by
          simp_rw [mul_sum, sum_mul]; rw [Finset.sum_comm]
          exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := sum_eq_zero fun k _ ↦ by rw [hk0 k, mul_zero, mul_zero]

/-- Consistency of normal equations: `empCross X Y * (empGram X)⁺ * empGram X = empCross X Y`. -/
theorem empCross_mul_covariancePseudoInverse_mul_empGram [Fintype n] [DecidableEq n] :
    empCross X Y * (empGram X).covariancePseudoInverse * empGram X = empCross X Y := by
  set G := empGram X; set P : Matrix n n ℝ := 1 - G.covariancePseudoInverse * G
  have hGP : G * P = 0 := by
    simp only [P, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc]
    rw [mul_covariancePseudoInverse_mul (posSemidef_empGram X), sub_self]
  have hCP : empCross X Y * P = 0 := by
    ext i j
    have hcol : G *ᵥ (fun l ↦ P l j) = 0 := by
      ext r; simpa [mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun hGP r) j
    simpa [mulVec, dotProduct, Matrix.mul_apply] using
      congrFun (empCross_mulVec_eq_zero_of_empGram_mulVec_eq_zero X Y hcol) i
  exact (sub_eq_zero.mp (by simpa [P, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc] using hCP)
    ).symm

/-- Canonical Moore–Penrose least-squares estimator `empCross X Y * (empGram X)⁺`. -/
noncomputable def moorePenroseLeastSquares [Fintype n] [DecidableEq n] : Matrix m n ℝ :=
  empCross X Y * (empGram X).covariancePseudoInverse

lemma moorePenroseLeastSquares_def [Fintype n] [DecidableEq n] :
    moorePenroseLeastSquares X Y = empCross X Y * (empGram X).covariancePseudoInverse := rfl

/-- The Moore–Penrose estimator bridges directly to `LinearMap.moorePenroseInverse`. -/
theorem toEuclideanLin_moorePenroseLeastSquares [Fintype n] [DecidableEq n] :
    (moorePenroseLeastSquares X Y).toEuclideanLin =
      (empCross X Y).toEuclideanLin ∘ₗ (empGram X).toEuclideanLin.moorePenroseInverse := by
  rw [moorePenroseLeastSquares_def, toLpLin_mul_same,
    toEuclideanLin_covariancePseudoInverse (posSemidef_empGram X)]

/-- Closed-form unconstrained Ridge estimator `empCross X Y * (empGram X + lam • 1)⁻¹`. -/
noncomputable def ridgeLeastSquares [Fintype n] [DecidableEq n] (lam : ℝ) : Matrix m n ℝ :=
  empCross X Y * (empGram X + lam • (1 : Matrix n n ℝ))⁻¹

lemma ridgeLeastSquares_def [Fintype n] [DecidableEq n] (lam : ℝ) :
    ridgeLeastSquares X Y lam = empCross X Y * (empGram X + lam • (1 : Matrix n n ℝ))⁻¹ := rfl
end EmpiricalMoments

/-! ### Empirical Risk, Convexity, Constrained Ridge & Normal Equations -/
section EmpiricalRisk
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {M : ℕ}
  (X : Fin M → EuclideanSpace ℝ n) (Y : Fin M → EuclideanSpace ℝ m)
/-- Empirical quadratic matrix regression risk `M⁻¹ ∑ k, ‖Y_k - K X_k‖²` (`0` when `M = 0`). -/
noncomputable def empiricalMatrixRisk (K : Matrix m n ℝ) : ℝ :=
  (M : ℝ)⁻¹ * ∑ k : Fin M, ‖Y k - K.toEuclideanLin (X k)‖ ^ 2

lemma empiricalMatrixRisk_def (K : Matrix m n ℝ) :
    empiricalMatrixRisk X Y K = (M : ℝ)⁻¹ * ∑ k : Fin M, ‖Y k - K.toEuclideanLin (X k)‖ ^ 2 := rfl

@[simp] lemma empiricalMatrixRisk_zero_samples (X : Fin 0 → EuclideanSpace ℝ n)
    (Y : Fin 0 → EuclideanSpace ℝ m) (K : Matrix m n ℝ) : empiricalMatrixRisk X Y K = 0 := by
  simp [empiricalMatrixRisk]

@[simp] lemma empiricalMatrixRisk_zero : empiricalMatrixRisk X Y 0 = empEnergy Y := by
  simp [empiricalMatrixRisk, empEnergy]

lemma empiricalMatrixRisk_nonneg (K : Matrix m n ℝ) : 0 ≤ empiricalMatrixRisk X Y K :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Frobenius-penalized Ridge regression objective `empiricalMatrixRisk X Y K + lam * ‖K‖²`. -/
noncomputable def empiricalMatrixRidgeObj (lam : ℝ) (K : Matrix m n ℝ) : ℝ :=
  empiricalMatrixRisk X Y K + lam * ‖K‖ ^ 2

lemma empiricalMatrixRidgeObj_def (lam : ℝ) (K : Matrix m n ℝ) :
    empiricalMatrixRidgeObj X Y lam K = empiricalMatrixRisk X Y K + lam * ‖K‖ ^ 2 := rfl

@[simp] lemma empiricalMatrixRidgeObj_zero_lam (K : Matrix m n ℝ) :
    empiricalMatrixRidgeObj X Y 0 K = empiricalMatrixRisk X Y K := by simp [empiricalMatrixRidgeObj]

lemma empiricalMatrixRidgeObj_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (K : Matrix m n ℝ) :
    0 ≤ empiricalMatrixRidgeObj X Y lam K :=
  add_nonneg (empiricalMatrixRisk_nonneg X Y K) (mul_nonneg hlam (sq_nonneg _))

private lemma norm_toEuclideanLin_sq_eq (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖A.toEuclideanLin x‖ ^ 2 = ∑ i, ∑ j, ∑ l, (A i j * A i l) * (x j * x l) := by
  rw [EuclideanSpace.norm_sq_eq]; refine sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, show (A.toEuclideanLin x) i = ∑ j, A i j * x j by
    simp [toLpLin_apply, mulVec, dotProduct], sq, sum_mul]
  exact sum_congr rfl fun _ _ ↦ by rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring

private lemma inner_toEuclideanLin_eq (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) : ⟪y, A.toEuclideanLin x⟫_ℝ = ∑ i, ∑ j, A i j * (y i * x j) := by
  rw [PiLp.inner_apply]; refine sum_congr rfl fun i _ ↦ ?_
  rw [show (A.toEuclideanLin x) i = ∑ j, A i j * x j by simp [toLpLin_apply, mulVec, dotProduct],
    RCLike.inner_apply, conj_trivial, sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring

lemma trace_mul_empGram_mul_transpose_eq (A : Matrix m n ℝ) :
    (A * empGram X * Aᵀ).trace = (M : ℝ)⁻¹ * ∑ k : Fin M, ‖A.toEuclideanLin (X k)‖ ^ 2 := by
  rw [empGram_def, TauCeti.sampleSecondMoment_def, TauCeti.finiteMean_eq_inv_smul_sum,
    Fintype.card_fin, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, Matrix.mul_sum,
    Matrix.sum_mul, trace_sum]; refine congrArg _ (sum_congr rfl fun k _ ↦ ?_)
  rw [norm_toEuclideanLin_sq_eq]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    transpose_apply, vecMulVec_apply, star_trivial, sum_mul]
  exact sum_congr rfl fun _ _ ↦ by
    rw [Finset.sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

omit [DecidableEq n] in
lemma trace_mul_empGram_mul_transpose_nonneg (A : Matrix m n ℝ) :
    0 ≤ (A * empGram X * Aᵀ).trace := by
  classical rw [trace_mul_empGram_mul_transpose_eq]
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sq_nonneg _)

lemma trace_transpose_mul_empCross_eq (K : Matrix m n ℝ) :
    (Kᵀ * empCross X Y).trace = (M : ℝ)⁻¹ * ∑ k : Fin M, ⟪Y k, K.toEuclideanLin (X k)⟫_ℝ := by
  rw [empCross_def, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, Matrix.mul_smul,
    trace_smul, smul_eq_mul, Matrix.mul_sum, trace_sum]; refine congrArg _ (sum_congr rfl fun _ _ ↦
      by rw [← frob_inner_eq_tr, frobenius_real_inner_eq_sum_mul, inner_toEuclideanLin_eq]
         exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by simp only [vecMulVec_apply])

/-- Exact trace/moment expansion of the empirical quadratic risk. -/
theorem empiricalMatrixRisk_eq_trace (K : Matrix m n ℝ) :
    empiricalMatrixRisk X Y K =
      empEnergy Y - 2 * (Kᵀ * empCross X Y).trace + (K * empGram X * Kᵀ).trace := by
  rw [empiricalMatrixRisk_def, empEnergy_def, trace_transpose_mul_empCross_eq,
    trace_mul_empGram_mul_transpose_eq]
  simp_rw [norm_sub_sq_real, sum_add_distrib, sum_sub_distrib, ← mul_sum]; ring

/-- Quadratic perturbation identity for `Matrix.empiricalMatrixRisk`. -/
theorem empiricalMatrixRisk_add (K Δ : Matrix m n ℝ) :
    empiricalMatrixRisk X Y (K + Δ) = empiricalMatrixRisk X Y K +
      2 * ⟪K * empGram X - empCross X Y, Δ⟫_ℝ + (Δ * empGram X * Δᵀ).trace := by
  rw [empiricalMatrixRisk_eq_trace, empiricalMatrixRisk_eq_trace]
  linarith [trace_quad_add (isHermitian_empGram X) (empCross X Y) K Δ]

/-- Quadratic perturbation identity for `Matrix.empiricalMatrixRidgeObj`. -/
theorem empiricalMatrixRidgeObj_add (lam : ℝ) (K Δ : Matrix m n ℝ) :
    empiricalMatrixRidgeObj X Y lam (K + Δ) = empiricalMatrixRidgeObj X Y lam K +
      2 * ⟪K * empGram X + lam • K - empCross X Y, Δ⟫_ℝ +
      (Δ * empGram X * Δᵀ).trace + lam * ‖Δ‖ ^ 2 := by
  rw [empiricalMatrixRidgeObj_def, empiricalMatrixRidgeObj_def, empiricalMatrixRisk_add,
    norm_add_sq_real, show ⟪K * empGram X + lam • K - empCross X Y, Δ⟫_ℝ =
      ⟪K * empGram X - empCross X Y, Δ⟫_ℝ + lam * ⟪K, Δ⟫_ℝ by
        rw [inner_sub_left, inner_add_left, frob_smul_l, inner_sub_left]; ring]; ring

private lemma ridgeObj_add_smul (lam : ℝ) (K Δ : Matrix m n ℝ) (c : ℝ) :
    empiricalMatrixRidgeObj X Y lam (K + c • Δ) = empiricalMatrixRidgeObj X Y lam K +
      2 * c * ⟪K * empGram X + lam • K - empCross X Y, Δ⟫_ℝ +
      c ^ 2 * ((Δ * empGram X * Δᵀ).trace + lam * ‖Δ‖ ^ 2) := by
  rw [empiricalMatrixRidgeObj_add, frob_smul_r, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp only [Matrix.smul_mul, transpose_smul, Matrix.mul_smul, trace_smul, smul_eq_mul]; ring

private lemma ridgeObj_convex_excess (lam : ℝ) {a b : ℝ} (hab : a + b = 1) (A B : Matrix m n ℝ) :
    a * empiricalMatrixRidgeObj X Y lam A + b * empiricalMatrixRidgeObj X Y lam B -
      empiricalMatrixRidgeObj X Y lam (a • A + b • B) =
      a * b * (((A - B) * empGram X * (A - B)ᵀ).trace + lam * ‖A - B‖ ^ 2) := by
  have hb : b = 1 - a := by linarith
  subst hb; set U := a • A + (1 - a) • B
  have h1 := ridgeObj_add_smul X Y lam U (A - B) (1 - a)
  have h2 := ridgeObj_add_smul X Y lam U (A - B) (-a)
  rw [show U + (1 - a) • (A - B) = A by ext i j; simp [U]; ring] at h1
  rw [show U + (-a) • (A - B) = B by ext i j; simp [U]; ring] at h2; rw [h1, h2]; ring

/-- The empirical Ridge objective is convex for every `lam ≥ 0`. -/
theorem convexOn_empiricalMatrixRidgeObj {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (empiricalMatrixRidgeObj X Y lam) :=
  ⟨convex_univ, fun A _ B _ a b ha hb hab ↦ by
    have := ridgeObj_convex_excess X Y lam hab A B
    have : 0 ≤ a * b * (((A - B) * empGram X * (A - B)ᵀ).trace + lam * ‖A - B‖ ^ 2) :=
      mul_nonneg (mul_nonneg ha hb) (add_nonneg (trace_mul_empGram_mul_transpose_nonneg X _)
        (mul_nonneg hlam (sq_nonneg _)))
    simp only [smul_eq_mul]; linarith⟩

/-- The empirical quadratic risk is convex on all of `Matrix m n ℝ`. -/
theorem convexOn_empiricalMatrixRisk : ConvexOn ℝ Set.univ (empiricalMatrixRisk X Y) := by
  simpa [show empiricalMatrixRidgeObj X Y 0 = empiricalMatrixRisk X Y from funext fun _ ↦
    empiricalMatrixRidgeObj_zero_lam X Y _] using convexOn_empiricalMatrixRidgeObj X Y le_rfl

/-- The empirical Ridge objective is strictly convex whenever `0 < lam`. -/
theorem strictConvexOn_empiricalMatrixRidgeObj {lam : ℝ} (hlam : 0 < lam) :
    StrictConvexOn ℝ Set.univ (empiricalMatrixRidgeObj X Y lam) :=
  ⟨convex_univ, fun A _ B _ hne a b ha hb hab ↦ by
    have := ridgeObj_convex_excess X Y lam hab A B
    have : 0 < a * b * (((A - B) * empGram X * (A - B)ᵀ).trace + lam * ‖A - B‖ ^ 2) :=
      mul_pos (mul_pos ha hb) (add_pos_of_nonneg_of_pos
        (trace_mul_empGram_mul_transpose_nonneg X _)
        (mul_pos hlam (sq_pos_of_pos (norm_sub_pos_iff.mpr hne))))
    simp only [smul_eq_mul]; linarith⟩

/-- Continuity of the empirical quadratic matrix risk in the parameter `K`. -/
theorem continuous_empiricalMatrixRisk : Continuous (empiricalMatrixRisk X Y) := by
  refine continuous_const.mul (continuous_finsetSum _ fun k _ ↦ ((continuous_const.sub ?_).norm).pow
    2)
  rw [show (fun K : Matrix m n ℝ ↦ K.toEuclideanLin (X k)) = fun K ↦
      (EuclideanSpace.equiv m ℝ).symm (fun i ↦ ∑ j : n, K i j * X k j) by
    ext K i; simp [toLpLin_apply, mulVec, dotProduct]]
  exact (EuclideanSpace.equiv m ℝ).symm.continuous.comp (continuous_pi fun i ↦
    continuous_finsetSum _ fun j _ ↦ ((continuous_apply j).comp
      (continuous_apply i : Continuous fun K : m → n → ℝ ↦ K i)).mul continuous_const)

/-- Continuity of the empirical Ridge objective in the parameter `K`. -/
theorem continuous_empiricalMatrixRidgeObj (lam : ℝ) :
    Continuous (empiricalMatrixRidgeObj X Y lam) :=
  (continuous_empiricalMatrixRisk X Y).add (continuous_const.mul (continuous_norm.pow 2))

/-- **Existence and uniqueness of constrained Ridge minimizers** on nonempty closed convex `S`. -/
theorem existsUnique_isMinOn_empiricalMatrixRidgeObj {S : Set (Matrix m n ℝ)} (hSne : S.Nonempty)
    (hSclosed : IsClosed S) (hSconv : Convex ℝ S) {lam : ℝ} (hlam : 0 < lam) :
    ∃! K₀, K₀ ∈ S ∧ IsMinOn (empiricalMatrixRidgeObj X Y lam) S K₀ := by
  obtain ⟨K₁, hK₁⟩ := hSne; set J := empiricalMatrixRidgeObj X Y lam; let R := Real.sqrt (J K₁/lam)
  have hJ1 : 0 ≤ J K₁ / lam := div_nonneg (empiricalMatrixRidgeObj_nonneg X Y hlam.le K₁) hlam.le
  have hK₁T : K₁ ∈ S ∩ Metric.closedBall 0 R := ⟨hK₁, by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Real.le_sqrt (norm_nonneg K₁) hJ1).mpr
      ((le_div_iff₀' hlam).mpr (le_add_of_nonneg_left (empiricalMatrixRisk_nonneg X Y K₁)))⟩
  obtain ⟨K₀, hK₀T, hK₀min⟩ := ((isCompact_closedBall (0 : Matrix m n ℝ) R).inter_left
    hSclosed).exists_isMinOn ⟨K₁, hK₁T⟩ (continuous_empiricalMatrixRidgeObj X Y lam).continuousOn
  have hminS : IsMinOn J S K₀ := fun K hK ↦ by
    by_cases hKR : ‖K‖ ≤ R
    · exact hK₀min ⟨hK, by rwa [Metric.mem_closedBall, dist_zero_right]⟩
    · have h := sq_lt_sq' (by linarith [Real.sqrt_nonneg (J K₁ / lam)]) (lt_of_not_ge hKR)
      rw [Real.sq_sqrt hJ1] at h; exact (hK₀min hK₁T).trans (((div_lt_iff₀' hlam).mp h).le.trans
        (le_add_of_nonneg_left (empiricalMatrixRisk_nonneg X Y K)))
  refine ⟨K₀, ⟨hK₀T.1, hminS⟩, fun K ⟨hKS, hKmin⟩ ↦ by_contra fun hne ↦ ?_⟩
  have hlt := (strictConvexOn_empiricalMatrixRidgeObj X Y hlam).2 (Set.mem_univ K) (Set.mem_univ K₀)
    hne (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
  have h1 : J K₀ ≤ J ((2⁻¹ : ℝ) • K + (2⁻¹ : ℝ) • K₀) := hminS (hSconv hKS hK₀T.1
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num))
  have h2 : J K = J K₀ := le_antisymm (hKmin hK₀T.1) (hminS hKS)
  simp only [smul_eq_mul, J] at hlt h1 h2; linarith

/-- **First-order variational optimality characterization** on convex `S` for `lam ≥ 0`. -/
theorem isMinOn_empiricalMatrixRidgeObj_iff_variational {S : Set (Matrix m n ℝ)}
    (hSconv : Convex ℝ S) {lam : ℝ} (hlam : 0 ≤ lam) {K₀ : Matrix m n ℝ} (hK₀ : K₀ ∈ S) :
    IsMinOn (empiricalMatrixRidgeObj X Y lam) S K₀ ↔
      ∀ K ∈ S, 0 ≤ ⟪K₀ * empGram X + lam • K₀ - empCross X Y, K - K₀⟫_ℝ := by
  refine ⟨fun hmin K hK ↦ by_contra fun hneg ↦ ?_, fun hvar K hK ↦ ?_⟩
  · push Not at hneg; set Δ := K - K₀; set g := K₀ * empGram X + lam • K₀ - empCross X Y
    set q := (Δ * empGram X * Δᵀ).trace + lam * ‖Δ‖ ^ 2
    have hq : 0 ≤ q :=
      add_nonneg (trace_mul_empGram_mul_transpose_nonneg X Δ) (mul_nonneg hlam (sq_nonneg _))
    set t := min (1 : ℝ) (-⟪g, Δ⟫_ℝ / (q + 1))
    have htpos : 0 < t := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
    have hmem : K₀ + t • Δ ∈ S := by
      rw [show K₀ + t • Δ = (1 - t) • K₀ + t • K by ext i j; simp [Δ]; ring]
      exact hSconv hK₀ hK (by linarith [min_le_left (1 : ℝ) (-⟪g, Δ⟫_ℝ / (q + 1))]) htpos.le
        (by ring)
    have hle := hmin hmem
    change empiricalMatrixRidgeObj X Y lam K₀ ≤ _ at hle; rw [ridgeObj_add_smul] at hle
    have h2 : 0 ≤ 2 * ⟪g, Δ⟫_ℝ + t * q := nonneg_of_mul_nonneg_right (by nlinarith [hle]) htpos
    have htq : t * q ≤ -⟪g, Δ⟫_ℝ := (mul_le_mul_of_nonneg_right (min_le_right _ _) hq).trans (by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : (0 : ℝ) < q + 1)]; nlinarith)
    linarith
  · change empiricalMatrixRidgeObj X Y lam K₀ ≤ empiricalMatrixRidgeObj X Y lam K
    rw [← add_sub_cancel K₀ K, empiricalMatrixRidgeObj_add]
    linarith [hvar K hK, trace_mul_empGram_mul_transpose_nonneg X (K - K₀),
      mul_nonneg hlam (sq_nonneg ‖K - K₀‖)]

/-- Unconstrained minimizers satisfy `K * (empGram X + lam • 1) = empCross X Y`. -/
theorem isMinOn_empiricalMatrixRidgeObj_univ_iff {lam : ℝ} (hlam : 0 ≤ lam) (K : Matrix m n ℝ) :
    IsMinOn (empiricalMatrixRidgeObj X Y lam) Set.univ K ↔
      K * (empGram X + lam • 1) = empCross X Y := by
  rw [isMinOn_empiricalMatrixRidgeObj_iff_variational X Y convex_univ hlam (Set.mem_univ K)]
  refine ⟨fun h ↦ ?_, fun heq _ _ ↦ ?_⟩
  · set R := K * empGram X + lam • K - empCross X Y; have h0 := h (K - R) (Set.mem_univ _)
    rw [show K - R - K = -R by abel, inner_neg_right, real_inner_self_eq_norm_sq] at h0
    simpa [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] using
      sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg R]))
  · simp [sub_eq_zero.mpr (by simpa [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] using heq)]

/-- Unconstrained least-squares minimizers satisfy `K * empGram X = empCross X Y`. -/
theorem isMinOn_empiricalMatrixRisk_univ_iff (K : Matrix m n ℝ) :
    IsMinOn (empiricalMatrixRisk X Y) Set.univ K ↔ K * empGram X = empCross X Y := by
  simpa [show empiricalMatrixRidgeObj X Y 0 = empiricalMatrixRisk X Y from funext fun _ ↦
    empiricalMatrixRidgeObj_zero_lam X Y _] using
    isMinOn_empiricalMatrixRidgeObj_univ_iff X Y le_rfl K

/-- The Moore–Penrose solution achieves the global minimum of `empiricalMatrixRisk`. -/
theorem isMinOn_empiricalMatrixRisk_moorePenroseLeastSquares :
    IsMinOn (empiricalMatrixRisk X Y) Set.univ (moorePenroseLeastSquares X Y) := by
  rw [isMinOn_empiricalMatrixRisk_univ_iff, moorePenroseLeastSquares_def]
  exact empCross_mul_covariancePseudoInverse_mul_empGram X Y

/-- Pythagorean decomposition, minimal Frobenius norm, and uniqueness of the Moore–Penrose
least-squares estimator among all unconstrained minimizers. -/
theorem moorePenroseLeastSquares_minimal_norm {K : Matrix m n ℝ}
    (hK : IsMinOn (empiricalMatrixRisk X Y) Set.univ K) :
    let K₀ := moorePenroseLeastSquares X Y
    ‖K‖ ^ 2 = ‖K₀‖ ^ 2 + ‖K - K₀‖ ^ 2 ∧ ‖K₀‖ ≤ ‖K‖ ∧ (‖K‖ = ‖K₀‖ → K = K₀) := by
  intro K₀; set G := empGram X; set Gp := G.covariancePseudoInverse
  have hΔG : (K - K₀) * G = 0 := by
    rw [Matrix.sub_mul, (isMinOn_empiricalMatrixRisk_univ_iff X Y K).mp hK,
      (isMinOn_empiricalMatrixRisk_univ_iff X Y K₀).mp
        (isMinOn_empiricalMatrixRisk_moorePenroseLeastSquares X Y), sub_self]
  have hGpt : Gpᵀ = Gp := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_covariancePseudoInverse G).isHermitian.eq
  have hGp_eq : Gp = G * Gp * Gp := (covariancePseudoInverse_mul_self_mul G).symm.trans
    (by rw [← (commute_covariancePseudoInverse G).eq])
  have hΔGp : (K - K₀) * Gp = 0 := by
    rw [hGp_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hΔG, Matrix.zero_mul, Matrix.zero_mul]
  have hpyth : ‖K‖ ^ 2 = ‖K₀‖ ^ 2 + ‖K - K₀‖ ^ 2 := by
    have horth : ⟪K₀, K - K₀⟫_ℝ = 0 := by
      rw [frob_inner_eq_tr, trace_mul_comm]; change ((K - K₀) * (empCross X Y * Gp)ᵀ).trace = 0
      rw [transpose_mul, hGpt, ← Matrix.mul_assoc, hΔGp, Matrix.zero_mul, trace_zero]
    conv_lhs => rw [← add_sub_cancel K₀ K]
    rw [norm_add_sq_real, horth]; ring
  exact ⟨hpyth, le_of_sq_le_sq (by linarith [sq_nonneg ‖K - K₀‖]) (norm_nonneg K), fun hn ↦
    sub_eq_zero.mp (norm_eq_zero.mp (by rw [hn] at hpyth; nlinarith [norm_nonneg (K - K₀)]))⟩

/-- For `0 < lam`, `K` minimizes the unconstrained Ridge objective iff `K = ridgeLeastSquares`. -/
theorem isMinOn_empiricalMatrixRidgeObj_univ_iff_eq_ridgeLeastSquares {lam : ℝ} (hlam : 0 < lam)
    (K : Matrix m n ℝ) :
    IsMinOn (empiricalMatrixRidgeObj X Y lam) Set.univ K ↔ K = ridgeLeastSquares X Y lam := by
  have hu := (isUnit_iff_isUnit_det _).mp (posDef_empGram_add_smul_one X hlam).isUnit
  rw [isMinOn_empiricalMatrixRidgeObj_univ_iff X Y hlam.le, ridgeLeastSquares_def]
  exact ⟨fun heq ↦ by
      calc K = K * ((empGram X + lam • 1) * (empGram X + lam • 1)⁻¹) := by
                rw [mul_nonsing_inv _ hu, Matrix.mul_one]
        _ = _ := by rw [← Matrix.mul_assoc, heq],
    fun h ↦ by rw [h, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]⟩
end EmpiricalRisk

/-! ### Gram Coercivity, Deterministic Error Bounds, and Witnesses -/
section GramCoercivity
variable {m n : Type*} [Fintype n] [DecidableEq n]
/-- A real `n × n` matrix `G` is `γ`-coercive if `0 < γ` and `γ * ‖v‖² ≤ ⟪v, G v⟫` for all `v`. -/
def IsGramCoercive (G : Matrix n n ℝ) (γ : ℝ) : Prop :=
  0 < γ ∧ ∀ v : EuclideanSpace ℝ n, γ * ‖v‖ ^ 2 ≤ ⟪v, G.toEuclideanLin v⟫_ℝ

lemma isGramCoercive_iff {G : Matrix n n ℝ} {γ : ℝ} : IsGramCoercive G γ ↔
    0 < γ ∧ ∀ v : EuclideanSpace ℝ n, γ * ‖v‖ ^ 2 ≤ ⟪v, G.toEuclideanLin v⟫_ℝ := Iff.rfl
namespace IsGramCoercive
variable {G : Matrix n n ℝ} {γ : ℝ}
lemma mono (h : IsGramCoercive G γ) {γ' : ℝ} (hγ' : 0 < γ') (hle : γ' ≤ γ) :
    IsGramCoercive G γ' :=
  ⟨hγ', fun v ↦ (mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans (h.2 v)⟩

/-- For symmetric `G` and `0 < γ`, `IsGramCoercive G γ ↔ (G - γ • 1).PosSemidef`. -/
theorem iff_posSemidef_sub_smul_one (hG : G.IsHermitian) {γ : ℝ} (hγ : 0 < γ) :
    IsGramCoercive G γ ↔ (G - γ • (1 : Matrix n n ℝ)).PosSemidef := by
  have hquad : ∀ v : EuclideanSpace ℝ n, star v.ofLp ⬝ᵥ ((G - γ • 1) *ᵥ v.ofLp) =
      ⟪v, G.toEuclideanLin v⟫_ℝ - γ * ‖v‖ ^ 2 := fun v ↦ by
    have hv : ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
    have hi : ⟪v, G.toEuclideanLin v⟫_ℝ = v.ofLp ⬝ᵥ (G *ᵥ v.ofLp) := by
      rw [PiLp.inner_apply]; simp [dotProduct, toLpLin_apply, RCLike.inner_apply, conj_trivial,
        mul_comm]
    rw [hv, hi, star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
  rw [posSemidef_iff_dotProduct_mulVec]
  exact ⟨fun hc ↦ ⟨hG.sub (isHermitian_one.smul (IsSelfAdjoint.all γ)), fun x ↦ by
      let v : EuclideanSpace ℝ n := (EuclideanSpace.equiv n ℝ).symm x
      have hv : v.ofLp = x := rfl; rw [← hv, hquad v]; linarith [hc.2 v]⟩,
    fun hpsd ↦ ⟨hγ, fun v ↦ by linarith [hquad v ▸ hpsd.2 v.ofLp]⟩⟩

/-- A symmetric coercive matrix is positive definite. -/
theorem posDef_of_isHermitian (h : IsGramCoercive G γ) (hG : G.IsHermitian) : G.PosDef := by
  rw [show G = (G - γ • (1 : Matrix n n ℝ)) + γ • (1 : Matrix n n ℝ) by abel]
  exact posDef_add_of_posSemidef_posDef ((iff_posSemidef_sub_smul_one hG h.1).mp h)
    (PosDef.one.smul h.1)

/-- Frobenius curvature bound: if `IsGramCoercive G γ`, then `γ * ‖A‖_F² ≤ (A * G * Aᵀ).trace`. -/
theorem trace_mul_mul_transpose_ge [Fintype m] (h : IsGramCoercive G γ) (A : Matrix m n ℝ) :
    γ * ‖A‖ ^ 2 ≤ (A * G * Aᵀ).trace := by
  rw [frobenius_norm_sq_eq_sum_sq, mul_sum]
  have hrow : ∀ i : m, γ * ∑ j : n, (A i j) ^ 2 ≤ ∑ l : n, (∑ j : n, A i j * G j l) * A i l :=
    fun i ↦ by
      let v : EuclideanSpace ℝ n := (EuclideanSpace.equiv n ℝ).symm (fun j ↦ A i j)
      have h1 : ‖v‖ ^ 2 = ∑ j : n, (A i j) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [v, Real.norm_eq_abs, sq_abs]
      have h2 : ⟪v, G.toEuclideanLin v⟫_ℝ = ∑ l : n, (∑ j : n, A i j * G j l) * A i l := by
        rw [PiLp.inner_apply]; simp only [toLpLin_apply, mulVec, dotProduct, RCLike.inner_apply,
          conj_trivial, sum_mul]; rw [Finset.sum_comm]
        exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by
          change G _ _ * A i _ * A i _ = A i _ * G _ _ * A i _; ring
      rw [← h1, ← h2]; exact h.2 v
  exact (sum_le_sum fun i _ ↦ hrow i).trans_eq (by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply])

/-- Perturbation stability of Gram coercivity under Frobenius-norm perturbation. -/
theorem of_norm_sub_le (h : IsGramCoercive G γ) {G' : Matrix n n ℝ} {δ : ℝ}
    (hpert : ‖G' - G‖ ≤ δ) (hδ : δ < γ) : IsGramCoercive G' (γ - δ) :=
  ⟨by linarith, fun v ↦ by
    have hdiff : |⟪v, (G' - G).toEuclideanLin v⟫_ℝ| ≤ δ * ‖v‖ ^ 2 :=
      (abs_real_inner_le_norm _ _).trans <| (mul_le_mul_of_nonneg_left
        (norm_toEuclideanLin_le_frobenius_mul _ v) (norm_nonneg v)).trans
        (by rw [show ‖v‖ * (‖G' - G‖ * ‖v‖) = ‖G' - G‖ * ‖v‖ ^ 2 by ring]
            exact mul_le_mul_of_nonneg_right hpert (sq_nonneg _))
    have hge := (abs_le.mp hdiff).1
    rw [map_sub, LinearMap.sub_apply, inner_sub_right] at hge; linarith [h.2 v]⟩
end IsGramCoercive
/-- **Deterministic sharp first-order error bound** under Gram coercivity of `G_hat` (`lam ≥ 0`). -/
theorem norm_sub_le_of_variational_of_isGramCoercive [Fintype m]
    {G_hat G_pop : Matrix n n ℝ} {C_hat C_pop K_hat K_star : Matrix m n ℝ} {γ lam : ℝ}
    (hGh_sym : G_hat.IsHermitian) (hcoerc : IsGramCoercive G_hat γ) (hlam : 0 ≤ lam)
    (hvar_hat : 0 ≤ ⟪K_hat * G_hat + lam • K_hat - C_hat, K_star - K_hat⟫_ℝ)
    (hvar_star : 0 ≤ ⟪K_star * G_pop - C_pop, K_hat - K_star⟫_ℝ) :
    ‖K_hat - K_star‖ ≤
      (γ + lam)⁻¹ * (‖(C_hat - C_pop) - K_star * (G_hat - G_pop)‖ + lam * ‖K_star‖) := by
  set Δ := K_hat - K_star; set E := (C_hat - C_pop) - K_star * (G_hat - G_pop)
  rw [show K_star - K_hat = -Δ by simp only [Δ, neg_sub], inner_neg_right] at hvar_hat
  have hcomb : ⟪Δ * G_hat + lam • Δ, Δ⟫_ℝ ≤ ⟪E - lam • K_star, Δ⟫_ℝ := by
    have : ⟪(K_hat * G_hat + lam • K_hat - C_hat) - (K_star * G_pop - C_pop), Δ⟫_ℝ ≤ 0 := by
      rw [inner_sub_left]; linarith
    rw [show (K_hat * G_hat + lam • K_hat - C_hat) - (K_star * G_pop - C_pop) =
      (Δ * G_hat + lam • Δ) - (E - lam • K_star) by
        simp only [Δ, E, Matrix.sub_mul, Matrix.mul_sub, smul_sub]; abel, inner_sub_left] at this
    linarith
  have hcurv : (γ + lam) * ‖Δ‖ ^ 2 ≤ ⟪Δ * G_hat + lam • Δ, Δ⟫_ℝ := by
    rw [inner_add_left, frob_inner_mul hGh_sym, frob_smul_l, real_inner_self_eq_norm_sq]
    linarith [hcoerc.trace_mul_mul_transpose_ge Δ]
  have hrhs : ⟪E - lam • K_star, Δ⟫_ℝ ≤ (‖E‖ + lam * ‖K_star‖) * ‖Δ‖ :=
    ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans <| (mul_le_mul_of_nonneg_right
      (norm_sub_le E (lam • K_star)) (norm_nonneg Δ)).trans_eq (by
        rw [norm_smul, Real.norm_of_nonneg hlam])
  by_cases h0 : ‖Δ‖ = 0
  · rw [h0]; have := hcoerc.1; positivity
  · rw [inv_mul_eq_div, le_div_iff₀' (by linarith [hcoerc.1])]
    exact le_of_mul_le_mul_right (by nlinarith) (lt_of_le_of_ne (norm_nonneg Δ) (Ne.symm h0))

/-- Positive witness: the identity matrix on any finite type is `1`-coercive. -/
theorem isGramCoercive_one : IsGramCoercive (1 : Matrix n n ℝ) 1 :=
  ⟨zero_lt_one, fun v ↦ by
    rw [one_mul, show (1 : Matrix n n ℝ).toEuclideanLin v = v by ext i; simp,
      real_inner_self_eq_norm_sq]⟩

/-- Concrete singular `2 × 2` diagonal matrix `diag(1, 0)` witnessing failure of Gram coercivity. -/
def singularDiagTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

@[simp] lemma singularDiagTwo_apply (i j : Fin 2) :
    singularDiagTwo i j = if i = 0 ∧ j = 0 then 1 else 0 := rfl

/-- Negative witness: `singularDiagTwo` is not coercive for any `γ`. -/
theorem not_isGramCoercive_singularDiagTwo (γ : ℝ) : ¬ IsGramCoercive singularDiagTwo γ := by
  intro h; let e1 : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 (1 : Fin 2) 1
  have hmul : singularDiagTwo.toEuclideanLin e1 = 0 := by ext i; simp [e1, toLpLin_apply]
  have hle := h.2 e1
  rw [show ‖e1‖ = 1 by simp [e1, PiLp.norm_single], hmul, inner_zero_right] at hle; linarith [h.1]

/-- Sharpness witness: with `X_k = (1, 0)` and `Y_k = 0`, `empGram X = singularDiagTwo` (`M > 0`),
and every `diag(0, c)` has zero empirical risk at distance `|c|` from `0`. -/
theorem singularDiagTwo_nonidentifiable (M : ℕ) (hM : 0 < M) (c : ℝ) :
    let X : Fin M → EuclideanSpace ℝ (Fin 2) := fun _ ↦ PiLp.single 2 (0 : Fin 2) 1
    let Y : Fin M → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then c else 0
    empGram X = singularDiagTwo ∧ empiricalMatrixRisk X Y K = 0 ∧
      empiricalMatrixRisk X Y 0 = 0 ∧ ‖K - 0‖ = |c| := by
  intro X Y K; have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨?_, ?_, by simp [empiricalMatrixRisk_zero, empEnergy_def, Y], ?_⟩
  · ext i j; simp only [empGram_apply, singularDiagTwo_apply, X, Fin.isValue]
    fin_cases i <;> fin_cases j <;> simp [hMne]
  · have hz : ∀ k : Fin M, K.toEuclideanLin (X k) = 0 := fun _ ↦ by
      ext i; simp [K, X, toLpLin_apply]
    simp [empiricalMatrixRisk_def, Y, hz]
  · rw [sub_zero]; refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp ?_
    rw [frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_two]; simp [K, sq_abs]
end GramCoercivity
end Matrix

/-! ### Population Risk, Concentration, Generalization Gap & Consistency -/
namespace ProbabilityTheory
open Matrix

section PopulationMoments
variable {Ω m n : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  (X : Ω → EuclideanSpace ℝ n) (Y : Ω → EuclideanSpace ℝ m)
/-- Population uncentered second-moment matrix `(popGram μ X) i j = ∫ ω, X ω i * X ω j ∂μ`. -/
noncomputable def popGram : Matrix n n ℝ := Matrix.of fun i j ↦ ∫ ω, X ω i * X ω j ∂μ

@[simp] lemma popGram_apply (i j : n) : popGram μ X i j = ∫ ω, X ω i * X ω j ∂μ := rfl

theorem isHermitian_popGram : (popGram μ X).IsHermitian := by
  ext i j; simp only [conjTranspose_apply, star_trivial, popGram_apply, mul_comm]

/-- Population cross-covariance matrix `(popCross μ X Y) i j = ∫ ω, Y ω i * X ω j ∂μ`. -/
noncomputable def popCross : Matrix m n ℝ := Matrix.of fun i j ↦ ∫ ω, Y ω i * X ω j ∂μ

@[simp] lemma popCross_apply (i : m) (j : n) : popCross μ X Y i j = ∫ ω, Y ω i * X ω j ∂μ := rfl

/-- Population target energy `∫ ω, ‖Y ω‖² ∂μ`. -/
noncomputable def popEnergy [Fintype m] : ℝ := ∫ ω, ‖Y ω‖ ^ 2 ∂μ

lemma popEnergy_def [Fintype m] : popEnergy μ Y = ∫ ω, ‖Y ω‖ ^ 2 ∂μ := rfl

lemma popEnergy_nonneg [Fintype m] : 0 ≤ popEnergy μ Y := integral_nonneg fun _ ↦ sq_nonneg _

/-- Population quadratic matrix risk `∫ ω, ‖Y ω - K (X ω)‖² ∂μ`. -/
noncomputable def popMatrixRisk [Fintype m] [Fintype n] [DecidableEq n] (K : Matrix m n ℝ) : ℝ :=
  ∫ ω, ‖Y ω - K.toEuclideanLin (X ω)‖ ^ 2 ∂μ

lemma popMatrixRisk_def [Fintype m] [Fintype n] [DecidableEq n] (K : Matrix m n ℝ) :
    popMatrixRisk μ X Y K = ∫ ω, ‖Y ω - K.toEuclideanLin (X ω)‖ ^ 2 ∂μ := rfl

lemma popMatrixRisk_nonneg [Fintype m] [Fintype n] [DecidableEq n] (K : Matrix m n ℝ) :
    0 ≤ popMatrixRisk μ X Y K := integral_nonneg fun _ ↦ sq_nonneg _

/-- Sharpness witness for population risk under `Measure.dirac ()`. -/
theorem singularDiagTwo_popMatrixRisk_nonidentifiable (c : ℝ) :
    let X : Unit → EuclideanSpace ℝ (Fin 2) := fun _ ↦ PiLp.single 2 (0 : Fin 2) 1
    let Y : Unit → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then c else 0
    popGram (Measure.dirac ()) X = singularDiagTwo ∧ popMatrixRisk (Measure.dirac ()) X Y K = 0 ∧
      popMatrixRisk (Measure.dirac ()) X Y 0 = 0 ∧ ‖K - 0‖ = |c| := by
  intro X Y K
  refine ⟨by ext i j; simp only [popGram_apply, integral_dirac, singularDiagTwo_apply, X,
      Fin.isValue]; fin_cases i <;> fin_cases j <;> simp,
    by have hz : K.toEuclideanLin (X ()) = 0 := by ext i; simp [K, X, toLpLin_apply]
       simp [popMatrixRisk_def, Y, hz],
    by simp [popMatrixRisk_def, Y], (singularDiagTwo_nonidentifiable 1 zero_lt_one c).2.2.2⟩

private lemma int_coord {μ : Measure Ω} [IsFiniteMeasure μ] {p q : Type*} [Fintype p] [Fintype q]
    {U : Ω → EuclideanSpace ℝ p} {V : Ω → EuclideanSpace ℝ q} {Ru Rv : ℝ} (hUm : Measurable U)
    (hVm : Measurable V) (hUb : ∀ ω, ‖U ω‖ ≤ Ru) (hVb : ∀ ω, ‖V ω‖ ≤ Rv) (i : p) (j : q) :
    Integrable (fun ω ↦ U ω i * V ω j) μ :=
  Integrable.of_bound (((EuclideanSpace.proj i).continuous.measurable.comp hUm).mul
    ((EuclideanSpace.proj j).continuous.measurable.comp hVm)).aestronglyMeasurable
    (max Ru 0 * max Rv 0) (Eventually.of_forall fun ω ↦ by
      rw [norm_mul]
      exact mul_le_mul ((PiLp.norm_apply_le _ i).trans ((hUb ω).trans (le_max_left ..)))
        ((PiLp.norm_apply_le _ j).trans ((hVb ω).trans (le_max_left ..))) (norm_nonneg _)
        (le_max_right _ _))

private lemma integral_sum2 {α β : Type*} [Fintype α] [Fintype β] {μ : Measure Ω}
    {f : α → β → Ω → ℝ} (hf : ∀ i j, Integrable (f i j) μ) :
    ∫ ω, ∑ i, ∑ j, f i j ω ∂μ = ∑ i, ∑ j, ∫ ω, f i j ω ∂μ := by
  rw [integral_finsetSum univ fun i _ ↦ integrable_finsetSum univ fun j _ ↦ hf i j]
  exact sum_congr rfl fun i _ ↦ integral_finsetSum univ fun j _ ↦ hf i j
section PopRiskExp
variable [Fintype m] [Fintype n] [DecidableEq n] {μ : Measure Ω} [IsFiniteMeasure μ]
  {X : Ω → EuclideanSpace ℝ n} {Y : Ω → EuclideanSpace ℝ m} {Rx Ry : ℝ}
  (hXm : Measurable X) (hYm : Measurable Y) (hXb : ∀ ω, ‖X ω‖ ≤ Rx) (hYb : ∀ ω, ‖Y ω‖ ≤ Ry)
include hXm hYm hXb hYb
/-- Exact trace/moment expansion of `popMatrixRisk` for bounded measurable random vectors. -/
theorem popMatrixRisk_eq_trace (K : Matrix m n ℝ) :
    popMatrixRisk μ X Y K =
      popEnergy μ Y - 2 * (Kᵀ * popCross μ X Y).trace + (K * popGram μ X * Kᵀ).trace := by
  have hXX : ∀ j l, Integrable (fun ω ↦ X ω j * X ω l) μ :=
    fun j l ↦ int_coord hXm hXm hXb hXb j l
  have hYX : ∀ i j, Integrable (fun ω ↦ Y ω i * X ω j) μ :=
    fun i j ↦ int_coord hYm hXm hYb hXb i j
  have hY2 : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ := Integrable.of_bound
    ((continuous_norm.pow 2).measurable.comp hYm).aestronglyMeasurable (max Ry 0 ^ 2)
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((hYb ω).trans (le_max_left _ _)) 2)
  have hi_eq : (fun ω ↦ ⟪Y ω, K.toEuclideanLin (X ω)⟫_ℝ) =
      fun ω ↦ ∑ i, ∑ j, K i j * (Y ω i * X ω j) := funext fun _ ↦ inner_toEuclideanLin_eq ..
  have hKX2_eq : (fun ω ↦ ‖K.toEuclideanLin (X ω)‖ ^ 2) =
      fun ω ↦ ∑ i, ∑ l, ∑ j, (K i j * K i l) * (X ω j * X ω l) :=
    funext fun _ ↦ by rw [norm_toEuclideanLin_sq_eq]; exact sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hinner : Integrable (fun ω ↦ ⟪Y ω, K.toEuclideanLin (X ω)⟫_ℝ) μ := by
    rw [hi_eq]; exact integrable_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦
      (hYX _ _).const_mul _
  have hKX2 : Integrable (fun ω ↦ ‖K.toEuclideanLin (X ω)‖ ^ 2) μ := by
    rw [hKX2_eq]; exact integrable_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦
      integrable_finsetSum _ fun _ _ ↦ (hXX _ _).const_mul _
  have hC : ∫ ω, ⟪Y ω, K.toEuclideanLin (X ω)⟫_ℝ ∂μ = (Kᵀ * popCross μ X Y).trace := by
    rw [← frob_inner_eq_tr, frobenius_real_inner_eq_sum_mul, hi_eq,
      integral_sum2 (f := fun i j ω ↦ K i j * (Y ω i * X ω j)) fun i j ↦ (hYX i j).const_mul _]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [integral_const_mul, popCross_apply]
  have hG : ∫ ω, ‖K.toEuclideanLin (X ω)‖ ^ 2 ∂μ = (K * popGram μ X * Kᵀ).trace := by
    rw [hKX2_eq, integral_finsetSum univ fun i _ ↦ integrable_finsetSum univ fun l _ ↦
      integrable_finsetSum univ fun j _ ↦ (hXX j l).const_mul _]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply, popGram_apply,
      sum_mul]; exact sum_congr rfl fun i _ ↦ by
      rw [integral_sum2 (f := fun l j ω ↦ (K i j * K i l) * (X ω j * X ω l))
        fun l j ↦ (hXX j l).const_mul _]
      exact sum_congr rfl fun l _ ↦ sum_congr rfl fun j _ ↦ by rw [integral_const_mul]; ring
  have hsub : Integrable (fun ω ↦ ‖Y ω‖ ^ 2 - 2 * ⟪Y ω, K.toEuclideanLin (X ω)⟫_ℝ) μ :=
    hY2.sub (hinner.const_mul 2)
  rw [popMatrixRisk_def, show (fun ω ↦ ‖Y ω - K.toEuclideanLin (X ω)‖ ^ 2) = fun ω ↦
      (‖Y ω‖ ^ 2 - 2 * ⟪Y ω, K.toEuclideanLin (X ω)⟫_ℝ) + ‖K.toEuclideanLin (X ω)‖ ^ 2 from
    funext fun _ ↦ norm_sub_sq_real .., integral_add hsub hKX2,
    integral_sub hY2 (hinner.const_mul 2), integral_const_mul, ← popEnergy_def, hC, hG]

/-- Perturbation expansion of `popMatrixRisk`. -/
theorem popMatrixRisk_add (K Δ : Matrix m n ℝ) :
    popMatrixRisk μ X Y (K + Δ) = popMatrixRisk μ X Y K +
      2 * ⟪K * popGram μ X - popCross μ X Y, Δ⟫_ℝ + (Δ * popGram μ X * Δᵀ).trace := by
  rw [popMatrixRisk_eq_trace hXm hYm hXb hYb, popMatrixRisk_eq_trace hXm hYm hXb hYb]
  linarith [trace_quad_add (isHermitian_popGram μ X) (popCross μ X Y) K Δ]

/-- **Quadratic excess-risk lower bound** under `IsGramCoercive (popGram μ X) γ`. -/
theorem popMatrixRisk_sub_ge_of_isGramCoercive {γ : ℝ} (hcoerc : IsGramCoercive (popGram μ X) γ)
    {K K_star : Matrix m n ℝ} (hvar : 0 ≤ ⟪K_star * popGram μ X - popCross μ X Y, K - K_star⟫_ℝ) :
    γ * ‖K - K_star‖ ^ 2 ≤ popMatrixRisk μ X Y K - popMatrixRisk μ X Y K_star := by
  conv_rhs => rw [← add_sub_cancel K_star K, popMatrixRisk_add hXm hYm hXb hYb]
  linarith [hcoerc.trace_mul_mul_transpose_ge (K - K_star)]
end PopRiskExp
end PopulationMoments

/-! ### Dimension-Free `O(M^{-1/2})` Concentration & Generalization Gap -/
section ConcentrationAndGeneralization
variable {Ω m n : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
private lemma frob_norm_unit (r : ℝ) : ‖Matrix.of (fun _ _ : Unit ↦ r)‖ = |r| :=
  (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp (by rw [frobenius_norm_sq_eq_sum_sq]; simp [sq_abs])

private lemma measurable_frob {p q : Type*} [Fintype p] [Fintype q]
    {A : Ω → Matrix p q ℝ} (hA : Measurable A) : Measurable fun ω ↦ ‖A ω‖ := by
  rw [show (fun ω ↦ ‖A ω‖) = fun ω ↦ Real.sqrt (∑ i : p, ∑ j : q, (A ω i j) ^ 2) from
    funext fun _ ↦ by rw [← frobenius_norm_sq_eq_sum_sq, Real.sqrt_sq (norm_nonneg _)]]
  exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun _ _ ↦
    Finset.measurable_sum _ fun _ _ ↦ hA.eval_matrix.pow_const 2)

private lemma measurable_sub_const {p q : Type*} {A : Ω → Matrix p q ℝ}
    (hA : Measurable A) (B : Matrix p q ℝ) : Measurable fun ω ↦ A ω - B :=
  Measurable.of_eval_matrix _ fun _ _ ↦ hA.eval_matrix.sub measurable_const

private lemma measurable_vecMulVec {p q : Type*} [Finite p] [Finite q]
    {U : Ω → EuclideanSpace ℝ p} {V : Ω → EuclideanSpace ℝ q}
    (hU : Measurable U) (hV : Measurable V) :
    Measurable fun ω ↦ vecMulVec (fun i ↦ U ω i) (fun j ↦ V ω j) := by
  have := Fintype.ofFinite p; have := Fintype.ofFinite q
  exact Measurable.of_eval_matrix _ fun i j ↦
    ((EuclideanSpace.proj i).continuous.measurable.comp hU).mul
      ((EuclideanSpace.proj j).continuous.measurable.comp hV)

private lemma norm_inv_sum_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {M : ℕ}
    (hM : 0 < M) {f : Fin M → E} {R : ℝ} (h : ∀ k, ‖f k‖ ≤ R) : ‖(M : ℝ)⁻¹ • ∑ k, f k‖ ≤ R := by
  have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun k _ ↦ h k))
    (by positivity)).trans_eq ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

private lemma int_sq_of_abs [IsFiniteMeasure μ] {f : Ω → ℝ} {R : ℝ}
    (hf : Measurable f) (hb : ∀ ω, |f ω| ≤ R) : Integrable (fun ω ↦ f ω ^ 2) μ :=
  Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable (R ^ 2) (Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (hb ω) 2)

private lemma int_le_sqrt [IsProbabilityMeasure μ] {f : Ω → ℝ} {B : ℝ}
    (hnn : ∀ ω, 0 ≤ f ω) (hf : Integrable f μ) (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ)
    (hB : ∫ ω, f ω ^ 2 ∂μ ≤ B) : ∫ ω, f ω ∂μ ≤ Real.sqrt B := by
  set c := ∫ ω, f ω ∂μ
  have hsub : Integrable (fun ω ↦ f ω ^ 2 - (2 * c) * f ω) μ := hf2.sub (hf.const_mul _)
  have hvar : 0 ≤ ∫ ω, (f ω - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have heval : ∫ ω, (f ω - c) ^ 2 ∂μ = (∫ ω, f ω ^ 2 ∂μ) - c ^ 2 := by
    rw [show (fun ω ↦ (f ω - c) ^ 2) = fun ω ↦ (f ω ^ 2 - (2 * c) * f ω) + c ^ 2 from
      funext fun _ ↦ by ring, integral_add hsub (integrable_const _),
      integral_sub hf2 (hf.const_mul _), integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]; ring
  exact (Real.le_sqrt (integral_nonneg hnn) ((sq_nonneg _).trans (by linarith))).mpr (by linarith)

private lemma sq_mean_sub_indep [IsProbabilityMeasure μ] {M : ℕ} (hM : 0 < M)
    {Z : Fin M → Ω → ℝ} {m₀ B : ℝ} (hZm : ∀ k, Measurable (Z k)) (hZb : ∀ k ω, |Z k ω| ≤ B)
    (hind : Pairwise fun k l ↦ IndepFun (Z k) (Z l) μ) (hmean : ∀ k, ∫ ω, Z k ω ∂μ = m₀) :
    ∫ ω, ((M : ℝ)⁻¹ * ∑ k : Fin M, Z k ω - m₀) ^ 2 ∂μ ≤
      (M : ℝ)⁻¹ ^ 2 * ∑ k : Fin M, ∫ ω, Z k ω ^ 2 ∂μ := by
  have hmem : ∀ k, MemLp (Z k) 2 μ := fun k ↦ memLp_of_bounded (a := -max B 0) (b := max B 0)
    (Eventually.of_forall fun ω ↦ abs_le.mp ((hZb k ω).trans (le_max_left _ _)))
    (hZm k).aestronglyMeasurable 2
  have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hsum_int : ∫ ω, (∑ k, Z k) ω ∂μ = (M : ℝ) * m₀ := by
    rw [show (∑ k, Z k) = fun ω ↦ ∑ k, Z k ω from funext fun _ ↦ by simp,
      integral_finsetSum _ fun k _ ↦ (hmem k).integrable one_le_two]; simp [hmean]
  rw [show (fun ω ↦ ((M : ℝ)⁻¹ * ∑ k, Z k ω - m₀) ^ 2) =
      fun ω ↦ (M : ℝ)⁻¹ ^ 2 * ((∑ k, Z k ω) - (M : ℝ) * m₀) ^ 2 from funext fun ω ↦ by
        rw [← mul_pow]; congr 1; rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hMne, one_mul],
    integral_const_mul, show ∫ ω, ((∑ k, Z k ω) - (M : ℝ) * m₀) ^ 2 ∂μ =
      variance (∑ k, Z k) μ by
        rw [variance_eq_integral (memLp_finsetSum' univ fun k _ ↦ hmem k).aemeasurable, hsum_int]
        simp, IndepFun.variance_sum (fun k _ ↦ hmem k) (fun k _ l _ hkl ↦ hind hkl)]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum fun k _ ↦ variance_le_expectation_sq (hmem k).aestronglyMeasurable) (sq_nonneg _)

private lemma int_mean_pow [IsFiniteMeasure μ] {p q : Type*} [Fintype p] [Fintype q] {M : ℕ}
    (hM : 0 < M) {A : Fin M → Ω → Matrix p q ℝ} {G : Matrix p q ℝ} {R : ℝ}
    (hAm : ∀ k, Measurable (A k)) (hAb : ∀ k ω, ‖A k ω‖ ≤ R) (r : ℕ) :
    Integrable (fun ω ↦ ‖TauCeti.finiteMean ℝ (fun k ↦ A k ω) - G‖ ^ r) μ :=
  Integrable.of_bound ((measurable_frob (Measurable.of_eval_matrix _ fun i j ↦ by
    rw [show (fun ω ↦ (TauCeti.finiteMean ℝ (fun k ↦ A k ω) - G) i j) =
      fun ω ↦ (M : ℝ)⁻¹ * ∑ k, A k ω i j - G i j from funext fun _ ↦ by
        simp [TauCeti.finiteMean_eq_inv_smul_sum, Matrix.sum_apply]]
    exact ((Finset.measurable_sum univ fun k _ ↦
      (hAm k).eval_matrix (i := i) (j := j)).const_mul _).sub measurable_const)).pow_const
    r).aestronglyMeasurable ((max R 0 + ‖G‖) ^ r) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      have hbd : ‖TauCeti.finiteMean ℝ (fun k ↦ A k ω)‖ ≤ max R 0 := by
        rw [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin]
        exact norm_inv_sum_le hM fun k ↦ (hAb k ω).trans (le_max_left _ _)
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) r)

private lemma frob_mean_conc [IsProbabilityMeasure μ] {p q : Type*} [Fintype p] [Fintype q]
    {M : ℕ} (hM : 0 < M) {A : Fin M → Ω → Matrix p q ℝ} {G : Matrix p q ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hAm : ∀ k, Measurable (A k)) (hAb : ∀ k ω, ‖A k ω‖ ≤ R)
    (hind : Pairwise fun k l ↦ IndepFun (A k) (A l) μ)
    (hmean : ∀ k i j, ∫ ω, A k ω i j ∂μ = G i j) :
    (∫ ω, ‖TauCeti.finiteMean ℝ (fun k ↦ A k ω) - G‖ ^ 2 ∂μ ≤ R ^ 2 / M) ∧
      (∫ ω, ‖TauCeti.finiteMean ℝ (fun k ↦ A k ω) - G‖ ∂μ ≤ R / Real.sqrt M) := by
  have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hentry : ∀ k ω i j, |A k ω i j| ≤ R := fun k ω i j ↦ by
    simpa [Real.norm_eq_abs] using (norm_apply_le_frobenius_norm (A k ω) i j).trans (hAb k ω)
  have hint_ij : ∀ i j, Integrable (fun ω ↦ ((M : ℝ)⁻¹ * ∑ k, A k ω i j - G i j) ^ 2) μ :=
    fun i j ↦ int_sq_of_abs (R := R + |G i j|) (((Finset.measurable_sum univ fun k _ ↦
      (hAm k).eval_matrix (i := i) (j := j)).const_mul _).sub measurable_const) fun ω ↦ by
      have hs : |(M : ℝ)⁻¹ * ∑ k, A k ω i j| ≤ R := by
        simpa [smul_eq_mul, Real.norm_eq_abs] using
          norm_inv_sum_le hM (f := fun k ↦ A k ω i j) (R := R) fun k ↦ hentry k ω i j
      exact (abs_sub _ _).trans (add_le_add hs le_rfl)
  have hsq : ∫ ω, ‖TauCeti.finiteMean ℝ (fun k ↦ A k ω) - G‖ ^ 2 ∂μ ≤ R ^ 2 / M := by
    rw [show (fun ω ↦ ‖TauCeti.finiteMean ℝ (fun k ↦ A k ω) - G‖ ^ 2) =
        fun ω ↦ ∑ i, ∑ j, ((M : ℝ)⁻¹ * ∑ k, A k ω i j - G i j) ^ 2 from funext fun _ ↦ by
          rw [frobenius_norm_sq_eq_sum_sq]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦
            by simp [TauCeti.finiteMean_eq_inv_smul_sum, Matrix.sum_apply], integral_sum2 hint_ij]
    calc ∑ i, ∑ j, ∫ ω, ((M : ℝ)⁻¹ * ∑ k, A k ω i j - G i j) ^ 2 ∂μ
        ≤ ∑ i, ∑ j, (M : ℝ)⁻¹ ^ 2 * ∑ k, ∫ ω, (A k ω i j) ^ 2 ∂μ :=
          sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ sq_mean_sub_indep hM (B := R)
            (fun k ↦ (hAm k).eval_matrix) (fun k ω ↦ hentry k ω i j)
            (fun k l hkl ↦ (hind hkl).comp (measurable_id.eval_matrix (i := i) (j := j))
              (measurable_id.eval_matrix (i := i) (j := j))) (fun k ↦ hmean k i j)
      _ = (M : ℝ)⁻¹ ^ 2 * ∑ k, ∫ ω, ‖A k ω‖ ^ 2 ∂μ := by
          simp_rw [← mul_sum]; congr 1
          conv_lhs => enter [2, i]; rw [Finset.sum_comm]
          rw [Finset.sum_comm]; refine sum_congr rfl fun k _ ↦ ?_
          rw [← integral_sum2 fun i j ↦ int_sq_of_abs (hAm k).eval_matrix fun ω ↦ hentry k ω i j]
          exact integral_congr_ae
            (Eventually.of_forall fun _ ↦ (frobenius_norm_sq_eq_sum_sq _).symm)
      _ ≤ (M : ℝ)⁻¹ ^ 2 * ∑ _k : Fin M, R ^ 2 := mul_le_mul_of_nonneg_left (sum_le_sum fun k _ ↦
          (integral_mono (int_sq_of_abs (measurable_frob (hAm k)) fun ω ↦ by
            rw [abs_of_nonneg (norm_nonneg _)]; exact hAb k ω) (integrable_const (R ^ 2)) fun ω ↦
            pow_le_pow_left₀ (norm_nonneg _) (hAb k ω) 2).trans_eq (by simp)) (sq_nonneg _)
      _ = R ^ 2 / M := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  exact ⟨hsq, (int_le_sqrt (fun _ ↦ norm_nonneg _)
    (by simpa only [pow_one] using int_mean_pow (μ := μ) hM hAm hAb 1 (G := G))
    (int_mean_pow (μ := μ) hM hAm hAb 2 (G := G)) hsq).trans_eq
    (by rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hR])⟩

private lemma int_empG [IsFiniteMeasure μ] [Fintype n] {M : ℕ} (hM : 0 < M)
    {X : Fin M → Ω → EuclideanSpace ℝ n} {G : Matrix n n ℝ} {Rx : ℝ}
    (hXm : ∀ k, Measurable (X k)) (hXb : ∀ k ω, ‖X k ω‖ ≤ Rx) (r : ℕ) :
    Integrable (fun ω ↦ ‖empGram (fun k ↦ X k ω) - G‖ ^ r) μ := by
  simpa [empGram_def, TauCeti.sampleSecondMoment_def, star_trivial] using
    int_mean_pow (μ := μ) hM (R := max Rx 0 ^ 2) (G := G)
      (fun k ↦ measurable_vecMulVec (hXm k) (hXm k)) (fun k ω ↦ by
        rw [frobenius_norm_vecMulVec, ← sq]
        exact pow_le_pow_left₀ (norm_nonneg _) ((hXb k ω).trans (le_max_left _ _)) 2) r

private lemma int_empC [IsFiniteMeasure μ] [Fintype m] [Fintype n] {M : ℕ} (hM : 0 < M)
    {X : Fin M → Ω → EuclideanSpace ℝ n} {Y : Fin M → Ω → EuclideanSpace ℝ m}
    {C : Matrix m n ℝ} {Rx Ry : ℝ} (hXm : ∀ k, Measurable (X k)) (hYm : ∀ k, Measurable (Y k))
    (hXb : ∀ k ω, ‖X k ω‖ ≤ Rx) (hYb : ∀ k ω, ‖Y k ω‖ ≤ Ry) (r : ℕ) :
    Integrable (fun ω ↦ ‖empCross (fun k ↦ X k ω) (fun k ↦ Y k ω) - C‖ ^ r) μ := by
  simpa [empCross_def] using int_mean_pow (μ := μ) hM (R := max Ry 0 * max Rx 0) (G := C)
    (fun k ↦ measurable_vecMulVec (hYm k) (hXm k)) (fun k ω ↦ by
      rw [frobenius_norm_vecMulVec]
      exact mul_le_mul ((hYb k ω).trans (le_max_left _ _)) ((hXb k ω).trans (le_max_left _ _))
        (norm_nonneg _) (le_max_right _ _)) r

private lemma unit_empEnergy_sub {M : ℕ} [Fintype m] (Y : Fin M → EuclideanSpace ℝ m) (e : ℝ) :
    ‖TauCeti.finiteMean ℝ (fun k : Fin M ↦ Matrix.of fun _ _ : Unit ↦ ‖Y k‖ ^ 2) -
      Matrix.of (fun _ _ : Unit ↦ e)‖ = |empEnergy Y - e| := by
  rw [show TauCeti.finiteMean ℝ (fun k : Fin M ↦ Matrix.of fun _ _ : Unit ↦ ‖Y k‖ ^ 2) -
      Matrix.of (fun _ _ : Unit ↦ e) = Matrix.of (fun _ _ : Unit ↦ empEnergy Y - e) by
    ext _ _; simp [empEnergy_def, TauCeti.finiteMean_eq_inv_smul_sum, Matrix.sum_apply],
    frob_norm_unit]

/-- Dimension-free `L²` and `L¹` concentration for the empirical Gram matrix (`O(M⁻¹)` /
`O(M^{-1/2})`) under pairwise independence. -/
theorem integral_frobenius_empGram_sub_le [IsProbabilityMeasure μ] [Fintype n] {M : ℕ}
    (hM : 0 < M) {X : Fin M → Ω → EuclideanSpace ℝ n} {G : Matrix n n ℝ} {Rx : ℝ}
    (hXm : ∀ k, Measurable (X k)) (hXb : ∀ k ω, ‖X k ω‖ ≤ Rx)
    (hind : Pairwise fun k l ↦ IndepFun (X k) (X l) μ) (hmean : ∀ k, popGram μ (X k) = G) :
    (∫ ω, ‖empGram (fun k ↦ X k ω) - G‖ ^ 2 ∂μ ≤ Rx ^ 4 / M) ∧
      (∫ ω, ‖empGram (fun k ↦ X k ω) - G‖ ∂μ ≤ Rx ^ 2 / Real.sqrt M) := by
  let f : EuclideanSpace ℝ n → Matrix n n ℝ := fun x ↦ vecMulVec (fun i ↦ x i) (fun j ↦ x j)
  have hf : Measurable f := measurable_vecMulVec measurable_id measurable_id
  have h := frob_mean_conc hM (A := fun k ω ↦ f (X k ω)) (G := G) (R := Rx ^ 2) (sq_nonneg _)
    (fun k ↦ hf.comp (hXm k)) (fun k ω ↦ by
      rw [frobenius_norm_vecMulVec, ← sq]; exact pow_le_pow_left₀ (norm_nonneg _) (hXb k ω) 2)
    (fun k l hkl ↦ (hind hkl).comp hf hf) (fun k i j ↦ congrFun (congrFun (hmean k) i) j)
  exact ⟨(by simpa [empGram_def, TauCeti.sampleSecondMoment_def, f, star_trivial] using h.1 :
      ∫ ω, ‖empGram (fun k ↦ X k ω) - G‖ ^ 2 ∂μ ≤ (Rx ^ 2) ^ 2 / M).trans_eq (by ring),
    by simpa [empGram_def, TauCeti.sampleSecondMoment_def, f, star_trivial] using h.2⟩

/-- Dimension-free `L²` and `L¹` concentration for the empirical cross-covariance matrix
(`O(M⁻¹)` / `O(M^{-1/2})`) under pairwise independence. -/
theorem integral_frobenius_empCross_sub_le [IsProbabilityMeasure μ] [Fintype m] [Fintype n]
    {M : ℕ} (hM : 0 < M) {X : Fin M → Ω → EuclideanSpace ℝ n} {Y : Fin M → Ω → EuclideanSpace ℝ m}
    {C : Matrix m n ℝ} {Rx Ry : ℝ} (hRx : 0 ≤ Rx) (hRy : 0 ≤ Ry) (hXm : ∀ k, Measurable (X k))
    (hYm : ∀ k, Measurable (Y k)) (hXb : ∀ k ω, ‖X k ω‖ ≤ Rx) (hYb : ∀ k ω, ‖Y k ω‖ ≤ Ry)
    (hind : Pairwise fun k l ↦ IndepFun (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X l ω, Y l ω)) μ)
    (hmean : ∀ k, popCross μ (X k) (Y k) = C) :
    (∫ ω, ‖empCross (fun k ↦ X k ω) (fun k ↦ Y k ω) - C‖ ^ 2 ∂μ ≤ (Ry * Rx) ^ 2 / M) ∧
      (∫ ω, ‖empCross (fun k ↦ X k ω) (fun k ↦ Y k ω) - C‖ ∂μ ≤ Ry * Rx / Real.sqrt M) := by
  let f : EuclideanSpace ℝ n × EuclideanSpace ℝ m → Matrix m n ℝ :=
    fun p ↦ vecMulVec (fun i ↦ p.2 i) (fun j ↦ p.1 j)
  have hf : Measurable f := measurable_vecMulVec measurable_snd measurable_fst
  exact frob_mean_conc hM (A := fun k ω ↦ f (X k ω, Y k ω)) (G := C) (R := Ry * Rx)
    (mul_nonneg hRy hRx) (fun k ↦ hf.comp ((hXm k).prodMk (hYm k))) (fun k ω ↦ by
      rw [frobenius_norm_vecMulVec]; exact mul_le_mul (hYb k ω) (hXb k ω) (norm_nonneg _) hRy)
    (fun k l hkl ↦ (hind hkl).comp hf hf) (fun k i j ↦ congrFun (congrFun (hmean k) i) j)

/-- Dimension-free `L²` and `L¹` concentration for empirical target energy (`O(M⁻¹)` /
`O(M^{-1/2})`) under pairwise independence. -/
theorem integral_empEnergy_sub_le [IsProbabilityMeasure μ] [Fintype m] {M : ℕ} (hM : 0 < M)
    {Y : Fin M → Ω → EuclideanSpace ℝ m} {e Ry : ℝ} (hYm : ∀ k, Measurable (Y k))
    (hYb : ∀ k ω, ‖Y k ω‖ ≤ Ry) (hind : Pairwise fun k l ↦ IndepFun (Y k) (Y l) μ)
    (hmean : ∀ k, popEnergy μ (Y k) = e) :
    (∫ ω, (empEnergy (fun k ↦ Y k ω) - e) ^ 2 ∂μ ≤ Ry ^ 4 / M) ∧
      (∫ ω, |empEnergy (fun k ↦ Y k ω) - e| ∂μ ≤ Ry ^ 2 / Real.sqrt M) := by
  let f : EuclideanSpace ℝ m → Matrix Unit Unit ℝ := fun y ↦ Matrix.of fun _ _ ↦ ‖y‖ ^ 2
  have hf : Measurable f := Measurable.of_eval_matrix _ fun _ _ ↦ (continuous_norm.pow 2).measurable
  have h := frob_mean_conc hM (A := fun k ω ↦ f (Y k ω)) (G := Matrix.of fun _ _ ↦ e) (R := Ry ^ 2)
    (sq_nonneg _) (fun k ↦ hf.comp (hYm k)) (fun k ω ↦ by
      rw [show ‖f (Y k ω)‖ = |‖Y k ω‖ ^ 2| from frob_norm_unit _, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hYb k ω) 2)
    (fun k l hkl ↦ (hind hkl).comp hf hf) (fun k _ _ ↦ hmean k)
  exact ⟨(by simpa only [f, unit_empEnergy_sub, sq_abs] using h.1 :
      ∫ ω, (empEnergy (fun k ↦ Y k ω) - e) ^ 2 ∂μ ≤ (Ry ^ 2) ^ 2 / M).trans_eq (by ring),
    by simpa only [f, unit_empEnergy_sub] using h.2⟩

/-- Deterministic uniform generalization gap envelope over the Frobenius ball `{K | ‖K‖ ≤ B}`. -/
noncomputable def unifRiskGapBound [Fintype m] [Fintype n] {M : ℕ} (X : Fin M → EuclideanSpace ℝ n)
    (Y : Fin M → EuclideanSpace ℝ m) (G : Matrix n n ℝ) (C : Matrix m n ℝ) (e B : ℝ) : ℝ :=
  |empEnergy Y - e| + 2 * B * ‖empCross X Y - C‖ + B ^ 2 * ‖empGram X - G‖

lemma unifRiskGapBound_def [Fintype m] [Fintype n] {M : ℕ} (X : Fin M → EuclideanSpace ℝ n)
    (Y : Fin M → EuclideanSpace ℝ m) (G : Matrix n n ℝ) (C : Matrix m n ℝ) (e B : ℝ) :
    unifRiskGapBound X Y G C e B =
      |empEnergy Y - e| + 2 * B * ‖empCross X Y - C‖ + B ^ 2 * ‖empGram X - G‖ := rfl

lemma unifRiskGapBound_nonneg [Fintype m] [Fintype n] {M : ℕ} (X : Fin M → EuclideanSpace ℝ n)
    (Y : Fin M → EuclideanSpace ℝ m) (G : Matrix n n ℝ) (C : Matrix m n ℝ) (e : ℝ)
    {B : ℝ} (hB : 0 ≤ B) : 0 ≤ unifRiskGapBound X Y G C e B := by
  rw [unifRiskGapBound_def]; positivity

/-- Deterministic pointwise uniform generalization gap bound (ZERO Gram coercivity needed). -/
theorem abs_empiricalMatrixRisk_sub_popMatrixRisk_le [Fintype m] [Fintype n] [DecidableEq n]
    [IsFiniteMeasure μ] {M : ℕ} (X : Fin M → EuclideanSpace ℝ n) (Y : Fin M → EuclideanSpace ℝ m)
    {X₀ : Ω → EuclideanSpace ℝ n} {Y₀ : Ω → EuclideanSpace ℝ m} {Rx Ry B : ℝ}
    (hXm : Measurable X₀) (hYm : Measurable Y₀) (hXb : ∀ ω, ‖X₀ ω‖ ≤ Rx) (hYb : ∀ ω, ‖Y₀ ω‖ ≤ Ry)
    {K : Matrix m n ℝ} (hKB : ‖K‖ ≤ B) :
    |empiricalMatrixRisk X Y K - popMatrixRisk μ X₀ Y₀ K| ≤
      unifRiskGapBound X Y (popGram μ X₀) (popCross μ X₀ Y₀) (popEnergy μ Y₀) B := by
  rw [empiricalMatrixRisk_eq_trace, popMatrixRisk_eq_trace hXm hYm hXb hYb, unifRiskGapBound_def]
  set ΔG := empGram X - popGram μ X₀; set ΔC := empCross X Y - popCross μ X₀ Y₀
  set Δe := empEnergy Y - popEnergy μ Y₀
  have h1 : (Kᵀ * empCross X Y).trace - (Kᵀ * popCross μ X₀ Y₀).trace = ⟪K, ΔC⟫_ℝ := by
    rw [← trace_sub, ← Matrix.mul_sub, ← frob_inner_eq_tr]
  have h2 : (K * empGram X * Kᵀ).trace - (K * popGram μ X₀ * Kᵀ).trace = ⟪K, K * ΔG⟫_ℝ := by
    rw [← trace_sub, ← Matrix.sub_mul, ← Matrix.mul_sub, trace_mul_comm (K * ΔG),
      ← frob_inner_eq_tr]
  have hC : |⟪K, ΔC⟫_ℝ| ≤ B * ‖ΔC‖ :=
    (abs_real_inner_le_norm K ΔC).trans (mul_le_mul_of_nonneg_right hKB (norm_nonneg _))
  have hG : |⟪K, K * ΔG⟫_ℝ| ≤ B ^ 2 * ‖ΔG‖ :=
    (abs_real_inner_le_norm _ _).trans <| (mul_le_mul_of_nonneg_left (frobenius_norm_mul K ΔG)
      (norm_nonneg K)).trans (by rw [show ‖K‖ * (‖K‖ * ‖ΔG‖) = ‖K‖ ^ 2 * ‖ΔG‖ by ring]; exact
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg K) hKB 2) (norm_nonneg ΔG))
  rw [show (empEnergy Y - 2 * (Kᵀ * empCross X Y).trace + (K * empGram X * Kᵀ).trace) -
      (popEnergy μ Y₀ - 2 * (Kᵀ * popCross μ X₀ Y₀).trace + (K * popGram μ X₀ * Kᵀ).trace) =
      Δe - 2 * ⟪K, ΔC⟫_ℝ + ⟪K, K * ΔG⟫_ℝ by linarith]
  have h2abs : |2 * ⟪K, ΔC⟫_ℝ| = 2 * |⟪K, ΔC⟫_ℝ| := by rw [abs_mul, abs_of_pos two_pos]
  linarith [abs_add_le (Δe - 2 * ⟪K, ΔC⟫_ℝ) ⟪K, K * ΔG⟫_ℝ, abs_sub Δe (2 * ⟪K, ΔC⟫_ℝ)]

/-- **Unconditional `O(M^{-1/2})` uniform generalization gap expectation bound** (zero Gram
coercivity needed): `E[unifRiskGapBound] ≤ (Ry + B * Rx)² / √M`. -/
theorem integral_unifRiskGapBound_le [IsProbabilityMeasure μ] [Fintype m] [Fintype n] {M : ℕ}
    (hM : 0 < M) {X : Fin M → Ω → EuclideanSpace ℝ n} {Y : Fin M → Ω → EuclideanSpace ℝ m}
    {G : Matrix n n ℝ} {C : Matrix m n ℝ} {e Rx Ry B : ℝ}
    (hRx : 0 ≤ Rx) (hRy : 0 ≤ Ry) (hB : 0 ≤ B)
    (hXm : ∀ k, Measurable (X k)) (hYm : ∀ k, Measurable (Y k))
    (hXb : ∀ k ω, ‖X k ω‖ ≤ Rx) (hYb : ∀ k ω, ‖Y k ω‖ ≤ Ry)
    (hind : Pairwise fun k l ↦ IndepFun (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X l ω, Y l ω)) μ)
    (hG : ∀ k, popGram μ (X k) = G) (hC : ∀ k, popCross μ (X k) (Y k) = C)
    (he : ∀ k, popEnergy μ (Y k) = e) :
    ∫ ω, unifRiskGapBound (fun k ↦ X k ω) (fun k ↦ Y k ω) G C e B ∂μ ≤
      (Ry + B * Rx) ^ 2 / Real.sqrt M := by
  have hint1 : Integrable (fun ω ↦ |empEnergy (fun k ↦ Y k ω) - e|) μ := by
    simpa only [pow_one, unit_empEnergy_sub] using int_mean_pow (μ := μ) hM
      (A := fun k ω ↦ Matrix.of fun _ _ : Unit ↦ ‖Y k ω‖ ^ 2) (G := Matrix.of fun _ _ ↦ e)
      (R := max Ry 0 ^ 2) (fun k ↦ Measurable.of_eval_matrix _ fun _ _ ↦
        (continuous_norm.pow 2).measurable.comp (hYm k)) (fun k ω ↦ by
        rw [frob_norm_unit, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) ((hYb k ω).trans (le_max_left _ _)) 2) 1
  have hint2 : Integrable (fun ω ↦ ‖empCross (fun k ↦ X k ω) (fun k ↦ Y k ω) - C‖) μ := by
    simpa only [pow_one] using int_empC (μ := μ) hM hXm hYm hXb hYb 1 (C := C)
  have hint3 : Integrable (fun ω ↦ ‖empGram (fun k ↦ X k ω) - G‖) μ := by
    simpa only [pow_one] using int_empG (μ := μ) hM hXm hXb 1 (G := G)
  have hint12 : Integrable (fun ω ↦ |empEnergy (fun k ↦ Y k ω) - e| +
      2 * B * ‖empCross (fun k ↦ X k ω) (fun k ↦ Y k ω) - C‖) μ := hint1.add (hint2.const_mul _)
  simp only [unifRiskGapBound_def]
  rw [integral_add hint12 (hint3.const_mul _), integral_add hint1 (hint2.const_mul _),
    integral_const_mul, integral_const_mul]
  have h1 := (integral_empEnergy_sub_le hM hYm hYb
    (fun _ _ hkl ↦ (hind hkl).comp measurable_snd measurable_snd) he).2
  have h2 := (integral_frobenius_empCross_sub_le hM hRx hRy hXm hYm hXb hYb hind hC).2
  have h3 := (integral_frobenius_empGram_sub_le hM hXm hXb
    (fun _ _ hkl ↦ (hind hkl).comp measurable_fst measurable_fst) hG).2
  have : Ry ^ 2 / Real.sqrt M + 2 * B * (Ry * Rx / Real.sqrt M) +
      B ^ 2 * (Rx ^ 2 / Real.sqrt M) = (Ry + B * Rx) ^ 2 / Real.sqrt M := by ring
  nlinarith [mul_nonneg zero_le_two hB, sq_nonneg B]

/-! ### Sharp Parameter-Space Estimation Bounds & Consistency in Probability -/
private lemma frob_err_pt [Fintype m] [Fintype n] [DecidableEq n] {M : ℕ}
    {X : Fin M → EuclideanSpace ℝ n} {Y : Fin M → EuclideanSpace ℝ m}
    {G : Matrix n n ℝ} {C K_hat K_star : Matrix m n ℝ} {γ₀ lam : ℝ} (hlam : 0 ≤ lam)
    (hcoerc : IsGramCoercive (empGram X) γ₀)
    (hvar_hat : 0 ≤ ⟪K_hat * empGram X + lam • K_hat - empCross X Y, K_star - K_hat⟫_ℝ)
    (hvar_star : 0 ≤ ⟪K_star * G - C, K_hat - K_star⟫_ℝ) :
    ‖K_hat - K_star‖ ≤
      (γ₀ + lam)⁻¹ * (‖empCross X Y - C‖ + ‖K_star‖ * ‖empGram X - G‖ + lam * ‖K_star‖) := by
  have h1 := norm_sub_le_of_variational_of_isGramCoercive (isHermitian_empGram X) hcoerc hlam
    hvar_hat hvar_star
  have h2 : ‖(empCross X Y - C) - K_star * (empGram X - G)‖ ≤
      ‖empCross X Y - C‖ + ‖K_star‖ * ‖empGram X - G‖ :=
    (norm_sub_le _ _).trans (by linarith [frobenius_norm_mul K_star (empGram X - G)])
  exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (by linarith [hcoerc.1])))

private lemma frob_err_sq_pt [Fintype m] [Fintype n] [DecidableEq n] {M : ℕ}
    {X : Fin M → EuclideanSpace ℝ n} {Y : Fin M → EuclideanSpace ℝ m}
    {G : Matrix n n ℝ} {C K_hat K_star : Matrix m n ℝ} {γ₀ : ℝ}
    (hcoerc : IsGramCoercive (empGram X) γ₀)
    (hvar_hat : 0 ≤ ⟪K_hat * empGram X - empCross X Y, K_star - K_hat⟫_ℝ)
    (hvar_star : 0 ≤ ⟪K_star * G - C, K_hat - K_star⟫_ℝ) :
    ‖K_hat - K_star‖ ^ 2 ≤
      2 * γ₀⁻¹ ^ 2 * (‖empCross X Y - C‖ ^ 2 + ‖K_star‖ ^ 2 * ‖empGram X - G‖ ^ 2) := by
  have h1 := frob_err_pt (G := G) (C := C) le_rfl hcoerc
    (by simpa only [zero_smul, add_zero] using hvar_hat) hvar_star
  simp only [add_zero, zero_mul] at h1
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2; rw [mul_pow] at hsq
  nlinarith [sq_nonneg (‖empCross X Y - C‖ - ‖K_star‖ * ‖empGram X - G‖), sq_nonneg γ₀⁻¹]

private lemma markov_ofReal [IsFiniteMeasure μ] {f : Ω → ℝ} {t c : ℝ} (ht : 0 < t)
    (hf0 : ∀ ω, 0 ≤ f ω) (hf : Integrable f μ) (hbd : ∫ ω, f ω ∂μ ≤ c) :
    μ {ω | t ≤ f ω} ≤ ENNReal.ofReal (c / t) := by
  have hmark := (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hf0) hf t).trans hbd
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' ht).mpr hmark)

/-- `L²` parameter error bound via the uniform risk gap (`O(M^{-1/2})` in squared Frobenius norm)
for any approximate empirical risk minimizer under population Gram coercivity. -/
theorem integral_norm_sub_sq_le_of_uniform_gap [IsProbabilityMeasure μ] [Fintype m] [Fintype n]
    [DecidableEq n] {M : ℕ} (hM : 0 < M) {X : Fin M → Ω → EuclideanSpace ℝ n}
    {Y : Fin M → Ω → EuclideanSpace ℝ m} {X₀ : Ω → EuclideanSpace ℝ n}
    {Y₀ : Ω → EuclideanSpace ℝ m} {K_hat : Ω → Matrix m n ℝ} {K_star : Matrix m n ℝ}
    {Rx Ry B γ δ : ℝ} (hRx : 0 ≤ Rx) (hRy : 0 ≤ Ry) (hB : 0 ≤ B)
    (hXm : ∀ k, Measurable (X k)) (hYm : ∀ k, Measurable (Y k)) (hXb : ∀ k ω, ‖X k ω‖ ≤ Rx)
    (hYb : ∀ k ω, ‖Y k ω‖ ≤ Ry) (hX₀m : Measurable X₀) (hY₀m : Measurable Y₀)
    (hX₀b : ∀ ω, ‖X₀ ω‖ ≤ Rx) (hY₀b : ∀ ω, ‖Y₀ ω‖ ≤ Ry)
    (hind : Pairwise fun k l ↦ IndepFun (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X l ω, Y l ω)) μ)
    (hG : ∀ k, popGram μ (X k) = popGram μ X₀) (hC : ∀ k, popCross μ (X k) (Y k) = popCross μ X₀ Y₀)
    (he : ∀ k, popEnergy μ (Y k) = popEnergy μ Y₀) (hcoerc : IsGramCoercive (popGram μ X₀) γ)
    (hK_star_B : ‖K_star‖ ≤ B) (hKm : Measurable K_hat) (hK_hat_B : ∀ ω, ‖K_hat ω‖ ≤ B)
    (hvar : ∀ ω, 0 ≤ ⟪K_star * popGram μ X₀ - popCross μ X₀ Y₀, K_hat ω - K_star⟫_ℝ)
    (herm : ∀ ω, empiricalMatrixRisk (fun k ↦ X k ω) (fun k ↦ Y k ω) (K_hat ω) ≤
      empiricalMatrixRisk (fun k ↦ X k ω) (fun k ↦ Y k ω) K_star + δ) :
    ∫ ω, ‖K_hat ω - K_star‖ ^ 2 ∂μ ≤ (2 * ((Ry + B * Rx) ^ 2 / Real.sqrt M) + δ) / γ := by
  set U := fun ω ↦ unifRiskGapBound (fun k ↦ X k ω) (fun k ↦ Y k ω)
    (popGram μ X₀) (popCross μ X₀ Y₀) (popEnergy μ Y₀) B
  have hpt : ∀ ω, γ * ‖K_hat ω - K_star‖ ^ 2 ≤ 2 * U ω + δ := fun ω ↦ by
    have hex := popMatrixRisk_sub_ge_of_isGramCoercive hX₀m hY₀m hX₀b hY₀b hcoerc (hvar ω)
    have hg1 := (abs_le.mp (abs_empiricalMatrixRisk_sub_popMatrixRisk_le (μ := μ)
      (fun k ↦ X k ω) (fun k ↦ Y k ω) hX₀m hY₀m hX₀b hY₀b (hK_hat_B ω))).1
    have hg2 := (abs_le.mp (abs_empiricalMatrixRisk_sub_popMatrixRisk_le (μ := μ)
      (fun k ↦ X k ω) (fun k ↦ Y k ω) hX₀m hY₀m hX₀b hY₀b hK_star_B)).2; linarith [herm ω]
  have hintK : Integrable (fun ω ↦ ‖K_hat ω - K_star‖ ^ 2) μ := int_sq_of_abs (R := 2 * B)
    (measurable_frob (measurable_sub_const hKm K_star)) fun ω ↦ by
      rw [abs_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (by linarith [hK_hat_B ω, hK_star_B])
  have h1 : Integrable (fun ω ↦ |empEnergy (fun k ↦ Y k ω) - popEnergy μ Y₀|) μ := by
    simpa only [pow_one, unit_empEnergy_sub] using int_mean_pow (μ := μ) hM
      (A := fun k ω ↦ Matrix.of fun _ _ : Unit ↦ ‖Y k ω‖ ^ 2) (G := Matrix.of fun _ _ ↦
        popEnergy μ Y₀) (R := max Ry 0 ^ 2) (fun k ↦ Measurable.of_eval_matrix _ fun _ _ ↦
        (continuous_norm.pow 2).measurable.comp (hYm k)) (fun k ω ↦ by
        rw [frob_norm_unit, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) ((hYb k ω).trans (le_max_left _ _)) 2) 1
  have h2 : Integrable (fun ω ↦ ‖empCross (fun k ↦ X k ω) (fun k ↦ Y k ω) - popCross μ X₀ Y₀‖) μ :=
    by simpa only [pow_one] using int_empC (μ := μ) hM hXm hYm hXb hYb 1 (C := popCross μ X₀ Y₀)
  have h3 : Integrable (fun ω ↦ ‖empGram (fun k ↦ X k ω) - popGram μ X₀‖) μ := by
    simpa only [pow_one] using int_empG (μ := μ) hM hXm hXb 1 (G := popGram μ X₀)
  have hU : Integrable U μ := (h1.add (h2.const_mul _)).add (h3.const_mul _)
  have h2U : Integrable (fun ω ↦ 2 * U ω + δ) μ := (hU.const_mul 2).add (integrable_const δ)
  have hle : γ * ∫ ω, ‖K_hat ω - K_star‖ ^ 2 ∂μ ≤ 2 * ∫ ω, U ω ∂μ + δ := by
    rw [← integral_const_mul]
    exact (integral_mono (hintK.const_mul γ) h2U hpt).trans_eq (by
      rw [integral_add (hU.const_mul 2) (integrable_const δ), integral_const_mul, integral_const]
      simp)
  rw [le_div_iff₀' hcoerc.1]
  linarith [integral_unifRiskGapBound_le hM hRx hRy hB hXm hYm hXb hYb hind hG hC he]

section Estimation
variable [IsProbabilityMeasure μ] [Fintype m] [Fintype n] [DecidableEq n] {M : ℕ} (hM : 0 < M)
  {X : Fin M → Ω → EuclideanSpace ℝ n} {Y : Fin M → Ω → EuclideanSpace ℝ m}
  {K_hat : Ω → Matrix m n ℝ} {K_star : Matrix m n ℝ} {G : Matrix n n ℝ} {C : Matrix m n ℝ}
  {Rx Ry : ℝ} (hXm : ∀ k, Measurable (X k)) (hYm : ∀ k, Measurable (Y k))
  (hXb : ∀ k ω, ‖X k ω‖ ≤ Rx) (hYb : ∀ k ω, ‖Y k ω‖ ≤ Ry) (hRx : 0 ≤ Rx) (hRy : 0 ≤ Ry)
  (hind : Pairwise fun k l ↦ IndepFun (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X l ω, Y l ω)) μ)
  (hG : ∀ k, popGram μ (X k) = G) (hC : ∀ k, popCross μ (X k) (Y k) = C)
include hM hXm hYm hXb hYb hRx hRy hind hG hC
private lemma int_Z_le :
    ∫ ω, (‖empCross (fun k ↦ X k ω) (fun k ↦ Y k ω) - C‖ ^ 2 +
        ‖K_star‖ ^ 2 * ‖empGram (fun k ↦ X k ω) - G‖ ^ 2) ∂μ ≤
      ((Ry * Rx) ^ 2 + ‖K_star‖ ^ 2 * Rx ^ 4) / M := by
  rw [integral_add (int_empC (μ := μ) hM hXm hYm hXb hYb 2 (C := C))
    ((int_empG (μ := μ) hM hXm hXb 2 (G := G)).const_mul _), integral_const_mul]
  exact (add_le_add (integral_frobenius_empCross_sub_le hM hRx hRy hXm hYm hXb hYb hind hC).1
    (mul_le_mul_of_nonneg_left (integral_frobenius_empGram_sub_le hM hXm hXb
      (fun _ _ hkl ↦ (hind hkl).comp measurable_fst measurable_fst) hG).1 (sq_nonneg _))).trans_eq
    (by ring)
variable (hvar_star : ∀ ω, 0 ≤ ⟪K_star * G - C, K_hat ω - K_star⟫_ℝ)
include hvar_star
/-- **Sharp `O(M^{-1/2})` `L¹` Frobenius- and `ℓ²`-operator-norm estimation rates** under
empirical Gram coercivity (`lam ≥ 0`). -/
theorem integral_norm_sub_le_of_empirical_coercive {γ₀ lam : ℝ} (hlam : 0 ≤ lam) (hγ₀ : 0 < γ₀)
    (hKm : Measurable K_hat) (hcoerc : ∀ ω, IsGramCoercive (empGram fun k ↦ X k ω) γ₀)
    (hvar_hat : ∀ ω, 0 ≤ ⟪K_hat ω * empGram (fun k ↦ X k ω) + lam • K_hat ω -
      empCross (fun k ↦ X k ω) (fun k ↦ Y k ω), K_star - K_hat ω⟫_ℝ) :
    let bound := (γ₀ + lam)⁻¹ * ((Ry * Rx + ‖K_star‖ * Rx ^ 2) / Real.sqrt M + lam * ‖K_star‖)
    (∫ ω, ‖K_hat ω - K_star‖ ∂μ ≤ bound) ∧
      (∫ ω, ‖(toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans LinearMap.toContinuousLinearMap
        (K_hat ω - K_star)‖ ∂μ ≤ bound) := by
  intro bound
  have hintC : Integrable (fun ω ↦ ‖empCross (fun k ↦ X k ω) (fun k ↦ Y k ω) - C‖) μ := by
    simpa only [pow_one] using int_empC (μ := μ) hM hXm hYm hXb hYb 1 (C := C)
  have hintG : Integrable (fun ω ↦ ‖empGram (fun k ↦ X k ω) - G‖) μ := by
    simpa only [pow_one] using int_empG (μ := μ) hM hXm hXb 1 (G := G)
  have hintCG : Integrable (fun ω ↦ ‖empCross (fun k ↦ X k ω) (fun k ↦ Y k ω) - C‖ +
      ‖K_star‖ * ‖empGram (fun k ↦ X k ω) - G‖) μ := hintC.add (hintG.const_mul _)
  have hint_rhs : Integrable (fun ω ↦ (γ₀ + lam)⁻¹ *
      (‖empCross (fun k ↦ X k ω) (fun k ↦ Y k ω) - C‖ +
        ‖K_star‖ * ‖empGram (fun k ↦ X k ω) - G‖ + lam * ‖K_star‖)) μ :=
    (hintCG.add (integrable_const _)).const_mul _
  have hfro_int : Integrable (fun ω ↦ ‖K_hat ω - K_star‖) μ := hint_rhs.mono'
    (measurable_frob (measurable_sub_const hKm K_star)).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact frob_err_pt hlam (hcoerc ω) (hvar_hat ω) (hvar_star ω))
  have hfro_bd : ∫ ω, ‖K_hat ω - K_star‖ ∂μ ≤ bound := by
    have h1 := integral_mono hfro_int hint_rhs fun ω ↦
      frob_err_pt hlam (hcoerc ω) (hvar_hat ω) (hvar_star ω)
    rw [integral_const_mul, integral_add hintCG (integrable_const _),
      integral_add hintC (hintG.const_mul _), integral_const_mul, integral_const] at h1
    simp only [probReal_univ, one_smul] at h1
    have hCb := (integral_frobenius_empCross_sub_le hM hRx hRy hXm hYm hXb hYb hind hC).2
    have hGb := (integral_frobenius_empGram_sub_le hM hXm hXb
      (fun _ _ hkl ↦ (hind hkl).comp measurable_fst measurable_fst) hG).2
    exact h1.trans (mul_le_mul_of_nonneg_left (by
      have : Ry * Rx / Real.sqrt M + ‖K_star‖ * (Rx ^ 2 / Real.sqrt M) =
          (Ry * Rx + ‖K_star‖ * Rx ^ 2) / Real.sqrt M := by ring
      nlinarith [norm_nonneg K_star]) (by positivity))
  have hcont : Continuous fun A : m → n → ℝ ↦ ‖(toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
      LinearMap.toContinuousLinearMap (Matrix.of A)‖ := continuous_norm.comp
    ((toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
      LinearMap.toContinuousLinearMap).toLinearMap.continuous_of_finiteDimensional
  have hop : Integrable (fun ω ↦ ‖(toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
      LinearMap.toContinuousLinearMap (K_hat ω - K_star)‖) μ :=
    hfro_int.mono' (hcont.measurable.comp (measurable_sub_const hKm K_star)).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact norm_toEuclideanLin_clm_le_frobenius _)
  exact ⟨hfro_bd,
    (integral_mono hop hfro_int fun _ ↦ norm_toEuclideanLin_clm_le_frobenius _).trans hfro_bd⟩

/-- **Sharp `O(M⁻¹)` squared Frobenius-norm `L²` estimation rate** at `lam = 0` under empirical
Gram coercivity. -/
theorem integral_norm_sub_sq_le_of_empirical_coercive {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (hKm : Measurable K_hat) (hcoerc : ∀ ω, IsGramCoercive (empGram fun k ↦ X k ω) γ₀)
    (hvar_hat : ∀ ω, 0 ≤ ⟪K_hat ω * empGram (fun k ↦ X k ω) -
      empCross (fun k ↦ X k ω) (fun k ↦ Y k ω), K_star - K_hat ω⟫_ℝ) :
    ∫ ω, ‖K_hat ω - K_star‖ ^ 2 ∂μ ≤
      2 * γ₀⁻¹ ^ 2 * ((Ry * Rx) ^ 2 + ‖K_star‖ ^ 2 * Rx ^ 4) / M := by
  have hpt : ∀ ω, ‖K_hat ω - K_star‖ ^ 2 ≤ 2 * γ₀⁻¹ ^ 2 * (‖empCross (fun k ↦ X k ω)
      (fun k ↦ Y k ω) - C‖ ^ 2 + ‖K_star‖ ^ 2 * ‖empGram (fun k ↦ X k ω) - G‖ ^ 2) :=
    fun ω ↦ frob_err_sq_pt (hcoerc ω) (hvar_hat ω) (hvar_star ω)
  have hint_rhs : Integrable (fun ω ↦ 2 * γ₀⁻¹ ^ 2 * (‖empCross (fun k ↦ X k ω)
      (fun k ↦ Y k ω) - C‖ ^ 2 + ‖K_star‖ ^ 2 * ‖empGram (fun k ↦ X k ω) - G‖ ^ 2)) μ :=
    ((int_empC (μ := μ) hM hXm hYm hXb hYb 2 (C := C)).add
      ((int_empG (μ := μ) hM hXm hXb 2 (G := G)).const_mul _)).const_mul _
  have h1 := integral_mono (hint_rhs.mono' ((measurable_frob
    (measurable_sub_const hKm K_star)).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω))
    hint_rhs hpt
  rw [integral_const_mul] at h1
  exact h1.trans ((mul_le_mul_of_nonneg_left
    (int_Z_le hM hXm hYm hXb hYb hRx hRy hind hG hC (K_star := K_star)) (by positivity)).trans_eq
    (by ring))

/-- **Explicit `O(M⁻¹)` tail probability bound** under **population** Gram coercivity alone:
requires neither uniform boundedness `‖K_hat ω‖ ≤ B`, nor empirical coercivity, nor measurability
of `K_hat`. -/
theorem measure_ge_norm_sub_le_of_pop_coercive {γ ε : ℝ} (hε : 0 < ε) (hcoerc : IsGramCoercive G γ)
    (hvar_hat : ∀ ω, 0 ≤ ⟪K_hat ω * empGram (fun k ↦ X k ω) -
      empCross (fun k ↦ X k ω) (fun k ↦ Y k ω), K_star - K_hat ω⟫_ℝ) :
    μ {ω | ε ≤ ‖K_hat ω - K_star‖} ≤
      ENNReal.ofReal ((4 * Rx ^ 4 + 8 * ((Ry * Rx) ^ 2 + ‖K_star‖ ^ 2 * Rx ^ 4) / ε ^ 2) /
        (γ ^ 2 * M)) := by
  have hindX : Pairwise fun k l ↦ IndepFun (X k) (X l) μ :=
    fun _ _ hkl ↦ (hind hkl).comp measurable_fst measurable_fst
  have hγ : 0 < γ := hcoerc.1; have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  set E1 : Set Ω := {ω | (γ / 2) ^ 2 ≤ ‖empGram (fun k ↦ X k ω) - G‖ ^ 2}
  set Z : Ω → ℝ := fun ω ↦ ‖empCross (fun k ↦ X k ω) (fun k ↦ Y k ω) - C‖ ^ 2 +
    ‖K_star‖ ^ 2 * ‖empGram (fun k ↦ X k ω) - G‖ ^ 2
  set E2 : Set Ω := {ω | γ ^ 2 * ε ^ 2 / 8 ≤ Z ω}
  have hsub : {ω | ε ≤ ‖K_hat ω - K_star‖} ⊆ E1 ∪ E2 := fun ω hω ↦ by
    by_cases h1 : γ / 2 ≤ ‖empGram (fun k ↦ X k ω) - G‖
    · exact Or.inl (pow_le_pow_left₀ (by positivity) h1 2)
    · right; push Not at h1
      have hemp : IsGramCoercive (empGram fun k ↦ X k ω) (γ / 2) := by
        simpa [sub_half] using hcoerc.of_norm_sub_le h1.le (half_lt_self hγ)
      have hsq : ‖K_hat ω - K_star‖ ^ 2 ≤ (8 / γ ^ 2) * Z ω :=
        (frob_err_sq_pt hemp (hvar_hat ω) (hvar_star ω)).trans_eq
          (by rw [show 2 * (γ / 2)⁻¹ ^ 2 = 8 / γ ^ 2 by field_simp; ring])
      rw [Set.mem_ofPred_eq, div_le_iff₀ (by norm_num : (0 : ℝ) < 8)]
      nlinarith [mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hε.le hω 2).trans hsq) (sq_nonneg γ),
        show γ ^ 2 * ((8 / γ ^ 2) * Z ω) = 8 * Z ω by field_simp]
  have hE1 : μ E1 ≤ ENNReal.ofReal (4 * Rx ^ 4 / (γ ^ 2 * M)) :=
    (markov_ofReal (by positivity) (fun _ ↦ sq_nonneg _)
      (int_empG (μ := μ) hM hXm hXb 2 (G := G))
      (integral_frobenius_empGram_sub_le hM hXm hXb hindX hG).1).trans_eq
      (congrArg ENNReal.ofReal (by field_simp; ring))
  have hE2 : μ E2 ≤ ENNReal.ofReal (8 * ((Ry * Rx) ^ 2 + ‖K_star‖ ^ 2 * Rx ^ 4) /
      (γ ^ 2 * ε ^ 2 * M)) :=
    (markov_ofReal (by positivity) (fun _ ↦ add_nonneg (sq_nonneg _)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      ((int_empC (μ := μ) hM hXm hYm hXb hYb 2 (C := C)).add
        ((int_empG (μ := μ) hM hXm hXb 2 (G := G)).const_mul _))
      (int_Z_le hM hXm hYm hXb hYb hRx hRy hind hG hC (K_star := K_star))).trans_eq
      (congrArg ENNReal.ofReal (by field_simp))
  exact ((measure_mono hsub).trans (measure_union_le E1 E2)).trans <|
    (add_le_add hE1 hE2).trans_eq (by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; field_simp)
end Estimation

/-- **Consistency in probability**: under population Gram coercivity `IsGramCoercive G γ`, any
sequence of first-order optimal least-squares estimators converges in probability to `K_star` in
Frobenius norm (and hence also in Euclidean `ℓ²` operator norm). -/
theorem tendsto_measure_norm_sub_zero [IsProbabilityMeasure μ] [Fintype m] [Fintype n]
    [DecidableEq n] {X : (M : ℕ) → Fin M → Ω → EuclideanSpace ℝ n}
    {Y : (M : ℕ) → Fin M → Ω → EuclideanSpace ℝ m} {G : Matrix n n ℝ} {C : Matrix m n ℝ}
    {K_hat : (M : ℕ) → Ω → Matrix m n ℝ} {K_star : Matrix m n ℝ} {Rx Ry γ ε : ℝ}
    (hRx : 0 ≤ Rx) (hRy : 0 ≤ Ry) (hε : 0 < ε) (hXm : ∀ M k, Measurable (X M k))
    (hYm : ∀ M k, Measurable (Y M k)) (hXb : ∀ M k ω, ‖X M k ω‖ ≤ Rx)
    (hYb : ∀ M k ω, ‖Y M k ω‖ ≤ Ry)
    (hind : ∀ M, Pairwise fun k l ↦
      IndepFun (fun ω ↦ (X M k ω, Y M k ω)) (fun ω ↦ (X M l ω, Y M l ω)) μ)
    (hG : ∀ M k, popGram μ (X M k) = G) (hC : ∀ M k, popCross μ (X M k) (Y M k) = C)
    (hcoerc : IsGramCoercive G γ)
    (hvar_hat : ∀ M ω, 0 ≤ ⟪K_hat M ω * empGram (fun k ↦ X M k ω) -
      empCross (fun k ↦ X M k ω) (fun k ↦ Y M k ω), K_star - K_hat M ω⟫_ℝ)
    (hvar_star : ∀ M ω, 0 ≤ ⟪K_star * G - C, K_hat M ω - K_star⟫_ℝ) :
    Tendsto (fun M ↦ μ {ω | ε ≤ ‖K_hat M ω - K_star‖}) atTop (𝓝 0) := by
  set Kconst := (4 * Rx ^ 4 + 8 * ((Ry * Rx) ^ 2 + ‖K_star‖ ^ 2 * Rx ^ 4) / ε ^ 2) / γ ^ 2
  have henn : Tendsto (fun M : ℕ ↦ ENNReal.ofReal (Kconst / (M : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds henn
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  exact (measure_ge_norm_sub_le_of_pop_coercive hM (hXm M) (hYm M) (hXb M) (hYb M) hRx hRy
    (hind M) (hG M) (hC M) (hvar_star M) hε hcoerc (hvar_hat M)).trans_eq
    (congrArg ENNReal.ofReal (by simp only [Kconst]; ring))
end ConcentrationAndGeneralization
end ProbabilityTheory
