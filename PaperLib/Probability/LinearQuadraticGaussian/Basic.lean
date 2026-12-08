module

public import PaperLib.Optimization.Control.Riccati.Basic
public import PaperLib.Probability.Filtering.EnsembleFilter
public import PaperLib.Probability.Filtering.KalmanRecursion

/-!
# Finite-Horizon LQG Moments, Riccati Decoupling, and Predictor Kalman Bounds

Reusable Layer 3 foundations for finite-horizon linear-quadratic-Gaussian (LQG) control and
predictor-form Kalman filtering, built directly on `Matrix.lqrControlHessian`, `Matrix.lqrGain`,
`Matrix.riccatiStep`, `Matrix.riccatiIter`, `ProbabilityTheory.kalmanInnovCov`,
`ProbabilityTheory.kalmanFilterGain`, `ProbabilityTheory.kalmanCovarianceStep`,
`ProbabilityTheory.vecMean`, `ProbabilityTheory.vecCov`, `ProbabilityTheory.IsVecUncorrelated`,
`ProbabilityTheory.ensembleMean`, and `ProbabilityTheory.ensembleCovarianceMatrix`:

1. **Vector raw second moments, cross-covariance, and quadratic expectations**: raw second-moment
   matrix `ProbabilityTheory.vecSecondMoment`, algebraic mean-covariance decomposition
   `ProbabilityTheory.algSecondMomentMatrix`, the expectation identity
   $\mathbb{E}[X^\top Q X] = \mathrm{tr}(Q\,\mathrm{Cov}(X)) + \mathbb{E}[X]^\top Q \mathbb{E}[X]$,
   and cross-covariance `ProbabilityTheory.vecCrossCov` with block-matrix assembly.
2. **Unbiasedness of Bessel-corrected ensemble moments**: mean unbiasedness
   `ProbabilityTheory.vecMean_ensembleMean` and covariance unbiasedness
   `ProbabilityTheory.integral_ensembleCovarianceMatrix` for pairwise uncorrelated ensembles of
   size $K \ge 2$.
3. **Time-varying finite-horizon LQR recursion, scaling invariance, and block decoupling**:
   scalar-scaling identities for matrix inverses, LQR gains, and Riccati steps; backward
   time-varying cost-to-go recursion `ProbabilityTheory.lqrCostToGoTV` linked to
   `Matrix.riccatiIter`; and block-diagonal decoupling under independent nonzero scalar rescaling.
4. **Predictor Kalman filter recursion, trace optimality, and observation-noise compensation**:
   predictor gain `ProbabilityTheory.predictorKalmanGain`, time-varying error covariance
   `ProbabilityTheory.predictorKalmanCovTV`, candidate-gain completion of squares, Loewner and
   unique trace optimality, `ProbabilityTheory.posSemidef_predictorKalmanNoise_le`, and the sharp
   scalar quarter bound.
5. **Stacked closed-loop transition matrix**: `ProbabilityTheory.closedLoopTransitionMatrix`,
   proving invariance of the mean diagonal and separation of the estimation error.

## Main declarations

- `ProbabilityTheory.vecSecondMoment`, `ProbabilityTheory.algSecondMomentMatrix`,
  `ProbabilityTheory.vecSecondMoment_eq_algSecondMomentMatrix`,
  `ProbabilityTheory.integral_dotProduct_mulVec_eq_trace_vecSecondMoment`,
  `ProbabilityTheory.integral_dotProduct_mulVec_eq_trace_add`,
  `ProbabilityTheory.vecCrossCov`, `ProbabilityTheory.vecCov_sum_eq_fromBlocks`.
- `ProbabilityTheory.vecMean_ensembleMean`, `ProbabilityTheory.integral_ensembleCovarianceMatrix`.
- `ProbabilityTheory.matrix_inv_smul_real`, `ProbabilityTheory.lqrControlHessian_smul`,
  `ProbabilityTheory.lqrGain_smul`, `ProbabilityTheory.riccatiStep_smul`,
  `ProbabilityTheory.lqrCostToGoTV`, `ProbabilityTheory.posSemidef_lqrCostToGoTV`,
  `ProbabilityTheory.isSymm_lqrCostToGoTV`, `ProbabilityTheory.lqrCostToGoTV_smul`,
  `ProbabilityTheory.lqrCostToGoTV_const_eq_riccatiIter`,
  `ProbabilityTheory.lqrGain_fromBlocks`, `ProbabilityTheory.riccatiStep_fromBlocks`,
  `ProbabilityTheory.lqrCostToGoTV_fromBlocks`,
  `ProbabilityTheory.lqrGain_lqrCostToGoTV_fromBlocks_independent_smul`.
- `ProbabilityTheory.predictorKalmanGain`, `ProbabilityTheory.predictorKalmanCovTV`,
  `ProbabilityTheory.predictorKalmanCandidateStep`,
  `ProbabilityTheory.predictorKalmanCandidateStep_eq_kalmanCovarianceStep_add`,
  `ProbabilityTheory.posSemidef_predictorKalmanCandidateStep_sub`,
  `ProbabilityTheory.trace_kalmanCovarianceStep_le_predictorKalmanCandidateStep`,
  `ProbabilityTheory.trace_predictorKalmanCandidateStep_eq_iff`,
  `ProbabilityTheory.posDef_inv_sub_inv_add_mul_inv_add`,
  `ProbabilityTheory.posSemidef_inv_sub_inv_add_mul_inv_add`,
  `ProbabilityTheory.posSemidef_predictorKalmanNoise_le`,
  `ProbabilityTheory.kalmanNoise_scalar_le_div_four`,
  `ProbabilityTheory.kalmanNoise_scalar_eq_div_four_iff`.
- `ProbabilityTheory.closedLoopTransitionMatrix`,
  `ProbabilityTheory.closedLoopTransitionMatrix_mulVec`,
  `ProbabilityTheory.closedLoopTransitionMatrix_mulVec_diag`,
  `ProbabilityTheory.closedLoopTransitionMatrix_mulVec_sub`.
- Non-vacuity witnesses: `ProbabilityTheory.exists_vecSecondMoment_nontrivial_fin_two`,
  `ProbabilityTheory.exists_predictorKalmanNoise_le_fin_two`,
  `ProbabilityTheory.exists_lqrGain_fromBlocks_independent_smul_fin_two`.
-/

@[expose] public section

open scoped Matrix

namespace ProbabilityTheory

/-! ### Section 1: Vector raw second moments, cross-covariance, and quadratic expectations -/

section VectorMomentsAndCrossCov

open MeasureTheory

variable {Ω ι ι' κ : Type*} [MeasurableSpace Ω]

/-- Coordinatewise raw second-moment matrix
$\mathbb{E}_P[X X^\top]_{i,j} = \int_\Omega X(\omega)_i X(\omega)_j \, dP(\omega)$. -/
noncomputable def vecSecondMoment (P : Measure Ω) (X : Ω → ι → ℝ) : Matrix ι ι ℝ :=
  fun i j ↦ ∫ ω, X ω i * X ω j ∂P

/-- Definitional formula for `vecSecondMoment P X`. -/
lemma vecSecondMoment_def (P : Measure Ω) (X : Ω → ι → ℝ) :
    vecSecondMoment P X = fun i j ↦ ∫ ω, X ω i * X ω j ∂P := rfl

/-- Entry `(i, j)` of `vecSecondMoment P X`. -/
@[simp, grind =] lemma vecSecondMoment_apply (P : Measure Ω) (X : Ω → ι → ℝ) (i j : ι) :
    vecSecondMoment P X i j = ∫ ω, X ω i * X ω j ∂P := rfl

/-- Symmetry of the raw second-moment matrix `vecSecondMoment P X`. -/
theorem isSymm_vecSecondMoment (P : Measure Ω) (X : Ω → ι → ℝ) :
    (vecSecondMoment P X).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simp only [vecSecondMoment_apply, mul_comm]

/-- Positive semidefiniteness of `vecSecondMoment P X` for coordinatewise $L^2(P)$ vectors. -/
theorem posSemidef_vecSecondMoment [Finite ι] {P : Measure Ω} {X : Ω → ι → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) : (vecSecondMoment P X).PosSemidef := by
  cases nonempty_fintype ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_vecSecondMoment P X)) fun x ↦ ?_
  have hint : ∀ i j : ι, Integrable (fun ω ↦ x i * (X ω i * X ω j) * x j) P :=
    fun i j ↦ (((hX i).integrable_mul (hX j)).const_mul (x i)).mul_const (x j)
  have hquad : star x ⬝ᵥ (vecSecondMoment P X *ᵥ x) =
      ∫ ω, (∑ i : ι, x i * X ω i) * (∑ j : ι, x j * X ω j) ∂P := by
    have hpt : (fun ω ↦ (∑ i : ι, x i * X ω i) * (∑ j : ι, x j * X ω j)) =
        fun ω ↦ ∑ i : ι, ∑ j : ι, x i * (X ω i * X ω j) * x j := by
      ext ω; simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpt, integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
    simp only [star_trivial, dotProduct, Matrix.mulVec, vecSecondMoment_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_mul_const, integral_const_mul]; ring
  rw [hquad]; exact integral_nonneg fun _ ↦ mul_self_nonneg _

/-- Raw second-moment matrix of the identically zero random vector. -/
@[simp] lemma vecSecondMoment_zero (P : Measure Ω) : vecSecondMoment P (0 : Ω → ι → ℝ) = 0 := by
  ext i j; simp [vecSecondMoment_apply]

/-- On a probability space, `vecSecondMoment` of a constant vector `c` is `Matrix.vecMulVec c c`. -/
@[simp] lemma vecSecondMoment_const (P : Measure Ω) [IsProbabilityMeasure P] (c : ι → ℝ) :
    vecSecondMoment P (fun _ ↦ c) = Matrix.vecMulVec c c := by
  ext i j; simp [vecSecondMoment_apply, Matrix.vecMulVec_apply]

/-- Linear equivariance $\mathbb{E}[(A X)(A X)^\top] = A\,\mathbb{E}[X X^\top]\,A^\top$. -/
theorem vecSecondMoment_mulVec [Fintype ι] {P : Measure Ω} (A : Matrix ι' ι ℝ)
    {X : Ω → ι → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) :
    vecSecondMoment P (fun ω ↦ A *ᵥ X ω) = A * vecSecondMoment P X * Aᵀ := by
  ext i' j'
  have hint : ∀ a b : ι, Integrable (fun ω ↦ A i' a * (X ω a * X ω b) * A j' b) P :=
    fun a b ↦ (((hX a).integrable_mul (hX b)).const_mul (A i' a)).mul_const (A j' b)
  have hpt : (fun ω ↦ (A *ᵥ X ω) i' * (A *ᵥ X ω) j') =
      fun ω ↦ ∑ b : ι, ∑ a : ι, A i' a * (X ω a * X ω b) * A j' b := by
    ext ω; simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  rw [vecSecondMoment_apply, hpt, integral_finsetSum Finset.univ fun b _ ↦
    integrable_finsetSum Finset.univ fun a _ ↦ hint a b]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, vecSecondMoment_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun a _ ↦ hint a b]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_mul_const, integral_const_mul]

/-- Algebraic second-moment matrix $\Omega + m m^\top$ for mean `m` and covariance `Ωm`. -/
def algSecondMomentMatrix (m : ι → ℝ) (Ωm : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Ωm + Matrix.vecMulVec m m

/-- Definitional formula for `algSecondMomentMatrix m Ωm`. -/
lemma algSecondMomentMatrix_def (m : ι → ℝ) (Ωm : Matrix ι ι ℝ) :
    algSecondMomentMatrix m Ωm = Ωm + Matrix.vecMulVec m m := rfl

/-- Entry `(i, j)` of `algSecondMomentMatrix m Ωm`. -/
@[simp, grind =] lemma algSecondMomentMatrix_apply (m : ι → ℝ) (Ωm : Matrix ι ι ℝ) (i j : ι) :
    algSecondMomentMatrix m Ωm i j = Ωm i j + m i * m j := rfl

/-- Symmetry of `algSecondMomentMatrix m Ωm` whenever `Ωm` is symmetric. -/
theorem isSymm_algSecondMomentMatrix (m : ι → ℝ) {Ωm : Matrix ι ι ℝ} (hΩ : Ωm.IsSymm) :
    (algSecondMomentMatrix m Ωm).IsSymm :=
  hΩ.add (Matrix.IsSymm.ext fun i j ↦ by simp only [Matrix.vecMulVec_apply, mul_comm])

/-- Positive semidefiniteness of `algSecondMomentMatrix m Ωm` when `Ωm` is positive
semidefinite. -/
theorem posSemidef_algSecondMomentMatrix (m : ι → ℝ) {Ωm : Matrix ι ι ℝ}
    (hΩ : Ωm.PosSemidef) : (algSecondMomentMatrix m Ωm).PosSemidef := by
  rw [algSecondMomentMatrix_def]
  exact hΩ.add (by simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star m)

/-- Trace identity $\mathrm{tr}(Q(\Omega + m m^\top)) = \mathrm{tr}(Q \Omega) + m^\top Q m$. -/
theorem trace_mul_algSecondMomentMatrix [Fintype ι] (Q : Matrix ι ι ℝ) (m : ι → ℝ)
    (Ωm : Matrix ι ι ℝ) :
    (Q * algSecondMomentMatrix m Ωm).trace = (Q * Ωm).trace + m ⬝ᵥ (Q *ᵥ m) := by
  rw [algSecondMomentMatrix_def, Matrix.mul_add, Matrix.trace_add]; congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Second-moment decomposition $\mathbb{E}[X X^\top] = \mathrm{Cov}(X) +
\mathbb{E}[X]\mathbb{E}[X]^\top$ on a probability space. -/
theorem vecSecondMoment_eq_algSecondMomentMatrix {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ι → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) :
    vecSecondMoment P X = algSecondMomentMatrix (vecMean P X) (vecCov P X) := by
  ext i j
  rw [vecSecondMoment_apply, algSecondMomentMatrix_apply, vecCov_apply, vecMean_apply,
    vecMean_apply, covariance_eq_sub (hX i) (hX j)]
  simp only [Pi.mul_apply]; ring

/-- Quadratic expectation in terms of the raw second-moment matrix:
$\mathbb{E}[X^\top Q X] = \mathrm{tr}(Q\,\mathbb{E}[X X^\top])$. -/
theorem integral_dotProduct_mulVec_eq_trace_vecSecondMoment [Fintype ι] {P : Measure Ω}
    (Q : Matrix ι ι ℝ) {X : Ω → ι → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) :
    ∫ ω, X ω ⬝ᵥ (Q *ᵥ X ω) ∂P = (Q * vecSecondMoment P X).trace := by
  have hint : ∀ i j : ι, Integrable (fun ω ↦ Q i j * (X ω j * X ω i)) P :=
    fun i j ↦ ((hX j).integrable_mul (hX i)).const_mul (Q i j)
  have hpt : (fun ω ↦ X ω ⬝ᵥ (Q *ᵥ X ω)) =
      fun ω ↦ ∑ i : ι, ∑ j : ι, Q i j * (X ω j * X ω i) := by
    ext ω; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpt, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecSecondMoment_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint i j]
  exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul (Q i j) _

/-- Quadratic expectation decomposition
$\mathbb{E}[X^\top Q X] = \mathrm{tr}(Q\,\mathrm{Cov}(X)) + \mathbb{E}[X]^\top Q \mathbb{E}[X]$
for coordinatewise $L^2(P)$ random vectors on a probability space. -/
theorem integral_dotProduct_mulVec_eq_trace_add [Fintype ι] {P : Measure Ω}
    [IsProbabilityMeasure P] (Q : Matrix ι ι ℝ) {X : Ω → ι → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) :
    ∫ ω, X ω ⬝ᵥ (Q *ᵥ X ω) ∂P = (Q * vecCov P X).trace + vecMean P X ⬝ᵥ (Q *ᵥ vecMean P X) := by
  rw [integral_dotProduct_mulVec_eq_trace_vecSecondMoment Q hX,
    vecSecondMoment_eq_algSecondMomentMatrix hX, trace_mul_algSecondMomentMatrix]

/-- Coordinatewise cross-covariance matrix
$\mathrm{Cov}_P(X, Y)_{i,j} = \mathrm{cov}_P(X_i, Y_j)$. -/
noncomputable def vecCrossCov (P : Measure Ω) (X : Ω → ι → ℝ) (Y : Ω → κ → ℝ) :
    Matrix ι κ ℝ := fun i j ↦ cov[fun ω ↦ X ω i, fun ω ↦ Y ω j; P]

/-- Definitional formula for `vecCrossCov P X Y`. -/
lemma vecCrossCov_def (P : Measure Ω) (X : Ω → ι → ℝ) (Y : Ω → κ → ℝ) :
    vecCrossCov P X Y = fun i j ↦ cov[fun ω ↦ X ω i, fun ω ↦ Y ω j; P] := rfl

/-- Entry `(i, j)` of `vecCrossCov P X Y`. -/
@[simp, grind =] lemma vecCrossCov_apply (P : Measure Ω) (X : Ω → ι → ℝ) (Y : Ω → κ → ℝ)
    (i : ι) (j : κ) : vecCrossCov P X Y i j = cov[fun ω ↦ X ω i, fun ω ↦ Y ω j; P] := rfl

/-- Transposition swaps the arguments of `vecCrossCov`: $\mathrm{Cov}(X, Y)^\top =
\mathrm{Cov}(Y, X)$. -/
theorem vecCrossCov_transpose (P : Measure Ω) (X : Ω → ι → ℝ) (Y : Ω → κ → ℝ) :
    (vecCrossCov P X Y)ᵀ = vecCrossCov P Y X :=
  Matrix.ext fun j i ↦ covariance_comm (fun ω ↦ X ω i) (fun ω ↦ Y ω j)

/-- Self cross-covariance coincides with `vecCov`. -/
@[simp] lemma vecCrossCov_self (P : Measure Ω) (X : Ω → ι → ℝ) :
    vecCrossCov P X X = vecCov P X := rfl

/-- Vanishing of `vecCrossCov P X Y` is equivalent to `IsVecUncorrelated P X Y`. -/
theorem vecCrossCov_eq_zero_iff (P : Measure Ω) (X : Ω → ι → ℝ) (Y : Ω → κ → ℝ) :
    vecCrossCov P X Y = 0 ↔ IsVecUncorrelated P X Y :=
  ⟨fun h i j ↦ by simpa [vecCrossCov_apply] using congrFun (congrFun h i) j,
   fun h ↦ Matrix.ext fun i j ↦ h i j⟩

/-- Uncorrelated random vectors have zero cross-covariance matrix. -/
theorem vecCrossCov_eq_zero_of_isVecUncorrelated {P : Measure Ω} {X : Ω → ι → ℝ}
    {Y : Ω → κ → ℝ} (h : IsVecUncorrelated P X Y) : vecCrossCov P X Y = 0 :=
  (vecCrossCov_eq_zero_iff P X Y).mpr h

/-- Block-matrix covariance of a stacked random vector `Sum.elim (X ω) (Y ω)`. -/
theorem vecCov_sum_eq_fromBlocks (P : Measure Ω) (X : Ω → ι → ℝ) (Y : Ω → κ → ℝ) :
    vecCov P (fun ω ↦ Sum.elim (X ω) (Y ω)) =
      Matrix.fromBlocks (vecCov P X) (vecCrossCov P X Y) (vecCrossCov P Y X) (vecCov P Y) := by
  ext (i | i) (j | j) <;> rfl

end VectorMomentsAndCrossCov

/-! ### Section 2: Unbiasedness of Bessel-corrected ensemble moments -/

section EnsembleUnbiasedness

open MeasureTheory

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- Unbiasedness of the empirical ensemble mean: for $K \ne 0$ coordinatewise integrable random
vectors sharing common mean `m`, the expectation of `ensembleMean` equals `m`. -/
theorem vecMean_ensembleMean {K : ℕ} (hK : K ≠ 0) {P : Measure Ω}
    {X : Fin K → Ω → ι → ℝ} {m : ι → ℝ}
    (hInt : ∀ k i, Integrable (fun ω ↦ X k ω i) P)
    (hMean : ∀ k, vecMean P (X k) = m) :
    vecMean P (fun ω ↦ ensembleMean (fun k ↦ X k ω)) = m := by
  have hKNe : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
  ext i
  simp only [vecMean_apply, ensembleMean_apply]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hInt k i]
  have hterm : ∀ k : Fin K, ∫ ω, X k ω i ∂P = m i := fun k ↦ by
    simpa [vecMean_apply] using congrFun (hMean k) i
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hKNe, one_mul]

/-- Unbiasedness of the Bessel-corrected sample covariance `ensembleCovarianceMatrix`: for
$K \ge 2$ pairwise uncorrelated coordinatewise $L^2(P)$ random vectors sharing mean `m` and
covariance `Ωm`, the entrywise expectation of `ensembleCovarianceMatrix` equals `Ωm`. -/
theorem integral_ensembleCovarianceMatrix {K : ℕ} (hK : 2 ≤ K) {P : Measure Ω}
    [IsFiniteMeasure P] {X : Fin K → Ω → ι → ℝ} {m : ι → ℝ} {Ωm : Matrix ι ι ℝ}
    (hLp : ∀ k i, MemLp (fun ω ↦ X k ω i) 2 P)
    (hMean : ∀ k, vecMean P (X k) = m) (hCov : ∀ k, vecCov P (X k) = Ωm)
    (hUncorr : ∀ k l : Fin K, k ≠ l → IsVecUncorrelated P (X k) (X l)) (i j : ι) :
    ∫ ω, ensembleCovarianceMatrix (fun k ↦ X k ω) i j ∂P = Ωm i j := by
  have hKNe : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hKSubNe : (K : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  let Y : Fin K → Ω → ι → ℝ := fun k ω x ↦ X k ω x - m x
  have hYLp : ∀ k x, MemLp (fun ω ↦ Y k ω x) 2 P :=
    fun k x ↦ (hLp k x).sub (memLp_const (m x))
  have hYInt : ∀ k l : Fin K, Integrable (fun ω ↦ Y k ω i * Y l ω j) P :=
    fun k l ↦ (hYLp k i).integrable_mul (hYLp l j)
  have hMean_at : ∀ k x, ∫ ω, X k ω x ∂P = m x :=
    fun k x ↦ by simpa [vecMean_apply] using congrFun (hMean k) x
  have hYProdInt : ∀ k l : Fin K,
      ∫ ω, Y k ω i * Y l ω j ∂P = if k = l then Ωm i j else 0 := by
    intro k l
    have hcov : ∫ ω, Y k ω i * Y l ω j ∂P = cov[fun ω ↦ X k ω i, fun ω ↦ X l ω j; P] := by
      simp only [Y, covariance, hMean_at]
    rw [hcov]; split_ifs with hkl
    · subst hkl; simpa [vecCov_apply] using congrFun (congrFun (hCov k) i) j
    · exact hUncorr k l hkl i j
  have hpt : (fun ω ↦ ∑ k : Fin K,
        (X k ω i - ensembleMean (fun l ↦ X l ω) i) *
          (X k ω j - ensembleMean (fun l ↦ X l ω) j)) =
      fun ω ↦ (∑ k : Fin K, Y k ω i * Y k ω j) -
        (K : ℝ)⁻¹ * ∑ k : Fin K, ∑ l : Fin K, Y k ω i * Y l ω j := by
    ext ω
    have hshift : ∀ (k : Fin K) (x : ι),
        X k ω x - ensembleMean (fun l ↦ X l ω) x =
          Y k ω x - (K : ℝ)⁻¹ * ∑ l : Fin K, Y l ω x := by
      intro k x
      simp only [Y, ensembleMean_apply, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub]
      rw [← mul_assoc, inv_mul_cancel₀ hKNe, one_mul]; ring
    simp_rw [hshift]
    set S₁ : ℝ := ∑ k : Fin K, Y k ω i; set S₂ : ℝ := ∑ l : Fin K, Y l ω j
    have hexp : ∑ k : Fin K, (Y k ω i - (K : ℝ)⁻¹ * S₁) * (Y k ω j - (K : ℝ)⁻¹ * S₂) =
        (∑ k : Fin K, Y k ω i * Y k ω j) - (K : ℝ)⁻¹ * S₁ * S₂ - (K : ℝ)⁻¹ * S₁ * S₂ +
          (K : ℝ) * (((K : ℝ)⁻¹ * S₁) * ((K : ℝ)⁻¹ * S₂)) := by
      have h1 : ∀ k : Fin K,
          (Y k ω i - (K : ℝ)⁻¹ * S₁) * (Y k ω j - (K : ℝ)⁻¹ * S₂) =
            Y k ω i * Y k ω j - Y k ω i * ((K : ℝ)⁻¹ * S₂) -
              ((K : ℝ)⁻¹ * S₁) * Y k ω j + ((K : ℝ)⁻¹ * S₁) * ((K : ℝ)⁻¹ * S₂) :=
        fun _ ↦ by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [S₁, S₂]; ring
    have hdouble : ∑ k : Fin K, ∑ l : Fin K, Y k ω i * Y l ω j = S₁ * S₂ := by
      dsimp only [S₁, S₂]; simp only [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    have hcancel : (K : ℝ) * (((K : ℝ)⁻¹ * S₁) * ((K : ℝ)⁻¹ * S₂)) = (K : ℝ)⁻¹ * (S₁ * S₂) := by
      calc (K : ℝ) * (((K : ℝ)⁻¹ * S₁) * ((K : ℝ)⁻¹ * S₂))
          = ((K : ℝ) * (K : ℝ)⁻¹) * ((K : ℝ)⁻¹ * (S₁ * S₂)) := by ring
        _ = (K : ℝ)⁻¹ * (S₁ * S₂) := by rw [mul_inv_cancel₀ hKNe, one_mul]
    rw [hexp, hdouble, hcancel]; ring
  simp only [ensembleCovarianceMatrix_apply]
  rw [integral_const_mul, hpt]
  have hInt1 : Integrable (fun ω ↦ ∑ k : Fin K, Y k ω i * Y k ω j) P :=
    integrable_finsetSum Finset.univ fun k _ ↦ hYInt k k
  have hInt2 : Integrable (fun ω ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, ∑ l : Fin K, Y k ω i * Y l ω j) P :=
    (integrable_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦ hYInt k l).const_mul _
  rw [integral_sub hInt1 hInt2, integral_const_mul,
    integral_finsetSum Finset.univ fun k _ ↦ hYInt k k,
    integral_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦ hYInt k l]
  have hsum1 : ∑ k : Fin K, ∫ ω, Y k ω i * Y k ω j ∂P = (K : ℝ) * Ωm i j := by
    simp only [hYProdInt, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hsum2 : ∑ k : Fin K, ∫ ω, (∑ l : Fin K, Y k ω i * Y l ω j) ∂P = (K : ℝ) * Ωm i j := by
    calc ∑ k : Fin K, ∫ ω, (∑ l : Fin K, Y k ω i * Y l ω j) ∂P
        = ∑ k : Fin K, ∑ l : Fin K, ∫ ω, Y k ω i * Y l ω j ∂P :=
            Finset.sum_congr rfl fun k _ ↦ integral_finsetSum Finset.univ fun l _ ↦ hYInt k l
      _ = ∑ k : Fin K, ∑ l : Fin K, (if k = l then Ωm i j else 0) :=
            Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ hYProdInt k l
      _ = ∑ k : Fin K, Ωm i j := Finset.sum_congr rfl fun k _ ↦ by simp
      _ = (K : ℝ) * Ωm i j := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum1, hsum2, ← mul_assoc, inv_mul_cancel₀ hKNe, one_mul,
    show (K : ℝ) * Ωm i j - Ωm i j = ((K : ℝ) - 1) * Ωm i j by ring,
    ← mul_assoc, inv_mul_cancel₀ hKSubNe, one_mul]

end EnsembleUnbiasedness

/-! ### Section 3: Time-varying finite-horizon LQR recursion, scaling, and block decoupling -/

section TimeVaryingLQRAndDecoupling

private lemma nat_backward_ind {N : ℕ} {P : ℕ → Prop} (hge : ∀ t, N ≤ t → P t)
    (hstep : ∀ t, t < N → P (t + 1) → P t) : ∀ t, P t := by
  suffices ∀ d t, N - t = d → P t from fun t ↦ this (N - t) t rfl
  intro d; induction d with
  | zero => intro t ht; exact hge t (Nat.sub_eq_zero_iff_le.mp ht)
  | succ d ih => intro t ht; exact hstep t (by omega) (ih (t + 1) (by omega))

private lemma isUnit_smul_real {n : Type*} [Fintype n] [DecidableEq n] {α : ℝ} (hα : α ≠ 0)
    {M : Matrix n n ℝ} (hM : IsUnit M) : IsUnit (α • M) := by
  rw [Matrix.isUnit_iff_isUnit_det] at hM ⊢
  rw [Matrix.det_smul, isUnit_iff_ne_zero]
  exact mul_ne_zero (pow_ne_zero _ hα) (isUnit_iff_ne_zero.mp hM)

/-- Scalar inverse equivariance $(\alpha M)^{-1} = \alpha^{-1} M^{-1}$ over $\mathbb{R}$ for every
nonzero scalar $\alpha$ and arbitrary (singular or nonsingular) square matrix $M$. -/
theorem matrix_inv_smul_real {n : Type*} [Fintype n] [DecidableEq n] {α : ℝ} (hα : α ≠ 0)
    (M : Matrix n n ℝ) : (α • M)⁻¹ = α⁻¹ • M⁻¹ := by
  by_cases hM : IsUnit M.det
  · refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hα, one_smul,
      Matrix.nonsing_inv_mul _ hM]
  · have hαM : ¬ IsUnit (α • M).det := by
      rw [Matrix.det_smul, isUnit_iff_ne_zero]
      intro hne; exact hM (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hne))
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hαM, Matrix.nonsing_inv_apply_not_isUnit _ hM,
      smul_zero]

section ScalarScalingLQR

variable {n m : Type*} [Fintype n]

/-- Homogeneity of `Matrix.lqrControlHessian` under scalar multiplication of $(R, P)$. -/
theorem lqrControlHessian_smul (B : Matrix n m ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ)
    (α : ℝ) :
    Matrix.lqrControlHessian B (α • R) (α • P) = α • Matrix.lqrControlHessian B R P := by
  rw [Matrix.lqrControlHessian_def, Matrix.lqrControlHessian_def, Matrix.mul_smul,
    Matrix.smul_mul, smul_add]

/-- Scalar scaling invariance of the LQR feedback gain `Matrix.lqrGain` for any nonzero $\alpha$. -/
theorem lqrGain_smul [Fintype m] [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) {α : ℝ} (hα : α ≠ 0) :
    Matrix.lqrGain A B (α • R) (α • P) = Matrix.lqrGain A B R P := by
  rw [Matrix.lqrGain_def, Matrix.lqrGain_def, lqrControlHessian_smul, matrix_inv_smul_real hα,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_mul_cancel₀ hα, one_smul]

/-- Homogeneity of `Matrix.riccatiStep` under nonzero scalar rescaling of $(Q, R, P)$. -/
theorem riccatiStep_smul [Fintype m] [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) {α : ℝ} (hα : α ≠ 0) :
    Matrix.riccatiStep A B (α • Q) (α • R) (α • P) = α • Matrix.riccatiStep A B Q R P := by
  rw [Matrix.riccatiStep_def, Matrix.riccatiStep_def, lqrControlHessian_smul,
    matrix_inv_smul_real hα]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_add, smul_sub]
  rw [show α * (α⁻¹ * α) = α by rw [inv_mul_cancel₀ hα, mul_one]]

end ScalarScalingLQR

section TimeVaryingCostToGo

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- Backward time-varying finite-horizon LQR cost-to-go recursion $P_t$: equals `QN` for
$t \ge N$ and `Matrix.riccatiStep (A t) (B t) (Q t) (R t) (P_{t+1})` for $t < N$. -/
noncomputable def lqrCostToGoTV (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) (t : ℕ) :
    Matrix n n ℝ :=
  if _ : t < N then
    Matrix.riccatiStep (A t) (B t) (Q t) (R t) (lqrCostToGoTV A B Q R QN N (t + 1))
  else QN
termination_by N - t

/-- Definitional piecewise formula for `lqrCostToGoTV`. -/
lemma lqrCostToGoTV_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (QN : Matrix n n ℝ) (N t : ℕ) :
    lqrCostToGoTV A B Q R QN N t =
      if t < N then
        Matrix.riccatiStep (A t) (B t) (Q t) (R t) (lqrCostToGoTV A B Q R QN N (t + 1))
      else QN := by rw [lqrCostToGoTV]; split_ifs <;> rfl

/-- Boundary evaluation of `lqrCostToGoTV` at any time $t \ge N$. -/
lemma lqrCostToGoTV_of_ge (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (QN : Matrix n n ℝ) {N t : ℕ}
    (ht : N ≤ t) : lqrCostToGoTV A B Q R QN N t = QN := by
  rw [lqrCostToGoTV_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_lt.mpr ht)

/-- Terminal evaluation `lqrCostToGoTV A B Q R QN N N = QN`. -/
@[simp, grind =] lemma lqrCostToGoTV_self (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) :
    lqrCostToGoTV A B Q R QN N N = QN := lqrCostToGoTV_of_ge A B Q R QN le_rfl

/-- One-step backward recursion of `lqrCostToGoTV` for $t < N$. -/
lemma lqrCostToGoTV_of_lt (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (QN : Matrix n n ℝ) {N t : ℕ}
    (ht : t < N) :
    lqrCostToGoTV A B Q R QN N t =
      Matrix.riccatiStep (A t) (B t) (Q t) (R t) (lqrCostToGoTV A B Q R QN N (t + 1)) := by
  rw [lqrCostToGoTV_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Positive semidefiniteness of every time-varying LQR cost-to-go matrix `lqrCostToGoTV`. -/
theorem posSemidef_lqrCostToGoTV (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {QN : Matrix n n ℝ} {N : ℕ}
    (hQ : ∀ t < N, (Q t).PosSemidef) (hR : ∀ t < N, (R t).PosDef)
    (hQN : QN.PosSemidef) (t : ℕ) : (lqrCostToGoTV A B Q R QN N t).PosSemidef := by
  revert t
  refine nat_backward_ind (N := N) (fun s hs ↦ ?_) (fun s hs ih ↦ ?_)
  · rw [lqrCostToGoTV_of_ge A B Q R QN hs]; exact hQN
  · rw [lqrCostToGoTV_of_lt A B Q R QN hs]
    exact Matrix.posSemidef_riccatiStep (A s) (B s) (hQ s hs) (hR s hs) ih

/-- Symmetry of every time-varying LQR cost-to-go matrix `lqrCostToGoTV`. -/
theorem isSymm_lqrCostToGoTV (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {QN : Matrix n n ℝ} {N : ℕ}
    (hQ : ∀ t < N, (Q t).IsSymm) (hR : ∀ t < N, (R t).IsSymm)
    (hQN : QN.IsSymm) (t : ℕ) : (lqrCostToGoTV A B Q R QN N t).IsSymm := by
  revert t
  refine nat_backward_ind (N := N) (fun s hs ↦ ?_) (fun s hs ih ↦ ?_)
  · rw [lqrCostToGoTV_of_ge A B Q R QN hs]; exact hQN
  · rw [lqrCostToGoTV_of_lt A B Q R QN hs]
    exact Matrix.isSymm_riccatiStep (A s) (B s) (hQ s hs) (hR s hs) ih

/-- Homogeneity of `lqrCostToGoTV` under uniform nonzero scalar rescaling of `(Q, R, QN)`. -/
theorem lqrCostToGoTV_smul (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (QN : Matrix n n ℝ) {α : ℝ}
    (hα : α ≠ 0) (N t : ℕ) :
    lqrCostToGoTV A B (fun s ↦ α • Q s) (fun s ↦ α • R s) (α • QN) N t =
      α • lqrCostToGoTV A B Q R QN N t := by
  revert t
  refine nat_backward_ind (N := N) (fun s hs ↦ ?_) (fun s hs ih ↦ ?_)
  · rw [lqrCostToGoTV_of_ge _ _ _ _ _ hs, lqrCostToGoTV_of_ge _ _ _ _ _ hs]
  · rw [lqrCostToGoTV_of_lt _ _ _ _ _ hs, lqrCostToGoTV_of_lt _ _ _ _ _ hs, ih,
      riccatiStep_smul _ _ _ _ _ hα]

/-- In the time-invariant case, `lqrCostToGoTV` agrees with `Matrix.riccatiIter` at step `N - t`. -/
theorem lqrCostToGoTV_const_eq_riccatiIter (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N t : ℕ) :
    lqrCostToGoTV (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ Q) (fun _ ↦ R) QN N t =
      Matrix.riccatiIter A B Q R QN (N - t) := by
  revert t
  refine nat_backward_ind (N := N) (fun s hs ↦ ?_) (fun s hs ih ↦ ?_)
  · rw [lqrCostToGoTV_of_ge _ _ _ _ _ hs, Nat.sub_eq_zero_of_le hs, Matrix.riccatiIter_zero]
  · rw [lqrCostToGoTV_of_lt _ _ _ _ _ hs, ih, show N - s = (N - (s + 1)) + 1 by omega,
      Matrix.riccatiIter_succ]

end TimeVaryingCostToGo

section BlockDiagonalDecoupling

variable {n₁ n₂ m₁ m₂ : Type*} [Fintype n₁] [Fintype n₂]

/-- Block-diagonal decoupling of `Matrix.lqrControlHessian`. -/
theorem lqrControlHessian_fromBlocks (B₁ : Matrix n₁ m₁ ℝ) (B₂ : Matrix n₂ m₂ ℝ)
    (R₁ : Matrix m₁ m₁ ℝ) (R₂ : Matrix m₂ m₂ ℝ) (P₁ : Matrix n₁ n₁ ℝ) (P₂ : Matrix n₂ n₂ ℝ) :
    Matrix.lqrControlHessian (Matrix.fromBlocks B₁ 0 0 B₂) (Matrix.fromBlocks R₁ 0 0 R₂)
        (Matrix.fromBlocks P₁ 0 0 P₂) =
      Matrix.fromBlocks (Matrix.lqrControlHessian B₁ R₁ P₁) 0 0
        (Matrix.lqrControlHessian B₂ R₂ P₂) := by
  simp only [Matrix.lqrControlHessian_def, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add]

section BlockDiagonalInvertible

variable [Fintype m₁] [Fintype m₂] [DecidableEq m₁] [DecidableEq m₂]

/-- Block-diagonal decoupling of `Matrix.lqrGain` when both diagonal control Hessians are
invertible. -/
theorem lqrGain_fromBlocks (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ)
    (B₁ : Matrix n₁ m₁ ℝ) (B₂ : Matrix n₂ m₂ ℝ)
    {R₁ : Matrix m₁ m₁ ℝ} {R₂ : Matrix m₂ m₂ ℝ} {P₁ : Matrix n₁ n₁ ℝ} {P₂ : Matrix n₂ n₂ ℝ}
    (hS₁ : IsUnit (Matrix.lqrControlHessian B₁ R₁ P₁))
    (hS₂ : IsUnit (Matrix.lqrControlHessian B₂ R₂ P₂)) :
    Matrix.lqrGain (Matrix.fromBlocks A₁ 0 0 A₂) (Matrix.fromBlocks B₁ 0 0 B₂)
        (Matrix.fromBlocks R₁ 0 0 R₂) (Matrix.fromBlocks P₁ 0 0 P₂) =
      Matrix.fromBlocks (Matrix.lqrGain A₁ B₁ R₁ P₁) 0 0 (Matrix.lqrGain A₂ B₂ R₂ P₂) := by
  rw [Matrix.lqrGain_def, lqrControlHessian_fromBlocks,
    Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff _ 0 _ (iff_of_true hS₁ hS₂)]
  simp only [Matrix.lqrGain_def, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, neg_zero, add_zero, zero_add]

/-- Block-diagonal decoupling of `Matrix.riccatiStep` when both diagonal control Hessians are
invertible. -/
theorem riccatiStep_fromBlocks (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ)
    (B₁ : Matrix n₁ m₁ ℝ) (B₂ : Matrix n₂ m₂ ℝ) (Q₁ : Matrix n₁ n₁ ℝ) (Q₂ : Matrix n₂ n₂ ℝ)
    {R₁ : Matrix m₁ m₁ ℝ} {R₂ : Matrix m₂ m₂ ℝ} {P₁ : Matrix n₁ n₁ ℝ} {P₂ : Matrix n₂ n₂ ℝ}
    (hS₁ : IsUnit (Matrix.lqrControlHessian B₁ R₁ P₁))
    (hS₂ : IsUnit (Matrix.lqrControlHessian B₂ R₂ P₂)) :
    Matrix.riccatiStep (Matrix.fromBlocks A₁ 0 0 A₂) (Matrix.fromBlocks B₁ 0 0 B₂)
        (Matrix.fromBlocks Q₁ 0 0 Q₂) (Matrix.fromBlocks R₁ 0 0 R₂)
        (Matrix.fromBlocks P₁ 0 0 P₂) =
      Matrix.fromBlocks (Matrix.riccatiStep A₁ B₁ Q₁ R₁ P₁) 0 0
        (Matrix.riccatiStep A₂ B₂ Q₂ R₂ P₂) := by
  rw [Matrix.riccatiStep_def, lqrControlHessian_fromBlocks,
    Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff _ 0 _ (iff_of_true hS₁ hS₂)]
  simp only [Matrix.riccatiStep_def, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, sub_eq_add_neg, Matrix.fromBlocks_neg,
    Matrix.mul_zero, Matrix.zero_mul, neg_zero, add_zero, zero_add]

/-- Block-diagonal decoupling of `lqrCostToGoTV` under independent nonzero scalar rescalings
`α₁` and `α₂` on the two decoupled subsystems. -/
theorem lqrCostToGoTV_fromBlocks_independent_smul
    (A₁ : ℕ → Matrix n₁ n₁ ℝ) (A₂ : ℕ → Matrix n₂ n₂ ℝ)
    (B₁ : ℕ → Matrix n₁ m₁ ℝ) (B₂ : ℕ → Matrix n₂ m₂ ℝ)
    {Q₁ : ℕ → Matrix n₁ n₁ ℝ} {Q₂ : ℕ → Matrix n₂ n₂ ℝ}
    {R₁ : ℕ → Matrix m₁ m₁ ℝ} {R₂ : ℕ → Matrix m₂ m₂ ℝ}
    {QN₁ : Matrix n₁ n₁ ℝ} {QN₂ : Matrix n₂ n₂ ℝ} {N : ℕ}
    (hQ₁ : ∀ t < N, (Q₁ t).PosSemidef) (hR₁ : ∀ t < N, (R₁ t).PosDef) (hQN₁ : QN₁.PosSemidef)
    (hQ₂ : ∀ t < N, (Q₂ t).PosSemidef) (hR₂ : ∀ t < N, (R₂ t).PosDef) (hQN₂ : QN₂.PosSemidef)
    {α₁ α₂ : ℝ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (t : ℕ) :
    lqrCostToGoTV
        (fun s ↦ Matrix.fromBlocks (A₁ s) 0 0 (A₂ s))
        (fun s ↦ Matrix.fromBlocks (B₁ s) 0 0 (B₂ s))
        (fun s ↦ Matrix.fromBlocks (α₁ • Q₁ s) 0 0 (α₂ • Q₂ s))
        (fun s ↦ Matrix.fromBlocks (α₁ • R₁ s) 0 0 (α₂ • R₂ s))
        (Matrix.fromBlocks (α₁ • QN₁) 0 0 (α₂ • QN₂)) N t =
      Matrix.fromBlocks (α₁ • lqrCostToGoTV A₁ B₁ Q₁ R₁ QN₁ N t) 0 0
        (α₂ • lqrCostToGoTV A₂ B₂ Q₂ R₂ QN₂ N t) := by
  revert t
  refine nat_backward_ind (N := N) (fun s hs ↦ ?_) (fun s hs ih ↦ ?_)
  · rw [lqrCostToGoTV_of_ge _ _ _ _ _ hs, lqrCostToGoTV_of_ge _ _ _ _ _ hs,
      lqrCostToGoTV_of_ge _ _ _ _ _ hs]
  · have hP₁ := posSemidef_lqrCostToGoTV A₁ B₁ hQ₁ hR₁ hQN₁ (s + 1)
    have hP₂ := posSemidef_lqrCostToGoTV A₂ B₂ hQ₂ hR₂ hQN₂ (s + 1)
    have hS₁ : IsUnit (Matrix.lqrControlHessian (B₁ s) (α₁ • R₁ s)
        (α₁ • lqrCostToGoTV A₁ B₁ Q₁ R₁ QN₁ N (s + 1))) := by
      rw [lqrControlHessian_smul]
      exact isUnit_smul_real hα₁ (Matrix.isUnit_lqrControlHessian (B₁ s) (hR₁ s hs) hP₁)
    have hS₂ : IsUnit (Matrix.lqrControlHessian (B₂ s) (α₂ • R₂ s)
        (α₂ • lqrCostToGoTV A₂ B₂ Q₂ R₂ QN₂ N (s + 1))) := by
      rw [lqrControlHessian_smul]
      exact isUnit_smul_real hα₂ (Matrix.isUnit_lqrControlHessian (B₂ s) (hR₂ s hs) hP₂)
    rw [lqrCostToGoTV_of_lt _ _ _ _ _ hs, ih, riccatiStep_fromBlocks _ _ _ _ _ _ hS₁ hS₂,
      riccatiStep_smul _ _ _ _ _ hα₁, riccatiStep_smul _ _ _ _ _ hα₂,
      lqrCostToGoTV_of_lt A₁ B₁ Q₁ R₁ QN₁ hs, lqrCostToGoTV_of_lt A₂ B₂ Q₂ R₂ QN₂ hs]

/-- Block-diagonal decoupling of `lqrCostToGoTV`. -/
theorem lqrCostToGoTV_fromBlocks
    (A₁ : ℕ → Matrix n₁ n₁ ℝ) (A₂ : ℕ → Matrix n₂ n₂ ℝ)
    (B₁ : ℕ → Matrix n₁ m₁ ℝ) (B₂ : ℕ → Matrix n₂ m₂ ℝ)
    {Q₁ : ℕ → Matrix n₁ n₁ ℝ} {Q₂ : ℕ → Matrix n₂ n₂ ℝ}
    {R₁ : ℕ → Matrix m₁ m₁ ℝ} {R₂ : ℕ → Matrix m₂ m₂ ℝ}
    {QN₁ : Matrix n₁ n₁ ℝ} {QN₂ : Matrix n₂ n₂ ℝ} {N : ℕ}
    (hQ₁ : ∀ t < N, (Q₁ t).PosSemidef) (hR₁ : ∀ t < N, (R₁ t).PosDef) (hQN₁ : QN₁.PosSemidef)
    (hQ₂ : ∀ t < N, (Q₂ t).PosSemidef) (hR₂ : ∀ t < N, (R₂ t).PosDef) (hQN₂ : QN₂.PosSemidef)
    (t : ℕ) :
    lqrCostToGoTV
        (fun s ↦ Matrix.fromBlocks (A₁ s) 0 0 (A₂ s))
        (fun s ↦ Matrix.fromBlocks (B₁ s) 0 0 (B₂ s))
        (fun s ↦ Matrix.fromBlocks (Q₁ s) 0 0 (Q₂ s))
        (fun s ↦ Matrix.fromBlocks (R₁ s) 0 0 (R₂ s))
        (Matrix.fromBlocks QN₁ 0 0 QN₂) N t =
      Matrix.fromBlocks (lqrCostToGoTV A₁ B₁ Q₁ R₁ QN₁ N t) 0 0
        (lqrCostToGoTV A₂ B₂ Q₂ R₂ QN₂ N t) := by
  simpa only [one_smul] using
    lqrCostToGoTV_fromBlocks_independent_smul A₁ A₂ B₁ B₂ hQ₁ hR₁ hQN₁ hQ₂ hR₂ hQN₂
      one_ne_zero one_ne_zero t

/-- Independent nonzero scalar rescaling of the two subsystems of a block-diagonal LQR problem
leaves the optimal finite-horizon LQR feedback gain sequence strictly invariant. -/
theorem lqrGain_lqrCostToGoTV_fromBlocks_independent_smul
    (A₁ : ℕ → Matrix n₁ n₁ ℝ) (A₂ : ℕ → Matrix n₂ n₂ ℝ)
    (B₁ : ℕ → Matrix n₁ m₁ ℝ) (B₂ : ℕ → Matrix n₂ m₂ ℝ)
    {Q₁ : ℕ → Matrix n₁ n₁ ℝ} {Q₂ : ℕ → Matrix n₂ n₂ ℝ}
    {R₁ : ℕ → Matrix m₁ m₁ ℝ} {R₂ : ℕ → Matrix m₂ m₂ ℝ}
    {QN₁ : Matrix n₁ n₁ ℝ} {QN₂ : Matrix n₂ n₂ ℝ} {N t : ℕ}
    (hQ₁ : ∀ s < N, (Q₁ s).PosSemidef) (hR₁ : ∀ s < N, (R₁ s).PosDef) (hQN₁ : QN₁.PosSemidef)
    (hQ₂ : ∀ s < N, (Q₂ s).PosSemidef) (hR₂ : ∀ s < N, (R₂ s).PosDef) (hQN₂ : QN₂.PosSemidef)
    {α₁ α₂ : ℝ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (ht : t < N) :
    Matrix.lqrGain
        (Matrix.fromBlocks (A₁ t) 0 0 (A₂ t)) (Matrix.fromBlocks (B₁ t) 0 0 (B₂ t))
        (Matrix.fromBlocks (α₁ • R₁ t) 0 0 (α₂ • R₂ t))
        (lqrCostToGoTV (fun s ↦ Matrix.fromBlocks (A₁ s) 0 0 (A₂ s))
          (fun s ↦ Matrix.fromBlocks (B₁ s) 0 0 (B₂ s))
          (fun s ↦ Matrix.fromBlocks (α₁ • Q₁ s) 0 0 (α₂ • Q₂ s))
          (fun s ↦ Matrix.fromBlocks (α₁ • R₁ s) 0 0 (α₂ • R₂ s))
          (Matrix.fromBlocks (α₁ • QN₁) 0 0 (α₂ • QN₂)) N (t + 1)) =
      Matrix.lqrGain
        (Matrix.fromBlocks (A₁ t) 0 0 (A₂ t)) (Matrix.fromBlocks (B₁ t) 0 0 (B₂ t))
        (Matrix.fromBlocks (R₁ t) 0 0 (R₂ t))
        (lqrCostToGoTV (fun s ↦ Matrix.fromBlocks (A₁ s) 0 0 (A₂ s))
          (fun s ↦ Matrix.fromBlocks (B₁ s) 0 0 (B₂ s))
          (fun s ↦ Matrix.fromBlocks (Q₁ s) 0 0 (Q₂ s))
          (fun s ↦ Matrix.fromBlocks (R₁ s) 0 0 (R₂ s))
          (Matrix.fromBlocks QN₁ 0 0 QN₂) N (t + 1)) := by
  have hP₁ := posSemidef_lqrCostToGoTV A₁ B₁ hQ₁ hR₁ hQN₁ (t + 1)
  have hP₂ := posSemidef_lqrCostToGoTV A₂ B₂ hQ₂ hR₂ hQN₂ (t + 1)
  have hS₁ := Matrix.isUnit_lqrControlHessian (B₁ t) (hR₁ t ht) hP₁
  have hS₂ := Matrix.isUnit_lqrControlHessian (B₂ t) (hR₂ t ht) hP₂
  have hS₁' : IsUnit (Matrix.lqrControlHessian (B₁ t) (α₁ • R₁ t)
      (α₁ • lqrCostToGoTV A₁ B₁ Q₁ R₁ QN₁ N (t + 1))) := by
    rw [lqrControlHessian_smul]; exact isUnit_smul_real hα₁ hS₁
  have hS₂' : IsUnit (Matrix.lqrControlHessian (B₂ t) (α₂ • R₂ t)
      (α₂ • lqrCostToGoTV A₂ B₂ Q₂ R₂ QN₂ N (t + 1))) := by
    rw [lqrControlHessian_smul]; exact isUnit_smul_real hα₂ hS₂
  rw [lqrCostToGoTV_fromBlocks_independent_smul A₁ A₂ B₁ B₂ hQ₁ hR₁ hQN₁ hQ₂ hR₂ hQN₂
      hα₁ hα₂ (t + 1),
    lqrCostToGoTV_fromBlocks A₁ A₂ B₁ B₂ hQ₁ hR₁ hQN₁ hQ₂ hR₂ hQN₂ (t + 1),
    lqrGain_fromBlocks _ _ _ _ hS₁' hS₂', lqrGain_fromBlocks _ _ _ _ hS₁ hS₂,
    lqrGain_smul _ _ _ _ hα₁, lqrGain_smul _ _ _ _ hα₂]

end BlockDiagonalInvertible

end BlockDiagonalDecoupling

end TimeVaryingLQRAndDecoupling

/-! ### Section 4: Predictor Kalman filter gain, recursion, optimality, and noise compensation -/

section PredictorKalmanAndCompensation

section PredictorDefinitionsAndOptimality

variable {nx ny : Type*} [Fintype nx] [Fintype ny]

/-- One-step **predictor Kalman gain** $K_{\mathrm{pred}}(A, H, \Omega_\omega, P) =
A K_{\mathrm{filt}}(H, \Omega_\omega, P) = A P H^\top (H P H^\top + \Omega_\omega)^{-1}$. -/
noncomputable def predictorKalmanGain [DecidableEq ny] (A : Matrix nx nx ℝ) (H : Matrix ny nx ℝ)
    (Ωω : Matrix ny ny ℝ) (P : Matrix nx nx ℝ) : Matrix nx ny ℝ :=
  A * kalmanFilterGain H Ωω P

/-- Definitional formula for `predictorKalmanGain`. -/
lemma predictorKalmanGain_def [DecidableEq ny] (A : Matrix nx nx ℝ) (H : Matrix ny nx ℝ)
    (Ωω : Matrix ny ny ℝ) (P : Matrix nx nx ℝ) :
    predictorKalmanGain A H Ωω P = A * kalmanFilterGain H Ωω P := rfl

/-- Entry `(i, j)` of `predictorKalmanGain A H Ωω P`. -/
@[simp, grind =] lemma predictorKalmanGain_apply [DecidableEq ny] (A : Matrix nx nx ℝ)
    (H : Matrix ny nx ℝ) (Ωω : Matrix ny ny ℝ) (P : Matrix nx nx ℝ) (i : nx) (j : ny) :
    predictorKalmanGain A H Ωω P i j = (A * kalmanFilterGain H Ωω P) i j := rfl

/-- Right multiplication identity $K_{\mathrm{pred}} S = A P H^\top$ when `kalmanInnovCov` is
invertible. -/
theorem predictorKalmanGain_mul_kalmanInnovCov [DecidableEq ny] (A : Matrix nx nx ℝ)
    (H : Matrix ny nx ℝ) {Ωω : Matrix ny ny ℝ} {P : Matrix nx nx ℝ}
    (hS : IsUnit (kalmanInnovCov H Ωω P)) :
    predictorKalmanGain A H Ωω P * kalmanInnovCov H Ωω P = A * P * Hᵀ := by
  rw [predictorKalmanGain_def, Matrix.mul_assoc, kalmanFilterGain_mul_kalmanInnovCov H hS,
    Matrix.mul_assoc]

/-- Left multiplication identity $S K_{\mathrm{pred}}^\top = H P A^\top$ when $P, \Omega_\omega$
are symmetric and `kalmanInnovCov H Ωω P` is invertible. -/
theorem kalmanInnovCov_mul_transpose_predictorKalmanGain [DecidableEq ny] (A : Matrix nx nx ℝ)
    (H : Matrix ny nx ℝ) {Ωω : Matrix ny ny ℝ} {P : Matrix nx nx ℝ}
    (hP : P.IsSymm) (hΩω : Ωω.IsSymm) (hS : IsUnit (kalmanInnovCov H Ωω P)) :
    kalmanInnovCov H Ωω P * (predictorKalmanGain A H Ωω P)ᵀ = H * P * Aᵀ := by
  rw [predictorKalmanGain_def, Matrix.transpose_mul, ← Matrix.mul_assoc,
    kalmanInnovCov_mul_transpose_kalmanFilterGain H hP hΩω hS]

/-- Expression of `kalmanCovarianceStep` using `predictorKalmanGain`:
$A P A^\top + \Omega_\xi - K_{\mathrm{pred}} H P A^\top$. -/
theorem kalmanCovarianceStep_eq_sub_predictorKalmanGain [DecidableEq ny] (A : Matrix nx nx ℝ)
    (H : Matrix ny nx ℝ) (Ωξ : Matrix nx nx ℝ) (Ωω : Matrix ny ny ℝ) (P : Matrix nx nx ℝ) :
    kalmanCovarianceStep A H Ωξ Ωω P =
      A * P * Aᵀ + Ωξ - predictorKalmanGain A H Ωω P * H * P * Aᵀ := by
  rw [kalmanCovarianceStep_def, predictorKalmanGain_def, kalmanFilterGain_def]
  simp only [Matrix.mul_assoc]

/-- Symmetry preservation of `kalmanCovarianceStep` when $P$, $\Omega_\xi$, and $\Omega_\omega$
are symmetric. -/
theorem isSymm_kalmanCovarianceStep [DecidableEq ny] (A : Matrix nx nx ℝ) (H : Matrix ny nx ℝ)
    {Ωξ : Matrix nx nx ℝ} {Ωω : Matrix ny ny ℝ} {P : Matrix nx nx ℝ}
    (hP : P.IsSymm) (hΩξ : Ωξ.IsSymm) (hΩω : Ωω.IsSymm) :
    (kalmanCovarianceStep A H Ωξ Ωω P).IsSymm := by
  have hS : (H * P * Hᵀ + Ωω).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hP.eq, hΩω.eq, Matrix.mul_assoc]
  rw [kalmanCovarianceStep_def, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_add]
  have h1 : (A * P * Aᵀ)ᵀ = A * P * Aᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hP.eq,
      Matrix.mul_assoc]
  have h2 : (A * P * Hᵀ * (H * P * Hᵀ + Ωω)⁻¹ * H * P * Aᵀ)ᵀ =
      A * P * Hᵀ * (H * P * Hᵀ + Ωω)⁻¹ * H * P * Aᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hP.eq]
    rw [hS.inv.eq]; simp only [Matrix.mul_assoc]
  rw [h1, hΩξ.eq, h2]

/-- Time-varying forward predictor Kalman error-covariance recursion initialized at `P₀`. -/
noncomputable def predictorKalmanCovTV [DecidableEq ny] (A : ℕ → Matrix nx nx ℝ)
    (H : ℕ → Matrix ny nx ℝ) (Ωξ : ℕ → Matrix nx nx ℝ) (Ωω : ℕ → Matrix ny ny ℝ)
    (P₀ : Matrix nx nx ℝ) : ℕ → Matrix nx nx ℝ
  | 0 => P₀
  | t + 1 =>
      kalmanCovarianceStep (A t) (H t) (Ωξ t) (Ωω t) (predictorKalmanCovTV A H Ωξ Ωω P₀ t)

/-- Structural recursion characterization of `predictorKalmanCovTV`. -/
lemma predictorKalmanCovTV_def [DecidableEq ny] (A : ℕ → Matrix nx nx ℝ)
    (H : ℕ → Matrix ny nx ℝ) (Ωξ : ℕ → Matrix nx nx ℝ) (Ωω : ℕ → Matrix ny ny ℝ)
    (P₀ : Matrix nx nx ℝ) :
    predictorKalmanCovTV A H Ωξ Ωω P₀ =
      Nat.rec P₀ (fun t Pt ↦ kalmanCovarianceStep (A t) (H t) (Ωξ t) (Ωω t) Pt) := by
  funext t; induction t with
  | zero => rfl
  | succ t ih => exact congrArg (kalmanCovarianceStep (A t) (H t) (Ωξ t) (Ωω t)) ih

/-- Initial covariance `predictorKalmanCovTV ... 0 = P₀`. -/
@[simp, grind =] lemma predictorKalmanCovTV_zero [DecidableEq ny] (A : ℕ → Matrix nx nx ℝ)
    (H : ℕ → Matrix ny nx ℝ) (Ωξ : ℕ → Matrix nx nx ℝ) (Ωω : ℕ → Matrix ny ny ℝ)
    (P₀ : Matrix nx nx ℝ) : predictorKalmanCovTV A H Ωξ Ωω P₀ 0 = P₀ := rfl

/-- One-step forward update of `predictorKalmanCovTV`. -/
@[simp, grind =] lemma predictorKalmanCovTV_succ [DecidableEq ny] (A : ℕ → Matrix nx nx ℝ)
    (H : ℕ → Matrix ny nx ℝ) (Ωξ : ℕ → Matrix nx nx ℝ) (Ωω : ℕ → Matrix ny ny ℝ)
    (P₀ : Matrix nx nx ℝ) (t : ℕ) :
    predictorKalmanCovTV A H Ωξ Ωω P₀ (t + 1) =
      kalmanCovarianceStep (A t) (H t) (Ωξ t) (Ωω t) (predictorKalmanCovTV A H Ωξ Ωω P₀ t) := rfl

/-- Positive semidefiniteness of every iterate of `predictorKalmanCovTV`. -/
theorem posSemidef_predictorKalmanCovTV [DecidableEq ny] (A : ℕ → Matrix nx nx ℝ)
    (H : ℕ → Matrix ny nx ℝ) {Ωξ : ℕ → Matrix nx nx ℝ} {Ωω : ℕ → Matrix ny ny ℝ}
    {P₀ : Matrix nx nx ℝ} (hP₀ : P₀.PosSemidef) (hΩξ : ∀ t, (Ωξ t).PosSemidef)
    (hΩω : ∀ t, (Ωω t).PosDef) (t : ℕ) :
    (predictorKalmanCovTV A H Ωξ Ωω P₀ t).PosSemidef := by
  induction t with
  | zero => exact hP₀
  | succ t ih => exact posSemidef_kalmanCovarianceStep (A t) (H t) ih (hΩξ t) (hΩω t)

/-- Symmetry of every iterate of `predictorKalmanCovTV`. -/
theorem isSymm_predictorKalmanCovTV [DecidableEq ny] (A : ℕ → Matrix nx nx ℝ)
    (H : ℕ → Matrix ny nx ℝ) {Ωξ : ℕ → Matrix nx nx ℝ} {Ωω : ℕ → Matrix ny ny ℝ}
    {P₀ : Matrix nx nx ℝ} (hP₀ : P₀.IsSymm) (hΩξ : ∀ t, (Ωξ t).IsSymm)
    (hΩω : ∀ t, (Ωω t).IsSymm) (t : ℕ) :
    (predictorKalmanCovTV A H Ωξ Ωω P₀ t).IsSymm := by
  induction t with
  | zero => exact hP₀
  | succ t ih => exact isSymm_kalmanCovarianceStep (A t) (H t) ih (hΩξ t) (hΩω t)

/-- One-step predictor error covariance induced by an arbitrary linear predictor gain `K`:
$(A - K H) P (A - K H)^\top + \Omega_\xi + K \Omega_\omega K^\top$. -/
def predictorKalmanCandidateStep (A : Matrix nx nx ℝ) (H : Matrix ny nx ℝ)
    (Ωξ : Matrix nx nx ℝ) (Ωω : Matrix ny ny ℝ) (P : Matrix nx nx ℝ)
    (K : Matrix nx ny ℝ) : Matrix nx nx ℝ :=
  (A - K * H) * P * (A - K * H)ᵀ + Ωξ + K * Ωω * Kᵀ

/-- Definitional formula for `predictorKalmanCandidateStep`. -/
lemma predictorKalmanCandidateStep_def (A : Matrix nx nx ℝ) (H : Matrix ny nx ℝ)
    (Ωξ : Matrix nx nx ℝ) (Ωω : Matrix ny ny ℝ) (P : Matrix nx nx ℝ) (K : Matrix nx ny ℝ) :
    predictorKalmanCandidateStep A H Ωξ Ωω P K =
      (A - K * H) * P * (A - K * H)ᵀ + Ωξ + K * Ωω * Kᵀ := rfl

/-- Entry `(i, j)` of `predictorKalmanCandidateStep A H Ωξ Ωω P K`. -/
@[simp, grind =] lemma predictorKalmanCandidateStep_apply (A : Matrix nx nx ℝ)
    (H : Matrix ny nx ℝ) (Ωξ : Matrix nx nx ℝ) (Ωω : Matrix ny ny ℝ) (P : Matrix nx nx ℝ)
    (K : Matrix nx ny ℝ) (i j : nx) :
    predictorKalmanCandidateStep A H Ωξ Ωω P K i j =
      ((A - K * H) * P * (A - K * H)ᵀ + Ωξ + K * Ωω * Kᵀ) i j := rfl

/-- **Predictor Kalman completion-of-squares identity**: for symmetric $P, \Omega_\omega$ with
invertible innovation covariance $S = H P H^\top + \Omega_\omega$, every candidate gain $K$
satisfies $\Sigma(K) = \Sigma(K^\star) + (K - K^\star) S (K - K^\star)^\top$. -/
theorem predictorKalmanCandidateStep_eq_kalmanCovarianceStep_add [DecidableEq ny]
    (A : Matrix nx nx ℝ) (H : Matrix ny nx ℝ) (Ωξ : Matrix nx nx ℝ)
    {Ωω : Matrix ny ny ℝ} {P : Matrix nx nx ℝ}
    (hP : P.IsSymm) (hΩω : Ωω.IsSymm) (hS : IsUnit (kalmanInnovCov H Ωω P))
    (K : Matrix nx ny ℝ) :
    predictorKalmanCandidateStep A H Ωξ Ωω P K =
      kalmanCovarianceStep A H Ωξ Ωω P +
        (K - predictorKalmanGain A H Ωω P) * kalmanInnovCov H Ωω P *
          (K - predictorKalmanGain A H Ωω P)ᵀ := by
  set S := kalmanInnovCov H Ωω P; set Kstar := predictorKalmanGain A H Ωω P
  have hKS : Kstar * S = A * P * Hᵀ := predictorKalmanGain_mul_kalmanInnovCov A H hS
  have hSKT : S * Kstarᵀ = H * P * Aᵀ :=
    kalmanInnovCov_mul_transpose_predictorKalmanGain A H hP hΩω hS
  have hStep : kalmanCovarianceStep A H Ωξ Ωω P = A * P * Aᵀ + Ωξ - Kstar * (S * Kstarᵀ) := by
    rw [kalmanCovarianceStep_eq_sub_predictorKalmanGain, hSKT]
    change A * P * Aᵀ + Ωξ - Kstar * H * P * Aᵀ = A * P * Aᵀ + Ωξ - Kstar * (H * P * Aᵀ)
    simp only [Matrix.mul_assoc]
  have hLHS : predictorKalmanCandidateStep A H Ωξ Ωω P K =
      A * P * Aᵀ + Ωξ - K * (S * Kstarᵀ) - Kstar * (S * Kᵀ) + K * (S * Kᵀ) := by
    have hKSL : K * (S * Kᵀ) = K * (H * (P * (Hᵀ * Kᵀ))) + K * (Ωω * Kᵀ) := by
      dsimp only [S]; rw [kalmanInnovCov_def, Matrix.add_mul, Matrix.mul_add]
      simp only [Matrix.mul_assoc]
    have hKstarSK : Kstar * (S * Kᵀ) = A * (P * (Hᵀ * Kᵀ)) := by
      rw [← Matrix.mul_assoc Kstar S Kᵀ, hKS]; simp only [Matrix.mul_assoc]
    rw [predictorKalmanCandidateStep_def, Matrix.transpose_sub, Matrix.transpose_mul,
      hSKT, hKstarSK, hKSL]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
  have hRHS : kalmanCovarianceStep A H Ωξ Ωω P + (K - Kstar) * S * (K - Kstar)ᵀ =
      A * P * Aᵀ + Ωξ - K * (S * Kstarᵀ) - Kstar * (S * Kᵀ) + K * (S * Kᵀ) := by
    rw [hStep, Matrix.transpose_sub]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  exact hLHS.trans hRHS.symm

/-- **Loewner optimality of the predictor Kalman gain**: for $P \succeq 0$ and $\Omega_\omega \succ
0$, `kalmanCovarianceStep` minimizes the one-step predictor error covariance in the Loewner
order. -/
theorem posSemidef_predictorKalmanCandidateStep_sub [DecidableEq ny] (A : Matrix nx nx ℝ)
    (H : Matrix ny nx ℝ) (Ωξ : Matrix nx nx ℝ) {Ωω : Matrix ny ny ℝ} {P : Matrix nx nx ℝ}
    (hP : P.PosSemidef) (hΩω : Ωω.PosDef) (K : Matrix nx ny ℝ) :
    (predictorKalmanCandidateStep A H Ωξ Ωω P K - kalmanCovarianceStep A H Ωξ Ωω P).PosSemidef := by
  rw [predictorKalmanCandidateStep_eq_kalmanCovarianceStep_add A H Ωξ hP.isHermitian.isSymm
      hΩω.isHermitian.isSymm (isUnit_kalmanInnovCov H hP hΩω) K, add_sub_cancel_left]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posDef_kalmanInnovCov H hP hΩω).posSemidef.mul_mul_conjTranspose_same
      (K - predictorKalmanGain A H Ωω P)

/-- **Trace optimality of the predictor Kalman gain**: for $P \succeq 0$ and $\Omega_\omega \succ
0$, `kalmanCovarianceStep` minimizes the trace of the one-step predictor error covariance over all
linear gains $K$. -/
theorem trace_kalmanCovarianceStep_le_predictorKalmanCandidateStep [DecidableEq ny]
    (A : Matrix nx nx ℝ) (H : Matrix ny nx ℝ) (Ωξ : Matrix nx nx ℝ)
    {Ωω : Matrix ny ny ℝ} {P : Matrix nx nx ℝ}
    (hP : P.PosSemidef) (hΩω : Ωω.PosDef) (K : Matrix nx ny ℝ) :
    (kalmanCovarianceStep A H Ωξ Ωω P).trace ≤
      (predictorKalmanCandidateStep A H Ωξ Ωω P K).trace := by
  rw [← sub_nonneg, ← Matrix.trace_sub]
  exact (posSemidef_predictorKalmanCandidateStep_sub A H Ωξ hP hΩω K).trace_nonneg

/-- **Uniqueness of the trace-optimal predictor Kalman gain**: when $P \succeq 0$ and
$\Omega_\omega \succ 0$, a candidate gain $K$ achieves minimum trace iff
$K = \mathrm{predictorKalmanGain}\,A\,H\,\Omega_\omega\,P$. -/
theorem trace_predictorKalmanCandidateStep_eq_iff [DecidableEq ny]
    (A : Matrix nx nx ℝ) (H : Matrix ny nx ℝ) (Ωξ : Matrix nx nx ℝ)
    {Ωω : Matrix ny ny ℝ} {P : Matrix nx nx ℝ}
    (hP : P.PosSemidef) (hΩω : Ωω.PosDef) (K : Matrix nx ny ℝ) :
    (predictorKalmanCandidateStep A H Ωξ Ωω P K).trace =
        (kalmanCovarianceStep A H Ωξ Ωω P).trace ↔
      K = predictorKalmanGain A H Ωω P := by
  set S := kalmanInnovCov H Ωω P; set D := K - predictorKalmanGain A H Ωω P
  have hS : S.PosDef := posDef_kalmanInnovCov H hP hΩω
  have hPSD : (D * S * Dᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.posSemidef.mul_mul_conjTranspose_same D
  have hdecomp : predictorKalmanCandidateStep A H Ωξ Ωω P K =
      kalmanCovarianceStep A H Ωξ Ωω P + D * S * Dᵀ :=
    predictorKalmanCandidateStep_eq_kalmanCovarianceStep_add A H Ωξ
      hP.isHermitian.isSymm hΩω.isHermitian.isSymm hS.isUnit K
  constructor
  · intro htr
    rw [hdecomp, Matrix.trace_add] at htr
    have hmat0 : D * S * Dᵀ = 0 := hPSD.trace_eq_zero_iff.mp (by linarith)
    have hD0 : D = 0 := by
      ext i j
      have hrow0 : (fun k ↦ D i k) = 0 := by
        by_contra hne
        have hpos : 0 < (fun k ↦ D i k) ⬝ᵥ (S *ᵥ fun k ↦ D i k) := by
          simpa only [star_trivial] using hS.dotProduct_mulVec_pos hne
        have hdiag : (D * S * Dᵀ) i i = (fun k ↦ D i k) ⬝ᵥ (S *ᵥ fun k ↦ D i k) := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
            Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
        rw [hmat0, Matrix.zero_apply] at hdiag; linarith
      exact congrFun hrow0 j
    exact sub_eq_zero.mp hD0
  · intro hK
    have hD0 : D = 0 := sub_eq_zero.mpr hK
    rw [hdecomp, hD0, Matrix.zero_mul, Matrix.zero_mul, add_zero]

end PredictorDefinitionsAndOptimality

section ObservationNoiseCompensation

variable {nx ny : Type*} [Fintype ny]

/-- **Strict Loewner observation-noise compensation**: for $S \succ 0$ and $\Omega_\omega \succeq
0$, $S^{-1} - (S + \Omega_\omega)^{-1} \Omega_\omega (S + \Omega_\omega)^{-1}$ is strictly
positive definite. -/
theorem posDef_inv_sub_inv_add_mul_inv_add [DecidableEq ny] {S Ωω : Matrix ny ny ℝ}
    (hS : S.PosDef) (hΩω : Ωω.PosSemidef) :
    (S⁻¹ - (S + Ωω)⁻¹ * Ωω * (S + Ωω)⁻¹).PosDef := by
  set T := S + Ωω
  have hT : T.PosDef := hS.add_posSemidef hΩω
  have hS_mul : S * S⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)
  have hS_inv_mul : S⁻¹ * S = 1 :=
    Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)
  have hT_mul : T * T⁻¹ = 1 :=
    Matrix.mul_nonsing_inv T ((Matrix.isUnit_iff_isUnit_det T).mp hT.isUnit)
  have hT_inv_mul : T⁻¹ * T = 1 :=
    Matrix.nonsing_inv_mul T ((Matrix.isUnit_iff_isUnit_det T).mp hT.isUnit)
  have hmid_eq : T * S⁻¹ * T - Ωω = S + Ωω + Ωω * S⁻¹ * Ωω := by
    have h1 : T * S⁻¹ * T = S + Ωω + Ωω + Ωω * S⁻¹ * Ωω := by
      calc T * S⁻¹ * T
          = (S * S⁻¹ + Ωω * S⁻¹) * (S + Ωω) := by rw [Matrix.add_mul]
        _ = (1 + Ωω * S⁻¹) * (S + Ωω) := by rw [hS_mul]
        _ = S + Ωω + Ωω * S⁻¹ * S + Ωω * S⁻¹ * Ωω := by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_assoc]; abel
        _ = S + Ωω + Ωω + Ωω * S⁻¹ * Ωω := by
            rw [Matrix.mul_assoc Ωω S⁻¹ S, hS_inv_mul, Matrix.mul_one]
    rw [h1]; abel
  have hTinv_conj : (T⁻¹)ᴴ = T⁻¹ := hT.inv.isHermitian.eq
  have hcong : S⁻¹ - T⁻¹ * Ωω * T⁻¹ = (T⁻¹)ᴴ * (S + Ωω + Ωω * S⁻¹ * Ωω) * T⁻¹ := by
    rw [hTinv_conj, ← hmid_eq, Matrix.mul_sub, Matrix.sub_mul]
    have hcancel : T⁻¹ * (T * S⁻¹ * T) * T⁻¹ = S⁻¹ := by
      calc T⁻¹ * (T * S⁻¹ * T) * T⁻¹
          = (T⁻¹ * T) * S⁻¹ * (T * T⁻¹) := by simp only [Matrix.mul_assoc]
        _ = S⁻¹ := by rw [hT_inv_mul, hT_mul, Matrix.one_mul, Matrix.mul_one]
    rw [hcancel]
  have hquad : (Ωω * S⁻¹ * Ωω).PosSemidef := by
    simpa only [hΩω.isHermitian.eq] using hS.inv.posSemidef.mul_mul_conjTranspose_same Ωω
  have hmid_pd : (S + Ωω + Ωω * S⁻¹ * Ωω).PosDef := (hS.add_posSemidef hΩω).add_posSemidef hquad
  rw [hcong]
  exact hmid_pd.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hT.inv.isUnit)

/-- **Loewner observation-noise compensation** (positive semidefinite form): for $S \succ 0$ and
$\Omega_\omega \succeq 0$, $(S^{-1} - (S + \Omega_\omega)^{-1} \Omega_\omega
(S + \Omega_\omega)^{-1}) \succeq 0$. -/
theorem posSemidef_inv_sub_inv_add_mul_inv_add [DecidableEq ny] {S Ωω : Matrix ny ny ℝ}
    (hS : S.PosDef) (hΩω : Ωω.PosSemidef) :
    (S⁻¹ - (S + Ωω)⁻¹ * Ωω * (S + Ωω)⁻¹).PosSemidef :=
  (posDef_inv_sub_inv_add_mul_inv_add hS hΩω).posSemidef

/-- **Kalman observation-noise compensation Loewner bound**: when $P$ is symmetric,
$H P H^\top \succ 0$, and $\Omega_\omega \succeq 0$, the measurement-noise covariance injected
through the predictor Kalman gain is dominated in the Loewner order by the noiseless innovation
reduction $A P H^\top (H P H^\top)^{-1} H P A^\top$. -/
theorem posSemidef_predictorKalmanNoise_le [Fintype nx] [DecidableEq ny]
    (A : Matrix nx nx ℝ) (H : Matrix ny nx ℝ) {Ωω : Matrix ny ny ℝ} {P : Matrix nx nx ℝ}
    (hP : P.IsSymm) (hS : (H * P * Hᵀ).PosDef) (hΩω : Ωω.PosSemidef) :
    (A * P * Hᵀ * (H * P * Hᵀ)⁻¹ * H * P * Aᵀ -
      predictorKalmanGain A H Ωω P * Ωω * (predictorKalmanGain A H Ωω P)ᵀ).PosSemidef := by
  set M : Matrix nx ny ℝ := A * P * Hᵀ; set S : Matrix ny ny ℝ := H * P * Hᵀ
  have hMT : Mᵀ = H * P * Aᵀ := by
    dsimp only [M]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hP.eq,
      Matrix.mul_assoc]
  have hTinv_symm : ((S + Ωω)⁻¹).IsSymm := (hS.add_posSemidef hΩω).inv.isHermitian.isSymm
  have hK : predictorKalmanGain A H Ωω P = M * (S + Ωω)⁻¹ := by
    rw [predictorKalmanGain_def, kalmanFilterGain_def]; simp only [M, S, Matrix.mul_assoc]
  have hKT : (predictorKalmanGain A H Ωω P)ᵀ = (S + Ωω)⁻¹ * Mᵀ := by
    rw [hK, Matrix.transpose_mul, hTinv_symm.eq]
  have hfac : A * P * Hᵀ * (H * P * Hᵀ)⁻¹ * H * P * Aᵀ -
      predictorKalmanGain A H Ωω P * Ωω * (predictorKalmanGain A H Ωω P)ᵀ =
      M * (S⁻¹ - (S + Ωω)⁻¹ * Ωω * (S + Ωω)⁻¹) * Mᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hKT, hK, Matrix.mul_sub, Matrix.sub_mul,
      hMT]
    simp only [M, S, Matrix.mul_assoc]
  rw [hfac]
  exact (posSemidef_inv_sub_inv_add_mul_inv_add hS hΩω).mul_mul_conjTranspose_same M

/-- **Scalar quarter bound for Kalman observation-noise injection**: for $p > 0$ and
$\sigma_\omega \ge 0$, $p^2 \sigma_\omega / (p + \sigma_\omega)^2 \le p / 4$. -/
theorem kalmanNoise_scalar_le_div_four {p σω : ℝ} (hp : 0 < p) (hσω : 0 ≤ σω) :
    p ^ 2 * σω / (p + σω) ^ 2 ≤ p / 4 := by
  have hden : (0 : ℝ) < (p + σω) ^ 2 := sq_pos_of_pos (by linarith)
  rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]
  have hsq : 0 ≤ p * (p - σω) ^ 2 := mul_nonneg hp.le (sq_nonneg _)
  linarith

/-- Equality holds in the scalar Kalman observation-noise quarter bound if and only if
$\sigma_\omega = p$. -/
theorem kalmanNoise_scalar_eq_div_four_iff {p σω : ℝ} (hp : 0 < p) (hσω : 0 ≤ σω) :
    p ^ 2 * σω / (p + σω) ^ 2 = p / 4 ↔ σω = p := by
  have hden : (0 : ℝ) < (p + σω) ^ 2 := sq_pos_of_pos (by linarith)
  rw [div_eq_div_iff hden.ne' (by norm_num : (4 : ℝ) ≠ 0)]
  constructor
  · intro heq
    have hzero : p * (p - σω) ^ 2 = 0 := by linarith
    have hsq0 : (p - σω) ^ 2 = 0 := (mul_eq_zero.mp hzero).resolve_left hp.ne'
    linarith [sq_eq_zero_iff.mp hsq0]
  · intro h; subst h; ring

end ObservationNoiseCompensation

end PredictorKalmanAndCompensation

/-! ### Section 5: Stacked closed-loop transition matrix and separation identities -/

section ClosedLoopTransition

variable {nx nu ny : Type*} [Fintype nu] [Fintype ny]

/-- Stacked closed-loop state-estimate transition matrix
$\begin{pmatrix} A & -B L \\ K H & A - K H - B L \end{pmatrix}$ governing the joint dynamics of
$(x_t, \hat{x}_t)$ under linear feedback $u_t = -L \hat{x}_t$ and predictor gain $K$. -/
def closedLoopTransitionMatrix (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (H : Matrix ny nx ℝ) (L : Matrix nu nx ℝ) (K : Matrix nx ny ℝ) :
    Matrix (nx ⊕ nx) (nx ⊕ nx) ℝ :=
  Matrix.fromBlocks A (-(B * L)) (K * H) (A - K * H - B * L)

/-- Definitional formula for `closedLoopTransitionMatrix`. -/
lemma closedLoopTransitionMatrix_def (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (H : Matrix ny nx ℝ) (L : Matrix nu nx ℝ) (K : Matrix nx ny ℝ) :
    closedLoopTransitionMatrix A B H L K =
      Matrix.fromBlocks A (-(B * L)) (K * H) (A - K * H - B * L) := rfl

/-- Entry `(i, j)` of `closedLoopTransitionMatrix A B H L K`. -/
@[simp, grind =] lemma closedLoopTransitionMatrix_apply (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (H : Matrix ny nx ℝ) (L : Matrix nu nx ℝ) (K : Matrix nx ny ℝ) (i j : nx ⊕ nx) :
    closedLoopTransitionMatrix A B H L K i j =
      Matrix.fromBlocks A (-(B * L)) (K * H) (A - K * H - B * L) i j := rfl

/-- Action of `closedLoopTransitionMatrix` on a stacked state-estimate vector
`Sum.elim x xhat`. -/
theorem closedLoopTransitionMatrix_mulVec [Fintype nx] (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (H : Matrix ny nx ℝ) (L : Matrix nu nx ℝ) (K : Matrix nx ny ℝ) (x xhat : nx → ℝ) :
    closedLoopTransitionMatrix A B H L K *ᵥ Sum.elim x xhat =
      Sum.elim (A *ᵥ x - (B * L) *ᵥ xhat)
        ((K * H) *ᵥ x + (A - K * H - B * L) *ᵥ xhat) := by
  rw [closedLoopTransitionMatrix_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr, Matrix.neg_mulVec, ← sub_eq_add_neg]

/-- Diagonal invariance of `closedLoopTransitionMatrix`: on any equal-mean pair `Sum.elim m m`,
the transition reduces to `Sum.elim ((A - B * L) *ᵥ m) ((A - B * L) *ᵥ m)`, independent of `K`
and `H`. -/
theorem closedLoopTransitionMatrix_mulVec_diag [Fintype nx] (A : Matrix nx nx ℝ)
    (B : Matrix nx nu ℝ) (H : Matrix ny nx ℝ) (L : Matrix nu nx ℝ) (K : Matrix nx ny ℝ)
    (m : nx → ℝ) :
    closedLoopTransitionMatrix A B H L K *ᵥ Sum.elim m m =
      Sum.elim ((A - B * L) *ᵥ m) ((A - B * L) *ᵥ m) := by
  rw [closedLoopTransitionMatrix_mulVec]; congr 1
  · rw [Matrix.sub_mulVec]
  · rw [← Matrix.add_mulVec, show K * H + (A - K * H - B * L) = A - B * L by abel]

/-- Separation of estimation error under `closedLoopTransitionMatrix`: the difference between the
state and estimate blocks evolves purely via $(A - K H)(x - \hat{x})$, independent of $B$ and
$L$. -/
theorem closedLoopTransitionMatrix_mulVec_sub [Fintype nx] (A : Matrix nx nx ℝ)
    (B : Matrix nx nu ℝ) (H : Matrix ny nx ℝ) (L : Matrix nu nx ℝ) (K : Matrix nx ny ℝ)
    (x xhat : nx → ℝ) (i : nx) :
    (closedLoopTransitionMatrix A B H L K *ᵥ Sum.elim x xhat) (Sum.inl i) -
        (closedLoopTransitionMatrix A B H L K *ᵥ Sum.elim x xhat) (Sum.inr i) =
      ((A - K * H) *ᵥ (x - xhat)) i := by
  rw [closedLoopTransitionMatrix_mulVec]
  simp only [Sum.elim_inl, Sum.elim_inr, Matrix.sub_mulVec, Matrix.mulVec_sub, Pi.sub_apply,
    Pi.add_apply]
  ring

end ClosedLoopTransition

/-! ### Section 6: Nontrivial witnesses -/

section NontrivialWitnesses

open MeasureTheory

/-- Non-vacuity witness on `Bool` and `Fin 2`: there exists a probability measure and a random
vector with both nonzero mean and nonzero covariance realizing
`vecSecondMoment_eq_algSecondMomentMatrix` nontrivially. -/
theorem exists_vecSecondMoment_nontrivial_fin_two :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (X : Bool → Fin 2 → ℝ),
      vecMean P X ≠ 0 ∧ vecCov P X ≠ 0 ∧
        vecSecondMoment P X = algSecondMomentMatrix (vecMean P X) (vecCov P X) := by
  let P : Measure Bool := (1 / 2 : ENNReal) • (Measure.dirac true + Measure.dirac false)
  have hP : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, smul_apply, add_apply, Measure.dirac_apply, Set.mem_univ,
      Set.indicator_of_mem, Pi.one_apply, smul_eq_mul]
    rw [show (1 : ENNReal) + 1 = 2 by norm_num]
    exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)
  let X : Bool → Fin 2 → ℝ := fun b _ ↦ if b then 2 else 0
  have hP_eval : ∀ f : Bool → ℝ, ∫ ω, f ω ∂P = (1 / 2 : ℝ) * (f true + f false) := by
    intro f
    simp only [P, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat, smul_eq_mul]
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_dirac, integral_dirac]
  have hLp : ∀ i : Fin 2, MemLp (fun ω ↦ X ω i) 2 P := fun _ ↦ MemLp.of_discrete
  refine ⟨P, hP, X, ?_, ?_, vecSecondMoment_eq_algSecondMomentMatrix hLp⟩
  · intro hm; have h0 := congrFun hm 0
    rw [vecMean_apply, Pi.zero_apply, hP_eval] at h0; simp only [X] at h0; norm_num at h0
  · intro hc; have h00 := congrFun (congrFun hc 0) 0
    rw [vecCov_apply, Matrix.zero_apply, covariance] at h00
    simp_rw [hP_eval] at h00; simp only [X] at h00; norm_num at h00

/-- Non-vacuity witness on `Fin 2`: the hypotheses of `posSemidef_predictorKalmanNoise_le` are
jointly satisfied on a nontrivial matrix space with strictly positive-definite `H * P * Hᵀ` and
`Ωω`. -/
theorem exists_predictorKalmanNoise_le_fin_two :
    ∃ (A H Ωω P : Matrix (Fin 2) (Fin 2) ℝ),
      P.IsSymm ∧ (H * P * Hᵀ).PosDef ∧ Ωω.PosDef ∧
        (A * P * Hᵀ * (H * P * Hᵀ)⁻¹ * H * P * Aᵀ -
          predictorKalmanGain A H Ωω P * Ωω * (predictorKalmanGain A H Ωω P)ᵀ).PosSemidef := by
  refine ⟨1, 1, 1, 1, Matrix.isSymm_one, ?_, Matrix.PosDef.one, ?_⟩
  · simpa using (Matrix.PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef)
  · exact posSemidef_predictorKalmanNoise_le 1 1 Matrix.isSymm_one
      (by simpa using (Matrix.PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef))
      Matrix.PosDef.one.posSemidef

/-- Non-vacuity witness on `Fin 2 ⊕ Fin 2`: independent nonzero rescalings (`2` and `3`) leave
the finite-horizon LQR gain of a decoupled 4-dimensional system invariant. -/
theorem exists_lqrGain_fromBlocks_independent_smul_fin_two :
    ∃ (A₁ A₂ B₁ B₂ Q₁ Q₂ R₁ R₂ : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
      (QN₁ QN₂ : Matrix (Fin 2) (Fin 2) ℝ),
      Matrix.lqrGain
          (Matrix.fromBlocks (A₁ 0) 0 0 (A₂ 0)) (Matrix.fromBlocks (B₁ 0) 0 0 (B₂ 0))
          (Matrix.fromBlocks ((2 : ℝ) • R₁ 0) 0 0 ((3 : ℝ) • R₂ 0))
          (lqrCostToGoTV (fun s ↦ Matrix.fromBlocks (A₁ s) 0 0 (A₂ s))
            (fun s ↦ Matrix.fromBlocks (B₁ s) 0 0 (B₂ s))
            (fun s ↦ Matrix.fromBlocks ((2 : ℝ) • Q₁ s) 0 0 ((3 : ℝ) • Q₂ s))
            (fun s ↦ Matrix.fromBlocks ((2 : ℝ) • R₁ s) 0 0 ((3 : ℝ) • R₂ s))
            (Matrix.fromBlocks ((2 : ℝ) • QN₁) 0 0 ((3 : ℝ) • QN₂)) 2 1) =
        Matrix.lqrGain
          (Matrix.fromBlocks (A₁ 0) 0 0 (A₂ 0)) (Matrix.fromBlocks (B₁ 0) 0 0 (B₂ 0))
          (Matrix.fromBlocks (R₁ 0) 0 0 (R₂ 0))
          (lqrCostToGoTV (fun s ↦ Matrix.fromBlocks (A₁ s) 0 0 (A₂ s))
            (fun s ↦ Matrix.fromBlocks (B₁ s) 0 0 (B₂ s))
            (fun s ↦ Matrix.fromBlocks (Q₁ s) 0 0 (Q₂ s))
            (fun s ↦ Matrix.fromBlocks (R₁ s) 0 0 (R₂ s))
            (Matrix.fromBlocks QN₁ 0 0 QN₂) 2 1) :=
  ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1,
    1, 1,
    lqrGain_lqrCostToGoTV_fromBlocks_independent_smul (fun _ ↦ 1) (fun _ ↦ 1)
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ _ ↦ Matrix.PosDef.one.posSemidef)
      (fun _ _ ↦ Matrix.PosDef.one) Matrix.PosDef.one.posSemidef
      (fun _ _ ↦ Matrix.PosDef.one.posSemidef) (fun _ _ ↦ Matrix.PosDef.one)
      Matrix.PosDef.one.posSemidef (by norm_num) (by norm_num) (by omega)⟩

end NontrivialWitnesses

end ProbabilityTheory
