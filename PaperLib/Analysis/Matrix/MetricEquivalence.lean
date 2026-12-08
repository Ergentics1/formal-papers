module

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.Analysis.Matrix.WeightedNorm
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.HermitianInverse
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Metric Equivalence, Rayleigh Minimum Eigenvalues, and Loewner Metric Balls

For real symmetric positive-semidefinite and positive-definite matrices `M, N : Matrix ι ι ℝ`
acting on `EuclideanSpace ℝ ι`, this module develops the weighted quadratic cosine and
inverse-metric identities, spectral-norm and Rayleigh minimum-eigenvalue bounds, the
multiplicative Loewner / Thompson metric equivalence factor `Matrix.metricDist` ($\Delta(M, N)$),
perturbation stability under Euclidean operator and Frobenius norms, and closedness and convexity
of multiplicative Loewner balls.

## Main declarations

- Quadratic cosine, inverse-metric, and Loewner-order bridge: `Matrix.inner_toEuclideanLin_comm`,
  `Matrix.two_mul_inner_toEuclideanLin_eq_weightedNorm_sq`,
  `Matrix.weightedNorm_add_sq_of_posSemidef`, `Matrix.weightedNorm_sub_sq_of_posSemidef`,
  `Matrix.weightedNorm_inv_toEuclideanLin_eq`, `Matrix.weightedNorm_toEuclideanLin_inv_eq`,
  `Matrix.weightedNorm_smul_pos`, `Matrix.weightedNorm_smul_sq_of_posSemidef`,
  `Matrix.weightedNorm_sq_le_of_le`, `Matrix.le_iff_forall_inner_toEuclideanLin_le`,
  `Matrix.smul_one_le_iff_forall_le_weightedNorm_sq`,
  `Matrix.le_smul_one_iff_forall_weightedNorm_sq_le`.
- Spectral norm, Rayleigh minimum eigenvalue, and condition number:
  `Matrix.norm_toEuclideanLin_sq_le_l2_opNorm_mul_weightedNorm_sq`,
  `Matrix.norm_sq_le_l2_opNorm_inv_mul_weightedNorm_sq`,
  `Matrix.weightedNorm_sq_le_l2_opNorm_mul_norm_sq`, `Matrix.l2_opNorm_le_of_le`,
  `Matrix.minEig`, `Matrix.minEig_def`, `Matrix.minEig_pos`,
  `Matrix.minEig_mul_norm_sq_le_weightedNorm_sq`, `Matrix.minEig_smul_one_le`,
  `Matrix.le_minEig_iff_smul_one_le`, `Matrix.minEig_eq_inv_l2_opNorm_inv`,
  `Matrix.l2_opNorm_inv_eq_inv_minEig`, `Matrix.minEig_smul_of_nonneg`,
  `Matrix.minEig_le_minEig_of_le`, `Matrix.minEig_diagonal`, `Matrix.l2_opNorm_diagonal_pos`,
  `Matrix.condNum`, `Matrix.condNum_def`, `Matrix.one_le_condNum`, `Matrix.condNum_smul_pos`,
  `Matrix.condNum_diagonal`.
- Multiplicative Loewner / Thompson metric equivalence factor and Loewner metric balls:
  `Matrix.metricDist`, `Matrix.metricDist_def`, `Matrix.one_le_metricDist`, `Matrix.metricDist_pos`,
  `Matrix.metricDist_self`, `Matrix.metricDist_comm`, `Matrix.metricDist_inv`,
  `Matrix.inv_metricDist_smul_le`, `Matrix.le_metricDist_smul`, `Matrix.metricDist_le_iff`,
  `Matrix.metricDist_le_mul`, `Matrix.metricDist_smul_self_le`, `Matrix.metricDist_smul_self`,
  `Matrix.metricDist_smul_right_le`, `Matrix.weightedNorm_sq_le_metricDist_mul`,
  `Matrix.weightedNorm_inv_sq_le_metricDist_mul`, `Matrix.l2_opNorm_le_metricDist_mul`,
  `Matrix.l2_opNorm_inv_le_metricDist_mul`, `Matrix.inv_metricDist_mul_minEig_le`,
  `Matrix.metricDist_diagonal_le_iff`, `Matrix.l2_opNorm_le_frobenius`,
  `Matrix.metricDist_le_inv_one_sub_of_l2_opNorm`,
  `Matrix.metricDist_le_inv_one_sub_of_frobenius`, `Matrix.loewnerMetricBall`,
  `Matrix.loewnerMetricBall_def`, `Matrix.isClosed_loewnerMetricBall`,
  `Matrix.convex_loewnerMetricBall`, `Matrix.loewnerMetricBall_subset_posDef`.
- Non-vacuity and sharpness witness on `Fin 2`: `Matrix.metricEquivalence_witness_fin_two`.
-/

public section

open scoped Matrix MatrixOrder InnerProductSpace RealInnerProductSpace

namespace Matrix

noncomputable section MetricEquivalence

private lemma isHermitian_smul_real {ι : Type*} (c : ℝ) {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    (c • M).IsHermitian := by
  rw [isHermitian_iff_isSymm, IsSymm, transpose_smul, (isHermitian_iff_isSymm.mp hM).eq]

private lemma smul_le_smul_of_posSemidef {ι : Type*} {a b : ℝ} (hab : a ≤ b)
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) : a • M ≤ b • M := by
  rw [Matrix.le_iff, ← sub_smul]; exact hM.smul (sub_nonneg.mpr hab)

private lemma smul_le_smul_of_nonneg {ι : Type*} {c : ℝ} (hc : 0 ≤ c)
    {A B : Matrix ι ι ℝ} (hab : A ≤ B) : c • A ≤ c • B := by
  rw [Matrix.le_iff, ← smul_sub]; exact (Matrix.le_iff.mp hab).smul hc

/-! ### Weighted Quadratic Inner Product, Cosine Identities, and Inverse Metrics -/

section WeightedQuadraticIdentities

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inner_toEuclideanLin_eq_dot (M : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ M *ᵥ y.ofLp := by
  simpa only [toEuclideanCLM_apply] using inner_toEuclideanCLM M x y

/-- Symmetry of the Euclidean pairing induced by a real Hermitian matrix `M`. -/
theorem inner_toEuclideanLin_comm {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (x y : EuclideanSpace ℝ ι) : ⟪x, M.toEuclideanLin y⟫_ℝ = ⟪M.toEuclideanLin x, y⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_inner_transpose, (isHermitian_iff_isSymm.mp hM).eq]

/-- Polarization / cosine identity for a positive-semidefinite matrix `M`. -/
theorem two_mul_inner_toEuclideanLin_eq_weightedNorm_sq {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (a b : EuclideanSpace ℝ ι) :
    2 * ⟪M.toEuclideanLin a, b⟫_ℝ =
      weightedNorm M (a + b) ^ 2 - weightedNorm M a ^ 2 - weightedNorm M b ^ 2 := by
  rw [weightedNorm_sq_of_posSemidef hM, weightedNorm_sq_of_posSemidef hM,
    weightedNorm_sq_of_posSemidef hM, map_add, inner_add_left, inner_add_right, inner_add_right,
    inner_toEuclideanLin_comm hM.isHermitian a b, real_inner_comm b (M.toEuclideanLin a)]
  ring

/-- Quadratic expansion of `weightedNorm M (a + b) ^ 2` for `M.PosSemidef`. -/
theorem weightedNorm_add_sq_of_posSemidef {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (a b : EuclideanSpace ℝ ι) :
    weightedNorm M (a + b) ^ 2 =
      weightedNorm M a ^ 2 + 2 * ⟪M.toEuclideanLin a, b⟫_ℝ + weightedNorm M b ^ 2 := by
  linarith [two_mul_inner_toEuclideanLin_eq_weightedNorm_sq hM a b]

/-- Quadratic expansion of `weightedNorm M (a - b) ^ 2` for `M.PosSemidef`. -/
theorem weightedNorm_sub_sq_of_posSemidef {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (a b : EuclideanSpace ℝ ι) :
    weightedNorm M (a - b) ^ 2 =
      weightedNorm M a ^ 2 - 2 * ⟪M.toEuclideanLin a, b⟫_ℝ + weightedNorm M b ^ 2 := by
  rw [sub_eq_add_neg, weightedNorm_add_sq_of_posSemidef hM a (-b), weightedNorm_neg,
    inner_neg_right]
  ring

/-- Inverse metric isometric relation `weightedNorm M⁻¹ (M.toEuclideanLin x) = weightedNorm M x`. -/
theorem weightedNorm_inv_toEuclideanLin_eq {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (x : EuclideanSpace ℝ ι) : weightedNorm M⁻¹ (M.toEuclideanLin x) = weightedNorm M x := by
  have hmul : Mᵀ * M⁻¹ * M = M := by
    rw [Matrix.mul_assoc, nonsing_inv_mul M ((isUnit_iff_isUnit_det M).mp hM.isUnit),
      Matrix.mul_one, (isHermitian_iff_isSymm.mp hM.isHermitian).eq]
  rw [weightedNorm_def, weightedNorm_def,
    show ⟪M.toEuclideanLin x, M⁻¹.toEuclideanLin (M.toEuclideanLin x)⟫_ℝ =
      ⟪x, (Mᵀ * M⁻¹ * M).toEuclideanLin x⟫_ℝ by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        M.inner_toEuclideanLin_toEuclideanLin M⁻¹ x, hmul]

/-- Dual inverse metric isometric relation `weightedNorm M (M⁻¹.toEuclideanLin x) =
weightedNorm M⁻¹ x`. -/
theorem weightedNorm_toEuclideanLin_inv_eq {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (x : EuclideanSpace ℝ ι) : weightedNorm M (M⁻¹.toEuclideanLin x) = weightedNorm M⁻¹ x := by
  have hinv_inv : (M⁻¹)⁻¹ = M := nonsing_inv_nonsing_inv M ((isUnit_iff_isUnit_det M).mp hM.isUnit)
  simpa only [hinv_inv] using weightedNorm_inv_toEuclideanLin_eq hM.inv x

/-- Positive scalar scaling of `weightedNorm` in the metric matrix. -/
theorem weightedNorm_smul_pos {c : ℝ} (hc : 0 < c) (M : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    weightedNorm (c • M) x = √c * weightedNorm M x := by
  rw [weightedNorm_def, weightedNorm_def, map_smul, LinearMap.smul_apply, inner_smul_right,
    Real.sqrt_mul hc.le]

/-- Nonnegative scalar scaling of `weightedNorm (c • M) x ^ 2` for `M.PosSemidef`. -/
theorem weightedNorm_smul_sq_of_posSemidef {c : ℝ} (hc : 0 ≤ c) {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) (x : EuclideanSpace ℝ ι) :
    weightedNorm (c • M) x ^ 2 = c * weightedNorm M x ^ 2 := by
  rw [weightedNorm_sq_of_posSemidef (hM.smul hc), weightedNorm_sq_of_posSemidef hM, map_smul,
    LinearMap.smul_apply, inner_smul_right]

end WeightedQuadraticIdentities

/-! ### Loewner Order and Quadratic-Form Bridge -/

section LoewnerBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Monotonicity of squared weighted norms in the Loewner order on `PosSemidef` matrices. -/
theorem weightedNorm_sq_le_of_le {M N : Matrix ι ι ℝ} (hM : M.PosSemidef) (hN : N.PosSemidef)
    (hle : M ≤ N) (x : EuclideanSpace ℝ ι) : weightedNorm M x ^ 2 ≤ weightedNorm N x ^ 2 := by
  rw [weightedNorm_sq_of_posSemidef hM, weightedNorm_sq_of_posSemidef hN]
  have hsub : 0 ≤ ⟪x, (N - M).toEuclideanLin x⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_dot]
    simpa only [star_trivial] using (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg x.ofLp
  rw [map_sub, LinearMap.sub_apply, inner_sub_right] at hsub; linarith

/-- Loewner order characterization between real Hermitian matrices by quadratic forms. -/
theorem le_iff_forall_inner_toEuclideanLin_le {M N : Matrix ι ι ℝ}
    (hM : M.IsHermitian) (hN : N.IsHermitian) :
    M ≤ N ↔
      ∀ x : EuclideanSpace ℝ ι, ⟪x, M.toEuclideanLin x⟫_ℝ ≤ ⟪x, N.toEuclideanLin x⟫_ℝ := by
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ x ↦ ?_, fun h ↦ ⟨hN.sub hM, fun x ↦ ?_⟩⟩
  · have h0 := hpos x.ofLp
    rw [star_trivial, ← inner_toEuclideanLin_eq_dot, map_sub, LinearMap.sub_apply,
      inner_sub_right] at h0
    linarith
  · have h0 := h (WithLp.toLp 2 x)
    rw [star_trivial]
    have heq : x ⬝ᵥ (N - M) *ᵥ x =
        ⟪WithLp.toLp 2 x, N.toEuclideanLin (WithLp.toLp 2 x)⟫_ℝ -
          ⟪WithLp.toLp 2 x, M.toEuclideanLin (WithLp.toLp 2 x)⟫_ℝ := by
      rw [← inner_sub_right, ← LinearMap.sub_apply, ← map_sub, inner_toEuclideanLin_eq_dot]
    linarith

private lemma inner_smul_one_toEuclideanLin (c : ℝ) (x : EuclideanSpace ℝ ι) :
    ⟪x, (c • (1 : Matrix ι ι ℝ)).toEuclideanLin x⟫_ℝ = c * ‖x‖ ^ 2 := by
  rw [map_smul, LinearMap.smul_apply, inner_smul_right,
    show (1 : Matrix ι ι ℝ).toEuclideanLin x = x by
      simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply],
    real_inner_self_eq_norm_sq]

/-- Lower scalar Loewner bound characterization in terms of `weightedNorm M x ^ 2`. -/
theorem smul_one_le_iff_forall_le_weightedNorm_sq {c : ℝ} {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    c • (1 : Matrix ι ι ℝ) ≤ M ↔
      ∀ x : EuclideanSpace ℝ ι, c * ‖x‖ ^ 2 ≤ weightedNorm M x ^ 2 := by
  rw [le_iff_forall_inner_toEuclideanLin_le
    (isHermitian_smul_real c isHermitian_one) hM.isHermitian]
  exact forall_congr' fun x ↦ by
    rw [weightedNorm_sq_of_posSemidef hM, inner_smul_one_toEuclideanLin]

/-- Upper scalar Loewner bound characterization in terms of `weightedNorm M x ^ 2`. -/
theorem le_smul_one_iff_forall_weightedNorm_sq_le {c : ℝ} {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    M ≤ c • (1 : Matrix ι ι ℝ) ↔
      ∀ x : EuclideanSpace ℝ ι, weightedNorm M x ^ 2 ≤ c * ‖x‖ ^ 2 := by
  rw [le_iff_forall_inner_toEuclideanLin_le
    hM.isHermitian (isHermitian_smul_real c isHermitian_one)]
  exact forall_congr' fun x ↦ by
    rw [weightedNorm_sq_of_posSemidef hM, inner_smul_one_toEuclideanLin]

end LoewnerBridge

/-! ### Spectral Norm, Rayleigh Minimum Eigenvalue, and Condition Number -/

section SpectralAndMinEig

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Squared Euclidean action bound `‖M.toEuclideanLin x‖ ^ 2 ≤ ‖M‖ * weightedNorm M x ^ 2`. -/
theorem norm_toEuclideanLin_sq_le_l2_opNorm_mul_weightedNorm_sq {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) (x : EuclideanSpace ℝ ι) :
    ‖M.toEuclideanLin x‖ ^ 2 ≤ ‖M‖ * weightedNorm M x ^ 2 := by
  obtain ⟨A, hA⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp hM
  have hAT : Aᵀ * A = M := by simpa only [conjTranspose_eq_transpose_of_trivial] using hA.symm
  have hnormA : ‖Aᵀ‖ ^ 2 = ‖M‖ := by
    rw [show ‖Aᵀ‖ = ‖A‖ by
      simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose A,
      sq, ← l2_opNorm_conjTranspose_mul_self A, conjTranspose_eq_transpose_of_trivial, hAT]
  calc ‖M.toEuclideanLin x‖ ^ 2 = ‖Aᵀ.toEuclideanLin (A.toEuclideanLin x)‖ ^ 2 := by
        rw [← hAT, mul_toEuclideanLin_apply]
    _ ≤ (‖Aᵀ‖ * ‖A.toEuclideanLin x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le Aᵀ _) 2
    _ = ‖M‖ * weightedNorm M x ^ 2 := by
        rw [mul_pow, hnormA, weightedNorm_eq_norm_toEuclideanLin hAT]

/-- Upper quadratic bound `weightedNorm M x ^ 2 ≤ ‖M‖ * ‖x‖ ^ 2` for `M.PosSemidef`. -/
theorem weightedNorm_sq_le_l2_opNorm_mul_norm_sq {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (x : EuclideanSpace ℝ ι) : weightedNorm M x ^ 2 ≤ ‖M‖ * ‖x‖ ^ 2 := by
  rw [weightedNorm_sq_of_posSemidef hM]
  calc ⟪x, M.toEuclideanLin x⟫_ℝ ≤ ‖x‖ * ‖M.toEuclideanLin x‖ := real_inner_le_norm x _
    _ ≤ ‖x‖ * (‖M‖ * ‖x‖) := mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le M x) (norm_nonneg x)
    _ = ‖M‖ * ‖x‖ ^ 2 := by ring

/-- Lower Euclidean norm bound `‖x‖ ^ 2 ≤ ‖M⁻¹‖ * weightedNorm M x ^ 2` for `M.PosDef`. -/
theorem norm_sq_le_l2_opNorm_inv_mul_weightedNorm_sq {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (x : EuclideanSpace ℝ ι) : ‖x‖ ^ 2 ≤ ‖M⁻¹‖ * weightedNorm M x ^ 2 := by
  have hcancel : M⁻¹.toEuclideanLin (M.toEuclideanLin x) = x := by
    rw [← mul_toEuclideanLin_apply, nonsing_inv_mul M ((isUnit_iff_isUnit_det M).mp hM.isUnit)]
    simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply]
  have h := norm_toEuclideanLin_sq_le_l2_opNorm_mul_weightedNorm_sq hM.inv.posSemidef
    (M.toEuclideanLin x)
  rwa [hcancel, weightedNorm_inv_toEuclideanLin_eq hM] at h

/-- Loewner monotonicity of the Euclidean `ℓ₂` operator norm on `PosSemidef` matrices. -/
theorem l2_opNorm_le_of_le {M N : Matrix ι ι ℝ} (hM : M.PosSemidef) (hle : M ≤ N) :
    ‖M‖ ≤ ‖N‖ := by
  have hN : N.PosSemidef := by simpa only [add_sub_cancel] using hM.add (Matrix.le_iff.mp hle)
  by_cases hne : Nonempty ι
  · rw [hM.l2_opNorm_eq_maxEigenvalue, hN.l2_opNorm_eq_maxEigenvalue]
    obtain ⟨i, hi⟩ := hM.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
    let v : EuclideanSpace ℝ ι := hM.isHermitian.eigenvectorBasis i
    have hv : ‖v‖ = 1 := hM.isHermitian.eigenvectorBasis.norm_eq_one i
    have hMv : ⟪v, M.toEuclideanLin v⟫_ℝ = hM.isHermitian.maxEigenvalue := by
      rw [← hi, inner_toEuclideanLin_eq_dot]
      simpa only [RCLike.re_to_real, star_trivial] using (hM.isHermitian.eigenvalues_eq i).symm
    have hquad := weightedNorm_sq_le_of_le hM hN hle v
    rw [weightedNorm_sq_of_posSemidef hM, weightedNorm_sq_of_posSemidef hN, hMv] at hquad
    have hup := hN.isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq v
    rw [RCLike.re_to_real, hv, one_pow, mul_one] at hup
    exact hquad.trans hup
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    rw [Subsingleton.elim M N]

/-- The Rayleigh-quotient minimum eigenvalue of a real matrix `M`:
`minEig M = sInf {r : ℝ | ∃ v : EuclideanSpace ℝ ι, ‖v‖ = 1 ∧ r = ⟪v, M.toEuclideanLin v⟫_ℝ}`. -/
def minEig (M : Matrix ι ι ℝ) : ℝ :=
  sInf {r : ℝ | ∃ v : EuclideanSpace ℝ ι, ‖v‖ = 1 ∧ r = ⟪v, M.toEuclideanLin v⟫_ℝ}

/-- Unfolded definition of `Matrix.minEig`. -/
theorem minEig_def (M : Matrix ι ι ℝ) :
    minEig M = sInf {r : ℝ | ∃ v : EuclideanSpace ℝ ι, ‖v‖ = 1 ∧ r = ⟪v, M.toEuclideanLin v⟫_ℝ} :=
  by rfl

private lemma rayleighSet_nonempty [Nonempty ι] (M : Matrix ι ι ℝ) :
    {r : ℝ | ∃ v : EuclideanSpace ℝ ι, ‖v‖ = 1 ∧ r = ⟪v, M.toEuclideanLin v⟫_ℝ}.Nonempty := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨_, EuclideanSpace.single i₀ (1 : ℝ), by simp [PiLp.norm_single], rfl⟩

private lemma rayleighSet_bddBelow (M : Matrix ι ι ℝ) :
    BddBelow {r : ℝ | ∃ v : EuclideanSpace ℝ ι, ‖v‖ = 1 ∧ r = ⟪v, M.toEuclideanLin v⟫_ℝ} := by
  refine ⟨-‖M‖, ?_⟩
  rintro r ⟨v, hv, rfl⟩
  have h1 : |⟪v, M.toEuclideanLin v⟫_ℝ| ≤ ‖M‖ := by
    calc |⟪v, M.toEuclideanLin v⟫_ℝ| ≤ ‖v‖ * ‖M.toEuclideanLin v‖ := abs_real_inner_le_norm v _
      _ ≤ ‖v‖ * (‖M‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le M v) (norm_nonneg v)
      _ = ‖M‖ := by rw [hv]; ring
  exact (abs_le.mp h1).1

private lemma minEig_eq_isHermitian_minEigenvalue [Nonempty ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) : minEig M = hM.minEigenvalue := by
  rw [minEig_def]
  apply le_antisymm
  · obtain ⟨i, hi⟩ := hM.isLeast_range_eigenvalues_minEigenvalue.1
    refine csInf_le (rayleighSet_bddBelow M) ⟨hM.eigenvectorBasis i,
      hM.eigenvectorBasis.norm_eq_one i, ?_⟩
    rw [← hi, inner_toEuclideanLin_eq_dot]
    simpa only [RCLike.re_to_real, star_trivial] using hM.eigenvalues_eq i
  · refine le_csInf (rayleighSet_nonempty M) ?_
    rintro r ⟨v, hv, rfl⟩
    simpa only [RCLike.re_to_real, hv, one_pow, mul_one] using
      hM.minEigenvalue_mul_norm_sq_le_re_inner v

@[simp, grind =]
theorem minEig_zero [Nonempty ι] : minEig (0 : Matrix ι ι ℝ) = 0 := by
  rw [minEig_eq_isHermitian_minEigenvalue isHermitian_zero, IsHermitian.minEigenvalue_zero]

@[simp, grind =]
theorem minEig_one [Nonempty ι] : minEig (1 : Matrix ι ι ℝ) = 1 := by
  rw [minEig_eq_isHermitian_minEigenvalue isHermitian_one, IsHermitian.minEigenvalue_one]

/-- Strict positivity of `minEig M` for a positive-definite matrix `M` on a nonempty index type. -/
theorem minEig_pos [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.PosDef) : 0 < minEig M := by
  rw [minEig_eq_isHermitian_minEigenvalue hM.isHermitian]; exact hM.minEigenvalue_pos

/-- Lower Rayleigh-quotient quadratic bound for Hermitian `M`. -/
theorem minEig_mul_norm_sq_le_inner [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (x : EuclideanSpace ℝ ι) : minEig M * ‖x‖ ^ 2 ≤ ⟪x, M.toEuclideanLin x⟫_ℝ := by
  rw [minEig_eq_isHermitian_minEigenvalue hM]
  simpa only [RCLike.re_to_real] using hM.minEigenvalue_mul_norm_sq_le_re_inner x

/-- Lower quadratic bound `minEig M * ‖x‖ ^ 2 ≤ weightedNorm M x ^ 2` for `M.PosSemidef`. -/
theorem minEig_mul_norm_sq_le_weightedNorm_sq [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (x : EuclideanSpace ℝ ι) : minEig M * ‖x‖ ^ 2 ≤ weightedNorm M x ^ 2 := by
  rw [weightedNorm_sq_of_posSemidef hM]; exact minEig_mul_norm_sq_le_inner hM.isHermitian x

/-- Characterization of scalar lower Loewner bounds via `minEig`: `c ≤ minEig M ↔ c • 1 ≤ M`. -/
theorem le_minEig_iff_smul_one_le [Nonempty ι] {c : ℝ} {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    c ≤ minEig M ↔ c • (1 : Matrix ι ι ℝ) ≤ M := by
  rw [le_iff_forall_inner_toEuclideanLin_le (isHermitian_smul_real c isHermitian_one) hM]
  refine ⟨fun hc x ↦ ?_, fun hle ↦ ?_⟩
  · rw [inner_smul_one_toEuclideanLin]
    exact (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans (minEig_mul_norm_sq_le_inner hM x)
  · rw [minEig_def]
    refine le_csInf (rayleighSet_nonempty M) fun r ⟨v, hv, hr⟩ ↦ hr ▸ ?_
    simpa only [inner_smul_one_toEuclideanLin, hv, one_pow, mul_one] using hle v

/-- Canonical scalar lower Loewner bound `minEig M • 1 ≤ M` for Hermitian `M`. -/
theorem minEig_smul_one_le [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    minEig M • (1 : Matrix ι ι ℝ) ≤ M :=
  (le_minEig_iff_smul_one_le hM).mp le_rfl

/-- Reciprocal spectral norm identity `minEig M = ‖M⁻¹‖⁻¹` for positive-definite `M`. -/
theorem minEig_eq_inv_l2_opNorm_inv [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    minEig M = ‖M⁻¹‖⁻¹ := by
  rw [minEig_eq_isHermitian_minEigenvalue hM.isHermitian,
    hM.l2_opNorm_inv_eq_inv_minEigenvalue, inv_inv]

/-- Inverse spectral norm identity `‖M⁻¹‖ = (minEig M)⁻¹` for positive-definite `M`. -/
theorem l2_opNorm_inv_eq_inv_minEig [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ‖M⁻¹‖ = (minEig M)⁻¹ := by
  rw [minEig_eq_inv_l2_opNorm_inv hM, inv_inv]

/-- Positive homogeneity of `minEig`: for `0 ≤ c`, `minEig (c • M) = c * minEig M`. -/
theorem minEig_smul_of_nonneg [Nonempty ι] {c : ℝ} (hc : 0 ≤ c) (M : Matrix ι ι ℝ) :
    minEig (c • M) = c * minEig M := by
  rcases eq_or_lt_of_le hc with rfl | hcpos; · simp [minEig_zero]
  rw [minEig_def, minEig_def]
  apply le_antisymm
  · rw [← div_le_iff₀' hcpos]
    refine le_csInf (rayleighSet_nonempty M) fun _ ⟨v, hv, hr⟩ ↦ hr ▸ (div_le_iff₀' hcpos).mpr ?_
    exact csInf_le (rayleighSet_bddBelow (c • M))
      ⟨v, hv, by rw [map_smul, LinearMap.smul_apply, inner_smul_right]⟩
  · refine le_csInf (rayleighSet_nonempty (c • M)) fun _ ⟨v, hv, hr⟩ ↦ hr ▸ ?_
    rw [map_smul, LinearMap.smul_apply, inner_smul_right]
    exact mul_le_mul_of_nonneg_left (csInf_le (rayleighSet_bddBelow M) ⟨v, hv, rfl⟩) hcpos.le

/-- Loewner monotonicity of `minEig` on real Hermitian matrices. -/
theorem minEig_le_minEig_of_le [Nonempty ι] {M N : Matrix ι ι ℝ}
    (hM : M.IsHermitian) (hN : N.IsHermitian) (hle : M ≤ N) : minEig M ≤ minEig N :=
  (le_minEig_iff_smul_one_le hN).mpr ((minEig_smul_one_le hM).trans hle)

/-- Minimum eigenvalue of a real diagonal matrix. -/
theorem minEig_diagonal [Nonempty ι] (d : ι → ℝ) :
    minEig (diagonal d) = Finset.univ.inf' Finset.univ_nonempty d := by
  have hD : (diagonal d).IsHermitian := isHermitian_iff_isSymm.mpr (isSymm_diagonal d)
  apply le_antisymm
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty d
    rw [hi₀, minEig_def]
    refine csInf_le (rayleighSet_bddBelow (diagonal d))
      ⟨EuclideanSpace.single i₀ (1 : ℝ), by simp [PiLp.norm_single], ?_⟩
    rw [inner_toEuclideanLin_eq_dot]; simp [dotProduct, mulVec_diagonal]
  · rw [le_minEig_iff_smul_one_le hD, Matrix.le_iff,
      show diagonal d - (Finset.univ.inf' Finset.univ_nonempty d) • (1 : Matrix ι ι ℝ) =
        diagonal (fun i ↦ d i - Finset.univ.inf' Finset.univ_nonempty d) by
        ext i j; by_cases hij : i = j <;> simp [hij]]
    exact PosSemidef.diagonal fun i ↦ sub_nonneg.mpr (Finset.inf'_le d (Finset.mem_univ i))

/-- Euclidean `ℓ₂` operator norm of a nonnegative real diagonal matrix. -/
theorem l2_opNorm_diagonal_pos [Nonempty ι] {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    ‖diagonal d‖ = Finset.univ.sup' Finset.univ_nonempty d := by
  rw [l2_opNorm_diagonal]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty d :=
    (hd i₀).trans (Finset.le_sup' d (Finset.mem_univ i₀))
  refine le_antisymm ((pi_norm_le_iff_of_nonneg hsup_nn).mpr fun i ↦ ?_)
    (Finset.sup'_le _ _ fun i _ ↦ ?_)
  · rw [Real.norm_of_nonneg (hd i)]; exact Finset.le_sup' d (Finset.mem_univ i)
  · simpa only [Real.norm_of_nonneg (hd i)] using norm_le_pi_norm d i

/-- The spectral condition number `‖M‖ / minEig M` of a real square matrix `M`. -/
def condNum (M : Matrix ι ι ℝ) : ℝ := ‖M‖ / minEig M

/-- Unfolded definition of `Matrix.condNum`. -/
theorem condNum_def (M : Matrix ι ι ℝ) : condNum M = ‖M‖ / minEig M := by rfl

@[simp, grind =]
theorem condNum_one [Nonempty ι] : condNum (1 : Matrix ι ι ℝ) = 1 := by
  rw [condNum_def, minEig_one, ← diagonal_one, l2_opNorm_diagonal_pos (fun _ ↦ zero_le_one)]; simp

/-- The condition number of a positive-definite matrix on a nonempty index type is at least `1`. -/
theorem one_le_condNum [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.PosDef) : 1 ≤ condNum M := by
  rw [condNum_def, one_le_div (minEig_pos hM)]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let e : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hlo := minEig_mul_norm_sq_le_weightedNorm_sq hM.posSemidef e
  have hup := weightedNorm_sq_le_l2_opNorm_mul_norm_sq hM.posSemidef e
  rw [he, one_pow, mul_one] at hlo hup; exact hlo.trans hup

/-- Positive scalar invariance of `condNum`: for `0 < c`, `condNum (c • M) = condNum M`. -/
theorem condNum_smul_pos [Nonempty ι] {c : ℝ} (hc : 0 < c) (M : Matrix ι ι ℝ) :
    condNum (c • M) = condNum M := by
  rw [condNum_def, condNum_def, norm_smul, Real.norm_of_nonneg hc.le,
    minEig_smul_of_nonneg hc.le, mul_div_mul_left _ _ hc.ne']

/-- Condition number of a positive real diagonal matrix. -/
theorem condNum_diagonal [Nonempty ι] {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    condNum (diagonal d) =
      Finset.univ.sup' Finset.univ_nonempty d / Finset.univ.inf' Finset.univ_nonempty d := by
  rw [condNum_def, l2_opNorm_diagonal_pos (fun i ↦ (hd i).le), minEig_diagonal]

end SpectralAndMinEig

/-! ### Multiplicative Loewner / Thompson Metric Equivalence Factor -/

section MetricDistBase

variable {ι : Type*}

/-- The multiplicative Loewner / Thompson metric equivalence factor
$\Delta(M, N) = \inf \{ d \ge 1 : d^{-1} M \le N \le d M \}$. -/
def metricDist (M N : Matrix ι ι ℝ) : ℝ :=
  sInf {d : ℝ | 1 ≤ d ∧ d⁻¹ • M ≤ N ∧ N ≤ d • M}

/-- Unfolded definition of `Matrix.metricDist`. -/
theorem metricDist_def (M N : Matrix ι ι ℝ) :
    metricDist M N = sInf {d : ℝ | 1 ≤ d ∧ d⁻¹ • M ≤ N ∧ N ≤ d • M} := by rfl

private lemma metricDistSet_bddBelow (M N : Matrix ι ι ℝ) :
    BddBelow {d : ℝ | 1 ≤ d ∧ d⁻¹ • M ≤ N ∧ N ≤ d • M} := ⟨1, fun _ hd ↦ hd.1⟩

private lemma metricDistSet_isClosed (M N : Matrix ι ι ℝ) :
    IsClosed {d : ℝ | 1 ≤ d ∧ d⁻¹ • M ≤ N ∧ N ≤ d • M} := by
  rw [← isSeqClosed_iff_isClosed]
  intro u d hu hlim
  have hd1 : 1 ≤ d := ge_of_tendsto' hlim fun n ↦ (hu n).1
  have hinv : Filter.Tendsto (fun n ↦ (u n)⁻¹ • M) Filter.atTop (nhds (d⁻¹ • M)) :=
    (hlim.inv₀ (zero_lt_one.trans_le hd1).ne').smul tendsto_const_nhds
  exact ⟨hd1, le_of_tendsto_of_tendsto' hinv tendsto_const_nhds fun n ↦ (hu n).2.1,
    le_of_tendsto_of_tendsto' tendsto_const_nhds (hlim.smul tendsto_const_nhds) fun n ↦ (hu n).2.2⟩

@[simp, grind =]
theorem metricDist_self (M : Matrix ι ι ℝ) : metricDist M M = 1 := by
  have hmem : (1 : ℝ) ∈ {d : ℝ | 1 ≤ d ∧ d⁻¹ • M ≤ M ∧ M ≤ d • M} := by simp
  exact le_antisymm (csInf_le (metricDistSet_bddBelow M M) hmem)
    (le_csInf ⟨1, hmem⟩ fun _ hd ↦ hd.1)

/-- Symmetry of the multiplicative Loewner metric equivalence factor. -/
theorem metricDist_comm (M N : Matrix ι ι ℝ) : metricDist M N = metricDist N M := by
  rw [metricDist_def, metricDist_def]; congr 1; ext d
  have hswap : ∀ A B : Matrix ι ι ℝ,
      (1 ≤ d ∧ d⁻¹ • A ≤ B ∧ B ≤ d • A) → (1 ≤ d ∧ d⁻¹ • B ≤ A ∧ A ≤ d • B) := by
    intro A B ⟨hd1, hlo, hup⟩
    have hd0 : 0 < d := zero_lt_one.trans_le hd1
    refine ⟨hd1, ?_, ?_⟩
    · have := smul_le_smul_of_nonneg (inv_nonneg.mpr hd0.le) hup
      rwa [smul_smul, inv_mul_cancel₀ hd0.ne', one_smul] at this
    · have := smul_le_smul_of_nonneg hd0.le hlo
      rwa [smul_smul, mul_inv_cancel₀ hd0.ne', one_smul] at this
  exact ⟨hswap M N, hswap N M⟩

end MetricDistBase

section MetricDistFinite

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Finite ι]

private lemma metricDistSet_nonempty {M N : Matrix ι ι ℝ} (hM : M.PosDef) (hN : N.PosDef) :
    {d : ℝ | 1 ≤ d ∧ d⁻¹ • M ≤ N ∧ N ≤ d • M}.Nonempty := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  by_cases hne : Nonempty ι
  · let d : ℝ := max 1 (max (‖N‖ / minEig M) (‖M‖ / minEig N))
    have hd1 : 1 ≤ d := le_max_left _ _
    have hdpos : 0 < d := zero_lt_one.trans_le hd1
    have hbd : ∀ {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) {c : ℝ},
        0 < c → ‖A‖ / minEig B ≤ c → A ≤ c • B := fun {A B} hA hB {c} hc hle ↦ by
      rw [le_iff_forall_inner_toEuclideanLin_le hA.isHermitian
        (isHermitian_smul_real c hB.isHermitian)]
      intro x; rw [map_smul, LinearMap.smul_apply, inner_smul_right]
      have h1 := weightedNorm_sq_le_l2_opNorm_mul_norm_sq hA.posSemidef x
      rw [weightedNorm_sq_of_posSemidef hA.posSemidef] at h1
      have h2 := minEig_mul_norm_sq_le_inner hB.isHermitian x
      have h3 : ‖A‖ ≤ c * minEig B := (div_le_iff₀ (minEig_pos hB)).mp hle
      nlinarith [sq_nonneg ‖x‖]
    have hlow : d⁻¹ • M ≤ N := by
      have hMN := hbd hM hN hdpos ((le_max_right _ _).trans (le_max_right _ _))
      have := smul_le_smul_of_nonneg (inv_nonneg.mpr hdpos.le) hMN
      rwa [smul_smul, inv_mul_cancel₀ hdpos.ne', one_smul] at this
    exact ⟨d, hd1, hlow, hbd hN hM hdpos ((le_max_left _ _).trans (le_max_right _ _))⟩
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    refine ⟨1, le_rfl, ?_, ?_⟩ <;> rw [Subsingleton.elim M N] <;> simp

/-- For positive-definite `M, N`, `1 ≤ metricDist M N`. -/
theorem one_le_metricDist {M N : Matrix ι ι ℝ} (hM : M.PosDef) (hN : N.PosDef) :
    1 ≤ metricDist M N := le_csInf (metricDistSet_nonempty hM hN) fun _ hd ↦ hd.1

/-- Strict positivity of `metricDist M N` for positive-definite `M, N`. -/
theorem metricDist_pos {M N : Matrix ι ι ℝ} (hM : M.PosDef) (hN : N.PosDef) :
    0 < metricDist M N := zero_lt_one.trans_le (one_le_metricDist hM hN)

/-- Attainment of the lower Loewner sandwich: `(metricDist M N)⁻¹ • M ≤ N`. -/
theorem inv_metricDist_smul_le {M N : Matrix ι ι ℝ} (hM : M.PosDef) (hN : N.PosDef) :
    (metricDist M N)⁻¹ • M ≤ N :=
  ((metricDistSet_isClosed M N).csInf_mem (metricDistSet_nonempty hM hN)
    (metricDistSet_bddBelow M N)).2.1

/-- Attainment of the upper Loewner sandwich: `N ≤ metricDist M N • M`. -/
theorem le_metricDist_smul {M N : Matrix ι ι ℝ} (hM : M.PosDef) (hN : N.PosDef) :
    N ≤ metricDist M N • M :=
  ((metricDistSet_isClosed M N).csInf_mem (metricDistSet_nonempty hM hN)
    (metricDistSet_bddBelow M N)).2.2

/-- Exact threshold characterization `metricDist M N ≤ d ↔ 1 ≤ d ∧ d⁻¹ • M ≤ N ∧ N ≤ d • M`. -/
theorem metricDist_le_iff {M N : Matrix ι ι ℝ} (hM : M.PosDef) (hN : N.PosDef) {d : ℝ} :
    metricDist M N ≤ d ↔ 1 ≤ d ∧ d⁻¹ • M ≤ N ∧ N ≤ d • M := by
  refine ⟨fun h ↦ ?_, fun h ↦ csInf_le (metricDistSet_bddBelow M N) h⟩
  have h1 := one_le_metricDist hM hN
  exact ⟨h1.trans h,
    (smul_le_smul_of_posSemidef (inv_anti₀ (zero_lt_one.trans_le h1) h) hM.posSemidef).trans
      (inv_metricDist_smul_le hM hN),
    (le_metricDist_smul hM hN).trans (smul_le_smul_of_posSemidef h hM.posSemidef)⟩

/-- Submultiplicativity `metricDist M P ≤ metricDist M N * metricDist N P`. -/
theorem metricDist_le_mul {M N P : Matrix ι ι ℝ} (hM : M.PosDef) (hN : N.PosDef) (hP : P.PosDef) :
    metricDist M P ≤ metricDist M N * metricDist N P := by
  rw [metricDist_le_iff hM hP]
  have h1 := one_le_metricDist hM hN; have h2 := one_le_metricDist hN hP
  have h2pos : 0 < metricDist N P := zero_lt_one.trans_le h2
  refine ⟨one_le_mul_of_one_le_of_one_le h1 h2, ?_, ?_⟩
  · calc (metricDist M N * metricDist N P)⁻¹ • M
        = (metricDist N P)⁻¹ • ((metricDist M N)⁻¹ • M) := by rw [mul_inv, smul_smul, mul_comm]
      _ ≤ (metricDist N P)⁻¹ • N :=
          smul_le_smul_of_nonneg (inv_nonneg.mpr h2pos.le) (inv_metricDist_smul_le hM hN)
      _ ≤ P := inv_metricDist_smul_le hN hP
  · calc P ≤ metricDist N P • N := le_metricDist_smul hN hP
      _ ≤ metricDist N P • (metricDist M N • M) :=
          smul_le_smul_of_nonneg h2pos.le (le_metricDist_smul hM hN)
      _ = (metricDist M N * metricDist N P) • M := by rw [smul_smul, mul_comm]

/-- Scaling upper bound `metricDist M (c • M) ≤ c` for `1 ≤ c` and `M.PosDef`. -/
theorem metricDist_smul_self_le {c : ℝ} (hc : 1 ≤ c) {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    metricDist M (c • M) ≤ c := by
  rw [metricDist_le_iff hM (hM.smul (zero_lt_one.trans_le hc))]
  exact ⟨hc, smul_le_smul_of_posSemidef ((inv_le_one_of_one_le₀ hc).trans hc) hM.posSemidef, le_rfl⟩

/-- Exact scaling formula `metricDist M (c • M) = c` for `1 ≤ c`, `M.PosDef`, `[Nonempty ι]`. -/
theorem metricDist_smul_self [Nonempty ι] {c : ℝ} (hc : 1 ≤ c) {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    metricDist M (c • M) = c := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  apply le_antisymm (metricDist_smul_self_le hc hM)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let e : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ (1 : ℝ)
  have hpos : 0 < ⟪e, M.toEuclideanLin e⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_dot]
    simpa only [star_trivial] using hM.dotProduct_mulVec_pos fun h0 ↦ by
      have := congrFun h0 i₀; simp [e] at this
  have hquad := (le_iff_forall_inner_toEuclideanLin_le (isHermitian_smul_real c hM.isHermitian)
    (isHermitian_smul_real _ hM.isHermitian)).mp
    (le_metricDist_smul hM (hM.smul (zero_lt_one.trans_le hc))) e
  simp only [map_smul, LinearMap.smul_apply, inner_smul_right] at hquad
  exact le_of_mul_le_mul_right hquad hpos

/-- Scaling comparison `metricDist M (c • N) ≤ c * metricDist M N` for `1 ≤ c`. -/
theorem metricDist_smul_right_le {c : ℝ} (hc : 1 ≤ c) {M N : Matrix ι ι ℝ}
    (hM : M.PosDef) (hN : N.PosDef) : metricDist M (c • N) ≤ c * metricDist M N := by
  calc metricDist M (c • N) ≤ metricDist M N * metricDist N (c • N) :=
        metricDist_le_mul hM hN (hN.smul (zero_lt_one.trans_le hc))
    _ ≤ metricDist M N * c :=
        mul_le_mul_of_nonneg_left (metricDist_smul_self_le hc hN) (metricDist_pos hM hN).le
    _ = c * metricDist M N := mul_comm _ _

/-- Diagonal characterization of `metricDist` for positive diagonals `d₁, d₂`. -/
theorem metricDist_diagonal_le_iff [DecidableEq ι] {d₁ d₂ : ι → ℝ}
    (h₁ : ∀ i, 0 < d₁ i) (h₂ : ∀ i, 0 < d₂ i) {d : ℝ} :
    metricDist (diagonal d₁) (diagonal d₂) ≤ d ↔
      1 ≤ d ∧ ∀ i, d⁻¹ * d₁ i ≤ d₂ i ∧ d₂ i ≤ d * d₁ i := by
  rw [metricDist_le_iff (PosDef.diagonal h₁) (PosDef.diagonal h₂)]
  have hsub₁ : ∀ c : ℝ, diagonal d₂ - c • diagonal d₁ = diagonal (fun i ↦ d₂ i - c * d₁ i) :=
    fun c ↦ by ext i j; by_cases hij : i = j <;> simp [hij]
  have hsub₂ : ∀ c : ℝ, c • diagonal d₁ - diagonal d₂ = diagonal (fun i ↦ c * d₁ i - d₂ i) :=
    fun c ↦ by ext i j; by_cases hij : i = j <;> simp [hij]
  have hdiag_psd : ∀ f : ι → ℝ, (diagonal f).PosSemidef ↔ ∀ i, 0 ≤ f i := fun f ↦
    ⟨fun h i ↦ by simpa only [diagonal_apply_eq] using h.diag_nonneg (i := i),
     fun h ↦ PosSemidef.diagonal h⟩
  simp only [Matrix.le_iff, hsub₁, hsub₂, hdiag_psd, sub_nonneg, forall_and]

end MetricDistFinite

section MetricDistFintype

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inv_smul_posDef {c : ℝ} (hc : 0 < c) {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  let _ : Invertible c := invertibleOfNonzero hc.ne'
  rw [Matrix.inv_smul M c ((isUnit_iff_isUnit_det M).mp hM.isUnit), invOf_eq_inv]

/-- Inversion invariance `metricDist M⁻¹ N⁻¹ = metricDist M N` for positive-definite `M, N`. -/
theorem metricDist_inv {M N : Matrix ι ι ℝ} (hM : M.PosDef) (hN : N.PosDef) :
    metricDist M⁻¹ N⁻¹ = metricDist M N := by
  have hdir : ∀ {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef),
      metricDist A⁻¹ B⁻¹ ≤ metricDist A B := fun {A B} hA hB ↦ by
    rw [metricDist_le_iff hA.inv hB.inv]
    have hd := metricDist_pos hA hB
    refine ⟨one_le_metricDist hA hB, ?_, ?_⟩
    · have h := hB.inv_le_inv (le_metricDist_smul hA hB)
      rwa [inv_smul_posDef hd hA] at h
    · have h := (hA.smul (inv_pos.mpr hd)).inv_le_inv (inv_metricDist_smul_le hA hB)
      rwa [inv_smul_posDef (inv_pos.mpr hd) hA, inv_inv] at h
  refine le_antisymm (hdir hM hN) ?_
  have hMinv : (M⁻¹)⁻¹ = M := nonsing_inv_nonsing_inv M ((isUnit_iff_isUnit_det M).mp hM.isUnit)
  have hNinv : (N⁻¹)⁻¹ = N := nonsing_inv_nonsing_inv N ((isUnit_iff_isUnit_det N).mp hN.isUnit)
  simpa only [hMinv, hNinv] using hdir hM.inv hN.inv

/-- Squared weighted-norm comparison via `metricDist`. -/
theorem weightedNorm_sq_le_metricDist_mul {M N : Matrix ι ι ℝ} (hM : M.PosDef) (hN : N.PosDef)
    (x : EuclideanSpace ℝ ι) : weightedNorm N x ^ 2 ≤ metricDist M N * weightedNorm M x ^ 2 := by
  have h := weightedNorm_sq_le_of_le hN.posSemidef
    (hM.posSemidef.smul (metricDist_pos hM hN).le) (le_metricDist_smul hM hN) x
  rwa [weightedNorm_smul_sq_of_posSemidef (metricDist_pos hM hN).le hM.posSemidef] at h

/-- Inverse squared weighted-norm comparison via `metricDist`. -/
theorem weightedNorm_inv_sq_le_metricDist_mul {M N : Matrix ι ι ℝ} (hM : M.PosDef) (hN : N.PosDef)
    (x : EuclideanSpace ℝ ι) :
    weightedNorm N⁻¹ x ^ 2 ≤ metricDist M N * weightedNorm M⁻¹ x ^ 2 := by
  rw [← metricDist_inv hM hN]; exact weightedNorm_sq_le_metricDist_mul hM.inv hN.inv x

/-- Spectral norm comparison `‖N‖ ≤ metricDist M N * ‖M‖`. -/
theorem l2_opNorm_le_metricDist_mul {M N : Matrix ι ι ℝ} (hM : M.PosDef) (hN : N.PosDef) :
    ‖N‖ ≤ metricDist M N * ‖M‖ := by
  have h := l2_opNorm_le_of_le hN.posSemidef (le_metricDist_smul hM hN)
  rwa [norm_smul, Real.norm_of_nonneg (metricDist_pos hM hN).le] at h

/-- Inverse spectral norm comparison `‖N⁻¹‖ ≤ metricDist M N * ‖M⁻¹‖`. -/
theorem l2_opNorm_inv_le_metricDist_mul {M N : Matrix ι ι ℝ} (hM : M.PosDef) (hN : N.PosDef) :
    ‖N⁻¹‖ ≤ metricDist M N * ‖M⁻¹‖ := by
  rw [← metricDist_inv hM hN]; exact l2_opNorm_le_metricDist_mul hM.inv hN.inv

/-- Minimum eigenvalue comparison `(metricDist M N)⁻¹ * minEig M ≤ minEig N`. -/
theorem inv_metricDist_mul_minEig_le [Nonempty ι] {M N : Matrix ι ι ℝ}
    (hM : M.PosDef) (hN : N.PosDef) : (metricDist M N)⁻¹ * minEig M ≤ minEig N := by
  have h := minEig_le_minEig_of_le (isHermitian_smul_real _ hM.isHermitian) hN.isHermitian
    (inv_metricDist_smul_le hM hN)
  rwa [minEig_smul_of_nonneg (inv_nonneg.mpr (metricDist_pos hM hN).le) M] at h

end MetricDistFintype

/-! ### Perturbation Bounds and Multiplicative Loewner Metric Balls -/

section Perturbation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Matrix.Norms.Frobenius in
/-- Comparison between the Euclidean `ℓ₂` operator norm (`Matrix.instL2OpNormedAddCommGroup`)
and the Frobenius norm (`Matrix.Norms.Frobenius`) on `Matrix m n ℝ`. -/
theorem l2_opNorm_le_frobenius {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    @Norm.norm (Matrix m n ℝ) instL2OpNormedAddCommGroup.toNorm A ≤ ‖A‖ := by
  have hop : @Norm.norm (Matrix m n ℝ) instL2OpNormedAddCommGroup.toNorm A =
      ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
    open scoped Matrix.Norms.L2Operator in
    exact Matrix.l2_opNorm_def A
  rw [hop]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  have hfrob : ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg x))).mp ?_
  rw [mul_pow, hfrob, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  change (A *ᵥ x.ofLp) i ^ 2 ≤ (∑ j : n, A i j ^ 2) * ∑ j : n, ‖x.ofLp j‖ ^ 2
  simpa only [Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x.ofLp j)

open scoped Matrix.Norms.L2Operator in
private lemma abs_inner_sub_le_ratio_mul [Nonempty ι] {M N : Matrix ι ι ℝ} (hM : M.PosDef)
    (x : EuclideanSpace ℝ ι) :
    |⟪x, N.toEuclideanLin x⟫_ℝ - ⟪x, M.toEuclideanLin x⟫_ℝ| ≤
      (‖N - M‖ / minEig M) * ⟪x, M.toEuclideanLin x⟫_ℝ := by
  have hMpos : 0 < minEig M := minEig_pos hM
  have hdiff : |⟪x, (N - M).toEuclideanLin x⟫_ℝ| ≤ ‖N - M‖ * ‖x‖ ^ 2 := by
    calc |⟪x, (N - M).toEuclideanLin x⟫_ℝ| ≤ ‖x‖ * ‖(N - M).toEuclideanLin x‖ :=
          abs_real_inner_le_norm x _
      _ ≤ ‖x‖ * (‖N - M‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le (N - M) x) (norm_nonneg x)
      _ = ‖N - M‖ * ‖x‖ ^ 2 := by ring
  rw [map_sub, LinearMap.sub_apply, inner_sub_right] at hdiff
  calc |⟪x, N.toEuclideanLin x⟫_ℝ - ⟪x, M.toEuclideanLin x⟫_ℝ|
      ≤ (‖N - M‖ / minEig M) * (minEig M * ‖x‖ ^ 2) := by
        simpa only [show (‖N - M‖ / minEig M) * (minEig M * ‖x‖ ^ 2) = ‖N - M‖ * ‖x‖ ^ 2 by
          field_simp] using hdiff
    _ ≤ (‖N - M‖ / minEig M) * ⟪x, M.toEuclideanLin x⟫_ℝ :=
        mul_le_mul_of_nonneg_left (minEig_mul_norm_sq_le_inner hM.isHermitian x)
          (div_nonneg (norm_nonneg _) hMpos.le)

open scoped Matrix.Norms.L2Operator in
/-- Spectral-norm perturbation stability for `metricDist`: if `M.PosDef`, `N.IsHermitian`,
`[Nonempty ι]`, and `η = ‖N - M‖ / minEig M < 1`, then `N.PosDef`, `(1 - η) • M ≤ N`,
`N ≤ (1 + η) • M`, and `metricDist M N ≤ (1 - η)⁻¹`. -/
theorem metricDist_le_inv_one_sub_of_l2_opNorm [Nonempty ι] {M N : Matrix ι ι ℝ}
    (hM : M.PosDef) (hN : N.IsHermitian) (hη : ‖N - M‖ / minEig M < 1) :
    let η := ‖N - M‖ / minEig M
    N.PosDef ∧ (1 - η) • M ≤ N ∧ N ≤ (1 + η) • M ∧ metricDist M N ≤ (1 - η)⁻¹ := by
  intro η
  have hη_nn : 0 ≤ η := div_nonneg (norm_nonneg _) (minEig_pos hM).le
  have h1sub : 0 < 1 - η := sub_pos.mpr hη
  have hlow : (1 - η) • M ≤ N := by
    rw [le_iff_forall_inner_toEuclideanLin_le (isHermitian_smul_real _ hM.isHermitian) hN]
    intro x; rw [map_smul, LinearMap.smul_apply, inner_smul_right]
    linarith [(abs_le.mp (abs_inner_sub_le_ratio_mul (N := N) hM x)).1]
  have hup : N ≤ (1 + η) • M := by
    rw [le_iff_forall_inner_toEuclideanLin_le hN (isHermitian_smul_real _ hM.isHermitian)]
    intro x; rw [map_smul, LinearMap.smul_apply, inner_smul_right]
    linarith [(abs_le.mp (abs_inner_sub_le_ratio_mul (N := N) hM x)).2]
  have hNpos : N.PosDef := by
    simpa only [add_sub_cancel] using (hM.smul h1sub).add_posSemidef (Matrix.le_iff.mp hlow)
  have hmd : metricDist M N ≤ (1 - η)⁻¹ := by
    rw [metricDist_le_iff hM hNpos]
    refine ⟨(one_le_inv₀ h1sub).mpr (by linarith), by rwa [inv_inv], ?_⟩
    have hle_c : 1 + η ≤ (1 - η)⁻¹ := by
      rw [le_inv_comm₀ (by linarith) h1sub, inv_eq_one_div, le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg η]
    exact hup.trans (smul_le_smul_of_posSemidef hle_c hM.posSemidef)
  exact ⟨hNpos, hlow, hup, hmd⟩

open scoped Matrix.Norms.Frobenius in
/-- Frobenius-norm perturbation stability for `metricDist`: if `M.PosDef`, `N.IsHermitian`,
`[Nonempty ι]`, and `η = ‖N - M‖_F / minEig M < 1`, then `N.PosDef`, `(1 - η) • M ≤ N`,
`N ≤ (1 + η) • M`, and `metricDist M N ≤ (1 - η)⁻¹`. -/
theorem metricDist_le_inv_one_sub_of_frobenius [Nonempty ι] {M N : Matrix ι ι ℝ}
    (hM : M.PosDef) (hN : N.IsHermitian) (hη : ‖N - M‖ / minEig M < 1) :
    let η := ‖N - M‖ / minEig M
    N.PosDef ∧ (1 - η) • M ≤ N ∧ N ≤ (1 + η) • M ∧ metricDist M N ≤ (1 - η)⁻¹ := by
  intro η
  let η₂ : ℝ := @Norm.norm (Matrix ι ι ℝ) instL2OpNormedAddCommGroup.toNorm (N - M) / minEig M
  have hle : η₂ ≤ η :=
    div_le_div_of_nonneg_right (l2_opNorm_le_frobenius (N - M)) (minEig_pos hM).le
  obtain ⟨hNpos, hlow₂, hup₂, hmd₂⟩ :=
    metricDist_le_inv_one_sub_of_l2_opNorm hM hN (hle.trans_lt hη)
  exact ⟨hNpos,
    (smul_le_smul_of_posSemidef (by linarith) hM.posSemidef).trans hlow₂,
    hup₂.trans (smul_le_smul_of_posSemidef (by linarith) hM.posSemidef),
    hmd₂.trans (inv_anti₀ (sub_pos.mpr hη) (by linarith))⟩

end Perturbation

section LoewnerMetricBalls

variable {ι : Type*}

/-- The multiplicative Loewner metric ball `{N : Matrix ι ι ℝ | d⁻¹ • M ≤ N ∧ N ≤ d • M}`
centered at `M` with factor `d`. -/
def loewnerMetricBall (M : Matrix ι ι ℝ) (d : ℝ) : Set (Matrix ι ι ℝ) :=
  {N : Matrix ι ι ℝ | d⁻¹ • M ≤ N ∧ N ≤ d • M}

/-- Unfolded definition of `Matrix.loewnerMetricBall`. -/
theorem loewnerMetricBall_def (M : Matrix ι ι ℝ) (d : ℝ) :
    loewnerMetricBall M d = {N : Matrix ι ι ℝ | d⁻¹ • M ≤ N ∧ N ≤ d • M} := by rfl

@[simp, grind =]
theorem mem_loewnerMetricBall_iff {M N : Matrix ι ι ℝ} {d : ℝ} :
    N ∈ loewnerMetricBall M d ↔ d⁻¹ • M ≤ N ∧ N ≤ d • M := by rw [loewnerMetricBall_def]; rfl

/-- Every multiplicative Loewner metric ball `loewnerMetricBall M d` is closed. -/
theorem isClosed_loewnerMetricBall (M : Matrix ι ι ℝ) (d : ℝ) :
    IsClosed (loewnerMetricBall M d) := by
  have heq : loewnerMetricBall M d = Set.Icc (d⁻¹ • M) (d • M) := by rfl
  rw [heq]; exact isClosed_Icc

/-- Every multiplicative Loewner metric ball `loewnerMetricBall M d` is convex. -/
theorem convex_loewnerMetricBall (M : Matrix ι ι ℝ) (d : ℝ) :
    Convex ℝ (loewnerMetricBall M d) := by
  intro A hA B hB a b ha hb hab
  rw [mem_loewnerMetricBall_iff] at hA hB ⊢
  refine ⟨?_, ?_⟩
  · calc d⁻¹ • M = a • (d⁻¹ • M) + b • (d⁻¹ • M) := by rw [← add_smul, hab, one_smul]
      _ ≤ a • A + b • B :=
          add_le_add (smul_le_smul_of_nonneg ha hA.1) (smul_le_smul_of_nonneg hb hB.1)
  · calc a • A + b • B ≤ a • (d • M) + b • (d • M) :=
          add_le_add (smul_le_smul_of_nonneg ha hA.2) (smul_le_smul_of_nonneg hb hB.2)
      _ = d • M := by rw [← add_smul, hab, one_smul]

/-- For positive-definite `M` and `1 ≤ d`, every matrix in `loewnerMetricBall M d` is positive
definite. -/
theorem loewnerMetricBall_subset_posDef {M : Matrix ι ι ℝ} (hM : M.PosDef) {d : ℝ} (hd : 1 ≤ d) :
    loewnerMetricBall M d ⊆ {N : Matrix ι ι ℝ | N.PosDef} := fun N hN ↦ by
  rw [Set.mem_ofPred_eq]
  simpa only [add_sub_cancel] using
    (hM.smul (inv_pos.mpr (zero_lt_one.trans_le hd))).add_posSemidef (Matrix.le_iff.mp hN.1)

end LoewnerMetricBalls

/-! ### Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

open scoped Matrix.Norms.L2Operator

/-- Concrete `Fin 2` non-vacuity and sharpness witness: for `M = diag(1, 2)` and
`N = diag(5 / 3, 3 / 2)`, both are positive definite with `minEig M = 1`, `‖M‖ = 2`,
`condNum M = 2`, `metricDist M N = 5 / 3`, `N ∈ loewnerMetricBall M (5 / 3)`, and
`N ∉ loewnerMetricBall M d` for every `d ∈ [1, 5 / 3)`. -/
theorem metricEquivalence_witness_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
    let N : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![5 / 3, 3 / 2]
    Nontrivial (Fin 2) ∧ M.PosDef ∧ N.PosDef ∧
      minEig M = 1 ∧ ‖M‖ = 2 ∧ condNum M = 2 ∧
      metricDist M N = 5 / 3 ∧ N ∈ loewnerMetricBall M (5 / 3) ∧
      ∀ d, 1 ≤ d → d < 5 / 3 → N ∉ loewnerMetricBall M d := by
  dsimp only
  set d₁ : Fin 2 → ℝ := ![1, 2]; set d₂ : Fin 2 → ℝ := ![5 / 3, 3 / 2]
  set M : Matrix (Fin 2) (Fin 2) ℝ := diagonal d₁
  set N : Matrix (Fin 2) (Fin 2) ℝ := diagonal d₂
  have hd₁ : ∀ i, 0 < d₁ i := fun i ↦ by fin_cases i <;> norm_num [d₁]
  have hd₂ : ∀ i, 0 < d₂ i := fun i ↦ by fin_cases i <;> norm_num [d₂]
  have hM : M.PosDef := PosDef.diagonal hd₁; have hN : N.PosDef := PosDef.diagonal hd₂
  have hmin : minEig M = 1 := by
    rw [minEig_diagonal]
    exact le_antisymm (Finset.inf'_le d₁ (Finset.mem_univ (0 : Fin 2)))
      (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i <;> norm_num [d₁])
  have hnorm : ‖M‖ = 2 := by
    rw [l2_opNorm_diagonal_pos (fun i ↦ (hd₁ i).le)]
    exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num [d₁])
      (Finset.le_sup' d₁ (Finset.mem_univ (1 : Fin 2)))
  have hcond : condNum M = 2 := by rw [condNum_def, hnorm, hmin, div_one]
  have hmd_le : metricDist M N ≤ 5 / 3 := by
    rw [metricDist_diagonal_le_iff hd₁ hd₂]
    exact ⟨by norm_num, fun i ↦ by fin_cases i <;> norm_num [d₁, d₂]⟩
  have hmd_ge : 5 / 3 ≤ metricDist M N := by
    have h0 := ((metricDist_diagonal_le_iff hd₁ hd₂ (d := metricDist M N)).mp le_rfl).2 0 |>.2
    norm_num [d₁, d₂] at h0; linarith
  have hmd : metricDist M N = 5 / 3 := le_antisymm hmd_le hmd_ge
  have hball : N ∈ loewnerMetricBall M (5 / 3) := by
    rw [mem_loewnerMetricBall_iff, ← hmd]
    exact ⟨inv_metricDist_smul_le hM hN, le_metricDist_smul hM hN⟩
  refine ⟨inferInstance, hM, hN, hmin, hnorm, hcond, hmd, hball, fun d hd1 hdlt hmem ↦ ?_⟩
  have hle : metricDist M N ≤ d := (metricDist_le_iff hM hN).mpr ⟨hd1, hmem.1, hmem.2⟩
  linarith

end Witnesses

end MetricEquivalence

end Matrix
