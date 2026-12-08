module

public import PaperLib.Analysis.Matrix.EffectiveRank
public import PaperLib.Probability.Concentration.SubGamma
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Probability.Distributions.Gaussian.QuadraticForm

import PaperLib.Analysis.Matrix.Cholesky
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub

/-!
# Hsu–Kakade–Zhang Concentration for Gaussian Quadratic Forms

Sharp spectral sub-gamma moment-generating bounds and Hsu–Kakade–Zhang (2012, Proposition 1.1)
concentration inequalities for symmetric and positive semidefinite quadratic forms of standard
and centered multivariate Gaussian random vectors:

1. **Spectral trace, Frobenius, and operator-norm bounds**: eigenvalue expansion of `(B * B).trace`,
   squared Frobenius norm identities `‖B‖_F ^ 2 = (B * B).trace` and `‖M‖_F ^ 2 = (Mᵀ * M).trace`,
   eigenvalue domination by `‖B‖_op`, and the PSD trace bound `(S * S).trace ≤ S.trace ^ 2`.
2. **Sub-gamma MGF bounds**: two-sided `(2 * (B * B).trace, 2 * ‖B‖)` sub-gamma MGF bound for
   `⟪g, B g⟫ - B.trace` under `stdGaussian` (and any `HasLaw`), sharp `(2 * (S * S).trace, 2 * ‖S‖)`
   upper-tail and `(2 * (S * S).trace, 0)` sub-Gaussian lower-tail bounds for `S.PosSemidef`, and
   centered `multivariateGaussian 0 S` sandwich forms.
3. **Hsu–Kakade–Zhang tail and weighted-norm bounds**: strict, weak, and `1 - exp (-t)` quantile
   bounds, trace-only `(1 + 2√t + 2t)` and `(1 + √(2t)) ^ 2` envelopes, weighted chi-squared sums,
   rectangular matrix-vector `ℓ²`-norm bounds, and diagonally weighted covariance radius bounds.

## Main declarations

* Spectral and Frobenius identities: `Matrix.IsHermitian.trace_mul_self_eq_sum_eigenvalues_sq`,
  `Matrix.IsHermitian.trace_mul_self_eq_frobenius_norm_sq`,
  `Matrix.IsHermitian.abs_eigenvalues_le_l2_opNorm`,
  `Matrix.PosSemidef.trace_mul_self_le_trace_sq`,
  `Matrix.trace_transpose_mul_self_eq_frobenius_norm_sq`,
  `Matrix.PosSemidef.trace_transpose_mul_self_diagonal_mul_sqrt`.
* Sub-gamma MGF bounds:
  `ProbabilityTheory.hasTwoSidedSubGammaMGF_inner_toEuclideanLin_sub_trace_stdGaussian`,
  `ProbabilityTheory.hasSubGammaMGF_inner_toEuclideanLin_sub_trace_stdGaussian`,
  `ProbabilityTheory.hasSubGammaMGF_trace_sub_inner_toEuclideanLin_stdGaussian`,
  `ProbabilityTheory.hasSubGammaMGF_inner_toEuclideanLin_sub_trace_multivariateGaussian`,
  `ProbabilityTheory.hasSubGammaMGF_trace_sub_inner_toEuclideanLin_multivariateGaussian`,
  and `HasLaw` counterparts.
* Hsu–Kakade–Zhang tail and weighted-norm bounds: `ProbabilityTheory.gaussianQuadEnvelope`,
  `ProbabilityTheory.measureReal_inner_toEuclideanLin_gt_stdGaussian_le`,
  `ProbabilityTheory.HasLaw.measureReal_inner_toEuclideanLin_gt_stdGaussian_le`,
  `ProbabilityTheory.HasLaw.measureReal_inner_toEuclideanLin_gt_trace_mul_stdGaussian_le`,
  `ProbabilityTheory.HasLaw.measureReal_inner_toEuclideanLin_gt_multivariateGaussian_le`,
  `ProbabilityTheory.HasLaw.measureReal_norm_toEuclideanLin_gt_stdGaussian_le`,
  `ProbabilityTheory.HasLaw.measureReal_norm_toEuclideanLin_le_stdGaussian_ge`,
  `ProbabilityTheory.HasLaw.measureReal_norm_sq_diagonal_sqrt_le_stdGaussian_ge`,
  `ProbabilityTheory.HasLaw.measureReal_norm_sq_diagonal_le_multivariateGaussian_ge`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_mul_sq_gt_gaussianReal_le`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

/-! ### 1. Spectral trace, Frobenius, and operator-norm bounds -/

namespace Matrix

section SpectralBounds

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The trace of `B * B` for a real symmetric matrix `B` equals the sum of its squared
eigenvalues. -/
theorem IsHermitian.trace_mul_self_eq_sum_eigenvalues_sq [DecidableEq ι] {B : Matrix ι ι ℝ}
    (hB : B.IsHermitian) :
    (B * B).trace = ∑ i : ι, hB.eigenvalues i ^ 2 := by
  simpa [sq] using hB.trace_pow_eq_sum_eigenvalues_pow 2

/-- For a real symmetric matrix `B`, `(B * B).trace` equals the sum of squared entries
`∑ i, ∑ j, B i j ^ 2`. -/
theorem IsHermitian.trace_mul_self_eq_sum_sq {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    (B * B).trace = ∑ i : ι, ∑ j : ι, B i j ^ 2 := by
  have hsym (i j : ι) : B j i = B i j := by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hB.eq i) j
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hsym i j, sq]

/-- For every rectangular real matrix `M : Matrix κ ι ℝ`, `(Mᵀ * M).trace` equals the sum of
squared entries `∑ k, ∑ i, M k i ^ 2`. -/
theorem trace_transpose_mul_self_eq_sum_sq (M : Matrix κ ι ℝ) :
    (Mᵀ * M).trace = ∑ k : κ, ∑ i : ι, M k i ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  exact Finset.sum_comm

/-- `(Mᵀ * M).trace` is nonnegative for every real matrix `M : Matrix κ ι ℝ`. -/
theorem trace_transpose_mul_self_nonneg (M : Matrix κ ι ℝ) : 0 ≤ (Mᵀ * M).trace := by
  rw [trace_transpose_mul_self_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

open scoped Matrix.Norms.Frobenius in
/-- Under `Matrix.Norms.Frobenius`, `(Mᵀ * M).trace` equals the squared Frobenius norm `‖M‖ ^ 2`. -/
theorem trace_transpose_mul_self_eq_frobenius_norm_sq (M : Matrix κ ι ℝ) :
    (Mᵀ * M).trace = ‖M‖ ^ 2 := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, real_inner_self_eq_norm_sq]

open scoped Matrix.Norms.Frobenius in
/-- Under `Matrix.Norms.Frobenius`, for symmetric `B`, `(B * B).trace = ‖B‖ ^ 2`. -/
theorem IsHermitian.trace_mul_self_eq_frobenius_norm_sq {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    (B * B).trace = ‖B‖ ^ 2 := by
  have hBT : Bᵀ = B := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hB.eq
  simpa [hBT] using trace_transpose_mul_self_eq_frobenius_norm_sq B

/-- `(B * B).trace` is nonnegative for every real symmetric matrix `B`. -/
theorem IsHermitian.trace_mul_self_nonneg {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    0 ≤ (B * B).trace := by
  rw [hB.trace_mul_self_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `(B * B).trace = 0` for a real symmetric matrix `B` if and only if `B = 0`. -/
theorem IsHermitian.trace_mul_self_eq_zero_iff {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    (B * B).trace = 0 ↔ B = 0 := by
  open scoped Matrix.Norms.Frobenius in
  rw [hB.trace_mul_self_eq_frobenius_norm_sq, sq_eq_zero_iff, norm_eq_zero]

open scoped Matrix.Norms.L2Operator in
/-- Every eigenvalue of a real symmetric matrix is bounded in absolute value by its Euclidean
operator norm `‖B‖`. -/
theorem IsHermitian.abs_eigenvalues_le_l2_opNorm [DecidableEq ι] {B : Matrix ι ι ℝ}
    (hB : B.IsHermitian) (i : ι) : |hB.eigenvalues i| ≤ ‖B‖ := by
  rw [hB.l2_opNorm_eq_norm_eigenvalues, ← Real.norm_eq_abs]
  exact norm_le_pi_norm hB.eigenvalues i

/-- For a real positive semidefinite matrix `S`, `(S * S).trace ≤ S.trace ^ 2`. -/
theorem PosSemidef.trace_mul_self_le_trace_sq {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    (S * S).trace ≤ S.trace ^ 2 := by
  classical
  rw [hS.isHermitian.trace_mul_self_eq_sum_eigenvalues_sq, hS.isHermitian.trace_eq_sum_eigenvalues]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hS.eigenvalues_nonneg i

/-- For coordinate weights `d : ι → ℝ` and any matrix `C : Matrix ι ι ℝ`,
`(diagonal d * C * diagonal d).trace = ∑ i, d i ^ 2 * C i i`. -/
theorem trace_diagonal_mul_mul_diagonal [DecidableEq ι] (d : ι → ℝ) (C : Matrix ι ι ℝ) :
    (Matrix.diagonal d * C * Matrix.diagonal d).trace = ∑ i : ι, d i ^ 2 * C i i := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

open scoped Matrix.Norms.L2Operator in
/-- For a real positive semidefinite matrix `C` and coordinate weights `d : ι → ℝ`, the Gram trace
`((diagonal d * CFC.sqrt C)ᵀ * (diagonal d * CFC.sqrt C)).trace` equals
`(diagonal d * C * diagonal d).trace`. -/
theorem PosSemidef.trace_transpose_mul_self_diagonal_mul_sqrt [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (d : ι → ℝ) :
    ((Matrix.diagonal d * CFC.sqrt C)ᵀ * (Matrix.diagonal d * CFC.sqrt C)).trace =
      (Matrix.diagonal d * C * Matrix.diagonal d).trace := by
  have hsqrt_sym : (CFC.sqrt C)ᵀ = CFC.sqrt C := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg C)).isHermitian.eq
  calc ((Matrix.diagonal d * CFC.sqrt C)ᵀ * (Matrix.diagonal d * CFC.sqrt C)).trace
      = (CFC.sqrt C * (Matrix.diagonal d * Matrix.diagonal d) * CFC.sqrt C).trace := by
        rw [Matrix.transpose_mul, hsqrt_sym, Matrix.diagonal_transpose]
        simp only [Matrix.mul_assoc]
    _ = (Matrix.diagonal d * Matrix.diagonal d * C).trace :=
        hC.trace_sqrt_mul_mul_sqrt (Matrix.diagonal d * Matrix.diagonal d)
    _ = (Matrix.diagonal d * C * Matrix.diagonal d).trace := by
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm (Matrix.diagonal d) (Matrix.diagonal d * C),
          Matrix.mul_assoc]

end SpectralBounds

end Matrix

/-! ### 2. Sub-gamma moment-generating bounds for Gaussian quadratic forms -/

namespace ProbabilityTheory

section SubGammaMGF

open scoped Matrix.Norms.L2Operator

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] {P : Measure Ω}

private lemma neg_log_one_add_add_le_sq_div_two {w : ℝ} (hw : 0 ≤ w) :
    -Real.log (1 + w) + w ≤ w ^ 2 / 2 := by
  have hsg := (hasSubGammaMGF_const_sub_gammaMeasure (a := 1) (r := 1) zero_lt_one
    zero_lt_one).mgf_le (t := w) hw (by simp)
  simp only [NNReal.coe_one, div_one, one_pow, NNReal.coe_zero, zero_mul, sub_zero] at hsg
  have hm : mgf (fun x : ℝ ↦ 1 - x) (gammaMeasure 1 1) w = Real.exp (-Real.log (1 + w) + w) := by
    rw [show (fun x : ℝ ↦ 1 - x) = fun x : ℝ ↦ 1 + (-id) x from funext fun _ ↦ sub_eq_add_neg _ _,
      mgf_const_add, mgf_neg,
      TauCeti.Probability.mgf_id_gammaMeasure zero_lt_one zero_lt_one (by linarith),
      show 1 - -w / (1 : ℝ) = 1 + w by ring, Real.rpow_def_of_pos (by positivity), ← Real.exp_add]
    congr 1; ring
  rw [hm] at hsg; linarith [Real.exp_le_exp.mp hsg]

private lemma neg_half_log_one_sub_two_mul_sub_le {a c t : ℝ} (hc : 0 ≤ c)
    (ha : |a| ≤ c) (ht : 0 ≤ t) (hct : 2 * c * t < 1) :
    -(1 / 2 : ℝ) * Real.log (1 - 2 * t * a) - t * a ≤ t ^ 2 * a ^ 2 / (1 - 2 * c * t) := by
  have hden : 0 < 1 - 2 * c * t := sub_pos.mpr hct
  rcases le_total 0 a with ha0 | ha0
  · have hac : a ≤ c := (le_abs_self a).trans ha
    have h2ta_lt : 2 * t * a < 1 := (by nlinarith : 2 * t * a ≤ 2 * c * t).trans_lt hct
    have h1_pos : 0 < 1 - 2 * t * a := sub_pos.mpr h2ta_lt
    have hden_le : 1 - 2 * c * t ≤ 1 - 2 * t * a := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left
      (Real.neg_log_one_sub_sub_le (x := 2 * t * a) (by positivity) h2ta_lt)
      (by positivity : (0 : ℝ) ≤ 1 / 2)
    refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) hden hden_le)
    calc -(1 / 2 : ℝ) * Real.log (1 - 2 * t * a) - t * a
        = (1 / 2 : ℝ) * (-Real.log (1 - 2 * t * a) - 2 * t * a) := by ring
      _ ≤ (1 / 2 : ℝ) * ((2 * t * a) ^ 2 / (2 * (1 - 2 * t * a))) := hmul
      _ = t ^ 2 * a ^ 2 / (1 - 2 * t * a) := by field_simp
  · set w : ℝ := -(2 * t * a)
    have hden_le : 1 - 2 * c * t ≤ 1 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left
      (neg_log_one_add_add_le_sq_div_two (w := w) (by dsimp [w]; nlinarith))
      (by positivity : (0 : ℝ) ≤ 1 / 2)
    refine le_trans ?_ (le_div_self (by positivity) hden hden_le)
    calc -(1 / 2 : ℝ) * Real.log (1 - 2 * t * a) - t * a
        = (1 / 2 : ℝ) * (-Real.log (1 + w) + w) := by
          dsimp [w]; rw [show 1 - 2 * t * a = 1 + -(2 * t * a) by ring]; ring
      _ ≤ (1 / 2 : ℝ) * (w ^ 2 / 2) := hmul
      _ = t ^ 2 * a ^ 2 := by dsimp [w]; ring

/-- **Right-tail sub-gamma MGF bound for symmetric Gaussian quadratic forms**: for any real
symmetric matrix `B : Matrix ι ι ℝ`, under `stdGaussian (EuclideanSpace ℝ ι)`, the centered
quadratic form `x ↦ ⟪x, B.toEuclideanLin x⟫ - B.trace` satisfies `HasSubGammaMGF` with variance
factor `2 * Real.toNNReal (B * B).trace` and scale parameter `2 * ‖B‖₊`. -/
theorem hasSubGammaMGF_inner_toEuclideanLin_sub_trace_stdGaussian_of_isHermitian
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    HasSubGammaMGF (fun x : EuclideanSpace ℝ ι ↦ ⟪x, B.toEuclideanLin x⟫ - B.trace)
      (2 * Real.toNNReal (B * B).trace) (2 * ‖B‖₊) (stdGaussian (EuclideanSpace ℝ ι)) := by
  have htr_nonneg : 0 ≤ (B * B).trace := hB.trace_mul_self_nonneg
  have heig_le (j : ι) : |hB.eigenvalues j| ≤ ‖B‖ := hB.abs_eigenvalues_le_l2_opNorm j
  rw [hasSubGammaMGF_iff]; refine ⟨fun t ht hct ↦ ?_, fun t ht hct ↦ ?_⟩
  · have hct' : 2 * ‖B‖ * t < 1 := by push_cast at hct; linarith
    have ht_eig (j : ι) : 2 * t * hB.eigenvalues j < 1 :=
      (by nlinarith [le_abs_self (hB.eigenvalues j), heig_le j] :
        2 * t * hB.eigenvalues j ≤ 2 * ‖B‖ * t).trans_lt hct'
    have hint_raw := (mem_integrableExpSet_inner_toEuclideanLin_stdGaussian_iff hB t).mpr ht_eig
    rw [show (fun x : EuclideanSpace ℝ ι ↦ Real.exp (t * (⟪x, B.toEuclideanLin x⟫ - B.trace))) =
        fun x ↦ Real.exp (-(t * B.trace)) * Real.exp (t * ⟪x, B.toEuclideanLin x⟫) by
      funext x; rw [← Real.exp_add]; congr 1; ring]
    exact hint_raw.const_mul _
  · have hct' : 2 * ‖B‖ * t < 1 := by push_cast at hct; linarith
    have ht_eig (j : ι) : 2 * t * hB.eigenvalues j < 1 :=
      (by nlinarith [le_abs_self (hB.eigenvalues j), heig_le j] :
        2 * t * hB.eigenvalues j ≤ 2 * ‖B‖ * t).trans_lt hct'
    rw [show (fun x : EuclideanSpace ℝ ι ↦ ⟪x, B.toEuclideanLin x⟫ - B.trace) =
        fun x ↦ ⟪x, B.toEuclideanLin x⟫ + -B.trace from funext fun _ ↦ sub_eq_add_neg _ _,
      mgf_add_const, mgf_inner_toEuclideanLin_stdGaussian hB ht_eig]
    have hterm (j : ι) : (1 - 2 * t * hB.eigenvalues j) ^ (-1 / 2 : ℝ) =
        Real.exp (-(1 / 2 : ℝ) * Real.log (1 - 2 * t * hB.eigenvalues j)) := by
      rw [Real.rpow_def_of_pos (sub_pos.mpr (ht_eig j))]; congr 1; ring
    simp_rw [hterm]
    rw [← Real.exp_sum, ← Real.exp_add, hB.trace_eq_sum_eigenvalues, Real.exp_le_exp]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    have hsum_eq : (∑ j : ι, -(1 / 2 : ℝ) * Real.log (1 - 2 * t * hB.eigenvalues j)) +
        t * -∑ j : ι, hB.eigenvalues j =
        ∑ j : ι, (-(1 / 2 : ℝ) * Real.log (1 - 2 * t * hB.eigenvalues j) -
          t * hB.eigenvalues j) := by
      simp only [mul_neg, Finset.mul_sum, Finset.sum_sub_distrib]; ring
    rw [hsum_eq]
    calc ∑ j : ι, (-(1 / 2 : ℝ) * Real.log (1 - 2 * t * hB.eigenvalues j) - t * hB.eigenvalues j)
        ≤ ∑ j : ι, t ^ 2 * hB.eigenvalues j ^ 2 / (1 - 2 * ‖B‖ * t) :=
          Finset.sum_le_sum fun j _ ↦
            neg_half_log_one_sub_two_mul_sub_le (norm_nonneg B) (heig_le j) ht hct'
      _ = ((2 * Real.toNNReal (B * B).trace : ℝ≥0) : ℝ) * t ^ 2 /
          (2 * (1 - ((2 * ‖B‖₊ : ℝ≥0) : ℝ) * t)) := by
        have hden : 0 < 1 - 2 * ‖B‖ * t := sub_pos.mpr hct'
        rw [← Finset.sum_div, ← Finset.mul_sum, ← hB.trace_mul_self_eq_sum_eigenvalues_sq]
        push_cast; rw [Real.coe_toNNReal _ htr_nonneg]; field_simp

/-- **Two-sided sub-gamma MGF bound for symmetric Gaussian quadratic forms**: for any real
symmetric matrix `B : Matrix ι ι ℝ`, under `stdGaussian (EuclideanSpace ℝ ι)`, the centered
quadratic form `x ↦ ⟪x, B.toEuclideanLin x⟫ - B.trace` satisfies `HasTwoSidedSubGammaMGF` with
variance factor `2 * Real.toNNReal (B * B).trace` and scale parameter `2 * ‖B‖₊`. -/
theorem hasTwoSidedSubGammaMGF_inner_toEuclideanLin_sub_trace_stdGaussian
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    HasTwoSidedSubGammaMGF (fun x : EuclideanSpace ℝ ι ↦ ⟪x, B.toEuclideanLin x⟫ - B.trace)
      (2 * Real.toNNReal (B * B).trace) (2 * ‖B‖₊) (stdGaussian (EuclideanSpace ℝ ι)) := by
  rw [hasTwoSidedSubGammaMGF_iff]
  refine ⟨hasSubGammaMGF_inner_toEuclideanLin_sub_trace_stdGaussian_of_isHermitian hB, ?_⟩
  have hneg := hasSubGammaMGF_inner_toEuclideanLin_sub_trace_stdGaussian_of_isHermitian hB.neg
  simp only [neg_mul_neg, nnNorm_neg] at hneg
  exact hneg.congr (.of_forall fun x ↦ by
    simp [Matrix.toEuclideanLin, map_neg, inner_neg_right, Matrix.trace_neg, sub_eq_add_neg,
      add_comm])

/-- **Sharp upper-tail sub-gamma MGF bound for PSD Gaussian quadratic forms**: for any real
positive semidefinite matrix `S : Matrix ι ι ℝ`, under `stdGaussian (EuclideanSpace ℝ ι)`,
`x ↦ ⟪x, S.toEuclideanLin x⟫ - S.trace` satisfies `HasSubGammaMGF` with variance factor
`2 * Real.toNNReal (S * S).trace` and scale parameter `2 * ‖S‖₊`. -/
theorem hasSubGammaMGF_inner_toEuclideanLin_sub_trace_stdGaussian
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    HasSubGammaMGF (fun x : EuclideanSpace ℝ ι ↦ ⟪x, S.toEuclideanLin x⟫ - S.trace)
      (2 * Real.toNNReal (S * S).trace) (2 * ‖S‖₊) (stdGaussian (EuclideanSpace ℝ ι)) :=
  hasSubGammaMGF_inner_toEuclideanLin_sub_trace_stdGaussian_of_isHermitian hS.isHermitian

/-- **Sharp sub-Gaussian lower-tail MGF bound for PSD Gaussian quadratic forms**: for any real
positive semidefinite matrix `S : Matrix ι ι ℝ`, under `stdGaussian (EuclideanSpace ℝ ι)`,
the negated centered quadratic form `x ↦ S.trace - ⟪x, S.toEuclideanLin x⟫` satisfies
`HasSubGammaMGF` with variance factor `2 * Real.toNNReal (S * S).trace` and scale parameter `0`. -/
theorem hasSubGammaMGF_trace_sub_inner_toEuclideanLin_stdGaussian
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    HasSubGammaMGF (fun x : EuclideanSpace ℝ ι ↦ S.trace - ⟪x, S.toEuclideanLin x⟫)
      (2 * Real.toNNReal (S * S).trace) 0 (stdGaussian (EuclideanSpace ℝ ι)) := by
  have htr_nonneg : 0 ≤ (S * S).trace := hS.isHermitian.trace_mul_self_nonneg
  rw [hasSubGammaMGF_iff]; refine ⟨fun t ht _ ↦ ?_, fun t ht _ ↦ ?_⟩
  · have ht_eig (j : ι) : 2 * (-t) * hS.isHermitian.eigenvalues j < 1 := by
      nlinarith [hS.eigenvalues_nonneg j]
    have hint_raw :=
      (mem_integrableExpSet_inner_toEuclideanLin_stdGaussian_iff hS.isHermitian (-t)).mpr ht_eig
    rw [show (fun x : EuclideanSpace ℝ ι ↦ Real.exp (t * (S.trace - ⟪x, S.toEuclideanLin x⟫))) =
        fun x ↦ Real.exp (t * S.trace) * Real.exp ((-t) * ⟪x, S.toEuclideanLin x⟫) by
      funext x; rw [← Real.exp_add]; congr 1; ring]
    exact hint_raw.const_mul _
  · have ht_eig (j : ι) : 2 * (-t) * hS.isHermitian.eigenvalues j < 1 := by
      nlinarith [hS.eigenvalues_nonneg j]
    rw [show (fun x : EuclideanSpace ℝ ι ↦ S.trace - ⟪x, S.toEuclideanLin x⟫) =
        fun x ↦ S.trace + (-(fun y ↦ ⟪y, S.toEuclideanLin y⟫)) x
        from funext fun _ ↦ sub_eq_add_neg _ _,
      mgf_const_add, mgf_neg, mgf_inner_toEuclideanLin_stdGaussian hS.isHermitian ht_eig]
    have hterm (j : ι) : (1 - 2 * (-t) * hS.isHermitian.eigenvalues j) ^ (-1 / 2 : ℝ) =
        Real.exp (-(1 / 2 : ℝ) * Real.log (1 + 2 * t * hS.isHermitian.eigenvalues j)) := by
      rw [show 1 - 2 * (-t) * hS.isHermitian.eigenvalues j =
          1 + 2 * t * hS.isHermitian.eigenvalues j by ring,
        Real.rpow_def_of_pos (by linarith [mul_nonneg ht (hS.eigenvalues_nonneg j)])]
      congr 1; ring
    simp_rw [hterm]
    rw [← Real.exp_sum, ← Real.exp_add, hS.isHermitian.trace_eq_sum_eigenvalues, Real.exp_le_exp]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    have hsum_eq : t * ∑ j : ι, hS.isHermitian.eigenvalues j +
        ∑ j : ι, -(1 / 2 : ℝ) * Real.log (1 + 2 * t * hS.isHermitian.eigenvalues j) =
        ∑ j : ι, (-(1 / 2 : ℝ) * Real.log (1 + 2 * t * hS.isHermitian.eigenvalues j) +
          t * hS.isHermitian.eigenvalues j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_eq]
    calc ∑ j : ι, (-(1 / 2 : ℝ) * Real.log (1 + 2 * t * hS.isHermitian.eigenvalues j) +
          t * hS.isHermitian.eigenvalues j)
        ≤ ∑ j : ι, t ^ 2 * hS.isHermitian.eigenvalues j ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          have hw : 0 ≤ 2 * t * hS.isHermitian.eigenvalues j :=
            mul_nonneg (mul_nonneg zero_le_two ht) (hS.eigenvalues_nonneg j)
          have hmul := mul_le_mul_of_nonneg_left (neg_log_one_add_add_le_sq_div_two hw)
            (by positivity : (0 : ℝ) ≤ 1 / 2)
          linarith [show (1 / 2 : ℝ) * ((2 * t * hS.isHermitian.eigenvalues j) ^ 2 / 2) =
            t ^ 2 * hS.isHermitian.eigenvalues j ^ 2 by ring]
      _ = ((2 * Real.toNNReal (S * S).trace : ℝ≥0) : ℝ) * t ^ 2 /
          (2 * (1 - ((0 : ℝ≥0) : ℝ) * t)) := by
        rw [← Finset.mul_sum, ← hS.isHermitian.trace_mul_self_eq_sum_eigenvalues_sq]
        push_cast; rw [Real.coe_toNNReal _ htr_nonneg]; ring

/-- **Two-sided sub-gamma MGF bound for a random vector `g` with standard Gaussian law**: if
`HasLaw g (stdGaussian (EuclideanSpace ℝ ι)) P` and `B` is symmetric, then
`ω ↦ ⟪g ω, B.toEuclideanLin (g ω)⟫ - B.trace` satisfies `HasTwoSidedSubGammaMGF` with parameters
`(2 * Real.toNNReal (B * B).trace, 2 * ‖B‖₊)`. -/
theorem HasLaw.hasTwoSidedSubGammaMGF_inner_toEuclideanLin_sub_trace_stdGaussian
    {g : Ω → EuclideanSpace ℝ ι} (hg : HasLaw g (stdGaussian (EuclideanSpace ℝ ι)) P)
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    HasTwoSidedSubGammaMGF (fun ω ↦ ⟪g ω, B.toEuclideanLin (g ω)⟫ - B.trace)
      (2 * Real.toNNReal (B * B).trace) (2 * ‖B‖₊) P := by
  have hbase :=
    ProbabilityTheory.hasTwoSidedSubGammaMGF_inner_toEuclideanLin_sub_trace_stdGaussian hB
  rw [← hg.map_eq] at hbase
  exact HasTwoSidedSubGammaMGF.of_map
    (X := fun x : EuclideanSpace ℝ ι ↦ ⟪x, B.toEuclideanLin x⟫ - B.trace) hg.aemeasurable hbase

/-- **Upper-tail sub-gamma MGF bound for a random vector `g` with standard Gaussian law** and
positive semidefinite `S`, allowing any scale parameter `c ≥ 2 * ‖S‖₊`. -/
theorem HasLaw.hasSubGammaMGF_inner_toEuclideanLin_sub_trace_stdGaussian_of_le
    {g : Ω → EuclideanSpace ℝ ι} (hg : HasLaw g (stdGaussian (EuclideanSpace ℝ ι)) P)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {c : ℝ≥0} (hc : 2 * ‖S‖₊ ≤ c) :
    HasSubGammaMGF (fun ω ↦ ⟪g ω, S.toEuclideanLin (g ω)⟫ - S.trace)
      (2 * Real.toNNReal (S * S).trace) c P := by
  have hbase := ProbabilityTheory.hasSubGammaMGF_inner_toEuclideanLin_sub_trace_stdGaussian hS
  rw [← hg.map_eq] at hbase
  exact (HasSubGammaMGF.of_map
    (X := fun x : EuclideanSpace ℝ ι ↦ ⟪x, S.toEuclideanLin x⟫ - S.trace)
    hg.aemeasurable hbase).mono le_rfl hc

/-- **Upper-tail sub-gamma MGF bound for a random vector `g` with standard Gaussian law** and
positive semidefinite `S`. -/
theorem HasLaw.hasSubGammaMGF_inner_toEuclideanLin_sub_trace_stdGaussian
    {g : Ω → EuclideanSpace ℝ ι} (hg : HasLaw g (stdGaussian (EuclideanSpace ℝ ι)) P)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    HasSubGammaMGF (fun ω ↦ ⟪g ω, S.toEuclideanLin (g ω)⟫ - S.trace)
      (2 * Real.toNNReal (S * S).trace) (2 * ‖S‖₊) P :=
  hg.hasSubGammaMGF_inner_toEuclideanLin_sub_trace_stdGaussian_of_le hS le_rfl

/-- **Sub-Gaussian lower-tail MGF bound for a random vector `g` with standard Gaussian law** and
positive semidefinite `S`: `ω ↦ S.trace - ⟪g ω, S.toEuclideanLin (g ω)⟫` satisfies
`HasSubGammaMGF` with variance factor `2 * Real.toNNReal (S * S).trace` and scale parameter `0`. -/
theorem HasLaw.hasSubGammaMGF_trace_sub_inner_toEuclideanLin_stdGaussian
    {g : Ω → EuclideanSpace ℝ ι} (hg : HasLaw g (stdGaussian (EuclideanSpace ℝ ι)) P)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    HasSubGammaMGF (fun ω ↦ S.trace - ⟪g ω, S.toEuclideanLin (g ω)⟫)
      (2 * Real.toNNReal (S * S).trace) 0 P := by
  have hbase := ProbabilityTheory.hasSubGammaMGF_trace_sub_inner_toEuclideanLin_stdGaussian hS
  rw [← hg.map_eq] at hbase
  exact HasSubGammaMGF.of_map
    (X := fun x : EuclideanSpace ℝ ι ↦ S.trace - ⟪x, S.toEuclideanLin x⟫) hg.aemeasurable hbase

private lemma hasSubGammaMGF_map_sqrt_sandwich
    (S : Matrix ι ι ℝ) {f g : EuclideanSpace ℝ ι → ℝ} (hf : Measurable f)
    {v c : ℝ≥0} (hg : HasSubGammaMGF g v c (stdGaussian (EuclideanSpace ℝ ι)))
    (heq : ∀ x, f (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x) = g x) :
    HasSubGammaMGF f v c (multivariateGaussian 0 S) := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  have hT : AEMeasurable T (stdGaussian (EuclideanSpace ℝ ι)) :=
    T.continuous.measurable.aemeasurable
  rw [multivariateGaussian_zero_eq_map_stdGaussian_sqrt, hasSubGammaMGF_iff]
  refine ⟨fun t ht hct ↦ (integrable_map_measure
      (((measurable_const_mul t).comp hf).exp.aestronglyMeasurable) hT).mpr
      ((hg.integrable_exp_mul ht hct).congr (.of_forall fun x ↦ by
        change Real.exp (t * g x) = Real.exp (t * f (T x)); rw [heq x])),
    fun t ht hct ↦ ?_⟩
  rw [mgf_map hT (((measurable_const_mul t).comp hf).exp.aestronglyMeasurable)]
  exact (mgf_congr (.of_forall fun x ↦ heq x)).trans_le (hg.mgf_le ht hct)

/-- **Upper-tail sub-gamma MGF bound under `multivariateGaussian 0 S`**: for positive semidefinite
`S` and `Θ`, `x ↦ ⟪x, Θ.toEuclideanLin x⟫ - (Θ * S).trace` satisfies `HasSubGammaMGF` with
variance factor `2 * Real.toNNReal (Θ * S * Θ * S).trace` and scale parameter
`2 * ‖CFC.sqrt S * Θ * CFC.sqrt S‖₊`. -/
theorem hasSubGammaMGF_inner_toEuclideanLin_sub_trace_multivariateGaussian
    {S Θ : Matrix ι ι ℝ} (hS : S.PosSemidef) (hΘ : Θ.PosSemidef) :
    HasSubGammaMGF (fun x : EuclideanSpace ℝ ι ↦ ⟪x, Θ.toEuclideanLin x⟫ - (Θ * S).trace)
      (2 * Real.toNNReal (Θ * S * Θ * S).trace)
      (2 * ‖CFC.sqrt S * Θ * CFC.sqrt S‖₊) (multivariateGaussian 0 S) := by
  have hB : (CFC.sqrt S * Θ * CFC.sqrt S).PosSemidef := by
    simpa only [(Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq] using
      hΘ.conjTranspose_mul_mul_same (CFC.sqrt S)
  have hbase := hasSubGammaMGF_inner_toEuclideanLin_sub_trace_stdGaussian hB
  rw [hS.trace_sqrt_mul_mul_sqrt Θ, hS.trace_sqrt_mul_mul_sqrt_mul_self Θ] at hbase
  exact hasSubGammaMGF_map_sqrt_sandwich S
    (((Continuous.inner continuous_id Θ.toEuclideanLin.toContinuousLinearMap.continuous).sub
      continuous_const).measurable) hbase fun x ↦ by
    dsimp; rw [Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin]

/-- **Lower-tail sub-gamma MGF bound under `multivariateGaussian 0 S`**: for positive semidefinite
`S` and `Θ`, `x ↦ (Θ * S).trace - ⟪x, Θ.toEuclideanLin x⟫` satisfies `HasSubGammaMGF` with
variance factor `2 * Real.toNNReal (Θ * S * Θ * S).trace` and scale parameter `0`. -/
theorem hasSubGammaMGF_trace_sub_inner_toEuclideanLin_multivariateGaussian
    {S Θ : Matrix ι ι ℝ} (hS : S.PosSemidef) (hΘ : Θ.PosSemidef) :
    HasSubGammaMGF (fun x : EuclideanSpace ℝ ι ↦ (Θ * S).trace - ⟪x, Θ.toEuclideanLin x⟫)
      (2 * Real.toNNReal (Θ * S * Θ * S).trace) 0 (multivariateGaussian 0 S) := by
  have hB : (CFC.sqrt S * Θ * CFC.sqrt S).PosSemidef := by
    simpa only [(Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq] using
      hΘ.conjTranspose_mul_mul_same (CFC.sqrt S)
  have hbase := hasSubGammaMGF_trace_sub_inner_toEuclideanLin_stdGaussian hB
  rw [hS.trace_sqrt_mul_mul_sqrt Θ, hS.trace_sqrt_mul_mul_sqrt_mul_self Θ] at hbase
  exact hasSubGammaMGF_map_sqrt_sandwich S
    ((continuous_const.sub (Continuous.inner continuous_id
      Θ.toEuclideanLin.toContinuousLinearMap.continuous)).measurable) hbase fun x ↦ by
    dsimp; rw [Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin]

/-- **Upper-tail sub-gamma MGF bound for a random vector `X ~ N(0, S)`** and positive semidefinite
`Θ`. -/
theorem HasLaw.hasSubGammaMGF_inner_toEuclideanLin_sub_trace_multivariateGaussian
    {X : Ω → EuclideanSpace ℝ ι} {S Θ : Matrix ι ι ℝ}
    (hX : HasLaw X (multivariateGaussian 0 S) P) (hS : S.PosSemidef) (hΘ : Θ.PosSemidef) :
    HasSubGammaMGF (fun ω ↦ ⟪X ω, Θ.toEuclideanLin (X ω)⟫ - (Θ * S).trace)
      (2 * Real.toNNReal (Θ * S * Θ * S).trace) (2 * ‖CFC.sqrt S * Θ * CFC.sqrt S‖₊) P := by
  have hbase :=
    ProbabilityTheory.hasSubGammaMGF_inner_toEuclideanLin_sub_trace_multivariateGaussian hS hΘ
  rw [← hX.map_eq] at hbase
  exact HasSubGammaMGF.of_map
    (X := fun y : EuclideanSpace ℝ ι ↦ ⟪y, Θ.toEuclideanLin y⟫ - (Θ * S).trace)
    hX.aemeasurable hbase

/-- **Lower-tail sub-gamma MGF bound for a random vector `X ~ N(0, S)`** and positive semidefinite
`Θ`. -/
theorem HasLaw.hasSubGammaMGF_trace_sub_inner_toEuclideanLin_multivariateGaussian
    {X : Ω → EuclideanSpace ℝ ι} {S Θ : Matrix ι ι ℝ}
    (hX : HasLaw X (multivariateGaussian 0 S) P) (hS : S.PosSemidef) (hΘ : Θ.PosSemidef) :
    HasSubGammaMGF (fun ω ↦ (Θ * S).trace - ⟪X ω, Θ.toEuclideanLin (X ω)⟫)
      (2 * Real.toNNReal (Θ * S * Θ * S).trace) 0 P := by
  have hbase :=
    ProbabilityTheory.hasSubGammaMGF_trace_sub_inner_toEuclideanLin_multivariateGaussian hS hΘ
  rw [← hX.map_eq] at hbase
  exact HasSubGammaMGF.of_map
    (X := fun y : EuclideanSpace ℝ ι ↦ (Θ * S).trace - ⟪y, Θ.toEuclideanLin y⟫)
    hX.aemeasurable hbase

end SubGammaMGF

/-! ### 3. Hsu–Kakade–Zhang tail and trace-envelope bounds -/

section TailBounds

open scoped Matrix.Norms.L2Operator

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] {P : Measure Ω}

/-- Dimensionless Hsu–Kakade–Zhang quadratic-form envelope `q(t) = √(1 + 2 * √t + 2 * t)`. -/
def gaussianQuadEnvelope (t : ℝ) : ℝ := √(1 + 2 * √t + 2 * t)

/-- Definitional unfolding of `gaussianQuadEnvelope`. -/
lemma gaussianQuadEnvelope_def (t : ℝ) : gaussianQuadEnvelope t = √(1 + 2 * √t + 2 * t) := by rfl

/-- Evaluation of `gaussianQuadEnvelope` at `0`. -/
@[simp, grind =]
lemma gaussianQuadEnvelope_zero : gaussianQuadEnvelope 0 = 1 := by simp [gaussianQuadEnvelope_def]

/-- For every `t ≥ 0`, `1 ≤ gaussianQuadEnvelope t`. -/
theorem one_le_gaussianQuadEnvelope {t : ℝ} (ht : 0 ≤ t) : 1 ≤ gaussianQuadEnvelope t := by
  rw [gaussianQuadEnvelope_def, Real.le_sqrt zero_le_one (by positivity)]
  linarith [Real.sqrt_nonneg t]

/-- `gaussianQuadEnvelope t` is nonnegative for all `t : ℝ`. -/
theorem gaussianQuadEnvelope_nonneg (t : ℝ) : 0 ≤ gaussianQuadEnvelope t := Real.sqrt_nonneg _

/-- Squared value `(gaussianQuadEnvelope t) ^ 2 = 1 + 2 * √t + 2 * t` for `t ≥ 0`. -/
theorem sq_gaussianQuadEnvelope {t : ℝ} (ht : 0 ≤ t) :
    gaussianQuadEnvelope t ^ 2 = 1 + 2 * √t + 2 * t := by
  rw [gaussianQuadEnvelope_def, Real.sq_sqrt (by positivity)]

/-- Radical envelope comparison `1 + 2 * √t + 2 * t ≤ (1 + √(2 * t)) ^ 2` for `t ≥ 0`. -/
theorem one_add_two_mul_sqrt_add_two_mul_le_sq {t : ℝ} (ht : 0 ≤ t) :
    1 + 2 * √t + 2 * t ≤ (1 + √(2 * t)) ^ 2 := by
  have hsqrt : √t ≤ √(2 * t) := Real.sqrt_le_sqrt (by linarith)
  calc 1 + 2 * √t + 2 * t
      ≤ 1 + 2 * √(2 * t) + (√(2 * t)) ^ 2 := by rw [Real.sq_sqrt (by positivity)]; linarith
    _ = (1 + √(2 * t)) ^ 2 := by ring

/-- Subadditive radical bound `gaussianQuadEnvelope t ≤ 1 + √(2 * t)` for `t ≥ 0`. -/
theorem gaussianQuadEnvelope_le_one_add_sqrt_two_mul {t : ℝ} (ht : 0 ≤ t) :
    gaussianQuadEnvelope t ≤ 1 + √(2 * t) := by
  rw [gaussianQuadEnvelope_def, Real.sqrt_le_iff]
  exact ⟨by positivity, one_add_two_mul_sqrt_add_two_mul_le_sq ht⟩

private lemma two_mul_sqrt_mul_eq {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    √(2 * ((2 * Real.toNNReal a : ℝ≥0) : ℝ) * t) = 2 * √(a * t) := by
  push_cast; rw [Real.coe_toNNReal _ ha, show 2 * (2 * a) * t = 2 ^ 2 * (a * t) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]

private lemma measurable_inner_toEuclideanLin (S : Matrix ι ι ℝ) :
    Measurable (fun x : EuclideanSpace ℝ ι ↦ ⟪x, S.toEuclideanLin x⟫) :=
  (Continuous.inner continuous_id S.toEuclideanLin.toContinuousLinearMap.continuous).measurable

/-- **Hsu–Kakade–Zhang upper-tail inequality (canonical measure form)**:
for any positive semidefinite matrix `S : Matrix ι ι ℝ` and `t ≥ 0`,
`(stdGaussian (EuclideanSpace ℝ ι)).real {x | S.trace + 2 * √((S * S).trace * t) + 2 * ‖S‖ * t <
  ⟪x, S.toEuclideanLin x⟫} ≤ exp (-t)`. -/
theorem measureReal_inner_toEuclideanLin_gt_stdGaussian_le
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian (EuclideanSpace ℝ ι)).real
        {x | S.trace + 2 * √((S * S).trace * t) + 2 * ‖S‖ * t < ⟪x, S.toEuclideanLin x⟫} ≤
      Real.exp (-t) := by
  have hq :=
    (hasSubGammaMGF_inner_toEuclideanLin_sub_trace_stdGaussian hS).measureReal_gt_quantile_le ht
  rw [two_mul_sqrt_mul_eq hS.isHermitian.trace_mul_self_nonneg t] at hq; push_cast at hq
  refine (le_of_eq ?_).trans hq
  congr 1; ext x; simp only [Set.mem_ofPred_eq]; constructor <;> intro hx <;> linarith

/-- **Hsu–Kakade–Zhang upper-tail inequality (`HasLaw` form)**: for any `g` with law
`stdGaussian (EuclideanSpace ℝ ι)` under `P`, positive semidefinite `S`, and `t ≥ 0`. -/
theorem HasLaw.measureReal_inner_toEuclideanLin_gt_stdGaussian_le
    {g : Ω → EuclideanSpace ℝ ι} (hg : HasLaw g (stdGaussian (EuclideanSpace ℝ ι)) P)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | S.trace + 2 * √((S * S).trace * t) + 2 * ‖S‖ * t <
        ⟪g ω, S.toEuclideanLin (g ω)⟫} ≤ Real.exp (-t) := by
  have hq := (hg.hasSubGammaMGF_inner_toEuclideanLin_sub_trace_stdGaussian
    hS).measureReal_gt_quantile_le ht
  rw [two_mul_sqrt_mul_eq hS.isHermitian.trace_mul_self_nonneg t] at hq; push_cast at hq
  refine (le_of_eq ?_).trans hq
  congr 1; ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro hω <;> linarith

/-- **Hsu–Kakade–Zhang weak-threshold upper-tail inequality**: when `S ≠ 0` is positive
semidefinite, `P.real {ω | S.trace + 2 * √((S * S).trace * t) + 2 * ‖S‖ * t ≤
  ⟪g ω, S.toEuclideanLin (g ω)⟫} ≤ exp (-t)` for every `t ≥ 0`. -/
theorem HasLaw.measureReal_inner_toEuclideanLin_ge_stdGaussian_le
    {g : Ω → EuclideanSpace ℝ ι} (hg : HasLaw g (stdGaussian (EuclideanSpace ℝ ι)) P)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hS0 : S ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | S.trace + 2 * √((S * S).trace * t) + 2 * ‖S‖ * t ≤
        ⟪g ω, S.toEuclideanLin (g ω)⟫} ≤ Real.exp (-t) := by
  have htr_pos : 0 < (S * S).trace := lt_of_le_of_ne hS.isHermitian.trace_mul_self_nonneg
    (Ne.symm (hS.isHermitian.trace_mul_self_eq_zero_iff.not.mpr hS0))
  have hv_pos : 0 < (2 * Real.toNNReal (S * S).trace : ℝ≥0) :=
    mul_pos zero_lt_two (Real.toNNReal_pos.mpr htr_pos)
  have hq := (hg.hasSubGammaMGF_inner_toEuclideanLin_sub_trace_stdGaussian
    hS).measureReal_ge_quantile_le (Or.inl hv_pos) ht
  rw [two_mul_sqrt_mul_eq hS.isHermitian.trace_mul_self_nonneg t] at hq; push_cast at hq
  refine (le_of_eq ?_).trans hq
  congr 1; ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro hω <;> linarith

/-- **Complementary `1 - exp (-t)` Hsu–Kakade–Zhang bound**: for any `g` with standard Gaussian law,
positive semidefinite `S`, and `t ≥ 0`, `1 - exp (-t) ≤ P.real {ω | ⟪g ω, S.toEuclideanLin (g ω)⟫ ≤
  S.trace + 2 * √((S * S).trace * t) + 2 * ‖S‖ * t}`. -/
theorem HasLaw.measureReal_inner_toEuclideanLin_le_stdGaussian_ge
    {g : Ω → EuclideanSpace ℝ ι} (hg : HasLaw g (stdGaussian (EuclideanSpace ℝ ι)) P)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    1 - Real.exp (-t) ≤ P.real {ω | ⟪g ω, S.toEuclideanLin (g ω)⟫ ≤
        S.trace + 2 * √((S * S).trace * t) + 2 * ‖S‖ * t} := by
  set q : ℝ := S.trace + 2 * √((S * S).trace * t) + 2 * ‖S‖ * t
  have hmeas_le : MeasurableSet {x : EuclideanSpace ℝ ι | ⟪x, S.toEuclideanLin x⟫ ≤ q} :=
    measurableSet_le (measurable_inner_toEuclideanLin S) measurable_const
  have hmeas_gt : MeasurableSet {x : EuclideanSpace ℝ ι | q < ⟪x, S.toEuclideanLin x⟫} :=
    measurableSet_lt measurable_const (measurable_inner_toEuclideanLin S)
  rw [hg.measureReal_eq (p := fun x ↦ ⟪x, S.toEuclideanLin x⟫ ≤ q) hmeas_le,
    show {x : EuclideanSpace ℝ ι | ⟪x, S.toEuclideanLin x⟫ ≤ q} =
      {x : EuclideanSpace ℝ ι | q < ⟪x, S.toEuclideanLin x⟫}ᶜ by ext; simp,
    probReal_compl_eq_one_sub hmeas_gt]
  linarith [ProbabilityTheory.measureReal_inner_toEuclideanLin_gt_stdGaussian_le hS ht]

/-- **Sub-Gaussian lower-tail inequality for PSD Gaussian quadratic forms**: for any `g` with
standard Gaussian law, positive semidefinite `S`, and `t ≥ 0`,
`P.real {ω | ⟪g ω, S.toEuclideanLin (g ω)⟫ < S.trace - 2 * √((S * S).trace * t)} ≤ exp (-t)`. -/
theorem HasLaw.measureReal_inner_toEuclideanLin_lt_stdGaussian_le
    {g : Ω → EuclideanSpace ℝ ι} (hg : HasLaw g (stdGaussian (EuclideanSpace ℝ ι)) P)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ⟪g ω, S.toEuclideanLin (g ω)⟫ < S.trace - 2 * √((S * S).trace * t)} ≤
      Real.exp (-t) := by
  have hq := (hg.hasSubGammaMGF_trace_sub_inner_toEuclideanLin_stdGaussian
    hS).measureReal_gt_quantile_le ht
  rw [two_mul_sqrt_mul_eq hS.isHermitian.trace_mul_self_nonneg t] at hq
  simp only [NNReal.coe_zero, zero_mul, add_zero] at hq
  refine (le_of_eq ?_).trans hq
  congr 1; ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro hω <;> linarith

/-- **Weak-threshold sub-Gaussian lower-tail inequality for nonzero PSD Gaussian quadratic
forms**. -/
theorem HasLaw.measureReal_inner_toEuclideanLin_le_sub_stdGaussian_le
    {g : Ω → EuclideanSpace ℝ ι} (hg : HasLaw g (stdGaussian (EuclideanSpace ℝ ι)) P)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hS0 : S ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ⟪g ω, S.toEuclideanLin (g ω)⟫ ≤ S.trace - 2 * √((S * S).trace * t)} ≤
      Real.exp (-t) := by
  have htr_pos : 0 < (S * S).trace := lt_of_le_of_ne hS.isHermitian.trace_mul_self_nonneg
    (Ne.symm (hS.isHermitian.trace_mul_self_eq_zero_iff.not.mpr hS0))
  have hv_pos : 0 < (2 * Real.toNNReal (S * S).trace : ℝ≥0) :=
    mul_pos zero_lt_two (Real.toNNReal_pos.mpr htr_pos)
  have hq := (hg.hasSubGammaMGF_trace_sub_inner_toEuclideanLin_stdGaussian
    hS).measureReal_ge_quantile_le (Or.inl hv_pos) ht
  rw [two_mul_sqrt_mul_eq hS.isHermitian.trace_mul_self_nonneg t] at hq
  simp only [NNReal.coe_zero, zero_mul, add_zero] at hq
  refine (le_of_eq ?_).trans hq
  congr 1; ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro hω <;> linarith

/-- Deterministic majorization of the Hsu–Kakade–Zhang threshold by
`S.trace * (1 + 2 * √t + 2 * t)` for positive semidefinite `S` and `t ≥ 0`. -/
theorem trace_add_hkz_le_trace_mul {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    S.trace + 2 * √((S * S).trace * t) + 2 * ‖S‖ * t ≤ S.trace * (1 + 2 * √t + 2 * t) := by
  have hsqrt : √((S * S).trace * t) ≤ S.trace * √t :=
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hS.trace_mul_self_le_trace_sq ht)).trans_eq
      (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hS.trace_nonneg])
  linarith [mul_le_mul_of_nonneg_right hS.l2_opNorm_le_trace ht]

/-- **Trace-only Hsu–Kakade–Zhang upper-tail bound**: for positive semidefinite `S` and `t ≥ 0`,
`P.real {ω | S.trace * (1 + 2 * √t + 2 * t) < ⟪g ω, S.toEuclideanLin (g ω)⟫} ≤ exp (-t)`. -/
theorem HasLaw.measureReal_inner_toEuclideanLin_gt_trace_mul_stdGaussian_le
    {g : Ω → EuclideanSpace ℝ ι} (hg : HasLaw g (stdGaussian (EuclideanSpace ℝ ι)) P)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | S.trace * (1 + 2 * √t + 2 * t) < ⟪g ω, S.toEuclideanLin (g ω)⟫} ≤
      Real.exp (-t) := by
  let _ : IsProbabilityMeasure P := hg.isProbabilityMeasure
  have hsub : {ω | S.trace * (1 + 2 * √t + 2 * t) < ⟪g ω, S.toEuclideanLin (g ω)⟫} ⊆
      {ω | S.trace + 2 * √((S * S).trace * t) + 2 * ‖S‖ * t < ⟪g ω, S.toEuclideanLin (g ω)⟫} :=
    fun _ hω ↦ (trace_add_hkz_le_trace_mul hS ht).trans_lt hω
  exact (measureReal_mono hsub).trans (hg.measureReal_inner_toEuclideanLin_gt_stdGaussian_le hS ht)

/-- **Trace-only radical-square Hsu–Kakade–Zhang bound**: for positive semidefinite `S` and
`t ≥ 0`, `P.real {ω | S.trace * (1 + √(2 * t)) ^ 2 < ⟪g ω, S.toEuclideanLin (g ω)⟫} ≤ exp (-t)`. -/
theorem HasLaw.measureReal_inner_toEuclideanLin_gt_trace_mul_sq_stdGaussian_le
    {g : Ω → EuclideanSpace ℝ ι} (hg : HasLaw g (stdGaussian (EuclideanSpace ℝ ι)) P)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | S.trace * (1 + √(2 * t)) ^ 2 < ⟪g ω, S.toEuclideanLin (g ω)⟫} ≤ Real.exp (-t) := by
  let _ : IsProbabilityMeasure P := hg.isProbabilityMeasure
  have hsub : {ω | S.trace * (1 + √(2 * t)) ^ 2 < ⟪g ω, S.toEuclideanLin (g ω)⟫} ⊆
      {ω | S.trace * (1 + 2 * √t + 2 * t) < ⟪g ω, S.toEuclideanLin (g ω)⟫} :=
    fun _ hω ↦ (mul_le_mul_of_nonneg_left (one_add_two_mul_sqrt_add_two_mul_le_sq ht)
      hS.trace_nonneg).trans_lt hω
  exact (measureReal_mono hsub).trans
    (hg.measureReal_inner_toEuclideanLin_gt_trace_mul_stdGaussian_le hS ht)

/-- **General `N(0, S)` Hsu–Kakade–Zhang upper-tail inequality**: for `X` with law
`multivariateGaussian 0 S` (`S.PosSemidef`), positive semidefinite `Θ`, and `t ≥ 0`,
`P.real {ω | (Θ * S).trace + 2 * √((Θ * S * Θ * S).trace * t) +
  2 * ‖CFC.sqrt S * Θ * CFC.sqrt S‖ * t < ⟪X ω, Θ.toEuclideanLin (X ω)⟫} ≤ exp (-t)`. -/
theorem HasLaw.measureReal_inner_toEuclideanLin_gt_multivariateGaussian_le
    {X : Ω → EuclideanSpace ℝ ι} {S Θ : Matrix ι ι ℝ}
    (hX : HasLaw X (multivariateGaussian 0 S) P) (hS : S.PosSemidef) (hΘ : Θ.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (Θ * S).trace + 2 * √((Θ * S * Θ * S).trace * t) +
        2 * ‖CFC.sqrt S * Θ * CFC.sqrt S‖ * t < ⟪X ω, Θ.toEuclideanLin (X ω)⟫} ≤ Real.exp (-t) := by
  have hB : (CFC.sqrt S * Θ * CFC.sqrt S).PosSemidef := by
    simpa only [(Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq] using
      hΘ.conjTranspose_mul_mul_same (CFC.sqrt S)
  have htr2_nonneg : 0 ≤ (Θ * S * Θ * S).trace :=
    hS.trace_sqrt_mul_mul_sqrt_mul_self Θ ▸ hB.isHermitian.trace_mul_self_nonneg
  have hq := (hX.hasSubGammaMGF_inner_toEuclideanLin_sub_trace_multivariateGaussian
    hS hΘ).measureReal_gt_quantile_le ht
  rw [two_mul_sqrt_mul_eq htr2_nonneg t] at hq; push_cast at hq; refine (le_of_eq ?_).trans hq
  congr 1; ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro hω <;> linarith

/-- **General `N(0, S)` trace-only upper-tail inequality**: for `X` with law
`multivariateGaussian 0 S` (`S.PosSemidef`), positive semidefinite `Θ`, and `t ≥ 0`,
`P.real {ω | (Θ * S).trace * (1 + 2 * √t + 2 * t) < ⟪X ω, Θ.toEuclideanLin (X ω)⟫} ≤ exp (-t)`. -/
theorem HasLaw.measureReal_inner_toEuclideanLin_gt_trace_mul_multivariateGaussian_le
    {X : Ω → EuclideanSpace ℝ ι} {S Θ : Matrix ι ι ℝ}
    (hX : HasLaw X (multivariateGaussian 0 S) P) (hS : S.PosSemidef) (hΘ : Θ.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (Θ * S).trace * (1 + 2 * √t + 2 * t) < ⟪X ω, Θ.toEuclideanLin (X ω)⟫} ≤
      Real.exp (-t) := by
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hB : (CFC.sqrt S * Θ * CFC.sqrt S).PosSemidef := by
    simpa only [(Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq] using
      hΘ.conjTranspose_mul_mul_same (CFC.sqrt S)
  have hmaj := trace_add_hkz_le_trace_mul hB ht
  rw [hS.trace_sqrt_mul_mul_sqrt Θ, hS.trace_sqrt_mul_mul_sqrt_mul_self Θ] at hmaj
  have hsub : {ω | (Θ * S).trace * (1 + 2 * √t + 2 * t) < ⟪X ω, Θ.toEuclideanLin (X ω)⟫} ⊆
      {ω | (Θ * S).trace + 2 * √((Θ * S * Θ * S).trace * t) +
        2 * ‖CFC.sqrt S * Θ * CFC.sqrt S‖ * t < ⟪X ω, Θ.toEuclideanLin (X ω)⟫} :=
    fun _ hω ↦ hmaj.trans_lt hω
  exact (measureReal_mono hsub).trans
    (hX.measureReal_inner_toEuclideanLin_gt_multivariateGaussian_le hS hΘ ht)

end TailBounds

/-! ### 4. Weighted chi-squared, rectangular matrix norm, and covariance radius bounds -/

section WeightedNormCorollaries

/-- **Sub-gamma MGF bound for nonnegative-weighted chi-squared sums**: for mutually independent
standard real Gaussian variables `Z : ι → Ω → ℝ` and nonnegative weights `w : ι → ℝ≥0`, the
centered weighted sum `ω ↦ ∑ i ∈ s, (w i : ℝ) * (Z i ω ^ 2 - 1)` satisfies `HasSubGammaMGF` with
variance factor `2 * ∑ i ∈ s, w i ^ 2` and scale parameter `2 * s.sup w`. -/
theorem iIndepFun.hasSubGammaMGF_sum_mul_sq_sub_gaussianReal
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ι → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    (w : ι → ℝ≥0) (s : Finset ι) :
    HasSubGammaMGF (fun ω ↦ ∑ i ∈ s, (w i : ℝ) * (Z i ω ^ 2 - 1))
      (2 * ∑ i ∈ s, w i ^ 2) (2 * s.sup w) P := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hchi1 (i : ι) : HasSubGammaMGF (fun ω ↦ Z i ω ^ 2 - 1) 2 2 P := by
    have hlaw_sq : HasLaw (fun ω ↦ Z i ω ^ 2) (chiSquaredMeasure 1) P :=
      (⟨by fun_prop, gaussianReal_map_sq⟩ :
        HasLaw (fun x : ℝ ↦ x ^ 2) (chiSquaredMeasure 1) (gaussianReal 0 1)).comp (hZ i)
    have hbase := (hasTwoSidedSubGammaMGF_sub_chiSquaredMeasure 1).right
    simp only [NNReal.coe_one, mul_one] at hbase; rw [← hlaw_sq.map_eq] at hbase
    exact HasSubGammaMGF.of_map (X := fun y : ℝ ↦ y - 1) hlaw_sq.aemeasurable hbase
  have hindep_term : iIndepFun (fun i ω ↦ (w i : ℝ) * (Z i ω ^ 2 - 1)) P :=
    hindep.comp (fun i x ↦ (w i : ℝ) * (x ^ 2 - 1)) (fun _ ↦ by fun_prop)
  refine (HasSubGammaMGF.sum_of_iIndepFun hindep_term (s := s)
    fun i _ ↦ (hchi1 i).const_mul_nonneg (w i)).mono
    (le_of_eq (by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _))
    (Finset.sup_le_iff.mpr fun i hi ↦ (mul_comm (w i) 2).trans_le
      (mul_le_mul_of_nonneg_left (Finset.le_sup hi) zero_le_two))

/-- **Tail bound for nonnegative-weighted chi-squared sums**: for mutually independent
`Z i ~ N(0, 1)`, nonnegative weights `w : ι → ℝ≥0`, finite set `s : Finset ι`, and `t ≥ 0`,
`P.real {ω | (∑ i ∈ s, w i) + 2 * √((∑ i ∈ s, w i ^ 2) * t) + 2 * (s.sup w) * t <
  ∑ i ∈ s, w i * Z i ω ^ 2} ≤ exp (-t)`. -/
theorem iIndepFun.measureReal_sum_mul_sq_gt_gaussianReal_le
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ι → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    (w : ι → ℝ≥0) (s : Finset ι) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (∑ i ∈ s, (w i : ℝ)) + 2 * √((∑ i ∈ s, (w i : ℝ) ^ 2) * t) +
        2 * ((s.sup w : ℝ≥0) : ℝ) * t < ∑ i ∈ s, (w i : ℝ) * Z i ω ^ 2} ≤ Real.exp (-t) := by
  have hq := (hindep.hasSubGammaMGF_sum_mul_sq_sub_gaussianReal
    hZ w s).measureReal_gt_quantile_le ht
  have hsqrt : √(2 * ((2 * ∑ i ∈ s, w i ^ 2 : ℝ≥0) : ℝ) * t) =
      2 * √((∑ i ∈ s, (w i : ℝ) ^ 2) * t) := by
    push_cast; rw [show 2 * (2 * ∑ i ∈ s, (w i : ℝ) ^ 2) * t =
      2 ^ 2 * ((∑ i ∈ s, (w i : ℝ) ^ 2) * t) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  rw [hsqrt] at hq; push_cast at hq; refine (le_of_eq ?_).trans hq; congr 1; ext ω
  simp only [Set.mem_ofPred_eq]
  have hsplit : ∑ i ∈ s, (w i : ℝ) * (Z i ω ^ 2 - 1) =
      (∑ i ∈ s, (w i : ℝ) * Z i ω ^ 2) - ∑ i ∈ s, (w i : ℝ) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit]; constructor <;> intro hω <;> linarith

section MatrixNorms

variable {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Fintype κ] {P : Measure Ω}

open scoped Matrix.Norms.L2Operator in
/-- **Sharp squared-norm tail bound for `M g` (`g ~ N(0, I)`)**: for any rectangular matrix
`M : Matrix κ ι ℝ` and `t ≥ 0`,
`P.real {ω | (Mᵀ * M).trace + 2 * √((Mᵀ * M * (Mᵀ * M)).trace * t) + 2 * ‖M‖ ^ 2 * t <
  ‖M.toEuclideanLin (g ω)‖ ^ 2} ≤ exp (-t)`. -/
theorem HasLaw.measureReal_norm_sq_toEuclideanLin_gt_stdGaussian_le
    {g : Ω → EuclideanSpace ℝ ι} (hg : HasLaw g (stdGaussian (EuclideanSpace ℝ ι)) P)
    (M : Matrix κ ι ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (Mᵀ * M).trace + 2 * √((Mᵀ * M * (Mᵀ * M)).trace * t) + 2 * ‖M‖ ^ 2 * t <
        ‖M.toEuclideanLin (g ω)‖ ^ 2} ≤ Real.exp (-t) := by
  have hpsd : (Mᵀ * M).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self M
  have hop : ‖Mᵀ * M‖ = ‖M‖ ^ 2 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose_mul_self, sq]
  have hq := hg.measureReal_inner_toEuclideanLin_gt_stdGaussian_le hpsd ht
  rw [hop] at hq; refine (le_of_eq ?_).trans hq
  congr 1; ext ω; simp only [Set.mem_ofPred_eq, Matrix.inner_transpose_mul_self_toEuclideanLin]

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius-envelope Euclidean-norm deviation bound for `M g` (`g ~ N(0, I)`)**: for any
rectangular matrix `M : Matrix κ ι ℝ` and `t ≥ 0`, under `Matrix.Norms.Frobenius`,
`P.real {ω | gaussianQuadEnvelope t * ‖M‖ < ‖M.toEuclideanLin (g ω)‖} ≤ exp (-t)`. -/
theorem HasLaw.measureReal_norm_toEuclideanLin_gt_stdGaussian_le
    {g : Ω → EuclideanSpace ℝ ι} (hg : HasLaw g (stdGaussian (EuclideanSpace ℝ ι)) P)
    (M : Matrix κ ι ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | gaussianQuadEnvelope t * ‖M‖ < ‖M.toEuclideanLin (g ω)‖} ≤ Real.exp (-t) := by
  let _ : IsProbabilityMeasure P := hg.isProbabilityMeasure
  have hpsd : (Mᵀ * M).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self M
  have hsub : {ω | gaussianQuadEnvelope t * ‖M‖ < ‖M.toEuclideanLin (g ω)‖} ⊆
      {ω | (Mᵀ * M).trace * (1 + 2 * √t + 2 * t) <
        ⟪g ω, (Mᵀ * M).toEuclideanLin (g ω)⟫} := fun ω hω ↦ by
    change (Mᵀ * M).trace * (1 + 2 * √t + 2 * t) < ⟪g ω, (Mᵀ * M).toEuclideanLin (g ω)⟫
    rw [Matrix.trace_transpose_mul_self_eq_frobenius_norm_sq,
      Matrix.inner_transpose_mul_self_toEuclideanLin, ← sq_gaussianQuadEnvelope ht]
    have h0 : 0 ≤ gaussianQuadEnvelope t * ‖M‖ :=
      mul_nonneg (gaussianQuadEnvelope_nonneg t) (norm_nonneg M)
    have hsq : (gaussianQuadEnvelope t * ‖M‖) ^ 2 < ‖M.toEuclideanLin (g ω)‖ ^ 2 :=
      sq_lt_sq.mpr (by rwa [abs_of_nonneg h0, abs_of_nonneg (norm_nonneg _)])
    linarith [show ‖M‖ ^ 2 * gaussianQuadEnvelope t ^ 2 = (gaussianQuadEnvelope t * ‖M‖) ^ 2 by
      ring]
  exact (measureReal_mono hsub).trans
    (hg.measureReal_inner_toEuclideanLin_gt_trace_mul_stdGaussian_le hpsd ht)

open scoped Matrix.Norms.Frobenius in
/-- **Subadditive `(1 + √(2t)) * ‖M‖_F` Euclidean-norm deviation bound for `M g`
(`g ~ N(0, I)`)**. -/
theorem HasLaw.measureReal_norm_toEuclideanLin_gt_one_add_sqrt_stdGaussian_le
    {g : Ω → EuclideanSpace ℝ ι} (hg : HasLaw g (stdGaussian (EuclideanSpace ℝ ι)) P)
    (M : Matrix κ ι ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (1 + √(2 * t)) * ‖M‖ < ‖M.toEuclideanLin (g ω)‖} ≤ Real.exp (-t) := by
  let _ : IsProbabilityMeasure P := hg.isProbabilityMeasure
  have hsub : {ω | (1 + √(2 * t)) * ‖M‖ < ‖M.toEuclideanLin (g ω)‖} ⊆
      {ω | gaussianQuadEnvelope t * ‖M‖ < ‖M.toEuclideanLin (g ω)‖} :=
    fun _ hω ↦ (mul_le_mul_of_nonneg_right (gaussianQuadEnvelope_le_one_add_sqrt_two_mul ht)
      (norm_nonneg M)).trans_lt hω
  exact (measureReal_mono hsub).trans (hg.measureReal_norm_toEuclideanLin_gt_stdGaussian_le M ht)

open scoped Matrix.Norms.Frobenius in
/-- **High-probability `1 - ε` Frobenius radius bound for `M g` (`g ~ N(0, I)`)**: for every
rectangular matrix `M : Matrix κ ι ℝ` and `ε ∈ (0, 1]`, under `Matrix.Norms.Frobenius`,
`1 - ε ≤ P.real {ω | ‖M.toEuclideanLin (g ω)‖ ≤ gaussianQuadEnvelope (log (1 / ε)) * ‖M‖}`. -/
theorem HasLaw.measureReal_norm_toEuclideanLin_le_stdGaussian_ge
    {g : Ω → EuclideanSpace ℝ ι} (hg : HasLaw g (stdGaussian (EuclideanSpace ℝ ι)) P)
    (M : Matrix κ ι ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    1 - ε ≤ P.real {ω | ‖M.toEuclideanLin (g ω)‖ ≤
        gaussianQuadEnvelope (Real.log (1 / ε)) * ‖M‖} := by
  set t : ℝ := Real.log (1 / ε)
  have ht : 0 ≤ t := Real.log_nonneg (one_le_div hε0 |>.mpr hε1)
  have hexp : Real.exp (-t) = ε := by dsimp [t]; rw [one_div, Real.log_inv, neg_neg, exp_log hε0]
  set r : ℝ := gaussianQuadEnvelope t * ‖M‖
  have hcont : Continuous (fun x : EuclideanSpace ℝ ι ↦ ‖M.toEuclideanLin x‖) :=
    continuous_norm.comp M.toEuclideanLin.toContinuousLinearMap.continuous
  have hmeas_le : MeasurableSet {x : EuclideanSpace ℝ ι | ‖M.toEuclideanLin x‖ ≤ r} :=
    measurableSet_le hcont.measurable measurable_const
  have hmeas_gt : MeasurableSet {x : EuclideanSpace ℝ ι | r < ‖M.toEuclideanLin x‖} :=
    measurableSet_lt measurable_const hcont.measurable
  rw [hg.measureReal_eq (p := fun x ↦ ‖M.toEuclideanLin x‖ ≤ r) hmeas_le,
    show {x : EuclideanSpace ℝ ι | ‖M.toEuclideanLin x‖ ≤ r} =
      {x : EuclideanSpace ℝ ι | r < ‖M.toEuclideanLin x‖}ᶜ by ext; simp,
    probReal_compl_eq_one_sub hmeas_gt]
  have htail := (HasLaw.id
    (μ := stdGaussian (EuclideanSpace ℝ ι))).measureReal_norm_toEuclideanLin_gt_stdGaussian_le M ht
  simp only [id_eq] at htail; linarith [hexp ▸ htail]

open scoped Matrix.Norms.L2Operator in
/-- **High-probability `1 - ε` diagonally weighted covariance-root radius bound (`g ~ N(0, I)`)**:
for positive semidefinite `C : Matrix ι ι ℝ`, coordinate weights `d : ι → ℝ`, any deterministic
trace majorant `T` satisfying `(diagonal d * C * diagonal d).trace ≤ T`, and `ε ∈ (0, 1]`,
`1 - ε ≤ P.real {ω | ‖(diagonal d * CFC.sqrt C).toEuclideanLin (g ω)‖ ^ 2 ≤
  T * gaussianQuadEnvelope (log (1 / ε)) ^ 2}`. -/
theorem HasLaw.measureReal_norm_sq_diagonal_sqrt_le_stdGaussian_ge
    {g : Ω → EuclideanSpace ℝ ι} (hg : HasLaw g (stdGaussian (EuclideanSpace ℝ ι)) P)
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (d : ι → ℝ) {T : ℝ}
    (hT : (Matrix.diagonal d * C * Matrix.diagonal d).trace ≤ T)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    1 - ε ≤ P.real {ω | ‖(Matrix.diagonal d * CFC.sqrt C).toEuclideanLin (g ω)‖ ^ 2 ≤
        T * gaussianQuadEnvelope (Real.log (1 / ε)) ^ 2} := by
  let _ : IsProbabilityMeasure P := hg.isProbabilityMeasure
  open scoped Matrix.Norms.Frobenius in
  set M : Matrix ι ι ℝ := Matrix.diagonal d * CFC.sqrt C
  set q : ℝ := gaussianQuadEnvelope (Real.log (1 / ε))
  have hnorm_sq : ‖M‖ ^ 2 = (Matrix.diagonal d * C * Matrix.diagonal d).trace := by
    rw [← Matrix.trace_transpose_mul_self_eq_frobenius_norm_sq,
      hC.trace_transpose_mul_self_diagonal_mul_sqrt]
  have hsub : {ω | ‖M.toEuclideanLin (g ω)‖ ≤ q * ‖M‖} ⊆
      {ω | ‖M.toEuclideanLin (g ω)‖ ^ 2 ≤ T * q ^ 2} := fun ω hω ↦
    (pow_le_pow_left₀ (norm_nonneg _) hω 2).trans <| by
      rw [show (q * ‖M‖) ^ 2 = ‖M‖ ^ 2 * q ^ 2 by ring, hnorm_sq]
      exact mul_le_mul_of_nonneg_right hT (sq_nonneg q)
  exact (hg.measureReal_norm_toEuclideanLin_le_stdGaussian_ge M hε0 hε1).trans
    (measureReal_mono hsub)

open scoped Matrix.Norms.L2Operator in
/-- **High-probability `1 - ε` diagonally weighted `N(0, C)` radius bound**: for `X` with law
`multivariateGaussian 0 C` (`C.PosSemidef`), coordinate weights `d : ι → ℝ`, any deterministic
majorant `T` satisfying `∑ i, d i ^ 2 * C i i ≤ T`, and `ε ∈ (0, 1]`,
`1 - ε ≤ P.real {ω | ‖(diagonal d).toEuclideanLin (X ω)‖ ^ 2 ≤
  T * gaussianQuadEnvelope (log (1 / ε)) ^ 2}`. -/
theorem HasLaw.measureReal_norm_sq_diagonal_le_multivariateGaussian_ge
    {X : Ω → EuclideanSpace ℝ ι} {C : Matrix ι ι ℝ}
    (hX : HasLaw X (multivariateGaussian 0 C) P) (hC : C.PosSemidef) (d : ι → ℝ) {T : ℝ}
    (hT : ∑ i : ι, d i ^ 2 * C i i ≤ T) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    1 - ε ≤ P.real {ω | ‖(Matrix.diagonal d).toEuclideanLin (X ω)‖ ^ 2 ≤
        T * gaussianQuadEnvelope (Real.log (1 / ε)) ^ 2} := by
  set r : ℝ := T * gaussianQuadEnvelope (Real.log (1 / ε)) ^ 2
  have hcont : Continuous (fun x : EuclideanSpace ℝ ι ↦
      ‖(Matrix.diagonal d).toEuclideanLin x‖ ^ 2) :=
    (continuous_norm.comp (Matrix.diagonal d).toEuclideanLin.toContinuousLinearMap.continuous).pow 2
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ ι |
      ‖(Matrix.diagonal d).toEuclideanLin x‖ ^ 2 ≤ r} :=
    measurableSet_le hcont.measurable measurable_const
  rw [hX.measureReal_eq (p := fun x ↦ ‖(Matrix.diagonal d).toEuclideanLin x‖ ^ 2 ≤ r) hmeas,
    multivariateGaussian_zero_eq_map_stdGaussian_sqrt]
  let SMap := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C)
  rw [map_measureReal_apply SMap.continuous.measurable hmeas]
  have hT' : (Matrix.diagonal d * C * Matrix.diagonal d).trace ≤ T := by
    rwa [Matrix.trace_diagonal_mul_mul_diagonal]
  refine ((HasLaw.id
    (μ := stdGaussian (EuclideanSpace ℝ ι))).measureReal_norm_sq_diagonal_sqrt_le_stdGaussian_ge
    hC d hT' hε0 hε1).trans_eq ?_
  congr 1; ext z
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, id_eq, SMap, Matrix.toEuclideanCLM_apply,
    Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply, r]

end MatrixNorms

end WeightedNormCorollaries

/-! ### 5. Non-vacuity witness -/

section NonVacuity

open scoped Matrix.Norms.L2Operator

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: for `S = diag(1, 2)`,
`S.trace = 3`, `(S * S).trace = 5`, `‖S‖ = 2`, the centered quadratic form under `stdGaussian`
has `(10, 4)` sub-gamma MGF and upper tail at `t = 1` at most `exp (-1) < 1`. -/
theorem exists_nontrivial_hkz_gaussian_quadratic_form_witness :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (_ : MeasurableSpace E)
      (_ : Nontrivial E) (μ : Measure E) (Q : E → ℝ),
      IsProbabilityMeasure μ ∧ HasSubGammaMGF Q 10 4 μ ∧
        μ.real {x | 2 * √5 + 4 < Q x} ≤ Real.exp (-1) ∧ Real.exp (-1) < 1 := by
  set S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  have hS_psd : S.PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have htr2 : (S * S).trace = 5 := by
    simp [S, Matrix.diagonal_mul_diagonal, Matrix.trace, Fin.sum_univ_two]; norm_num
  have hnorm : ‖S‖₊ = 2 := by
    apply NNReal.eq; change ‖S‖ = 2; rw [Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr
      fun i ↦ by fin_cases i <;> norm_num) (by simpa using norm_le_pi_norm (![1, 2] : Fin 2 → ℝ) 1)
  have hsg := hasSubGammaMGF_inner_toEuclideanLin_sub_trace_stdGaussian hS_psd
  have hv : 2 * Real.toNNReal (S * S).trace = 10 := by rw [htr2]; ext; push_cast; norm_num
  have hc : 2 * ‖S‖₊ = 4 := by rw [hnorm]; norm_num
  rw [hv, hc] at hsg
  have htail := hsg.measureReal_gt_quantile_le (s := 1) zero_le_one
  have hq_eq : √(2 * ((10 : ℝ≥0) : ℝ) * 1) + ((4 : ℝ≥0) : ℝ) * 1 = 2 * √5 + 4 := by
    push_cast; rw [show (2 : ℝ) * 10 * 1 = 2 ^ 2 * 5 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq zero_le_two]; ring
  rw [hq_eq] at htail
  exact ⟨EuclideanSpace ℝ (Fin 2), inferInstance, inferInstance, inferInstance, inferInstance,
    stdGaussian (EuclideanSpace ℝ (Fin 2)), fun x ↦ ⟪x, S.toEuclideanLin x⟫ - S.trace,
    inferInstance, hsg, htail, Real.exp_lt_one_iff.mpr (by norm_num)⟩

end NonVacuity

end ProbabilityTheory

end
