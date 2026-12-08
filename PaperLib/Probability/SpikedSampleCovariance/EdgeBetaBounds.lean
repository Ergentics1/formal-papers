module

public import PaperLib.Probability.SpikedSampleCovariance.EdgeStageOne

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Stage 2 Resolvent Helpers, McDiarmid Trace Concentration, and Good-Event Bounds

This module provides the non-asymptotic Stage-2 building blocks used by `EdgeStageTwo`:

1. **Matrix, Frobenius, trace, and Silverstein identities**:
   - `scaledSqrtMul_mul_transpose_eq`, `frobeniusSqC_smul`,
     `norm_trace_mul_le_sqrt_frobeniusSqC`, `frobeniusSqC_eq_trace_conjTranspose_mul`,
     `norm_quadForm_gramRes_mul_le`, `frobeniusSqC_gramRes_zeroCol_le_of_eigCountGt`,
     `frobeniusSqC_gramRes_zeroCol_sq_le_of_eigCountGt`, and
     `one_add_trace_silversteinApproxInv_mul_B_eq`.
2. **Column-level McDiarmid concentration for weighted Gram-resolvent traces**:
   - `measureReal_norm_trace_gramRes_mul_sub_mean_ge_le`.
3. **Single-column scaled quadratic-form moment and mean wrappers**:
   - `integral_quadForm_scaled_eq_trace` and `integral_norm_quadForm_scaled_sub_trace_pow_le`.
4. **Stage-2 good-event probability, Frobenius, and leave-one-out moment bounds**:
   - `add_pow_le_two_pow_mul`, `sq_le_add_pow32_div`, `stage2_frobenius_on_good1`,
     `stage2_bad_col_prob_le`, `stage2_looQuad_moment_le`, and `stage2_bad_u_prob_le`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### Section 1: Matrix, Frobenius, trace, and Silverstein identities -/

/-- For PSD `B` and `Nonempty (Fin n)`, `scaledSqrtMul B Z * (scaledSqrtMul B Z)ᵀ` equals
`Matrix.anisotropicSampleCovariance B Z`. -/
theorem scaledSqrtMul_mul_transpose_eq {p n : ℕ} [Nonempty (Fin n)]
    (B : Matrix (Fin p) (Fin p) ℝ) (Z : Matrix (Fin p) (Fin n) ℝ) :
    scaledSqrtMul B Z * (scaledSqrtMul B Z)ᵀ = Matrix.anisotropicSampleCovariance B Z := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr ‹_›)
  have hT_T : (CFC.sqrt B)ᵀ = CFC.sqrt B := by
    have hH : (CFC.sqrt B).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).1
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.eq
  have hsq : (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hn_pos.le]
  rw [scaledSqrtMul_def, Matrix.transpose_smul, Matrix.transpose_mul, hT_T, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hsq]
  simp only [Matrix.anisotropicSampleCovariance_def, Matrix.sampleCovariance_def,
    Fintype.card_fin, one_div, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- Scaling property of the complex squared Frobenius norm. -/
theorem frobeniusSqC_smul {p : ℕ} (a : ℂ) (M : Matrix (Fin p) (Fin p) ℂ) :
    Matrix.frobeniusSqC (a • M) = ‖a‖ ^ 2 * Matrix.frobeniusSqC M := by
  simp only [Matrix.frobeniusSqC_def, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow,
    ← Finset.mul_sum]

/-- Cauchy–Schwarz trace bound in terms of squared Frobenius norms. -/
theorem norm_trace_mul_le_sqrt_frobeniusSqC {p : ℕ} (A C : Matrix (Fin p) (Fin p) ℂ) :
    ‖(A * C).trace‖ ≤
      Real.sqrt (Matrix.frobeniusSqC A) * Real.sqrt (Matrix.frobeniusSqC C) := by
  have htr : ‖(A * C).trace‖ ≤ ∑ x : Fin p × Fin p, ‖A x.1 x.2‖ * ‖C x.2 x.1‖ := by
    rw [Matrix.trace, Fintype.sum_prod_type]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin p × Fin p))
    (fun x ↦ ‖A x.1 x.2‖) (fun x ↦ ‖C x.2 x.1‖)
  have hA : ∑ x : Fin p × Fin p, ‖A x.1 x.2‖ ^ 2 = Matrix.frobeniusSqC A := by
    rw [Fintype.sum_prod_type, Matrix.frobeniusSqC_def]
  have hC : ∑ x : Fin p × Fin p, ‖C x.2 x.1‖ ^ 2 = Matrix.frobeniusSqC C := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, Matrix.frobeniusSqC_def]
  rw [hA, hC] at hcs
  have hsq_le : ‖(A * C).trace‖ ^ 2 ≤ Matrix.frobeniusSqC A * Matrix.frobeniusSqC C :=
    (pow_le_pow_left₀ (norm_nonneg _) htr 2).trans hcs
  calc ‖(A * C).trace‖
      ≤ Real.sqrt (Matrix.frobeniusSqC A * Matrix.frobeniusSqC C) :=
        Real.le_sqrt_of_sq_le hsq_le
    _ = Real.sqrt (Matrix.frobeniusSqC A) * Real.sqrt (Matrix.frobeniusSqC C) :=
        Real.sqrt_mul (Matrix.frobeniusSqC_nonneg A) _

/-- Complex squared Frobenius norm equals `(Mᴴ * M).trace`. -/
theorem frobeniusSqC_eq_trace_conjTranspose_mul {p : ℕ} (M : Matrix (Fin p) (Fin p) ℂ) :
    (Matrix.frobeniusSqC M : ℂ) = (Mᴴ * M).trace := by
  rw [Matrix.frobeniusSqC_def, Matrix.trace, Complex.ofReal_sum]
  conv_lhs =>
    arg 2; ext i; rw [Complex.ofReal_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]

/-- Bilinear Cauchy–Schwarz bound for symmetric Gram-resolvent sandwich forms: for any real vector
`v` (`star v = v`),
`‖star v ⬝ᵥ ((D * W * D) *ᵥ v)‖ ≤ ‖W‖ * (star v ⬝ᵥ ((Dᴴ * D) *ᵥ v)).re`. -/
theorem norm_quadForm_gramRes_mul_le {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) (z : ℂ)
    (W : Matrix (Fin p) (Fin p) ℂ) {v : Fin p → ℂ} (hv : star v = v) :
    let D := gramRes Y z
    ‖star v ⬝ᵥ ((D * W * D) *ᵥ v)‖ ≤ ‖W‖ * (star v ⬝ᵥ ((Dᴴ * D) *ᵥ v)).re ∧
      0 ≤ (star v ⬝ᵥ ((Dᴴ * D) *ᵥ v)).re := by
  intro D
  set u : Fin p → ℂ := D *ᵥ v
  have hre : (star v ⬝ᵥ ((Dᴴ * D) *ᵥ v)).re = ∑ i : Fin p, ‖u i‖ ^ 2 := by
    have hdot : star v ⬝ᵥ ((Dᴴ * D) *ᵥ v) = star u ⬝ᵥ u := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      congr 1
      ext i
      simp only [u, Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply,
        Matrix.conjTranspose_apply, star_sum, star_mul', mul_comm]
    rw [hdot, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.star_apply, RCLike.star_def, Complex.conj_mul']
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hq : star v ⬝ᵥ ((D * W * D) *ᵥ v) = u ⬝ᵥ (W *ᵥ u) := by
    have hvec : star v ᵥ* D = u := by
      ext i
      have hsym := gramRes_transpose Y z
      simp only [u, hv, Matrix.vecMul, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hik : D k i = D i k := congrFun (congrFun hsym i) k
      rw [hik, mul_comm]
    calc star v ⬝ᵥ ((D * W * D) *ᵥ v)
        = star v ⬝ᵥ ((D * (W * D)) *ᵥ v) := by rw [Matrix.mul_assoc]
      _ = star v ⬝ᵥ (D *ᵥ ((W * D) *ᵥ v)) := by rw [← Matrix.mulVec_mulVec]
      _ = (star v ᵥ* D) ⬝ᵥ ((W * D) *ᵥ v) := Matrix.dotProduct_mulVec _ _ _
      _ = u ⬝ᵥ (W *ᵥ u) := by rw [hvec, ← Matrix.mulVec_mulVec]
  rw [hre, hq]
  refine ⟨?_, Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 (star u)) (WithLp.toLp 2 (W *ᵥ u))
  have hinner : @inner ℂ _ _ (WithLp.toLp 2 (star u)) (WithLp.toLp 2 (W *ᵥ u)) =
      u ⬝ᵥ (W *ᵥ u) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rw [hinner] at hcs
  have h2 : ‖WithLp.toLp 2 (W *ᵥ u)‖ ≤ ‖W‖ * ‖WithLp.toLp 2 u‖ :=
    Matrix.l2_opNorm_mulVec W (WithLp.toLp 2 u)
  have hstar_norm : ‖WithLp.toLp 2 (star u)‖ = ‖WithLp.toLp 2 u‖ := by
    simp [EuclideanSpace.norm_eq]
  have h4 : ‖WithLp.toLp 2 u‖ ^ 2 = ∑ i : Fin p, ‖u i‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  calc ‖u ⬝ᵥ (W *ᵥ u)‖
      ≤ ‖WithLp.toLp 2 (star u)‖ * ‖WithLp.toLp 2 (W *ᵥ u)‖ := hcs
    _ = ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 (W *ᵥ u)‖ := by rw [hstar_norm]
    _ ≤ ‖WithLp.toLp 2 u‖ * (‖W‖ * ‖WithLp.toLp 2 u‖) :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = ‖W‖ * ‖WithLp.toLp 2 u‖ ^ 2 := by ring
    _ = ‖W‖ * ∑ i : Fin p, ‖u i‖ ^ 2 := by rw [h4]

/-- Leave-one-out Frobenius bound for `gramRes (zeroCol Y j) z` from an eigenvalue-count bound on
`zeroCol Y j * (zeroCol Y j)ᵀ`. -/
theorem frobeniusSqC_gramRes_zeroCol_le_of_eigCountGt {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ)
    (j : Fin n) {a₁ δ_gap N₁ : ℝ} {z : ℂ} (hδ : 0 < δ_gap) (hz : 0 < z.im)
    (hre : a₁ + δ_gap ≤ z.re)
    (hS : (zeroCol Y j * (zeroCol Y j)ᵀ).IsHermitian)
    (hcnt : (eigCountGt hS a₁ : ℝ) ≤ N₁) :
    Matrix.frobeniusSqC (gramRes (zeroCol Y j) z) ≤ (p : ℝ) / δ_gap ^ 2 + N₁ / z.im ^ 2 := by
  have hmat : gramRes (zeroCol Y j) z =
      ((zeroCol Y j * (zeroCol Y j)ᵀ).map Complex.ofReal - z • 1)⁻¹ := by
    rw [gramRes_def]
    congr 2
    ext i k
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply]
  rw [hmat]
  refine (frobeniusSqC_inv_sub_smul_one_le_of_eigCountGt hS hδ hz hre).trans ?_
  gcongr

/-- Leave-one-out Frobenius bound for `(gramRes (zeroCol Y j) z) ^ 2` from an eigenvalue-count
bound on `zeroCol Y j * (zeroCol Y j)ᵀ`. -/
theorem frobeniusSqC_gramRes_zeroCol_sq_le_of_eigCountGt {p n : ℕ}
    (Y : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) {a₁ δ_gap N₁ : ℝ} {z : ℂ} (hδ : 0 < δ_gap)
    (hz : 0 < z.im) (hre : a₁ + δ_gap ≤ z.re)
    (hS : (zeroCol Y j * (zeroCol Y j)ᵀ).IsHermitian)
    (hcnt : (eigCountGt hS a₁ : ℝ) ≤ N₁) :
    Matrix.frobeniusSqC (gramRes (zeroCol Y j) z * gramRes (zeroCol Y j) z) ≤
      (p : ℝ) / δ_gap ^ 4 + N₁ / z.im ^ 4 := by
  have hmat : gramRes (zeroCol Y j) z =
      ((zeroCol Y j * (zeroCol Y j)ᵀ).map Complex.ofReal - z • 1)⁻¹ := by
    rw [gramRes_def]
    congr 2
    ext i k
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply]
  rw [hmat]
  refine (frobeniusSqC_inv_sub_smul_one_sq_le_of_eigCountGt hS hδ hz hre).trans ?_
  gcongr

/-- Exact algebraic relation between `1 + n⁻¹ tr(R₀ * Bℂ)` and the Silverstein residual
`Δ = 1 + z m - (p / n) m ∫ t / (1 + t m) dH_B`:
`1 + n⁻¹ tr(R₀ * Bℂ) = -(z * m)⁻¹ + Δ / (z * m)`. -/
theorem one_add_trace_silversteinApproxInv_mul_B_eq {p n : ℕ} [Nonempty (Fin p)]
    [Nonempty (Fin n)] {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef) {z m : ℂ}
    (hz : z.im ≠ 0) (hm : m ≠ 0)
    (hinv : IsUnit (-z • ((1 : Matrix (Fin p) (Fin p) ℂ) + m • B.map Complex.ofReal))) :
    1 + ((n : ℂ)⁻¹) * (silversteinApproxInv B z m * B.map Complex.ofReal).trace =
      -(z * m)⁻¹ +
        (1 + z * m - (((p : ℝ) / (n : ℝ) : ℝ) : ℂ) * m *
          ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m)
            ∂(B.spectralMeasure hB.isHermitian : Measure ℝ)) / (z * m) := by
  set R₀ := silversteinApproxInv B z m
  set Bℂ := B.map Complex.ofReal
  set I_m : ℂ := ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m)
    ∂(B.spectralMeasure hB.isHermitian : Measure ℝ)
  have hz0 : z ≠ 0 := fun h ↦ hz (by simp [h])
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos_iff_nonempty.mpr ‹_›).ne'
  have h1 : R₀ * (-z • ((1 : Matrix (Fin p) (Fin p) ℂ) + m • Bℂ)) = 1 := by
    dsimp only [R₀]; rw [silversteinApproxInv_def]
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hinv)
  have htr1 : -z * R₀.trace - (z * m) * (R₀ * Bℂ).trace = (p : ℂ) := by
    have htr := congrArg Matrix.trace h1
    simp only [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.trace_smul,
      Matrix.trace_add, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at htr
    linear_combination htr
  have hsm0 := (silverstein_master_identity hB (0 : Matrix (Fin p) (Fin n) ℝ) hz hinv).1
  have hcomp0 : (compRes (0 : Matrix (Fin p) (Fin n) ℝ) z).trace = -z⁻¹ * (n : ℂ) := by
    rw [trace_compRes_eq_neg_inv_sum_looBeta 0 hz]
    simp [Finset.sum_const, Fintype.card_fin]
  have hgram0 : (gramRes (0 : Matrix (Fin p) (Fin n) ℝ) z).trace = -z⁻¹ * (p : ℂ) := by
    have hD0 :
        gramRes (0 : Matrix (Fin p) (Fin n) ℝ) z = (-z⁻¹) • (1 : Matrix (Fin p) (Fin p) ℂ) := by
      rw [gramRes_def]
      have h0 : ((0 : Matrix (Fin p) (Fin n) ℝ).map Complex.ofReal) *
          ((0 : Matrix (Fin p) (Fin n) ℝ).map Complex.ofReal)ᴴ - z • 1 = (-z) • 1 := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [h0]
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
      have : (-z) * (-z⁻¹) = 1 := by field_simp [hz0]
      rw [this, one_smul]
    rw [hD0, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  rw [hcomp0, Matrix.trace_sub, hgram0] at hsm0
  have hRB_tr :
      ((n : ℂ)⁻¹) * (R₀ * Bℂ).trace = -z⁻¹ * (((p : ℝ) / (n : ℝ) : ℝ) : ℂ) * I_m := by
    have hkey : (z * m) * (R₀ * Bℂ).trace = -(p : ℂ) * m * I_m := by
      have hsm_mul : -(((p : ℝ) / (n : ℝ) : ℝ) : ℂ) * m * I_m =
          -(z / (n : ℂ)) * (R₀.trace - -z⁻¹ * (p : ℂ)) := by
        have hcancel : 1 + z * ((n : ℂ)⁻¹ * (-z⁻¹ * (n : ℂ))) = 0 := by
          field_simp [hz0, hn0]; ring
        linear_combination hsm0 - hcancel
      have hcast : (((p : ℝ) / (n : ℝ) : ℝ) : ℂ) = (p : ℂ) / (n : ℂ) := by
        push_cast; rfl
      rw [hcast] at hsm_mul
      have hsm2 : -(p : ℂ) * m * I_m = -z * R₀.trace - (p : ℂ) := by
        have := congrArg ((n : ℂ) * ·) hsm_mul
        field_simp [hz0, hn0] at this ⊢
        linear_combination this
      linear_combination -hsm2 - htr1
    have hkey2 : z * (R₀ * Bℂ).trace = -(p : ℂ) * I_m :=
      mul_left_cancel₀ hm (by linear_combination hkey)
    have hcast : (((p : ℝ) / (n : ℝ) : ℝ) : ℂ) = (p : ℂ) / (n : ℂ) := by push_cast; rfl
    rw [hcast]
    field_simp [hz0, hn0]
    linear_combination hkey2
  rw [hRB_tr]
  field_simp [hz0, hm]
  ring

/-! ### Section 2: McDiarmid concentration for weighted Gram-resolvent traces -/

/-- **Two-sided column-level McDiarmid exponential tail bound for weighted Gram-resolvent traces**:
for `‖W‖ ≤ M_W` (`0 < M_W`) and `0 < z.im`, the tail probability at level `ε` of
`‖n⁻¹ tr(gramRes (scaledSqrtMul B (Z ω)) z * W) - E[...]‖` is at most
`4 * exp(-n v² ε² / (4 M_W²))`. -/
theorem measureReal_norm_trace_gramRes_mul_sub_mean_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p n : ℕ} [Nonempty (Fin n)]
    {B : Matrix (Fin p) (Fin p) ℝ}
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ}
    (hZ_meas : ∀ i j, AEMeasurable (fun ω ↦ Z ω i j) P)
    (hZ_indep : iIndepFun (fun ij : Fin p × Fin n ↦ fun ω ↦ Z ω ij.1 ij.2) P)
    {z : ℂ} (hz : 0 < z.im) (W : Matrix (Fin p) (Fin p) ℂ) {M_W ε : ℝ}
    (hM_W : 0 < M_W) (hW : ‖W‖ ≤ M_W) (hε : 0 ≤ ε) :
    let tD : Ω → ℂ :=
      fun ω ↦ ((n : ℂ)⁻¹) * (gramRes (scaledSqrtMul B (Z ω)) z * W).trace
    P.real {ω | ε ≤ ‖tD ω - ∫ ω', tD ω' ∂P‖} ≤
      4 * Real.exp (-(n : ℝ) * z.im ^ 2 * ε ^ 2 / (4 * M_W ^ 2)) := by
  intro tD
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr ‹_›)
  let cols : Ω → Fin n → Fin p → ℝ := fun ω j i ↦ Z ω i j
  have hcols_indep := iIndepFun_cols_of_iIndepFun_entries hZ_meas hZ_indep
  have hcols_meas := aemeasurable_cols_of_entries hZ_meas
  let fC : (Fin n → Fin p → ℝ) → ℂ := fun Y ↦
    ((n : ℂ)⁻¹) * (gramRes (scaledSqrtMul B (matrixOfCols Y)) z * W).trace
  have hfC_meas : Measurable fC :=
    measurable_const.mul (measurable_trace_gramRes_mul B W z)
  have hfC_diff (k : Fin n) (Y Y' : Fin n → Fin p → ℝ)
      (hYY' : ∀ l, l ≠ k → Y l = Y' l) :
      ‖fC Y - fC Y'‖ ≤ 2 * M_W / ((n : ℝ) * z.im) := by
    have hzero_eq : zeroCol (scaledSqrtMul B (matrixOfCols Y)) k =
        zeroCol (scaledSqrtMul B (matrixOfCols Y')) k := by
      rw [zeroCol_scaledSqrtMul_eq, zeroCol_scaledSqrtMul_eq]
      congr 2; ext l
      by_cases hlk : l = k
      · subst hlk; simp
      · simp [hlk, hYY' l hlk]
    set S1 := scaledSqrtMul B (matrixOfCols Y)
    set S2 := scaledSqrtMul B (matrixOfCols Y')
    set S0 := zeroCol S1 k
    have hsub : fC Y - fC Y' =
        ((n : ℂ)⁻¹) * (((gramRes S1 z - gramRes S0 z) * W).trace -
          ((gramRes S2 z - gramRes S0 z) * W).trace) := by
      dsimp only [fC, S1, S2, S0]
      simp only [Matrix.sub_mul, Matrix.trace_sub]
      ring
    rw [hsub, norm_mul, norm_inv, Complex.norm_natCast]
    have h1 : ‖((gramRes S1 z - gramRes S0 z) * W).trace‖ ≤ M_W / z.im :=
      (norm_trace_gramRes_sub_loo_mul_le S1 k hz W).trans
        (div_le_div_of_nonneg_right hW hz.le)
    have h2 : ‖((gramRes S2 z - gramRes S0 z) * W).trace‖ ≤ M_W / z.im := by
      rw [show S0 = zeroCol S2 k from hzero_eq]
      exact (norm_trace_gramRes_sub_loo_mul_le S2 k hz W).trans
        (div_le_div_of_nonneg_right hW hz.le)
    calc (n : ℝ)⁻¹ * ‖((gramRes S1 z - gramRes S0 z) * W).trace -
            ((gramRes S2 z - gramRes S0 z) * W).trace‖
        ≤ (n : ℝ)⁻¹ * (M_W / z.im + M_W / z.im) :=
          mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h1 h2)) (by positivity)
      _ = 2 * M_W / ((n : ℝ) * z.im) := by field_simp [hn_pos.ne', hz.ne']; ring
  have htD_int : Integrable tD P := by
    have hm : AEMeasurable tD P := by
      simpa [tD, fC, cols, Function.comp_def, matrixOfCols_cols] using
        hfC_meas.comp_aemeasurable (aemeasurable_pi_iff.2 hcols_meas)
    refine Integrable.of_bound hm.aestronglyMeasurable
      ((n : ℝ)⁻¹ * ((p : ℝ) * (‖W‖ / z.im))) (ae_of_all _ fun ω ↦ ?_)
    dsimp only [tD]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_trace_gramRes_mul_le _ hz W) (by positivity)
  let σ : ℝ≥0 := ((M_W ^ 2 / ((n : ℝ) * z.im ^ 2))).toNNReal
  have hσ_coe : (σ : ℝ) = M_W ^ 2 / ((n : ℝ) * z.im ^ 2) :=
    Real.coe_toNNReal _ (by positivity)
  have hsub_lin (L : ℂ → ℝ) (hL_meas : Measurable L)
      (hL_lip : ∀ u v, |L u - L v| ≤ ‖u - v‖) :
      HasSubgaussianMGF (fun ω ↦ L (tD ω) - ∫ ω', L (tD ω') ∂P) σ P := by
    have hbd (k : Fin n) (Y Y' : Fin n → Fin p → ℝ) (hYY' : ∀ l, l ≠ k → Y l = Y' l) :
        |L (fC Y) - L (fC Y')| ≤ 2 * M_W / ((n : ℝ) * z.im) :=
      (hL_lip _ _).trans (hfC_diff k Y Y' hYY')
    have hsub := hcols_indep.hasSubgaussianMGF_of_bounded_differences hcols_meas (L ∘ fC)
      (hL_meas.comp hfC_meas) (fun _ ↦ (2 * M_W / ((n : ℝ) * z.im)).toNNReal)
      (fun k Y Y' hYY' ↦ (hbd k Y Y' hYY').trans_eq (Real.coe_toNNReal _ (by positivity)).symm)
    have hsum_eq :
        ∑ _k : Fin n, (2 * M_W / ((n : ℝ) * z.im)).toNNReal ^ 2 / 4 = σ := by
      apply NNReal.coe_injective
      push_cast
      rw [hσ_coe, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        Real.coe_toNNReal _ (by positivity)]
      field_simp [hn_pos.ne', hz.ne']
      ring
    rw [hsum_eq] at hsub
    simpa [tD, fC, matrixOfCols_cols] using hsub
  let δ : ℝ := ε / Real.sqrt 2
  have hδ : 0 ≤ δ := div_nonneg hε (Real.sqrt_nonneg 2)
  have hsq_decomp (ω : Ω) :
      ‖tD ω - ∫ ω', tD ω' ∂P‖ ^ 2 =
        ((tD ω).re - ∫ ω', (tD ω').re ∂P) ^ 2 +
          ((tD ω).im - ∫ ω', (tD ω').im ∂P) ^ 2 := by
    rw [show (∫ ω', (tD ω').re ∂P) = (∫ ω', tD ω' ∂P).re by
        simpa using Complex.reCLM.integral_comp_comm htD_int,
      show (∫ ω', (tD ω').im ∂P) = (∫ ω', tD ω' ∂P).im by
        simpa using Complex.imCLM.integral_comp_comm htD_int,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  have hincl : {ω | ε ≤ ‖tD ω - ∫ ω', tD ω' ∂P‖} ⊆
      {ω | δ ≤ |(tD ω).re - ∫ ω', (tD ω').re ∂P|} ∪
        {ω | δ ≤ |(tD ω).im - ∫ ω', (tD ω').im ∂P|} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    by_contra hnot
    push Not at hnot
    have hsq (x : ℝ) (hx : |x| < δ) : x ^ 2 < δ ^ 2 := by
      rw [← sq_abs]; exact sq_lt_sq.2 (by rwa [abs_abs, abs_of_nonneg hδ])
    have hδ_sq : δ ^ 2 + δ ^ 2 = ε ^ 2 := by
      dsimp only [δ]; rw [div_pow, Real.sq_sqrt (by positivity)]; ring
    linarith [hsq _ hnot.1, hsq _ hnot.2, hsq_decomp ω, sq_le_sq' (by linarith) hω]
  have hexp : -δ ^ 2 / (2 * (σ : ℝ)) = -(n : ℝ) * z.im ^ 2 * ε ^ 2 / (4 * M_W ^ 2) := by
    rw [hσ_coe]
    dsimp only [δ]; rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp [hn_pos.ne', hz.ne', hM_W.ne']
    ring
  have htwo {Y : Ω → ℝ} (hsub : HasSubgaussianMGF Y σ P) :
      P.real {ω | δ ≤ |Y ω|} ≤ 2 * Real.exp (-δ ^ 2 / (2 * (σ : ℝ))) := by
    have habs : {ω | δ ≤ |Y ω|} ⊆ {ω | δ ≤ Y ω} ∪ {ω | δ ≤ -Y ω} := by
      intro ω hω
      rcases le_or_gt 0 (Y ω) with h | h
      · exact Or.inl (by simpa [abs_of_nonneg h] using hω)
      · exact Or.inr (by simpa [abs_of_neg h] using hω)
    exact ((measureReal_mono habs).trans (measureReal_union_le _ _)).trans
      ((add_le_add (hsub.measure_ge_le hδ) (hsub.neg.measure_ge_le hδ)).trans_eq (by ring))
  have hre := htwo (hsub_lin Complex.re Complex.continuous_re.measurable
    fun u v ↦ Complex.sub_re u v ▸ Complex.abs_re_le_norm _)
  have him := htwo (hsub_lin Complex.im Complex.continuous_im.measurable
    fun u v ↦ Complex.sub_im u v ▸ Complex.abs_im_le_norm _)
  rw [hexp] at hre him
  exact ((measureReal_mono hincl).trans (measureReal_union_le _ _)).trans (by linarith)

/-! ### Section 3: Scaled quadratic-form column wrappers and leave-one-out measurability -/

/-- Pointwise rewrite of the scaled column quadratic form `col_jᴴ M col_j` as `uᴴ A u` with
`A = n⁻¹ (Tℂ * M * Tℂ)` where `Tℂ = (CFC.sqrt B).map ofReal`. -/
theorem quadForm_colVecC_scaledSqrtMul_eq {p n : ℕ} [Nonempty (Fin n)]
    (B : Matrix (Fin p) (Fin p) ℝ) (y : Fin n → Fin p → ℝ)
    (j : Fin n) (u : Fin p → ℝ) (M : Matrix (Fin p) (Fin p) ℂ) :
    let Tℂ := (CFC.sqrt B).map Complex.ofReal
    let A := ((n : ℂ)⁻¹) • (Tℂ * M * Tℂ)
    star (colVecC (scaledSqrtMul B (matrixOfCols (Function.update y j u))) j) ⬝ᵥ
        (M *ᵥ colVecC (scaledSqrtMul B (matrixOfCols (Function.update y j u))) j) =
      star (fun i ↦ (u i : ℂ)) ⬝ᵥ (A *ᵥ fun i ↦ (u i : ℂ)) := by
  intro Tℂ A
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr ‹_›)
  have hT_H : Tℂᴴ = Tℂ :=
    (Matrix.bbpHerm_map_ofReal (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).1).eq
  have hcol : colVecC (scaledSqrtMul B (matrixOfCols (Function.update y j u))) j =
      (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) • (Tℂ *ᵥ fun i ↦ (u i : ℂ)) := by
    rw [colVecC_scaledSqrtMul_eq]
    simp only [matrixOfCols_apply, Function.update_self, Tℂ, Complex.ofReal_inv]
  rw [hcol]
  set c : ℂ := (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ)
  set v : Fin p → ℂ := fun i ↦ (u i : ℂ)
  have hcc : star c * c = ((n : ℂ)⁻¹) := by
    have hc : c = ((Real.sqrt (n : ℝ) : ℂ)⁻¹) := by simp [c]
    rw [hc, star_inv₀, RCLike.star_def, Complex.conj_ofReal, ← mul_inv,
      ← Complex.ofReal_mul, Real.mul_self_sqrt hn_pos.le, Complex.ofReal_natCast]
  calc star (c • (Tℂ *ᵥ v)) ⬝ᵥ (M *ᵥ (c • (Tℂ *ᵥ v)))
      = (star c • star (Tℂ *ᵥ v)) ⬝ᵥ (c • (M *ᵥ (Tℂ *ᵥ v))) := by
        rw [star_smul, Matrix.mulVec_smul]
    _ = (star c * c) * (star (Tℂ *ᵥ v) ⬝ᵥ (M *ᵥ (Tℂ *ᵥ v))) := by
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
    _ = ((n : ℂ)⁻¹) * (star v ⬝ᵥ ((Tℂ * M * Tℂ) *ᵥ v)) := by
        rw [hcc]
        congr 1
        have hvec : star (Tℂ *ᵥ v) = star v ᵥ* Tℂ := by
          ext k
          simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply, star_sum,
            star_mul', mul_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          have hlk : star (Tℂ k l) = Tℂ l k := congrFun (congrFun hT_H l) k
          rw [hlk, mul_comm]
        calc star (Tℂ *ᵥ v) ⬝ᵥ (M *ᵥ (Tℂ *ᵥ v))
            = (star v ᵥ* Tℂ) ⬝ᵥ (M *ᵥ (Tℂ *ᵥ v)) := by rw [hvec]
          _ = star v ⬝ᵥ (Tℂ *ᵥ (M *ᵥ (Tℂ *ᵥ v))) := (Matrix.dotProduct_mulVec _ _ _).symm
          _ = star v ⬝ᵥ ((Tℂ * M * Tℂ) *ᵥ v) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = star v ⬝ᵥ (A *ᵥ v) := by
        dsimp only [A]
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Trace identity `((n : ℂ)⁻¹ • (Tℂ * M * Tℂ)).trace = n⁻¹ * (M * Bℂ).trace`. -/
theorem trace_scaled_conj_eq {p n : ℕ} {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef)
    (M : Matrix (Fin p) (Fin p) ℂ) :
    let Tℂ := (CFC.sqrt B).map Complex.ofReal
    (((n : ℂ)⁻¹) • (Tℂ * M * Tℂ)).trace =
      ((n : ℂ)⁻¹) * (M * B.map Complex.ofReal).trace := by
  intro Tℂ
  have hT_sq : Tℂ * Tℂ = B.map Complex.ofReal := by
    have h1 := CFC.sqrt_mul_sqrt_self B hB.nonneg
    calc Tℂ * Tℂ = (CFC.sqrt B * CFC.sqrt B).map Complex.ofReal := by
          ext i j
          simp only [Tℂ, Matrix.mul_apply, Matrix.map_apply, Complex.ofReal_sum,
            Complex.ofReal_mul]
      _ = B.map Complex.ofReal := by rw [h1]
  rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_cycle, hT_sq, Matrix.trace_mul_comm]

/-- Single-column expectation of the scaled quadratic form equals `n⁻¹ * (M * Bℂ).trace`. -/
theorem integral_quadForm_scaled_eq_trace {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} [Nonempty (Fin n)]
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef) {M4 B_ent : ℝ}
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} (hZ : IsStandardizedFourthMomentMatrix Z P M4)
    (hZ_bdd : ∀ ω i j, |Z ω i j| ≤ B_ent) (y : Fin n → Fin p → ℝ) (j : Fin n)
    (M : Matrix (Fin p) (Fin p) ℂ) :
    ∫ u, star (colVecC (scaledSqrtMul B (matrixOfCols (Function.update y j u))) j) ⬝ᵥ
        (M *ᵥ colVecC (scaledSqrtMul B (matrixOfCols (Function.update y j u))) j)
      ∂(P.map (fun ω i ↦ Z ω i j)) = ((n : ℂ)⁻¹) * (M * B.map Complex.ofReal).trace := by
  simp_rw [quadForm_colVecC_scaledSqrtMul_eq B y j _ M]
  rw [integral_quadForm_col_eq_trace hZ hZ_bdd j, trace_scaled_conj_eq hB M]

/-- Single-column `2^(k_q + 1)`-th centered moment bound for the scaled quadratic form. -/
theorem integral_norm_quadForm_scaled_sub_trace_pow_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p n : ℕ} [Nonempty (Fin n)]
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef) {M4 B_ent : ℝ}
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} (hZ : IsStandardizedFourthMomentMatrix Z P M4)
    (hZ_bdd : ∀ ω i j, |Z ω i j| ≤ B_ent) (hB1 : 1 ≤ B_ent) (hM4 : 1 ≤ M4)
    (y : Fin n → Fin p → ℝ) (j : Fin n) (k_q : ℕ) (M : Matrix (Fin p) (Fin p) ℂ) :
    let q := 2 ^ (k_q + 1)
    let Tℂ := (CFC.sqrt B).map Complex.ofReal
    let A := ((n : ℂ)⁻¹) • (Tℂ * M * Tℂ)
    ∫ u, ‖star (colVecC (scaledSqrtMul B (matrixOfCols (Function.update y j u))) j) ⬝ᵥ
          (M *ᵥ colVecC (scaledSqrtMul B (matrixOfCols (Function.update y j u))) j) -
        ((n : ℂ)⁻¹) * (M * B.map Complex.ofReal).trace‖ ^ q
      ∂(P.map (fun ω i ↦ Z ω i j)) ≤
      (2 : ℝ) ^ (2 ^ k_q) * quadMomentConst k_q * M4 ^ (2 ^ k_q) *
        (Matrix.frobeniusSqC A ^ (2 ^ k_q) +
          B_ent ^ (2 * q - 4) * ‖A‖ ^ (q - 2) * Matrix.frobeniusSqC A) := by
  intro q Tℂ A
  simp_rw [quadForm_colVecC_scaledSqrtMul_eq B y j _ M, ← trace_scaled_conj_eq hB M]
  exact integral_norm_quadForm_col_sub_trace_pow_two_pow_le hZ hZ_bdd hB1 hM4 j k_q A

/-- Frobenius and operator-norm bounds for `A = n⁻¹ (Tℂ * M * Tℂ)`. -/
theorem norm_and_frobeniusSqC_scaled_conj_le {p n : ℕ} [Nonempty (Fin n)]
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef) {U : ℝ} (hB_U : ‖B‖ ≤ U)
    (M : Matrix (Fin p) (Fin p) ℂ) :
    let Tℂ := (CFC.sqrt B).map Complex.ofReal
    let A := ((n : ℂ)⁻¹) • (Tℂ * M * Tℂ)
    ‖A‖ ≤ U * ‖M‖ / (n : ℝ) ∧
      Matrix.frobeniusSqC A ≤ U ^ 2 * Matrix.frobeniusSqC M / (n : ℝ) ^ 2 := by
  intro Tℂ A
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr ‹_›)
  have hT_norm : ‖Tℂ‖ = Real.sqrt ‖B‖ := by
    rw [l2_opNorm_map_ofReal_eq, l2_opNorm_cfc_sqrt_eq hB]
  have hT_sq : ‖Tℂ‖ ^ 2 = ‖B‖ := by rw [hT_norm, Real.sq_sqrt (norm_nonneg B)]
  have hU_nn : 0 ≤ U := (norm_nonneg B).trans hB_U
  constructor
  · dsimp only [A]
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hmul : ‖Tℂ * M * Tℂ‖ ≤ ‖B‖ * ‖M‖ := by
      calc ‖Tℂ * M * Tℂ‖ ≤ ‖Tℂ * M‖ * ‖Tℂ‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖Tℂ‖ * ‖M‖) * ‖Tℂ‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ = ‖Tℂ‖ ^ 2 * ‖M‖ := by ring
        _ = ‖B‖ * ‖M‖ := by rw [hT_sq]
    calc (n : ℝ)⁻¹ * ‖Tℂ * M * Tℂ‖ ≤ (n : ℝ)⁻¹ * (U * ‖M‖) :=
          mul_le_mul_of_nonneg_left (hmul.trans (mul_le_mul_of_nonneg_right hB_U (norm_nonneg M)))
            (by positivity)
      _ = U * ‖M‖ / (n : ℝ) := by ring
  · dsimp only [A]
    rw [frobeniusSqC_smul, norm_inv, Complex.norm_natCast]
    have hf : Matrix.frobeniusSqC (Tℂ * M * Tℂ) ≤ ‖B‖ ^ 2 * Matrix.frobeniusSqC M := by
      calc Matrix.frobeniusSqC (Tℂ * M * Tℂ)
          ≤ ‖Tℂ‖ ^ 2 * Matrix.frobeniusSqC (Tℂ * M) := frobeniusSqC_mul_le_right _ _
        _ ≤ ‖Tℂ‖ ^ 2 * (‖Tℂ‖ ^ 2 * Matrix.frobeniusSqC M) :=
            mul_le_mul_of_nonneg_left (frobeniusSqC_mul_le_left _ _) (sq_nonneg _)
        _ = ‖B‖ ^ 2 * Matrix.frobeniusSqC M := by rw [hT_sq]; ring
    calc ((n : ℝ)⁻¹) ^ 2 * Matrix.frobeniusSqC (Tℂ * M * Tℂ)
        ≤ ((n : ℝ)⁻¹) ^ 2 * (U ^ 2 * Matrix.frobeniusSqC M) := by
          refine mul_le_mul_of_nonneg_left (hf.trans ?_) (sq_nonneg _)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg B) hB_U 2)
            (Matrix.frobeniusSqC_nonneg M)
      _ = U ^ 2 * Matrix.frobeniusSqC M / (n : ℝ) ^ 2 := by rw [inv_pow, div_eq_mul_inv]; ring

/-- Measurability of the leave-one-out eigenvalue count on column space (for `0 < a`). -/
theorem measurable_eigCountGt_zeroCol_anisotropic {p n : ℕ} [Nonempty (Fin n)]
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef) (j : Fin n) {a : ℝ} (ha : 0 < a) :
    Measurable (fun Y : Fin n → Fin p → ℝ ↦
      (eigCountGt (Matrix.isHermitian_anisotropicSampleCovariance B
        (matrixOfCols (Function.update Y j 0))) a : ℝ)) := by
  have hrew : (fun Y : Fin n → Fin p → ℝ ↦
        (eigCountGt (Matrix.isHermitian_anisotropicSampleCovariance B
          (matrixOfCols (Function.update Y j 0))) a : ℝ)) =
      (fun Y : Fin n → Fin p → ℝ ↦
        (eigCountGt (Matrix.isHermitian_companionSampleCovariance hB
          (matrixOfCols Y)) a : ℝ)) ∘ (fun Y ↦ Function.update Y j 0) := by
    ext Y
    simp only [Function.comp_apply]
    exact congrArg Nat.cast (eigCountGt_anisotropicSampleCovariance_eq_companion hB
      (matrixOfCols (Function.update Y j 0)) ha)
  rw [hrew]
  refine (measurable_eigCountGt_companion_matrixOfCols hB a).comp ?_
  rw [measurable_pi_iff]
  intro l
  by_cases hlj : l = j
  · subst hlj; simp [measurable_const]
  · simpa [Function.update_of_ne hlj] using measurable_pi_apply l

/-! ### Section 4: Stage-2 good-event probability, Frobenius, and leave-one-out moment bounds -/

/-- Convexity power inequality `(a + b) ^ k ≤ 2 ^ (k - 1) * (a ^ k + b ^ k)` for `a, b ≥ 0`
and `k ≥ 1`. -/
theorem add_pow_le_two_pow_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {k : ℕ} (hk : 1 ≤ k) :
    (a + b) ^ k ≤ (2 : ℝ) ^ (k - 1) * (a ^ k + b ^ k) := by
  have hconv := (convexOn_pow k).2 ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hrew : (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 := by ring
  rw [hrew, div_pow] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
  have h2 : (2 : ℝ) ^ k * (1 / 2 : ℝ) = (2 : ℝ) ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  have hdiv : (2 : ℝ) ^ k * ((a + b) ^ k / (2 : ℝ) ^ k) = (a + b) ^ k := by field_simp
  calc (a + b) ^ k = (2 : ℝ) ^ k * ((a + b) ^ k / (2 : ℝ) ^ k) := hdiv.symm
    _ ≤ (2 : ℝ) ^ k * ((1 / 2 : ℝ) * a ^ k + (1 / 2 : ℝ) * b ^ k) := hmul
    _ = ((2 : ℝ) ^ k * (1 / 2 : ℝ)) * (a ^ k + b ^ k) := by ring
    _ = (2 : ℝ) ^ (k - 1) * (a ^ k + b ^ k) := by rw [h2]

/-- Auxiliary elementary bound: for `x ≥ 0` and `A > 0`, `x ^ 2 ≤ A + x ^ 32 / A ^ 15`. -/
theorem sq_le_add_pow32_div {x A : ℝ} (hx : 0 ≤ x) (hA : 0 < A) :
    x ^ 2 ≤ A + x ^ 32 / A ^ 15 := by
  by_cases hle : x ^ 2 ≤ A
  · linarith [div_nonneg (pow_nonneg hx 32) (pow_nonneg hA.le 15)]
  · push Not at hle
    have hge1 : 1 ≤ x ^ 2 / A := (one_le_div hA).mpr hle.le
    have hpow : x ^ 2 / A ≤ (x ^ 2 / A) ^ 16 := le_self_pow₀ hge1 (by norm_num)
    have hmul : x ^ 2 ≤ A * (x ^ 2 / A) ^ 16 := by
      have := mul_le_mul_of_nonneg_left hpow hA.le
      rwa [mul_div_cancel₀ _ hA.ne'] at this
    have heq : A * (x ^ 2 / A) ^ 16 = x ^ 32 / A ^ 15 := by
      rw [div_pow, ← pow_mul]
      field_simp [hA.ne']
    linarith [hmul, heq]

/-- Measurability of replacing column `j` in a column tuple. -/
theorem measurable_update_col {p n : ℕ} (y : Fin n → Fin p → ℝ) (j : Fin n) :
    Measurable (fun u : Fin p → ℝ ↦ Function.update y j u) := by
  rw [measurable_pi_iff]; intro l
  by_cases hlj : l = j
  · subst hlj; simp only [Function.update_self]; exact measurable_id
  · simp [Function.update_of_ne hlj, measurable_const]

/-- Almost everywhere under the pushforward of column `j`, all entries satisfy `|u i| ≤ B_ent`. -/
theorem ae_forall_abs_le_map_col {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p n : ℕ} {M4 B_ent : ℝ}
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} (hZ : IsStandardizedFourthMomentMatrix Z P M4)
    (hZ_bdd : ∀ ω i j, |Z ω i j| ≤ B_ent) (j : Fin n) :
    ∀ᵐ u ∂(P.map (fun ω i ↦ Z ω i j)), ∀ i, |u i| ≤ B_ent := by
  have hmeas_s : MeasurableSet {u : Fin p → ℝ | ∀ i, |u i| ≤ B_ent} := by
    have : {u : Fin p → ℝ | ∀ i, |u i| ≤ B_ent} = ⋂ i : Fin p, {u | |u i| ≤ B_ent} := by
      ext u; simp
    rw [this]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply i)) measurable_const
  rw [ae_iff]
  have hcompl : {u : Fin p → ℝ | ¬∀ i, |u i| ≤ B_ent} =
      {u : Fin p → ℝ | ∀ i, |u i| ≤ B_ent}ᶜ := rfl
  have hcol_meas := aemeasurable_cols_of_entries hZ.aemeasurable_entry j
  rw [hcompl, Measure.map_apply_of_aemeasurable hcol_meas hmeas_s.compl]
  have hemp : (fun ω i ↦ Z ω i j) ⁻¹' {u : Fin p → ℝ | ∀ i, |u i| ≤ B_ent}ᶜ = ∅ := by
    ext ω; simp [hZ_bdd]
  rw [hemp, measure_empty]

/-- Measurability of the scaled column quadratic form `u ↦ col_j(u)ᴴ M col_j(u)`. -/
theorem measurable_quadForm_scaled {p n : ℕ} [Nonempty (Fin n)]
    (B : Matrix (Fin p) (Fin p) ℝ)
    (y : Fin n → Fin p → ℝ) (j : Fin n) (M : Matrix (Fin p) (Fin p) ℂ) :
    Measurable (fun u : Fin p → ℝ ↦
      star (colVecC (scaledSqrtMul B (matrixOfCols (Function.update y j u))) j) ⬝ᵥ
        (M *ᵥ colVecC (scaledSqrtMul B (matrixOfCols (Function.update y j u))) j)) := by
  set A : Matrix (Fin p) (Fin p) ℂ :=
    ((n : ℂ)⁻¹) • ((CFC.sqrt B).map Complex.ofReal * M * (CFC.sqrt B).map Complex.ofReal)
  have hrew : (fun u : Fin p → ℝ ↦
      star (colVecC (scaledSqrtMul B (matrixOfCols (Function.update y j u))) j) ⬝ᵥ
        (M *ᵥ colVecC (scaledSqrtMul B (matrixOfCols (Function.update y j u))) j)) =
      fun u ↦ star (fun i ↦ (u i : ℂ)) ⬝ᵥ (A *ᵥ fun i ↦ (u i : ℂ)) := by
    ext u; exact quadForm_colVecC_scaledSqrtMul_eq B y j u M
  rw [hrew]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
  exact Finset.measurable_sum _ fun i _ ↦
    (Complex.measurable_ofReal.comp (measurable_pi_apply i)).mul
      (Finset.measurable_sum _ fun l _ ↦
        measurable_const.mul (Complex.measurable_ofReal.comp (measurable_pi_apply l)))

/-- Integrability of any power of `‖col_j(u)ᴴ M col_j(u) - n⁻¹ tr(M Bℂ)‖` under the column law. -/
theorem integrable_norm_quadForm_scaled_sub_trace_pow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p n : ℕ} [Nonempty (Fin n)]
    (B : Matrix (Fin p) (Fin p) ℝ) {M4 B_ent : ℝ}
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} (hZ : IsStandardizedFourthMomentMatrix Z P M4)
    (hZ_bdd : ∀ ω i j, |Z ω i j| ≤ B_ent) (y : Fin n → Fin p → ℝ) (j : Fin n)
    (M : Matrix (Fin p) (Fin p) ℂ) (r : ℕ) :
    Integrable (fun u : Fin p → ℝ ↦
      ‖star (colVecC (scaledSqrtMul B (matrixOfCols (Function.update y j u))) j) ⬝ᵥ
          (M *ᵥ colVecC (scaledSqrtMul B (matrixOfCols (Function.update y j u))) j) -
        ((n : ℂ)⁻¹) * (M * B.map Complex.ofReal).trace‖ ^ r)
      (P.map (fun ω i ↦ Z ω i j)) := by
  set A : Matrix (Fin p) (Fin p) ℂ :=
    ((n : ℂ)⁻¹) • ((CFC.sqrt B).map Complex.ofReal * M * (CFC.sqrt B).map Complex.ofReal)
  have hcol_bdd := ae_forall_abs_le_map_col hZ hZ_bdd j
  have hmeas := ((measurable_quadForm_scaled B y j M).sub
    (measurable_const (a := ((n : ℂ)⁻¹) * (M * B.map Complex.ofReal).trace))).norm.pow_const r
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    ((‖A‖ * ((p : ℝ) * B_ent ^ 2) + ‖((n : ℂ)⁻¹) * (M * B.map Complex.ofReal).trace‖) ^ r)
    (hcol_bdd.mono fun u hu ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add ?_ le_rfl)) r
  rw [quadForm_colVecC_scaledSqrtMul_eq B y j u M]
  refine (norm_quadForm_le_l2_opNorm_mul_sum_sq A _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg A))
  calc ∑ i : Fin p, ‖(u i : ℂ)‖ ^ 2
      ≤ ∑ _i : Fin p, B_ent ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hu i) 2
    _ = (p : ℝ) * B_ent ^ 2 := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Frobenius and `tD2` bounds on the Stage-1 eigenvalue-count event `good1 j`. -/
theorem stage2_frobenius_on_good1 {p n : ℕ} [Nonempty (Fin n)]
    {B : Matrix (Fin p) (Fin p) ℝ} {z : ℂ} (hz : 0 < z.im)
    {U a₁ δ_gap N₁ : ℝ} (hB_U : ‖B‖ ≤ U) (hδ : 0 < δ_gap) (hre : a₁ + δ_gap ≤ z.re)
    (j : Fin n) (Y : Fin n → Fin p → ℝ)
    (hY : (eigCountGt (Matrix.isHermitian_anisotropicSampleCovariance B
      (matrixOfCols (Function.update Y j 0))) a₁ : ℝ) ≤ N₁) :
    let D0 := gramRes (zeroCol (scaledSqrtMul B (matrixOfCols Y)) j) z
    let F1_bd : ℝ := (p : ℝ) / δ_gap ^ 2 + N₁ / z.im ^ 2
    let F2_bd : ℝ := (p : ℝ) / δ_gap ^ 4 + N₁ / z.im ^ 4
    Matrix.frobeniusSqC D0 ≤ F1_bd ∧
      Matrix.frobeniusSqC (D0 * D0) ≤ F2_bd ∧
      ‖((n : ℂ)⁻¹) * (D0 * D0 * B.map Complex.ofReal).trace‖ ≤ U * (F1_bd / (n : ℝ)) := by
  intro D0 F1_bd F2_bd
  have hU_nn : 0 ≤ U := (norm_nonneg B).trans hB_U
  set Ymat := scaledSqrtMul B (matrixOfCols Y)
  have hprod_eq : zeroCol Ymat j * (zeroCol Ymat j)ᵀ =
      Matrix.anisotropicSampleCovariance B (matrixOfCols (Function.update Y j 0)) := by
    dsimp only [Ymat]
    rw [zeroCol_scaledSqrtMul_eq, scaledSqrtMul_mul_transpose_eq B]
  have hS : (zeroCol Ymat j * (zeroCol Ymat j)ᵀ).IsHermitian := by
    rw [hprod_eq]; exact Matrix.isHermitian_anisotropicSampleCovariance B _
  have hcnt : (eigCountGt hS a₁ : ℝ) ≤ N₁ := by
    have hsame : eigCountGt hS a₁ =
        eigCountGt (Matrix.isHermitian_anisotropicSampleCovariance B
          (matrixOfCols (Function.update Y j 0))) a₁ := by
      simp only [eigCountGt_def]; congr 1; ext i; simp [hprod_eq]
    rw [hsame]; exact hY
  have hf1 : Matrix.frobeniusSqC D0 ≤ F1_bd :=
    frobeniusSqC_gramRes_zeroCol_le_of_eigCountGt Ymat j hδ hz hre hS hcnt
  have hf2 : Matrix.frobeniusSqC (D0 * D0) ≤ F2_bd :=
    frobeniusSqC_gramRes_zeroCol_sq_le_of_eigCountGt Ymat j hδ hz hre hS hcnt
  have ht2 : ‖((n : ℂ)⁻¹) * (D0 * D0 * B.map Complex.ofReal).trace‖ ≤ U * (F1_bd / (n : ℝ)) := by
    set Bℂ := B.map Complex.ofReal
    rw [norm_mul, norm_inv, Complex.norm_natCast, Matrix.mul_assoc]
    have htr_le : ‖(D0 * (D0 * Bℂ)).trace‖ ≤ U * F1_bd := by
      calc ‖(D0 * (D0 * Bℂ)).trace‖
          ≤ Real.sqrt (Matrix.frobeniusSqC D0) * Real.sqrt (Matrix.frobeniusSqC (D0 * Bℂ)) :=
            norm_trace_mul_le_sqrt_frobeniusSqC _ _
        _ ≤ Real.sqrt (Matrix.frobeniusSqC D0) *
              Real.sqrt (‖Bℂ‖ ^ 2 * Matrix.frobeniusSqC D0) := by
            gcongr; exact frobeniusSqC_mul_le_right _ _
        _ = ‖Bℂ‖ * Matrix.frobeniusSqC D0 := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
            calc Real.sqrt (Matrix.frobeniusSqC D0) * (‖Bℂ‖ * Real.sqrt (Matrix.frobeniusSqC D0))
                = ‖Bℂ‖ * (Real.sqrt (Matrix.frobeniusSqC D0) *
                    Real.sqrt (Matrix.frobeniusSqC D0)) := by ring
              _ = ‖Bℂ‖ * Matrix.frobeniusSqC D0 := by
                  rw [Real.mul_self_sqrt (Matrix.frobeniusSqC_nonneg _)]
        _ ≤ U * F1_bd := by
            rw [l2_opNorm_map_ofReal_eq B]
            exact mul_le_mul hB_U hf1 (Matrix.frobeniusSqC_nonneg _) hU_nn
    calc (n : ℝ)⁻¹ * ‖(D0 * (D0 * Bℂ)).trace‖
        ≤ (n : ℝ)⁻¹ * (U * F1_bd) := mul_le_mul_of_nonneg_left htr_le (by positivity)
      _ = U * (F1_bd / (n : ℝ)) := by ring
  exact ⟨hf1, hf2, ht2⟩

/-- Probability bound on the complement of the Stage-2 leave-one-out good event
`good1 j ∩ good2 j` under the product column law `Measure.pi μ`. -/
theorem stage2_bad_col_prob_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} [Nonempty (Fin n)]
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef) {M4 : ℝ}
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} (hZ : IsStandardizedFourthMomentMatrix Z P M4)
    {z : ℂ} (hz : 0 < z.im) {U a₁ N₁ p₁ gap_β : ℝ}
    (hB_U : ‖B‖ ≤ U) (ha₁ : 0 < a₁) (hp₁_nn : 0 ≤ p₁) (hgap : 0 < gap_β)
    (hStage1 : P {ω | N₁ < (eigCountGt
        (Matrix.isHermitian_anisotropicSampleCovariance B (Z ω)) a₁ : ℝ)} ≤
      ENNReal.ofReal p₁)
    (hmean_tD : 2 * gap_β ≤
      ‖1 + ((n : ℂ)⁻¹) *
        ∫ ω, (gramRes (scaledSqrtMul B (Z ω)) z * B.map Complex.ofReal).trace ∂P‖)
    (hstep_tD : U / ((n : ℝ) * z.im) ≤ gap_β / 2) (j : Fin n) :
    let μ : Fin n → Measure (Fin p → ℝ) := fun l ↦ P.map (fun ω i ↦ Z ω i l)
    let good : Set (Fin n → Fin p → ℝ) :=
      {Y | (eigCountGt (Matrix.isHermitian_anisotropicSampleCovariance B
          (matrixOfCols (Function.update Y j 0))) a₁ : ℝ) ≤ N₁} ∩
      {Y | gap_β ≤ ‖1 + ((n : ℂ)⁻¹) *
        (gramRes (zeroCol (scaledSqrtMul B (matrixOfCols Y)) j) z *
          B.map Complex.ofReal).trace‖}
    (Measure.pi μ).real goodᶜ ≤
      p₁ + 4 * Real.exp (-(n : ℝ) * z.im ^ 2 * (gap_β / 2) ^ 2 / (4 * (U + 1) ^ 2)) := by
  intro μ good
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr ‹_›)
  have hU_nn : 0 ≤ U := (norm_nonneg B).trans hB_U
  set Bℂ : Matrix (Fin p) (Fin p) ℂ := B.map Complex.ofReal
  let Ycols : Fin n → Ω → Fin p → ℝ := fun l ω i ↦ Z ω i l
  have hY_meas : ∀ l, AEMeasurable (Ycols l) P :=
    aemeasurable_cols_of_entries hZ.aemeasurable_entry
  have hY_indep : iIndepFun Ycols P :=
    iIndepFun_cols_of_iIndepFun_entries hZ.aemeasurable_entry hZ.iIndepFun
  have hmap : P.map (fun ω l ↦ Ycols l ω) = Measure.pi μ := hY_indep.map_fun_eq_pi_map hY_meas
  let good1 : Set (Fin n → Fin p → ℝ) :=
    {Y | (eigCountGt (Matrix.isHermitian_anisotropicSampleCovariance B
      (matrixOfCols (Function.update Y j 0))) a₁ : ℝ) ≤ N₁}
  let good2 : Set (Fin n → Fin p → ℝ) :=
    {Y | gap_β ≤ ‖1 + ((n : ℂ)⁻¹) *
      (gramRes (zeroCol (scaledSqrtMul B (matrixOfCols Y)) j) z * Bℂ).trace‖}
  have hgood1_meas : MeasurableSet good1 :=
    measurableSet_le (measurable_eigCountGt_zeroCol_anisotropic hB j ha₁) measurable_const
  have hgood2_meas : MeasurableSet good2 := by
    have ht : Measurable (fun Y : Fin n → Fin p → ℝ ↦
        ((n : ℂ)⁻¹) * (gramRes (zeroCol (scaledSqrtMul B (matrixOfCols Y)) j) z * Bℂ).trace) := by
      have hmat : Measurable (fun Y ↦ gramRes (zeroCol (scaledSqrtMul B (matrixOfCols Y)) j) z *
          Bℂ) := (measurable_gramRes_zeroCol_matrixOfCols B j z).mul measurable_const
      exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        (measurable_pi_apply i).comp ((measurable_pi_apply i).comp hmat))
    exact measurableSet_le measurable_const (measurable_const.add ht).norm
  have h1 : (Measure.pi μ).real good1ᶜ ≤ p₁ := by
    have hsub : (fun ω l ↦ Ycols l ω) ⁻¹' good1ᶜ ⊆
        {ω | N₁ < (eigCountGt
          (Matrix.isHermitian_anisotropicSampleCovariance B (Z ω)) a₁ : ℝ)} := by
      intro ω hω
      simp only [Set.mem_preimage, Set.mem_compl_iff, good1, Set.mem_ofPred_eq, not_le] at hω ⊢
      have hY_eq : matrixOfCols (fun l ↦ Ycols l ω) = Z ω := matrixOfCols_cols (Z ω)
      have h0_eq : zeroCol (scaledSqrtMul B (Z ω)) j * (zeroCol (scaledSqrtMul B (Z ω)) j)ᵀ =
          Matrix.anisotropicSampleCovariance B
            (matrixOfCols (Function.update (fun l ↦ Ycols l ω) j 0)) := by
        rw [← hY_eq, zeroCol_scaledSqrtMul_eq, scaledSqrtMul_mul_transpose_eq B]
      have hS_eq : scaledSqrtMul B (Z ω) * (scaledSqrtMul B (Z ω))ᵀ =
          Matrix.anisotropicSampleCovariance B (Z ω) := scaledSqrtMul_mul_transpose_eq B (Z ω)
      have hS0 : (zeroCol (scaledSqrtMul B (Z ω)) j *
          (zeroCol (scaledSqrtMul B (Z ω)) j)ᵀ).IsHermitian := by
        rw [h0_eq]; exact Matrix.isHermitian_anisotropicSampleCovariance B _
      have hS : (scaledSqrtMul B (Z ω) * (scaledSqrtMul B (Z ω))ᵀ).IsHermitian := by
        rw [hS_eq]; exact Matrix.isHermitian_anisotropicSampleCovariance B _
      have hle := eigCountGt_zeroCol_le (scaledSqrtMul B (Z ω)) j a₁ hS0 hS
      have hsame0 : eigCountGt hS0 a₁ =
          eigCountGt (Matrix.isHermitian_anisotropicSampleCovariance B
            (matrixOfCols (Function.update (fun l ↦ Ycols l ω) j 0))) a₁ := by
        simp only [eigCountGt_def]; congr 1; ext i; simp [h0_eq]
      have hsame : eigCountGt hS a₁ =
          eigCountGt (Matrix.isHermitian_anisotropicSampleCovariance B (Z ω)) a₁ := by
        simp only [eigCountGt_def]; congr 1; ext i; simp [hS_eq]
      rw [hsame0, hsame] at hle
      exact lt_of_lt_of_le hω (Nat.cast_le.mpr hle)
    have hmap_eq : (Measure.pi μ) good1ᶜ = P ((fun ω l ↦ Ycols l ω) ⁻¹' good1ᶜ) := by
      rw [← hmap, Measure.map_apply_of_aemeasurable (aemeasurable_pi_iff.2 hY_meas)
        hgood1_meas.compl]
    have hle_enn : (Measure.pi μ) good1ᶜ ≤ ENNReal.ofReal p₁ :=
      hmap_eq.le.trans ((measure_mono hsub).trans hStage1)
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
    rwa [ENNReal.toReal_ofReal hp₁_nn] at hreal
  have h2 : (Measure.pi μ).real good2ᶜ ≤
      4 * Real.exp (-(n : ℝ) * z.im ^ 2 * (gap_β / 2) ^ 2 / (4 * (U + 1) ^ 2)) := by
    let tDω : Ω → ℂ := fun ω ↦ ((n : ℂ)⁻¹) * (gramRes (scaledSqrtMul B (Z ω)) z * Bℂ).trace
    have hsub : (fun ω l ↦ Ycols l ω) ⁻¹' good2ᶜ ⊆
        {ω | gap_β / 2 ≤ ‖tDω ω - ∫ ω', tDω ω' ∂P‖} := by
      intro ω hω
      simp only [Set.mem_preimage, Set.mem_compl_iff, good2, Set.mem_ofPred_eq, not_le] at hω ⊢
      set tDjω := ((n : ℂ)⁻¹) *
        (gramRes (zeroCol (scaledSqrtMul B (matrixOfCols (fun l ↦ Ycols l ω))) j) z * Bℂ).trace
      have htD_diff : ‖tDω ω - tDjω‖ ≤ gap_β / 2 := by
        dsimp only [tDω, tDjω]
        rw [matrixOfCols_cols, ← mul_sub, ← Matrix.trace_sub, ← Matrix.sub_mul, norm_mul,
          norm_inv, Complex.norm_natCast]
        have hstep := norm_trace_gramRes_sub_loo_mul_le (scaledSqrtMul B (Z ω)) j hz Bℂ
        rw [l2_opNorm_map_ofReal_eq B] at hstep
        calc (n : ℝ)⁻¹ * ‖((gramRes (scaledSqrtMul B (Z ω)) z -
                gramRes (zeroCol (scaledSqrtMul B (Z ω)) j) z) * Bℂ).trace‖
            ≤ (n : ℝ)⁻¹ * (‖B‖ / z.im) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
          _ ≤ U / ((n : ℝ) * z.im) := by
              rw [inv_mul_eq_div, div_div, mul_comm z.im]
              exact div_le_div_of_nonneg_right hB_U (mul_nonneg hn_pos.le hz.le)
          _ ≤ gap_β / 2 := hstep_tD
      have hmean_eq : ∫ ω', tDω ω' ∂P =
          ((n : ℂ)⁻¹) * ∫ ω', (gramRes (scaledSqrtMul B (Z ω')) z * Bℂ).trace ∂P :=
        integral_const_mul _ _
      rw [← hmean_eq] at hmean_tD
      have htri1 := norm_sub_norm_le (1 + ∫ ω', tDω ω' ∂P) (-(tDjω - ∫ ω', tDω ω' ∂P))
      have heq1 : 1 + ∫ ω', tDω ω' ∂P - -(tDjω - ∫ ω', tDω ω' ∂P) = 1 + tDjω := by ring
      rw [heq1, norm_neg] at htri1
      have htri2 : ‖tDjω - ∫ ω', tDω ω' ∂P‖ ≤ ‖tDω ω - tDjω‖ + ‖tDω ω - ∫ ω', tDω ω' ∂P‖ := by
        have : tDjω - ∫ ω', tDω ω' ∂P = -(tDω ω - tDjω) + (tDω ω - ∫ ω', tDω ω' ∂P) := by ring
        rw [this]; exact (norm_add_le _ _).trans (by rw [norm_neg])
      linarith
    have hmap_eq : (Measure.pi μ).real good2ᶜ = P.real ((fun ω l ↦ Ycols l ω) ⁻¹' good2ᶜ) := by
      rw [Measure.real, Measure.real, ← hmap,
        Measure.map_apply_of_aemeasurable (aemeasurable_pi_iff.2 hY_meas) hgood2_meas.compl]
    rw [hmap_eq]
    refine (measureReal_mono hsub).trans ?_
    have hBℂ_le : ‖Bℂ‖ ≤ U + 1 := by rw [l2_opNorm_map_ofReal_eq B]; linarith
    exact measureReal_norm_trace_gramRes_mul_sub_mean_ge_le hZ.aemeasurable_entry hZ.iIndepFun
      hz Bℂ (by linarith) hBℂ_le (by positivity)
  have hcompl_eq : goodᶜ = good1ᶜ ∪ good2ᶜ := Set.compl_inter _ _
  rw [hcompl_eq]
  exact (measureReal_union_le _ _).trans (add_le_add h1 h2)

/-- Moment bound for `looQuad - tDj` under the `j`-th column law on `good1 j`. -/
theorem stage2_looQuad_moment_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} [Nonempty (Fin n)]
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef) {M4 B_ent : ℝ}
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} (hZ : IsStandardizedFourthMomentMatrix Z P M4)
    (hZ_bdd : ∀ ω i j, |Z ω i j| ≤ B_ent) (hB1 : 1 ≤ B_ent) (hM4 : 1 ≤ M4)
    {z : ℂ} (hz : 0 < z.im) {U F1_bd : ℝ} (hB_U : ‖B‖ ≤ U)
    (y : Fin n → Fin p → ℝ) (j : Fin n)
    (hf1 : Matrix.frobeniusSqC (gramRes (zeroCol (scaledSqrtMul B (matrixOfCols y)) j) z) ≤ F1_bd)
    (k_q : ℕ) :
    let q := 2 ^ (k_q + 1)
    let D0 := gramRes (zeroCol (scaledSqrtMul B (matrixOfCols y)) j) z
    let t1 := ((n : ℂ)⁻¹) * (D0 * B.map Complex.ofReal).trace
    ∫ u : Fin p → ℝ,
      ‖looQuad (scaledSqrtMul B (matrixOfCols (Function.update y j u))) j z - t1‖ ^ q
      ∂(P.map (fun ω i ↦ Z ω i j)) ≤
      (2 : ℝ) ^ (2 ^ k_q) * quadMomentConst k_q * M4 ^ (2 ^ k_q) *
        ((U ^ 2 * F1_bd / (n : ℝ) ^ 2) ^ (2 ^ k_q) +
          B_ent ^ (2 * q - 4) * (U / ((n : ℝ) * z.im)) ^ (q - 2) *
            (U ^ 2 * F1_bd / (n : ℝ) ^ 2)) := by
  intro q D0 t1
  have hU_nn : 0 ≤ U := (norm_nonneg B).trans hB_U
  set Tℂ := (CFC.sqrt B).map Complex.ofReal
  set A1 := ((n : ℂ)⁻¹) • (Tℂ * D0 * Tℂ)
  have hzero_upd (u : Fin p → ℝ) :
      zeroCol (scaledSqrtMul B (matrixOfCols (Function.update y j u))) j =
        zeroCol (scaledSqrtMul B (matrixOfCols y)) j := by
    rw [zeroCol_scaledSqrtMul_eq, zeroCol_scaledSqrtMul_eq, Function.update_idem]
  have hrew : ∀ u, looQuad (scaledSqrtMul B (matrixOfCols (Function.update y j u))) j z =
      star (colVecC (scaledSqrtMul B (matrixOfCols (Function.update y j u))) j) ⬝ᵥ
        (D0 *ᵥ colVecC (scaledSqrtMul B (matrixOfCols (Function.update y j u))) j) := fun u ↦ by
    simp only [looQuad_def, D0, hzero_upd]
  simp_rw [hrew]
  have hA1_norm : ‖A1‖ ≤ U / ((n : ℝ) * z.im) := by
    have h1 := (norm_and_frobeniusSqC_scaled_conj_le (n := n) hB hB_U D0).1
    have hD0 : ‖D0‖ ≤ z.im⁻¹ := by
      simpa [abs_of_pos hz] using
        l2_opNorm_gramRes_le (zeroCol (scaledSqrtMul B (matrixOfCols y)) j) hz.ne'
    calc ‖A1‖ ≤ U * ‖D0‖ / (n : ℝ) := h1
      _ ≤ U * z.im⁻¹ / (n : ℝ) := by gcongr
      _ = U / ((n : ℝ) * z.im) := by rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  have hA1_frob : Matrix.frobeniusSqC A1 ≤ U ^ 2 * F1_bd / (n : ℝ) ^ 2 :=
    (norm_and_frobeniusSqC_scaled_conj_le (n := n) hB hB_U D0).2.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf1 (sq_nonneg U)) (sq_nonneg _))
  refine (integral_norm_quadForm_scaled_sub_trace_pow_le hB hZ hZ_bdd hB1 hM4 y j k_q D0).trans ?_
  have hc_nn : 0 ≤ (2 : ℝ) ^ (2 ^ k_q) * quadMomentConst k_q * M4 ^ (2 ^ k_q) := by
    have hq := (quadMomentConst_pos k_q).le; positivity
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hc_nn
  · exact pow_le_pow_left₀ (Matrix.frobeniusSqC_nonneg A1) hA1_frob _
  · refine mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg A1) hA1_norm _) (by positivity))
      hA1_frob (Matrix.frobeniusSqC_nonneg A1) (by positivity)

/-- Markov bound (128th moment) on `{u | gap_β / 2 < ‖looQuad(update y j u) - t1‖}` on `good1 j`. -/
theorem stage2_bad_u_prob_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} [Nonempty (Fin n)]
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef) {M4 B_ent : ℝ}
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} (hZ : IsStandardizedFourthMomentMatrix Z P M4)
    (hZ_bdd : ∀ ω i j, |Z ω i j| ≤ B_ent) (hB1 : 1 ≤ B_ent) (hM4 : 1 ≤ M4)
    {z : ℂ} (hz : 0 < z.im) {U F1_bd gap_β : ℝ} (hB_U : ‖B‖ ≤ U) (hgap : 0 < gap_β)
    (y : Fin n → Fin p → ℝ) (j : Fin n)
    (hf1 : Matrix.frobeniusSqC (gramRes (zeroCol (scaledSqrtMul B (matrixOfCols y)) j) z) ≤ F1_bd) :
    let D0 := gramRes (zeroCol (scaledSqrtMul B (matrixOfCols y)) j) z
    let t1 := ((n : ℂ)⁻¹) * (D0 * B.map Complex.ofReal).trace
    let q := 2 ^ (6 + 1)
    (P.map (fun ω i ↦ Z ω i j)).real
      {u | gap_β / 2 < ‖looQuad (scaledSqrtMul B (matrixOfCols (Function.update y j u))) j z - t1‖}
      ≤ ((2 : ℝ) ^ (2 ^ 6) * quadMomentConst 6 * M4 ^ (2 ^ 6) *
          ((U ^ 2 * F1_bd / (n : ℝ) ^ 2) ^ (2 ^ 6) +
            B_ent ^ (2 * q - 4) * (U / ((n : ℝ) * z.im)) ^ (q - 2) *
              (U ^ 2 * F1_bd / (n : ℝ) ^ 2))) / (gap_β / 2) ^ 128 := by
  intro D0 t1 q
  set μj := P.map (fun ω i ↦ Z ω i j)
  have hμj_prob : IsProbabilityMeasure μj :=
    ⟨by rw [Measure.map_apply_of_aemeasurable (aemeasurable_cols_of_entries hZ.aemeasurable_entry j)
      MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hzero_upd (u : Fin p → ℝ) :
      zeroCol (scaledSqrtMul B (matrixOfCols (Function.update y j u))) j =
        zeroCol (scaledSqrtMul B (matrixOfCols y)) j := by
    rw [zeroCol_scaledSqrtMul_eq, zeroCol_scaledSqrtMul_eq, Function.update_idem]
  have hrew : ∀ u, looQuad (scaledSqrtMul B (matrixOfCols (Function.update y j u))) j z =
      star (colVecC (scaledSqrtMul B (matrixOfCols (Function.update y j u))) j) ⬝ᵥ
        (D0 *ᵥ colVecC (scaledSqrtMul B (matrixOfCols (Function.update y j u))) j) := fun u ↦ by
    simp only [looQuad_def, D0, hzero_upd]
  let Sbad : Set (Fin p → ℝ) :=
    {u | gap_β / 2 < ‖looQuad (scaledSqrtMul B (matrixOfCols (Function.update y j u))) j z - t1‖}
  have hq1_meas : Measurable (fun u ↦
      looQuad (scaledSqrtMul B (matrixOfCols (Function.update y j u))) j z) := by
    simpa only [← hrew] using measurable_quadForm_scaled B y j D0
  have hSbad_meas : MeasurableSet Sbad :=
    measurableSet_lt measurable_const (hq1_meas.sub measurable_const).norm
  have hq1_int : Integrable (fun u ↦
      ‖looQuad (scaledSqrtMul B (matrixOfCols (Function.update y j u))) j z - t1‖ ^ 128) μj := by
    simpa only [← hrew] using
      integrable_norm_quadForm_scaled_sub_trace_pow B hZ hZ_bdd y j D0 128
  have hpow_pos : 0 < (gap_β / 2) ^ 128 := by positivity
  have hmarkov : (gap_β / 2) ^ 128 * μj.real Sbad ≤
      ∫ u, ‖looQuad (scaledSqrtMul B (matrixOfCols (Function.update y j u))) j z - t1‖ ^ 128
        ∂μj := by
    calc (gap_β / 2) ^ 128 * μj.real Sbad
        = ∫ _u in Sbad, (gap_β / 2) ^ 128 ∂μj := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ u in Sbad,
            ‖looQuad (scaledSqrtMul B (matrixOfCols (Function.update y j u))) j z - t1‖ ^ 128
            ∂μj := by
          refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
            hq1_int.integrableOn hSbad_meas fun u hu ↦ ?_
          exact pow_le_pow_left₀ (by positivity) (le_of_lt hu) 128
      _ ≤ ∫ u, ‖looQuad (scaledSqrtMul B (matrixOfCols (Function.update y j u))) j z - t1‖ ^ 128
            ∂μj :=
          setIntegral_le_integral hq1_int (ae_of_all _ fun _ ↦ pow_nonneg (norm_nonneg _) _)
  exact (le_div_iff₀ hpow_pos).mpr
    (by rw [mul_comm]; exact hmarkov.trans (stage2_looQuad_moment_le hB hZ hZ_bdd hB1 hM4 hz hB_U
      y j hf1 6))

end ProbabilityTheory
