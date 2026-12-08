module

public import PaperLib.LinearAlgebra.Matrix.BlockEigenvalue
public import PaperLib.Probability.SpikedSampleCovariance.EnsembleFoundations
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.Resolvent.RankBound
public import TauCeti.Analysis.Matrix.Resolvent.RankOne
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.LinearAlgebra.Matrix.OfReal

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Deterministic Resolvent Algebra for Anisotropic Sample Covariance Matrices

This module establishes the deterministic linear-algebraic and spectral-operator identities used in
the Silverstein resolvent proof of the anisotropic Marchenko–Pastur law:

1. **Real-to-complex spectral and norm transfer**: complexification `A.map Complex.ofReal`
   preserves Hermitian symmetry, positive semidefiniteness, empirical spectral measures, and does
   not increase Euclidean `L2Operator` norm.
2. **Frobenius–operator norm submultiplicativity**: left and right Euclidean operator-norm bounds
   for squared Frobenius norms of matrix products over `ℂ`.
3. **Positive-semidefinite resolvent positivity and Woodbury identities**: nonnegativity of
   `Im ⟨u, R(z) u⟩`, `Im (z ⟨u, R(z) u⟩)`, and the corresponding weighted traces
   `tr (B * B * R(z))` for Hermitian `B` and PSD `S` when `0 < z.im`; rank-one Woodbury column/row
   identities `R *ᵥ u = d • (R₀ *ᵥ u)` and `star u ᵥ* R = d • (star u ᵥ* R₀)`; and low-rank
   weighted trace perturbation bounds.
4. **Deterministic Silverstein resolvent `Q = (β • A - z • 1)⁻¹`**: invertibility, operator-norm
   bound `‖Q‖ ≤ z.im⁻¹`, and exact normalized-trace identity against the empirical spectral measure
   of `A`.
5. **Anisotropic column-sum representation and Silverstein trace decompositions**: exact column-sum
   decomposition of `(Matrix.anisotropicSampleCovariance A Z).map Complex.ofReal`, companion
   Stieltjes trace identity, and three-term leave-one-column-out decomposition of `tr (R - Q)`.
-/

public section

open MeasureTheory
open scoped Matrix MatrixOrder ComplexOrder

namespace Matrix

/-! ### Complexification of real symmetric and positive-semidefinite matrices -/

section Complexification

variable {q : Type*}

section RealToComplexOpNorm

open scoped Matrix.Norms.L2Operator

/-- Complexification does not increase the Euclidean `L2Operator` norm of a real matrix. -/
theorem l2_opNorm_map_ofReal_le {p : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (A : Matrix p q ℝ) : ‖A.map Complex.ofReal‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  let u : EuclideanSpace ℝ q := WithLp.toLp 2 fun j ↦ (x j).re
  let v : EuclideanSpace ℝ q := WithLp.toLp 2 fun j ↦ (x j).im
  let fC := (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (A.map Complex.ofReal)
  let fR := (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A
  have hx_sq : ‖x‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [u, v, Real.norm_eq_abs, sq_abs]
    ring
  have hAx_sq : ‖fC x‖ ^ 2 = ‖fR u‖ ^ 2 + ‖fR v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hre : (fC x i).re = fR u i := by
      change ((A.map Complex.ofReal *ᵥ x.ofLp) i).re = (A *ᵥ u.ofLp) i
      simp [mulVec, dotProduct, u]
    have him : (fC x i).im = fR v i := by
      change ((A.map Complex.ofReal *ᵥ x.ofLp) i).im = (A *ᵥ v.ofLp) i
      simp [mulVec, dotProduct, v]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  have hu : ‖fR u‖ ≤ ‖A‖ * ‖u‖ := by
    simpa only [fR, ← Matrix.l2_opNorm_def] using fR.le_opNorm u
  have hv : ‖fR v‖ ≤ ‖A‖ * ‖v‖ := by
    simpa only [fR, ← Matrix.l2_opNorm_def] using fR.le_opNorm v
  have hsq : ‖fC x‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 := by
    rw [hAx_sq, mul_pow, hx_sq, mul_add]
    exact add_le_add
      ((sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hu |>.trans_eq (mul_pow _ _ _))
      ((sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hv |>.trans_eq (mul_pow _ _ _))
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

/-- For a square complex matrix `A`, `‖toEuclideanCLM Aᴴ‖ = ‖toEuclideanCLM A‖`. -/
theorem norm_toEuclideanCLM_conjTranspose [Fintype q] [DecidableEq q] (A : Matrix q q ℂ) :
    ‖(Matrix.toEuclideanCLM (n := q) (𝕜 := ℂ)) Aᴴ‖ =
      ‖(Matrix.toEuclideanCLM (n := q) (𝕜 := ℂ)) A‖ := by
  have h (M : Matrix q q ℂ) : ‖(Matrix.toEuclideanCLM (n := q) (𝕜 := ℂ)) M‖ = ‖M‖ := by
    rw [Matrix.l2_opNorm_def]; rfl
  rw [h, h, ← star_eq_conjTranspose, norm_star]

end RealToComplexOpNorm

end Complexification

/-! ### Frobenius–operator norm submultiplicativity -/

section FrobeniusOpNorm

open scoped Matrix.Norms.Frobenius

variable {q : Type*} [Fintype q] [DecidableEq q]

/-- Squared Frobenius norm bound for left multiplication by a complex square matrix in Euclidean
operator norm. -/
theorem frobenius_norm_mul_sq_le_toEuclideanCLM_sq_mul (A B : Matrix q q ℂ) :
    ‖A * B‖ ^ 2 ≤ ‖(Matrix.toEuclideanCLM (n := q) (𝕜 := ℂ)) A‖ ^ 2 * ‖B‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_normSq, frobenius_norm_sq_eq_sum_normSq, Finset.sum_comm,
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j ↦ Complex.normSq (B i j)),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let colB : EuclideanSpace ℂ q := WithLp.toLp 2 fun k ↦ B k j
  have hcol : ∑ i, Complex.normSq ((A * B) i j) =
      ‖(Matrix.toEuclideanCLM (n := q) (𝕜 := ℂ)) A colB‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.normSq_eq_norm_sq]
    rfl
  have hBcol : ∑ k, Complex.normSq (B k j) = ‖colB‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ Complex.normSq_eq_norm_sq _
  rw [hcol, hBcol, ← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2
    (((Matrix.toEuclideanCLM (n := q) (𝕜 := ℂ)) A).le_opNorm colB)

/-- Squared Frobenius norm is invariant under conjugate transpose. -/
theorem frobenius_norm_conjTranspose_sq (A : Matrix q q ℂ) : ‖Aᴴ‖ ^ 2 = ‖A‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_normSq, frobenius_norm_sq_eq_sum_normSq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [conjTranspose_apply, Complex.normSq_conj]

/-- Squared Frobenius norm bound for right multiplication by a complex square matrix in Euclidean
operator norm. -/
theorem frobenius_norm_mul_sq_le_mul_toEuclideanCLM_sq (A B : Matrix q q ℂ) :
    ‖A * B‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖(Matrix.toEuclideanCLM (n := q) (𝕜 := ℂ)) B‖ ^ 2 := by
  calc
    ‖A * B‖ ^ 2 = ‖(A * B)ᴴ‖ ^ 2 := (frobenius_norm_conjTranspose_sq _).symm
    _ = ‖Bᴴ * Aᴴ‖ ^ 2 := by rw [conjTranspose_mul]
    _ ≤ ‖(Matrix.toEuclideanCLM (n := q) (𝕜 := ℂ)) Bᴴ‖ ^ 2 * ‖Aᴴ‖ ^ 2 :=
      frobenius_norm_mul_sq_le_toEuclideanCLM_sq_mul Bᴴ Aᴴ
    _ = ‖A‖ ^ 2 * ‖(Matrix.toEuclideanCLM (n := q) (𝕜 := ℂ)) B‖ ^ 2 := by
      rw [norm_toEuclideanCLM_conjTranspose, frobenius_norm_conjTranspose_sq, mul_comm]

end FrobeniusOpNorm

/-! ### Positive-semidefinite resolvent positivity, Woodbury identities, and rank bounds -/

section ResolventPositivity

variable {q : Type*} [Fintype q] [DecidableEq q]

/-- Spectral expansion of a Hermitian resolvent quadratic form `star u ⬝ᵥ ((S - z • 1)⁻¹ *ᵥ u)`. -/
theorem IsHermitian.star_dotProduct_inv_sub_smul_one_mulVec_eq_sum {S : Matrix q q ℂ}
    (hS : S.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (u : q → ℂ) :
    star u ⬝ᵥ ((S - z • 1)⁻¹ *ᵥ u) =
      ∑ k : q,
        ((‖((hS.eigenvectorUnitary : Matrix q q ℂ)ᴴ *ᵥ u) k‖ ^ 2 : ℝ) : ℂ) *
          ((hS.eigenvalues k : ℂ) - z)⁻¹ := by
  let U : Matrix q q ℂ := hS.eigenvectorUnitary
  let d : q → ℂ := fun k ↦ ((hS.eigenvalues k : ℂ) - z)⁻¹
  let v : q → ℂ := Uᴴ *ᵥ u
  have hR : (S - z • 1)⁻¹ = U * diagonal d * Uᴴ := by
    simpa [U, d, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
      hS.inv_sub_smul_one_eq_conjStarAlgAut_diagonal (hS.notMem_spectrum_of_im_ne_zero hz)
  have hvec : star u ᵥ* U = star v := by
    ext k
    simp only [vecMul, dotProduct, Pi.star_apply, v, mulVec, conjTranspose_apply, star_sum,
      star_mul', star_star]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  calc
    star u ⬝ᵥ ((S - z • 1)⁻¹ *ᵥ u)
        = star u ⬝ᵥ ((U * (diagonal d * Uᴴ)) *ᵥ u) := by rw [hR, Matrix.mul_assoc]
    _ = (star u ᵥ* U) ⬝ᵥ ((diagonal d * Uᴴ) *ᵥ u) := by
          rw [← mulVec_mulVec, dotProduct_mulVec]
    _ = star v ⬝ᵥ (diagonal d *ᵥ v) := by rw [hvec, ← mulVec_mulVec]
    _ = ∑ k : q, ((‖v k‖ ^ 2 : ℝ) : ℂ) * d k := by
          simp only [dotProduct, mulVec_diagonal, Pi.star_apply]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hnorm : star (v k) * v k = ((‖v k‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
          calc
            star (v k) * (d k * v k) = (star (v k) * v k) * d k := by ring
            _ = ((‖v k‖ ^ 2 : ℝ) : ℂ) * d k := by rw [hnorm]

/-- For a real number `r` and `0 < z.im`, `0 ≤ Im ((r - z)⁻¹)`. -/
theorem im_inv_ofReal_sub_nonneg (r : ℝ) {z : ℂ} (hz : 0 < z.im) :
    0 ≤ ((r : ℂ) - z)⁻¹.im := by
  rw [Complex.inv_im, Complex.sub_im, Complex.ofReal_im, zero_sub, neg_neg]
  exact div_nonneg hz.le (Complex.normSq_nonneg _)

/-- For `0 ≤ r` and `0 < z.im`, `0 ≤ Im (z * (r - z)⁻¹)`. -/
theorem im_mul_inv_ofReal_sub_nonneg {r : ℝ} (hr : 0 ≤ r) {z : ℂ} (hz : 0 < z.im) :
    0 ≤ (z * ((r : ℂ) - z)⁻¹).im := by
  rw [Complex.mul_im, Complex.inv_re, Complex.inv_im]
  have heq : z.re * (-((r : ℂ) - z).im / Complex.normSq ((r : ℂ) - z)) +
      z.im * (((r : ℂ) - z).re / Complex.normSq ((r : ℂ) - z)) =
      (r * z.im) / Complex.normSq ((r : ℂ) - z) := by
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [heq]
  exact div_nonneg (mul_nonneg hr hz.le) (Complex.normSq_nonneg _)

/-- For a Hermitian matrix `S` and `0 < z.im`, every resolvent quadratic form has nonnegative
imaginary part. -/
theorem IsHermitian.im_star_dotProduct_inv_sub_smul_one_mulVec_nonneg {S : Matrix q q ℂ}
    (hS : S.IsHermitian) {z : ℂ} (hz : 0 < z.im) (u : q → ℂ) :
    0 ≤ (star u ⬝ᵥ ((S - z • 1)⁻¹ *ᵥ u)).im := by
  rw [hS.star_dotProduct_inv_sub_smul_one_mulVec_eq_sum hz.ne', Complex.im_sum]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  exact mul_nonneg (sq_nonneg _) (im_inv_ofReal_sub_nonneg _ hz)

/-- For a positive-semidefinite matrix `S` and `0 < z.im`, `Im (z * ⟨u, (S - z • 1)⁻¹ u⟩) ≥ 0`. -/
theorem PosSemidef.im_mul_star_dotProduct_inv_sub_smul_one_mulVec_nonneg {S : Matrix q q ℂ}
    (hS : S.PosSemidef) {z : ℂ} (hz : 0 < z.im) (u : q → ℂ) :
    0 ≤ (z * (star u ⬝ᵥ ((S - z • 1)⁻¹ *ᵥ u))).im := by
  rw [hS.isHermitian.star_dotProduct_inv_sub_smul_one_mulVec_eq_sum hz.ne', Finset.mul_sum,
    Complex.im_sum]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [← mul_assoc, mul_comm z, mul_assoc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero]
  exact mul_nonneg (sq_nonneg _) (im_mul_inv_ofReal_sub_nonneg (hS.eigenvalues_nonneg k) hz)

omit [DecidableEq q] in
/-- Express `tr ((B * B) * R)` for Hermitian `B` as a sum of quadratic forms `⟨B_i, R B_i⟩`. -/
theorem trace_mul_self_mul_eq_sum_star_dotProduct {B R : Matrix q q ℂ} (hB : B.IsHermitian) :
    ((B * B) * R).trace = ∑ i : q, star (fun k ↦ B k i) ⬝ᵥ (R *ᵥ fun k ↦ B k i) := by
  have hcyc : ((B * B) * R).trace = (B * R * B).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [hcyc, trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [diag_apply, Matrix.mul_apply, dotProduct, mulVec, Pi.star_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have hBik : B i k = star (B k i) := by
    have := congrFun (congrFun hB.eq i) k
    simpa [conjTranspose_apply] using this.symm
  rw [hBik, mul_assoc]

/-- For Hermitian `B`, Hermitian `S`, and `0 < z.im`, `Im tr ((B * B) * (S - z • 1)⁻¹) ≥ 0`. -/
theorem im_trace_mul_self_inv_sub_smul_one_nonneg {B S : Matrix q q ℂ}
    (hB : B.IsHermitian) (hS : S.IsHermitian) {z : ℂ} (hz : 0 < z.im) :
    0 ≤ (((B * B) * (S - z • 1)⁻¹).trace).im := by
  rw [trace_mul_self_mul_eq_sum_star_dotProduct hB, Complex.im_sum]
  exact Finset.sum_nonneg fun i _ ↦
    hS.im_star_dotProduct_inv_sub_smul_one_mulVec_nonneg hz (fun k ↦ B k i)

/-- For Hermitian `B`, PSD `S`, and `0 < z.im`, `Im (z * tr ((B * B) * (S - z • 1)⁻¹)) ≥ 0`. -/
theorem im_mul_trace_mul_self_inv_sub_smul_one_nonneg {B S : Matrix q q ℂ}
    (hB : B.IsHermitian) (hS : S.PosSemidef) {z : ℂ} (hz : 0 < z.im) :
    0 ≤ (z * ((B * B) * (S - z • 1)⁻¹).trace).im := by
  rw [trace_mul_self_mul_eq_sum_star_dotProduct hB, Finset.mul_sum, Complex.im_sum]
  exact Finset.sum_nonneg fun i _ ↦
    hS.im_mul_star_dotProduct_inv_sub_smul_one_mulVec_nonneg hz (fun k ↦ B k i)

/-- Deterministic Silverstein lower bound on the denominator `1 + c ⟨u, R₀ u⟩` for PSD `S`,
`0 ≤ c`, and `0 < z.im`: `‖(1 + c ⟨u, R₀ u⟩)⁻¹‖ ≤ ‖z‖ / z.im`. -/
theorem PosSemidef.norm_inv_one_add_mul_dotProduct_inv_sub_smul_one_le {S : Matrix q q ℂ}
    (hS : S.PosSemidef) {c : ℝ} (hc : 0 ≤ c) (u : q → ℂ) {z : ℂ} (hz : 0 < z.im) :
    ‖(1 + (c : ℂ) * (star u ⬝ᵥ ((S - z • 1)⁻¹ *ᵥ u)))⁻¹‖ ≤ ‖z‖ / z.im := by
  set den : ℂ := 1 + (c : ℂ) * (star u ⬝ᵥ ((S - z • 1)⁻¹ *ᵥ u))
  have him : z.im ≤ (z * den).im := by
    have hexp : z * den = z + (c : ℂ) * (z * (star u ⬝ᵥ ((S - z • 1)⁻¹ *ᵥ u))) := by
      dsimp only [den]; ring
    rw [hexp, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    have hnn := mul_nonneg hc (hS.im_mul_star_dotProduct_inv_sub_smul_one_mulVec_nonneg hz u)
    linarith
  have hnorm_ge : z.im ≤ ‖z * den‖ :=
    him.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have hden_ne : den ≠ 0 :=
    hS.isHermitian.one_add_mul_dotProduct_inv_sub_smul_one_ne_zero c u hz.ne'
  have hmul : z.im ≤ ‖z‖ * ‖den‖ := by rwa [norm_mul] at hnorm_ge
  have hden_pos : 0 < ‖den‖ := norm_pos_iff.mpr hden_ne
  rw [norm_inv, inv_le_iff_one_le_mul₀' hden_pos, ← mul_div_assoc, one_le_div hz, mul_comm]
  exact hmul

/-- Rank-one Woodbury column identity:
`(S + c u uᴴ - z • 1)⁻¹ *ᵥ u = (1 + c ⟨u, R₀ u⟩)⁻¹ • (R₀ *ᵥ u)`. -/
theorem IsHermitian.inv_add_smul_vecMulVec_sub_smul_one_mulVec {S : Matrix q q ℂ}
    (hS : S.IsHermitian) (c : ℝ) (u : q → ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    (S + (c : ℂ) • vecMulVec u (star u) - z • 1)⁻¹ *ᵥ u =
      (1 + (c : ℂ) * (star u ⬝ᵥ ((S - z • 1)⁻¹ *ᵥ u)))⁻¹ • ((S - z • 1)⁻¹ *ᵥ u) := by
  have hu : (vecMulVec u (star u)).IsHermitian := by
    simp [IsHermitian, conjTranspose_vecMulVec]
  have hS' : (S + (c : ℂ) • vecMulVec u (star u)).IsHermitian :=
    hS.add (hu.smul (by simp [IsSelfAdjoint]))
  have hU₀ : IsUnit (S - z • 1) := hS.isUnit_sub_smul_one_of_im_ne_zero hz
  have hU₁ : IsUnit (S + (c : ℂ) • vecMulVec u (star u) - z • 1) :=
    hS'.isUnit_sub_smul_one_of_im_ne_zero hz
  have hden : 1 + (c : ℂ) * (star u ⬝ᵥ ((S - z • 1)⁻¹ *ᵥ u)) ≠ 0 :=
    hS.one_add_mul_dotProduct_inv_sub_smul_one_ne_zero c u hz
  have hvv (v : q → ℂ) : vecMulVec u (star u) *ᵥ v = (star u ⬝ᵥ v) • u := by
    ext i
    simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hstep : (S + (c : ℂ) • vecMulVec u (star u) - z • 1) *ᵥ ((S - z • 1)⁻¹ *ᵥ u) =
      (1 + (c : ℂ) * (star u ⬝ᵥ ((S - z • 1)⁻¹ *ᵥ u))) • u := by
    rw [add_sub_right_comm, add_mulVec, mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp hU₀), one_mulVec,
      Matrix.smul_mulVec, hvv, smul_smul, add_smul, one_smul]
  have hstep2 : (S - z • 1)⁻¹ *ᵥ u =
      (1 + (c : ℂ) * (star u ⬝ᵥ ((S - z • 1)⁻¹ *ᵥ u))) •
        ((S + (c : ℂ) • vecMulVec u (star u) - z • 1)⁻¹ *ᵥ u) := by
    calc
      (S - z • 1)⁻¹ *ᵥ u
          = ((S + (c : ℂ) • vecMulVec u (star u) - z • 1)⁻¹ *
              (S + (c : ℂ) • vecMulVec u (star u) - z • 1)) *ᵥ ((S - z • 1)⁻¹ *ᵥ u) := by
            rw [nonsing_inv_mul _ (isUnit_iff_isUnit_det _ |>.mp hU₁), one_mulVec]
      _ = (S + (c : ℂ) • vecMulVec u (star u) - z • 1)⁻¹ *ᵥ
            ((S + (c : ℂ) • vecMulVec u (star u) - z • 1) *ᵥ ((S - z • 1)⁻¹ *ᵥ u)) := by
            rw [← mulVec_mulVec]
      _ = (1 + (c : ℂ) * (star u ⬝ᵥ ((S - z • 1)⁻¹ *ᵥ u))) •
            ((S + (c : ℂ) • vecMulVec u (star u) - z • 1)⁻¹ *ᵥ u) := by
            rw [hstep, mulVec_smul]
  conv_rhs => arg 2; rw [hstep2]
  rw [smul_smul, inv_mul_cancel₀ hden, one_smul]

/-- Rank-one Woodbury row identity:
`star u ᵥ* (S + c u uᴴ - z • 1)⁻¹ = (1 + c ⟨u, R₀ u⟩)⁻¹ • (star u ᵥ* R₀)`. -/
theorem IsHermitian.vecMul_inv_add_smul_vecMulVec_sub_smul_one {S : Matrix q q ℂ}
    (hS : S.IsHermitian) (c : ℝ) (u : q → ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    star u ᵥ* (S + (c : ℂ) • vecMulVec u (star u) - z • 1)⁻¹ =
      (1 + (c : ℂ) * (star u ⬝ᵥ ((S - z • 1)⁻¹ *ᵥ u)))⁻¹ • (star u ᵥ* (S - z • 1)⁻¹) := by
  have hu : (vecMulVec u (star u)).IsHermitian := by
    simp [IsHermitian, conjTranspose_vecMulVec]
  have hS' : (S + (c : ℂ) • vecMulVec u (star u)).IsHermitian :=
    hS.add (hu.smul (by simp [IsSelfAdjoint]))
  have hU₀ : IsUnit (S - z • 1) := hS.isUnit_sub_smul_one_of_im_ne_zero hz
  have hU₁ : IsUnit (S + (c : ℂ) • vecMulVec u (star u) - z • 1) :=
    hS'.isUnit_sub_smul_one_of_im_ne_zero hz
  have hden : 1 + (c : ℂ) * (star u ⬝ᵥ ((S - z • 1)⁻¹ *ᵥ u)) ≠ 0 :=
    hS.one_add_mul_dotProduct_inv_sub_smul_one_ne_zero c u hz
  have hstep : (star u ᵥ* (S - z • 1)⁻¹) ᵥ* (S + (c : ℂ) • vecMulVec u (star u) - z • 1) =
      (1 + (c : ℂ) * (star u ⬝ᵥ ((S - z • 1)⁻¹ *ᵥ u))) • star u := by
    rw [add_sub_right_comm, vecMul_add, vecMul_vecMul,
      nonsing_inv_mul _ (isUnit_iff_isUnit_det _ |>.mp hU₀), vecMul_one,
      vecMul_smul, vecMul_vecMulVec, dotProduct_mulVec, smul_smul, add_smul, one_smul]
  have hstep2 : star u ᵥ* (S - z • 1)⁻¹ =
      (1 + (c : ℂ) * (star u ⬝ᵥ ((S - z • 1)⁻¹ *ᵥ u))) •
        (star u ᵥ* (S + (c : ℂ) • vecMulVec u (star u) - z • 1)⁻¹) := by
    calc
      star u ᵥ* (S - z • 1)⁻¹
          = (star u ᵥ* (S - z • 1)⁻¹) ᵥ*
              ((S + (c : ℂ) • vecMulVec u (star u) - z • 1) *
                (S + (c : ℂ) • vecMulVec u (star u) - z • 1)⁻¹) := by
            rw [mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp hU₁), vecMul_one]
      _ = ((star u ᵥ* (S - z • 1)⁻¹) ᵥ* (S + (c : ℂ) • vecMulVec u (star u) - z • 1)) ᵥ*
            (S + (c : ℂ) • vecMulVec u (star u) - z • 1)⁻¹ := by
            rw [← vecMul_vecMul]
      _ = (1 + (c : ℂ) * (star u ⬝ᵥ ((S - z • 1)⁻¹ *ᵥ u))) •
            (star u ᵥ* (S + (c : ℂ) • vecMulVec u (star u) - z • 1)⁻¹) := by
            rw [hstep, smul_vecMul]
  conv_rhs => arg 2; rw [hstep2]
  rw [smul_smul, inv_mul_cancel₀ hden, one_smul]

omit [DecidableEq q] in
/-- Rank of a scaled outer product `c • vecMulVec u v` is at most `1`. -/
theorem rank_smul_vecMulVec_le_one (c : ℂ) (u v : q → ℂ) :
    (c • vecMulVec u v).rank ≤ 1 := by
  rw [rank_le_iff_exists_eq_mul]
  refine ⟨of fun i _ ↦ c * u i, of fun _ j ↦ v j, ?_⟩
  ext i j
  simp [Matrix.mul_apply, vecMulVec_apply, mul_assoc]

/-- Weighted low-rank resolvent trace perturbation bound:
`‖tr (M R₁) - tr (M R₂)‖ ≤ rank (S₁ - S₂) * ‖M‖ / |z.im|`. -/
theorem norm_trace_mul_inv_sub_smul_one_sub_le (M : Matrix q q ℂ)
    {S₁ S₂ : Matrix q q ℂ} (hS₁ : S₁.IsHermitian) (hS₂ : S₂.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) :
    ‖(M * (S₁ - z • 1)⁻¹).trace - (M * (S₂ - z • 1)⁻¹).trace‖ ≤
      ((S₁ - S₂).rank : ℝ) * (‖(Matrix.toEuclideanCLM (n := q) (𝕜 := ℂ)) M‖ / |z.im|) := by
  open scoped Matrix.Norms.L2Operator in
  have h1 : (M * (S₁ - z • 1)⁻¹).trace - (M * (S₂ - z • 1)⁻¹).trace =
      (M * ((S₁ - z • 1)⁻¹ - (S₂ - z • 1)⁻¹)).trace := by
    rw [← trace_sub, ← mul_sub]
  rw [h1]
  have htr := norm_trace_le_rank_mul_l2_opNorm (M * ((S₁ - z • 1)⁻¹ - (S₂ - z • 1)⁻¹))
  have hrank : (M * ((S₁ - z • 1)⁻¹ - (S₂ - z • 1)⁻¹)).rank ≤ (S₁ - S₂).rank :=
    (rank_mul_le_right M _).trans_eq (hS₁.rank_inv_sub_smul_one_sub hS₂ hz)
  have hnorm : ‖M * ((S₁ - z • 1)⁻¹ - (S₂ - z • 1)⁻¹)‖ ≤ ‖M‖ / |z.im| := by
    rw [div_eq_mul_inv]
    exact (norm_mul_le M _).trans
      (mul_le_mul_of_nonneg_left (hS₁.l2_opNorm_inv_sub_smul_one_sub_le hS₂ hz) (norm_nonneg M))
  calc
    ‖(M * ((S₁ - z • 1)⁻¹ - (S₂ - z • 1)⁻¹)).trace‖
        ≤ ((M * ((S₁ - z • 1)⁻¹ - (S₂ - z • 1)⁻¹)).rank : ℝ) *
            ‖M * ((S₁ - z • 1)⁻¹ - (S₂ - z • 1)⁻¹)‖ := htr
    _ ≤ ((S₁ - S₂).rank : ℝ) * (‖M‖ / |z.im|) :=
      mul_le_mul (Nat.cast_le.mpr hrank) hnorm (norm_nonneg _) (Nat.cast_nonneg _)
    _ = ((S₁ - S₂).rank : ℝ) * (‖(Matrix.toEuclideanCLM (n := q) (𝕜 := ℂ)) M‖ / |z.im|) := by
      rw [Matrix.l2_opNorm_def]; rfl

end ResolventPositivity

/-! ### Deterministic Silverstein resolvent `Q = (β • A - z • 1)⁻¹` -/

section SilversteinQ

variable {q : Type*} [Fintype q] [DecidableEq q]

/-- Diagonal spectral representation of `β • A - z • 1` for Hermitian `A`. -/
private theorem smul_sub_smul_one_eq_conj_diagonal {A : Matrix q q ℂ} (hA : A.IsHermitian)
    (β z : ℂ) :
    β • A - z • 1 =
      (hA.eigenvectorUnitary : Matrix q q ℂ) *
        diagonal (fun k ↦ β * (hA.eigenvalues k : ℂ) - z) *
        (hA.eigenvectorUnitary : Matrix q q ℂ)ᴴ := by
  let U : Matrix q q ℂ := hA.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
  have hspec : A = U * diagonal (fun k ↦ (hA.eigenvalues k : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_eq_complex_ofReal,
      star_eq_conjTranspose, Function.comp_def] using hA.spectral_theorem
  calc
    β • A - z • 1
        = U * (β • diagonal (fun k ↦ (hA.eigenvalues k : ℂ))) * Uᴴ -
            U * (z • (1 : Matrix q q ℂ)) * Uᴴ := by
          conv_lhs => rw [hspec]
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, hUU]
    _ = U * (β • diagonal (fun k ↦ (hA.eigenvalues k : ℂ)) - z • 1) * Uᴴ := by
          rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    _ = U * diagonal (fun k ↦ β * (hA.eigenvalues k : ℂ) - z) * Uᴴ := by
          congr 2; ext i j
          by_cases hij : i = j <;> simp [hij]

/-- For PSD `A` and `β.im ≤ 0`, every eigenvalue shift `β * λ_k - z` has
`z.im ≤ ‖β * λ_k - z‖`. -/
private theorem im_le_norm_mul_eigenvalue_sub {A : Matrix q q ℂ} (hA : A.PosSemidef)
    {β z : ℂ} (hβ : β.im ≤ 0) (k : q) :
    z.im ≤ ‖β * (hA.isHermitian.eigenvalues k : ℂ) - z‖ := by
  have hlam : 0 ≤ hA.isHermitian.eigenvalues k := hA.eigenvalues_nonneg k
  have him : (β * (hA.isHermitian.eigenvalues k : ℂ) - z).im ≤ -z.im := by
    rw [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    nlinarith
  calc
    z.im ≤ -(β * (hA.isHermitian.eigenvalues k : ℂ) - z).im := by linarith
    _ ≤ |(β * (hA.isHermitian.eigenvalues k : ℂ) - z).im| := neg_le_abs _
    _ ≤ ‖β * (hA.isHermitian.eigenvalues k : ℂ) - z‖ := Complex.abs_im_le_norm _

/-- For PSD `A`, `0 < z.im`, and `β.im ≤ 0`, `β • A - z • 1` is invertible with explicit unitary
diagonalization of its inverse. -/
theorem PosSemidef.inv_smul_sub_smul_one_eq_conj_diagonal {A : Matrix q q ℂ} (hA : A.PosSemidef)
    {β z : ℂ} (hβ : β.im ≤ 0) (hz : 0 < z.im) :
    IsUnit (β • A - z • 1) ∧
      (β • A - z • 1)⁻¹ =
        (hA.isHermitian.eigenvectorUnitary : Matrix q q ℂ) *
          diagonal (fun k ↦ (β * (hA.isHermitian.eigenvalues k : ℂ) - z)⁻¹) *
          (hA.isHermitian.eigenvectorUnitary : Matrix q q ℂ)ᴴ := by
  let U : Matrix q q ℂ := hA.isHermitian.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hA.isHermitian.eigenvectorUnitary.2
  have hU'U : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hA.isHermitian.eigenvectorUnitary.2
  let Q : Matrix q q ℂ :=
    U * diagonal (fun k ↦ (β * (hA.isHermitian.eigenvalues k : ℂ) - z)⁻¹) * Uᴴ
  have hne (k : q) : β * (hA.isHermitian.eigenvalues k : ℂ) - z ≠ 0 :=
    norm_pos_iff.mp (hz.trans_le (im_le_norm_mul_eigenvalue_sub hA hβ k))
  have hdiag_mul :
      diagonal (fun k ↦ β * (hA.isHermitian.eigenvalues k : ℂ) - z) *
        diagonal (fun k ↦ (β * (hA.isHermitian.eigenvalues k : ℂ) - z)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (hne i)]
    · simp [hij]
  have hmul : (β • A - z • 1) * Q = 1 := by
    rw [smul_sub_smul_one_eq_conj_diagonal hA.isHermitian β z]
    dsimp only [Q]
    calc
      U * diagonal (fun k ↦ β * (hA.isHermitian.eigenvalues k : ℂ) - z) * Uᴴ *
          (U * diagonal (fun k ↦ (β * (hA.isHermitian.eigenvalues k : ℂ) - z)⁻¹) * Uᴴ)
          = U * diagonal (fun k ↦ β * (hA.isHermitian.eigenvalues k : ℂ) - z) * (Uᴴ * U) *
              diagonal (fun k ↦ (β * (hA.isHermitian.eigenvalues k : ℂ) - z)⁻¹) * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (diagonal (fun k ↦ β * (hA.isHermitian.eigenvalues k : ℂ) - z) *
            diagonal (fun k ↦ (β * (hA.isHermitian.eigenvalues k : ℂ) - z)⁻¹)) * Uᴴ := by
            rw [hU'U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * (1 : Matrix q q ℂ) * Uᴴ := by rw [hdiag_mul]
      _ = 1 := by rw [Matrix.mul_one, hUU]
  have hmulL : Q * (β • A - z • 1) = 1 := mul_eq_one_comm.mp hmul
  exact ⟨isUnit_iff_exists.mpr ⟨Q, hmul, hmulL⟩, inv_eq_right_inv hmul⟩

/-- Euclidean operator-norm bound `‖(β • A - z • 1)⁻¹‖ ≤ z.im⁻¹` for PSD `A`, `β.im ≤ 0`,
`0 < z.im`. -/
theorem PosSemidef.norm_toEuclideanCLM_inv_smul_sub_smul_one_le {A : Matrix q q ℂ}
    (hA : A.PosSemidef) {β z : ℂ} (hβ : β.im ≤ 0) (hz : 0 < z.im) :
    ‖(Matrix.toEuclideanCLM (n := q) (𝕜 := ℂ)) (β • A - z • 1)⁻¹‖ ≤ z.im⁻¹ := by
  open scoped Matrix.Norms.L2Operator in
  have hl2 : ‖(Matrix.toEuclideanCLM (n := q) (𝕜 := ℂ)) (β • A - z • 1)⁻¹‖ =
      ‖(β • A - z • 1)⁻¹‖ := by
    rw [Matrix.l2_opNorm_def]; rfl
  rw [hl2, (hA.inv_smul_sub_smul_one_eq_conj_diagonal hβ hz).2,
    ← star_eq_conjTranspose, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hz.le)).2 fun k ↦ ?_
  rw [norm_inv]
  exact inv_anti₀ hz (im_le_norm_mul_eigenvalue_sub hA hβ k)

/-- Normalized trace of `Q = (β • A - z • 1)⁻¹` expressed as a spectral integral against
`A.spectralMeasure`, with `w = -z⁻¹ * β`. -/
theorem PosSemidef.one_add_mul_normalized_trace_inv_smul_sub_smul_one [Nonempty q]
    {A : Matrix q q ℂ} (hA : A.PosSemidef) {β z : ℂ} (hβ : β.im ≤ 0) (hz : 0 < z.im) :
    1 + z * (((Fintype.card q : ℕ) : ℂ)⁻¹ * (β • A - z • 1)⁻¹.trace) =
      (-z⁻¹ * β) *
        ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * (-z⁻¹ * β))
          ∂(A.spectralMeasure hA.isHermitian : Measure ℝ) := by
  let U : Matrix q q ℂ := hA.isHermitian.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hA.isHermitian.eigenvectorUnitary.2
  have htr : (β • A - z • 1)⁻¹.trace =
      ∑ k : q, (β * (hA.isHermitian.eigenvalues k : ℂ) - z)⁻¹ := by
    rw [(hA.inv_smul_sub_smul_one_eq_conj_diagonal hβ hz).2, trace_mul_comm, ← Matrix.mul_assoc,
      hU'U, Matrix.one_mul, trace_diagonal]
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have hcard0 : ((Fintype.card q : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h1 : (1 : ℂ) = ∑ _k : q, ((Fintype.card q : ℕ) : ℂ)⁻¹ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard0]
  have hlhs : 1 + z * (((Fintype.card q : ℕ) : ℂ)⁻¹ * (β • A - z • 1)⁻¹.trace) =
      ∑ k : q, ((Fintype.card q : ℕ) : ℂ)⁻¹ *
        (1 + z * (β * (hA.isHermitian.eigenvalues k : ℂ) - z)⁻¹) := by
    rw [htr, Finset.mul_sum, Finset.mul_sum]
    conv_lhs => arg 1; rw [h1]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hrhs : (-z⁻¹ * β) *
      ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * (-z⁻¹ * β))
        ∂(A.spectralMeasure hA.isHermitian : Measure ℝ) =
      ∑ k : q, ((Fintype.card q : ℕ) : ℂ)⁻¹ *
        ((-z⁻¹ * β) * ((hA.isHermitian.eigenvalues k : ℂ) /
          (1 + (hA.isHermitian.eigenvalues k : ℂ) * (-z⁻¹ * β)))) := by
    rw [integral_spectralMeasure, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  have hne : β * (hA.isHermitian.eigenvalues k : ℂ) - z ≠ 0 :=
    norm_pos_iff.mp (hz.trans_le (im_le_norm_mul_eigenvalue_sub hA hβ k))
  have hfac : 1 + (hA.isHermitian.eigenvalues k : ℂ) * (-z⁻¹ * β) =
      -z⁻¹ * (β * (hA.isHermitian.eigenvalues k : ℂ) - z) := by
    field_simp [hz0]; ring
  rw [hfac]
  field_simp [hz0, hne]
  ring

end SilversteinQ

/-! ### Anisotropic column-sum representation and Silverstein trace decompositions -/

section AnisotropicColSum

variable {p n : ℕ}

/-- Column-sum representation of the complexified anisotropic sample covariance matrix:
`anisoColSum B n cols = ∑ j : Fin n, n⁻¹ • (B *ᵥ col_j) (B *ᵥ col_j)ᴴ`. -/
noncomputable def anisoColSum (B : Matrix (Fin p) (Fin p) ℂ) (n : ℕ) (cols : Fin n → Fin p → ℝ) :
    Matrix (Fin p) (Fin p) ℂ :=
  ∑ j : Fin n,
    (Complex.ofReal (n : ℝ)⁻¹) •
      vecMulVec (B *ᵥ fun i ↦ (cols j i : ℂ)) (star (B *ᵥ fun i ↦ (cols j i : ℂ)))

/-- Leave-one-column-out anisotropic sample covariance matrix (omitting column `j`). -/
noncomputable def anisoColSumErase (B : Matrix (Fin p) (Fin p) ℂ) (n : ℕ)
    (cols : Fin n → Fin p → ℝ) (j : Fin n) : Matrix (Fin p) (Fin p) ℂ :=
  ∑ l ∈ Finset.univ.erase j,
    (Complex.ofReal (n : ℝ)⁻¹) •
      vecMulVec (B *ᵥ fun i ↦ (cols l i : ℂ)) (star (B *ᵥ fun i ↦ (cols l i : ℂ)))

theorem anisoColSum_def (B : Matrix (Fin p) (Fin p) ℂ) (n : ℕ) (cols : Fin n → Fin p → ℝ) :
    anisoColSum B n cols =
      ∑ j : Fin n,
        (Complex.ofReal (n : ℝ)⁻¹) •
          vecMulVec (B *ᵥ fun i ↦ (cols j i : ℂ)) (star (B *ᵥ fun i ↦ (cols j i : ℂ))) := by rfl

theorem anisoColSumErase_def (B : Matrix (Fin p) (Fin p) ℂ) (n : ℕ) (cols : Fin n → Fin p → ℝ)
    (j : Fin n) :
    anisoColSumErase B n cols j =
      ∑ l ∈ Finset.univ.erase j,
        (Complex.ofReal (n : ℝ)⁻¹) •
          vecMulVec (B *ᵥ fun i ↦ (cols l i : ℂ)) (star (B *ᵥ fun i ↦ (cols l i : ℂ))) := by rfl

/-- Complexified `anisotropicSampleCovariance A Z` equals `anisoColSum (sqrt A)_ℂ n (cols Z)`. -/
theorem anisotropicSampleCovariance_map_ofReal_eq_anisoColSum
    (A : Matrix (Fin p) (Fin p) ℝ) (Z : Matrix (Fin p) (Fin n) ℝ) :
    (anisotropicSampleCovariance A Z).map Complex.ofReal =
      anisoColSum ((CFC.sqrt A).map Complex.ofReal) n (fun j i ↦ Z i j) := by
  rw [anisotropicSampleCovariance_eq_sampleCovariance_mul]
  ext a b
  rw [anisoColSum_def, Matrix.map_apply, Matrix.sampleCovariance_apply, Fintype.card_fin, one_div,
    smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply,
    Complex.star_def, Matrix.mul_apply, star_trivial, mulVec, dotProduct, Matrix.map_apply,
    Complex.ofReal_mul, Complex.ofReal_sum]
  congr 1
  congr 1
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ by simp

private lemma posSemidef_inv_nat_smul_vecMulVec (n : ℕ) (u : Fin p → ℂ) :
    ((Complex.ofReal (n : ℝ)⁻¹) • vecMulVec u (star u)).PosSemidef := by
  have hsmul : (Complex.ofReal (n : ℝ)⁻¹) • vecMulVec u (star u) =
      (n : ℝ)⁻¹ • vecMulVec u (star u) :=
    (RCLike.real_smul_eq_coe_smul (K := ℂ) (n : ℝ)⁻¹ _).symm
  rw [hsmul]
  exact (posSemidef_vecMulVec_self_star u).smul (inv_nonneg.mpr (Nat.cast_nonneg n))

private lemma posSemidef_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin p) (Fin p) ℂ) (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PosSemidef.zero
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `anisoColSum` is positive semidefinite. -/
theorem posSemidef_anisoColSum (B : Matrix (Fin p) (Fin p) ℂ) (n : ℕ)
    (cols : Fin n → Fin p → ℝ) :
    (anisoColSum B n cols).PosSemidef := by
  rw [anisoColSum_def]
  exact posSemidef_finset_sum Finset.univ _ fun j _ ↦ posSemidef_inv_nat_smul_vecMulVec n _

/-- `anisoColSumErase` is positive semidefinite. -/
theorem posSemidef_anisoColSumErase (B : Matrix (Fin p) (Fin p) ℂ) (n : ℕ)
    (cols : Fin n → Fin p → ℝ) (j : Fin n) :
    (anisoColSumErase B n cols j).PosSemidef := by
  rw [anisoColSumErase_def]
  exact posSemidef_finset_sum (Finset.univ.erase j) _ fun l _ ↦
    posSemidef_inv_nat_smul_vecMulVec n _

/-- Splitting `anisoColSum` into column `j` plus `anisoColSumErase`. -/
theorem anisoColSum_eq_erase_add (B : Matrix (Fin p) (Fin p) ℂ) (n : ℕ)
    (cols : Fin n → Fin p → ℝ) (j : Fin n) :
    anisoColSum B n cols =
      anisoColSumErase B n cols j +
        (Complex.ofReal (n : ℝ)⁻¹) •
          vecMulVec (B *ᵥ fun i ↦ (cols j i : ℂ)) (star (B *ᵥ fun i ↦ (cols j i : ℂ))) := by
  rw [anisoColSum_def, anisoColSumErase_def, add_comm]
  exact (Finset.add_sum_erase Finset.univ
    (fun l : Fin n ↦ (Complex.ofReal (n : ℝ)⁻¹) •
      vecMulVec (B *ᵥ fun i ↦ (cols l i : ℂ)) (star (B *ᵥ fun i ↦ (cols l i : ℂ))))
    (Finset.mem_univ j)).symm

/-- Changing a single column of `cols` changes `anisoColSum` by a matrix of rank at most `2`. -/
theorem rank_anisoColSum_sub_le_two (B : Matrix (Fin p) (Fin p) ℂ) (n : ℕ)
    {cols cols' : Fin n → Fin p → ℝ} {j : Fin n} (hagree : ∀ l, l ≠ j → cols l = cols' l) :
    (anisoColSum B n cols - anisoColSum B n cols').rank ≤ 2 := by
  have herase : anisoColSumErase B n cols j = anisoColSumErase B n cols' j := by
    rw [anisoColSumErase_def, anisoColSumErase_def]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [hagree l (Finset.ne_of_mem_erase hl)]
  let M₁ : Matrix (Fin p) (Fin p) ℂ :=
    (Complex.ofReal (n : ℝ)⁻¹) •
      vecMulVec (B *ᵥ fun i ↦ (cols j i : ℂ)) (star (B *ᵥ fun i ↦ (cols j i : ℂ)))
  let M₂ : Matrix (Fin p) (Fin p) ℂ :=
    (Complex.ofReal (n : ℝ)⁻¹) •
      vecMulVec (B *ᵥ fun i ↦ (cols' j i : ℂ)) (star (B *ᵥ fun i ↦ (cols' j i : ℂ)))
  have hdiff : anisoColSum B n cols - anisoColSum B n cols' = M₁ + (-M₂) := by
    rw [anisoColSum_eq_erase_add B n cols j, anisoColSum_eq_erase_add B n cols' j, herase,
      add_sub_add_left_eq_sub, sub_eq_add_neg]
  rw [hdiff]
  calc
    (M₁ + (-M₂)).rank ≤ M₁.rank + (-M₂).rank := rank_add_le M₁ (-M₂)
    _ = M₁.rank + M₂.rank := by rw [rank_neg]
    _ ≤ 1 + 1 := Nat.add_le_add (rank_smul_vecMulVec_le_one _ _ _)
        (rank_smul_vecMulVec_le_one _ _ _)
    _ = 2 := rfl

/-- Removing a single column changes `anisoColSum` by a matrix of rank at most `1`. -/
theorem rank_anisoColSum_sub_erase_le_one (B : Matrix (Fin p) (Fin p) ℂ) (n : ℕ)
    (cols : Fin n → Fin p → ℝ) (j : Fin n) :
    (anisoColSum B n cols - anisoColSumErase B n cols j).rank ≤ 1 := by
  rw [anisoColSum_eq_erase_add B n cols j, add_sub_cancel_left]
  exact rank_smul_vecMulVec_le_one _ _ _

/-- **Silverstein companion Stieltjes trace identity**: for `S = anisoColSum B n cols`,
`R = (S - z • 1)⁻¹`, and `d j = (1 + n⁻¹ ⟨u_j, R^{(j)} u_j⟩)⁻¹`,
`(p / n) * (p⁻¹ * tr R) + (p / n - 1) / z = -(n * z)⁻¹ * ∑ j, d j`. -/
theorem companion_stieltjes_eq_neg_avg_inv_one_add
    (B : Matrix (Fin p) (Fin p) ℂ) (hp : 0 < p) (hn : 0 < n) (cols : Fin n → Fin p → ℝ)
    {z : ℂ} (hz : z.im ≠ 0) :
    ((p : ℂ) / (n : ℂ)) * ((p : ℂ)⁻¹ * (anisoColSum B n cols - z • 1)⁻¹.trace) +
        (((p : ℂ) / (n : ℂ) - 1) / z) =
      -((n : ℂ) * z)⁻¹ *
        ∑ j : Fin n,
          (1 + (Complex.ofReal (n : ℝ)⁻¹) *
            (star (B *ᵥ fun i ↦ (cols j i : ℂ)) ⬝ᵥ
              ((anisoColSumErase B n cols j - z • 1)⁻¹ *ᵥ
                (B *ᵥ fun i ↦ (cols j i : ℂ)))))⁻¹ := by
  set S : Matrix (Fin p) (Fin p) ℂ := anisoColSum B n cols with hS_def
  set R : Matrix (Fin p) (Fin p) ℂ := (S - z • 1)⁻¹ with hR_def
  let u : Fin n → Fin p → ℂ := fun j ↦ B *ᵥ fun i ↦ (cols j i : ℂ)
  let Rj : Fin n → Matrix (Fin p) (Fin p) ℂ := fun j ↦ (anisoColSumErase B n cols j - z • 1)⁻¹
  let d : Fin n → ℂ := fun j ↦ (1 + (Complex.ofReal (n : ℝ)⁻¹) * (star (u j) ⬝ᵥ (Rj j *ᵥ u j)))⁻¹
  have hS : S.IsHermitian := (posSemidef_anisoColSum B n cols).isHermitian
  have hU : IsUnit (S - z • 1) := hS.isUnit_sub_smul_one_of_im_ne_zero hz
  have hSR : (S * R).trace = (p : ℂ) + z * R.trace := by
    have hid : S * R = 1 + z • R := by
      calc
        S * R = ((S - z • 1) + z • 1) * R := by rw [sub_add_cancel]
        _ = (S - z • 1) * R + z • R := by rw [add_mul, smul_mul_assoc, one_mul]
        _ = 1 + z • R := by
          rw [hR_def, mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp hU)]
    rw [hid, trace_add, trace_one, Fintype.card_fin, trace_smul, smul_eq_mul]
  have hSR_sum : (S * R).trace = (n : ℂ) - ∑ j : Fin n, d j := by
    have h1 : (S * R).trace =
        ∑ j : Fin n, (Complex.ofReal (n : ℝ)⁻¹) * (star (u j) ⬝ᵥ (R *ᵥ u j)) := by
      have hS_sum : S = ∑ j : Fin n, (Complex.ofReal (n : ℝ)⁻¹) • vecMulVec (u j) (star (u j)) := by
        rw [hS_def, anisoColSum_def]
      rw [hS_sum, Finset.sum_mul, trace_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_mul_assoc, trace_smul, smul_eq_mul]
      congr 1
      calc
        (vecMulVec (u j) (star (u j)) * R).trace
            = (vecMulVec (u j) (star (u j) ᵥ* R)).trace := by rw [vecMulVec_mul]
        _ = (star (u j) ᵥ* R) ⬝ᵥ u j := by rw [trace_vecMulVec, dotProduct_comm]
        _ = star (u j) ⬝ᵥ (R *ᵥ u j) := by rw [← dotProduct_mulVec]
    have hterm (j : Fin n) : (Complex.ofReal (n : ℝ)⁻¹) * (star (u j) ⬝ᵥ (R *ᵥ u j)) = 1 - d j := by
      have hSj := (posSemidef_anisoColSumErase B n cols j).isHermitian
      have hRu : R *ᵥ u j = d j • (Rj j *ᵥ u j) := by
        have hSsplit : S = anisoColSumErase B n cols j +
            (Complex.ofReal (n : ℝ)⁻¹) • vecMulVec (u j) (star (u j)) := by
          rw [hS_def]; exact anisoColSum_eq_erase_add B n cols j
        rw [hR_def, hSsplit]
        exact hSj.inv_add_smul_vecMulVec_sub_smul_one_mulVec (n : ℝ)⁻¹ (u j) hz
      set qj : ℂ := (Complex.ofReal (n : ℝ)⁻¹) * (star (u j) ⬝ᵥ (Rj j *ᵥ u j)) with hqj_def
      have hden : 1 + qj ≠ 0 :=
        hSj.one_add_mul_dotProduct_inv_sub_smul_one_ne_zero (n : ℝ)⁻¹ (u j) hz
      have hd_eq : d j = (1 + qj)⁻¹ := rfl
      rw [hRu, dotProduct_smul, smul_eq_mul, hd_eq]
      calc
        (Complex.ofReal (n : ℝ)⁻¹) * ((1 + qj)⁻¹ * (star (u j) ⬝ᵥ (Rj j *ᵥ u j)))
            = (1 + qj)⁻¹ * qj := by rw [hqj_def]; ring
        _ = 1 - (1 + qj)⁻¹ := by field_simp [hden]; ring
    rw [h1]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have heq : (p : ℂ) + z * R.trace = (n : ℂ) - ∑ j : Fin n, d j := hSR.symm.trans hSR_sum
  have hmul : ((n : ℂ) * z) *
      (((p : ℂ) / (n : ℂ)) * ((p : ℂ)⁻¹ * R.trace) + (((p : ℂ) / (n : ℂ) - 1) / z)) =
      -(∑ j : Fin n, d j) := by
    calc
      ((n : ℂ) * z) *
          (((p : ℂ) / (n : ℂ)) * ((p : ℂ)⁻¹ * R.trace) + (((p : ℂ) / (n : ℂ) - 1) / z))
          = ((p : ℂ) + z * R.trace) - (n : ℂ) := by field_simp [hp0, hn0, hz0]; ring
      _ = ((n : ℂ) - ∑ j : Fin n, d j) - (n : ℂ) := by rw [heq]
      _ = -(∑ j : Fin n, d j) := by ring
  calc
    ((p : ℂ) / (n : ℂ)) * ((p : ℂ)⁻¹ * R.trace) + (((p : ℂ) / (n : ℂ) - 1) / z)
        = ((n : ℂ) * z)⁻¹ * (((n : ℂ) * z) *
            (((p : ℂ) / (n : ℂ)) * ((p : ℂ)⁻¹ * R.trace) + (((p : ℂ) / (n : ℂ) - 1) / z))) := by
          field_simp [hn0, hz0]
    _ = -((n : ℂ) * z)⁻¹ * ∑ j : Fin n, d j := by rw [hmul]; ring

/-- **Silverstein resolvent comparison trace decomposition**: for `A.PosSemidef`,
`Q = (β • A - z • 1)⁻¹`, `R = (S - z • 1)⁻¹`, and `r j = n⁻¹ ⟨u_j, R^{(j)} Q u_j⟩`,
`tr (R - Q)` splits into the three-term leave-one-column-out sum. -/
theorem trace_resolvent_sub_silversteinQ
    (B : Matrix (Fin p) (Fin p) ℂ) {A : Matrix (Fin p) (Fin p) ℂ} (hA : A.PosSemidef)
    (hn : 0 < n) (cols : Fin n → Fin p → ℝ) {β z : ℂ} (hβ : β.im ≤ 0) (hz : 0 < z.im) :
    let S := anisoColSum B n cols
    let R := (S - z • 1)⁻¹
    let Q := (β • A - z • 1)⁻¹
    let u (j : Fin n) : Fin p → ℂ := B *ᵥ fun i ↦ (cols j i : ℂ)
    let Rj (j : Fin n) := (anisoColSumErase B n cols j - z • 1)⁻¹
    let d (j : Fin n) : ℂ := (1 + (Complex.ofReal (n : ℝ)⁻¹) * (star (u j) ⬝ᵥ (Rj j *ᵥ u j)))⁻¹
    let r (j : Fin n) : ℂ := (Complex.ofReal (n : ℝ)⁻¹) * (star (u j) ⬝ᵥ ((Rj j * Q) *ᵥ u j))
    R.trace - Q.trace =
      ∑ j : Fin n,
        ((Complex.ofReal (n : ℝ)⁻¹) * β * ((Q * A * R).trace - (Q * A * Rj j).trace) -
          β * (r j - (Complex.ofReal (n : ℝ)⁻¹) * (Q * A * Rj j).trace) -
          (d j - β) * r j) := by
  set S : Matrix (Fin p) (Fin p) ℂ := anisoColSum B n cols with hS_def
  set R : Matrix (Fin p) (Fin p) ℂ := (S - z • 1)⁻¹ with hR_def
  set Q : Matrix (Fin p) (Fin p) ℂ := (β • A - z • 1)⁻¹ with hQ_def
  let u : Fin n → Fin p → ℂ := fun j ↦ B *ᵥ fun i ↦ (cols j i : ℂ)
  let Rj : Fin n → Matrix (Fin p) (Fin p) ℂ := fun j ↦ (anisoColSumErase B n cols j - z • 1)⁻¹
  let d : Fin n → ℂ := fun j ↦ (1 + (Complex.ofReal (n : ℝ)⁻¹) * (star (u j) ⬝ᵥ (Rj j *ᵥ u j)))⁻¹
  let r : Fin n → ℂ := fun j ↦ (Complex.ofReal (n : ℝ)⁻¹) * (star (u j) ⬝ᵥ ((Rj j * Q) *ᵥ u j))
  have hS : S.IsHermitian := (posSemidef_anisoColSum B n cols).isHermitian
  have hUR : IsUnit (S - z • 1) := hS.isUnit_sub_smul_one_of_im_ne_zero hz.ne'
  have hUQ : IsUnit (β • A - z • 1) := (hA.inv_smul_sub_smul_one_eq_conj_diagonal hβ hz).1
  have hdiff : R - Q = Q * (β • A - S) * R := by
    symm
    calc
      Q * (β • A - S) * R
          = Q * ((β • A - z • 1) - (S - z • 1)) * R := by congr 2; abel
      _ = Q * (β • A - z • 1) * R - Q * (S - z • 1) * R := by rw [mul_sub, sub_mul]
      _ = 1 * R - Q * 1 := by
            rw [hQ_def, nonsing_inv_mul _ (isUnit_iff_isUnit_det _ |>.mp hUQ),
              Matrix.mul_assoc Q (S - z • 1) R, hR_def,
              mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp hUR)]
      _ = R - Q := by rw [Matrix.one_mul, Matrix.mul_one]
  have hQSR : (Q * S * R).trace = ∑ j : Fin n, d j * r j := by
    have hS_sum : S = ∑ j : Fin n, (Complex.ofReal (n : ℝ)⁻¹) • vecMulVec (u j) (star (u j)) := by
      rw [hS_def, anisoColSum_def]
    have h1 : Q * S * R =
        ∑ j : Fin n, (Complex.ofReal (n : ℝ)⁻¹) • (Q * vecMulVec (u j) (star (u j)) * R) := by
      rw [hS_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [h1, trace_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hSj := (posSemidef_anisoColSumErase B n cols j).isHermitian
    have hrow : star (u j) ᵥ* R = d j • (star (u j) ᵥ* Rj j) := by
      have hSsplit : S = anisoColSumErase B n cols j +
          (Complex.ofReal (n : ℝ)⁻¹) • vecMulVec (u j) (star (u j)) := by
        rw [hS_def]; exact anisoColSum_eq_erase_add B n cols j
      rw [hR_def, hSsplit]
      exact hSj.vecMul_inv_add_smul_vecMulVec_sub_smul_one (n : ℝ)⁻¹ (u j) hz.ne'
    rw [trace_smul, smul_eq_mul]
    have htr : (Q * vecMulVec (u j) (star (u j)) * R).trace =
        (star (u j) ᵥ* R) ⬝ᵥ (Q *ᵥ u j) := by
      rw [mul_vecMulVec, vecMulVec_mul, trace_vecMulVec, dotProduct_comm]
    rw [htr, hrow, smul_dotProduct, smul_eq_mul, ← dotProduct_mulVec, mulVec_mulVec]
    dsimp only [r]
    ring
  have htr_diff : R.trace - Q.trace = β * (Q * A * R).trace - ∑ j : Fin n, d j * r j := by
    rw [← trace_sub, hdiff, mul_sub, sub_mul, trace_sub, hQSR, Matrix.mul_smul, Matrix.smul_mul,
      trace_smul, smul_eq_mul]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hconst : β * (Q * A * R).trace =
      ∑ _j : Fin n, (Complex.ofReal (n : ℝ)⁻¹) * β * (Q * A * R).trace := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Complex.ofReal_inv, Complex.ofReal_natCast]
    field_simp [hn0]
  change R.trace - Q.trace = _
  rw [htr_diff, hconst, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Cyclic trace identification `(B * M * B).trace = (Q * A * Rj).trace` when `B * B = A` and
`M = Rj * Q`. -/
theorem trace_mul_mul_mul_eq_of_mul_self {B A Rj Q : Matrix (Fin p) (Fin p) ℂ}
    (hBB : B * B = A) :
    (B * Rj * Q * B).trace = (Q * A * Rj).trace := by
  calc
    (B * Rj * Q * B).trace = (B * (Rj * Q * B)).trace := by simp only [Matrix.mul_assoc]
    _ = ((Rj * Q * B) * B).trace := trace_mul_comm _ _
    _ = (Rj * (Q * (B * B))).trace := by simp only [Matrix.mul_assoc]
    _ = (Q * A * Rj).trace := by rw [hBB, trace_mul_comm]

/-- Cyclic trace identification `(B * Rj * B).trace = (A * Rj).trace` when `B * B = A`. -/
theorem trace_mul_mul_eq_of_mul_self {B A Rj : Matrix (Fin p) (Fin p) ℂ} (hBB : B * B = A) :
    (B * Rj * B).trace = (A * Rj).trace := by
  calc
    (B * Rj * B).trace = (B * (Rj * B)).trace := by simp only [Matrix.mul_assoc]
    _ = ((Rj * B) * B).trace := trace_mul_comm _ _
    _ = (Rj * A).trace := by rw [Matrix.mul_assoc, hBB]
    _ = (A * Rj).trace := trace_mul_comm _ _

/-- For Hermitian `B`, `star (B *ᵥ x) ⬝ᵥ (M *ᵥ (B *ᵥ x)) = star x ⬝ᵥ ((B * M * B) *ᵥ x)`. -/
theorem star_mulVec_dotProduct_mulVec_mulVec {B M : Matrix (Fin p) (Fin p) ℂ}
    (hB : B.IsHermitian) (x : Fin p → ℂ) :
    star (B *ᵥ x) ⬝ᵥ (M *ᵥ (B *ᵥ x)) = star x ⬝ᵥ ((B * M * B) *ᵥ x) := by
  have hstar : star (B *ᵥ x) = star x ᵥ* B := by
    ext i
    simp only [Pi.star_apply, mulVec, vecMul, dotProduct, star_sum, star_mul']
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hBij : star (B i j) = B j i := by
      have := congrFun (congrFun hB.eq j) i
      simpa [conjTranspose_apply] using this
    rw [hBij, mul_comm]
  rw [hstar, ← dotProduct_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]

end AnisotropicColSum

end Matrix
