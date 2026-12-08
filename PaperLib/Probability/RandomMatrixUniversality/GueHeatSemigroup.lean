module

public import PaperLib.Probability.RandomMatrixUniversality.GueTridiagonalLaw
public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Unitary Invariance of GUE and the Euclidean Gaussian Heat Semigroup

This module provides the analytical infrastructure for the exact joint eigenvalue density of
`A + √t GUE(N)`:

* `vandermondeProd` and its permutation equivariance `vandermondeProd_comp_perm`;
* unitary invariance of the GUE measure (`measurePreserving_gueConj`) and spectral reduction
  of `A + √t G` to diagonal `A` (`integral_eigenvalues_add_gue_eq_diagonal`);
* the Euclidean Gaussian heat semigroup `heatSemigroup` on finite-dimensional spaces `ι → ℝ`,
  its first and second spatial derivatives (`heatD1`, `heatD2`), its time derivative (`heatDt`),
  and dominated differentiation along smooth curves (`hasDerivAt_heatSemigroup_comp` and
  `hasDerivAt_heatD1_update`).
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory Polynomial ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Vandermonde product -/

/-- The signed Vandermonde product `∏ i, ∏ j > i, (x i - x j)` on `Fin N → ℝ`. -/
def vandermondeProd {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (i < ·), (x i - x j)

/-- Expansion of `ProbabilityTheory.vandermondeProd` as an iterated product over ordered pairs. -/
theorem vandermondeProd_eq_prod {N : ℕ} (x : Fin N → ℝ) :
    vandermondeProd x = ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (i < ·), (x i - x j) := by rfl

/-- Relation between `vandermondeProd` and `Matrix.det (Matrix.vandermonde x)`. -/
theorem vandermondeProd_eq_neg_one_pow_mul_det_vandermonde {N : ℕ} (x : Fin N → ℝ) :
    vandermondeProd x =
      ((-1 : ℝ) ^ (∑ i : Fin N, (Finset.univ.filter (i < ·)).card)) *
        (Matrix.vandermonde x).det := by
  rw [vandermondeProd_eq_prod, Matrix.det_vandermonde, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hflt : Finset.univ.filter (i < ·) = Finset.Ioi i := by ext j; simp
  rw [hflt, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ by ring

/-- Permutation equivariance of `vandermondeProd`: permuting coordinates multiplies by `sign σ`. -/
theorem vandermondeProd_comp_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
    vandermondeProd (x ∘ σ) = (Equiv.Perm.sign σ : ℝ) * vandermondeProd x := by
  rw [vandermondeProd_eq_neg_one_pow_mul_det_vandermonde,
    vandermondeProd_eq_neg_one_pow_mul_det_vandermonde]
  have hsub : Matrix.vandermonde (x ∘ σ) = (Matrix.vandermonde x).submatrix σ id := by
    ext i j; simp [Matrix.vandermonde_apply]
  rw [hsub, Matrix.det_permute]; ring

/-! ### Unitary invariance of GUE and Hermitian spectral reductions -/

section UnitaryInvariance

/-- A real diagonal matrix coerced to `ℂ` is Hermitian. -/
theorem isHermitian_diag_ofReal {N : ℕ} (b : Fin N → ℝ) :
    (Matrix.diagonal fun j : Fin N ↦ (b j : ℂ)).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases hij : i = j <;> simp [hij, eq_comm]

/-- Real GUE coordinates of a complex `N × N` matrix, inverse to `gaussianEnsemble 2 N` on
Hermitian matrices. -/
def gueCoordOfMatrix (N : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) : Fin N × Fin N → ℝ :=
  fun p ↦ if p.1 = p.2 then Real.sqrt N * (M p.1 p.1).re
    else if p.1 < p.2 then Real.sqrt N * Real.sqrt 2 * (M p.1 p.2).re
    else Real.sqrt N * Real.sqrt 2 * (M p.2 p.1).im

/-- Evaluation formula for `gueCoordOfMatrix`. -/
theorem gueCoordOfMatrix_apply (N : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) (p : Fin N × Fin N) :
    gueCoordOfMatrix N M p =
      if p.1 = p.2 then Real.sqrt N * (M p.1 p.1).re
      else if p.1 < p.2 then Real.sqrt N * Real.sqrt 2 * (M p.1 p.2).re
      else Real.sqrt N * Real.sqrt 2 * (M p.2 p.1).im := by rfl

private lemma gueCoordOfMatrix_add (N : ℕ) (M₁ M₂ : Matrix (Fin N) (Fin N) ℂ) :
    gueCoordOfMatrix N (M₁ + M₂) = gueCoordOfMatrix N M₁ + gueCoordOfMatrix N M₂ := by
  ext ⟨i, j⟩
  simp only [gueCoordOfMatrix, Pi.add_apply, Matrix.add_apply, Complex.add_re, Complex.add_im]
  split_ifs <;> ring

private lemma gueCoordOfMatrix_smul (N : ℕ) (c : ℝ) (M : Matrix (Fin N) (Fin N) ℂ) :
    gueCoordOfMatrix N (c • M) = c • gueCoordOfMatrix N M := by
  ext ⟨i, j⟩
  simp only [gueCoordOfMatrix, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply,
    Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  split_ifs <;> ring

/-- Additivity of the GUE map `gaussianEnsemble 2 N`. -/
theorem gaussianEnsemble_two_add (N : ℕ) (g₁ g₂ : Fin N × Fin N → ℝ) :
    gaussianEnsemble 2 N (g₁ + g₂) = gaussianEnsemble 2 N g₁ + gaussianEnsemble 2 N g₂ := by
  ext i j; have h2 : (2 : ℕ) ≠ 1 := by decide
  simp only [Matrix.add_apply]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · simp [gaussianEnsemble_apply_of_lt_of_ne_one _ h2 hlt]; ring
  · rw [gaussianEnsemble_apply_self_of_ne_one _ h2 i, gaussianEnsemble_apply_self_of_ne_one _ h2 i,
      gaussianEnsemble_apply_self_of_ne_one _ h2 i]; simp; ring
  · simp [gaussianEnsemble_apply_of_gt_of_ne_one _ h2 hgt]; ring

/-- Real scalar homogeneity of the GUE map `gaussianEnsemble 2 N`. -/
theorem gaussianEnsemble_two_smul (N : ℕ) (c : ℝ) (g : Fin N × Fin N → ℝ) :
    gaussianEnsemble 2 N (c • g) = c • gaussianEnsemble 2 N g := by
  ext i j; have h2 : (2 : ℕ) ≠ 1 := by decide
  simp only [Matrix.smul_apply, Complex.real_smul]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · simp [gaussianEnsemble_apply_of_lt_of_ne_one _ h2 hlt]; ring
  · rw [gaussianEnsemble_apply_self_of_ne_one _ h2 i, gaussianEnsemble_apply_self_of_ne_one _ h2 i]
    simp; ring
  · simp [gaussianEnsemble_apply_of_gt_of_ne_one _ h2 hgt]; ring

/-- Left inverse property of `gueCoordOfMatrix` with respect to `gaussianEnsemble 2 N`. -/
theorem gueCoordOfMatrix_gaussianEnsemble {N : ℕ} (hN : 0 < N)
    (g : Fin N × Fin N → ℝ) : gueCoordOfMatrix N (gaussianEnsemble 2 N g) = g := by
  have h2 : (2 : ℕ) ≠ 1 := by decide
  have hNpos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hre (a b : ℝ) : (((Real.sqrt N)⁻¹ : ℂ) * (((a : ℂ) + Complex.I * (b : ℂ)) /
      (Real.sqrt 2 : ℝ))).re = (Real.sqrt N)⁻¹ * (a / Real.sqrt 2) := by
    rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, show ((a : ℂ) + Complex.I * (b : ℂ)) /
      (Real.sqrt 2 : ℂ) = (((a / Real.sqrt 2 : ℝ) : ℂ) + Complex.I * ((b / Real.sqrt 2 : ℝ) : ℂ)) by
      push_cast; ring]; simp
  have him (a b : ℝ) : (((Real.sqrt N)⁻¹ : ℂ) * (((a : ℂ) + Complex.I * (b : ℂ)) /
      (Real.sqrt 2 : ℝ))).im = (Real.sqrt N)⁻¹ * (b / Real.sqrt 2) := by
    rw [← Complex.ofReal_inv, Complex.im_ofReal_mul, show ((a : ℂ) + Complex.I * (b : ℂ)) /
      (Real.sqrt 2 : ℂ) = (((a / Real.sqrt 2 : ℝ) : ℂ) + Complex.I * ((b / Real.sqrt 2 : ℝ) : ℂ)) by
      push_cast; ring]; simp
  ext ⟨i, j⟩; simp only [gueCoordOfMatrix]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [ite_eq_right hlt.ne, ite_eq_left hlt, gaussianEnsemble_apply_of_lt_of_ne_one g h2 hlt, hre]
    field_simp [hNpos.ne', h2pos.ne']
  · rw [ite_eq_left rfl, gaussianEnsemble_apply_self_of_ne_one g h2 i, ← Complex.ofReal_inv,
      Complex.re_ofReal_mul, Complex.ofReal_re]; field_simp [hNpos.ne']
  · rw [ite_eq_right hgt.ne', ite_eq_right hgt.not_gt,
      gaussianEnsemble_apply_of_lt_of_ne_one g h2 hgt, him]
    field_simp [hNpos.ne', h2pos.ne']

/-- Right inverse property of `gueCoordOfMatrix` on Hermitian matrices. -/
theorem gaussianEnsemble_gueCoordOfMatrix {N : ℕ} (hN : 0 < N)
    {M : Matrix (Fin N) (Fin N) ℂ} (hM : M.IsHermitian) :
    gaussianEnsemble 2 N (gueCoordOfMatrix N M) = M := by
  have h2 : (2 : ℕ) ≠ 1 := by decide
  have hNne : (Real.sqrt N : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  have h2ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
  ext i j
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [gaussianEnsemble_apply_of_lt_of_ne_one _ h2 hlt]
    simp only [gueCoordOfMatrix, hlt.ne, hlt, hlt.ne', hlt.not_gt, ↓reduceIte]; push_cast
    calc _ = (M i j).re + Complex.I * (M i j).im := by field_simp [hNne, h2ne]
      _ = M i j := by simpa [mul_comm] using Complex.re_add_im (M i j)
  · rw [gaussianEnsemble_apply_self_of_ne_one _ h2 i]
    simp only [gueCoordOfMatrix, ↓reduceIte]; push_cast
    rw [← mul_assoc, inv_mul_cancel₀ hNne, one_mul]
    have him0 : (M i i).im = 0 := by
      have h := congr_arg Complex.im (congr_fun (congr_fun hM i) i)
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; linarith
    exact Complex.ext (by simp) (by simp [him0])
  · rw [gaussianEnsemble_apply_of_gt_of_ne_one _ h2 hgt]
    simp only [gueCoordOfMatrix, hgt.ne, hgt, hgt.ne', hgt.not_gt, ↓reduceIte]
    have hconj : star (M j i) = M i j := by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hM i) j
    push_cast
    calc _ = ((M j i).re : ℂ) - Complex.I * (M j i).im := by field_simp [hNne, h2ne]
      _ = M i j := by rw [← hconj, Complex.star_def]; exact Complex.ext (by simp) (by simp)

private lemma trace_sq_gaussianEnsemble_two {N : ℕ} (hN : 0 < N) (g : Fin N × Fin N → ℝ) :
    (N : ℝ) * (gaussianEnsemble 2 N g * gaussianEnsemble 2 N g).trace.re =
      ∑ p : Fin N × Fin N, g p ^ 2 := by
  have h2 : (2 : ℕ) ≠ 1 := by decide
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have htr : (gaussianEnsemble 2 N g * gaussianEnsemble 2 N g).trace.re =
      ∑ i : Fin N, ∑ j : Fin N, Complex.normSq (gaussianEnsemble 2 N g i j) := by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hji : gaussianEnsemble 2 N g j i = star (gaussianEnsemble 2 N g i j) := by
      simpa [Matrix.conjTranspose_apply] using
        (congr_fun (congr_fun (isHermitian_gaussianEnsemble 2 N g) j) i).symm
    rw [hji, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hsr : ‖((Real.sqrt N)⁻¹ : ℂ)‖ ^ 2 = (N : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg N)]
  have hentry (i j : Fin N) : (N : ℝ) * Complex.normSq (gaussianEnsemble 2 N g i j) =
      g (i, j) ^ 2 / 2 + g (j, i) ^ 2 / 2 := by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · rw [gaussianEnsemble_apply_of_lt_of_ne_one g h2 hlt, map_mul, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq, Complex.norm_sq_add_I_mul_div_sqrt_two, hsr]; field_simp [hN0]
    · rw [gaussianEnsemble_apply_self_of_ne_one g h2 i, map_mul, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq, hsr, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      field_simp [hN0]; ring
    · rw [gaussianEnsemble_apply_of_gt_of_ne_one g h2 hgt, map_mul, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq, hsr]
      have hnorm : ‖((g (j, i) : ℂ) - Complex.I * (g (i, j) : ℂ)) / (Real.sqrt 2 : ℝ)‖ ^ 2 =
          (g (j, i) ^ 2 + g (i, j) ^ 2) / 2 := by
        simpa [sub_eq_add_neg, mul_neg] using
          Complex.norm_sq_add_I_mul_div_sqrt_two (g (j, i)) (-g (i, j))
      rw [hnorm]; field_simp [hN0]; ring
  rw [htr, Fintype.sum_prod_type, Finset.mul_sum]
  simp_rw [Finset.mul_sum, hentry, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ g (j, i) ^ 2 / 2), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma unitary_mul_ct {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    (U : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp U.2

private lemma unitary_ct_mul {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * (U : Matrix (Fin N) (Fin N) ℂ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2

/-- Conjugating a Hermitian matrix by any matrix `U` preserves Hermiticity. -/
theorem isHermitian_conj_unitary {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ)
    {M : Matrix (Fin N) (Fin N) ℂ} (hM : M.IsHermitian) : (U * M * Uᴴ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hM.eq, Matrix.mul_assoc]

/-- Unitary conjugation acting linearly on real GUE coordinates. -/
def gueConjLinearEquiv {N : ℕ} (hN : 0 < N)
    (U : Matrix.unitaryGroup (Fin N) ℂ) : (Fin N × Fin N → ℝ) ≃ₗ[ℝ] (Fin N × Fin N → ℝ) :=
  let M_U : Matrix (Fin N) (Fin N) ℂ := U
  LinearEquiv.ofLinearMap
    { toFun := fun g ↦ gueCoordOfMatrix N (M_U * gaussianEnsemble 2 N g * M_Uᴴ)
      map_add' := fun _ _ ↦ by
        rw [gaussianEnsemble_two_add, Matrix.mul_add, Matrix.add_mul, gueCoordOfMatrix_add]
      map_smul' := fun _ _ ↦ by
        simp only [RingHom.id_apply, gaussianEnsemble_two_smul, Matrix.mul_smul, Matrix.smul_mul,
          gueCoordOfMatrix_smul] }
    { toFun := fun g ↦ gueCoordOfMatrix N (M_Uᴴ * gaussianEnsemble 2 N g * M_U)
      map_add' := fun _ _ ↦ by
        rw [gaussianEnsemble_two_add, Matrix.mul_add, Matrix.add_mul, gueCoordOfMatrix_add]
      map_smul' := fun _ _ ↦ by
        simp only [RingHom.id_apply, gaussianEnsemble_two_smul, Matrix.mul_smul, Matrix.smul_mul,
          gueCoordOfMatrix_smul] }
    (by
      apply LinearMap.ext; intro g
      have hherm : (M_Uᴴ * gaussianEnsemble 2 N g * M_U).IsHermitian := by
        simpa [Matrix.conjTranspose_conjTranspose] using
          isHermitian_conj_unitary M_Uᴴ (isHermitian_gaussianEnsemble 2 N g)
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
      rw [gaussianEnsemble_gueCoordOfMatrix hN hherm,
        show M_U * (M_Uᴴ * gaussianEnsemble 2 N g * M_U) * M_Uᴴ =
          (M_U * M_Uᴴ) * gaussianEnsemble 2 N g * (M_U * M_Uᴴ) by simp only [Matrix.mul_assoc],
        unitary_mul_ct U, Matrix.one_mul, Matrix.mul_one, gueCoordOfMatrix_gaussianEnsemble hN])
    (by
      apply LinearMap.ext; intro g
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
      rw [gaussianEnsemble_gueCoordOfMatrix hN
          (isHermitian_conj_unitary M_U (isHermitian_gaussianEnsemble 2 N g)),
        show M_Uᴴ * (M_U * gaussianEnsemble 2 N g * M_Uᴴ) * M_U =
          (M_Uᴴ * M_U) * gaussianEnsemble 2 N g * (M_Uᴴ * M_U) by simp only [Matrix.mul_assoc],
        unitary_ct_mul U, Matrix.one_mul, Matrix.mul_one, gueCoordOfMatrix_gaussianEnsemble hN])

/-- Action of `gueConjLinearEquiv` on the underlying GUE matrix. -/
theorem gaussianEnsemble_gueConjLinearEquiv {N : ℕ} (hN : 0 < N)
    (U : Matrix.unitaryGroup (Fin N) ℂ) (g : Fin N × Fin N → ℝ) :
    gaussianEnsemble 2 N (gueConjLinearEquiv hN U g) =
      (U : Matrix (Fin N) (Fin N) ℂ) * gaussianEnsemble 2 N g *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ :=
  gaussianEnsemble_gueCoordOfMatrix hN
    (isHermitian_conj_unitary (U : Matrix (Fin N) (Fin N) ℂ) (isHermitian_gaussianEnsemble 2 N g))

/-- Unitary conjugation preserves the standard GUE Gaussian measure `gaussianMatrixMeasure N`. -/
theorem measurePreserving_gueConj {N : ℕ} (hN : 0 < N)
    (U : Matrix.unitaryGroup (Fin N) ℂ) :
    MeasurePreserving
      (gueConjLinearEquiv hN U).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
      (gaussianMatrixMeasure N) (gaussianMatrixMeasure N) := by
  let φ := gueConjLinearEquiv hN U
  let M_U : Matrix (Fin N) (Fin N) ℂ := U
  have hnorm_sq (g) : ∑ p : Fin N × Fin N, φ g p ^ 2 = ∑ p : Fin N × Fin N, g p ^ 2 := by
    rw [← trace_sq_gaussianEnsemble_two hN (φ g), ← trace_sq_gaussianEnsemble_two hN g]; congr 2
    rw [gaussianEnsemble_gueConjLinearEquiv hN U g,
      show (M_U * gaussianEnsemble 2 N g * M_Uᴴ) * (M_U * gaussianEnsemble 2 N g * M_Uᴴ) =
        M_U * gaussianEnsemble 2 N g * (M_Uᴴ * M_U) * gaussianEnsemble 2 N g * M_Uᴴ by
        simp only [Matrix.mul_assoc],
      unitary_ct_mul U, Matrix.mul_one,
      show M_U * gaussianEnsemble 2 N g * gaussianEnsemble 2 N g * M_Uᴴ =
        M_U * (gaussianEnsemble 2 N g * gaussianEnsemble 2 N g) * M_Uᴴ by
        simp only [Matrix.mul_assoc],
      Matrix.trace_mul_cycle, unitary_ct_mul U, Matrix.one_mul]
  let e := WithLp.linearEquiv 2 ℝ (Fin N × Fin N → ℝ)
  let L : EuclideanSpace ℝ (Fin N × Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N × Fin N) :=
    { (e.trans φ).trans e.symm with
      norm_map' := fun x ↦ by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
        simp only [LinearEquiv.trans_apply, Real.norm_eq_abs, sq_abs]; exact hnorm_sq (e x) }
  have hmeas_φ : Measurable φ := φ.toContinuousLinearEquiv.continuous.measurable
  refine ⟨hmeas_φ, ?_⟩
  have hback : (stdGaussian (EuclideanSpace ℝ (Fin N × Fin N))).map WithLp.ofLp =
      gaussianMatrixMeasure N := by
    rw [← show (gaussianMatrixMeasure N).map (WithLp.toLp 2) =
      stdGaussian (EuclideanSpace ℝ (Fin N × Fin N)) from by
        rw [gaussianMatrixMeasure_def]; exact map_pi_eq_stdGaussian,
      Measure.map_map (by fun_prop) (by fun_prop)]; exact Measure.map_id
  change (gaussianMatrixMeasure N).map φ = gaussianMatrixMeasure N
  calc (gaussianMatrixMeasure N).map φ
      = ((stdGaussian (EuclideanSpace ℝ (Fin N × Fin N))).map WithLp.ofLp).map φ := by rw [hback]
    _ = ((stdGaussian (EuclideanSpace ℝ (Fin N × Fin N))).map L).map WithLp.ofLp := by
        rw [Measure.map_map hmeas_φ (by fun_prop),
          Measure.map_map (by fun_prop) L.continuous.measurable]
        rfl
    _ = gaussianMatrixMeasure N := by rw [stdGaussian_map L, hback]

private lemma charpoly_conj_unitary {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    ((U : Matrix (Fin N) (Fin N) ℂ) * A * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ).charpoly =
      A.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, unitary_ct_mul U, Matrix.one_mul]

/-- Every Hermitian matrix is unitarily conjugate to the diagonal matrix of its ordered
eigenvalues `eigenvalues₀`. -/
theorem exists_unitary_conj_diagonal {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) :
    ∃ U : Matrix.unitaryGroup (Fin N) ℂ,
      (U : Matrix (Fin N) (Fin N) ℂ) * A * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ =
        Matrix.diagonal fun j : Fin N ↦
          (hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm) : ℂ) := by
  let e : Fin N ≃ Fin (Fintype.card (Fin N)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))).symm
  let σ : Equiv.Perm (Fin N) := e.trans (Fin.castOrderIso (Fintype.card_fin N)).toEquiv
  let P : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j ↦ if σ j = i then 1 else 0
  have hP_unit : P ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]; ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hterm (k : Fin N) : P i k * Pᴴ k j =
        if k = σ.symm i then (if i = j then (1 : ℂ) else 0) else 0 := by
      rw [Matrix.conjTranspose_apply]; simp only [P, Matrix.of_apply]
      by_cases hk : k = σ.symm i
      · subst hk; simp
      · have hne : σ k ≠ i := fun h ↦ hk (σ.symm_apply_eq.mpr h.symm).symm; simp [hk, hne]
    simp_rw [hterm, Finset.sum_ite_eq']; simp
  let U₁ : Matrix.unitaryGroup (Fin N) ℂ := hA.eigenvectorUnitary
  refine ⟨⟨P, hP_unit⟩ * U₁⁻¹, ?_⟩
  have hspec : (U₁ : Matrix (Fin N) (Fin N) ℂ)ᴴ * A * (U₁ : Matrix (Fin N) (Fin N) ℂ) =
      Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
    have h := hA.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h
    conv_lhs => rw [h]
    let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)
    rw [Matrix.star_eq_conjTranspose,
      show (U₁ : Matrix (Fin N) (Fin N) ℂ)ᴴ * ((U₁ : Matrix (Fin N) (Fin N) ℂ) * D *
          (U₁ : Matrix (Fin N) (Fin N) ℂ)ᴴ) * (U₁ : Matrix (Fin N) (Fin N) ℂ) =
        ((U₁ : Matrix (Fin N) (Fin N) ℂ)ᴴ * (U₁ : Matrix (Fin N) (Fin N) ℂ)) * D *
          ((U₁ : Matrix (Fin N) (Fin N) ℂ)ᴴ * (U₁ : Matrix (Fin N) (Fin N) ℂ)) by
        simp only [Matrix.mul_assoc],
      unitary_ct_mul U₁, Matrix.one_mul, Matrix.mul_one]
  have hU_coe : ((⟨P, hP_unit⟩ * U₁⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) :
      Matrix (Fin N) (Fin N) ℂ) = P * (U₁ : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
    change P * star (U₁ : Matrix (Fin N) (Fin N) ℂ) = _; rw [Matrix.star_eq_conjTranspose]
  rw [hU_coe, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    show P * (U₁ : Matrix (Fin N) (Fin N) ℂ)ᴴ * A * ((U₁ : Matrix (Fin N) (Fin N) ℂ) * Pᴴ) =
      P * ((U₁ : Matrix (Fin N) (Fin N) ℂ)ᴴ * A * (U₁ : Matrix (Fin N) (Fin N) ℂ)) * Pᴴ by
      simp only [Matrix.mul_assoc], hspec]
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, P,
    Matrix.of_apply, Function.comp_apply]
  have hrow (k : Fin N) : (∑ x : Fin N, (if σ x = i then (1 : ℂ) else 0) *
      if x = k then (RCLike.ofReal (hA.eigenvalues x) : ℂ) else 0) =
      if σ k = i then (RCLike.ofReal (hA.eigenvalues k) : ℂ) else 0 := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro x _ hxk; simp [hxk]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  simp_rw [hrow]
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, star_one, mul_one, Matrix.IsHermitian.eigenvalues]
      congr 2; exact show e (σ.symm i) = i.cast (Fintype.card_fin N).symm by simp [σ]
    · rw [ite_eq_right hij, ite_eq_right hij, star_zero, mul_zero]
  · intro k _ hki
    have hne : σ k ≠ i := fun h ↦ hki (σ.symm_apply_eq.mpr h.symm).symm; simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Two Hermitian matrices with equal characteristic polynomials are unitarily conjugate. -/
theorem exists_unitary_conj_of_charpoly_eq {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hchar : A.charpoly = B.charpoly) :
    ∃ U : Matrix.unitaryGroup (Fin N) ℂ,
      (U : Matrix (Fin N) (Fin N) ℂ) * A * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ = B := by
  obtain ⟨U₁, hU₁⟩ := exists_unitary_conj_diagonal hA
  obtain ⟨U₂, hU₂⟩ := exists_unitary_conj_diagonal hB
  refine ⟨U₂⁻¹ * U₁, ?_⟩
  have hcoe : ((U₂⁻¹ * U₁ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) =
      (U₂ : Matrix (Fin N) (Fin N) ℂ)ᴴ * (U₁ : Matrix (Fin N) (Fin N) ℂ) := by
    change star (U₂ : Matrix (Fin N) (Fin N) ℂ) * _ = _; rw [Matrix.star_eq_conjTranspose]
  rw [hcoe, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    show (U₂ : Matrix (Fin N) (Fin N) ℂ)ᴴ * (U₁ : Matrix (Fin N) (Fin N) ℂ) * A *
        ((U₁ : Matrix (Fin N) (Fin N) ℂ)ᴴ * (U₂ : Matrix (Fin N) (Fin N) ℂ)) =
      (U₂ : Matrix (Fin N) (Fin N) ℂ)ᴴ *
        ((U₁ : Matrix (Fin N) (Fin N) ℂ) * A * (U₁ : Matrix (Fin N) (Fin N) ℂ)ᴴ) *
        (U₂ : Matrix (Fin N) (Fin N) ℂ) by simp only [Matrix.mul_assoc],
    hU₁, eigenvalues₀_eq_of_charpoly_eq hA hB hchar, ← hU₂,
    show (U₂ : Matrix (Fin N) (Fin N) ℂ)ᴴ * ((U₂ : Matrix (Fin N) (Fin N) ℂ) * B *
        (U₂ : Matrix (Fin N) (Fin N) ℂ)ᴴ) * (U₂ : Matrix (Fin N) (Fin N) ℂ) =
      ((U₂ : Matrix (Fin N) (Fin N) ℂ)ᴴ * (U₂ : Matrix (Fin N) (Fin N) ℂ)) * B *
        ((U₂ : Matrix (Fin N) (Fin N) ℂ)ᴴ * (U₂ : Matrix (Fin N) (Fin N) ℂ)) by
      simp only [Matrix.mul_assoc],
    unitary_ct_mul U₂, Matrix.one_mul, Matrix.mul_one]

/-- **Unitary invariance of `A + √t GUE(N)`**: the expectation of any function of the ordered
eigenvalues of `A + √t G` depends on `A` only through its ordered eigenvalues. -/
theorem integral_eigenvalues_add_gue_eq_diagonal {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {t : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : (Fin N → ℝ) → E) :
    ∫ g, f (fun j : Fin N ↦
        (hA.add ((isHermitian_gaussianEnsemble 2 N g).smul
          (Complex.conj_ofReal (Real.sqrt t)))).eigenvalues₀ (j.cast (Fintype.card_fin N).symm))
      ∂gaussianMatrixMeasure N =
    ∫ g, f (fun j : Fin N ↦
        ((isHermitian_diag_ofReal fun k : Fin N ↦
            hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm)).add
          ((isHermitian_gaussianEnsemble 2 N g).smul
            (Complex.conj_ofReal (Real.sqrt t)))).eigenvalues₀
              (j.cast (Fintype.card_fin N).symm))
      ∂gaussianMatrixMeasure N := by
  obtain ⟨U, hU⟩ := exists_unitary_conj_diagonal hA
  let T := (gueConjLinearEquiv hN U).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  let hD := isHermitian_diag_ofReal fun k : Fin N ↦
    hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm)
  have hT_eq (g) :
      (hA.add ((isHermitian_gaussianEnsemble 2 N g).smul
        (Complex.conj_ofReal (Real.sqrt t)))).eigenvalues₀ =
      (hD.add ((isHermitian_gaussianEnsemble 2 N (T g)).smul
        (Complex.conj_ofReal (Real.sqrt t)))).eigenvalues₀ := by
    refine eigenvalues₀_eq_of_charpoly_eq _ _ ?_
    rw [← charpoly_conj_unitary U]; congr 1
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hU]; congr 2
    exact (gaussianEnsemble_gueConjLinearEquiv hN U g).symm
  have hfun : (fun g ↦ f (fun j : Fin N ↦
      (hA.add ((isHermitian_gaussianEnsemble 2 N g).smul
        (Complex.conj_ofReal (Real.sqrt t)))).eigenvalues₀ (j.cast (Fintype.card_fin N).symm))) =
      fun g ↦ f (fun j : Fin N ↦
        (hD.add ((isHermitian_gaussianEnsemble 2 N (T g)).smul
          (Complex.conj_ofReal (Real.sqrt t)))).eigenvalues₀
            (j.cast (Fintype.card_fin N).symm)) := by ext g; simp [hT_eq g]
  rw [hfun]
  exact (measurePreserving_gueConj hN U).integral_comp' (g := fun g ↦ f (fun j : Fin N ↦
    (hD.add ((isHermitian_gaussianEnsemble 2 N g).smul
      (Complex.conj_ofReal (Real.sqrt t)))).eigenvalues₀ (j.cast (Fintype.card_fin N).symm)))

/-- The ordered eigenvalues of a real diagonal matrix `diag(b)` are a permutation of `b`. -/
theorem exists_perm_eigenvalues₀_diagonal {N : ℕ} (b : Fin N → ℝ) :
    ∃ σ : Equiv.Perm (Fin N),
      (fun j : Fin N ↦ (isHermitian_diag_ofReal b).eigenvalues₀
        (j.cast (Fintype.card_fin N).symm)) = b ∘ σ := by
  let hD := isHermitian_diag_ofReal b
  let τ : Equiv.Perm (Fin N) := Tuple.sort fun j ↦ -b j
  refine ⟨τ, ?_⟩
  have hanti : Antitone (b ∘ τ) := fun i j hij ↦ by
    simpa [Function.comp_apply] using Tuple.monotone_sort (fun k ↦ -b k) hij
  have hchar : (Matrix.diagonal fun j : Fin N ↦ (b j : ℂ)).charpoly.roots =
      Multiset.map (fun k : Fin (Fintype.card (Fin N)) ↦
        ((b (τ (k.cast (Fintype.card_fin N))) : ℝ) : ℂ)) Finset.univ.val := by
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    let e : Fin (Fintype.card (Fin N)) ≃ Fin N :=
      (Fin.castOrderIso (Fintype.card_fin N)).toEquiv.trans τ
    have he : Multiset.map ((fun j : Fin N ↦ ((b j : ℝ) : ℂ)) ∘ e) Finset.univ.val =
        Multiset.map (fun j : Fin N ↦ ((b j : ℝ) : ℂ)) Finset.univ.val := by
      rw [← Multiset.map_map, show Multiset.map e Finset.univ.val = Finset.univ.val from
        congr_arg Finset.val (Finset.map_univ_equiv e)]
    simpa [e, Function.comp_def] using he.symm
  have h1 := hD.sort_roots_charpoly_eq_eigenvalues₀; rw [hchar, Multiset.map_map] at h1
  have hanti' : Antitone (fun k : Fin (Fintype.card (Fin N)) ↦
      b (τ (k.cast (Fintype.card_fin N)))) := fun _ _ hij ↦ hanti hij
  have hsort : List.ofFn hD.eigenvalues₀ =
      List.ofFn (fun k : Fin (Fintype.card (Fin N)) ↦ b (τ (k.cast (Fintype.card_fin N)))) := by
    rw [← h1, Fin.univ_val_map, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hanti'.sortedGE_ofFn
  ext j; simpa using congr_fun (List.ofFn_inj.mp hsort) (j.cast (Fintype.card_fin N).symm)

end UnitaryInvariance

/-! ### Euclidean Gaussian heat semigroup -/

section HeatSemigroup

/-- Product standard Gaussian probability measure on `ι → ℝ`. -/
def stdGaussPi (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι ↦ gaussianReal 0 1

/-- Expansion of `stdGaussPi` as a product measure. -/
theorem stdGaussPi_eq_pi (ι : Type*) [Fintype ι] :
    stdGaussPi ι = Measure.pi fun _ : ι ↦ gaussianReal 0 1 := by rfl

/-- `stdGaussPi` is a probability measure. -/
instance isProbabilityMeasure_stdGaussPi (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (stdGaussPi ι) := by unfold stdGaussPi; infer_instance

variable {ι : Type*} [Fintype ι]

/-- One-dimensional Gaussian heat kernel of variance `t`. -/
private def heatKernel1D (t u : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(u ^ 2) / (2 * t))

/-- Product Gaussian heat kernel of variance `t` on `ι → ℝ`. -/
def heatKernel (t : ℝ) (x y : ι → ℝ) : ℝ := ∏ q : ι, heatKernel1D t (y q - x q)

/-- Explicit product formula for `heatKernel`. -/
theorem heatKernel_eq_prod (t : ℝ) (x y : ι → ℝ) :
    heatKernel t x y =
      ∏ q : ι, (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-((y q - x q) ^ 2) / (2 * t)) := by rfl

/-- Euclidean Gaussian heat semigroup `(e^{(t/2) Δ} ψ)(x) = E[ψ(x + √t g)]`. -/
def heatSemigroup (ψ : (ι → ℝ) → ℝ) (t : ℝ) (x : ι → ℝ) : ℝ :=
  ∫ g, ψ (x + Real.sqrt t • g) ∂stdGaussPi ι

/-- Evaluation formula for `heatSemigroup`. -/
theorem heatSemigroup_apply (ψ : (ι → ℝ) → ℝ) (t : ℝ) (x : ι → ℝ) :
    heatSemigroup ψ t x = ∫ g, ψ (x + Real.sqrt t • g) ∂stdGaussPi ι := by rfl

/-- At `t = 0`, `heatSemigroup ψ 0 x = ψ x`. -/
@[simp] theorem heatSemigroup_zero (ψ : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    heatSemigroup ψ 0 x = ψ x := by
  simp [heatSemigroup]

/-- First spatial partial derivative `∂_{x_p} (heatSemigroup ψ t x)` via Gaussian Stein weight. -/
def heatD1 (ψ : (ι → ℝ) → ℝ) (p : ι) (t : ℝ) (x : ι → ℝ) : ℝ :=
  (Real.sqrt t)⁻¹ * ∫ g, g p * ψ (x + Real.sqrt t • g) ∂stdGaussPi ι

/-- Second spatial partial derivative `∂²_{x_p} (heatSemigroup ψ t x)` via Hermite weight. -/
def heatD2 (ψ : (ι → ℝ) → ℝ) (p : ι) (t : ℝ) (x : ι → ℝ) : ℝ :=
  t⁻¹ * ∫ g, (g p ^ 2 - 1) * ψ (x + Real.sqrt t • g) ∂stdGaussPi ι

/-- Time derivative `(1/2) Δ (heatSemigroup ψ t x)`. -/
def heatDt (ψ : (ι → ℝ) → ℝ) (t : ℝ) (x : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ p : ι, heatD2 ψ p t x

/-- Expansion of `heatDt` in terms of `heatD2`. -/
theorem heatDt_apply (ψ : (ι → ℝ) → ℝ) (t : ℝ) (x : ι → ℝ) :
    heatDt ψ t x = (1 / 2 : ℝ) * ∑ p : ι, heatD2 ψ p t x := by rfl

private lemma heatKernel_pos {t : ℝ} (ht : 0 < t) (x y : ι → ℝ) : 0 < heatKernel t x y :=
  Finset.prod_pos fun _ _ ↦ by unfold heatKernel1D; positivity

private lemma continuous_heatKernel_y (t : ℝ) (x : ι → ℝ) :
    Continuous (fun y : ι → ℝ ↦ heatKernel t x y) := by unfold heatKernel heatKernel1D; fun_prop

/-- Change of variables between `stdGaussPi ι` and Lebesgue integration against `heatKernel t x`. -/
theorem integral_stdGaussPi_eq_heatKernel {t : ℝ} (ht : 0 < t) (x : ι → ℝ)
    (F : (ι → ℝ) → ℝ) :
    ∫ g, F g ∂stdGaussPi ι =
      ∫ y : ι → ℝ, heatKernel t x y * F ((Real.sqrt t)⁻¹ • (y - x)) := by
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have h1 : ∫ g, F g ∂stdGaussPi ι =
      ∫ g : ι → ℝ, (∏ q : ι, gaussianPDFReal 0 1 (g q)) * F g := by
    rw [stdGaussPi, pi_gaussianReal_eq_withDensity,
      show (Measure.pi fun _ : ι ↦ (volume : Measure ℝ)) = (volume : Measure (ι → ℝ)) from rfl,
      integral_withDensity_eq_integral_toReal_smul
        (measurable_prod_gaussianPDFReal ι).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_); dsimp only
    rw [ENNReal.toReal_ofReal (prod_gaussianPDFReal_pos ι g).le, smul_eq_mul]
  rw [h1, show ∫ y : ι → ℝ, heatKernel t x y * F ((Real.sqrt t)⁻¹ • (y - x)) =
      ∫ y : ι → ℝ, heatKernel t x (x + y) * F ((Real.sqrt t)⁻¹ • y) by
      simpa [add_sub_cancel_left] using (integral_add_left_eq_self
        (μ := (volume : Measure (ι → ℝ)))
        (fun y : ι → ℝ ↦ heatKernel t x y * F ((Real.sqrt t)⁻¹ • (y - x))) x).symm]
  have hscale := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (ι → ℝ)))
    (fun y : ι → ℝ ↦ heatKernel t x (x + y) * F ((Real.sqrt t)⁻¹ • y)) (Real.sqrt t) (hR := hst.le)
  simp only [Module.finrank_pi, smul_eq_mul, smul_smul, inv_mul_cancel₀ hst.ne', one_smul] at hscale
  rw [show ∫ y : ι → ℝ, heatKernel t x (x + y) * F ((Real.sqrt t)⁻¹ • y) =
      (Real.sqrt t) ^ Fintype.card ι *
        ∫ g : ι → ℝ, heatKernel t x (x + Real.sqrt t • g) * F g by
      rw [hscale, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hst.ne'), one_mul],
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_); dsimp only
  rw [← mul_assoc]; congr 1; unfold heatKernel
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, heatKernel1D]
  rw [gaussianPDFReal_zero_one, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    mul_inv, mul_pow, Real.sq_sqrt ht.le,
    show -(t * g q ^ 2) / (2 * t) = -(g q ^ 2 / 2) by field_simp [ht.ne']]
  field_simp [hst.ne']

private lemma heatSemigroup_eq_integral {ψ : (ι → ℝ) → ℝ} {t : ℝ} (ht : 0 < t) (x : ι → ℝ) :
    heatSemigroup ψ t x = ∫ y : ι → ℝ, heatKernel t x y * ψ y := by
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  rw [heatSemigroup, integral_stdGaussPi_eq_heatKernel ht x]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
  rw [smul_smul, mul_inv_cancel₀ hst, one_smul, add_sub_cancel]

private lemma heatD1_eq_integral {ψ : (ι → ℝ) → ℝ} (p : ι) {t : ℝ} (ht : 0 < t) (x : ι → ℝ) :
    heatD1 ψ p t x = ∫ y : ι → ℝ, ((y p - x p) / t) * heatKernel t x y * ψ y := by
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  rw [heatD1, integral_stdGaussPi_eq_heatKernel ht x, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
  rw [smul_smul, mul_inv_cancel₀ hst, one_smul, add_sub_cancel]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have hsq : (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ = t⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt ht.le]
  calc _ = ((Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ * (y p - x p)) * heatKernel t x y * ψ y := by ring
    _ = _ := by rw [hsq]; ring

private lemma heatD2_eq_integral {ψ : (ι → ℝ) → ℝ} (p : ι) {t : ℝ} (ht : 0 < t) (x : ι → ℝ) :
    heatD2 ψ p t x =
      ∫ y : ι → ℝ, ((y p - x p) ^ 2 / t ^ 2 - t⁻¹) * heatKernel t x y * ψ y := by
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  rw [heatD2, integral_stdGaussPi_eq_heatKernel ht x, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
  rw [smul_smul, mul_inv_cancel₀ hst, one_smul, add_sub_cancel]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt ht.le]; ring

private lemma abs_integral_weighted_le {ψ w : (ι → ℝ) → ℝ} {M : ℝ} (hψ_bdd : ∀ y, |ψ y| ≤ M)
    (hw_int : Integrable (fun g ↦ |w g|) (stdGaussPi ι)) (t : ℝ) (x : ι → ℝ) :
    |∫ g, w g * ψ (x + Real.sqrt t • g) ∂stdGaussPi ι| ≤ M * ∫ g, |w g| ∂stdGaussPi ι := by
  rw [← Real.norm_eq_abs]
  calc ‖∫ g, w g * ψ (x + Real.sqrt t • g) ∂stdGaussPi ι‖
      ≤ ∫ g, ‖w g * ψ (x + Real.sqrt t • g)‖ ∂stdGaussPi ι := norm_integral_le_integral_norm _
    _ ≤ ∫ g, M * |w g| ∂stdGaussPi ι :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (hw_int.const_mul M)
          (ae_of_all _ fun g ↦ by
            dsimp only; rw [Real.norm_eq_abs, abs_mul]
            exact (mul_le_mul_of_nonneg_left (hψ_bdd _) (abs_nonneg _)).trans_eq (mul_comm _ _))
    _ = M * ∫ g, |w g| ∂stdGaussPi ι := integral_const_mul _ _

private lemma continuous_integral_weighted {ψ w : (ι → ℝ) → ℝ} (hψ_cont : Continuous ψ)
    (hw_cont : Continuous w) {M : ℝ} (hψ_bdd : ∀ y, |ψ y| ≤ M)
    (hw_int : Integrable (fun g ↦ |w g|) (stdGaussPi ι)) :
    Continuous (fun q : ℝ × (ι → ℝ) ↦ ∫ g, w g * ψ (q.2 + Real.sqrt q.1 • g) ∂stdGaussPi ι) :=
  continuous_of_dominated (bound := fun g ↦ M * |w g|)
    (fun q ↦ (by fun_prop : Continuous fun g : ι → ℝ ↦
      w g * ψ (q.2 + Real.sqrt q.1 • g)).aestronglyMeasurable)
    (fun _ ↦ ae_of_all _ fun g ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hψ_bdd _) (abs_nonneg _)).trans_eq (mul_comm _ _))
    (hw_int.const_mul M) (ae_of_all _ fun _ ↦ by fun_prop)

private lemma integrable_abs_coord (p : ι) : Integrable (fun g : ι → ℝ ↦ |g p|) (stdGaussPi ι) :=
  integrable_comp_eval (i := p) (μ := fun _ : ι ↦ gaussianReal 0 1)
    ((memLp_id_gaussianReal 1).integrable le_rfl).norm

private lemma integrable_abs_coord_sq_sub_one (p : ι) :
    Integrable (fun g : ι → ℝ ↦ |g p ^ 2 - 1|) (stdGaussPi ι) :=
  ((integrable_comp_eval (i := p) (μ := fun _ : ι ↦ gaussianReal 0 1)
    (memLp_id_gaussianReal 2).integrable_sq).sub (integrable_const 1)).norm

/-- Uniform `L∞` contraction bound for `heatSemigroup`. -/
theorem abs_heatSemigroup_le {ψ : (ι → ℝ) → ℝ} {M : ℝ} (hψ_bdd : ∀ y, |ψ y| ≤ M)
    (t : ℝ) (x : ι → ℝ) : |heatSemigroup ψ t x| ≤ M := by
  simpa [heatSemigroup] using abs_integral_weighted_le (w := fun _ ↦ 1) hψ_bdd (by simp) t x

/-- Uniform gradient bound for `heatD1` at `t > 0`. -/
theorem abs_heatD1_le {ψ : (ι → ℝ) → ℝ} {M : ℝ} (hψ_bdd : ∀ y, |ψ y| ≤ M)
    (p : ι) {t : ℝ} (ht : 0 < t) (x : ι → ℝ) :
    |heatD1 ψ p t x| ≤ (Real.sqrt t)⁻¹ * (M * ∫ g, |g p| ∂stdGaussPi ι) := by
  rw [heatD1, abs_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr ht))]
  gcongr; exact abs_integral_weighted_le hψ_bdd (integrable_abs_coord p) t x

/-- Uniform second-derivative bound for `heatD2` at `t > 0`. -/
theorem abs_heatD2_le {ψ : (ι → ℝ) → ℝ} {M : ℝ} (hψ_bdd : ∀ y, |ψ y| ≤ M)
    (p : ι) {t : ℝ} (ht : 0 < t) (x : ι → ℝ) :
    |heatD2 ψ p t x| ≤ t⁻¹ * (M * ∫ g, |g p ^ 2 - 1| ∂stdGaussPi ι) := by
  rw [heatD2, abs_mul, abs_of_pos (inv_pos.mpr ht)]
  gcongr; exact abs_integral_weighted_le hψ_bdd (integrable_abs_coord_sq_sub_one p) t x

/-- Joint continuity of `(t, x) ↦ heatSemigroup ψ t x` for bounded continuous `ψ`. -/
theorem continuous_heatSemigroup {ψ : (ι → ℝ) → ℝ} (hψ_cont : Continuous ψ)
    {M : ℝ} (hψ_bdd : ∀ y, |ψ y| ≤ M) :
    Continuous (fun q : ℝ × (ι → ℝ) ↦ heatSemigroup ψ q.1 q.2) := by
  simpa [heatSemigroup] using continuous_integral_weighted (w := fun _ ↦ 1) hψ_cont
    continuous_const hψ_bdd (by simp)

/-- Joint continuity of `(t, x) ↦ heatD1 ψ p t x` on `(0, ∞) × (ι → ℝ)`. -/
theorem continuousOn_heatD1 {ψ : (ι → ℝ) → ℝ} (hψ_cont : Continuous ψ)
    {M : ℝ} (hψ_bdd : ∀ y, |ψ y| ≤ M) (p : ι) :
    ContinuousOn (fun q : ℝ × (ι → ℝ) ↦ heatD1 ψ p q.1 q.2) (Ioi (0 : ℝ) ×ˢ univ) :=
  ((Real.continuous_sqrt.comp continuous_fst).continuousOn.inv₀ fun q (hq : q ∈ Ioi 0 ×ˢ univ) ↦
    (Real.sqrt_pos.mpr hq.1).ne').mul
    (continuous_integral_weighted hψ_cont (continuous_apply p) hψ_bdd
      (integrable_abs_coord p)).continuousOn

/-- Joint continuity of `(t, x) ↦ heatD2 ψ p t x` on `(0, ∞) × (ι → ℝ)`. -/
theorem continuousOn_heatD2 {ψ : (ι → ℝ) → ℝ} (hψ_cont : Continuous ψ)
    {M : ℝ} (hψ_bdd : ∀ y, |ψ y| ≤ M) (p : ι) :
    ContinuousOn (fun q : ℝ × (ι → ℝ) ↦ heatD2 ψ p q.1 q.2) (Ioi (0 : ℝ) ×ˢ univ) :=
  (continuous_fst.continuousOn.inv₀ fun q (hq : q ∈ Ioi 0 ×ˢ univ) ↦ hq.1.ne').mul
    (continuous_integral_weighted hψ_cont (((continuous_apply p).pow 2).sub continuous_const)
      hψ_bdd (integrable_abs_coord_sq_sub_one p)).continuousOn

private def domPi (t₀ : ℝ) (x₀ y : ι → ℝ) : ℝ :=
  ∏ q : ι, (1 + |y q - x₀ q|) ^ 2 * Real.exp (-(1 / (8 * t₀)) * (y q - x₀ q) ^ 2)

private lemma domPi_nonneg (t₀ : ℝ) (x₀ y : ι → ℝ) : 0 ≤ domPi t₀ x₀ y :=
  Finset.prod_nonneg fun _ _ ↦ by positivity

private lemma integrable_domPi {t₀ : ℝ} (ht₀ : 0 < t₀) (x₀ : ι → ℝ) :
    Integrable (domPi t₀ x₀) := by
  have h1d (a : ℝ) : Integrable (fun u : ℝ ↦ (1 + |u - a|) ^ 2 *
      Real.exp (-(1 / (8 * t₀)) * (u - a) ^ 2)) := by
    have hc : 0 < 1 / (8 * t₀) := by positivity
    have h1 : Integrable (fun u : ℝ ↦ |u| * Real.exp (-(1 / (8 * t₀)) * u ^ 2)) :=
      (integrable_mul_exp_neg_mul_sq hc).norm.congr (ae_of_all _ fun u ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)])
    have h2 : Integrable (fun u : ℝ ↦ u ^ 2 * Real.exp (-(1 / (8 * t₀)) * u ^ 2)) := by
      simpa [Real.rpow_two] using integrable_rpow_mul_exp_neg_mul_sq hc (by norm_num : (-1 : ℝ) < 2)
    have h0 : Integrable (fun u : ℝ ↦ (1 + |u|) ^ 2 *
        Real.exp (-(1 / (8 * t₀)) * u ^ 2)) :=
      (((integrable_exp_neg_mul_sq hc).add (h1.const_mul 2)).add h2).congr
        (ae_of_all _ fun u ↦ by
          dsimp only [Pi.add_apply]; have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
          calc _ = (1 + 2 * |u| + u ^ 2) * Real.exp (-(1 / (8 * t₀)) * u ^ 2) := by ring
            _ = (1 + 2 * |u| + |u| ^ 2) * Real.exp (-(1 / (8 * t₀)) * u ^ 2) := by rw [hsq]
            _ = _ := by ring)
    exact h0.comp_sub_right a
  exact Integrable.fintype_prod (μ := fun _ : ι ↦ (volume : Measure ℝ)) fun q ↦ h1d (x₀ q)

private lemma heatKernel_bounds {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht_lo : t₀ / 2 < t) (ht_hi : t < 2 * t₀)
    {x₀ x : ι → ℝ} (hx : ‖x - x₀‖ < 1) (y : ι → ℝ) :
    let C₀ := ((Real.sqrt (Real.pi * t₀))⁻¹ * Real.exp (1 / t₀)) ^ Fintype.card ι
    heatKernel t x y ≤ C₀ * domPi t₀ x₀ y ∧
      ∀ p : ι, |((y p - x p) / t) * heatKernel t x y| ≤ C₀ * (2 / t₀) * domPi t₀ x₀ y ∧
        |((y p - x p) ^ 2 / t ^ 2 - t⁻¹) * heatKernel t x y| ≤
          C₀ * (4 / t₀ ^ 2 + 2 / t₀) * domPi t₀ x₀ y := by
  classical
  have ht : 0 < t := by linarith
  have hK : heatKernel t x y ≤ ((Real.sqrt (Real.pi * t₀))⁻¹ * Real.exp (1 / t₀)) ^
      Fintype.card ι * ∏ q : ι, Real.exp (-(1 / (8 * t₀)) * (y q - x₀ q) ^ 2) := by
    unfold heatKernel; rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by unfold heatKernel1D; positivity) fun q _ ↦ ?_
    have hdiff : |(y q - x q) - (y q - x₀ q)| ≤ 1 := by
      rw [show (y q - x q) - (y q - x₀ q) = -(x q - x₀ q) by ring, abs_neg]
      exact (norm_le_pi_norm (x - x₀) q).trans hx.le
    have hsq : (y q - x₀ q) ^ 2 / 2 - 1 ≤ (y q - x q) ^ 2 := by
      have h1 : ((y q - x q) - (y q - x₀ q)) ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ((y q - x q) - (y q - x₀ q))]
      nlinarith [sq_nonneg ((y q - x₀ q) - 2 * (y q - x q))]
    have hexp : -((y q - x q) ^ 2) / (2 * t) ≤ 1 / t₀ + -(1 / (8 * t₀)) * (y q - x₀ q) ^ 2 := by
      have h1 : -((y q - x q) ^ 2) / (2 * t) ≤ -((y q - x₀ q) ^ 2 / 2 - 1) / (2 * t) := by gcongr
      have h3 : 1 / (2 * t) ≤ 1 / t₀ := by rw [one_div_le_one_div (by linarith) ht₀]; linarith
      have h4 : (y q - x₀ q) ^ 2 / (8 * t₀) ≤ (y q - x₀ q) ^ 2 / (4 * t) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
      linarith [show -((y q - x₀ q) ^ 2 / 2 - 1) / (2 * t) =
        1 / (2 * t) - (y q - x₀ q) ^ 2 / (4 * t) by ring,
        show -(1 / (8 * t₀)) * (y q - x₀ q) ^ 2 = -((y q - x₀ q) ^ 2 / (8 * t₀)) by ring]
    have hsr : (Real.sqrt (2 * Real.pi * t))⁻¹ ≤ (Real.sqrt (Real.pi * t₀))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos]))
    unfold heatKernel1D
    calc _ ≤ (Real.sqrt (Real.pi * t₀))⁻¹ *
          Real.exp (1 / t₀ + -(1 / (8 * t₀)) * (y q - x₀ q) ^ 2) :=
          mul_le_mul hsr (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le (by positivity)
      _ = _ := by rw [Real.exp_add]; ring
  have hsq_dom (p : ι) : (1 + |y p - x₀ p|) ^ 2 *
      ∏ r : ι, Real.exp (-(1 / (8 * t₀)) * (y r - x₀ r) ^ 2) ≤ domPi t₀ x₀ y := by
    unfold domPi; rw [Finset.prod_mul_distrib]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ (1 + |y r - x₀ r|) ^ 2) (Finset.mem_univ p)]
    exact le_mul_of_one_le_right (sq_nonneg _)
      (Finset.one_le_prod₀ fun r _ ↦ by nlinarith [abs_nonneg (y r - x₀ r)])
  have hinv : t⁻¹ ≤ 2 / t₀ := by rw [inv_eq_one_div, div_le_div_iff₀ ht ht₀]; linarith
  have hinv2 : (t ^ 2)⁻¹ ≤ 4 / t₀ ^ 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ (sq_pos_of_pos ht) (sq_pos_of_pos ht₀)]; nlinarith
  refine ⟨hK.trans <| mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
      (fun _ _ ↦ (Real.exp_pos _).le) fun q _ ↦
        le_mul_of_one_le_left (Real.exp_pos _).le (by nlinarith [abs_nonneg (y q - x₀ q)]))
      (by positivity), fun p ↦ ?_⟩
  have hy : |y p - x p| ≤ 1 + |y p - x₀ p| := by
    have hd : |x p - x₀ p| ≤ 1 := (norm_le_pi_norm (x - x₀) p).trans hx.le
    calc |y p - x p| = |(y p - x₀ p) - (x p - x₀ p)| := by ring_nf
      _ ≤ |y p - x₀ p| + |x p - x₀ p| := abs_sub _ _
      _ ≤ 1 + |y p - x₀ p| := by linarith
  have hwrap (c u : ℝ) (hc : 0 ≤ c) (hu : |u| ≤ c * (1 + |y p - x₀ p|) ^ 2) :
      |u * heatKernel t x y| ≤ ((Real.sqrt (Real.pi * t₀))⁻¹ * Real.exp (1 / t₀)) ^
        Fintype.card ι * c * domPi t₀ x₀ y := by
    rw [abs_mul, abs_of_pos (heatKernel_pos ht x y)]
    calc _ ≤ (c * (1 + |y p - x₀ p|) ^ 2) * (((Real.sqrt (Real.pi * t₀))⁻¹ * Real.exp (1 / t₀)) ^
            Fintype.card ι * ∏ q : ι, Real.exp (-(1 / (8 * t₀)) * (y q - x₀ q) ^ 2)) :=
          mul_le_mul hu hK (heatKernel_pos ht x y).le (by positivity)
      _ = ((Real.sqrt (Real.pi * t₀))⁻¹ * Real.exp (1 / t₀)) ^ Fintype.card ι * c *
            ((1 + |y p - x₀ p|) ^ 2 * ∏ q : ι, Real.exp (-(1 / (8 * t₀)) * (y q - x₀ q) ^ 2)) := by
          ring
      _ ≤ _ := by gcongr; exact hsq_dom p
  refine ⟨hwrap (2 / t₀) _ (by positivity) ?_, hwrap (4 / t₀ ^ 2 + 2 / t₀) _ (by positivity) ?_⟩
  · rw [abs_div, abs_of_pos ht, div_eq_mul_inv, mul_comm]
    exact mul_le_mul hinv (hy.trans (by nlinarith [abs_nonneg (y p - x₀ p)])) (abs_nonneg _)
      (by positivity)
  · have ha : |(y p - x p) ^ 2 / t ^ 2 - t⁻¹| ≤ (y p - x p) ^ 2 / t ^ 2 + t⁻¹ := by
      have hsub := abs_sub ((y p - x p) ^ 2 / t ^ 2) t⁻¹
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (y p - x p) ^ 2 / t ^ 2),
        abs_of_pos (inv_pos.mpr ht)] at hsub
      exact hsub
    have hsq : (y p - x p) ^ 2 ≤ (1 + |y p - x₀ p|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
    have hb : (y p - x p) ^ 2 / t ^ 2 ≤ (4 / t₀ ^ 2) * (1 + |y p - x₀ p|) ^ 2 := by
      rw [div_eq_mul_inv, mul_comm]; exact mul_le_mul hinv2 hsq (sq_nonneg _) (by positivity)
    have hc : t⁻¹ ≤ (2 / t₀) * (1 + |y p - x₀ p|) ^ 2 :=
      hinv.trans (le_mul_of_one_le_right (by positivity) (by nlinarith [abs_nonneg (y p - x₀ p)]))
    linarith

private lemma hasDerivAt_heatKernel1D_comp {τ u : ℝ → ℝ} {τ' u' r : ℝ}
    (hτ : HasDerivAt τ τ' r) (hu : HasDerivAt u u' r) (hτpos : 0 < τ r) :
    HasDerivAt (fun s ↦ heatKernel1D (τ s) (u s))
      (((1 / 2 : ℝ) * (u r ^ 2 / τ r ^ 2 - (τ r)⁻¹) * τ' - (u r / τ r) * u') *
        heatKernel1D (τ r) (u r)) r := by
  have hpi : 0 < 2 * Real.pi * τ r := by positivity
  have hsr : HasDerivAt (fun s ↦ (Real.sqrt (2 * Real.pi * τ s))⁻¹)
      (-(τ' / (2 * τ r)) * (Real.sqrt (2 * Real.pi * τ r))⁻¹) r := by
    refine (((Real.hasDerivAt_sqrt hpi.ne').comp r (hτ.const_mul (2 * Real.pi))).inv
      (Real.sqrt_pos.mpr hpi).ne').congr_deriv ?_
    have hsq2 : Real.sqrt (2 * Real.pi * τ r) ^ 2 = 2 * Real.pi * τ r := Real.sq_sqrt hpi.le
    dsimp only [Function.comp_def]
    field_simp [hτpos.ne', (by positivity : (2 * Real.pi : ℝ) ≠ 0),
      (Real.sqrt_pos.mpr hpi).ne']; rw [hsq2]
  have harg : HasDerivAt (fun s ↦ -(u s ^ 2) / (2 * τ s))
      ((u r ^ 2 / (2 * τ r ^ 2)) * τ' - (u r / τ r) * u') r := by
    refine (((hu.pow 2).neg).div (hτ.const_mul 2) (by positivity)).congr_deriv ?_
    dsimp only [Pi.neg_apply, Pi.pow_apply]; field_simp [hτpos.ne']; ring
  refine (hsr.mul harg.exp).congr_deriv ?_; unfold heatKernel1D; ring

/-- Chain rule for `r ↦ heatSemigroup ψ (τ r) (ξ r)` along any locally bounded-derivative curve
with `τ r₀ > 0`. -/
theorem hasDerivAt_heatSemigroup_comp {ψ : (ι → ℝ) → ℝ} (hψ_cont : Continuous ψ)
    {M : ℝ} (hψ_bdd : ∀ y, |ψ y| ≤ M)
    {τ : ℝ → ℝ} {ξ : ℝ → ι → ℝ} {τ' : ℝ → ℝ} {ξ' : ℝ → ι → ℝ} {r₀ : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 r₀) (hτ : ∀ r ∈ s, HasDerivAt τ (τ' r) r)
    (hξ : ∀ r ∈ s, ∀ p : ι, HasDerivAt (fun u ↦ ξ u p) (ξ' r p) r)
    (hτ0 : 0 < τ r₀) (hB : ∃ B ≥ 0, ∀ r ∈ s, |τ' r| ≤ B ∧ ∀ p, |ξ' r p| ≤ B) :
    HasDerivAt (fun r ↦ heatSemigroup ψ (τ r) (ξ r))
      (τ' r₀ * heatDt ψ (τ r₀) (ξ r₀) + ∑ p : ι, ξ' r₀ p * heatD1 ψ p (τ r₀) (ξ r₀)) r₀ := by
  classical
  obtain ⟨B, hB0, hBbd⟩ := hB
  let s' : Set ℝ := s ∩ τ ⁻¹' Ioo (τ r₀ / 2) (2 * τ r₀) ∩ ξ ⁻¹' Metric.ball (ξ r₀) 1
  have hs' : s' ∈ 𝓝 r₀ := Filter.inter_mem (Filter.inter_mem hs
    ((hτ r₀ (mem_of_mem_nhds hs)).continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (by linarith) (by linarith))))
    ((continuousAt_pi.mpr fun p ↦ (hξ r₀ (mem_of_mem_nhds hs) p).continuousAt).preimage_mem_nhds
      (Metric.ball_mem_nhds (ξ r₀) zero_lt_one))
  let t₀ := τ r₀; let x₀ := ξ r₀
  let C₀ : ℝ := ((Real.sqrt (Real.pi * t₀))⁻¹ * Real.exp (1 / t₀)) ^ Fintype.card ι
  let C₁ : ℝ := M * C₀ * B * ((Fintype.card ι : ℝ) * (2 / t₀ ^ 2 + 1 / t₀) +
    (Fintype.card ι : ℝ) * (2 / t₀))
  let F : ℝ → (ι → ℝ) → ℝ := fun r y ↦ heatKernel (τ r) (ξ r) y * ψ y
  let F' : ℝ → (ι → ℝ) → ℝ := fun r y ↦
    ((1 / 2 : ℝ) * τ' r * (∑ p : ι, ((y p - ξ r p) ^ 2 / τ r ^ 2 - (τ r)⁻¹)) +
      ∑ p : ι, ξ' r p * ((y p - ξ r p) / τ r)) * heatKernel (τ r) (ξ r) y * ψ y
  have hF_int : Integrable (F r₀) volume :=
    ((integrable_domPi hτ0 x₀).const_mul (M * C₀)).mono'
      ((continuous_heatKernel_y t₀ x₀).mul hψ_cont).aestronglyMeasurable (ae_of_all _ fun y ↦ by
        dsimp only [F]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heatKernel_pos hτ0 x₀ y)]
        have hdom_nn := domPi_nonneg t₀ x₀ y
        calc heatKernel t₀ x₀ y * |ψ y|
            ≤ (C₀ * domPi t₀ x₀ y) * M := mul_le_mul (heatKernel_bounds hτ0 (t := t₀) (by linarith)
              (by linarith) (show ‖x₀ - x₀‖ < 1 by simp) y).1 (hψ_bdd y) (abs_nonneg _)
              (by positivity)
          _ = M * C₀ * domPi t₀ x₀ y := by ring)
  have h_bound : ∀ y : ι → ℝ, ∀ r ∈ s', ‖F' r y‖ ≤ C₁ * domPi t₀ x₀ y := fun y r hr ↦ by
    have hdom_nn := domPi_nonneg t₀ x₀ y
    have hbd := (heatKernel_bounds hτ0 hr.1.2.1 hr.1.2.2
      (by simpa [Metric.mem_ball, dist_eq_norm] using hr.2) y).2
    have h_inner : |((1 / 2 : ℝ) * τ' r * (∑ p : ι, ((y p - ξ r p) ^ 2 / τ r ^ 2 - (τ r)⁻¹)) +
        ∑ p : ι, ξ' r p * ((y p - ξ r p) / τ r)) * heatKernel (τ r) (ξ r) y| ≤
        C₀ * B * ((Fintype.card ι : ℝ) * (2 / t₀ ^ 2 + 1 / t₀) +
          (Fintype.card ι : ℝ) * (2 / t₀)) * domPi t₀ x₀ y := by
      rw [add_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine (abs_add_le _ _).trans <| (add_le_add
        ((Finset.abs_sum_le_sum_abs _ _).trans <|
          Finset.sum_le_sum (g := fun _ ↦ C₀ * B * (2 / t₀ ^ 2 + 1 / t₀) * domPi t₀ x₀ y)
            fun p _ ↦ by
              rw [show (1 / 2 : ℝ) * τ' r * ((y p - ξ r p) ^ 2 / τ r ^ 2 - (τ r)⁻¹) *
                  heatKernel (τ r) (ξ r) y = ((1 / 2 : ℝ) * τ' r) *
                (((y p - ξ r p) ^ 2 / τ r ^ 2 - (τ r)⁻¹) * heatKernel (τ r) (ξ r) y) by ring,
                abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
              calc _ ≤ (1 / 2 : ℝ) * B * (C₀ * (4 / t₀ ^ 2 + 2 / t₀) * domPi t₀ x₀ y) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left (hBbd r hr.1.1).1 (by positivity))
                      (hbd p).2 (abs_nonneg _) (by positivity)
                _ = _ := by ring)
        ((Finset.abs_sum_le_sum_abs _ _).trans <|
          Finset.sum_le_sum (g := fun _ ↦ C₀ * B * (2 / t₀) * domPi t₀ x₀ y) fun p _ ↦ by
            rw [mul_assoc, abs_mul]
            calc _ ≤ B * (C₀ * (2 / t₀) * domPi t₀ x₀ y) :=
                  mul_le_mul ((hBbd r hr.1.1).2 p) (hbd p).1 (abs_nonneg _) hB0
              _ = _ := by ring)).trans_eq ?_
      rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]; ring
    dsimp only [F']; rw [Real.norm_eq_abs, abs_mul]
    calc _ ≤ _ * M := mul_le_mul h_inner (hψ_bdd y) (abs_nonneg _) (by positivity)
      _ = C₁ * domPi t₀ x₀ y := by simp only [C₁]; ring
  have h_diff : ∀ y : ι → ℝ, ∀ r ∈ s', HasDerivAt (fun u ↦ F u y) (F' r y) r := fun y r hr ↦ by
    have hprod := (HasDerivAt.finsetProd (u := Finset.univ)
      (f := fun p u ↦ heatKernel1D (τ u) (y p - ξ u p)) (x := r) fun p _ ↦
        hasDerivAt_heatKernel1D_comp (hτ r hr.1.1) ((hξ r hr.1.1 p).const_sub (y p))
          (by linarith [hr.1.2.1])).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ by simp only [Finset.prod_apply]; rfl)
    refine (hprod.mul_const (ψ y)).congr_deriv ?_
    dsimp only [F']; congr 1; simp only [smul_eq_mul]
    have hterm (p : ι) :
        (∏ j ∈ Finset.univ.erase p, heatKernel1D (τ r) (y j - ξ r j)) *
          (((1 / 2 : ℝ) * ((y p - ξ r p) ^ 2 / τ r ^ 2 - (τ r)⁻¹) * τ' r -
            (y p - ξ r p) / τ r * -ξ' r p) * heatKernel1D (τ r) (y p - ξ r p)) =
        ((1 / 2 : ℝ) * τ' r * ((y p - ξ r p) ^ 2 / τ r ^ 2 - (τ r)⁻¹) +
          ξ' r p * ((y p - ξ r p) / τ r)) * heatKernel (τ r) (ξ r) y := by
      have hp : heatKernel1D (τ r) (y p - ξ r p) *
          ∏ j ∈ Finset.univ.erase p, heatKernel1D (τ r) (y j - ξ r j) = heatKernel (τ r) (ξ r) y :=
        Finset.mul_prod_erase Finset.univ (fun q ↦ heatKernel1D (τ r) (y q - ξ r q))
          (Finset.mem_univ p)
      calc _ = ((1 / 2 : ℝ) * ((y p - ξ r p) ^ 2 / τ r ^ 2 - (τ r)⁻¹) * τ' r -
              (y p - ξ r p) / τ r * -ξ' r p) * (heatKernel1D (τ r) (y p - ξ r p) *
              ∏ j ∈ Finset.univ.erase p, heatKernel1D (τ r) (y j - ξ r j)) := by ring
        _ = _ := by rw [hp]; ring
    rw [Finset.sum_congr rfl fun p _ ↦ hterm p]
    simp_rw [add_mul]; rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs'
    (Filter.eventually_of_mem hs' fun r _ ↦
      ((continuous_heatKernel_y (τ r) (ξ r)).mul hψ_cont).aestronglyMeasurable)
    hF_int (by have := continuous_heatKernel_y t₀ x₀; exact (by fun_prop : Continuous fun y ↦
      F' r₀ y).aestronglyMeasurable)
    (ae_of_all _ h_bound) ((integrable_domPi hτ0 x₀).const_mul C₁) (ae_of_all _ h_diff)).2
  refine (hres.congr_of_eventuallyEq (Filter.eventually_of_mem hs' fun r hr ↦
    heatSemigroup_eq_integral (by linarith [hr.1.2.1]) (ξ r))).congr_deriv ?_
  have hint_d2 (p : ι) : Integrable (fun y : ι → ℝ ↦
      ((y p - x₀ p) ^ 2 / t₀ ^ 2 - t₀⁻¹) * heatKernel t₀ x₀ y * ψ y) volume :=
    ((integrable_domPi hτ0 x₀).const_mul (M * C₀ * (4 / t₀ ^ 2 + 2 / t₀))).mono'
      (by have := continuous_heatKernel_y t₀ x₀; fun_prop) (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul]; have := domPi_nonneg t₀ x₀ y
        calc _ ≤ (C₀ * (4 / t₀ ^ 2 + 2 / t₀) * domPi t₀ x₀ y) * M := mul_le_mul
              ((heatKernel_bounds hτ0 (t := t₀) (by linarith) (by linarith)
                (show ‖x₀ - x₀‖ < 1 by simp) y).2 p).2 (hψ_bdd y) (abs_nonneg _) (by positivity)
          _ = _ := by ring)
  have hint_d1 (p : ι) : Integrable (fun y : ι → ℝ ↦
      ((y p - x₀ p) / t₀) * heatKernel t₀ x₀ y * ψ y) volume :=
    ((integrable_domPi hτ0 x₀).const_mul (M * C₀ * (2 / t₀))).mono'
      (by have := continuous_heatKernel_y t₀ x₀; fun_prop) (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul]; have := domPi_nonneg t₀ x₀ y
        calc _ ≤ (C₀ * (2 / t₀) * domPi t₀ x₀ y) * M := mul_le_mul
              ((heatKernel_bounds hτ0 (t := t₀) (by linarith) (by linarith)
                (show ‖x₀ - x₀‖ < 1 by simp) y).2 p).1 (hψ_bdd y) (abs_nonneg _) (by positivity)
          _ = _ := by ring)
  have hF'_eq : (fun y ↦ F' r₀ y) = fun y ↦
      (τ' r₀ * (1 / 2 : ℝ)) * (∑ p : ι, ((y p - x₀ p) ^ 2 / t₀ ^ 2 - t₀⁻¹) *
          heatKernel t₀ x₀ y * ψ y) +
        ∑ p : ι, ξ' r₀ p * (((y p - x₀ p) / t₀) * heatKernel t₀ x₀ y * ψ y) := by
    ext y; dsimp only [F', t₀, x₀]
    rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]; congr 1
    · rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hF'_eq, integral_add
    ((integrable_finsetSum Finset.univ fun p _ ↦ hint_d2 p).const_mul _)
    (integrable_finsetSum Finset.univ fun p _ ↦ (hint_d1 p).const_mul _),
    integral_const_mul, integral_finsetSum Finset.univ fun p _ ↦ hint_d2 p,
    integral_finsetSum Finset.univ fun p _ ↦ (hint_d1 p).const_mul _, heatDt, mul_assoc]
  congr 1
  · congr 2; exact Finset.sum_congr rfl fun p _ ↦ (heatD2_eq_integral p hτ0 x₀).symm
  · exact Finset.sum_congr rfl fun p _ ↦ by rw [integral_const_mul, heatD1_eq_integral p hτ0 x₀]

/-- Second partial derivative identity `∂_{x_p} (heatD1 ψ p t x) = heatD2 ψ p t x`. -/
theorem hasDerivAt_heatD1_update [DecidableEq ι] {ψ : (ι → ℝ) → ℝ} (hψ_cont : Continuous ψ)
    {M : ℝ} (hψ_bdd : ∀ y, |ψ y| ≤ M) (p : ι) {t : ℝ} (ht : 0 < t) (x₀ : ι → ℝ) :
    HasDerivAt (fun s : ℝ ↦ heatD1 ψ p t (Function.update x₀ p s)) (heatD2 ψ p t x₀) (x₀ p) := by
  let s_nhds : Set ℝ := Metric.ball (x₀ p) 1
  let C₀ : ℝ := ((Real.sqrt (Real.pi * t))⁻¹ * Real.exp (1 / t)) ^ Fintype.card ι
  let F : ℝ → (ι → ℝ) → ℝ := fun r y ↦
    ((y p - r) / t) * heatKernel t (Function.update x₀ p r) y * ψ y
  let F' : ℝ → (ι → ℝ) → ℝ := fun r y ↦
    ((y p - r) ^ 2 / t ^ 2 - t⁻¹) * heatKernel t (Function.update x₀ p r) y * ψ y
  have hnorm_upd : ∀ r ∈ s_nhds, ‖Function.update x₀ p r - x₀‖ < 1 := fun r hr ↦ by
    rw [pi_norm_lt_iff zero_lt_one]; intro q; simp only [Pi.sub_apply]
    by_cases hqp : q = p
    · subst hqp; simpa [s_nhds, Metric.mem_ball, Real.dist_eq] using hr
    · simp [Function.update_of_ne hqp]
  have hF_int : Integrable (F (x₀ p)) volume :=
    ((integrable_domPi ht x₀).const_mul (M * C₀ * (2 / t))).mono'
      (by have := continuous_heatKernel_y t (Function.update x₀ p (x₀ p)); fun_prop)
      (ae_of_all _ fun y ↦ by
        dsimp only [F]; rw [Function.update_eq_self, Real.norm_eq_abs, abs_mul]
        have := domPi_nonneg t x₀ y
        calc _ ≤ (C₀ * (2 / t) * domPi t x₀ y) * M := mul_le_mul
              ((heatKernel_bounds ht (t := t) (by linarith) (by linarith)
                (show ‖x₀ - x₀‖ < 1 by simp) y).2 p).1 (hψ_bdd y) (abs_nonneg _) (by positivity)
          _ = _ := by ring)
  have h_bound : ∀ y : ι → ℝ, ∀ r ∈ s_nhds,
      ‖F' r y‖ ≤ (M * C₀ * (4 / t ^ 2 + 2 / t)) * domPi t x₀ y := fun y r hr ↦ by
    have hbd := ((heatKernel_bounds ht (t := t) (by linarith) (by linarith)
      (hnorm_upd r hr) y).2 p).2
    simp only [Function.update_self] at hbd
    dsimp only [F']; rw [Real.norm_eq_abs, abs_mul]; have := domPi_nonneg t x₀ y
    calc _ ≤ (C₀ * (4 / t ^ 2 + 2 / t) * domPi t x₀ y) * M :=
          mul_le_mul hbd (hψ_bdd y) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have h_diff : ∀ y : ι → ℝ, ∀ r ∈ s_nhds, HasDerivAt (fun s ↦ F s y) (F' r y) r := fun y r _ ↦ by
    have hK_split (s : ℝ) : heatKernel t (Function.update x₀ p s) y =
        heatKernel1D t (y p - s) * ∏ q ∈ Finset.univ.erase p, heatKernel1D t (y q - x₀ q) := by
      unfold heatKernel; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p),
        Function.update_self]
      exact congrArg _ (Finset.prod_congr rfl fun q hq ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)])
    have h1 : HasDerivAt (fun s ↦ (y p - s) / t) (-t⁻¹) r :=
      (((hasDerivAt_id r).const_sub (y p)).div_const t).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s ↦ heatKernel t (Function.update x₀ p s) y)
        (((y p - r) / t) * heatKernel t (Function.update x₀ p r) y) r := by
      simp_rw [hK_split]
      exact ((hasDerivAt_heatKernel1D_comp (hasDerivAt_const r t)
        ((hasDerivAt_id r).const_sub (y p)) ht).mul_const _).congr_deriv
          (by dsimp only [id_eq]; ring)
    exact ((h1.mul h2).mul_const (ψ y)).congr_deriv (by simp only [F']; ring)
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (x₀ p) zero_lt_one)
    (Filter.Eventually.of_forall fun r ↦ by
      have := continuous_heatKernel_y t (Function.update x₀ p r); fun_prop)
    hF_int (by have := continuous_heatKernel_y t (Function.update x₀ p (x₀ p)); fun_prop)
    (ae_of_all _ h_bound) ((integrable_domPi ht x₀).const_mul _) (ae_of_all _ h_diff)).2
  have heq : (fun s : ℝ ↦ heatD1 ψ p t (Function.update x₀ p s)) = fun s : ℝ ↦ ∫ y, F s y := by
    ext s; rw [heatD1_eq_integral p ht (Function.update x₀ p s)]; simp [F, Function.update_self]
  rw [heq]; refine hres.congr_deriv ?_
  rw [heatD2_eq_integral p ht x₀]; simp [F', Function.update_eq_self]

end HeatSemigroup

end ProbabilityTheory
