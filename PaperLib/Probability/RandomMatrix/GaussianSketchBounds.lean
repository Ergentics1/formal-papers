module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Probability.LogSobolev.EvenPoincare
public import PaperLib.Probability.LogSobolev.Gaussian
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import PaperLib.Probability.RandomMatrix.WishartInverseTrace
public import PaperLib.Probability.RandomMatrix.WishartSpectralTail
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Probability.Distributions.Wishart.Agreement

import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Inv
import TauCeti.Probability.Distributions.Wishart.Inverse.Moments
import TauCeti.Probability.Distributions.Wishart.Nonsingular

/-!
# Halko–Martinsson–Tropp Gaussian Sketch Operator-Norm Bounds

Under standard Lean axioms, expectation (first-moment and squared) and exponential-plus-polynomial
deviation bounds
for the Gaussian range-sketch operator `T * Ω₂ * Ω₁.pinv`, where `Ω₁ ~ stdGaussianMatrix k (k + p)`
and `Ω₂ ~ stdGaussianMatrix r (k + p)` are independent standard real Gaussian matrices (equivalently
the top `k` and bottom `r` row blocks of `Ω ~ stdGaussianMatrix (k + r) (k + p)`):

1. **Gram-to-Wishart law and full-row-rank pseudoinverse**: pushing `stdGaussianMatrix k n` forward
   by `A ↦ A * Aᵀ` yields `wishartGramMeasure n 1`, which agrees with
   `nonsingularWishartMeasure n 1` whenever `k ≤ n`. In particular, `A * Aᵀ` is almost surely
   positive definite, `A.vecMul` is almost surely injective, `A.pinv = Aᵀ * (A * Aᵀ)⁻¹`,
   `A * A.pinv = 1`, `A.pinvᵀ * A.pinv = (A * Aᵀ)⁻¹`, and for `k ≥ 1` the Euclidean operator norm
   of `CFC.sqrt (A * Aᵀ)⁻¹` equals `(√(wishartMinEigenvalue (gramSym A)))⁻¹`.
2. **Conditional Gaussian reduction**: for fixed `Ω₁` with `(Ω₁ * Ω₁ᵀ).PosDef` and
   `S = CFC.sqrt (Ω₁ * Ω₁ᵀ)⁻¹`, pushing `stdGaussianMatrix r (k + p)` forward under
   `Ω₂ ↦ T * Ω₂ * Ω₁.pinv` coincides with pushing `stdGaussianMatrix r k` forward under
   `G ↦ T * G * S`.
3. **Fixed-`S` Gaussian concentration, even Poincaré variance, and Frobenius second moment**:
   for every `T, S`, `G ↦ ‖(T * G * S).toEuclideanLin.toContinuousLinearMap‖` is even and
   `(‖T‖₂ * ‖S‖₂)`-Lipschitz on `EuclideanSpace ℝ (Fin r × Fin k)`, yielding sharp one-sided
   Gaussian tail concentration `exp (-t² / (2 ‖T‖₂² ‖S‖₂²))`, the even Gaussian Poincaré variance
   bound `Var ≤ (1 / 2) * ‖T‖₂² * ‖S‖₂²`, and the exact Frobenius second moment
   `𝔼[‖T G S‖_F²] = ‖T‖_F² * ‖S‖_F²`.
4. **Unconditional Halko–Martinsson–Tropp Theorems 10.2 (first-moment and squared) and 10.8**:
   combining the Frobenius branch, the Gordon–Chevet + even Gaussian Poincaré branch, and the
   universal `17 / 20` inverse smallest-eigenvalue Wishart moment bound
   (`integral_inv_minEigenvalue_nonsingularWishartMeasure_le_universal`) proves BOTH the
   first-moment and squared expectation bounds for ALL `k : ℕ`, `p ≥ 2`, and ALL real matrices `T`,
   together with the `2 * t ^ (-p) + exp (-u ^ 2 / 2)` tail bound for ALL `k : ℕ`, `p ≥ 4`,
   `t ≥ 1`, and `u ≥ 0`, in both product-measure and row-split forms.

## Main declarations

* `TauCeti.Probability.gramSym`, `TauCeti.Probability.map_gramSym_stdGaussianMatrix`,
  `TauCeti.Probability.map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure`,
  `TauCeti.Probability.ae_posDef_mul_transpose_stdGaussianMatrix`,
  `TauCeti.Probability.pinv_eq_of_posDef_mul_transpose`,
  `TauCeti.Probability.ae_vecMul_injective_stdGaussianMatrix`,
  `TauCeti.Probability.l2_opNorm_cfcSqrt_inv_eq`.
* `TauCeti.Probability.map_mul_mul_pinv_stdGaussianMatrix_eq_map_mul_mul_cfcSqrt`,
  `TauCeti.Probability.lipschitzWith_opNorm_mul_mul`,
  `TauCeti.Probability.variance_opNorm_mul_mul_stdGaussianMatrix_le_half`,
  `TauCeti.Probability.integral_opNorm_mul_mul_stdGaussianMatrix_sq_le_chevet`,
  `TauCeti.Probability.integral_opNorm_mul_mul_stdGaussianMatrix_sq_le_frobenius`,
  `TauCeti.Probability.measureReal_opNorm_mul_mul_stdGaussianMatrix_gt_le`.
* `TauCeti.Probability.integrable_opNorm_mul_mul_pinv_sq_prod`,
  `TauCeti.Probability.integral_opNorm_mul_mul_pinv_prod_le`,
  `TauCeti.Probability.integral_opNorm_mul_mul_pinv_sq_prod_le`,
  `TauCeti.Probability.measureReal_opNorm_mul_mul_pinv_prod_gt_le`.
* `TauCeti.Probability.integrable_opNorm_mul_mul_pinv_sq_splitRows`,
  `TauCeti.Probability.integral_opNorm_mul_mul_pinv_splitRows_le`,
  `TauCeti.Probability.integral_opNorm_mul_mul_pinv_sq_splitRows_le`,
  `TauCeti.Probability.measureReal_opNorm_mul_mul_pinv_splitRows_gt_le`.
* `TauCeti.Probability.exists_gaussianSketchBounds_witness_finOne`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real Set TauCeti
open scoped BigOperators ENNReal MatrixOrder NNReal RealInnerProductSpace

namespace TauCeti.Probability

private abbrev SymMat (k : ℕ) := selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ)

/-! ### 1. Matrix operator-norm, Frobenius-norm, and Gram-to-Wishart helpers -/

section GramAndWishart

/-- The symmetric Gram matrix `A * Aᵀ` viewed in `selfAdjoint.submodule ℝ`. -/
def gramSym {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) :
    selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) :=
  ⟨A * Aᵀ, Matrix.isHermitian_iff_isSelfAdjoint.mp (by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul,
      Matrix.transpose_transpose])⟩

/-- Underlying matrix of `gramSym A`. -/
@[simp] theorem coe_gramSym {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) :
    (gramSym A : Matrix (Fin k) (Fin k) ℝ) = A * Aᵀ := by
  rfl

/-- `gramSym` is continuous. -/
theorem continuous_gramSym (k n : ℕ) : Continuous (gramSym (k := k) (n := n)) :=
  continuous_induced_rng.mpr (continuous_id.matrix_mul (continuous_matrix fun i j ↦
    continuous_apply_apply j i))

/-- `gramSym` is measurable. -/
@[fun_prop] theorem measurable_gramSym (k n : ℕ) : Measurable (gramSym (k := k) (n := n)) :=
  (continuous_gramSym k n).measurable

private lemma gramSym_eq_wishartGram {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) :
    gramSym A = wishartGram (fun r : Fin n ↦ WithLp.toLp 2 (fun i : Fin k ↦ A i r)) := by
  refine Subtype.ext ?_
  rw [coe_gramSym, coe_wishartGram]
  ext i j
  simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Pushing `stdGaussianMatrix k n` forward under `A ↦ A * Aᵀ` yields `wishartGramMeasure n 1`. -/
theorem map_gramSym_stdGaussianMatrix (k n : ℕ) :
    (stdGaussianMatrix k n).map (gramSym (k := k) (n := n)) =
      wishartGramMeasure (p := k) n (1 : Matrix (Fin k) (Fin k) ℝ) := by
  let cols : Matrix (Fin k) (Fin n) ℝ → (Fin n → EuclideanSpace ℝ (Fin k)) :=
    fun A r ↦ WithLp.toLp 2 (fun i : Fin k ↦ A i r)
  have hcols_meas : Measurable cols :=
    measurable_pi_iff.mpr fun r ↦ (WithLp.measurable_toLp 2 _).comp
      (measurable_pi_iff.mpr fun i ↦ Matrix.measurable_apply)
  have hcomp : (gramSym (k := k) (n := n)) = wishartGram ∘ cols :=
    funext fun A ↦ gramSym_eq_wishartGram A
  have hcols_map : (stdGaussianMatrix k n).map cols =
      Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 (1 : Matrix (Fin k) (Fin k) ℝ) := by
    let eLin : (Fin n → EuclideanSpace ℝ (Fin k)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin k) :=
      { toFun := fun f ↦ WithLp.toLp 2 fun p : Fin n × Fin k ↦ (f p.1).ofLp p.2
        invFun := fun x r ↦ WithLp.toLp 2 fun i : Fin k ↦ x.ofLp (r, i)
        left_inv := fun f ↦ by funext r; ext i; rfl
        right_inv := fun x ↦ by ext ⟨r, i⟩; rfl
        map_add' := fun f g ↦ by ext ⟨r, i⟩; rfl
        map_smul' := fun c f ↦ by ext ⟨r, i⟩; rfl }
    let e : (Fin n → EuclideanSpace ℝ (Fin k)) ≃L[ℝ] EuclideanSpace ℝ (Fin n × Fin k) :=
      eLin.toContinuousLinearEquiv
    have hmap_L : ((stdGaussianMatrix k n).map cols).map e =
        stdGaussian (EuclideanSpace ℝ (Fin n × Fin k)) := by
      rw [Measure.map_map e.continuous.measurable hcols_meas]
      have htr_meas : Measurable (Matrix.transpose : Matrix (Fin k) (Fin n) ℝ →
          Matrix (Fin n) (Fin k) ℝ) :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
          Matrix.measurable_apply (i := j) (j := i)
      have hmp_t : MeasurePreserving Matrix.transpose (stdGaussianMatrix k n)
          (stdGaussianMatrix n k) := ⟨htr_meas, map_transpose_stdGaussianMatrix k n⟩
      have hmp := (measurePreserving_toEuclidean_stdGaussianMatrix n k).comp hmp_t
      exact hmp.map_eq
    have hmap_R : (Measure.pi fun _ : Fin n ↦
        multivariateGaussian 0 (1 : Matrix (Fin k) (Fin k) ℝ)).map e =
        stdGaussian (EuclideanSpace ℝ (Fin n × Fin k)) := by
      simp_rw [multivariateGaussian_zero_one]
      have hof_map : (stdGaussian (EuclideanSpace ℝ (Fin k))).map
          (WithLp.ofLp (p := 2) (V := Fin k → ℝ)) =
          Measure.pi fun _ : Fin k ↦ gaussianReal 0 1 := by
        rw [← map_pi_eq_stdGaussian, Measure.map_map (WithLp.measurable_ofLp 2 _)
          (WithLp.measurable_toLp 2 _)]
        have hid : (WithLp.ofLp (p := 2) (V := Fin k → ℝ)) ∘ WithLp.toLp 2 = id := rfl
        rw [hid, Measure.map_id]
      have hmp1 := measurePreserving_pi
        (fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin k)))
        (fun _ : Fin n ↦ Measure.pi fun _ : Fin k ↦ gaussianReal 0 1)
        (fun _ ↦ ⟨WithLp.measurable_ofLp 2 _, hof_map⟩)
      have hpi_eq : (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin k ↦ gaussianReal 0 1).map
          (fun f : Fin n → Fin k → ℝ ↦ WithLp.toLp 2 fun p : Fin n × Fin k ↦ f p.1 p.2) =
          stdGaussian (EuclideanSpace ℝ (Fin n × Fin k)) := by
        rw [← map_pi_eq_stdGaussian]
        have hcomp2 :
            (fun f : Fin n → Fin k → ℝ ↦ WithLp.toLp 2 fun p : Fin n × Fin k ↦ f p.1 p.2) =
            (WithLp.toLp 2) ∘ fun f : Fin n → Fin k → ℝ ↦ fun p : Fin n × Fin k ↦ f p.1 p.2 := rfl
        have hunc_meas : Measurable (fun f : Fin n → Fin k → ℝ ↦
            fun p : Fin n × Fin k ↦ f p.1 p.2) :=
          measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
        rw [hcomp2, ← Measure.map_map (WithLp.measurable_toLp 2 _) hunc_meas]
        congr 1
        refine (Measure.pi_eq fun s hs ↦ ?_).symm
        rw [Measure.map_apply hunc_meas (MeasurableSet.univ_pi hs)]
        have hpre : (fun f : Fin n → Fin k → ℝ ↦ fun p : Fin n × Fin k ↦ f p.1 p.2) ⁻¹'
            Set.univ.pi s =
            Set.univ.pi fun r : Fin n ↦ Set.univ.pi fun i : Fin k ↦ s (r, i) := by
          ext f; simp [Set.mem_pi]
        rw [hpre, Measure.pi_pi]
        simp_rw [Measure.pi_pi, ← Fintype.prod_prod_type']
      have hcomp3 : (e : (Fin n → EuclideanSpace ℝ (Fin k)) → EuclideanSpace ℝ (Fin n × Fin k)) =
          (fun f : Fin n → Fin k → ℝ ↦ WithLp.toLp 2 fun p : Fin n × Fin k ↦ f p.1 p.2) ∘
            (fun f r ↦ (f r).ofLp) := rfl
      rw [hcomp3, ← Measure.map_map (by fun_prop) hmp1.measurable, hmp1.map_eq, hpi_eq]
    have hinv := congrArg (Measure.map e.symm) (hmap_L.trans hmap_R.symm)
    rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
      Measure.map_map e.symm.continuous.measurable e.continuous.measurable] at hinv
    simpa [Function.comp_def] using hinv
  rw [hcomp, ← Measure.map_map measurable_wishartGram hcols_meas, hcols_map,
    wishartGramMeasure_eq_map_pi]

/-- For `k ≤ n`, pushing `stdGaussianMatrix k n` forward under `A ↦ A * Aᵀ` yields the nonsingular
standard Wishart law `nonsingularWishartMeasure n 1`. -/
theorem map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure {k n : ℕ} (hkn : k ≤ n) :
    (stdGaussianMatrix k n).map (gramSym (k := k) (n := n)) =
      nonsingularWishartMeasure (p := k) (n : ℝ) (1 : Matrix (Fin k) (Fin k) ℝ) := by
  rw [map_gramSym_stdGaussianMatrix, wishartGramMeasure_eq_nonsingularWishartMeasure
    Matrix.PosDef.one hkn]

/-- When `k ≤ n`, a standard Gaussian `k × n` matrix `A` has almost surely positive-definite Gram
matrix `A * Aᵀ`. -/
theorem ae_posDef_mul_transpose_stdGaussianMatrix {k n : ℕ} (hkn : k ≤ n) :
    ∀ᵐ A ∂stdGaussianMatrix k n, (A * Aᵀ).PosDef := by
  have hms : MeasurableSet {W : SymMat k | (W : Matrix (Fin k) (Fin k) ℝ).PosDef} :=
    (isOpen_posDefMatrix k).measurableSet
  have hae : ∀ᵐ (W : SymMat k) ∂((stdGaussianMatrix k n).map (gramSym (k := k) (n := n))),
      (W : Matrix (Fin k) (Fin k) ℝ).PosDef := by
    rw [map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure hkn]
    exact ae_posDef_nonsingularWishartMeasure (n : ℝ) (1 : Matrix (Fin k) (Fin k) ℝ)
  exact (ae_map_iff (p := fun W : SymMat k ↦ (W : Matrix (Fin k) (Fin k) ℝ).PosDef)
    (measurable_gramSym k n).aemeasurable hms).mp hae

/-- If `A * Aᵀ` is positive definite, then `A.vecMul` is injective, `A.pinv = Aᵀ * (A * Aᵀ)⁻¹`,
`A * A.pinv = 1`, and `A.pinvᵀ * A.pinv = (A * Aᵀ)⁻¹`. -/
theorem pinv_eq_of_posDef_mul_transpose {k n : ℕ} {A : Matrix (Fin k) (Fin n) ℝ}
    (hA : (A * Aᵀ).PosDef) :
    Function.Injective A.vecMul ∧
      A.pinv = Aᵀ * (A * Aᵀ)⁻¹ ∧
      A * A.pinv = 1 ∧
      A.pinvᵀ * A.pinv = (A * Aᵀ)⁻¹ := by
  have hinj : Function.Injective A.vecMul := by
    intro u v huv
    have h0 : (u - v) ᵥ* A = 0 := by rw [sub_vecMul, sub_eq_zero]; exact huv
    by_contra hne
    have hsub : u - v ≠ 0 := sub_ne_zero.mpr hne
    have hpos : 0 < dotProduct (u - v) ((A * Aᵀ) *ᵥ (u - v)) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_pos hsub
    have hzero : dotProduct (u - v) ((A * Aᵀ) *ᵥ (u - v)) = 0 := by
      rw [← mulVec_mulVec, dotProduct_mulVec, h0, zero_dotProduct]
    linarith
  have hpinv : A.pinv = Aᵀ * (A * Aᵀ)⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using pinv_eq_of_vecMul_injective hinj
  have hunit : IsUnit (A * Aᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
  have hright : A * A.pinv = 1 := by
    rw [hpinv, ← Matrix.mul_assoc, mul_nonsing_inv _ hunit]
  have hgram : A.pinvᵀ * A.pinv = (A * Aᵀ)⁻¹ := by
    have hsymm : ((A * Aᵀ)⁻¹)ᵀ = (A * Aᵀ)⁻¹ := by
      rw [transpose_nonsing_inv, hA.isHermitian.isSymm.eq]
    rw [hpinv, transpose_mul, transpose_transpose, hsymm, Matrix.mul_assoc,
      ← Matrix.mul_assoc A, mul_nonsing_inv _ hunit, Matrix.mul_one]
  exact ⟨hinj, hpinv, hright, hgram⟩

/-- When `k ≤ n`, a standard Gaussian `k × n` matrix almost surely has linearly independent rows. -/
theorem ae_vecMul_injective_stdGaussianMatrix {k n : ℕ} (hkn : k ≤ n) :
    ∀ᵐ A ∂stdGaussianMatrix k n, Function.Injective A.vecMul :=
  (ae_posDef_mul_transpose_stdGaussianMatrix hkn).mono fun _ hA ↦
    (pinv_eq_of_posDef_mul_transpose hA).1

private lemma cfcSqrt_transpose_eq {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    (CFC.sqrt A)ᵀ = CFC.sqrt A := by
  have hH : (CFC.sqrt A).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hH.eq

/-- For positive-definite `W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ)` (`k ≥ 1`),
the Euclidean operator norm of `CFC.sqrt W⁻¹` equals `(√(wishartMinEigenvalue W))⁻¹`. -/
theorem l2_opNorm_cfcSqrt_inv_eq {k : ℕ} (hk : 1 ≤ k)
    {W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ)}
    (hW : (W : Matrix (Fin k) (Fin k) ℝ).PosDef) :
    ‖(CFC.sqrt (W : Matrix (Fin k) (Fin k) ℝ)⁻¹).toEuclideanLin.toContinuousLinearMap‖ =
      (Real.sqrt (wishartMinEigenvalue W))⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
  let S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := CFC.sqrt M⁻¹
  have hS_symm : Sᵀ = S := cfcSqrt_transpose_eq M⁻¹
  have hSS : Sᵀ * S = M⁻¹ := by
    rw [hS_symm, CFC.sqrt_mul_sqrt_self _ hW.inv.posSemidef.nonneg]
  have hW_min_eq : hW.isHermitian.isSymm.minEigenvalue = wishartMinEigenvalue W := by
    apply le_antisymm
    · exact (le_wishartMinEigenvalue_iff W _).mpr fun x ↦
        hW.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le x
    · exact hW.isHermitian.isSymm.le_minEigenvalue_of_forall_dotProduct_le fun x ↦
        wishartMinEigenvalue_mul_dotProduct_le W x
  have hnorm_sq : ‖S.toEuclideanLin.toContinuousLinearMap‖ ^ 2 = (wishartMinEigenvalue W)⁻¹ := by
    have h1 : ‖S.toEuclideanLin.toContinuousLinearMap‖ ^ 2 =
        ‖M⁻¹.toEuclideanLin.toContinuousLinearMap‖ := by
      open scoped Matrix.Norms.L2Operator in
      have hcs : ‖Sᴴ * S‖ = ‖S‖ * ‖S‖ := Matrix.l2_opNorm_conjTranspose_mul_self S
      change ‖(Sᴴ * S).toEuclideanLin.toContinuousLinearMap‖ =
        ‖S.toEuclideanLin.toContinuousLinearMap‖ * ‖S.toEuclideanLin.toContinuousLinearMap‖ at hcs
      rw [conjTranspose_eq_transpose_of_trivial, hSS] at hcs
      rw [sq, ← hcs]
    rw [h1, ← hW.inv.posSemidef.maxEigenvalue_eq_l2_opNorm, hW.isSymm_maxEigenvalue_inv,
      hW_min_eq]
  have hsq := congrArg Real.sqrt hnorm_sq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_inv] at hsq
  exact hsq

/-- For any real matrix `M`, the Euclidean operator norm is at most the Frobenius norm
`√(Mᵀ * M).trace`. -/
lemma l2_opNorm_le_sqrt_trace_transpose_mul {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℝ) :
    ‖M.toEuclideanLin.toContinuousLinearMap‖ ≤ Real.sqrt (Mᵀ * M).trace := by
  have htr_eq : (Mᵀ * M).trace = ∑ i : Fin m, ∑ j : Fin r, (M i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
    exact Finset.sum_comm
  have htr_nn : 0 ≤ (Mᵀ * M).trace := by
    rw [htr_eq]; exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
  have hnorm_sq : ‖M.toEuclideanLin.toContinuousLinearMap v‖ ^ 2 ≤
      (Mᵀ * M).trace * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, htr_eq, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    change ((M *ᵥ v.ofLp) i) ^ 2 ≤ (∑ j : Fin r, (M i j) ^ 2) * ∑ j : Fin r, (v.ofLp j) ^ 2
    simpa [Matrix.mulVec, dotProduct] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M i j) (fun j ↦ v.ofLp j)
  have hsq := Real.sqrt_le_sqrt hnorm_sq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul htr_nn, Real.sqrt_sq (norm_nonneg _)] at hsq

/-- Trace of `Mᵀ * M` is nonnegative for any real matrix `M`. -/
lemma trace_transpose_mul_nonneg {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℝ) :
    0 ≤ (Mᵀ * M).trace := by
  have h : (Mᵀ * M).trace = ∑ j : Fin r, ∑ i : Fin m, (M i j) ^ 2 := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]
  rw [h]; exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

end GramAndWishart

/-! ### 2. Conditional Gaussian reduction, Lipschitz concentration, and fixed-`S` bounds -/

section FixedRightFactor

/-- **Conditional Gaussian reduction**: if `Ω₁ * Ω₁ᵀ` is positive definite and
`S = CFC.sqrt (Ω₁ * Ω₁ᵀ)⁻¹`, then pushing `stdGaussianMatrix r n` forward by
`Ω₂ ↦ T * Ω₂ * Ω₁.pinv` equals pushing `stdGaussianMatrix r k` forward by `G ↦ T * G * S`. -/
theorem map_mul_mul_pinv_stdGaussianMatrix_eq_map_mul_mul_cfcSqrt {m r k n : ℕ}
    (T : Matrix (Fin m) (Fin r) ℝ) {Ω₁ : Matrix (Fin k) (Fin n) ℝ}
    (hΩ₁ : (Ω₁ * Ω₁ᵀ).PosDef) :
    (stdGaussianMatrix r n).map (fun Ω₂ ↦ T * Ω₂ * Ω₁.pinv) =
      (stdGaussianMatrix r k).map (fun G ↦ T * G * CFC.sqrt (Ω₁ * Ω₁ᵀ)⁻¹) := by
  let S : Matrix (Fin k) (Fin k) ℝ := CFC.sqrt (Ω₁ * Ω₁ᵀ)⁻¹
  have hS_symm : Sᵀ = S := cfcSqrt_transpose_eq (Ω₁ * Ω₁ᵀ)⁻¹
  have hSS : Sᵀ * S = (Ω₁ * Ω₁ᵀ)⁻¹ := by
    rw [hS_symm, CFC.sqrt_mul_sqrt_self _ hΩ₁.inv.posSemidef.nonneg]
  have hpinv := (pinv_eq_of_posDef_mul_transpose hΩ₁).2.2.2
  have h1 : (stdGaussianMatrix r n).map (fun Ω₂ ↦ T * Ω₂ * Ω₁.pinv) =
      matrixNormalMeasure 0 (T * Tᵀ) (Ω₁.pinvᵀ * Ω₁.pinv) := by
    rw [stdGaussianMatrix_def, show (fun Ω₂ : Matrix (Fin r) (Fin n) ℝ ↦ T * Ω₂ * Ω₁.pinv) =
        fun Ω₂ ↦ T * Ω₂ * Ω₁.pinv + 0 by funext _; simp,
      map_mul_mul_add_matrixNormalMeasure 0 Matrix.PosSemidef.one Matrix.PosSemidef.one T Ω₁.pinv 0]
    simp
  have h2 : (stdGaussianMatrix r k).map (fun G ↦ T * G * S) =
      matrixNormalMeasure 0 (T * Tᵀ) (Sᵀ * S) := by
    rw [stdGaussianMatrix_def, show (fun G : Matrix (Fin r) (Fin k) ℝ ↦ T * G * S) =
        fun G ↦ T * G * S + 0 by funext _; simp,
      map_mul_mul_add_matrixNormalMeasure 0 Matrix.PosSemidef.one Matrix.PosSemidef.one T S 0]
    simp
  rw [h1, h2, hpinv, hSS]

/-- **Euclidean Lipschitz continuity of `G ↦ ‖T * G * S‖₂`**: on
`EuclideanSpace ℝ (Fin r × Fin k)`, the operator norm `‖T * G * S‖₂` is
`(‖T‖₂ * ‖S‖₂)`-Lipschitz. -/
theorem lipschitzWith_opNorm_mul_mul {m r k n : ℕ} (T : Matrix (Fin m) (Fin r) ℝ)
    (S : Matrix (Fin k) (Fin n) ℝ) :
    LipschitzWith
      (⟨‖T.toEuclideanLin.toContinuousLinearMap‖ * ‖S.toEuclideanLin.toContinuousLinearMap‖,
        by positivity⟩ : ℝ≥0)
      (fun x : EuclideanSpace ℝ (Fin r × Fin k) ↦
        ‖(T * (Matrix.of fun i j ↦ x.ofLp (i, j)) * S).toEuclideanLin.toContinuousLinearMap‖) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  let X : Matrix (Fin r) (Fin k) ℝ := Matrix.of fun i j ↦ x.ofLp (i, j)
  let Y : Matrix (Fin r) (Fin k) ℝ := Matrix.of fun i j ↦ y.ofLp (i, j)
  have hlin : (T * X * S).toEuclideanLin.toContinuousLinearMap -
      (T * Y * S).toEuclideanLin.toContinuousLinearMap =
      (T * (X - Y) * S).toEuclideanLin.toContinuousLinearMap := by
    rw [Matrix.mul_sub, Matrix.sub_mul]; ext v i; simp [Matrix.toLpLin_apply]
  have hfrob : Real.sqrt (((X - Y)ᵀ * (X - Y)).trace) = dist x y := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    congr 1
    rw [Fintype.sum_prod_type]
    have hsum : ((X - Y)ᵀ * (X - Y)).trace =
        ∑ j : Fin k, ∑ i : Fin r, (x.ofLp (i, j) - y.ofLp (i, j)) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.sub_apply, X, Y, Matrix.of_apply, sq]
    rw [hsum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [Real.dist_eq]
  open scoped Matrix.Norms.L2Operator in
  calc |‖(T * X * S).toEuclideanLin.toContinuousLinearMap‖ -
          ‖(T * Y * S).toEuclideanLin.toContinuousLinearMap‖|
      ≤ ‖(T * X * S).toEuclideanLin.toContinuousLinearMap -
          (T * Y * S).toEuclideanLin.toContinuousLinearMap‖ := abs_norm_sub_norm_le _ _
    _ = ‖(T * (X - Y) * S).toEuclideanLin.toContinuousLinearMap‖ := by rw [hlin]
    _ ≤ ‖T * (X - Y)‖ * ‖S‖ := Matrix.l2_opNorm_mul (T * (X - Y)) S
    _ ≤ (‖T‖ * ‖X - Y‖) * ‖S‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul T (X - Y)) (norm_nonneg S)
    _ = (‖T‖ * ‖S‖) * ‖X - Y‖ := by ring
    _ ≤ (‖T‖ * ‖S‖) * Real.sqrt (((X - Y)ᵀ * (X - Y)).trace) :=
        mul_le_mul_of_nonneg_left (l2_opNorm_le_sqrt_trace_transpose_mul (X - Y)) (by positivity)
    _ = (‖T.toEuclideanLin.toContinuousLinearMap‖ *
          ‖S.toEuclideanLin.toContinuousLinearMap‖) * dist x y := by rw [hfrob]; rfl

private lemma memLp_opNorm_mul_mul_stdGaussianMatrix {m r k n : ℕ}
    (T : Matrix (Fin m) (Fin r) ℝ) (S : Matrix (Fin k) (Fin n) ℝ) :
    MemLp (fun G : Matrix (Fin r) (Fin k) ℝ ↦
        ‖(T * G * S).toEuclideanLin.toContinuousLinearMap‖) 2 (stdGaussianMatrix r k) := by
  let K : ℝ≥0 := ⟨‖T.toEuclideanLin.toContinuousLinearMap‖ *
    ‖S.toEuclideanLin.toContinuousLinearMap‖, by positivity⟩
  have htr_eq : (fun G : Matrix (Fin r) (Fin k) ℝ ↦ (Gᵀ * G).trace) =
      fun G ↦ ∑ j : Fin k, ∑ i : Fin r, (G i j) ^ 2 := by
    funext G; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]
  have hdom : MemLp (fun G : Matrix (Fin r) (Fin k) ℝ ↦
      (K : ℝ) * Real.sqrt ((Gᵀ * G).trace)) 2 (stdGaussianMatrix r k) := by
    have htr_int : Integrable (fun G : Matrix (Fin r) (Fin k) ℝ ↦ (Gᵀ * G).trace)
        (stdGaussianMatrix r k) := by
      rw [htr_eq]
      refine integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun i _ ↦ ?_
      exact (show MemLp (fun G : Matrix (Fin r) (Fin k) ℝ ↦ G i j) 2 (stdGaussianMatrix r k) by
        simpa [stdGaussianMatrix_def] using
          memLp_apply_matrixNormalMeasure (0 : Matrix (Fin r) (Fin k) ℝ) 1 1 i j 2).integrable_sq
    have htr_cont : Continuous fun G : Matrix (Fin r) (Fin k) ℝ ↦ (Gᵀ * G).trace := by
      rw [htr_eq]; fun_prop
    refine ((memLp_two_iff_integrable_sq_norm htr_cont.sqrt.aestronglyMeasurable).mpr ?_).const_mul
      (K : ℝ)
    refine htr_int.congr (ae_of_all _ fun G ↦ ?_)
    change (Gᵀ * G).trace = ‖Real.sqrt (Gᵀ * G).trace‖ ^ 2
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (trace_transpose_mul_nonneg G)]
  have hcont_f : Continuous fun G : Matrix (Fin r) (Fin k) ℝ ↦
      ‖(T * G * S).toEuclideanLin.toContinuousLinearMap‖ := by
    let φ : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
      (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
    exact (continuous_norm.comp (LinearMap.continuous_of_finiteDimensional φ)).comp
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)
  refine hdom.mono' hcont_f.aestronglyMeasurable (ae_of_all _ fun G ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  open scoped Matrix.Norms.L2Operator in
  calc ‖(T * G * S).toEuclideanLin.toContinuousLinearMap‖
      ≤ ‖T * G‖ * ‖S‖ := Matrix.l2_opNorm_mul (T * G) S
    _ ≤ (‖T‖ * ‖G‖) * ‖S‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul T G) (norm_nonneg S)
    _ = (K : ℝ) * ‖G‖ := by
        change (‖T.toEuclideanLin.toContinuousLinearMap‖ * ‖G‖) *
          ‖S.toEuclideanLin.toContinuousLinearMap‖ =
          (‖T.toEuclideanLin.toContinuousLinearMap‖ *
            ‖S.toEuclideanLin.toContinuousLinearMap‖) * ‖G‖
        ring
    _ ≤ (K : ℝ) * Real.sqrt (Gᵀ * G).trace :=
        mul_le_mul_of_nonneg_left (l2_opNorm_le_sqrt_trace_transpose_mul G) K.coe_nonneg

/-- **Even Gaussian Poincaré variance bound for `‖T * G * S‖₂`**: because `G ↦ ‖T * G * S‖₂` is
even and `(‖T‖₂ * ‖S‖₂)`-Lipschitz, its variance under `stdGaussianMatrix r k` is at most
`(1 / 2) * ‖T‖₂² * ‖S‖₂²`. -/
theorem variance_opNorm_mul_mul_stdGaussianMatrix_le_half {m r k n : ℕ}
    (T : Matrix (Fin m) (Fin r) ℝ) (S : Matrix (Fin k) (Fin n) ℝ) :
    Var[fun G ↦ ‖(T * G * S).toEuclideanLin.toContinuousLinearMap‖; stdGaussianMatrix r k] ≤
      (1 / 2 : ℝ) * ‖T.toEuclideanLin.toContinuousLinearMap‖ ^ 2 *
        ‖S.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
  let g : EuclideanSpace ℝ (Fin r × Fin k) → ℝ := fun x ↦
    ‖(T * (Matrix.of fun i j ↦ x.ofLp (i, j)) * S).toEuclideanLin.toContinuousLinearMap‖
  let K : ℝ≥0 := ⟨‖T.toEuclideanLin.toContinuousLinearMap‖ *
    ‖S.toEuclideanLin.toContinuousLinearMap‖, by positivity⟩
  have hlip : LipschitzWith K g := lipschitzWith_opNorm_mul_mul T S
  have heven : ∀ x, g (-x) = g x := fun x ↦ by
    have hneg : (Matrix.of fun i j ↦ ((-x).ofLp (i, j))) =
        -(Matrix.of fun i j ↦ x.ofLp (i, j)) := by ext i j; rfl
    have hclm :
        (T * (-(Matrix.of fun i j ↦ x.ofLp (i, j))) * S).toEuclideanLin.toContinuousLinearMap =
        -((T * (Matrix.of fun i j ↦ x.ofLp (i, j)) * S).toEuclideanLin.toContinuousLinearMap) := by
      rw [Matrix.mul_neg, Matrix.neg_mul]; ext v i; simp [Matrix.toLpLin_apply]
    simp only [g, hneg, hclm, norm_neg]
  have hmp := measurePreserving_toEuclidean_stdGaussianMatrix r k
  have hvar_eq : Var[fun G ↦ ‖(T * G * S).toEuclideanLin.toContinuousLinearMap‖;
        stdGaussianMatrix r k] =
      Var[g; stdGaussian (EuclideanSpace ℝ (Fin r × Fin k))] := by
    have hfn : (fun G : Matrix (Fin r) (Fin k) ℝ ↦
        ‖(T * G * S).toEuclideanLin.toContinuousLinearMap‖) =
        g ∘ fun G ↦ WithLp.toLp 2 fun p : Fin r × Fin k ↦ G p.1 p.2 := by
      funext G; rfl
    rw [hfn, ← variance_map hlip.continuous.measurable.aemeasurable hmp.measurable.aemeasurable,
      hmp.map_eq]
  rw [hvar_eq]
  refine (variance_le_half_sq_of_even_lipschitzWith_stdGaussian hlip heven).trans_eq ?_
  change (1 / 2 : ℝ) * (‖T.toEuclideanLin.toContinuousLinearMap‖ *
      ‖S.toEuclideanLin.toContinuousLinearMap‖) ^ 2 = _
  ring

/-- **Gordon–Chevet + even Gaussian Poincaré squared operator-norm bound**: for fixed `T, S` and
`G ~ stdGaussianMatrix r k`,
`𝔼[‖T G S‖₂²] ≤ (‖T‖₂ ‖S‖_F + ‖T‖_F ‖S‖₂)² + (1 / 2) ‖T‖₂² ‖S‖₂²`. -/
theorem integral_opNorm_mul_mul_stdGaussianMatrix_sq_le_chevet {m r k n : ℕ}
    (T : Matrix (Fin m) (Fin r) ℝ) (S : Matrix (Fin k) (Fin n) ℝ) :
    ∫ G, ‖(T * G * S).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ∂(stdGaussianMatrix r k) ≤
      (‖T.toEuclideanLin.toContinuousLinearMap‖ * Real.sqrt (Sᵀ * S).trace +
          Real.sqrt (Tᵀ * T).trace * ‖S.toEuclideanLin.toContinuousLinearMap‖) ^ 2 +
        (1 / 2 : ℝ) * ‖T.toEuclideanLin.toContinuousLinearMap‖ ^ 2 *
          ‖S.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
  have hmem := memLp_opNorm_mul_mul_stdGaussianMatrix T S
  have hvar_eq := variance_eq_sub hmem
  have hmean_nn : 0 ≤ ∫ G, ‖(T * G * S).toEuclideanLin.toContinuousLinearMap‖
      ∂(stdGaussianMatrix r k) := integral_nonneg fun _ ↦ norm_nonneg _
  have hchevet := integral_opNorm_mul_mul_stdGaussianMatrix_le T S
  have hsq : (∫ G, ‖(T * G * S).toEuclideanLin.toContinuousLinearMap‖
      ∂(stdGaussianMatrix r k)) ^ 2 ≤
      (‖T.toEuclideanLin.toContinuousLinearMap‖ * Real.sqrt (Sᵀ * S).trace +
        Real.sqrt (Tᵀ * T).trace * ‖S.toEuclideanLin.toContinuousLinearMap‖) ^ 2 :=
    pow_le_pow_left₀ hmean_nn hchevet 2
  have hvar := variance_opNorm_mul_mul_stdGaussianMatrix_le_half T S
  simp only [Pi.pow_apply] at hvar_eq
  linarith

/-- **Frobenius squared operator-norm bound**: for fixed `T, S` and `G ~ stdGaussianMatrix r k`,
`𝔼[‖T G S‖₂²] ≤ ‖T‖_F² * ‖S‖_F²`. -/
theorem integral_opNorm_mul_mul_stdGaussianMatrix_sq_le_frobenius {m r k n : ℕ}
    (T : Matrix (Fin m) (Fin r) ℝ) (S : Matrix (Fin k) (Fin n) ℝ) :
    ∫ G, ‖(T * G * S).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ∂(stdGaussianMatrix r k) ≤
      (Tᵀ * T).trace * (Sᵀ * S).trace := by
  have hfrob_pt (G : Matrix (Fin r) (Fin k) ℝ) :
      ‖(T * G * S).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤
        ((T * G * S)ᵀ * (T * G * S)).trace := by
    have h := l2_opNorm_le_sqrt_trace_transpose_mul (T * G * S)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
    rwa [Real.sq_sqrt (trace_transpose_mul_nonneg _)] at hsq
  have htr_exp (G : Matrix (Fin r) (Fin k) ℝ) :
      ((T * G * S)ᵀ * (T * G * S)).trace =
        ∑ i : Fin m, ∑ j : Fin n,
          (∑ a : Fin r, ∑ b : Fin k, (T i a * S b j) * G a b) ^ 2 := by
    have h1 : ((T * G * S)ᵀ * (T * G * S)).trace =
        ∑ i : Fin m, ∑ j : Fin n, ((T * G * S) i j) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
      exact Finset.sum_comm
    rw [h1]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hmem_ent (i : Fin m) (j : Fin n) :
      MemLp (fun G : Matrix (Fin r) (Fin k) ℝ ↦
        ∑ a : Fin r, ∑ b : Fin k, (T i a * S b j) * G a b) 2 (stdGaussianMatrix r k) :=
    memLp_finsetSum Finset.univ fun a _ ↦ memLp_finsetSum Finset.univ fun b _ ↦ by
      simpa [stdGaussianMatrix_def] using
        (memLp_apply_matrixNormalMeasure (0 : Matrix (Fin r) (Fin k) ℝ) 1 1 a b 2).const_mul
          (T i a * S b j)
  have htr_int : Integrable (fun G : Matrix (Fin r) (Fin k) ℝ ↦
      ((T * G * S)ᵀ * (T * G * S)).trace) (stdGaussianMatrix r k) := by
    simp_rw [htr_exp]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hmem_ent i j).integrable_sq
  have hent_int (i : Fin m) (j : Fin n) :
      ∫ G, (∑ a : Fin r, ∑ b : Fin k, (T i a * S b j) * G a b) ^ 2 ∂(stdGaussianMatrix r k) =
        (∑ a : Fin r, (T i a) ^ 2) * ∑ b : Fin k, (S b j) ^ 2 := by
    let c : Fin r × Fin k → ℝ := fun q ↦ T i q.1 * S q.2 j
    have hmp := measurePreserving_entry_stdGaussianMatrix r k
    have hcont : Continuous (fun x : Fin r × Fin k → ℝ ↦ (∑ q : Fin r × Fin k, c q * x q) ^ 2) := by
      fun_prop
    have him := integral_map (μ := stdGaussianMatrix r k) hmp.measurable.aemeasurable
      hcont.aestronglyMeasurable
    rw [hmp.map_eq] at him
    have hfn_eq : ∫ G, (∑ a : Fin r, ∑ b : Fin k, (T i a * S b j) * G a b) ^ 2
          ∂(stdGaussianMatrix r k) =
        ∫ x : Fin r × Fin k → ℝ, (∑ q : Fin r × Fin k, c q * x q) ^ 2
          ∂(Measure.pi fun _ : Fin r × Fin k ↦ gaussianReal 0 1) := by
      rw [him]
      refine integral_congr_ae (ae_of_all _ fun G ↦ ?_)
      simp only [Fintype.sum_prod_type, c]
    rw [hfn_eq]
    have hcoord_mem (q : Fin r × Fin k) :
        MemLp (fun x : Fin r × Fin k → ℝ ↦ c q * x q) 2
          (Measure.pi fun _ : Fin r × Fin k ↦ gaussianReal 0 1) :=
      ((memLp_id_gaussianReal 2).const_mul (c q)).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin r × Fin k ↦ gaussianReal 0 1) q)
    have hmem_lin : MemLp (fun x : Fin r × Fin k → ℝ ↦ ∑ q : Fin r × Fin k, c q * x q) 2
        (Measure.pi fun _ : Fin r × Fin k ↦ gaussianReal 0 1) :=
      memLp_finsetSum Finset.univ fun q _ ↦ hcoord_mem q
    have hmean0 : ∫ x, ∑ q : Fin r × Fin k, c q * x q
        ∂(Measure.pi fun _ : Fin r × Fin k ↦ gaussianReal 0 1) = 0 := by
      rw [integral_finsetSum Finset.univ fun q _ ↦ (hcoord_mem q).integrable one_le_two]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      have hmq := measurePreserving_eval (fun _ : Fin r × Fin k ↦ gaussianReal 0 1) q
      rw [integral_const_mul,
        show (∫ a : Fin r × Fin k → ℝ, a q ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) =
            ∫ t : ℝ, t ∂gaussianReal 0 1 by
          have himq := integral_map (μ := Measure.pi fun _ : Fin r × Fin k ↦ gaussianReal 0 1)
            hmq.measurable.aemeasurable (continuous_id (X := ℝ)).aestronglyMeasurable
          rw [hmq.map_eq] at himq; exact himq.symm,
        integral_id_gaussianReal, mul_zero]
    have hvar := variance_eq_sub hmem_lin
    simp only [Pi.pow_apply] at hvar
    rw [hmean0, zero_pow two_ne_zero, sub_zero] at hvar
    rw [← hvar, show (fun x : Fin r × Fin k → ℝ ↦ ∑ q : Fin r × Fin k, c q * x q) =
        ∑ q : Fin r × Fin k, fun x : Fin r × Fin k → ℝ ↦ c q * x q by funext x; simp,
      variance_sum_pi (X := fun q (t : ℝ) ↦ c q * t)
        (fun q ↦ (memLp_id_gaussianReal 2).const_mul (c q))]
    have hterm : ∀ q : Fin r × Fin k, Var[fun t : ℝ ↦ c q * t; gaussianReal 0 1] = c q ^ 2 := by
      intro q
      change Var[fun t : ℝ ↦ c q * (id t); gaussianReal 0 1] = c q ^ 2
      rw [variance_const_mul, variance_id_gaussianReal, NNReal.coe_one, mul_one]
    simp_rw [hterm, c, mul_pow, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
  calc ∫ G, ‖(T * G * S).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ∂(stdGaussianMatrix r k)
      ≤ ∫ G, ((T * G * S)ᵀ * (T * G * S)).trace ∂(stdGaussianMatrix r k) :=
        integral_mono (memLp_opNorm_mul_mul_stdGaussianMatrix T S).integrable_sq htr_int hfrob_pt
    _ = ∑ i : Fin m, ∑ j : Fin n,
          ∫ G, (∑ a : Fin r, ∑ b : Fin k, (T i a * S b j) * G a b) ^ 2
            ∂(stdGaussianMatrix r k) := by
        simp_rw [htr_exp]
        rw [integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ (hmem_ent i j).integrable_sq]
        refine Finset.sum_congr rfl fun i _ ↦
          integral_finsetSum Finset.univ fun j _ ↦ (hmem_ent i j).integrable_sq
    _ = (Tᵀ * T).trace * (Sᵀ * S).trace := by
        simp_rw [hent_int, ← Finset.mul_sum, ← Finset.sum_mul]
        congr 1
        · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
          exact Finset.sum_comm
        · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]

/-- **One-sided Gaussian tail bound for `‖T * G * S‖₂`**: for fixed `T, S` and `u ≥ 0`,
`P(‖T G S‖₂ > ‖T‖₂ ‖S‖_F + ‖T‖_F ‖S‖₂ + u ‖T‖₂ ‖S‖₂) ≤ exp (-u² / 2)`. -/
theorem measureReal_opNorm_mul_mul_stdGaussianMatrix_gt_le {m r k n : ℕ}
    (T : Matrix (Fin m) (Fin r) ℝ) (S : Matrix (Fin k) (Fin n) ℝ) {u : ℝ} (hu : 0 ≤ u) :
    (stdGaussianMatrix r k).real
        {G | ‖T.toEuclideanLin.toContinuousLinearMap‖ * Real.sqrt (Sᵀ * S).trace +
            Real.sqrt (Tᵀ * T).trace * ‖S.toEuclideanLin.toContinuousLinearMap‖ +
            u * ‖T.toEuclideanLin.toContinuousLinearMap‖ *
              ‖S.toEuclideanLin.toContinuousLinearMap‖ <
          ‖(T * G * S).toEuclideanLin.toContinuousLinearMap‖} ≤
      Real.exp (-u ^ 2 / 2) := by
  let K : ℝ≥0 := ⟨‖T.toEuclideanLin.toContinuousLinearMap‖ *
    ‖S.toEuclideanLin.toContinuousLinearMap‖, by positivity⟩
  let g : EuclideanSpace ℝ (Fin r × Fin k) → ℝ := fun x ↦
    ‖(T * (Matrix.of fun i j ↦ x.ofLp (i, j)) * S).toEuclideanLin.toContinuousLinearMap‖
  have hlip : LipschitzWith K g := lipschitzWith_opNorm_mul_mul T S
  by_cases hK : (K : ℝ) = 0
  · have hzero : ∀ G : Matrix (Fin r) (Fin k) ℝ,
        ‖(T * G * S).toEuclideanLin.toContinuousLinearMap‖ = 0 := fun G ↦ by
      have hKeq : ‖T.toEuclideanLin.toContinuousLinearMap‖ *
          ‖S.toEuclideanLin.toContinuousLinearMap‖ = 0 := hK
      have hmul : ‖T.toEuclideanLin.toContinuousLinearMap‖ = 0 ∨
          ‖S.toEuclideanLin.toContinuousLinearMap‖ = 0 := mul_eq_zero.mp hKeq
      open scoped Matrix.Norms.L2Operator in
      have hle : ‖(T * G * S).toEuclideanLin.toContinuousLinearMap‖ ≤
          ‖T.toEuclideanLin.toContinuousLinearMap‖ * ‖G.toEuclideanLin.toContinuousLinearMap‖ *
            ‖S.toEuclideanLin.toContinuousLinearMap‖ :=
        (Matrix.l2_opNorm_mul (T * G) S).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul T G) (norm_nonneg S))
      rcases hmul with hT | hS
      · rw [hT, zero_mul, zero_mul] at hle; exact le_antisymm hle (norm_nonneg _)
      · rw [hS, mul_zero] at hle; exact le_antisymm hle (norm_nonneg _)
    have hempty : {G : Matrix (Fin r) (Fin k) ℝ |
        ‖T.toEuclideanLin.toContinuousLinearMap‖ * Real.sqrt (Sᵀ * S).trace +
            Real.sqrt (Tᵀ * T).trace * ‖S.toEuclideanLin.toContinuousLinearMap‖ +
            u * ‖T.toEuclideanLin.toContinuousLinearMap‖ *
              ‖S.toEuclideanLin.toContinuousLinearMap‖ <
          ‖(T * G * S).toEuclideanLin.toContinuousLinearMap‖} = ∅ := by
      ext G; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, hzero G]
      positivity
    rw [hempty, measureReal_empty]; exact (Real.exp_pos _).le
  · have hKpos : 0 < (K : ℝ) := lt_of_le_of_ne K.coe_nonneg (Ne.symm hK)
    have hmp := measurePreserving_toEuclidean_stdGaussianMatrix r k
    have hmean_eq : ∫ y, g y ∂stdGaussian (EuclideanSpace ℝ (Fin r × Fin k)) =
        ∫ G, ‖(T * G * S).toEuclideanLin.toContinuousLinearMap‖ ∂(stdGaussianMatrix r k) := by
      rw [← hmp.map_eq,
        integral_map hmp.measurable.aemeasurable hlip.continuous.aestronglyMeasurable]
      rfl
    have hchevet : ∫ y, g y ∂stdGaussian (EuclideanSpace ℝ (Fin r × Fin k)) ≤
        ‖T.toEuclideanLin.toContinuousLinearMap‖ * Real.sqrt (Sᵀ * S).trace +
          Real.sqrt (Tᵀ * T).trace * ‖S.toEuclideanLin.toContinuousLinearMap‖ := by
      rw [hmean_eq]; exact integral_opNorm_mul_mul_stdGaussianMatrix_le T S
    have hsub : {G : Matrix (Fin r) (Fin k) ℝ |
          ‖T.toEuclideanLin.toContinuousLinearMap‖ * Real.sqrt (Sᵀ * S).trace +
              Real.sqrt (Tᵀ * T).trace * ‖S.toEuclideanLin.toContinuousLinearMap‖ +
              u * ‖T.toEuclideanLin.toContinuousLinearMap‖ *
                ‖S.toEuclideanLin.toContinuousLinearMap‖ <
            ‖(T * G * S).toEuclideanLin.toContinuousLinearMap‖} ⊆
        (fun G : Matrix (Fin r) (Fin k) ℝ ↦
            WithLp.toLp 2 fun p : Fin r × Fin k ↦ G p.1 p.2) ⁻¹'
          {x | u * (K : ℝ) ≤ g x - ∫ y, g y ∂stdGaussian (EuclideanSpace ℝ (Fin r × Fin k))} := by
      intro G hG
      simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hG ⊢
      have hK_eq : u * (K : ℝ) = u * ‖T.toEuclideanLin.toContinuousLinearMap‖ *
          ‖S.toEuclideanLin.toContinuousLinearMap‖ := by
        change u * (‖T.toEuclideanLin.toContinuousLinearMap‖ *
          ‖S.toEuclideanLin.toContinuousLinearMap‖) = _
        ring
      have hgG : g (WithLp.toLp 2 fun p : Fin r × Fin k ↦ G p.1 p.2) =
          ‖(T * G * S).toEuclideanLin.toContinuousLinearMap‖ := rfl
      linarith
    have hms : MeasurableSet {x : EuclideanSpace ℝ (Fin r × Fin k) |
        u * (K : ℝ) ≤ g x - ∫ y, g y ∂stdGaussian (EuclideanSpace ℝ (Fin r × Fin k))} :=
      measurableSet_le measurable_const (hlip.continuous.measurable.sub measurable_const)
    calc (stdGaussianMatrix r k).real _
        ≤ (stdGaussianMatrix r k).real ((fun G : Matrix (Fin r) (Fin k) ℝ ↦
              WithLp.toLp 2 fun p : Fin r × Fin k ↦ G p.1 p.2) ⁻¹'
            {x | u * (K : ℝ) ≤
              g x - ∫ y, g y ∂stdGaussian (EuclideanSpace ℝ (Fin r × Fin k))}) :=
          measureReal_mono hsub
      _ = (stdGaussian (EuclideanSpace ℝ (Fin r × Fin k))).real
            {x | u * (K : ℝ) ≤ g x - ∫ y, g y ∂stdGaussian (EuclideanSpace ℝ (Fin r × Fin k))} := by
          rw [Measure.real, Measure.real, ← Measure.map_apply hmp.measurable hms, hmp.map_eq]
      _ ≤ Real.exp (-(u * (K : ℝ)) ^ 2 / (2 * (K : ℝ) ^ 2)) :=
          measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith hlip
            (mul_nonneg hu hKpos.le)
      _ = Real.exp (-u ^ 2 / 2) := by congr 1; field_simp [hKpos.ne']

end FixedRightFactor

/-! ### 3. Unconditional Halko–Martinsson–Tropp Theorems 10.2 and 10.8 -/

section HalkoMartinssonTropp

private lemma algebraic_sq_hmt_min {a b F0 E0 : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hF0 : 0 ≤ F0) (hE0 : 0 ≤ E0) :
    min (b ^ 2 * F0 ^ 2)
      (a ^ 2 * F0 ^ 2 + 2 * Real.sqrt (17 / 20 : ℝ) * a * b * F0 * E0 +
        (17 / 20 : ℝ) * (b ^ 2 + (1 / 2 : ℝ) * a ^ 2) * E0 ^ 2) ≤
      (a * F0 + b * E0) ^ 2 := by
  have hb : 0 ≤ b := ha.trans hab
  have hsq17 : Real.sqrt (17 / 20 : ℝ) ≤ 922 / 1000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  by_cases h1 : 9 * E0 ≤ 5 * F0
  · refine (min_le_right _ _).trans ?_
    have hcoeff : (156 / 1000 : ℝ) ≤ 2 * (1 - Real.sqrt (17 / 20 : ℝ)) := by linarith
    have hcross : (156 / 1000 : ℝ) * (9 / 5 : ℝ) * a ^ 2 * E0 ^ 2 ≤
        2 * (1 - Real.sqrt (17 / 20 : ℝ)) * a * b * F0 * E0 := by
      have h1' : (9 / 5 : ℝ) * E0 ≤ F0 := by linarith
      have h2 : a * E0 * ((9 / 5 : ℝ) * (a * E0)) ≤ a * b * F0 * E0 := by
        have hstep1 : a * a ≤ a * b := mul_le_mul_of_nonneg_left hab ha
        have hstep2 : (a * a) * ((9 / 5 : ℝ) * E0) ≤ (a * b) * F0 :=
          mul_le_mul hstep1 h1' (by positivity) (by positivity)
        have hstep3 := mul_le_mul_of_nonneg_right hstep2 hE0
        linarith
      calc (156 / 1000 : ℝ) * (9 / 5 : ℝ) * a ^ 2 * E0 ^ 2
          = (156 / 1000 : ℝ) * (a * E0 * ((9 / 5 : ℝ) * (a * E0))) := by ring
        _ ≤ 2 * (1 - Real.sqrt (17 / 20 : ℝ)) * (a * b * F0 * E0) :=
            mul_le_mul hcoeff h2 (by positivity) (by linarith)
        _ = 2 * (1 - Real.sqrt (17 / 20 : ℝ)) * a * b * F0 * E0 := by ring
    have hb2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
    nlinarith [sq_nonneg a, sq_nonneg E0]
  · by_cases h2 : 3 * a ^ 2 ≤ b ^ 2
    · refine (min_le_right _ _).trans ?_
      have h17_le : 0 ≤ 1 - Real.sqrt (17 / 20 : ℝ) := by linarith
      have hcross_nn : 0 ≤ 2 * (1 - Real.sqrt (17 / 20 : ℝ)) * a * b * F0 * E0 := by positivity
      nlinarith [sq_nonneg E0]
    · refine (min_le_left _ _).trans ?_
      by_cases hFE : F0 ≤ E0
      · have : F0 ^ 2 ≤ E0 ^ 2 := pow_le_pow_left₀ hF0 hFE 2
        nlinarith [sq_nonneg b, mul_nonneg (mul_nonneg ha (ha.trans hab)) (mul_nonneg hF0 hE0)]
      · have h59 : 5 * F0 ≤ 9 * E0 := le_of_not_ge h1
        have hb3 : b ^ 2 ≤ 3 * a ^ 2 := le_of_not_ge h2
        have hEF : E0 ≤ F0 := le_of_not_ge hFE
        have hFE_sq : 0 ≤ F0 ^ 2 - E0 ^ 2 := by nlinarith
        have hb_diff : b ^ 2 * (F0 ^ 2 - E0 ^ 2) ≤ 3 * a ^ 2 * (F0 ^ 2 - E0 ^ 2) :=
          mul_le_mul_of_nonneg_right hb3 hFE_sq
        have hpoly : 0 ≤ 3 * E0 ^ 2 + 2 * F0 * E0 - 2 * F0 ^ 2 := by
          have : 2 * F0 * (F0 - E0) ≤ 2 * ((9 / 5 : ℝ) * E0) * ((4 / 5 : ℝ) * E0) :=
            mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
          nlinarith
        have ha_poly : 0 ≤ a ^ 2 * (3 * E0 ^ 2 + 2 * F0 * E0 - 2 * F0 ^ 2) :=
          mul_nonneg (sq_nonneg a) hpoly
        have hab_cross : 2 * a ^ 2 * F0 * E0 ≤ 2 * a * b * F0 * E0 := by
          have := mul_le_mul_of_nonneg_left hab ha
          nlinarith [mul_nonneg hF0 hE0]
        nlinarith

private lemma continuous_l2OpNorm (m k : ℕ) :
    Continuous fun M : Matrix (Fin m) (Fin k) ℝ ↦ ‖M.toEuclideanLin.toContinuousLinearMap‖ := by
  let L : Matrix (Fin m) (Fin k) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
  exact continuous_norm.comp (LinearMap.continuous_of_finiteDimensional L)

private lemma measurable_opNorm_mul_mul_pinv_prod {m r k n : ℕ}
    (T : Matrix (Fin m) (Fin r) ℝ) :
    Measurable fun q : Matrix (Fin k) (Fin n) ℝ × Matrix (Fin r) (Fin n) ℝ ↦
      ‖(T * q.2 * q.1.pinv).toEuclideanLin.toContinuousLinearMap‖ := by
  have h1 : Measurable fun q : Matrix (Fin k) (Fin n) ℝ × Matrix (Fin r) (Fin n) ℝ ↦ T * q.2 :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ by
      simp_rw [Matrix.mul_apply]
      exact Finset.measurable_sum _ fun a _ ↦
        measurable_const.mul ((Matrix.measurable_apply (i := a) (j := j)).comp measurable_snd)
  have h2 : Measurable fun q : Matrix (Fin k) (Fin n) ℝ × Matrix (Fin r) (Fin n) ℝ ↦ q.1.pinv :=
    Matrix.measurable_pinv.comp measurable_fst
  have hprod : Measurable fun q : Matrix (Fin k) (Fin n) ℝ × Matrix (Fin r) (Fin n) ℝ ↦
      (T * q.2) * q.1.pinv :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ by
      simp_rw [Matrix.mul_apply]
      exact Finset.measurable_sum _ fun a _ ↦
        ((Matrix.measurable_apply (i := i) (j := a)).comp h1).mul
          ((Matrix.measurable_apply (i := a) (j := j)).comp h2)
  exact (continuous_l2OpNorm m k).measurable.comp hprod

private lemma integral_opNorm_mul_mul_pinv_fiber {m r k n : ℕ}
    (T : Matrix (Fin m) (Fin r) ℝ) {Ω₁ : Matrix (Fin k) (Fin n) ℝ}
    (hΩ₁ : (Ω₁ * Ω₁ᵀ).PosDef) :
    (∫ Ω₂, ‖(T * Ω₂ * Ω₁.pinv).toEuclideanLin.toContinuousLinearMap‖
        ∂(stdGaussianMatrix r n) =
      ∫ G, ‖(T * G * CFC.sqrt (Ω₁ * Ω₁ᵀ)⁻¹).toEuclideanLin.toContinuousLinearMap‖
        ∂(stdGaussianMatrix r k)) ∧
    (∫ Ω₂, ‖(T * Ω₂ * Ω₁.pinv).toEuclideanLin.toContinuousLinearMap‖ ^ 2
        ∂(stdGaussianMatrix r n) =
      ∫ G, ‖(T * G * CFC.sqrt (Ω₁ * Ω₁ᵀ)⁻¹).toEuclideanLin.toContinuousLinearMap‖ ^ 2
        ∂(stdGaussianMatrix r k)) := by
  have hφ_cont := continuous_l2OpNorm m k
  have hmap := map_mul_mul_pinv_stdGaussianMatrix_eq_map_mul_mul_cfcSqrt T hΩ₁
  have hm1 : Measurable (fun Ω₂ : Matrix (Fin r) (Fin n) ℝ ↦ T * Ω₂ * Ω₁.pinv) :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  have hm2 : Measurable (fun G : Matrix (Fin r) (Fin k) ℝ ↦ T * G * CFC.sqrt (Ω₁ * Ω₁ᵀ)⁻¹) :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  constructor
  · have hL := integral_map (μ := stdGaussianMatrix r n) hm1.aemeasurable
      hφ_cont.aestronglyMeasurable
    have hR := integral_map (μ := stdGaussianMatrix r k) hm2.aemeasurable
      hφ_cont.aestronglyMeasurable
    rw [hmap] at hL; exact hL.symm.trans hR
  · have hL := integral_map (μ := stdGaussianMatrix r n) hm1.aemeasurable
      (hφ_cont.pow 2).aestronglyMeasurable
    have hR := integral_map (μ := stdGaussianMatrix r k) hm2.aemeasurable
      (hφ_cont.pow 2).aestronglyMeasurable
    rw [hmap] at hL; exact hL.symm.trans hR

private lemma measurable_trace_inv_sym (k : ℕ) :
    Measurable fun W : SymMat k ↦ (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace := by
  have h1 : Measurable fun B : SymMat k ↦ (B : Matrix (Fin k) (Fin k) ℝ).trace :=
    Finset.measurable_sum _ fun i _ ↦ selfAdjoint.measurable_coe_apply i i
  simpa [Function.comp_def, coe_symmetricInv] using h1.comp measurable_symmetricInv

private lemma integrable_trace_inv_wishart {k p : ℕ} (hp : 2 ≤ p) :
    Integrable (fun W : SymMat k ↦ (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace)
      (nonsingularWishartMeasure ((k : ℝ) + p) (1 : Matrix (Fin k) (Fin k) ℝ)) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  let trL : SymMat k →L[ℝ] ℝ :=
    (Matrix.traceLinearMap (Fin k) ℝ ℝ ∘ₗ (SymMat k).subtype).toContinuousLinearMap
  have hi := trL.integrable_comp (integrable_id_inverseWishartMeasure (p := k)
    (n := (k : ℝ) + p) Matrix.PosDef.one (by linarith))
  rw [inverseWishartMeasure_def, inv_one,
    integrable_map_measure trL.continuous.aestronglyMeasurable
      measurable_symmetricInv.aemeasurable] at hi
  exact hi.congr (ae_of_all _ fun W ↦ by simp [trL, coe_symmetricInv])

private lemma wishartMinEigenvalue_pos_of_pos {k : ℕ} (hk : 1 ≤ k)
    {W : SymMat k} (hW : (W : Matrix (Fin k) (Fin k) ℝ).PosDef) :
    0 < wishartMinEigenvalue W := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact wishartMinEigenvalue_pos hW

private lemma memLp_sqrt_trace_inv_wishart {k p : ℕ} (hp : 2 ≤ p) :
    MemLp (fun W : SymMat k ↦ Real.sqrt (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace) 2
      (nonsingularWishartMeasure ((k : ℝ) + p) (1 : Matrix (Fin k) (Fin k) ℝ)) := by
  refine (memLp_two_iff_integrable_sq_norm
    (measurable_trace_inv_sym k).sqrt.aestronglyMeasurable).mpr ?_
  refine (integrable_trace_inv_wishart (k := k) hp).congr ?_
  filter_upwards [ae_posDef_nonsingularWishartMeasure ((k : ℝ) + p)
    (1 : Matrix (Fin k) (Fin k) ℝ)] with W hW
  have hnn : 0 ≤ (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace :=
    Finset.sum_nonneg fun _ _ ↦ hW.inv.posSemidef.diag_nonneg
  exact (Real.sq_sqrt hnn).symm.trans (by rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)])

private lemma memLp_inv_sqrt_minEig_wishart {k p : ℕ} (hk : 1 ≤ k) (hp : 2 ≤ p) :
    MemLp (fun W : SymMat k ↦ (Real.sqrt (wishartMinEigenvalue W))⁻¹) 2
      (nonsingularWishartMeasure ((k : ℝ) + p) (1 : Matrix (Fin k) (Fin k) ℝ)) := by
  refine (memLp_two_iff_integrable_sq_norm
    ((measurable_wishartMinEigenvalue k).sqrt.inv).aestronglyMeasurable).mpr ?_
  refine (integrable_inv_minEigenvalue_nonsingularWishartMeasure hk hp).congr ?_
  filter_upwards [ae_posDef_nonsingularWishartMeasure ((k : ℝ) + p)
    (1 : Matrix (Fin k) (Fin k) ℝ)] with W hW
  have hpos := wishartMinEigenvalue_pos_of_pos hk hW
  change (wishartMinEigenvalue W)⁻¹ = ‖(Real.sqrt (wishartMinEigenvalue W))⁻¹‖ ^ 2
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt hpos.le]

/-- **Integrability of `‖T * Ω₂ * Ω₁.pinv‖₂²`** under
`(stdGaussianMatrix k (k + p)).prod (stdGaussianMatrix r (k + p))` for all `k : ℕ` and `p ≥ 2`. -/
theorem integrable_opNorm_mul_mul_pinv_sq_prod {m r k p : ℕ} (hp : 2 ≤ p)
    (T : Matrix (Fin m) (Fin r) ℝ) :
    Integrable (fun q : Matrix (Fin k) (Fin (k + p)) ℝ × Matrix (Fin r) (Fin (k + p)) ℝ ↦
        ‖(T * q.2 * q.1.pinv).toEuclideanLin.toContinuousLinearMap‖ ^ 2)
      ((stdGaussianMatrix k (k + p)).prod (stdGaussianMatrix r (k + p))) := by
  let μ₁ := stdGaussianMatrix k (k + p)
  let μ₂ := stdGaussianMatrix r (k + p)
  have hmeas := (measurable_opNorm_mul_mul_pinv_prod (k := k) (n := k + p) T).pow_const 2
  refine (integrable_prod_iff hmeas.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_posDef_mul_transpose_stdGaussianMatrix (k := k) (n := k + p)
      (Nat.le_add_right k p)] with Ω₁ hΩ₁
    have hm1 : Measurable (fun Ω₂ : Matrix (Fin r) (Fin (k + p)) ℝ ↦ T * Ω₂ * Ω₁.pinv) :=
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
    have hφ_cont : Continuous (fun M : Matrix (Fin m) (Fin k) ℝ ↦
        ‖M.toEuclideanLin.toContinuousLinearMap‖ ^ 2) := (continuous_l2OpNorm m k).pow 2
    have hm2 : Measurable (fun G : Matrix (Fin r) (Fin k) ℝ ↦
        T * G * CFC.sqrt (Ω₁ * Ω₁ᵀ)⁻¹) :=
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
    have hmem2 : Integrable ((fun M : Matrix (Fin m) (Fin k) ℝ ↦
        ‖M.toEuclideanLin.toContinuousLinearMap‖ ^ 2) ∘ fun G : Matrix (Fin r) (Fin k) ℝ ↦
        T * G * CFC.sqrt (Ω₁ * Ω₁ᵀ)⁻¹) (stdGaussianMatrix r k) :=
      (memLp_opNorm_mul_mul_stdGaussianMatrix T (CFC.sqrt (Ω₁ * Ω₁ᵀ)⁻¹)).integrable_sq
    rw [← integrable_map_measure hφ_cont.aestronglyMeasurable hm2.aemeasurable] at hmem2
    rw [← map_mul_mul_pinv_stdGaussianMatrix_eq_map_mul_mul_cfcSqrt T hΩ₁] at hmem2
    exact (integrable_map_measure hφ_cont.aestronglyMeasurable hm1.aemeasurable).mp hmem2
  · have htr_int : Integrable (fun Ω₁ : Matrix (Fin k) (Fin (k + p)) ℝ ↦
        (Tᵀ * T).trace * ((Ω₁ * Ω₁ᵀ)⁻¹).trace) μ₁ := by
      have hmap := map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure (k := k) (n := k + p)
        (Nat.le_add_right k p)
      have htr_w := integrable_trace_inv_wishart (k := k) hp
      have htr_eq : ((k + p : ℕ) : ℝ) = (k : ℝ) + p := by push_cast; ring
      rw [htr_eq] at hmap; rw [← hmap] at htr_w
      exact ((integrable_map_measure (measurable_trace_inv_sym k).aestronglyMeasurable
        (measurable_gramSym k (k + p)).aemeasurable).mp htr_w).const_mul (Tᵀ * T).trace
    refine htr_int.mono'
      (hmeas.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable ?_
    filter_upwards [ae_posDef_mul_transpose_stdGaussianMatrix (k := k) (n := k + p)
      (Nat.le_add_right k p)] with Ω₁ hΩ₁
    have hnn : 0 ≤ ∫ Ω₂, ‖‖(T * Ω₂ * Ω₁.pinv).toEuclideanLin.toContinuousLinearMap‖ ^ 2‖ ∂μ₂ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    have hnorm_eq : (∫ Ω₂, ‖‖(T * Ω₂ * Ω₁.pinv).toEuclideanLin.toContinuousLinearMap‖ ^ 2‖ ∂μ₂) =
        ∫ Ω₂, ‖(T * Ω₂ * Ω₁.pinv).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ∂μ₂ :=
      integral_congr_ae (ae_of_all _ fun _ ↦ Real.norm_of_nonneg (sq_nonneg _))
    rw [Real.norm_of_nonneg hnn, hnorm_eq, (integral_opNorm_mul_mul_pinv_fiber T hΩ₁).2]
    have hfrob := integral_opNorm_mul_mul_stdGaussianMatrix_sq_le_frobenius
      T (CFC.sqrt (Ω₁ * Ω₁ᵀ)⁻¹)
    rw [cfcSqrt_transpose_eq, CFC.sqrt_mul_sqrt_self _ hΩ₁.inv.posSemidef.nonneg] at hfrob
    exact hfrob

/-- **Unconditional Halko–Martinsson–Tropp Theorem 10.2 (squared expectation bound, product form)**:
for ALL `k : ℕ`, `p ≥ 2`, and ALL real matrices `T : Matrix (Fin m) (Fin r) ℝ`,
`𝔼[‖T Ω₂ Ω₁†‖₂²] ≤ (√(k / (p - 1)) * ‖T‖₂ + (e * √(k + p) / p) * ‖T‖_F)²`. -/
theorem integral_opNorm_mul_mul_pinv_sq_prod_le {m r k p : ℕ} (hp : 2 ≤ p)
    (T : Matrix (Fin m) (Fin r) ℝ) :
    ∫ q : Matrix (Fin k) (Fin (k + p)) ℝ × Matrix (Fin r) (Fin (k + p)) ℝ,
        ‖(T * q.2 * q.1.pinv).toEuclideanLin.toContinuousLinearMap‖ ^ 2
        ∂((stdGaussianMatrix k (k + p)).prod (stdGaussianMatrix r (k + p))) ≤
      (Real.sqrt ((k : ℝ) / ((p : ℝ) - 1)) * ‖T.toEuclideanLin.toContinuousLinearMap‖ +
        (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / (p : ℝ)) * Real.sqrt (Tᵀ * T).trace) ^ 2 := by
  by_cases hk0 : k = 0
  · subst hk0
    have hz : ∀ q : Matrix (Fin 0) (Fin (0 + p)) ℝ × Matrix (Fin r) (Fin (0 + p)) ℝ,
        ‖(T * q.2 * q.1.pinv).toEuclideanLin.toContinuousLinearMap‖ ^ 2 = 0 := fun q ↦ by
      rw [show (T * q.2 * q.1.pinv).toEuclideanLin.toContinuousLinearMap = 0 by
        ext v i; simp [Subsingleton.elim v 0], norm_zero, zero_pow two_ne_zero]
    simp_rw [hz]; rw [integral_zero]; positivity
  have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  let μ₁ := stdGaussianMatrix k (k + p)
  let μ₂ := stdGaussianMatrix r (k + p)
  have hint_sq := integrable_opNorm_mul_mul_pinv_sq_prod (k := k) hp T
  have hmap := map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure (k := k) (n := k + p)
    (Nat.le_add_right k p)
  have hkp : ((k + p : ℕ) : ℝ) = (k : ℝ) + p := by push_cast; ring
  rw [hkp] at hmap
  set ν := nonsingularWishartMeasure ((k : ℝ) + p) (1 : Matrix (Fin k) (Fin k) ℝ)
  have : IsProbabilityMeasure ν :=
    isProbabilityMeasure_nonsingularWishartMeasure Matrix.PosDef.one (by linarith)
  set a : ℝ := ‖T.toEuclideanLin.toContinuousLinearMap‖
  set b : ℝ := Real.sqrt (Tᵀ * T).trace
  set F0 : ℝ := Real.sqrt ((k : ℝ) / ((p : ℝ) - 1))
  set E0 : ℝ := Real.exp 1 * Real.sqrt ((k : ℝ) + p) / (p : ℝ)
  have ha : 0 ≤ a := norm_nonneg _
  have hab : a ≤ b := l2_opNorm_le_sqrt_trace_transpose_mul T
  have hF0 : 0 ≤ F0 := Real.sqrt_nonneg _
  have hE0 : 0 ≤ E0 := by positivity
  have htr_int := integrable_trace_inv_wishart (k := k) hp
  have hmin_int := integrable_inv_minEigenvalue_nonsingularWishartMeasure hk hp
  have htr_meas := measurable_trace_inv_sym k
  have htr_val : ∫ W : SymMat k, (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace ∂ν = F0 ^ 2 := by
    have hdiv_nn : 0 ≤ (k : ℝ) / ((p : ℝ) - 1) := div_nonneg (Nat.cast_nonneg k) (by linarith)
    rw [integral_trace_inv_nonsingularWishartMeasure_one k hp, Real.sq_sqrt hdiv_nn]
  have hmin_val : ∫ W : SymMat k, (wishartMinEigenvalue W)⁻¹ ∂ν ≤ (17 / 20 : ℝ) * E0 ^ 2 := by
    have hE0_sq : E0 ^ 2 = Real.exp 1 ^ 2 * ((k : ℝ) + p) / (p : ℝ) ^ 2 := by
      simp only [E0, div_pow, mul_pow]
      rw [Real.sq_sqrt (by positivity)]
    rw [hE0_sq]; exact integral_inv_minEigenvalue_nonsingularWishartMeasure_le_universal hk hp
  -- Branch 1: Frobenius bound `𝔼[‖T Ω₂ Ω₁†‖₂²] ≤ b² F0²`.
  have hbranch1 : ∫ q, ‖(T * q.2 * q.1.pinv).toEuclideanLin.toContinuousLinearMap‖ ^ 2
        ∂(μ₁.prod μ₂) ≤ b ^ 2 * F0 ^ 2 := by
    rw [integral_prod _ hint_sq]
    have hdom_ν : Integrable (fun W : SymMat k ↦ b ^ 2 * (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace)
        ν := htr_int.const_mul (b ^ 2)
    have hdom_μ₁ : Integrable (fun Ω₁ ↦ b ^ 2 * ((Ω₁ * Ω₁ᵀ)⁻¹).trace) μ₁ := by
      rw [← hmap] at hdom_ν
      exact (integrable_map_measure (measurable_const.mul htr_meas).aestronglyMeasurable
        (measurable_gramSym k (k + p)).aemeasurable).mp hdom_ν
    have hae : ∀ᵐ Ω₁ ∂μ₁,
        ∫ Ω₂, ‖(T * Ω₂ * Ω₁.pinv).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ∂μ₂ ≤
          b ^ 2 * ((Ω₁ * Ω₁ᵀ)⁻¹).trace := by
      filter_upwards [ae_posDef_mul_transpose_stdGaussianMatrix (k := k) (n := k + p)
        (Nat.le_add_right k p)] with Ω₁ hΩ₁
      rw [(integral_opNorm_mul_mul_pinv_fiber T hΩ₁).2]
      have hf := integral_opNorm_mul_mul_stdGaussianMatrix_sq_le_frobenius T (CFC.sqrt (Ω₁ * Ω₁ᵀ)⁻¹)
      rw [cfcSqrt_transpose_eq, CFC.sqrt_mul_sqrt_self _ hΩ₁.inv.posSemidef.nonneg,
        ← Real.sq_sqrt (trace_transpose_mul_nonneg T)] at hf
      exact hf
    have hmap_int := integral_map (μ := μ₁) (f := fun W : SymMat k ↦
        b ^ 2 * (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace)
      (measurable_gramSym k (k + p)).aemeasurable
      (measurable_const.mul htr_meas).aestronglyMeasurable
    rw [hmap] at hmap_int
    calc ∫ Ω₁, ∫ Ω₂, ‖(T * Ω₂ * Ω₁.pinv).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ∂μ₂ ∂μ₁
        ≤ ∫ Ω₁, b ^ 2 * ((Ω₁ * Ω₁ᵀ)⁻¹).trace ∂μ₁ :=
          integral_mono_ae hint_sq.integral_prod_left hdom_μ₁ hae
      _ = ∫ W, b ^ 2 * (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace ∂ν := hmap_int.symm
      _ = b ^ 2 * F0 ^ 2 := by rw [integral_const_mul, htr_val]
  -- Branch 2: Gordon–Chevet + even Gaussian Poincaré bound.
  have hbranch2 : ∫ q, ‖(T * q.2 * q.1.pinv).toEuclideanLin.toContinuousLinearMap‖ ^ 2
        ∂(μ₁.prod μ₂) ≤
      a ^ 2 * F0 ^ 2 + 2 * Real.sqrt (17 / 20 : ℝ) * a * b * F0 * E0 +
        (17 / 20 : ℝ) * (b ^ 2 + (1 / 2 : ℝ) * a ^ 2) * E0 ^ 2 := by
    rw [integral_prod _ hint_sq]
    have hsq_tr_mem := memLp_sqrt_trace_inv_wishart (k := k) hp
    have hsq_min_mem := memLp_inv_sqrt_minEig_wishart hk hp
    have hcross_int : Integrable (fun W : SymMat k ↦
        Real.sqrt (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace *
          (Real.sqrt (wishartMinEigenvalue W))⁻¹) ν := hsq_tr_mem.integrable_mul hsq_min_mem
    have hcross_le : ∫ W : SymMat k, Real.sqrt (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace *
          (Real.sqrt (wishartMinEigenvalue W))⁻¹ ∂ν ≤
        Real.sqrt (17 / 20 : ℝ) * F0 * E0 := by
      have h22 : Real.HolderConjugate (2 : ℝ) 2 := by
        rw [Real.holderConjugate_iff]; norm_num
      have hof2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
      have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg h22
        (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _)
        (ae_of_all _ fun _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _))
        (hof2.symm ▸ hsq_tr_mem) (hof2.symm ▸ hsq_min_mem)
      have hL1 : (∫ W : SymMat k, Real.sqrt (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace ^ (2 : ℝ) ∂ν) ^
            ((2 : ℝ)⁻¹) = F0 := by
        have heq : ∫ W : SymMat k, Real.sqrt (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace ^ (2 : ℝ) ∂ν =
            F0 ^ 2 := by
          rw [← htr_val]
          refine integral_congr_ae ?_
          filter_upwards [ae_posDef_nonsingularWishartMeasure ((k : ℝ) + p)
            (1 : Matrix (Fin k) (Fin k) ℝ)] with W hW
          have hnn : 0 ≤ (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace :=
            Finset.sum_nonneg fun _ _ ↦ hW.inv.posSemidef.diag_nonneg
          rw [Real.rpow_two, Real.sq_sqrt hnn]
        rw [heq, ← one_div, ← Real.sqrt_eq_rpow, Real.sqrt_sq hF0]
      have hL2 : (∫ W : SymMat k, ((Real.sqrt (wishartMinEigenvalue W))⁻¹) ^ (2 : ℝ) ∂ν) ^
            ((2 : ℝ)⁻¹) ≤ Real.sqrt (17 / 20 : ℝ) * E0 := by
        have heq : ∫ W : SymMat k, ((Real.sqrt (wishartMinEigenvalue W))⁻¹) ^ (2 : ℝ) ∂ν =
            ∫ W : SymMat k, (wishartMinEigenvalue W)⁻¹ ∂ν := by
          refine integral_congr_ae ?_
          filter_upwards [ae_posDef_nonsingularWishartMeasure ((k : ℝ) + p)
            (1 : Matrix (Fin k) (Fin k) ℝ)] with W hW
          rw [Real.rpow_two, inv_pow, Real.sq_sqrt (wishartMinEigenvalue_pos_of_pos hk hW).le]
        rw [heq, ← one_div, ← Real.sqrt_eq_rpow]
        calc Real.sqrt (∫ W, (wishartMinEigenvalue W)⁻¹ ∂ν)
            ≤ Real.sqrt ((17 / 20 : ℝ) * E0 ^ 2) := Real.sqrt_le_sqrt hmin_val
          _ = Real.sqrt (17 / 20 : ℝ) * E0 := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hE0]
      rw [one_div, hL1] at hcs
      calc _ ≤ F0 * (Real.sqrt (17 / 20 : ℝ) * E0) :=
            hcs.trans (mul_le_mul_of_nonneg_left hL2 hF0)
        _ = Real.sqrt (17 / 20 : ℝ) * F0 * E0 := by ring
    let G : SymMat k → ℝ := fun W ↦
      a ^ 2 * (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace +
        2 * a * b * (Real.sqrt (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace *
          (Real.sqrt (wishartMinEigenvalue W))⁻¹) +
        (b ^ 2 + (1 / 2 : ℝ) * a ^ 2) * (wishartMinEigenvalue W)⁻¹
    have hG_meas : Measurable G :=
      ((measurable_const.mul htr_meas).add
        (measurable_const.mul (htr_meas.sqrt.mul
          (measurable_wishartMinEigenvalue k).sqrt.inv))).add
        (measurable_const.mul (measurable_wishartMinEigenvalue k).inv)
    have hG_int_ν : Integrable G ν :=
      ((htr_int.const_mul _).add (hcross_int.const_mul _)).add (hmin_int.const_mul _)
    have hG_int_μ₁ : Integrable (fun Ω₁ ↦ G (gramSym Ω₁)) μ₁ := by
      rw [← hmap] at hG_int_ν
      exact (integrable_map_measure hG_meas.aestronglyMeasurable
        (measurable_gramSym k (k + p)).aemeasurable).mp hG_int_ν
    have hae : ∀ᵐ Ω₁ ∂μ₁,
        ∫ Ω₂, ‖(T * Ω₂ * Ω₁.pinv).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ∂μ₂ ≤
          G (gramSym Ω₁) := by
      filter_upwards [ae_posDef_mul_transpose_stdGaussianMatrix (k := k) (n := k + p)
        (Nat.le_add_right k p)] with Ω₁ hΩ₁
      rw [(integral_opNorm_mul_mul_pinv_fiber T hΩ₁).2]
      have hc := integral_opNorm_mul_mul_stdGaussianMatrix_sq_le_chevet T (CFC.sqrt (Ω₁ * Ω₁ᵀ)⁻¹)
      rw [cfcSqrt_transpose_eq, CFC.sqrt_mul_sqrt_self _ hΩ₁.inv.posSemidef.nonneg] at hc
      have hop : ‖(CFC.sqrt (Ω₁ * Ω₁ᵀ)⁻¹).toEuclideanLin.toContinuousLinearMap‖ =
          (Real.sqrt (wishartMinEigenvalue (gramSym Ω₁)))⁻¹ :=
        l2_opNorm_cfcSqrt_inv_eq hk (W := gramSym Ω₁) hΩ₁
      have htr_nn : 0 ≤ ((Ω₁ * Ω₁ᵀ)⁻¹).trace :=
        Finset.sum_nonneg fun _ _ ↦ hΩ₁.inv.posSemidef.diag_nonneg
      have hmin_pos : 0 < wishartMinEigenvalue (gramSym Ω₁) :=
        wishartMinEigenvalue_pos_of_pos hk (W := gramSym Ω₁) hΩ₁
      rw [hop] at hc
      refine hc.trans_eq ?_
      simp only [G, coe_gramSym, a, b]
      have h1 : Real.sqrt ((Ω₁ * Ω₁ᵀ)⁻¹).trace ^ 2 = ((Ω₁ * Ω₁ᵀ)⁻¹).trace := Real.sq_sqrt htr_nn
      have h2 : ((Real.sqrt (wishartMinEigenvalue (gramSym Ω₁)))⁻¹) ^ 2 =
          (wishartMinEigenvalue (gramSym Ω₁))⁻¹ := by
        rw [inv_pow, Real.sq_sqrt hmin_pos.le]
      linear_combination ‖T.toEuclideanLin.toContinuousLinearMap‖ ^ 2 * h1 +
        (Real.sqrt (Tᵀ * T).trace ^ 2 +
          (1 / 2 : ℝ) * ‖T.toEuclideanLin.toContinuousLinearMap‖ ^ 2) * h2
    have hG_int_eq : ∫ W : SymMat k, G W ∂ν =
        a ^ 2 * (∫ W, (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace ∂ν) +
          2 * a * b * (∫ W, Real.sqrt (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace *
            (Real.sqrt (wishartMinEigenvalue W))⁻¹ ∂ν) +
          (b ^ 2 + (1 / 2 : ℝ) * a ^ 2) * (∫ W, (wishartMinEigenvalue W)⁻¹ ∂ν) := by
      have hadd1 := integral_add ((htr_int.const_mul (a ^ 2)).add
        (hcross_int.const_mul (2 * a * b)))
        (hmin_int.const_mul (b ^ 2 + (1 / 2 : ℝ) * a ^ 2))
      have hadd2 := integral_add (htr_int.const_mul (a ^ 2)) (hcross_int.const_mul (2 * a * b))
      simp only [G, Pi.add_apply] at hadd1 hadd2 ⊢
      rw [hadd1, hadd2, integral_const_mul, integral_const_mul, integral_const_mul]
    calc ∫ Ω₁, ∫ Ω₂, ‖(T * Ω₂ * Ω₁.pinv).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ∂μ₂ ∂μ₁
        ≤ ∫ Ω₁, G (gramSym Ω₁) ∂μ₁ := integral_mono_ae hint_sq.integral_prod_left hG_int_μ₁ hae
      _ = ∫ W, G W ∂ν := by
          rw [← hmap, integral_map (measurable_gramSym k (k + p)).aemeasurable
            hG_meas.aestronglyMeasurable]
      _ = a ^ 2 * (∫ W, (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace ∂ν) +
            2 * a * b * (∫ W, Real.sqrt (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace *
              (Real.sqrt (wishartMinEigenvalue W))⁻¹ ∂ν) +
            (b ^ 2 + (1 / 2 : ℝ) * a ^ 2) * (∫ W, (wishartMinEigenvalue W)⁻¹ ∂ν) := hG_int_eq
      _ ≤ a ^ 2 * F0 ^ 2 + 2 * Real.sqrt (17 / 20 : ℝ) * a * b * F0 * E0 +
            (17 / 20 : ℝ) * (b ^ 2 + (1 / 2 : ℝ) * a ^ 2) * E0 ^ 2 := by
          rw [htr_val]
          have h1 := mul_le_mul_of_nonneg_left hcross_le (show 0 ≤ 2 * a * b by positivity)
          have h2 := mul_le_mul_of_nonneg_left hmin_val
            (by positivity : 0 ≤ b ^ 2 + (1 / 2 : ℝ) * a ^ 2)
          linarith
  exact (le_min hbranch1 hbranch2).trans (by
    simpa only [mul_comm a F0, mul_comm b E0] using algebraic_sq_hmt_min ha hab hF0 hE0)

/-- **Unconditional Halko–Martinsson–Tropp Theorem 10.2 (first-moment bound, product form)**:
for all `k : ℕ`, `p ≥ 2`, and any real matrix `T : Matrix (Fin m) (Fin r) ℝ`,
`𝔼[‖T Ω₂ Ω₁†‖₂] ≤ √(k / (p - 1)) * ‖T‖₂ + (e * √(k + p) / p) * ‖T‖_F`. -/
theorem integral_opNorm_mul_mul_pinv_prod_le {m r k p : ℕ} (hp : 2 ≤ p)
    (T : Matrix (Fin m) (Fin r) ℝ) :
    ∫ q : Matrix (Fin k) (Fin (k + p)) ℝ × Matrix (Fin r) (Fin (k + p)) ℝ,
        ‖(T * q.2 * q.1.pinv).toEuclideanLin.toContinuousLinearMap‖
        ∂((stdGaussianMatrix k (k + p)).prod (stdGaussianMatrix r (k + p))) ≤
      Real.sqrt ((k : ℝ) / ((p : ℝ) - 1)) * ‖T.toEuclideanLin.toContinuousLinearMap‖ +
        (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / (p : ℝ)) * Real.sqrt (Tᵀ * T).trace := by
  let μ := (stdGaussianMatrix k (k + p)).prod (stdGaussianMatrix r (k + p))
  have hmeas := measurable_opNorm_mul_mul_pinv_prod (k := k) (n := k + p) T
  have hint_sq := integrable_opNorm_mul_mul_pinv_sq_prod (k := k) hp T
  have hmem : MemLp (fun q : Matrix (Fin k) (Fin (k + p)) ℝ × Matrix (Fin r) (Fin (k + p)) ℝ ↦
      ‖(T * q.2 * q.1.pinv).toEuclideanLin.toContinuousLinearMap‖) 2 μ :=
    (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).mpr
      (hint_sq.congr (ae_of_all _ fun q ↦ by
        dsimp only; rw [Real.norm_of_nonneg (norm_nonneg _)]))
  have hv := variance_nonneg (fun q ↦
    ‖(T * q.2 * q.1.pinv).toEuclideanLin.toContinuousLinearMap‖) μ
  rw [variance_eq_sub hmem] at hv
  simp only [Pi.pow_apply] at hv
  have hsq := integral_opNorm_mul_mul_pinv_sq_prod_le (k := k) hp T
  have hle_sq : (∫ q, ‖(T * q.2 * q.1.pinv).toEuclideanLin.toContinuousLinearMap‖ ∂μ) ^ 2 ≤
      (Real.sqrt ((k : ℝ) / ((p : ℝ) - 1)) * ‖T.toEuclideanLin.toContinuousLinearMap‖ +
        (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / (p : ℝ)) * Real.sqrt (Tᵀ * T).trace) ^ 2 := by
    linarith
  have hrhs_nn : 0 ≤ Real.sqrt ((k : ℝ) / ((p : ℝ) - 1)) *
      ‖T.toEuclideanLin.toContinuousLinearMap‖ +
      (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / (p : ℝ)) * Real.sqrt (Tᵀ * T).trace := by positivity
  have hlhs_nn : 0 ≤ ∫ q, ‖(T * q.2 * q.1.pinv).toEuclideanLin.toContinuousLinearMap‖ ∂μ :=
    integral_nonneg fun _ ↦ norm_nonneg _
  nlinarith

/-- **Unconditional Halko–Martinsson–Tropp Theorem 10.8 (exponential + polynomial tail bound,
product form)**: for all `k : ℕ`, `p ≥ 4`, `t ≥ 1`, `u ≥ 0`, and any `T : Matrix (Fin m) (Fin r) ℝ`,
`P(‖T Ω₂ Ω₁†‖₂ > t (√(3k/(p+1)) + u e √(k+p)/(p+1)) ‖T‖₂ + t e √(k+p)/(p+1) ‖T‖_F)
  ≤ 2 t^(-p) + exp (-u²/2)`. -/
theorem measureReal_opNorm_mul_mul_pinv_prod_gt_le {m r k p : ℕ} (hp : 4 ≤ p)
    (T : Matrix (Fin m) (Fin r) ℝ) {t u : ℝ} (ht : 1 ≤ t) (hu : 0 ≤ u) :
    ((stdGaussianMatrix k (k + p)).prod (stdGaussianMatrix r (k + p))).real
        {q : Matrix (Fin k) (Fin (k + p)) ℝ × Matrix (Fin r) (Fin (k + p)) ℝ |
          t * (Real.sqrt (3 * (k : ℝ) / ((p : ℝ) + 1)) +
              u * (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / ((p : ℝ) + 1))) *
              ‖T.toEuclideanLin.toContinuousLinearMap‖ +
            t * (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / ((p : ℝ) + 1)) *
              Real.sqrt (Tᵀ * T).trace <
          ‖(T * q.2 * q.1.pinv).toEuclideanLin.toContinuousLinearMap‖} ≤
      2 * t ^ (-(p : ℝ)) + Real.exp (-u ^ 2 / 2) := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  by_cases hk0 : k = 0
  · subst hk0
    have hempty : {q : Matrix (Fin 0) (Fin (0 + p)) ℝ × Matrix (Fin r) (Fin (0 + p)) ℝ |
        t * (Real.sqrt (3 * ((0 : ℕ) : ℝ) / ((p : ℝ) + 1)) +
            u * (Real.exp 1 * Real.sqrt (((0 : ℕ) : ℝ) + p) / ((p : ℝ) + 1))) *
            ‖T.toEuclideanLin.toContinuousLinearMap‖ +
          t * (Real.exp 1 * Real.sqrt (((0 : ℕ) : ℝ) + p) / ((p : ℝ) + 1)) *
            Real.sqrt (Tᵀ * T).trace <
        ‖(T * q.2 * q.1.pinv).toEuclideanLin.toContinuousLinearMap‖} = ∅ := by
      ext q
      have hz : ‖(T * q.2 * q.1.pinv).toEuclideanLin.toContinuousLinearMap‖ = 0 := by
        rw [show (T * q.2 * q.1.pinv).toEuclideanLin.toContinuousLinearMap = 0 by
          ext v i; simp [Subsingleton.elim v 0], norm_zero]
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, hz]
      positivity
    rw [hempty, measureReal_empty]; positivity
  have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
  let μ₁ := stdGaussianMatrix k (k + p)
  let μ₂ := stdGaussianMatrix r (k + p)
  set τ : ℝ := t * (Real.sqrt (3 * (k : ℝ) / ((p : ℝ) + 1)) +
      u * (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / ((p : ℝ) + 1))) *
      ‖T.toEuclideanLin.toContinuousLinearMap‖ +
    t * (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / ((p : ℝ) + 1)) * Real.sqrt (Tᵀ * T).trace
  set cF : ℝ := t * Real.sqrt (3 * (k : ℝ) / ((p : ℝ) + 1))
  set cOp : ℝ := t * (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / ((p : ℝ) + 1))
  have hcOp_pos : 0 < cOp := by positivity
  let A : Set (Matrix (Fin k) (Fin (k + p)) ℝ × Matrix (Fin r) (Fin (k + p)) ℝ) :=
    {q | τ < ‖(T * q.2 * q.1.pinv).toEuclideanLin.toContinuousLinearMap‖}
  let E : Set (Matrix (Fin k) (Fin (k + p)) ℝ) :=
    {Ω₁ | (Ω₁ * Ω₁ᵀ).PosDef ∧
      Real.sqrt ((Ω₁ * Ω₁ᵀ)⁻¹).trace ≤ cF ∧
      (Real.sqrt (wishartMinEigenvalue (gramSym Ω₁)))⁻¹ ≤ cOp}
  let B_pd : Set (Matrix (Fin k) (Fin (k + p)) ℝ) := {Ω₁ | ¬ (Ω₁ * Ω₁ᵀ).PosDef}
  let B_F : Set (Matrix (Fin k) (Fin (k + p)) ℝ) :=
    {Ω₁ | cF < Real.sqrt ((Ω₁ * Ω₁ᵀ)⁻¹).trace}
  let B_op : Set (Matrix (Fin k) (Fin (k + p)) ℝ) :=
    {Ω₁ | (Ω₁ * Ω₁ᵀ).PosDef ∧
      wishartMinEigenvalue (gramSym Ω₁) <
        (((p : ℝ) + 1) / (t * Real.exp 1 * Real.sqrt ((k : ℝ) + p))) ^ 2}
  have hA_meas : MeasurableSet A :=
    measurableSet_lt measurable_const (measurable_opNorm_mul_mul_pinv_prod T)
  have hE_compl : Eᶜ ⊆ B_pd ∪ B_F ∪ B_op := by
    intro Ω₁ hΩ₁
    by_cases hpd : (Ω₁ * Ω₁ᵀ).PosDef
    · by_cases hF : cF < Real.sqrt ((Ω₁ * Ω₁ᵀ)⁻¹).trace
      · exact Or.inl (Or.inr hF)
      · right; refine ⟨hpd, ?_⟩
        have hnot : ¬ (Real.sqrt (wishartMinEigenvalue (gramSym Ω₁)))⁻¹ ≤ cOp := fun h ↦
          hΩ₁ ⟨hpd, le_of_not_gt hF, h⟩
        have hgt : cOp < (Real.sqrt (wishartMinEigenvalue (gramSym Ω₁)))⁻¹ := lt_of_not_ge hnot
        have hmin_pos : 0 < wishartMinEigenvalue (gramSym Ω₁) :=
          wishartMinEigenvalue_pos_of_pos hk (W := gramSym Ω₁) hpd
        have hpos : 0 < Real.sqrt (wishartMinEigenvalue (gramSym Ω₁)) :=
          Real.sqrt_pos.mpr hmin_pos
        have hinv : Real.sqrt (wishartMinEigenvalue (gramSym Ω₁)) < cOp⁻¹ :=
          (lt_inv_comm₀ hcOp_pos hpos).mp hgt
        have hsq : wishartMinEigenvalue (gramSym Ω₁) < (cOp⁻¹) ^ 2 := by
          have := pow_lt_pow_left₀ hinv hpos.le two_ne_zero
          rwa [Real.sq_sqrt hmin_pos.le] at this
        have hcOp_inv : cOp⁻¹ = ((p : ℝ) + 1) / (t * Real.exp 1 * Real.sqrt ((k : ℝ) + p)) := by
          simp only [cOp]; field_simp [ht0.ne', (Real.exp_pos 1).ne',
            (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + p)).ne',
            show (p : ℝ) + 1 ≠ 0 by positivity]
        rwa [hcOp_inv] at hsq
    · exact Or.inl (Or.inl hpd)
  have hA_split : A ⊆ (Eᶜ ×ˢ Set.univ) ∪ (A ∩ (E ×ˢ Set.univ)) := fun q hq ↦ by
    by_cases hE : q.1 ∈ E
    · exact Or.inr ⟨hq, hE, trivial⟩
    · exact Or.inl ⟨hE, trivial⟩
  have hmap := map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure (k := k) (n := k + p)
    (Nat.le_add_right k p)
  have hkp : ((k + p : ℕ) : ℝ) = (k : ℝ) + p := by push_cast; ring
  rw [hkp] at hmap
  set ν := nonsingularWishartMeasure ((k : ℝ) + p) (1 : Matrix (Fin k) (Fin k) ℝ)
  have hB_pd_zero : μ₁.real B_pd = 0 := by
    have h0 : μ₁ B_pd = 0 := ae_iff.mp (ae_posDef_mul_transpose_stdGaussianMatrix (k := k)
      (n := k + p) (Nat.le_add_right k p))
    rw [Measure.real, h0, ENNReal.toReal_zero]
  have hB_F_le : μ₁.real B_F ≤ t ^ (-(p : ℝ)) := by
    have hms : MeasurableSet {W : SymMat k |
        cF < Real.sqrt (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace} :=
      measurableSet_lt measurable_const (measurable_trace_inv_sym k).sqrt
    have hpre : B_F = gramSym ⁻¹' {W : SymMat k |
        cF < Real.sqrt (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace} := rfl
    rw [hpre, Measure.real, ← Measure.map_apply (measurable_gramSym k (k + p)) hms, hmap]
    exact measureReal_sqrt_trace_inv_gt_nonsingularWishartMeasure hk hp ht0
  have hB_op_le : μ₁.real B_op ≤ t ^ (-(p : ℝ)) := by
    have hms : MeasurableSet {W : SymMat k | (W : Matrix (Fin k) (Fin k) ℝ).PosDef ∧
        wishartMinEigenvalue W <
          (((p : ℝ) + 1) / (t * Real.exp 1 * Real.sqrt ((k : ℝ) + p))) ^ 2} :=
      (isOpen_posDefMatrix k).measurableSet.inter
        (measurableSet_lt (measurable_wishartMinEigenvalue k) measurable_const)
    have hpre : B_op = gramSym ⁻¹' {W : SymMat k | (W : Matrix (Fin k) (Fin k) ℝ).PosDef ∧
        wishartMinEigenvalue W <
          (((p : ℝ) + 1) / (t * Real.exp 1 * Real.sqrt ((k : ℝ) + p))) ^ 2} := rfl
    rw [hpre, Measure.real, ← Measure.map_apply (measurable_gramSym k (k + p)) hms, hmap]
    have hcd := measureReal_minEigenvalue_lt_nonsingularWishartMeasure (p := p) hk ht0
    exact hcd.trans (Real.rpow_le_rpow_of_exponent_le ht (by linarith))
  have hEc_le : (μ₁.prod μ₂).real (Eᶜ ×ˢ Set.univ) ≤ 2 * t ^ (-(p : ℝ)) := by
    rw [Measure.real, Measure.prod_prod, measure_univ, mul_one]
    change μ₁.real Eᶜ ≤ _
    calc μ₁.real Eᶜ ≤ μ₁.real (B_pd ∪ B_F ∪ B_op) := measureReal_mono hE_compl
      _ ≤ μ₁.real (B_pd ∪ B_F) + μ₁.real B_op := measureReal_union_le _ _
      _ ≤ μ₁.real B_pd + μ₁.real B_F + μ₁.real B_op := by
          linarith [measureReal_union_le (μ := μ₁) B_pd B_F]
      _ ≤ 0 + t ^ (-(p : ℝ)) + t ^ (-(p : ℝ)) := by linarith
      _ = 2 * t ^ (-(p : ℝ)) := by ring
  have hgood_le : (μ₁.prod μ₂).real (A ∩ (E ×ˢ Set.univ)) ≤ Real.exp (-u ^ 2 / 2) := by
    have hE_meas : MeasurableSet E :=
      ((isOpen_posDefMatrix k).measurableSet.preimage (measurable_gramSym k (k + p))).inter
        ((measurableSet_le ((measurable_trace_inv_sym k).comp
            (measurable_gramSym k (k + p))).sqrt measurable_const).inter
          (measurableSet_le (((measurable_wishartMinEigenvalue k).comp
            (measurable_gramSym k (k + p))).sqrt.inv) measurable_const))
    have hAE_meas : MeasurableSet (A ∩ (E ×ˢ Set.univ)) :=
      hA_meas.inter (hE_meas.prod MeasurableSet.univ)
    have hslice_le : ∀ Ω₁ ∈ E, μ₂ (Prod.mk Ω₁ ⁻¹' A) ≤ ENNReal.ofReal (Real.exp (-u ^ 2 / 2)) := by
      intro Ω₁ hΩ₁
      rcases hΩ₁ with ⟨hpd, hF_le, hop_le⟩
      let S : Matrix (Fin k) (Fin k) ℝ := CFC.sqrt (Ω₁ * Ω₁ᵀ)⁻¹
      have hS_symm : Sᵀ = S := cfcSqrt_transpose_eq (Ω₁ * Ω₁ᵀ)⁻¹
      have hS_tr : Real.sqrt (Sᵀ * S).trace ≤ cF := by
        rwa [hS_symm, CFC.sqrt_mul_sqrt_self _ hpd.inv.posSemidef.nonneg]
      have hS_op : ‖S.toEuclideanLin.toContinuousLinearMap‖ ≤ cOp := by
        have hop : ‖S.toEuclideanLin.toContinuousLinearMap‖ =
            (Real.sqrt (wishartMinEigenvalue (gramSym Ω₁)))⁻¹ :=
          l2_opNorm_cfcSqrt_inv_eq hk (W := gramSym Ω₁) hpd
        rw [hop]; exact hop_le
      let U : Set (Matrix (Fin m) (Fin k) ℝ) :=
        {M | τ < ‖M.toEuclideanLin.toContinuousLinearMap‖}
      have hU_meas : MeasurableSet U :=
        measurableSet_lt measurable_const (continuous_l2OpNorm m k).measurable
      have hm1 : Measurable (fun Ω₂ : Matrix (Fin r) (Fin (k + p)) ℝ ↦ T * Ω₂ * Ω₁.pinv) :=
        ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
      have hm2 : Measurable (fun G : Matrix (Fin r) (Fin k) ℝ ↦ T * G * S) :=
        ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
      have hpre1 : Prod.mk Ω₁ ⁻¹' A = (fun Ω₂ ↦ T * Ω₂ * Ω₁.pinv) ⁻¹' U := rfl
      have hmap_eq : μ₂ (Prod.mk Ω₁ ⁻¹' A) =
          (stdGaussianMatrix r k) {G | τ < ‖(T * G * S).toEuclideanLin.toContinuousLinearMap‖} := by
        rw [hpre1, ← Measure.map_apply hm1 hU_meas,
          map_mul_mul_pinv_stdGaussianMatrix_eq_map_mul_mul_cfcSqrt T hpd,
          Measure.map_apply hm2 hU_meas]; rfl
      have hτ_ge : ‖T.toEuclideanLin.toContinuousLinearMap‖ * Real.sqrt (Sᵀ * S).trace +
            Real.sqrt (Tᵀ * T).trace * ‖S.toEuclideanLin.toContinuousLinearMap‖ +
            u * ‖T.toEuclideanLin.toContinuousLinearMap‖ *
              ‖S.toEuclideanLin.toContinuousLinearMap‖ ≤ τ := by
        have h1 := mul_le_mul_of_nonneg_left hS_tr
          (norm_nonneg T.toEuclideanLin.toContinuousLinearMap)
        have h2 := mul_le_mul_of_nonneg_left hS_op (Real.sqrt_nonneg (Tᵀ * T).trace)
        have h3 := mul_le_mul_of_nonneg_left hS_op
          (mul_nonneg hu (norm_nonneg T.toEuclideanLin.toContinuousLinearMap))
        have hτ_eq : τ = ‖T.toEuclideanLin.toContinuousLinearMap‖ * cF +
            Real.sqrt (Tᵀ * T).trace * cOp +
            u * ‖T.toEuclideanLin.toContinuousLinearMap‖ * cOp := by simp only [τ, cF, cOp]; ring
        linarith
      rw [hmap_eq]
      calc (stdGaussianMatrix r k) {G | τ < ‖(T * G * S).toEuclideanLin.toContinuousLinearMap‖}
          ≤ (stdGaussianMatrix r k) {G |
              ‖T.toEuclideanLin.toContinuousLinearMap‖ * Real.sqrt (Sᵀ * S).trace +
                Real.sqrt (Tᵀ * T).trace * ‖S.toEuclideanLin.toContinuousLinearMap‖ +
                u * ‖T.toEuclideanLin.toContinuousLinearMap‖ *
                  ‖S.toEuclideanLin.toContinuousLinearMap‖ <
              ‖(T * G * S).toEuclideanLin.toContinuousLinearMap‖} :=
            measure_mono fun _ hG ↦ lt_of_le_of_lt hτ_ge hG
        _ = ENNReal.ofReal ((stdGaussianMatrix r k).real _) :=
            (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal (Real.exp (-u ^ 2 / 2)) :=
            ENNReal.ofReal_le_ofReal (measureReal_opNorm_mul_mul_stdGaussianMatrix_gt_le T S hu)
    have hprod_le :
        (μ₁.prod μ₂) (A ∩ (E ×ˢ Set.univ)) ≤ ENNReal.ofReal (Real.exp (-u ^ 2 / 2)) := by
      rw [Measure.prod_apply hAE_meas]
      calc ∫⁻ Ω₁, μ₂ (Prod.mk Ω₁ ⁻¹' (A ∩ (E ×ˢ Set.univ))) ∂μ₁
          ≤ ∫⁻ _Ω₁, ENNReal.ofReal (Real.exp (-u ^ 2 / 2)) ∂μ₁ := by
            refine lintegral_mono fun Ω₁ ↦ ?_
            by_cases hΩ₁ : Ω₁ ∈ E
            · rw [show Prod.mk Ω₁ ⁻¹' (A ∩ (E ×ˢ Set.univ)) = Prod.mk Ω₁ ⁻¹' A by
                ext Ω₂; simp [hΩ₁]]; exact hslice_le Ω₁ hΩ₁
            · rw [show Prod.mk Ω₁ ⁻¹' (A ∩ (E ×ˢ Set.univ)) = ∅ by ext Ω₂; simp [hΩ₁],
                measure_empty]; exact zero_le
        _ = ENNReal.ofReal (Real.exp (-u ^ 2 / 2)) := by
            rw [lintegral_const, measure_univ, mul_one]
    exact ((ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr
      hprod_le).trans_eq (ENNReal.toReal_ofReal (Real.exp_nonneg _))
  calc (μ₁.prod μ₂).real A
      ≤ (μ₁.prod μ₂).real ((Eᶜ ×ˢ Set.univ) ∪ (A ∩ (E ×ˢ Set.univ))) := measureReal_mono hA_split
    _ ≤ (μ₁.prod μ₂).real (Eᶜ ×ˢ Set.univ) + (μ₁.prod μ₂).real (A ∩ (E ×ˢ Set.univ)) :=
        measureReal_union_le _ _
    _ ≤ 2 * t ^ (-(p : ℝ)) + Real.exp (-u ^ 2 / 2) := add_le_add hEc_le hgood_le

/-- **Row-split squared integrability**: for `Ω ~ stdGaussianMatrix (k + r) (k + p)` (`p ≥ 2`),
`‖T Ω₂ Ω₁†‖₂²` is integrable, where `Ω₁, Ω₂` are the top `k` and bottom `r` row blocks of `Ω`. -/
theorem integrable_opNorm_mul_mul_pinv_sq_splitRows {m r k p : ℕ} (hp : 2 ≤ p)
    (T : Matrix (Fin m) (Fin r) ℝ) :
    Integrable (fun Ω : Matrix (Fin (k + r)) (Fin (k + p)) ℝ ↦
        ‖(T * Ω.submatrix (Fin.natAdd k) id *
          (Ω.submatrix (Fin.castAdd r) id).pinv).toEuclideanLin.toContinuousLinearMap‖ ^ 2)
      (stdGaussianMatrix (k + r) (k + p)) := by
  have hmp := measurePreserving_splitRows_stdGaussianMatrix k r (k + p)
  have hmeas := (measurable_opNorm_mul_mul_pinv_prod (k := k) (n := k + p) T).pow_const 2
  have hint := integrable_opNorm_mul_mul_pinv_sq_prod (k := k) hp T
  rw [← hmp.map_eq] at hint
  exact (integrable_map_measure hmeas.aestronglyMeasurable hmp.measurable.aemeasurable).mp hint

/-- **Unconditional Halko–Martinsson–Tropp Theorem 10.2 (first-moment bound, row-split form)**:
for `Ω ~ stdGaussianMatrix (k + r) (k + p)` (`p ≥ 2`),
`𝔼[‖T Ω₂ Ω₁†‖₂] ≤ √(k / (p - 1)) * ‖T‖₂ + (e * √(k + p) / p) * ‖T‖_F`. -/
theorem integral_opNorm_mul_mul_pinv_splitRows_le {m r k p : ℕ} (hp : 2 ≤ p)
    (T : Matrix (Fin m) (Fin r) ℝ) :
    ∫ Ω : Matrix (Fin (k + r)) (Fin (k + p)) ℝ,
        ‖(T * Ω.submatrix (Fin.natAdd k) id *
          (Ω.submatrix (Fin.castAdd r) id).pinv).toEuclideanLin.toContinuousLinearMap‖
        ∂(stdGaussianMatrix (k + r) (k + p)) ≤
      Real.sqrt ((k : ℝ) / ((p : ℝ) - 1)) * ‖T.toEuclideanLin.toContinuousLinearMap‖ +
        (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / (p : ℝ)) * Real.sqrt (Tᵀ * T).trace := by
  have hmp := measurePreserving_splitRows_stdGaussianMatrix k r (k + p)
  have heq := integral_map (μ := stdGaussianMatrix (k + r) (k + p)) hmp.measurable.aemeasurable
    (measurable_opNorm_mul_mul_pinv_prod (k := k) (n := k + p) T).aestronglyMeasurable
  rw [hmp.map_eq] at heq
  exact heq.symm.trans_le (integral_opNorm_mul_mul_pinv_prod_le hp T)

/-- **Unconditional Halko–Martinsson–Tropp Theorem 10.2 (squared bound, row-split form)**:
for `Ω ~ stdGaussianMatrix (k + r) (k + p)` (`p ≥ 2`),
`𝔼[‖T Ω₂ Ω₁†‖₂²] ≤ (√(k / (p - 1)) * ‖T‖₂ + (e * √(k + p) / p) * ‖T‖_F)²`. -/
theorem integral_opNorm_mul_mul_pinv_sq_splitRows_le {m r k p : ℕ} (hp : 2 ≤ p)
    (T : Matrix (Fin m) (Fin r) ℝ) :
    ∫ Ω : Matrix (Fin (k + r)) (Fin (k + p)) ℝ,
        ‖(T * Ω.submatrix (Fin.natAdd k) id *
          (Ω.submatrix (Fin.castAdd r) id).pinv).toEuclideanLin.toContinuousLinearMap‖ ^ 2
        ∂(stdGaussianMatrix (k + r) (k + p)) ≤
      (Real.sqrt ((k : ℝ) / ((p : ℝ) - 1)) * ‖T.toEuclideanLin.toContinuousLinearMap‖ +
        (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / (p : ℝ)) * Real.sqrt (Tᵀ * T).trace) ^ 2 := by
  have hmp := measurePreserving_splitRows_stdGaussianMatrix k r (k + p)
  have heq := integral_map (μ := stdGaussianMatrix (k + r) (k + p)) hmp.measurable.aemeasurable
    ((measurable_opNorm_mul_mul_pinv_prod (k := k) (n := k + p) T).pow_const 2).aestronglyMeasurable
  rw [hmp.map_eq] at heq
  exact heq.symm.trans_le (integral_opNorm_mul_mul_pinv_sq_prod_le hp T)

/-- **Unconditional Halko–Martinsson–Tropp Theorem 10.8 (exponential + polynomial tail, row-split
form)**: for `Ω ~ stdGaussianMatrix (k + r) (k + p)` (`p ≥ 4`, `t ≥ 1`, `u ≥ 0`),
`P(‖T Ω₂ Ω₁†‖₂ > t (√(3k/(p+1)) + u e √(k+p)/(p+1)) ‖T‖₂ + t e √(k+p)/(p+1) ‖T‖_F)
  ≤ 2 t^(-p) + exp (-u²/2)`. -/
theorem measureReal_opNorm_mul_mul_pinv_splitRows_gt_le {m r k p : ℕ} (hp : 4 ≤ p)
    (T : Matrix (Fin m) (Fin r) ℝ) {t u : ℝ} (ht : 1 ≤ t) (hu : 0 ≤ u) :
    (stdGaussianMatrix (k + r) (k + p)).real
        {Ω : Matrix (Fin (k + r)) (Fin (k + p)) ℝ |
          t * (Real.sqrt (3 * (k : ℝ) / ((p : ℝ) + 1)) +
              u * (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / ((p : ℝ) + 1))) *
              ‖T.toEuclideanLin.toContinuousLinearMap‖ +
            t * (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / ((p : ℝ) + 1)) *
              Real.sqrt (Tᵀ * T).trace <
          ‖(T * Ω.submatrix (Fin.natAdd k) id *
            (Ω.submatrix (Fin.castAdd r) id).pinv).toEuclideanLin.toContinuousLinearMap‖} ≤
      2 * t ^ (-(p : ℝ)) + Real.exp (-u ^ 2 / 2) := by
  have hmp := measurePreserving_splitRows_stdGaussianMatrix k r (k + p)
  let c : ℝ := t * (Real.sqrt (3 * (k : ℝ) / ((p : ℝ) + 1)) +
      u * (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / ((p : ℝ) + 1))) *
      ‖T.toEuclideanLin.toContinuousLinearMap‖ +
    t * (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / ((p : ℝ) + 1)) * Real.sqrt (Tᵀ * T).trace
  let S_set : Set (Matrix (Fin k) (Fin (k + p)) ℝ × Matrix (Fin r) (Fin (k + p)) ℝ) :=
    {q | c < ‖(T * q.2 * q.1.pinv).toEuclideanLin.toContinuousLinearMap‖}
  have hms : MeasurableSet S_set :=
    measurableSet_lt measurable_const (measurable_opNorm_mul_mul_pinv_prod (k := k) (n := k + p) T)
  change (stdGaussianMatrix (k + r) (k + p)).real
    ((fun Ω : Matrix (Fin (k + r)) (Fin (k + p)) ℝ ↦
      (Ω.submatrix (Fin.castAdd r) id, Ω.submatrix (Fin.natAdd k) id)) ⁻¹' S_set) ≤ _
  rw [Measure.real, ← Measure.map_apply hmp.measurable hms, hmp.map_eq]
  exact measureReal_opNorm_mul_mul_pinv_prod_gt_le hp T ht hu

/-- **Non-vacuity witness (`k = 1, r = 1, p = 4, T = I₁`)**: for `T = 1 : Matrix (Fin 1) (Fin 1) ℝ`,
`‖T‖₂ = 1`, `√tr(Tᵀ T) = 1`, the squared expectation under `stdGaussianMatrix 2 5` is bounded by
`(√(1 / 3) + e * √5 / 4)²`, and the tail probability at `t = 2, u = 1` is at most
`2 * 2 ^ (-4) + exp (-1 / 2)`. -/
theorem exists_gaussianSketchBounds_witness_finOne :
    ∃ T : Matrix (Fin 1) (Fin 1) ℝ,
      ‖T.toEuclideanLin.toContinuousLinearMap‖ = 1 ∧
      Real.sqrt (Tᵀ * T).trace = 1 ∧
      (∫ Ω : Matrix (Fin (1 + 1)) (Fin (1 + 4)) ℝ,
          ‖(T * Ω.submatrix (Fin.natAdd 1) id *
            (Ω.submatrix (Fin.castAdd 1) id).pinv).toEuclideanLin.toContinuousLinearMap‖ ^ 2
          ∂(stdGaussianMatrix (1 + 1) (1 + 4)) ≤
        (Real.sqrt ((1 : ℝ) / ((4 : ℝ) - 1)) * 1 +
          (Real.exp 1 * Real.sqrt ((1 : ℝ) + 4) / (4 : ℝ)) * 1) ^ 2) ∧
      ((stdGaussianMatrix (1 + 1) (1 + 4)).real
          {Ω : Matrix (Fin (1 + 1)) (Fin (1 + 4)) ℝ |
            2 * (Real.sqrt (3 * (1 : ℝ) / ((4 : ℝ) + 1)) +
                1 * (Real.exp 1 * Real.sqrt ((1 : ℝ) + 4) / ((4 : ℝ) + 1))) * 1 +
              2 * (Real.exp 1 * Real.sqrt ((1 : ℝ) + 4) / ((4 : ℝ) + 1)) * 1 <
            ‖(T * Ω.submatrix (Fin.natAdd 1) id *
              (Ω.submatrix (Fin.castAdd 1) id).pinv).toEuclideanLin.toContinuousLinearMap‖} ≤
        2 * (2 : ℝ) ^ (-(4 : ℝ)) + Real.exp (-(1 : ℝ) ^ 2 / 2)) := by
  let T : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hnorm : ‖T.toEuclideanLin.toContinuousLinearMap‖ = 1 := by
    have h1 := (integral_opNorm_stdGaussianMatrix_one_one).2
    have htr : ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * 1).trace = 1 := by simp [Matrix.trace]
    rw [htr, Real.sqrt_one, mul_one, one_mul] at h1
    dsimp only [T]; linarith
  have htr : Real.sqrt (Tᵀ * T).trace = 1 := by simp [T, Matrix.trace]
  refine ⟨T, hnorm, htr, ?_, ?_⟩
  · have h := integral_opNorm_mul_mul_pinv_sq_splitRows_le (k := 1) (p := 4) (by decide) T
    simpa only [hnorm, htr, Nat.cast_one, Nat.cast_ofNat] using h
  · have h := measureReal_opNorm_mul_mul_pinv_splitRows_gt_le (k := 1) (p := 4) (by decide) T
      (t := 2) (u := 1) (by norm_num) (by norm_num)
    simpa only [hnorm, htr, Nat.cast_one, Nat.cast_ofNat] using h

end HalkoMartinssonTropp

end TauCeti.Probability
