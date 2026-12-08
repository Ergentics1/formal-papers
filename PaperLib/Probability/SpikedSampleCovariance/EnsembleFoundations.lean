module

public import PaperLib.Analysis.Matrix.LogMajorization
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Analysis.Matrix.SampleSecondMoment
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Random-Matrix Ensemble Foundations for Anisotropic Sample Covariance Matrices

This module provides reusable foundations for high-dimensional random-matrix ensembles in the
Marchenko–Pastur asymptotic regime:

1. **Ordered eigenvalues and anisotropic sample covariance operators** (`namespace Matrix`):
   zero-padded decreasing eigenvalues `Matrix.IsHermitian.nthEigenvalue` of real symmetric matrices,
   characteristic-polynomial invariance, Euclidean operator-norm identification for
   positive-semidefinite matrices, entrywise measurability of ordered eigenvalues, and the
   symmetric anisotropic sample covariance operator
   `Matrix.anisotropicSampleCovariance A Z = CFC.sqrt A * Matrix.sampleCovariance Z * CFC.sqrt A`.
2. **Asymptotic schedules, standardized fourth-moment arrays, and in-probability ESD convergence**
   (`namespace ProbabilityTheory`): the Marchenko–Pastur aspect-ratio schedule predicate
   `ProbabilityTheory.IsMarchenkoPasturSchedule`, the independent standardized finite-fourth-moment
   array predicate `ProbabilityTheory.IsStandardizedFourthMomentMatrix`, convergence-in-measure
   transfers (`ProbabilityTheory.tendstoInMeasure_of_probMeasure_ae`,
   `ProbabilityTheory.tendstoInMeasure_sqrt_of_nonneg`), and weak in-probability convergence of
   empirical spectral distributions `ProbabilityTheory.HasLimitingSpectralDistributionInProb`,
   together with positive and negative non-vacuity witnesses on nontrivial carriers.
3. **Infinite-product Rademacher witness space and split-sample independence**
   (`namespace ProbabilityTheory`): the canonical infinite-product Rademacher array space
   `ProbabilityTheory.RademacherArraySpace` equipped with
   `ProbabilityTheory.rademacherArrayMeasure`, finite matrix slices
   `ProbabilityTheory.rademacherMatrixSlice`, and sample-splitting half-arrays
   `ProbabilityTheory.splitFirstHalf` and `ProbabilityTheory.splitSecondHalf` with independence of
   arbitrary measurable Stage-1 auxiliary statistics from the Stage-2 sample array.

## Main declarations

* `Matrix.IsHermitian.nthEigenvalue`,
  `Matrix.IsHermitian.nthEigenvalue_eq_of_charpoly_eq`, `Matrix.PosSemidef.nthEigenvalue_nonneg`,
  `Matrix.PosSemidef.nthEigenvalue_sq`, `Matrix.PosSemidef.l2_opNorm_eq_nthEigenvalue_zero`,
  `Matrix.PosSemidef.l2_opNorm_le_of_nthEigenvalue_zero_le`,
  `Matrix.aestronglyMeasurable_nthEigenvalue`: zero-padded decreasing eigenvalues, spectral
  invariance, operator-norm identity, and measurability.
* `Matrix.anisotropicSampleCovariance`, `Matrix.posSemidef_anisotropicSampleCovariance`,
  `Matrix.isHermitian_anisotropicSampleCovariance`,
  `Matrix.anisotropicSampleCovariance_eq_sampleCovariance_mul`,
  `Matrix.charpoly_anisotropicSampleCovariance_eq_mul`,
  `Matrix.aestronglyMeasurable_anisotropicSampleCovariance_entry`,
  `Matrix.anisotropicSampleCovariance_diagonal_single`: symmetric anisotropic sample covariance
  operator and its algebraic, spectral, and measurability API.
* `ProbabilityTheory.IsMarchenkoPasturSchedule`,
  `ProbabilityTheory.IsMarchenkoPasturSchedule.tendsto_featureDim_atTop`,
  `ProbabilityTheory.isMarchenkoPasturSchedule_add_two`,
  `ProbabilityTheory.not_isMarchenkoPasturSchedule_zero`: dimension-sample aspect-ratio schedules.
* `ProbabilityTheory.IsStandardizedFourthMomentMatrix`,
  `ProbabilityTheory.IsStandardizedFourthMomentMatrix.aemeasurable_entry`,
  `ProbabilityTheory.IsStandardizedFourthMomentMatrix.aemeasurable`: standardized independent
  random arrays with uniformly bounded fourth moments.
* `ProbabilityTheory.tendstoInMeasure_of_probMeasure_ae`,
  `ProbabilityTheory.tendstoInMeasure_sqrt_of_nonneg`,
  `ProbabilityTheory.HasLimitingSpectralDistributionInProb`,
  `ProbabilityTheory.aestronglyMeasurable_cdf_spectralMeasure`,
  `ProbabilityTheory.hasLimitingSpectralDistributionInProb_of_tendsto_ae`,
  `ProbabilityTheory.hasLimitingSpectralDistributionInProb_of_tendsto_const`,
  `ProbabilityTheory.HasLimitingSpectralDistributionInProb.congr`,
  `ProbabilityTheory.HasLimitingSpectralDistributionInProb.congr_charpoly`: convergence in
  probability of empirical spectral distribution functions.
* `ProbabilityTheory.RademacherArraySpace`, `ProbabilityTheory.rademacherArrayMeasure`,
  `ProbabilityTheory.rademacherMatrixSlice`,
  `ProbabilityTheory.isStandardizedFourthMomentMatrix_rademacherMatrixSlice`,
  `ProbabilityTheory.ae_sq_rademacherMatrixSlice_eq_one`,
  `ProbabilityTheory.not_isStandardizedFourthMomentMatrix_zero`,
  `ProbabilityTheory.splitFirstHalf`, `ProbabilityTheory.splitSecondHalf`,
  `ProbabilityTheory.isStandardizedFourthMomentMatrix_splitFirstHalf`,
  `ProbabilityTheory.isStandardizedFourthMomentMatrix_splitSecondHalf`,
  `ProbabilityTheory.aemeasurable_stage1AuxMatrix`,
  `ProbabilityTheory.indepFun_stage1AuxMatrix_secondHalf`: Rademacher witness array and
  split-sample independence.
* `ProbabilityTheory.summable_inv_sq_of_strictMono`,
  `ProbabilityTheory.HasUniformFourthMomentIntegrability`,
  `ProbabilityTheory.hasUniformFourthMomentIntegrability_rademacherMatrixSlice`,
  `ProbabilityTheory.hasUniformFourthMomentIntegrability_splitFirstHalf`,
  `ProbabilityTheory.hasUniformFourthMomentIntegrability_splitSecondHalf`,
  `ProbabilityTheory.nestedMatrixSlice`, `ProbabilityTheory.IsStandardizedFourthMomentIIDArray`,
  `ProbabilityTheory.rademacherNestedArray`,
  `ProbabilityTheory.isStandardizedFourthMomentIIDArray_rademacherNestedArray`: Borel–Cantelli
  schedule summability, uniform fourth-moment integrability, and nested infinite i.i.d. arrays.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Matrix MatrixOrder ComplexOrder ENNReal

/-! ### Ordered eigenvalues and anisotropic sample covariance operators -/

namespace Matrix

section NthEigenvalue

variable {q : Type*} [Fintype q] [DecidableEq q]

/-- The `j`-th largest real eigenvalue of a real Hermitian matrix `A` (0-indexed), padded by `0`
for indices `j ≥ Fintype.card q`. -/
noncomputable def IsHermitian.nthEigenvalue {A : Matrix q q ℝ} (hA : A.IsHermitian) (j : ℕ) : ℝ :=
  if h : j < Fintype.card q then hA.eigenvalues₀ ⟨j, h⟩ else 0

/-- Definitional expansion of `IsHermitian.nthEigenvalue`. -/
theorem IsHermitian.nthEigenvalue_def {A : Matrix q q ℝ} (hA : A.IsHermitian) (j : ℕ) :
    hA.nthEigenvalue j = if h : j < Fintype.card q then hA.eigenvalues₀ ⟨j, h⟩ else 0 := by rfl

/-- On an in-range `Fin (Fintype.card q)` index, `nthEigenvalue` agrees with `eigenvalues₀`. -/
theorem IsHermitian.nthEigenvalue_apply {A : Matrix q q ℝ} (hA : A.IsHermitian)
    (j : Fin (Fintype.card q)) : hA.nthEigenvalue j = hA.eigenvalues₀ j := by
  rw [nthEigenvalue_def]; exact dite_eq_left j.isLt

/-- For `j < Fintype.card q`, `nthEigenvalue j` equals `eigenvalues₀ ⟨j, hj⟩`. -/
@[simp]
theorem IsHermitian.nthEigenvalue_of_lt {A : Matrix q q ℝ} (hA : A.IsHermitian) {j : ℕ}
    (hj : j < Fintype.card q) : hA.nthEigenvalue j = hA.eigenvalues₀ ⟨j, hj⟩ := by
  rw [nthEigenvalue_def]; exact dite_eq_left hj

/-- For out-of-range indices `Fintype.card q ≤ j`, `nthEigenvalue j` is padded with `0`. -/
@[simp]
theorem IsHermitian.nthEigenvalue_of_le {A : Matrix q q ℝ} (hA : A.IsHermitian) {j : ℕ}
    (hj : Fintype.card q ≤ j) : hA.nthEigenvalue j = 0 := by
  rw [nthEigenvalue_def]; exact dite_eq_right (not_lt.mpr hj)

/-- Within the matrix dimension, `IsHermitian.nthEigenvalue` is decreasing in the index. -/
theorem IsHermitian.nthEigenvalue_le_nthEigenvalue {A : Matrix q q ℝ} (hA : A.IsHermitian)
    {i j : ℕ} (hij : i ≤ j) (hj : j < Fintype.card q) :
    hA.nthEigenvalue j ≤ hA.nthEigenvalue i := by
  rw [hA.nthEigenvalue_of_lt hj, hA.nthEigenvalue_of_lt (lt_of_le_of_lt hij hj)]
  exact hA.eigenvalues₀_antitone hij

/-- Every zero-padded eigenvalue of a positive-semidefinite real matrix is nonnegative. -/
theorem PosSemidef.nthEigenvalue_nonneg {A : Matrix q q ℝ} (hA : A.PosSemidef) (j : ℕ) :
    0 ≤ hA.isHermitian.nthEigenvalue j := by
  by_cases hj : j < Fintype.card q
  · rw [hA.isHermitian.nthEigenvalue_of_lt hj]; exact hA.eigenvalues₀_nonneg ⟨j, hj⟩
  · rw [hA.isHermitian.nthEigenvalue_of_le (not_lt.mp hj)]

/-- For a positive-semidefinite real matrix, `IsHermitian.nthEigenvalue` is antitone on all `ℕ`. -/
theorem PosSemidef.nthEigenvalue_antitone {A : Matrix q q ℝ} (hA : A.PosSemidef) :
    Antitone hA.isHermitian.nthEigenvalue := by
  intro i j hij
  by_cases hj : j < Fintype.card q
  · exact hA.isHermitian.nthEigenvalue_le_nthEigenvalue hij hj
  · rw [hA.isHermitian.nthEigenvalue_of_le (not_lt.mp hj)]; exact hA.nthEigenvalue_nonneg i

/-- Two real Hermitian matrices with the same characteristic polynomial have the same `j`-th
eigenvalue for every `j : ℕ`. -/
theorem IsHermitian.nthEigenvalue_eq_of_charpoly_eq {A B : Matrix q q ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hchar : A.charpoly = B.charpoly) (j : ℕ) :
    hA.nthEigenvalue j = hB.nthEigenvalue j := by
  simp only [nthEigenvalue_def, hA.eigenvalues₀_eq_of_charpoly_eq hB hchar]

/-- For a positive-semidefinite real matrix `A`, the `j`-th eigenvalue of `A ^ 2` equals the square
of the `j`-th eigenvalue of `A`. -/
theorem PosSemidef.nthEigenvalue_sq {A : Matrix q q ℝ} (hA : A.PosSemidef) (j : ℕ) :
    (hA.isHermitian.pow 2).nthEigenvalue j = (hA.isHermitian.nthEigenvalue j) ^ 2 := by
  by_cases hj : j < Fintype.card q
  · rw [(hA.isHermitian.pow 2).nthEigenvalue_of_lt hj, hA.isHermitian.nthEigenvalue_of_lt hj]
    have hsq_char :
        (A ^ 2).charpoly =
          ∏ i : Fin (Fintype.card q),
            (Polynomial.X - Polynomial.C ((hA.isHermitian.eigenvalues₀ i) ^ 2)) := by
      have hspec := congrArg (· ^ 2) hA.isHermitian.spectral_theorem
      rw [← map_pow, Unitary.conjStarAlgAut_apply, diagonal_pow] at hspec
      conv_lhs => rw [hspec, charpoly_mul_comm, ← Matrix.mul_assoc]
      rw [Unitary.star_mul_self_of_mem hA.isHermitian.eigenvectorUnitary.2, Matrix.one_mul,
        charpoly_diagonal]
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card q))
      rw [← Equiv.prod_comp e]
      exact Finset.prod_congr rfl fun i _ ↦ by
        simp [e, IsHermitian.eigenvalues_apply_equivOfCardEq]
    have hroots :
        (A ^ 2).charpoly.roots =
          Multiset.map (fun i : Fin (Fintype.card q) ↦ (hA.isHermitian.eigenvalues₀ i) ^ 2)
            Finset.univ.val := by
      rw [hsq_char, Polynomial.roots_prod]
      · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
      · exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
    have hanti : Antitone (fun i : Fin (Fintype.card q) ↦ (hA.isHermitian.eigenvalues₀ i) ^ 2) :=
      fun _ b hab ↦ pow_le_pow_left₀ (hA.eigenvalues₀_nonneg b)
        (hA.isHermitian.eigenvalues₀_antitone hab) 2
    have hsort :
        List.ofFn (hA.isHermitian.pow 2).eigenvalues₀ =
          List.ofFn (fun i : Fin (Fintype.card q) ↦ (hA.isHermitian.eigenvalues₀ i) ^ 2) := by
      rw [← (hA.isHermitian.pow 2).sort_roots_charpoly_eq_eigenvalues₀, hroots]
      simp only [RCLike.re_to_real, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn,
        Function.comp_def, Multiset.coe_sort]
      apply List.mergeSort_of_pairwise
      simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
      exact hanti.sortedGE_ofFn
    exact congrFun (List.ofFn_inj.mp hsort) ⟨j, hj⟩
  · rw [(hA.isHermitian.pow 2).nthEigenvalue_of_le (not_lt.mp hj),
      hA.isHermitian.nthEigenvalue_of_le (not_lt.mp hj), zero_pow (by norm_num)]

section L2OperatorNorm

open scoped Matrix.Norms.L2Operator

/-- The Euclidean operator norm of a positive-semidefinite real matrix equals its `0`-th
zero-padded eigenvalue (including on empty index types). -/
theorem PosSemidef.l2_opNorm_eq_nthEigenvalue_zero {A : Matrix q q ℝ} (hA : A.PosSemidef) :
    ‖A‖ = hA.isHermitian.nthEigenvalue 0 := by
  by_cases hq : Nonempty q
  · rw [hA.l2_opNorm_eq_eigenvalues₀_zero, hA.isHermitian.nthEigenvalue_of_lt Fintype.card_pos]
  · have hEmpty : IsEmpty q := not_nonempty_iff.mp hq
    rw [hA.isHermitian.nthEigenvalue_of_le (by simp), Subsingleton.elim A 0, norm_zero]

/-- An upper bound on the top eigenvalue of a positive-semidefinite real matrix bounds its
Euclidean operator norm. -/
theorem PosSemidef.l2_opNorm_le_of_nthEigenvalue_zero_le {A : Matrix q q ℝ} (hA : A.PosSemidef)
    {c : ℝ} (hc : hA.isHermitian.nthEigenvalue 0 ≤ c) : ‖A‖ ≤ c := by
  rwa [hA.l2_opNorm_eq_nthEigenvalue_zero]

end L2OperatorNorm

/-- Each zero-padded ordered eigenvalue of an entrywise a.e.-strongly measurable random real
Hermitian matrix is a.e.-strongly measurable. -/
theorem aestronglyMeasurable_nthEigenvalue {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Matrix q q ℝ} (hM : ∀ ω, (M ω).IsHermitian)
    (hMeas : ∀ i j, AEStronglyMeasurable (fun ω ↦ M ω i j) P) (k : ℕ) :
    AEStronglyMeasurable (fun ω ↦ (hM ω).nthEigenvalue k) P := by
  by_cases hk : k < Fintype.card q
  · rw [show (fun ω ↦ (hM ω).nthEigenvalue k) = fun ω ↦ (hM ω).eigenvalues₀ ⟨k, hk⟩ from
      funext fun ω ↦ (hM ω).nthEigenvalue_of_lt hk]
    have hMaem : AEMeasurable M P :=
      aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ (hMeas i j).aemeasurable
    have hsub : AEMeasurable (Set.codRestrict M {A : Matrix q q ℝ | A.IsHermitian} hM) P :=
      hMaem.subtype_mk
    have hcont :
        Continuous (fun A : {A : Matrix q q ℝ // A.IsHermitian} ↦ A.2.eigenvalues₀ ⟨k, hk⟩) := by
      simpa only [Function.comp_def] using
        (continuous_apply (⟨k, hk⟩ : Fin (Fintype.card q))).comp
          (continuous_eigenvalues₀ (n := q) (𝕜 := ℝ))
    exact (hcont.measurable.comp_aemeasurable hsub).aestronglyMeasurable
  · rw [show (fun ω ↦ (hM ω).nthEigenvalue k) = fun _ ↦ (0 : ℝ) from
      funext fun ω ↦ (hM ω).nthEigenvalue_of_le (not_lt.mp hk)]
    exact aestronglyMeasurable_const

end NthEigenvalue

/-! ### Anisotropic sample covariance operator -/

section AnisotropicSampleCovariance

variable {p n : ℕ}

/-- The symmetric anisotropic sample covariance matrix `A^{1/2} S(Z) A^{1/2}` associated to a
population matrix `A` and standardized data matrix `Z`. -/
noncomputable def anisotropicSampleCovariance
    (A : Matrix (Fin p) (Fin p) ℝ) (Z : Matrix (Fin p) (Fin n) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  CFC.sqrt A * sampleCovariance Z * CFC.sqrt A

/-- Definitional expansion of `anisotropicSampleCovariance`. -/
theorem anisotropicSampleCovariance_def
    (A : Matrix (Fin p) (Fin p) ℝ) (Z : Matrix (Fin p) (Fin n) ℝ) :
    anisotropicSampleCovariance A Z = CFC.sqrt A * sampleCovariance Z * CFC.sqrt A := by rfl

/-- The anisotropic sample covariance matrix is Hermitian. -/
theorem isHermitian_anisotropicSampleCovariance
    (A : Matrix (Fin p) (Fin p) ℝ) (Z : Matrix (Fin p) (Fin n) ℝ) :
    (anisotropicSampleCovariance A Z).IsHermitian :=
  isHermitian_sqrt_mul_mul_sqrt A (isHermitian_sampleCovariance Z)

/-- The anisotropic sample covariance matrix is positive semidefinite. -/
theorem posSemidef_anisotropicSampleCovariance
    (A : Matrix (Fin p) (Fin p) ℝ) (Z : Matrix (Fin p) (Fin n) ℝ) :
    (anisotropicSampleCovariance A Z).PosSemidef := by
  rw [anisotropicSampleCovariance_def]
  have hsqrt : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  simpa only [hsqrt] using
    (posSemidef_sampleCovariance Z).conjTranspose_mul_mul_same (CFC.sqrt A)

/-- The anisotropic sample covariance matrix equals the sample covariance of the linearly colored
data matrix `CFC.sqrt A * Z`. -/
theorem anisotropicSampleCovariance_eq_sampleCovariance_mul
    (A : Matrix (Fin p) (Fin p) ℝ) (Z : Matrix (Fin p) (Fin n) ℝ) :
    anisotropicSampleCovariance A Z = sampleCovariance (CFC.sqrt A * Z) := by
  have hsqrt : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  rw [anisotropicSampleCovariance_def, sampleCovariance_def, sampleCovariance_def,
    Matrix.conjTranspose_mul, hsqrt, Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.mul_assoc]

/-- For positive-semidefinite `A`, `anisotropicSampleCovariance A Z` has the same characteristic
polynomial as `A * sampleCovariance Z`. -/
theorem charpoly_anisotropicSampleCovariance_eq_mul
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (Z : Matrix (Fin p) (Fin n) ℝ) :
    (anisotropicSampleCovariance A Z).charpoly = (A * sampleCovariance Z).charpoly := by
  rw [anisotropicSampleCovariance_def, charpoly_mul_comm, ← Matrix.mul_assoc,
    CFC.sqrt_mul_sqrt_self A hA.nonneg]

/-- The anisotropic sample covariance vanishes when the population covariance `A` is zero. -/
@[simp, grind =]
theorem anisotropicSampleCovariance_zero_left (Z : Matrix (Fin p) (Fin n) ℝ) :
    anisotropicSampleCovariance (0 : Matrix (Fin p) (Fin p) ℝ) Z = 0 := by
  simp [anisotropicSampleCovariance_def]

/-- The anisotropic sample covariance vanishes when the data matrix `Z` is zero. -/
@[simp, grind =]
theorem anisotropicSampleCovariance_zero_right (A : Matrix (Fin p) (Fin p) ℝ) :
    anisotropicSampleCovariance A (0 : Matrix (Fin p) (Fin n) ℝ) = 0 := by
  simp [anisotropicSampleCovariance_def, sampleCovariance_def]

/-- For fixed `A`, the map `Z ↦ anisotropicSampleCovariance A Z` is measurable for the entrywise
Borel structure. -/
theorem measurable_anisotropicSampleCovariance (A : Matrix (Fin p) (Fin p) ℝ) :
    Measurable
      (anisotropicSampleCovariance A : Matrix (Fin p) (Fin n) ℝ → Matrix (Fin p) (Fin p) ℝ) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  have hentry :
      (fun Z : Matrix (Fin p) (Fin n) ℝ ↦ anisotropicSampleCovariance A Z i j) =
        fun Z ↦ ∑ b : Fin p,
          (∑ a : Fin p, CFC.sqrt A i a * ((1 / (n : ℝ)) * ∑ k : Fin n, Z a k * Z b k)) *
            CFC.sqrt A b j :=
    funext fun Z ↦ by
      simp [anisotropicSampleCovariance_def, Matrix.mul_apply, sampleCovariance_apply]
  rw [hentry]
  have hproj (a : Fin p) (k : Fin n) : Measurable (fun Z : Matrix (Fin p) (Fin n) ℝ ↦ Z a k) :=
    (measurable_pi_apply k).comp (measurable_pi_apply a)
  refine Finset.measurable_sum Finset.univ fun b _ ↦ Measurable.mul ?_ measurable_const
  refine Finset.measurable_sum Finset.univ fun a _ ↦ Measurable.mul measurable_const ?_
  exact Measurable.mul measurable_const
    (Finset.measurable_sum Finset.univ fun k _ ↦ (hproj a k).mul (hproj b k))

/-- Every entry of `anisotropicSampleCovariance A (Z ω)` is a.e.-strongly measurable whenever `Z`
is entrywise a.e.-strongly measurable. -/
theorem aestronglyMeasurable_anisotropicSampleCovariance_entry {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (A : Matrix (Fin p) (Fin p) ℝ) {Z : Ω → Matrix (Fin p) (Fin n) ℝ}
    (hZ : ∀ i j, AEStronglyMeasurable (fun ω ↦ Z ω i j) P) (i j : Fin p) :
    AEStronglyMeasurable (fun ω ↦ anisotropicSampleCovariance A (Z ω) i j) P := by
  have hZaem : AEMeasurable Z P :=
    aemeasurable_pi_iff.mpr fun a ↦ aemeasurable_pi_iff.mpr fun k ↦ (hZ a k).aemeasurable
  have heval : Measurable (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M i j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  exact ((heval.comp (measurable_anisotropicSampleCovariance A)).comp_aemeasurable
    hZaem).aestronglyMeasurable

private theorem cfc_sqrt_diagonal_of_nonneg {d : Fin p → ℝ} (hd : ∀ i, 0 ≤ d i) :
    CFC.sqrt (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ Real.sqrt (d i)) := by
  rw [CFC.sqrt_eq_iff (Matrix.diagonal d) (Matrix.diagonal fun i ↦ Real.sqrt (d i))
    (Matrix.posSemidef_diagonal_iff.mpr hd).nonneg
    (Matrix.posSemidef_diagonal_iff.mpr fun i ↦ Real.sqrt_nonneg (d i)).nonneg,
    Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun i ↦ Real.mul_self_sqrt (hd i))

/-- Explicit evaluation of `anisotropicSampleCovariance` for a nonnegative diagonal covariance
matrix and an elementary rank-one data matrix `Matrix.single i j r`. -/
theorem anisotropicSampleCovariance_diagonal_single {d : Fin p → ℝ}
    (hd : ∀ a, 0 ≤ d a) (i : Fin p) (j : Fin n) (r : ℝ) :
    anisotropicSampleCovariance (Matrix.diagonal d) (Matrix.single i j r) =
      Matrix.single i i (d i * r ^ 2 / (n : ℝ)) := by
  rw [anisotropicSampleCovariance_def, cfc_sqrt_diagonal_of_nonneg hd]
  ext a b
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, sampleCovariance_apply,
    Fintype.card_fin, smul_eq_mul, star_trivial, Matrix.single_apply]
  by_cases ha : i = a
  · subst ha
    by_cases hb : i = b
    · subst hb
      have hsum : (∑ k : Fin n, (if j = k then r else 0) * (if j = k then r else 0)) = r * r := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [hk.symm]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      simp only [true_and, ↓reduceIte, hsum]
      calc
        Real.sqrt (d i) * (1 / (n : ℝ) * (r * r)) * Real.sqrt (d i)
            = (Real.sqrt (d i) * Real.sqrt (d i)) * r ^ 2 / (n : ℝ) := by ring
        _ = d i * r ^ 2 / (n : ℝ) := by rw [Real.mul_self_sqrt (hd i)]
    · simp [hb]
  · simp [ha]

end AnisotropicSampleCovariance

end Matrix

/-! ### Dimension schedules, standardized arrays, and in-probability ESD convergence -/

namespace ProbabilityTheory

section MarchenkoPasturSchedule

/-- A sequence of dimensions `(p k, n k)` satisfies the Marchenko–Pastur asymptotic schedule with
aspect ratio `c > 0` if all dimensions are positive, `n k → ∞`, and `p k / n k → c`. -/
def IsMarchenkoPasturSchedule (p n : ℕ → ℕ) (c : ℝ) : Prop :=
  (∀ k, 0 < p k) ∧ (∀ k, 0 < n k) ∧ Tendsto n atTop atTop ∧ 0 < c ∧
    Tendsto (fun k ↦ (p k : ℝ) / (n k : ℝ)) atTop (𝓝 c)

/-- Unfolding characterization of `IsMarchenkoPasturSchedule`. -/
@[simp, grind =]
theorem isMarchenkoPasturSchedule_iff (p n : ℕ → ℕ) (c : ℝ) :
    IsMarchenkoPasturSchedule p n c ↔
      (∀ k, 0 < p k) ∧ (∀ k, 0 < n k) ∧ Tendsto n atTop atTop ∧ 0 < c ∧
        Tendsto (fun k ↦ (p k : ℝ) / (n k : ℝ)) atTop (𝓝 c) := by rfl

section Projections

variable {p n : ℕ → ℕ} {c : ℝ}

/-- Every feature dimension `p k` in a Marchenko–Pastur schedule is positive. -/
theorem IsMarchenkoPasturSchedule.featureDim_pos (h : IsMarchenkoPasturSchedule p n c) (k : ℕ) :
    0 < p k := h.1 k

/-- Every sample size `n k` in a Marchenko–Pastur schedule is positive. -/
theorem IsMarchenkoPasturSchedule.sampleSize_pos (h : IsMarchenkoPasturSchedule p n c) (k : ℕ) :
    0 < n k := h.2.1 k

/-- The sample size sequence `n k` of a Marchenko–Pastur schedule diverges to `∞`. -/
theorem IsMarchenkoPasturSchedule.tendsto_sampleSize_atTop (h : IsMarchenkoPasturSchedule p n c) :
    Tendsto n atTop atTop := h.2.2.1

/-- The limiting aspect ratio `c` of a Marchenko–Pastur schedule is positive. -/
theorem IsMarchenkoPasturSchedule.aspectRatio_pos (h : IsMarchenkoPasturSchedule p n c) :
    0 < c := h.2.2.2.1

/-- The aspect ratio `p k / n k` of a Marchenko–Pastur schedule converges to `c`. -/
theorem IsMarchenkoPasturSchedule.tendsto_aspectRatio (h : IsMarchenkoPasturSchedule p n c) :
    Tendsto (fun k ↦ (p k : ℝ) / (n k : ℝ)) atTop (𝓝 c) := h.2.2.2.2

/-- Under a Marchenko–Pastur schedule, the feature dimension `p k` also diverges to `∞`. -/
theorem IsMarchenkoPasturSchedule.tendsto_featureDim_atTop (h : IsMarchenkoPasturSchedule p n c) :
    Tendsto p atTop atTop := by
  have hev : ∀ᶠ k in atTop, c / 2 ≤ (p k : ℝ) / (n k : ℝ) :=
    h.tendsto_aspectRatio.eventually (Ici_mem_nhds (half_lt_self h.aspectRatio_pos))
  have hscaled : Tendsto (fun k ↦ (c / 2) * (n k : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (half_pos h.aspectRatio_pos)
      (tendsto_natCast_atTop_atTop.comp h.tendsto_sampleSize_atTop)
  have hreal_p : Tendsto (fun k ↦ (p k : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hscaled
    filter_upwards [hev] with k hk
    exact (le_div_iff₀ (Nat.cast_pos.mpr (h.sampleSize_pos k))).mp hk
  exact tendsto_natCast_atTop_iff.mp hreal_p

end Projections

/-- Positive witness: `p k = k + 2`, `n k = k + 2`, `c = 1` satisfies
`IsMarchenkoPasturSchedule`. -/
theorem isMarchenkoPasturSchedule_add_two :
    IsMarchenkoPasturSchedule (fun k ↦ k + 2) (fun k ↦ k + 2) 1 := by
  rw [isMarchenkoPasturSchedule_iff]
  refine ⟨fun _ ↦ Nat.succ_pos _, fun _ ↦ Nat.succ_pos _, tendsto_add_atTop_nat 2, zero_lt_one, ?_⟩
  rw [show (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) = fun _ ↦ (1 : ℝ) from
    funext fun _ ↦ div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))]
  exact tendsto_const_nhds

/-- Negative witness: `p k = 0`, `n k = 0`, `c = 0` fails `IsMarchenkoPasturSchedule`. -/
theorem not_isMarchenkoPasturSchedule_zero :
    ¬ IsMarchenkoPasturSchedule (fun _ ↦ 0) (fun _ ↦ 0) 0 :=
  fun h ↦ lt_irrefl 0 (h.featureDim_pos 0)

end MarchenkoPasturSchedule

section StandardizedFourthMomentMatrix

/-- A random `p × n` real matrix `Z` is a standardized fourth-moment array with bound `M₄` under
`P` if its entries are mutually independent, integrable with mean `0` and second moment `1`, and
have integrable fourth powers bounded in expectation by `M₄`. -/
def IsStandardizedFourthMomentMatrix {Ω : Type*} [MeasurableSpace Ω] {p n : ℕ}
    (Z : Ω → Matrix (Fin p) (Fin n) ℝ) (P : Measure Ω) (M₄ : ℝ) : Prop :=
  iIndepFun (fun ij : Fin p × Fin n ↦ fun ω ↦ Z ω ij.1 ij.2) P ∧
    (∀ i j, Integrable (fun ω ↦ Z ω i j) P) ∧ (∀ i j, ∫ ω, Z ω i j ∂P = 0) ∧
    (∀ i j, ∫ ω, (Z ω i j) ^ 2 ∂P = 1) ∧ (∀ i j, Integrable (fun ω ↦ (Z ω i j) ^ 4) P) ∧
    (∀ i j, ∫ ω, (Z ω i j) ^ 4 ∂P ≤ M₄)

/-- Unfolding characterization of `IsStandardizedFourthMomentMatrix`. -/
@[simp, grind =]
theorem isStandardizedFourthMomentMatrix_iff {Ω : Type*} [MeasurableSpace Ω] {p n : ℕ}
    (Z : Ω → Matrix (Fin p) (Fin n) ℝ) (P : Measure Ω) (M₄ : ℝ) :
    IsStandardizedFourthMomentMatrix Z P M₄ ↔
      iIndepFun (fun ij : Fin p × Fin n ↦ fun ω ↦ Z ω ij.1 ij.2) P ∧
        (∀ i j, Integrable (fun ω ↦ Z ω i j) P) ∧ (∀ i j, ∫ ω, Z ω i j ∂P = 0) ∧
        (∀ i j, ∫ ω, (Z ω i j) ^ 2 ∂P = 1) ∧ (∀ i j, Integrable (fun ω ↦ (Z ω i j) ^ 4) P) ∧
        (∀ i j, ∫ ω, (Z ω i j) ^ 4 ∂P ≤ M₄) := by rfl

section Projections

variable {Ω : Type*} [MeasurableSpace Ω] {p n : ℕ}
  {Z : Ω → Matrix (Fin p) (Fin n) ℝ} {P : Measure Ω} {M₄ : ℝ}

/-- The entries of a standardized fourth-moment matrix are mutually independent under `P`. -/
theorem IsStandardizedFourthMomentMatrix.iIndepFun
    (hZ : IsStandardizedFourthMomentMatrix Z P M₄) :
    iIndepFun (fun ij : Fin p × Fin n ↦ fun ω ↦ Z ω ij.1 ij.2) P := hZ.1

/-- Each entry of a standardized fourth-moment matrix is Bochner-integrable under `P`. -/
theorem IsStandardizedFourthMomentMatrix.integrable_entry
    (hZ : IsStandardizedFourthMomentMatrix Z P M₄) (i : Fin p) (j : Fin n) :
    Integrable (fun ω ↦ Z ω i j) P := hZ.2.1 i j

/-- Each entry of a standardized fourth-moment matrix has mean zero under `P`. -/
theorem IsStandardizedFourthMomentMatrix.integral_entry
    (hZ : IsStandardizedFourthMomentMatrix Z P M₄) (i : Fin p) (j : Fin n) :
    ∫ ω, Z ω i j ∂P = 0 := hZ.2.2.1 i j

/-- Each entry of a standardized fourth-moment matrix has second moment `1` under `P`. -/
theorem IsStandardizedFourthMomentMatrix.integral_sq_entry
    (hZ : IsStandardizedFourthMomentMatrix Z P M₄) (i : Fin p) (j : Fin n) :
    ∫ ω, (Z ω i j) ^ 2 ∂P = 1 := hZ.2.2.2.1 i j

/-- Each entry of a standardized fourth-moment matrix has integrable fourth power under `P`. -/
theorem IsStandardizedFourthMomentMatrix.integrable_pow_four_entry
    (hZ : IsStandardizedFourthMomentMatrix Z P M₄) (i : Fin p) (j : Fin n) :
    Integrable (fun ω ↦ (Z ω i j) ^ 4) P := hZ.2.2.2.2.1 i j

/-- The fourth moment of each entry of a standardized fourth-moment matrix is bounded by `M₄`. -/
theorem IsStandardizedFourthMomentMatrix.integral_pow_four_entry_le
    (hZ : IsStandardizedFourthMomentMatrix Z P M₄) (i : Fin p) (j : Fin n) :
    ∫ ω, (Z ω i j) ^ 4 ∂P ≤ M₄ := hZ.2.2.2.2.2 i j

/-- Monotonicity of `IsStandardizedFourthMomentMatrix` in the fourth-moment bound `M₄`. -/
theorem IsStandardizedFourthMomentMatrix.mono {M₄' : ℝ}
    (hZ : IsStandardizedFourthMomentMatrix Z P M₄) (hle : M₄ ≤ M₄') :
    IsStandardizedFourthMomentMatrix Z P M₄' :=
  ⟨hZ.iIndepFun, hZ.integrable_entry, hZ.integral_entry, hZ.integral_sq_entry,
    hZ.integrable_pow_four_entry, fun i j ↦ (hZ.integral_pow_four_entry_le i j).trans hle⟩

/-- Each entry of a standardized fourth-moment matrix is a.e.-measurable. -/
theorem IsStandardizedFourthMomentMatrix.aemeasurable_entry
    (hZ : IsStandardizedFourthMomentMatrix Z P M₄) (i : Fin p) (j : Fin n) :
    AEMeasurable (fun ω ↦ Z ω i j) P :=
  (hZ.integrable_entry i j).aestronglyMeasurable.aemeasurable

/-- A standardized fourth-moment matrix is a.e.-measurable for the entrywise Borel structure. -/
theorem IsStandardizedFourthMomentMatrix.aemeasurable
    (hZ : IsStandardizedFourthMomentMatrix Z P M₄) : AEMeasurable Z P :=
  aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ hZ.aemeasurable_entry i j

end Projections

end StandardizedFourthMomentMatrix

section ConvergenceInMeasure

/-- Almost-sure convergence of a.e.-strongly measurable random variables on a probability space
implies convergence in probability. -/
theorem tendstoInMeasure_of_probMeasure_ae {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [PseudoEMetricSpace E] {f : ℕ → Ω → E} {g : Ω → E}
    (hf : ∀ k, AEStronglyMeasurable (f k) P)
    (hfg : ∀ᵐ ω ∂P, Tendsto (fun k ↦ f k ω) atTop (𝓝 (g ω))) :
    TendstoInMeasure P f atTop g :=
  tendstoInMeasure_of_tendsto_ae hf hfg

/-- Convergence in measure of a.e.-nonnegative real random variables is preserved by `Real.sqrt`. -/
theorem tendstoInMeasure_sqrt_of_nonneg {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {l : Filter ι} {f : ι → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ i, ∀ᵐ ω ∂P, 0 ≤ f i ω) (hg : ∀ᵐ ω ∂P, 0 ≤ g ω)
    (hfg : TendstoInMeasure P f l g) :
    TendstoInMeasure P (fun i ω ↦ Real.sqrt (f i ω)) l (fun ω ↦ Real.sqrt (g ω)) := by
  rw [tendstoInMeasure_iff_dist] at hfg ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hfg (ε ^ 2) (sq_pos_of_pos hε)) (fun _ ↦ bot_le) fun i ↦ measure_mono_ae ?_
  filter_upwards [hf i, hg] with ω hfi hgi hdist
  change ε ^ 2 ≤ dist (f i ω) (g ω)
  change ε ≤ dist (Real.sqrt (f i ω)) (Real.sqrt (g ω)) at hdist
  rw [Real.dist_eq] at hdist ⊢
  have h1 : |Real.sqrt (f i ω) - Real.sqrt (g ω)| ≤ Real.sqrt (f i ω) + Real.sqrt (g ω) :=
    abs_le.mpr ⟨by linarith [Real.sqrt_nonneg (f i ω), Real.sqrt_nonneg (g ω)],
      by linarith [Real.sqrt_nonneg (f i ω), Real.sqrt_nonneg (g ω)]⟩
  have h2 : |Real.sqrt (f i ω) - Real.sqrt (g ω)| ^ 2 ≤
      |Real.sqrt (f i ω) - Real.sqrt (g ω)| * (Real.sqrt (f i ω) + Real.sqrt (g ω)) :=
    (sq |Real.sqrt (f i ω) - Real.sqrt (g ω)|).symm ▸ mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have h3 : |Real.sqrt (f i ω) - Real.sqrt (g ω)| * (Real.sqrt (f i ω) + Real.sqrt (g ω)) =
      |f i ω - g ω| := by
    rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg (f i ω)) (Real.sqrt_nonneg (g ω))),
      ← abs_mul]
    exact congrArg abs (by nlinarith [Real.mul_self_sqrt hfi, Real.mul_self_sqrt hgi])
  exact (pow_le_pow_left₀ hε.le hdist 2).trans (h3 ▸ h2)

end ConvergenceInMeasure

section LimitingSpectralDistribution

/-- A sequence of random real Hermitian matrices `A k` has limiting spectral distribution `μ` in
probability if `μ` is a probability measure and at every continuity point `x` of `μ` (`μ {x} = 0`),
the empirical spectral CDF `cdf (spectralMeasure (A k ω)) x` converges in probability to
`cdf μ x`. -/
def HasLimitingSpectralDistributionInProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {p : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
    {A : ∀ k, Ω → Matrix (Fin (p k)) (Fin (p k)) ℝ}
    (hA : ∀ k ω, (A k ω).IsHermitian) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ x : ℝ, μ {x} = 0 →
      TendstoInMeasure P
        (fun k ω ↦ cdf ((A k ω).spectralMeasure (hA k ω) : Measure ℝ) x)
        atTop (fun _ ↦ cdf μ x)

/-- Unfolding characterization of `HasLimitingSpectralDistributionInProb`. -/
@[simp, grind =]
theorem hasLimitingSpectralDistributionInProb_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {p : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
    {A : ∀ k, Ω → Matrix (Fin (p k)) (Fin (p k)) ℝ}
    (hA : ∀ k ω, (A k ω).IsHermitian) (μ : Measure ℝ) :
    HasLimitingSpectralDistributionInProb P hA μ ↔
      IsProbabilityMeasure μ ∧
        ∀ x : ℝ, μ {x} = 0 →
          TendstoInMeasure P
            (fun k ω ↦ cdf ((A k ω).spectralMeasure (hA k ω) : Measure ℝ) x)
            atTop (fun _ ↦ cdf μ x) := by rfl

/-- For an entrywise a.e.-strongly measurable random real Hermitian matrix `M`, the empirical
spectral CDF evaluated at any `x : ℝ` is a.e.-strongly measurable. -/
theorem aestronglyMeasurable_cdf_spectralMeasure {Ω q : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype q] [DecidableEq q] [Nonempty q] {M : Ω → Matrix q q ℝ}
    (hM : ∀ ω, (M ω).IsHermitian)
    (hMeas : ∀ i j, AEStronglyMeasurable (fun ω ↦ M ω i j) P) (x : ℝ) :
    AEStronglyMeasurable (fun ω ↦ cdf ((M ω).spectralMeasure (hM ω) : Measure ℝ) x) P := by
  have heq :
      (fun ω ↦ cdf ((M ω).spectralMeasure (hM ω) : Measure ℝ) x) =
        fun ω ↦ (∑ i : Fin (Fintype.card q),
          (Set.Iic x).indicator (fun _ : ℝ ↦ (1 : ℝ)) ((hM ω).eigenvalues₀ i)) *
          ((Fintype.card q : ℝ)⁻¹) := funext fun ω ↦ by
    rw [cdf_eq_real, (hM ω).spectralMeasure_real_Iic x, div_eq_mul_inv]
    congr 1; simp [Set.indicator_apply]
  rw [heq]
  have hsum :
      AEStronglyMeasurable (fun ω ↦ ∑ i : Fin (Fintype.card q),
        (Set.Iic x).indicator (fun _ : ℝ ↦ (1 : ℝ)) ((hM ω).eigenvalues₀ i)) P := by
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun (i : Fin (Fintype.card q)) _ ↦ ?_
    have heig : AEStronglyMeasurable (fun ω ↦ (hM ω).eigenvalues₀ i) P :=
      (funext fun ω ↦ (hM ω).nthEigenvalue_apply i) ▸
        Matrix.aestronglyMeasurable_nthEigenvalue hM hMeas i.val
    exact ((measurable_const.indicator measurableSet_Iic).comp_aemeasurable
      heig.aemeasurable).aestronglyMeasurable
  exact hsum.mul_const _

/-- Almost-sure convergence of empirical spectral CDFs at every continuity point of `μ` implies
`HasLimitingSpectralDistributionInProb`. -/
theorem hasLimitingSpectralDistributionInProb_of_tendsto_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
    {A : ∀ k, Ω → Matrix (Fin (p k)) (Fin (p k)) ℝ} (hA : ∀ k ω, (A k ω).IsHermitian)
    (hMeas : ∀ k i j, AEStronglyMeasurable (fun ω ↦ A k ω i j) P) {μ : Measure ℝ}
    (hμ : IsProbabilityMeasure μ)
    (hae : ∀ x : ℝ, μ {x} = 0 →
      ∀ᵐ ω ∂P, Tendsto (fun k ↦ cdf ((A k ω).spectralMeasure (hA k ω) : Measure ℝ) x)
        atTop (𝓝 (cdf μ x))) :
    HasLimitingSpectralDistributionInProb P hA μ :=
  ⟨hμ, fun x hx ↦ tendstoInMeasure_of_probMeasure_ae
    (fun k ↦ aestronglyMeasurable_cdf_spectralMeasure (hA k) (hMeas k) x) (hae x hx)⟩

/-- Deterministic convergence of spectral CDFs at continuity points of `μ` implies
`HasLimitingSpectralDistributionInProb` for the constant random-matrix sequence on any measure
space. -/
theorem hasLimitingSpectralDistributionInProb_of_tendsto_const {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {p : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
    {A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} (hA : ∀ k, (A k).IsHermitian) {μ : Measure ℝ}
    (hμ : IsProbabilityMeasure μ)
    (hlim : ∀ x : ℝ, μ {x} = 0 →
      Tendsto (fun k ↦ cdf ((A k).spectralMeasure (hA k) : Measure ℝ) x)
        atTop (𝓝 (cdf μ x))) :
    HasLimitingSpectralDistributionInProb P (A := fun k (_ : Ω) ↦ A k) (fun k _ ↦ hA k) μ := by
  refine ⟨hμ, fun x hx ↦ tendstoInMeasure_iff_dist.mpr fun ε hε ↦ ?_⟩
  have hlt : ∀ᶠ k in atTop,
      dist (cdf ((A k).spectralMeasure (hA k) : Measure ℝ) x) (cdf μ x) < ε :=
    (tendsto_iff_dist_tendsto_zero.mp (hlim x hx)).eventually (gt_mem_nhds hε)
  refine tendsto_const_nhds.congr' (hlt.mono fun k hk ↦ ?_)
  have hempty :
      {ω : Ω | ε ≤ dist (cdf ((A k).spectralMeasure (hA k) : Measure ℝ) x) (cdf μ x)} = ∅ := by
    ext _; simp [not_le.mpr hk]
  dsimp only
  rw [hempty, measure_empty]

/-- Congruence of `HasLimitingSpectralDistributionInProb` under a.e. equality of characteristic
polynomials. -/
theorem HasLimitingSpectralDistributionInProb.congr_charpoly {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
    {A B : ∀ k, Ω → Matrix (Fin (p k)) (Fin (p k)) ℝ}
    {hA : ∀ k ω, (A k ω).IsHermitian} {hB : ∀ k ω, (B k ω).IsHermitian} {μ : Measure ℝ}
    (h : HasLimitingSpectralDistributionInProb P hA μ)
    (hchar : ∀ k, ∀ᵐ ω ∂P, (A k ω).charpoly = (B k ω).charpoly) :
    HasLimitingSpectralDistributionInProb P hB μ := by
  refine ⟨h.1, fun x hx ↦ (h.2 x hx).congr_left fun k ↦ ?_⟩
  filter_upwards [hchar k] with ω hω
  rw [Matrix.spectralMeasure_eq_of_charpoly_eq (hA k ω) (hB k ω) hω]

/-- Congruence of `HasLimitingSpectralDistributionInProb` under a.e. equality of matrices. -/
theorem HasLimitingSpectralDistributionInProb.congr {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
    {A B : ∀ k, Ω → Matrix (Fin (p k)) (Fin (p k)) ℝ}
    {hA : ∀ k ω, (A k ω).IsHermitian} {hB : ∀ k ω, (B k ω).IsHermitian} {μ : Measure ℝ}
    (h : HasLimitingSpectralDistributionInProb P hA μ)
    (hAB : ∀ k, ∀ᵐ ω ∂P, A k ω = B k ω) :
    HasLimitingSpectralDistributionInProb P hB μ :=
  h.congr_charpoly fun k ↦ (hAB k).mono fun _ hω ↦ congrArg Matrix.charpoly hω

private theorem spectralMeasure_one_eq_dirac_one (m : ℕ) [Nonempty (Fin m)] :
    (((1 : Matrix (Fin m) (Fin m) ℝ).spectralMeasure Matrix.isHermitian_one) : Measure ℝ) =
      Measure.dirac 1 := by
  have heig : ∀ i : Fin m, (Matrix.isHermitian_one (n := Fin m) (α := ℝ)).eigenvalues i = 1 := by
    intro i
    have hmul := (Matrix.isHermitian_one (n := Fin m) (α := ℝ)).mulVec_eigenvectorBasis i
    have hne' :
        ⇑((Matrix.isHermitian_one (n := Fin m) (α := ℝ)).eigenvectorBasis i) ≠ (0 : Fin m → ℝ) :=
      fun h0 ↦ (Matrix.isHermitian_one (n := Fin m) (α := ℝ)).eigenvectorBasis.orthonormal.ne_zero
        i (WithLp.ofLp_injective 2 h0)
    rw [Matrix.one_mulVec] at hmul
    exact (smul_left_injective ℝ hne' (by dsimp only; rw [one_smul]; exact hmul)).symm
  ext s hs
  rw [Matrix.spectralMeasure_apply _ _ hs, Measure.dirac_apply' _ hs]
  simp only [heig, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm_ne : ((m : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_fin m ▸ (Fintype.card_pos (α := Fin m)).ne')
  rw [← mul_assoc, ENNReal.inv_mul_cancel hm_ne (ENNReal.natCast_ne_top m), one_mul]

/-- Positive non-vacuity witness on a nontrivial probability space: the sequence of `(k + 2)`-by-
`(k + 2)` identity matrices has limiting spectral distribution `Measure.dirac 1`. -/
theorem hasLimitingSpectralDistributionInProb_one_dirac_one :
    HasLimitingSpectralDistributionInProb TauCeti.Probability.rademacherMeasure
      (p := fun k ↦ k + 2)
      (A := fun k (_ : ℝ) ↦ (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ))
      (fun _ _ ↦ Matrix.isHermitian_one) (Measure.dirac 1) := by
  refine hasLimitingSpectralDistributionInProb_of_tendsto_const
    TauCeti.Probability.rademacherMeasure (fun _ ↦ Matrix.isHermitian_one) inferInstance ?_
  intro x _
  simp only [spectralMeasure_one_eq_dirac_one]
  exact tendsto_const_nhds

/-- Negative non-tautology witness on a nontrivial probability space: the sequence of `(k + 2)`-by-
`(k + 2)` identity matrices does not have limiting spectral distribution `Measure.dirac 0`. -/
theorem not_hasLimitingSpectralDistributionInProb_one_dirac_zero :
    ¬ HasLimitingSpectralDistributionInProb TauCeti.Probability.rademacherMeasure
      (p := fun k ↦ k + 2)
      (A := fun k (_ : ℝ) ↦ (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ))
      (fun _ _ ↦ Matrix.isHermitian_one) (Measure.dirac 0) := by
  intro h
  have hzero : (Measure.dirac (0 : ℝ)) {(1 / 2 : ℝ)} = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)]; simp
  have hlim := (tendstoInMeasure_iff_dist.mp (h.2 (1 / 2) hzero)) (1 / 2) (by norm_num)
  have hcdf1 : cdf (Measure.dirac (1 : ℝ)) (1 / 2) = 0 := by
    rw [cdf_eq_real, Measure.real, Measure.dirac_apply' _ measurableSet_Iic,
      Set.indicator_of_notMem (by norm_num : (1 : ℝ) ∉ Set.Iic (1 / 2))]
    simp
  have hcdf0 : cdf (Measure.dirac (0 : ℝ)) (1 / 2) = 1 := by
    rw [cdf_eq_real, Measure.real, Measure.dirac_apply' _ measurableSet_Iic,
      Set.indicator_of_mem (by norm_num : (0 : ℝ) ∈ Set.Iic (1 / 2))]
    simp
  have hconst :
      (fun k : ℕ ↦ TauCeti.Probability.rademacherMeasure
        {ω : ℝ | (1 / 2 : ℝ) ≤
          dist (cdf (((1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ).spectralMeasure
            Matrix.isHermitian_one) : Measure ℝ) (1 / 2))
            (cdf (Measure.dirac 0) (1 / 2))}) = fun _ ↦ (1 : ℝ≥0∞) := by
    funext k
    simp only [spectralMeasure_one_eq_dirac_one, hcdf1, hcdf0, Real.dist_eq]
    rw [show {ω : ℝ | (1 / 2 : ℝ) ≤ |(0 : ℝ) - 1|} = Set.univ from by ext _; simp; norm_num,
      measure_univ]
  rw [hconst] at hlim
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ≥0∞))) hlim)

end LimitingSpectralDistribution

/-! ### Infinite-product Rademacher witness space and split-sample independence -/

section RademacherArray

/-- Canonical sample space `(ℕ × ℕ × ℕ) → ℝ` carrying countably many independent Rademacher
matrix slices. -/
abbrev RademacherArraySpace : Type := (ℕ × ℕ × ℕ) → ℝ

/-- `RademacherArraySpace` is nontrivial (distinguished by the constant `0` and `1` arrays). -/
scoped instance instNontrivialRademacherArraySpace : Nontrivial RademacherArraySpace :=
  ⟨⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ zero_ne_one (congrFun h (0, 0, 0))⟩⟩

/-- Product probability measure on `RademacherArraySpace` with i.i.d. Rademacher coordinates. -/
noncomputable def rademacherArrayMeasure : Measure RademacherArraySpace :=
  Measure.infinitePi (fun _ : ℕ × ℕ × ℕ ↦ TauCeti.Probability.rademacherMeasure)

/-- Definitional expansion of `rademacherArrayMeasure`. -/
theorem rademacherArrayMeasure_def :
    rademacherArrayMeasure =
      Measure.infinitePi (fun _ : ℕ × ℕ × ℕ ↦ TauCeti.Probability.rademacherMeasure) := by rfl

/-- `rademacherArrayMeasure` is a probability measure. -/
instance instIsProbabilityMeasureRademacherArray :
    IsProbabilityMeasure rademacherArrayMeasure := by
  rw [rademacherArrayMeasure_def]; infer_instance

/-- The `k`-th `p × n` matrix slice extracted from `ω : RademacherArraySpace`. -/
def rademacherMatrixSlice (k p n : ℕ) (ω : RademacherArraySpace) : Matrix (Fin p) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ω (k, i.val, j.val)

/-- Definitional expansion of `rademacherMatrixSlice`. -/
theorem rademacherMatrixSlice_def (k p n : ℕ) (ω : RademacherArraySpace) :
    rademacherMatrixSlice k p n ω = Matrix.of fun i j ↦ ω (k, i.val, j.val) := by rfl

/-- Entrywise evaluation of `rademacherMatrixSlice`. -/
@[simp, grind =]
theorem rademacherMatrixSlice_apply (k p n : ℕ) (ω : RademacherArraySpace)
    (i : Fin p) (j : Fin n) : rademacherMatrixSlice k p n ω i j = ω (k, i.val, j.val) := by rfl

private theorem map_rademacherArrayMeasure_eval (idx : ℕ × ℕ × ℕ) :
    rademacherArrayMeasure.map (fun ω : RademacherArraySpace ↦ ω idx) =
      TauCeti.Probability.rademacherMeasure := by
  rw [rademacherArrayMeasure_def]; exact Measure.infinitePi_map_eval _ idx

/-- Every finite matrix slice `rademacherMatrixSlice k p n` is a standardized fourth-moment array
with sharp fourth-moment bound `M₄ = 1` under `rademacherArrayMeasure`. -/
theorem isStandardizedFourthMomentMatrix_rademacherMatrixSlice (k p n : ℕ) :
    IsStandardizedFourthMomentMatrix (rademacherMatrixSlice k p n) rademacherArrayMeasure 1 := by
  have hindAll : iIndepFun (fun idx (ω : RademacherArraySpace) ↦ ω idx) rademacherArrayMeasure := by
    rw [rademacherArrayMeasure_def]
    exact iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  have hinj : Function.Injective (fun ij : Fin p × Fin n ↦ (k, ij.1.val, ij.2.val)) := by
    intro a b hab
    simp only [Prod.mk.injEq, true_and] at hab
    exact Prod.ext (Fin.ext hab.1) (Fin.ext hab.2)
  have hmap (i : Fin p) (j : Fin n) :
      rademacherArrayMeasure.map (fun ω ↦ rademacherMatrixSlice k p n ω i j) =
        TauCeti.Probability.rademacherMeasure := map_rademacherArrayMeasure_eval (k, i.val, j.val)
  have hmeas (i : Fin p) (j : Fin n) :
      Measurable (fun ω : RademacherArraySpace ↦ rademacherMatrixSlice k p n ω i j) :=
    measurable_pi_apply (k, i.val, j.val)
  have hint_pow (m : ℕ) (i : Fin p) (j : Fin n) :
      Integrable (fun ω ↦ (rademacherMatrixSlice k p n ω i j) ^ m) rademacherArrayMeasure :=
    (integrable_map_measure (continuous_pow m).aestronglyMeasurable (hmeas i j).aemeasurable).mp
      (hmap i j ▸ TauCeti.Probability.integrable_pow_rademacherMeasure m)
  have hmom (m : ℕ) (i : Fin p) (j : Fin n) :
      ∫ ω, (rademacherMatrixSlice k p n ω i j) ^ m ∂rademacherArrayMeasure =
        if Even m then 1 else 0 := by
    have hcomp := integral_map (f := fun x : ℝ ↦ x ^ m) (hmeas i j).aemeasurable
      ((continuous_pow m).aestronglyMeasurable (μ := rademacherArrayMeasure.map _))
    rw [hmap i j, TauCeti.Probability.integral_pow_rademacherMeasure m] at hcomp
    exact hcomp.symm
  refine ⟨hindAll.precomp hinj, fun i j ↦ by simpa using hint_pow 1 i j,
    fun i j ↦ by simpa using hmom 1 i j,
    fun i j ↦ by simpa [show Even (2 : ℕ) by decide] using hmom 2 i j,
    fun i j ↦ hint_pow 4 i j,
    fun i j ↦ (by simpa [show Even (4 : ℕ) by decide] using hmom 4 i j :
      ∫ ω, (rademacherMatrixSlice k p n ω i j) ^ 4 ∂rademacherArrayMeasure = 1).le⟩

/-- Every entry of `rademacherMatrixSlice k p n` satisfies `(Z ω i j) ^ 2 = 1` almost surely under
`rademacherArrayMeasure`. -/
theorem ae_sq_rademacherMatrixSlice_eq_one (k p n : ℕ) (i : Fin p) (j : Fin n) :
    ∀ᵐ ω ∂rademacherArrayMeasure, (rademacherMatrixSlice k p n ω i j) ^ 2 = 1 := by
  have hae := TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    (map_rademacherArrayMeasure_eval (k, i.val, j.val))
  filter_upwards [hae] with ω hω
  rcases hω with h1 | h1 <;> simp [rademacherMatrixSlice_apply, h1]

/-- Negative witness: for positive dimensions `p, n`, the constant zero matrix is never a
standardized fourth-moment array under any measure `P` and bound `M₄`. -/
theorem not_isStandardizedFourthMomentMatrix_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {p n : ℕ} (hp : 0 < p) (hn : 0 < n) (M₄ : ℝ) :
    ¬ IsStandardizedFourthMomentMatrix (fun _ : Ω ↦ (0 : Matrix (Fin p) (Fin n) ℝ)) P M₄ := by
  intro h; have hsq := h.integral_sq_entry ⟨0, hp⟩ ⟨0, hn⟩; simp at hsq

end RademacherArray

/-! ### Split-sample half-arrays and Stage-1/Stage-2 independence -/

section SplitSample

variable {p n : ℕ}

/-- The first half of the columns of a `p × n` matrix, keeping columns `0, …, ⌊n / 2⌋ - 1`. -/
def splitFirstHalf (Z : Matrix (Fin p) (Fin n) ℝ) : Matrix (Fin p) (Fin (n / 2)) ℝ :=
  Matrix.of fun i j ↦ Z i ⟨j.val, lt_of_lt_of_le j.isLt (Nat.div_le_self n 2)⟩

/-- Definitional expansion of `splitFirstHalf`. -/
theorem splitFirstHalf_def (Z : Matrix (Fin p) (Fin n) ℝ) :
    splitFirstHalf Z =
      Matrix.of fun i j ↦ Z i ⟨j.val, lt_of_lt_of_le j.isLt (Nat.div_le_self n 2)⟩ := by rfl

/-- Entrywise evaluation of `splitFirstHalf`. -/
@[simp, grind =]
theorem splitFirstHalf_apply (Z : Matrix (Fin p) (Fin n) ℝ) (i : Fin p) (j : Fin (n / 2)) :
    splitFirstHalf Z i j = Z i ⟨j.val, lt_of_lt_of_le j.isLt (Nat.div_le_self n 2)⟩ := by rfl

/-- The second half of the columns of a `p × n` matrix, keeping columns `⌊n / 2⌋, …, n - 1`. -/
def splitSecondHalf (Z : Matrix (Fin p) (Fin n) ℝ) : Matrix (Fin p) (Fin (n - n / 2)) ℝ :=
  Matrix.of fun i j ↦ Z i ⟨n / 2 + j.val, by omega⟩

/-- Definitional expansion of `splitSecondHalf`. -/
theorem splitSecondHalf_def (Z : Matrix (Fin p) (Fin n) ℝ) :
    splitSecondHalf Z = Matrix.of fun i j ↦ Z i ⟨n / 2 + j.val, by omega⟩ := by rfl

/-- Entrywise evaluation of `splitSecondHalf`. -/
@[simp, grind =]
theorem splitSecondHalf_apply (Z : Matrix (Fin p) (Fin n) ℝ) (i : Fin p) (j : Fin (n - n / 2)) :
    splitSecondHalf Z i j = Z i ⟨n / 2 + j.val, by omega⟩ := by rfl

section SplitSampleProb

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Z : Ω → Matrix (Fin p) (Fin n) ℝ} {M₄ : ℝ}

/-- Passing to the first half of columns preserves `IsStandardizedFourthMomentMatrix`. -/
theorem isStandardizedFourthMomentMatrix_splitFirstHalf
    (hZ : IsStandardizedFourthMomentMatrix Z P M₄) :
    IsStandardizedFourthMomentMatrix (fun ω ↦ splitFirstHalf (Z ω)) P M₄ := by
  let emb : Fin p × Fin (n / 2) → Fin p × Fin n :=
    fun ij ↦ (ij.1, ⟨ij.2.val, lt_of_lt_of_le ij.2.isLt (Nat.div_le_self n 2)⟩)
  have hemb : Function.Injective emb := fun a b hab ↦ by
    simp only [emb, Prod.mk.injEq, Fin.mk.injEq] at hab
    exact Prod.ext hab.1 (Fin.ext hab.2)
  exact ⟨hZ.iIndepFun.precomp hemb, fun i _ ↦ hZ.integrable_entry i _,
    fun i _ ↦ hZ.integral_entry i _, fun i _ ↦ hZ.integral_sq_entry i _,
    fun i _ ↦ hZ.integrable_pow_four_entry i _, fun i _ ↦ hZ.integral_pow_four_entry_le i _⟩

/-- Passing to the second half of columns preserves `IsStandardizedFourthMomentMatrix`. -/
theorem isStandardizedFourthMomentMatrix_splitSecondHalf
    (hZ : IsStandardizedFourthMomentMatrix Z P M₄) :
    IsStandardizedFourthMomentMatrix (fun ω ↦ splitSecondHalf (Z ω)) P M₄ := by
  let emb : Fin p × Fin (n - n / 2) → Fin p × Fin n :=
    fun ij ↦ (ij.1, ⟨n / 2 + ij.2.val, by omega⟩)
  have hemb : Function.Injective emb := fun a b hab ↦ by
    simp only [emb, Prod.mk.injEq, Fin.mk.injEq] at hab
    exact Prod.ext hab.1 (Fin.ext (by omega))
  exact ⟨hZ.iIndepFun.precomp hemb, fun i _ ↦ hZ.integrable_entry i _,
    fun i _ ↦ hZ.integral_entry i _, fun i _ ↦ hZ.integral_sq_entry i _,
    fun i _ ↦ hZ.integrable_pow_four_entry i _, fun i _ ↦ hZ.integral_pow_four_entry_le i _⟩

/-- The two split-sample half-arrays of a standardized fourth-moment matrix are independent. -/
theorem indepFun_splitFirstHalf_splitSecondHalf
    (hZ : IsStandardizedFourthMomentMatrix Z P M₄) :
    IndepFun (fun ω ↦ splitFirstHalf (Z ω)) (fun ω ↦ splitSecondHalf (Z ω)) P := by
  let S : Finset (Fin p × Fin n) := Finset.univ.filter fun ij ↦ ij.2.val < n / 2
  let T : Finset (Fin p × Fin n) := Finset.univ.filter fun ij ↦ n / 2 ≤ ij.2.val
  have hST : Disjoint S T := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_le_of_gt h1 h2
  have hind := hZ.iIndepFun.indepFun_finset₀ S T hST (fun ij ↦ hZ.aemeasurable_entry ij.1 ij.2)
  let φ₁ : (S → ℝ) → Matrix (Fin p) (Fin (n / 2)) ℝ :=
    fun v ↦ Matrix.of fun i j ↦
      v ⟨(i, ⟨j.val, lt_of_lt_of_le j.isLt (Nat.div_le_self n 2)⟩), by simp [S]⟩
  let φ₂ : (T → ℝ) → Matrix (Fin p) (Fin (n - n / 2)) ℝ :=
    fun v ↦ Matrix.of fun i j ↦ v ⟨(i, ⟨n / 2 + j.val, by omega⟩), by simp [T]⟩
  exact hind.comp (φ := φ₁) (ψ := φ₂)
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)

/-- Any measurable Stage-1 auxiliary matrix or statistic computed from `splitFirstHalf (Z ω)` is
a.e.-measurable. -/
theorem aemeasurable_stage1AuxMatrix {α : Type*} [MeasurableSpace α]
    (hZ : IsStandardizedFourthMomentMatrix Z P M₄)
    {F : Matrix (Fin p) (Fin (n / 2)) ℝ → α} (hF : Measurable F) :
    AEMeasurable (fun ω ↦ F (splitFirstHalf (Z ω))) P :=
  hF.comp_aemeasurable (isStandardizedFourthMomentMatrix_splitFirstHalf hZ).aemeasurable

/-- Any measurable Stage-1 auxiliary matrix or statistic computed from `splitFirstHalf (Z ω)` is
independent of the Stage-2 half-array `splitSecondHalf (Z ω)`. -/
theorem indepFun_stage1AuxMatrix_secondHalf {α : Type*} [MeasurableSpace α]
    (hZ : IsStandardizedFourthMomentMatrix Z P M₄)
    {F : Matrix (Fin p) (Fin (n / 2)) ℝ → α} (hF : Measurable F) :
    IndepFun (fun ω ↦ F (splitFirstHalf (Z ω))) (fun ω ↦ splitSecondHalf (Z ω)) P :=
  (indepFun_splitFirstHalf_splitSecondHalf hZ).comp hF measurable_id

end SplitSampleProb

end SplitSample

/-! ### Schedule summability, uniform fourth-moment integrability, and nested i.i.d. arrays -/

section TailAndNestedArrays

/-- Any strictly increasing sequence of positive sample sizes satisfies the Borel–Cantelli
summability condition `∑_k (n k)⁻² < ∞`. -/
theorem summable_inv_sq_of_strictMono {n : ℕ → ℕ} (hn_pos : ∀ k, 0 < n k)
    (hmono : StrictMono n) : Summable (fun k : ℕ ↦ ((n k : ℝ) ^ 2)⁻¹) := by
  have hle : ∀ k : ℕ, k + 1 ≤ n k := fun k ↦ by
    induction k with
    | zero => exact hn_pos 0
    | succ k ih => exact Nat.succ_le_of_lt (ih.trans_lt (hmono (Nat.lt_succ_self k)))
  have hsum : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr one_lt_two).comp_injective Nat.succ_injective
  refine Summable.of_nonneg_of_le (fun k ↦ inv_nonneg.mpr (sq_nonneg _)) (fun k ↦ ?_) hsum
  have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos k))
  have hcast : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (n k : ℝ) ^ 2 :=
    sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) (k + 1), Nat.cast_nonneg (α := ℝ) (n k)])
      (Nat.cast_le.mpr (hle k))
  exact inv_anti₀ hk1 hcast

/-- The canonical sample-size sequence `k ↦ k + 2` satisfies `∑_k (k + 2)⁻² < ∞`. -/
theorem summable_inv_sq_add_two : Summable (fun k : ℕ ↦ (((k + 2 : ℕ) : ℝ) ^ 2)⁻¹) :=
  summable_inv_sq_of_strictMono (fun _ ↦ by omega) (fun _ _ h ↦ by omega)

/-- Uniform fourth-moment integrability of a triangular sequence of random matrices `Z k`: the
Lebesgue fourth-moment tail `∫⁻_{|Z k ω i j| > R} (Z k ω i j)⁴ dP` vanishes uniformly over
`(k, i, j)` as `R → ∞`. Using `lintegral` (`∫⁻`) avoids Bochner-integral totalization on non-`L⁴`
entries, precludes triangular heavy-tail spikes of order `√(n k)` with probability `n_k⁻²`, and
implies the Bai–Yin fourth-moment Lindeberg tail condition. -/
def HasUniformFourthMomentIntegrability {Ω : Type*} [MeasurableSpace Ω]
    {p n : ℕ → ℕ} (Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ) (P : Measure Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
    ∀ k (i : Fin (p k)) (j : Fin (n k)),
      ∫⁻ ω in {ω : Ω | R < |Z k ω i j|}, ENNReal.ofReal ((Z k ω i j) ^ 4) ∂P ≤ ENNReal.ofReal ε

/-- Unfolding characterization of `HasUniformFourthMomentIntegrability`. -/
@[simp, grind =]
theorem hasUniformFourthMomentIntegrability_iff {Ω : Type*} [MeasurableSpace Ω]
    {p n : ℕ → ℕ} (Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ) (P : Measure Ω) :
    HasUniformFourthMomentIntegrability Z P ↔
      ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
        ∀ k (i : Fin (p k)) (j : Fin (n k)),
          ∫⁻ ω in {ω : Ω | R < |Z k ω i j|}, ENNReal.ofReal ((Z k ω i j) ^ 4) ∂P ≤
            ENNReal.ofReal ε := Iff.rfl

/-- Any sequence of random matrices with uniformly a.e.-bounded entries satisfies
`HasUniformFourthMomentIntegrability`. -/
theorem hasUniformFourthMomentIntegrability_of_ae_abs_le {Ω : Type*} [MeasurableSpace Ω]
    {p n : ℕ → ℕ} {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ} {P : Measure Ω}
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ k (i : Fin (p k)) (j : Fin (n k)), ∀ᵐ ω ∂P, |Z k ω i j| ≤ M) :
    HasUniformFourthMomentIntegrability Z P := by
  intro ε _
  refine ⟨M + 1, by linarith, fun k i j ↦ ?_⟩
  have hae : ∀ᵐ ω ∂P, ¬ (M + 1 < |Z k ω i j|) := by
    filter_upwards [hbd k i j] with ω hω
    linarith
  have hnull : P {ω : Ω | M + 1 < |Z k ω i j|} = 0 := by
    simpa [ae_iff] using hae
  rw [setLIntegral_measure_zero _ _ hnull]
  exact zero_le

/-- Any sequence of slices `rademacherMatrixSlice (slice k) (p k) (n k)` satisfies
`HasUniformFourthMomentIntegrability` under `rademacherArrayMeasure`. -/
theorem hasUniformFourthMomentIntegrability_rademacherMatrixSlice
    (slice p n : ℕ → ℕ) :
    HasUniformFourthMomentIntegrability
      (fun k ↦ rademacherMatrixSlice (slice k) (p k) (n k)) rademacherArrayMeasure := by
  refine hasUniformFourthMomentIntegrability_of_ae_abs_le (M := 1) zero_le_one fun k i j ↦ ?_
  filter_upwards [ae_sq_rademacherMatrixSlice_eq_one (slice k) (p k) (n k) i j] with ω hω
  rw [← sq_abs] at hω
  nlinarith [abs_nonneg (rademacherMatrixSlice (slice k) (p k) (n k) ω i j)]

/-- Passing to the first half of columns preserves `HasUniformFourthMomentIntegrability`. -/
theorem hasUniformFourthMomentIntegrability_splitFirstHalf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p n : ℕ → ℕ} {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    (hZ : HasUniformFourthMomentIntegrability Z P) :
    HasUniformFourthMomentIntegrability (fun k ω ↦ splitFirstHalf (Z k ω)) P := by
  intro ε hε
  obtain ⟨R, hR, hbd⟩ := hZ ε hε
  exact ⟨R, hR, fun k i j ↦ hbd k i ⟨j.val, lt_of_lt_of_le j.isLt (Nat.div_le_self (n k) 2)⟩⟩

/-- Passing to the second half of columns preserves `HasUniformFourthMomentIntegrability`. -/
theorem hasUniformFourthMomentIntegrability_splitSecondHalf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p n : ℕ → ℕ} {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    (hZ : HasUniformFourthMomentIntegrability Z P) :
    HasUniformFourthMomentIntegrability (fun k ω ↦ splitSecondHalf (Z k ω)) P := by
  intro ε hε
  obtain ⟨R, hR, hbd⟩ := hZ ε hε
  exact ⟨R, hR, fun k i j ↦ hbd k i ⟨n k / 2 + j.val, by have := j.isLt; dsimp at this; omega⟩⟩

/-- Negative witness: deterministic matrices with unbounded entries `k + 1` fail
`HasUniformFourthMomentIntegrability` on any probability space. -/
theorem not_hasUniformFourthMomentIntegrability_nat_add_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    ¬ HasUniformFourthMomentIntegrability
        (fun k (_ : Ω) ↦ Matrix.of fun (_ : Fin (k + 2)) (_ : Fin (k + 2)) ↦ (k + 1 : ℝ)) P := by
  intro h
  obtain ⟨R, hR, hbd⟩ := h (1 / 2) (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_gt R
  have hset : {ω : Ω | R < |(k + 1 : ℝ)|} = Set.univ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [abs_of_nonneg (by positivity)]; linarith
  have hle := hbd k ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩
  simp only [Matrix.of_apply, hset, Measure.restrict_univ, lintegral_const, measure_univ,
    mul_one] at hle
  have hreal : (k + 1 : ℝ) ^ 4 ≤ 1 / 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hle
  have h1 : (1 : ℝ) ≤ (k + 1 : ℝ) ^ 4 := by
    have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith [sq_nonneg ((k + 1 : ℝ) - 1), sq_nonneg (k + 1 : ℝ)]
  linarith

/-- The top-left `p × n` submatrix extracted from an infinite random array `X : Ω → ℕ × ℕ → ℝ`. -/
def nestedMatrixSlice {Ω : Type*} (X : Ω → ℕ × ℕ → ℝ) (p n : ℕ) (ω : Ω) :
    Matrix (Fin p) (Fin n) ℝ :=
  Matrix.of fun i j ↦ X ω (i.val, j.val)

/-- Definitional expansion of `nestedMatrixSlice`. -/
theorem nestedMatrixSlice_def {Ω : Type*} (X : Ω → ℕ × ℕ → ℝ) (p n : ℕ) (ω : Ω) :
    nestedMatrixSlice X p n ω = Matrix.of fun i j ↦ X ω (i.val, j.val) := by rfl

/-- Entrywise evaluation of `nestedMatrixSlice`. -/
@[simp, grind =]
theorem nestedMatrixSlice_apply {Ω : Type*} (X : Ω → ℕ × ℕ → ℝ) (p n : ℕ) (ω : Ω)
    (i : Fin p) (j : Fin n) :
    nestedMatrixSlice X p n ω i j = X ω (i.val, j.val) := by rfl

/-- An infinite array `X : Ω → ℕ × ℕ → ℝ` is a standardized finite-fourth-moment i.i.d. array
under `P` with bound `M₄` if its entries are mutually independent and identically distributed with
mean `0`, variance `1`, and fourth moment bounded by `M₄`. Nested top-left slices
`nestedMatrixSlice X (p k) (n k)` form the canonical coupling in Bai–Yin (1993),
Baik–Silverstein (2006), and Bai–Yao (2008, 2012). -/
def IsStandardizedFourthMomentIIDArray {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℕ × ℕ → ℝ) (P : Measure Ω) (M₄ : ℝ) : Prop :=
  iIndepFun (fun q ω ↦ X ω q) P ∧
  (∀ q : ℕ × ℕ, IdentDistrib (fun ω ↦ X ω q) (fun ω ↦ X ω (0, 0)) P P) ∧
  Integrable (fun ω ↦ X ω (0, 0)) P ∧
  (∫ ω, X ω (0, 0) ∂P = 0) ∧
  (∫ ω, (X ω (0, 0)) ^ 2 ∂P = 1) ∧
  Integrable (fun ω ↦ (X ω (0, 0)) ^ 4) P ∧
  (∫ ω, (X ω (0, 0)) ^ 4 ∂P ≤ M₄)

/-- Unfolding characterization of `IsStandardizedFourthMomentIIDArray`. -/
@[simp, grind =]
theorem isStandardizedFourthMomentIIDArray_iff {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℕ × ℕ → ℝ) (P : Measure Ω) (M₄ : ℝ) :
    IsStandardizedFourthMomentIIDArray X P M₄ ↔
      iIndepFun (fun q ω ↦ X ω q) P ∧
      (∀ q : ℕ × ℕ, IdentDistrib (fun ω ↦ X ω q) (fun ω ↦ X ω (0, 0)) P P) ∧
      Integrable (fun ω ↦ X ω (0, 0)) P ∧
      (∫ ω, X ω (0, 0) ∂P = 0) ∧
      (∫ ω, (X ω (0, 0)) ^ 2 ∂P = 1) ∧
      Integrable (fun ω ↦ (X ω (0, 0)) ^ 4) P ∧
      (∫ ω, (X ω (0, 0)) ^ 4 ∂P ≤ M₄) := Iff.rfl

/-- Every finite top-left slice `nestedMatrixSlice X p n` of a standardized fourth-moment i.i.d.
array satisfies `IsStandardizedFourthMomentMatrix`. -/
theorem IsStandardizedFourthMomentIIDArray.isStandardizedFourthMomentMatrix_nestedMatrixSlice
    {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℕ × ℕ → ℝ} {P : Measure Ω} {M₄ : ℝ}
    (hX : IsStandardizedFourthMomentIIDArray X P M₄) (p n : ℕ) :
    IsStandardizedFourthMomentMatrix (nestedMatrixSlice X p n) P M₄ := by
  rcases hX with ⟨hind, hid, hint1, hmean, hvar, hint4, hle4⟩
  let emb : Fin p × Fin n → ℕ × ℕ := fun ij ↦ (ij.1.val, ij.2.val)
  have hemb : Function.Injective emb := fun a b hab ↦ by
    simp only [emb, Prod.mk.injEq] at hab
    exact Prod.ext (Fin.ext hab.1) (Fin.ext hab.2)
  refine ⟨hind.precomp hemb, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact (hid (i.val, j.val)).integrable_iff.mpr hint1
  · intro i j
    simpa [nestedMatrixSlice_apply] using (hid (i.val, j.val)).integral_eq.trans hmean
  · intro i j
    have hsq : IdentDistrib (fun ω ↦ (X ω (i.val, j.val)) ^ 2)
        (fun ω ↦ (X ω (0, 0)) ^ 2) P P :=
      (hid (i.val, j.val)).comp (continuous_pow 2).measurable
    simpa [nestedMatrixSlice_apply] using hsq.integral_eq.trans hvar
  · intro i j
    have h4 : IdentDistrib (fun ω ↦ (X ω (i.val, j.val)) ^ 4)
        (fun ω ↦ (X ω (0, 0)) ^ 4) P P :=
      (hid (i.val, j.val)).comp (continuous_pow 4).measurable
    exact h4.integrable_iff.mpr hint4
  · intro i j
    have h4 : IdentDistrib (fun ω ↦ (X ω (i.val, j.val)) ^ 4)
        (fun ω ↦ (X ω (0, 0)) ^ 4) P P :=
      (hid (i.val, j.val)).comp (continuous_pow 4).measurable
    simpa [nestedMatrixSlice_apply] using h4.integral_eq.trans_le hle4

/-- Canonical infinite i.i.d. Rademacher array on `RademacherArraySpace` (`slice = 0`). -/
def rademacherNestedArray (ω : RademacherArraySpace) (q : ℕ × ℕ) : ℝ :=
  ω (0, q.1, q.2)

/-- Definitional expansion of `rademacherNestedArray`. -/
theorem rademacherNestedArray_def (ω : RademacherArraySpace) (q : ℕ × ℕ) :
    rademacherNestedArray ω q = ω (0, q.1, q.2) := by rfl

/-- Entrywise evaluation of `rademacherNestedArray`. -/
@[simp, grind =]
theorem rademacherNestedArray_apply (ω : RademacherArraySpace) (q : ℕ × ℕ) :
    rademacherNestedArray ω q = ω (0, q.1, q.2) := by rfl

/-- Top-left nested slices of `rademacherNestedArray` coincide definitionally with
`rademacherMatrixSlice 0`. -/
@[simp, grind =]
theorem nestedMatrixSlice_rademacherNestedArray (p n : ℕ) :
    nestedMatrixSlice rademacherNestedArray p n = rademacherMatrixSlice 0 p n := by rfl

/-- `rademacherNestedArray` is a standardized fourth-moment i.i.d. array under
`rademacherArrayMeasure` with sharp bound `M₄ = 1`. -/
theorem isStandardizedFourthMomentIIDArray_rademacherNestedArray :
    IsStandardizedFourthMomentIIDArray rademacherNestedArray rademacherArrayMeasure 1 := by
  have hindAll : iIndepFun (fun idx (ω : RademacherArraySpace) ↦ ω idx) rademacherArrayMeasure := by
    rw [rademacherArrayMeasure_def]
    exact iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  let emb : ℕ × ℕ → ℕ × ℕ × ℕ := fun q ↦ (0, q.1, q.2)
  have hemb : Function.Injective emb := fun a b hab ↦ by
    simp only [emb, Prod.mk.injEq, true_and] at hab
    exact Prod.ext hab.1 hab.2
  have h1 := isStandardizedFourthMomentMatrix_rademacherMatrixSlice 0 1 1
  refine ⟨hindAll.precomp hemb, fun q ↦ ?_,
    h1.integrable_entry 0 0, h1.integral_entry 0 0, h1.integral_sq_entry 0 0,
    h1.integrable_pow_four_entry 0 0, h1.integral_pow_four_entry_le 0 0⟩
  exact ⟨(measurable_pi_apply _).aemeasurable, (measurable_pi_apply _).aemeasurable,
    (map_rademacherArrayMeasure_eval (0, q.1, q.2)).trans
      (map_rademacherArrayMeasure_eval (0, 0, 0)).symm⟩

/-- Negative witness: the constant zero infinite array is never a standardized fourth-moment
i.i.d. array under any measure `P` and bound `M₄`. -/
theorem not_isStandardizedFourthMomentIIDArray_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M₄ : ℝ) :
    ¬ IsStandardizedFourthMomentIIDArray (fun (_ : Ω) (_ : ℕ × ℕ) ↦ (0 : ℝ)) P M₄ := by
  intro h; have hsq := h.2.2.2.2.1; simp at hsq

end TailAndNestedArrays

end ProbabilityTheory
