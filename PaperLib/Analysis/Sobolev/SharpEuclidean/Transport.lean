module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Convex.Alexandrov
public import TauCeti.Analysis.Convex.MongeAmpere.Decomposition
public import TauCeti.Analysis.Convex.MongeAmpere.Transport
public import TauCeti.Analysis.Sobolev.D1p0.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Brenier

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation
import TauCeti.Analysis.BoundedVariation.OneDimensional.Basic
import TauCeti.Analysis.Calculus.BumpFunction.LipschitzCutoff
import TauCeti.Analysis.Sobolev.WeakDeriv.ContinuousRepresentative
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.OptimalTransport.Compactness
import TauCeti.MeasureTheory.OptimalTransport.CTransform.Quadratic
import TauCeti.MeasureTheory.OptimalTransport.Cost.CyclicalMonotonicity
import TauCeti.MeasureTheory.OptimalTransport.Cost.Quadratic

/-!
# McCann Optimal Transport and Monotone Integration by Parts

This module develops the optimal-transport and convex-analysis tools used in the
Cordero-Erausquin--Nazaret--Villani (2004) mass-transport proof of the sharp Euclidean Sobolev
inequality and classification of nonnegative extremals:

1. **AM--GM for positive self-adjoint operators** on `EuclideanSpace ℝ (Fin n)`:
   `(det A)^(1/n) ≤ (1/n) tr A` with equality if and only if `A` is a nonnegative scalar multiple
   of the identity.
2. **McCann's monotone rearrangement without finite second moments**: for any two absolutely
   continuous probability measures `μ` and `ν` on `E = EuclideanSpace ℝ (Fin n)`, there exists a
   proper lower semicontinuous convex potential `φ : E → EReal` whose gradient `T = ∇φ` pushes
   `μ` to `ν`, has Monge--Ampère measure `mongeAmpereMeasure ν φ = μ`, and solves the a.e.
   Monge--Ampère Jacobian equation `dμ/dx = det(H_φ(x)) * dν/dx (T x)` with respect to the
   Alexandrov Hessian `H_φ`.
3. **One-dimensional monotone integration by parts**: for a monotone function `h` on an open
   interval `I ⊆ ℝ` (possibly unbounded) and a nonnegative continuous weight `w` with integrable
   weak derivative `w'` vanishing outside `I` and at `±∞`,
   `∫ t in I, w t * deriv h t ≤ - ∫ t in I, w' t * h t`; if equality holds and `w > 0` on `I`,
   then `h` has weak derivative `deriv h` on `I`.

## Main declarations

* `TauCeti.det_rpow_inv_le_trace_div`: AM--GM inequality `(det A)^(1/n) ≤ tr A / n` for positive
  operators on `EuclideanSpace ℝ (Fin n)`.
* `TauCeti.det_rpow_inv_eq_trace_div_iff`: equality holds iff `A = (tr A / n) • id`.
* `TauCeti.exists_mccann_transport_and_rnDeriv_ae_eq`: McCann's theorem without finite second
  moments, returning the convex l.s.c. potential `φ`, its Alexandrov Hessian `H`, and the a.e.
  Monge--Ampère Jacobian equation.
* `TauCeti.monotoneOn_ibp_open_convex`: one-dimensional monotone integration by parts on an
  open interval (possibly unbounded), with characterization of the equality case.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module ProbabilityTheory Set Topology
open scoped Distributions ENNReal Gradient NNReal RealInnerProductSpace

namespace TauCeti

/-! ### 1. AM--GM for positive operators on `EuclideanSpace ℝ (Fin n)` -/

section PositiveOperatorAMGM

variable {n : ℕ}

/-- Eigenvalue trace formula for a symmetric operator on `EuclideanSpace ℝ (Fin n)`:
`tr A = ∑ i, λ_i`. -/
theorem trace_eq_sum_eigenvalues
    {A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hA : A.IsSymmetric) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) A =
      ∑ i : Fin n, hA.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ)) i := by
  set b := hA.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ))
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis A, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
  rw [hA.apply_eigenvectorBasis, real_inner_smul_right,
    real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
  rfl

/-- Trace of a continuous linear map on `EuclideanSpace ℝ (Fin n)` equals the sum of diagonal
entries in the standard orthonormal basis. -/
theorem trace_eq_sum_inner_basis
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) A.toLinearMap =
      ∑ i : Fin n, ⟪A (EuclideanSpace.basisFun (Fin n) ℝ i),
        EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ := by
  set e := EuclideanSpace.basisFun (Fin n) ℝ
  rw [LinearMap.trace_eq_matrix_trace ℝ e.toBasis A.toLinearMap, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, ContinuousLinearMap.coe_coe,
    OrthonormalBasis.repr_apply_apply, real_inner_comm]

/-- Nonnegativity of all eigenvalues of a positive operator on `EuclideanSpace ℝ (Fin n)`. -/
theorem eigenvalues_nonneg_of_isPositive
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} (hA : A.IsPositive)
    (i : Fin n) :
    0 ≤ hA.isSymmetric.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ)) i := by
  have hv := hA.isSymmetric.apply_eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ)) i
  have hnorm : ‖hA.isSymmetric.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ)) i‖ = 1 :=
    (hA.isSymmetric.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ))).orthonormal.1 i
  have hnn : 0 ≤ ⟪A (hA.isSymmetric.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ)) i),
      hA.isSymmetric.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ)) i⟫_ℝ :=
    (A.isPositive_iff.mp hA).2 _
  have hval : ⟪A (hA.isSymmetric.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ)) i),
      hA.isSymmetric.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ)) i⟫_ℝ =
      hA.isSymmetric.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ)) i := by
    change ⟪A.toLinearMap _, _⟫_ℝ = _
    rw [hv, real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one]
    rfl
  linarith

private theorem real_finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- AM--GM inequality for positive operators on `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`):
`(det A) ^ (1 / n) ≤ tr(A) / n`. -/
theorem det_rpow_inv_le_trace_div (hn : 1 ≤ n)
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} (hA : A.IsPositive) :
    A.det ^ (1 / (n : ℝ)) ≤
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) A.toLinearMap / (n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsym : A.toLinearMap.IsSymmetric := hA.isSymmetric
  set lam := hsym.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ))
  have hlam : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ lam i :=
    fun i _ ↦ eigenvalues_nonneg_of_isPositive hA i
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) ≤ (n : ℝ)⁻¹ := fun _ _ ↦ by positivity
  have hwsum : ∑ _i ∈ (Finset.univ : Finset (Fin n)), (n : ℝ)⁻¹ = 1 := by
    simp [hn0.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ (n : ℝ)⁻¹) lam
    hw hwsum hlam
  have hprod : ∏ i : Fin n, lam i ^ (n : ℝ)⁻¹ = A.det ^ (1 / (n : ℝ)) := by
    rw [one_div, ← real_finset_prod_rpow Finset.univ lam hlam,
      ContinuousLinearMap.det, hsym.det_eq_prod_eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ))]
    rfl
  have hsum : ∑ i : Fin n, (n : ℝ)⁻¹ * lam i =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) A.toLinearMap / (n : ℝ) := by
    rw [← Finset.mul_sum, ← trace_eq_sum_eigenvalues hsym, inv_mul_eq_div]
  linarith

/-- Equality characterization in the operator AM--GM inequality (`1 ≤ n`):
`(det A) ^ (1 / n) = tr(A) / n` iff `A = (tr(A) / n) • id`. -/
theorem det_rpow_inv_eq_trace_div_iff (hn : 1 ≤ n)
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} (hA : A.IsPositive) :
    A.det ^ (1 / (n : ℝ)) =
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) A.toLinearMap / (n : ℝ) ↔
      A = (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) A.toLinearMap / (n : ℝ)) •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsym : A.toLinearMap.IsSymmetric := hA.isSymmetric
  set lam := hsym.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ))
  set b := hsym.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ))
  set μ := LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) A.toLinearMap / (n : ℝ)
  constructor
  · intro heq
    have hlam : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ lam i :=
      fun i _ ↦ eigenvalues_nonneg_of_isPositive hA i
    have hw : ∀ i ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) ≤ (n : ℝ)⁻¹ := fun _ _ ↦ by positivity
    have hwne : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero hn0.ne'
    have hwsum : ∑ _i ∈ (Finset.univ : Finset (Fin n)), (n : ℝ)⁻¹ = 1 := by simp [hn0.ne']
    have hprod : ∏ i : Fin n, lam i ^ (n : ℝ)⁻¹ = A.det ^ (1 / (n : ℝ)) := by
      rw [one_div, ← real_finset_prod_rpow Finset.univ lam hlam,
        ContinuousLinearMap.det,
        hsym.det_eq_prod_eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ))]
      rfl
    have hsum : ∑ i : Fin n, (n : ℝ)⁻¹ * lam i = μ := by
      rw [← Finset.mul_sum, ← trace_eq_sum_eigenvalues hsym, inv_mul_eq_div]
    have hall := (Real.geom_mean_eq_arith_mean_weighted_iff_of_nonneg' Finset.univ
      (fun _ ↦ (n : ℝ)⁻¹) lam hw hwsum hlam).mp (by rw [hprod, hsum]; exact heq)
    have hlam_eq : ∀ i : Fin n, lam i = μ :=
      fun i ↦ (hall i (Finset.mem_univ i) hwne).trans hsum
    apply ContinuousLinearMap.ext
    intro v
    have hv := b.sum_repr' v
    rw [← hv, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [map_smul, smul_apply, ContinuousLinearMap.id_apply]
    change ⟪b i, v⟫_ℝ • A.toLinearMap (b i) = ⟪b i, v⟫_ℝ • (μ • b i)
    rw [hsym.apply_eigenvectorBasis]
    change ⟪b i, v⟫_ℝ • (lam i • b i) = ⟪b i, v⟫_ℝ • (μ • b i)
    rw [hlam_eq i]
  · intro hAeq
    have hμ0 : 0 ≤ μ := by
      have htr : 0 ≤ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) A.toLinearMap := by
        rw [trace_eq_sum_eigenvalues hsym]
        exact Finset.sum_nonneg fun i _ ↦ eigenvalues_nonneg_of_isPositive hA i
      exact div_nonneg htr hn0.le
    have hdet : A.det = μ ^ n := by
      rw [hAeq, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
        ContinuousLinearMap.coe_id, LinearMap.det_smul, LinearMap.det_id, mul_one,
        finrank_euclideanSpace_fin]
    rw [hdet, ← Real.rpow_natCast μ n, ← Real.rpow_mul hμ0, mul_one_div_cancel hn0.ne',
      Real.rpow_one]

end PositiveOperatorAMGM

/-! ### 2. McCann's monotone rearrangement without finite second moments -/

section McCannTransport

variable {n : ℕ}

/-- Normalized ball truncation of a probability measure `μ` on `E = EuclideanSpace ℝ (Fin n)`:
for `k` large enough that `μ (ball 0 (k + 1)) > 0`,
`μ_k = (μ (ball 0 (k + 1)))⁻¹ • μ.restrict (ball 0 (k + 1))`. -/
private theorem exists_truncation_tendsto_probabilityMeasure
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] :
    ∃ (μs : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin n))),
      (∀ k, MemLp id 2 (μs k : Measure (EuclideanSpace ℝ (Fin n)))) ∧
      (∀ k, (μs k : Measure (EuclideanSpace ℝ (Fin n))) ≪ μ) ∧
      Tendsto μs atTop (𝓝 ⟨μ, inferInstance⟩) := by
  have hball_tendsto :
      Tendsto (fun k : ℕ ↦ μ (ball (0 : EuclideanSpace ℝ (Fin n)) (k + 1))) atTop (𝓝 (μ univ)) := by
    have hU : ⋃ k : ℕ, ball (0 : EuclideanSpace ℝ (Fin n)) (k + 1) = univ := by
      ext x; simp only [mem_iUnion, mem_ball, dist_zero_right, mem_univ, iff_true]
      obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
      exact ⟨k, by linarith⟩
    rw [← hU]
    exact tendsto_measure_iUnion_atTop fun a b hab ↦
      ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hab 1)
  rw [measure_univ] at hball_tendsto
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hball_tendsto.eventually (lt_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1)))
  have hpos : ∀ k : ℕ, 0 < μ (ball (0 : EuclideanSpace ℝ (Fin n)) ((k + N : ℕ) + 1)) :=
    fun k ↦ hN (k + N) (Nat.le_add_left N k)
  let m : ℕ → Measure (EuclideanSpace ℝ (Fin n)) := fun k ↦
    (μ (ball (0 : EuclideanSpace ℝ (Fin n)) ((k + N : ℕ) + 1)))⁻¹ •
      μ.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) ((k + N : ℕ) + 1))
  have hm_prob : ∀ k, IsProbabilityMeasure (m k) := fun k ↦ by
    refine ⟨?_⟩
    simp only [m, FunLike.coe_smul, Pi.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (hpos k).ne' (measure_ne_top μ _)
  let μs : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) := fun k ↦ ⟨m k, hm_prob k⟩
  let μP : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) := ⟨μ, inferInstance⟩
  have hmem2 : ∀ k, MemLp id 2 (μs k : Measure (EuclideanSpace ℝ (Fin n))) := fun k ↦ by
    have : IsFiniteMeasure (m k) := inferInstance
    refine MemLp.of_bound continuous_id.aestronglyMeasurable (((k + N : ℕ) : ℝ) + 1) ?_
    have hac_ball : m k ≪ μ.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) ((k + N : ℕ) + 1)) :=
      Measure.AbsolutelyContinuous.rfl.smul_left _
    refine hac_ball.ae_le ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact (mem_ball_zero_iff.mp hx).le
  have hac : ∀ k, (μs k : Measure (EuclideanSpace ℝ (Fin n))) ≪ μ := fun k ↦
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _
  have hlim : Tendsto μs atTop (𝓝 μP) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have hmass_toReal :
        Tendsto (fun k : ℕ ↦ (μ (ball (0 : EuclideanSpace ℝ (Fin n)) ((k + N : ℕ) + 1))).toReal)
          atTop (𝓝 1) := by
      have h1 : Tendsto (fun k : ℕ ↦ μ (ball (0 : EuclideanSpace ℝ (Fin n)) ((k + N : ℕ) + 1)))
          atTop (𝓝 1) :=
        hball_tendsto.comp (tendsto_add_atTop_nat N)
      have hcomp := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h1
      simpa only [Function.comp_def, ENNReal.toReal_one] using hcomp
    have hrestr :
        Tendsto (fun k : ℕ ↦ ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) ((k + N : ℕ) + 1), f x ∂μ)
          atTop (𝓝 (∫ x, f x ∂μ)) := by
      simp_rw [← integral_indicator measurableSet_ball]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
        (fun k ↦ (f.continuous.aestronglyMeasurable.indicator measurableSet_ball))
        (integrable_const _) (fun k ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
      · by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ((k + N : ℕ) + 1)
        · rw [indicator_of_mem hx]
          exact f.norm_coe_le_norm x
        · rw [indicator_of_notMem hx, norm_zero]
          exact norm_nonneg f
      · obtain ⟨K, hK⟩ := exists_nat_gt ‖x‖
        refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ ?_
        have hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ((k + N : ℕ) + 1) := by
          rw [mem_ball_zero_iff]
          have hKk : (K : ℝ) ≤ ((k + N : ℕ) : ℝ) := by
            exact_mod_cast hk.trans (Nat.le_add_right k N)
          linarith
        rw [indicator_of_mem hx]
    have hcongr : (fun k : ℕ ↦ ∫ x, f x ∂(μs k : Measure (EuclideanSpace ℝ (Fin n)))) =
        fun k : ℕ ↦ (μ (ball (0 : EuclideanSpace ℝ (Fin n)) ((k + N : ℕ) + 1))).toReal⁻¹ *
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) ((k + N : ℕ) + 1), f x ∂μ := by
      funext k
      change ∫ x, f x ∂((μ (ball (0 : EuclideanSpace ℝ (Fin n)) ((k + N : ℕ) + 1)))⁻¹ •
        μ.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) ((k + N : ℕ) + 1))) = _
      rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    rw [hcongr]
    simpa [μP] using (hmass_toReal.inv₀ one_ne_zero).mul hrestr
  exact ⟨μs, hmem2, hac, hlim⟩

/-- Weak limits preserve `c`-cyclical monotonicity of the support for a continuous cost `c`. -/
private theorem isCyclicallyMonotone_support_of_tendsto
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y]
    [TopologicalSpace.PseudoMetrizableSpace (X × Y)]
    {c : X × Y → ℝ} (hc : Continuous c)
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {πs : ι → ProbabilityMeasure (X × Y)} {π : ProbabilityMeasure (X × Y)}
    (htend : Tendsto πs l (𝓝 π))
    (hcm : ∀ᶠ i in l, IsCyclicallyMonotone c (πs i : Measure (X × Y)).support) :
    IsCyclicallyMonotone c (π : Measure (X × Y)).support := by
  rw [isCyclicallyMonotone_iff]
  intro m x y hmem σ
  by_contra hlt
  push Not at hlt
  have hopen : IsOpen {p : Fin m → X × Y |
      ∑ j : Fin m, c ((p j).1, (p (σ j)).2) < ∑ j : Fin m, c (p j)} :=
    isOpen_lt
      (by fun_prop)
      (by fun_prop)
  have hp0 : (fun j : Fin m ↦ (x j, y j)) ∈ {p : Fin m → X × Y |
      ∑ j : Fin m, c ((p j).1, (p (σ j)).2) < ∑ j : Fin m, c (p j)} := hlt
  obtain ⟨I, V, hVopen, hVsub⟩ := isOpen_pi_iff.mp hopen (fun j ↦ (x j, y j)) hp0
  have hVpos : ∀ j ∈ I, 0 < (π : Measure (X × Y)) (V j) := fun j hj ↦
    (Measure.mem_support_iff_forall _).mp (hmem j) (V j)
      ((hVopen j hj).1.mem_nhds (hVopen j hj).2)
  have hev_j : ∀ j ∈ I, ∀ᶠ i in l, ∃ z ∈ (πs i : Measure (X × Y)).support, z ∈ V j := by
    intro j hj
    have hliminf := ProbabilityMeasure.le_liminf_measure_open_of_tendsto htend (hVopen j hj).1
    have hlt_liminf : (0 : ℝ≥0∞) < Filter.liminf (fun i ↦ (πs i : Measure (X × Y)) (V j)) l :=
      lt_of_lt_of_le (hVpos j hj) hliminf
    have hev_pos : ∀ᶠ i in l, 0 < (πs i : Measure (X × Y)) (V j) :=
      eventually_lt_of_lt_liminf hlt_liminf
    filter_upwards [hev_pos] with i hi
    by_contra hdisj
    push Not at hdisj
    have hsub : V j ⊆ ((πs i : Measure (X × Y)).support)ᶜ := fun z hz hzs ↦ hdisj z hzs hz
    have hzero : (πs i : Measure (X × Y)) (V j) = 0 :=
      measure_mono_null hsub (Measure.measure_compl_support (μ := (πs i : Measure (X × Y))))
    exact hi.ne' hzero
  have hev_all : ∀ᶠ i in l, ∀ j ∈ I, ∃ z ∈ (πs i : Measure (X × Y)).support, z ∈ V j :=
    (Finset.eventually_all I).mpr hev_j
  have hne : ∀ᶠ i in l, ((πs i : Measure (X × Y)).support).Nonempty := by
    filter_upwards with i
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have h1 : (πs i : Measure (X × Y)) univ = 1 := measure_univ
    have h0 : (πs i : Measure (X × Y)) univ = 0 := by
      have := Measure.measure_compl_support (μ := (πs i : Measure (X × Y)))
      rwa [hempty, compl_empty] at this
    exact one_ne_zero (h1.symm.trans h0)
  obtain ⟨i, hi_cm, hi_all, z0, hz0⟩ := (hcm.and (hev_all.and hne)).exists
  let p : Fin m → X × Y := fun j ↦
    if hj : j ∈ I then (hi_all j hj).choose else z0
  have hp_supp : ∀ j, p j ∈ (πs i : Measure (X × Y)).support := fun j ↦ by
    dsimp [p]; split_ifs with hj
    · exact (hi_all j hj).choose_spec.1
    · exact hz0
  have hp_mem : p ∈ Set.pi (I : Set (Fin m)) V := fun j hj ↦ by
    have hj' : j ∈ I := hj
    simp only [p, dite_eq_left hj']
    exact (hi_all j hj').choose_spec.2
  have hlt' : ∑ j : Fin m, c ((p j).1, (p (σ j)).2) < ∑ j : Fin m, c (p j) := hVsub hp_mem
  have hle := hi_cm.sum_le m (fun j ↦ (p j).1) (fun j ↦ (p j).2) (fun j ↦ hp_supp j) σ
  linarith

/-- **McCann's monotone rearrangement without finite second moments.**
Let `μ` and `ν` be probability measures on `E = EuclideanSpace ℝ (Fin n)` that are absolutely
continuous with respect to Lebesgue measure `volume`. Then there exists a convex, lower
semicontinuous potential `φ : E → EReal` (never `⊥`) and an Alexandrov Hessian `H : E → E →L[ℝ] E`
such that:
1. `T = ∇(fun x ↦ (φ x).toReal)` pushes `μ` to `ν` (`HasLaw T ν μ`);
2. `φ` is finite on a neighbourhood of `μ`-a.e. `x` with differentiable real representative;
3. `H x` is the positive Alexandrov derivative of `∂φ` at `volume`-a.e. point of `{x | φ x ≠ ⊤}`;
4. the Monge--Ampère measure weighted by `ν` equals `μ` (`mongeAmpereMeasure ν φ = μ`);
5. the a.e. Monge--Ampère Jacobian equation holds:
   `μ.rnDeriv volume =ᵐ[volume] (interior {x | φ x ≠ ⊤}).indicator (fun x ↦ ...)` . -/
theorem exists_mccann_transport_and_rnDeriv_ae_eq
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ ≪ volume) (hν : ν ≪ volume) :
    ∃ φ : EuclideanSpace ℝ (Fin n) → EReal,
      Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | φ p.1 ≤ p.2} ∧
      LowerSemicontinuous φ ∧
      (∀ x, φ x ≠ ⊥) ∧
      (∀ᵐ x ∂μ, (∀ᶠ x' in 𝓝 x, φ x' ≠ ⊤) ∧
        DifferentiableAt ℝ (fun x' ↦ (φ x').toReal) x) ∧
      HasLaw (∇ fun x ↦ (φ x).toReal) ν μ ∧
      mongeAmpereMeasure ν φ = μ ∧
      ∃ H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
        (∀ᵐ x ∂volume, φ x ≠ ⊤ → (H x).IsPositive ∧
          ∀ ε > 0, ∀ᶠ x' in 𝓝 x,
            ∀ y' ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) φ x',
            ‖y' - (∇ fun x'' ↦ (φ x'').toReal) x - H x (x' - x)‖ ≤ ε * ‖x' - x‖) ∧
        μ.rnDeriv volume =ᵐ[volume]
          (interior {x | φ x ≠ ⊤}).indicator fun x ↦
            ENNReal.ofReal (H x).det *
              ν.rnDeriv volume ((∇ fun x' ↦ (φ x').toReal) x) := by
  obtain ⟨μs, hμs2, _, hμslim⟩ := exists_truncation_tendsto_probabilityMeasure (μ := μ)
  obtain ⟨νs, hνs2, _, hνslim⟩ := exists_truncation_tendsto_probabilityMeasure (μ := ν)
  -- For each `k`, Brenier's theorem produces a quadratic-optimal coupling `πs k` of `μs k` and
  -- `νs k` with cyclically monotone support.
  have hex : ∀ k : ℕ,
      ∃ π : ProbabilityMeasure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      IsCoupling (π : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
        (μs k : Measure (EuclideanSpace ℝ (Fin n)))
        (νs k : Measure (EuclideanSpace ℝ (Fin n))) ∧
      IsCyclicallyMonotone (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ‖z.1 - z.2‖ ^ 2 / 2)
        (π : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))).support := fun k ↦ by
    have hfin : transportCost
        (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        (μs k : Measure (EuclideanSpace ℝ (Fin n)))
        (νs k : Measure (EuclideanSpace ℝ (Fin n))) ≠ ∞ := by
      have hprod := isCoupling_prod (μs k : Measure (EuclideanSpace ℝ (Fin n)))
        (νs k : Measure (EuclideanSpace ℝ (Fin n)))
      refine ne_top_of_le_ne_top ?_ (transportCost_le_lintegral hprod _)
      rw [hprod.lintegral_norm_sub_sq_div_two (hμs2 k) (hνs2 k)]
      exact ENNReal.ofReal_ne_top
    obtain ⟨σ, hσ⟩ := exists_isOptimalCoupling (μs k : Measure (EuclideanSpace ℝ (Fin n)))
      (νs k : Measure (EuclideanSpace ℝ (Fin n)))
      continuous_ofReal_norm_sub_sq_div_two.lowerSemicontinuous
    have hcm : IsCyclicallyMonotone
        (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ‖z.1 - z.2‖ ^ 2 / 2)
        σ.support :=
      (isCyclicallyMonotone_ofReal_iff fun _ ↦ by positivity).mp
        (hσ.isCyclicallyMonotone_support continuous_ofReal_norm_sub_sq_div_two hfin)
    exact ⟨⟨σ, hσ.toIsCoupling.isProbabilityMeasure⟩, hσ.toIsCoupling, hcm⟩
  choose πs hπs_coup hπs_cm using hex
  -- Tightness of the converging marginal sequences gives a weakly convergent refinement `l'' → π`.
  have hμt : ∃ s ∈ (atTop : Filter ℕ),
      IsTightMeasureSet ((fun k ↦ (μs k : Measure (EuclideanSpace ℝ (Fin n)))) '' s) :=
    ⟨univ, univ_mem, by simpa only [image_univ] using isTightMeasureSet_range_of_tendsto hμslim⟩
  have hνt : ∃ s ∈ (atTop : Filter ℕ),
      IsTightMeasureSet ((fun k ↦ (νs k : Measure (EuclideanSpace ℝ (Fin n)))) '' s) :=
    ⟨univ, univ_mem, by simpa only [image_univ] using isTightMeasureSet_range_of_tendsto hνslim⟩
  obtain ⟨l'', π, hne'', _, htend, hπ_coup⟩ :=
    exists_isCoupling_tendsto_of_isTightMeasureSet hμt hνt hμslim hνslim
      (Eventually.of_forall hπs_coup)
  have hc_cont : Continuous (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖z.1 - z.2‖ ^ 2 / 2) :=
    ((continuous_fst.sub continuous_snd).norm.pow 2).div_const 2
  have hπ_cm : IsCyclicallyMonotone
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ‖z.1 - z.2‖ ^ 2 / 2)
      (π : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))).support :=
    isCyclicallyMonotone_support_of_tendsto (l := l'') hc_cont htend (Eventually.of_forall hπs_cm)
  -- Rockafellar's theorem embeds `π.support` into `∂φ` for a proper l.s.c. convex `φ`.
  obtain ⟨g, hg⟩ := hπ_cm.exists_fenchelConjugate_innerₗ_subset_subdifferential
  set φ := fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) g
  have hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | φ p.1 ≤ p.2} :=
    convex_epigraph_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) g
  have hlsc : LowerSemicontinuous φ :=
    lowerSemicontinuous_fenchelConjugate_innerₗ g
  have hsub : ∀ᵐ z ∂(π : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))),
      z.2 ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) φ z.1 := by
    filter_upwards
      [(π : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))).support_mem_ae]
      with z hz using hg hz
  have hbot : ∀ x, φ x ≠ ⊥ := by
    have : (ae (π : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))).NeBot :=
      ae_neBot.mpr (IsProbabilityMeasure.ne_zero _)
    obtain ⟨z, hz⟩ := hsub.exists
    exact apply_ne_bot_of_mem_subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) hz
  -- Since `μ ≪ volume`, `π` is the graph plan of `∇φ`.
  obtain ⟨hdiff, hgraph⟩ :=
    eq_graphPlan_gradient_of_ae_mem_subdifferential hπ_coup.fst_eq hμ hconv hlsc hsub
  have hT_meas : Measurable (∇ fun x ↦ (φ x).toReal) := measurable_gradient _
  have hlaw : HasLaw (∇ fun x ↦ (φ x).toReal) ν μ :=
    (isCoupling_graphPlan_iff hT_meas.aemeasurable).mp (hgraph ▸ hπ_coup)
  have hMA : mongeAmpereMeasure ν φ = μ := by
    refine ((hasLaw_gradient_and_ae_ne_top_iff_mongeAmpereMeasure_eq_and_ae_mem_subgradientImage
      hconv hbot hμ hν).mp ⟨hlaw, ?_⟩).1
    filter_upwards [hdiff] with x hx using hx.1.self_of_nhds
  obtain ⟨H, hH, -⟩ := exists_mongeAmpereMeasure_eq_singularPart_add_withDensity volume hconv hbot
  have hJac := rnDeriv_ae_eq_indicator_ofReal_det_mul_rnDeriv_of_mongeAmpereMeasure_eq volume
    hconv hbot (by filter_upwards [hH] with x hx hxD; exact ⟨_, (hx (interior_subset hxD)).2⟩)
    hν hMA
  exact ⟨φ, hconv, hlsc, hbot, hdiff, hlaw, hMA, H, hH, hJac⟩

end McCannTransport

/-! ### 3. One-dimensional monotone integration by parts -/

section AlexandrovTraceIBP

/-- **One-dimensional monotone integration by parts on a compact interval** with Stieltjes
remainder. If `h : ℝ → ℝ` is monotone on `[c, d]` (`c ≤ d`), `w : ℝ → ℝ` is continuous on
`[c, d]` with integrable weak derivative `w'` on `(c, d)`, and `w ≥ 0` on `[c, d]`, then
`w * deriv h` is integrable on `(c, d)` and
`∫ t in Ioo c d, w t * deriv h t ≤ w d * h d - w c * h c - ∫ t in Ioo c d, w' t * h t`.
Moreover, if equality holds and `w > 0` everywhere on `(c, d)`, then `h` is absolutely continuous
on every compact subinterval `[c', d'] ⊂ (c, d)`, i.e. `h` has weak derivative `deriv h` on
`(c, d)`. -/
private theorem monotoneOn_ibp_Ioo
    {h w w' : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d)
    (hh : MonotoneOn h (Icc c d))
    (hw_weak : HasWeakLineDerivOn volume ⟨Ioo c d, isOpen_Ioo⟩ w w' 1)
    (hw'_int : IntegrableOn w' (Ioo c d))
    (hw_cont : ContinuousOn w (Icc c d))
    (hw_nonneg : ∀ t ∈ Icc c d, 0 ≤ w t) :
    IntegrableOn (fun t ↦ w t * deriv h t) (Ioo c d) ∧
    (∫ t in Ioo c d, w t * deriv h t) ≤
      w d * h d - w c * h c - ∫ t in Ioo c d, w' t * h t ∧
    ((∫ t in Ioo c d, w t * deriv h t =
        w d * h d - w c * h c - ∫ t in Ioo c d, w' t * h t) →
      (∀ t ∈ Ioo c d, 0 < w t) →
      HasWeakLineDerivOn volume ⟨Ioo c d, isOpen_Ioo⟩ h (deriv h) 1) := by
  -- Clamp `h` outside `[c, d]` so it is globally monotone and bounded.
  set hClamp : ℝ → ℝ := fun t ↦ h (max c (min d t))
  have hhClamp_mono : Monotone hClamp := by
    intro x y hxy
    have h1 : max c (min d x) ∈ Icc c d :=
      ⟨le_max_left _ _, max_le hcd (min_le_left _ _)⟩
    have h2 : max c (min d y) ∈ Icc c d :=
      ⟨le_max_left _ _, max_le hcd (min_le_left _ _)⟩
    exact hh h1 h2 (max_le_max_left c (min_le_min_left d hxy))
  have hhClamp_eq : EqOn hClamp h (Icc c d) := fun t ht ↦ by
    simp only [hClamp, min_eq_right ht.2, max_eq_right ht.1]
  set F : StieltjesFunction ℝ := hhClamp_mono.stieltjesFunction
  set μF : Measure ℝ := F.measure
  have hF_bdd : ∀ t, |F t| ≤ max |h c| |h d| := fun t ↦ by
    have h1 : h c ≤ F t := by
      by_cases hct : c ≤ t
      · exact (hhClamp_eq (left_mem_Icc.2 hcd)) ▸ hhClamp_mono.le_rightLim hct
      · have hconst : ∀ s < c, hClamp s = h c := fun s hs ↦ by
          simp only [hClamp, min_eq_right (hs.le.trans hcd), max_eq_left hs.le]
        have hlim : Tendsto hClamp (𝓝[>] t) (𝓝 (h c)) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT (lt_of_not_ge hct)] with s hs
          exact (hconst s hs.2).symm
        exact le_of_eq (rightLim_eq_of_tendsto hlim).symm
    have h2 : F t ≤ h d := by
      have hle : ∀ s, hClamp s ≤ h d := fun s ↦ by
        have hmem : max c (min d s) ∈ Icc c d := ⟨le_max_left _ _, max_le hcd (min_le_left _ _)⟩
        exact hh hmem (right_mem_Icc.2 hcd) hmem.2
      exact le_of_tendsto (hhClamp_mono.tendsto_rightLim t) (Eventually.of_forall hle)
    rw [abs_le]
    exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le _) h1),
      le_trans h2 (le_trans (le_abs_self _) (le_max_right _ _))⟩
  have hμF_fin : IsFiniteMeasure μF := F.isFiniteMeasure_of_forall_abs_le hF_bdd
  -- `hClamp` agrees with `F` a.e., and `deriv h = (rnDeriv μF volume).toReal` a.e. on `(c, d)`.
  have hderiv_ae : ∀ᵐ t ∂volume.restrict (Ioo c d),
      deriv h t = (μF.rnDeriv volume t).toReal := by
    filter_upwards [ae_restrict_of_ae hhClamp_mono.ae_hasDerivAt,
      ae_restrict_mem measurableSet_Ioo] with t ht htIoo
    have hloc : h =ᶠ[𝓝 t] hClamp := by
      filter_upwards [isOpen_Ioo.mem_nhds htIoo] with s hs
      exact (hhClamp_eq (Ioo_subset_Icc_self hs)).symm
    rw [hloc.deriv_eq, ht.deriv]
  have hrn_lt_top : ∀ᵐ t ∂volume, μF.rnDeriv volume t < ∞ := Measure.rnDeriv_lt_top μF volume
  have hleb : μF = μF.singularPart volume + volume.withDensity (μF.rnDeriv volume) :=
    Measure.haveLebesgueDecomposition_add μF volume
  rcases eq_or_lt_of_le hcd with rfl | hlt
  · refine ⟨by simp, by simp, fun _ _ ↦ hasWeakLineDerivOn_iff_testFunction.mpr
      ⟨inferInstance, by simpa only [TopologicalSpace.Opens.coe_mk, Ioo_self] using
          (integrableOn_empty (f := h)).locallyIntegrableOn,
        by simpa only [TopologicalSpace.Opens.coe_mk, Ioo_self] using
          (integrableOn_empty (f := deriv h)).locallyIntegrableOn, fun φ ↦ by
          have hφ0 : (φ : ℝ → ℝ) = 0 := by ext t; exact φ.zero_on_compl (by simp)
          simp [hφ0]⟩⟩
  -- Continuous `w` on `[c, d]` is bounded, hence integrable wrt `μF` on `Ioo c d`.
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
  have hw_int_μF : IntegrableOn w (Ioo c d) μF := by
    refine IntegrableOn.of_bound (measure_lt_top μF _)
      ((hw_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hM t (Ioo_subset_Icc_self ht)
  -- Key Fubini identity on `Ioo c d`: `∫ t in Ioo c d, w t ∂μF` via FTC for `w`.
  have hw_ftc : ∀ t ∈ Icc c d, w t = w c + ∫ s in Ioo c t, w' s := fun t ht ↦ by
    have h := hw_weak.integral_eq_sub hw'_int hw_cont EventuallyEq.rfl (left_mem_Icc.2 hcd) ht
    rw [intervalIntegral.integral_of_le ht.1, MeasureTheory.integral_Ioc_eq_integral_Ioo] at h
    linarith
  have hFubini : ∫ t in Ioo c d, w t ∂μF =
      w d * Function.leftLim F d - w c * F c - ∫ s in Ioo c d, w' s * h s := by
    have hpair_int : Integrable (fun p : ℝ × ℝ ↦
        (if p.1 < p.2 then w' p.1 else 0))
        ((volume.restrict (Ioo c d)).prod (μF.restrict (Ioo c d))) := by
      have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ if p.1 < p.2 then w' p.1 else 0)
          ((volume.restrict (Ioo c d)).prod (μF.restrict (Ioo c d))) := by
        have h1 : (fun p : ℝ × ℝ ↦ if p.1 < p.2 then w' p.1 else 0) =
            {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p ↦ w' p.1) := by
          ext p; simp [indicator]
        rw [h1]
        exact (hw'_int.aestronglyMeasurable.comp_fst).indicator
          (measurableSet_lt measurable_fst measurable_snd)
      refine Integrable.mono' ((hw'_int.norm).comp_fst (μF.restrict (Ioo c d))) hm
        (.of_forall fun p ↦ ?_)
      by_cases hp : p.1 < p.2
      · simp [hp]
      · simp [hp]
    have hswap := integral_prod_symm (fun p : ℝ × ℝ ↦ if p.1 < p.2 then w' p.1 else 0) hpair_int
    have hRHS : ∫ t in Ioo c d, (∫ s in Ioo c d, if s < t then w' s else 0) ∂μF =
        (∫ t in Ioo c d, w t ∂μF) - w c * (Function.leftLim F d - F c) := by
      have hcongr : ∀ t ∈ Ioo c d,
          (∫ s in Ioo c d, if s < t then w' s else 0) = w t - w c := fun t ht ↦ by
        have hsub : Ioo c d ∩ Iio t = Ioo c t := by
          ext s; simp only [mem_inter_iff, mem_Ioo, mem_Iio]; constructor
          · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans ht.2⟩, h2⟩
        have hind : (fun s ↦ if s < t then w' s else 0) = (Iio t).indicator w' := by
          ext s; simp [indicator, mem_Iio]
        rw [hind, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
          inter_comm, hsub, hw_ftc t (Ioo_subset_Icc_self ht)]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
        integral_sub hw_int_μF (integrable_const _)]
      simp only [integral_const, MeasurableSet.univ, Measure.restrict_apply, univ_inter,
        smul_eq_mul, Measure.real, μF, StieltjesFunction.measure_Ioo]
      rw [ENNReal.toReal_ofReal (sub_nonneg.2 (F.mono.le_leftLim hlt))]
      ring
    have hLHS : ∫ s in Ioo c d, (∫ t in Ioo c d, if s < t then w' s else 0 ∂μF) =
        (w d - w c) * Function.leftLim F d - ∫ s in Ioo c d, w' s * h s := by
      have hcongr : ∀ s ∈ Ioo c d,
          (∫ t in Ioo c d, if s < t then w' s else 0 ∂μF) =
            w' s * Function.leftLim F d - w' s * F s := fun s hs ↦ by
        have hsub : Ioo c d ∩ Ioi s = Ioo s d := by
          ext t; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]; constructor
          · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨hs.1.trans h1, h2⟩, h1⟩
        have hind : (fun t ↦ if s < t then w' s else 0) = (Ioi s).indicator (fun _ ↦ w' s) := by
          ext t; simp [indicator, mem_Ioi]
        rw [hind, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
          inter_comm, hsub, integral_const, smul_eq_mul, Measure.real,
          Measure.restrict_apply MeasurableSet.univ, univ_inter,
          show μF (Ioo s d) = ENNReal.ofReal (Function.leftLim F d - F s) from
            StieltjesFunction.measure_Ioo F,
          ENNReal.toReal_ofReal (sub_nonneg.2 (F.mono.le_leftLim hs.2))]
        ring
      have hFs_ae : (fun s ↦ w' s * F s) =ᵐ[volume.restrict (Ioo c d)] (fun s ↦ w' s * h s) := by
        filter_upwards
          [ae_restrict_of_ae (hhClamp_mono.countable_not_continuousAt.ae_notMem volume),
            ae_restrict_mem measurableSet_Ioo] with s hs_cont hsIoo
        have hFs : F s = hClamp s := by
          rw [Classical.not_not] at hs_cont
          exact hs_cont.continuousWithinAt.rightLim_eq
        rw [hFs, hhClamp_eq (Ioo_subset_Icc_self hsIoo)]
      have hw'F_int : IntegrableOn (fun s ↦ w' s * F s) (Ioo c d) := by
        have h := hw'_int.bdd_mul (F.mono.measurable.aestronglyMeasurable)
          (.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact hF_bdd s)
        exact h.congr (.of_forall fun s ↦ mul_comm _ _)
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
        integral_sub (hw'_int.mul_const _) hw'F_int, integral_mul_const,
        integral_congr_ae hFs_ae]
      have htot := hw_ftc d (right_mem_Icc.2 hcd)
      rw [show w d - w c = ∫ s in Ioo c d, w' s by linarith]
    rw [integral_prod _ hpair_int] at hswap
    rw [hLHS, hRHS] at hswap
    linarith
  have hFd : Function.leftLim F d ≤ h d := by
    have hle : ∀ s < d, F s ≤ h d := fun s _ ↦
      le_of_tendsto (hhClamp_mono.tendsto_rightLim s)
        (.of_forall fun r ↦ hh ⟨le_max_left _ _, max_le hcd (min_le_left _ _)⟩
          (right_mem_Icc.2 hcd) (max_le hcd (min_le_left _ _)))
    exact le_of_tendsto (F.mono.tendsto_leftLim d)
      (eventually_nhdsWithin_of_forall fun s hs ↦ hle s (mem_Iio.mp hs))
  have hFc : h c ≤ F c := (hhClamp_eq (left_mem_Icc.2 hcd)) ▸ hhClamp_mono.le_rightLim le_rfl
  have hw_int_s : IntegrableOn w (Ioo c d) (μF.singularPart volume) :=
    hw_int_μF.mono_measure (Measure.singularPart_le μF volume)
  have hw_int_ac : IntegrableOn w (Ioo c d) (volume.withDensity (μF.rnDeriv volume)) :=
    hw_int_μF.mono_measure (Measure.withDensity_rnDeriv_le μF volume)
  have hw_deriv_int : IntegrableOn (fun t ↦ w t * deriv h t) (Ioo c d) := by
    have h1 : Integrable (fun t ↦ (μF.rnDeriv volume t).toReal * w t)
        (volume.restrict (Ioo c d)) := by
      have hwd : (volume.withDensity (μF.rnDeriv volume)).restrict (Ioo c d) =
          (volume.restrict (Ioo c d)).withDensity (μF.rnDeriv volume) :=
        restrict_withDensity measurableSet_Ioo _
      rw [IntegrableOn, hwd, integrable_withDensity_iff_integrable_smul₀'
        (Measure.measurable_rnDeriv _ _).aemeasurable
        (ae_restrict_of_ae hrn_lt_top)] at hw_int_ac
      simpa only [smul_eq_mul] using hw_int_ac
    refine h1.congr ?_
    filter_upwards [hderiv_ae] with t ht
    rw [ht, mul_comm]
  have hdecomp_int : ∫ t in Ioo c d, w t ∂μF =
      (∫ t in Ioo c d, w t ∂(μF.singularPart volume)) + ∫ t in Ioo c d, w t * deriv h t := by
    have hadd : μF.restrict (Ioo c d) =
        (μF.singularPart volume).restrict (Ioo c d) +
        (volume.withDensity (μF.rnDeriv volume)).restrict (Ioo c d) := by
      conv_lhs => rw [hleb]
      exact Measure.restrict_add _ _ _
    rw [hadd, integral_add_measure hw_int_s hw_int_ac]
    congr 1
    rw [restrict_withDensity measurableSet_Ioo,
      integral_withDensity_eq_integral_toReal_smul₀
        (Measure.measurable_rnDeriv _ _).aemeasurable (ae_restrict_of_ae hrn_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [hderiv_ae] with t ht
    rw [ht, smul_eq_mul, mul_comm]
  have hs_nonneg : 0 ≤ ∫ t in Ioo c d, w t ∂(μF.singularPart volume) :=
    setIntegral_nonneg measurableSet_Ioo fun t ht ↦ hw_nonneg t (Ioo_subset_Icc_self ht)
  have hineq : ∫ t in Ioo c d, w t * deriv h t ≤
      w d * h d - w c * h c - ∫ t in Ioo c d, w' t * h t := by
    have hbd1 : w d * Function.leftLim F d ≤ w d * h d :=
      mul_le_mul_of_nonneg_left hFd (hw_nonneg d (right_mem_Icc.2 hcd))
    have hbd2 : w c * h c ≤ w c * F c :=
      mul_le_mul_of_nonneg_left hFc (hw_nonneg c (left_mem_Icc.2 hcd))
    linarith
  refine ⟨hw_deriv_int, hineq, fun heq hw_pos ↦ ?_⟩
  have hs_zero : ∫ t in Ioo c d, w t ∂(μF.singularPart volume) = 0 := by
    have hbd1 : w d * Function.leftLim F d ≤ w d * h d :=
      mul_le_mul_of_nonneg_left hFd (hw_nonneg d (right_mem_Icc.2 hcd))
    have hbd2 : w c * h c ≤ w c * F c :=
      mul_le_mul_of_nonneg_left hFc (hw_nonneg c (left_mem_Icc.2 hcd))
    linarith
  have hw_ae_zero : w =ᵐ[(μF.singularPart volume).restrict (Ioo c d)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ hw_nonneg t (Ioo_subset_Icc_self ht))
      hw_int_s).mp hs_zero
  have hsing_zero : μF.singularPart volume (Ioo c d) = 0 := by
    have hsub : Ioo c d ⊆ {t | w t ≠ 0} := fun t ht ↦ (hw_pos t ht).ne'
    have h0 : ((μF.singularPart volume).restrict (Ioo c d)) {t | w t ≠ 0} = 0 := by
      have h := ae_iff.mp hw_ae_zero
      simpa only [Pi.zero_apply] using h
    have hle : ((μF.singularPart volume).restrict (Ioo c d)) (Ioo c d) ≤
        ((μF.singularPart volume).restrict (Ioo c d)) {t | w t ≠ 0} :=
      measure_mono hsub
    rw [Measure.restrict_apply_self, h0] at hle
    exact le_antisymm hle zero_le
  have hμF_eq_wd : μF.restrict (Ioo c d) =
      (volume.restrict (Ioo c d)).withDensity (μF.rnDeriv volume) := by
    conv_lhs => rw [hleb]
    rw [Measure.restrict_add, Measure.restrict_eq_zero.mpr hsing_zero, zero_add,
      restrict_withDensity measurableSet_Ioo]
  have hderiv_int : IntegrableOn (deriv h) (Ioo c d) := by
    have hrn_int : Integrable (fun t ↦ (μF.rnDeriv volume t).toReal)
        (volume.restrict (Ioo c d)) := by
      refine ⟨(Measure.measurable_rnDeriv _ _).ennreal_toReal.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      calc ∫⁻ t in Ioo c d, ‖(μF.rnDeriv volume t).toReal‖ₑ
          = ∫⁻ t in Ioo c d, μF.rnDeriv volume t := by
            refine lintegral_congr_ae ?_
            filter_upwards [ae_restrict_of_ae hrn_lt_top] with t ht
            rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ht.ne]
        _ ≤ μF (Ioo c d) := by
            rw [← withDensity_apply _ measurableSet_Ioo]
            exact Measure.withDensity_rnDeriv_le μF volume (Ioo c d)
        _ < ∞ := measure_lt_top _ _
    exact hrn_int.congr (hderiv_ae.mono fun _ h ↦ h.symm)
  set t₀ : ℝ := (c + d) / 2
  have ht₀ : t₀ ∈ Ioo c d :=
    ⟨by change c < (c + d) / 2; linarith, by change (c + d) / 2 < d; linarith⟩
  have hF_prim : ∀ t ∈ Ioo c d, F t = F t₀ + ∫ s in t₀..t, deriv h s := by
    have hIoc : ∀ a b, c < a → a ≤ b → b < d → F b - F a = ∫ s in a..b, deriv h s := by
      intro a b hca hab hbd
      have hsub : Ioc a b ⊆ Ioo c d := fun s hs ↦ ⟨hca.trans hs.1, hs.2.trans_lt hbd⟩
      have hmeas_eq : μF (Ioc a b) = ∫⁻ s in Ioc a b, μF.rnDeriv volume s := by
        have h := congrArg (fun m : Measure ℝ ↦ m (Ioc a b)) hμF_eq_wd
        rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr hsub,
          withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_left.mpr hsub] at h
        exact h
      rw [show μF (Ioc a b) = ENNReal.ofReal (F b - F a) from StieltjesFunction.measure_Ioc F a b]
        at hmeas_eq
      have hint_sub : IntegrableOn (deriv h) (Ioc a b) := hderiv_int.mono_set hsub
      have hderiv_nonneg : ∀ᵐ s ∂volume.restrict (Ioc a b), 0 ≤ deriv h s := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hderiv_ae] with s hs
        rw [hs]; exact ENNReal.toReal_nonneg
      have hlint_eq : ∫⁻ s in Ioc a b, μF.rnDeriv volume s =
          ∫⁻ s in Ioc a b, ENNReal.ofReal (deriv h s) := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hderiv_ae,
          ae_restrict_of_ae hrn_lt_top] with s hs htop
        rw [hs, ENNReal.ofReal_toReal htop.ne]
      rw [intervalIntegral.integral_of_le hab,
        ← ENNReal.toReal_ofReal (sub_nonneg.2 (F.mono hab)), hmeas_eq, hlint_eq,
        ← integral_eq_lintegral_of_nonneg_ae hderiv_nonneg hint_sub.aestronglyMeasurable]
    intro t ht
    rcases le_total t₀ t with hle | hle
    · have := hIoc t₀ t ht₀.1 hle ht.2; linarith
    · have := hIoc t t₀ ht.1 hle ht₀.2
      rw [intervalIntegral.integral_symm]; linarith
  have hh_ae_F : h =ᵐ[volume.restrict (Ioo c d)] (fun t ↦ F t₀ + ∫ s in t₀..t, deriv h s) := by
    filter_upwards [ae_restrict_of_ae (hhClamp_mono.countable_not_continuousAt.ae_notMem volume),
      ae_restrict_mem measurableSet_Ioo] with t ht_cont htIoo
    rw [Classical.not_not] at ht_cont
    have h1 : F t = hClamp t := ht_cont.continuousWithinAt.rightLim_eq
    rw [← hhClamp_eq (Ioo_subset_Icc_self htIoo), ← h1, hF_prim t htIoo]
  exact (hasWeakLineDerivOn_Ioo_iff_exists_ae_eq_add_intervalIntegral
    hderiv_int.locallyIntegrableOn ht₀).mpr ⟨F t₀, hh_ae_F⟩

/-- **One-dimensional monotone integration by parts on an open convex set (interval) `I ⊆ ℝ`**,
possibly unbounded. If `w : ℝ → ℝ` has `HasWeakLineDerivOn volume ⊤ w w' 1`, `w' ∈ L¹(ℝ)`,
`w` is continuous with `w ≥ 0`, `w = 0` outside `I`, `w(t) → 0` as `t → ±∞`, `h` is monotone
on `I`, and `w' * h` is integrable on `I`, then:
1. `w * deriv h` is integrable on `I` and
   `∫ t in I, w t * deriv h t ≤ - ∫ t in I, w' t * h t`.
2. If equality holds and `w > 0` everywhere on `I`, then `h` has weak derivative `deriv h` on
   `I`. -/
theorem monotoneOn_ibp_open_convex
    {I : Set ℝ} (hIopen : IsOpen I) (hIconv : Convex ℝ I)
    {h w w' : ℝ → ℝ} (hh : MonotoneOn h I)
    (hw_weak : HasWeakLineDerivOn volume ⊤ w w' 1)
    (hw'_int : Integrable w')
    (hw_cont : Continuous w)
    (hw_nonneg : ∀ t, 0 ≤ w t)
    (hw_zero : ∀ t, t ∉ I → w t = 0)
    (hw_lim_top : Tendsto w atTop (𝓝 0))
    (hw_lim_bot : Tendsto w atBot (𝓝 0))
    (hw'h_int : IntegrableOn (fun t ↦ w' t * h t) I) :
    IntegrableOn (fun t ↦ w t * deriv h t) I ∧
    (∫ t in I, w t * deriv h t) ≤ -(∫ t in I, w' t * h t) ∧
    ((∫ t in I, w t * deriv h t = -(∫ t in I, w' t * h t)) →
      (∀ t ∈ I, 0 < w t) →
      HasWeakLineDerivOn volume ⟨I, hIopen⟩ h (deriv h) 1) := by
  by_cases hIne : I.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hIne
    have hI_ord : I.OrdConnected := hIconv.ordConnected
    have hlt_sup : ∀ t ∈ I, BddAbove I → t < sSup I := fun t ht hbdd ↦ by
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hIopen t ht
      have hmem : t + ε / 2 ∈ I := hball (by
        rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith)
      exact lt_of_lt_of_le (by linarith) (le_csSup hbdd hmem)
    have hinf_lt : ∀ t ∈ I, BddBelow I → sInf I < t := fun t ht hbdd ↦ by
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hIopen t ht
      have hmem : t - ε / 2 ∈ I := hball (by
        rw [mem_ball, Real.dist_eq, show t - ε / 2 - t = -(ε / 2) by ring, abs_neg,
          abs_of_pos (half_pos hε)]
        linarith)
      exact lt_of_le_of_lt (csInf_le hbdd hmem) (by linarith)
    have hex_right : ∃ b : ℕ → ℝ, Monotone b ∧ (∀ k, t₀ ≤ b k ∧ b k ∈ I) ∧
        ∀ t ∈ I, t₀ ≤ t → ∃ k, t < b k := by
      by_cases hbdd : BddAbove I
      · set β := sSup I
        have ht₀β : t₀ < β := hlt_sup t₀ ht₀ hbdd
        refine ⟨fun k ↦ β - (β - t₀) / ((k : ℝ) + 2), ?_, ?_, ?_⟩
        · intro m n hmn
          have h1 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
          have h2 : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
          have h3 : (β - t₀) / ((n : ℝ) + 2) ≤ (β - t₀) / ((m : ℝ) + 2) :=
            div_le_div_of_nonneg_left (by linarith) h1 h2
          linarith
        · intro k
          have hlt : β - (β - t₀) / ((k : ℝ) + 2) < β := by
            have : 0 < (β - t₀) / ((k : ℝ) + 2) := div_pos (by linarith) (by positivity)
            linarith
          have hge : t₀ ≤ β - (β - t₀) / ((k : ℝ) + 2) := by
            have : (β - t₀) / ((k : ℝ) + 2) ≤ β - t₀ :=
              div_le_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) k])
            linarith
          obtain ⟨s, hsI, hsgt⟩ := exists_lt_of_lt_csSup ⟨t₀, ht₀⟩ hlt
          exact ⟨hge, hI_ord.out ht₀ hsI ⟨hge, hsgt.le⟩⟩
        · intro t htI _
          have htlt : t < β := hlt_sup t htI hbdd
          obtain ⟨k, hk⟩ := exists_nat_gt ((β - t₀) / (β - t))
          refine ⟨k, ?_⟩
          have hpos : 0 < β - t := by linarith
          have h1 : (β - t₀) / (β - t) < (k : ℝ) + 2 := by linarith
          have h2 : β - t₀ < ((k : ℝ) + 2) * (β - t) := (div_lt_iff₀ hpos).mp h1
          have h3 : (β - t₀) / ((k : ℝ) + 2) < β - t :=
            (div_lt_iff₀ (by positivity)).mpr (by linarith)
          linarith
      · have hIci : Ici t₀ ⊆ I := fun t ht ↦ by
          have : ∃ s ∈ I, t < s := by
            by_contra h; push Not at h; exact hbdd ⟨t, fun s hs ↦ h s hs⟩
          obtain ⟨s, hsI, hts⟩ := this
          exact hI_ord.out ht₀ hsI ⟨ht, hts.le⟩
        refine ⟨fun k ↦ t₀ + (k : ℝ) + 1, ?_, fun k ↦
          ⟨by linarith [Nat.cast_nonneg (α := ℝ) k],
            hIci (mem_Ici.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k]))⟩, fun t _ _ ↦ ?_⟩
        · intro m n hmn; have : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn; linarith
        · obtain ⟨k, hk⟩ := exists_nat_gt (t - t₀)
          exact ⟨k, by linarith⟩
    have hex_left : ∃ a : ℕ → ℝ, Antitone a ∧ (∀ k, a k ≤ t₀ ∧ a k ∈ I) ∧
        ∀ t ∈ I, t ≤ t₀ → ∃ k, a k < t := by
      by_cases hbdd : BddBelow I
      · set α := sInf I
        have hαt₀ : α < t₀ := hinf_lt t₀ ht₀ hbdd
        refine ⟨fun k ↦ α + (t₀ - α) / ((k : ℝ) + 2), ?_, ?_, ?_⟩
        · intro m n hmn
          have h1 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
          have h2 : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
          have h3 : (t₀ - α) / ((n : ℝ) + 2) ≤ (t₀ - α) / ((m : ℝ) + 2) :=
            div_le_div_of_nonneg_left (by linarith) h1 h2
          linarith
        · intro k
          have hgt : α < α + (t₀ - α) / ((k : ℝ) + 2) := by
            have : 0 < (t₀ - α) / ((k : ℝ) + 2) := div_pos (by linarith) (by positivity)
            linarith
          have hle : α + (t₀ - α) / ((k : ℝ) + 2) ≤ t₀ := by
            have : (t₀ - α) / ((k : ℝ) + 2) ≤ t₀ - α :=
              div_le_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) k])
            linarith
          obtain ⟨s, hsI, hslt⟩ := exists_lt_of_csInf_lt ⟨t₀, ht₀⟩ hgt
          exact ⟨hle, hI_ord.out hsI ht₀ ⟨hslt.le, hle⟩⟩
        · intro t htI _
          have hαt : α < t := hinf_lt t htI hbdd
          obtain ⟨k, hk⟩ := exists_nat_gt ((t₀ - α) / (t - α))
          refine ⟨k, ?_⟩
          have hpos : 0 < t - α := by linarith
          have h1 : (t₀ - α) / (t - α) < (k : ℝ) + 2 := by linarith
          have h2 : t₀ - α < ((k : ℝ) + 2) * (t - α) := (div_lt_iff₀ hpos).mp h1
          have h3 : (t₀ - α) / ((k : ℝ) + 2) < t - α :=
            (div_lt_iff₀ (by positivity)).mpr (by linarith)
          linarith
      · have hIic : Iic t₀ ⊆ I := fun t ht ↦ by
          have : ∃ s ∈ I, s < t := by
            by_contra h; push Not at h; exact hbdd ⟨t, fun s hs ↦ h s hs⟩
          obtain ⟨s, hsI, hst⟩ := this
          exact hI_ord.out hsI ht₀ ⟨hst.le, ht⟩
        refine ⟨fun k ↦ t₀ - (k : ℝ) - 1, ?_, fun k ↦
          ⟨by linarith [Nat.cast_nonneg (α := ℝ) k],
            hIic (mem_Iic.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k]))⟩, fun t _ _ ↦ ?_⟩
        · intro m n hmn; have : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn; linarith
        · obtain ⟨k, hk⟩ := exists_nat_gt (t₀ - t)
          exact ⟨k, by linarith⟩
    obtain ⟨b, hb_mono, hb_mem, hb_ex⟩ := hex_right
    obtain ⟨a, ha_anti, ha_mem, ha_ex⟩ := hex_left
    have hIcc_sub : ∀ k, Icc (a k) (b k) ⊆ I := fun k ↦
      hI_ord.out (ha_mem k).2 (hb_mem k).2
    have hIoo_sub : ∀ k, Ioo (a k) (b k) ⊆ I := fun k ↦ Ioo_subset_Icc_self.trans (hIcc_sub k)
    have hmono_sets : Monotone (fun k ↦ Ioo (a k) (b k)) := fun m n hmn t ht ↦
      ⟨lt_of_le_of_lt (ha_anti hmn) ht.1, lt_of_lt_of_le ht.2 (hb_mono hmn)⟩
    have hIoo_union : ⋃ k, Ioo (a k) (b k) = I := by
      ext t
      simp only [mem_iUnion, mem_Ioo]
      constructor
      · rintro ⟨k, h1, h2⟩; exact hIoo_sub k ⟨h1, h2⟩
      · intro ht
        rcases le_total t t₀ with hle | hle
        · obtain ⟨k₁, hk₁⟩ := ha_ex t ht hle
          obtain ⟨k₂, hk₂⟩ := hb_ex t₀ ht₀ le_rfl
          refine ⟨max k₁ k₂, lt_of_le_of_lt (ha_anti (le_max_left _ _)) hk₁,
            lt_of_le_of_lt hle (lt_of_lt_of_le hk₂ (hb_mono (le_max_right _ _)))⟩
        · obtain ⟨k₁, hk₁⟩ := ha_ex t₀ ht₀ le_rfl
          obtain ⟨k₂, hk₂⟩ := hb_ex t ht hle
          refine ⟨max k₁ k₂, lt_of_le_of_lt (ha_anti (le_max_left _ _)) (lt_of_lt_of_le hk₁ hle),
            lt_of_lt_of_le hk₂ (hb_mono (le_max_right _ _))⟩
    have hw_right_ftc : ∀ s ∈ I, w s = -∫ r in Ioi s, w' r := fun s _ ↦ by
      have h1 : ∀ R : ℝ, s ≤ R → w R - w s = ∫ r in Ioo s R, w' r := fun R hR ↦ by
        have h := (hw_weak.mono (Ω' := ⟨Ioo s R, isOpen_Ioo⟩) le_top).integral_eq_sub
          hw'_int.integrableOn hw_cont.continuousOn EventuallyEq.rfl
          (left_mem_Icc.2 hR) (right_mem_Icc.2 hR)
        rw [intervalIntegral.integral_of_le hR, integral_Ioc_eq_integral_Ioo] at h
        exact h.symm
      have hlim_int : Tendsto (fun R : ℝ ↦ ∫ r in Ioo s R, w' r) atTop
          (𝓝 (∫ r in Ioi s, w' r)) := by
        have h2 := intervalIntegral_tendsto_integral_Ioi s hw'_int.integrableOn tendsto_id
        refine h2.congr' ?_
        filter_upwards [eventually_ge_atTop s] with R hR
        dsimp only [id_eq]
        rw [intervalIntegral.integral_of_le hR, integral_Ioc_eq_integral_Ioo]
      have hlim_sub : Tendsto (fun R : ℝ ↦ w R - w s) atTop (𝓝 (0 - w s)) :=
        hw_lim_top.sub tendsto_const_nhds
      have heq := tendsto_nhds_unique hlim_sub (hlim_int.congr'
        (eventually_ge_atTop s |>.mono fun R hR ↦ (h1 R hR).symm))
      linarith
    have hw_left_ftc : ∀ s ∈ I, w s = ∫ r in Iio s, w' r := fun s _ ↦ by
      have h1 : ∀ R : ℝ, R ≤ s → w s - w R = ∫ r in Ioo R s, w' r := fun R hR ↦ by
        have h := (hw_weak.mono (Ω' := ⟨Ioo R s, isOpen_Ioo⟩) le_top).integral_eq_sub
          hw'_int.integrableOn hw_cont.continuousOn EventuallyEq.rfl
          (left_mem_Icc.2 hR) (right_mem_Icc.2 hR)
        rw [intervalIntegral.integral_of_le hR, integral_Ioc_eq_integral_Ioo] at h
        exact h.symm
      have hlim_int : Tendsto (fun R : ℝ ↦ ∫ r in Ioo R s, w' r) atBot
          (𝓝 (∫ r in Iio s, w' r)) := by
        have h2 := intervalIntegral_tendsto_integral_Iic s hw'_int.integrableOn tendsto_id
        rw [integral_Iic_eq_integral_Iio] at h2
        refine h2.congr' ?_
        filter_upwards [eventually_le_atBot s] with R hR
        dsimp only [id_eq]
        rw [intervalIntegral.integral_of_le hR, integral_Ioc_eq_integral_Ioo]
      have hlim_sub : Tendsto (fun R : ℝ ↦ w s - w R) atBot (𝓝 (w s - 0)) :=
        tendsto_const_nhds.sub hw_lim_bot
      have heq := tendsto_nhds_unique hlim_sub (hlim_int.congr'
        (eventually_le_atBot s |>.mono fun R hR ↦ (h1 R hR).symm))
      linarith
    have hw_bound_right : ∀ k, w (b k) ≤ ∫ r in I ∩ Ioi (b k), |w' r| := fun k ↦ by
      by_cases hbdd : BddAbove I
      · set β := sSup I
        have hbβ : b k < β := hlt_sup (b k) (hb_mem k).2 hbdd
        have hβ_notMem : β ∉ I := fun hβI ↦ lt_irrefl β (hlt_sup β hβI hbdd)
        have hI_eq : I ∩ Ioi (b k) = Ioo (b k) β := by
          ext r; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]; constructor
          · rintro ⟨hrI, hrb⟩
            refine ⟨hrb, lt_of_le_of_ne (le_csSup hbdd hrI) (fun h ↦ hβ_notMem (h ▸ hrI))⟩
          · rintro ⟨hrb, hrβ⟩
            obtain ⟨s, hsI, hsgt⟩ := exists_lt_of_lt_csSup ⟨t₀, ht₀⟩ hrβ
            exact ⟨hI_ord.out (hb_mem k).2 hsI ⟨hrb.le, hsgt.le⟩, hrb⟩
        have hftc := (hw_weak.mono (Ω' := ⟨Ioo (b k) β, isOpen_Ioo⟩) le_top).integral_eq_sub
          hw'_int.integrableOn hw_cont.continuousOn EventuallyEq.rfl
          (left_mem_Icc.2 hbβ.le) (right_mem_Icc.2 hbβ.le)
        rw [hw_zero β hβ_notMem, zero_sub, intervalIntegral.integral_of_le hbβ.le,
          integral_Ioc_eq_integral_Ioo] at hftc
        rw [hI_eq, show w (b k) = -(∫ r in Ioo (b k) β, w' r) by linarith]
        exact (neg_le_abs _).trans abs_integral_le_integral_abs
      · have hI_eq : I ∩ Ioi (b k) = Ioi (b k) := inter_eq_right.mpr fun r hr ↦ by
          have : ∃ s ∈ I, r < s := by
            by_contra h; push Not at h; exact hbdd ⟨r, fun s hs ↦ h s hs⟩
          obtain ⟨s, hsI, hrs⟩ := this
          exact hI_ord.out (hb_mem k).2 hsI ⟨(mem_Ioi.mp hr).le, hrs.le⟩
        rw [hI_eq, hw_right_ftc (b k) (hb_mem k).2]
        exact (neg_le_abs _).trans abs_integral_le_integral_abs
    have hw_bound_left : ∀ k, w (a k) ≤ ∫ r in I ∩ Iio (a k), |w' r| := fun k ↦ by
      by_cases hbdd : BddBelow I
      · set α := sInf I
        have hαa : α < a k := hinf_lt (a k) (ha_mem k).2 hbdd
        have hα_notMem : α ∉ I := fun hαI ↦ lt_irrefl α (hinf_lt α hαI hbdd)
        have hI_eq : I ∩ Iio (a k) = Ioo α (a k) := by
          ext r; simp only [mem_inter_iff, mem_Iio, mem_Ioo]; constructor
          · rintro ⟨hrI, hra⟩
            refine ⟨lt_of_le_of_ne (csInf_le hbdd hrI) (fun h ↦ hα_notMem (h.symm ▸ hrI)), hra⟩
          · rintro ⟨hαr, hra⟩
            obtain ⟨s, hsI, hslt⟩ := exists_lt_of_csInf_lt ⟨t₀, ht₀⟩ hαr
            exact ⟨hI_ord.out hsI (ha_mem k).2 ⟨hslt.le, hra.le⟩, hra⟩
        have hftc := (hw_weak.mono (Ω' := ⟨Ioo α (a k), isOpen_Ioo⟩) le_top).integral_eq_sub
          hw'_int.integrableOn hw_cont.continuousOn EventuallyEq.rfl
          (left_mem_Icc.2 hαa.le) (right_mem_Icc.2 hαa.le)
        rw [hw_zero α hα_notMem, sub_zero, intervalIntegral.integral_of_le hαa.le,
          integral_Ioc_eq_integral_Ioo] at hftc
        rw [hI_eq, ← hftc]
        exact (le_abs_self _).trans abs_integral_le_integral_abs
      · have hI_eq : I ∩ Iio (a k) = Iio (a k) := inter_eq_right.mpr fun r hr ↦ by
          have : ∃ s ∈ I, s < r := by
            by_contra h; push Not at h; exact hbdd ⟨r, fun s hs ↦ h s hs⟩
          obtain ⟨s, hsI, hsr⟩ := this
          exact hI_ord.out hsI (ha_mem k).2 ⟨hsr.le, (mem_Iio.mp hr).le⟩
        rw [hI_eq, hw_left_ftc (a k) (ha_mem k).2]
        exact (le_abs_self _).trans abs_integral_le_integral_abs
    have hbd_right_lim : ∀ ε > 0, ∀ᶠ k in atTop, w (b k) * h (b k) ≤ ε := by
      intro ε hε
      by_cases hpos : ∃ s ∈ I, 0 < h s
      · obtain ⟨s, hsI, hspos⟩ := hpos
        obtain ⟨K, hK⟩ : ∃ K, s < b K := by
          rcases le_total t₀ s with hle | hle
          · exact hb_ex s hsI hle
          · obtain ⟨K, hK⟩ := hb_ex t₀ ht₀ le_rfl
            exact ⟨K, lt_of_le_of_lt hle hK⟩
        have htend : Tendsto (fun k ↦ ∫ r in I ∩ Ioi (b k), |w' r * h r|) atTop (𝓝 0) := by
          have hrew : ∀ k, (∫ r in I ∩ Ioi (b k), |w' r * h r|) =
              ∫ r in I, (Ioi (b k)).indicator (fun r ↦ |w' r * h r|) r := fun k ↦ by
            rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
              inter_comm]
          simp_rw [hrew]
          have h0 : (0 : ℝ) = ∫ r in I, (0 : ℝ) := by simp
          rw [h0]
          refine tendsto_integral_of_dominated_convergence (fun r ↦ |w' r * h r|)
            (fun k ↦ hw'h_int.norm.aestronglyMeasurable.indicator measurableSet_Ioi)
            hw'h_int.norm (fun k ↦ .of_forall fun r ↦ ?_) ?_
          · by_cases hr : r ∈ Ioi (b k)
            · simp [indicator_of_mem hr]
            · rw [indicator_of_notMem hr, norm_zero]; exact abs_nonneg _
          · filter_upwards [ae_restrict_mem hIopen.measurableSet] with r hrI
            obtain ⟨N, hN⟩ : ∃ N, r < b N := by
              rcases le_total t₀ r with hle | hle
              · exact hb_ex r hrI hle
              · obtain ⟨N, hN⟩ := hb_ex t₀ ht₀ le_rfl
                exact ⟨N, lt_of_le_of_lt hle hN⟩
            refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
            have hrb : ¬ b k < r := not_lt.mpr (hN.le.trans (hb_mono hk))
            simp [indicator_of_notMem (show r ∉ Ioi (b k) from hrb)]
        filter_upwards [eventually_ge_atTop K,
          htend.eventually (gt_mem_nhds hε)] with k hk hsmall
        have hbk_pos : 0 < h (b k) := lt_of_lt_of_le hspos
          (hh hsI (hb_mem k).2 (hK.le.trans (hb_mono hk)))
        have hmul_le : w (b k) * h (b k) ≤ ∫ r in I ∩ Ioi (b k), |w' r * h r| := by
          calc w (b k) * h (b k)
              ≤ (∫ r in I ∩ Ioi (b k), |w' r|) * h (b k) :=
                mul_le_mul_of_nonneg_right (hw_bound_right k) hbk_pos.le
            _ = ∫ r in I ∩ Ioi (b k), |w' r| * h (b k) := (integral_mul_const _ _).symm
            _ ≤ ∫ r in I ∩ Ioi (b k), |w' r * h r| := by
                refine setIntegral_mono_on ((hw'_int.norm.integrableOn).mul_const _)
                  ((hw'h_int.mono_set inter_subset_left).norm)
                  (hIopen.measurableSet.inter measurableSet_Ioi) fun r ⟨hrI, hrb⟩ ↦ ?_
                rw [abs_mul, abs_of_pos
                  (lt_of_lt_of_le hbk_pos (hh (hb_mem k).2 hrI (mem_Ioi.mp hrb).le))]
                exact mul_le_mul_of_nonneg_left
                  (hh (hb_mem k).2 hrI (mem_Ioi.mp hrb).le) (abs_nonneg _)
        linarith
      · push Not at hpos
        exact Eventually.of_forall fun k ↦
          (mul_nonpos_of_nonneg_of_nonpos (hw_nonneg _) (hpos _ (hb_mem k).2)).trans hε.le
    have hbd_left_lim : ∀ ε > 0, ∀ᶠ k in atTop, -(w (a k) * h (a k)) ≤ ε := by
      intro ε hε
      by_cases hneg : ∃ s ∈ I, h s < 0
      · obtain ⟨s, hsI, hsneg⟩ := hneg
        obtain ⟨K, hK⟩ : ∃ K, a K < s := by
          rcases le_total s t₀ with hle | hle
          · exact ha_ex s hsI hle
          · obtain ⟨K, hK⟩ := ha_ex t₀ ht₀ le_rfl
            exact ⟨K, lt_of_lt_of_le hK hle⟩
        have htend : Tendsto (fun k ↦ ∫ r in I ∩ Iio (a k), |w' r * h r|) atTop (𝓝 0) := by
          have hrew : ∀ k, (∫ r in I ∩ Iio (a k), |w' r * h r|) =
              ∫ r in I, (Iio (a k)).indicator (fun r ↦ |w' r * h r|) r := fun k ↦ by
            rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
              inter_comm]
          simp_rw [hrew]
          have h0 : (0 : ℝ) = ∫ r in I, (0 : ℝ) := by simp
          rw [h0]
          refine tendsto_integral_of_dominated_convergence (fun r ↦ |w' r * h r|)
            (fun k ↦ hw'h_int.norm.aestronglyMeasurable.indicator measurableSet_Iio)
            hw'h_int.norm (fun k ↦ .of_forall fun r ↦ ?_) ?_
          · by_cases hr : r ∈ Iio (a k)
            · simp [indicator_of_mem hr]
            · rw [indicator_of_notMem hr, norm_zero]; exact abs_nonneg _
          · filter_upwards [ae_restrict_mem hIopen.measurableSet] with r hrI
            obtain ⟨N, hN⟩ : ∃ N, a N < r := by
              rcases le_total r t₀ with hle | hle
              · exact ha_ex r hrI hle
              · obtain ⟨N, hN⟩ := ha_ex t₀ ht₀ le_rfl
                exact ⟨N, lt_of_lt_of_le hN hle⟩
            refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
            have hra : ¬ r < a k := not_lt.mpr ((ha_anti hk).trans hN.le)
            simp [indicator_of_notMem (show r ∉ Iio (a k) from hra)]
        filter_upwards [eventually_ge_atTop K,
          htend.eventually (gt_mem_nhds hε)] with k hk hsmall
        have hak_neg : h (a k) < 0 := lt_of_le_of_lt
          (hh (ha_mem k).2 hsI ((ha_anti hk).trans hK.le)) hsneg
        have hmul_le : -(w (a k) * h (a k)) ≤ ∫ r in I ∩ Iio (a k), |w' r * h r| := by
          have hpos_neg : 0 < -h (a k) := neg_pos.mpr hak_neg
          calc -(w (a k) * h (a k)) = w (a k) * (-h (a k)) := by ring
            _ ≤ (∫ r in I ∩ Iio (a k), |w' r|) * (-h (a k)) :=
                mul_le_mul_of_nonneg_right (hw_bound_left k) hpos_neg.le
            _ = ∫ r in I ∩ Iio (a k), |w' r| * (-h (a k)) := (integral_mul_const _ _).symm
            _ ≤ ∫ r in I ∩ Iio (a k), |w' r * h r| := by
                refine setIntegral_mono_on ((hw'_int.norm.integrableOn).mul_const _)
                  ((hw'h_int.mono_set inter_subset_left).norm)
                  (hIopen.measurableSet.inter measurableSet_Iio) fun r ⟨hrI, hra⟩ ↦ ?_
                have hhr_le : h r ≤ h (a k) := hh hrI (ha_mem k).2 (mem_Iio.mp hra).le
                rw [abs_mul, abs_of_neg (lt_of_le_of_lt hhr_le hak_neg)]
                exact mul_le_mul_of_nonneg_left (neg_le_neg hhr_le) (abs_nonneg _)
        linarith
      · push Not at hneg
        exact Eventually.of_forall fun k ↦ by
          have : 0 ≤ w (a k) * h (a k) := mul_nonneg (hw_nonneg _) (hneg _ (ha_mem k).2)
          linarith
    have hstep : ∀ k, IntegrableOn (fun t ↦ w t * deriv h t) (Ioo (a k) (b k)) ∧
        (∫ t in Ioo (a k) (b k), w t * deriv h t) ≤
          w (b k) * h (b k) - w (a k) * h (a k) - ∫ t in Ioo (a k) (b k), w' t * h t ∧
        ((∫ t in Ioo (a k) (b k), w t * deriv h t =
            w (b k) * h (b k) - w (a k) * h (a k) - ∫ t in Ioo (a k) (b k), w' t * h t) →
          (∀ t ∈ Ioo (a k) (b k), 0 < w t) →
          HasWeakLineDerivOn volume ⟨Ioo (a k) (b k), isOpen_Ioo⟩ h (deriv h) 1) := fun k ↦
      monotoneOn_ibp_Ioo ((ha_mem k).1.trans (hb_mem k).1) (hh.mono (hIcc_sub k))
        (hw_weak.mono le_top) hw'_int.integrableOn hw_cont.continuousOn (fun t _ ↦ hw_nonneg t)
    have hderiv_nonneg : ∀ᵐ t ∂volume.restrict I, 0 ≤ deriv h t := by
      rw [← hIoo_union, ae_restrict_iUnion_iff]
      intro k
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae_restrict_of_subset (hIoo_sub k)
          (hh.ae_differentiableWithinAt hIopen.measurableSet)] with t htIoo hdiff
      have hdiffAt : DifferentiableAt ℝ h t :=
        hdiff.differentiableAt (hIopen.mem_nhds (hIoo_sub k htIoo))
      exact ge_of_tendsto (hdiffAt.hasDerivAt.tendsto_slope_zero_right.congr'
        (eventually_nhdsWithin_of_forall fun s _ ↦ by
          change s⁻¹ • (h (t + s) - h t) = s⁻¹ * (h (t + s) - h t)
          rw [smul_eq_mul]))
        (by
          filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 htIoo.2)] with δ hδ
          have htδ : t + δ ∈ Ioo (a k) (b k) := ⟨by linarith [htIoo.1, hδ.1], by linarith [hδ.2]⟩
          exact mul_nonneg (inv_nonneg.2 hδ.1.le)
            (sub_nonneg.2 (hh (hIoo_sub k htIoo) (hIoo_sub k htδ) (by linarith [hδ.1]))))
    have hw_deriv_nonneg : ∀ᵐ t ∂volume.restrict I, 0 ≤ w t * deriv h t := by
      filter_upwards [hderiv_nonneg] with t ht using mul_nonneg (hw_nonneg t) ht
    have hRHS_lim : Tendsto (fun k ↦ -(∫ t in Ioo (a k) (b k), w' t * h t)) atTop
        (𝓝 (-(∫ t in I, w' t * h t))) := by
      refine Tendsto.neg ?_
      have hrew : ∀ k, (∫ t in Ioo (a k) (b k), w' t * h t) =
          ∫ t in I, (Ioo (a k) (b k)).indicator (fun t ↦ w' t * h t) t := fun k ↦ by
        rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_left.mpr (hIoo_sub k)]
      simp_rw [hrew]
      refine tendsto_integral_of_dominated_convergence (fun t ↦ |w' t * h t|)
        (fun k ↦ hw'h_int.aestronglyMeasurable.indicator measurableSet_Ioo)
        hw'h_int.norm (fun k ↦ .of_forall fun t ↦ ?_) ?_
      · by_cases ht : t ∈ Ioo (a k) (b k)
        · simp [indicator_of_mem ht]
        · rw [indicator_of_notMem ht, norm_zero]; exact abs_nonneg _
      · filter_upwards [ae_restrict_mem hIopen.measurableSet] with t htI
        rw [← hIoo_union, mem_iUnion] at htI
        obtain ⟨N, hN⟩ := htI
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
        rw [indicator_of_mem (hmono_sets hk hN)]
    have hmeas_I : AEStronglyMeasurable (fun t ↦ w t * deriv h t) (volume.restrict I) := by
      have h1 : ∀ k, AEStronglyMeasurable (fun t ↦ w t * deriv h t)
          (volume.restrict (Ioo (a k) (b k))) := fun k ↦ (hstep k).1.aestronglyMeasurable
      rw [← hIoo_union]
      exact aestronglyMeasurable_iUnion_iff.mpr h1
    have hlint_lim : Tendsto (fun k ↦ ∫⁻ t in Ioo (a k) (b k), ENNReal.ofReal (w t * deriv h t))
        atTop (𝓝 (∫⁻ t in I, ENNReal.ofReal (w t * deriv h t))) := by
      have hrew : ∀ k, (∫⁻ t in Ioo (a k) (b k), ENNReal.ofReal (w t * deriv h t)) =
          ∫⁻ t in I, (Ioo (a k) (b k)).indicator (fun t ↦ ENNReal.ofReal (w t * deriv h t)) t :=
        fun k ↦ by
          rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
            inter_eq_left.mpr (hIoo_sub k)]
      simp_rw [hrew]
      refine lintegral_tendsto_of_tendsto_of_monotone
        (fun k ↦ hmeas_I.aemeasurable.ennreal_ofReal.indicator measurableSet_Ioo)
        (.of_forall fun t m n hmn ↦ ?_) ?_
      · dsimp only
        by_cases hm : t ∈ Ioo (a m) (b m)
        · rw [indicator_of_mem hm, indicator_of_mem (hmono_sets hmn hm)]
        · rw [indicator_of_notMem hm]; exact zero_le
      · filter_upwards [ae_restrict_mem hIopen.measurableSet] with t htI
        rw [← hIoo_union, mem_iUnion] at htI
        obtain ⟨N, hN⟩ := htI
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
        rw [indicator_of_mem (hmono_sets hk hN)]
    have hlint_le : ∫⁻ t in I, ENNReal.ofReal (w t * deriv h t) ≤
        ENNReal.ofReal (-(∫ t in I, w' t * h t)) := by
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hε_pos : (0 : ℝ) < (ε : ℝ) / 3 := by positivity
      have hev : ∀ᶠ k in atTop,
          ∫⁻ t in Ioo (a k) (b k), ENNReal.ofReal (w t * deriv h t) ≤
            ENNReal.ofReal (-(∫ t in I, w' t * h t) + (ε : ℝ)) := by
        filter_upwards [hbd_right_lim ((ε : ℝ) / 3) hε_pos,
          hbd_left_lim ((ε : ℝ) / 3) hε_pos,
          hRHS_lim.eventually (gt_mem_nhds (by linarith :
            -(∫ t in I, w' t * h t) < -(∫ t in I, w' t * h t) + (ε : ℝ) / 3))] with k hr hl hR
        have hstep_k := (hstep k).2.1
        have hnn_k : ∀ᵐ t ∂volume.restrict (Ioo (a k) (b k)), 0 ≤ w t * deriv h t :=
          ae_restrict_of_ae_restrict_of_subset (hIoo_sub k) hw_deriv_nonneg
        rw [← ofReal_integral_eq_lintegral_ofReal (hstep k).1 hnn_k]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      have hlim_le := le_of_tendsto hlint_lim hev
      refine hlim_le.trans ?_
      calc ENNReal.ofReal (-(∫ t in I, w' t * h t) + (ε : ℝ))
          ≤ ENNReal.ofReal (-(∫ t in I, w' t * h t)) + ENNReal.ofReal (ε : ℝ) :=
            ENNReal.ofReal_add_le
        _ = ENNReal.ofReal (-(∫ t in I, w' t * h t)) + ε := by rw [ENNReal.ofReal_coe_nnreal]
    have hwd_int : IntegrableOn (fun t ↦ w t * deriv h t) I := by
      refine ⟨hmeas_I, ?_⟩
      rw [HasFiniteIntegral]
      have hcongr : ∫⁻ t in I, ‖w t * deriv h t‖ₑ =
          ∫⁻ t in I, ENNReal.ofReal (w t * deriv h t) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hw_deriv_nonneg] with t ht
        exact Real.eNorm_eq_ofReal ht
      rw [hcongr]
      exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
    have hineq : ∫ t in I, w t * deriv h t ≤ -(∫ t in I, w' t * h t) := by
      have hnn_int : 0 ≤ ∫ t in I, w t * deriv h t :=
        integral_nonneg_of_ae hw_deriv_nonneg
      rw [← ofReal_integral_eq_lintegral_ofReal hwd_int hw_deriv_nonneg] at hlint_le
      by_contra hlt
      push Not at hlt
      have hpos_lhs : 0 < ∫ t in I, w t * deriv h t := by
        by_contra h0
        push Not at h0
        have heq0 : ∫ t in I, w t * deriv h t = 0 := le_antisymm h0 hnn_int
        have hnonneg_rhs : 0 ≤ -(∫ t in I, w' t * h t) := by
          refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          have hev : ∀ᶠ k in atTop,
              w (b k) * h (b k) ≤ ε / 3 ∧ -(w (a k) * h (a k)) ≤ ε / 3 ∧
              -(∫ t in Ioo (a k) (b k), w' t * h t) < -(∫ t in I, w' t * h t) + ε / 3 := by
            filter_upwards [hbd_right_lim (ε / 3) (by positivity),
              hbd_left_lim (ε / 3) (by positivity),
              hRHS_lim.eventually (gt_mem_nhds (by linarith :
                -(∫ t in I, w' t * h t) < -(∫ t in I, w' t * h t) + ε / 3))] with k h1 h2 h3
            exact ⟨h1, h2, h3⟩
          obtain ⟨k, h1, h2, h3⟩ := hev.exists
          have hnn_k : 0 ≤ ∫ t in Ioo (a k) (b k), w t * deriv h t :=
            integral_nonneg_of_ae
              (ae_restrict_of_ae_restrict_of_subset (hIoo_sub k) hw_deriv_nonneg)
          have hsk := (hstep k).2.1
          linarith
        linarith
      have hneg_lt : ENNReal.ofReal (-(∫ t in I, w' t * h t)) <
          ENNReal.ofReal (∫ t in I, w t * deriv h t) :=
        (ENNReal.ofReal_lt_ofReal_iff hpos_lhs).mpr hlt
      exact not_lt_of_ge hlint_le hneg_lt
    refine ⟨hwd_int, hineq, fun heq hw_pos ↦ ?_⟩
    have hweak_sub :
        ∀ k, HasWeakLineDerivOn volume ⟨Ioo (a k) (b k), isOpen_Ioo⟩ h (deriv h) 1 := by
      intro k
      have hgap : ∫ t in Ioo (a k) (b k), w t * deriv h t =
          w (b k) * h (b k) - w (a k) * h (a k) - ∫ t in Ioo (a k) (b k), w' t * h t := by
        refine le_antisymm (hstep k).2.1 ?_
        by_contra hlt
        push Not at hlt
        set δ := (w (b k) * h (b k) - w (a k) * h (a k) - ∫ t in Ioo (a k) (b k), w' t * h t) -
          ∫ t in Ioo (a k) (b k), w t * deriv h t
        have hδ : 0 < δ := by linarith
        have hLHS_lim : Tendsto (fun m ↦ ∫ t in Ioo (a m) (b m), w t * deriv h t) atTop
            (𝓝 (∫ t in I, w t * deriv h t)) := by
          have hrew : ∀ m, (∫ t in Ioo (a m) (b m), w t * deriv h t) =
              ∫ t in I, (Ioo (a m) (b m)).indicator (fun t ↦ w t * deriv h t) t := fun m ↦ by
            rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
              inter_eq_left.mpr (hIoo_sub m)]
          simp_rw [hrew]
          refine tendsto_integral_of_dominated_convergence (fun t ↦ |w t * deriv h t|)
            (fun m ↦ hmeas_I.indicator measurableSet_Ioo) hwd_int.norm
            (fun m ↦ .of_forall fun t ↦ ?_) ?_
          · by_cases ht : t ∈ Ioo (a m) (b m)
            · simp [indicator_of_mem ht]
            · rw [indicator_of_notMem ht, norm_zero]; exact abs_nonneg _
          · filter_upwards [ae_restrict_mem hIopen.measurableSet] with t htI
            rw [← hIoo_union, mem_iUnion] at htI
            obtain ⟨N, hN⟩ := htI
            refine tendsto_atTop_of_eventually_const (i₀ := N) fun m hm ↦ ?_
            rw [indicator_of_mem (hmono_sets hm hN)]
        have hev : ∀ᶠ m in atTop,
            w (b m) * h (b m) ≤ δ / 5 ∧
            -(w (a m) * h (a m)) ≤ δ / 5 ∧
            -(∫ t in Ioo (a m) (b m), w' t * h t) < -(∫ t in I, w' t * h t) + δ / 5 ∧
            (∫ t in I, w t * deriv h t) - δ / 5 < ∫ t in Ioo (a m) (b m), w t * deriv h t ∧
            k ≤ m := by
          filter_upwards [hbd_right_lim (δ / 5) (by positivity),
            hbd_left_lim (δ / 5) (by positivity),
            hRHS_lim.eventually (gt_mem_nhds (by linarith :
              -(∫ t in I, w' t * h t) < -(∫ t in I, w' t * h t) + δ / 5)),
            hLHS_lim.eventually (lt_mem_nhds (by linarith :
              (∫ t in I, w t * deriv h t) - δ / 5 < ∫ t in I, w t * deriv h t)),
            eventually_ge_atTop k] with m h1 h2 h3 h4 h5
          exact ⟨h1, h2, h3, h4, h5⟩
        obtain ⟨m, hr, hl, hR, hL, hkm⟩ := hev.exists
        have ham_ak : a m ≤ a k := ha_anti hkm
        have hak_bk : a k ≤ b k := (ha_mem k).1.trans (hb_mem k).1
        have hbk_bm : b k ≤ b m := hb_mono hkm
        have hleft := (monotoneOn_ibp_Ioo ham_ak
          (hh.mono (hI_ord.out (ha_mem m).2 (ha_mem k).2))
          (hw_weak.mono le_top) hw'_int.integrableOn hw_cont.continuousOn
          (fun t _ ↦ hw_nonneg t)).2.1
        have hright := (monotoneOn_ibp_Ioo hbk_bm
          (hh.mono (hI_ord.out (hb_mem k).2 (hb_mem m).2))
          (hw_weak.mono le_top) hw'_int.integrableOn hw_cont.continuousOn
          (fun t _ ↦ hw_nonneg t)).2.1
        have hsplit : ∀ {f : ℝ → ℝ}, IntegrableOn f (Ioo (a m) (b m)) →
            (∫ t in Ioo (a m) (b m), f t) =
              (∫ t in Ioo (a m) (a k), f t) + (∫ t in Ioo (a k) (b k), f t) +
                (∫ t in Ioo (b k) (b m), f t) := fun {f} hf ↦ by
          have h1 : IntervalIntegrable f volume (a m) (b m) :=
            (intervalIntegrable_iff_integrableOn_Ioo_of_le
              (ham_ak.trans (hak_bk.trans hbk_bm))).mpr hf
          have h2 : IntervalIntegrable f volume (a m) (a k) :=
            h1.mono_set (uIcc_subset_uIcc_left (by
              rw [uIcc_of_le (ham_ak.trans (hak_bk.trans hbk_bm))]
              exact ⟨ham_ak, hak_bk.trans hbk_bm⟩))
          have h3 : IntervalIntegrable f volume (a k) (b k) :=
            h1.mono_set (uIcc_subset_uIcc
              (by
                rw [uIcc_of_le (ham_ak.trans (hak_bk.trans hbk_bm))]
                exact ⟨ham_ak, hak_bk.trans hbk_bm⟩)
              (by
                rw [uIcc_of_le (ham_ak.trans (hak_bk.trans hbk_bm))]
                exact ⟨ham_ak.trans hak_bk, hbk_bm⟩))
          have h4 : IntervalIntegrable f volume (b k) (b m) :=
            h1.mono_set (uIcc_subset_uIcc_right (by
              rw [uIcc_of_le (ham_ak.trans (hak_bk.trans hbk_bm))]
              exact ⟨ham_ak.trans hak_bk, hbk_bm⟩))
          have hadd1 := intervalIntegral.integral_add_adjacent_intervals h2 (h3.trans h4)
          have hadd2 := intervalIntegral.integral_add_adjacent_intervals h3 h4
          rw [intervalIntegral.integral_of_le (ham_ak.trans (hak_bk.trans hbk_bm)),
            integral_Ioc_eq_integral_Ioo] at hadd1
          rw [intervalIntegral.integral_of_le ham_ak, integral_Ioc_eq_integral_Ioo] at hadd1
          rw [intervalIntegral.integral_of_le (hak_bk.trans hbk_bm),
            integral_Ioc_eq_integral_Ioo] at hadd1 hadd2
          rw [intervalIntegral.integral_of_le hak_bk, integral_Ioc_eq_integral_Ioo] at hadd2
          rw [intervalIntegral.integral_of_le hbk_bm, integral_Ioc_eq_integral_Ioo] at hadd2
          linarith
        have hs1 := hsplit (hstep m).1
        have hs2 := hsplit (hw'h_int.mono_set (hIoo_sub m))
        linarith
      exact (hstep k).2.2 hgap fun t ht ↦ hw_pos t (hIoo_sub k ht)
    have hsup : (⨆ k : ℕ, (⟨Ioo (a k) (b k), isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)) =
        ⟨I, hIopen⟩ := by
      apply TopologicalSpace.Opens.ext
      rw [TopologicalSpace.Opens.coe_iSup]
      exact hIoo_union
    rw [← hsup]
    exact (hasWeakLineDerivOn_iSup_iff _).mpr hweak_sub
  · have hIempty : I = ∅ := not_nonempty_iff_eq_empty.mp hIne
    subst hIempty
    refine ⟨by simp, by simp, fun _ _ ↦ hasWeakLineDerivOn_iff_testFunction.mpr
      ⟨inferInstance, (integrableOn_empty (f := h)).locallyIntegrableOn,
        (integrableOn_empty (f := deriv h)).locallyIntegrableOn, fun φ ↦ by
          have hφ0 : (φ : ℝ → ℝ) = 0 := by ext t; exact φ.zero_on_compl (by simp)
          simp [hφ0]⟩⟩

end AlexandrovTraceIBP

end TauCeti
