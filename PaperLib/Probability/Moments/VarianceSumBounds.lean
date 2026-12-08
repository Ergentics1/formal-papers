module

public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.Moments.MeanStdRisk
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Bias–Variance Decomposition, Variance Sum Bounds, and Recursive Sample Means

Reusable second-moment calculus for real-valued random variables on measure and probability spaces:
mean squared error bias–variance decomposition around an arbitrary deterministic target, finite-sum
subadditivity of the standard deviation and variance bounds for linear combinations of possibly
dependent random variables, the algebraic equivalence and moment laws of the recursive (online)
sample mean, and non-degenerate two-point sharpness and counterexample witnesses.

## Main declarations

- `ProbabilityTheory.integral_sq_sub_eq_sq_sub_add_variance`,
  `ProbabilityTheory.integral_sub_sq_eq_sub_sq_add_variance`,
  `ProbabilityTheory.integral_sq_sub_eq_variance_of_integral_eq`,
  `ProbabilityTheory.variance_le_integral_sq_sub`:
  bias–variance (mean squared error) decomposition around a deterministic target.
- `ProbabilityTheory.sqrt_variance_sum_le`,
  `ProbabilityTheory.variance_sum_le_sq_sum_sqrt`,
  `ProbabilityTheory.variance_sum_mul_le`,
  `ProbabilityTheory.variance_sum_mul_le_of_le`:
  finite-sum standard deviation subadditivity and variance bounds for weighted linear combinations.
- `ProbabilityTheory.recursiveSampleMean`,
  `ProbabilityTheory.recursiveSampleMean_zero`,
  `ProbabilityTheory.recursiveSampleMean_succ`,
  `ProbabilityTheory.recursiveSampleMean_one`,
  `ProbabilityTheory.natCast_mul_recursiveSampleMean`,
  `ProbabilityTheory.recursiveSampleMean_eq_avg`:
  recursive (online) sample mean over a division ring and its exact closed-form average identity.
- `ProbabilityTheory.integral_avg_eq`,
  `ProbabilityTheory.variance_avg_of_pairwise_indepFun`,
  `ProbabilityTheory.variance_avg_of_iIndepFun`,
  `ProbabilityTheory.variance_avg_eq_div_of_pairwise_indepFun`,
  `ProbabilityTheory.variance_avg_eq_div_of_iIndepFun`,
  `ProbabilityTheory.integral_recursiveSampleMean_eq`,
  `ProbabilityTheory.variance_recursiveSampleMean_of_pairwise_indepFun`,
  `ProbabilityTheory.variance_recursiveSampleMean_of_iIndepFun`,
  `ProbabilityTheory.variance_recursiveSampleMean_eq_div_of_pairwise_indepFun`,
  `ProbabilityTheory.variance_recursiveSampleMean_eq_div`,
  `ProbabilityTheory.integral_sq_sub_recursiveSampleMean_eq_div_of_pairwise_indepFun`,
  `ProbabilityTheory.integral_sq_sub_recursiveSampleMean_eq_div`:
  expectation, variance, and mean squared error formulas for empirical averages and recursive
  sample means.
- `ProbabilityTheory.exists_bool_variance_sum_mul_sharp`,
  `ProbabilityTheory.exists_bool_variance_add_neg_strict`,
  `ProbabilityTheory.exists_bool_variance_avg_ne_div`:
  non-degenerate uniform two-point `Bool` sharpness, cancellation, and independence counterexample
  witnesses.
-/

open MeasureTheory Finset
open scoped ProbabilityTheory

namespace ProbabilityTheory

/-! ### Bias–variance (mean squared error) decomposition -/

section BiasVariance

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Bias–variance decomposition** of the mean squared error around a deterministic target `c`:
for `X ∈ L²(μ)` on a probability space,
`∫ ω, (c - X ω) ^ 2 ∂μ = (c - μ[X]) ^ 2 + Var[X; μ]`. -/
public theorem integral_sq_sub_eq_sq_sub_add_variance {X : Ω → ℝ} (hX : MemLp X 2 μ) (c : ℝ) :
    ∫ ω, (c - X ω) ^ 2 ∂μ = (c - μ[X]) ^ 2 + Var[X; μ] := by
  have hX1 : Integrable X μ := hX.integrable one_le_two
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) μ := hX.integrable_sq
  have hexp : (fun ω ↦ (c - X ω) ^ 2) = fun ω ↦ (c ^ 2 + (-2 * c) * X ω) + X ω ^ 2 := by
    ext ω
    ring
  have h12 : Integrable (fun ω ↦ c ^ 2 + (-2 * c) * X ω) μ :=
    (integrable_const (c ^ 2)).add (hX1.const_mul (-2 * c))
  rw [hexp, integral_add h12 hX2, integral_add (integrable_const _) (hX1.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, variance_eq_sub hX]
  change c ^ 2 + -2 * c * μ[X] + ∫ ω, X ω ^ 2 ∂μ =
    (c - μ[X]) ^ 2 + ((∫ ω, X ω ^ 2 ∂μ) - μ[X] ^ 2)
  ring

/-- Symmetric form of the **bias–variance decomposition**:
for `X ∈ L²(μ)` on a probability space and `c : ℝ`,
`∫ ω, (X ω - c) ^ 2 ∂μ = (μ[X] - c) ^ 2 + Var[X; μ]`. -/
public theorem integral_sub_sq_eq_sub_sq_add_variance {X : Ω → ℝ} (hX : MemLp X 2 μ) (c : ℝ) :
    ∫ ω, (X ω - c) ^ 2 ∂μ = (μ[X] - c) ^ 2 + Var[X; μ] := by
  have h1 : (fun ω ↦ (X ω - c) ^ 2) = fun ω ↦ (c - X ω) ^ 2 := by
    ext ω
    ring
  have h2 : (μ[X] - c) ^ 2 = (c - μ[X]) ^ 2 := by ring
  rw [h1, h2]
  exact integral_sq_sub_eq_sq_sub_add_variance hX c

/-- Mean squared error of an unbiased estimator: when `X ∈ L²(μ)` on a probability space satisfies
`μ[X] = c`, its mean squared error around `c` equals `Var[X; μ]`. -/
public theorem integral_sq_sub_eq_variance_of_integral_eq {X : Ω → ℝ} (hX : MemLp X 2 μ) {c : ℝ}
    (hc : μ[X] = c) :
    ∫ ω, (c - X ω) ^ 2 ∂μ = Var[X; μ] := by
  rw [integral_sq_sub_eq_sq_sub_add_variance hX c, hc, sub_self, zero_pow two_ne_zero, zero_add]

/-- The expectation minimizes mean squared error: for every `X ∈ L²(μ)` on a probability space and
every target `c : ℝ`, `Var[X; μ] ≤ ∫ ω, (c - X ω) ^ 2 ∂μ`. -/
public theorem variance_le_integral_sq_sub {X : Ω → ℝ} (hX : MemLp X 2 μ) (c : ℝ) :
    Var[X; μ] ≤ ∫ ω, (c - X ω) ^ 2 ∂μ := by
  rw [integral_sq_sub_eq_sq_sub_add_variance hX c]
  exact le_add_of_nonneg_left (sq_nonneg _)

end BiasVariance

/-! ### Finite-sum standard deviation subadditivity and linear-combination bounds -/

section VarianceSumBounds

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Finite-sum subadditivity of the standard deviation on any finite measure space:
for any finite family `(X i)_{i ∈ s}` in `L²(μ)`,
`√(Var[fun ω ↦ ∑ i ∈ s, X i ω; μ]) ≤ ∑ i ∈ s, √(Var[X i; μ])`. -/
public theorem sqrt_variance_sum_le {s : Finset ι} {X : ι → Ω → ℝ}
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ) :
    √(Var[fun ω ↦ ∑ i ∈ s, X i ω; μ]) ≤ ∑ i ∈ s, √(Var[X i; μ]) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have h0 : (fun ω : Ω ↦ ∑ i ∈ (∅ : Finset ι), X i ω) = 0 := by
      ext ω
      simp
    rw [h0, variance_zero]
    simp
  | insert i s hi ih =>
    have hi_lp : MemLp (X i) 2 μ := hX i (mem_insert_self i s)
    have hs_lp : ∀ j ∈ s, MemLp (X j) 2 μ := fun j hj ↦ hX j (mem_insert_of_mem hj)
    have hsum_lp : MemLp (fun ω ↦ ∑ j ∈ s, X j ω) 2 μ := by
      have heq : (fun ω ↦ ∑ j ∈ s, X j ω) = ∑ j ∈ s, X j := by
        ext ω
        simp
      rw [heq]
      exact memLp_finsetSum' s hs_lp
    have hadd : (fun ω ↦ ∑ j ∈ insert i s, X j ω) = X i + fun ω ↦ ∑ j ∈ s, X j ω := by
      ext ω
      simp [Finset.sum_insert hi]
    rw [hadd, Finset.sum_insert hi]
    calc
      √(Var[X i + fun ω ↦ ∑ j ∈ s, X j ω; μ])
          ≤ √(Var[X i; μ]) + √(Var[fun ω ↦ ∑ j ∈ s, X j ω; μ]) :=
            @sqrt_variance_add_le Ω mΩ μ _ _ _ hi_lp hsum_lp
      _ ≤ √(Var[X i; μ]) + ∑ j ∈ s, √(Var[X j; μ]) := by
            gcongr
            exact ih hs_lp

/-- Squared form of finite-sum standard deviation subadditivity on any finite measure space:
`Var[fun ω ↦ ∑ i ∈ s, X i ω; μ] ≤ (∑ i ∈ s, √(Var[X i; μ])) ^ 2`. -/
public theorem variance_sum_le_sq_sum_sqrt {s : Finset ι} {X : ι → Ω → ℝ}
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ) :
    Var[fun ω ↦ ∑ i ∈ s, X i ω; μ] ≤ (∑ i ∈ s, √(Var[X i; μ])) ^ 2 := by
  calc
    Var[fun ω ↦ ∑ i ∈ s, X i ω; μ]
        = √(Var[fun ω ↦ ∑ i ∈ s, X i ω; μ]) ^ 2 :=
          (Real.sq_sqrt (variance_nonneg _ μ)).symm
    _ ≤ (∑ i ∈ s, √(Var[X i; μ])) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) (sqrt_variance_sum_le hX) 2

/-- Variance bound for a finite linear combination of square-integrable random variables on any
finite measure space (with no independence assumption):
`Var[fun ω ↦ ∑ i ∈ s, α i * X i ω; μ] ≤ (∑ i ∈ s, |α i| * √(Var[X i; μ])) ^ 2`. -/
public theorem variance_sum_mul_le {s : Finset ι} {α : ι → ℝ} {X : ι → Ω → ℝ}
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ) :
    Var[fun ω ↦ ∑ i ∈ s, α i * X i ω; μ] ≤ (∑ i ∈ s, |α i| * √(Var[X i; μ])) ^ 2 := by
  have hscaled : ∀ i ∈ s, MemLp (fun ω ↦ α i * X i ω) 2 μ :=
    fun i hi ↦ (hX i hi).const_mul (α i)
  have h := variance_sum_le_sq_sum_sqrt (X := fun i ω ↦ α i * X i ω) hscaled
  have hrhs : ∑ i ∈ s, √(Var[fun ω ↦ α i * X i ω; μ]) =
      ∑ i ∈ s, |α i| * √(Var[X i; μ]) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [variance_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rwa [hrhs] at h

/-- Uniform-variance linear-combination bound on any finite measure space: if `0 ≤ v` and
`Var[X i; μ] ≤ v` for all `i ∈ s`, then
`Var[fun ω ↦ ∑ i ∈ s, α i * X i ω; μ] ≤ v * (∑ i ∈ s, |α i|) ^ 2`. -/
public theorem variance_sum_mul_le_of_le {s : Finset ι} {α : ι → ℝ} {X : ι → Ω → ℝ} {v : ℝ}
    (hv : 0 ≤ v) (hX : ∀ i ∈ s, MemLp (X i) 2 μ) (hvar : ∀ i ∈ s, Var[X i; μ] ≤ v) :
    Var[fun ω ↦ ∑ i ∈ s, α i * X i ω; μ] ≤ v * (∑ i ∈ s, |α i|) ^ 2 := by
  have hsum_le : ∑ i ∈ s, |α i| * √(Var[X i; μ]) ≤ (∑ i ∈ s, |α i|) * √v := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hvar i hi)) (abs_nonneg _)
  have hsum_nn : 0 ≤ ∑ i ∈ s, |α i| * √(Var[X i; μ]) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  calc
    Var[fun ω ↦ ∑ i ∈ s, α i * X i ω; μ]
        ≤ (∑ i ∈ s, |α i| * √(Var[X i; μ])) ^ 2 := variance_sum_mul_le hX
    _ ≤ ((∑ i ∈ s, |α i|) * √v) ^ 2 := pow_le_pow_left₀ hsum_nn hsum_le 2
    _ = v * (∑ i ∈ s, |α i|) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hv, mul_comm]

end VarianceSumBounds

/-! ### Recursive (online) sample mean -/

section RecursiveSampleMean

/-- The recursive (online) sample mean of a sequence `y : ℕ → α` in a division ring `α`, defined
inductively by `recursiveSampleMean y 0 = 0` and
`recursiveSampleMean y (n + 1) = recursiveSampleMean y n +`
`((n + 1 : α))⁻¹ * (y n - recursiveSampleMean y n)`. -/
@[expose] public def recursiveSampleMean {α : Type*} [DivisionRing α] (y : ℕ → α) : ℕ → α
  | 0 => 0
  | n + 1 => recursiveSampleMean y n + ((n + 1 : α))⁻¹ * (y n - recursiveSampleMean y n)

@[simp, grind =]
public lemma recursiveSampleMean_zero {α : Type*} [DivisionRing α] (y : ℕ → α) :
    recursiveSampleMean y 0 = 0 := rfl

@[simp, grind =]
public lemma recursiveSampleMean_succ {α : Type*} [DivisionRing α] (y : ℕ → α) (n : ℕ) :
    recursiveSampleMean y (n + 1) =
      recursiveSampleMean y n + ((n + 1 : α))⁻¹ * (y n - recursiveSampleMean y n) := rfl

/-- After one observation, the recursive sample mean equals the first sample `y 0`. -/
public theorem recursiveSampleMean_one {α : Type*} [DivisionRing α] (y : ℕ → α) :
    recursiveSampleMean y 1 = y 0 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, recursiveSampleMean_succ, recursiveSampleMean_zero]
  simp

/-- Sum-form invariant of the recursive sample mean: in any division ring of characteristic zero,
`(N : α) * recursiveSampleMean y N = ∑ ℓ ∈ Finset.range N, y ℓ` for every `N : ℕ`. -/
public theorem natCast_mul_recursiveSampleMean {α : Type*} [DivisionRing α] [CharZero α]
    (y : ℕ → α) (N : ℕ) :
    (N : α) * recursiveSampleMean y N = ∑ ℓ ∈ Finset.range N, y ℓ := by
  induction N with
  | zero =>
    simp
  | succ n ih =>
    have hne : ((n : α) + 1) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero n
    rw [Nat.cast_succ, recursiveSampleMean_succ, mul_add, ← mul_assoc,
      mul_inv_cancel₀ hne, one_mul, add_mul, one_mul, add_assoc, add_sub_cancel,
      ih, Finset.sum_range_succ]

/-- Exact closed-form equivalence of the recursive sample mean: in any division ring of
characteristic zero, `recursiveSampleMean y N = (N : α)⁻¹ * ∑ ℓ ∈ Finset.range N, y ℓ` for every
`N : ℕ` (including `N = 0`, where both sides equal `0`). -/
public theorem recursiveSampleMean_eq_avg {α : Type*} [DivisionRing α] [CharZero α]
    (y : ℕ → α) (N : ℕ) :
    recursiveSampleMean y N = (N : α)⁻¹ * ∑ ℓ ∈ Finset.range N, y ℓ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hne : (N : α) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    rw [← natCast_mul_recursiveSampleMean y N, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

end RecursiveSampleMean

/-! ### Expectation, variance, and MSE of empirical averages and recursive sample means -/

section EmpiricalAverageMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Expectation of an empirical average: for `0 < N`, if `Y 0, ..., Y (N - 1)` are `μ`-integrable
with common expectation `m`, then their average has expectation `m`. -/
public theorem integral_avg_eq {N : ℕ} (hN : 0 < N) {Y : ℕ → Ω → ℝ} {m : ℝ}
    (hY : ∀ ℓ ∈ Finset.range N, Integrable (Y ℓ) μ)
    (hm : ∀ ℓ ∈ Finset.range N, μ[Y ℓ] = m) :
    μ[fun ω ↦ (N : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range N, Y ℓ ω] = m := by
  rw [integral_const_mul, integral_finsetSum _ hY, Finset.sum_congr rfl hm,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]

/-- Variance of an empirical average of pairwise independent `L²(μ)` random variables:
`Var[fun ω ↦ (N : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range N, Y ℓ ω; μ]` equals
`((N : ℝ) ^ 2)⁻¹ * ∑ ℓ ∈ Finset.range N, Var[Y ℓ; μ]`. -/
public theorem variance_avg_of_pairwise_indepFun {N : ℕ} {Y : ℕ → Ω → ℝ}
    (hind : Set.Pairwise (Finset.range N : Set ℕ) fun i j ↦ IndepFun (Y i) (Y j) μ)
    (hY : ∀ ℓ ∈ Finset.range N, MemLp (Y ℓ) 2 μ) :
    Var[fun ω ↦ (N : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range N, Y ℓ ω; μ] =
      ((N : ℝ) ^ 2)⁻¹ * ∑ ℓ ∈ Finset.range N, Var[Y ℓ; μ] := by
  rw [variance_const_mul, inv_pow]
  congr 1
  have hsum : (fun ω ↦ ∑ ℓ ∈ Finset.range N, Y ℓ ω) = ∑ ℓ ∈ Finset.range N, Y ℓ := by
    ext ω
    simp
  rw [hsum]
  exact IndepFun.variance_sum hY hind

/-- Variance of an empirical average of mutually independent `L²(μ)` random variables:
`Var[fun ω ↦ (N : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range N, Y ℓ ω; μ]` equals
`((N : ℝ) ^ 2)⁻¹ * ∑ ℓ ∈ Finset.range N, Var[Y ℓ; μ]`. -/
public theorem variance_avg_of_iIndepFun {N : ℕ} {Y : ℕ → Ω → ℝ}
    (hind : iIndepFun Y μ) (hY : ∀ ℓ ∈ Finset.range N, MemLp (Y ℓ) 2 μ) :
    Var[fun ω ↦ (N : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range N, Y ℓ ω; μ] =
      ((N : ℝ) ^ 2)⁻¹ * ∑ ℓ ∈ Finset.range N, Var[Y ℓ; μ] :=
  variance_avg_of_pairwise_indepFun (fun _ _ _ _ hij ↦ hind.indepFun hij) hY

/-- Homoscedastic `1 / N` variance decay for an empirical average: if `0 < N` and
`Y 0, ..., Y (N - 1)` are pairwise independent `L²(μ)` random variables with common variance `v`,
then their empirical average has variance `v / N`. -/
public theorem variance_avg_eq_div_of_pairwise_indepFun {N : ℕ} (hN : 0 < N) {Y : ℕ → Ω → ℝ}
    {v : ℝ} (hind : Set.Pairwise (Finset.range N : Set ℕ) fun i j ↦ IndepFun (Y i) (Y j) μ)
    (hY : ∀ ℓ ∈ Finset.range N, MemLp (Y ℓ) 2 μ)
    (hv : ∀ ℓ ∈ Finset.range N, Var[Y ℓ; μ] = v) :
    Var[fun ω ↦ (N : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range N, Y ℓ ω; μ] = v / (N : ℝ) := by
  rw [variance_avg_of_pairwise_indepFun hind hY, Finset.sum_congr rfl hv, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hN0]

/-- Homoscedastic `1 / N` variance decay for an empirical average: if `0 < N` and
`Y 0, ..., Y (N - 1)` are mutually independent `L²(μ)` random variables with common variance `v`,
then their empirical average has variance `v / N`. -/
public theorem variance_avg_eq_div_of_iIndepFun {N : ℕ} (hN : 0 < N) {Y : ℕ → Ω → ℝ} {v : ℝ}
    (hind : iIndepFun Y μ) (hY : ∀ ℓ ∈ Finset.range N, MemLp (Y ℓ) 2 μ)
    (hv : ∀ ℓ ∈ Finset.range N, Var[Y ℓ; μ] = v) :
    Var[fun ω ↦ (N : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range N, Y ℓ ω; μ] = v / (N : ℝ) :=
  variance_avg_eq_div_of_pairwise_indepFun hN (fun _ _ _ _ hij ↦ hind.indepFun hij) hY hv

/-- Expectation of the recursive sample mean of `N > 0` integrable random variables with common
expectation `m`. -/
public theorem integral_recursiveSampleMean_eq {N : ℕ} (hN : 0 < N) {Y : ℕ → Ω → ℝ} {m : ℝ}
    (hY : ∀ ℓ ∈ Finset.range N, Integrable (Y ℓ) μ)
    (hm : ∀ ℓ ∈ Finset.range N, μ[Y ℓ] = m) :
    μ[fun ω ↦ recursiveSampleMean (fun ℓ ↦ Y ℓ ω) N] = m := by
  simp_rw [recursiveSampleMean_eq_avg]
  exact integral_avg_eq hN hY hm

/-- Variance of the recursive sample mean of pairwise independent `L²(μ)` random variables. -/
public theorem variance_recursiveSampleMean_of_pairwise_indepFun {N : ℕ} {Y : ℕ → Ω → ℝ}
    (hind : Set.Pairwise (Finset.range N : Set ℕ) fun i j ↦ IndepFun (Y i) (Y j) μ)
    (hY : ∀ ℓ ∈ Finset.range N, MemLp (Y ℓ) 2 μ) :
    Var[fun ω ↦ recursiveSampleMean (fun ℓ ↦ Y ℓ ω) N; μ] =
      ((N : ℝ) ^ 2)⁻¹ * ∑ ℓ ∈ Finset.range N, Var[Y ℓ; μ] := by
  simp_rw [recursiveSampleMean_eq_avg]
  exact variance_avg_of_pairwise_indepFun hind hY

/-- Variance of the recursive sample mean of mutually independent `L²(μ)` random variables. -/
public theorem variance_recursiveSampleMean_of_iIndepFun {N : ℕ} {Y : ℕ → Ω → ℝ}
    (hind : iIndepFun Y μ) (hY : ∀ ℓ ∈ Finset.range N, MemLp (Y ℓ) 2 μ) :
    Var[fun ω ↦ recursiveSampleMean (fun ℓ ↦ Y ℓ ω) N; μ] =
      ((N : ℝ) ^ 2)⁻¹ * ∑ ℓ ∈ Finset.range N, Var[Y ℓ; μ] :=
  variance_recursiveSampleMean_of_pairwise_indepFun (fun _ _ _ _ hij ↦ hind.indepFun hij) hY

/-- Homoscedastic `1 / N` variance decay for the recursive sample mean of `N > 0` pairwise
independent `L²(μ)` random variables with common variance `v`. -/
public theorem variance_recursiveSampleMean_eq_div_of_pairwise_indepFun {N : ℕ} (hN : 0 < N)
    {Y : ℕ → Ω → ℝ} {v : ℝ}
    (hind : Set.Pairwise (Finset.range N : Set ℕ) fun i j ↦ IndepFun (Y i) (Y j) μ)
    (hY : ∀ ℓ ∈ Finset.range N, MemLp (Y ℓ) 2 μ)
    (hv : ∀ ℓ ∈ Finset.range N, Var[Y ℓ; μ] = v) :
    Var[fun ω ↦ recursiveSampleMean (fun ℓ ↦ Y ℓ ω) N; μ] = v / (N : ℝ) := by
  simp_rw [recursiveSampleMean_eq_avg]
  exact variance_avg_eq_div_of_pairwise_indepFun hN hind hY hv

/-- Homoscedastic `1 / N` variance decay for the recursive sample mean of `N > 0` mutually
independent `L²(μ)` random variables with common variance `v`. -/
public theorem variance_recursiveSampleMean_eq_div {N : ℕ} (hN : 0 < N) {Y : ℕ → Ω → ℝ} {v : ℝ}
    (hind : iIndepFun Y μ) (hY : ∀ ℓ ∈ Finset.range N, MemLp (Y ℓ) 2 μ)
    (hv : ∀ ℓ ∈ Finset.range N, Var[Y ℓ; μ] = v) :
    Var[fun ω ↦ recursiveSampleMean (fun ℓ ↦ Y ℓ ω) N; μ] = v / (N : ℝ) :=
  variance_recursiveSampleMean_eq_div_of_pairwise_indepFun hN
    (fun _ _ _ _ hij ↦ hind.indepFun hij) hY hv

/-- Mean squared error of the recursive sample mean: on a probability space, for `0 < N` and
pairwise independent `L²(μ)` random variables `Y 0, ..., Y (N - 1)` with common expectation `c` and
common variance `v`, `∫ ω, (c - recursiveSampleMean (fun ℓ ↦ Y ℓ ω) N) ^ 2 ∂μ = v / N`. -/
public theorem integral_sq_sub_recursiveSampleMean_eq_div_of_pairwise_indepFun
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) {Y : ℕ → Ω → ℝ} {c v : ℝ}
    (hind : Set.Pairwise (Finset.range N : Set ℕ) fun i j ↦ IndepFun (Y i) (Y j) μ)
    (hY : ∀ ℓ ∈ Finset.range N, MemLp (Y ℓ) 2 μ)
    (hm : ∀ ℓ ∈ Finset.range N, μ[Y ℓ] = c) (hv : ∀ ℓ ∈ Finset.range N, Var[Y ℓ; μ] = v) :
    ∫ ω, (c - recursiveSampleMean (fun ℓ ↦ Y ℓ ω) N) ^ 2 ∂μ = v / (N : ℝ) := by
  have hrec_eq : (fun ω ↦ recursiveSampleMean (fun ℓ ↦ Y ℓ ω) N) =
      fun ω ↦ (N : ℝ)⁻¹ * (∑ ℓ ∈ Finset.range N, Y ℓ) ω := by
    ext ω
    rw [recursiveSampleMean_eq_avg, Finset.sum_apply]
  have hrec_lp : MemLp (fun ω ↦ recursiveSampleMean (fun ℓ ↦ Y ℓ ω) N) 2 μ := by
    rw [hrec_eq]
    exact (memLp_finsetSum' (Finset.range N) hY).const_mul (N : ℝ)⁻¹
  have hrec_int : μ[fun ω ↦ recursiveSampleMean (fun ℓ ↦ Y ℓ ω) N] = c :=
    integral_recursiveSampleMean_eq hN (fun ℓ hℓ ↦ (hY ℓ hℓ).integrable one_le_two) hm
  rw [integral_sq_sub_eq_variance_of_integral_eq hrec_lp hrec_int,
    variance_recursiveSampleMean_eq_div_of_pairwise_indepFun hN hind hY hv]

/-- Mean squared error of the recursive sample mean: on a probability space, for `0 < N` and
mutually independent `L²(μ)` random variables `Y 0, ..., Y (N - 1)` with common expectation `c` and
common variance `v`, `∫ ω, (c - recursiveSampleMean (fun ℓ ↦ Y ℓ ω) N) ^ 2 ∂μ = v / N`. -/
public theorem integral_sq_sub_recursiveSampleMean_eq_div [IsProbabilityMeasure μ] {N : ℕ}
    (hN : 0 < N) {Y : ℕ → Ω → ℝ} {c v : ℝ} (hind : iIndepFun Y μ)
    (hY : ∀ ℓ ∈ Finset.range N, MemLp (Y ℓ) 2 μ)
    (hm : ∀ ℓ ∈ Finset.range N, μ[Y ℓ] = c) (hv : ∀ ℓ ∈ Finset.range N, Var[Y ℓ; μ] = v) :
    ∫ ω, (c - recursiveSampleMean (fun ℓ ↦ Y ℓ ω) N) ^ 2 ∂μ = v / (N : ℝ) :=
  integral_sq_sub_recursiveSampleMean_eq_div_of_pairwise_indepFun hN
    (fun _ _ _ _ hij ↦ hind.indepFun hij) hY hm hv

end EmpiricalAverageMoments

/-! ### Sharpness, cancellation, and independence counterexample witnesses -/

section Witnesses

private noncomputable def uniformBoolPMF : PMF Bool :=
  PMF.ofFintype (fun _ : Bool ↦ ENNReal.ofReal (1 / 2)) <| by
    rw [Fintype.sum_bool, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

private noncomputable def uniformBoolMeasure : Measure Bool :=
  uniformBoolPMF.toMeasure

private def rademacherBool (b : Bool) : ℝ :=
  if b then 1 else -1

private lemma isProbabilityMeasure_uniformBoolMeasure :
    IsProbabilityMeasure uniformBoolMeasure :=
  show IsProbabilityMeasure uniformBoolPMF.toMeasure from inferInstance

private lemma integral_uniformBoolMeasure (g : Bool → ℝ) :
    ∫ b, g b ∂uniformBoolMeasure = (g true + g false) / 2 := by
  rw [uniformBoolMeasure, PMF.integral_eq_sum, Fintype.sum_bool]
  simp only [uniformBoolPMF, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), smul_eq_mul]
  ring

private lemma variance_rademacherBool :
    Var[rademacherBool; uniformBoolMeasure] = 1 := by
  have _ : IsProbabilityMeasure uniformBoolMeasure := isProbabilityMeasure_uniformBoolMeasure
  have hLp : MemLp rademacherBool 2 uniformBoolMeasure := MemLp.of_discrete
  rw [variance_eq_sub hLp]
  change (∫ b, rademacherBool b ^ 2 ∂uniformBoolMeasure) -
      (∫ b, rademacherBool b ∂uniformBoolMeasure) ^ 2 = 1
  rw [integral_uniformBoolMeasure, integral_uniformBoolMeasure]
  norm_num [rademacherBool]

/-- Non-degenerate sharpness witness on the uniform two-point space `Bool`: for the Rademacher
variable `X` (`Var[X; μ] = 1`), perfectly correlated linear combinations attain exact equality
`Var[α₀ * X + α₁ * X; μ] = Var[X; μ] * (|α₀| + |α₁|) ^ 2` for all `0 ≤ α₀, α₁`. -/
public theorem exists_bool_variance_sum_mul_sharp :
    ∃ (μ : Measure Bool) (X : Bool → ℝ),
      IsProbabilityMeasure μ ∧ MemLp X 2 μ ∧ Var[X; μ] = 1 ∧
      ∀ {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ →
        Var[fun ω ↦ α₀ * X ω + α₁ * X ω; μ] = Var[X; μ] * (|α₀| + |α₁|) ^ 2 := by
  have _ : IsProbabilityMeasure uniformBoolMeasure := isProbabilityMeasure_uniformBoolMeasure
  refine ⟨uniformBoolMeasure, rademacherBool, isProbabilityMeasure_uniformBoolMeasure,
    MemLp.of_discrete, variance_rademacherBool, ?_⟩
  intro α₀ α₁ hα₀ hα₁
  have hlin : (fun ω ↦ α₀ * rademacherBool ω + α₁ * rademacherBool ω) =
      fun ω ↦ (α₀ + α₁) * rademacherBool ω := by
    ext ω
    ring
  rw [hlin, variance_const_mul, abs_of_nonneg hα₀, abs_of_nonneg hα₁, mul_comm]

/-- Non-degenerate negative-correlation cancellation witness on the uniform two-point space `Bool`:
for the Rademacher variable `X` (`Var[X; μ] = 1`), `Var[X + (-X); μ] = 0 < 4 * Var[X; μ]`,
showing strict inequality in `variance_sum_le_sq_sum_sqrt`. -/
public theorem exists_bool_variance_add_neg_strict :
    ∃ (μ : Measure Bool) (X : Bool → ℝ),
      IsProbabilityMeasure μ ∧ MemLp X 2 μ ∧ Var[X; μ] = 1 ∧
      Var[fun ω ↦ X ω + (-X ω); μ] = 0 ∧
      Var[fun ω ↦ X ω + (-X ω); μ] < 4 * Var[X; μ] := by
  have _ : IsProbabilityMeasure uniformBoolMeasure := isProbabilityMeasure_uniformBoolMeasure
  have hzero : (fun ω ↦ rademacherBool ω + (-rademacherBool ω)) = 0 := by
    ext ω
    simp
  have hvar0 : Var[fun ω ↦ rademacherBool ω + (-rademacherBool ω); uniformBoolMeasure] = 0 := by
    rw [hzero, variance_zero]
  refine ⟨uniformBoolMeasure, rademacherBool, isProbabilityMeasure_uniformBoolMeasure,
    MemLp.of_discrete, variance_rademacherBool, hvar0, ?_⟩
  rw [hvar0, variance_rademacherBool]
  norm_num

/-- Non-degenerate independence counterexample on the uniform two-point space `Bool`: when every
`Y ℓ` equals the `±1` Rademacher variable (`Y 0 = Y 1`, `Var[Y 0; μ] = 1`), the two-sample average
satisfies `Var[(Y 0 + Y 1) / 2; μ] = 1 ≠ 1 / 2 = Var[Y 0; μ] / 2`, and `¬ iIndepFun Y μ`. -/
public theorem exists_bool_variance_avg_ne_div :
    ∃ (μ : Measure Bool) (Y : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ (∀ ℓ, MemLp (Y ℓ) 2 μ) ∧
      Y 0 = Y 1 ∧ Var[Y 0; μ] = 1 ∧
      Var[fun ω ↦ (2 : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range 2, Y ℓ ω; μ] = 1 ∧
      Var[fun ω ↦ (Y 0 ω + Y 1 ω) / 2; μ] = 1 ∧
      Var[fun ω ↦ (Y 0 ω + Y 1 ω) / 2; μ] ≠ Var[Y 0; μ] / 2 ∧
      ¬ iIndepFun Y μ := by
  have _ : IsProbabilityMeasure uniformBoolMeasure := isProbabilityMeasure_uniformBoolMeasure
  let Y : ℕ → Bool → ℝ := fun _ ↦ rademacherBool
  have hLp : ∀ ℓ, MemLp (Y ℓ) 2 uniformBoolMeasure := fun _ ↦ MemLp.of_discrete
  have hvar : ∀ ℓ, Var[Y ℓ; uniformBoolMeasure] = 1 := fun _ ↦ variance_rademacherBool
  have havg_eq : (fun ω ↦ (2 : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range 2, Y ℓ ω) = rademacherBool := by
    ext ω
    simp only [Y, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    ring
  have hdiv_eq : (fun ω ↦ (Y 0 ω + Y 1 ω) / 2) = rademacherBool := by
    ext ω
    dsimp [Y]
    ring
  have hvar_avg :
      Var[fun ω ↦ (2 : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range 2, Y ℓ ω; uniformBoolMeasure] = 1 := by
    rw [havg_eq, variance_rademacherBool]
  have hvar_div : Var[fun ω ↦ (Y 0 ω + Y 1 ω) / 2; uniformBoolMeasure] = 1 := by
    rw [hdiv_eq, variance_rademacherBool]
  have hne : Var[fun ω ↦ (Y 0 ω + Y 1 ω) / 2; uniformBoolMeasure] ≠
      Var[Y 0; uniformBoolMeasure] / 2 := by
    rw [hvar_div, hvar 0]
    norm_num
  have hnot_indep : ¬ iIndepFun Y uniformBoolMeasure := by
    intro hind
    have h12 := variance_avg_eq_div_of_iIndepFun (N := 2) (by decide) hind
      (fun ℓ _ ↦ hLp ℓ) (fun ℓ _ ↦ hvar ℓ)
    rw [Nat.cast_ofNat] at h12
    rw [hvar_avg] at h12
    norm_num at h12
  exact ⟨uniformBoolMeasure, Y, isProbabilityMeasure_uniformBoolMeasure, hLp, rfl, hvar 0,
    hvar_avg, hvar_div, hne, hnot_indep⟩

end Witnesses

end ProbabilityTheory
