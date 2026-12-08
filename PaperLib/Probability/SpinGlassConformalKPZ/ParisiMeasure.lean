module

public import PaperLib.Probability.SpinGlassConformalKPZ.GuerraInterpolation
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Mixed $p$-Spin Covariance Power Series and the Continuous-Measure Parisi Functional

Foundations (under standard Lean axioms) for admissible and generic mixed $p$-spin interaction
weights, their
covariance power series $\xi(s) = \sum_{p=2}^\infty \beta_p^2 s^p$, and the continuous-measure
Parisi variational functional on `ProbabilityMeasure (Set.Icc (0 : ℝ) 1)`:

1. **Admissible & generic mixed $p$-spin weights and covariance series**:
   `IsAdmissiblePSpinWeights`, `pSpinCovSeries` ($\xi$), `pSpinCovDeriv` ($\xi'$),
   `pSpinCovSecondDeriv` ($\xi''$), `pSpinCovTheta` ($\theta(s) = s\xi'(s) - \xi(s)$), termwise
   derivatives on $[-1, 1]$, convexity on $[0, 1]$, integration by parts
   $\int_0^1 t\xi''(t)\,dt = \xi'(1) - \xi(1)$, and `IsGenericPSpinWeights` via Stone–Weierstrass.
2. **Continuous-measure Parisi functional & strict convexity**:
   `ParisiMeasure`, `parisiCDF`, `parisiDiracZero`, `parisiDiracOne`, `parisiTerminal`,
   `parisiStepOp` (reusing `parisiLogMoment` from `GuerraInterpolation`), `parisiDyadicBackward`,
   `parisiDyadicInit`, `parisiInit`, `SatisfiesParisiPDE`, `satisfiesParisiPDE_diracZero`,
   `parisiFunctional`, `parisiVariationalInf`, exact $\delta_0$ and $\beta = 0$ evaluations,
   `IsStrictlyConvexParisiFunctional` (reusing `ProbabilityMeasure.convexComb`),
   `parisiMomentEnergy`, uniqueness of minimizers, positive second moment away from $\delta_0$, and
   $\partial_{\beta_p^2} \mathcal{P}_{\beta, 0}(\delta_0)$.

## Main declarations

- `ProbabilityTheory.IsAdmissiblePSpinWeights`, `ProbabilityTheory.pSpinCovSeries`,
  `ProbabilityTheory.pSpinCovDeriv`, `ProbabilityTheory.pSpinCovSecondDeriv`,
  `ProbabilityTheory.pSpinCovTheta`, `ProbabilityTheory.hasDerivAt_pSpinCovSeries`,
  `ProbabilityTheory.hasDerivAt_pSpinCovDeriv`, `ProbabilityTheory.continuousOn_pSpinCovSeries`,
  `ProbabilityTheory.convexOn_Icc_pSpinCovSeries`,
  `ProbabilityTheory.integral_mul_pSpinCovSecondDeriv_Icc`,
  `ProbabilityTheory.IsGenericPSpinWeights`,
  `ProbabilityTheory.isGenericPSpinWeights_of_forall_ne_zero`,
  `ProbabilityTheory.isGenericPSpinWeights_scaled_quarter_pow`,
  `ProbabilityTheory.two_mul_log_two_lt_pSpinCovSeries_scaled_quarter_pow`,
  `ProbabilityTheory.not_isGenericPSpinWeights_zero`,
  `ProbabilityTheory.IsGenericPSpinWeights.pSpinCovSeries_one_pos`.
- `ProbabilityTheory.ParisiMeasure`, `ProbabilityTheory.parisiCDF`,
  `ProbabilityTheory.parisiDiracZero`, `ProbabilityTheory.parisiDiracOne`,
  `ProbabilityTheory.parisiDiracZero_ne_parisiDiracOne`, `ProbabilityTheory.parisiTerminal`,
  `ProbabilityTheory.parisiStepOp`, `ProbabilityTheory.parisiDyadicBackward`,
  `ProbabilityTheory.parisiDyadicInit`, `ProbabilityTheory.parisiInit`,
  `ProbabilityTheory.SatisfiesParisiPDE`, `ProbabilityTheory.satisfiesParisiPDE_diracZero`,
  `ProbabilityTheory.not_satisfiesParisiPDE_zero`,
  `ProbabilityTheory.not_satisfiesParisiPDE_piecewise_const`,
  `ProbabilityTheory.eq_parisiTerminal_of_satisfiesParisiPDE_zero`,
  `ProbabilityTheory.parisiFunctional`, `ProbabilityTheory.parisiVariationalInf`,
  `ProbabilityTheory.parisiFunctional_diracZero`,
  `ProbabilityTheory.parisiFunctional_zero_weights`,
  `ProbabilityTheory.parisiVariationalInf_zero_weights`,
  `ProbabilityTheory.IsStrictlyConvexParisiFunctional`,
  `ProbabilityTheory.not_isStrictlyConvexParisiFunctional_zero`,
  `ProbabilityTheory.parisiMomentEnergy`, `ProbabilityTheory.continuous_parisiMomentEnergy`,
  `ProbabilityTheory.isStrictlyConvexParisiFunctional_parisiMomentEnergy`,
  `ProbabilityTheory.existsUnique_minimizer_of_continuous_strictlyConvex`,
  `ProbabilityTheory.pos_integral_sq_of_ne_parisiDiracZero`,
  `ProbabilityTheory.sqrt_two_mul_cov_mul_log_two_lt_parisiFunctional_diracZero`,
  `ProbabilityTheory.hasDerivWithinAt_parisiFunctional_zero_diracZero_sq`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Admissible Mixed $p$-Spin Weights and Covariance Power Series -/

section AdmissibleWeightsAndCovariance

/-- Admissibility condition $\sum_{p=2}^\infty 2^p \beta_p^2 < \infty$ on a real interaction weight
sequence $\beta : \mathbb{N} \to \mathbb{R}$, indexed over $p = k + 2$ ($k \in \mathbb{N}$). -/
def IsAdmissiblePSpinWeights (β : ℕ → ℝ) : Prop :=
  Summable fun k : ℕ ↦ (2 : ℝ) ^ (k + 2) * (β (k + 2)) ^ 2

lemma isAdmissiblePSpinWeights_def (β : ℕ → ℝ) :
    IsAdmissiblePSpinWeights β =
      Summable (fun k : ℕ ↦ (2 : ℝ) ^ (k + 2) * (β (k + 2)) ^ 2) := rfl

@[simp, grind =]
lemma isAdmissiblePSpinWeights_iff {β : ℕ → ℝ} :
    IsAdmissiblePSpinWeights β ↔
      Summable fun k : ℕ ↦ (2 : ℝ) ^ (k + 2) * (β (k + 2)) ^ 2 := Iff.rfl

/-- Scalar rescaling $c \cdot \beta$ preserves `IsAdmissiblePSpinWeights`. -/
theorem IsAdmissiblePSpinWeights.const_smul {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) (c : ℝ) :
    IsAdmissiblePSpinWeights (c • β) := by
  rw [isAdmissiblePSpinWeights_iff]
  convert hβ.mul_left (c ^ 2) using 2 with k
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Pointwise scalar multiplication `fun p ↦ c * β p` preserves `IsAdmissiblePSpinWeights`. -/
theorem IsAdmissiblePSpinWeights.const_mul {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) (c : ℝ) :
    IsAdmissiblePSpinWeights (fun p ↦ c * β p) :=
  hβ.const_smul c

/-- The identically zero interaction weight profile is admissible. -/
theorem isAdmissiblePSpinWeights_zero : IsAdmissiblePSpinWeights 0 := by
  simp [isAdmissiblePSpinWeights_iff]

/-- The geometric interaction weight profile $\beta_p = 4^{-p}$ is admissible. -/
theorem isAdmissiblePSpinWeights_quarter_pow :
    IsAdmissiblePSpinWeights (fun p : ℕ ↦ ((1 : ℝ) / 4) ^ p) := by
  rw [isAdmissiblePSpinWeights_iff]
  have heq : (fun k : ℕ ↦ (2 : ℝ) ^ (k + 2) * (((1 : ℝ) / 4) ^ (k + 2)) ^ 2) =
      fun k : ℕ ↦ ((1 : ℝ) / 8) ^ (k + 2) := by
    ext k; rw [← pow_mul, mul_comm (k + 2) 2, pow_mul, ← mul_pow]; norm_num
  rw [heq]
  exact (summable_nat_add_iff 2).mpr (summable_geometric_of_lt_one (by positivity) (by norm_num))

/-- The constant unit weight profile $\beta_p = 1$ fails `IsAdmissiblePSpinWeights`. -/
theorem not_isAdmissiblePSpinWeights_const_one : ¬ IsAdmissiblePSpinWeights (fun _ ↦ 1) := by
  rw [isAdmissiblePSpinWeights_iff]
  intro h
  have hge : ∀ k : ℕ, (1 : ℝ) ≤ (2 : ℝ) ^ (k + 2) * (1 : ℝ) ^ 2 := fun k ↦ by
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k + 2)]
  exact absurd (le_of_tendsto_of_tendsto tendsto_const_nhds h.tendsto_atTop_zero
    (Eventually.of_forall hge)) (by norm_num)

/-- Covariance power series $\xi(s) = \sum_{p=2}^\infty \beta_p^2 s^p$. -/
noncomputable def pSpinCovSeries (β : ℕ → ℝ) (s : ℝ) : ℝ :=
  ∑' k : ℕ, (β (k + 2)) ^ 2 * s ^ (k + 2)

lemma pSpinCovSeries_def (β : ℕ → ℝ) (s : ℝ) :
    pSpinCovSeries β s = ∑' k : ℕ, (β (k + 2)) ^ 2 * s ^ (k + 2) := rfl

/-- First derivative series $\xi'(s) = \sum_{p=2}^\infty p \beta_p^2 s^{p-1}$. -/
noncomputable def pSpinCovDeriv (β : ℕ → ℝ) (s : ℝ) : ℝ :=
  ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * (β (k + 2)) ^ 2 * s ^ (k + 1)

lemma pSpinCovDeriv_def (β : ℕ → ℝ) (s : ℝ) :
    pSpinCovDeriv β s = ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * (β (k + 2)) ^ 2 * s ^ (k + 1) := rfl

/-- Second derivative series $\xi''(s) = \sum_{p=2}^\infty p(p - 1) \beta_p^2 s^{p-2}$. -/
noncomputable def pSpinCovSecondDeriv (β : ℕ → ℝ) (s : ℝ) : ℝ :=
  ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (β (k + 2)) ^ 2 * s ^ k

lemma pSpinCovSecondDeriv_def (β : ℕ → ℝ) (s : ℝ) :
    pSpinCovSecondDeriv β s =
      ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (β (k + 2)) ^ 2 * s ^ k := rfl

/-- Legendre-dual covariance series $\theta(s) = s \xi'(s) - \xi(s)$. -/
noncomputable def pSpinCovTheta (β : ℕ → ℝ) (s : ℝ) : ℝ :=
  s * pSpinCovDeriv β s - pSpinCovSeries β s

lemma pSpinCovTheta_def (β : ℕ → ℝ) (s : ℝ) :
    pSpinCovTheta β s = s * pSpinCovDeriv β s - pSpinCovSeries β s := rfl

@[simp, grind =] lemma pSpinCovSeries_zero_left (s : ℝ) : pSpinCovSeries 0 s = 0 := by
  simp [pSpinCovSeries_def]

@[simp, grind =] lemma pSpinCovSeries_zero_right (β : ℕ → ℝ) : pSpinCovSeries β 0 = 0 := by
  simp [pSpinCovSeries_def]

lemma pSpinCovSeries_one (β : ℕ → ℝ) : pSpinCovSeries β 1 = ∑' k : ℕ, (β (k + 2)) ^ 2 := by
  simp [pSpinCovSeries_def]

@[simp, grind =] lemma pSpinCovDeriv_zero_left (s : ℝ) : pSpinCovDeriv 0 s = 0 := by
  simp [pSpinCovDeriv_def]

@[simp, grind =] lemma pSpinCovDeriv_zero_right (β : ℕ → ℝ) : pSpinCovDeriv β 0 = 0 := by
  simp [pSpinCovDeriv_def]

@[simp, grind =] lemma pSpinCovSecondDeriv_zero_left (s : ℝ) : pSpinCovSecondDeriv 0 s = 0 := by
  simp [pSpinCovSecondDeriv_def]

@[simp, grind =] lemma pSpinCovSecondDeriv_zero_right (β : ℕ → ℝ) :
    pSpinCovSecondDeriv β 0 = 2 * (β 2) ^ 2 := by
  rw [pSpinCovSecondDeriv_def, tsum_eq_single 0]
  · push_cast; ring
  · intro k hk; simp [zero_pow hk]

@[simp, grind =] lemma pSpinCovTheta_zero_left (s : ℝ) : pSpinCovTheta 0 s = 0 := by
  simp [pSpinCovTheta_def]

@[simp, grind =] lemma pSpinCovTheta_zero_right (β : ℕ → ℝ) : pSpinCovTheta β 0 = 0 := by
  simp [pSpinCovTheta_def]

/-- Quadratic homogeneity of `pSpinCovSeries` under scalar rescaling of weights. -/
theorem pSpinCovSeries_smul (c : ℝ) (β : ℕ → ℝ) (s : ℝ) :
    pSpinCovSeries (c • β) s = c ^ 2 * pSpinCovSeries β s := by
  rw [pSpinCovSeries_def, pSpinCovSeries_def, ← tsum_mul_left]
  congr 1; ext k; simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Quadratic homogeneity of `pSpinCovDeriv` under scalar rescaling of weights. -/
theorem pSpinCovDeriv_smul (c : ℝ) (β : ℕ → ℝ) (s : ℝ) :
    pSpinCovDeriv (c • β) s = c ^ 2 * pSpinCovDeriv β s := by
  rw [pSpinCovDeriv_def, pSpinCovDeriv_def, ← tsum_mul_left]
  congr 1; ext k; simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Quadratic homogeneity of `pSpinCovSecondDeriv` under scalar rescaling of weights. -/
theorem pSpinCovSecondDeriv_smul (c : ℝ) (β : ℕ → ℝ) (s : ℝ) :
    pSpinCovSecondDeriv (c • β) s = c ^ 2 * pSpinCovSecondDeriv β s := by
  rw [pSpinCovSecondDeriv_def, pSpinCovSecondDeriv_def, ← tsum_mul_left]
  congr 1; ext k; simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma nat_mul_succ_nine_pow_le (k : ℕ) : (k + 2) * (k + 1) * 9 ^ k ≤ 4 * 16 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    match k with
    | 0 => decide
    | 1 => decide
    | m + 2 =>
      have hlin : 9 * (m + 5) ≤ 16 * (m + 3) := by omega
      have ih' : (m + 4) * (m + 3) * 9 ^ (m + 2) ≤ 4 * 16 ^ (m + 2) := ih
      calc (m + 5) * (m + 4) * 9 ^ (m + 3)
        _ = (9 * (m + 5)) * ((m + 4) * 9 ^ (m + 2)) := by ring
        _ ≤ (16 * (m + 3)) * ((m + 4) * 9 ^ (m + 2)) := Nat.mul_le_mul_right _ hlin
        _ = 16 * ((m + 4) * (m + 3) * 9 ^ (m + 2)) := by ring
        _ ≤ 16 * (4 * 16 ^ (m + 2)) := Nat.mul_le_mul_left 16 ih'
        _ = 4 * 16 ^ (m + 3) := by ring

private lemma nat_mul_succ_le_two_pow (k : ℕ) : (k + 2) * (k + 1) ≤ 2 ^ (k + 2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases k with _ | _ | k
    · decide
    · decide
    · have hk : 2 * (k + 4) ≤ (k + 4) * (k + 3) := by nlinarith
      have ih' : (k + 4) * (k + 3) ≤ 2 ^ (k + 4) := ih
      calc (k + 5) * (k + 4) = (k + 4) * (k + 3) + 2 * (k + 4) := by ring
        _ ≤ 2 ^ (k + 4) + 2 ^ (k + 4) := Nat.add_le_add ih' (hk.trans ih')
        _ = 2 ^ (k + 5) := by ring

private lemma mul_succ_nine_div_eight_pow_le (k : ℕ) :
    ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * ((9 : ℝ) / 8) ^ k ≤ (2 : ℝ) ^ (k + 2) := by
  have hnat : (((k + 2) * (k + 1) * 9 ^ k : ℕ) : ℝ) ≤ ((4 * 16 ^ k : ℕ) : ℝ) := by
    exact_mod_cast nat_mul_succ_nine_pow_le k
  push_cast at hnat ⊢
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < (8 : ℝ) ^ k)]
  calc ((k : ℝ) + 2) * ((k : ℝ) + 1) * (9 : ℝ) ^ k ≤ 4 * (16 : ℝ) ^ k := hnat
    _ = (2 : ℝ) ^ (k + 2) * (8 : ℝ) ^ k := by
      rw [pow_add, mul_right_comm, ← mul_pow]; norm_num; ring

/-- Admissible weights satisfy $\sum_{p=2}^\infty \beta_p^2 < \infty$. -/
theorem IsAdmissiblePSpinWeights.summable_sq {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) :
    Summable fun k : ℕ ↦ (β (k + 2)) ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hβ
  nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k + 2), sq_nonneg (β (k + 2))]

/-- Admissible weights are absolutely summable: $\sum_{p=2}^\infty |\beta_p| < \infty$. -/
theorem IsAdmissiblePSpinWeights.summable_abs {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) :
    Summable fun k : ℕ ↦ |β (k + 2)| := by
  have hhalf : Summable fun k : ℕ ↦ ((1 : ℝ) / 2) ^ (k + 2) :=
    (summable_nat_add_iff 2).mpr (summable_geometric_of_lt_one (by positivity) (by norm_num))
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
    ((hβ.add hhalf).mul_left (1 / 2))
  set r : ℝ := (Real.sqrt 2) ^ (k + 2)
  set rInv : ℝ := ((Real.sqrt 2)⁻¹) ^ (k + 2)
  have hr2 : r ^ 2 = (2 : ℝ) ^ (k + 2) := by
    rw [← pow_mul, mul_comm (k + 2) 2, pow_mul, Real.sq_sqrt (by positivity)]
  have hri2 : rInv ^ 2 = ((1 : ℝ) / 2) ^ (k + 2) := by
    rw [← pow_mul, mul_comm (k + 2) 2, pow_mul, inv_pow, Real.sq_sqrt (by positivity), one_div]
  have hrm : r * rInv = 1 := by rw [← mul_pow, mul_inv_cancel₀ (by positivity), one_pow]
  have h0 : 0 ≤ (r * |β (k + 2)| - rInv) ^ 2 := sq_nonneg _
  have h1 : (r * |β (k + 2)| - rInv) ^ 2 =
      r ^ 2 * |β (k + 2)| ^ 2 - 2 * (r * rInv) * |β (k + 2)| + rInv ^ 2 := by ring
  rw [h1, hr2, sq_abs, hrm, hri2] at h0; linarith

/-- Summability of the covariance power series $\xi(s)$ on $|s| \le 1$. -/
theorem IsAdmissiblePSpinWeights.summable_covSeries {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {s : ℝ} (hs : |s| ≤ 1) : Summable fun k : ℕ ↦ (β (k + 2)) ^ 2 * s ^ (k + 2) := by
  refine Summable.of_norm_bounded hβ.summable_sq fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) hs)

/-- Summability of the first derivative series $\xi'(s)$ on $|s| \le 1$. -/
theorem IsAdmissiblePSpinWeights.summable_covDeriv {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {s : ℝ} (hs : |s| ≤ 1) :
    Summable fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * (β (k + 2)) ^ 2 * s ^ (k + 1) := by
  refine Summable.of_norm_bounded hβ fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (sq_nonneg _), abs_pow]
  have hk : ((k + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
    exact_mod_cast (Nat.le_mul_of_pos_right (k + 2) (by omega : 0 < k + 1)).trans
      (nat_mul_succ_le_two_pow k)
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hs)).trans
    (mul_le_mul_of_nonneg_right hk (sq_nonneg _))

/-- Summability of the second derivative series $\xi''(s)$ on $|s| \le 1$. -/
theorem IsAdmissiblePSpinWeights.summable_covSecondDeriv {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) {s : ℝ} (hs : |s| ≤ 1) :
    Summable fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (β (k + 2)) ^ 2 * s ^ k := by
  refine Summable.of_norm_bounded hβ fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (sq_nonneg _), abs_pow]
  have hk : ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
    exact_mod_cast nat_mul_succ_le_two_pow k
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hs)).trans
    (mul_le_mul_of_nonneg_right hk (sq_nonneg _))

/-- Termwise first derivative $\xi'(s)$ of `pSpinCovSeries` on $|s| \le 1$. -/
theorem hasDerivAt_pSpinCovSeries {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) {s : ℝ}
    (hs : |s| ≤ 1) : HasDerivAt (pSpinCovSeries β) (pSpinCovDeriv β s) s := by
  rw [show pSpinCovSeries β = fun z ↦ ∑' k : ℕ, (β (k + 2)) ^ 2 * z ^ (k + 2) from rfl,
    pSpinCovDeriv_def]
  refine hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℝ) (9 / 8)) (y₀ := 0)
    (g := fun k z ↦ (β (k + 2)) ^ 2 * z ^ (k + 2))
    (g' := fun k z ↦ ((k + 2 : ℕ) : ℝ) * (β (k + 2)) ^ 2 * z ^ (k + 1))
    (hβ.mul_left (9 / 8)) Metric.isOpen_ball (convex_ball 0 (9 / 8)).isPreconnected
    (fun k y _ ↦ by convert (hasDerivAt_pow (k + 2) y).const_mul ((β (k + 2)) ^ 2) using 1
                    push_cast; ring)
    (fun k y hy ↦ ?_) (Metric.mem_ball_self (by norm_num)) (by simp)
    (by simpa [Real.dist_eq] using lt_of_le_of_lt hs (by norm_num))
  have hy' : |y| ≤ 9 / 8 := le_of_lt (by simpa [Real.dist_eq] using hy)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (sq_nonneg _), abs_pow]
  have hpow : |y| ^ (k + 1) ≤ ((9 : ℝ) / 8) ^ (k + 1) := pow_le_pow_left₀ (abs_nonneg _) hy' (k + 1)
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hbound := mul_succ_nine_div_eight_pow_le k
  calc ((k + 2 : ℕ) : ℝ) * (β (k + 2)) ^ 2 * |y| ^ (k + 1)
    _ ≤ ((k + 2 : ℕ) : ℝ) * (β (k + 2)) ^ 2 * ((9 : ℝ) / 8) ^ (k + 1) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (9 / 8) * (((k + 2 : ℕ) : ℝ) * 1 * ((9 : ℝ) / 8) ^ k) * (β (k + 2)) ^ 2 := by ring
    _ ≤ (9 / 8) * (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * ((9 : ℝ) / 8) ^ k) *
        (β (k + 2)) ^ 2 := by gcongr
    _ ≤ (9 / 8) * ((2 : ℝ) ^ (k + 2) * (β (k + 2)) ^ 2) := by nlinarith [sq_nonneg (β (k + 2))]

/-- Termwise second derivative $\xi''(s)$ of `pSpinCovDeriv` on $|s| \le 1$. -/
theorem hasDerivAt_pSpinCovDeriv {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) {s : ℝ}
    (hs : |s| ≤ 1) : HasDerivAt (pSpinCovDeriv β) (pSpinCovSecondDeriv β s) s := by
  rw [show pSpinCovDeriv β =
    fun z ↦ ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * (β (k + 2)) ^ 2 * z ^ (k + 1) from rfl,
    pSpinCovSecondDeriv_def]
  refine hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℝ) (9 / 8)) (y₀ := 0)
    (g := fun k z ↦ ((k + 2 : ℕ) : ℝ) * (β (k + 2)) ^ 2 * z ^ (k + 1))
    (g' := fun k z ↦ ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (β (k + 2)) ^ 2 * z ^ k)
    hβ Metric.isOpen_ball (convex_ball 0 (9 / 8)).isPreconnected
    (fun k y _ ↦ by
      convert (hasDerivAt_pow (k + 1) y).const_mul (((k + 2 : ℕ) : ℝ) * (β (k + 2)) ^ 2) using 1
      push_cast; ring)
    (fun k y hy ↦ ?_) (Metric.mem_ball_self (by norm_num)) (by simp)
    (by simpa [Real.dist_eq] using lt_of_le_of_lt hs (by norm_num))
  have hy' : |y| ≤ 9 / 8 := le_of_lt (by simpa [Real.dist_eq] using hy)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (sq_nonneg _), abs_pow]
  have hpow : |y| ^ k ≤ ((9 : ℝ) / 8) ^ k := pow_le_pow_left₀ (abs_nonneg _) hy' k
  have hbound := mul_succ_nine_div_eight_pow_le k
  calc ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (β (k + 2)) ^ 2 * |y| ^ k
    _ ≤ ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (β (k + 2)) ^ 2 * ((9 : ℝ) / 8) ^ k :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * ((9 : ℝ) / 8) ^ k) * (β (k + 2)) ^ 2 := by ring
    _ ≤ (2 : ℝ) ^ (k + 2) * (β (k + 2)) ^ 2 := mul_le_mul_of_nonneg_right hbound (sq_nonneg _)

/-- Continuity of `pSpinCovSeries` on $[-1, 1]$. -/
theorem continuousOn_pSpinCovSeries {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) :
    ContinuousOn (pSpinCovSeries β) (Set.Icc (-1) 1) :=
  fun _ hs ↦ (hasDerivAt_pSpinCovSeries hβ (abs_le.mpr hs)).continuousAt.continuousWithinAt

/-- Continuity of `pSpinCovDeriv` on $[-1, 1]$. -/
theorem continuousOn_pSpinCovDeriv {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) :
    ContinuousOn (pSpinCovDeriv β) (Set.Icc (-1) 1) :=
  fun _ hs ↦ (hasDerivAt_pSpinCovDeriv hβ (abs_le.mpr hs)).continuousAt.continuousWithinAt

/-- Continuity of `pSpinCovSecondDeriv` on $[-1, 1]$. -/
theorem continuousOn_pSpinCovSecondDeriv {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) :
    ContinuousOn (pSpinCovSecondDeriv β) (Set.Icc (-1) 1) := by
  refine continuousOn_tsum (fun k ↦ (by fun_prop : Continuous _).continuousOn) hβ fun k s hs ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (sq_nonneg _), abs_pow]
  have hk : ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
    exact_mod_cast nat_mul_succ_le_two_pow k
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) (abs_le.mpr hs))).trans
    (mul_le_mul_of_nonneg_right hk (sq_nonneg _))

/-- Nonnegativity of `pSpinCovSeries` on $[0, \infty)$. -/
theorem pSpinCovSeries_nonneg {β : ℕ → ℝ} {q : ℝ} (hq : 0 ≤ q) : 0 ≤ pSpinCovSeries β q :=
  tsum_nonneg fun _ ↦ by positivity

/-- Nonnegativity of `pSpinCovDeriv` on $[0, \infty)$. -/
theorem pSpinCovDeriv_nonneg {β : ℕ → ℝ} {q : ℝ} (hq : 0 ≤ q) : 0 ≤ pSpinCovDeriv β q :=
  tsum_nonneg fun _ ↦ by positivity

/-- Nonnegativity of `pSpinCovSecondDeriv` on $[0, \infty)$. -/
theorem pSpinCovSecondDeriv_nonneg {β : ℕ → ℝ} {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ pSpinCovSecondDeriv β q :=
  tsum_nonneg fun _ ↦ by positivity

/-- Nonnegativity $\xi(1) \ge 0$ at unit overlap. -/
theorem pSpinCovSeries_one_nonneg (β : ℕ → ℝ) : 0 ≤ pSpinCovSeries β 1 :=
  pSpinCovSeries_nonneg zero_le_one

/-- Nonnegativity $\xi'(1) \ge 0$ at unit overlap. -/
theorem pSpinCovDeriv_one_nonneg (β : ℕ → ℝ) : 0 ≤ pSpinCovDeriv β 1 :=
  pSpinCovDeriv_nonneg zero_le_one

/-- Monotonicity of `pSpinCovDeriv` on $[0, 1]$ for admissible weights. -/
theorem monotoneOn_pSpinCovDeriv {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) :
    MonotoneOn (pSpinCovDeriv β) (Set.Icc 0 1) := fun s hs t ht hst ↦
  (hβ.summable_covDeriv (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩)).tsum_le_tsum
    (fun _ ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hst _) (by positivity))
    (hβ.summable_covDeriv (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩))

/-- Convexity of the mixed $p$-spin covariance power series $\xi$ on $[0, 1]$. -/
theorem convexOn_Icc_pSpinCovSeries {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (pSpinCovSeries β) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
    (f' := pSpinCovDeriv β) (f'' := pSpinCovSecondDeriv β)
    ((continuousOn_pSpinCovSeries hβ).mono (Set.Icc_subset_Icc (by norm_num) le_rfl))
    (fun q hq ↦ (hasDerivAt_pSpinCovSeries hβ
      (abs_le.mpr ⟨by linarith [(interior_subset hq).1], (interior_subset hq).2⟩)).hasDerivWithinAt)
    (fun q hq ↦ (hasDerivAt_pSpinCovDeriv hβ
      (abs_le.mpr ⟨by linarith [(interior_subset hq).1], (interior_subset hq).2⟩)).hasDerivWithinAt)
    (fun q hq ↦ pSpinCovSecondDeriv_nonneg (interior_subset hq).1)

/-- Nonnegativity $\theta(q) = q \xi'(q) - \xi(q) \ge 0$ on $[0, 1]$ for admissible weights. -/
theorem pSpinCovTheta_nonneg {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) : 0 ≤ pSpinCovTheta β q := by
  have hq : |q| ≤ 1 := abs_le.mpr ⟨by linarith, hq1⟩
  rw [pSpinCovTheta_def, pSpinCovDeriv_def, ← tsum_mul_left, pSpinCovSeries_def,
    ← ((hβ.summable_covDeriv hq).mul_left q).tsum_sub (hβ.summable_covSeries hq)]
  refine tsum_nonneg fun k ↦ ?_
  have heq : q * (((k + 2 : ℕ) : ℝ) * (β (k + 2)) ^ 2 * q ^ (k + 1)) -
      (β (k + 2)) ^ 2 * q ^ (k + 2) =
      ((k + 1 : ℕ) : ℝ) * (β (k + 2)) ^ 2 * q ^ (k + 2) := by push_cast; ring
  rw [heq]; positivity

/-- Integration-by-parts identity $\int_0^1 t \xi''(t) \, dt = \xi'(1) - \xi(1)$. -/
theorem integral_mul_pSpinCovSecondDeriv_Icc {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) :
    ∫ t in Set.Icc (0 : ℝ) 1, t * pSpinCovSecondDeriv β t =
      pSpinCovDeriv β 1 - pSpinCovSeries β 1 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hcont : ContinuousOn (fun t ↦ t * pSpinCovSecondDeriv β t) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_id.mul ((continuousOn_pSpinCovSecondDeriv hβ).mono
      (Set.Icc_subset_Icc (by norm_num) le_rfl))
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (pSpinCovTheta β) (t * pSpinCovSecondDeriv β t) t := by
    rw [Set.uIcc_of_le zero_le_one]; intro t ht
    have htabs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    have hd := ((hasDerivAt_id t).mul (hasDerivAt_pSpinCovDeriv hβ htabs)).sub
      (hasDerivAt_pSpinCovSeries hβ htabs)
    convert hd using 1
    · ext s; rfl
    · simp only [id_eq]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp [pSpinCovTheta_def]

/-- Generating monomial set $\{1\} \cup \{s^p : p \ge 2, \beta_p \ne 0\} \subseteq
C([-1, 1], \mathbb{R})$ of a mixed $p$-spin weight sequence. -/
def pSpinMonomialSet (β : ℕ → ℝ) : Set C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  {1} ∪ {g | ∃ k : ℕ, β (k + 2) ≠ 0 ∧ g = ⟨fun x : Set.Icc (-1 : ℝ) 1 ↦ (x : ℝ) ^ (k + 2),
    continuous_subtype_val.pow (k + 2)⟩}

lemma pSpinMonomialSet_def (β : ℕ → ℝ) :
    pSpinMonomialSet β = {1} ∪ {g | ∃ k : ℕ, β (k + 2) ≠ 0 ∧
      g = ⟨fun x : Set.Icc (-1 : ℝ) 1 ↦ (x : ℝ) ^ (k + 2),
        continuous_subtype_val.pow (k + 2)⟩} := rfl

@[simp] lemma one_mem_pSpinMonomialSet (β : ℕ → ℝ) :
    (1 : C(Set.Icc (-1 : ℝ) 1, ℝ)) ∈ pSpinMonomialSet β := Or.inl rfl

/-- Generic mixed $p$-spin weights: admissible weights whose active monomials together with `1`
span a norm-dense subspace of $C([-1, 1], \mathbb{R})$. -/
def IsGenericPSpinWeights (β : ℕ → ℝ) : Prop :=
  IsAdmissiblePSpinWeights β ∧
    Dense (Submodule.span ℝ (pSpinMonomialSet β) : Set C(Set.Icc (-1 : ℝ) 1, ℝ))

lemma isGenericPSpinWeights_def (β : ℕ → ℝ) :
    IsGenericPSpinWeights β = (IsAdmissiblePSpinWeights β ∧
      Dense (Submodule.span ℝ (pSpinMonomialSet β) : Set C(Set.Icc (-1 : ℝ) 1, ℝ))) := rfl

@[simp, grind =] lemma isGenericPSpinWeights_iff {β : ℕ → ℝ} :
    IsGenericPSpinWeights β ↔ IsAdmissiblePSpinWeights β ∧
      Dense (Submodule.span ℝ (pSpinMonomialSet β) : Set C(Set.Icc (-1 : ℝ) 1, ℝ)) := Iff.rfl

/-- Every admissible weight sequence with $\beta_p \ne 0$ for all $p \ge 2$ is generic. -/
theorem isGenericPSpinWeights_of_forall_ne_zero {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (hne : ∀ k : ℕ, β (k + 2) ≠ 0) : IsGenericPSpinWeights β := by
  refine ⟨hβ, ?_⟩
  let xMap : C(Set.Icc (-1 : ℝ) 1, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hset : pSpinMonomialSet β = {1} ∪ range (fun k : ℕ ↦ xMap ^ (k + 2)) := by
    ext g; simp only [pSpinMonomialSet_def, mem_union, mem_singleton_iff, Set.mem_ofPred_eq,
      Set.mem_range]
    refine or_congr Iff.rfl ⟨fun ⟨k, _, hg⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hg⟩ ↦ ⟨k, hne k, ?_⟩⟩
    · rw [hg]; ext x; rfl
    · rw [← hg]; ext x; rfl
  let S := Submodule.span ℝ (pSpinMonomialSet β)
  have hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := fun a ha b hb ↦ by
    refine Submodule.span_induction (fun f hf ↦ ?_) (by simp)
      (fun f₁ f₂ _ _ h₁ h₂ ↦ by rw [add_mul]; exact S.add_mem h₁ h₂)
      (fun r f _ hf ↦ by rw [smul_mul_assoc]; exact S.smul_mem r hf) ha
    refine Submodule.span_induction (fun g hg ↦ ?_) (by simp)
      (fun g₁ g₂ _ _ h₁ h₂ ↦ by rw [mul_add]; exact S.add_mem h₁ h₂)
      (fun r g _ hg ↦ by rw [mul_smul_comm]; exact S.smul_mem r hg) hb
    rw [hset] at hf hg
    rcases hf with rfl | ⟨k₁, rfl⟩ <;> rcases hg with rfl | ⟨k₂, rfl⟩
    · rw [one_mul]; exact Submodule.subset_span (hset.symm ▸ Or.inl rfl)
    · rw [one_mul]; exact Submodule.subset_span (hset.symm ▸ Or.inr ⟨k₂, rfl⟩)
    · rw [mul_one]; exact Submodule.subset_span (hset.symm ▸ Or.inr ⟨k₁, rfl⟩)
    · rw [← pow_add, show (k₁ + 2) + (k₂ + 2) = (k₁ + k₂ + 2) + 2 by omega]
      exact Submodule.subset_span (hset.symm ▸ Or.inr ⟨k₁ + k₂ + 2, rfl⟩)
  let A : Subalgebra ℝ C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    { S with
      one_mem' := Submodule.subset_span (Or.inl rfl)
      mul_mem' := fun {a b} ha hb ↦ hmul a ha b hb
      algebraMap_mem' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact S.smul_mem r (Submodule.subset_span (Or.inl rfl)) }
  have hsep : A.SeparatesPoints := fun x y hxy ↦
    ⟨xMap ^ 3, ⟨xMap ^ 3, Submodule.subset_span (hset.symm ▸ Or.inr ⟨1, rfl⟩), rfl⟩,
      fun h ↦ hxy (Subtype.ext ((Odd.strictMono_pow (by decide : Odd 3)).injective h))⟩
  have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  rw [dense_iff_closure_eq, show closure (S : Set C(Set.Icc (-1 : ℝ) 1, ℝ)) =
    (A.topologicalClosure : Set _) from A.topologicalClosure_coe.symm, htop]; rfl

/-- Explicit geometric weight sequence $\beta_p = 32 \cdot 4^{-p}$ satisfying
`IsGenericPSpinWeights`. -/
theorem isGenericPSpinWeights_scaled_quarter_pow :
    IsGenericPSpinWeights (fun p ↦ 32 * (1 / 4 : ℝ) ^ p) :=
  isGenericPSpinWeights_of_forall_ne_zero (isAdmissiblePSpinWeights_quarter_pow.const_mul 32)
    fun _ ↦ by positivity

/-- Explicit geometric weight sequence $\beta_p = 32 \cdot 4^{-p}$ satisfies the low-temperature
covariance condition $2 \log 2 < \xi(1)$. -/
theorem two_mul_log_two_lt_pSpinCovSeries_scaled_quarter_pow :
    2 * Real.log 2 < pSpinCovSeries (fun p ↦ 32 * (1 / 4 : ℝ) ^ p) 1 := by
  have hadm := isAdmissiblePSpinWeights_quarter_pow.const_mul 32
  rw [pSpinCovSeries_one]
  have hle := hadm.summable_sq.le_tsum (0 : ℕ) fun _ _ ↦ sq_nonneg _
  have hlog : 2 * Real.log 2 < 4 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact hlog.trans_le ((by norm_num : (4 : ℝ) = (32 * (1 / 4 : ℝ) ^ (0 + 2)) ^ 2).trans_le hle)

private lemma not_dense_span_singleton_one :
    ¬ Dense (Submodule.span ℝ ({1} : Set C(Set.Icc (-1 : ℝ) 1, ℝ)) :
      Set C(Set.Icc (-1 : ℝ) 1, ℝ)) := by
  intro hdense
  let xMap : C(Set.Icc (-1 : ℝ) 1, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hsub : (Submodule.span ℝ ({1} : Set C(Set.Icc (-1 : ℝ) 1, ℝ)) : Set _) ⊆
      {g : C(Set.Icc (-1 : ℝ) 1, ℝ) | g ⟨0, by norm_num, by norm_num⟩ =
        g ⟨1, by norm_num, by norm_num⟩} := fun g hg ↦ by
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hg; obtain ⟨r, rfl⟩ := hg; simp
  have hcl := isClosed_eq
    (continuous_eval_const (F := C(Set.Icc (-1 : ℝ) 1, ℝ)) ⟨0, by norm_num, by norm_num⟩)
    (continuous_eval_const (F := C(Set.Icc (-1 : ℝ) 1, ℝ)) ⟨1, by norm_num, by norm_num⟩)
  have heq := closure_minimal hsub hcl (hdense xMap)
  simp only [Set.mem_ofPred_eq, xMap, ContinuousMap.coe_mk] at heq; norm_num at heq

/-- Identically zero weights fail `IsGenericPSpinWeights`. -/
theorem not_isGenericPSpinWeights_zero : ¬ IsGenericPSpinWeights (fun _ ↦ 0) := by
  rintro ⟨_, hdense⟩
  have hset : pSpinMonomialSet (fun _ ↦ 0) = {1} := by ext g; simp [pSpinMonomialSet_def]
  exact not_dense_span_singleton_one (hset ▸ hdense)

/-- Every generic weight sequence has strictly positive unit-overlap covariance $\xi(1) > 0$. -/
theorem IsGenericPSpinWeights.pSpinCovSeries_one_pos {β : ℕ → ℝ} (hgen : IsGenericPSpinWeights β) :
    0 < pSpinCovSeries β 1 := by
  refine lt_of_le_of_ne (pSpinCovSeries_one_nonneg β) fun h0 ↦ ?_
  have hzero : ∀ k : ℕ, β (k + 2) = 0 := fun k ↦ by
    have hle := hgen.1.summable_sq.le_tsum k fun _ _ ↦ sq_nonneg _
    rw [← pSpinCovSeries_one, ← h0] at hle
    exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
  have hset : pSpinMonomialSet β = {1} := by ext g; simp [pSpinMonomialSet_def, hzero]
  exact not_dense_span_singleton_one (hset ▸ hgen.2)

end AdmissibleWeightsAndCovariance

/-! ### Continuous-Measure Parisi Functional and Strict Convexity -/

section ContinuousParisiFunctional

/-- Space $\mathcal{M}_{[0, 1]}$ of Borel probability measures on $[0, 1]$ with the weak-$*$
topology. -/
abbrev ParisiMeasure : Type := ProbabilityMeasure (Set.Icc (0 : ℝ) 1)

/-- Cumulative distribution function $\alpha_\zeta(t) = \zeta([0, t])$ of $\zeta \in
\mathcal{M}_{[0, 1]}$. -/
noncomputable def parisiCDF (ζ : ParisiMeasure) (t : ℝ) : ℝ :=
  (ζ : Measure (Set.Icc (0 : ℝ) 1)).real {u : Set.Icc (0 : ℝ) 1 | (u : ℝ) ≤ t}

lemma parisiCDF_def (ζ : ParisiMeasure) (t : ℝ) :
    parisiCDF ζ t =
      (ζ : Measure (Set.Icc (0 : ℝ) 1)).real {u : Set.Icc (0 : ℝ) 1 | (u : ℝ) ≤ t} := rfl

@[simp, grind =] lemma parisiCDF_one (ζ : ParisiMeasure) : parisiCDF ζ 1 = 1 := by
  have hset : {u : Set.Icc (0 : ℝ) 1 | (u : ℝ) ≤ 1} = Set.univ :=
    Set.eq_univ_of_forall fun u ↦ u.2.2
  simp [parisiCDF_def, hset]

lemma parisiCDF_of_lt_zero (ζ : ParisiMeasure) {t : ℝ} (ht : t < 0) : parisiCDF ζ t = 0 := by
  have hset : {u : Set.Icc (0 : ℝ) 1 | (u : ℝ) ≤ t} = ∅ :=
    Set.eq_empty_of_forall_notMem fun u hu ↦ not_le_of_gt (lt_of_lt_of_le ht u.2.1) hu
  simp [parisiCDF_def, hset]

/-- Replica-symmetric Dirac probability measure $\delta_0 \in \mathcal{M}_{[0, 1]}$. -/
noncomputable def parisiDiracZero : ParisiMeasure :=
  ⟨Measure.dirac ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, Measure.dirac.isProbabilityMeasure⟩

@[simp, grind =] lemma coe_parisiDiracZero :
    (parisiDiracZero : Measure (Set.Icc (0 : ℝ) 1)) =
      Measure.dirac ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ := rfl

/-- Dirac probability measure $\delta_1 \in \mathcal{M}_{[0, 1]}$. -/
noncomputable def parisiDiracOne : ParisiMeasure :=
  ⟨Measure.dirac ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩, Measure.dirac.isProbabilityMeasure⟩

@[simp, grind =] lemma coe_parisiDiracOne :
    (parisiDiracOne : Measure (Set.Icc (0 : ℝ) 1)) =
      Measure.dirac ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ := rfl

/-- Distinctness $\delta_0 \ne \delta_1$ in `ParisiMeasure`. -/
theorem parisiDiracZero_ne_parisiDiracOne : parisiDiracZero ≠ parisiDiracOne := by
  intro h
  have h1 := congr_arg (fun ζ : ParisiMeasure ↦
    ∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ∂(ζ : Measure _)) h
  rw [coe_parisiDiracZero, coe_parisiDiracOne] at h1; simp at h1

/-- Nontriviality of `ParisiMeasure`. -/
instance instNontrivialParisiMeasure : Nontrivial ParisiMeasure :=
  ⟨⟨parisiDiracZero, parisiDiracOne, parisiDiracZero_ne_parisiDiracOne⟩⟩

/-- For $\zeta = \delta_0$, $\alpha_{\delta_0}(t) = 1$ for all $t \ge 0$. -/
theorem parisiCDF_diracZero_of_nonneg {t : ℝ} (ht : 0 ≤ t) : parisiCDF parisiDiracZero t = 1 := by
  have hmeas : MeasurableSet {u : Set.Icc (0 : ℝ) 1 | (u : ℝ) ≤ t} :=
    (isClosed_le continuous_subtype_val continuous_const).measurableSet
  simp [parisiCDF_def, Measure.real, Measure.dirac_apply' _ hmeas, ht]

@[simp, grind =] lemma parisiCDF_diracZero_zero : parisiCDF parisiDiracZero 0 = 1 :=
  parisiCDF_diracZero_of_nonneg le_rfl

/-- Terminal boundary condition $\Phi(1, x) = \log(2\cosh x)$ of the backward Parisi PDE. -/
noncomputable def parisiTerminal (x : ℝ) : ℝ := Real.log (2 * Real.cosh x)

lemma parisiTerminal_def (x : ℝ) : parisiTerminal x = Real.log (2 * Real.cosh x) := rfl

@[simp, grind =] lemma parisiTerminal_zero : parisiTerminal 0 = Real.log 2 := by
  simp [parisiTerminal_def]

@[simp, grind =] lemma parisiTerminal_neg (x : ℝ) : parisiTerminal (-x) = parisiTerminal x := by
  simp [parisiTerminal_def, Real.cosh_neg]

/-- Derivative $\partial_x \log(2\cosh x) = \tanh x$ of `parisiTerminal`. -/
theorem hasDerivAt_parisiTerminal (x : ℝ) : HasDerivAt parisiTerminal (Real.tanh x) x := by
  have hd : HasDerivAt (fun y ↦ Real.log (2 * Real.cosh y))
      (2 * Real.sinh x / (2 * Real.cosh x)) x :=
    ((Real.hasDerivAt_cosh x).const_mul 2).log (by positivity)
  have hval : 2 * Real.sinh x / (2 * Real.cosh x) = Real.tanh x := by
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos x).ne']
  rw [show parisiTerminal = fun y ↦ Real.log (2 * Real.cosh y) from rfl, ← hval]; exact hd

/-- Single backward Hopf–Cole Gaussian convolution step, reusing `parisiLogMoment` when
$\alpha > 0$ and reducing to Gaussian expectation when $\alpha \le 0$. -/
noncomputable def parisiStepOp (α v : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < α then
    parisiLogMoment (gaussianReal 0 1) α fun z ↦ f (x + z * Real.sqrt v)
  else
    ∫ z, f (x + z * Real.sqrt v) ∂(gaussianReal 0 1)

lemma parisiStepOp_def (α v : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    parisiStepOp α v f x =
      if 0 < α then
        parisiLogMoment (gaussianReal 0 1) α fun z ↦ f (x + z * Real.sqrt v)
      else
        ∫ z, f (x + z * Real.sqrt v) ∂(gaussianReal 0 1) := rfl

@[simp, grind =] lemma parisiStepOp_zero_var (α : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    parisiStepOp α 0 f x = f x := by
  by_cases hα : 0 < α
  · simp [parisiStepOp_def, hα, parisiLogMoment_const hα.ne']
  · simp [parisiStepOp_def, hα]

@[simp, grind =] lemma parisiStepOp_zero_left (v : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    parisiStepOp 0 v f x = ∫ z, f (x + z * Real.sqrt v) ∂(gaussianReal 0 1) := by
  simp [parisiStepOp_def]

/-- Exact Hopf–Cole Gaussian convolution identity at $\alpha = 1$ for shifted `parisiTerminal`. -/
theorem parisiStepOp_one_terminal_add {v : ℝ} (hv : 0 ≤ v) (c x : ℝ) :
    parisiStepOp 1 v (fun y ↦ parisiTerminal y + c) x = parisiTerminal x + (c + v / 2) := by
  simp only [parisiStepOp_def, zero_lt_one, ↓reduceIte, parisiLogMoment_def]
  have hint : (fun z : ℝ ↦ Real.exp (1 * (parisiTerminal (x + z * Real.sqrt v) + c))) =
      fun z : ℝ ↦ Real.exp (c + x) * Real.exp (Real.sqrt v * z) +
        Real.exp (c - x) * Real.exp ((-Real.sqrt v) * z) := by
    ext z
    rw [one_mul, Real.exp_add, parisiTerminal_def, Real.exp_log (by positivity), Real.cosh_eq]
    have h1 : Real.exp (x + z * Real.sqrt v) = Real.exp x * Real.exp (Real.sqrt v * z) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-(x + z * Real.sqrt v)) =
        Real.exp (-x) * Real.exp ((-Real.sqrt v) * z) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h1, h2, Real.exp_add c x, sub_eq_add_neg c x, Real.exp_add c (-x)]; ring
  rw [hint, integral_add ((integrable_exp_mul_gaussianReal (Real.sqrt v)).const_mul _)
      ((integrable_exp_mul_gaussianReal (-Real.sqrt v)).const_mul _),
    integral_const_mul, integral_const_mul]
  have hmgf1 : ∫ z : ℝ, Real.exp (Real.sqrt v * z) ∂(gaussianReal 0 1) = Real.exp (v / 2) := by
    simpa [mgf, Real.sq_sqrt hv] using
      congr_fun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (Real.sqrt v)
  have hmgf2 : ∫ z : ℝ, Real.exp ((-Real.sqrt v) * z) ∂(gaussianReal 0 1) = Real.exp (v / 2) := by
    simpa [mgf, Real.sq_sqrt hv] using
      congr_fun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (-Real.sqrt v)
  have hcomb : Real.exp (c + x) * Real.exp (v / 2) + Real.exp (c - x) * Real.exp (v / 2) =
      (2 * Real.cosh x) * Real.exp (c + v / 2) := by
    rw [Real.cosh_eq, Real.exp_add c x, sub_eq_add_neg c x, Real.exp_add c (-x),
      Real.exp_add c (v / 2)]
    ring
  rw [hmgf1, hmgf2, hcomb, inv_one, one_mul, Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_exp]; rfl

/-- Backward Hopf–Cole recursion on the uniform dyadic mesh $q_r = r / 2^n$ ($0 \le r \le 2^n$). -/
noncomputable def parisiDyadicBackward (β : ℕ → ℝ) (ζ : ParisiMeasure) (n : ℕ) : ℕ → ℝ → ℝ
  | 0 => parisiTerminal
  | m + 1 =>
    if m < 2 ^ n then
      let r : ℕ := 2 ^ n - 1 - m
      let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
      let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
      parisiStepOp (parisiCDF ζ qR) (pSpinCovDeriv β qNext - pSpinCovDeriv β qR)
        (parisiDyadicBackward β ζ n m)
    else
      parisiDyadicBackward β ζ n m

@[simp, grind =] lemma parisiDyadicBackward_zero (β : ℕ → ℝ) (ζ : ParisiMeasure) (n : ℕ) :
    parisiDyadicBackward β ζ n 0 = parisiTerminal := rfl

lemma parisiDyadicBackward_succ (β : ℕ → ℝ) (ζ : ParisiMeasure) (n m : ℕ) :
    parisiDyadicBackward β ζ n (m + 1) =
      if m < 2 ^ n then
        let r : ℕ := 2 ^ n - 1 - m
        let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
        let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
        parisiStepOp (parisiCDF ζ qR) (pSpinCovDeriv β qNext - pSpinCovDeriv β qR)
          (parisiDyadicBackward β ζ n m)
      else parisiDyadicBackward β ζ n m := rfl

@[simp, grind =] lemma parisiDyadicBackward_zero_left (ζ : ParisiMeasure) (n m : ℕ) :
    parisiDyadicBackward 0 ζ n m = parisiTerminal := by
  induction m with
  | zero => rfl
  | succ m ih => ext x; by_cases hm : m < 2 ^ n <;> simp [parisiDyadicBackward, hm, ih]

/-- Dyadic-mesh Hopf–Cole approximation $\Phi_\zeta^{(n)}(0, x)$ at $t = 0$. -/
noncomputable def parisiDyadicInit (β : ℕ → ℝ) (ζ : ParisiMeasure) (n : ℕ) (x : ℝ) : ℝ :=
  parisiDyadicBackward β ζ n (2 ^ n) x

lemma parisiDyadicInit_def (β : ℕ → ℝ) (ζ : ParisiMeasure) (n : ℕ) (x : ℝ) :
    parisiDyadicInit β ζ n x = parisiDyadicBackward β ζ n (2 ^ n) x := rfl

@[simp, grind =] lemma parisiDyadicInit_zero_left (ζ : ParisiMeasure) (n : ℕ) (x : ℝ) :
    parisiDyadicInit 0 ζ n x = parisiTerminal x := by simp [parisiDyadicInit_def]

/-- Initial value $\Phi_\zeta(0, x) = \lim_{n \to \infty} \Phi_\zeta^{(n)}(0, x)$ of the backward
Parisi PDE solution at $t = 0$. -/
noncomputable def parisiInit (β : ℕ → ℝ) (ζ : ParisiMeasure) (x : ℝ) : ℝ :=
  limUnder atTop fun n : ℕ ↦ parisiDyadicInit β ζ n x

lemma parisiInit_def (β : ℕ → ℝ) (ζ : ParisiMeasure) (x : ℝ) :
    parisiInit β ζ x = limUnder atTop fun n : ℕ ↦ parisiDyadicInit β ζ n x := rfl

@[simp, grind =] lemma parisiInit_zero_left (ζ : ParisiMeasure) (x : ℝ) :
    parisiInit 0 ζ x = parisiTerminal x := by simp [parisiInit_def, tendsto_const_nhds.limUnder_eq]

/-- Predicate asserting that $\Phi : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ is continuous on
$[0, 1] \times \mathbb{R}$ and solves the backward Parisi PDE
$\partial_t \Phi + \frac{1}{2}\xi''(t)(\partial_{xx}\Phi + \alpha_\zeta(t)(\partial_x \Phi)^2) = 0$
on $[0, 1) \times \mathbb{R}$ with terminal condition $\Phi(1, x) = \log(2\cosh x)$. -/
def SatisfiesParisiPDE (β : ℕ → ℝ) (ζ : ParisiMeasure) (Φ : ℝ → ℝ → ℝ) : Prop :=
  (∀ x : ℝ, Φ 1 x = parisiTerminal x) ∧
    ContinuousOn (Function.uncurry Φ) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) ∧
    ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x : ℝ,
      DifferentiableAt ℝ (fun s ↦ Φ s x) t ∧
      DifferentiableAt ℝ (fun y ↦ Φ t y) x ∧
      DifferentiableAt ℝ (deriv (fun y ↦ Φ t y)) x ∧
      deriv (fun s ↦ Φ s x) t +
        (1 / 2) * pSpinCovSecondDeriv β t *
          (deriv (deriv (fun y ↦ Φ t y)) x + parisiCDF ζ t * (deriv (fun y ↦ Φ t y) x) ^ 2) = 0

lemma satisfiesParisiPDE_def (β : ℕ → ℝ) (ζ : ParisiMeasure) (Φ : ℝ → ℝ → ℝ) :
    SatisfiesParisiPDE β ζ Φ = ((∀ x : ℝ, Φ 1 x = parisiTerminal x) ∧
      ContinuousOn (Function.uncurry Φ) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) ∧
      ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x : ℝ,
        DifferentiableAt ℝ (fun s ↦ Φ s x) t ∧
        DifferentiableAt ℝ (fun y ↦ Φ t y) x ∧
        DifferentiableAt ℝ (deriv (fun y ↦ Φ t y)) x ∧
        deriv (fun s ↦ Φ s x) t +
          (1 / 2) * pSpinCovSecondDeriv β t *
            (deriv (deriv (fun y ↦ Φ t y)) x +
              parisiCDF ζ t * (deriv (fun y ↦ Φ t y) x) ^ 2) = 0) := rfl

@[simp, grind =] lemma satisfiesParisiPDE_iff (β : ℕ → ℝ) (ζ : ParisiMeasure) (Φ : ℝ → ℝ → ℝ) :
    SatisfiesParisiPDE β ζ Φ ↔ (∀ x : ℝ, Φ 1 x = parisiTerminal x) ∧
      ContinuousOn (Function.uncurry Φ) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) ∧
      ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x : ℝ,
        DifferentiableAt ℝ (fun s ↦ Φ s x) t ∧
        DifferentiableAt ℝ (fun y ↦ Φ t y) x ∧
        DifferentiableAt ℝ (deriv (fun y ↦ Φ t y)) x ∧
        deriv (fun s ↦ Φ s x) t +
          (1 / 2) * pSpinCovSecondDeriv β t *
            (deriv (deriv (fun y ↦ Φ t y)) x +
              parisiCDF ζ t * (deriv (fun y ↦ Φ t y) x) ^ 2) = 0 := Iff.rfl

/-- Exact replica-symmetric solution $\Phi_{\delta_0}(t, x) = \log(2\cosh x) +
\frac{1}{2}(\xi'(1) - \xi'(t))$ of the backward Parisi PDE at $\zeta = \delta_0$. -/
noncomputable def parisiDiracZeroSol (β : ℕ → ℝ) (t x : ℝ) : ℝ :=
  parisiTerminal x + (1 / 2) * (pSpinCovDeriv β 1 - pSpinCovDeriv β t)

lemma parisiDiracZeroSol_def (β : ℕ → ℝ) (t x : ℝ) :
    parisiDiracZeroSol β t x =
      parisiTerminal x + (1 / 2) * (pSpinCovDeriv β 1 - pSpinCovDeriv β t) := rfl

@[simp, grind =] lemma parisiDiracZeroSol_one (β : ℕ → ℝ) (x : ℝ) :
    parisiDiracZeroSol β 1 x = parisiTerminal x := by simp [parisiDiracZeroSol_def]

/-- `parisiDiracZeroSol β` solves the backward Parisi PDE at $\zeta = \delta_0$. -/
theorem satisfiesParisiPDE_diracZero {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) :
    SatisfiesParisiPDE β parisiDiracZero (parisiDiracZeroSol β) := by
  have hcont : ContinuousOn (Function.uncurry (parisiDiracZeroSol β))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
    have hterm : Continuous parisiTerminal :=
      continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_parisiTerminal y).continuousAt
    have hcov : ContinuousOn (pSpinCovDeriv β) (Set.Icc (0 : ℝ) 1) :=
      (continuousOn_pSpinCovDeriv hβ).mono (Set.Icc_subset_Icc (by norm_num) le_rfl)
    exact (hterm.comp continuous_snd).continuousOn.add
      (continuousOn_const.mul (continuousOn_const.sub
        (hcov.comp continuous_fst.continuousOn fun _ hp ↦ hp.1)))
  refine ⟨parisiDiracZeroSol_one β, hcont, fun t ht x ↦ ?_⟩
  have hdt : HasDerivAt (fun s ↦ parisiDiracZeroSol β s x)
      (-(1 / 2) * pSpinCovSecondDeriv β t) t := by
    have hd1 : HasDerivAt (fun s ↦ pSpinCovDeriv β 1 - pSpinCovDeriv β s)
        (0 - pSpinCovSecondDeriv β t) t :=
      (hasDerivAt_const t (pSpinCovDeriv β 1)).sub
        (hasDerivAt_pSpinCovDeriv hβ (abs_le.mpr ⟨by linarith [ht.1], le_of_lt ht.2⟩))
    have hd2 : HasDerivAt (fun s ↦ parisiTerminal x +
        (1 / 2) * (pSpinCovDeriv β 1 - pSpinCovDeriv β s))
        (0 + (1 / 2) * (0 - pSpinCovSecondDeriv β t)) t :=
      (hasDerivAt_const t (parisiTerminal x)).add (hd1.const_mul (1 / 2 : ℝ))
    exact hd2.congr_deriv (by ring)
  have hdx : ∀ y : ℝ, HasDerivAt (fun z ↦ parisiDiracZeroSol β t z) (Real.tanh y) y :=
    fun y ↦ (hasDerivAt_parisiTerminal y).add_const _
  have hdxx : HasDerivAt (deriv (fun z ↦ parisiDiracZeroSol β t z))
      (1 / (Real.cosh x) ^ 2) x := by
    rw [show deriv (fun z ↦ parisiDiracZeroSol β t z) = Real.tanh from
      funext fun y ↦ (hdx y).deriv]
    rw [show Real.tanh = fun y ↦ Real.sinh y / Real.cosh y from
      funext Real.tanh_eq_sinh_div_cosh]
    convert (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x)
      (Real.cosh_pos x).ne' using 1
    congr 1; linarith [Real.cosh_sq_sub_sinh_sq x]
  refine ⟨hdt.differentiableAt, (hdx x).differentiableAt, hdxx.differentiableAt, ?_⟩
  rw [hdt.deriv, (hdx x).deriv, hdxx.deriv, parisiCDF_diracZero_of_nonneg ht.1, one_mul]
  have hid : 1 / (Real.cosh x) ^ 2 + (Real.tanh x) ^ 2 = 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow]; field_simp [(Real.cosh_pos x).ne']
    linarith [Real.cosh_sq_sub_sinh_sq x]
  rw [hid, mul_one]; ring

/-- The identically zero function fails `SatisfiesParisiPDE`. -/
theorem not_satisfiesParisiPDE_zero (β : ℕ → ℝ) (ζ : ParisiMeasure) :
    ¬ SatisfiesParisiPDE β ζ (fun _ _ ↦ 0) := fun h ↦
  (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne (parisiTerminal_zero ▸ h.1 0)

/-- A piecewise-constant function equal to `parisiTerminal` at $t = 1$ and constant $c$ on
$[0, 1)$ fails `SatisfiesParisiPDE` because it breaks continuity at $t = 1$. -/
theorem not_satisfiesParisiPDE_piecewise_const (β : ℕ → ℝ) (ζ : ParisiMeasure) (c : ℝ) :
    ¬ SatisfiesParisiPDE β ζ (fun t x ↦ if t = 1 then parisiTerminal x else c) := by
  intro h
  have hval : ∀ x : ℝ, c = parisiTerminal x := fun x ↦ by
    let u : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
    have huMem : ∀ n : ℕ, (u n, x) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.univ := fun n ↦ by
      refine ⟨⟨?_, ?_⟩, trivial⟩
      · have h2 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hle : 1 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ h2 (by positivity)
        dsimp [u]; linarith
      · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        dsimp [u]; linarith
    have huNe : ∀ n : ℕ, u n ≠ 1 := fun n ↦ by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      dsimp [u]; linarith
    have hlimU : Tendsto u atTop (𝓝 (1 : ℝ)) := by
      have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [u] using tendsto_const_nhds.sub hinv
    have hlimPair : Tendsto (fun n : ℕ ↦ (u n, x)) atTop
        (𝓝[Set.Icc (0 : ℝ) 1 ×ˢ Set.univ] (1, x)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hlimU.prodMk_nhds tendsto_const_nhds) (Eventually.of_forall huMem)
    have hcontAt := h.2.1 (1, x) ⟨Set.right_mem_Icc.mpr zero_le_one, trivial⟩
    have hlimVal := hcontAt.tendsto.comp hlimPair
    have hlimC : Tendsto (fun _ : ℕ ↦ c) atTop (𝓝 (parisiTerminal x)) := by
      simp only [Function.uncurry, ↓reduceIte] at hlimVal
      refine hlimVal.congr (fun n ↦ ?_)
      simp [Function.comp_apply, Function.uncurry, huNe n]
    exact tendsto_nhds_unique tendsto_const_nhds hlimC
  have heq : parisiTerminal 0 = parisiTerminal 1 := (hval 0).symm.trans (hval 1)
  have hlt : parisiTerminal 0 < parisiTerminal 1 := by
    rw [parisiTerminal_def, parisiTerminal_def]
    refine Real.log_lt_log (by positivity) ?_
    have hcosh : (1 : ℝ) < Real.cosh 1 := by
      have hsinh : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr zero_lt_one
      nlinarith [Real.cosh_sq_sub_sinh_sq 1, Real.cosh_pos 1]
    linarith [Real.cosh_zero]
  exact hlt.ne heq

/-- At zero interaction weights $\beta = 0$, every solution of `SatisfiesParisiPDE` is uniquely
determined on $[0, 1] \times \mathbb{R}$ by its terminal condition `parisiTerminal`. -/
theorem eq_parisiTerminal_of_satisfiesParisiPDE_zero {ζ : ParisiMeasure} {Φ : ℝ → ℝ → ℝ}
    (hΦ : SatisfiesParisiPDE 0 ζ Φ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    Φ t x = parisiTerminal x := by
  have hcont : ContinuousOn (fun s ↦ Φ s x) (Set.Icc (0 : ℝ) 1) :=
    hΦ.2.1.comp (continuous_id.prodMk continuous_const).continuousOn
      fun s hs ↦ ⟨hs, trivial⟩
  have hderiv : ∀ s ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt (fun u ↦ Φ u x) 0 (Set.Ici s) s := by
    intro s hs
    have hdiff := (hΦ.2.2 s hs x).1.hasDerivAt
    have hzero : deriv (fun u ↦ Φ u x) s = 0 := by
      simpa [pSpinCovSecondDeriv_zero_left] using (hΦ.2.2 s hs x).2.2.2
    rw [hzero] at hdiff
    exact hdiff.hasDerivWithinAt
  have hconst := constant_of_has_deriv_right_zero hcont hderiv
  exact (hconst t ht).trans ((hconst 1 (Set.right_mem_Icc.mpr zero_le_one)).symm.trans (hΦ.1 x))

/-- Parisi variational functional
$\mathcal{P}_{\beta, h}(\zeta) = \Phi_\zeta(0, h) -
\frac{1}{2} \int_0^1 t \xi''(t) \alpha_\zeta(t) \, dt$ on $\mathcal{M}_{[0, 1]}$. -/
noncomputable def parisiFunctional (β : ℕ → ℝ) (h : ℝ) (ζ : ParisiMeasure) : ℝ :=
  parisiInit β ζ h -
    (1 / 2) * ∫ t in Set.Icc (0 : ℝ) 1, t * pSpinCovSecondDeriv β t * parisiCDF ζ t

lemma parisiFunctional_def (β : ℕ → ℝ) (h : ℝ) (ζ : ParisiMeasure) :
    parisiFunctional β h ζ = parisiInit β ζ h -
      (1 / 2) * ∫ t in Set.Icc (0 : ℝ) 1, t * pSpinCovSecondDeriv β t * parisiCDF ζ t := rfl

/-- At zero interaction weights $\beta = 0$, `parisiFunctional` reduces to `parisiTerminal h`. -/
@[simp, grind =] theorem parisiFunctional_zero_weights (h : ℝ) (ζ : ParisiMeasure) :
    parisiFunctional 0 h ζ = parisiTerminal h := by simp [parisiFunctional_def]

/-- Parisi variational infimum $\inf_{\zeta \in \mathcal{M}_{[0, 1]}}
\mathcal{P}_{\beta, h}(\zeta)$. -/
noncomputable def parisiVariationalInf (β : ℕ → ℝ) (h : ℝ) : ℝ :=
  sInf (Set.range (parisiFunctional β h))

lemma parisiVariationalInf_def (β : ℕ → ℝ) (h : ℝ) :
    parisiVariationalInf β h = sInf (Set.range (parisiFunctional β h)) := rfl

/-- At zero interaction weights $\beta = 0$, `parisiVariationalInf` equals `parisiTerminal h`. -/
@[simp, grind =] theorem parisiVariationalInf_zero_weights (h : ℝ) :
    parisiVariationalInf 0 h = parisiTerminal h := by
  have : Nonempty ParisiMeasure := ⟨parisiDiracZero⟩
  rw [parisiVariationalInf_def, show parisiFunctional 0 h = fun _ ↦ parisiTerminal h from
    funext (parisiFunctional_zero_weights h), Set.range_const, csInf_singleton]

private lemma parisiDyadicBackward_diracZero {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (n m : ℕ) (hm : m ≤ 2 ^ n) (x : ℝ) :
    parisiDyadicBackward β parisiDiracZero n m x =
      parisiTerminal x +
        (1 / 2) * (pSpinCovDeriv β 1 - pSpinCovDeriv β (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n)) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have hlt : m < 2 ^ n := Nat.lt_of_succ_le hm
    simp only [parisiDyadicBackward, hlt, ↓reduceIte]
    set r : ℕ := 2 ^ n - 1 - m
    have hrSucc : r + 1 = 2 ^ n - m := by omega
    have hqNn : 0 ≤ (r : ℝ) / (2 : ℝ) ^ n := by positivity
    have hqLe : (r : ℝ) / (2 : ℝ) ^ n ≤ ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
      gcongr; exact_mod_cast Nat.le_succ r
    have hqNextLe : ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast (by omega : r + 1 ≤ 2 ^ n)
    have hv : 0 ≤ pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
        pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n) :=
      sub_nonneg.mpr (monotoneOn_pSpinCovDeriv hβ ⟨hqNn, hqLe.trans hqNextLe⟩
        ⟨by positivity, hqNextLe⟩ hqLe)
    have hih : parisiDyadicBackward β parisiDiracZero n m = fun y ↦ parisiTerminal y +
        (1 / 2) * (pSpinCovDeriv β 1 - pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) := by
      ext y; rw [ih (Nat.le_of_lt hlt) y, hrSucc]
    rw [parisiCDF_diracZero_of_nonneg hqNn, hih, parisiStepOp_one_terminal_add hv,
      show 2 ^ n - (m + 1) = r by omega]; ring

/-- Exact evaluation $\Phi_{\delta_0}(0, x) = \log(2\cosh x) + \frac{1}{2}\xi'(1)$. -/
theorem parisiInit_diracZero {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) (x : ℝ) :
    parisiInit β parisiDiracZero x = parisiTerminal x + (1 / 2) * pSpinCovDeriv β 1 := by
  have hconst : (fun n : ℕ ↦ parisiDyadicInit β parisiDiracZero n x) =
      fun _ ↦ parisiTerminal x + (1 / 2) * pSpinCovDeriv β 1 := by
    ext n; rw [parisiDyadicInit_def, parisiDyadicBackward_diracZero hβ n (2 ^ n) le_rfl x]; simp
  rw [parisiInit_def, hconst, tendsto_const_nhds.limUnder_eq]

/-- Exact evaluation $\mathcal{P}_{\beta, h}(\delta_0) = \log(2\cosh h) + \frac{1}{2}\xi(1)$. -/
theorem parisiFunctional_diracZero {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) (h : ℝ) :
    parisiFunctional β h parisiDiracZero =
      Real.log (2 * Real.cosh h) + (1 / 2) * pSpinCovSeries β 1 := by
  rw [parisiFunctional_def, parisiInit_diracZero hβ h, parisiTerminal_def]
  have hint : (∫ t in Set.Icc (0 : ℝ) 1,
      t * pSpinCovSecondDeriv β t * parisiCDF parisiDiracZero t) =
      ∫ t in Set.Icc (0 : ℝ) 1, t * pSpinCovSecondDeriv β t :=
    setIntegral_congr_fun measurableSet_Icc fun t ht ↦ by
      rw [parisiCDF_diracZero_of_nonneg ht.1, mul_one]
  rw [hint, integral_mul_pSpinCovSecondDeriv_Icc hβ]; ring

/-- Exact zero-field evaluation $\mathcal{P}_{\beta, 0}(\delta_0) = \log 2 + \frac{1}{2}\xi(1)$. -/
theorem parisiFunctional_zero_diracZero {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) :
    parisiFunctional β 0 parisiDiracZero = Real.log 2 + (1 / 2) * pSpinCovSeries β 1 := by
  simpa using parisiFunctional_diracZero hβ 0

/-- Strict arithmetic-geometric gap $\sqrt{2\xi(1)\log 2} < \mathcal{P}_{\beta, 0}(\delta_0)$ when
$2\log 2 < \xi(1)$. -/
theorem sqrt_two_mul_cov_mul_log_two_lt_parisiFunctional_diracZero {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (hlow : 2 * Real.log 2 < pSpinCovSeries β 1) :
    Real.sqrt (2 * pSpinCovSeries β 1 * Real.log 2) < parisiFunctional β 0 parisiDiracZero := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hξ : 0 < pSpinCovSeries β 1 := lt_trans (by positivity) hlow
  rw [parisiFunctional_zero_diracZero hβ, Real.sqrt_lt' (by positivity)]
  have hpos : 0 < (Real.log 2 - 1 / 2 * pSpinCovSeries β 1) ^ 2 := sq_pos_of_ne_zero (by linarith)
  linarith [show (Real.log 2 + 1 / 2 * pSpinCovSeries β 1) ^ 2 -
    2 * pSpinCovSeries β 1 * Real.log 2 = (Real.log 2 - 1 / 2 * pSpinCovSeries β 1) ^ 2 by ring]

/-- Strict convexity of a functional $F : \mathcal{M}_{[0, 1]} \to \mathbb{R}$ along interior
convex combinations `ProbabilityMeasure.convexComb` of distinct probability measures. -/
def IsStrictlyConvexParisiFunctional (F : ParisiMeasure → ℝ) : Prop :=
  ∀ ⦃ζ₀ ζ₁ : ParisiMeasure⦄, ζ₀ ≠ ζ₁ →
    ∀ ⦃a b : ℝ≥0∞⦄ (hab : a + b = 1), a ≠ 0 → b ≠ 0 →
      F (ProbabilityMeasure.convexComb hab ζ₀ ζ₁) < a.toReal * F ζ₀ + b.toReal * F ζ₁

lemma isStrictlyConvexParisiFunctional_def (F : ParisiMeasure → ℝ) :
    IsStrictlyConvexParisiFunctional F =
      (∀ ⦃ζ₀ ζ₁ : ParisiMeasure⦄, ζ₀ ≠ ζ₁ →
        ∀ ⦃a b : ℝ≥0∞⦄ (hab : a + b = 1), a ≠ 0 → b ≠ 0 →
          F (ProbabilityMeasure.convexComb hab ζ₀ ζ₁) < a.toReal * F ζ₀ + b.toReal * F ζ₁) := rfl

@[simp, grind =] lemma isStrictlyConvexParisiFunctional_iff {F : ParisiMeasure → ℝ} :
    IsStrictlyConvexParisiFunctional F ↔
      ∀ ⦃ζ₀ ζ₁ : ParisiMeasure⦄, ζ₀ ≠ ζ₁ →
        ∀ ⦃a b : ℝ≥0∞⦄ (hab : a + b = 1), a ≠ 0 → b ≠ 0 →
          F (ProbabilityMeasure.convexComb hab ζ₀ ζ₁) < a.toReal * F ζ₀ + b.toReal * F ζ₁ := Iff.rfl

/-- Sharpness witness: the constant zero functional (and hence `parisiFunctional 0 h`) fails
`IsStrictlyConvexParisiFunctional`. -/
theorem not_isStrictlyConvexParisiFunctional_zero :
    ¬ IsStrictlyConvexParisiFunctional (fun _ ↦ 0) := by
  intro h
  have hlt := h parisiDiracZero_ne_parisiDiracOne (ENNReal.add_halves 1) (by simp) (by simp)
  norm_num at hlt

/-- Moment-generating quadratic energy $\sum_{n=0}^\infty 2^{-n}(\int_0^1 x^n\,d\zeta(x))^2$ on
`ParisiMeasure`, providing a concrete weak-$*$ continuous strictly convex functional. -/
noncomputable def parisiMomentEnergy (ζ : ParisiMeasure) : ℝ :=
  ∑' n : ℕ, (1 / 2 : ℝ) ^ n *
    (∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ^ n ∂(ζ : Measure (Set.Icc (0 : ℝ) 1))) ^ 2

lemma parisiMomentEnergy_def (ζ : ParisiMeasure) :
    parisiMomentEnergy ζ = ∑' n : ℕ, (1 / 2 : ℝ) ^ n *
      (∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ^ n ∂(ζ : Measure (Set.Icc (0 : ℝ) 1))) ^ 2 := rfl

@[simp] lemma parisiMomentEnergy_parisiDiracOne : parisiMomentEnergy parisiDiracOne = 2 := by
  rw [parisiMomentEnergy_def]
  simp only [coe_parisiDiracOne, integral_dirac, one_pow, mul_one, one_div, inv_pow]
  simpa only [one_div, inv_pow] using tsum_geometric_two

private lemma integrable_of_continuous_on_Icc (μ : Measure (Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure μ]
    {f : Set.Icc (0 : ℝ) 1 → ℝ} (hf : Continuous f) : Integrable f μ := by
  have heq : (⇑(BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩) : Set.Icc (0 : ℝ) 1 → ℝ) = f :=
    funext (BoundedContinuousFunction.mkOfCompact_apply ⟨f, hf⟩)
  exact heq ▸ (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩).integrable (μ := μ)

private lemma abs_moment_parisiMeasure_le_one (ζ : ParisiMeasure) (n : ℕ) :
    |∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ^ n ∂(ζ : Measure (Set.Icc (0 : ℝ) 1))| ≤ 1 := by
  refine abs_integral_le_integral_abs.trans ?_
  have hle : ∀ x : Set.Icc (0 : ℝ) 1, |(x : ℝ) ^ n| ≤ 1 := fun x ↦ by
    rw [abs_of_nonneg (pow_nonneg x.2.1 n)]; exact pow_le_one₀ x.2.1 x.2.2
  have hint := integrable_of_continuous_on_Icc (ζ : Measure _)
    (Continuous.abs (continuous_subtype_val.pow n))
  exact (integral_mono hint (integrable_const (1 : ℝ)) hle).trans (by simp)

/-- Weak-$*$ continuity of `parisiMomentEnergy` on `ParisiMeasure`. -/
theorem continuous_parisiMomentEnergy : Continuous parisiMomentEnergy := by
  refine continuous_tsum (fun n ↦ ?_) summable_geometric_two fun n ζ ↦ ?_
  · let fn : BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ) ^ n,
        continuous_subtype_val.pow n⟩
    exact continuous_const.mul
      ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction fn).pow 2)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_sq]
    have hnn : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
    simpa only [one_div, inv_pow] using mul_le_of_le_one_right hnn
      ((sq_le_one_iff_abs_le_one _).mpr (abs_moment_parisiMeasure_le_one ζ n))

private lemma eq_of_forall_moment_eq_parisiMeasure {ζ₀ ζ₁ : ParisiMeasure}
    (hm : ∀ n : ℕ, (∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ^ n ∂(ζ₀ : Measure _)) =
      ∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ^ n ∂(ζ₁ : Measure _)) : ζ₀ = ζ₁ := by
  let xMap : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  let S : Submodule ℝ C(Set.Icc (0 : ℝ) 1, ℝ) := Submodule.span ℝ (range fun n : ℕ ↦ xMap ^ n)
  have hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := fun a ha b hb ↦ by
    refine Submodule.span_induction (fun f hf ↦ ?_) (by simp)
      (fun f₁ f₂ _ _ h₁ h₂ ↦ by rw [add_mul]; exact S.add_mem h₁ h₂)
      (fun r f _ hf ↦ by rw [smul_mul_assoc]; exact S.smul_mem r hf) ha
    obtain ⟨m, rfl⟩ := hf
    refine Submodule.span_induction (fun g hg ↦ ?_) (by simp)
      (fun g₁ g₂ _ _ h₁ h₂ ↦ by rw [mul_add]; exact S.add_mem h₁ h₂)
      (fun r g _ hg ↦ by rw [mul_smul_comm]; exact S.smul_mem r hg) hb
    obtain ⟨n, rfl⟩ := hg; exact Submodule.subset_span ⟨m + n, pow_add xMap m n⟩
  let A : Subalgebra ℝ C(Set.Icc (0 : ℝ) 1, ℝ) :=
    { S with
      one_mem' := Submodule.subset_span ⟨0, pow_zero xMap⟩
      mul_mem' := fun {a b} ha hb ↦ hmul a ha b hb
      algebraMap_mem' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact S.smul_mem r (Submodule.subset_span ⟨0, pow_zero xMap⟩) }
  have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A
    (fun x y hxy ↦ ⟨xMap, ⟨xMap, Submodule.subset_span ⟨1, pow_one xMap⟩, rfl⟩,
      fun h ↦ hxy (Subtype.ext h)⟩)
  have hcontInt (ζ : ParisiMeasure) :
      Continuous (fun g : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ ∫ x, g x ∂(ζ : Measure _)) := by
    refine continuous_iff_continuousAt.mpr fun f ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε / 2, half_pos hε, fun {f'} hf' ↦ ?_⟩
    have i' := integrable_of_continuous_on_Icc (ζ : Measure _) f'.continuous
    have i0 := integrable_of_continuous_on_Icc (ζ : Measure _) f.continuous
    rw [Real.dist_eq, ← integral_sub i' i0]
    refine lt_of_le_of_lt (abs_integral_le_integral_abs.trans ?_) (half_lt_self hε)
    have hd : ‖f' - f‖ < ε / 2 := by rwa [dist_eq_norm] at hf'
    have hle : ∀ x, |f' x - f x| ≤ ε / 2 := fun x ↦
      (ContinuousMap.norm_coe_le_norm (f' - f) x).trans hd.le
    exact (integral_mono (i'.sub i0).abs (integrable_const _) hle).trans (by simp)
  have hsub : (A : Set C(Set.Icc (0 : ℝ) 1, ℝ)) ⊆
      {g | (∫ x, g x ∂(ζ₀ : Measure _)) = ∫ x, g x ∂(ζ₁ : Measure _)} := fun g hg ↦ by
    refine Submodule.span_induction (fun f ⟨n, hn⟩ ↦ hn ▸ hm n) (by simp)
      (fun f₁ f₂ _ _ h₁ h₂ ↦ by
        simp only [Set.mem_ofPred_eq, ContinuousMap.add_apply] at h₁ h₂ ⊢
        rw [integral_add (integrable_of_continuous_on_Icc _ f₁.continuous)
            (integrable_of_continuous_on_Icc _ f₂.continuous),
          integral_add (integrable_of_continuous_on_Icc _ f₁.continuous)
            (integrable_of_continuous_on_Icc _ f₂.continuous), h₁, h₂])
      (fun r f _ hf ↦ by
        simp only [Set.mem_ofPred_eq, ContinuousMap.smul_apply, smul_eq_mul,
          integral_const_mul] at hf ⊢
        rw [hf]) hg
  have hall : ∀ f : BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ,
      (∫ x, f x ∂(ζ₀ : Measure _)) = ∫ x, f x ∂(ζ₁ : Measure _) := fun f ↦
    closure_minimal hsub (isClosed_eq (hcontInt ζ₀) (hcontInt ζ₁))
      (by rw [← A.topologicalClosure_coe, htop]; trivial)
  exact tendsto_nhds_unique (f := fun _ : ℕ ↦ ζ₀) (l := atTop) tendsto_const_nhds
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f ↦ by
      simp only [hall f]; exact tendsto_const_nhds)

/-- Strict convexity of `parisiMomentEnergy` on `ParisiMeasure`. -/
theorem isStrictlyConvexParisiFunctional_parisiMomentEnergy :
    IsStrictlyConvexParisiFunctional parisiMomentEnergy := by
  intro ζ₀ ζ₁ hne a b hab ha hb
  have haTop : a ≠ ∞ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).1
  have hbTop : b ≠ ∞ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).2
  have haPos : 0 < a.toReal := ENNReal.toReal_pos ha haTop
  have hbPos : 0 < b.toReal := ENNReal.toReal_pos hb hbTop
  have habReal : a.toReal + b.toReal = 1 := by
    rw [← ENNReal.toReal_add haTop hbTop, hab, ENNReal.toReal_one]
  have hex : ∃ n : ℕ, (∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ^ n ∂(ζ₀ : Measure _)) ≠
      ∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ^ n ∂(ζ₁ : Measure _) := by
    by_contra hall; push Not at hall; exact hne (eq_of_forall_moment_eq_parisiMeasure hall)
  obtain ⟨n₀, hn₀⟩ := hex
  have hsum (ζ : ParisiMeasure) :
      Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n *
        (∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ^ n ∂(ζ : Measure _)) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun n ↦ mul_le_of_le_one_right (by positivity)
        ((sq_le_one_iff_abs_le_one _).mpr (abs_moment_parisiMeasure_le_one ζ n)))
      summable_geometric_two
  have hintComb (n : ℕ) :
      (∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ^ n
        ∂(ProbabilityMeasure.convexComb hab ζ₀ ζ₁ : Measure _)) =
        a.toReal * (∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ^ n ∂(ζ₀ : Measure _)) +
        b.toReal * (∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ^ n ∂(ζ₁ : Measure _)) := by
    have hf : Continuous fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ) ^ n := continuous_subtype_val.pow n
    rw [ProbabilityMeasure.toMeasure_convexComb,
      integral_add_measure
        ((integrable_of_continuous_on_Icc (ζ₀ : Measure _) hf).smul_measure haTop)
        ((integrable_of_continuous_on_Icc (ζ₁ : Measure _) hf).smul_measure hbTop),
      integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul]
  have hrhs : a.toReal * parisiMomentEnergy ζ₀ + b.toReal * parisiMomentEnergy ζ₁ =
      ∑' n : ℕ, (a.toReal * ((1 / 2 : ℝ) ^ n *
        (∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ^ n ∂(ζ₀ : Measure _)) ^ 2) +
        b.toReal * ((1 / 2 : ℝ) ^ n *
          (∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ^ n ∂(ζ₁ : Measure _)) ^ 2)) := by
    rw [parisiMomentEnergy_def, parisiMomentEnergy_def, ← tsum_mul_left, ← tsum_mul_left,
      ← ((hsum ζ₀).mul_left a.toReal).tsum_add ((hsum ζ₁).mul_left b.toReal)]
  have hid (n : ℕ) (u v : ℝ) :
      a.toReal * ((1 / 2 : ℝ) ^ n * u ^ 2) + b.toReal * ((1 / 2 : ℝ) ^ n * v ^ 2) -
        (1 / 2 : ℝ) ^ n * (a.toReal * u + b.toReal * v) ^ 2 =
        (1 / 2 : ℝ) ^ n * (a.toReal * b.toReal * (u - v) ^ 2) := by
    have hbEq : b.toReal = 1 - a.toReal := by linarith
    rw [hbEq]; ring
  rw [parisiMomentEnergy_def, hrhs]
  refine Summable.tsum_lt_tsum (i := n₀) (fun n ↦ ?_) ?_ (hsum _)
    (((hsum ζ₀).mul_left a.toReal).add ((hsum ζ₁).mul_left b.toReal))
  · rw [hintComb n, ← sub_nonneg, hid]; positivity
  · rw [hintComb n₀, ← sub_pos, hid]
    exact mul_pos (by positivity)
      (mul_pos (mul_pos haPos hbPos) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn₀)))

/-- Every weak-$*$ continuous strictly convex functional $F : \mathcal{M}_{[0, 1]} \to \mathbb{R}$
attains its global infimum at a unique probability measure $\zeta^* \in \mathcal{M}_{[0, 1]}$. -/
theorem existsUnique_minimizer_of_continuous_strictlyConvex {F : ParisiMeasure → ℝ}
    (hcont : Continuous F) (hstrict : IsStrictlyConvexParisiFunctional F) :
    ∃! ζStar : ParisiMeasure, F ζStar = sInf (Set.range F) := by
  obtain ⟨ζStar, _, hmin⟩ := isCompact_univ.exists_isMinOn
    (⟨parisiDiracZero, mem_univ _⟩ : (univ : Set ParisiMeasure).Nonempty) hcont.continuousOn
  have hbdd : BddBelow (range F) := ⟨F ζStar, by rintro _ ⟨ζ, rfl⟩; exact hmin (mem_univ ζ)⟩
  have heq : F ζStar = sInf (range F) := le_antisymm
    (le_csInf ⟨F ζStar, mem_range_self ζStar⟩ fun _ ⟨ζ, hζ⟩ ↦ hζ ▸ hmin (mem_univ ζ))
    (csInf_le hbdd (mem_range_self ζStar))
  refine ⟨ζStar, heq, fun ζ hζ ↦ ?_⟩
  by_contra hne
  have hhalf : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := ENNReal.add_halves 1
  have hmid := hstrict hne hhalf (by simp) (by simp)
  have hle : F ζStar ≤ F (ProbabilityMeasure.convexComb hhalf ζ ζStar) := hmin (mem_univ _)
  have hval : F ζ = F ζStar := hζ.trans heq.symm
  have htoR : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by simp
  rw [htoR] at hmid; linarith

/-- Every Parisi measure $\zeta \ne \delta_0$ has strictly positive second moment
$\int_0^1 q^2 \, d\zeta(q) > 0$. -/
theorem pos_integral_sq_of_ne_parisiDiracZero {ζ : ParisiMeasure} (hne : ζ ≠ parisiDiracZero) :
    0 < ∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ^ 2 ∂(ζ : Measure (Set.Icc (0 : ℝ) 1)) := by
  have hnn : 0 ≤ᶠ[ae (ζ : Measure (Set.Icc (0 : ℝ) 1))] fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ) ^ 2 :=
    Eventually.of_forall fun _ ↦ sq_nonneg _
  have hint := integrable_of_continuous_on_Icc (ζ : Measure _) (continuous_subtype_val.pow 2)
  refine lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) fun heq ↦ hne ?_
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp heq.symm
  refine eq_of_forall_moment_eq_parisiMeasure fun n ↦ ?_
  rcases n with _ | n
  · rw [coe_parisiDiracZero]; simp
  · have hzero : (fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ) ^ (n + 1)) =ᵐ[(ζ : Measure _)] 0 := by
      filter_upwards [hae] with x hx; simp [sq_eq_zero_iff.mp hx]
    rw [integral_congr_ae hzero, coe_parisiDiracZero]; simp

/-- Right-derivative identity
$\frac{\partial}{\partial (\beta_p^2)} \mathcal{P}_{\beta, 0}(\delta_0) =
\frac{1}{2}(1 - \int_0^1 q^p \, d\delta_0(q))$ at $(\zeta, h) = (\delta_0, 0)$. -/
theorem hasDerivWithinAt_parisiFunctional_zero_diracZero_sq {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (k : ℕ) :
    HasDerivWithinAt
      (fun u : ℝ ↦ parisiFunctional (Function.update β (k + 2) (Real.sqrt u)) 0 parisiDiracZero)
      ((1 / 2 : ℝ) *
        (1 - ∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ (k + 2) ∂(parisiDiracZero : Measure _)))
      (Set.Ici 0) (β (k + 2) ^ 2) := by
  have hadm : ∀ u : ℝ,
      IsAdmissiblePSpinWeights (Function.update β (k + 2) (Real.sqrt u)) := fun u ↦ by
    rw [isAdmissiblePSpinWeights_iff] at hβ ⊢
    refine hβ.of_norm_bounded_eventually_nat ?_
    filter_upwards [eventually_gt_atTop k] with m hm
    rw [Function.update_of_ne (by omega), Real.norm_of_nonneg (by positivity)]
  have htsum : ∀ u ∈ Set.Ici (0 : ℝ),
      parisiFunctional (Function.update β (k + 2) (Real.sqrt u)) 0 parisiDiracZero =
        (Real.log 2 + (1 / 2 : ℝ) * (pSpinCovSeries β 1 - β (k + 2) ^ 2)) + (1 / 2 : ℝ) * u := by
    intro u hu; rw [parisiFunctional_zero_diracZero (hadm u)]
    have hsingle : (∑' m : ℕ, (Function.update β (k + 2) (Real.sqrt u) (m + 2) ^ 2 -
        β (m + 2) ^ 2)) = u - β (k + 2) ^ 2 := by
      rw [tsum_eq_single k]
      · rw [Function.update_self, Real.sq_sqrt hu]
      · intro m hm; rw [Function.update_of_ne (by omega)]; ring
    rw [pSpinCovSeries_one, pSpinCovSeries_one]
    linarith [((hadm u).summable_sq.tsum_sub hβ.summable_sq).symm.trans hsingle]
  have hint0 : ∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ (k + 2) ∂(parisiDiracZero : Measure _) = 0 := by
    rw [coe_parisiDiracZero]; simp
  rw [hint0, sub_zero, mul_one]
  set c := Real.log 2 + (1 / 2 : ℝ) * (pSpinCovSeries β 1 - β (k + 2) ^ 2)
  exact (((hasDerivAt_id (β (k + 2) ^ 2)).const_mul (1 / 2 : ℝ)).const_add c |>.hasDerivWithinAt
    |>.congr_deriv (by ring)).congr htsum (htsum _ (sq_nonneg _))

end ContinuousParisiFunctional

end ProbabilityTheory
