module

public import Mathlib.Probability.CondVar

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Conditional Covariance, Laws of Total Covariance, and $L^2$ Regression Projection

Conditional covariance and $L^2$ conditional regression on `(Ω, m₀, μ)` relative to a
sub-σ-algebra `m ≤ m₀` and a measurable observation `W : Ω → γ`, extending
`ProbabilityTheory.condVar` (`Var[X; μ | m]`) and `ProbabilityTheory.covariance` (`cov[X, Y; μ]`):

1. **Conditional Covariance (`condCov`)**:
   `cov[X, Y; μ | m] := μ[(X - μ[X | m]) * (Y - μ[Y | m]) | m]`, edge cases, symmetry,
   `cov[X, X; μ | m] = Var[X; μ | m]`, `⊥`-evaluation, bilinearity, `m`-measurable shifts, and
   `μ[X * Y | m] - μ[X | m] * μ[Y | m]`.
2. **Conditional Variance Complements**: nonnegativity, expectation identity, polarization for
   `Var[X ± Y; μ | m]`, vanishing for `m`-measurable variables, and `Var[X; μ | m] =ᵐ[μ] 0` iff
   `X =ᵐ[μ] μ[X | m]`.
3. **Laws of Total Covariance, Tower Laws, and Conditional Cauchy–Schwarz**: Eve's law, nested
   tower laws (`m₁ ≤ m₂ ≤ m₀`), expected conditional variance antitonicity, and Cauchy–Schwarz.
4. **Conditional $L^2$ Orthogonality and Projection**: pointwise/integrated orthogonality,
   Pythagorean decompositions, and uniqueness of `μ[X | m]`.
5. **Observation Conditioning & Doob–Dynkin Factorization**: `condExpGiven`, `condVarGiven`,
   `condCovGiven` for `mγ.comap W`, Borel factorizations `g ∘ W`, and pushforward projection.
6. **Finite-Span & Varying-Coefficient Gram Least Squares**: reduction of finite linear regression
   to approximating `condExpGiven W X μ`, Gram normal equations characterization, and conditional
   Pythagorean / quadratic-form identities for varying-coefficient predictors `∑ α j * Z j`.
7. **Nontrivial Witnesses on `Fin 2 × Fin 2`**: `uniformFinTwoProd` and `rademacherFinTwo`
   showing strict variance reduction (`1 < 2`), zero reduction (`1 = 1`), and `cov = 0` vs
   `condCov =ᵐ -1`.

## Main declarations

- `condCov`, `condCov_def`, `condCov_self`, `condCov_comm`, `condCov_bot`, `integral_condCov`,
  `condCov_neg_left`, `condCov_neg_right`, `condCov_smul_left`, `condCov_smul_right`,
  `condCov_add_left`, `condCov_add_right`, `condCov_sub_left`, `condCov_sub_right`,
  `condCov_of_stronglyMeasurable_left`, `condCov_add_stronglyMeasurable_left`,
  `condCov_ae_eq_condExp_mul_sub_mul_condExp`.
- `condVar_nonneg`, `integral_condVar`, `condVar_add_ae`, `condVar_sub_ae`,
  `condVar_of_stronglyMeasurable_eq_zero`, `condVar_ae_eq_zero_iff`.
- `integral_condCov_add_covariance_condExp`, `condExp_condCov_add_condCov_condExp`,
  `condExp_condVar_add_condVar_condExp`, `integral_condVar_anti`, `condCov_sq_ae_le_condVar_mul`,
  `abs_condCov_ae_le_sqrt_condVar_mul`.
- `condExp_mul_sub_condExp_ae_eq_zero`, `integral_mul_sub_condExp_eq_zero`,
  `condExp_sub_sq_ae_eq`, `integral_sub_sq_eq_add_sub_condExp_sq`,
  `integral_sub_sq_eq_integral_condVar_iff`.
- `condExpGiven`, `condVarGiven`, `condCovGiven`, `exists_measurable_condExpGiven`,
  `exists_measurable_condVarGiven`, `exists_measurable_condCovGiven`,
  `integral_comp_mul_sub_condExpGiven_eq_zero`, `integral_sub_comp_sq_eq_add`,
  `integral_sub_comp_sq_eq_add_map`.
- `integral_sub_sum_mul_comp_sq`, `integral_sub_sum_mul_comp_sq_le_iff`,
  `integral_sub_sum_mul_comp_sq_eq_of_normal`, `isMin_integral_sub_sum_mul_comp_sq_iff`,
  `condExp_sub_sum_mul_sq_ae_eq`, `condExp_sub_sum_mul_sq_ae_eq_of_normal`,
  `condExp_sub_sum_mul_sq_ae_le_of_normal`, `integral_sub_sum_mul_sq_le_of_cond_normal`,
  `condVar_sub_sum_mul_ae_eq`.
- `rademacherFinTwo`, `uniformFinTwoProd`, `exists_strict_condVar_reduction`,
  `exists_zero_condVar_reduction`, `exists_zero_cov_nonzero_condCov`.
-/

public section
noncomputable section
open MeasureTheory Filter Finset
open scoped MeasureTheory ProbabilityTheory ENNReal
namespace ProbabilityTheory

/-! ### 1. Conditional Covariance: Definition and Basic API -/
section CondCovBasic
variable {Ω : Type*} {m₀ m : MeasurableSpace Ω} {X X' Y Y' Z : Ω → ℝ} {μ : Measure[m₀] Ω}
  {s : Set Ω}

variable (m X Y μ) in
/-- Conditional covariance of `X` and `Y` given a sub-σ-algebra `m`:
`μ[(X - μ[X | m]) * (Y - μ[Y | m]) | m]`. Evaluates to `0` when `¬ m ≤ m₀`, when `μ.trim hm` is
not σ-finite, or when `(X - μ[X | m]) * (Y - μ[Y | m])` is not integrable. -/
def condCov : Ω → ℝ := μ[(X - μ[X | m]) * (Y - μ[Y | m]) | m]

@[inherit_doc] scoped notation "cov[" X ", " Y "; " μ " | " m "]" =>
  ProbabilityTheory.condCov m X Y μ

theorem condCov_def (m : MeasurableSpace Ω) (X Y : Ω → ℝ) (μ : Measure[m₀] Ω) :
    cov[X, Y; μ | m] = μ[(X - μ[X | m]) * (Y - μ[Y | m]) | m] := by rfl

@[simp, grind =] theorem condCov_self (m : MeasurableSpace Ω) (X : Ω → ℝ) (μ : Measure[m₀] Ω) :
    cov[X, X; μ | m] = Var[X; μ | m] := by rw [condCov, condVar]; congr 1; ext ω; simp [sq]

theorem condCov_comm (m : MeasurableSpace Ω) (X Y : Ω → ℝ) (μ : Measure[m₀] Ω) :
    cov[X, Y; μ | m] = cov[Y, X; μ | m] := by rw [condCov, condCov, mul_comm]

theorem condCov_of_not_le (hm : ¬ m ≤ m₀) : cov[X, Y; μ | m] = 0 := by
  rw [condCov, condExp_of_not_le hm]

theorem condCov_of_not_sigmaFinite {hm : m ≤ m₀} (hμm : ¬ SigmaFinite (μ.trim hm)) :
    cov[X, Y; μ | m] = 0 := by rw [condCov, condExp_of_not_sigmaFinite hm hμm]

theorem condCov_of_not_integrable (hXY : ¬ Integrable ((X - μ[X | m]) * (Y - μ[Y | m])) μ) :
    cov[X, Y; μ | m] = 0 := condExp_of_not_integrable hXY

theorem stronglyMeasurable_condCov : StronglyMeasurable[m] cov[X, Y; μ | m] :=
  stronglyMeasurable_condExp

theorem integrable_condCov : Integrable cov[X, Y; μ | m] μ := integrable_condExp

theorem condCov_congr_ae (hX : X =ᵐ[μ] X') (hY : Y =ᵐ[μ] Y') :
    cov[X, Y; μ | m] =ᵐ[μ] cov[X', Y'; μ | m] := by
  rw [condCov, condCov]; refine condExp_congr_ae ?_
  filter_upwards [hX, hY, condExp_congr_ae (m := m) hX, condExp_congr_ae (m := m) hY] with
    ω h1 h2 h3 h4; simp [h1, h2, h3, h4]

@[simp, grind =] theorem condCov_zero_left (m : MeasurableSpace Ω) (Y : Ω → ℝ)
    (μ : Measure[m₀] Ω) : cov[0, Y; μ | m] = 0 := by simp [condCov]

@[simp, grind =] theorem condCov_zero_right (m : MeasurableSpace Ω) (X : Ω → ℝ)
    (μ : Measure[m₀] Ω) : cov[X, 0; μ | m] = 0 := by simp [condCov]

@[simp] theorem condCov_const_left (hm : m ≤ m₀) [IsFiniteMeasure μ] (c : ℝ) (Y : Ω → ℝ) :
    cov[fun _ ↦ c, Y; μ | m] = 0 := by
  rw [condCov, condExp_const hm c, sub_self, zero_mul, condExp_zero]

@[simp] theorem condCov_const_right (hm : m ≤ m₀) [IsFiniteMeasure μ] (X : Ω → ℝ) (c : ℝ) :
    cov[X, fun _ ↦ c; μ | m] = 0 := by rw [condCov_comm, condCov_const_left hm c X]

/-- Conditioning on `⊥` under a probability measure gives the constant unconditional covariance. -/
@[simp] theorem condCov_bot [IsProbabilityMeasure μ] (X Y : Ω → ℝ) :
    cov[X, Y; μ | ⊥] = fun _ ↦ cov[X, Y; μ] := by simp [condCov, covariance]

theorem setIntegral_condCov {hm : m ≤ m₀} [SigmaFinite (μ.trim hm)]
    (hXY : Integrable ((X - μ[X | m]) * (Y - μ[Y | m])) μ) (hs : MeasurableSet[m] s) :
    ∫ ω in s, cov[X, Y; μ | m] ω ∂μ =
      ∫ ω in s, (X ω - μ[X | m] ω) * (Y ω - μ[Y | m] ω) ∂μ := setIntegral_condExp hm hXY hs

/-- Expectation of conditional covariance equals the expectation of the residual product. -/
theorem integral_condCov (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)] :
    ∫ ω, cov[X, Y; μ | m] ω ∂μ = ∫ ω, (X ω - μ[X | m] ω) * (Y ω - μ[Y | m] ω) ∂μ :=
  integral_condExp hm

/-- An `m`-strongly measurable integrable function has zero conditional covariance on the left. -/
theorem condCov_of_stronglyMeasurable_left {hm : m ≤ m₀} [SigmaFinite (μ.trim hm)]
    (hX : StronglyMeasurable[m] X) (hXint : Integrable X μ) : cov[X, Y; μ | m] = 0 := by
  rw [condCov, condExp_of_stronglyMeasurable hm hX hXint, sub_self, zero_mul, condExp_zero]

/-- Adding an `m`-strongly measurable integrable shift leaves conditional covariance unchanged. -/
theorem condCov_add_stronglyMeasurable_left {hm : m ≤ m₀} [SigmaFinite (μ.trim hm)]
    (hX : Integrable X μ) (hZm : StronglyMeasurable[m] Z) (hZint : Integrable Z μ) :
    cov[X + Z, Y; μ | m] =ᵐ[μ] cov[X, Y; μ | m] := by
  rw [condCov, condCov]; refine condExp_congr_ae ?_
  filter_upwards [condExp_add hX hZint m] with ω hω
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
  rw [hω, condExp_of_stronglyMeasurable hm hZm hZint]; simp only [Pi.add_apply]; ring

theorem condCov_neg_left (m : MeasurableSpace Ω) (X Y : Ω → ℝ) (μ : Measure[m₀] Ω) :
    cov[-X, Y; μ | m] =ᵐ[μ] -cov[X, Y; μ | m] := by
  refine (condExp_congr_ae ?_).trans (condExp_neg _ m)
  filter_upwards [condExp_neg X m] with ω hω
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.neg_apply]; rw [hω]; simp only [Pi.neg_apply]; ring

theorem condCov_neg_right (m : MeasurableSpace Ω) (X Y : Ω → ℝ) (μ : Measure[m₀] Ω) :
    cov[X, -Y; μ | m] =ᵐ[μ] -cov[X, Y; μ | m] := by
  rw [condCov_comm, condCov_comm m X Y]; exact condCov_neg_left m Y X μ

theorem condCov_smul_left (c : ℝ) (X Y : Ω → ℝ) :
    cov[c • X, Y; μ | m] =ᵐ[μ] c • cov[X, Y; μ | m] := by
  refine (condExp_congr_ae ?_).trans (condExp_smul c _ m)
  filter_upwards [condExp_smul (m := m) c X] with ω hω
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hω]; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem condCov_smul_right (c : ℝ) (X Y : Ω → ℝ) :
    cov[X, c • Y; μ | m] =ᵐ[μ] c • cov[X, Y; μ | m] := by
  rw [condCov_comm, condCov_comm m X Y]; exact condCov_smul_left c Y X

/-- Under a finite measure, conditional covariance is bilinear (additive/subtractive) on `L²`. -/
theorem condCov_add_left [IsFiniteMeasure μ] (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hZ : MemLp Z 2 μ) : cov[X + Y, Z; μ | m] =ᵐ[μ] cov[X, Z; μ | m] + cov[Y, Z; μ | m] := by
  have hZc := hZ.sub (hZ.condExp (m := m) one_le_two)
  refine (condExp_congr_ae ?_).trans (condExp_add ((hX.sub (hX.condExp one_le_two)).integrable_mul
    hZc) ((hY.sub (hY.condExp one_le_two)).integrable_mul hZc) m)
  filter_upwards [condExp_add (hX.integrable one_le_two) (hY.integrable one_le_two) m] with ω hω
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply]; rw [hω]; simp only [Pi.add_apply]; ring

theorem condCov_add_right [IsFiniteMeasure μ] (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hZ : MemLp Z 2 μ) : cov[X, Y + Z; μ | m] =ᵐ[μ] cov[X, Y; μ | m] + cov[X, Z; μ | m] := by
  rw [condCov_comm m X (Y + Z), condCov_comm m X Y, condCov_comm m X Z]
  exact condCov_add_left hY hZ hX

theorem condCov_sub_left [IsFiniteMeasure μ] (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hZ : MemLp Z 2 μ) : cov[X - Y, Z; μ | m] =ᵐ[μ] cov[X, Z; μ | m] - cov[Y, Z; μ | m] := by
  rw [sub_eq_add_neg]
  filter_upwards [condCov_add_left (m := m) hX hY.neg hZ, condCov_neg_left m Y Z μ] with ω h1 h2
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at h1 h2 ⊢; rw [h1, h2, sub_eq_add_neg]

theorem condCov_sub_right [IsFiniteMeasure μ] (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hZ : MemLp Z 2 μ) : cov[X, Y - Z; μ | m] =ᵐ[μ] cov[X, Y; μ | m] - cov[X, Z; μ | m] := by
  rw [condCov_comm m X (Y - Z), condCov_comm m X Y, condCov_comm m X Z]
  exact condCov_sub_left hY hZ hX

/-- **Computational formula**: `cov[X, Y; μ | m] =ᵐ[μ] μ[X * Y | m] - μ[X | m] * μ[Y | m]`. -/
theorem condCov_ae_eq_condExp_mul_sub_mul_condExp (hm : m ≤ m₀) [IsFiniteMeasure μ]
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    cov[X, Y; μ | m] =ᵐ[μ] μ[X * Y | m] - μ[X | m] * μ[Y | m] := by
  have hEX := hX.condExp (m := m) one_le_two; have hEY := hY.condExp (m := m) one_le_two
  have hId := condExp_of_stronglyMeasurable hm
    (stronglyMeasurable_condExp.mul stronglyMeasurable_condExp) (hEX.integrable_mul hEY)
  have hexp : (X - μ[X | m]) * (Y - μ[Y | m]) =
      (X * Y - X * μ[Y | m]) - (μ[X | m] * Y - μ[X | m] * μ[Y | m]) := by ext ω; simp; ring
  rw [condCov, hexp]
  filter_upwards [condExp_sub ((hX.integrable_mul hY).sub (hX.integrable_mul hEY))
      ((hEX.integrable_mul hY).sub (hEX.integrable_mul hEY)) m,
    condExp_sub (hX.integrable_mul hY) (hX.integrable_mul hEY) m,
    condExp_sub (hEX.integrable_mul hY) (hEX.integrable_mul hEY) m,
    condExp_mul_of_stronglyMeasurable_right (m := m) stronglyMeasurable_condExp
      (hX.integrable_mul hEY) (hX.integrable one_le_two),
    condExp_mul_of_stronglyMeasurable_left (m := m) stronglyMeasurable_condExp
      (hEX.integrable_mul hY) (hY.integrable one_le_two)] with ω h1 h2 h3 h4 h5
  simp only [Pi.sub_apply, Pi.mul_apply] at h1 h2 h3 h4 h5 ⊢
  rw [h1, h2, h3, h4, h5, hId]; simp only [Pi.mul_apply]; ring
end CondCovBasic

/-! ### 2. Conditional Variance Complements -/
section CondVarComplement
variable {Ω : Type*} {m₀ m : MeasurableSpace Ω} {X Y : Ω → ℝ} {μ : Measure[m₀] Ω}

theorem condVar_nonneg (m : MeasurableSpace Ω) (X : Ω → ℝ) (μ : Measure[m₀] Ω) :
    0 ≤ᵐ[μ] Var[X; μ | m] := condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)

theorem integral_condVar (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)] (X : Ω → ℝ) :
    ∫ ω, Var[X; μ | m] ω ∂μ = ∫ ω, (X ω - μ[X | m] ω) ^ 2 ∂μ := integral_condExp hm

/-- Polarization expansions of `Var[X ± Y; μ | m]`. -/
theorem condVar_add_ae [IsFiniteMeasure μ] (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Var[X + Y; μ | m] =ᵐ[μ] Var[X; μ | m] + (2 : ℝ) • cov[X, Y; μ | m] + Var[Y; μ | m] := by
  filter_upwards [condCov_add_left (m := m) hX hY (hX.add hY),
    condCov_add_right (m := m) hX hX hY, condCov_add_right (m := m) hY hX hY] with ω h1 h2 h3
  rw [← condCov_self m (X + Y) μ]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 ⊢
  rw [h1, h2, h3, condCov_self, condCov_self, condCov_comm m Y X]; ring

theorem condVar_sub_ae [IsFiniteMeasure μ] (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Var[X - Y; μ | m] =ᵐ[μ] Var[X; μ | m] - (2 : ℝ) • cov[X, Y; μ | m] + Var[Y; μ | m] := by
  rw [sub_eq_add_neg]
  filter_upwards [condVar_add_ae (m := m) hX hY.neg, condCov_neg_right m X Y μ,
    condVar_neg (m := m) (μ := μ) Y] with ω h1 h2 h3
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at h1 h2 h3 ⊢
  rw [h1, h2, h3]; ring

/-- An `m`-strongly measurable integrable function has identically zero conditional variance. -/
theorem condVar_of_stronglyMeasurable_eq_zero {hm : m ≤ m₀} [SigmaFinite (μ.trim hm)]
    (hX : StronglyMeasurable[m] X) (hXint : Integrable X μ) : Var[X; μ | m] = 0 := by
  rw [← condCov_self]; exact condCov_of_stronglyMeasurable_left hX hXint

/-- Under a finite measure, `Var[X; μ | m] =ᵐ[μ] 0 ↔ X =ᵐ[μ] μ[X | m]` for `X ∈ L²(μ)`. -/
theorem condVar_ae_eq_zero_iff (hm : m ≤ m₀) [IsFiniteMeasure μ] (hX : MemLp X 2 μ) :
    Var[X; μ | m] =ᵐ[μ] 0 ↔ X =ᵐ[μ] μ[X | m] := by
  have hsq : Integrable (fun ω ↦ (X ω - μ[X | m] ω) ^ 2) μ :=
    (hX.sub (hX.condExp one_le_two)).integrable_sq
  refine ⟨fun h0 ↦ ?_, fun hXeq ↦ ?_⟩
  · have hint : ∫ ω, (X ω - μ[X | m] ω) ^ 2 ∂μ = 0 := by
      rw [← integral_condVar hm X, integral_congr_ae h0]; simp
    exact ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hsq).mp hint).mono
      fun _ hω ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hω)
  · rw [condVar]
    refine (condExp_congr_ae (f := (X - μ[X | m]) ^ 2) (g := 0) ?_).trans (by rw [condExp_zero])
    exact hXeq.mono fun _ hω ↦ by simp [hω]
end CondVarComplement

/-! ### 3. Laws of Total Covariance, Tower Laws, and Conditional Cauchy–Schwarz -/
section TotalCovarianceAndCS
variable {Ω : Type*} {m₀ m₁ m₂ m : MeasurableSpace Ω} {X Y : Ω → ℝ} {μ : Measure[m₀] Ω}

/-- **Law of total covariance** (Eve's law):
`μ[cov[X, Y; μ | m]] + cov[μ[X | m], μ[Y | m]; μ] = cov[X, Y; μ]`. -/
theorem integral_condCov_add_covariance_condExp (hm : m ≤ m₀) [IsProbabilityMeasure μ]
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    μ[cov[X, Y; μ | m]] + cov[μ[X | m], μ[Y | m]; μ] = cov[X, Y; μ] := by
  have hEX := hX.condExp (m := m) one_le_two; have hEY := hY.condExp (m := m) one_le_two
  rw [integral_congr_ae (condCov_ae_eq_condExp_mul_sub_mul_condExp hm hX hY),
    covariance_eq_sub hEX hEY, integral_sub' integrable_condExp (hEX.integrable_mul hEY),
    integral_condExp hm, integral_condExp hm, integral_condExp hm, covariance_eq_sub hX hY]; ring

/-- **Tower laws for conditional covariance and variance** (`m₁ ≤ m₂ ≤ m₀`). -/
theorem condExp_condCov_add_condCov_condExp (h₁₂ : m₁ ≤ m₂) (h₂ : m₂ ≤ m₀) [IsFiniteMeasure μ]
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    μ[cov[X, Y; μ | m₂] | m₁] + cov[μ[X | m₂], μ[Y | m₂]; μ | m₁] =ᵐ[μ] cov[X, Y; μ | m₁] := by
  have h₁ : m₁ ≤ m₀ := h₁₂.trans h₂
  have hEX₂ := hX.condExp (m := m₂) one_le_two; have hEY₂ := hY.condExp (m := m₂) one_le_two
  filter_upwards [condExp_congr_ae (m := m₁) (condCov_ae_eq_condExp_mul_sub_mul_condExp h₂ hX hY),
    condExp_sub (m := m₁) (f := μ[X * Y | m₂]) (g := μ[X | m₂] * μ[Y | m₂])
      integrable_condExp (hEX₂.integrable_mul hEY₂),
    condExp_condExp_of_le (μ := μ) (f := X * Y) h₁₂ h₂,
    condExp_condExp_of_le (μ := μ) (f := X) h₁₂ h₂,
    condExp_condExp_of_le (μ := μ) (f := Y) h₁₂ h₂,
    condCov_ae_eq_condExp_mul_sub_mul_condExp h₁ hEX₂ hEY₂,
    condCov_ae_eq_condExp_mul_sub_mul_condExp h₁ hX hY] with ω h1 h2 h3 h4 h5 h6 h7
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply] at h1 h2 h3 h4 h5 h6 h7 ⊢
  rw [h1, h2, h3, h6, h4, h5, h7]; ring

theorem condExp_condVar_add_condVar_condExp (h₁₂ : m₁ ≤ m₂) (h₂ : m₂ ≤ m₀) [IsFiniteMeasure μ]
    (hX : MemLp X 2 μ) : μ[Var[X; μ | m₂] | m₁] + Var[μ[X | m₂]; μ | m₁] =ᵐ[μ] Var[X; μ | m₁] := by
  simpa only [condCov_self] using condExp_condCov_add_condCov_condExp h₁₂ h₂ hX hX

/-- Conditioning on a finer σ-algebra decreases expected conditional variance. -/
theorem integral_condVar_anti (h₁₂ : m₁ ≤ m₂) (h₂ : m₂ ≤ m₀) [IsFiniteMeasure μ]
    (hX : MemLp X 2 μ) : μ[Var[X; μ | m₂]] ≤ μ[Var[X; μ | m₁]] := by
  have ht := integral_congr_ae (condExp_condVar_add_condVar_condExp h₁₂ h₂ hX)
  rw [integral_add' integrable_condExp integrable_condVar, integral_condExp (h₁₂.trans h₂)] at ht
  linarith [integral_nonneg_of_ae (condVar_nonneg m₁ (μ[X | m₂]) μ)]

private lemma quad_discriminant_le_of_forall_rat {a b c : ℝ} (ha : 0 ≤ a)
    (hq : ∀ q : ℚ, 0 ≤ (q : ℝ) ^ 2 * a + 2 * (q : ℝ) * b + c) : b ^ 2 ≤ a * c := by
  by_contra hlt; push Not at hlt
  rcases ha.eq_or_lt with rfl | ha_pos
  · rcases lt_or_gt_of_ne (show b ≠ 0 by intro hb; simp [hb] at hlt) with hb | hb
    · obtain ⟨q, hq_gt⟩ := exists_rat_gt (-c / (2 * b))
      linarith [hq q, (div_lt_iff_of_neg (by linarith)).mp hq_gt]
    · obtain ⟨q, hq_lt⟩ := exists_rat_lt (-c / (2 * b))
      linarith [hq q, (lt_div_iff₀ (by linarith)).mp hq_lt]
  · set δ : ℝ := Real.sqrt ((b ^ 2 - a * c) / a ^ 2)
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (div_pos (by linarith) (sq_pos_of_pos ha_pos))
    obtain ⟨q, hql, hqr⟩ := exists_rat_btwn (show -(b / a) - δ < -(b / a) + δ by linarith)
    have habs : |(q : ℝ) + b / a| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hdiff_sq : ((q : ℝ) + b / a) ^ 2 < (b ^ 2 - a * c) / a ^ 2 := by
      have h1 := sq_lt_sq' (by linarith [abs_nonneg ((q : ℝ) + b / a)]) habs
      rwa [sq_abs, Real.sq_sqrt (div_nonneg (by linarith) (sq_nonneg a))] at h1
    have hcomp : (q : ℝ) ^ 2 * a + 2 * (q : ℝ) * b + c =
        a * ((q : ℝ) + b / a) ^ 2 - (b ^ 2 - a * c) / a := by field_simp [ha_pos.ne']; ring
    have hmul : a * ((b ^ 2 - a * c) / a ^ 2) = (b ^ 2 - a * c) / a := by field_simp [ha_pos.ne']
    linarith [hq q, hmul ▸ mul_lt_mul_of_pos_left hdiff_sq ha_pos]

/-- **Conditional Cauchy–Schwarz inequality**:
`cov[X, Y; μ | m] ^ 2 ≤ᵐ[μ] Var[X; μ | m] * Var[Y; μ | m]`. -/
theorem condCov_sq_ae_le_condVar_mul [IsFiniteMeasure μ] (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    cov[X, Y; μ | m] ^ 2 ≤ᵐ[μ] Var[X; μ | m] * Var[Y; μ | m] := by
  have hq : ∀ q : ℚ, ∀ᵐ ω ∂μ,
      0 ≤ (q : ℝ) ^ 2 * Var[X; μ | m] ω + 2 * (q : ℝ) * cov[X, Y; μ | m] ω +
        Var[Y; μ | m] ω := fun q ↦ by
    filter_upwards [condVar_nonneg m ((q : ℝ) • X + Y) μ,
      condVar_add_ae (m := m) (hX.const_smul (q : ℝ)) hY,
      condVar_smul (m := m) (μ := μ) (q : ℝ) X,
      condCov_smul_left (m := m) (μ := μ) (q : ℝ) X Y] with ω hnn hadd hsmulV hsmulC
    simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hnn hadd hsmulV hsmulC
    linarith
  filter_upwards [condVar_nonneg m X μ, ae_all_iff.mpr hq] with ω hnn hω
  exact quad_discriminant_le_of_forall_rat hnn hω

theorem abs_condCov_ae_le_sqrt_condVar_mul [IsFiniteMeasure μ]
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    ∀ᵐ ω ∂μ, |cov[X, Y; μ | m] ω| ≤ √(Var[X; μ | m] ω) * √(Var[Y; μ | m] ω) := by
  filter_upwards [condCov_sq_ae_le_condVar_mul (m := m) hX hY,
    condVar_nonneg m X μ] with ω hcs hnn
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hnn]; exact Real.sqrt_le_sqrt hcs
end TotalCovarianceAndCS

/-! ### 4. Conditional Orthogonality and $L^2$ Projection Optimality -/
section ConditionalProjection
variable {Ω : Type*} {m₀ m : MeasurableSpace Ω} {X Z : Ω → ℝ} {μ : Measure[m₀] Ω}

private lemma condExp_add_sq_ae_of_cross_zero {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hfg : μ[fun ω ↦ g ω * f ω | m] =ᵐ[μ] 0) :
    μ[fun ω ↦ (f ω + g ω) ^ 2 | m] =ᵐ[μ]
      μ[fun ω ↦ f ω ^ 2 | m] + μ[fun ω ↦ g ω ^ 2 | m] := by
  have hexp : (fun ω ↦ (f ω + g ω) ^ 2) =
      ((fun ω ↦ f ω ^ 2) + (2 : ℝ) • fun ω ↦ g ω * f ω) + fun ω ↦ g ω ^ 2 := by
    ext ω; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h2gf : Integrable ((2 : ℝ) • fun ω ↦ g ω * f ω) μ :=
    (show Integrable (fun ω ↦ g ω * f ω) μ from hg.integrable_mul hf).smul (2 : ℝ)
  rw [hexp]
  filter_upwards [condExp_add (hf.integrable_sq.add h2gf) hg.integrable_sq m,
    condExp_add hf.integrable_sq h2gf m, condExp_smul (m := m) (2 : ℝ) (fun ω ↦ g ω * f ω),
    hfg] with ω h1 h2 h3 h4
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4]; ring

/-- Conditional orthogonality: `μ[Z * (X - μ[X | m]) | m] =ᵐ[μ] 0` for `m`-measurable `Z ∈ L²`. -/
theorem condExp_mul_sub_condExp_ae_eq_zero [IsFiniteMeasure μ] (hX : MemLp X 2 μ)
    (hZ : MemLp Z 2 μ) (hZm : AEStronglyMeasurable[m] Z μ) : μ[Z * (X - μ[X | m]) | m] =ᵐ[μ] 0 := by
  have hEX := hX.condExp (m := m) one_le_two
  refine (condExp_mul_of_aestronglyMeasurable_left hZm (hZ.integrable_mul (hX.sub hEX))
    ((hX.sub hEX).integrable one_le_two)).trans ?_
  have hidem : μ[μ[X | m] | m] = μ[X | m] := by
    by_cases hm : m ≤ m₀
    · exact condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp integrable_condExp
    · simp [condExp_of_not_le hm]
  filter_upwards [condExp_sub (hX.integrable one_le_two) (hEX.integrable one_le_two) m] with ω hω
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.zero_apply] at hω ⊢
  rw [hω, hidem, sub_self, mul_zero]

section Proj
variable (hm : m ≤ m₀) [IsFiniteMeasure μ] (hX : MemLp X 2 μ) (hZ : MemLp Z 2 μ)
  (hZm : AEStronglyMeasurable[m] Z μ)
include hm hX hZ hZm

theorem integral_mul_sub_condExp_eq_zero : ∫ ω, Z ω * (X ω - μ[X | m] ω) ∂μ = 0 :=
  (integral_condExp (μ := μ) hm (f := Z * (X - μ[X | m]))).symm.trans <| by
    rw [integral_congr_ae (condExp_mul_sub_condExp_ae_eq_zero hX hZ hZm)]; simp

/-- **Conditional Pythagorean identity**:
`μ[(X - Z) ^ 2 | m] =ᵐ[μ] Var[X; μ | m] + (μ[X | m] - Z) ^ 2`. -/
theorem condExp_sub_sq_ae_eq :
    μ[(X - Z) ^ 2 | m] =ᵐ[μ] Var[X; μ | m] + (μ[X | m] - Z) ^ 2 := by
  have hEX := hX.condExp (m := m) one_le_two
  have hdiff_m : AEStronglyMeasurable[m] (μ[X | m] - Z) μ :=
    stronglyMeasurable_condExp.aestronglyMeasurable.sub hZm
  have hsum : (X - Z) ^ 2 = fun ω ↦ ((X - μ[X | m]) ω + (μ[X | m] - Z) ω) ^ 2 := by
    ext ω; simp only [Pi.pow_apply, Pi.sub_apply]; ring
  rw [hsum]
  filter_upwards [condExp_add_sq_ae_of_cross_zero (hX.sub hEX) (hEX.sub hZ)
      (condExp_mul_sub_condExp_ae_eq_zero (m := m) hX (hEX.sub hZ) hdiff_m),
    condExp_of_aestronglyMeasurable' hm ((continuous_pow 2).comp_aestronglyMeasurable hdiff_m)
      (hEX.sub hZ).integrable_sq] with ω h1 h2
  simp only [Pi.add_apply] at h1 ⊢; rw [h1, h2]; rfl

/-- **Integrated Pythagorean / best $L^2$ predictor identity** and uniqueness. -/
theorem integral_sub_sq_eq_add_sub_condExp_sq :
    ∫ ω, (X ω - Z ω) ^ 2 ∂μ =
      ∫ ω, (X ω - μ[X | m] ω) ^ 2 ∂μ + ∫ ω, (μ[X | m] ω - Z ω) ^ 2 ∂μ := by
  have hsq : Integrable (fun ω ↦ (μ[X | m] ω - Z ω) ^ 2) μ :=
    ((hX.condExp one_le_two).sub hZ).integrable_sq
  have h1 : ∫ ω, (X ω - Z ω) ^ 2 ∂μ = ∫ ω, (Var[X; μ | m] ω + (μ[X | m] ω - Z ω) ^ 2) ∂μ :=
    (integral_condExp hm (f := (X - Z) ^ 2)).symm.trans
      (integral_congr_ae (condExp_sub_sq_ae_eq hm hX hZ hZm))
  rw [h1, integral_add integrable_condVar hsq, integral_condVar hm X]

theorem integral_sub_sq_eq_integral_condVar_iff :
    ∫ ω, (X ω - Z ω) ^ 2 ∂μ = ∫ ω, Var[X; μ | m] ω ∂μ ↔ Z =ᵐ[μ] μ[X | m] := by
  have hsq : Integrable (fun ω ↦ (μ[X | m] ω - Z ω) ^ 2) μ :=
    ((hX.condExp one_le_two).sub hZ).integrable_sq
  rw [integral_sub_sq_eq_add_sub_condExp_sq hm hX hZ hZm, integral_condVar hm X, add_eq_left,
    integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hsq]
  exact ⟨fun h ↦ h.mono fun _ hω ↦ (sub_eq_zero.mp (sq_eq_zero_iff.mp hω)).symm,
    fun h ↦ h.mono fun _ hω ↦ by simp [hω]⟩
end Proj
end ConditionalProjection

/-! ### 5. Conditioning on a Random Variable and Doob–Dynkin Factorization -/
section CondGiven
variable {Ω γ : Type*} {m₀ : MeasurableSpace Ω} [mγ : MeasurableSpace γ]
  {W : Ω → γ} {X Y : Ω → ℝ} {μ : Measure[m₀] Ω}

variable (W X μ) in
/-- Conditional expectation of `X` given a random variable `W : Ω → γ`. -/
def condExpGiven : Ω → ℝ := μ[X | mγ.comap W]

variable (W X μ) in
/-- Conditional variance of `X` given a random variable `W : Ω → γ`. -/
def condVarGiven : Ω → ℝ := Var[X; μ | mγ.comap W]

variable (W X Y μ) in
/-- Conditional covariance of `X` and `Y` given a random variable `W : Ω → γ`. -/
def condCovGiven : Ω → ℝ := cov[X, Y; μ | mγ.comap W]

theorem condExpGiven_def (W : Ω → γ) (X : Ω → ℝ) (μ : Measure[m₀] Ω) :
    condExpGiven W X μ = μ[X | mγ.comap W] := by rfl

theorem condVarGiven_def (W : Ω → γ) (X : Ω → ℝ) (μ : Measure[m₀] Ω) :
    condVarGiven W X μ = Var[X; μ | mγ.comap W] := by rfl

theorem condCovGiven_def (W : Ω → γ) (X Y : Ω → ℝ) (μ : Measure[m₀] Ω) :
    condCovGiven W X Y μ = cov[X, Y; μ | mγ.comap W] := by rfl

@[simp, grind =] theorem condExpGiven_zero (W : Ω → γ) (μ : Measure[m₀] Ω) :
    condExpGiven W 0 μ = 0 := by simp [condExpGiven]

@[simp, grind =] theorem condVarGiven_zero (W : Ω → γ) (μ : Measure[m₀] Ω) :
    condVarGiven W 0 μ = 0 := by simp [condVarGiven]

@[simp, grind =] theorem condCovGiven_self (W : Ω → γ) (X : Ω → ℝ) (μ : Measure[m₀] Ω) :
    condCovGiven W X X μ = condVarGiven W X μ := condCov_self (mγ.comap W) X μ

@[simp, grind =] theorem condCovGiven_zero_left (W : Ω → γ) (Y : Ω → ℝ) (μ : Measure[m₀] Ω) :
    condCovGiven W 0 Y μ = 0 := condCov_zero_left (mγ.comap W) Y μ

@[simp, grind =] theorem condCovGiven_zero_right (W : Ω → γ) (X : Ω → ℝ) (μ : Measure[m₀] Ω) :
    condCovGiven W X 0 μ = 0 := condCov_zero_right (mγ.comap W) X μ

theorem condCovGiven_comm (W : Ω → γ) (X Y : Ω → ℝ) (μ : Measure[m₀] Ω) :
    condCovGiven W X Y μ = condCovGiven W Y X μ := condCov_comm (mγ.comap W) X Y μ

theorem condVarGiven_nonneg (W : Ω → γ) (X : Ω → ℝ) (μ : Measure[m₀] Ω) :
    0 ≤ᵐ[μ] condVarGiven W X μ := condVar_nonneg (mγ.comap W) X μ

theorem integral_condVarGiven (hW : Measurable W) [SigmaFinite (μ.trim hW.comap_le)] (X : Ω → ℝ) :
    ∫ ω, condVarGiven W X μ ω ∂μ = ∫ ω, (X ω - condExpGiven W X μ ω) ^ 2 ∂μ :=
  integral_condVar hW.comap_le X

theorem integral_condCovGiven_add_covariance [IsProbabilityMeasure μ] (hW : Measurable W)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    μ[condCovGiven W X Y μ] + cov[condExpGiven W X μ, condExpGiven W Y μ; μ] = cov[X, Y; μ] :=
  integral_condCov_add_covariance_condExp hW.comap_le hX hY

theorem integral_condVarGiven_add_variance [IsProbabilityMeasure μ] (hW : Measurable W)
    (hX : MemLp X 2 μ) : μ[condVarGiven W X μ] + Var[condExpGiven W X μ; μ] = Var[X; μ] :=
  integral_condVar_add_variance_condExp hW.comap_le hX

theorem condCovGiven_sq_ae_le_condVarGiven_mul [IsFiniteMeasure μ]
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    condCovGiven W X Y μ ^ 2 ≤ᵐ[μ] condVarGiven W X μ * condVarGiven W Y μ :=
  condCov_sq_ae_le_condVar_mul hX hY

private lemma exists_measurable_of_comap {f : Ω → ℝ}
    (hf : StronglyMeasurable[mγ.comap W] f) : ∃ g : γ → ℝ, Measurable g ∧ f = g ∘ W := by
  obtain ⟨g, hg, hEq⟩ := hf.exists_eq_measurable_comp; exact ⟨g, hg.measurable, hEq⟩

/-- **Doob–Dynkin factorizations** for `condExpGiven`, `condVarGiven`, and `condCovGiven`. -/
theorem exists_measurable_condExpGiven (W : Ω → γ) (X : Ω → ℝ) (μ : Measure[m₀] Ω) :
    ∃ g : γ → ℝ, Measurable g ∧ condExpGiven W X μ = g ∘ W :=
  exists_measurable_of_comap (stronglyMeasurable_condExp (m := mγ.comap W) (μ := μ) (f := X))

theorem exists_measurable_condVarGiven (W : Ω → γ) (X : Ω → ℝ) (μ : Measure[m₀] Ω) :
    ∃ g : γ → ℝ, Measurable g ∧ condVarGiven W X μ = g ∘ W :=
  exists_measurable_of_comap (stronglyMeasurable_condVar (m := mγ.comap W) (μ := μ) (X := X))

theorem exists_measurable_condCovGiven (W : Ω → γ) (X Y : Ω → ℝ) (μ : Measure[m₀] Ω) :
    ∃ g : γ → ℝ, Measurable g ∧ condCovGiven W X Y μ = g ∘ W :=
  exists_measurable_of_comap (stronglyMeasurable_condCov (m := mγ.comap W) (μ := μ))

/-- Conditional orthogonality and Pythagorean projection identities against `f ∘ W`. -/
theorem integral_comp_mul_sub_condExpGiven_eq_zero [IsFiniteMeasure μ] (hW : Measurable W)
    (hX : MemLp X 2 μ) {f : γ → ℝ} (hf : Measurable f) (hfW : MemLp (f ∘ W) 2 μ) :
    ∫ ω, f (W ω) * (X ω - condExpGiven W X μ ω) ∂μ = 0 :=
  integral_mul_sub_condExp_eq_zero hW.comap_le hX hfW
    (hf.comp (comap_measurable W)).stronglyMeasurable.aestronglyMeasurable

theorem integral_sub_comp_sq_eq_add [IsFiniteMeasure μ] (hW : Measurable W)
    (hX : MemLp X 2 μ) {f : γ → ℝ} (hf : Measurable f) (hfW : MemLp (f ∘ W) 2 μ) :
    ∫ ω, (X ω - f (W ω)) ^ 2 ∂μ =
      ∫ ω, (X ω - condExpGiven W X μ ω) ^ 2 ∂μ +
        ∫ ω, (condExpGiven W X μ ω - f (W ω)) ^ 2 ∂μ :=
  integral_sub_sq_eq_add_sub_condExp_sq hW.comap_le hX hfW
    (hf.comp (comap_measurable W)).stronglyMeasurable.aestronglyMeasurable

/-- Pushforward projection identity against `μ.map W` for a Doob–Dynkin factor `g`. -/
theorem integral_sub_comp_sq_eq_add_map [IsFiniteMeasure μ] (hW : Measurable W)
    (hX : MemLp X 2 μ) {f g : γ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfW : MemLp (f ∘ W) 2 μ) (hg_eq : condExpGiven W X μ = g ∘ W) :
    ∫ ω, (X ω - f (W ω)) ^ 2 ∂μ =
      ∫ ω, condVarGiven W X μ ω ∂μ + ∫ y, (g y - f y) ^ 2 ∂(μ.map W) := by
  rw [integral_sub_comp_sq_eq_add hW hX hf hfW, ← integral_condVarGiven hW X, hg_eq]
  congr 1; exact (integral_map hW.aemeasurable
    ((hg.sub hf).pow_const 2).stronglyMeasurable.aestronglyMeasurable).symm
end CondGiven

/-! ### 6. Finite-Linear-Combination and Varying-Coefficient Least-Squares Optimality -/
section FiniteLinearRegression
variable {Ω γ ι : Type*} {m₀ : MeasurableSpace Ω} [mγ : MeasurableSpace γ]
  {W : Ω → γ} {X : Ω → ℝ} {μ : Measure[m₀] Ω}

private lemma memLp_finset_sum_mul (s : Finset ι) (β : ι → ℝ) {ψ : ι → Ω → ℝ}
    (hψ : ∀ j ∈ s, MemLp (ψ j) 2 μ) : MemLp (fun ω ↦ ∑ j ∈ s, β j * ψ j ω) 2 μ := by
  simpa only [Pi.smul_apply, smul_eq_mul] using
    memLp_finsetSum s fun j hj ↦ (hψ j hj).const_smul (β j)

private lemma integral_add_sq_eq {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ ω, (f ω + g ω) ^ 2 ∂μ =
      ∫ ω, f ω ^ 2 ∂μ + 2 * ∫ ω, g ω * f ω ∂μ + ∫ ω, g ω ^ 2 ∂μ := by
  have hf2 : Integrable (fun ω ↦ f ω ^ 2) μ := hf.integrable_sq
  have h2gf : Integrable (fun ω ↦ 2 * (g ω * f ω)) μ := (hg.integrable_mul hf).const_mul 2
  have hf2a : Integrable (fun ω ↦ f ω ^ 2 + 2 * (g ω * f ω)) μ := hf2.add h2gf
  have hexp : (fun ω ↦ (f ω + g ω) ^ 2) = fun ω ↦ (f ω ^ 2 + 2 * (g ω * f ω)) + g ω ^ 2 := by
    ext ω; ring
  rw [hexp, integral_add hf2a (show Integrable (fun ω ↦ g ω ^ 2) μ from hg.integrable_sq),
    integral_add hf2 h2gf, integral_const_mul]

section Span
variable [IsFiniteMeasure μ] (hW : Measurable W) (hX : MemLp X 2 μ) (s : Finset ι)
  {φ : ι → γ → ℝ} (hφm : ∀ j ∈ s, Measurable (φ j))
  (hφlp : ∀ j ∈ s, MemLp (fun ω ↦ φ j (W ω)) 2 μ)
include hW hX hφm hφlp

/-- **Pythagorean reduction for finite linear combinations of `φ j ∘ W`**:
`∫ (X - ∑ β j * φ j (W)) ^ 2` splits into `∫ condVarGiven W X μ` plus the error against
`condExpGiven W X μ`. -/
theorem integral_sub_sum_mul_comp_sq (β : ι → ℝ) :
    ∫ ω, (X ω - ∑ j ∈ s, β j * φ j (W ω)) ^ 2 ∂μ =
      ∫ ω, condVarGiven W X μ ω ∂μ +
        ∫ ω, (condExpGiven W X μ ω - ∑ j ∈ s, β j * φ j (W ω)) ^ 2 ∂μ := by
  rw [integral_condVarGiven hW X]
  exact integral_sub_comp_sq_eq_add hW hX
    (Finset.measurable_sum s fun j hj ↦ measurable_const.mul (hφm j hj))
    (memLp_finset_sum_mul s β hφlp)

theorem integral_sub_sum_mul_comp_sq_le_iff (β₁ β₂ : ι → ℝ) :
    ∫ ω, (X ω - ∑ j ∈ s, β₁ j * φ j (W ω)) ^ 2 ∂μ ≤
        ∫ ω, (X ω - ∑ j ∈ s, β₂ j * φ j (W ω)) ^ 2 ∂μ ↔
      ∫ ω, (condExpGiven W X μ ω - ∑ j ∈ s, β₁ j * φ j (W ω)) ^ 2 ∂μ ≤
        ∫ ω, (condExpGiven W X μ ω - ∑ j ∈ s, β₂ j * φ j (W ω)) ^ 2 ∂μ := by
  rw [integral_sub_sum_mul_comp_sq hW hX s hφm hφlp β₁,
    integral_sub_sum_mul_comp_sq hW hX s hφm hφlp β₂]
  exact add_le_add_iff_left _

private lemma integral_mul_comp_sub_sum_eq (β : ι → ℝ) {i : ι} (hi : i ∈ s) :
    ∫ ω, φ i (W ω) * (X ω - ∑ j ∈ s, β j * φ j (W ω)) ∂μ =
      ∫ ω, φ i (W ω) * condExpGiven W X μ ω ∂μ -
        ∑ j ∈ s, β j * ∫ ω, φ i (W ω) * φ j (W ω) ∂μ := by
  have hiX : Integrable (fun ω ↦ φ i (W ω) * X ω) μ := (hφlp i hi).integrable_mul hX
  have hiE : Integrable (fun ω ↦ φ i (W ω) * condExpGiven W X μ ω) μ :=
    (hφlp i hi).integrable_mul (hX.condExp one_le_two)
  have hce : ∫ ω, φ i (W ω) * X ω ∂μ = ∫ ω, φ i (W ω) * condExpGiven W X μ ω ∂μ := by
    have h0 := integral_comp_mul_sub_condExpGiven_eq_zero hW hX (hφm i hi) (hφlp i hi)
    have hsub : (fun ω ↦ φ i (W ω) * (X ω - condExpGiven W X μ ω)) =
        fun ω ↦ φ i (W ω) * X ω - φ i (W ω) * condExpGiven W X μ ω := by ext ω; ring
    rw [hsub, integral_sub hiX hiE] at h0; linarith
  have hsep : (fun ω ↦ φ i (W ω) * (X ω - ∑ j ∈ s, β j * φ j (W ω))) =
      fun ω ↦ φ i (W ω) * X ω - ∑ j ∈ s, β j * (φ i (W ω) * φ j (W ω)) := by
    ext ω; simp only [mul_sub, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint : ∀ j ∈ s, Integrable (fun ω ↦ β j * (φ i (W ω) * φ j (W ω))) μ :=
    fun j hj ↦ ((hφlp i hi).integrable_mul (hφlp j hj)).const_mul (β j)
  rw [hsep, integral_sub hiX (integrable_finsetSum s hint), integral_finsetSum s hint, hce]
  simp_rw [integral_const_mul]

/-- **Pythagorean excess from Gram normal equations** for finite linear combinations `φ j ∘ W`. -/
theorem integral_sub_sum_mul_comp_sq_eq_of_normal {β₀ : ι → ℝ}
    (hnorm : ∀ i ∈ s, ∑ j ∈ s, β₀ j * ∫ ω, φ i (W ω) * φ j (W ω) ∂μ =
      ∫ ω, φ i (W ω) * condExpGiven W X μ ω ∂μ) (β : ι → ℝ) :
    ∫ ω, (X ω - ∑ j ∈ s, β j * φ j (W ω)) ^ 2 ∂μ =
      ∫ ω, (X ω - ∑ j ∈ s, β₀ j * φ j (W ω)) ^ 2 ∂μ +
        ∫ ω, (∑ j ∈ s, (β₀ j - β j) * φ j (W ω)) ^ 2 ∂μ := by
  let p₀ : Ω → ℝ := fun ω ↦ ∑ j ∈ s, β₀ j * φ j (W ω)
  let d : Ω → ℝ := fun ω ↦ ∑ j ∈ s, (β₀ j - β j) * φ j (W ω)
  have hres : MemLp (fun ω ↦ X ω - p₀ ω) 2 μ := hX.sub (memLp_finset_sum_mul s β₀ hφlp)
  have hcross : ∫ ω, d ω * (X ω - p₀ ω) ∂μ = 0 := by
    have hpt : (fun ω ↦ d ω * (X ω - p₀ ω)) =
        fun ω ↦ ∑ i ∈ s, (β₀ i - β i) * (φ i (W ω) * (X ω - p₀ ω)) := by
      ext ω; simp only [d, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hint : ∀ i ∈ s, Integrable (fun ω ↦ (β₀ i - β i) * (φ i (W ω) * (X ω - p₀ ω))) μ :=
      fun i hi ↦ ((hφlp i hi).integrable_mul hres).const_mul _
    rw [hpt, integral_finsetSum s hint]
    exact Finset.sum_eq_zero fun i hi ↦ by
      rw [integral_const_mul, integral_mul_comp_sub_sum_eq hW hX s hφm hφlp β₀ hi, hnorm i hi,
        sub_self, mul_zero]
  have hrew : (fun ω ↦ (X ω - ∑ j ∈ s, β j * φ j (W ω)) ^ 2) =
      fun ω ↦ ((X ω - p₀ ω) + d ω) ^ 2 := by
    ext ω; have : ∑ j ∈ s, β j * φ j (W ω) = p₀ ω - d ω := by
      simp only [p₀, d, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [this]; ring
  rw [hrew, integral_add_sq_eq hres (memLp_finset_sum_mul s (fun j ↦ β₀ j - β j) hφlp),
    hcross, mul_zero, add_zero]

/-- **First-order characterization of finite-span least squares**: `β₀` minimizes
`∫ (X - ∑ β j * φ j (W)) ^ 2` over `ι → ℝ` iff `β₀` solves the Gram normal equations against
`condExpGiven W X μ`. -/
theorem isMin_integral_sub_sum_mul_comp_sq_iff (β₀ : ι → ℝ) :
    (∀ β : ι → ℝ, ∫ ω, (X ω - ∑ j ∈ s, β₀ j * φ j (W ω)) ^ 2 ∂μ ≤
        ∫ ω, (X ω - ∑ j ∈ s, β j * φ j (W ω)) ^ 2 ∂μ) ↔
      ∀ i ∈ s, ∑ j ∈ s, β₀ j * ∫ ω, φ i (W ω) * φ j (W ω) ∂μ =
        ∫ ω, φ i (W ω) * condExpGiven W X μ ω ∂μ := by
  classical
  refine ⟨fun hmin i hi ↦ ?_, fun hnorm β ↦ ?_⟩
  · let p₀ : Ω → ℝ := fun ω ↦ ∑ j ∈ s, β₀ j * φ j (W ω)
    have hres : MemLp (fun ω ↦ X ω - p₀ ω) 2 μ := hX.sub (memLp_finset_sum_mul s β₀ hφlp)
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ ω, φ i (W ω) ^ 2 ∂μ) -
        2 * t * (∫ ω, φ i (W ω) * (X ω - p₀ ω) ∂μ) := fun t ↦ by
      let βt : ι → ℝ := fun j ↦ if j = i then β₀ i + t else β₀ j
      have hrew : (fun ω ↦ (X ω - ∑ j ∈ s, βt j * φ j (W ω)) ^ 2) =
          fun ω ↦ ((X ω - p₀ ω) + (-t) * φ i (W ω)) ^ 2 := by
        ext ω
        have hdiff : ∑ j ∈ s, (βt j - β₀ j) * φ j (W ω) = t * φ i (W ω) := by
          rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [βt, hji]) (absurd hi)]; simp [βt]
        have hsum : ∑ j ∈ s, βt j * φ j (W ω) = p₀ ω + t * φ i (W ω) := by
          rw [← hdiff, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsum]; ring
      have hle := hmin βt
      rw [hrew, integral_add_sq_eq hres ((hφlp i hi).const_mul (-t))] at hle
      simp_rw [mul_assoc, mul_pow, neg_sq, integral_const_mul] at hle; linarith
    have hdis := quad_discriminant_le_of_forall_rat (a := ∫ ω, φ i (W ω) ^ 2 ∂μ)
      (b := -∫ ω, φ i (W ω) * (X ω - p₀ ω) ∂μ) (c := 0) (integral_nonneg fun _ ↦ sq_nonneg _)
      fun q ↦ by simpa [mul_neg, sub_eq_add_neg] using hquad (q : ℝ)
    have hzero : ∫ ω, φ i (W ω) * (X ω - p₀ ω) ∂μ = 0 := by nlinarith
    rw [integral_mul_comp_sub_sum_eq hW hX s hφm hφlp β₀ hi] at hzero; linarith
  · rw [integral_sub_sum_mul_comp_sq_eq_of_normal hW hX s hφm hφlp hnorm β]
    exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)
end Span
end FiniteLinearRegression

section VaryingCoeffRegression
variable {Ω ι : Type*} {m₀ m : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
  {Y : Ω → ℝ} {Z α₀ α : ι → Ω → ℝ}

private lemma condExp_finsetSum_ae {f : ι → Ω → ℝ} (s : Finset ι)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    μ[fun ω ↦ ∑ i ∈ s, f i ω | m] =ᵐ[μ] fun ω ↦ ∑ i ∈ s, μ[f i | m] ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact EventuallyEq.of_eq condExp_zero
  | @insert a t hat ih =>
    have ht : ∀ i ∈ t, Integrable (f i) μ := fun i hi ↦ hf i (mem_insert_of_mem hi)
    have hadd : (fun ω ↦ ∑ i ∈ insert a t, f i ω) = f a + fun ω ↦ ∑ i ∈ t, f i ω := by
      ext ω; simp [Finset.sum_insert hat]
    rw [hadd]
    filter_upwards [condExp_add (hf a (mem_insert_self a t)) (integrable_finsetSum t ht) m,
      ih ht] with ω h1 h2; simp only [Pi.add_apply] at h1; simp [Finset.sum_insert hat, h1, h2]

private lemma ae_all_finset {p : ι → Ω → Prop} (s : Finset ι) (hp : ∀ i ∈ s, ∀ᵐ ω ∂μ, p i ω) :
    ∀ᵐ ω ∂μ, ∀ i ∈ s, p i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Eventually.of_forall fun _ _ h ↦ absurd h (Finset.notMem_empty _)
  | @insert a t _ ih =>
    filter_upwards [hp a (mem_insert_self a t),
      ih fun i hi ↦ hp i (mem_insert_of_mem hi)] with ω ha ht i hi
    rcases mem_insert.mp hi with rfl | hmem; exacts [ha, ht i hmem]

private lemma condExp_sum_mul_ae (s : Finset ι) {f g : ι → Ω → ℝ}
    (hfm : ∀ j ∈ s, AEStronglyMeasurable[m] (f j) μ)
    (hfg : ∀ j ∈ s, Integrable (f j * g j) μ) (hg : ∀ j ∈ s, Integrable (g j) μ) :
    μ[fun ω ↦ ∑ j ∈ s, f j ω * g j ω | m] =ᵐ[μ] fun ω ↦ ∑ j ∈ s, f j ω * μ[g j | m] ω := by
  filter_upwards [condExp_finsetSum_ae (m := m) s (f := fun j ω ↦ f j ω * g j ω) hfg,
    ae_all_finset s fun j hj ↦
      condExp_mul_of_aestronglyMeasurable_left (hfm j hj) (hfg j hj) (hg j hj)] with ω h1 h2
  rw [h1]; exact Finset.sum_congr rfl fun j hj ↦ h2 j hj

/-- **Conditional quadratic expansion for varying-coefficient linear predictors**: expanding
`μ[(Y - ∑ j ∈ s, α j * Z j) ^ 2 | m]` pulls `m`-measurable weights `α j` out of the conditional
Gram matrix `μ[Z i * Z j | m]` and cross-moments `μ[Z j * Y | m]`. -/
theorem condExp_sub_sum_mul_sq_ae_eq (s : Finset ι) (hY : MemLp Y 2 μ)
    (hZ : ∀ j ∈ s, MemLp (Z j) 2 μ) (hαm : ∀ j ∈ s, AEStronglyMeasurable[m] (α j) μ)
    (hαZ : ∀ j ∈ s, MemLp (α j * Z j) 2 μ) :
    μ[fun ω ↦ (Y ω - ∑ j ∈ s, α j ω * Z j ω) ^ 2 | m] =ᵐ[μ]
      fun ω ↦ μ[Y ^ 2 | m] ω - 2 * ∑ j ∈ s, α j ω * μ[Z j * Y | m] ω +
        ∑ i ∈ s, ∑ j ∈ s, α i ω * α j ω * μ[Z i * Z j | m] ω := by
  have hp : MemLp (fun ω ↦ ∑ j ∈ s, α j ω * Z j ω) 2 μ := memLp_finsetSum s hαZ
  have hY2 : Integrable (Y ^ 2) μ := hY.integrable_sq
  have hYp : Integrable (fun ω ↦ 2 * ((∑ j ∈ s, α j ω * Z j ω) * Y ω)) μ :=
    (hp.integrable_mul hY).const_mul 2
  have hexp : (fun ω ↦ (Y ω - ∑ j ∈ s, α j ω * Z j ω) ^ 2) =
      (Y ^ 2 - fun ω ↦ 2 * ((∑ j ∈ s, α j ω * Z j ω) * Y ω)) +
        fun ω ↦ (∑ j ∈ s, α j ω * Z j ω) ^ 2 := by
    ext ω; simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]; ring
  have hint_y : ∀ j ∈ s, Integrable (α j * (Z j * Y)) μ := fun j hj ↦ by
    simpa only [mul_assoc] using (hαZ j hj).integrable_mul hY
  have hcross_eq : μ[fun ω ↦ 2 * ((∑ j ∈ s, α j ω * Z j ω) * Y ω) | m] =ᵐ[μ]
      fun ω ↦ 2 * ∑ j ∈ s, α j ω * μ[Z j * Y | m] ω := by
    have hre : (fun ω ↦ 2 * ((∑ j ∈ s, α j ω * Z j ω) * Y ω)) =
        (2 : ℝ) • fun ω ↦ ∑ j ∈ s, α j ω * (Z j * Y) ω := by
      ext ω; simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hre]
    filter_upwards [condExp_smul (m := m) (2 : ℝ) (fun ω ↦ ∑ j ∈ s, α j ω * (Z j * Y) ω),
      condExp_sum_mul_ae (m := m) s hαm hint_y (fun j hj ↦ (hZ j hj).integrable_mul hY)]
      with ω h1 h2; simp only [Pi.smul_apply, smul_eq_mul] at h1; rw [h1, h2]
  have hint_ij : ∀ i ∈ s, ∀ j ∈ s, Integrable ((α i * α j) * (Z i * Z j)) μ := fun i hi j hj ↦ by
    have : (α i * α j) * (Z i * Z j) = (α i * Z i) * (α j * Z j) := by ext ω; simp; ring
    rw [this]; exact (hαZ i hi).integrable_mul (hαZ j hj)
  have hgram_eq : μ[fun ω ↦ (∑ j ∈ s, α j ω * Z j ω) ^ 2 | m] =ᵐ[μ]
      fun ω ↦ ∑ i ∈ s, ∑ j ∈ s, α i ω * α j ω * μ[Z i * Z j | m] ω := by
    have hre : (fun ω ↦ (∑ j ∈ s, α j ω * Z j ω) ^ 2) =
        fun ω ↦ ∑ i ∈ s, ∑ j ∈ s, (α i * α j) ω * (Z i * Z j) ω := by
      ext ω; rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.mul_apply]; ring
    rw [hre]
    filter_upwards [condExp_finsetSum_ae (m := m) s
        (f := fun i ω ↦ ∑ j ∈ s, (α i * α j) ω * (Z i * Z j) ω)
        (fun i hi ↦ integrable_finsetSum s fun j hj ↦ hint_ij i hi j hj),
      ae_all_finset s fun i hi ↦ condExp_sum_mul_ae (m := m) s
        (f := fun j ↦ α i * α j) (g := fun j ↦ Z i * Z j)
        (fun j hj ↦ (hαm i hi).mul (hαm j hj)) (hint_ij i hi)
        (fun j hj ↦ (hZ i hi).integrable_mul (hZ j hj))] with ω h1 h2
    rw [h1]; exact Finset.sum_congr rfl fun i hi ↦ h2 i hi
  rw [hexp]
  filter_upwards [condExp_add (hY2.sub hYp) hp.integrable_sq m, condExp_sub hY2 hYp m,
    hcross_eq, hgram_eq] with ω h1 h2 h3 h4; simp only [Pi.add_apply, Pi.sub_apply] at h1 h2
  rw [h1, h2, h3, h4]

section Normal
variable (s : Finset ι) (hY : MemLp Y 2 μ) (hZ : ∀ j ∈ s, MemLp (Z j) 2 μ)
  (hα₀m : ∀ j ∈ s, AEStronglyMeasurable[m] (α₀ j) μ) (hα₀Z : ∀ j ∈ s, MemLp (α₀ j * Z j) 2 μ)
  (hαm : ∀ j ∈ s, AEStronglyMeasurable[m] (α j) μ) (hαZ : ∀ j ∈ s, MemLp (α j * Z j) 2 μ)
  (hnorm : ∀ i ∈ s, (fun ω ↦ ∑ j ∈ s, α₀ j ω * μ[Z i * Z j | m] ω) =ᵐ[μ] μ[Z i * Y | m])
include hY hZ hα₀m hα₀Z hαm hαZ hnorm

/-- **Conditional Pythagorean identity for varying-coefficient Gram solutions**: if `α₀` solves
`∑ j ∈ s, α₀ j * μ[Z i * Z j | m] =ᵐ μ[Z i * Y | m]`, the conditional MSE of any `α` splits
orthogonally into the minimal conditional MSE plus the conditional squared discrepancy. -/
theorem condExp_sub_sum_mul_sq_ae_eq_of_normal :
    μ[fun ω ↦ (Y ω - ∑ j ∈ s, α j ω * Z j ω) ^ 2 | m] =ᵐ[μ]
      μ[fun ω ↦ (Y ω - ∑ j ∈ s, α₀ j ω * Z j ω) ^ 2 | m] +
        μ[fun ω ↦ (∑ j ∈ s, (α₀ j ω - α j ω) * Z j ω) ^ 2 | m] := by
  let p₀ : Ω → ℝ := fun ω ↦ ∑ j ∈ s, α₀ j ω * Z j ω
  let d : Ω → ℝ := fun ω ↦ ∑ j ∈ s, (α₀ j ω - α j ω) * Z j ω
  have hres : MemLp (Y - p₀) 2 μ := hY.sub (memLp_finsetSum s hα₀Z)
  have hd_j : ∀ j ∈ s, MemLp ((α₀ j - α j) * Z j) 2 μ := fun j hj ↦ by
    simpa only [sub_mul] using (hα₀Z j hj).sub (hαZ j hj)
  have hres_i : ∀ i ∈ s, μ[Z i * (Y - p₀) | m] =ᵐ[μ] 0 := fun i hi ↦ by
    have hsp : Z i * (Y - p₀) = Z i * Y - fun ω ↦ ∑ j ∈ s, α₀ j ω * (Z i * Z j) ω := by
      ext ω; simp only [p₀, Pi.mul_apply, Pi.sub_apply, mul_sub, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hint_j : ∀ j ∈ s, Integrable (α₀ j * (Z i * Z j)) μ := fun j hj ↦ by
      have : α₀ j * (Z i * Z j) = (α₀ j * Z j) * Z i := by ext ω; simp; ring
      rw [this]; exact (hα₀Z j hj).integrable_mul (hZ i hi)
    have hsum_int : Integrable (fun ω ↦ ∑ j ∈ s, α₀ j ω * (Z i * Z j) ω) μ :=
      integrable_finsetSum s hint_j
    rw [hsp]
    filter_upwards [condExp_sub ((hZ i hi).integrable_mul hY) hsum_int m,
      condExp_sum_mul_ae (m := m) s hα₀m hint_j (fun j hj ↦ (hZ i hi).integrable_mul (hZ j hj)),
      hnorm i hi] with ω h1 h2 h3
    simp only [Pi.sub_apply, Pi.zero_apply] at h1 ⊢; rw [h1, h2, h3, sub_self]
  have hcross0 : μ[fun ω ↦ d ω * (Y ω - p₀ ω) | m] =ᵐ[μ] 0 := by
    have hpt : (fun ω ↦ d ω * (Y ω - p₀ ω)) =
        fun ω ↦ ∑ i ∈ s, (α₀ i - α i) ω * (Z i * (Y - p₀)) ω := by
      ext ω; simp only [d, Finset.sum_mul, Pi.mul_apply, Pi.sub_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hint_i : ∀ i ∈ s, Integrable ((α₀ i - α i) * (Z i * (Y - p₀))) μ := fun i hi ↦ by
      simpa only [mul_assoc] using (hd_j i hi).integrable_mul hres
    rw [hpt]
    filter_upwards [condExp_sum_mul_ae (m := m) s (fun i hi ↦ (hα₀m i hi).sub (hαm i hi))
      hint_i (fun i hi ↦ (hZ i hi).integrable_mul hres), ae_all_finset s hres_i] with ω h1 h2
    simp only [Pi.zero_apply] at h2 ⊢
    rw [h1]; exact Finset.sum_eq_zero fun i hi ↦ by rw [h2 i hi, mul_zero]
  have hrew : (fun ω ↦ (Y ω - ∑ j ∈ s, α j ω * Z j ω) ^ 2) =
      fun ω ↦ ((Y ω - p₀ ω) + d ω) ^ 2 := by
    ext ω; have : ∑ j ∈ s, α j ω * Z j ω = p₀ ω - d ω := by
      simp only [p₀, d, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [this]; ring
  rw [hrew]; exact condExp_add_sq_ae_of_cross_zero hres (memLp_finsetSum s hd_j) hcross0

/-- Conditional Gram optimality: solving the conditional Gram normal equations minimizes
conditional MSE a.e. and integrated MSE unconditionally. -/
theorem condExp_sub_sum_mul_sq_ae_le_of_normal :
    μ[fun ω ↦ (Y ω - ∑ j ∈ s, α₀ j ω * Z j ω) ^ 2 | m] ≤ᵐ[μ]
      μ[fun ω ↦ (Y ω - ∑ j ∈ s, α j ω * Z j ω) ^ 2 | m] := by
  filter_upwards [condExp_sub_sum_mul_sq_ae_eq_of_normal s hY hZ hα₀m hα₀Z hαm hαZ hnorm,
    condExp_nonneg (m := m) (μ := μ) (Eventually.of_forall fun ω ↦
      sq_nonneg (∑ j ∈ s, (α₀ j ω - α j ω) * Z j ω))] with ω heq hnn
  simp only [Pi.add_apply, Pi.zero_apply] at heq hnn; linarith

theorem integral_sub_sum_mul_sq_le_of_cond_normal (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)] :
    ∫ ω, (Y ω - ∑ j ∈ s, α₀ j ω * Z j ω) ^ 2 ∂μ ≤
      ∫ ω, (Y ω - ∑ j ∈ s, α j ω * Z j ω) ^ 2 ∂μ := by
  rw [← integral_condExp (μ := μ) hm, ← integral_condExp (μ := μ) hm
    (f := fun ω ↦ (Y ω - ∑ j ∈ s, α j ω * Z j ω) ^ 2)]
  exact integral_mono_ae integrable_condExp integrable_condExp
    (condExp_sub_sum_mul_sq_ae_le_of_normal s hY hZ hα₀m hα₀Z hαm hαZ hnorm)
end Normal

/-- **Conditional variance quadratic form** for varying-coefficient residuals. -/
theorem condVar_sub_sum_mul_ae_eq [IsFiniteMeasure μ] (s : Finset ι) (hY : MemLp Y 2 μ)
    (hZ : ∀ j ∈ s, MemLp (Z j) 2 μ) (hαm : ∀ j ∈ s, AEStronglyMeasurable[m] (α j) μ)
    (hαZ : ∀ j ∈ s, MemLp (α j * Z j) 2 μ) (hαEZ : ∀ j ∈ s, MemLp (α j * μ[Z j | m]) 2 μ) :
    Var[fun ω ↦ Y ω - ∑ j ∈ s, α j ω * Z j ω; μ | m] =ᵐ[μ]
      fun ω ↦ Var[Y; μ | m] ω - 2 * ∑ j ∈ s, α j ω * cov[Z j, Y; μ | m] ω +
        ∑ i ∈ s, ∑ j ∈ s, α i ω * α j ω * cov[Z i, Z j; μ | m] ω := by
  let Yc : Ω → ℝ := Y - μ[Y | m]
  let Zc : ι → Ω → ℝ := fun j ↦ Z j - μ[Z j | m]
  have hαZc : ∀ j ∈ s, MemLp (α j * Zc j) 2 μ := fun j hj ↦ by
    simpa only [Zc, mul_sub] using (hαZ j hj).sub (hαEZ j hj)
  have hEY_m : μ[fun ω ↦ Y ω - ∑ j ∈ s, α j ω * Z j ω | m] =ᵐ[μ]
      fun ω ↦ μ[Y | m] ω - ∑ j ∈ s, α j ω * μ[Z j | m] ω := by
    have hp : Integrable (fun ω ↦ ∑ j ∈ s, α j ω * Z j ω) μ :=
      (memLp_finsetSum (μ := μ) s hαZ).integrable one_le_two
    filter_upwards [condExp_sub (hY.integrable one_le_two) hp m,
      condExp_sum_mul_ae (m := m) s hαm (fun j hj ↦ (hαZ j hj).integrable one_le_two)
        (fun j hj ↦ (hZ j hj).integrable one_le_two)] with ω h1 h2
    simp only [Pi.sub_apply] at h1
    change μ[Y - fun ω ↦ ∑ j ∈ s, α j ω * Z j ω | m] ω = _; rw [h1, h2]
  have hvar_eq : Var[fun ω ↦ Y ω - ∑ j ∈ s, α j ω * Z j ω; μ | m] =ᵐ[μ]
      μ[fun ω ↦ (Yc ω - ∑ j ∈ s, α j ω * Zc j ω) ^ 2 | m] := by
    rw [condVar]; refine condExp_congr_ae ?_
    filter_upwards [hEY_m] with ω hω
    simp only [Pi.pow_apply, Pi.sub_apply, Yc, Zc]; rw [hω]
    have hsub : ∑ j ∈ s, α j ω * (Z j ω - μ[Z j | m] ω) =
        ∑ j ∈ s, α j ω * Z j ω - ∑ j ∈ s, α j ω * μ[Z j | m] ω := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsub]; ring
  filter_upwards [hvar_eq, condExp_sub_sum_mul_sq_ae_eq (m := m) s
    (hY.sub (hY.condExp one_le_two)) (fun j hj ↦ (hZ j hj).sub ((hZ j hj).condExp one_le_two))
    hαm hαZc] with ω h1 h2; rw [h1, h2]; rfl
end VaryingCoeffRegression

/-! ### 7. Nontrivial Witnesses on `Fin 2 × Fin 2` -/
section Witnesses
/-- Rademacher sign map on `Fin 2`: `0 ↦ -1`, `1 ↦ 1`. -/
def rademacherFinTwo (i : Fin 2) : ℝ := if i = 0 then -1 else 1

@[simp, grind =] theorem rademacherFinTwo_zero : rademacherFinTwo 0 = -1 := by rfl

@[simp, grind =] theorem rademacherFinTwo_one : rademacherFinTwo 1 = 1 := by rfl

/-- Uniform probability measure on `Fin 2 × Fin 2` (`1 / 4` per atom). -/
def uniformFinTwoProd : Measure (Fin 2 × Fin 2) := (4⁻¹ : ℝ≥0∞) • Measure.count

theorem uniformFinTwoProd_def :
    uniformFinTwoProd = (4⁻¹ : ℝ≥0∞) • (Measure.count : Measure (Fin 2 × Fin 2)) := by rfl

instance instIsProbabilityMeasureUniformFinTwoProd : IsProbabilityMeasure uniformFinTwoProd where
  measure_univ := by
    rw [uniformFinTwoProd, smul_apply, smul_eq_mul, Measure.count_univ]; norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma integral_uniformFinTwoProd (f : Fin 2 × Fin 2 → ℝ) :
    ∫ p, f p ∂uniformFinTwoProd = (f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1)) / 4 := by
  rw [uniformFinTwoProd, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    integral_fintype (μ := Measure.count) (Integrable.of_finite (f := f)), Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, Measure.real_def, smul_eq_mul]; ring

private lemma variance_uniformFinTwoProd_of_mean_zero (f : Fin 2 × Fin 2 → ℝ)
    (hf : ∫ p, f p ∂uniformFinTwoProd = 0) :
    Var[f; uniformFinTwoProd] =
      (f (0, 0) ^ 2 + f (0, 1) ^ 2 + f (1, 0) ^ 2 + f (1, 1) ^ 2) / 4 := by
  rw [variance_eq_integral Measurable.of_discrete.aemeasurable, hf]
  simp_rw [sub_zero]; exact integral_uniformFinTwoProd (fun p ↦ f p ^ 2)

private lemma condExpGiven_fst_uniformFinTwoProd (f : Fin 2 × Fin 2 → ℝ) :
    condExpGiven Prod.fst f uniformFinTwoProd =ᵐ[uniformFinTwoProd]
      fun p ↦ (f (p.1, 0) + f (p.1, 1)) / 2 := by
  have hgm : StronglyMeasurable[MeasurableSpace.comap Prod.fst inferInstance]
      (fun p : Fin 2 × Fin 2 ↦ (f (p.1, 0) + f (p.1, 1)) / 2) :=
    ((measurable_of_finite (fun a : Fin 2 ↦ (f (a, 0) + f (a, 1)) / 2)).comp
      (comap_measurable Prod.fst)).stronglyMeasurable
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq measurable_fst.comap_le Integrable.of_finite
    (fun _ _ _ ↦ Integrable.of_finite) ?_ hgm.aestronglyMeasurable
  rintro s ⟨t, _, rfl⟩ _
  rw [← integral_indicator (measurable_fst (MeasurableSet.of_discrete (s := t))),
    ← integral_indicator (measurable_fst (MeasurableSet.of_discrete (s := t))),
    integral_uniformFinTwoProd, integral_uniformFinTwoProd]
  by_cases h0 : (0 : Fin 2) ∈ t <;> by_cases h1 : (1 : Fin 2) ∈ t
  · simp [Set.indicator, h0, h1]; ring
  · simp [Set.indicator, h0, h1]
  · simp [Set.indicator, h0, h1]
  · simp [Set.indicator, h0, h1]

private lemma sum_witness_condExp :
    condExpGiven Prod.fst (fun p ↦ rademacherFinTwo p.1 + rademacherFinTwo p.2)
      uniformFinTwoProd =ᵐ[uniformFinTwoProd] fun p ↦ rademacherFinTwo p.1 := by
  filter_upwards [condExpGiven_fst_uniformFinTwoProd _] with p hp
  rw [hp]; simp [rademacherFinTwo_zero, rademacherFinTwo_one]; ring

private lemma diff_witness_condExp :
    condExpGiven Prod.fst (fun p ↦ rademacherFinTwo p.1 - rademacherFinTwo p.2)
      uniformFinTwoProd =ᵐ[uniformFinTwoProd] fun p ↦ rademacherFinTwo p.1 := by
  filter_upwards [condExpGiven_fst_uniformFinTwoProd _] with p hp
  rw [hp]; simp [rademacherFinTwo_zero, rademacherFinTwo_one]

/-- Positive witness: conditioning `X (a, b) = r(a) + r(b)` on the first coordinate strictly
reduces expected conditional variance from `2` to `1`. -/
theorem exists_strict_condVar_reduction :
    ∃ (X : Fin 2 × Fin 2 → ℝ), MemLp X 2 uniformFinTwoProd ∧
      ∫ p, condVarGiven Prod.fst X uniformFinTwoProd p ∂uniformFinTwoProd = 1 ∧
      Var[X; uniformFinTwoProd] = 2 ∧
      ∫ p, condVarGiven Prod.fst X uniformFinTwoProd p ∂uniformFinTwoProd <
        Var[X; uniformFinTwoProd] := by
  let X : Fin 2 × Fin 2 → ℝ := fun p ↦ rademacherFinTwo p.1 + rademacherFinTwo p.2
  have hcond : ∫ p, condVarGiven Prod.fst X uniformFinTwoProd p ∂uniformFinTwoProd = 1 := by
    rw [integral_condVarGiven measurable_fst, integral_congr_ae
      (g := fun p ↦ (X p - rademacherFinTwo p.1) ^ 2)
      (sum_witness_condExp.mono fun p hp ↦ by rw [hp]), integral_uniformFinTwoProd]; norm_num [X]
  have hvar : Var[X; uniformFinTwoProd] = 2 := by
    rw [variance_uniformFinTwoProd_of_mean_zero X
      (by rw [integral_uniformFinTwoProd]; norm_num [X])]; norm_num [X]
  exact ⟨X, MemLp.of_discrete, hcond, hvar, by linarith⟩

/-- Negative witness: conditioning `U (a, b) = r(b)` on the independent first coordinate achieves
zero variance reduction (`E[Var[U | fst]] = 1 = Var[U]`). -/
theorem exists_zero_condVar_reduction :
    ∃ (U : Fin 2 × Fin 2 → ℝ), MemLp U 2 uniformFinTwoProd ∧ 0 < Var[U; uniformFinTwoProd] ∧
      ∫ p, condVarGiven Prod.fst U uniformFinTwoProd p ∂uniformFinTwoProd =
        Var[U; uniformFinTwoProd] := by
  let U : Fin 2 × Fin 2 → ℝ := fun p ↦ rademacherFinTwo p.2
  have hce : condExpGiven Prod.fst U uniformFinTwoProd =ᵐ[uniformFinTwoProd] 0 := by
    filter_upwards [condExpGiven_fst_uniformFinTwoProd U] with p hp
    rw [hp]; simp [U, rademacherFinTwo_zero, rademacherFinTwo_one]
  have hcond : ∫ p, condVarGiven Prod.fst U uniformFinTwoProd p ∂uniformFinTwoProd = 1 := by
    rw [integral_condVarGiven measurable_fst, integral_congr_ae (g := fun p ↦ U p ^ 2)
      (hce.mono fun p hp ↦ by simp [hp]), integral_uniformFinTwoProd]; norm_num [U]
  have hvar : Var[U; uniformFinTwoProd] = 1 := by
    rw [variance_uniformFinTwoProd_of_mean_zero U
      (by rw [integral_uniformFinTwoProd]; norm_num [U])]; norm_num [U]
  exact ⟨U, MemLp.of_discrete, by linarith, by linarith⟩

/-- Separation witness: `X (a, b) = r(a) + r(b)` and `Y (a, b) = r(a) - r(b)` are unconditionally
uncorrelated (`cov[X, Y] = 0`), yet have conditional covariance `-1` a.e. given `Prod.fst`. -/
theorem exists_zero_cov_nonzero_condCov :
    ∃ (X Y : Fin 2 × Fin 2 → ℝ), MemLp X 2 uniformFinTwoProd ∧ MemLp Y 2 uniformFinTwoProd ∧
      cov[X, Y; uniformFinTwoProd] = 0 ∧
      condCovGiven Prod.fst X Y uniformFinTwoProd =ᵐ[uniformFinTwoProd] fun _ ↦ -1 := by
  let X : Fin 2 × Fin 2 → ℝ := fun p ↦ rademacherFinTwo p.1 + rademacherFinTwo p.2
  let Y : Fin 2 × Fin 2 → ℝ := fun p ↦ rademacherFinTwo p.1 - rademacherFinTwo p.2
  have hcov0 : cov[X, Y; uniformFinTwoProd] = 0 := by
    rw [covariance,
      show ∫ p, X p ∂uniformFinTwoProd = 0 by rw [integral_uniformFinTwoProd]; norm_num [X],
      show ∫ p, Y p ∂uniformFinTwoProd = 0 by rw [integral_uniformFinTwoProd]; norm_num [Y]]
    simp_rw [sub_zero]; rw [integral_uniformFinTwoProd]; norm_num [X, Y]
  have hcc : condCovGiven Prod.fst X Y uniformFinTwoProd =ᵐ[uniformFinTwoProd] fun _ ↦ -1 := by
    rw [condCovGiven, condCov]
    refine (condExp_congr_ae ?_).trans
      (EventuallyEq.of_eq (condExp_const measurable_fst.comap_le (-1 : ℝ)))
    filter_upwards [sum_witness_condExp, diff_witness_condExp] with p h1 h2
    simp only [Pi.mul_apply, Pi.sub_apply]
    change (X p - condExpGiven Prod.fst X uniformFinTwoProd p) *
        (Y p - condExpGiven Prod.fst Y uniformFinTwoProd p) = -1
    rw [h1, h2]; rcases p with ⟨a, b⟩; fin_cases b <;> simp [X, Y]
  exact ⟨X, Y, MemLp.of_discrete, MemLp.of_discrete, hcov0, hcc⟩
end Witnesses
end ProbabilityTheory
