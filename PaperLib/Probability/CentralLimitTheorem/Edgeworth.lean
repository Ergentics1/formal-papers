module

public import PaperLib.Probability.CentralLimitTheorem.FejerEsseen.Kernel
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.FejerEsseen.Parseval
import PaperLib.Probability.CentralLimitTheorem.FejerEsseen.Smoothing
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# One-Term Edgeworth Approximation, Cramér's Condition, and Smoothing

Foundational analytic infrastructure for uniform one-term Edgeworth expansions of real probability
distributions under standard Lean axioms:

1. **One-term Edgeworth cumulative approximation**: `ProbabilityTheory.edgeworthOneTermCDF`,
   degenerate reductions, explicit derivative, uniform Gaussian gap, and uniform Lipschitz
   regularity across all sample sizes `n : ℕ`.
2. **Cramér's nonlattice condition & Riemann–Lebesgue spectral gap**:
   `ProbabilityTheory.IsCramerNonlattice`, threshold characterizations, affine invariance,
   cocompact Riemann–Lebesgue decay for `μ ≪ volume`, coset support rigidity when
   `‖charFun μ s‖ = 1`, and uniform spectral gap on `[δ, ∞)`.
3. **Edgeworth Fourier transform & Fejér–sinc smoothing**: exact Fourier transform of
   `(1 - z ^ 2) * gaussianPDFReal 0 1 z`, Parseval–Fubini convolution identity against
   `ProbabilityTheory.fejerSincKernel`, and Esseen-type smoothing inequality for
   `|cdf ρ x - edgeworthOneTermCDF γ₁ n x|`.

## Main declarations

* `ProbabilityTheory.edgeworthOneTermCDF`: one-term Edgeworth cumulative approximation
  `Φ(z) + (γ₁ / (6 √n)) * (1 - z ^ 2) * φ(z)`, with `edgeworthOneTermCDF_def`,
  `edgeworthOneTermCDF_zero_left`, `edgeworthOneTermCDF_zero_right`,
  `hasDerivAt_edgeworthOneTermCDF`, `differentiable_edgeworthOneTermCDF`,
  `continuous_edgeworthOneTermCDF`, `deriv_edgeworthOneTermCDF`,
  `abs_one_sub_sq_mul_gaussianPDFReal_le`, `abs_edgeworthOneTermCDF_sub_cdf_le`,
  `abs_edgeworthOneTermCDF_sub_le`, and `lipschitzWith_edgeworthOneTermCDF`.
* `ProbabilityTheory.IsCramerNonlattice`: Cramér's nonlattice condition
  `limsup_{t → +∞} ‖charFun μ t‖ < 1`, with `isCramerNonlattice_def`, `isCramerNonlattice_iff`,
  `isCramerNonlattice_iff_abs_ge`, `isCramerNonlattice_map_affine_iff`,
  `isCramerNonlattice_map_affine`, `tendsto_charFun_nhds_zero_of_absolutelyContinuous`,
  `isCramerNonlattice_of_absolutelyContinuous`, `isCramerNonlattice_withDensity`,
  `isCramerNonlattice_withDensity_ofReal`, `ae_mem_coset_of_norm_charFun_eq_one`,
  `norm_charFun_lt_one_of_isCramerNonlattice`, and
  `exists_lt_one_norm_charFun_le_of_isCramerNonlattice`.
* `ProbabilityTheory.integrable_one_sub_sq_mul_gaussianPDFReal`,
  `ProbabilityTheory.integral_cexp_I_mul_one_sub_sq_mul_gaussianPDFReal`,
  `ProbabilityTheory.ofReal_integral_cdf_sub_edgeworthOneTermCDF_mul_fejerSincKernel`,
  `ProbabilityTheory.abs_cdf_sub_edgeworthOneTermCDF_le_of_integrableOn_Ioc`: exact Fourier
  transform, Parseval–Fubini identity, and Esseen smoothing inequality for the one-term Edgeworth
  approximation.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ComplexConjugate ENNReal NNReal Topology FourierTransform

namespace ProbabilityTheory

/-! ### 1. One-Term Edgeworth Cumulative Approximation and Regularity -/

/-- One-term Edgeworth cumulative approximation:
`Φ(z) + (γ₁ / (6 √n)) * (1 - z ^ 2) * φ(z)`. -/
@[pp_nodot]
noncomputable def edgeworthOneTermCDF (γ₁ : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) z + γ₁ / (6 * Real.sqrt n) * (1 - z ^ 2) * gaussianPDFReal 0 1 z

/-- Unfolding equation for `ProbabilityTheory.edgeworthOneTermCDF`. -/
theorem edgeworthOneTermCDF_def (γ₁ : ℝ) (n : ℕ) (z : ℝ) :
    edgeworthOneTermCDF γ₁ n z =
      cdf (gaussianReal 0 1) z + γ₁ / (6 * Real.sqrt n) * (1 - z ^ 2) * gaussianPDFReal 0 1 z := by
  rfl

/-- At `γ₁ = 0`, `edgeworthOneTermCDF 0 n` reduces to the standard Gaussian `cdf`. -/
@[simp, grind =]
theorem edgeworthOneTermCDF_zero_left (n : ℕ) (z : ℝ) :
    edgeworthOneTermCDF 0 n z = cdf (gaussianReal 0 1) z := by
  simp [edgeworthOneTermCDF_def]

/-- At `n = 0`, `edgeworthOneTermCDF γ₁ 0` reduces to the standard Gaussian `cdf`. -/
@[simp, grind =]
theorem edgeworthOneTermCDF_zero_right (γ₁ : ℝ) (z : ℝ) :
    edgeworthOneTermCDF γ₁ 0 z = cdf (gaussianReal 0 1) z := by
  simp [edgeworthOneTermCDF_def]

private lemma charFun_gaussianReal_zero_one (t : ℝ) :
    charFun (gaussianReal 0 1) t = Complex.exp (-((t : ℂ) ^ 2 / 2)) := by
  rw [charFun_gaussianReal]; congr 1; simp

private lemma norm_exp_neg_sq_div_two_cplx (t : ℝ) :
    ‖Complex.exp (-((t : ℂ) ^ 2 / 2))‖ = Real.exp (-(t ^ 2 / 2)) := by
  rw [show -((t : ℂ) ^ 2 / 2) = ((-(t ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_ofReal]

private lemma norm_cexp_real_mul_I (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * (b : ℂ) * Complex.I)‖ = 1 := by
  rw [show (a : ℂ) * (b : ℂ) * Complex.I = ((a * b : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma integrable_cexp_real_mul_I (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) μ :=
  Integrable.of_bound (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ (norm_cexp_real_mul_I t x).le)

private noncomputable abbrev edgeworthCF (c t : ℝ) : ℂ :=
  Complex.exp (-((t : ℂ) ^ 2 / 2)) * (1 - Complex.I * (c : ℂ) * (t : ℂ) ^ 3)

private lemma hasDerivAt_exp_neg_sq_div (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-(s ^ 2 / a)))
      (Real.exp (-(t ^ 2 / a)) * (-(2 * t / a))) t := by
  convert (((hasDerivAt_pow 2 t).div_const a).neg).exp using 2; ring

/-- Differentiability and explicit derivative of `edgeworthOneTermCDF γ₁ n` at every `z : ℝ`. -/
theorem hasDerivAt_edgeworthOneTermCDF (γ₁ : ℝ) (n : ℕ) (z : ℝ) :
    HasDerivAt (edgeworthOneTermCDF γ₁ n) (gaussianPDFReal 0 1 z +
        γ₁ / (6 * Real.sqrt n) * (z ^ 3 - 3 * z) * gaussianPDFReal 0 1 z) z := by
  have hpdf_d : HasDerivAt (gaussianPDFReal 0 1) (-z * gaussianPDFReal 0 1 z) z := by
    rw [show gaussianPDFReal 0 1 = fun x ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))
        from funext TauCeti.Probability.gaussianPDFReal_zero_one]
    convert ((hasDerivAt_exp_neg_sq_div 2 z).const_mul (Real.sqrt (2 * Real.pi))⁻¹) using 1; ring
  have hcorr : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) * gaussianPDFReal 0 1 x)
      ((z ^ 3 - 3 * z) * gaussianPDFReal 0 1 z) z := by
    convert (((hasDerivAt_const z 1).sub (hasDerivAt_pow 2 z)).mul hpdf_d) using 1
    dsimp only [Pi.sub_apply]; ring
  convert (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero z).add
      (hcorr.const_mul (γ₁ / (6 * Real.sqrt n))) using 1
  · ext x; simp [edgeworthOneTermCDF_def, mul_assoc]
  · ring

/-- `edgeworthOneTermCDF γ₁ n` is everywhere differentiable on `ℝ`. -/
theorem differentiable_edgeworthOneTermCDF (γ₁ : ℝ) (n : ℕ) :
    Differentiable ℝ (edgeworthOneTermCDF γ₁ n) :=
  fun z ↦ (hasDerivAt_edgeworthOneTermCDF γ₁ n z).differentiableAt

/-- `edgeworthOneTermCDF γ₁ n` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_edgeworthOneTermCDF (γ₁ : ℝ) (n : ℕ) :
    Continuous (edgeworthOneTermCDF γ₁ n) :=
  (differentiable_edgeworthOneTermCDF γ₁ n).continuous

/-- Derivative formula for `ProbabilityTheory.edgeworthOneTermCDF`. -/
@[simp]
theorem deriv_edgeworthOneTermCDF (γ₁ : ℝ) (n : ℕ) (z : ℝ) :
    deriv (edgeworthOneTermCDF γ₁ n) z =
      gaussianPDFReal 0 1 z + γ₁ / (6 * Real.sqrt n) * (z ^ 3 - 3 * z) * gaussianPDFReal 0 1 z :=
  (hasDerivAt_edgeworthOneTermCDF γ₁ n z).deriv

private lemma abs_cube_mul_exp_neg_sq_div_two_le (z : ℝ) :
    |z| ^ 3 * Real.exp (-(z ^ 2 / 2)) ≤ 8 := by
  have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ z ^ 2 / 2) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_ofNat] at hsum
  have hz3 : |z| ^ 3 ≤ 8 + z ^ 4 := by
    rw [show z ^ 4 = |z| ^ 4 by rw [show z ^ 4 = (z ^ 2) ^ 2 by ring, ← sq_abs z]; ring]
    rcases le_or_gt |z| 2 with hz | hz
    · linarith [pow_le_pow_left₀ (abs_nonneg z) hz 3, pow_nonneg (abs_nonneg z) 4]
    · nlinarith [pow_nonneg (abs_nonneg z) 3]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  nlinarith [sq_nonneg z, (by ring : 1 + z ^ 2 / 2 + z ^ 4 / 8 =
    1 + z ^ 2 / 2 + (z ^ 2 / 2) ^ 2 / 2).le.trans hsum]

/-- Uniform bound `|(1 - z ^ 2) * gaussianPDFReal 0 1 z| ≤ 1` for all `z : ℝ`. -/
theorem abs_one_sub_sq_mul_gaussianPDFReal_le (z : ℝ) :
    |(1 - z ^ 2) * gaussianPDFReal 0 1 z| ≤ 1 := by
  have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 / 2 := (one_div (2 : ℝ)).symm ▸
    inv_anti₀ two_pos (Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three]))
  have h2 : |1 - z ^ 2| * Real.exp (-(z ^ 2 / 2)) ≤ 2 := by
    have habs : |1 - z ^ 2| ≤ 1 + z ^ 2 :=
      abs_le.mpr ⟨by linarith [sq_nonneg z], by linarith [sq_nonneg z]⟩
    refine (mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le).trans ?_
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (z ^ 2 / 2)]
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, abs_mul, abs_of_nonneg (mul_nonneg
      (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le), ← mul_assoc,
    mul_comm |1 - z ^ 2| _, mul_assoc]
  exact (mul_le_mul hinv h2 (by positivity) (by norm_num)).trans_eq (by norm_num)

private lemma abs_div_six_sqrt_le (γ₁ : ℝ) (n : ℕ) : |γ₁ / (6 * Real.sqrt n)| ≤ |γ₁| / 6 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, div_zero, abs_zero]; positivity
  · have hsqrt1 : 1 ≤ Real.sqrt n :=
      Real.one_le_sqrt.mpr (by exact_mod_cast Nat.pos_of_ne_zero hn)
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by linarith)

/-- Uniform gap between `edgeworthOneTermCDF γ₁ n` and the standard Gaussian `cdf`. -/
theorem abs_edgeworthOneTermCDF_sub_cdf_le (γ₁ : ℝ) (n : ℕ) (z : ℝ) :
    |edgeworthOneTermCDF γ₁ n z - cdf (gaussianReal 0 1) z| ≤ |γ₁| / 6 := by
  rw [edgeworthOneTermCDF_def, add_sub_cancel_left, mul_assoc, abs_mul]
  exact (mul_le_mul (abs_div_six_sqrt_le γ₁ n) (abs_one_sub_sq_mul_gaussianPDFReal_le z)
    (abs_nonneg _) (by positivity)).trans_eq (mul_one _)

private lemma abs_deriv_edgeworthOneTermCDF_le (γ₁ : ℝ) (n : ℕ) (z : ℝ) :
    |gaussianPDFReal 0 1 z +
        γ₁ / (6 * Real.sqrt n) * (z ^ 3 - 3 * z) * gaussianPDFReal 0 1 z| ≤ 1 + 2 * |γ₁| := by
  have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three]))
  have hpdf_nn : 0 ≤ gaussianPDFReal 0 1 z := gaussianPDFReal_nonneg 0 1 z
  have hmul1 : |z| * Real.exp (-(z ^ 2 / 2)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    nlinarith [Real.add_one_le_exp (z ^ 2 / 2), sq_abs z, sq_nonneg (|z| - 1)]
  have hcorr : |z ^ 3 - 3 * z| * gaussianPDFReal 0 1 z ≤ 11 := by
    refine (mul_le_mul_of_nonneg_right ((abs_sub (z ^ 3) (3 * z)).trans_eq
      (by rw [abs_pow, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)])) hpdf_nn).trans ?_
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, mul_left_comm]
    refine (mul_le_mul hinv (by rw [add_mul, mul_assoc (3 : ℝ)]; linarith
      [abs_cube_mul_exp_neg_sq_div_two_le z, hmul1] :
        (|z| ^ 3 + 3 * |z|) * Real.exp (-(z ^ 2 / 2)) ≤ 11) (by positivity) zero_le_one).trans_eq
      (one_mul 11)
  have hterm : |γ₁ / (6 * Real.sqrt n) * (z ^ 3 - 3 * z) * gaussianPDFReal 0 1 z| ≤
      (|γ₁| / 6) * 11 := by
    rw [mul_assoc, abs_mul, abs_mul, abs_of_nonneg hpdf_nn]
    exact mul_le_mul (abs_div_six_sqrt_le γ₁ n) hcorr (mul_nonneg (abs_nonneg _) hpdf_nn)
      (by positivity)
  have hadd := abs_add_le (gaussianPDFReal 0 1 z)
    (γ₁ / (6 * Real.sqrt n) * (z ^ 3 - 3 * z) * gaussianPDFReal 0 1 z)
  rw [abs_of_nonneg hpdf_nn] at hadd
  have hpdf_le : gaussianPDFReal 0 1 z ≤ 1 := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    exact (mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (div_nonneg (sq_nonneg z) (by norm_num))))).trans hinv
  linarith [abs_nonneg γ₁]

/-- Uniform global Lipschitz bound for `edgeworthOneTermCDF γ₁ n` across all `n : ℕ`. -/
theorem abs_edgeworthOneTermCDF_sub_le (γ₁ : ℝ) (n : ℕ) (u v : ℝ) :
    |edgeworthOneTermCDF γ₁ n u - edgeworthOneTermCDF γ₁ n v| ≤ (1 + 2 * |γ₁|) * |u - v| := by
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := edgeworthOneTermCDF γ₁ n) (f' := fun z : ℝ ↦ gaussianPDFReal 0 1 z +
      γ₁ / (6 * Real.sqrt n) * (z ^ 3 - 3 * z) * gaussianPDFReal 0 1 z)
    (s := Set.univ) (C := 1 + 2 * |γ₁|)
    (fun z _ ↦ (hasDerivAt_edgeworthOneTermCDF γ₁ n z).hasDerivWithinAt)
    (fun z _ ↦ by simpa only [Real.norm_eq_abs] using abs_deriv_edgeworthOneTermCDF_le γ₁ n z)
    convex_univ (Set.mem_univ v) (Set.mem_univ u)

/-- `LipschitzWith` formulation of `ProbabilityTheory.abs_edgeworthOneTermCDF_sub_le`. -/
theorem lipschitzWith_edgeworthOneTermCDF (γ₁ : ℝ) (n : ℕ) :
    LipschitzWith (⟨1 + 2 * |γ₁|, by positivity⟩ : ℝ≥0) (edgeworthOneTermCDF γ₁ n) :=
  lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ by
    rw [Real.dist_eq]; exact abs_edgeworthOneTermCDF_sub_le γ₁ n u v

/-! ### 2. Cramér's Nonlattice Condition and the Riemann–Lebesgue Spectral Gap -/

/-- **Cramér's nonlattice condition (Condition (C))**: `limsup_{t → +∞} ‖charFun μ t‖ < 1`. -/
def IsCramerNonlattice (μ : Measure ℝ) : Prop :=
  Filter.limsup (fun t : ℝ ↦ ‖charFun μ t‖) Filter.atTop < 1

/-- Definitional unfolding of `ProbabilityTheory.IsCramerNonlattice`. -/
theorem isCramerNonlattice_def (μ : Measure ℝ) :
    IsCramerNonlattice μ = (Filter.limsup (fun t : ℝ ↦ ‖charFun μ t‖) Filter.atTop < 1) := by
  rfl

/-- Threshold characterization of `ProbabilityTheory.IsCramerNonlattice`. -/
theorem isCramerNonlattice_iff (μ : Measure ℝ) :
    IsCramerNonlattice μ ↔ ∃ θ : ℝ, θ < 1 ∧ ∃ T : ℝ, ∀ t : ℝ, T ≤ t → ‖charFun μ t‖ ≤ θ := by
  constructor
  · intro h; rw [isCramerNonlattice_def] at h
    set L : ℝ := Filter.limsup (fun t : ℝ ↦ ‖charFun μ t‖) Filter.atTop
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt
      (show L < (L + 1) / 2 by linarith)
      (Filter.isBoundedUnder_of ⟨μ.real Set.univ, fun _ ↦ norm_charFun_le _⟩))
    exact ⟨(L + 1) / 2, by linarith, T, fun t ht ↦ (hT t ht).le⟩
  · rintro ⟨θ, hθ, T, hT⟩
    exact (Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le Filter.atTop (x := 0)
      fun _ ↦ norm_nonneg _) (Filter.eventually_atTop.mpr ⟨T, hT⟩)).trans_lt hθ

/-- Absolute-value threshold characterization of `ProbabilityTheory.IsCramerNonlattice`. -/
theorem isCramerNonlattice_iff_abs_ge (μ : Measure ℝ) :
    IsCramerNonlattice μ ↔
      ∃ θ : ℝ, θ < 1 ∧ ∃ T : ℝ, ∀ t : ℝ, T ≤ |t| → ‖charFun μ t‖ ≤ θ := by
  rw [isCramerNonlattice_iff]
  refine ⟨fun ⟨θ, hθ, T, hT⟩ ↦ ⟨θ, hθ, T, fun t ht ↦ ?_⟩,
    fun ⟨θ, hθ, T, hT⟩ ↦ ⟨θ, hθ, max T 0, fun t ht ↦ hT t (by
      rw [abs_of_nonneg ((le_max_right T 0).trans ht)]; exact (le_max_left T 0).trans ht)⟩⟩
  rcases le_or_gt 0 t with ht0 | ht0
  · exact hT t (by rwa [abs_of_nonneg ht0] at ht)
  · rw [← RCLike.norm_conj (charFun μ t), ← charFun_neg]
    exact hT (-t) (by rwa [abs_of_neg ht0] at ht)

/-- Affine invariance of `ProbabilityTheory.IsCramerNonlattice` for any `a ≠ 0` and `b : ℝ`. -/
theorem isCramerNonlattice_map_affine_iff (μ : Measure ℝ) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    IsCramerNonlattice (μ.map (fun x : ℝ ↦ a * x + b)) ↔ IsCramerNonlattice μ := by
  have hnorm_aff (t : ℝ) :
      ‖charFun (μ.map (fun x : ℝ ↦ a * x + b)) t‖ = ‖charFun μ (a * t)‖ := by
    rw [show (fun x : ℝ ↦ a * x + b) = fun x : ℝ ↦ b + a * x by ext _; ring,
      TauCeti.Probability.charFun_map_affine, norm_mul,
      show ‖Complex.exp ((b : ℂ) * (t : ℂ) * Complex.I)‖ = 1 from norm_cexp_real_mul_I b t,
      one_mul]
  rw [isCramerNonlattice_iff_abs_ge, isCramerNonlattice_iff_abs_ge]; constructor
  · rintro ⟨θ, hθ, T, hT⟩; refine ⟨θ, hθ, |a| * T, fun t ht ↦ ?_⟩
    have hn := hT (t / a) (by rw [abs_div, le_div_iff₀ (abs_pos.mpr ha), mul_comm]; exact ht)
    rwa [hnorm_aff, mul_div_cancel₀ _ ha] at hn
  · rintro ⟨θ, hθ, T, hT⟩; refine ⟨θ, hθ, T / |a|, fun t ht ↦ ?_⟩
    rw [hnorm_aff]; exact hT (a * t) (by rw [abs_mul, ← div_le_iff₀' (abs_pos.mpr ha)]; exact ht)

/-- Forward affine invariance of `ProbabilityTheory.IsCramerNonlattice` for `a ≠ 0` and `b : ℝ`. -/
theorem isCramerNonlattice_map_affine {μ : Measure ℝ} (hμ : IsCramerNonlattice μ) {a : ℝ}
    (ha : a ≠ 0) (b : ℝ) : IsCramerNonlattice (μ.map (fun x : ℝ ↦ a * x + b)) :=
  (isCramerNonlattice_map_affine_iff μ ha b).mpr hμ

/-- **Riemann–Lebesgue decay for absolutely continuous finite measures**. -/
private lemma tendsto_charFun_cocompact_of_absolutelyContinuous {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hμ : μ ≪ volume) : Tendsto (charFun μ) (cocompact ℝ) (𝓝 0) := by
  let f : ℝ → ℂ := fun x : ℝ ↦ ((μ.rnDeriv volume x).toReal : ℂ)
  have hchar (t : ℝ) : charFun μ t = ∫ x : ℝ, 𝐞 (-(x * (-t / (2 * Real.pi)))) • f x := by
    have h1 : charFun μ t =
        ∫ x : ℝ, (μ.rnDeriv volume x).toReal • Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) := by
      conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ volume hμ, charFun_apply_real]
      exact integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv μ volume)
        (Measure.rnDeriv_lt_top μ volume) _
    rw [h1]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hexp : 2 * Real.pi * -(x * (-t / (2 * Real.pi))) = t * x := by
      field_simp [Real.two_pi_pos.ne']
    simp only [Complex.real_smul, Circle.smul_def, Real.fourierChar_apply, f]
    rw [hexp, smul_eq_mul, mul_comm]; push_cast; rfl
  let e := (Homeomorph.neg ℝ).trans
    (Homeomorph.mulRight₀ (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne'))
  have hfreq : Tendsto (fun t : ℝ ↦ -t / (2 * Real.pi)) (cocompact ℝ) (cocompact ℝ) := by
    rw [show (fun t : ℝ ↦ -t / (2 * Real.pi)) = e from by ext t; simp [e, div_eq_mul_inv]]
    exact e.toCocompactMap.cocompact_tendsto'
  simpa only [Function.comp_def, ← hchar] using
    (Real.tendsto_integral_exp_smul_cocompact f).comp hfreq

/-- If `μ ≪ volume` is a finite measure on `ℝ`, then `‖charFun μ t‖ → 0` as `t → +∞`. -/
theorem tendsto_charFun_nhds_zero_of_absolutelyContinuous {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ ≪ volume) : Tendsto (fun t : ℝ ↦ ‖charFun μ t‖) atTop (𝓝 0) :=
  ((tendsto_charFun_cocompact_of_absolutelyContinuous hμ).mono_left
    atTop_le_cocompact).norm.trans_eq (by simp only [norm_zero])

/-- Every finite Borel measure on `ℝ` with `μ ≪ volume` satisfies `IsCramerNonlattice μ`. -/
theorem isCramerNonlattice_of_absolutelyContinuous {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ ≪ volume) : IsCramerNonlattice μ := by
  rw [isCramerNonlattice_iff]
  obtain ⟨T, hT⟩ := ((tendsto_charFun_nhds_zero_of_absolutelyContinuous hμ).eventually
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists_forall_of_atTop
  exact ⟨1 / 2, by norm_num, T, fun t ht ↦ (hT t ht).le⟩

/-- Any probability measure `μ = volume.withDensity (fun x ↦ ENNReal.ofReal (h x))` satisfies
`IsCramerNonlattice μ`. -/
theorem isCramerNonlattice_withDensity {μ : Measure ℝ} [IsProbabilityMeasure μ] {h : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (h x)) : IsCramerNonlattice μ :=
  isCramerNonlattice_of_absolutelyContinuous (hμ ▸ withDensity_absolutelyContinuous _ _)

/-- Direct `volume.withDensity` form of `ProbabilityTheory.isCramerNonlattice_withDensity`. -/
theorem isCramerNonlattice_withDensity_ofReal (h : ℝ → ℝ)
    [IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (h x))] :
    IsCramerNonlattice (volume.withDensity fun x ↦ ENNReal.ofReal (h x)) :=
  isCramerNonlattice_withDensity rfl

private lemma ae_cexp_eq_charFun_of_norm_charFun_eq_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {s : ℝ} (hs : ‖charFun μ s‖ = 1) :
    ∀ᵐ x : ℝ ∂μ, Complex.exp ((s : ℂ) * (x : ℂ) * Complex.I) = charFun μ s := by
  let u : ℂ := charFun μ s
  have hnorm_e (x : ℝ) : ‖starRingEnd ℂ u * Complex.exp ((s : ℂ) * (x : ℂ) * Complex.I)‖ = 1 := by
    rw [norm_mul, RCLike.norm_conj, hs, one_mul, norm_cexp_real_mul_I]
  have hexp_int := integrable_cexp_real_mul_I μ s
  have hg_zero : ∫ x : ℝ, (1 : ℝ) - Complex.reCLM (starRingEnd ℂ u *
      Complex.exp ((s : ℂ) * (x : ℂ) * Complex.I)) ∂μ = 0 := by
    rw [integral_sub (integrable_const 1) (Complex.reCLM.integrable_comp (hexp_int.const_mul _)),
      integral_const, probReal_univ, one_smul, Complex.reCLM.integral_comp_comm
        (hexp_int.const_mul _), integral_const_mul, ← charFun_apply_real]
    change 1 - (starRingEnd ℂ u * u).re = 0
    rw [show starRingEnd ℂ u * u = ((‖u‖ ^ 2 : ℝ) : ℂ) by
      rw [Complex.conj_mul', Complex.ofReal_pow], hs, one_pow]; simp
  have hae_re : ∀ᵐ x : ℝ ∂μ,
      (starRingEnd ℂ u * Complex.exp ((s : ℂ) * (x : ℂ) * Complex.I)).re = 1 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x ↦ by
      change 0 ≤ 1 - (starRingEnd ℂ u * Complex.exp ((s : ℂ) * (x : ℂ) * Complex.I)).re
      linarith [(Complex.re_le_norm _).trans_eq (hnorm_e x)]) ((integrable_const 1).sub
      (Complex.reCLM.integrable_comp (hexp_int.const_mul _)))).mp hg_zero] with x hx
    change 1 - (starRingEnd ℂ u * Complex.exp ((s : ℂ) * (x : ℂ) * Complex.I)).re = 0 at hx
    linarith
  filter_upwards [hae_re] with x hx
  set w := starRingEnd ℂ u * Complex.exp ((s : ℂ) * (x : ℂ) * Complex.I)
  have hw1 : w = 1 := by
    have hnsq := Complex.normSq_eq_norm_sq w
    rw [Complex.normSq_apply, hnorm_e x, one_pow, ← sq, ← sq] at hnsq
    exact Complex.ext hx (sq_eq_zero_iff.mp (by rw [hx, one_pow] at hnsq; linarith))
  have hu : u * starRingEnd ℂ u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hs, one_pow, Complex.ofReal_one]
  calc Complex.exp ((s : ℂ) * (x : ℂ) * Complex.I)
      = (u * starRingEnd ℂ u) * Complex.exp ((s : ℂ) * (x : ℂ) * Complex.I) := by rw [hu, one_mul]
    _ = u * w := by dsimp only [w]; ring
    _ = charFun μ s := by rw [hw1, mul_one]

/-- If `‖charFun μ s‖ = 1` at `s ≠ 0`, then `μ` is supported almost everywhere on a coset
`α + (2π / s)ℤ` and `‖charFun μ (k * s)‖ = 1` for every `k : ℕ`. -/
theorem ae_mem_coset_of_norm_charFun_eq_one {μ : Measure ℝ} [IsProbabilityMeasure μ] {s : ℝ}
    (hs0 : s ≠ 0) (hs : ‖charFun μ s‖ = 1) :
    (∃ α : ℝ, ∀ᵐ x : ℝ ∂μ, ∃ k : ℤ, x = α + (k : ℝ) * (2 * Real.pi / s)) ∧
      (∀ k : ℕ, ‖charFun μ ((k : ℝ) * s)‖ = 1) := by
  have hae := ae_cexp_eq_charFun_of_norm_charFun_eq_one hs
  refine ⟨⟨Complex.arg (charFun μ s) / s, ?_⟩, fun k ↦ ?_⟩
  · have hu_eq : Complex.exp ((Complex.arg (charFun μ s) : ℂ) * Complex.I) = charFun μ s := by
      simpa [hs] using Complex.norm_mul_exp_arg_mul_I (charFun μ s)
    filter_upwards [hae] with x hx
    rw [← hu_eq, Complex.exp_eq_exp_iff_exists_int] at hx; obtain ⟨k, hk⟩ := hx; refine ⟨k, ?_⟩
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, zero_mul, Complex.add_im, Complex.intCast_im] at him
    have him' : s * x = Complex.arg (charFun μ s) + (k : ℝ) * (2 * Real.pi) := by
      simpa [mul_assoc] using him
    field_simp [hs0]; linarith
  · have hcongr : (fun x : ℝ ↦ Complex.exp (((k : ℝ) * s : ℝ) * (x : ℂ) * Complex.I)) =ᵐ[μ]
        fun _ ↦ charFun μ s ^ k := by
      filter_upwards [hae] with x hx
      rw [show (((k : ℝ) * s : ℝ) : ℂ) * (x : ℂ) * Complex.I =
          (k : ℕ) * ((s : ℂ) * (x : ℂ) * Complex.I) by push_cast; ring, Complex.exp_nat_mul, hx]
    rw [charFun_apply_real, integral_congr_ae hcongr, integral_const, probReal_univ, one_smul,
      norm_pow, hs, one_pow]

/-- Under `IsCramerNonlattice μ`, `‖charFun μ s‖ < 1` for every `s ≠ 0`. -/
theorem norm_charFun_lt_one_of_isCramerNonlattice {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : IsCramerNonlattice μ) {s : ℝ} (hs : s ≠ 0) : ‖charFun μ s‖ < 1 := by
  by_contra hnot
  have heq : ‖charFun μ s‖ = 1 := le_antisymm (norm_charFun_le_one s) (not_lt.mp hnot)
  have heq' : ‖charFun μ |s|‖ = 1 := by
    rcases le_or_gt 0 s with h | h
    · simpa [abs_of_nonneg h] using heq
    · simpa [abs_of_neg h, charFun_neg] using heq
  obtain ⟨_, hpow⟩ := ae_mem_coset_of_norm_charFun_eq_one (abs_pos.mpr hs).ne' heq'
  obtain ⟨θ, hθ, T, hT⟩ := (isCramerNonlattice_iff μ).mp hμ
  obtain ⟨k, hk⟩ := ((tendsto_natCast_atTop_atTop.atTop_mul_const (abs_pos.mpr hs)).eventually
    (eventually_ge_atTop T)).exists
  have hle := hT ((k : ℝ) * |s|) hk; rw [hpow k] at hle; linarith

/-- **Global spectral gap on `[δ, ∞)`** under `IsCramerNonlattice μ`. -/
theorem exists_lt_one_norm_charFun_le_of_isCramerNonlattice {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : IsCramerNonlattice μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ s : ℝ, δ ≤ s → ‖charFun μ s‖ ≤ ρ := by
  obtain ⟨θ, hθ, T₀, hT₀⟩ := (isCramerNonlattice_iff μ).mp hμ
  obtain ⟨s₀, hs₀_mem, hs₀_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨δ, le_rfl, le_max_left δ T₀⟩ (continuous_charFun (μ := μ)).norm.continuousOn
  have hs₀_lt : ‖charFun μ s₀‖ < 1 :=
    norm_charFun_lt_one_of_isCramerNonlattice hμ (lt_of_lt_of_le hδ hs₀_mem.1).ne'
  refine ⟨max θ ‖charFun μ s₀‖, le_max_of_le_right (norm_nonneg _), max_lt hθ hs₀_lt,
    fun s hs ↦ ?_⟩
  rcases le_or_gt s (max δ T₀) with hsA | hsA
  · exact (hs₀_max ⟨hs, hsA⟩).trans (le_max_right θ _)
  · exact (hT₀ s ((le_max_right δ T₀).trans hsA.le)).trans (le_max_left θ _)

/-! ### 3. Edgeworth Fourier Transform and Fejér–Sinc Smoothing Identity -/

/-- `(1 - z ^ 2) * gaussianPDFReal 0 1 z` is Lebesgue integrable on `ℝ`. -/
theorem integrable_one_sub_sq_mul_gaussianPDFReal :
    Integrable (fun z : ℝ ↦ (1 - z ^ 2) * gaussianPDFReal 0 1 z) := by
  have h2 : Integrable (fun z : ℝ ↦ z ^ 2 * gaussianPDFReal 0 1 z) := by
    have hmem : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).integrable_sq
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero] at hmem
    exact ((integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)).mp hmem).congr (ae_of_all _ fun z ↦ by
        dsimp only; rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 z)])
  exact ((integrable_gaussianPDFReal 0 1).sub h2).congr
    (ae_of_all _ fun _ ↦ by dsimp only [Pi.sub_apply]; ring)

/-- Exact Fourier transform of `(1 - z ^ 2) * gaussianPDFReal 0 1 z`. -/
theorem integral_cexp_I_mul_one_sub_sq_mul_gaussianPDFReal (t : ℝ) :
    ∫ z : ℝ, Complex.exp (Complex.I * (t : ℂ) * (z : ℂ)) *
        (((1 - z ^ 2) * gaussianPDFReal 0 1 z : ℝ) : ℂ) =
      (t : ℂ) ^ 2 * Complex.exp (-((t : ℂ) ^ 2 / 2)) := by
  have hlp : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hiter := iteratedDeriv_charFun (μ := gaussianReal 0 1) (n := 2) (t := t) hlp
  have hd1 (s : ℝ) : HasDerivAt (fun r : ℝ ↦ Complex.exp (-((r : ℂ) ^ 2 / 2)))
      (-(s : ℂ) * Complex.exp (-((s : ℂ) ^ 2 / 2))) s := by
    have hp : HasDerivAt (fun r : ℝ ↦ -((r : ℂ) ^ 2 / 2)) (-(s : ℂ)) s := by
      convert (((Complex.ofRealCLM.hasDerivAt (x := s)).pow 2).div_const (2 : ℂ)).neg using 1
      · ext r; simp
      · simp
    simpa [mul_comm] using hp.cexp
  have hiter_eval : iteratedDeriv 2 (charFun (gaussianReal 0 1)) t =
      ((t : ℂ) ^ 2 - 1) * Complex.exp (-((t : ℂ) ^ 2 / 2)) := by
    have hneg : HasDerivAt (fun s : ℝ ↦ -(s : ℂ)) (-1) t :=
      (Complex.ofRealCLM.hasDerivAt (x := t)).neg
    rw [show charFun (gaussianReal 0 1) = fun s : ℝ ↦ Complex.exp (-((s : ℂ) ^ 2 / 2)) from
        funext charFun_gaussianReal_zero_one, iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (fun r : ℝ ↦ Complex.exp (-((r : ℂ) ^ 2 / 2))) =
        fun s : ℝ ↦ -(s : ℂ) * Complex.exp (-((s : ℂ) ^ 2 / 2)) from funext fun s ↦ (hd1 s).deriv]
    have hd2 : HasDerivAt (fun s : ℝ ↦ -(s : ℂ) * Complex.exp (-((s : ℂ) ^ 2 / 2)))
        (((t : ℂ) ^ 2 - 1) * Complex.exp (-((t : ℂ) ^ 2 / 2))) t := by
      convert hneg.mul (hd1 t) using 1; ring
    exact hd2.deriv
  have hz2_int : ∫ z : ℝ, (z : ℂ) ^ 2 * Complex.exp ((t : ℂ) * (z : ℂ) * Complex.I)
      ∂gaussianReal 0 1 = (1 - (t : ℂ) ^ 2) * Complex.exp (-((t : ℂ) ^ 2 / 2)) := by
    rw [hiter, Complex.I_sq] at hiter_eval; linear_combination -hiter_eval
  have hint_sq :
      Integrable (fun z : ℝ ↦ (z : ℂ) ^ 2 * Complex.exp ((t : ℂ) * (z : ℂ) * Complex.I))
        (gaussianReal 0 1) :=
    hlp.integrable_sq.mono' (by fun_prop) (ae_of_all _ fun z ↦ by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_cexp_real_mul_I,
        mul_one]; rfl)
  have hdiff_gauss :
      ∫ z : ℝ, (1 - (z : ℂ) ^ 2) * Complex.exp ((t : ℂ) * (z : ℂ) * Complex.I) ∂gaussianReal 0 1 =
        (t : ℂ) ^ 2 * Complex.exp (-((t : ℂ) ^ 2 / 2)) := by
    rw [show (fun z : ℝ ↦ (1 - (z : ℂ) ^ 2) * Complex.exp ((t : ℂ) * (z : ℂ) * Complex.I)) =
        fun z : ℝ ↦ Complex.exp ((t : ℂ) * (z : ℂ) * Complex.I) -
          (z : ℂ) ^ 2 * Complex.exp ((t : ℂ) * (z : ℂ) * Complex.I) from funext fun _ ↦ by ring,
      integral_sub (integrable_cexp_real_mul_I (gaussianReal 0 1) t) hint_sq,
      ← charFun_apply_real, charFun_gaussianReal_zero_one, hz2_int]; ring
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at hdiff_gauss
  rw [← hdiff_gauss]; refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_pow]; ring_nf

private lemma ofReal_fejerSincKernel_eq_integral_Icc (T y : ℝ) (hT : 0 < T) :
    (fejerSincKernel T y : ℂ) = (2 * Real.pi : ℂ)⁻¹ *
      ∫ t in Set.Icc (-T) T, Complex.exp (-Complex.I * (t : ℂ) * (y : ℂ)) *
        (1 - ((|t| / T : ℝ) : ℂ)) := by
  let g : ℝ → ℂ := fun t ↦
    Complex.exp (-Complex.I * (t : ℂ) * (y : ℂ)) * (1 - ((|t| / T : ℝ) : ℂ))
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -T ≤ T),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (-T) 0) (hg_cont.intervalIntegrable 0 T),
    show (∫ t in (-T)..(0 : ℝ), g t) = ∫ t in (0 : ℝ)..T, g (-t) from by
      simpa only [neg_zero] using
        (intervalIntegral.integral_comp_neg (fun t ↦ g t) (a := 0) (b := T)).symm,
    show (fun t : ℝ ↦ g (-t)) = g ∘ Neg.neg from rfl, ← intervalIntegral.integral_add
      ((hg_cont.comp continuous_neg).intervalIntegrable 0 T) (hg_cont.intervalIntegrable 0 T)]
  have hcongr : Set.EqOn (fun t : ℝ ↦ (g ∘ Neg.neg) t + g t)
      (fun t : ℝ ↦ ((2 * ((1 - t / T) * Real.cos (t * y)) : ℝ) : ℂ)) (Set.uIcc 0 T) := by
    intro t ht; have ht_nn : 0 ≤ t := (Set.uIcc_of_le hT.le ▸ ht).1
    simp only [Function.comp_apply, g, abs_neg, abs_of_nonneg ht_nn, Complex.ofReal_neg]
    rw [show -Complex.I * -(t : ℂ) * (y : ℂ) = ((t * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show -Complex.I * (t : ℂ) * (y : ℂ) = -((t * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; push_cast; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_const_mul, fejerSincKernel_eq_inv_pi_mul_intervalIntegral_cos]
  push_cast; rw [← mul_assoc, ← show (Real.pi : ℂ)⁻¹ = (2 * Real.pi : ℂ)⁻¹ * 2 by
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]]

private lemma norm_cexp_mul_tent_le {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ∈ Set.Icc (-T) T)
    (w : ℝ) :
    ‖Complex.exp (-Complex.I * (t : ℂ) * (w : ℂ)) * (1 - ((|t| / T : ℝ) : ℂ))‖ ≤ 1 := by
  rw [norm_mul, show -Complex.I * (t : ℂ) * (w : ℂ) = ((-t * w : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ((div_le_one hT).mpr (abs_le.mpr ht)))]
  exact sub_le_self 1 (div_nonneg (abs_nonneg t) hT.le)

private lemma integral_one_sub_sq_mul_gaussianPDFReal_mul_fejerSincKernel
    {T : ℝ} (hT : 0 < T) (x : ℝ) :
    ((∫ y : ℝ, ((1 - (x - y) ^ 2) * gaussianPDFReal 0 1 (x - y)) * fejerSincKernel T y : ℝ) :
        ℂ) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t in Set.Icc (-T) T,
        Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) *
          ((t : ℂ) ^ 2 * Complex.exp (-((t : ℂ) ^ 2 / 2))) * (1 - ((|t| / T : ℝ) : ℂ)) := by
  let g : ℝ → ℝ := fun z ↦ (1 - z ^ 2) * gaussianPDFReal 0 1 z
  have hg_cont : Continuous g := (continuous_const.sub (continuous_pow 2)).mul (by
    rw [show gaussianPDFReal 0 1 = fun z ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2))
      from funext TauCeti.Probability.gaussianPDFReal_zero_one]; fun_prop)
  let μT : Measure ℝ := volume.restrict (Set.Icc (-T) T)
  have : IsFiniteMeasure μT := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  let F : ℝ → ℝ → ℂ := fun t y ↦
    Complex.exp (-Complex.I * (t : ℂ) * (y : ℂ)) * (1 - ((|t| / T : ℝ) : ℂ)) * (g (x - y) : ℂ)
  have hF_int : Integrable (Function.uncurry F) (μT.prod volume) := by
    refine (Integrable.comp_snd ((integrable_one_sub_sq_mul_gaussianPDFReal.comp_sub_left x).norm)
      μT).mono' (((Complex.continuous_exp.comp (by fun_prop)).measurable.mul (by fun_prop)).mul
        (Complex.continuous_ofReal.measurable.comp
          (hg_cont.measurable.comp (measurable_const.sub measurable_snd)))).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Icc)] with p hp
    rw [Function.uncurry_apply_pair]; dsimp only [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (norm_cexp_mul_tent_le hT hp p.2)
  have hleft (y : ℝ) : (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, F t y ∂μT =
      ((g (x - y) * fejerSincKernel T y : ℝ) : ℂ) := by
    rw [show ∫ t : ℝ, F t y ∂μT = (∫ t in Set.Icc (-T) T, Complex.exp (-Complex.I * (t : ℂ) *
        (y : ℂ)) * (1 - ((|t| / T : ℝ) : ℂ))) * (g (x - y) : ℂ) from integral_mul_const _ _,
      ← mul_assoc, mul_comm _ (g (x - y) : ℂ), mul_assoc,
      ← ofReal_fejerSincKernel_eq_integral_Icc T y hT]; dsimp only [g]; push_cast; ring
  have hright (t : ℝ) : ∫ y : ℝ, F t y =
      Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) *
        ((t : ℂ) ^ 2 * Complex.exp (-((t : ℂ) ^ 2 / 2))) * (1 - ((|t| / T : ℝ) : ℂ)) := by
    have hfac (y : ℝ) : F t y =
        (Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) * (1 - ((|t| / T : ℝ) : ℂ))) *
          (Complex.exp (Complex.I * (t : ℂ) * ((x - y : ℝ) : ℂ)) * (g (x - y) : ℂ)) := by
      dsimp only [F]; rw [show Complex.exp (-Complex.I * (t : ℂ) * (y : ℂ)) =
        Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) *
          Complex.exp (Complex.I * (t : ℂ) * ((x - y : ℝ) : ℂ)) by
            rw [← Complex.exp_add, Complex.ofReal_sub]; congr 1; ring]; ring
    simp_rw [hfac, integral_const_mul]
    have htr := integral_add_right_eq_self (μ := volume)
      (fun u : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * ((-u : ℝ) : ℂ)) * (g (-u) : ℂ)) (-x)
    have hneg := integral_neg_eq_self
      (fun z : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (z : ℂ)) * (g z : ℂ)) volume
    rw [show ∫ y : ℝ, Complex.exp (Complex.I * (t : ℂ) * ((x - y : ℝ) : ℂ)) * (g (x - y) : ℂ) =
        ∫ z : ℝ, Complex.exp (Complex.I * (t : ℂ) * (z : ℂ)) * (g z : ℂ) from by
          simpa only [show ∀ y : ℝ, -(y + -x) = x - y by intro y; ring] using htr.trans hneg,
      integral_cexp_I_mul_one_sub_sq_mul_gaussianPDFReal t]; ring
  rw [← integral_complex_ofReal, show (fun y : ℝ ↦ ((g (x - y) * fejerSincKernel T y : ℝ) : ℂ)) =
      fun y : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, F t y ∂μT from funext fun y ↦ (hleft y).symm,
    integral_const_mul, ← MeasureTheory.integral_integral_swap hF_int]
  congr 1; exact integral_congr_ae (ae_of_all _ hright)

/-- **Parseval–Fubini identity for the one-term Edgeworth approximation**. -/
theorem ofReal_integral_cdf_sub_edgeworthOneTermCDF_mul_fejerSincKernel
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (γ₁ : ℝ) (n : ℕ) {T : ℝ} (hT : 0 < T)
    (hint : IntegrableOn (fun t : ℝ ↦ ‖charFun ρ t - charFun (gaussianReal 0 1) t‖ / |t|)
      (Set.Icc (-T) T)) (x : ℝ) :
    ((∫ y : ℝ, (cdf ρ (x - y) - edgeworthOneTermCDF γ₁ n (x - y)) *
        fejerSincKernel T y : ℝ) : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t in Set.Icc (-T) T,
        Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) *
          ((charFun ρ t - Complex.exp (-((t : ℂ) ^ 2 / 2)) *
              (1 - Complex.I * ((γ₁ / (6 * Real.sqrt n) : ℝ) : ℂ) * (t : ℂ) ^ 3)) /
            (-Complex.I * (t : ℂ))) * (1 - ((|t| / T : ℝ) : ℂ)) := by
  let c : ℝ := γ₁ / (6 * Real.sqrt n)
  let g : ℝ → ℝ := fun z ↦ (1 - z ^ 2) * gaussianPDFReal 0 1 z
  have h_diff_int : Integrable (fun y : ℝ ↦
      (cdf ρ (x - y) - cdf (gaussianReal 0 1) (x - y)) * fejerSincKernel T y) :=
    ((integrable_cdf_sub_mul_fejerSincKernel ρ T x).sub
      (integrable_cdf_sub_mul_fejerSincKernel (gaussianReal 0 1) T x)).congr
      (ae_of_all _ fun y ↦ by simp only [Pi.sub_apply]; ring)
  have hg_conv_int : Integrable (fun y : ℝ ↦ c * (g (x - y) * fejerSincKernel T y)) :=
    ((integrable_one_sub_sq_mul_gaussianPDFReal.comp_sub_left x).mul_bdd
      (continuous_fejerSincKernel T).aestronglyMeasurable (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (fejerSincKernel_nonneg hT.le y)]
        exact fejerSincKernel_le_div_two_pi hT.le y)).const_mul c
  have hsplit : ∫ y : ℝ, (cdf ρ (x - y) - edgeworthOneTermCDF γ₁ n (x - y)) * fejerSincKernel T y =
      (∫ y : ℝ, (cdf ρ (x - y) - cdf (gaussianReal 0 1) (x - y)) * fejerSincKernel T y) -
        c * ∫ y : ℝ, g (x - y) * fejerSincKernel T y := by
    rw [← integral_const_mul, ← integral_sub h_diff_int hg_conv_int]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by simp only [edgeworthOneTermCDF_def, c, g]; ring)
  have hi2 : IntegrableOn
      (fun t : ℝ ↦ (c : ℂ) * (Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) *
        ((t : ℂ) ^ 2 * Complex.exp (-((t : ℂ) ^ 2 / 2))) * (1 - ((|t| / T : ℝ) : ℂ))))
      (Set.Icc (-T) T) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) *
      ((t : ℂ) ^ 2 * Complex.exp (-((t : ℂ) ^ 2 / 2))) *
      (1 - ((|t| / T : ℝ) : ℂ))).integrableOn_Icc.const_mul _
  rw [hsplit, Complex.ofReal_sub, Complex.ofReal_mul,
    ofReal_integral_cdf_sub_cdf_mul_fejerSincKernel ρ (gaussianReal 0 1) hT hint x,
    integral_one_sub_sq_mul_gaussianPDFReal_mul_fejerSincKernel hT x, ← mul_assoc,
    mul_comm (c : ℂ) (2 * Real.pi : ℂ)⁻¹, mul_assoc, ← mul_sub, ← integral_const_mul,
    ← integral_sub (integrableOn_Icc_cexp_mul_charFun_sub_div hT hint x) hi2]
  congr 1; refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  rw [charFun_gaussianReal_zero_one]
  rcases eq_or_ne t 0 with rfl | ht
  · simp [c]
  · have ht_ne : (-Complex.I * (t : ℂ)) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr ht)
    dsimp only [c]; field_simp [ht_ne]; ring

private lemma edgeworth_charFun_diff_even (ρ : Measure ℝ) (c t : ℝ) :
    ‖charFun ρ (-t) - edgeworthCF c (-t)‖ / |-t| = ‖charFun ρ t - edgeworthCF c t‖ / |t| := by
  have hE_neg : edgeworthCF c (-t) = starRingEnd ℂ (edgeworthCF c t) := by
    dsimp only [edgeworthCF]; rw [map_mul, ← Complex.exp_conj]; congr 1
    · simp only [Complex.ofReal_neg, neg_sq, map_neg, map_div₀, map_pow, Complex.conj_ofReal,
        map_ofNat]
    · simp only [map_sub, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal, map_pow,
        Complex.ofReal_neg]; ring
  rw [charFun_neg, hE_neg, ← map_sub, RCLike.norm_conj, abs_neg]

private lemma integrableOn_edgeworth_diff_Ioc (ρ : Measure ℝ) [IsFiniteMeasure ρ] (c T : ℝ)
    (hint : IntegrableOn (fun t : ℝ ↦ ‖charFun ρ t - charFun (gaussianReal 0 1) t‖ / t)
      (Set.Ioc 0 T)) :
    IntegrableOn (fun t : ℝ ↦ ‖charFun ρ t - edgeworthCF c t‖ / t) (Set.Ioc 0 T) := by
  have hdiff : IntegrableOn (fun t : ℝ ↦ |c| * t ^ 2 * Real.exp (-(t ^ 2 / 2))) (Set.Ioc 0 T) :=
    (by fun_prop : Continuous fun t : ℝ ↦ |c| * t ^ 2 * Real.exp (-(t ^ 2 / 2))).integrableOn_Ioc
  refine (hint.add hdiff).mono' ((((measurable_charFun.sub
      (by fun_prop)).norm).div measurable_id).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht_pos : 0 < t := ht.1
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) ht_pos.le)]
  have htri : ‖charFun ρ t - edgeworthCF c t‖ ≤
      ‖charFun ρ t - charFun (gaussianReal 0 1) t‖ +
        ‖charFun (gaussianReal 0 1) t - edgeworthCF c t‖ :=
    (show charFun ρ t - edgeworthCF c t = (charFun ρ t - charFun (gaussianReal 0 1) t) +
      (charFun (gaussianReal 0 1) t - edgeworthCF c t) by ring) ▸ norm_add_le _ _
  have hrem : ‖charFun (gaussianReal 0 1) t - edgeworthCF c t‖ / t =
      |c| * t ^ 2 * Real.exp (-(t ^ 2 / 2)) := by
    rw [charFun_gaussianReal_zero_one, show Complex.exp (-((t : ℂ) ^ 2 / 2)) - edgeworthCF c t =
        Complex.exp (-((t : ℂ) ^ 2 / 2)) * (Complex.I * (c : ℂ) * (t : ℂ) ^ 3) by
        dsimp only [edgeworthCF]; ring,
      norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos,
      norm_exp_neg_sq_div_two_cplx]
    field_simp [ht_pos.ne']
  rw [Pi.add_apply]
  exact (div_le_div_of_nonneg_right htri ht_pos.le).trans_eq (by rw [add_div, hrem])

private lemma integrableOn_edgeworth_diff_Icc_of_Ioc (ρ : Measure ℝ) (c : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (h : IntegrableOn (fun t : ℝ ↦ ‖charFun ρ t - edgeworthCF c t‖ / t) (Set.Ioc 0 T)) :
    IntegrableOn (fun t : ℝ ↦ ‖charFun ρ t - edgeworthCF c t‖ / |t|) (Set.Icc (-T) T) := by
  let f : ℝ → ℝ := fun t ↦ ‖charFun ρ t - edgeworthCF c t‖ / |t|
  have hf0 : IntegrableOn f (Set.Icc 0 T) := (integrableOn_Icc_iff_integrableOn_Ioc
    (by finiteness)).mpr
      (h.congr_fun (fun t ht ↦ by simp only [f, abs_of_pos ht.1]) measurableSet_Ioc)
  have hf_neg : IntegrableOn f (Set.Icc (-T) 0) := by
    have hmap : IntegrableOn (f ∘ fun t : ℝ ↦ -t) ((fun t : ℝ ↦ -t) ⁻¹' Set.Icc 0 T) := by
      rw [← Measure.map_neg_eq_self (volume : Measure ℝ)] at hf0
      exact ((Homeomorph.neg ℝ).measurableEmbedding.integrableOn_map_iff (μ := volume)).mp hf0
    have hpre : (fun t : ℝ ↦ -t) ⁻¹' Set.Icc 0 T = Set.Icc (-T) 0 := by
      ext t; simp only [Set.mem_preimage, Set.mem_Icc]
      exact ⟨fun ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩,
        fun ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
    exact (hpre ▸ hmap).congr_fun (fun t _ ↦ edgeworth_charFun_diff_even ρ c t) measurableSet_Icc
  simpa only [Set.Icc_union_Icc_eq_Icc (neg_nonpos.mpr hT) hT] using hf_neg.union hf0

private lemma abs_cdf_sub_edgeworthOneTermCDF_le (ρ : Measure ℝ)
    (γ₁ : ℝ) (n : ℕ) (u : ℝ) :
    |cdf ρ u - edgeworthOneTermCDF γ₁ n u| ≤ 1 + |γ₁| / 6 := by
  have h1 : |cdf ρ u - cdf (gaussianReal 0 1) u| ≤ 1 := abs_le.mpr
    ⟨by linarith [cdf_nonneg ρ u, cdf_le_one (gaussianReal 0 1) u],
      by linarith [cdf_le_one ρ u, cdf_nonneg (gaussianReal 0 1) u]⟩
  rw [show cdf ρ u - edgeworthOneTermCDF γ₁ n u = (cdf ρ u - cdf (gaussianReal 0 1) u) -
    (edgeworthOneTermCDF γ₁ n u - cdf (gaussianReal 0 1) u) by ring]
  exact (abs_sub _ _).trans (add_le_add h1 (abs_edgeworthOneTermCDF_sub_cdf_le γ₁ n u))

/-- **Esseen-type smoothing inequality for the one-term Edgeworth approximation**. -/
theorem abs_cdf_sub_edgeworthOneTermCDF_le_of_integrableOn_Ioc
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (γ₁ : ℝ) (n : ℕ) {T : ℝ} (hT : 0 < T)
    (hint : IntegrableOn (fun t : ℝ ↦ ‖charFun ρ t - charFun (gaussianReal 0 1) t‖ / t)
      (Set.Ioc 0 T)) (x : ℝ) :
    |cdf ρ x - edgeworthOneTermCDF γ₁ n x| ≤
      2 / Real.pi * (∫ t in Set.Ioc 0 T,
        ‖charFun ρ t - Complex.exp (-((t : ℂ) ^ 2 / 2)) *
            (1 - Complex.I * ((γ₁ / (6 * Real.sqrt n) : ℝ) : ℂ) * (t : ℂ) ^ 3)‖ / t) +
        24 * (1 + 2 * |γ₁|) / (Real.pi * T) := by
  let c : ℝ := γ₁ / (6 * Real.sqrt n)
  let f : ℝ → ℝ := fun t ↦ ‖charFun ρ t - edgeworthCF c t‖ / |t|
  have hint_Icc :=
    (integrableOn_Icc_charFun_sub_div_abs_iff_Ioc ρ (gaussianReal 0 1) hT.le).mpr hint
  have hint_E_Icc : IntegrableOn f (Set.Icc (-T) T) :=
    integrableOn_edgeworth_diff_Icc_of_Ioc ρ c hT.le (integrableOn_edgeworth_diff_Ioc ρ c T hint)
  let B : ℝ := (2 * Real.pi)⁻¹ * ∫ t in Set.Icc (-T) T, f t
  have hB_nn : 0 ≤ B := mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
    (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ div_nonneg (norm_nonneg _) (abs_nonneg _))
  have hpt_dom (w t : ℝ) (ht : t ∈ Set.Icc (-T) T) :
      ‖Complex.exp (-Complex.I * (t : ℂ) * (w : ℂ)) *
        ((charFun ρ t - edgeworthCF c t) / (-Complex.I * (t : ℂ))) *
        (1 - ((|t| / T : ℝ) : ℂ))‖ ≤ f t := by
    rw [mul_right_comm, norm_mul, show ‖(charFun ρ t - edgeworthCF c t) / (-Complex.I * (t : ℂ))‖ =
      f t from by rw [norm_div, neg_mul, norm_neg, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]]
    exact mul_le_of_le_one_left (div_nonneg (norm_nonneg _) (abs_nonneg _))
      (norm_cexp_mul_tent_le hT ht w)
  have hconv (w : ℝ) : |∫ y : ℝ, (cdf ρ (w - y) - edgeworthOneTermCDF γ₁ n (w - y)) *
      fejerSincKernel T y| ≤ B := by
    have hnorm := congrArg Norm.norm
      (ofReal_integral_cdf_sub_edgeworthOneTermCDF_mul_fejerSincKernel ρ γ₁ n hT hint_Icc w)
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_inv, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.two_pi_pos] at hnorm
    rw [hnorm]; refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_)
      (inv_nonneg.mpr Real.two_pi_pos.le)
    exact setIntegral_mono_on (hint_E_Icc.mono' ((((Complex.continuous_exp.comp
      (by fun_prop)).measurable.mul ((measurable_charFun.sub
        (by fun_prop)).div (by fun_prop))).mul
      (by fun_prop)).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Icc (hpt_dom w))).norm
      hint_E_Icc measurableSet_Icc (hpt_dom w)
  have hIcc_eq : ∫ t in Set.Icc (-T) T, f t =
      2 * ∫ t in Set.Ioc 0 T, ‖charFun ρ t - edgeworthCF c t‖ / t := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -T ≤ T),
      ← intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (neg_nonpos.mpr hT.le)).mpr
          (hint_E_Icc.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl hT.le))))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr (hint_E_Icc.mono_set
          (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc (by linarith : -T ≤ 0) le_rfl)))),
      show (∫ t in (-T)..(0 : ℝ), f t) = ∫ t in (0 : ℝ)..T, f t from by
        have hc := (intervalIntegral.integral_comp_neg (fun t ↦ f t) (a := 0) (b := T)).symm
        rw [neg_zero] at hc
        exact hc.trans
          (intervalIntegral.integral_congr fun t _ ↦ edgeworth_charFun_diff_even ρ c t),
      intervalIntegral.integral_of_le hT.le, ← two_mul]
    exact congrArg (2 * ·) (setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      simp only [f, abs_of_pos ht.1])
  refine (abs_sub_le_of_fejerSincKernel_conv_le (monotone_cdf ρ)
    (abs_cdf_sub_edgeworthOneTermCDF_le ρ γ₁ n) (by positivity)
    (abs_edgeworthOneTermCDF_sub_le γ₁ n) hT hB_nn hconv x).trans_eq ?_
  dsimp only [B]; rw [hIcc_eq]; dsimp only [edgeworthCF, c]; ring

end ProbabilityTheory
