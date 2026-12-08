module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# One-Dimensional Gaussian Convolution of Polynomially Growing Functions

This module develops the analytic and probabilistic theory of the one-dimensional Gaussian
convolution (probabilists' heat semigroup)
$$u(m, P) = \mathbb{E}[\varphi(m + \sqrt{P}\,Z)], \qquad Z \sim \mathcal{N}(0, 1),$$
for continuous functions $\varphi : \mathbb{R} \to \mathbb{R}$ of polynomial growth.

## Main declarations

- `ProbabilityTheory.HasPolyGrowth`, `hasPolyGrowth_def`, `hasPolyGrowth_iff`, closure lemmas
  (`hasPolyGrowth_const`, `hasPolyGrowth_pow`, `hasPolyGrowth_of_bdd`, `HasPolyGrowth.add`,
  `HasPolyGrowth.sub`, `HasPolyGrowth.neg`, `HasPolyGrowth.const_mul`, `HasPolyGrowth.mul`,
  `HasPolyGrowth.comp_affine`), and `[Nontrivial]` witnesses `hasPolyGrowth_sq` and
  `not_hasPolyGrowth_exp`.
- `PaperLib.GaussianConvolution.integrable_abs_rpow_gaussianReal`,
  `HasPolyGrowth.integrable_comp_affine_gaussianReal`,
  `HasPolyGrowth.integrable_abs_rpow_mul_comp_affine_gaussianReal`,
  `HasPolyGrowth.integrable_mul_comp_affine_gaussianReal`,
  `HasPolyGrowth.integrable_sq_sub_one_mul_comp_affine_gaussianReal`: Gaussian moment and
  polynomial-growth integrability.
- `ProbabilityTheory.gaussianConv`, `gaussianConv_def`, `gaussianConv_zero_var`,
  linearity/congruence (`gaussianConv_const`, `gaussianConv_add`, `gaussianConv_sub`,
  `gaussianConv_smul`, `gaussianConv_neg`, `gaussianConv_congr`), measure/density representations
  (`gaussianConv_eq_integral_gaussianReal`, `gaussianConv_eq_integral_gaussianPDFReal`),
  explicit cosine formula `gaussianConv_cos`, and semigroup law `gaussianConv_semigroup`.
- `hasDerivAt_gaussianConv_mean`, `deriv_gaussianConv_mean`,
  `hasDerivAt_deriv_gaussianConv_mean`, `iteratedDeriv_two_gaussianConv_mean`,
  `hasDerivAt_gaussianConv_var`, `deriv_gaussianConv_var`: exact spatial and variance derivatives
  and the probabilists' heat equation $\partial_P u = \tfrac{1}{2} \partial_{mm} u$ on
  $\mathbb{R} \times (0, \infty)$.
- `continuousOn_gaussianConv`, `continuousOn_deriv_gaussianConv_mean`,
  `continuousOn_iteratedDeriv_two_gaussianConv_mean`, `continuousOn_deriv_gaussianConv_var`:
  joint continuity on the open upper half-plane $\mathbb{R} \times (0, \infty)$.
- `exists_polyBound_gaussianConv_Ioc`, `exists_polyBound_gaussianConv_derivs_Icc`: uniform
  polynomial growth envelopes on strips.
- `tendstoUniformlyOn_gaussianConv`, `tendsto_gaussianConv_zero`: locally uniform convergence to
  the initial datum $\varphi$ as $P \downarrow 0$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### Elementary real power inequalities -/

private lemma rpow_le_one_add_rpow {x q r : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q) (hqr : q ≤ r) :
    x ^ q ≤ 1 + x ^ r := by
  by_cases hx1 : x ≤ 1
  · calc x ^ q ≤ 1 ^ q := rpow_le_rpow hx hx1 hq
      _ = 1 := one_rpow q
      _ ≤ 1 + x ^ r := le_add_of_nonneg_right (rpow_nonneg hx r)
  · push Not at hx1
    calc x ^ q ≤ x ^ r := rpow_le_rpow_of_exponent_le hx1.le hqr
      _ ≤ 1 + x ^ r := le_add_of_nonneg_left zero_le_one

private lemma add_rpow_le_two_rpow_mul {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) :
    (a + b) ^ q ≤ (2 : ℝ) ^ q * (a ^ q + b ^ q) := by
  have hmax : a + b ≤ 2 * max a b := by
    linarith [le_max_left a b, le_max_right a b]
  have hmax_nn : 0 ≤ max a b := le_trans ha (le_max_left a b)
  calc (a + b) ^ q ≤ (2 * max a b) ^ q := rpow_le_rpow (add_nonneg ha hb) hmax hq
    _ = (2 : ℝ) ^ q * (max a b) ^ q := mul_rpow zero_le_two hmax_nn
    _ ≤ (2 : ℝ) ^ q * (a ^ q + b ^ q) := by
      gcongr
      rcases le_total a b with hab | hba
      · rw [max_eq_right hab]
        exact le_add_of_nonneg_left (rpow_nonneg ha q)
      · rw [max_eq_left hba]
        exact le_add_of_nonneg_right (rpow_nonneg hb q)

private lemma abs_add_mul_rpow_le {m s z q : ℝ} (hq : 0 ≤ q) :
    |m + s * z| ^ q ≤ (2 : ℝ) ^ q * (|m| ^ q + |s| ^ q * |z| ^ q) := by
  have h1 : |m + s * z| ≤ |m| + |s| * |z| := by
    calc |m + s * z| ≤ |m| + |s * z| := abs_add_le m (s * z)
      _ = |m| + |s| * |z| := by rw [abs_mul]
  calc |m + s * z| ^ q ≤ (|m| + |s| * |z|) ^ q := rpow_le_rpow (abs_nonneg _) h1 hq
    _ ≤ (2 : ℝ) ^ q * (|m| ^ q + (|s| * |z|) ^ q) :=
      add_rpow_le_two_rpow_mul (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hq
    _ = (2 : ℝ) ^ q * (|m| ^ q + |s| ^ q * |z| ^ q) := by
      rw [mul_rpow (abs_nonneg _) (abs_nonneg _)]

private lemma abs_rpow_mul_abs_rpow_le {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |x| ^ a * |x| ^ b ≤ |x| ^ a + |x| ^ (a + b) := by
  by_cases hx : |x| = 0
  · rw [hx]
    by_cases ha0 : a = 0
    · subst ha0
      by_cases hb0 : b = 0
      · subst hb0; norm_num
      · rw [zero_rpow hb0, rpow_zero, mul_zero]; positivity
    · rw [zero_rpow ha0, zero_mul]; positivity
  · rw [← rpow_add (lt_of_le_of_ne (abs_nonneg x) (Ne.symm hx))]
    exact le_add_of_nonneg_left (rpow_nonneg (abs_nonneg x) a)

/-! ### Polynomial growth on `ℝ` -/

section PolyGrowth

/-- A real function `φ : ℝ → ℝ` has **polynomial growth** if there exist `c > 0` and `q ≥ 0`
such that `|φ x| ≤ c * (1 + |x| ^ q)` for all `x : ℝ`. -/
def HasPolyGrowth (φ : ℝ → ℝ) : Prop :=
  ∃ c > 0, ∃ q : ℝ, 0 ≤ q ∧ ∀ x, |φ x| ≤ c * (1 + |x| ^ q)

/-- Definitional unfolding of `HasPolyGrowth`. -/
theorem hasPolyGrowth_def (φ : ℝ → ℝ) :
    HasPolyGrowth φ = (∃ c > 0, ∃ q : ℝ, 0 ≤ q ∧ ∀ x, |φ x| ≤ c * (1 + |x| ^ q)) :=
  rfl

@[simp, grind =]
theorem hasPolyGrowth_iff {φ : ℝ → ℝ} :
    HasPolyGrowth φ ↔ ∃ c > 0, ∃ q : ℝ, 0 ≤ q ∧ ∀ x, |φ x| ≤ c * (1 + |x| ^ q) :=
  Iff.rfl

/-- Every constant function has polynomial growth. -/
theorem hasPolyGrowth_const (a : ℝ) : HasPolyGrowth (fun _ : ℝ ↦ a) := by
  refine ⟨|a| + 1, by positivity, 0, le_rfl, fun x ↦ ?_⟩
  rw [rpow_zero]
  linarith [abs_nonneg a]

/-- Every monomial `x ↦ x ^ n` has polynomial growth. -/
theorem hasPolyGrowth_pow (n : ℕ) : HasPolyGrowth (fun x : ℝ ↦ x ^ n) := by
  refine ⟨1, one_pos, (n : ℝ), Nat.cast_nonneg n, fun x ↦ ?_⟩
  rw [one_mul, abs_pow, rpow_natCast]
  linarith

/-- Every uniformly bounded function has polynomial growth. -/
theorem hasPolyGrowth_of_bdd {φ : ℝ → ℝ} {M : ℝ} (hM : ∀ x, |φ x| ≤ M) : HasPolyGrowth φ := by
  refine ⟨max M 1, by positivity, 0, le_rfl, fun x ↦ ?_⟩
  rw [rpow_zero]
  have hle : M ≤ max M 1 := le_max_left M 1
  have hpos : (0 : ℝ) ≤ max M 1 := by positivity
  linarith [hM x]

/-- Pointwise sum of two polynomially growing functions has polynomial growth. -/
theorem HasPolyGrowth.add {φ ψ : ℝ → ℝ} (hφ : HasPolyGrowth φ) (hψ : HasPolyGrowth ψ) :
    HasPolyGrowth (fun x ↦ φ x + ψ x) := by
  obtain ⟨c₁, hc₁, q₁, hq₁, h₁⟩ := hφ
  obtain ⟨c₂, hc₂, q₂, hq₂, h₂⟩ := hψ
  refine ⟨2 * (c₁ + c₂), by positivity, max q₁ q₂, le_trans hq₁ (le_max_left _ _), fun x ↦ ?_⟩
  have hr₁ : |x| ^ q₁ ≤ 1 + |x| ^ max q₁ q₂ :=
    rpow_le_one_add_rpow (abs_nonneg x) hq₁ (le_max_left q₁ q₂)
  have hr₂ : |x| ^ q₂ ≤ 1 + |x| ^ max q₁ q₂ :=
    rpow_le_one_add_rpow (abs_nonneg x) hq₂ (le_max_right q₁ q₂)
  have hnn : 0 ≤ |x| ^ max q₁ q₂ := rpow_nonneg (abs_nonneg x) _
  calc |φ x + ψ x| ≤ |φ x| + |ψ x| := abs_add_le _ _
    _ ≤ c₁ * (1 + |x| ^ q₁) + c₂ * (1 + |x| ^ q₂) := add_le_add (h₁ x) (h₂ x)
    _ ≤ c₁ * (2 * (1 + |x| ^ max q₁ q₂)) + c₂ * (2 * (1 + |x| ^ max q₁ q₂)) := by
      gcongr <;> linarith
    _ = 2 * (c₁ + c₂) * (1 + |x| ^ max q₁ q₂) := by ring

/-- Pointwise negation preserves polynomial growth. -/
theorem HasPolyGrowth.neg {φ : ℝ → ℝ} (hφ : HasPolyGrowth φ) :
    HasPolyGrowth (fun x ↦ -φ x) := by
  obtain ⟨c, hc, q, hq, h⟩ := hφ
  exact ⟨c, hc, q, hq, fun x ↦ by simpa [abs_neg] using h x⟩

/-- Pointwise difference of two polynomially growing functions has polynomial growth. -/
theorem HasPolyGrowth.sub {φ ψ : ℝ → ℝ} (hφ : HasPolyGrowth φ) (hψ : HasPolyGrowth ψ) :
    HasPolyGrowth (fun x ↦ φ x - ψ x) := by
  simpa [sub_eq_add_neg] using hφ.add hψ.neg

/-- Constant scalar multiplication preserves polynomial growth. -/
theorem HasPolyGrowth.const_mul {φ : ℝ → ℝ} (a : ℝ) (hφ : HasPolyGrowth φ) :
    HasPolyGrowth (fun x ↦ a * φ x) := by
  obtain ⟨c, hc, q, hq, h⟩ := hφ
  refine ⟨(|a| + 1) * c, by positivity, q, hq, fun x ↦ ?_⟩
  have h1 : 0 ≤ 1 + |x| ^ q := by positivity
  calc |a * φ x| = |a| * |φ x| := abs_mul a (φ x)
    _ ≤ |a| * (c * (1 + |x| ^ q)) := mul_le_mul_of_nonneg_left (h x) (abs_nonneg a)
    _ ≤ (|a| + 1) * (c * (1 + |x| ^ q)) := by gcongr; linarith
    _ = (|a| + 1) * c * (1 + |x| ^ q) := by ring

/-- Pointwise product of two polynomially growing functions has polynomial growth. -/
theorem HasPolyGrowth.mul {φ ψ : ℝ → ℝ} (hφ : HasPolyGrowth φ) (hψ : HasPolyGrowth ψ) :
    HasPolyGrowth (fun x ↦ φ x * ψ x) := by
  obtain ⟨c₁, hc₁, q₁, hq₁, h₁⟩ := hφ
  obtain ⟨c₂, hc₂, q₂, hq₂, h₂⟩ := hψ
  refine ⟨5 * c₁ * c₂, by positivity, q₁ + q₂, add_nonneg hq₁ hq₂, fun x ↦ ?_⟩
  have hr₁ : |x| ^ q₁ ≤ 1 + |x| ^ (q₁ + q₂) :=
    rpow_le_one_add_rpow (abs_nonneg x) hq₁ (le_add_of_nonneg_right hq₂)
  have hr₂ : |x| ^ q₂ ≤ 1 + |x| ^ (q₁ + q₂) :=
    rpow_le_one_add_rpow (abs_nonneg x) hq₂ (le_add_of_nonneg_left hq₁)
  have hprod : |x| ^ q₁ * |x| ^ q₂ ≤ |x| ^ q₁ + |x| ^ (q₁ + q₂) :=
    abs_rpow_mul_abs_rpow_le hq₁ hq₂
  have hmul : (1 + |x| ^ q₁) * (1 + |x| ^ q₂) ≤ 5 * (1 + |x| ^ (q₁ + q₂)) := by
    have hnn : 0 ≤ |x| ^ (q₁ + q₂) := rpow_nonneg (abs_nonneg x) _
    nlinarith
  calc |φ x * ψ x| = |φ x| * |ψ x| := abs_mul _ _
    _ ≤ (c₁ * (1 + |x| ^ q₁)) * (c₂ * (1 + |x| ^ q₂)) :=
      mul_le_mul (h₁ x) (h₂ x) (abs_nonneg _) (by positivity)
    _ = c₁ * c₂ * ((1 + |x| ^ q₁) * (1 + |x| ^ q₂)) := by ring
    _ ≤ c₁ * c₂ * (5 * (1 + |x| ^ (q₁ + q₂))) :=
      mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = 5 * c₁ * c₂ * (1 + |x| ^ (q₁ + q₂)) := by ring

/-- Precomposition with an affine map `x ↦ a + b * x` preserves polynomial growth. -/
theorem HasPolyGrowth.comp_affine {φ : ℝ → ℝ} (hφ : HasPolyGrowth φ) (a b : ℝ) :
    HasPolyGrowth (fun x ↦ φ (a + b * x)) := by
  obtain ⟨c, hc, q, hq, h⟩ := hφ
  let C : ℝ := c * (1 + (2 : ℝ) ^ q * (|a| ^ q + |b| ^ q))
  have hC : 0 < C := by positivity
  refine ⟨C, hC, q, hq, fun x ↦ ?_⟩
  have hab := abs_add_mul_rpow_le (m := a) (s := b) (z := x) hq
  have h2q : 0 ≤ (2 : ℝ) ^ q := by positivity
  have haq : 0 ≤ |a| ^ q := by positivity
  have hbq : 0 ≤ |b| ^ q := by positivity
  have hxq : 0 ≤ |x| ^ q := by positivity
  have hineq : 1 + (2 : ℝ) ^ q * (|a| ^ q + |b| ^ q * |x| ^ q) ≤
      (1 + (2 : ℝ) ^ q * (|a| ^ q + |b| ^ q)) * (1 + |x| ^ q) := by
    nlinarith [mul_nonneg h2q haq, mul_nonneg h2q hbq, mul_nonneg (mul_nonneg h2q haq) hxq,
      mul_nonneg (mul_nonneg h2q hbq) hxq]
  calc |φ (a + b * x)| ≤ c * (1 + |a + b * x| ^ q) := h (a + b * x)
    _ ≤ c * (1 + (2 : ℝ) ^ q * (|a| ^ q + |b| ^ q * |x| ^ q)) := by gcongr
    _ ≤ c * ((1 + (2 : ℝ) ^ q * (|a| ^ q + |b| ^ q)) * (1 + |x| ^ q)) :=
      mul_le_mul_of_nonneg_left hineq hc.le
    _ = C * (1 + |x| ^ q) := by dsimp only [C]; ring

/-- Non-vacuity positive witness: `x ↦ x ^ 2` has polynomial growth on `ℝ`. -/
theorem hasPolyGrowth_sq : HasPolyGrowth (fun x : ℝ ↦ x ^ 2) :=
  hasPolyGrowth_pow 2

/-- Non-vacuity negative witness: `Real.exp` does not have polynomial growth on `ℝ`. -/
theorem not_hasPolyGrowth_exp : ¬ HasPolyGrowth Real.exp := by
  rintro ⟨c, hc, q, hq, h⟩
  have hlim : Tendsto (fun x : ℝ ↦ x ^ q * exp (-x)) atTop (𝓝 0) := by
    simpa only [neg_one_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero q 1 one_pos
  have hinv : Tendsto (fun x : ℝ ↦ (1 + x ^ q) * exp (-x)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ exp (-x)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hsum := h1.add hlim
    rw [zero_add] at hsum
    exact hsum.congr fun x ↦ by ring
  have hsmall := (tendsto_order.mp hinv).2 (1 / (2 * c)) (by positivity)
  obtain ⟨x, hx1, hx2⟩ := (hsmall.and (eventually_ge_atTop (1 : ℝ))).exists
  have hx0 : 0 ≤ x := by linarith
  have hbd := h x
  rw [abs_of_pos (exp_pos x), abs_of_nonneg hx0] at hbd
  have hmul : exp x * exp (-x) ≤ c * ((1 + x ^ q) * exp (-x)) := by
    calc exp x * exp (-x) ≤ c * (1 + x ^ q) * exp (-x) :=
          mul_le_mul_of_nonneg_right hbd (exp_pos _).le
      _ = c * ((1 + x ^ q) * exp (-x)) := by ring
  rw [← exp_add, add_neg_cancel, exp_zero] at hmul
  have hlt : c * ((1 + x ^ q) * exp (-x)) < c * (1 / (2 * c)) :=
    mul_lt_mul_of_pos_left hx1 hc
  have hhalf : c * (1 / (2 * c)) = 1 / 2 := by field_simp [hc.ne']
  linarith

end PolyGrowth

/-! ### Gaussian moment and polynomial-growth integrability -/

end ProbabilityTheory

namespace PaperLib.GaussianConvolution

open ProbabilityTheory in
/-- Every nonnegative real absolute moment `|z| ^ k` (`k ≥ 0`) is integrable under any real
Gaussian law `gaussianReal m v`. -/
theorem integrable_abs_rpow_gaussianReal (m : ℝ) (v : ℝ≥0) {k : ℝ} (hk : 0 ≤ k) :
    Integrable (fun z : ℝ ↦ |z| ^ k) (gaussianReal m v) := by
  let n : ℕ := ⌈k⌉₊
  have hkn : k ≤ (n : ℝ) := Nat.le_ceil k
  have hpow : Integrable (fun z : ℝ ↦ |z| ^ n) (gaussianReal m v) := by
    simpa [Real.norm_eq_abs, abs_pow] using (TauCeti.integrable_pow_gaussianReal m v n).norm
  have hdom : Integrable (fun z : ℝ ↦ 1 + |z| ^ n) (gaussianReal m v) :=
    (integrable_const (1 : ℝ)).add hpow
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (abs_nonneg z) k)]
  simpa only [rpow_natCast] using rpow_le_one_add_rpow (abs_nonneg z) hk hkn

end PaperLib.GaussianConvolution

namespace ProbabilityTheory

section GaussianIntegrability

/-- For a continuous function `φ` of polynomial growth and any `k ≥ 0`, the weighted composition
`z ↦ |z| ^ k * |φ (m + s * z)|` is integrable under the standard Gaussian `gaussianReal 0 1`. -/
theorem HasPolyGrowth.integrable_abs_rpow_mul_comp_affine_gaussianReal {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hg : HasPolyGrowth φ) {k : ℝ} (hk : 0 ≤ k) (m s : ℝ) :
    Integrable (fun z : ℝ ↦ |z| ^ k * |φ (m + s * z)|) (gaussianReal 0 1) := by
  obtain ⟨c, hc, q, hq, h⟩ := hg.comp_affine m s
  have hzk : Integrable (fun z : ℝ ↦ |z| ^ k) (gaussianReal 0 1) :=
    PaperLib.GaussianConvolution.integrable_abs_rpow_gaussianReal 0 1 hk
  have hzkq : Integrable (fun z : ℝ ↦ |z| ^ (k + q)) (gaussianReal 0 1) :=
    PaperLib.GaussianConvolution.integrable_abs_rpow_gaussianReal 0 1 (add_nonneg hk hq)
  have hdom : Integrable (fun z : ℝ ↦ 2 * c * (|z| ^ k + |z| ^ (k + q))) (gaussianReal 0 1) :=
    (hzk.add hzkq).const_mul (2 * c)
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rpow_nonneg (abs_nonneg z) k) (abs_nonneg _))]
  have hprod : |z| ^ k * |z| ^ q ≤ |z| ^ k + |z| ^ (k + q) :=
    abs_rpow_mul_abs_rpow_le hk hq
  calc |z| ^ k * |φ (m + s * z)|
      ≤ |z| ^ k * (c * (1 + |z| ^ q)) :=
        mul_le_mul_of_nonneg_left (h z) (rpow_nonneg (abs_nonneg z) k)
    _ = c * (|z| ^ k + |z| ^ k * |z| ^ q) := by ring
    _ ≤ c * (|z| ^ k + (|z| ^ k + |z| ^ (k + q))) := by gcongr
    _ ≤ 2 * c * (|z| ^ k + |z| ^ (k + q)) := by
      have : 0 ≤ |z| ^ (k + q) := rpow_nonneg (abs_nonneg z) _
      nlinarith

/-- For a continuous function `φ` of polynomial growth, `z ↦ φ (m + s * z)` is integrable under
the standard Gaussian `gaussianReal 0 1`. -/
theorem HasPolyGrowth.integrable_comp_affine_gaussianReal {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hg : HasPolyGrowth φ) (m s : ℝ) :
    Integrable (fun z : ℝ ↦ φ (m + s * z)) (gaussianReal 0 1) := by
  have h := hg.integrable_abs_rpow_mul_comp_affine_gaussianReal hφ le_rfl m s
  refine h.mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  simp [Real.norm_eq_abs]

/-- For a continuous function `φ` of polynomial growth, `z ↦ z * φ (m + s * z)` is integrable
under the standard Gaussian `gaussianReal 0 1`. -/
theorem HasPolyGrowth.integrable_mul_comp_affine_gaussianReal {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hg : HasPolyGrowth φ) (m s : ℝ) :
    Integrable (fun z : ℝ ↦ z * φ (m + s * z)) (gaussianReal 0 1) := by
  have h := hg.integrable_abs_rpow_mul_comp_affine_gaussianReal hφ zero_le_one m s
  refine h.mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  simp [Real.norm_eq_abs]

/-- For a continuous function `φ` of polynomial growth, `z ↦ (z ^ 2 - 1) * φ (m + s * z)` is
integrable under the standard Gaussian `gaussianReal 0 1`. -/
theorem HasPolyGrowth.integrable_sq_sub_one_mul_comp_affine_gaussianReal {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hg : HasPolyGrowth φ) (m s : ℝ) :
    Integrable (fun z : ℝ ↦ (z ^ 2 - 1) * φ (m + s * z)) (gaussianReal 0 1) := by
  have h2 := hg.integrable_abs_rpow_mul_comp_affine_gaussianReal hφ zero_le_two m s
  have h0 := hg.integrable_abs_rpow_mul_comp_affine_gaussianReal hφ le_rfl m s
  refine (h2.add h0).mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hsq : |z ^ 2 - 1| ≤ |z| ^ (2 : ℝ) + |z| ^ (0 : ℝ) := by
    rw [rpow_two, rpow_zero, sq_abs]
    calc |z ^ 2 - 1| ≤ |z ^ 2| + |(-1 : ℝ)| := by
          simpa only [sub_eq_add_neg] using abs_add_le (z ^ 2) (-1)
      _ = z ^ 2 + 1 := by rw [abs_of_nonneg (sq_nonneg z), abs_neg, abs_one]
  calc |z ^ 2 - 1| * |φ (m + s * z)|
      ≤ (|z| ^ (2 : ℝ) + |z| ^ (0 : ℝ)) * |φ (m + s * z)| :=
        mul_le_mul_of_nonneg_right hsq (abs_nonneg _)
    _ = |z| ^ (2 : ℝ) * |φ (m + s * z)| + |z| ^ (0 : ℝ) * |φ (m + s * z)| := by ring

end GaussianIntegrability

/-! ### 1D Gaussian convolution (probabilists' heat semigroup) -/

section GaussianConv

/-- The one-dimensional **Gaussian convolution** (probabilists' heat semigroup) of `φ : ℝ → ℝ` at
mean `m` and variance `P`: `gaussianConv φ m P = ∫ z, φ (m + √P * z) ∂gaussianReal 0 1`. -/
def gaussianConv (φ : ℝ → ℝ) (m P : ℝ) : ℝ :=
  ∫ z, φ (m + √P * z) ∂gaussianReal 0 1

/-- Definitional unfolding of `gaussianConv`. -/
theorem gaussianConv_def (φ : ℝ → ℝ) (m P : ℝ) :
    gaussianConv φ m P = ∫ z, φ (m + √P * z) ∂gaussianReal 0 1 :=
  rfl

@[simp]
theorem gaussianConv_zero_var (φ : ℝ → ℝ) (m : ℝ) :
    gaussianConv φ m 0 = φ m := by
  simp [gaussianConv]

/-- Gaussian convolution of a constant function is that constant. -/
theorem gaussianConv_const (a m P : ℝ) :
    gaussianConv (fun _ : ℝ ↦ a) m P = a := by
  simp [gaussianConv]

/-- Additivity of Gaussian convolution for continuous functions of polynomial growth. -/
theorem gaussianConv_add {φ ψ : ℝ → ℝ} (hφ : Continuous φ) (hgφ : HasPolyGrowth φ)
    (hψ : Continuous ψ) (hgψ : HasPolyGrowth ψ) (m P : ℝ) :
    gaussianConv (fun x ↦ φ x + ψ x) m P = gaussianConv φ m P + gaussianConv ψ m P :=
  integral_add (hgφ.integrable_comp_affine_gaussianReal hφ m (√P))
    (hgψ.integrable_comp_affine_gaussianReal hψ m (√P))

/-- Subtractivity of Gaussian convolution for continuous functions of polynomial growth. -/
theorem gaussianConv_sub {φ ψ : ℝ → ℝ} (hφ : Continuous φ) (hgφ : HasPolyGrowth φ)
    (hψ : Continuous ψ) (hgψ : HasPolyGrowth ψ) (m P : ℝ) :
    gaussianConv (fun x ↦ φ x - ψ x) m P = gaussianConv φ m P - gaussianConv ψ m P :=
  integral_sub (hgφ.integrable_comp_affine_gaussianReal hφ m (√P))
    (hgψ.integrable_comp_affine_gaussianReal hψ m (√P))

/-- Scalar homogeneity of Gaussian convolution. -/
theorem gaussianConv_smul (a : ℝ) (φ : ℝ → ℝ) (m P : ℝ) :
    gaussianConv (fun x ↦ a * φ x) m P = a * gaussianConv φ m P :=
  integral_const_mul a _

/-- Negation property of Gaussian convolution. -/
theorem gaussianConv_neg (φ : ℝ → ℝ) (m P : ℝ) :
    gaussianConv (fun x ↦ -φ x) m P = -gaussianConv φ m P :=
  integral_neg _

/-- Pointwise congruence for Gaussian convolution. -/
theorem gaussianConv_congr {φ ψ : ℝ → ℝ} (h : ∀ x, φ x = ψ x) (m P : ℝ) :
    gaussianConv φ m P = gaussianConv ψ m P := by
  simp_rw [gaussianConv, h]

/-- Representation of `gaussianConv φ m P` (`P ≥ 0`) as the expectation of `φ` under
`gaussianReal m ⟨P, hP⟩`. -/
theorem gaussianConv_eq_integral_gaussianReal {P : ℝ} (hP : 0 ≤ P) (φ : ℝ → ℝ) (m : ℝ)
    (hφ : Continuous φ) :
    gaussianConv φ m P = ∫ y, φ y ∂gaussianReal m ⟨P, hP⟩ := by
  have hmap : (gaussianReal 0 1).map (fun z : ℝ ↦ m + √P * z) = gaussianReal m ⟨P, hP⟩ := by
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
    simp only [mul_zero, add_zero, mul_one]
    congr 1
    apply NNReal.coe_injective
    exact Real.sq_sqrt hP
  rw [gaussianConv, ← hmap, integral_map (by fun_prop) hφ.aestronglyMeasurable]

/-- Representation of `gaussianConv φ m P` (`P > 0`) as the Lebesgue integral against the
Gaussian density `gaussianPDFReal m ⟨P, hP.le⟩`. -/
theorem gaussianConv_eq_integral_gaussianPDFReal {P : ℝ} (hP : 0 < P) (φ : ℝ → ℝ) (m : ℝ)
    (hφ : Continuous φ) :
    gaussianConv φ m P = ∫ y, φ y * gaussianPDFReal m ⟨P, hP.le⟩ y := by
  have hv : (⟨P, hP.le⟩ : ℝ≥0) ≠ 0 := by
    intro h0
    have : P = 0 := congrArg (fun v : ℝ≥0 ↦ (v : ℝ)) h0
    linarith
  rw [gaussianConv_eq_integral_gaussianReal hP.le φ m hφ,
    integral_gaussianReal_eq_integral_smul hv]
  congr 1
  ext y
  rw [smul_eq_mul, mul_comm]

/-- Explicit Gaussian convolution of `y ↦ Real.cos (a * y)` via the Gaussian characteristic
function. -/
theorem gaussianConv_cos (a m : ℝ) {P : ℝ} (hP : 0 ≤ P) :
    gaussianConv (fun y ↦ Real.cos (a * y)) m P =
      Real.exp (-(a ^ 2 * P / 2)) * Real.cos (a * m) := by
  let v : ℝ≥0 := ⟨P, hP⟩
  have hcont : Continuous (fun y : ℝ ↦ Real.cos (a * y)) := by fun_prop
  rw [gaussianConv_eq_integral_gaussianReal hP _ m hcont]
  have hcf := charFun_gaussianReal (μ := m) (v := v) a
  rw [charFun_apply_real] at hcf
  have hint : Integrable (fun x : ℝ ↦ Complex.exp ((a : ℂ) * (x : ℂ) * Complex.I))
      (gaussianReal m v) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [show (a : ℂ) * (x : ℂ) * Complex.I = ((a * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hre : (∫ x : ℝ, Complex.exp ((a : ℂ) * (x : ℂ) * Complex.I) ∂gaussianReal m v).re =
      ∫ x : ℝ, Real.cos (a * x) ∂gaussianReal m v := by
    have hcomm := Complex.reCLM.integral_comp_comm hint
    change Complex.reCLM (∫ x : ℝ, Complex.exp ((a : ℂ) * (x : ℂ) * Complex.I)
      ∂gaussianReal m v) = _
    rw [← hcomm]
    congr 1
    ext x
    change (Complex.exp ((a : ℂ) * (x : ℂ) * Complex.I)).re = Real.cos (a * x)
    rw [show (a : ℂ) * (x : ℂ) * Complex.I = ((a * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  change ∫ y, Real.cos (a * y) ∂gaussianReal m v = _
  rw [← hre, hcf]
  have hexp : (a : ℂ) * (m : ℂ) * Complex.I - (v : ℂ) * (a : ℂ) ^ 2 / 2 =
      ((-(a ^ 2 * P / 2) : ℝ) : ℂ) + ((a * m : ℝ) : ℂ) * Complex.I := by
    change (a : ℂ) * (m : ℂ) * Complex.I - ((P : ℝ) : ℂ) * (a : ℂ) ^ 2 / 2 = _
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.mul_re, ← Complex.ofReal_exp, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]

/-- Semigroup property of the Gaussian convolution: for `0 ≤ η ≤ P`, convolving with variance
`P - η` and then with variance `η` equals convolving directly with variance `P`. -/
theorem gaussianConv_semigroup {φ : ℝ → ℝ} (hφ : Continuous φ) (hg : HasPolyGrowth φ)
    (m : ℝ) {η P : ℝ} (hη : 0 ≤ η) (hηP : η ≤ P) :
    gaussianConv (fun y ↦ gaussianConv φ y (P - η)) m η = gaussianConv φ m P := by
  have hPη : 0 ≤ P - η := sub_nonneg.mpr hηP
  have hP : 0 ≤ P := le_trans hη hηP
  obtain ⟨c, hc, q, hq, hbd⟩ := hg
  let f : ℝ × ℝ → ℝ := fun p ↦ φ (m + √η * p.1 + √(P - η) * p.2)
  have hf_int : Integrable f ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    have h1 : Integrable (fun p : ℝ × ℝ ↦ |p.1| ^ q)
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
      ((measurePreserving_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)).integrable_comp
        (by fun_prop)).2 (PaperLib.GaussianConvolution.integrable_abs_rpow_gaussianReal 0 1 hq)
    have h2 : Integrable (fun p : ℝ × ℝ ↦ |p.2| ^ q)
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
      ((measurePreserving_snd (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)).integrable_comp
        (by fun_prop)).2 (PaperLib.GaussianConvolution.integrable_abs_rpow_gaussianReal 0 1 hq)
    let C0 : ℝ := c * (1 + (2 : ℝ) ^ q * (2 : ℝ) ^ q * |m| ^ q)
    let C1 : ℝ := c * (2 : ℝ) ^ q * (2 : ℝ) ^ q * |√η| ^ q
    let C2 : ℝ := c * (2 : ℝ) ^ q * |√(P - η)| ^ q
    have hdom : Integrable (fun p : ℝ × ℝ ↦ C0 + C1 * |p.1| ^ q + C2 * |p.2| ^ q)
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
      ((integrable_const C0).add (h1.const_mul C1)).add (h2.const_mul C2)
    refine hdom.mono' (by fun_prop) (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    have ha := abs_add_mul_rpow_le (m := m + √η * p.1) (s := √(P - η)) (z := p.2) hq
    have hb := abs_add_mul_rpow_le (m := m) (s := √η) (z := p.1) hq
    have h2q : 0 ≤ (2 : ℝ) ^ q := by positivity
    calc |φ (m + √η * p.1 + √(P - η) * p.2)|
        ≤ c * (1 + |m + √η * p.1 + √(P - η) * p.2| ^ q) := hbd _
      _ ≤ c * (1 + (2 : ℝ) ^ q * (|m + √η * p.1| ^ q + |√(P - η)| ^ q * |p.2| ^ q)) := by
          gcongr
      _ ≤ c * (1 + (2 : ℝ) ^ q *
            ((2 : ℝ) ^ q * (|m| ^ q + |√η| ^ q * |p.1| ^ q) + |√(P - η)| ^ q * |p.2| ^ q)) := by
          gcongr
      _ = C0 + C1 * |p.1| ^ q + C2 * |p.2| ^ q := by dsimp only [C0, C1, C2]; ring
  calc gaussianConv (fun y ↦ gaussianConv φ y (P - η)) m η
      = ∫ x, (∫ y, f (x, y) ∂gaussianReal 0 1) ∂gaussianReal 0 1 := by
        simp only [gaussianConv, f]
    _ = ∫ p, f p ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := (integral_prod f hf_int).symm
    _ = ∫ z, φ z ∂(((gaussianReal 0 1).prod (gaussianReal 0 1)).map
          (fun p : ℝ × ℝ ↦ m + √η * p.1 + √(P - η) * p.2)) := by
        rw [integral_map (by fun_prop) hφ.aestronglyMeasurable]
    _ = ∫ z, φ z ∂gaussianReal m ⟨P, hP⟩ := by
        congr 1
        by_cases hP0 : P = 0
        · have hη0 : η = 0 := by linarith
          subst hP0; subst hη0
          simp only [sub_self, Real.sqrt_zero, zero_mul, add_zero]
          rw [Measure.map_const, measure_univ, one_smul]
          exact (gaussianReal_zero_var m).symm
        · have hPpos : 0 < P := lt_of_le_of_ne hP (Ne.symm hP0)
          let g₁ : ℝ × ℝ → ℝ := fun p ↦ (√η / √P) * p.1 + (√(P - η) / √P) * p.2
          let g₂ : ℝ → ℝ := fun z ↦ m + √P * z
          have hcomp : (fun p : ℝ × ℝ ↦ m + √η * p.1 + √(P - η) * p.2) = g₂ ∘ g₁ := by
            ext p
            dsimp only [Function.comp_apply, g₁, g₂]
            have hsq : √P ≠ 0 := (Real.sqrt_pos.mpr hPpos).ne'
            field_simp [hsq]
            ring
          rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop)]
          have horth : (√η / √P) ^ 2 + (√(P - η) / √P) ^ 2 = 1 := by
            rw [div_pow, div_pow, Real.sq_sqrt hη, Real.sq_sqrt hPη, Real.sq_sqrt hP]
            have hPne : P ≠ 0 := hPpos.ne'
            field_simp [hPne]
            ring
          rw [TauCeti.Probability.gaussianReal_map_linear_combination _ _ horth,
            TauCeti.Probability.gaussianReal_map_const_add_const_mul]
          simp only [mul_zero, add_zero, mul_one]
          congr 1
          apply NNReal.coe_injective
          exact Real.sq_sqrt hP
    _ = gaussianConv φ m P := (gaussianConv_eq_integral_gaussianReal hP φ m hφ).symm

end GaussianConv

/-! ### Smoothness, exact derivative formulas, and the heat equation -/

section DerivativesAndHeat

/-- Private Gaussian kernel `p(m, P, y) = (√(2π P))⁻¹ * exp(-(y - m)² / (2 P))`. -/
private def gaussKern (m P y : ℝ) : ℝ :=
  (√(2 * π * P))⁻¹ * exp (-((y - m) ^ 2 / (2 * P)))

private lemma continuous_gaussKern (m P : ℝ) : Continuous (gaussKern m P) := by
  unfold gaussKern; fun_prop

private lemma gaussKern_eq_gaussianPDFReal {P : ℝ} (hP : 0 < P) (m y : ℝ) :
    gaussKern m P y = gaussianPDFReal m ⟨P, hP.le⟩ y := by
  simp only [gaussKern, gaussianPDFReal]
  change (√(2 * π * P))⁻¹ * exp (-((y - m) ^ 2 / (2 * P))) =
    (√(2 * π * P))⁻¹ * exp (-(y - m) ^ 2 / (2 * P))
  rw [neg_div]

private lemma gaussKern_nonneg (m P y : ℝ) : 0 ≤ gaussKern m P y := by
  unfold gaussKern; positivity

private lemma hasDerivAt_gaussKern_mean {P : ℝ} (hP : 0 < P) (m y : ℝ) :
    HasDerivAt (fun m' ↦ gaussKern m' P y) (((y - m) / P) * gaussKern m P y) m := by
  unfold gaussKern
  have h1 : HasDerivAt (fun m' : ℝ ↦ y - m') (-1) m := by
    convert (hasDerivAt_const m y).sub (hasDerivAt_id' m) using 1; ring
  have h2 : HasDerivAt (fun m' : ℝ ↦ (y - m') ^ 2) (2 * (y - m) * (-1)) m := by
    convert h1.mul h1 using 1
    · ext m'; dsimp only [Pi.mul_apply]; ring
    · ring
  have h3 : HasDerivAt (fun m' : ℝ ↦ -((y - m') ^ 2 / (2 * P))) ((y - m) / P) m := by
    convert (h2.div_const (2 * P)).neg using 1
    field_simp [hP.ne']
  convert (h3.exp).const_mul (√(2 * π * P))⁻¹ using 1
  ring

private lemma hasDerivAt_gaussKern_mean_deriv {P : ℝ} (hP : 0 < P) (m y : ℝ) :
    HasDerivAt (fun m' ↦ ((y - m') / P) * gaussKern m' P y)
      (((y - m) ^ 2 / P ^ 2 - P⁻¹) * gaussKern m P y) m := by
  have h1 : HasDerivAt (fun m' : ℝ ↦ (y - m') / P) (-P⁻¹) m := by
    have hsub : HasDerivAt (fun m' : ℝ ↦ y - m') (-1) m := by
      convert (hasDerivAt_const m y).sub (hasDerivAt_id' m) using 1; ring
    convert hsub.div_const P using 1; ring
  convert h1.mul (hasDerivAt_gaussKern_mean hP m y) using 1
  field_simp [hP.ne']; ring

private lemma hasDerivAt_gaussKern_var {P : ℝ} (hP : 0 < P) (m y : ℝ) :
    HasDerivAt (fun P' ↦ gaussKern m P' y)
      ((1 / 2) * ((y - m) ^ 2 / P ^ 2 - P⁻¹) * gaussKern m P y) P := by
  unfold gaussKern
  have h2piP : 0 < 2 * π * P := by positivity
  have hlin : HasDerivAt (fun P' : ℝ ↦ 2 * π * P') (2 * π) P := by
    simpa only [mul_one] using (hasDerivAt_id' P).const_mul (2 * π)
  have hsq : HasDerivAt (fun P' : ℝ ↦ √(2 * π * P')) (2 * π / (2 * √(2 * π * P))) P :=
    hlin.sqrt h2piP.ne'
  have hinv : HasDerivAt (fun P' : ℝ ↦ (√(2 * π * P'))⁻¹)
      (-(2 * π / (2 * √(2 * π * P))) / √(2 * π * P) ^ 2) P :=
    hsq.inv (Real.sqrt_pos.mpr h2piP).ne'
  have h2P : HasDerivAt (fun P' : ℝ ↦ 2 * P') 2 P := by
    simpa only [mul_one] using (hasDerivAt_id' P).const_mul 2
  have hexp_arg : HasDerivAt (fun P' : ℝ ↦ -((y - m) ^ 2 / (2 * P')))
      ((y - m) ^ 2 / (2 * P ^ 2)) P := by
    convert ((hasDerivAt_const P ((y - m) ^ 2)).div h2P (by positivity)).neg using 1
    field_simp [hP.ne']; ring
  convert hinv.mul hexp_arg.exp using 1
  rw [Real.sq_sqrt h2piP.le]
  have hsqne : √(2 * π * P) ≠ 0 := (Real.sqrt_pos.mpr h2piP).ne'
  field_simp [hP.ne', hsqne, pi_pos.ne']
  ring

/-- Uniform domination of `gaussKern m' P' y` for `|m'| ≤ M` and `P' ∈ [P₁, P₂]` (`0 < P₁ ≤ P₂`)
by a fixed Gaussian envelope `C * exp (-(1 / (4 * P₂)) * y ^ 2)`. -/
private lemma gaussKern_le_envelope {P₁ P₂ M : ℝ} (hP₁ : 0 < P₁) (hP₁₂ : P₁ ≤ P₂)
    {m' P' : ℝ} (hm' : |m'| ≤ M) (hP'1 : P₁ ≤ P') (hP'2 : P' ≤ P₂) (y : ℝ) :
    gaussKern m' P' y ≤
      (√(2 * π * P₁))⁻¹ * exp (M ^ 2 / (2 * P₁)) * exp (-(1 / (4 * P₂)) * y ^ 2) := by
  unfold gaussKern
  have hP' : 0 < P' := lt_of_lt_of_le hP₁ hP'1
  have hP₂ : 0 < P₂ := lt_of_lt_of_le hP₁ hP₁₂
  have hinv : (√(2 * π * P'))⁻¹ ≤ (√(2 * π * P₁))⁻¹ := by gcongr
  have hquad : y ^ 2 / 2 - M ^ 2 ≤ (y - m') ^ 2 := by
    have hm2 : m' ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs m']
      exact sq_le_sq' (by linarith [abs_nonneg m']) hm'
    nlinarith [sq_nonneg (y - 2 * m')]
  have hexp_le : -((y - m') ^ 2 / (2 * P')) ≤ M ^ 2 / (2 * P₁) + -(1 / (4 * P₂)) * y ^ 2 := by
    have h1 : (y ^ 2 / 2 - M ^ 2) / (2 * P') ≤ (y - m') ^ 2 / (2 * P') := by gcongr
    have h2 : y ^ 2 / (4 * P₂) ≤ y ^ 2 / (4 * P') := by gcongr
    have h3 : M ^ 2 / (2 * P') ≤ M ^ 2 / (2 * P₁) := by gcongr
    have h4 : (y ^ 2 / 2 - M ^ 2) / (2 * P') = y ^ 2 / (4 * P') - M ^ 2 / (2 * P') := by ring
    have h5 : -(1 / (4 * P₂)) * y ^ 2 = -(y ^ 2 / (4 * P₂)) := by ring
    linarith
  calc (√(2 * π * P'))⁻¹ * exp (-((y - m') ^ 2 / (2 * P')))
      ≤ (√(2 * π * P₁))⁻¹ * exp (M ^ 2 / (2 * P₁) + -(1 / (4 * P₂)) * y ^ 2) :=
        mul_le_mul hinv (exp_le_exp.mpr hexp_le) (exp_pos _).le (by positivity)
    _ = (√(2 * π * P₁))⁻¹ * exp (M ^ 2 / (2 * P₁)) * exp (-(1 / (4 * P₂)) * y ^ 2) := by
        rw [exp_add]; ring

private lemma integrable_abs_rpow_mul_exp_neg_mul_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    Integrable (fun y : ℝ ↦ |y| ^ a * exp (-b * y ^ 2)) volume := by
  let n : ℕ := ⌈a⌉₊
  have han : a ≤ (n : ℝ) := Nat.le_ceil a
  have h1 : Integrable (fun y : ℝ ↦ exp (-b * y ^ 2)) volume := integrable_exp_neg_mul_sq hb
  have h2 : Integrable (fun y : ℝ ↦ |y| ^ n * exp (-b * y ^ 2)) volume := by
    let p : Polynomial ℝ := Polynomial.X ^ n
    let w : ℝ≥0 := ⟨(2 * b)⁻¹, by positivity⟩
    have hw_coe : (w : ℝ) = (2 * b)⁻¹ := rfl
    have hw_ne : w ≠ 0 := fun h0 ↦ by
      have hne : (2 * b)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
      exact hne (hw_coe.symm.trans (congrArg NNReal.toReal h0))
    have hp := TauCeti.integrable_eval_mul_gaussianEnvelope 0 p hw_ne
    have hp' : Integrable (fun y : ℝ ↦ y ^ n * exp (-b * y ^ 2)) volume := by
      refine hp.congr (ae_of_all _ fun y ↦ ?_)
      simp only [p, Polynomial.eval_pow, Polynomial.eval_X, sub_zero, hw_coe]
      congr 2; field_simp [hb.ne']
    exact hp'.norm.congr (ae_of_all _ fun y ↦ by
      dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (exp_pos _)])
  refine (h1.add h2).mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rpow_nonneg (abs_nonneg y) a) (exp_pos _).le)]
  have hle : |y| ^ a ≤ 1 + |y| ^ n := by
    simpa only [rpow_natCast] using rpow_le_one_add_rpow (abs_nonneg y) ha han
  calc |y| ^ a * exp (-b * y ^ 2) ≤ (1 + |y| ^ n) * exp (-b * y ^ 2) :=
        mul_le_mul_of_nonneg_right hle (exp_pos _).le
    _ = exp (-b * y ^ 2) + |y| ^ n * exp (-b * y ^ 2) := by ring

private lemma integrable_poly_mul_exp_neg_mul_sq {c q b : ℝ} (hq : 0 ≤ q) (hb : 0 < b) :
    Integrable (fun y : ℝ ↦ c * (1 + |y| ^ q) * exp (-b * y ^ 2)) volume := by
  have h0 := integrable_exp_neg_mul_sq hb
  have hq' := integrable_abs_rpow_mul_exp_neg_mul_sq hq hb
  refine ((h0.add hq').const_mul c).congr (ae_of_all _ fun y ↦ ?_)
  dsimp only [Pi.add_apply]; ring

private lemma integrable_quad_poly_mul_exp_neg_mul_sq {c A B q b : ℝ} (hq : 0 ≤ q) (hb : 0 < b) :
    Integrable (fun y : ℝ ↦
      c * (A * (1 + |y| ^ q) + B * (2 * |y| ^ (2 : ℝ) + |y| ^ (2 + q))) * exp (-b * y ^ 2))
      volume := by
  have h1 := integrable_poly_mul_exp_neg_mul_sq (c := c * A) hq hb
  have h2 := (integrable_abs_rpow_mul_exp_neg_mul_sq zero_le_two hb).const_mul (c * B * 2)
  have h3 := (integrable_abs_rpow_mul_exp_neg_mul_sq (add_nonneg zero_le_two hq) hb).const_mul
    (c * B)
  refine ((h1.add h2).add h3).congr (ae_of_all _ fun y ↦ ?_)
  dsimp only [Pi.add_apply]; ring

private lemma integrable_mul_gaussKern_of_polyGrowth {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hg : HasPolyGrowth φ) {P : ℝ} (hP : 0 < P) (m : ℝ) :
    Integrable (fun y ↦ φ y * gaussKern m P y) volume := by
  obtain ⟨c, _, q, hq, hbd⟩ := hg
  have hdom := integrable_poly_mul_exp_neg_mul_sq (c := c * ((√(2 * π * P))⁻¹ *
    exp (|m| ^ 2 / (2 * P)))) hq (by positivity : (0 : ℝ) < 1 / (4 * P))
  refine hdom.mono' (hφ.mul (continuous_gaussKern m P)).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussKern_nonneg m P y)]
  have hkern := gaussKern_le_envelope hP le_rfl (le_refl |m|) le_rfl le_rfl y
  calc |φ y| * gaussKern m P y
      ≤ (c * (1 + |y| ^ q)) * ((√(2 * π * P))⁻¹ * exp (|m| ^ 2 / (2 * P)) *
          exp (-(1 / (4 * P)) * y ^ 2)) :=
        mul_le_mul (hbd y) hkern (gaussKern_nonneg m P y) (by positivity)
    _ = c * ((√(2 * π * P))⁻¹ * exp (|m| ^ 2 / (2 * P))) * (1 + |y| ^ q) *
          exp (-(1 / (4 * P)) * y ^ 2) := by ring

private lemma integral_weight_mul_gaussKern_eq {P : ℝ} (hP : 0 < P) (m : ℝ)
    {φ ψ : ℝ → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ) :
    ∫ y, φ y * (ψ y * gaussKern m P y) =
      ∫ z, ψ (m + √P * z) * φ (m + √P * z) ∂gaussianReal 0 1 := by
  have hv : (⟨P, hP.le⟩ : ℝ≥0) ≠ 0 := fun h0 ↦ hP.ne' (congrArg (fun v : ℝ≥0 ↦ (v : ℝ)) h0)
  have hmap : (gaussianReal 0 1).map (fun z : ℝ ↦ m + √P * z) = gaussianReal m ⟨P, hP.le⟩ := by
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
    simp only [mul_zero, add_zero, mul_one]
    congr 1; apply NNReal.coe_injective; exact Real.sq_sqrt hP.le
  calc ∫ y, φ y * (ψ y * gaussKern m P y)
      = ∫ y, gaussianPDFReal m ⟨P, hP.le⟩ y • (ψ y * φ y) := by
        congr 1; ext y; rw [gaussKern_eq_gaussianPDFReal hP, smul_eq_mul]; ring
    _ = ∫ y, ψ y * φ y ∂gaussianReal m ⟨P, hP.le⟩ :=
        (integral_gaussianReal_eq_integral_smul hv).symm
    _ = ∫ z, ψ (m + √P * z) * φ (m + √P * z) ∂gaussianReal 0 1 := by
        rw [← hmap, integral_map (f := fun y ↦ ψ y * φ y) (by fun_prop)
          (Continuous.mul hψ hφ).aestronglyMeasurable]

private lemma integral_sub_div_mul_gaussianPDFReal_eq {P : ℝ} (hP : 0 < P) (m : ℝ)
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∫ y, φ y * (((y - m) / P) * gaussKern m P y) =
      (√P)⁻¹ * ∫ z, z * φ (m + √P * z) ∂gaussianReal 0 1 := by
  rw [integral_weight_mul_gaussKern_eq hP m hφ (by fun_prop), ← integral_const_mul]
  congr 1; ext z
  rw [add_sub_cancel_left]
  have hsqne : √P ≠ 0 := (Real.sqrt_pos.mpr hP).ne'
  have hsq : √P ^ 2 = P := Real.sq_sqrt hP.le
  field_simp [hsqne, hP.ne']; rw [hsq]; ring

private lemma integral_sq_sub_inv_mul_gaussianPDFReal_eq {P : ℝ} (hP : 0 < P) (m : ℝ)
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∫ y, φ y * (((y - m) ^ 2 / P ^ 2 - P⁻¹) * gaussKern m P y) =
      P⁻¹ * ∫ z, (z ^ 2 - 1) * φ (m + √P * z) ∂gaussianReal 0 1 := by
  rw [integral_weight_mul_gaussKern_eq hP m hφ (by fun_prop), ← integral_const_mul]
  congr 1; ext z
  rw [add_sub_cancel_left, mul_pow, Real.sq_sqrt hP.le]; field_simp [hP.ne']

private lemma quad_factor_bound {P₁ P' M m' y : ℝ} (hP₁ : 0 < P₁) (hP' : P₁ ≤ P')
    (hm' : |m'| ≤ M) :
    |(y - m') ^ 2 / P' ^ 2 - P'⁻¹| ≤
      (2 * M ^ 2 / P₁ ^ 2 + P₁⁻¹) + (2 / P₁ ^ 2) * |y| ^ (2 : ℝ) := by
  have hP'pos : 0 < P' := lt_of_lt_of_le hP₁ hP'
  have hsq : (y - m') ^ 2 ≤ 2 * y ^ 2 + 2 * M ^ 2 := by
    have hm2 : m' ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs m']
      exact sq_le_sq' (by linarith [abs_nonneg m']) hm'
    nlinarith [sq_nonneg (y + m')]
  rw [rpow_two, sq_abs]
  have h1 : |(y - m') ^ 2 / P' ^ 2 - P'⁻¹| ≤ (y - m') ^ 2 / P' ^ 2 + P'⁻¹ := by
    calc |(y - m') ^ 2 / P' ^ 2 - P'⁻¹|
        ≤ |(y - m') ^ 2 / P' ^ 2| + |P'⁻¹| := abs_sub _ _
      _ = (y - m') ^ 2 / P' ^ 2 + P'⁻¹ := by
          rw [abs_of_nonneg (by positivity), abs_of_pos (inv_pos.mpr hP'pos)]
  have h2 : (y - m') ^ 2 / P' ^ 2 ≤ (2 * y ^ 2 + 2 * M ^ 2) / P₁ ^ 2 := by
    calc (y - m') ^ 2 / P' ^ 2 ≤ (2 * y ^ 2 + 2 * M ^ 2) / P' ^ 2 := by gcongr
      _ ≤ (2 * y ^ 2 + 2 * M ^ 2) / P₁ ^ 2 := by gcongr
  have h3 : P'⁻¹ ≤ P₁⁻¹ := inv_anti₀ hP₁ hP'
  have h4 : (2 * y ^ 2 + 2 * M ^ 2) / P₁ ^ 2 = 2 / P₁ ^ 2 * y ^ 2 + 2 * M ^ 2 / P₁ ^ 2 := by ring
  linarith

private lemma poly_mul_quad_le {c Cenv A B q y : ℝ} (hc : 0 ≤ c) (hCenv : 0 ≤ Cenv) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hq : 0 ≤ q) {v : ℝ} (hv : |v| ≤ c * (1 + |y| ^ q))
    {w k : ℝ} (hw : |w| ≤ A + B * |y| ^ (2 : ℝ)) (hk0 : 0 ≤ k)
    {b : ℝ} (hk : k ≤ Cenv * exp (-b * y ^ 2)) :
    |v * (w * k)| ≤
      c * Cenv * (A * (1 + |y| ^ q) + B * (2 * |y| ^ (2 : ℝ) + |y| ^ (2 + q))) *
        exp (-b * y ^ 2) := by
  rw [abs_mul, abs_mul, abs_of_nonneg hk0]
  have hprod := abs_rpow_mul_abs_rpow_le (x := y) zero_le_two hq
  calc |v| * (|w| * k)
      ≤ (c * (1 + |y| ^ q)) * ((A + B * |y| ^ (2 : ℝ)) * (Cenv * exp (-b * y ^ 2))) :=
        mul_le_mul hv (mul_le_mul hw hk hk0 (by positivity))
          (mul_nonneg (abs_nonneg w) hk0) (by positivity)
    _ = c * Cenv * ((A + B * |y| ^ (2 : ℝ)) * (1 + |y| ^ q)) * exp (-b * y ^ 2) := by ring
    _ ≤ c * Cenv * (A * (1 + |y| ^ q) + B * (2 * |y| ^ (2 : ℝ) + |y| ^ (2 + q))) *
          exp (-b * y ^ 2) := by
        gcongr
        have hexp : (A + B * |y| ^ (2 : ℝ)) * (1 + |y| ^ q) =
            A * (1 + |y| ^ q) + B * (|y| ^ (2 : ℝ) + |y| ^ (2 : ℝ) * |y| ^ q) := by ring
        rw [hexp]; nlinarith [hprod]

private lemma lin_factor_mul_le {c Cenv P M q y : ℝ} (hc : 0 ≤ c) (hCenv : 0 ≤ Cenv)
    (hP : 0 < P) (hq : 0 ≤ q) {v m' : ℝ} (hv : |v| ≤ c * (1 + |y| ^ q)) (hm' : |m'| ≤ M)
    (hkern : gaussKern m' P y ≤ Cenv * exp (-(1 / (4 * P)) * y ^ 2)) :
    |v * (((y - m') / P) * gaussKern m' P y)| ≤
      (c * Cenv / P) * (M * (1 + |y| ^ q) + (2 * |y| ^ (1 : ℝ) + |y| ^ (1 + q))) *
        exp (-(1 / (4 * P)) * y ^ 2) := by
  have hM0 : 0 ≤ M := (abs_nonneg m').trans hm'
  have hsub : |y - m'| ≤ |y| + M := (abs_sub y m').trans (by linarith)
  have hprod := abs_rpow_mul_abs_rpow_le (x := y) zero_le_one hq
  have hnn_k : 0 ≤ gaussKern m' P y := gaussKern_nonneg m' P y
  rw [abs_mul, abs_mul, abs_div, abs_of_pos hP, abs_of_nonneg hnn_k]
  calc |v| * (|y - m'| / P * gaussKern m' P y)
      ≤ (c * (1 + |y| ^ q)) * (((|y| + M) / P) * (Cenv * exp (-(1 / (4 * P)) * y ^ 2))) :=
        mul_le_mul hv
          (mul_le_mul (div_le_div_of_nonneg_right hsub hP.le) hkern hnn_k (by positivity))
          (mul_nonneg (div_nonneg (abs_nonneg _) hP.le) hnn_k) (by positivity)
    _ = (c * Cenv / P) * ((|y| + M) * (1 + |y| ^ q)) * exp (-(1 / (4 * P)) * y ^ 2) := by ring
    _ ≤ (c * Cenv / P) * (M * (1 + |y| ^ q) + (2 * |y| ^ (1 : ℝ) + |y| ^ (1 + q))) *
          exp (-(1 / (4 * P)) * y ^ 2) := by
        gcongr
        have hy1 : |y| = |y| ^ (1 : ℝ) := (rpow_one |y|).symm
        have h2 : (|y| + M) * (1 + |y| ^ q) =
            M * (1 + |y| ^ q) + |y| ^ (1 : ℝ) + |y| ^ (1 : ℝ) * |y| ^ q := by rw [← hy1]; ring
        rw [h2]; linarith

private lemma integrable_lin_poly_mul_exp_neg_mul_sq {a M q b : ℝ} (hq : 0 ≤ q) (hb : 0 < b) :
    Integrable (fun y : ℝ ↦
      a * (M * (1 + |y| ^ q) + (2 * |y| ^ (1 : ℝ) + |y| ^ (1 + q))) * exp (-b * y ^ 2))
      volume := by
  have h1 := integrable_poly_mul_exp_neg_mul_sq (c := a * M) hq hb
  have h2 := (integrable_abs_rpow_mul_exp_neg_mul_sq zero_le_one hb).const_mul (a * 2)
  have h3 := (integrable_abs_rpow_mul_exp_neg_mul_sq (add_nonneg zero_le_one hq) hb).const_mul a
  refine ((h1.add h2).add h3).congr (ae_of_all _ fun y ↦ ?_)
  dsimp only [Pi.add_apply]; ring

/-- First spatial derivative of `m' ↦ gaussianConv φ m' P` (`P > 0`) for continuous `φ` of
polynomial growth: `∂_m u(m, P) = (√P)⁻¹ * E[Z * φ(m + √P * Z)]`. -/
theorem hasDerivAt_gaussianConv_mean {φ : ℝ → ℝ} (hφ : Continuous φ) (hg : HasPolyGrowth φ)
    {P : ℝ} (hP : 0 < P) (m : ℝ) :
    HasDerivAt (fun m' ↦ gaussianConv φ m' P)
      ((√P)⁻¹ * ∫ z, z * φ (m + √P * z) ∂gaussianReal 0 1) m := by
  have heq : (fun m' ↦ gaussianConv φ m' P) = fun m' ↦ ∫ y, φ y * gaussKern m' P y := by
    ext m'; rw [gaussianConv_eq_integral_gaussianPDFReal hP φ m' hφ]
    congr 1; ext y; rw [gaussKern_eq_gaussianPDFReal hP]
  rw [heq, ← integral_sub_div_mul_gaussianPDFReal_eq hP m hφ]
  obtain ⟨c, hc, q, hq, hbd⟩ := hg
  let M : ℝ := |m| + 1
  let Cenv : ℝ := (√(2 * π * P))⁻¹ * exp (M ^ 2 / (2 * P))
  have hmeasF : ∀ m' : ℝ, AEStronglyMeasurable (fun y ↦ φ y * gaussKern m' P y) volume := fun m' ↦
    (hφ.mul (continuous_gaussKern m' P)).aestronglyMeasurable
  have hmeasF' : AEStronglyMeasurable
      (fun y ↦ φ y * (((y - m) / P) * gaussKern m P y)) volume :=
    (hφ.mul (((continuous_id.sub continuous_const).div_const P).mul
      (continuous_gaussKern m P))).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball m 1) (Metric.ball_mem_nhds m one_pos) (Eventually.of_forall hmeasF)
    (integrable_mul_gaussKern_of_polyGrowth hφ ⟨c, hc, q, hq, hbd⟩ hP m) hmeasF'
    (ae_of_all _ fun y m' hm' ↦ ?_)
    (integrable_lin_poly_mul_exp_neg_mul_sq (a := c * Cenv / P) (M := M) hq
      (by positivity : (0 : ℝ) < 1 / (4 * P)))
    (ae_of_all _ fun y m' _ ↦ (hasDerivAt_gaussKern_mean hP m' y).const_mul (φ y))).2
  rw [Real.norm_eq_abs]
  have hm'M : |m'| ≤ M := by
    rw [Metric.mem_ball, Real.dist_eq] at hm'
    have htri : |m'| ≤ |m' - m| + |m| := by simpa [sub_add_cancel] using abs_add_le (m' - m) m
    dsimp only [M]; linarith
  exact lin_factor_mul_le hc.le (by positivity) hP hq (hbd y) hm'M
    (gaussKern_le_envelope hP le_rfl hm'M le_rfl le_rfl y)

/-- Explicit formula for `deriv (fun m' ↦ gaussianConv φ m' P) m` (`P > 0`). -/
theorem deriv_gaussianConv_mean {φ : ℝ → ℝ} (hφ : Continuous φ) (hg : HasPolyGrowth φ)
    {P : ℝ} (hP : 0 < P) (m : ℝ) :
    deriv (fun m' ↦ gaussianConv φ m' P) m =
      (√P)⁻¹ * ∫ z, z * φ (m + √P * z) ∂gaussianReal 0 1 :=
  (hasDerivAt_gaussianConv_mean hφ hg hP m).deriv

/-- Second spatial derivative of `m' ↦ gaussianConv φ m' P` (`P > 0`) for continuous `φ` of
polynomial growth: `∂_{mm} u(m, P) = P⁻¹ * E[(Z² - 1) * φ(m + √P * Z)]`. -/
theorem hasDerivAt_deriv_gaussianConv_mean {φ : ℝ → ℝ} (hφ : Continuous φ) (hg : HasPolyGrowth φ)
    {P : ℝ} (hP : 0 < P) (m : ℝ) :
    HasDerivAt (fun m' ↦ deriv (fun u ↦ gaussianConv φ u P) m')
      (P⁻¹ * ∫ z, (z ^ 2 - 1) * φ (m + √P * z) ∂gaussianReal 0 1) m := by
  have heq : (fun m' ↦ deriv (fun u ↦ gaussianConv φ u P) m') =
      fun m' ↦ ∫ y, φ y * (((y - m') / P) * gaussKern m' P y) := by
    ext m'
    rw [deriv_gaussianConv_mean hφ hg hP m', integral_sub_div_mul_gaussianPDFReal_eq hP m' hφ]
  rw [heq, ← integral_sq_sub_inv_mul_gaussianPDFReal_eq hP m hφ]
  obtain ⟨c, hc, q, hq, hbd⟩ := hg
  let M : ℝ := |m| + 1
  let Cenv : ℝ := (√(2 * π * P))⁻¹ * exp (M ^ 2 / (2 * P))
  let A : ℝ := 2 * M ^ 2 / P ^ 2 + P⁻¹
  let B : ℝ := 2 / P ^ 2
  have hmeasF : ∀ m' : ℝ,
      AEStronglyMeasurable (fun y ↦ φ y * (((y - m') / P) * gaussKern m' P y)) volume := fun m' ↦
    (hφ.mul (((continuous_id.sub continuous_const).div_const P).mul
      (continuous_gaussKern m' P))).aestronglyMeasurable
  have hmeasF' : AEStronglyMeasurable
      (fun y ↦ φ y * (((y - m) ^ 2 / P ^ 2 - P⁻¹) * gaussKern m P y)) volume :=
    (hφ.mul (((((continuous_id.sub continuous_const).pow 2).div_const (P ^ 2)).sub
      continuous_const).mul (continuous_gaussKern m P))).aestronglyMeasurable
  have hmM : |m| ≤ M := by dsimp only [M]; linarith
  have hF_int : Integrable (fun y ↦ φ y * (((y - m) / P) * gaussKern m P y)) volume :=
    (integrable_lin_poly_mul_exp_neg_mul_sq (a := c * Cenv / P) (M := M) hq
      (by positivity : (0 : ℝ) < 1 / (4 * P))).mono' (hmeasF m) (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs]
      exact lin_factor_mul_le hc.le (by positivity) hP hq (hbd y) hmM
        (gaussKern_le_envelope hP le_rfl hmM le_rfl le_rfl y))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball m 1) (Metric.ball_mem_nhds m one_pos)
    (Eventually.of_forall hmeasF) hF_int hmeasF' (ae_of_all _ fun y m' hm' ↦ ?_)
    (integrable_quad_poly_mul_exp_neg_mul_sq (c := c * Cenv) (A := A) (B := B) hq
      (by positivity : (0 : ℝ) < 1 / (4 * P)))
    (ae_of_all _ fun y m' _ ↦ (hasDerivAt_gaussKern_mean_deriv hP m' y).const_mul (φ y))).2
  have hm'M : |m'| ≤ M := by
    rw [Metric.mem_ball, Real.dist_eq] at hm'
    have htri : |m'| ≤ |m' - m| + |m| := by simpa [sub_add_cancel] using abs_add_le (m' - m) m
    dsimp only [M]; linarith
  rw [Real.norm_eq_abs]
  exact poly_mul_quad_le hc.le (by positivity) (by positivity) (by positivity) hq (hbd y)
    (quad_factor_bound hP le_rfl hm'M) (gaussKern_nonneg m' P y)
    (gaussKern_le_envelope hP le_rfl hm'M le_rfl le_rfl y)

/-- Explicit formula for `iteratedDeriv 2 (fun m' ↦ gaussianConv φ m' P) m` (`P > 0`). -/
theorem iteratedDeriv_two_gaussianConv_mean {φ : ℝ → ℝ} (hφ : Continuous φ) (hg : HasPolyGrowth φ)
    {P : ℝ} (hP : 0 < P) (m : ℝ) :
    iteratedDeriv 2 (fun m' ↦ gaussianConv φ m' P) m =
      P⁻¹ * ∫ z, (z ^ 2 - 1) * φ (m + √P * z) ∂gaussianReal 0 1 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_gaussianConv_mean hφ hg hP m).deriv

/-- Variance derivative and **probabilists' heat equation** for `gaussianConv`:
`∂_P u(m, P) = (1 / 2) * ∂_{mm} u(m, P)` for `P > 0`. -/
theorem hasDerivAt_gaussianConv_var {φ : ℝ → ℝ} (hφ : Continuous φ) (hg : HasPolyGrowth φ)
    {P : ℝ} (hP : 0 < P) (m : ℝ) :
    HasDerivAt (fun P' ↦ gaussianConv φ m P')
      ((1 / 2) * iteratedDeriv 2 (fun u ↦ gaussianConv φ u P) m) P := by
  have hP1 : 0 < P / 2 := half_pos hP
  have hP2 : P / 2 ≤ 3 * P / 2 := by linarith
  have hs : Ioo (P / 2) (3 * P / 2) ∈ 𝓝 P := Ioo_mem_nhds (by linarith) (by linarith)
  have heq : (fun P' ↦ gaussianConv φ m P') =ᶠ[𝓝 P] fun P' ↦ ∫ y, φ y * gaussKern m P' y := by
    filter_upwards [hs] with P' hP'
    have hP'pos : 0 < P' := lt_trans hP1 hP'.1
    rw [gaussianConv_eq_integral_gaussianPDFReal hP'pos φ m hφ]
    congr 1; ext y; rw [gaussKern_eq_gaussianPDFReal hP'pos]
  rw [iteratedDeriv_two_gaussianConv_mean hφ hg hP m,
    ← integral_sq_sub_inv_mul_gaussianPDFReal_eq hP m hφ, ← integral_const_mul]
  have hderiv_eq : (∫ y, (1 / 2) * (φ y * (((y - m) ^ 2 / P ^ 2 - P⁻¹) * gaussKern m P y))) =
      ∫ y, φ y * ((1 / 2) * ((y - m) ^ 2 / P ^ 2 - P⁻¹) * gaussKern m P y) := by
    congr 1; ext y; ring
  rw [hderiv_eq]
  obtain ⟨c, hc, q, hq, hbd⟩ := hg
  let P₁ : ℝ := P / 2
  let P₂ : ℝ := 3 * P / 2
  let M : ℝ := |m|
  let Cenv : ℝ := (√(2 * π * P₁))⁻¹ * exp (M ^ 2 / (2 * P₁))
  let A : ℝ := (1 / 2) * (2 * M ^ 2 / P₁ ^ 2 + P₁⁻¹)
  let B : ℝ := (1 / 2) * (2 / P₁ ^ 2)
  have hP₂pos : 0 < P₂ := by positivity
  have hmeasF : ∀ P' : ℝ, AEStronglyMeasurable (fun y ↦ φ y * gaussKern m P' y) volume := fun P' ↦
    (hφ.mul (continuous_gaussKern m P')).aestronglyMeasurable
  have hmeasF' : AEStronglyMeasurable
      (fun y ↦ φ y * ((1 / 2) * ((y - m) ^ 2 / P ^ 2 - P⁻¹) * gaussKern m P y)) volume :=
    (hφ.mul ((continuous_const.mul ((((continuous_id.sub continuous_const).pow 2).div_const
      (P ^ 2)).sub continuous_const)).mul (continuous_gaussKern m P))).aestronglyMeasurable
  have hder : HasDerivAt (fun P' ↦ ∫ y, φ y * gaussKern m P' y)
      (∫ y, φ y * ((1 / 2) * ((y - m) ^ 2 / P ^ 2 - P⁻¹) * gaussKern m P y)) P := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
      (Eventually.of_forall hmeasF)
      (integrable_mul_gaussKern_of_polyGrowth hφ ⟨c, hc, q, hq, hbd⟩ hP m) hmeasF'
      (ae_of_all _ fun y P' hP' ↦ ?_)
      (integrable_quad_poly_mul_exp_neg_mul_sq (c := c * Cenv) (A := A) (B := B) hq
        (by positivity : (0 : ℝ) < 1 / (4 * P₂)))
      (ae_of_all _ fun y P' hP' ↦
        (hasDerivAt_gaussKern_var (lt_trans hP1 hP'.1) m y).const_mul (φ y))).2
    have hqbd : |(1 / 2) * ((y - m) ^ 2 / P' ^ 2 - P'⁻¹)| ≤ A + B * |y| ^ (2 : ℝ) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hqb := quad_factor_bound hP1 hP'.1.le (le_refl M) (y := y)
      dsimp only [A, B]; linarith
    rw [Real.norm_eq_abs, show φ y * ((1 / 2) * ((y - m) ^ 2 / P' ^ 2 - P'⁻¹) * gaussKern m P' y) =
      φ y * (((1 / 2) * ((y - m) ^ 2 / P' ^ 2 - P'⁻¹)) * gaussKern m P' y) by ring]
    exact poly_mul_quad_le hc.le (by positivity) (by positivity) (by positivity) hq (hbd y) hqbd
      (gaussKern_nonneg m P' y) (gaussKern_le_envelope hP1 hP2 (le_refl M) hP'.1.le hP'.2.le y)
  exact hder.congr_of_eventuallyEq heq

/-- Explicit variance derivative of `gaussianConv`:
`∂_P u(m, P) = (1 / 2) * ∂_{mm} u(m, P)` for `P > 0`. -/
theorem deriv_gaussianConv_var {φ : ℝ → ℝ} (hφ : Continuous φ) (hg : HasPolyGrowth φ)
    {P : ℝ} (hP : 0 < P) (m : ℝ) :
    deriv (fun P' ↦ gaussianConv φ m P') P =
      (1 / 2) * iteratedDeriv 2 (fun u ↦ gaussianConv φ u P) m :=
  (hasDerivAt_gaussianConv_var hφ hg hP m).deriv

end DerivativesAndHeat

/-! ### Joint continuity on `ℝ × (0, ∞)` -/

section JointContinuity

private lemma continuous_integral_weight_mul_comp_affine {φ w : ℝ → ℝ}
    (hφ : Continuous φ) (hg : HasPolyGrowth φ) (hw : Continuous w) (hgw : HasPolyGrowth w) :
    Continuous (fun p : ℝ × ℝ ↦ ∫ z, w z * φ (p.1 + √p.2 * z) ∂gaussianReal 0 1) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨m₀, P₀⟩
  obtain ⟨c, hc, q, hq, hbd⟩ := hg
  obtain ⟨cw, hcw, qw, hqw, hbdw⟩ := hgw
  let M : ℝ := |m₀| + 1
  let S : ℝ := √(|P₀| + 1)
  have hM : 0 ≤ M := by positivity
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  let C0 : ℝ := c * (1 + (2 : ℝ) ^ q * M ^ q)
  let C1 : ℝ := c * (2 : ℝ) ^ q * S ^ q
  let bound : ℝ → ℝ := fun z ↦ cw * (1 + |z| ^ qw) * (C0 + C1 * |z| ^ q)
  have hbound_int : Integrable bound (gaussianReal 0 1) := by
    have h0 := integrable_const (cw * C0) (μ := gaussianReal 0 1)
    have h1 := (PaperLib.GaussianConvolution.integrable_abs_rpow_gaussianReal 0 1 hq).const_mul
      (cw * C1)
    have h2 := (PaperLib.GaussianConvolution.integrable_abs_rpow_gaussianReal 0 1 hqw).const_mul
      (cw * C0)
    have h3 := (PaperLib.GaussianConvolution.integrable_abs_rpow_gaussianReal 0 1
      (add_nonneg hqw hq)).const_mul (cw * C1)
    have h4 := (PaperLib.GaussianConvolution.integrable_abs_rpow_gaussianReal 0 1 hqw).const_mul
      (cw * C1)
    refine ((((h0.add h1).add h2).add h3).add h4).mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [bound, C0, C1]; positivity)]
    dsimp only [bound, Pi.add_apply]
    have hprod := abs_rpow_mul_abs_rpow_le (x := z) hqw hq
    have hexp : cw * (1 + |z| ^ qw) * (C0 + C1 * |z| ^ q) =
        cw * C0 + cw * C1 * |z| ^ q + cw * C0 * |z| ^ qw + cw * C1 * (|z| ^ qw * |z| ^ q) := by
      ring
    rw [hexp]
    have hcwC1 : 0 ≤ cw * C1 := by dsimp only [C1]; positivity
    nlinarith [hprod]
  let U : Set (ℝ × ℝ) := Metric.ball m₀ 1 ×ˢ Metric.ball P₀ 1
  have hU : U ∈ 𝓝 (m₀, P₀) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Metric.ball_mem_nhds m₀ one_pos) (Metric.ball_mem_nhds P₀ one_pos)
  refine continuousAt_of_dominated (bound := bound)
    (Eventually.of_forall fun p ↦ by fun_prop) ?_ hbound_int (ae_of_all _ fun z ↦ by fun_prop)
  filter_upwards [hU] with p hp
  refine ae_of_all _ fun z ↦ ?_
  have hm : |p.1| ≤ M := by
    have h1 : |p.1 - m₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hp.1
    have htri : |p.1| ≤ |p.1 - m₀| + |m₀| := by
      simpa [sub_add_cancel] using abs_add_le (p.1 - m₀) m₀
    dsimp only [M]; linarith
  have hP : |√p.2| ≤ S := by
    have h1 : |p.2 - P₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hp.2
    have hp2 : p.2 ≤ |P₀| + 1 := by linarith [(abs_lt.mp h1).2, le_abs_self P₀]
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt hp2
  rw [Real.norm_eq_abs, abs_mul]
  have hab := abs_add_mul_rpow_le (m := p.1) (s := √p.2) (z := z) hq
  have hφbd : |φ (p.1 + √p.2 * z)| ≤ C0 + C1 * |z| ^ q := by
    calc |φ (p.1 + √p.2 * z)|
        ≤ c * (1 + |p.1 + √p.2 * z| ^ q) := hbd _
      _ ≤ c * (1 + (2 : ℝ) ^ q * (|p.1| ^ q + |√p.2| ^ q * |z| ^ q)) := by gcongr
      _ ≤ c * (1 + (2 : ℝ) ^ q * (M ^ q + S ^ q * |z| ^ q)) := by gcongr
      _ = C0 + C1 * |z| ^ q := by dsimp only [C0, C1]; ring
  exact mul_le_mul (hbdw z) hφbd (abs_nonneg _) (by positivity)

/-- Joint continuity of `(m, P) ↦ gaussianConv φ m P` on `ℝ × (0, ∞)`. -/
theorem continuousOn_gaussianConv {φ : ℝ → ℝ} (hφ : Continuous φ) (hg : HasPolyGrowth φ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ gaussianConv φ p.1 p.2) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
  have h := continuous_integral_weight_mul_comp_affine hφ hg continuous_const
    (hasPolyGrowth_const 1)
  exact (h.congr fun p ↦ by simp [gaussianConv]).continuousOn

/-- Joint continuity of `(m, P) ↦ ∂_m gaussianConv φ m P` on `ℝ × (0, ∞)`. -/
theorem continuousOn_deriv_gaussianConv_mean {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hg : HasPolyGrowth φ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun u ↦ gaussianConv φ u p.2) p.1)
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
  have h1 : Continuous (fun p : ℝ × ℝ ↦ ∫ z, z * φ (p.1 + √p.2 * z) ∂gaussianReal 0 1) :=
    continuous_integral_weight_mul_comp_affine hφ hg continuous_id
      (by simpa only [pow_one] using hasPolyGrowth_pow 1)
  have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ (√p.2)⁻¹) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
    ContinuousOn.inv₀ (continuous_sqrt.comp continuous_snd).continuousOn
      fun _ hp ↦ (Real.sqrt_pos.mpr hp.2).ne'
  refine (h2.mul h1.continuousOn).congr fun p hp ↦ ?_
  exact deriv_gaussianConv_mean hφ hg hp.2 p.1

/-- Joint continuity of `(m, P) ↦ ∂_{mm} gaussianConv φ m P` on `ℝ × (0, ∞)`. -/
theorem continuousOn_iteratedDeriv_two_gaussianConv_mean {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hg : HasPolyGrowth φ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (fun u ↦ gaussianConv φ u p.2) p.1)
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
  have h1 : Continuous (fun p : ℝ × ℝ ↦
      ∫ z, (z ^ 2 - 1) * φ (p.1 + √p.2 * z) ∂gaussianReal 0 1) :=
    continuous_integral_weight_mul_comp_affine hφ hg (by fun_prop)
      ((hasPolyGrowth_pow 2).sub (hasPolyGrowth_const 1))
  have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ p.2⁻¹) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
    ContinuousOn.inv₀ continuous_snd.continuousOn fun _ hp ↦ hp.2.ne'
  refine (h2.mul h1.continuousOn).congr fun p hp ↦ ?_
  exact iteratedDeriv_two_gaussianConv_mean hφ hg hp.2 p.1

/-- Joint continuity of `(m, P) ↦ ∂_P gaussianConv φ m P` on `ℝ × (0, ∞)`. -/
theorem continuousOn_deriv_gaussianConv_var {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hg : HasPolyGrowth φ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun P' ↦ gaussianConv φ p.1 P') p.2)
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
  have h := (continuousOn_const (c := (1 / 2 : ℝ))).mul
    (continuousOn_iteratedDeriv_two_gaussianConv_mean hφ hg)
  refine h.congr fun p hp ↦ ?_
  exact deriv_gaussianConv_var hφ hg hp.2 p.1

end JointContinuity

/-! ### Uniform polynomial growth bounds on strips -/

section UniformPolyBounds

private lemma exists_polyBound_weighted_Icc {φ w : ℝ → ℝ} (hφ : Continuous φ) (hg : HasPolyGrowth φ)
    (hw : Continuous w) (hgw : HasPolyGrowth w) {Pbar : ℝ} (hPbar : 0 ≤ Pbar) :
    ∃ c > 0, ∃ q : ℝ, 0 ≤ q ∧ ∀ m : ℝ, ∀ P ∈ Set.Icc 0 Pbar,
      |∫ z, w z * φ (m + √P * z) ∂gaussianReal 0 1| ≤ c * (1 + |m| ^ q) := by
  have hM0_int : Integrable (fun z : ℝ ↦ |w z|) (gaussianReal 0 1) := by
    simpa [rpow_zero] using hgw.integrable_abs_rpow_mul_comp_affine_gaussianReal hw le_rfl 0 1
  obtain ⟨cφ, hcφ, q, hq, hbdφ⟩ := hg
  have hMq_int : Integrable (fun z : ℝ ↦ |w z| * |z| ^ q) (gaussianReal 0 1) := by
    refine (hgw.integrable_abs_rpow_mul_comp_affine_gaussianReal hw hq 0 1).congr
      (ae_of_all _ fun z ↦ ?_)
    simp [mul_comm]
  let M0 : ℝ := ∫ z, |w z| ∂gaussianReal 0 1
  let Mq : ℝ := ∫ z, |w z| * |z| ^ q ∂gaussianReal 0 1
  have hM0_nn : 0 ≤ M0 := integral_nonneg fun _ ↦ abs_nonneg _
  have hMq_nn : 0 ≤ Mq :=
    integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (rpow_nonneg (abs_nonneg _) _)
  let C : ℝ := cφ * (1 + (2 : ℝ) ^ q) * (M0 + (√Pbar) ^ q * Mq + Pbar + 1)
  refine ⟨C, by positivity, q, hq, fun m P hP ↦ ?_⟩
  have hPsq : |√P| ^ q ≤ (√Pbar) ^ q := by
    rw [abs_of_nonneg (Real.sqrt_nonneg P)]
    exact rpow_le_rpow (Real.sqrt_nonneg P) (Real.sqrt_le_sqrt hP.2) hq
  have hdom_int : Integrable
      (fun z : ℝ ↦ cφ * (1 + (2 : ℝ) ^ q * |m| ^ q) * |w z| +
        cφ * (2 : ℝ) ^ q * (√Pbar) ^ q * (|w z| * |z| ^ q)) (gaussianReal 0 1) :=
    (hM0_int.const_mul _).add (hMq_int.const_mul _)
  have hpt_bd : ∀ z : ℝ, ‖w z * φ (m + √P * z)‖ ≤
      cφ * (1 + (2 : ℝ) ^ q * |m| ^ q) * |w z| +
        cφ * (2 : ℝ) ^ q * (√Pbar) ^ q * (|w z| * |z| ^ q) := fun z ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    have hab := abs_add_mul_rpow_le (m := m) (s := √P) (z := z) hq
    have h1 : |φ (m + √P * z)| ≤ cφ * (1 + (2 : ℝ) ^ q * |m| ^ q) +
        cφ * (2 : ℝ) ^ q * (√Pbar) ^ q * |z| ^ q := by
      calc |φ (m + √P * z)| ≤ cφ * (1 + |m + √P * z| ^ q) := hbdφ _
        _ ≤ cφ * (1 + (2 : ℝ) ^ q * (|m| ^ q + |√P| ^ q * |z| ^ q)) := by gcongr
        _ ≤ cφ * (1 + (2 : ℝ) ^ q * (|m| ^ q + (√Pbar) ^ q * |z| ^ q)) := by gcongr
        _ = cφ * (1 + (2 : ℝ) ^ q * |m| ^ q) +
              cφ * (2 : ℝ) ^ q * (√Pbar) ^ q * |z| ^ q := by ring
    calc |w z| * |φ (m + √P * z)|
        ≤ |w z| * (cφ * (1 + (2 : ℝ) ^ q * |m| ^ q) +
            cφ * (2 : ℝ) ^ q * (√Pbar) ^ q * |z| ^ q) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = cφ * (1 + (2 : ℝ) ^ q * |m| ^ q) * |w z| +
            cφ * (2 : ℝ) ^ q * (√Pbar) ^ q * (|w z| * |z| ^ q) := by ring
  have hmeas_wφ : AEStronglyMeasurable (fun z : ℝ ↦ ‖w z * φ (m + √P * z)‖) (gaussianReal 0 1) :=
    (hw.mul (hφ.comp (continuous_const.add (continuous_const.mul continuous_id)))).norm
      |>.aestronglyMeasurable
  have hint_norm : Integrable (fun z : ℝ ↦ ‖w z * φ (m + √P * z)‖) (gaussianReal 0 1) :=
    hdom_int.mono' hmeas_wφ (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hpt_bd z)
  have hle : |∫ z, w z * φ (m + √P * z) ∂gaussianReal 0 1| ≤
      cφ * (1 + (2 : ℝ) ^ q * |m| ^ q) * M0 + cφ * (2 : ℝ) ^ q * (√Pbar) ^ q * Mq := by
    calc |∫ z, w z * φ (m + √P * z) ∂gaussianReal 0 1|
        = ‖∫ z, w z * φ (m + √P * z) ∂gaussianReal 0 1‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ z, ‖w z * φ (m + √P * z)‖ ∂gaussianReal 0 1 := norm_integral_le_integral_norm _
      _ ≤ ∫ z, (cφ * (1 + (2 : ℝ) ^ q * |m| ^ q) * |w z| +
            cφ * (2 : ℝ) ^ q * (√Pbar) ^ q * (|w z| * |z| ^ q)) ∂gaussianReal 0 1 :=
          integral_mono hint_norm hdom_int hpt_bd
      _ = cφ * (1 + (2 : ℝ) ^ q * |m| ^ q) * M0 + cφ * (2 : ℝ) ^ q * (√Pbar) ^ q * Mq := by
          rw [integral_add (hM0_int.const_mul _) (hMq_int.const_mul _),
            integral_const_mul, integral_const_mul]
  refine hle.trans ?_
  have h2q : 0 ≤ (2 : ℝ) ^ q := by positivity
  have hm : 0 ≤ |m| ^ q := by positivity
  have hPb : 0 ≤ (√Pbar) ^ q := by positivity
  have hPbMq : 0 ≤ (√Pbar) ^ q * Mq := mul_nonneg hPb hMq_nn
  have h1 : 1 + (2 : ℝ) ^ q * |m| ^ q ≤ (1 + (2 : ℝ) ^ q) * (1 + |m| ^ q) := by
    nlinarith [mul_nonneg h2q hm]
  have h2 : (2 : ℝ) ^ q ≤ (1 + (2 : ℝ) ^ q) * (1 + |m| ^ q) := by
    nlinarith [mul_nonneg h2q hm]
  calc cφ * (1 + (2 : ℝ) ^ q * |m| ^ q) * M0 + cφ * (2 : ℝ) ^ q * (√Pbar) ^ q * Mq
      ≤ cφ * ((1 + (2 : ℝ) ^ q) * (1 + |m| ^ q)) * M0 +
          cφ * ((1 + (2 : ℝ) ^ q) * (1 + |m| ^ q)) * ((√Pbar) ^ q * Mq) := by
        have hstep1 : cφ * (1 + (2 : ℝ) ^ q * |m| ^ q) * M0 ≤
            cφ * ((1 + (2 : ℝ) ^ q) * (1 + |m| ^ q)) * M0 := by gcongr
        have hstep2 : cφ * (2 : ℝ) ^ q * (√Pbar) ^ q * Mq ≤
            cφ * ((1 + (2 : ℝ) ^ q) * (1 + |m| ^ q)) * ((√Pbar) ^ q * Mq) := by
          rw [mul_assoc (cφ * (2 : ℝ) ^ q)]; gcongr
        linarith
    _ = cφ * (1 + (2 : ℝ) ^ q) * (M0 + (√Pbar) ^ q * Mq) * (1 + |m| ^ q) := by ring
    _ ≤ C * (1 + |m| ^ q) := by
        dsimp only [C]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)

/-- Uniform polynomial growth bound for `gaussianConv φ m P` on the strip `ℝ × (0, Pbar]`. -/
theorem exists_polyBound_gaussianConv_Ioc {φ : ℝ → ℝ} (hφ : Continuous φ) (hg : HasPolyGrowth φ)
    {Pbar : ℝ} (hPbar : 0 < Pbar) :
    ∃ c > 0, ∃ q : ℝ, 0 ≤ q ∧ ∀ m : ℝ, ∀ P ∈ Set.Ioc 0 Pbar,
      |gaussianConv φ m P| ≤ c * (1 + |m| ^ q) := by
  obtain ⟨c, hc, q, hq, hbd⟩ :=
    exists_polyBound_weighted_Icc hφ hg continuous_const (hasPolyGrowth_const 1) hPbar.le
  refine ⟨c, hc, q, hq, fun m P hP ↦ ?_⟩
  simpa [gaussianConv] using hbd m P ⟨hP.1.le, hP.2⟩

/-- Uniform polynomial growth bound for `gaussianConv φ` and its derivatives `∂_m`, `∂_{mm}`,
and `∂_P` on the closed strip `ℝ × [P₁, P₂]` (`0 < P₁ ≤ P₂`). -/
theorem exists_polyBound_gaussianConv_derivs_Icc {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hg : HasPolyGrowth φ) {P₁ P₂ : ℝ} (hP₁ : 0 < P₁) (hP₁₂ : P₁ ≤ P₂) :
    ∃ c > 0, ∃ q : ℝ, 0 ≤ q ∧ ∀ m : ℝ, ∀ P ∈ Set.Icc P₁ P₂,
      max (max |gaussianConv φ m P| |deriv (fun u ↦ gaussianConv φ u P) m|)
          (max |iteratedDeriv 2 (fun u ↦ gaussianConv φ u P) m|
               |deriv (fun P' ↦ gaussianConv φ m P') P|) ≤ c * (1 + |m| ^ q) := by
  have hP₂ : 0 ≤ P₂ := le_trans hP₁.le hP₁₂
  obtain ⟨c₀, hc₀, q₀, hq₀, h₀⟩ :=
    exists_polyBound_weighted_Icc hφ hg continuous_const (hasPolyGrowth_const 1) hP₂
  obtain ⟨c₁, hc₁, q₁, hq₁, h₁⟩ :=
    exists_polyBound_weighted_Icc (w := fun z : ℝ ↦ z) hφ hg continuous_id
      (by simpa only [pow_one] using hasPolyGrowth_pow 1) hP₂
  obtain ⟨c₂, hc₂, q₂, hq₂, h₂⟩ :=
    exists_polyBound_weighted_Icc hφ hg (by fun_prop)
      ((hasPolyGrowth_pow 2).sub (hasPolyGrowth_const 1)) hP₂
  let q : ℝ := max q₀ (max q₁ q₂)
  have hq : 0 ≤ q := le_trans hq₀ (le_max_left _ _)
  let K : ℝ := max c₀ (max ((√P₁)⁻¹ * c₁) (P₁⁻¹ * c₂))
  let C : ℝ := 2 * K
  have hK : 0 < K := lt_of_lt_of_le hc₀ (le_max_left _ _)
  refine ⟨C, by positivity, q, hq, fun m P hP ↦ ?_⟩
  have hPpos : 0 < P := lt_of_lt_of_le hP₁ hP.1
  have hPIcc : P ∈ Set.Icc 0 P₂ := ⟨hPpos.le, hP.2⟩
  have hpow : ∀ {r : ℝ}, 0 ≤ r → r ≤ q → 1 + |m| ^ r ≤ 2 * (1 + |m| ^ q) := fun hr hrq ↦ by
    linarith [rpow_le_one_add_rpow (abs_nonneg m) hr hrq, rpow_nonneg (abs_nonneg m) q]
  have hb0 : |gaussianConv φ m P| ≤ C * (1 + |m| ^ q) := by
    calc |gaussianConv φ m P| ≤ c₀ * (1 + |m| ^ q₀) := by simpa [gaussianConv] using h₀ m P hPIcc
      _ ≤ K * (2 * (1 + |m| ^ q)) :=
        mul_le_mul (le_max_left _ _) (hpow hq₀ (le_max_left _ _)) (by positivity) hK.le
      _ = C * (1 + |m| ^ q) := by dsimp only [C]; ring
  have hb1 : |deriv (fun u ↦ gaussianConv φ u P) m| ≤ C * (1 + |m| ^ q) := by
    rw [deriv_gaussianConv_mean hφ hg hPpos m, abs_mul,
      abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hPpos))]
    have hinv : (√P)⁻¹ ≤ (√P₁)⁻¹ := inv_anti₀ (Real.sqrt_pos.mpr hP₁) (Real.sqrt_le_sqrt hP.1)
    calc (√P)⁻¹ * |∫ z, z * φ (m + √P * z) ∂gaussianReal 0 1|
        ≤ (√P₁)⁻¹ * (c₁ * (1 + |m| ^ q₁)) :=
          mul_le_mul hinv (h₁ m P hPIcc) (abs_nonneg _) (by positivity)
      _ = ((√P₁)⁻¹ * c₁) * (1 + |m| ^ q₁) := by ring
      _ ≤ K * (2 * (1 + |m| ^ q)) :=
          mul_le_mul (le_trans (le_max_left _ _) (le_max_right _ _))
            (hpow hq₁ (le_trans (le_max_left _ _) (le_max_right _ _))) (by positivity) hK.le
      _ = C * (1 + |m| ^ q) := by dsimp only [C]; ring
  have hb2 : |iteratedDeriv 2 (fun u ↦ gaussianConv φ u P) m| ≤ C * (1 + |m| ^ q) := by
    rw [iteratedDeriv_two_gaussianConv_mean hφ hg hPpos m, abs_mul,
      abs_of_pos (inv_pos.mpr hPpos)]
    have hinv : P⁻¹ ≤ P₁⁻¹ := inv_anti₀ hP₁ hP.1
    calc P⁻¹ * |∫ z, (z ^ 2 - 1) * φ (m + √P * z) ∂gaussianReal 0 1|
        ≤ P₁⁻¹ * (c₂ * (1 + |m| ^ q₂)) :=
          mul_le_mul hinv (h₂ m P hPIcc) (abs_nonneg _) (by positivity)
      _ = (P₁⁻¹ * c₂) * (1 + |m| ^ q₂) := by ring
      _ ≤ K * (2 * (1 + |m| ^ q)) :=
          mul_le_mul (le_trans (le_max_right _ _) (le_max_right _ _))
            (hpow hq₂ (le_trans (le_max_right _ _) (le_max_right _ _))) (by positivity) hK.le
      _ = C * (1 + |m| ^ q) := by dsimp only [C]; ring
  have hb3 : |deriv (fun P' ↦ gaussianConv φ m P') P| ≤ C * (1 + |m| ^ q) := by
    rw [deriv_gaussianConv_var hφ hg hPpos m, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [abs_nonneg (iteratedDeriv 2 (fun u ↦ gaussianConv φ u P) m)]
  exact max_le (max_le hb0 hb1) (max_le hb2 hb3)

end UniformPolyBounds

/-! ### Locally uniform boundary trace as `P ↓ 0` -/

section BoundaryTrace

/-- Locally uniform convergence to the initial datum: for any continuous `φ` of polynomial growth
and any compact `K ⊆ ℝ`, `gaussianConv φ · P → φ` uniformly on `K` as `P ↓ 0`. -/
theorem tendstoUniformlyOn_gaussianConv {φ : ℝ → ℝ} (hφ : Continuous φ) (hg : HasPolyGrowth φ)
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun P m ↦ gaussianConv φ m P) φ (𝓝[>] (0 : ℝ)) K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨c, hc, q, hq, hbd⟩ := hg
  obtain ⟨R, hR⟩ : ∃ R ≥ (0 : ℝ), ∀ m ∈ K, |m| ≤ R := by
    obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    refine ⟨max B 0, le_max_right _ _, fun m hm ↦ ?_⟩
    have hmB : |m| ≤ B := by simpa [Metric.mem_closedBall, Real.dist_eq] using hB hm
    exact hmB.trans (le_max_left _ _)
  let K' : Set ℝ := Set.Icc (-(R + 1)) (R + 1)
  have huc : UniformContinuousOn φ K' :=
    isCompact_Icc.uniformContinuousOn_of_continuous hφ.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := huc (ε / 2) (half_pos hε)
  let δ : ℝ := min δ₀ 1
  have hδ_pos : 0 < δ := lt_min hδ₀_pos one_pos
  have hδ_le_one : δ ≤ 1 := min_le_right _ _
  have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
  have hRq_nn : 0 ≤ R ^ q := rpow_nonneg hR.1 q
  let Ctail : ℝ := 2 * c * (1 + (2 : ℝ) ^ q * (1 + R ^ q))
  have hCtail_pos : 0 < Ctail := by dsimp only [Ctail]; positivity
  let Mtail : ℝ := ∫ z, (1 + |z| ^ q) * |z| ^ (2 : ℝ) ∂gaussianReal 0 1
  have hMtail_int : Integrable (fun z : ℝ ↦ (1 + |z| ^ q) * |z| ^ (2 : ℝ)) (gaussianReal 0 1) := by
    have h2 := PaperLib.GaussianConvolution.integrable_abs_rpow_gaussianReal 0 1 zero_le_two
    have hq2 := PaperLib.GaussianConvolution.integrable_abs_rpow_gaussianReal 0 1
      (add_nonneg hq zero_le_two)
    have hq0 := PaperLib.GaussianConvolution.integrable_abs_rpow_gaussianReal 0 1 hq
    refine ((h2.add hq2).add hq0).mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    dsimp only [Pi.add_apply]
    have hprod := abs_rpow_mul_abs_rpow_le (x := z) hq zero_le_two
    have hexp : (1 + |z| ^ q) * |z| ^ (2 : ℝ) = |z| ^ (2 : ℝ) + |z| ^ q * |z| ^ (2 : ℝ) := by ring
    rw [hexp]; linarith
  have hMtail_nn : 0 ≤ Mtail := integral_nonneg fun _ ↦ by positivity
  let η : ℝ := min 1 (δ ^ 2 * ε / (4 * Ctail * (Mtail + 1)))
  have hη_pos : 0 < η := lt_min one_pos (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hη_pos] with P hP m hm
  have hPpos : 0 < P := hP.1
  have hsqP_le_one : √P ≤ 1 := by
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt (le_trans hP.2.le (min_le_left _ _))
  have hmR : |m| ≤ R := hR.2 m hm
  rw [Real.dist_eq, abs_sub_comm]
  have hg' : HasPolyGrowth φ := ⟨c, hc, q, hq, hbd⟩
  have hint_phi : Integrable (fun z : ℝ ↦ φ (m + √P * z)) (gaussianReal 0 1) :=
    hg'.integrable_comp_affine_gaussianReal hφ m (√P)
  have hsub : gaussianConv φ m P - φ m = ∫ z, (φ (m + √P * z) - φ m) ∂gaussianReal 0 1 := by
    rw [gaussianConv, integral_sub hint_phi (integrable_const _)]
    simp
  rw [hsub]
  have hdom_int : Integrable (fun z : ℝ ↦
      ε / 2 + (Ctail * P / δ ^ 2) * ((1 + |z| ^ q) * |z| ^ (2 : ℝ))) (gaussianReal 0 1) :=
    (integrable_const (ε / 2)).add (hMtail_int.const_mul _)
  have hint_sub : Integrable (fun z : ℝ ↦ φ (m + √P * z) - φ m) (gaussianReal 0 1) :=
    hint_phi.sub (integrable_const _)
  have hpt : ∀ z : ℝ, ‖φ (m + √P * z) - φ m‖ ≤
      ε / 2 + (Ctail * P / δ ^ 2) * ((1 + |z| ^ q) * |z| ^ (2 : ℝ)) := fun z ↦ by
    rw [Real.norm_eq_abs]
    by_cases hsmall : |√P * z| < δ
    · have hmK' : m ∈ K' := by
        rw [Set.mem_Icc]; constructor <;> linarith [(abs_le.mp hmR).1, (abs_le.mp hmR).2]
      have hmzK' : m + √P * z ∈ K' := by
        rw [Set.mem_Icc]
        have hlt : |√P * z| < 1 := lt_of_lt_of_le hsmall hδ_le_one
        constructor <;> linarith [(abs_le.mp hmR).1, (abs_le.mp hmR).2, (abs_lt.mp hlt).1,
          (abs_lt.mp hlt).2]
      have hdist : dist (m + √P * z) m < δ₀ := by
        rw [Real.dist_eq, add_sub_cancel_left]
        exact lt_of_lt_of_le hsmall hδ_le_δ₀
      have hclose : |φ (m + √P * z) - φ m| < ε / 2 := by
        simpa [Real.dist_eq] using hδ₀ (m + √P * z) hmzK' m hmK' hdist
      have hnn : 0 ≤ (Ctail * P / δ ^ 2) * ((1 + |z| ^ q) * |z| ^ (2 : ℝ)) := by positivity
      linarith
    · push Not at hsmall
      have hratio : 1 ≤ P * |z| ^ (2 : ℝ) / δ ^ 2 := by
        rw [one_le_div (sq_pos_of_pos hδ_pos), rpow_two, sq_abs]
        have hsq : δ ^ 2 ≤ (√P * z) ^ 2 := by
          rw [← sq_abs (√P * z)]; exact sq_le_sq' (by linarith) hsmall
        rwa [mul_pow, Real.sq_sqrt hPpos.le] at hsq
      have hab := abs_add_mul_rpow_le (m := m) (s := √P) (z := z) hq
      have hsqP_q : |√P| ^ q ≤ 1 := by
        rw [abs_of_nonneg (Real.sqrt_nonneg P)]
        calc (√P) ^ q ≤ 1 ^ q := rpow_le_rpow (Real.sqrt_nonneg P) hsqP_le_one hq
          _ = 1 := one_rpow q
      have hdiff_le : |φ (m + √P * z) - φ m| ≤ Ctail * (1 + |z| ^ q) := by
        have h1 : |φ (m + √P * z)| ≤ c * (1 + (2 : ℝ) ^ q * (R ^ q + |z| ^ q)) := by
          calc |φ (m + √P * z)| ≤ c * (1 + |m + √P * z| ^ q) := hbd _
            _ ≤ c * (1 + (2 : ℝ) ^ q * (|m| ^ q + |√P| ^ q * |z| ^ q)) := by gcongr
            _ ≤ c * (1 + (2 : ℝ) ^ q * (R ^ q + 1 * |z| ^ q)) := by gcongr
            _ = c * (1 + (2 : ℝ) ^ q * (R ^ q + |z| ^ q)) := by rw [one_mul]
        have h2 : |φ m| ≤ c * (1 + R ^ q) :=
          (hbd m).trans (by gcongr)
        have h2q : 1 ≤ (2 : ℝ) ^ q := one_le_rpow one_le_two hq
        have hzq : 0 ≤ |z| ^ q := rpow_nonneg (abs_nonneg z) q
        calc |φ (m + √P * z) - φ m| ≤ |φ (m + √P * z)| + |φ m| := abs_sub _ _
          _ ≤ c * (1 + (2 : ℝ) ^ q * (R ^ q + |z| ^ q)) + c * (1 + R ^ q) := add_le_add h1 h2
          _ ≤ Ctail * (1 + |z| ^ q) := by
              dsimp only [Ctail]
              nlinarith [mul_nonneg hc.le hRq_nn, mul_nonneg hc.le hzq,
                mul_nonneg hc.le (mul_nonneg hRq_nn hzq),
                mul_nonneg (mul_nonneg hc.le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ q))
                  (mul_nonneg hRq_nn hzq)]
      calc |φ (m + √P * z) - φ m|
          ≤ Ctail * (1 + |z| ^ q) * 1 := by linarith
        _ ≤ Ctail * (1 + |z| ^ q) * (P * |z| ^ (2 : ℝ) / δ ^ 2) :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
        _ = (Ctail * P / δ ^ 2) * ((1 + |z| ^ q) * |z| ^ (2 : ℝ)) := by ring
        _ ≤ ε / 2 + (Ctail * P / δ ^ 2) * ((1 + |z| ^ q) * |z| ^ (2 : ℝ)) := by linarith
  have hint_le : |∫ z, (φ (m + √P * z) - φ m) ∂gaussianReal 0 1| ≤
      ε / 2 + (Ctail * P / δ ^ 2) * Mtail := by
    calc |∫ z, (φ (m + √P * z) - φ m) ∂gaussianReal 0 1|
        = ‖∫ z, (φ (m + √P * z) - φ m) ∂gaussianReal 0 1‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ z, ‖φ (m + √P * z) - φ m‖ ∂gaussianReal 0 1 := norm_integral_le_integral_norm _
      _ ≤ ∫ z, (ε / 2 + (Ctail * P / δ ^ 2) * ((1 + |z| ^ q) * |z| ^ (2 : ℝ)))
            ∂gaussianReal 0 1 :=
          integral_mono hint_sub.norm hdom_int hpt
      _ = ε / 2 + (Ctail * P / δ ^ 2) * Mtail := by
          rw [integral_add (integrable_const _) (hMtail_int.const_mul _),
            integral_const, integral_const_mul]
          simp [Mtail]
  have hP_lt : P < δ ^ 2 * ε / (4 * Ctail * (Mtail + 1)) :=
    lt_of_lt_of_le hP.2 (min_le_right _ _)
  have htail_lt : (Ctail * P / δ ^ 2) * Mtail < ε / 2 := by
    have h1 : (Ctail * P / δ ^ 2) * Mtail ≤ (Ctail * P / δ ^ 2) * (Mtail + 1) := by gcongr; linarith
    have h2 : (Ctail * P / δ ^ 2) * (Mtail + 1) <
        (Ctail * (δ ^ 2 * ε / (4 * Ctail * (Mtail + 1))) / δ ^ 2) * (Mtail + 1) := by gcongr
    have h3 : (Ctail * (δ ^ 2 * ε / (4 * Ctail * (Mtail + 1))) / δ ^ 2) * (Mtail + 1) = ε / 4 := by
      have hMne : Mtail + 1 ≠ 0 := by positivity
      field_simp [hδ_pos.ne', hCtail_pos.ne', hMne]
    linarith
  linarith

/-- Pointwise convergence to the initial datum: `gaussianConv φ m P → φ m` as `P ↓ 0`. -/
theorem tendsto_gaussianConv_zero {φ : ℝ → ℝ} (hφ : Continuous φ) (hg : HasPolyGrowth φ)
    (m : ℝ) :
    Tendsto (fun P ↦ gaussianConv φ m P) (𝓝[>] (0 : ℝ)) (𝓝 (φ m)) :=
  (tendstoUniformlyOn_gaussianConv hφ hg isCompact_singleton).tendsto_at (Set.mem_singleton m)

end BoundaryTrace

end ProbabilityTheory
