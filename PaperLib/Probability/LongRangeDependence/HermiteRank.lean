module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

import PaperLib.Probability.Malliavin.IsonormalChaos.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Hermite.Parseval
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Gaussian Hermite Rank, Mehler–Hermite Expansions, and Sublevel-Indicator Bessel Bounds

Hermite-rank and bivariate Mehler–Hermite covariance API for square-integrable transforms and
sublevel indicators of standard Gaussian variables on top of `TauCeti.gaussianHermiteHilbertBasis`,
`TauCeti.hasSum_gaussianHermite_expansion`,
`TauCeti.tsum_norm_sq_integral_hermite_mul_gaussianReal`, and
`ProbabilityTheory.HasLaw.integral_hermite_mul_hermite_of_correlated`.

## Main declarations

* **Hermite coefficients**: `PaperLib.Probability.LongRangeDependence.hermiteCoeff`,
  `hermiteCoeff_def`, `hermiteCoeff_apply`, `hermiteCoeff_zero`, `hermiteCoeff_hermite`,
  `hermiteCoeff_const`, `hermiteCoeff_congr_ae`, `hermiteCoeff_add`, `hermiteCoeff_sub`,
  `hermiteCoeff_const_mul`, `hermiteCoeff_neg`, `hermiteCoeff_indicator_zero`,
  `hermiteCoeff_sublevel_sub`, `ProbabilityTheory.gaussianReal_real_sublevel_sub`.
* **Function & indicator Hermite rank**: `ProbabilityTheory.HasFunctionHermiteRank` (`_def`,
  `_iff`, projections, `.unique`, `hasFunctionHermiteRank_hermite`, `hasFunctionHermiteRank_id`,
  `hasFunctionHermiteRank_sq`, `not_hasFunctionHermiteRank_const`) and
  `ProbabilityTheory.HasIndicatorHermiteRank` (`_def`, `_iff`, projections, `.unique`,
  `hasIndicatorHermiteRank_id`, `hasIndicatorHermiteRank_sq`, `not_hasIndicatorHermiteRank_const`).
* **Parseval & Bessel inequalities**: `summable_hermiteCoeff_sq_div_factorial`,
  `tsum_hermiteCoeff_sq_div_factorial_eq_integral_sq`, `tsum_hermiteCoeff_tail_sq_div_factorial_le`,
  `summable_hermiteCoeff_mul_pow`, `tsum_hermiteCoeff_sublevel_sub_sq_div_factorial_le`,
  `tsum_hermiteCoeff_sublevel_sub_tail_sq_div_factorial_le`.
* **Bivariate Mehler–Hermite covariance & remainder bounds**:
  `abs_integral_mul_le_one_of_bivariateGaussian`, `hasLaw_pair_of_bivariateGaussian`,
  `integral_hermite_mul_hermite_of_bivariateGaussian`,
  `integral_mul_eq_tsum_hermiteCoeff_of_bivariateGaussian`,
  `integral_centered_mul_eq_tsum_hermiteCoeff_of_bivariateGaussian`,
  `abs_integral_mul_le_pow_mul_tail_of_bivariateGaussian`,
  `abs_integral_sub_hermite_remainder_mul_le`,
  `abs_integral_sub_hermite_sublevel_remainder_mul_le`.
-/

@[expose] public section

open Filter MeasureTheory Polynomial Set
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Hermite Coefficients -/

namespace PaperLib.Probability.LongRangeDependence

open ProbabilityTheory

section HermiteCoeff

private lemma memLp_two_aeval_hermite_gaussianReal (q : ℕ) :
    MemLp (fun x : ℝ ↦ Polynomial.aeval x (Polynomial.hermite q)) 2 (gaussianReal 0 1) := by
  simpa only [TauCeti.eval_hermiteℝ] using
    TauCeti.memLp_two_eval_gaussianReal 0 1 (TauCeti.hermiteℝ q)

private lemma integrable_mul_hermite_of_memLp {f : ℝ → ℝ}
    (hf : MemLp f 2 (gaussianReal 0 1)) (q : ℕ) :
    Integrable (fun x : ℝ ↦ f x * Polynomial.aeval x (Polynomial.hermite q))
      (gaussianReal 0 1) :=
  hf.integrable_mul (memLp_two_aeval_hermite_gaussianReal q)

private lemma memLp_two_indicator_one {s : Set ℝ} (hs : MeasurableSet s) :
    MemLp (Set.indicator s (1 : ℝ → ℝ)) 2 (gaussianReal 0 1) :=
  MemLp.of_bound (measurable_const.indicator hs).aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ s <;> simp [hx])

/-- The `q`-th Hermite coefficient `J_q(G) = ∫ x, G x * H_q(x) ∂(gaussianReal 0 1)` of a real
function `G : ℝ → ℝ` with respect to the probabilists' Hermite polynomial `Polynomial.hermite q`. -/
noncomputable def hermiteCoeff (G : ℝ → ℝ) (q : ℕ) : ℝ :=
  ∫ x, G x * Polynomial.aeval x (Polynomial.hermite q) ∂(gaussianReal 0 1)

/-- Definitional expansion of `PaperLib.Probability.LongRangeDependence.hermiteCoeff`. -/
theorem hermiteCoeff_def (G : ℝ → ℝ) :
    hermiteCoeff G =
      fun q ↦ ∫ x, G x * Polynomial.aeval x (Polynomial.hermite q) ∂(gaussianReal 0 1) := rfl

/-- Pointwise evaluation of `PaperLib.Probability.LongRangeDependence.hermiteCoeff`. -/
@[simp, grind =]
theorem hermiteCoeff_apply (G : ℝ → ℝ) (q : ℕ) :
    hermiteCoeff G q =
      ∫ x, G x * Polynomial.aeval x (Polynomial.hermite q) ∂(gaussianReal 0 1) := rfl

/-- The zeroth Hermite coefficient is the standard Gaussian expectation `∫ x, G x dγ`. -/
theorem hermiteCoeff_zero (G : ℝ → ℝ) :
    hermiteCoeff G 0 = ∫ x, G x ∂(gaussianReal 0 1) := by
  simp [hermiteCoeff_apply]

/-- Orthogonality of `hermiteCoeff` on probabilists' Hermite polynomials:
`hermiteCoeff H_m q = if q = m then m! else 0`. -/
theorem hermiteCoeff_hermite (m q : ℕ) :
    hermiteCoeff (fun x ↦ Polynomial.aeval x (Polynomial.hermite m)) q =
      if q = m then (m.factorial : ℝ) else 0 := by
  rw [hermiteCoeff_apply, TauCeti.integral_hermite_mul_hermite_gaussianReal]
  by_cases h : q = m
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Hermite coefficients of a constant function vanish for every positive degree `q ≥ 1`. -/
theorem hermiteCoeff_const (c : ℝ) (q : ℕ) :
    hermiteCoeff (fun _ ↦ c) q = if q = 0 then c else 0 := by
  rw [hermiteCoeff_apply,
    show (fun x : ℝ ↦ c * Polynomial.aeval x (Polynomial.hermite q)) =
      fun x : ℝ ↦ c * (Polynomial.aeval x (Polynomial.hermite 0) *
        Polynomial.aeval x (Polynomial.hermite q)) from by ext x; simp,
    integral_const_mul, TauCeti.integral_hermite_mul_hermite_gaussianReal]
  by_cases h : q = 0 <;> simp [h, eq_comm]

/-- Almost-everywhere equal functions under `gaussianReal 0 1` have equal Hermite coefficients. -/
theorem hermiteCoeff_congr_ae {f g : ℝ → ℝ} (h : f =ᵐ[gaussianReal 0 1] g) (q : ℕ) :
    hermiteCoeff f q = hermiteCoeff g q :=
  integral_congr_ae (h.mono fun _ hx ↦ congrArg (· * _) hx)

/-- Additivity of `hermiteCoeff` for functions in `L²(gaussianReal 0 1)`. -/
theorem hermiteCoeff_add {f g : ℝ → ℝ} (hf : MemLp f 2 (gaussianReal 0 1))
    (hg : MemLp g 2 (gaussianReal 0 1)) (q : ℕ) :
    hermiteCoeff (fun x ↦ f x + g x) q = hermiteCoeff f q + hermiteCoeff g q := by
  simp_rw [hermiteCoeff_apply, add_mul]
  exact integral_add (integrable_mul_hermite_of_memLp hf q) (integrable_mul_hermite_of_memLp hg q)

/-- Subtraction linearity of `hermiteCoeff` for functions in `L²(gaussianReal 0 1)`. -/
theorem hermiteCoeff_sub {f g : ℝ → ℝ} (hf : MemLp f 2 (gaussianReal 0 1))
    (hg : MemLp g 2 (gaussianReal 0 1)) (q : ℕ) :
    hermiteCoeff (fun x ↦ f x - g x) q = hermiteCoeff f q - hermiteCoeff g q := by
  simp_rw [hermiteCoeff_apply, sub_mul]
  exact integral_sub (integrable_mul_hermite_of_memLp hf q) (integrable_mul_hermite_of_memLp hg q)

/-- Homogeneity of `hermiteCoeff` under left scalar multiplication. -/
theorem hermiteCoeff_const_mul (c : ℝ) (f : ℝ → ℝ) (q : ℕ) :
    hermiteCoeff (fun x ↦ c * f x) q = c * hermiteCoeff f q := by
  simp_rw [hermiteCoeff_apply, mul_assoc]; exact integral_const_mul c _

/-- Negation linearity of `hermiteCoeff`. -/
theorem hermiteCoeff_neg (f : ℝ → ℝ) (q : ℕ) :
    hermiteCoeff (fun x ↦ -f x) q = -hermiteCoeff f q := by
  simp_rw [hermiteCoeff_apply, neg_mul]; exact integral_neg _

/-- The zeroth Hermite coefficient of a measurable set indicator is its Gaussian probability. -/
theorem hermiteCoeff_indicator_zero {s : Set ℝ} (hs : MeasurableSet s) :
    hermiteCoeff (Set.indicator s 1) 0 = (gaussianReal 0 1).real s := by
  rw [hermiteCoeff_zero, integral_indicator_one hs]

/-- For a measurable `G : ℝ → ℝ` and `x ≤ y`, the Hermite coefficients of the interval sublevel
indicator `1_{x < G ≤ y}` equal the difference of the sublevel Hermite coefficients at `y` and
`x`. -/
theorem hermiteCoeff_sublevel_sub {G : ℝ → ℝ} (hG : Measurable G) {x y : ℝ} (hxy : x ≤ y)
    (q : ℕ) :
    hermiteCoeff (Set.indicator {z | x < G z ∧ G z ≤ y} 1) q =
      hermiteCoeff (Set.indicator {z | G z ≤ y} 1) q -
        hermiteCoeff (Set.indicator {z | G z ≤ x} 1) q := by
  have hfun : Set.indicator {z | x < G z ∧ G z ≤ y} (1 : ℝ → ℝ) =
      fun z ↦ Set.indicator {z | G z ≤ y} (1 : ℝ → ℝ) z -
        Set.indicator {z | G z ≤ x} (1 : ℝ → ℝ) z := by
    ext z
    by_cases hzx : G z ≤ x
    · simp [Set.indicator, hzx, le_trans hzx hxy, not_lt.mpr hzx]
    · by_cases hzy : G z ≤ y <;> simp [Set.indicator, hzx, hzy, lt_of_not_ge hzx]
  rw [hfun, hermiteCoeff_sub (memLp_two_indicator_one (measurableSet_le hG measurable_const))
    (memLp_two_indicator_one (measurableSet_le hG measurable_const))]

end HermiteCoeff

end PaperLib.Probability.LongRangeDependence

namespace ProbabilityTheory

open PaperLib.Probability.LongRangeDependence

/-- For a measurable `G : ℝ → ℝ` and `x ≤ y`, the standard Gaussian probability of
`{z | x < G z ∧ G z ≤ y}` equals the sublevel difference `F(y) - F(x)`. -/
theorem gaussianReal_real_sublevel_sub {G : ℝ → ℝ} (hG : Measurable G) {x y : ℝ} (hxy : x ≤ y) :
    (gaussianReal 0 1).real {z | x < G z ∧ G z ≤ y} =
      (gaussianReal 0 1).real {z | G z ≤ y} - (gaussianReal 0 1).real {z | G z ≤ x} := by
  have hdiff : {z : ℝ | x < G z ∧ G z ≤ y} = {z : ℝ | G z ≤ y} \ {z : ℝ | G z ≤ x} := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_le]; exact and_comm
  rw [hdiff, measureReal_sdiff (fun _ hz ↦ le_trans hz hxy) (measurableSet_le hG measurable_const)]

/-! ### 2. Function Hermite Rank -/

section FunctionHermiteRank

/-- A function `G : ℝ → ℝ` has **function Hermite rank `m`** if `G ∈ L²(gaussianReal 0 1)`,
`1 ≤ m`, all Hermite coefficients `J_q(G)` vanish for `1 ≤ q < m`, and `J_m(G) ≠ 0`. -/
def HasFunctionHermiteRank (G : ℝ → ℝ) (m : ℕ) : Prop :=
  MemLp G 2 (gaussianReal 0 1) ∧ 1 ≤ m ∧
    (∀ q, 1 ≤ q → q < m → hermiteCoeff G q = 0) ∧ hermiteCoeff G m ≠ 0

/-- Definitional expansion of `ProbabilityTheory.HasFunctionHermiteRank`. -/
theorem hasFunctionHermiteRank_def (G : ℝ → ℝ) (m : ℕ) :
    HasFunctionHermiteRank G m =
      (MemLp G 2 (gaussianReal 0 1) ∧ 1 ≤ m ∧
        (∀ q, 1 ≤ q → q < m → hermiteCoeff G q = 0) ∧ hermiteCoeff G m ≠ 0) := rfl

/-- Logical characterization of `ProbabilityTheory.HasFunctionHermiteRank`. -/
@[simp, grind =]
theorem hasFunctionHermiteRank_iff (G : ℝ → ℝ) (m : ℕ) :
    HasFunctionHermiteRank G m ↔
      MemLp G 2 (gaussianReal 0 1) ∧ 1 ≤ m ∧
        (∀ q, 1 ≤ q → q < m → hermiteCoeff G q = 0) ∧ hermiteCoeff G m ≠ 0 := Iff.rfl

namespace HasFunctionHermiteRank

variable {G : ℝ → ℝ} {m : ℕ}

/-- A function with a Hermite rank belongs to `L²(gaussianReal 0 1)`. -/
theorem memLp (h : HasFunctionHermiteRank G m) : MemLp G 2 (gaussianReal 0 1) := h.1

/-- Every function Hermite rank is at least `1`. -/
theorem one_le (h : HasFunctionHermiteRank G m) : 1 ≤ m := h.2.1

/-- All Hermite coefficients of degree `1 ≤ q < m` vanish for a function of Hermite rank `m`. -/
theorem hermiteCoeff_eq_zero (h : HasFunctionHermiteRank G m) {q : ℕ} (hq1 : 1 ≤ q)
    (hqm : q < m) : hermiteCoeff G q = 0 := h.2.2.1 q hq1 hqm

/-- The `m`-th Hermite coefficient of a function of Hermite rank `m` is nonzero. -/
theorem hermiteCoeff_ne_zero (h : HasFunctionHermiteRank G m) : hermiteCoeff G m ≠ 0 := h.2.2.2

/-- Uniqueness of the function Hermite rank. -/
theorem unique {m₁ m₂ : ℕ} (h₁ : HasFunctionHermiteRank G m₁)
    (h₂ : HasFunctionHermiteRank G m₂) : m₁ = m₂ := by
  rcases lt_trichotomy m₁ m₂ with hlt | heq | hgt
  · exact absurd (h₂.hermiteCoeff_eq_zero h₁.one_le hlt) h₁.hermiteCoeff_ne_zero
  · exact heq
  · exact absurd (h₁.hermiteCoeff_eq_zero h₂.one_le hgt) h₂.hermiteCoeff_ne_zero

end HasFunctionHermiteRank

/-- For every `m ≥ 1`, the `m`-th probabilists' Hermite polynomial has function Hermite rank `m`. -/
theorem hasFunctionHermiteRank_hermite {m : ℕ} (hm : 1 ≤ m) :
    HasFunctionHermiteRank (fun x ↦ Polynomial.aeval x (Polynomial.hermite m)) m :=
  ⟨memLp_two_aeval_hermite_gaussianReal m, hm,
    fun q _ hqm ↦ by rw [hermiteCoeff_hermite, ite_eq_right (ne_of_lt hqm)],
    by rw [hermiteCoeff_hermite, ite_eq_left rfl]; exact Nat.cast_ne_zero.mpr m.factorial_ne_zero⟩

/-- The identity function `id : ℝ → ℝ` has function Hermite rank `1`. -/
theorem hasFunctionHermiteRank_id : HasFunctionHermiteRank id 1 := by
  convert hasFunctionHermiteRank_hermite (le_refl 1) using 1; ext x; simp

/-- The square function `x ↦ x ^ 2` has function Hermite rank `2`. -/
theorem hasFunctionHermiteRank_sq : HasFunctionHermiteRank (fun x : ℝ ↦ x ^ 2) 2 := by
  have hdecom : (fun x : ℝ ↦ x ^ 2) =
      fun x ↦ Polynomial.aeval x (Polynomial.hermite 2) + (1 : ℝ) := by
    ext x; simp [Polynomial.hermite_succ]; ring
  have hmem := (memLp_two_aeval_hermite_gaussianReal 2).add (memLp_const 1)
  refine ⟨hdecom ▸ hmem, by omega, fun q hq1 hq2 ↦ ?_, ?_⟩
  · have hq : q = 1 := by omega
    subst hq
    rw [hdecom, hermiteCoeff_add (memLp_two_aeval_hermite_gaussianReal 2) (memLp_const 1),
      hermiteCoeff_hermite, hermiteCoeff_const]; norm_num
  · rw [hdecom, hermiteCoeff_add (memLp_two_aeval_hermite_gaussianReal 2) (memLp_const 1),
      hermiteCoeff_hermite, hermiteCoeff_const]; norm_num

/-- Negative witness: no constant function has a function Hermite rank. -/
theorem not_hasFunctionHermiteRank_const (c : ℝ) (m : ℕ) :
    ¬ HasFunctionHermiteRank (fun _ ↦ c) m := fun h ↦
  h.hermiteCoeff_ne_zero (by rw [hermiteCoeff_const, ite_eq_right (by have := h.one_le; omega)])

end FunctionHermiteRank

/-! ### 3. Indicator Hermite Rank -/

section IndicatorHermiteRank

private lemma gaussianReal_real_Ioc_pos {a b : ℝ} (hab : a < b) :
    0 < (gaussianReal 0 1).real (Set.Ioc a b) := by
  have hcdf := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hab
  have hdiff : Set.Ioc a b = Set.Iic b \ Set.Iic a := by
    ext z; simp only [Set.mem_Ioc, Set.mem_sdiff, Set.mem_Iic, not_le]; exact and_comm
  rw [hdiff, measureReal_sdiff (Set.Iic_subset_Iic.mpr hab.le) measurableSet_Iic,
    ← cdf_eq_real, ← cdf_eq_real]; linarith

private lemma hermiteCoeff_indicator_ne_zero_of_neg_bound {s : Set ℝ} (hs : MeasurableSet s)
    {q : ℕ} {a b c : ℝ} (hab : a < b) (hc : 0 < c)
    (hnonpos : ∀ z ∈ s, Polynomial.aeval z (Polynomial.hermite q) ≤ 0)
    (hsub : Set.Ioc a b ⊆ s)
    (hdom : ∀ z ∈ Set.Ioc a b, c ≤ -Polynomial.aeval z (Polynomial.hermite q)) :
    hermiteCoeff (Set.indicator s 1) q ≠ 0 := by
  have hpos : 0 < -hermiteCoeff (Set.indicator s 1) q := by
    rw [hermiteCoeff_apply, ← integral_neg]
    have hlow : Integrable (fun z : ℝ ↦ c * Set.indicator (Set.Ioc a b) (1 : ℝ → ℝ) z)
        (gaussianReal 0 1) :=
      ((memLp_two_indicator_one measurableSet_Ioc).integrable one_le_two).const_mul c
    have hhi : Integrable (fun z : ℝ ↦ -(Set.indicator s (1 : ℝ → ℝ) z *
        Polynomial.aeval z (Polynomial.hermite q))) (gaussianReal 0 1) :=
      (integrable_mul_hermite_of_memLp (memLp_two_indicator_one hs) q).neg
    have hle : c * (gaussianReal 0 1).real (Set.Ioc a b) ≤
        ∫ z : ℝ, -(Set.indicator s (1 : ℝ → ℝ) z *
          Polynomial.aeval z (Polynomial.hermite q)) ∂(gaussianReal 0 1) := by
      rw [← integral_indicator_one measurableSet_Ioc, ← integral_const_mul]
      refine integral_mono hlow hhi fun z ↦ ?_
      by_cases hIoc : z ∈ Set.Ioc a b
      · rw [Set.indicator_of_mem hIoc, Set.indicator_of_mem (hsub hIoc)]
        simpa only [Pi.one_apply, mul_one, one_mul] using hdom z hIoc
      · rw [Set.indicator_of_notMem hIoc, mul_zero]
        by_cases hzs : z ∈ s
        · rw [Set.indicator_of_mem hzs, Pi.one_apply, one_mul]; linarith [hnonpos z hzs]
        · rw [Set.indicator_of_notMem hzs]; simp
    exact lt_of_lt_of_le (mul_pos hc (gaussianReal_real_Ioc_pos hab)) hle
  linarith

/-- A measurable function `G : ℝ → ℝ` has **indicator Hermite rank `m`** if `1 ≤ m`, all sublevel
indicators `1_{G ≤ x}` have vanishing Hermite coefficients for `1 ≤ q < m`, and at least one
level `x : ℝ` has nonzero `m`-th Hermite coefficient. -/
def HasIndicatorHermiteRank (G : ℝ → ℝ) (m : ℕ) : Prop :=
  Measurable G ∧ 1 ≤ m ∧
    (∀ q, 1 ≤ q → q < m → ∀ x : ℝ, hermiteCoeff (Set.indicator {z | G z ≤ x} 1) q = 0) ∧
    ∃ x : ℝ, hermiteCoeff (Set.indicator {z | G z ≤ x} 1) m ≠ 0

/-- Definitional expansion of `ProbabilityTheory.HasIndicatorHermiteRank`. -/
theorem hasIndicatorHermiteRank_def (G : ℝ → ℝ) (m : ℕ) :
    HasIndicatorHermiteRank G m =
      (Measurable G ∧ 1 ≤ m ∧
        (∀ q, 1 ≤ q → q < m → ∀ x : ℝ, hermiteCoeff (Set.indicator {z | G z ≤ x} 1) q = 0) ∧
        ∃ x : ℝ, hermiteCoeff (Set.indicator {z | G z ≤ x} 1) m ≠ 0) := rfl

/-- Logical characterization of `ProbabilityTheory.HasIndicatorHermiteRank`. -/
@[simp, grind =]
theorem hasIndicatorHermiteRank_iff (G : ℝ → ℝ) (m : ℕ) :
    HasIndicatorHermiteRank G m ↔
      Measurable G ∧ 1 ≤ m ∧
        (∀ q, 1 ≤ q → q < m → ∀ x : ℝ, hermiteCoeff (Set.indicator {z | G z ≤ x} 1) q = 0) ∧
        ∃ x : ℝ, hermiteCoeff (Set.indicator {z | G z ≤ x} 1) m ≠ 0 := Iff.rfl

namespace HasIndicatorHermiteRank

variable {G : ℝ → ℝ} {m : ℕ}

/-- The transform `G` having indicator Hermite rank `m` is measurable. -/
theorem measurable (h : HasIndicatorHermiteRank G m) : Measurable G := h.1

/-- Every indicator Hermite rank is at least `1`. -/
theorem one_le (h : HasIndicatorHermiteRank G m) : 1 ≤ m := h.2.1

/-- All sublevel-indicator Hermite coefficients of degree `1 ≤ q < m` vanish. -/
theorem hermiteCoeff_eq_zero (h : HasIndicatorHermiteRank G m) {q : ℕ} (hq1 : 1 ≤ q)
    (hqm : q < m) (x : ℝ) : hermiteCoeff (Set.indicator {z | G z ≤ x} 1) q = 0 :=
  h.2.2.1 q hq1 hqm x

/-- All interval sublevel-indicator Hermite coefficients of degree `1 ≤ q < m` vanish. -/
theorem hermiteCoeff_sublevel_sub_eq_zero (h : HasIndicatorHermiteRank G m) {q : ℕ} (hq1 : 1 ≤ q)
    (hqm : q < m) {x y : ℝ} (hxy : x ≤ y) :
    hermiteCoeff (Set.indicator {z | x < G z ∧ G z ≤ y} 1) q = 0 := by
  rw [hermiteCoeff_sublevel_sub h.measurable hxy q,
    h.hermiteCoeff_eq_zero hq1 hqm y, h.hermiteCoeff_eq_zero hq1 hqm x, sub_self]

/-- At indicator Hermite rank `m`, at least one level `x` has a nonzero `m`-th coefficient. -/
theorem exists_ne_zero (h : HasIndicatorHermiteRank G m) :
    ∃ x : ℝ, hermiteCoeff (Set.indicator {z | G z ≤ x} 1) m ≠ 0 := h.2.2.2

/-- Uniqueness of the indicator Hermite rank. -/
theorem unique {m₁ m₂ : ℕ} (h₁ : HasIndicatorHermiteRank G m₁)
    (h₂ : HasIndicatorHermiteRank G m₂) : m₁ = m₂ := by
  rcases lt_trichotomy m₁ m₂ with hlt | heq | hgt
  · obtain ⟨x, hx⟩ := h₁.exists_ne_zero; exact absurd (h₂.hermiteCoeff_eq_zero h₁.one_le hlt x) hx
  · exact heq
  · obtain ⟨x, hx⟩ := h₂.exists_ne_zero; exact absurd (h₁.hermiteCoeff_eq_zero h₂.one_le hgt x) hx

end HasIndicatorHermiteRank

/-- Positive witness: the identity function `id : ℝ → ℝ` has indicator Hermite rank `1`. -/
theorem hasIndicatorHermiteRank_id : HasIndicatorHermiteRank id 1 :=
  ⟨measurable_id, le_refl 1, fun _ _ _ _ ↦ by omega, 0,
    hermiteCoeff_indicator_ne_zero_of_neg_bound measurableSet_Iic
      (a := -2) (b := -1) (c := 1) (by norm_num) zero_lt_one
      (fun _ hz ↦ by simpa using Set.mem_ofPred_eq.mp hz)
      (fun _ hz ↦ Set.mem_ofPred_eq.mpr (by linarith [hz.2]))
      (fun _ hz ↦ by simp only [Polynomial.hermite_one, Polynomial.aeval_X]; linarith [hz.2])⟩

/-- Positive witness: the square function `x ↦ x ^ 2` has indicator Hermite rank `2`. -/
theorem hasIndicatorHermiteRank_sq : HasIndicatorHermiteRank (fun x : ℝ ↦ x ^ 2) 2 := by
  refine ⟨by fun_prop, by omega, fun q hq1 hq2 x ↦ ?_, 1, ?_⟩
  · obtain rfl : q = 1 := by omega
    have hodd : Function.Odd (fun z : ℝ ↦ Set.indicator {z : ℝ | z ^ 2 ≤ x} (1 : ℝ → ℝ) z *
        Polynomial.aeval z (Polynomial.hermite 1)) := fun z ↦ by
      by_cases hz : z ^ 2 ≤ x <;> simp [Set.indicator, hz]
    simpa [hermiteCoeff_apply, integral_id_gaussianReal] using
      IsGaussian.integral_comp_sub_eq_zero_of_odd (gaussianReal 0 1) hodd
  · have hH2 : ∀ z : ℝ, Polynomial.aeval z (Polynomial.hermite 2) = z ^ 2 - 1 := fun z ↦ by
      simp [Polynomial.hermite_succ]; ring
    exact hermiteCoeff_indicator_ne_zero_of_neg_bound
      (measurableSet_le (by fun_prop) measurable_const)
      (a := -1 / 2) (b := 1 / 2) (c := 3 / 4) (by norm_num) (by norm_num)
      (fun z hz ↦ by rw [hH2]; linarith [Set.mem_ofPred_eq.mp hz])
      (fun _ hz ↦ Set.mem_ofPred_eq.mpr (by nlinarith [hz.1, hz.2]))
      (fun z hz ↦ by rw [hH2]; nlinarith [hz.1, hz.2])

/-- Negative witness: no constant function has an indicator Hermite rank. -/
theorem not_hasIndicatorHermiteRank_const (c : ℝ) (m : ℕ) :
    ¬ HasIndicatorHermiteRank (fun _ ↦ c) m := by
  intro h; have hm0 : m ≠ 0 := by have := h.one_le; omega
  obtain ⟨x, hx⟩ := h.exists_ne_zero; apply hx
  by_cases hcx : c ≤ x
  · rw [show Set.indicator {z : ℝ | c ≤ x} (1 : ℝ → ℝ) = fun _ ↦ 1 from by ext; simp [hcx],
      hermiteCoeff_const, ite_eq_right hm0]
  · rw [show Set.indicator {z : ℝ | c ≤ x} (1 : ℝ → ℝ) = fun _ ↦ 0 from by ext; simp [hcx],
      hermiteCoeff_const, ite_eq_right hm0]

end IndicatorHermiteRank

/-! ### 4. Parseval Identities, Summability, and Sublevel-Indicator Bessel Bounds -/

section ParsevalAndBessel

private lemma integral_normHermite_mul_toLp_eq {f : ℝ → ℝ}
    (hf : MemLp f 2 (gaussianReal 0 1)) (q : ℕ) :
    ∫ x : ℝ, (algebraMap ℝ ℝ) (Polynomial.aeval x (Polynomial.hermite q) /
        Real.sqrt (q.factorial : ℝ)) * (hf.toLp f) x ∂(gaussianReal 0 1) =
      hermiteCoeff f q / Real.sqrt (q.factorial : ℝ) := by
  rw [hermiteCoeff_apply, ← integral_div]
  refine integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ ?_)
  simp only [Algebra.algebraMap_self, RingHom.id_apply, hx]; ring

private lemma norm_sq_integral_normHermite_mul_toLp_eq {f : ℝ → ℝ}
    (hf : MemLp f 2 (gaussianReal 0 1)) (q : ℕ) :
    ‖∫ x : ℝ, (algebraMap ℝ ℝ) (Polynomial.aeval x (Polynomial.hermite q) /
        Real.sqrt (q.factorial : ℝ)) * (hf.toLp f) x ∂(gaussianReal 0 1)‖ ^ 2 =
      hermiteCoeff f q ^ 2 / (q.factorial : ℝ) := by
  rw [integral_normHermite_mul_toLp_eq hf q, Real.norm_eq_abs, sq_abs, div_pow,
    Real.sq_sqrt (Nat.cast_nonneg q.factorial)]

/-- Square-summability of normalized Hermite coefficients `J_q(f)^2 / q!` for every
`f ∈ L²(gaussianReal 0 1)`. -/
theorem summable_hermiteCoeff_sq_div_factorial {f : ℝ → ℝ}
    (hf : MemLp f 2 (gaussianReal 0 1)) :
    Summable fun q : ℕ ↦ hermiteCoeff f q ^ 2 / (q.factorial : ℝ) := by
  simpa only [norm_sq_integral_normHermite_mul_toLp_eq hf] using
    TauCeti.summable_norm_sq_integral_hermite_mul_gaussianReal (hf.toLp f)

/-- **Gaussian Hermite Parseval identity**: for every `f ∈ L²(gaussianReal 0 1)`,
`∑' q, J_q(f)^2 / q! = ∫ x, f x ^ 2 ∂(gaussianReal 0 1)`. -/
theorem tsum_hermiteCoeff_sq_div_factorial_eq_integral_sq {f : ℝ → ℝ}
    (hf : MemLp f 2 (gaussianReal 0 1)) :
    ∑' q : ℕ, hermiteCoeff f q ^ 2 / (q.factorial : ℝ) = ∫ x, f x ^ 2 ∂(gaussianReal 0 1) := by
  have hparseval := TauCeti.tsum_norm_sq_integral_hermite_mul_gaussianReal (hf.toLp f)
  simp only [norm_sq_integral_normHermite_mul_toLp_eq hf] at hparseval
  rw [hparseval, ← Lp.integral_norm_sq_eq_norm_sq]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ by
    dsimp only; rw [hx, Real.norm_eq_abs, sq_abs])

/-- Tail Bessel inequality: for every `f ∈ L²(gaussianReal 0 1)` and `k : ℕ`,
`∑' q, J_{q + k}(f)^2 / (q + k)! ≤ ∫ x, f x ^ 2 ∂(gaussianReal 0 1)`. -/
theorem tsum_hermiteCoeff_tail_sq_div_factorial_le {f : ℝ → ℝ}
    (hf : MemLp f 2 (gaussianReal 0 1)) (k : ℕ) :
    ∑' q : ℕ, hermiteCoeff f (q + k) ^ 2 / ((q + k).factorial : ℝ) ≤
      ∫ x, f x ^ 2 ∂(gaussianReal 0 1) := by
  have hsplit := (summable_hermiteCoeff_sq_div_factorial hf).sum_add_tsum_nat_add k
  rw [tsum_hermiteCoeff_sq_div_factorial_eq_integral_sq hf] at hsplit
  have hnonneg : 0 ≤ ∑ i ∈ Finset.range k, hermiteCoeff f i ^ 2 / (i.factorial : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  linarith

/-- Absolute summability of the Mehler–Hermite covariance series
`q ↦ (J_q(f) * J_q(g) / q!) * ρ ^ q` for all `f, g ∈ L²(gaussianReal 0 1)` and `|ρ| ≤ 1`. -/
theorem summable_hermiteCoeff_mul_pow {f g : ℝ → ℝ}
    (hf : MemLp f 2 (gaussianReal 0 1)) (hg : MemLp g 2 (gaussianReal 0 1))
    {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    Summable fun q : ℕ ↦ (hermiteCoeff f q * hermiteCoeff g q / (q.factorial : ℝ)) * ρ ^ q := by
  have hdom : Summable fun q : ℕ ↦
      (1 / 2 : ℝ) * (hermiteCoeff f q ^ 2 / (q.factorial : ℝ) +
        hermiteCoeff g q ^ 2 / (q.factorial : ℝ)) :=
    ((summable_hermiteCoeff_sq_div_factorial hf).add
      (summable_hermiteCoeff_sq_div_factorial hg)).mul_left (1 / 2)
  refine Summable.of_norm_bounded hdom fun q ↦ ?_
  have hfac : (0 : ℝ) < (q.factorial : ℝ) := Nat.cast_pos.mpr q.factorial_pos
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_of_pos hfac, abs_pow]
  have hamgm : |hermiteCoeff f q| * |hermiteCoeff g q| ≤
      (hermiteCoeff f q ^ 2 + hermiteCoeff g q ^ 2) / 2 := by
    nlinarith [sq_nonneg (|hermiteCoeff f q| - |hermiteCoeff g q|),
      sq_abs (hermiteCoeff f q), sq_abs (hermiteCoeff g q)]
  calc |hermiteCoeff f q| * |hermiteCoeff g q| / (q.factorial : ℝ) * |ρ| ^ q
    _ ≤ |hermiteCoeff f q| * |hermiteCoeff g q| / (q.factorial : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg ρ) hρ)
        (div_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hfac.le)
    _ ≤ ((hermiteCoeff f q ^ 2 + hermiteCoeff g q ^ 2) / 2) / (q.factorial : ℝ) := by
      rw [mul_one]; exact div_le_div_of_nonneg_right hamgm hfac.le
    _ = (1 / 2 : ℝ) * (hermiteCoeff f q ^ 2 / (q.factorial : ℝ) +
          hermiteCoeff g q ^ 2 / (q.factorial : ℝ)) := by ring

/-- Tail Bessel inequality for interval sublevel indicators `1_{x < G ≤ y}`: for any measurable
`G : ℝ → ℝ`, any thresholds `x, y : ℝ`, and any tail index `k : ℕ`,
`∑' q, J_{q + k}(1_{x < G ≤ y})^2 / (q + k)! ≤ (gaussianReal 0 1).real {z | x < G z ∧ G z ≤ y}`. -/
theorem tsum_hermiteCoeff_sublevel_sub_tail_sq_div_factorial_le {G : ℝ → ℝ} (hG : Measurable G)
    (x y : ℝ) (k : ℕ) :
    ∑' q : ℕ, hermiteCoeff (Set.indicator {z | x < G z ∧ G z ≤ y} 1) (q + k) ^ 2 /
        ((q + k).factorial : ℝ) ≤ (gaussianReal 0 1).real {z | x < G z ∧ G z ≤ y} := by
  have hs : MeasurableSet {z : ℝ | x < G z ∧ G z ≤ y} :=
    (measurableSet_lt measurable_const hG).inter (measurableSet_le hG measurable_const)
  have hle := tsum_hermiteCoeff_tail_sq_div_factorial_le (memLp_two_indicator_one hs) k
  have hsq : (fun z : ℝ ↦ Set.indicator {z | x < G z ∧ G z ≤ y} (1 : ℝ → ℝ) z ^ 2) =
      Set.indicator {z | x < G z ∧ G z ≤ y} (1 : ℝ → ℝ) := by
    ext z; by_cases hz : x < G z ∧ G z ≤ y <;> simp [Set.indicator, hz]
  rwa [hsq, integral_indicator_one hs] at hle

/-- Bessel inequality for interval sublevel indicators `1_{x < G ≤ y}` starting at degree `1`:
`∑' q, J_{q + 1}(1_{x < G ≤ y})^2 / (q + 1)! ≤ (gaussianReal 0 1).real {z | x < G z ∧ G z ≤ y}`. -/
theorem tsum_hermiteCoeff_sublevel_sub_sq_div_factorial_le {G : ℝ → ℝ} (hG : Measurable G)
    (x y : ℝ) :
    ∑' q : ℕ, hermiteCoeff (Set.indicator {z | x < G z ∧ G z ≤ y} 1) (q + 1) ^ 2 /
        ((q + 1).factorial : ℝ) ≤ (gaussianReal 0 1).real {z | x < G z ∧ G z ≤ y} :=
  tsum_hermiteCoeff_sublevel_sub_tail_sq_div_factorial_le hG x y 1

end ParsevalAndBessel

/-! ### 5. Bivariate Mehler–Hermite Covariance Identities and Remainder Bound -/

section BivariateMehler

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}

private lemma integral_linear_sq_of_bivariateGaussian
    (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hX2 : ∫ ω, X ω ^ 2 ∂P = 1) (hY2 : ∫ ω, Y ω ^ 2 ∂P = 1) (a b : ℝ) :
    ∫ ω, (a * X ω + b * Y ω) ^ 2 ∂P = a ^ 2 + b ^ 2 + 2 * a * b * ∫ ω, X ω * Y ω ∂P := by
  have hX2i : Integrable (fun ω ↦ a ^ 2 * X ω ^ 2) P := hXY.fst.memLp_two.integrable_sq.const_mul _
  have hY2i : Integrable (fun ω ↦ b ^ 2 * Y ω ^ 2) P := hXY.snd.memLp_two.integrable_sq.const_mul _
  have hXYi : Integrable (fun ω ↦ (2 * a * b) * (X ω * Y ω)) P :=
    (hXY.fst.memLp_two.integrable_mul hXY.snd.memLp_two).const_mul _
  have hdiag : (∫ ω, (a ^ 2 * X ω ^ 2 + b ^ 2 * Y ω ^ 2) ∂P) = a ^ 2 + b ^ 2 := by
    rw [integral_add hX2i hY2i, integral_const_mul, integral_const_mul, hX2, hY2]; ring
  calc ∫ ω, (a * X ω + b * Y ω) ^ 2 ∂P
    _ = ∫ ω, ((a ^ 2 * X ω ^ 2 + b ^ 2 * Y ω ^ 2) + (2 * a * b) * (X ω * Y ω)) ∂P := by
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)
    _ = ∫ ω, (a ^ 2 * X ω ^ 2 + b ^ 2 * Y ω ^ 2) ∂P +
          ∫ ω, (2 * a * b) * (X ω * Y ω) ∂P := integral_add (hX2i.add hY2i) hXYi
    _ = a ^ 2 + b ^ 2 + 2 * a * b * ∫ ω, X ω * Y ω ∂P := by rw [hdiag, integral_const_mul]

/-- Cauchy–Schwarz correlation bound: for any standard bivariate Gaussian pair `(X, Y)` with
unit second moments, `|∫ ω, X ω * Y ω ∂P| ≤ 1`. -/
theorem abs_integral_mul_le_one_of_bivariateGaussian
    (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hX2 : ∫ ω, X ω ^ 2 ∂P = 1) (hY2 : ∫ ω, Y ω ^ 2 ∂P = 1) :
    |∫ ω, X ω * Y ω ∂P| ≤ 1 := by
  have h1 : 0 ≤ ∫ ω, (1 * X ω + 1 * Y ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∫ ω, (1 * X ω + (-1) * Y ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  rw [integral_linear_sq_of_bivariateGaussian hXY hX2 hY2] at h1 h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Canonical Cholesky representation of the joint law of a standard bivariate Gaussian pair:
if `(X, Y)` is jointly Gaussian with zero means, unit second moments, and correlation
`ρ = ∫ X * Y ∂P`, then `(X, Y)` has the law of `(U, ρ * U + √(1 - ρ^2) * V)` for independent
standard Gaussians `U, V ~ gaussianReal 0 1`. -/
theorem hasLaw_pair_of_bivariateGaussian
    (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hX0 : ∫ ω, X ω ∂P = 0) (hY0 : ∫ ω, Y ω ∂P = 0)
    (hX2 : ∫ ω, X ω ^ 2 ∂P = 1) (hY2 : ∫ ω, Y ω ^ 2 ∂P = 1) :
    HasLaw (fun ω ↦ (X ω, Y ω))
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ ↦
        (p.1, (∫ ω, X ω * Y ω ∂P) * p.1 + Real.sqrt (1 - (∫ ω, X ω * Y ω ∂P) ^ 2) * p.2))) P := by
  have := hXY.isProbabilityMeasure
  set ρ : ℝ := ∫ ω, X ω * Y ω ∂P
  have hρ2 : ρ ^ 2 ≤ 1 := by
    have hpow := pow_le_one₀ (n := 2) (abs_nonneg ρ)
      (abs_integral_mul_le_one_of_bivariateGaussian hXY hX2 hY2)
    rwa [sq_abs] at hpow
  set σ : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hσ2 : ρ ^ 2 + σ ^ 2 = 1 := by dsimp only [σ]; linarith [Real.sq_sqrt (sub_nonneg.mpr hρ2)]
  refine ⟨hXY.aemeasurable, ?_⟩
  apply Measure.ext_of_charFunDual; ext L
  rw [hXY.charFunDual_map_eq_fun L, charFunDual_apply, integral_map (by fun_prop) (by fun_prop)]
  set t₁ : ℝ := L (1, 0); set t₂ : ℝ := L (0, 1)
  have hL_eq : ∀ a b : ℝ, L (a, b) = t₁ * a + t₂ * b := fun a b ↦ by
    have hab : ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) := by ext <;> simp
    rw [hab, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm a, mul_comm b]
  have hL_mean : ∫ ω, L (X ω, Y ω) ∂P = 0 := by
    rw [show (fun ω ↦ L (X ω, Y ω)) = fun ω ↦ t₁ * X ω + t₂ * Y ω from funext fun ω ↦ hL_eq _ _,
      integral_add (hXY.fst.integrable.const_mul t₁) (hXY.snd.integrable.const_mul t₂),
      integral_const_mul, integral_const_mul, hX0, hY0]; ring
  have hL_var : Var[fun ω ↦ L (X ω, Y ω); P] = (t₁ + t₂ * ρ) ^ 2 + (t₂ * σ) ^ 2 := by
    have haemeas : AEMeasurable (fun ω ↦ L (X ω, Y ω)) P :=
      L.continuous.measurable.comp_aemeasurable hXY.aemeasurable
    rw [variance_of_integral_eq_zero haemeas hL_mean,
      show (fun ω ↦ L (X ω, Y ω) ^ 2) = fun ω ↦ (t₁ * X ω + t₂ * Y ω) ^ 2 from
        funext fun ω ↦ by rw [hL_eq],
      integral_linear_sq_of_bivariateGaussian hXY hX2 hY2 t₁ t₂]
    linear_combination -t₂ ^ 2 * hσ2
  have hrhs : (fun p : ℝ × ℝ ↦ Complex.exp (↑(L (p.1, ρ * p.1 + σ * p.2)) * Complex.I)) =
      fun p : ℝ × ℝ ↦ Complex.exp (↑(t₁ + t₂ * ρ) * ↑p.1 * Complex.I) *
        Complex.exp (↑(t₂ * σ) * ↑p.2 * Complex.I) := by
    ext p; rw [hL_eq, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hL_mean, hL_var, hrhs, integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
      (fun u : ℝ ↦ Complex.exp (↑(t₁ + t₂ * ρ) * ↑u * Complex.I))
      (fun v : ℝ ↦ Complex.exp (↑(t₂ * σ) * ↑v * Complex.I)),
    ← charFun_apply_real, ← charFun_apply_real,
    charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
  congr 1; simp [mul_comm]; ring

/-- **Bivariate Mehler–Hermite polynomial pairing**: for a standard bivariate Gaussian pair
`(X, Y)` with zero means, unit second moments, and correlation `ρ = ∫ X * Y ∂P`,
`∫ ω, H_p(X ω) * H_q(Y ω) ∂P = if p = q then p! * ρ ^ p else 0`. -/
theorem integral_hermite_mul_hermite_of_bivariateGaussian
    (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hX0 : ∫ ω, X ω ∂P = 0) (hY0 : ∫ ω, Y ω ∂P = 0)
    (hX2 : ∫ ω, X ω ^ 2 ∂P = 1) (hY2 : ∫ ω, Y ω ^ 2 ∂P = 1) (p q : ℕ) :
    ∫ ω, Polynomial.aeval (X ω) (Polynomial.hermite p) *
        Polynomial.aeval (Y ω) (Polynomial.hermite q) ∂P =
      if p = q then (p.factorial : ℝ) * (∫ ω, X ω * Y ω ∂P) ^ p else 0 := by
  have hρ_mem : ∫ ω, X ω * Y ω ∂P ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le.mp (abs_integral_mul_le_one_of_bivariateGaussian hXY hX2 hY2)
  have hlaw := hasLaw_pair_of_bivariateGaussian hXY hX0 hY0 hX2 hY2
  rw [hlaw.integral_hermite_mul_hermite_of_correlated hρ_mem p q]
  by_cases h : p = q <;> simp [h]

private lemma compMeasurePreserving_smul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {φ : α → β} (hφ : MeasurePreserving φ μ ν)
    (c : ℝ) (g : Lp ℝ 2 ν) :
    Lp.compMeasurePreserving φ hφ (c • g) = c • Lp.compMeasurePreserving φ hφ g := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (c • g) hφ,
    Lp.coeFn_smul c (Lp.compMeasurePreserving φ hφ g),
    (Lp.coeFn_smul c g).comp_tendsto hφ.quasiMeasurePreserving.tendsto_ae,
    Lp.coeFn_compMeasurePreserving g hφ] with x h1 h2 h3 h4
  simp only [Function.comp_apply, Pi.smul_apply] at h1 h2 h3 h4 ⊢; rw [h1, h2, h3, h4]

private lemma measurePreserving_fst_correlated (ρ : ℝ) :
    MeasurePreserving Prod.fst (((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2)))
      (gaussianReal 0 1) :=
  ⟨measurable_fst, by
    rw [Measure.map_map measurable_fst (by fun_prop)]
    exact (measurePreserving_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)).map_eq⟩

private lemma measurePreserving_snd_correlated {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    MeasurePreserving Prod.snd (((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2)))
      (gaussianReal 0 1) := by
  have hρ2 : ρ ^ 2 ≤ 1 := by
    have hpow := pow_le_one₀ (n := 2) (abs_nonneg ρ) (abs_le.mpr ⟨hρ.1, hρ.2⟩)
    rwa [sq_abs] at hpow
  refine ⟨measurable_snd, ?_⟩
  rw [Measure.map_map measurable_snd (by fun_prop)]
  exact TauCeti.Probability.gaussianReal_map_linear_combination ρ _
    (by rw [Real.sq_sqrt (sub_nonneg.mpr hρ2)]; ring)

private lemma integral_mul_correlated_eq_tsum {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    {f g : ℝ → ℝ} (hf : MemLp f 2 (gaussianReal 0 1)) (hg : MemLp g 2 (gaussianReal 0 1)) :
    ∫ q : ℝ × ℝ, f q.1 * g q.2 ∂(((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2))) =
      ∑' q : ℕ, (hermiteCoeff f q * hermiteCoeff g q / (q.factorial : ℝ)) * ρ ^ q := by
  set T : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2)
  set μ : Measure (ℝ × ℝ) := ((gaussianReal 0 1).prod (gaussianReal 0 1)).map T
  have hmp1 := measurePreserving_fst_correlated ρ
  have hmp2 := measurePreserving_snd_correlated hρ
  let U₁ : Lp ℝ 2 (gaussianReal 0 1) →+ Lp ℝ 2 μ := Lp.compMeasurePreserving Prod.fst hmp1
  let U₂ : Lp ℝ 2 (gaussianReal 0 1) →+ Lp ℝ 2 μ := Lp.compMeasurePreserving Prod.snd hmp2
  let b := TauCeti.gaussianHermiteHilbertBasis ℝ
  have hinner_basis : ∀ m n : ℕ, inner ℝ (U₁ (b m)) (U₂ (b n)) = if m = n then ρ ^ m else 0 := by
    intro m n; rw [MeasureTheory.L2.inner_def]
    have hcongr : (fun q : ℝ × ℝ ↦ inner ℝ ((U₁ (b m)) q) ((U₂ (b n)) q)) =ᵐ[μ]
        fun q : ℝ × ℝ ↦ (Real.sqrt (m.factorial : ℝ) * Real.sqrt (n.factorial : ℝ))⁻¹ *
          (Polynomial.aeval q.1 (Polynomial.hermite m) *
            Polynomial.aeval q.2 (Polynomial.hermite n)) := by
      filter_upwards [Lp.coeFn_compMeasurePreserving (b m) hmp1,
        Lp.coeFn_compMeasurePreserving (b n) hmp2,
        (TauCeti.coeFn_gaussianHermiteHilbertBasis ℝ m).comp_tendsto
          hmp1.quasiMeasurePreserving.tendsto_ae,
        (TauCeti.coeFn_gaussianHermiteHilbertBasis ℝ n).comp_tendsto
          hmp2.quasiMeasurePreserving.tendsto_ae] with q h1 h2 hm hn
      simp only [U₁, U₂, b, Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply,
        RCLike.inner_apply, conj_trivial] at h1 h2 hm hn ⊢
      rw [h1, h2, hm, hn]; ring
    rw [integral_congr_ae hcongr, integral_const_mul,
      integral_map (by fun_prop : Measurable T).aemeasurable (by fun_prop),
      integral_hermite_mul_correlated_gaussianReal hρ m n]
    split_ifs with hmn
    · subst hmn; have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr m.factorial_pos
      rw [Real.mul_self_sqrt hfac.le, ← mul_assoc, inv_mul_cancel₀ hfac.ne', one_mul]
    · simp
  let F := hf.toLp f; let G := hg.toLp g
  have hF_sum : HasSum (fun m : ℕ ↦ (hermiteCoeff f m / Real.sqrt (m.factorial : ℝ)) • b m) F :=
    (TauCeti.hasSum_gaussianHermite_expansion F).congr_fun fun m ↦
      congrArg (· • b m) (integral_normHermite_mul_toLp_eq hf m).symm
  have hG_sum : HasSum (fun n : ℕ ↦ (hermiteCoeff g n / Real.sqrt (n.factorial : ℝ)) • b n) G :=
    (TauCeti.hasSum_gaussianHermite_expansion G).congr_fun fun n ↦
      congrArg (· • b n) (integral_normHermite_mul_toLp_eq hg n).symm
  have hinner_single : ∀ m : ℕ,
      inner ℝ (U₁ (b m)) (U₂ G) = (hermiteCoeff g m / Real.sqrt (m.factorial : ℝ)) * ρ ^ m := by
    intro m
    have hUG : HasSum
        (fun n : ℕ ↦ (hermiteCoeff g n / Real.sqrt (n.factorial : ℝ)) • U₂ (b n)) (U₂ G) :=
      (hG_sum.map U₂ (Lp.isometry_compMeasurePreserving hmp2).continuous).congr_fun fun _ ↦
        (compMeasurePreserving_smul hmp2 _ _).symm
    have hL' : HasSum
        (fun n : ℕ ↦ if n = m then (hermiteCoeff g m / Real.sqrt (m.factorial : ℝ)) * ρ ^ m else 0)
        (inner ℝ (U₁ (b m)) (U₂ G)) := by
      refine (hUG.map (innerSL ℝ (U₁ (b m))).toAddMonoidHom
        (innerSL ℝ (U₁ (b m))).continuous).congr_fun fun n ↦ ?_
      change _ = inner ℝ (U₁ (b m)) _; rw [inner_smul_right, hinner_basis m n]
      rcases eq_or_ne n m with rfl | hne
      · simp
      · simp [hne, hne.symm]
    exact ((hasSum_ite_eq m _).unique hL').symm
  have hUF : HasSum
      (fun m : ℕ ↦ (hermiteCoeff f m / Real.sqrt (m.factorial : ℝ)) • U₁ (b m)) (U₁ F) :=
    (hF_sum.map U₁ (Lp.isometry_compMeasurePreserving hmp1).continuous).congr_fun fun _ ↦
      (compMeasurePreserving_smul hmp1 _ _).symm
  have houter : HasSum
      (fun m : ℕ ↦ inner ℝ (U₂ G) ((hermiteCoeff f m / Real.sqrt (m.factorial : ℝ)) • U₁ (b m)))
      (inner ℝ (U₂ G) (U₁ F)) :=
    hUF.map (innerSL ℝ (U₂ G)).toAddMonoidHom (innerSL ℝ (U₂ G)).continuous
  have hseries : HasSum
      (fun m : ℕ ↦ (hermiteCoeff f m * hermiteCoeff g m / (m.factorial : ℝ)) * ρ ^ m)
      (inner ℝ (U₂ G) (U₁ F)) := by
    refine houter.congr_fun fun m ↦ ?_
    rw [inner_smul_right, real_inner_comm (U₁ (b m)) (U₂ G), hinner_single m,
      ← mul_assoc, div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg m.factorial)]
  have hlhs : ∫ q : ℝ × ℝ, f q.1 * g q.2 ∂μ = inner ℝ (U₂ G) (U₁ F) := by
    rw [MeasureTheory.L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving F hmp1, Lp.coeFn_compMeasurePreserving G hmp2,
      hf.coeFn_toLp.comp_tendsto hmp1.quasiMeasurePreserving.tendsto_ae,
      hg.coeFn_toLp.comp_tendsto hmp2.quasiMeasurePreserving.tendsto_ae] with q h1 h2 hf' hg'
    simp only [U₁, U₂, F, G, Function.comp_apply, RCLike.inner_apply, conj_trivial]
      at h1 h2 hf' hg' ⊢
    rw [h1, h2, hf', hg']
  rw [hlhs, hseries.tsum_eq]

/-- **Bivariate Mehler–Hermite covariance expansion**: for a standard bivariate Gaussian pair
`(X, Y)` with zero means, unit second moments, and correlation `ρ = ∫ X * Y ∂P`, and any
`f, g ∈ L²(gaussianReal 0 1)`,
`∫ ω, f (X ω) * g (Y ω) ∂P = ∑' q, (J_q(f) * J_q(g) / q!) * ρ ^ q`. -/
theorem integral_mul_eq_tsum_hermiteCoeff_of_bivariateGaussian
    (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hX0 : ∫ ω, X ω ∂P = 0) (hY0 : ∫ ω, Y ω ∂P = 0)
    (hX2 : ∫ ω, X ω ^ 2 ∂P = 1) (hY2 : ∫ ω, Y ω ^ 2 ∂P = 1)
    {f g : ℝ → ℝ} (hf : MemLp f 2 (gaussianReal 0 1)) (hg : MemLp g 2 (gaussianReal 0 1)) :
    ∫ ω, f (X ω) * g (Y ω) ∂P =
      ∑' q : ℕ,
        (hermiteCoeff f q * hermiteCoeff g q / (q.factorial : ℝ)) * (∫ ω, X ω * Y ω ∂P) ^ q := by
  set ρ : ℝ := ∫ ω, X ω * Y ω ∂P
  have hρ_mem : ρ ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le.mp (abs_integral_mul_le_one_of_bivariateGaussian hXY hX2 hY2)
  have haesm : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ f q.1 * g q.2)
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2))) :=
    (hf.aestronglyMeasurable.comp_measurePreserving (measurePreserving_fst_correlated ρ)).mul
      (hg.aestronglyMeasurable.comp_measurePreserving (measurePreserving_snd_correlated hρ_mem))
  have hcomp : ∫ ω, f (X ω) * g (Y ω) ∂P = ∫ q : ℝ × ℝ, f q.1 * g q.2
      ∂(((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2))) :=
    (hasLaw_pair_of_bivariateGaussian hXY hX0 hY0 hX2 hY2).integral_comp
      (f := fun q : ℝ × ℝ ↦ f q.1 * g q.2) haesm
  rw [hcomp, integral_mul_correlated_eq_tsum hρ_mem hf hg]

/-- **Centered bivariate Mehler–Hermite covariance expansion**: for a standard bivariate Gaussian
pair `(X, Y)` and `f, g ∈ L²(gaussianReal 0 1)`,
`∫ ω, (f (X ω) - E[f]) * (g (Y ω) - E[g]) ∂P = ∑' q, (J_{q+1}(f) * J_{q+1}(g) / (q+1)!) * ρ^(q+1)`.
-/
theorem integral_centered_mul_eq_tsum_hermiteCoeff_of_bivariateGaussian
    (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hX0 : ∫ ω, X ω ∂P = 0) (hY0 : ∫ ω, Y ω ∂P = 0)
    (hX2 : ∫ ω, X ω ^ 2 ∂P = 1) (hY2 : ∫ ω, Y ω ^ 2 ∂P = 1)
    {f g : ℝ → ℝ} (hf : MemLp f 2 (gaussianReal 0 1)) (hg : MemLp g 2 (gaussianReal 0 1)) :
    ∫ ω, (f (X ω) - ∫ x, f x ∂(gaussianReal 0 1)) *
        (g (Y ω) - ∫ x, g x ∂(gaussianReal 0 1)) ∂P =
      ∑' q : ℕ,
        (hermiteCoeff f (q + 1) * hermiteCoeff g (q + 1) / ((q + 1).factorial : ℝ)) *
          (∫ ω, X ω * Y ω ∂P) ^ (q + 1) := by
  set f₀ : ℝ → ℝ := fun z ↦ f z - ∫ x, f x ∂(gaussianReal 0 1)
  set g₀ : ℝ → ℝ := fun z ↦ g z - ∫ x, g x ∂(gaussianReal 0 1)
  have hf₀ : MemLp f₀ 2 (gaussianReal 0 1) := hf.sub (memLp_const _)
  have hg₀ : MemLp g₀ 2 (gaussianReal 0 1) := hg.sub (memLp_const _)
  have hf₀_zero : hermiteCoeff f₀ 0 = 0 := by
    rw [hermiteCoeff_sub hf (memLp_const _), hermiteCoeff_zero, hermiteCoeff_const]; simp
  have hf₀_succ : ∀ q : ℕ, hermiteCoeff f₀ (q + 1) = hermiteCoeff f (q + 1) := fun q ↦ by
    rw [hermiteCoeff_sub hf (memLp_const _), hermiteCoeff_const]; simp
  have hg₀_succ : ∀ q : ℕ, hermiteCoeff g₀ (q + 1) = hermiteCoeff g (q + 1) := fun q ↦ by
    rw [hermiteCoeff_sub hg (memLp_const _), hermiteCoeff_const]; simp
  have hsum := summable_hermiteCoeff_mul_pow hf₀ hg₀
    (abs_integral_mul_le_one_of_bivariateGaussian hXY hX2 hY2)
  rw [integral_mul_eq_tsum_hermiteCoeff_of_bivariateGaussian hXY hX0 hY0 hX2 hY2 hf₀ hg₀,
    hsum.tsum_eq_zero_add]
  simp only [hf₀_zero, zero_mul, zero_div, zero_add, hf₀_succ, hg₀_succ]

/-- Tail covariance bound for any `f ∈ L²(gaussianReal 0 1)` whose Hermite coefficients vanish
strictly below degree `k`:
`|∫ ω, f (X ω) * f (Y ω) ∂P| ≤ |ρ| ^ k * ∑' q, J_{q + k}(f)^2 / (q + k)!`. -/
theorem abs_integral_mul_le_pow_mul_tail_of_bivariateGaussian
    (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hX0 : ∫ ω, X ω ∂P = 0) (hY0 : ∫ ω, Y ω ∂P = 0)
    (hX2 : ∫ ω, X ω ^ 2 ∂P = 1) (hY2 : ∫ ω, Y ω ^ 2 ∂P = 1)
    {f : ℝ → ℝ} (hf : MemLp f 2 (gaussianReal 0 1)) {k : ℕ}
    (hvanish : ∀ q < k, hermiteCoeff f q = 0) :
    |∫ ω, f (X ω) * f (Y ω) ∂P| ≤
      |∫ ω, X ω * Y ω ∂P| ^ k *
        ∑' q : ℕ, hermiteCoeff f (q + k) ^ 2 / ((q + k).factorial : ℝ) := by
  set ρ : ℝ := ∫ ω, X ω * Y ω ∂P
  have hρ_abs : |ρ| ≤ 1 := abs_integral_mul_le_one_of_bivariateGaussian hXY hX2 hY2
  have hsum : Summable fun q : ℕ ↦ (hermiteCoeff f q ^ 2 / (q.factorial : ℝ)) * ρ ^ q := by
    simpa only [sq] using summable_hermiteCoeff_mul_pow hf hf hρ_abs
  have hshift : ∫ ω, f (X ω) * f (Y ω) ∂P =
      ∑' q : ℕ, (hermiteCoeff f (q + k) ^ 2 / ((q + k).factorial : ℝ)) * ρ ^ (q + k) := by
    rw [integral_mul_eq_tsum_hermiteCoeff_of_bivariateGaussian hXY hX0 hY0 hX2 hY2 hf hf]
    have hsplit := hsum.sum_add_tsum_nat_add k
    have hhead : ∑ i ∈ Finset.range k, (hermiteCoeff f i ^ 2 / (i.factorial : ℝ)) * ρ ^ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [hvanish i (Finset.mem_range.mp hi), zero_pow two_ne_zero, zero_div, zero_mul]
    rw [hhead, zero_add] at hsplit; simpa only [sq] using hsplit.symm
  have htail_sq : Summable fun q : ℕ ↦ hermiteCoeff f (q + k) ^ 2 / ((q + k).factorial : ℝ) :=
    (summable_hermiteCoeff_sq_div_factorial hf).comp_injective (add_left_injective k)
  have hterm_le : ∀ q : ℕ,
      ‖(hermiteCoeff f (q + k) ^ 2 / ((q + k).factorial : ℝ)) * ρ ^ (q + k)‖ ≤
        |ρ| ^ k * (hermiteCoeff f (q + k) ^ 2 / ((q + k).factorial : ℝ)) := fun q ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)),
      abs_pow, pow_add]
    have hnn : 0 ≤ |ρ| ^ k * (hermiteCoeff f (q + k) ^ 2 / ((q + k).factorial : ℝ)) :=
      mul_nonneg (pow_nonneg (abs_nonneg _) _) (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    simpa [mul_comm, mul_assoc, mul_left_comm] using
      mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg ρ) hρ_abs) hnn
  have htail_norm : Summable fun q : ℕ ↦
      ‖(hermiteCoeff f (q + k) ^ 2 / ((q + k).factorial : ℝ)) * ρ ^ (q + k)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (htail_sq.mul_left (|ρ| ^ k))
  rw [hshift]
  exact (norm_tsum_le_tsum_norm htail_norm).trans
    ((htail_norm.tsum_le_tsum hterm_le (htail_sq.mul_left (|ρ| ^ k))).trans_eq tsum_mul_left)

private lemma abs_integral_indicator_remainder_mul_le
    (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hX0 : ∫ ω, X ω ∂P = 0) (hY0 : ∫ ω, Y ω ∂P = 0)
    (hX2 : ∫ ω, X ω ^ 2 ∂P = 1) (hY2 : ∫ ω, Y ω ^ 2 ∂P = 1)
    {s : Set ℝ} (hs : MeasurableSet s) {m : ℕ} (hm : 1 ≤ m)
    (hzero : ∀ q, 1 ≤ q → q < m → hermiteCoeff (Set.indicator s 1) q = 0) :
    |∫ ω,
        (Set.indicator s (1 : ℝ → ℝ) (X ω) - (gaussianReal 0 1).real s -
          hermiteCoeff (Set.indicator s 1) m / (m.factorial : ℝ) *
            Polynomial.aeval (X ω) (Polynomial.hermite m)) *
        (Set.indicator s (1 : ℝ → ℝ) (Y ω) - (gaussianReal 0 1).real s -
          hermiteCoeff (Set.indicator s 1) m / (m.factorial : ℝ) *
            Polynomial.aeval (Y ω) (Polynomial.hermite m)) ∂P| ≤
      |∫ ω, X ω * Y ω ∂P| ^ (m + 1) * (gaussianReal 0 1).real s := by
  set I : ℝ → ℝ := Set.indicator s 1; set p : ℝ := (gaussianReal 0 1).real s
  set c : ℝ := hermiteCoeff I m / (m.factorial : ℝ)
  set R : ℝ → ℝ := fun u ↦ I u - p - c * Polynomial.aeval u (Polynomial.hermite m)
  have hI_mem : MemLp I 2 (gaussianReal 0 1) := memLp_two_indicator_one hs
  have hIp_mem : MemLp (fun u : ℝ ↦ I u - p) 2 (gaussianReal 0 1) := hI_mem.sub (memLp_const p)
  have hHm_mem : MemLp (fun u : ℝ ↦ c * Polynomial.aeval u (Polynomial.hermite m)) 2
      (gaussianReal 0 1) := (memLp_two_aeval_hermite_gaussianReal m).const_mul c
  have hR_coeff : ∀ q : ℕ, hermiteCoeff R q = hermiteCoeff I q - (if q = 0 then p else 0) -
      c * (if q = m then (m.factorial : ℝ) else 0) := fun q ↦ by
    rw [hermiteCoeff_sub hIp_mem hHm_mem, hermiteCoeff_sub hI_mem (memLp_const p),
      hermiteCoeff_const, hermiteCoeff_const_mul, hermiteCoeff_hermite]
  have hm_ne_zero : m ≠ 0 := by omega
  have hvanish : ∀ q < m + 1, hermiteCoeff R q = 0 := fun q hq ↦ by
    rw [hR_coeff q]
    rcases eq_or_ne q 0 with rfl | hq0
    · simp only [↓reduceIte, ite_eq_right hm_ne_zero.symm, mul_zero, sub_zero]
      rw [hermiteCoeff_indicator_zero hs, sub_self]
    · rcases eq_or_ne q m with rfl | hqm
      · simp only [ite_eq_right hm_ne_zero, sub_zero, ↓reduceIte, c]
        rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.factorial_ne_zero), sub_self]
      · simp only [ite_eq_right hq0, ite_eq_right hqm, mul_zero, sub_zero]
        exact hzero q (Nat.one_le_iff_ne_zero.mpr hq0) (by omega)
  have htail_eq : ∀ q : ℕ, hermiteCoeff R (q + (m + 1)) = hermiteCoeff I (q + (m + 1)) := fun q ↦ by
    rw [hR_coeff (q + (m + 1))]; simp [ite_eq_right (show q + (m + 1) ≠ m by omega)]
  have hI_tail : ∑' q : ℕ, hermiteCoeff I (q + (m + 1)) ^ 2 /
      ((q + (m + 1)).factorial : ℝ) ≤ p := by
    have hle := tsum_hermiteCoeff_tail_sq_div_factorial_le hI_mem (m + 1)
    have hsq : (fun z : ℝ ↦ I z ^ 2) = I := by ext z; by_cases hz : z ∈ s <;> simp [I, hz]
    rwa [hsq, integral_indicator_one hs] at hle
  calc |∫ ω, R (X ω) * R (Y ω) ∂P|
    _ ≤ |∫ ω, X ω * Y ω ∂P| ^ (m + 1) *
          ∑' q : ℕ, hermiteCoeff R (q + (m + 1)) ^ 2 / ((q + (m + 1)).factorial : ℝ) :=
      abs_integral_mul_le_pow_mul_tail_of_bivariateGaussian hXY hX0 hY0 hX2 hY2
        (hIp_mem.sub hHm_mem) hvanish
    _ = |∫ ω, X ω * Y ω ∂P| ^ (m + 1) *
          ∑' q : ℕ, hermiteCoeff I (q + (m + 1)) ^ 2 / ((q + (m + 1)).factorial : ℝ) := by
      simp only [htail_eq]
    _ ≤ |∫ ω, X ω * Y ω ∂P| ^ (m + 1) * p :=
      mul_le_mul_of_nonneg_left hI_tail (pow_nonneg (abs_nonneg _) _)

/-- **Explicit covariance bound for the Hermite-rank-`m` interval sublevel-indicator remainder**:
for a standard bivariate Gaussian pair `(X, Y)` with correlation `ρ = ∫ X * Y ∂P`, a measurable
transform `G` with indicator Hermite rank `m`, and thresholds `x ≤ y`, subtracting the mean
`F(y) - F(x)` and the leading `m`-th Hermite projection `(J_m(x, y) / m!) H_m` from
`1_{x < G ≤ y}` yields a remainder whose bivariate covariance is bounded in magnitude by
`|ρ| ^ (m + 1) * (F(y) - F(x))`. -/
theorem abs_integral_sub_hermite_remainder_mul_le
    (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hX0 : ∫ ω, X ω ∂P = 0) (hY0 : ∫ ω, Y ω ∂P = 0)
    (hX2 : ∫ ω, X ω ^ 2 ∂P = 1) (hY2 : ∫ ω, Y ω ^ 2 ∂P = 1)
    {G : ℝ → ℝ} {m : ℕ} (hG : HasIndicatorHermiteRank G m) {x y : ℝ} (hxy : x ≤ y) :
    |∫ ω,
        (Set.indicator {z | x < G z ∧ G z ≤ y} (1 : ℝ → ℝ) (X ω) -
          ((gaussianReal 0 1).real {z | G z ≤ y} - (gaussianReal 0 1).real {z | G z ≤ x}) -
          hermiteCoeff (Set.indicator {z | x < G z ∧ G z ≤ y} 1) m / (m.factorial : ℝ) *
            Polynomial.aeval (X ω) (Polynomial.hermite m)) *
        (Set.indicator {z | x < G z ∧ G z ≤ y} (1 : ℝ → ℝ) (Y ω) -
          ((gaussianReal 0 1).real {z | G z ≤ y} - (gaussianReal 0 1).real {z | G z ≤ x}) -
          hermiteCoeff (Set.indicator {z | x < G z ∧ G z ≤ y} 1) m / (m.factorial : ℝ) *
            Polynomial.aeval (Y ω) (Polynomial.hermite m)) ∂P| ≤
      |∫ ω, X ω * Y ω ∂P| ^ (m + 1) *
        ((gaussianReal 0 1).real {z | G z ≤ y} - (gaussianReal 0 1).real {z | G z ≤ x}) := by
  have hs : MeasurableSet {z : ℝ | x < G z ∧ G z ≤ y} :=
    (measurableSet_lt measurable_const hG.measurable).inter
      (measurableSet_le hG.measurable measurable_const)
  rw [← gaussianReal_real_sublevel_sub hG.measurable hxy]
  exact abs_integral_indicator_remainder_mul_le hXY hX0 hY0 hX2 hY2 hs hG.one_le
    fun _ hq1 hqm ↦ hG.hermiteCoeff_sublevel_sub_eq_zero hq1 hqm hxy

/-- **Explicit covariance bound for the Hermite-rank-`m` one-sided sublevel-indicator remainder**:
for a standard bivariate Gaussian pair `(X, Y)` with correlation `ρ = ∫ X * Y ∂P`, a measurable
transform `G` with indicator Hermite rank `m`, and any threshold `x : ℝ`, subtracting `F(x)` and
`(J_m(x) / m!) H_m` from `1_{G ≤ x}` yields a remainder whose bivariate covariance is bounded in
magnitude by `|ρ| ^ (m + 1) * F(x)`. -/
theorem abs_integral_sub_hermite_sublevel_remainder_mul_le
    (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hX0 : ∫ ω, X ω ∂P = 0) (hY0 : ∫ ω, Y ω ∂P = 0)
    (hX2 : ∫ ω, X ω ^ 2 ∂P = 1) (hY2 : ∫ ω, Y ω ^ 2 ∂P = 1)
    {G : ℝ → ℝ} {m : ℕ} (hG : HasIndicatorHermiteRank G m) (x : ℝ) :
    |∫ ω,
        (Set.indicator {z | G z ≤ x} (1 : ℝ → ℝ) (X ω) -
          (gaussianReal 0 1).real {z | G z ≤ x} -
          hermiteCoeff (Set.indicator {z | G z ≤ x} 1) m / (m.factorial : ℝ) *
            Polynomial.aeval (X ω) (Polynomial.hermite m)) *
        (Set.indicator {z | G z ≤ x} (1 : ℝ → ℝ) (Y ω) -
          (gaussianReal 0 1).real {z | G z ≤ x} -
          hermiteCoeff (Set.indicator {z | G z ≤ x} 1) m / (m.factorial : ℝ) *
            Polynomial.aeval (Y ω) (Polynomial.hermite m)) ∂P| ≤
      |∫ ω, X ω * Y ω ∂P| ^ (m + 1) * (gaussianReal 0 1).real {z | G z ≤ x} :=
  abs_integral_indicator_remainder_mul_le hXY hX0 hY0 hX2 hY2
    (measurableSet_le hG.measurable measurable_const) hG.one_le
    fun _ hq1 hqm ↦ hG.hermiteCoeff_eq_zero hq1 hqm x

end BivariateMehler

end ProbabilityTheory
