module

public import PaperLib.Analysis.MetricMeasure.AhlforsRegular
public import PaperLib.Analysis.MetricMeasure.RieszPotential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Gaussian Heat-Kernel Weight Convolution on Upper Ahlfors Regular Spaces

This module develops dyadic-shell integrability bounds and linear heat-semigroup polynomial weight
decay estimates for measurable heat-type kernels satisfying a Gaussian upper bound on general upper
Ahlfors $Q$-regular metric measure spaces $(X, d, \mu)$.

## Main declarations

* `MeasureTheory.HasGaussianKernelUpperBound`, `MeasureTheory.hasGaussianKernelUpperBound_def`,
  `MeasureTheory.hasGaussianKernelUpperBound_iff`: predicate for measurable nonnegative kernels on
  $(0, \infty) \times X \times X$ with uniform $L^1$ bound and Gaussian pointwise upper bound
  $C_K t^{-Q/2} \exp(-c_K d(x,y)^2 / t)$, together with accessor and monotonicity lemmas.
* `MeasureTheory.IsUpperAhlforsRegularWith.measure_closedBall_zero`: zero-radius nullity ($Q > 0$)
  of upper Ahlfors $Q$-regular measures.
* `MeasureTheory.lintegral_one_add_dist_sq_rpow_le`,
  `MeasureTheory.integrable_one_add_dist_sq_rpow`,
  `MeasureTheory.lintegral_dist_rpow_closedBall_le`, `MeasureTheory.lintegral_exp_neg_dist_sq_le`,
  `MeasureTheory.integrable_exp_neg_dist_sq`,
  `MeasureTheory.lintegral_one_add_dist_sq_rpow_closedBall_eq_le`: dyadic-shell integrability
  estimates for inhomogeneous polynomial weights ($\kappa > Q$ and $\kappa = Q$), homogeneous
  singular weights ($0 < \kappa < Q$), and Gaussians.
* `MeasureTheory.integrable_gaussianKernel_weight`,
  `MeasureTheory.exists_integral_gaussianKernel_weight_le_of_gt`,
  `MeasureTheory.integrable_gaussianKernel_hom_weight_of_lt`,
  `MeasureTheory.exists_integral_gaussianKernel_hom_weight_le_of_lt`,
  `MeasureTheory.exists_integral_gaussianKernel_weight_le_of_lt`,
  `MeasureTheory.exists_integral_gaussianKernel_weight_le_of_eq`: linear heat-semigroup decay
  estimates in the super-dimensional ($\kappa > Q$), sub-dimensional ($0 < \kappa < Q$, both
  homogeneous and inhomogeneous), and critical ($\kappa = Q$) regimes.
* `MeasureTheory.hasGaussianKernelUpperBound_heatKernel_real`,
  `MeasureTheory.not_hasGaussianKernelUpperBound_const_one_real`,
  `MeasureTheory.exists_hasGaussianKernelUpperBound_real`,
  `MeasureTheory.exists_not_hasGaussianKernelUpperBound_real`: nontrivial positive and negative
  witnesses on $(\mathbb{R}, \mathrm{volume})$ with $Q = 1$.
* `MeasureTheory.exists_one_add_rpow_mul_exp_neg_le`, `MeasureTheory.exists_rpow_mul_exp_neg_le`,
  `MeasureTheory.rpow_neg_le_mul`, `MeasureTheory.integrable_and_integral_le_of_lintegral_le`,
  `MeasureTheory.setLIntegral_kernel_mul_le_of_weight_le`,
  `MeasureTheory.setLIntegral_kernel_mul_le_of_kernel_le`: elementary polynomial-exponential
  decay, negative-power comparison, and `lintegral`-to-Bochner / set-`lintegral` helper bounds.
-/

@[expose] public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Gaussian Kernel Upper Bound Predicate and Basic API -/

section Definitions

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- A kernel `K : ℝ → X → X → ℝ` has a *`Q`-dimensional Gaussian upper bound* with
parameters `M₁, C_K, c_K` relative to `μ : Measure X` if `0 ≤ M₁`, `0 < C_K`, `0 < c_K`,
`(t, y) ↦ K t x y` is jointly measurable on `ℝ × X` for each `x`, and for every `t > 0`
and `x, y : X`:
1. `0 ≤ K t x y`,
2. `∫⁻ y, ENNReal.ofReal (K t x y) ∂μ ≤ ENNReal.ofReal M₁`,
3. `K t x y ≤ C_K * t ^ (-Q / 2) * Real.exp (-c_K * dist x y ^ 2 / t)`. -/
def HasGaussianKernelUpperBound (Q M₁ C_K c_K : ℝ) (μ : Measure X)
    (K : ℝ → X → X → ℝ) : Prop :=
  0 ≤ M₁ ∧ 0 < C_K ∧ 0 < c_K ∧
    (∀ x : X, Measurable (fun p : ℝ × X ↦ K p.1 x p.2)) ∧
    (∀ t > 0, ∀ x y : X, 0 ≤ K t x y) ∧
    (∀ t > 0, ∀ x : X, ∫⁻ y, ENNReal.ofReal (K t x y) ∂μ ≤ ENNReal.ofReal M₁) ∧
    (∀ t > 0, ∀ x y : X,
      K t x y ≤ C_K * t ^ (-Q / 2) * Real.exp (-c_K * dist x y ^ 2 / t))

/-- Definitional unfolding of `MeasureTheory.HasGaussianKernelUpperBound`. -/
theorem hasGaussianKernelUpperBound_def (Q M₁ C_K c_K : ℝ) (μ : Measure X)
    (K : ℝ → X → X → ℝ) :
    HasGaussianKernelUpperBound Q M₁ C_K c_K μ K =
      (0 ≤ M₁ ∧ 0 < C_K ∧ 0 < c_K ∧
        (∀ x : X, Measurable (fun p : ℝ × X ↦ K p.1 x p.2)) ∧
        (∀ t > 0, ∀ x y : X, 0 ≤ K t x y) ∧
        (∀ t > 0, ∀ x : X, ∫⁻ y, ENNReal.ofReal (K t x y) ∂μ ≤ ENNReal.ofReal M₁) ∧
        (∀ t > 0, ∀ x y : X,
          K t x y ≤ C_K * t ^ (-Q / 2) * Real.exp (-c_K * dist x y ^ 2 / t))) := rfl

/-- Logical characterization of `MeasureTheory.HasGaussianKernelUpperBound`. -/
@[simp, grind =]
theorem hasGaussianKernelUpperBound_iff {Q M₁ C_K c_K : ℝ} {μ : Measure X}
    {K : ℝ → X → X → ℝ} :
    HasGaussianKernelUpperBound Q M₁ C_K c_K μ K ↔
      0 ≤ M₁ ∧ 0 < C_K ∧ 0 < c_K ∧
        (∀ x : X, Measurable (fun p : ℝ × X ↦ K p.1 x p.2)) ∧
        (∀ t > 0, ∀ x y : X, 0 ≤ K t x y) ∧
        (∀ t > 0, ∀ x : X, ∫⁻ y, ENNReal.ofReal (K t x y) ∂μ ≤ ENNReal.ofReal M₁) ∧
        (∀ t > 0, ∀ x y : X,
          K t x y ≤ C_K * t ^ (-Q / 2) * Real.exp (-c_K * dist x y ^ 2 / t)) := Iff.rfl

namespace HasGaussianKernelUpperBound

variable {Q M₁ C_K c_K : ℝ} {μ : Measure X} {K : ℝ → X → X → ℝ}

/-- Nonnegativity of the uniform `L^1` constant `M₁`. -/
theorem M₁_nonneg (h : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K) : 0 ≤ M₁ := h.1

/-- Strict positivity of the Gaussian prefactor constant `C_K`. -/
theorem C_K_pos (h : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K) : 0 < C_K := h.2.1

/-- Strict positivity of the Gaussian exponential decay constant `c_K`. -/
theorem c_K_pos (h : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K) : 0 < c_K := h.2.2.1

/-- Joint measurability of `(t, y) ↦ K t x y` on `ℝ × X`. -/
theorem measurable_uncurry (h : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K) (x : X) :
    Measurable (fun p : ℝ × X ↦ K p.1 x p.2) := h.2.2.2.1 x

/-- Slice measurability of `y ↦ K t x y`. -/
theorem measurable (h : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K) (t : ℝ) (x : X) :
    Measurable (K t x) :=
  (h.measurable_uncurry x).comp (measurable_const.prodMk measurable_id)

/-- Joint measurability of `(s, y) ↦ K (t - s) x y` on `ℝ × X`. -/
theorem measurable_sub (h : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K) (t : ℝ) (x : X) :
    Measurable (fun p : ℝ × X ↦ K (t - p.1) x p.2) :=
  (h.measurable_uncurry x).comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)

/-- Pointwise nonnegativity of `K t x y` for `t > 0`. -/
theorem nonneg (h : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K)
    {t : ℝ} (ht : 0 < t) (x y : X) : 0 ≤ K t x y := h.2.2.2.2.1 t ht x y

/-- Uniform `L^1` lintegral bound for `K t x` (`t > 0`). -/
theorem lintegral_le (h : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K)
    {t : ℝ} (ht : 0 < t) (x : X) :
    ∫⁻ y, ENNReal.ofReal (K t x y) ∂μ ≤ ENNReal.ofReal M₁ := h.2.2.2.2.2.1 t ht x

/-- Pointwise Gaussian upper bound for `K t x y` (`t > 0`). -/
theorem le_gaussian (h : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K)
    {t : ℝ} (ht : 0 < t) (x y : X) :
    K t x y ≤ C_K * t ^ (-Q / 2) * Real.exp (-c_K * dist x y ^ 2 / t) :=
  h.2.2.2.2.2.2 t ht x y

/-- Pointwise on-diagonal power bound `K t x y ≤ C_K * t ^ (-Q / 2)` for `t > 0`. -/
theorem le_rpow (h : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K)
    {t : ℝ} (ht : 0 < t) (x y : X) :
    K t x y ≤ C_K * t ^ (-Q / 2) := by
  have hexp : Real.exp (-c_K * dist x y ^ 2 / t) ≤ 1 := Real.exp_le_one_iff.mpr <|
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.c_K_pos.le) (sq_nonneg _)) ht.le
  have hC : 0 < C_K := h.C_K_pos
  exact (h.le_gaussian ht x y).trans <|
    (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (mul_one _)

/-- Monotonicity of `HasGaussianKernelUpperBound` under enlarging `M₁, C_K` and shrinking `c_K`.
-/
theorem mono (h : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K) {M₁' C_K' c_K' : ℝ}
    (hM : M₁ ≤ M₁') (hC : C_K ≤ C_K') (hc₀ : 0 < c_K') (hc : c_K' ≤ c_K) :
    HasGaussianKernelUpperBound Q M₁' C_K' c_K' μ K := by
  have hC'_pos : 0 < C_K' := h.C_K_pos.trans_le hC
  refine ⟨h.M₁_nonneg.trans hM, hC'_pos, hc₀, h.measurable_uncurry,
    fun t ht ↦ h.nonneg ht,
    fun t ht x ↦ (h.lintegral_le ht x).trans (ENNReal.ofReal_le_ofReal hM),
    fun t ht x y ↦ (h.le_gaussian ht x y).trans ?_⟩
  refine mul_le_mul (mul_le_mul_of_nonneg_right hC (by positivity))
    (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (neg_le_neg hc) (sq_nonneg _)) ht.le

end HasGaussianKernelUpperBound

/-- An upper Ahlfors `Q`-regular measure (`Q > 0`) assigns measure zero to `closedBall x₀ 0`. -/
theorem IsUpperAhlforsRegularWith.measure_closedBall_zero {Q : ℝ} {C_vol : ℝ≥0}
    {μ : Measure X} (hμ : IsUpperAhlforsRegularWith Q C_vol μ) (hQ : 0 < Q) (x₀ : X) :
    μ (closedBall x₀ 0) = 0 := by
  refine le_antisymm ?_ bot_le
  have htend :
      Tendsto (fun n : ℕ ↦ (C_vol : ℝ) * (((n : ℝ) + 1) ^ (-Q))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hQ).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)).const_mul _
  have htend' :
      Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((C_vol : ℝ) * (((n : ℝ) + 1) ^ (-Q))))
        atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal htend
  refine ge_of_tendsto' htend' fun n ↦ ?_
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  calc μ (closedBall x₀ 0)
    _ ≤ μ (closedBall x₀ (((n : ℝ) + 1)⁻¹)) :=
      measure_mono (closedBall_subset_closedBall (inv_pos.mpr hn).le)
    _ ≤ (C_vol : ℝ≥0∞) * ENNReal.ofReal (((n : ℝ) + 1)⁻¹) ^ Q :=
      hμ.measure_closedBall_le x₀ (inv_pos.mpr hn)
    _ = ENNReal.ofReal ((C_vol : ℝ) * (((n : ℝ) + 1) ^ (-Q))) := by
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hn),
        ← ENNReal.ofReal_mul C_vol.coe_nonneg, Real.inv_rpow hn.le, ← Real.rpow_neg hn.le]

end Definitions

/-! ### 2. Elementary Analytic and Measure-Theoretic Helpers -/

section Helpers

/-- For any `a > 0` and `β : ℝ`, the function `u ↦ (1 + u) ^ β * Real.exp (-a * u)` is bounded
above on `[0, ∞)` by a positive constant. -/
theorem exists_one_add_rpow_mul_exp_neg_le {a : ℝ} (ha : 0 < a) (β : ℝ) :
    ∃ C > 0, ∀ u : ℝ, 0 ≤ u → (1 + u) ^ β * Real.exp (-a * u) ≤ C := by
  let m : ℕ := ⌈β⌉₊
  refine ⟨Real.exp a * (m.factorial : ℝ) / a ^ m, by positivity, fun u hu ↦ ?_⟩
  have hpow : (1 + u) ^ β ≤ (1 + u) ^ m :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil β)).trans_eq
      (Real.rpow_natCast _ _)
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have h2 : (1 + u) ^ m ≤ Real.exp (a * (1 + u)) * ((m.factorial : ℝ) / a ^ m) := by
    rw [← mul_div_assoc, le_div_iff₀ (pow_pos ha m), mul_comm _ (a ^ m), ← mul_pow]
    exact (div_le_iff₀ hfac_pos).mp
      (Real.pow_div_factorial_le_exp (a * (1 + u)) (by positivity) m)
  have hmul : (1 + u) ^ m * Real.exp (-(a * (1 + u))) ≤ (m.factorial : ℝ) / a ^ m :=
    (mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)).trans_eq <| by
      rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hexp : Real.exp (-a * u) = Real.exp a * Real.exp (-(a * (1 + u))) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (1 + u) ^ β * Real.exp (-a * u)
    _ ≤ (1 + u) ^ m * Real.exp (-a * u) := mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
    _ = Real.exp a * ((1 + u) ^ m * Real.exp (-(a * (1 + u)))) := by rw [hexp]; ring
    _ ≤ Real.exp a * (m.factorial : ℝ) / a ^ m :=
      (mul_le_mul_of_nonneg_left hmul (Real.exp_nonneg _)).trans_eq (mul_div_assoc _ _ _).symm

/-- For any `a > 0` and `β ≥ 0`, the function `u ↦ u ^ β * Real.exp (-a * u)` is bounded above
on `[0, ∞)` by a positive constant. -/
theorem exists_rpow_mul_exp_neg_le {a β : ℝ} (ha : 0 < a) (hβ : 0 ≤ β) :
    ∃ C > 0, ∀ u : ℝ, 0 ≤ u → u ^ β * Real.exp (-a * u) ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_one_add_rpow_mul_exp_neg_le ha β
  exact ⟨C, hC, fun u hu ↦ (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hu (by linarith) hβ) (Real.exp_nonneg _)).trans (h u hu)⟩

/-- Negative-power comparison: if `0 < a`, `0 < b`, `0 < c`, `0 ≤ p`, and `b ≤ c * a`, then
`a ^ (-p) ≤ c ^ p * b ^ (-p)`. -/
theorem rpow_neg_le_mul {a b c p : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : 0 ≤ p) (hba : b ≤ c * a) : a ^ (-p) ≤ c ^ p * b ^ (-p) := by
  have h2 : a ^ (-p) = c ^ p * (c * a) ^ (-p) := by
    rw [Real.mul_rpow hc.le ha.le, ← mul_assoc, ← Real.rpow_add hc, add_neg_cancel,
      Real.rpow_zero, one_mul]
  exact h2.trans_le (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hb hba (neg_nonpos.mpr hp)) (Real.rpow_nonneg hc.le p))

private lemma rpow_neg_half_le_mul {a b c p : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : 0 ≤ p) (hba : b ≤ c * a) : a ^ (-p / 2) ≤ c ^ (p / 2) * b ^ (-p / 2) := by
  have hhalf : 0 ≤ p / 2 := by linarith
  simpa [neg_div] using rpow_neg_le_mul ha hb hc hhalf hba

/-- An a.e. strongly measurable, a.e. nonnegative function with
`∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal B` (`0 ≤ B`) is integrable with
Bochner integral at most `B`. -/
theorem integrable_and_integral_le_of_lintegral_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} {B : ℝ} (hf_meas : AEStronglyMeasurable f μ)
    (hf_nonneg : ∀ᵐ x ∂μ, 0 ≤ f x) (hB : 0 ≤ B)
    (hlint : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal B) :
    Integrable f μ ∧ ∫ x, f x ∂μ ≤ B :=
  ⟨⟨hf_meas, (hasFiniteIntegral_iff_ofReal hf_nonneg).mpr
      (hlint.trans_lt ENNReal.ofReal_lt_top)⟩,
    (integral_eq_lintegral_of_nonneg_ae hf_nonneg hf_meas).trans_le
      (ENNReal.toReal_le_of_le_ofReal hB hlint)⟩

private lemma tsum_ofReal_mul_pow_eq {c r : ℝ} (hc : 0 ≤ c) (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    (∑' k : ℕ, ENNReal.ofReal (c * r ^ k)) = ENNReal.ofReal (c / (1 - r)) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg hc (pow_nonneg hr₀ k))
    ((summable_geometric_of_lt_one hr₀ hr₁).mul_left c),
    tsum_mul_left, tsum_geometric_of_lt_one hr₀ hr₁, div_eq_mul_inv]

private lemma half_dist_le_dist_of_dist_le_half {X : Type*} [PseudoMetricSpace X]
    {x₀ x y : X} (hy : dist x₀ y ≤ dist x₀ x / 2) : dist x₀ x / 2 ≤ dist x y := by
  have htri : dist x₀ x ≤ dist x₀ y + dist x y := by
    simpa [dist_comm] using dist_triangle x₀ y x
  linarith

private lemma lintegral_biUnion_finset_le {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) (S : Finset ι) (A : ι → Set X) (f : X → ℝ≥0∞) :
    ∫⁻ y in ⋃ i ∈ S, A i, f y ∂μ ≤ ∑ i ∈ S, ∫⁻ y in A i, f y ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (lintegral_union_le _ _ _).trans (add_le_add_right ih _)

private lemma lintegral_le_of_split {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ≥0∞} {S : Set X} {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : A + B ≤ C) (h1 : ∫⁻ y in S, f y ∂μ ≤ ENNReal.ofReal A)
    (h2 : ∫⁻ y in Sᶜ, f y ∂μ ≤ ENNReal.ofReal B) :
    ∫⁻ y, f y ∂μ ≤ ENNReal.ofReal C := by
  rw [← setLIntegral_univ, ← union_compl_self S]
  exact ((lintegral_union_le _ _ _).trans (add_le_add h1 h2)).trans
    ((ENNReal.ofReal_add hA hB).symm.trans_le (ENNReal.ofReal_le_ofReal hC))

private lemma two_pow_rpow (k : ℕ) (Q : ℝ) : ((2 : ℝ) ^ k) ^ Q = ((2 : ℝ) ^ Q) ^ k := by
  rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two,
    ← Real.rpow_natCast ((2 : ℝ) ^ Q) k, ← Real.rpow_mul zero_le_two, mul_comm (k : ℝ) Q]

private lemma two_pow_succ_rpow (k : ℕ) (Q : ℝ) :
    ((2 : ℝ) ^ (k + 1)) ^ Q = (2 : ℝ) ^ Q * ((2 : ℝ) ^ Q) ^ k := by
  rw [pow_succ, Real.mul_rpow (by positivity) zero_le_two, two_pow_rpow, mul_comm]

private lemma univ_subset_closedBall_union_dyadic {X : Type*} [PseudoMetricSpace X]
    (x₀ : X) {s : ℝ} (hs : 0 < s) :
    (univ : Set X) ⊆ closedBall x₀ s ∪
      ⋃ k : ℕ, (closedBall x₀ ((2 : ℝ) ^ (k + 1) * s) \
        closedBall x₀ ((2 : ℝ) ^ k * s)) := by
  intro y _
  by_cases hy : dist y x₀ ≤ s
  · exact Or.inl (mem_closedBall.mpr hy)
  · push Not at hy
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog_pos : 0 < Real.log (dist y x₀ / s) / Real.log 2 :=
      div_pos (Real.log_pos ((one_lt_div hs).mpr hy)) hlog2
    let k : ℕ := ⌊Real.log (dist y x₀ / s) / Real.log 2⌋₊
    have hlow : (2 : ℝ) ^ k * s ≤ dist y x₀ := (le_div_iff₀ hs).mp <|
      (Real.log_le_log_iff (by positivity) (div_pos (hs.trans hy) hs)).mp <| by
        rw [Real.log_pow]; exact (le_div_iff₀ hlog2).mp (Nat.floor_le hlog_pos.le)
    have hhigh : dist y x₀ < (2 : ℝ) ^ (k + 1) * s := (div_lt_iff₀ hs).mp <|
      (Real.log_lt_log_iff (div_pos (hs.trans hy) hs) (by positivity)).mp <| by
        rw [Real.log_pow]; push_cast; exact (div_lt_iff₀ hlog2).mp (Nat.lt_floor_add_one _)
    by_cases heq : dist y x₀ = (2 : ℝ) ^ k * s
    · rcases k with _ | k'
      · rw [pow_zero, one_mul] at heq; linarith
      · refine Or.inr (mem_iUnion.mpr ⟨k', mem_closedBall.mpr heq.le, ?_⟩)
        rw [mem_closedBall, not_le, heq]
        exact mul_lt_mul_of_pos_right (pow_lt_pow_right₀ one_lt_two (Nat.lt_succ_self k')) hs
    · exact Or.inr (mem_iUnion.mpr ⟨k, mem_closedBall.mpr hhigh.le,
        by rw [mem_closedBall, not_le]; exact lt_of_le_of_ne hlow (Ne.symm heq)⟩)

private lemma measure_dyadic_shell_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {Q : ℝ} {C_vol : ℝ≥0} {μ : Measure X} (hμ : IsUpperAhlforsRegularWith Q C_vol μ)
    (x₀ : X) {s : ℝ} (hs : 0 < s) (k : ℕ) :
    μ (closedBall x₀ ((2 : ℝ) ^ (k + 1) * s) \ closedBall x₀ ((2 : ℝ) ^ k * s)) ≤
      ENNReal.ofReal ((C_vol : ℝ) * (2 : ℝ) ^ Q * s ^ Q * ((2 : ℝ) ^ Q) ^ k) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) * s := by positivity
  refine ((measure_mono sdiff_subset).trans (hμ.measure_closedBall_le x₀ hpos)).trans_eq ?_
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_pos hpos,
    ← ENNReal.ofReal_mul C_vol.coe_nonneg]
  congr 1; rw [Real.mul_rpow (by positivity) hs.le, two_pow_succ_rpow]; ring

private lemma setLIntegral_one_add_dist_sq_ball_one_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {Q κ : ℝ} {C_vol : ℝ≥0} {μ : Measure X}
    (hμ : IsUpperAhlforsRegularWith Q C_vol μ) (hκ : 0 ≤ κ) (x₀ : X) :
    ∫⁻ y in closedBall x₀ 1, ENNReal.ofReal ((1 + dist x₀ y ^ 2) ^ (-κ / 2)) ∂μ ≤
      ENNReal.ofReal (C_vol : ℝ) := by
  refine ((lintegral_mono fun y ↦ ?_).trans_eq (by simp :
    ∫⁻ _ in closedBall x₀ 1, (1 : ℝ≥0∞) ∂μ = μ (closedBall x₀ 1))).trans ?_
  · rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos
      (by nlinarith [sq_nonneg (dist x₀ y)]) (by linarith))
  · exact (hμ.measure_closedBall_le x₀ zero_lt_one).trans_eq
      (by simp [ENNReal.ofReal_coe_nnreal])

private lemma setLIntegral_one_add_dist_sq_shell_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {Q κ : ℝ} {C_vol : ℝ≥0} {μ : Measure X}
    (hμ : IsUpperAhlforsRegularWith Q C_vol μ) (hκ : 0 ≤ κ) (x₀ : X) (k : ℕ) :
    ∫⁻ y in closedBall x₀ ((2 : ℝ) ^ (k + 1) * 1) \ closedBall x₀ ((2 : ℝ) ^ k * 1),
        ENNReal.ofReal ((1 + dist x₀ y ^ 2) ^ (-κ / 2)) ∂μ ≤
      ENNReal.ofReal ((C_vol : ℝ) * (2 : ℝ) ^ Q * ((2 : ℝ) ^ (Q - κ)) ^ k) := by
  let A : Set X := closedBall x₀ ((2 : ℝ) ^ (k + 1) * 1) \ closedBall x₀ ((2 : ℝ) ^ k * 1)
  have hmeas : MeasurableSet A :=
    isClosed_closedBall.measurableSet.diff isClosed_closedBall.measurableSet
  have hpt : ∀ y ∈ A, ENNReal.ofReal ((1 + dist x₀ y ^ 2) ^ (-κ / 2)) ≤
      ENNReal.ofReal (((2 : ℝ) ^ (-κ)) ^ k) := fun y hy ↦ by
    have hgt : (2 : ℝ) ^ k < dist x₀ y := by
      simpa [A, Set.mem_sdiff, mem_closedBall, dist_comm] using hy.2
    have hsq : ((2 : ℝ) ^ k) ^ 2 ≤ 1 + dist x₀ y ^ 2 := by
      nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) k]
    refine ENNReal.ofReal_le_ofReal
      ((Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < ((2 : ℝ) ^ k) ^ 2)
        hsq (by linarith)).trans_eq ?_)
    rw [← Real.rpow_natCast ((2 : ℝ) ^ k) 2, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * (-κ / 2) = -κ by push_cast; ring, two_pow_rpow]
  have hμA : μ A ≤ ENNReal.ofReal ((C_vol : ℝ) * (2 : ℝ) ^ Q * ((2 : ℝ) ^ Q) ^ k) := by
    simpa only [A, Real.one_rpow, mul_one] using measure_dyadic_shell_le hμ x₀ zero_lt_one k
  refine (((setLIntegral_mono' hmeas hpt).trans_eq (setLIntegral_const _ _)).trans
    (mul_le_mul_right hμA _)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
  have hmul : ((2 : ℝ) ^ (-κ)) ^ k * ((2 : ℝ) ^ Q) ^ k = ((2 : ℝ) ^ (Q - κ)) ^ k := by
    rw [← mul_pow, ← Real.rpow_add two_pos]; congr 2; ring
  linear_combination (C_vol : ℝ) * (2 : ℝ) ^ Q * hmul

/-- If `K` has a Gaussian upper bound with `L¹` constant `M₁` and a weight `w` satisfies
`w y ≤ B` (`0 ≤ B`) on a measurable set `S`, then the set `lintegral` of `K t x y * w y` over
`S` is at most `ENNReal.ofReal (M₁ * B)`. -/
theorem setLIntegral_kernel_mul_le_of_weight_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {Q M₁ C_K c_K : ℝ} {μ : Measure X} {K : ℝ → X → X → ℝ}
    (hK : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K) {t : ℝ} (ht : 0 < t)
    (x : X) {S : Set X} (hS : MeasurableSet S) {w : X → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ y ∈ S, w y ≤ B) :
    ∫⁻ y in S, ENNReal.ofReal (K t x y * w y) ∂μ ≤ ENNReal.ofReal (M₁ * B) := by
  calc ∫⁻ y in S, ENNReal.ofReal (K t x y * w y) ∂μ
    _ ≤ ∫⁻ y, ENNReal.ofReal B * ENNReal.ofReal (K t x y) ∂μ :=
      (setLIntegral_mono' hS fun y hy ↦ by
        rw [← ENNReal.ofReal_mul hB, mul_comm B]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (hw y hy) (hK.nonneg ht x y))).trans
        (setLIntegral_le_lintegral _ _)
    _ = ENNReal.ofReal B * ∫⁻ y, ENNReal.ofReal (K t x y) ∂μ :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (M₁ * B) :=
      (mul_le_mul_right (hK.lintegral_le ht x) _).trans_eq <| by
        rw [← ENNReal.ofReal_mul hB, mul_comm]

/-- If `0 ≤ w y` and `K y ≤ A` (`0 ≤ A`) on a measurable set `S`, then the set `lintegral` of
`K y * w y` over `S` is at most `ENNReal.ofReal A` times the set `lintegral` of `w` over `S`. -/
theorem setLIntegral_kernel_mul_le_of_kernel_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {K w : X → ℝ} {S : Set X} (hS : MeasurableSet S)
    {A : ℝ} (hA : 0 ≤ A) (hw_nn : ∀ y ∈ S, 0 ≤ w y) (hKA : ∀ y ∈ S, K y ≤ A) :
    ∫⁻ y in S, ENNReal.ofReal (K y * w y) ∂μ ≤
      ENNReal.ofReal A * ∫⁻ y in S, ENNReal.ofReal (w y) ∂μ :=
  (setLIntegral_mono' hS fun y hy ↦ (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (hKA y hy) (hw_nn y hy))).trans_eq
    (ENNReal.ofReal_mul hA)).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)

private lemma lintegral_kernel_mul_weight_le_M₁ {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {Q M₁ C_K c_K κ : ℝ} {μ : Measure X} {K : ℝ → X → X → ℝ}
    (hK : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K) (hκ : 0 ≤ κ)
    (x₀ x : X) {t : ℝ} (ht : 0 < t) :
    ∫⁻ y, ENNReal.ofReal (K t x y * (1 + dist x₀ y ^ 2) ^ (-κ / 2)) ∂μ ≤
      ENNReal.ofReal M₁ := by
  rw [← setLIntegral_univ]
  simpa only [mul_one] using setLIntegral_kernel_mul_le_of_weight_le hK ht x MeasurableSet.univ
    zero_le_one fun y _ ↦ Real.rpow_le_one_of_one_le_of_nonpos
      (by nlinarith [sq_nonneg (dist x₀ y)]) (by linarith)

private lemma rpow_neg_half_mul_exp_le {Q c C_e : ℝ}
    (hCe : ∀ u : ℝ, 0 ≤ u → u ^ (Q / 2) * Real.exp (-(c / 4) * u) ≤ C_e)
    {t d : ℝ} (ht : 0 < t) (hd : 0 < d) :
    t ^ (-Q / 2) * Real.exp (-c * d ^ 2 / (4 * t)) ≤ C_e * (d ^ 2) ^ (-Q / 2) := by
  have h1 := hCe (d ^ 2 / t) (by positivity)
  have hpow : t ^ (-Q / 2) = (d ^ 2) ^ (-Q / 2) * (d ^ 2 / t) ^ (Q / 2) := by
    rw [Real.div_rpow (sq_nonneg d) ht.le, mul_div_assoc', ← Real.rpow_add (sq_pos_of_pos hd),
      show -Q / 2 + Q / 2 = 0 by ring, Real.rpow_zero, one_div, ← Real.rpow_neg ht.le, neg_div]
  rw [hpow, show -c * d ^ 2 / (4 * t) = -(c / 4) * (d ^ 2 / t) by ring, mul_assoc]
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (mul_comm _ _)

private lemma kernel_le_on_half_ball {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {Q M₁ C_K c_K C_e : ℝ} {μ : Measure X} {K : ℝ → X → X → ℝ}
    (hK : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K)
    (hCe : ∀ u : ℝ, 0 ≤ u → u ^ (Q / 2) * Real.exp (-(c_K / 4) * u) ≤ C_e)
    {x₀ x y : X} {t : ℝ} (ht : 0 < t) (hd : 0 < dist x₀ x)
    (hy : y ∈ closedBall x₀ (dist x₀ x / 2)) :
    K t x y ≤ C_K * C_e * (dist x₀ x ^ 2) ^ (-Q / 2) := by
  have hxy := half_dist_le_dist_of_dist_le_half
    (by simpa [mem_closedBall, dist_comm] using hy : dist x₀ y ≤ dist x₀ x / 2)
  have hCK : 0 < C_K := hK.C_K_pos
  have hexp_le : Real.exp (-c_K * dist x y ^ 2 / t) ≤
      Real.exp (-c_K * dist x₀ x ^ 2 / (4 * t)) := Real.exp_le_exp.mpr <|
    (div_le_div_of_nonneg_right
      (by nlinarith [hK.c_K_pos, show dist x₀ x ^ 2 / 4 ≤ dist x y ^ 2 by nlinarith] :
        -c_K * dist x y ^ 2 ≤ -(c_K * (dist x₀ x ^ 2 / 4))) ht.le).trans_eq (by ring)
  calc K t x y
    _ ≤ C_K * (t ^ (-Q / 2) * Real.exp (-c_K * dist x₀ x ^ 2 / (4 * t))) :=
      ((hK.le_gaussian ht x y).trans
        (mul_le_mul_of_nonneg_left hexp_le (by positivity))).trans_eq (mul_assoc _ _ _)
    _ ≤ C_K * C_e * (dist x₀ x ^ 2) ^ (-Q / 2) :=
      (mul_le_mul_of_nonneg_left (rpow_neg_half_mul_exp_le hCe ht hd) hCK.le).trans_eq
        (mul_assoc _ _ _).symm

private lemma setLIntegral_kernel_mul_weight_compl_half_ball_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {Q M₁ C_K c_K κ : ℝ} {μ : Measure X}
    {K : ℝ → X → X → ℝ} (hK : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K)
    (hQ : 0 < Q) (hκ : Q ≤ κ) {x₀ x : X} {t : ℝ} (ht : 0 < t)
    (hdt : t < dist x₀ x ^ 2) :
    ∫⁻ y in (closedBall x₀ (dist x₀ x / 2))ᶜ,
        ENNReal.ofReal (K t x y * (1 + dist x₀ y ^ 2) ^ (-κ / 2)) ∂μ ≤
      ENNReal.ofReal (M₁ * (8 : ℝ) ^ (Q / 2) * (1 + t + dist x₀ x ^ 2) ^ (-Q / 2)) := by
  let d : ℝ := dist x₀ x
  have hd_nn : 0 ≤ d := dist_nonneg
  simpa [mul_assoc] using setLIntegral_kernel_mul_le_of_weight_le hK ht x
    isClosed_closedBall.measurableSet.compl
    (B := (8 : ℝ) ^ (Q / 2) * (1 + t + d ^ 2) ^ (-Q / 2)) (by positivity) fun y hy ↦ by
      have hy' : d / 2 < dist x₀ y := by simpa [mem_compl_iff, mem_closedBall, dist_comm] using hy
      have h1 : (1 + dist x₀ y ^ 2) ^ (-κ / 2) ≤ (1 + d ^ 2 / 4) ^ (-κ / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by linarith)
      have h2 : (1 + d ^ 2 / 4) ^ (-κ / 2) ≤ (1 + d ^ 2 / 4) ^ (-Q / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg d]) (by linarith)
      exact (h1.trans h2).trans (rpow_neg_half_le_mul (by positivity) (by positivity)
        (by norm_num : (0 : ℝ) < 8) hQ.le (by linarith))

end Helpers

/-! ### 3. Dyadic-Shell Integrability on Upper Ahlfors Regular Spaces -/

section DyadicShell

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Super-dimensional dyadic-shell bound (`κ > Q > 0`): `(1 + dist x₀ y ^ 2) ^ (-κ / 2)` has
uniformly bounded `L^1(μ)` lintegral over `X`, independent of `x₀ : X`. -/
theorem lintegral_one_add_dist_sq_rpow_le {Q κ : ℝ} {C_vol : ℝ≥0} {μ : Measure X}
    (hμ : IsUpperAhlforsRegularWith Q C_vol μ) (hQ : 0 < Q) (hκ : Q < κ) :
    ∃ C > 0, ∀ x₀ : X,
      ∫⁻ y, ENNReal.ofReal ((1 + dist x₀ y ^ 2) ^ (-κ / 2)) ∂μ ≤ ENNReal.ofReal C := by
  have hκ_pos : 0 < κ := hQ.trans hκ
  let r : ℝ := (2 : ℝ) ^ (Q - κ)
  have hr₀ : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr₁ : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hsub : 0 < 1 - r := sub_pos.mpr hr₁
  have hCvol : (0 : ℝ) < C_vol := hμ.pos
  let C : ℝ := (C_vol : ℝ) + (C_vol : ℝ) * (2 : ℝ) ^ Q / (1 - r)
  refine ⟨C, by positivity, fun x₀ ↦ ?_⟩
  let A : ℕ → Set X := fun k ↦
    closedBall x₀ ((2 : ℝ) ^ (k + 1) * 1) \ closedBall x₀ ((2 : ℝ) ^ k * 1)
  rw [← setLIntegral_univ]
  calc ∫⁻ y in univ, ENNReal.ofReal ((1 + dist x₀ y ^ 2) ^ (-κ / 2)) ∂μ
    _ ≤ (∫⁻ y in closedBall x₀ 1,
          ENNReal.ofReal ((1 + dist x₀ y ^ 2) ^ (-κ / 2)) ∂μ) +
          ∫⁻ y in ⋃ k : ℕ, A k, ENNReal.ofReal ((1 + dist x₀ y ^ 2) ^ (-κ / 2)) ∂μ :=
      (lintegral_mono_set (univ_subset_closedBall_union_dyadic x₀ zero_lt_one)).trans
        (lintegral_union_le _ _ _)
    _ ≤ ENNReal.ofReal (C_vol : ℝ) +
          ∑' k : ℕ, ENNReal.ofReal ((C_vol : ℝ) * (2 : ℝ) ^ Q * r ^ k) :=
      add_le_add (setLIntegral_one_add_dist_sq_ball_one_le hμ hκ_pos.le x₀)
        ((lintegral_iUnion_le _ _).trans (tsum_le_tsum fun k ↦
          setLIntegral_one_add_dist_sq_shell_le hμ hκ_pos.le x₀ k))
    _ = ENNReal.ofReal C := by
      rw [tsum_ofReal_mul_pow_eq (by positivity) hr₀.le hr₁,
        ← ENNReal.ofReal_add C_vol.coe_nonneg (by positivity)]

/-- Super-dimensional polynomial weight `(1 + dist x₀ y ^ 2) ^ (-κ / 2)` (`κ > Q > 0`) is
integrable with respect to any upper Ahlfors `Q`-regular measure. -/
theorem integrable_one_add_dist_sq_rpow {Q κ : ℝ} {C_vol : ℝ≥0} {μ : Measure X}
    (hμ : IsUpperAhlforsRegularWith Q C_vol μ) (hQ : 0 < Q) (hκ : Q < κ) (x₀ : X) :
    Integrable (fun y ↦ (1 + dist x₀ y ^ 2) ^ (-κ / 2)) μ := by
  obtain ⟨C, hC, hbound⟩ := lintegral_one_add_dist_sq_rpow_le hμ hQ hκ
  have hcont : Continuous (fun y : X ↦ (1 + dist x₀ y ^ 2) ^ (-κ / 2)) :=
    (continuous_const.add ((continuous_const.dist continuous_id).pow 2)).rpow_const
      (fun y ↦ Or.inl (by positivity : (0 : ℝ) < 1 + dist x₀ y ^ 2).ne')
  exact (integrable_and_integral_le_of_lintegral_le hcont.aestronglyMeasurable
    (ae_of_all _ fun y ↦ Real.rpow_nonneg (by positivity) _) hC.le (hbound x₀)).1

/-- Sub-dimensional singular dyadic-shell bound (`0 < κ < Q`): `dist x₀ y ^ (-κ)` integrates
over `closedBall x₀ R` (`R > 0`) to at most `C * R ^ (Q - κ)` with `C > 0` independent of
`x₀, R`. -/
theorem lintegral_dist_rpow_closedBall_le {Q κ : ℝ} {C_vol : ℝ≥0} {μ : Measure X}
    (hμ : IsUpperAhlforsRegularWith Q C_vol μ) (hκ₀ : 0 < κ) (hκQ : κ < Q) :
    ∃ C > 0, ∀ x₀ : X, ∀ R > 0,
      ∫⁻ y in closedBall x₀ R, ENNReal.ofReal (dist x₀ y ^ (-κ)) ∂μ ≤
        ENNReal.ofReal (C * R ^ (Q - κ)) := by
  have hQ : 0 < Q := hκ₀.trans hκQ
  let r : ℝ := (2 : ℝ) ^ (κ - Q)
  have hr₀ : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr₁ : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hCvol : (0 : ℝ) < C_vol := hμ.pos
  let C : ℝ := (C_vol : ℝ) * (2 : ℝ) ^ κ / (1 - r)
  refine ⟨C, div_pos (by positivity) (sub_pos.mpr hr₁), fun x₀ R hR ↦ ?_⟩
  let A : ℕ → Set X := fun k ↦
    closedBall x₀ (R / (2 : ℝ) ^ k) \ closedBall x₀ (R / (2 : ℝ) ^ (k + 1))
  have hcov : closedBall x₀ R \ closedBall x₀ 0 ⊆ ⋃ k : ℕ, A k :=
    fun y ⟨hyR, hy0⟩ ↦ by
    rw [mem_closedBall] at hyR; rw [mem_closedBall, not_le] at hy0
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog_ge : 0 ≤ Real.log (R / dist y x₀) / Real.log 2 :=
      div_nonneg (Real.log_nonneg ((one_le_div hy0).mpr hyR)) hlog2.le
    let k : ℕ := ⌊Real.log (R / dist y x₀) / Real.log 2⌋₊
    have hhigh : dist y x₀ ≤ R / (2 : ℝ) ^ k := by
      have h2 : (2 : ℝ) ^ k ≤ R / dist y x₀ :=
        (Real.log_le_log_iff (by positivity) (div_pos hR hy0)).mp <| by
          rw [Real.log_pow]; exact (le_div_iff₀ hlog2).mp (Nat.floor_le hlog_ge)
      exact (le_div_iff₀ (by positivity)).mpr (by linarith [(le_div_iff₀ hy0).mp h2])
    have hlow : R / (2 : ℝ) ^ (k + 1) < dist y x₀ := by
      have h2 : R / dist y x₀ < (2 : ℝ) ^ (k + 1) :=
        (Real.log_lt_log_iff (div_pos hR hy0) (by positivity)).mp <| by
          rw [Real.log_pow]; push_cast; exact (div_lt_iff₀ hlog2).mp (Nat.lt_floor_add_one _)
      exact (div_lt_iff₀ (by positivity)).mpr (by linarith [(div_lt_iff₀ hy0).mp h2])
    exact mem_iUnion.mpr ⟨k, mem_closedBall.mpr hhigh, by rwa [mem_closedBall, not_le]⟩
  have hshell : ∀ k : ℕ, ∫⁻ y in A k, ENNReal.ofReal (dist x₀ y ^ (-κ)) ∂μ ≤
      ENNReal.ofReal ((C_vol : ℝ) * (2 : ℝ) ^ κ * R ^ (Q - κ) * r ^ k) := fun k ↦ by
    have hmeas : MeasurableSet (A k) :=
      isClosed_closedBall.measurableSet.diff isClosed_closedBall.measurableSet
    have hpt : ∀ y ∈ A k, ENNReal.ofReal (dist x₀ y ^ (-κ)) ≤
        ENNReal.ofReal (R ^ (-κ) * (2 : ℝ) ^ κ * ((2 : ℝ) ^ κ) ^ k) := fun y hy ↦ by
      have hgt : R / (2 : ℝ) ^ (k + 1) < dist x₀ y := by
        simpa [A, Set.mem_sdiff, mem_closedBall, dist_comm] using hy.2
      refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow_of_nonpos
        (by positivity : 0 < R / (2 : ℝ) ^ (k + 1)) hgt.le (by linarith)).trans_eq ?_)
      rw [Real.div_rpow hR.le (by positivity), div_eq_mul_inv,
        ← Real.rpow_neg (by positivity), neg_neg, two_pow_succ_rpow]; ring
    have hpos : (0 : ℝ) < R / (2 : ℝ) ^ k := by positivity
    have hμA : μ (A k) ≤ ENNReal.ofReal ((C_vol : ℝ) * R ^ Q * ((2 : ℝ) ^ (-Q)) ^ k) := by
      refine ((measure_mono sdiff_subset).trans (hμ.measure_closedBall_le x₀ hpos)).trans_eq ?_
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_pos hpos,
        ← ENNReal.ofReal_mul C_vol.coe_nonneg]
      congr 1; rw [Real.div_rpow hR.le (by positivity), div_eq_mul_inv,
        ← Real.rpow_neg (by positivity), two_pow_rpow, mul_assoc]
    refine (((setLIntegral_mono' hmeas hpt).trans_eq (setLIntegral_const _ _)).trans
      (mul_le_mul_right hμA _)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
    have hRmul : R ^ (-κ) * R ^ Q = R ^ (Q - κ) := by rw [← Real.rpow_add hR]; congr 1; ring
    have hrmul : ((2 : ℝ) ^ κ) ^ k * ((2 : ℝ) ^ (-Q)) ^ k = r ^ k := by
      rw [← mul_pow, ← Real.rpow_add two_pos]; rfl
    calc R ^ (-κ) * (2 : ℝ) ^ κ * ((2 : ℝ) ^ κ) ^ k *
          ((C_vol : ℝ) * R ^ Q * ((2 : ℝ) ^ (-Q)) ^ k)
      _ = (C_vol : ℝ) * (2 : ℝ) ^ κ * (R ^ (-κ) * R ^ Q) *
            (((2 : ℝ) ^ κ) ^ k * ((2 : ℝ) ^ (-Q)) ^ k) := by ring
      _ = (C_vol : ℝ) * (2 : ℝ) ^ κ * R ^ (Q - κ) * r ^ k := by rw [hRmul, hrmul]
  rw [setLIntegral_congr (sdiff_ae_eq_self.mpr
    (measure_mono_null inter_subset_right (hμ.measure_closedBall_zero hQ x₀))).symm]
  exact (((lintegral_mono_set hcov).trans (lintegral_iUnion_le _ _)).trans
    (tsum_le_tsum hshell)).trans_eq <| by
      rw [tsum_ofReal_mul_pow_eq (by positivity) hr₀.le hr₁]; congr 1; dsimp [C]; ring

/-- Gaussian dyadic-shell bound (`Q > 0`, `c > 0`): `exp (-c * dist x₀ y ^ 2 / t)` integrates over
`X` to at most `C * t ^ (Q / 2)` with `C > 0` independent of `x₀ : X` and `t > 0`. -/
theorem lintegral_exp_neg_dist_sq_le {Q c : ℝ} {C_vol : ℝ≥0} {μ : Measure X}
    (hμ : IsUpperAhlforsRegularWith Q C_vol μ) (hQ : 0 < Q) (hc : 0 < c) :
    ∃ C > 0, ∀ x₀ : X, ∀ t > 0,
      ∫⁻ y, ENNReal.ofReal (Real.exp (-c * dist x₀ y ^ 2 / t)) ∂μ ≤
        ENNReal.ofReal (C * t ^ (Q / 2)) := by
  obtain ⟨C_e, hCe, hCe_le⟩ := exists_one_add_rpow_mul_exp_neg_le hc ((Q + 1) / 2)
  have hCvol : (0 : ℝ) < C_vol := hμ.pos
  let C : ℝ := (C_vol : ℝ) + C_e * (C_vol : ℝ) * (2 : ℝ) ^ Q * 2
  refine ⟨C, by positivity, fun x₀ t ht ↦ ?_⟩
  let s : ℝ := Real.sqrt t
  have hs_pos : 0 < s := Real.sqrt_pos.mpr ht
  have hs_sq : s ^ 2 = t := Real.sq_sqrt ht.le
  have hs_pow : s ^ Q = t ^ (Q / 2) := by
    dsimp [s]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]; congr 1; ring
  let A : ℕ → Set X := fun k ↦
    closedBall x₀ ((2 : ℝ) ^ (k + 1) * s) \ closedBall x₀ ((2 : ℝ) ^ k * s)
  have hinner : ∫⁻ y in closedBall x₀ s,
      ENNReal.ofReal (Real.exp (-c * dist x₀ y ^ 2 / t)) ∂μ ≤
        ENNReal.ofReal ((C_vol : ℝ) * t ^ (Q / 2)) := by
    refine ((lintegral_mono fun y ↦ ?_).trans_eq (by simp :
      ∫⁻ _ in closedBall x₀ s, (1 : ℝ≥0∞) ∂μ = μ (closedBall x₀ s))).trans ?_
    · rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr <| div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _)) ht.le)
    · refine (hμ.measure_closedBall_le x₀ hs_pos).trans_eq ?_
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_pos hs_pos,
        ← ENNReal.ofReal_mul C_vol.coe_nonneg, hs_pow]
  have hshell : ∀ k : ℕ, ∫⁻ y in A k,
      ENNReal.ofReal (Real.exp (-c * dist x₀ y ^ 2 / t)) ∂μ ≤
        ENNReal.ofReal
          (C_e * (C_vol : ℝ) * (2 : ℝ) ^ Q * t ^ (Q / 2) * (2⁻¹ : ℝ) ^ k) := fun k ↦ by
    have hmeas : MeasurableSet (A k) :=
      isClosed_closedBall.measurableSet.diff isClosed_closedBall.measurableSet
    have hpt : ∀ y ∈ A k, ENNReal.ofReal (Real.exp (-c * dist x₀ y ^ 2 / t)) ≤
        ENNReal.ofReal (C_e * ((2 : ℝ) ^ (-(Q + 1))) ^ k) := fun y hy ↦ by
      have hgt : (2 : ℝ) ^ k * s < dist x₀ y := by
        simpa [A, Set.mem_sdiff, mem_closedBall, dist_comm] using hy.2
      let u : ℝ := dist x₀ y ^ 2 / t
      have hu_ge : ((2 : ℝ) ^ k) ^ 2 ≤ u := by
        dsimp [u]; rw [le_div_iff₀ ht, ← hs_sq, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hgt.le 2
      have h1 : Real.exp (-c * dist x₀ y ^ 2 / t) ≤ C_e * (1 + u) ^ (-((Q + 1) / 2)) := by
        rw [show -c * dist x₀ y ^ 2 / t = -c * u by dsimp [u]; ring,
          Real.rpow_neg (by positivity), ← div_eq_mul_inv]
        exact (le_div_iff₀ (by positivity)).mpr (by linarith [hCe_le u (by positivity)])
      have h2 : (1 + u) ^ (-((Q + 1) / 2)) ≤ ((2 : ℝ) ^ (-(Q + 1))) ^ k :=
        (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < ((2 : ℝ) ^ k) ^ 2)
          (by linarith) (by linarith)).trans_eq <| by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ k) 2, ← Real.rpow_mul (by positivity),
              show ((2 : ℕ) : ℝ) * -((Q + 1) / 2) = -(Q + 1) by push_cast; ring, two_pow_rpow]
      exact ENNReal.ofReal_le_ofReal (h1.trans (mul_le_mul_of_nonneg_left h2 hCe.le))
    have hμA : μ (A k) ≤
        ENNReal.ofReal ((C_vol : ℝ) * (2 : ℝ) ^ Q * t ^ (Q / 2) * ((2 : ℝ) ^ Q) ^ k) := by
      simpa only [A, hs_pow] using measure_dyadic_shell_le hμ x₀ hs_pos k
    refine (((setLIntegral_mono' hmeas hpt).trans_eq (setLIntegral_const _ _)).trans
      (mul_le_mul_right hμA _)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
    have hhalf : ((2 : ℝ) ^ (-(Q + 1))) ^ k * ((2 : ℝ) ^ Q) ^ k = (2⁻¹ : ℝ) ^ k := by
      rw [← mul_pow, ← Real.rpow_add two_pos,
        show -(Q + 1) + Q = (-1 : ℝ) by ring, Real.rpow_neg_one]
    linear_combination C_e * (C_vol : ℝ) * (2 : ℝ) ^ Q * t ^ (Q / 2) * hhalf
  rw [← setLIntegral_univ]
  calc ∫⁻ y in univ, ENNReal.ofReal (Real.exp (-c * dist x₀ y ^ 2 / t)) ∂μ
    _ ≤ (∫⁻ y in closedBall x₀ s,
          ENNReal.ofReal (Real.exp (-c * dist x₀ y ^ 2 / t)) ∂μ) +
          ∫⁻ y in ⋃ k : ℕ, A k,
            ENNReal.ofReal (Real.exp (-c * dist x₀ y ^ 2 / t)) ∂μ :=
      (lintegral_mono_set (univ_subset_closedBall_union_dyadic x₀ hs_pos)).trans
        (lintegral_union_le _ _ _)
    _ ≤ ENNReal.ofReal ((C_vol : ℝ) * t ^ (Q / 2)) + ∑' k : ℕ, ENNReal.ofReal
          (C_e * (C_vol : ℝ) * (2 : ℝ) ^ Q * t ^ (Q / 2) * (2⁻¹ : ℝ) ^ k) :=
      add_le_add hinner ((lintegral_iUnion_le _ _).trans (tsum_le_tsum hshell))
    _ = ENNReal.ofReal (C * t ^ (Q / 2)) := by
      rw [tsum_ofReal_mul_pow_eq (by positivity) (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; dsimp [C]; ring

/-- Gaussian weight `exp (-c * dist x₀ y ^ 2 / t)` (`c > 0`, `t > 0`) is integrable with respect
to any upper Ahlfors `Q`-regular measure (`Q > 0`). -/
theorem integrable_exp_neg_dist_sq {Q c : ℝ} {C_vol : ℝ≥0} {μ : Measure X}
    (hμ : IsUpperAhlforsRegularWith Q C_vol μ) (hQ : 0 < Q) (hc : 0 < c)
    (x₀ : X) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y ↦ Real.exp (-c * dist x₀ y ^ 2 / t)) μ := by
  obtain ⟨C, hC, hbound⟩ := lintegral_exp_neg_dist_sq_le hμ hQ hc
  have hcont : Continuous (fun y : X ↦ Real.exp (-c * dist x₀ y ^ 2 / t)) :=
    Real.continuous_exp.comp
      ((continuous_const.mul ((continuous_const.dist continuous_id).pow 2)).div_const t)
  exact (integrable_and_integral_le_of_lintegral_le hcont.aestronglyMeasurable
    (ae_of_all _ fun y ↦ Real.exp_nonneg _) (by positivity) (hbound x₀ t ht)).1

/-- Critical-dimensional dyadic-shell bound (`κ = Q > 0`): `(1 + dist x₀ y ^ 2) ^ (-Q / 2)`
integrates over `closedBall x₀ R` (`R ≥ 0`) to at most `C * log (exp 1 + R ^ 2)` with `C > 0`
independent of `x₀, R`. -/
theorem lintegral_one_add_dist_sq_rpow_closedBall_eq_le {Q : ℝ} {C_vol : ℝ≥0} {μ : Measure X}
    (hμ : IsUpperAhlforsRegularWith Q C_vol μ) (hQ : 0 < Q) :
    ∃ C > 0, ∀ x₀ : X, ∀ R ≥ 0,
      ∫⁻ y in closedBall x₀ R, ENNReal.ofReal ((1 + dist x₀ y ^ 2) ^ (-Q / 2)) ∂μ ≤
        ENNReal.ofReal (C * Real.log (Real.exp 1 + R ^ 2)) := by
  have hCvol : (0 : ℝ) < C_vol := hμ.pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C : ℝ := (C_vol : ℝ) * (2 : ℝ) ^ Q * (2 + 1 / (2 * Real.log 2))
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun x₀ R hR ↦ ?_⟩
  have hlog_ge : 1 ≤ Real.log (Real.exp 1 + R ^ 2) :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) (by nlinarith))
  have h2Q : (1 : ℝ) ≤ (2 : ℝ) ^ Q := Real.one_le_rpow one_le_two hQ.le
  have hinner := setLIntegral_one_add_dist_sq_ball_one_le hμ hQ.le x₀
  by_cases hR1 : R ≤ 1
  · refine (lintegral_mono_set (closedBall_subset_closedBall hR1)).trans
      (hinner.trans (ENNReal.ofReal_le_ofReal ?_))
    have hinv : 0 < 1 / (2 * Real.log 2) := by positivity
    have hfac : (1 : ℝ) ≤ (2 : ℝ) ^ Q * (2 + 1 / (2 * Real.log 2)) :=
      one_le_mul_of_one_le_of_one_le h2Q (by linarith)
    exact ((le_mul_of_one_le_right C_vol.coe_nonneg hfac).trans_eq (by dsimp [C]; ring)).trans
      (le_mul_of_one_le_right hC_pos.le hlog_ge)
  · push Not at hR1
    let N : ℕ := ⌊Real.log R / Real.log 2⌋₊ + 1
    let A : ℕ → Set X := fun k ↦
      closedBall x₀ ((2 : ℝ) ^ (k + 1) * 1) \ closedBall x₀ ((2 : ℝ) ^ k * 1)
    have hcov : closedBall x₀ R ⊆ closedBall x₀ 1 ∪ ⋃ k ∈ Finset.range N, A k :=
      fun y hyR ↦ by
        rcases univ_subset_closedBall_union_dyadic x₀ zero_lt_one (mem_univ y) with h1 | h2
        · exact Or.inl h1
        · rcases mem_iUnion.mp h2 with ⟨k, hk⟩
          refine Or.inr (mem_biUnion (Finset.mem_range.mpr ?_) hk)
          have hgt : (2 : ℝ) ^ k < dist y x₀ := by
            simpa [A, Set.mem_sdiff, mem_closedBall] using hk.2
          have hlog_lt : (k : ℝ) < Real.log R / Real.log 2 := (lt_div_iff₀ hlog2).mpr <|
            (Real.log_pow 2 k).symm.trans_lt
              (Real.log_lt_log (by positivity) (hgt.trans_le (mem_closedBall.mp hyR)))
          exact_mod_cast (hlog_lt.trans (Nat.lt_floor_add_one _) :
            (k : ℝ) < (⌊Real.log R / Real.log 2⌋₊ : ℝ) + 1)
    have hN_le :
        (1 : ℝ) + (N : ℝ) ≤ (2 + 1 / (2 * Real.log 2)) * Real.log (Real.exp 1 + R ^ 2) := by
      have hfloor := Nat.floor_le (div_nonneg (Real.log_pos hR1).le hlog2.le)
      have hlogR : 2 * Real.log R ≤ Real.log (Real.exp 1 + R ^ 2) := by
        simpa [Real.log_pow] using Real.log_le_log (by positivity : 0 < R ^ 2)
          (by linarith [Real.exp_pos 1])
      have hN_cast : (N : ℝ) = (⌊Real.log R / Real.log 2⌋₊ : ℝ) + 1 := by
        dsimp [N]; push_cast; rfl
      have hdiv : Real.log R / Real.log 2 ≤
          (1 / (2 * Real.log 2)) * Real.log (Real.exp 1 + R ^ 2) := by
        rw [one_div_mul_eq_div, div_le_div_iff₀ hlog2 (by positivity)]; nlinarith
      linarith
    calc ∫⁻ y in closedBall x₀ R, ENNReal.ofReal ((1 + dist x₀ y ^ 2) ^ (-Q / 2)) ∂μ
      _ ≤ (∫⁻ y in closedBall x₀ 1,
            ENNReal.ofReal ((1 + dist x₀ y ^ 2) ^ (-Q / 2)) ∂μ) +
            ∫⁻ y in ⋃ k ∈ Finset.range N, A k,
              ENNReal.ofReal ((1 + dist x₀ y ^ 2) ^ (-Q / 2)) ∂μ :=
        (lintegral_mono_set hcov).trans (lintegral_union_le _ _ _)
      _ ≤ ENNReal.ofReal (C_vol : ℝ) +
            ∑ _ ∈ Finset.range N, ENNReal.ofReal ((C_vol : ℝ) * (2 : ℝ) ^ Q) :=
        add_le_add hinner ((lintegral_biUnion_finset_le μ (Finset.range N) A _).trans
          (Finset.sum_le_sum fun k _ ↦ by
            simpa [A, sub_self] using setLIntegral_one_add_dist_sq_shell_le hμ hQ.le x₀ k))
      _ = ENNReal.ofReal ((C_vol : ℝ) + (N : ℝ) * ((C_vol : ℝ) * (2 : ℝ) ^ Q)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg N), ← ENNReal.ofReal_add C_vol.coe_nonneg
            (by positivity)]
      _ ≤ ENNReal.ofReal (C * Real.log (Real.exp 1 + R ^ 2)) := ENNReal.ofReal_le_ofReal <|
        (by nlinarith : (C_vol : ℝ) + (N : ℝ) * ((C_vol : ℝ) * (2 : ℝ) ^ Q) ≤
          (C_vol : ℝ) * (2 : ℝ) ^ Q * (1 + (N : ℝ))).trans
          (by dsimp [C]; nlinarith [mul_pos hCvol (Real.rpow_pos_of_pos two_pos Q)])

end DyadicShell

/-! ### 4. Linear Heat-Semigroup Weight Decay Estimates -/

section LinearDecay

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Any Gaussian-bounded kernel `K t x` (`t > 0`) paired with the bounded polynomial weight
`(1 + dist x₀ y ^ 2) ^ (-κ / 2)` (`κ ≥ 0`) is integrable with respect to `μ`. -/
theorem integrable_gaussianKernel_weight {Q M₁ C_K c_K κ : ℝ} {μ : Measure X}
    {K : ℝ → X → X → ℝ} (hK : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K)
    (hκ : 0 ≤ κ) (x₀ x : X) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y ↦ K t x y * (1 + dist x₀ y ^ 2) ^ (-κ / 2)) μ := by
  have hmeas_w : Measurable (fun y : X ↦ (1 + dist x₀ y ^ 2) ^ (-κ / 2)) :=
    ((continuous_const.add ((continuous_const.dist continuous_id).pow 2)).rpow_const
      (fun y ↦ Or.inl (by positivity : (0 : ℝ) < 1 + dist x₀ y ^ 2).ne')).measurable
  exact (integrable_and_integral_le_of_lintegral_le
    ((hK.measurable t x).mul hmeas_w).aestronglyMeasurable
    (ae_of_all _ fun y ↦ mul_nonneg (hK.nonneg ht x y) (Real.rpow_nonneg (by positivity) _))
    hK.M₁_nonneg (lintegral_kernel_mul_weight_le_M₁ hK hκ x₀ x ht)).1

/-- Super-dimensional linear weight decay (`κ > Q > 0`):
`∫ y, K t x y * (1 + dist x₀ y ^ 2) ^ (-κ / 2) ∂μ` is bounded by
`C * (1 + t + dist x₀ x ^ 2) ^ (-Q / 2)` uniformly in `x₀, x : X` and `t > 0`. -/
theorem exists_integral_gaussianKernel_weight_le_of_gt {Q M₁ C_K c_K κ : ℝ} {C_vol : ℝ≥0}
    {μ : Measure X} {K : ℝ → X → X → ℝ} (hμ : IsUpperAhlforsRegularWith Q C_vol μ)
    (hQ : 0 < Q) (hκ : Q < κ) (hK : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K) :
    ∃ C > 0, ∀ x₀ x : X, ∀ t > 0,
      ∫ y, K t x y * (1 + dist x₀ y ^ 2) ^ (-κ / 2) ∂μ ≤
        C * (1 + t + dist x₀ x ^ 2) ^ (-Q / 2) := by
  have hκ_pos : 0 < κ := hQ.trans hκ
  obtain ⟨C₁, hC₁, hL₁⟩ := lintegral_one_add_dist_sq_rpow_le hμ hQ hκ
  obtain ⟨C_e, hCe, hCe_le⟩ :=
    exists_rpow_mul_exp_neg_le (div_pos hK.c_K_pos (by norm_num : (0 : ℝ) < 4))
      (by linarith : 0 ≤ Q / 2)
  have hCK := hK.C_K_pos; have hM₁ := hK.M₁_nonneg
  let C : ℝ := max (M₁ * (8 : ℝ) ^ (Q / 2) + C_K * C_e * C₁ * (4 : ℝ) ^ (Q / 2))
    (C_K * C₁ * (4 : ℝ) ^ (Q / 2))
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C, hC_pos, fun x₀ x t ht ↦ ?_⟩
  refine (integrable_and_integral_le_of_lintegral_le
    (integrable_gaussianKernel_weight hK hκ_pos.le x₀ x ht).aestronglyMeasurable
    (ae_of_all _ fun y ↦ mul_nonneg (hK.nonneg ht x y) (Real.rpow_nonneg (by positivity) _))
    (by positivity) ?_).2
  let d : ℝ := dist x₀ x
  by_cases hsmall : t + d ^ 2 ≤ 1
  · refine (lintegral_kernel_mul_weight_le_M₁ hK hκ_pos.le x₀ x ht).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hpow : (1 : ℝ) ≤ (8 : ℝ) ^ (Q / 2) * (1 + t + d ^ 2) ^ (-Q / 2) := by
      simpa using rpow_neg_half_le_mul zero_lt_one (by positivity : 0 < 1 + t + d ^ 2)
        (by norm_num : (0 : ℝ) < 8) hQ.le (by linarith)
    have h1 : M₁ ≤ (M₁ * (8 : ℝ) ^ (Q / 2)) * (1 + t + d ^ 2) ^ (-Q / 2) := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hpow hM₁
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right (by positivity)).trans (le_max_left _ _)) (by positivity))
  · push Not at hsmall
    by_cases hdt : d ^ 2 ≤ t
    · have htpow := rpow_neg_half_le_mul ht (by positivity : 0 < 1 + t + d ^ 2)
        (by norm_num : (0 : ℝ) < 4) hQ.le (by linarith)
      rw [← setLIntegral_univ]
      calc ∫⁻ y in univ, ENNReal.ofReal (K t x y * (1 + dist x₀ y ^ 2) ^ (-κ / 2)) ∂μ
        _ ≤ ENNReal.ofReal (C_K * t ^ (-Q / 2)) *
              ∫⁻ y in univ, ENNReal.ofReal ((1 + dist x₀ y ^ 2) ^ (-κ / 2)) ∂μ :=
          setLIntegral_kernel_mul_le_of_kernel_le MeasurableSet.univ (by positivity)
            (fun y _ ↦ Real.rpow_nonneg (by positivity) _) (fun y _ ↦ hK.le_rpow ht x y)
        _ ≤ ENNReal.ofReal (C_K * t ^ (-Q / 2)) * ENNReal.ofReal C₁ := by
          rw [setLIntegral_univ]; exact mul_le_mul_right (hL₁ x₀) _
        _ = ENNReal.ofReal (C_K * C₁ * t ^ (-Q / 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        _ ≤ ENNReal.ofReal (C * (1 + t + d ^ 2) ^ (-Q / 2)) := ENNReal.ofReal_le_ofReal <|
          (mul_le_mul_of_nonneg_left htpow (by positivity)).trans <| by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    · push Not at hdt
      have hd_pos : 0 < d := by nlinarith [dist_nonneg (x := x₀) (y := x)]
      have hdpow := rpow_neg_half_le_mul (sq_pos_of_pos hd_pos)
        (by positivity : 0 < 1 + t + d ^ 2) (by norm_num : (0 : ℝ) < 4) hQ.le (by linarith)
      let S : Set X := closedBall x₀ (d / 2)
      refine lintegral_le_of_split (S := S)
        (A := C_K * C_e * C₁ * (4 : ℝ) ^ (Q / 2) * (1 + t + d ^ 2) ^ (-Q / 2))
        (B := M₁ * (8 : ℝ) ^ (Q / 2) * (1 + t + d ^ 2) ^ (-Q / 2))
        (by positivity) (by positivity)
        (by
          have hmax := le_max_left
            (M₁ * (8 : ℝ) ^ (Q / 2) + C_K * C_e * C₁ * (4 : ℝ) ^ (Q / 2))
            (C_K * C₁ * (4 : ℝ) ^ (Q / 2))
          nlinarith [show 0 ≤ (1 + t + d ^ 2) ^ (-Q / 2) by positivity]) ?_
        (setLIntegral_kernel_mul_weight_compl_half_ball_le hK hQ hκ.le ht hdt)
      calc ∫⁻ y in S, ENNReal.ofReal (K t x y * (1 + dist x₀ y ^ 2) ^ (-κ / 2)) ∂μ
        _ ≤ ENNReal.ofReal (C_K * C_e * (d ^ 2) ^ (-Q / 2)) *
              ∫⁻ y in S, ENNReal.ofReal ((1 + dist x₀ y ^ 2) ^ (-κ / 2)) ∂μ :=
          setLIntegral_kernel_mul_le_of_kernel_le isClosed_closedBall.measurableSet (by positivity)
            (fun y _ ↦ Real.rpow_nonneg (by positivity) _)
            (fun y hy ↦ kernel_le_on_half_ball hK hCe_le ht hd_pos hy)
        _ ≤ ENNReal.ofReal (C_K * C_e * (d ^ 2) ^ (-Q / 2)) * ENNReal.ofReal C₁ :=
          mul_le_mul_right ((setLIntegral_le_lintegral S _).trans (hL₁ x₀)) _
        _ = ENNReal.ofReal (C_K * C_e * C₁ * (d ^ 2) ^ (-Q / 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        _ ≤ ENNReal.ofReal
              (C_K * C_e * C₁ * (4 : ℝ) ^ (Q / 2) * (1 + t + d ^ 2) ^ (-Q / 2)) :=
          ENNReal.ofReal_le_ofReal <| by
            have h := mul_le_mul_of_nonneg_left hdpow (by positivity : 0 ≤ C_K * C_e * C₁)
            linarith

private theorem exists_lintegral_gaussianKernel_hom_weight_le_of_lt {Q M₁ C_K c_K κ : ℝ}
    {C_vol : ℝ≥0} {μ : Measure X} {K : ℝ → X → X → ℝ}
    (hμ : IsUpperAhlforsRegularWith Q C_vol μ) (hκ₀ : 0 < κ) (hκQ : κ < Q)
    (hK : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K) :
    ∃ C > 0, ∀ x₀ x : X, ∀ t > 0,
      ∫⁻ y, ENNReal.ofReal (K t x y * dist x₀ y ^ (-κ)) ∂μ ≤
        ENNReal.ofReal (C * (t + dist x₀ x ^ 2) ^ (-κ / 2)) := by
  have hQ : 0 < Q := hκ₀.trans hκQ
  obtain ⟨C₂, hC₂, hL₂⟩ := lintegral_dist_rpow_closedBall_le hμ hκ₀ hκQ
  obtain ⟨C_e, hCe, hCe_le⟩ :=
    exists_rpow_mul_exp_neg_le (div_pos hK.c_K_pos (by norm_num : (0 : ℝ) < 4))
      (by linarith : 0 ≤ Q / 2)
  have hCK := hK.C_K_pos; have hM₁ := hK.M₁_nonneg
  let C_a : ℝ := (C_K * C₂ + M₁) * (2 : ℝ) ^ (κ / 2)
  let C_b : ℝ :=
    (C_K * C_e * C₂ * (2 : ℝ) ^ (κ - Q) + M₁ * (2 : ℝ) ^ κ) * (2 : ℝ) ^ (κ / 2)
  let C : ℝ := max C_a C_b
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun x₀ x t ht ↦ ?_⟩
  let d : ℝ := dist x₀ x
  by_cases hdt : d ^ 2 ≤ t
  · let R : ℝ := Real.sqrt t
    have hR_pos : 0 < R := Real.sqrt_pos.mpr ht
    have hR_pow : ∀ a : ℝ, R ^ a = t ^ (a / 2) := fun a ↦ by
      dsimp [R]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]; congr 1; ring
    let S : Set X := closedBall x₀ R
    have hmeasS : MeasurableSet S := isClosed_closedBall.measurableSet
    have htpow := rpow_neg_half_le_mul ht (by positivity : 0 < t + d ^ 2) two_pos
      hκ₀.le (by linarith)
    refine lintegral_le_of_split (S := S)
      (A := C_K * C₂ * t ^ (-κ / 2)) (B := M₁ * t ^ (-κ / 2))
      (by positivity) (by positivity)
      (by
        have h1 := mul_le_mul_of_nonneg_left htpow (by positivity : 0 ≤ C_K * C₂ + M₁)
        have h2 := mul_le_mul_of_nonneg_right (le_max_left C_a C_b)
          (by positivity : 0 ≤ (t + d ^ 2) ^ (-κ / 2))
        dsimp only [C, C_a] at h2 ⊢; linarith) ?_ ?_
    · calc ∫⁻ y in S, ENNReal.ofReal (K t x y * dist x₀ y ^ (-κ)) ∂μ
        _ ≤ ENNReal.ofReal (C_K * t ^ (-Q / 2)) *
              ∫⁻ y in S, ENNReal.ofReal (dist x₀ y ^ (-κ)) ∂μ :=
          setLIntegral_kernel_mul_le_of_kernel_le hmeasS (by positivity)
            (fun y _ ↦ Real.rpow_nonneg dist_nonneg _) (fun y _ ↦ hK.le_rpow ht x y)
        _ ≤ ENNReal.ofReal (C_K * t ^ (-Q / 2)) * ENNReal.ofReal (C₂ * R ^ (Q - κ)) :=
          mul_le_mul_right (hL₂ x₀ R hR_pos) _
        _ = ENNReal.ofReal (C_K * C₂ * t ^ (-κ / 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity), hR_pow]; congr 1
          have ht_comb : t ^ (-Q / 2) * t ^ ((Q - κ) / 2) = t ^ (-κ / 2) := by
            rw [← Real.rpow_add ht]; congr 1; ring
          linear_combination C_K * C₂ * ht_comb
    · exact setLIntegral_kernel_mul_le_of_weight_le hK ht x hmeasS.compl
        (B := t ^ (-κ / 2)) (by positivity) fun y hy ↦ by
          have hy' : R < dist x₀ y := by
            simpa [S, mem_compl_iff, mem_closedBall, dist_comm] using hy
          rw [← hR_pow (-κ)]; exact Real.rpow_le_rpow_of_nonpos hR_pos hy'.le (by linarith)
  · push Not at hdt
    have hd_pos : 0 < d := by nlinarith [dist_nonneg (x := x₀) (y := x)]
    let S : Set X := closedBall x₀ (d / 2)
    have hmeasS : MeasurableSet S := isClosed_closedBall.measurableSet
    have hd2_eq : ∀ a : ℝ, (d ^ 2) ^ (a / 2) = d ^ a := fun a ↦ by
      rw [← Real.rpow_natCast d 2, ← Real.rpow_mul hd_pos.le]; congr 1; push_cast; ring
    have hdpow : d ^ (-κ) ≤ (2 : ℝ) ^ (κ / 2) * (t + d ^ 2) ^ (-κ / 2) := by
      rw [← hd2_eq (-κ)]
      exact rpow_neg_half_le_mul (sq_pos_of_pos hd_pos)
        (by positivity) two_pos hκ₀.le (by linarith)
    refine lintegral_le_of_split (S := S)
      (A := C_K * C_e * C₂ * (2 : ℝ) ^ (κ - Q) * d ^ (-κ))
      (B := M₁ * (2 : ℝ) ^ κ * d ^ (-κ))
      (by positivity) (by positivity)
      (by
        have h1 := mul_le_mul_of_nonneg_left hdpow
          (by positivity : 0 ≤ C_K * C_e * C₂ * (2 : ℝ) ^ (κ - Q) + M₁ * (2 : ℝ) ^ κ)
        have h2 := mul_le_mul_of_nonneg_right (le_max_right C_a C_b)
          (by positivity : 0 ≤ (t + d ^ 2) ^ (-κ / 2))
        dsimp only [C, C_b] at h2 ⊢; linarith) ?_ ?_
    · calc ∫⁻ y in S, ENNReal.ofReal (K t x y * dist x₀ y ^ (-κ)) ∂μ
        _ ≤ ENNReal.ofReal (C_K * C_e * (d ^ 2) ^ (-Q / 2)) *
              ∫⁻ y in S, ENNReal.ofReal (dist x₀ y ^ (-κ)) ∂μ :=
          setLIntegral_kernel_mul_le_of_kernel_le hmeasS (by positivity)
            (fun y _ ↦ Real.rpow_nonneg dist_nonneg _)
            (fun y hy ↦ kernel_le_on_half_ball hK hCe_le ht hd_pos hy)
        _ ≤ ENNReal.ofReal (C_K * C_e * (d ^ 2) ^ (-Q / 2)) *
              ENNReal.ofReal (C₂ * (d / 2) ^ (Q - κ)) :=
          mul_le_mul_right (hL₂ x₀ (d / 2) (half_pos hd_pos)) _
        _ = ENNReal.ofReal (C_K * C_e * C₂ * (2 : ℝ) ^ (κ - Q) * d ^ (-κ)) := by
          rw [← ENNReal.ofReal_mul (by positivity), hd2_eq (-Q)]; congr 1
          rw [Real.div_rpow hd_pos.le zero_le_two, div_eq_mul_inv,
            ← Real.rpow_neg zero_le_two, show -(Q - κ) = κ - Q by ring]
          have hd_comb : d ^ (-Q) * d ^ (Q - κ) = d ^ (-κ) := by
            rw [← Real.rpow_add hd_pos]; congr 1; ring
          linear_combination C_K * C_e * C₂ * (2 : ℝ) ^ (κ - Q) * hd_comb
    · simpa [mul_assoc] using setLIntegral_kernel_mul_le_of_weight_le hK ht x hmeasS.compl
        (B := (2 : ℝ) ^ κ * d ^ (-κ)) (by positivity) fun y hy ↦ by
          have hy' : d / 2 < dist x₀ y := by
            simpa [S, mem_compl_iff, mem_closedBall, dist_comm] using hy
          exact (Real.rpow_le_rpow_of_nonpos (half_pos hd_pos) hy'.le (by linarith)).trans_eq
            (by rw [Real.div_rpow hd_pos.le zero_le_two, div_eq_mul_inv,
              ← Real.rpow_neg zero_le_two, neg_neg, mul_comm])

/-- Integrability of the sub-dimensional singular weight paired with a Gaussian-bounded kernel
(`0 < κ < Q`, `t > 0`). -/
theorem integrable_gaussianKernel_hom_weight_of_lt {Q M₁ C_K c_K κ : ℝ} {C_vol : ℝ≥0}
    {μ : Measure X} {K : ℝ → X → X → ℝ} (hμ : IsUpperAhlforsRegularWith Q C_vol μ)
    (hκ₀ : 0 < κ) (hκQ : κ < Q) (hK : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K)
    (x₀ x : X) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y ↦ K t x y * dist x₀ y ^ (-κ)) μ := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_lintegral_gaussianKernel_hom_weight_le_of_lt hμ hκ₀ hκQ hK
  have hmeas_w : Measurable (fun y : X ↦ dist x₀ y ^ (-κ)) :=
    (continuous_const.dist continuous_id).measurable.pow_const (-κ)
  exact (integrable_and_integral_le_of_lintegral_le
    ((hK.measurable t x).mul hmeas_w).aestronglyMeasurable
    (ae_of_all _ fun y ↦ mul_nonneg (hK.nonneg ht x y) (Real.rpow_nonneg dist_nonneg _))
    (by positivity) (hbound x₀ x t ht)).1

/-- Sub-dimensional homogeneous linear weight decay (`0 < κ < Q`):
`∫ y, K t x y * dist x₀ y ^ (-κ) ∂μ ≤ C * (t + dist x₀ x ^ 2) ^ (-κ / 2)`
uniformly in `x₀, x : X` and `t > 0`. -/
theorem exists_integral_gaussianKernel_hom_weight_le_of_lt {Q M₁ C_K c_K κ : ℝ}
    {C_vol : ℝ≥0} {μ : Measure X} {K : ℝ → X → X → ℝ}
    (hμ : IsUpperAhlforsRegularWith Q C_vol μ) (hκ₀ : 0 < κ) (hκQ : κ < Q)
    (hK : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K) :
    ∃ C > 0, ∀ x₀ x : X, ∀ t > 0,
      ∫ y, K t x y * dist x₀ y ^ (-κ) ∂μ ≤ C * (t + dist x₀ x ^ 2) ^ (-κ / 2) := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_lintegral_gaussianKernel_hom_weight_le_of_lt hμ hκ₀ hκQ hK
  exact ⟨C, hC, fun x₀ x t ht ↦ (integrable_and_integral_le_of_lintegral_le
    (integrable_gaussianKernel_hom_weight_of_lt hμ hκ₀ hκQ hK x₀ x ht).aestronglyMeasurable
    (ae_of_all _ fun y ↦ mul_nonneg (hK.nonneg ht x y) (Real.rpow_nonneg dist_nonneg _))
    (by positivity) (hbound x₀ x t ht)).2⟩

/-- Sub-dimensional inhomogeneous linear weight decay (`0 < κ < Q`):
`∫ y, K t x y * (1 + dist x₀ y ^ 2) ^ (-κ / 2) ∂μ` is bounded by
`C * (1 + t + dist x₀ x ^ 2) ^ (-κ / 2)` uniformly in `x₀, x : X` and `t > 0`. -/
theorem exists_integral_gaussianKernel_weight_le_of_lt {Q M₁ C_K c_K κ : ℝ} {C_vol : ℝ≥0}
    {μ : Measure X} {K : ℝ → X → X → ℝ} (hμ : IsUpperAhlforsRegularWith Q C_vol μ)
    (hκ₀ : 0 < κ) (hκQ : κ < Q) (hK : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K) :
    ∃ C > 0, ∀ x₀ x : X, ∀ t > 0,
      ∫ y, K t x y * (1 + dist x₀ y ^ 2) ^ (-κ / 2) ∂μ ≤
        C * (1 + t + dist x₀ x ^ 2) ^ (-κ / 2) := by
  have hQ : 0 < Q := hκ₀.trans hκQ
  obtain ⟨C_h, hCh, hhom⟩ :=
    exists_lintegral_gaussianKernel_hom_weight_le_of_lt hμ hκ₀ hκQ hK
  let C : ℝ := max (M₁ * (2 : ℝ) ^ (κ / 2)) (C_h * (2 : ℝ) ^ (κ / 2))
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C, hC_pos, fun x₀ x t ht ↦ ?_⟩
  refine (integrable_and_integral_le_of_lintegral_le
    (integrable_gaussianKernel_weight hK hκ₀.le x₀ x ht).aestronglyMeasurable
    (ae_of_all _ fun y ↦ mul_nonneg (hK.nonneg ht x y) (Real.rpow_nonneg (by positivity) _))
    (by positivity) ?_).2
  by_cases hsmall : t + dist x₀ x ^ 2 ≤ 1
  · refine (lintegral_kernel_mul_weight_le_M₁ hK hκ₀.le x₀ x ht).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (κ / 2) * (1 + t + dist x₀ x ^ 2) ^ (-κ / 2) := by
      simpa using rpow_neg_half_le_mul zero_lt_one (by positivity) two_pos hκ₀.le (by linarith)
    have h1 : M₁ ≤ (M₁ * (2 : ℝ) ^ (κ / 2)) * (1 + t + dist x₀ x ^ 2) ^ (-κ / 2) := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hpow hK.M₁_nonneg
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · push Not at hsmall
    have hae_pos : ∀ᵐ y ∂μ, y ∉ closedBall x₀ 0 := by
      rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using hμ.measure_closedBall_zero hQ x₀
    have hae : ∀ᵐ y ∂μ, ENNReal.ofReal (K t x y * (1 + dist x₀ y ^ 2) ^ (-κ / 2)) ≤
        ENNReal.ofReal (K t x y * dist x₀ y ^ (-κ)) := by
      filter_upwards [hae_pos] with y hy
      have hd_pos : 0 < dist x₀ y := by simpa [mem_closedBall, dist_comm, not_le] using hy
      have hw : (1 + dist x₀ y ^ 2) ^ (-κ / 2) ≤ dist x₀ y ^ (-κ) := by
        refine (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hd_pos) (by linarith)
          (by linarith)).trans_eq ?_
        rw [← Real.rpow_natCast (dist x₀ y) 2, ← Real.rpow_mul hd_pos.le]
        congr 1; push_cast; ring
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hw (hK.nonneg ht x y))
    have hpow := rpow_neg_half_le_mul (by positivity : 0 < t + dist x₀ x ^ 2)
      (by positivity : 0 < 1 + t + dist x₀ x ^ 2) two_pos hκ₀.le (by linarith)
    refine (lintegral_mono_ae hae).trans ((hhom x₀ x t ht).trans (ENNReal.ofReal_le_ofReal ?_))
    have h1 : C_h * (t + dist x₀ x ^ 2) ^ (-κ / 2) ≤
        (C_h * (2 : ℝ) ^ (κ / 2)) * (1 + t + dist x₀ x ^ 2) ^ (-κ / 2) := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hpow hCh.le
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- Critical-dimensional linear weight decay (`κ = Q > 0`):
`∫ y, K t x y * (1 + dist x₀ y ^ 2) ^ (-Q / 2) ∂μ ≤`
`C * (1 + t + dist x₀ x ^ 2) ^ (-Q / 2) * Real.log (Real.exp 1 + t + dist x₀ x ^ 2)`
uniformly in `x₀, x : X` and `t > 0`. -/
theorem exists_integral_gaussianKernel_weight_le_of_eq {Q M₁ C_K c_K : ℝ} {C_vol : ℝ≥0}
    {μ : Measure X} {K : ℝ → X → X → ℝ} (hμ : IsUpperAhlforsRegularWith Q C_vol μ)
    (hQ : 0 < Q) (hK : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K) :
    ∃ C > 0, ∀ x₀ x : X, ∀ t > 0,
      ∫ y, K t x y * (1 + dist x₀ y ^ 2) ^ (-Q / 2) ∂μ ≤
        C * (1 + t + dist x₀ x ^ 2) ^ (-Q / 2) *
          Real.log (Real.exp 1 + t + dist x₀ x ^ 2) := by
  obtain ⟨C_l, hCl, hL_eq⟩ := lintegral_one_add_dist_sq_rpow_closedBall_eq_le hμ hQ
  obtain ⟨C_e, hCe, hCe_le⟩ :=
    exists_rpow_mul_exp_neg_le (div_pos hK.c_K_pos (by norm_num : (0 : ℝ) < 4))
      (by linarith : 0 ≤ Q / 2)
  have hCK := hK.C_K_pos; have hM₁ := hK.M₁_nonneg
  let C : ℝ := max (C_K * C_l * (4 : ℝ) ^ (Q / 2) + M₁ * (2 : ℝ) ^ (Q / 2))
    (C_K * C_e * C_l * (4 : ℝ) ^ (Q / 2) + M₁ * (8 : ℝ) ^ (Q / 2))
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun x₀ x t ht ↦ ?_⟩
  let d : ℝ := dist x₀ x
  let L : ℝ := Real.log (Real.exp 1 + t + d ^ 2)
  have hL_ge : 1 ≤ L := by
    dsimp [L]; nth_rw 1 [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [sq_nonneg d])
  have hL_nn : 0 ≤ L := by linarith
  refine (integrable_and_integral_le_of_lintegral_le
    (integrable_gaussianKernel_weight hK hQ.le x₀ x ht).aestronglyMeasurable
    (ae_of_all _ fun y ↦ mul_nonneg (hK.nonneg ht x y) (Real.rpow_nonneg (by positivity) _))
    (mul_nonneg (by positivity) hL_nn) ?_).2
  by_cases hsmall : t + d ^ 2 ≤ 1
  · refine (lintegral_kernel_mul_weight_le_M₁ hK hQ.le x₀ x ht).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (Q / 2) * (1 + t + d ^ 2) ^ (-Q / 2) := by
      simpa using rpow_neg_half_le_mul zero_lt_one (by positivity) two_pos hQ.le (by linarith)
    have h0 : M₁ ≤ (M₁ * (2 : ℝ) ^ (Q / 2)) * (1 + t + d ^ 2) ^ (-Q / 2) := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hpow hM₁
    have h1 : M₁ ≤ C * (1 + t + d ^ 2) ^ (-Q / 2) :=
      h0.trans (mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_left (by positivity)).trans (le_max_left _ _)) (by positivity))
    exact h1.trans (le_mul_of_one_le_right (by positivity) hL_ge)
  · push Not at hsmall
    by_cases hdt : d ^ 2 ≤ t
    · let S : Set X := closedBall x₀ (Real.sqrt t)
      have hmeasS : MeasurableSet S := isClosed_closedBall.measurableSet
      have htpow := rpow_neg_half_le_mul ht (by positivity : 0 < 1 + t + d ^ 2)
        (by norm_num : (0 : ℝ) < 4) hQ.le (by linarith)
      refine lintegral_le_of_split (S := S)
        (A := C_K * C_l * (4 : ℝ) ^ (Q / 2) * (1 + t + d ^ 2) ^ (-Q / 2) * L)
        (B := M₁ * (2 : ℝ) ^ (Q / 2) * (1 + t + d ^ 2) ^ (-Q / 2) * L)
        (by positivity) (by positivity)
        (by
          have hmax := le_max_left
            (C_K * C_l * (4 : ℝ) ^ (Q / 2) + M₁ * (2 : ℝ) ^ (Q / 2))
            (C_K * C_e * C_l * (4 : ℝ) ^ (Q / 2) + M₁ * (8 : ℝ) ^ (Q / 2))
          nlinarith [mul_nonneg (by positivity : 0 ≤ (1 + t + d ^ 2) ^ (-Q / 2)) hL_nn]) ?_ ?_
      · have hlogR : Real.log (Real.exp 1 + Real.sqrt t ^ 2) ≤ L := by
          rw [Real.sq_sqrt ht.le]
          exact Real.log_le_log (by linarith [Real.exp_pos 1]) (by linarith [sq_nonneg d])
        have hlogR_nn : 0 ≤ Real.log (Real.exp 1 + Real.sqrt t ^ 2) :=
          Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ), sq_nonneg (Real.sqrt t)])
        calc ∫⁻ y in S, ENNReal.ofReal (K t x y * (1 + dist x₀ y ^ 2) ^ (-Q / 2)) ∂μ
          _ ≤ ENNReal.ofReal (C_K * t ^ (-Q / 2)) *
                ∫⁻ y in S, ENNReal.ofReal ((1 + dist x₀ y ^ 2) ^ (-Q / 2)) ∂μ :=
            setLIntegral_kernel_mul_le_of_kernel_le hmeasS (by positivity)
              (fun y _ ↦ Real.rpow_nonneg (by positivity) _) (fun y _ ↦ hK.le_rpow ht x y)
          _ ≤ ENNReal.ofReal (C_K * t ^ (-Q / 2)) *
                ENNReal.ofReal (C_l * Real.log (Real.exp 1 + Real.sqrt t ^ 2)) :=
            mul_le_mul_right (hL_eq x₀ (Real.sqrt t) (Real.sqrt_nonneg t)) _
          _ = ENNReal.ofReal
                (C_K * C_l * t ^ (-Q / 2) * Real.log (Real.exp 1 + Real.sqrt t ^ 2)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
          _ ≤ ENNReal.ofReal
                (C_K * C_l * (4 : ℝ) ^ (Q / 2) * (1 + t + d ^ 2) ^ (-Q / 2) * L) :=
            ENNReal.ofReal_le_ofReal <| by
              have h := mul_le_mul
                (mul_le_mul_of_nonneg_left htpow (by positivity : 0 ≤ C_K * C_l))
                hlogR hlogR_nn (by positivity)
              linarith
      · refine (setLIntegral_kernel_mul_le_of_weight_le hK ht x hmeasS.compl
          (B := (2 : ℝ) ^ (Q / 2) * (1 + t + d ^ 2) ^ (-Q / 2)) (by positivity) fun y hy ↦ by
            have hy' : Real.sqrt t < dist x₀ y := by
              simpa [S, mem_compl_iff, mem_closedBall, dist_comm] using hy
            have hsq : t < dist x₀ y ^ 2 := by
              rw [← Real.sq_sqrt ht.le]
              exact pow_lt_pow_left₀ hy' (Real.sqrt_nonneg t) two_ne_zero
            have h1 : (1 + dist x₀ y ^ 2) ^ (-Q / 2) ≤ (1 + t) ^ (-Q / 2) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
            have h2 : (1 + t) ^ (-Q / 2) ≤ (2 : ℝ) ^ (Q / 2) * (1 + t + d ^ 2) ^ (-Q / 2) :=
              rpow_neg_half_le_mul (by positivity) (by positivity) two_pos hQ.le (by linarith)
            exact h1.trans h2).trans (ENNReal.ofReal_le_ofReal ?_)
        rw [← mul_assoc]; exact le_mul_of_one_le_right (by positivity) hL_ge
    · push Not at hdt
      have hd_pos : 0 < d := by nlinarith [dist_nonneg (x := x₀) (y := x)]
      have hdpow := rpow_neg_half_le_mul (sq_pos_of_pos hd_pos)
        (by positivity : 0 < 1 + t + d ^ 2) (by norm_num : (0 : ℝ) < 4) hQ.le (by linarith)
      let S : Set X := closedBall x₀ (d / 2)
      refine lintegral_le_of_split (S := S)
        (A := C_K * C_e * C_l * (4 : ℝ) ^ (Q / 2) * (1 + t + d ^ 2) ^ (-Q / 2) * L)
        (B := M₁ * (8 : ℝ) ^ (Q / 2) * (1 + t + d ^ 2) ^ (-Q / 2) * L)
        (by positivity) (by positivity)
        (by
          have hmax := le_max_right
            (C_K * C_l * (4 : ℝ) ^ (Q / 2) + M₁ * (2 : ℝ) ^ (Q / 2))
            (C_K * C_e * C_l * (4 : ℝ) ^ (Q / 2) + M₁ * (8 : ℝ) ^ (Q / 2))
          nlinarith [mul_nonneg (by positivity : 0 ≤ (1 + t + d ^ 2) ^ (-Q / 2)) hL_nn]) ?_
        ((setLIntegral_kernel_mul_weight_compl_half_ball_le hK hQ le_rfl ht hdt).trans
          (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (by positivity) hL_ge)))
      have hlogd : Real.log (Real.exp 1 + (d / 2) ^ 2) ≤ L :=
        Real.log_le_log (by linarith [Real.exp_pos 1, sq_nonneg (d / 2)]) (by nlinarith)
      have hlogd_nn : 0 ≤ Real.log (Real.exp 1 + (d / 2) ^ 2) :=
        Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ), sq_nonneg (d / 2)])
      calc ∫⁻ y in S, ENNReal.ofReal (K t x y * (1 + dist x₀ y ^ 2) ^ (-Q / 2)) ∂μ
        _ ≤ ENNReal.ofReal (C_K * C_e * (d ^ 2) ^ (-Q / 2)) *
              ENNReal.ofReal (C_l * Real.log (Real.exp 1 + (d / 2) ^ 2)) :=
          (setLIntegral_kernel_mul_le_of_kernel_le isClosed_closedBall.measurableSet (by positivity)
            (fun y _ ↦ Real.rpow_nonneg (by positivity) _)
            (fun y hy ↦ kernel_le_on_half_ball hK hCe_le ht hd_pos hy)).trans
            (mul_le_mul_right (hL_eq x₀ (d / 2) (by positivity)) _)
        _ = ENNReal.ofReal (C_K * C_e * C_l * (d ^ 2) ^ (-Q / 2) *
              Real.log (Real.exp 1 + (d / 2) ^ 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        _ ≤ ENNReal.ofReal
              (C_K * C_e * C_l * (4 : ℝ) ^ (Q / 2) * (1 + t + d ^ 2) ^ (-Q / 2) * L) :=
          ENNReal.ofReal_le_ofReal <| by
            have h := mul_le_mul
              (mul_le_mul_of_nonneg_left hdpow (by positivity : 0 ≤ C_K * C_e * C_l))
              hlogd hlogd_nn (by positivity)
            linarith

end LinearDecay

/-! ### 5. Nontrivial Positive and Negative Witnesses on `(ℝ, volume)` -/

section RealWitnesses

/-- The 1D Euclidean heat kernel `(t, x, y) ↦ (4 * π * t) ^ (-1/2) * exp (-(x - y)^2 / (4 * t))`
satisfies `HasGaussianKernelUpperBound` with `Q = 1`, `M₁ = 1`, `C_K = (4 * π) ^ (-1/2)`,
`c_K = 1 / 4` relative to Lebesgue measure on `ℝ`. -/
theorem hasGaussianKernelUpperBound_heatKernel_real :
    HasGaussianKernelUpperBound 1 1 ((4 * Real.pi) ^ (-(1 / 2 : ℝ))) (1 / 4)
      (volume : Measure ℝ)
      (fun t x y ↦
        (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x - y) ^ 2 / (4 * t))) := by
  refine ⟨zero_le_one, Real.rpow_pos_of_pos (by positivity) _, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro x
    have h1 : Measurable (fun p : ℝ × ℝ ↦ (4 * Real.pi * p.1) ^ (-(1 / 2 : ℝ))) :=
      (measurable_const.mul measurable_fst).pow_const _
    have h2 : Measurable (fun p : ℝ × ℝ ↦ Real.exp (-(x - p.2) ^ 2 / (4 * p.1))) :=
      Real.continuous_exp.measurable.comp <|
        (((measurable_const.sub measurable_snd).pow_const 2).neg).div
          (measurable_const.mul measurable_fst)
    exact h1.mul h2
  · intro t ht x y
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _)
  · intro t ht x
    let b : ℝ := (4 * t)⁻¹
    have hb : 0 < b := inv_pos.mpr (by positivity)
    have htrans : ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-(x - y) ^ 2 / (4 * t))) ∂volume =
        ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-b * y ^ 2)) ∂volume := by
      have h1 : (fun y : ℝ ↦ ENNReal.ofReal (Real.exp (-(x - y) ^ 2 / (4 * t)))) =
          fun y : ℝ ↦ ENNReal.ofReal (Real.exp (-b * (y - x) ^ 2)) := by
        ext y; congr 2; dsimp [b]; ring
      rw [h1]
      exact lintegral_sub_right_eq_self
        (fun y : ℝ ↦ ENNReal.ofReal (Real.exp (-b * y ^ 2))) x
    have hgauss : ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-b * y ^ 2)) ∂volume =
        ENNReal.ofReal (Real.sqrt (Real.pi / b)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq hb)
        (ae_of_all _ fun y ↦ Real.exp_nonneg _), integral_gaussian b]
    have hmul : (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Real.pi / b) = 1 := by
      have hpi : Real.pi / b = 4 * Real.pi * t := by dsimp [b]; field_simp
      rw [hpi, Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity : 0 < 4 * Real.pi * t),
        neg_add_cancel, Real.rpow_zero]
    refine le_of_eq ?_
    have hsplit : (fun y : ℝ ↦ ENNReal.ofReal
          ((4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x - y) ^ 2 / (4 * t)))) =
        fun y : ℝ ↦ ENNReal.ofReal ((4 * Real.pi * t) ^ (-(1 / 2 : ℝ))) *
          ENNReal.ofReal (Real.exp (-(x - y) ^ 2 / (4 * t))) :=
      funext fun _ ↦ ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)
    rw [hsplit, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, htrans, hgauss,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _), hmul]
  · intro t ht x y
    dsimp only
    have hdist : dist x y ^ 2 = (x - y) ^ 2 := by rw [Real.dist_eq, sq_abs]
    have hpow : (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) =
        (4 * Real.pi) ^ (-(1 / 2 : ℝ)) * t ^ (-(1 : ℝ) / 2) := by
      rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.mul_rpow (by positivity) ht.le]
    rw [hdist, hpow, show -(1 / 4 : ℝ) * (x - y) ^ 2 / t = -(x - y) ^ 2 / (4 * t) by ring]

/-- The constant kernel `(t, x, y) ↦ 1` does not satisfy `HasGaussianKernelUpperBound` on
`(ℝ, volume)` for any parameters `M₁, C_K, c_K`, since `volume univ = ⊤`. -/
theorem not_hasGaussianKernelUpperBound_const_one_real (M₁ C_K c_K : ℝ) :
    ¬ HasGaussianKernelUpperBound 1 M₁ C_K c_K (volume : Measure ℝ) (fun _ _ _ ↦ 1) := by
  intro h
  have hle := h.lintegral_le zero_lt_one 0
  simp only [ENNReal.ofReal_one, lintegral_const, one_mul, Real.volume_univ, top_le_iff] at hle
  exact ENNReal.ofReal_ne_top hle

/-- Positive existence witness: there exists a kernel on `(ℝ, volume)` satisfying
`HasGaussianKernelUpperBound` with `Q = 1`. -/
theorem exists_hasGaussianKernelUpperBound_real :
    ∃ M₁ C_K c_K : ℝ, ∃ K : ℝ → ℝ → ℝ → ℝ,
      HasGaussianKernelUpperBound 1 M₁ C_K c_K (volume : Measure ℝ) K :=
  ⟨1, (4 * Real.pi) ^ (-(1 / 2 : ℝ)), 1 / 4, _, hasGaussianKernelUpperBound_heatKernel_real⟩

/-- Negative existence witness: there exists a measurable nonnegative kernel on `(ℝ, volume)`
failing `HasGaussianKernelUpperBound` for all `M₁, C_K, c_K`. -/
theorem exists_not_hasGaussianKernelUpperBound_real :
    ∃ K : ℝ → ℝ → ℝ → ℝ, ∀ M₁ C_K c_K : ℝ,
      ¬ HasGaussianKernelUpperBound 1 M₁ C_K c_K (volume : Measure ℝ) K :=
  ⟨fun _ _ _ ↦ 1, not_hasGaussianKernelUpperBound_const_one_real⟩

end RealWitnesses

end MeasureTheory

end
