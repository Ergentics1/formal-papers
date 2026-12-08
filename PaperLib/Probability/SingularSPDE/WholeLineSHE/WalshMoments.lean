module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshMartingale

import PaperLib.Probability.Martingale.ConvexComposition
import Mathlib.Analysis.MeanInequalities
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Martingale.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian White-Noise Moments and Discrete Walsh Martingale BDG Inequality

Establishes exact centered Gaussian moment identities for space-time white noise, elementary
analytic inequalities (Young's inequality, set Cauchy–Schwarz, weighted Jensen), and the discrete
Burkholder–Davis–Gundy $L^{2m}$ inequality for orthogonal finite-range predictable Walsh step
integrands.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

/-! ### 1. Gaussian Moments, Explicit BDG Constant, and Elementary Inequalities -/

section GaussianMomentsAndAlgebra

/-- Centered standard Gaussian $2j$-th moment
$\mathbb{E}[Z^{2j}] = 2^j \Gamma(j + 1/2) / \sqrt{\pi}$ for $Z \sim \mathcal{N}(0, 1)$. -/
@[expose] noncomputable def gaussEvenMoment (j : ℕ) : ℝ :=
  (2 : ℝ) ^ j * Real.Gamma ((2 * (j : ℝ) + 1) / 2) / Real.sqrt Real.pi

lemma gaussEvenMoment_def (j : ℕ) :
    gaussEvenMoment j = (2 : ℝ) ^ j * Real.Gamma ((2 * (j : ℝ) + 1) / 2) / Real.sqrt Real.pi :=
  rfl

lemma gaussEvenMoment_pos (j : ℕ) : 0 < gaussEvenMoment j := by
  rw [gaussEvenMoment_def]
  have hG : 0 < Real.Gamma ((2 * (j : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  positivity

/-- Binomial-Gaussian coefficient sum appearing in the $2m$-th BDG expansion. -/
@[expose] noncomputable def walshBdgSum (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 m, (Nat.choose (2 * m) (2 * j) : ℝ) * gaussEvenMoment j

lemma walshBdgSum_def (m : ℕ) :
    walshBdgSum m = ∑ j ∈ Finset.Icc 1 m, (Nat.choose (2 * m) (2 * j) : ℝ) * gaussEvenMoment j :=
  rfl

lemma walshBdgSum_nonneg (m : ℕ) : 0 ≤ walshBdgSum m :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (gaussEvenMoment_pos j).le

/-- Explicit positive constant in the $L^{2m}$ Walsh Burkholder–Davis–Gundy inequality, depending
solely on $m$. -/
@[expose] noncomputable def walshBdgConst (m : ℕ) : ℝ :=
  2 * max (walshBdgSum m) 1 * (2 * (2 : ℝ) ^ (2 * m) * max (walshBdgSum m) 1) ^ m

lemma walshBdgConst_def (m : ℕ) :
    walshBdgConst m =
      2 * max (walshBdgSum m) 1 * (2 * (2 : ℝ) ^ (2 * m) * max (walshBdgSum m) 1) ^ m := rfl

theorem walshBdgConst_pos (m : ℕ) : 0 < walshBdgConst m := by
  rw [walshBdgConst_def]
  have hmax : (0 : ℝ) < max (walshBdgSum m) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  positivity

/-- Finite sums of $L^p$ functions are in $L^p$. -/
theorem memLp_finset_sum_pi {α ι : Type*} [MeasurableSpace α] {ρ : Measure α} {p : ℝ≥0∞}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, MemLp (f i) p ρ) :
    MemLp (∑ i ∈ s, f i) p ρ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Pointwise finite sums of $L^p$ functions are in $L^p$. -/
theorem memLp_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {ρ : Measure α} {p : ℝ≥0∞}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, MemLp (f i) p ρ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) p ρ := by
  have heq : (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, f i := by ext x; simp [Finset.sum_apply]
  rw [heq]; exact memLp_finset_sum_pi s hf

private lemma integral_pow_odd_gaussianReal_zero (v : ℝ≥0) (j : ℕ) :
    ∫ x, x ^ (2 * j + 1) ∂gaussianReal 0 v = 0 := by
  have hneg : (gaussianReal 0 v).map (fun x : ℝ ↦ -x) = gaussianReal 0 v := by
    simpa using gaussianReal_map_neg (μ := 0) (v := v)
  have heq : ∫ x, x ^ (2 * j + 1) ∂gaussianReal 0 v =
      ∫ x, (-x) ^ (2 * j + 1) ∂gaussianReal 0 v := by
    conv_lhs => rw [← hneg]
    exact integral_map (by fun_prop) (by fun_prop)
  have hminus : ∫ x, (-x) ^ (2 * j + 1) ∂gaussianReal 0 v =
      -(∫ x, x ^ (2 * j + 1) ∂gaussianReal 0 v) := by
    simp_rw [Odd.neg_pow ⟨j, rfl⟩]; exact integral_neg _
  linarith

private lemma integral_pow_even_gaussianReal_zero (v : ℝ≥0) (j : ℕ) :
    ∫ x, x ^ (2 * j) ∂gaussianReal 0 v = gaussEvenMoment j * (v : ℝ) ^ j := by
  have hmom := TauCeti.Probability.integral_abs_sub_pow_gaussianReal 0 v (2 * j)
  have hpow : ∀ x : ℝ, |x - 0| ^ (2 * j) = x ^ (2 * j) := fun x ↦ by
    rw [sub_zero, pow_mul, sq_abs, ← pow_mul]
  simp_rw [hpow] at hmom
  rw [hmom, gaussEvenMoment_def]
  have hcast : (((2 * j : ℕ) : ℝ) / 2) = (j : ℝ) := by push_cast; ring
  have hcast2 : (((2 * j : ℕ) : ℝ) + 1) / 2 = (2 * (j : ℝ) + 1) / 2 := by push_cast; ring
  rw [hcast, hcast2, Real.rpow_natCast, mul_pow]
  ring

private lemma young_bdg_step {m j : ℕ} (hm : 1 ≤ m) (hj1 : 1 ≤ j) (hjm : j ≤ m)
    {ε x y : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ (2 * m - 2 * j) * y ^ j ≤ ε * x ^ (2 * m) + (ε⁻¹) ^ m * y ^ m := by
  rcases eq_or_lt_of_le hjm with rfl | hlt
  · simp only [Nat.sub_self, pow_zero, one_mul]
    have hinv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1
    have hpow : 1 ≤ (ε⁻¹) ^ j := one_le_pow₀ hinv
    have h1 : 0 ≤ ε * x ^ (2 * j) := by positivity
    have h2 : y ^ j ≤ (ε⁻¹) ^ j * y ^ j := le_mul_of_one_le_left (pow_nonneg hy j) hpow
    linarith
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)
    let w₁ : ℝ := ((m - j : ℕ) : ℝ) / (m : ℝ)
    let w₂ : ℝ := (j : ℝ) / (m : ℝ)
    have hw₁ : 0 ≤ w₁ := by positivity
    have hw₂ : 0 ≤ w₂ := by positivity
    have hsum : w₁ + w₂ = 1 := by
      dsimp only [w₁, w₂]
      rw [← add_div, ← Nat.cast_add, Nat.sub_add_cancel hjm, div_self hm_pos.ne']
    have hw₁_le : w₁ ≤ 1 := by linarith
    have hw₂_le : w₂ ≤ 1 := by linarith
    let p₁ : ℝ := ε * x ^ (2 * m)
    let p₂ : ℝ := (ε⁻¹) ^ m * y ^ m
    have hp₁ : 0 ≤ p₁ := by positivity
    have hp₂ : 0 ≤ p₂ := by positivity
    have ham := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ hp₁ hp₂ hsum
    have hright : w₁ * p₁ + w₂ * p₂ ≤ p₁ + p₂ :=
      add_le_add (mul_le_of_le_one_left hp₁ hw₁_le) (mul_le_of_le_one_left hp₂ hw₂_le)
    have hrhs_eq : p₁ ^ w₁ * p₂ ^ w₂ =
        (ε ^ w₁ * (ε⁻¹) ^ ((m : ℝ) * w₂)) * (x ^ (2 * m - 2 * j) * y ^ j) := by
      dsimp only [p₁, p₂]
      rw [Real.mul_rpow hε0.le (pow_nonneg hx _), Real.mul_rpow (by positivity) (pow_nonneg hy _),
        ← Real.rpow_natCast x (2 * m), ← Real.rpow_mul hx,
        ← Real.rpow_natCast y m, ← Real.rpow_mul hy,
        ← Real.rpow_natCast (ε⁻¹) m, ← Real.rpow_mul (inv_nonneg.mpr hε0.le)]
      have hex1 : ((2 * m : ℕ) : ℝ) * w₁ = ((2 * m - 2 * j : ℕ) : ℝ) := by
        dsimp only [w₁]
        have hsub : 2 * m - 2 * j = 2 * (m - j) := by omega
        rw [hsub]; push_cast; field_simp
      have hex2 : (m : ℝ) * w₂ = (j : ℝ) := by dsimp only [w₂]; field_simp
      rw [hex1, Real.rpow_natCast, hex2, Real.rpow_natCast, Real.rpow_natCast]; ring
    have heps_ge : 1 ≤ ε ^ w₁ * (ε⁻¹) ^ ((m : ℝ) * w₂) := by
      have hmw₂ : (m : ℝ) * w₂ = (j : ℝ) := by dsimp only [w₂]; field_simp
      rw [hmw₂, Real.inv_rpow hε0.le, ← Real.rpow_neg hε0.le, ← Real.rpow_add hε0]
      have hexp : w₁ + -(j : ℝ) ≤ 0 := by
        have hjR : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj1
        linarith
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε0 hε1 hexp
    have hxy_nn : 0 ≤ x ^ (2 * m - 2 * j) * y ^ j := by positivity
    calc x ^ (2 * m - 2 * j) * y ^ j
        = 1 * (x ^ (2 * m - 2 * j) * y ^ j) := (one_mul _).symm
      _ ≤ (ε ^ w₁ * (ε⁻¹) ^ ((m : ℝ) * w₂)) * (x ^ (2 * m - 2 * j) * y ^ j) :=
          mul_le_mul_of_nonneg_right heps_ge hxy_nn
      _ = p₁ ^ w₁ * p₂ ^ w₂ := hrhs_eq.symm
      _ ≤ w₁ * p₁ + w₂ * p₂ := ham
      _ ≤ p₁ + p₂ := hright

private lemma sum_pow_le_pow_sum {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) {j : ℕ} (hj : 1 ≤ j) :
    ∑ i ∈ s, a i ^ j ≤ (∑ i ∈ s, a i) ^ j := by
  have hle : ∀ i ∈ s, a i ^ j ≤ a i * (∑ i' ∈ s, a i') ^ (j - 1) := fun i hi ↦ by
    have hsplit : a i ^ j = a i * a i ^ (j - 1) := by
      conv_lhs => rw [← Nat.add_sub_cancel' hj, pow_add, pow_one]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (ha i hi) (Finset.single_le_sum ha hi) _) (ha i hi)
  calc ∑ i ∈ s, a i ^ j
      ≤ ∑ i ∈ s, a i * (∑ i' ∈ s, a i') ^ (j - 1) := Finset.sum_le_sum hle
    _ = (∑ i ∈ s, a i) * (∑ i' ∈ s, a i') ^ (j - 1) := (Finset.sum_mul _ _ _).symm
    _ = (∑ i ∈ s, a i) ^ j := by
        conv_rhs => rw [← Nat.add_sub_cancel' hj, pow_add, pow_one]

/-- Cauchy–Schwarz on a finite-measure set $B$: $(\int_B f)^2 \le \rho(B) \int_B f^2$. -/
theorem sq_setIntegral_le_mul_setIntegral_sq {α : Type*} [MeasurableSpace α]
    {ρ : Measure α} {B : Set α} (hB_fin : ρ B ≠ ∞) {f : α → ℝ} (hf : MemLp f 2 ρ) :
    (∫ x in B, f x ∂ρ) ^ 2 ≤ ρ.real B * ∫ x in B, f x ^ 2 ∂ρ := by
  have hfB : MemLp f 2 (ρ.restrict B) := hf.restrict B
  have hfin : IsFiniteMeasure (ρ.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hB_fin.lt_top⟩
  have hf1 : Integrable f (ρ.restrict B) := hfB.integrable one_le_two
  have hf2 : Integrable (fun x ↦ f x ^ 2) (ρ.restrict B) := hfB.integrable_sq
  by_cases hvol : ρ.real B = 0
  · have hzero : ρ B = 0 := by
      rw [Measure.real_def] at hvol
      exact ((ENNReal.toReal_eq_zero_iff _).mp hvol).resolve_right hB_fin
    have hres0 : ρ.restrict B = 0 := Measure.restrict_eq_zero.mpr hzero
    simp [hvol, hres0]
  · have hvol_pos : 0 < ρ.real B := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hvol)
    let c : ℝ := (ρ.real B)⁻¹ * ∫ x in B, f x ∂ρ
    have hnn : 0 ≤ ∫ x in B, (f x - c) ^ 2 ∂ρ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun x ↦ (f x - c) ^ 2) = fun x ↦ f x ^ 2 - (2 * c) * f x + c ^ 2 := by
      ext x; ring
    have h1 : Integrable (fun x ↦ f x ^ 2 - (2 * c) * f x) (ρ.restrict B) :=
      hf2.sub (hf1.const_mul (2 * c))
    rw [hexp, integral_add h1 (integrable_const _),
      integral_sub hf2 (hf1.const_mul _), integral_const_mul, setIntegral_const, smul_eq_mul] at hnn
    have hsimp : ρ.real B * ((∫ x in B, f x ^ 2 ∂ρ) - 2 * c * (∫ x in B, f x ∂ρ) +
        ρ.real B * c ^ 2) = ρ.real B * (∫ x in B, f x ^ 2 ∂ρ) - (∫ x in B, f x ∂ρ) ^ 2 := by
      dsimp only [c]; field_simp [hvol]; ring
    nlinarith [mul_nonneg hvol_pos.le hnn]

/-- Weighted Jensen inequality $(\int g h)^m \le (\int g)^{m-1} \int g h^m$ for $g, h \ge 0$
and $m \ge 1$. -/
theorem weighted_jensen_pow {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    {m : ℕ} (hm : 1 ≤ m) {g h : α → ℝ} (hg_nn : ∀ x, 0 ≤ g x) (hh_nn : ∀ x, 0 ≤ h x)
    (hg_int : Integrable g ρ) (hgh_int : Integrable (fun x ↦ g x * h x) ρ)
    (hghm_int : Integrable (fun x ↦ g x * h x ^ m) ρ) :
    (∫ x, g x * h x ∂ρ) ^ m ≤ (∫ x, g x ∂ρ) ^ (m - 1) * ∫ x, g x * h x ^ m ∂ρ := by
  have hI_nn : 0 ≤ ∫ x, g x ∂ρ := integral_nonneg hg_nn
  rcases eq_or_lt_of_le hI_nn with hI0 | hI_pos
  · have hg0 : g =ᵐ[ρ] 0 := (integral_eq_zero_iff_of_nonneg hg_nn hg_int).mp hI0.symm
    have hgh0 : (fun x ↦ g x * h x) =ᵐ[ρ] 0 := hg0.mono fun x hx ↦ by simp [hx]
    rw [integral_congr_ae hgh0]
    simp only [Pi.zero_apply, integral_zero, zero_pow (by omega : m ≠ 0)]
    exact mul_nonneg (pow_nonneg hI_nn _)
      (integral_nonneg fun x ↦ mul_nonneg (hg_nn x) (pow_nonneg (hh_nn x) m))
  · let I : ℝ := ∫ x, g x ∂ρ
    let A : ℝ := I⁻¹ * ∫ x, g x * h x ∂ρ
    have hA_nn : 0 ≤ A := mul_nonneg (inv_nonneg.mpr hI_pos.le)
      (integral_nonneg fun x ↦ mul_nonneg (hg_nn x) (hh_nn x))
    have hconv : ∀ u : ℝ, 0 ≤ u → A ^ m + (m : ℝ) * A ^ (m - 1) * (u - A) ≤ u ^ m := fun u hu ↦ by
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)
      have hw₁ : 0 ≤ (1 : ℝ) / (m : ℝ) := by positivity
      have hw₂ : 0 ≤ ((m - 1 : ℕ) : ℝ) / (m : ℝ) := by positivity
      have hsum : (1 : ℝ) / (m : ℝ) + ((m - 1 : ℕ) : ℝ) / (m : ℝ) = 1 := by
        rw [← add_div, Nat.cast_sub hm, Nat.cast_one]; field_simp; ring
      have ham := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂
        (pow_nonneg hu m) (pow_nonneg hA_nn m) hsum
      have hlhs : (u ^ m) ^ ((1 : ℝ) / (m : ℝ)) * (A ^ m) ^ (((m - 1 : ℕ) : ℝ) / (m : ℝ)) =
          u * A ^ (m - 1) := by
        rw [← Real.rpow_natCast u m, ← Real.rpow_mul hu, ← Real.rpow_natCast A m,
          ← Real.rpow_mul hA_nn]
        have h1 : (m : ℝ) * ((1 : ℝ) / (m : ℝ)) = 1 := by field_simp
        have h2 : (m : ℝ) * (((m - 1 : ℕ) : ℝ) / (m : ℝ)) = ((m - 1 : ℕ) : ℝ) := by field_simp
        rw [h1, Real.rpow_one, h2, Real.rpow_natCast]
      rw [hlhs] at ham
      have hmul := mul_le_mul_of_nonneg_left ham hm_pos.le
      have hrhs : (m : ℝ) * ((1 : ℝ) / (m : ℝ) * u ^ m + ((m - 1 : ℕ) : ℝ) / (m : ℝ) * A ^ m) =
          u ^ m + ((m : ℝ) - 1) * A ^ m := by
        rw [Nat.cast_sub hm, Nat.cast_one]; field_simp
      rw [hrhs] at hmul
      have hAm : A ^ (m - 1) * A = A ^ m := by
        conv_rhs => rw [← Nat.sub_add_cancel hm, pow_add, pow_one]
      nlinarith
    have hpt : ∀ x, g x * (A ^ m + (m : ℝ) * A ^ (m - 1) * (h x - A)) ≤ g x * h x ^ m :=
      fun x ↦ mul_le_mul_of_nonneg_left (hconv (h x) (hh_nn x)) (hg_nn x)
    have hlin : (fun x ↦ g x * (A ^ m + (m : ℝ) * A ^ (m - 1) * (h x - A))) =
        fun x ↦ (A ^ m - (m : ℝ) * A ^ (m - 1) * A) * g x +
          ((m : ℝ) * A ^ (m - 1)) * (g x * h x) := by ext x; ring
    have hint_lhs : Integrable (fun x ↦ g x * (A ^ m + (m : ℝ) * A ^ (m - 1) * (h x - A))) ρ := by
      rw [hlin]; exact (hg_int.const_mul _).add (hgh_int.const_mul _)
    have hle := integral_mono hint_lhs hghm_int hpt
    rw [hlin, integral_add (hg_int.const_mul _) (hgh_int.const_mul _),
      integral_const_mul, integral_const_mul] at hle
    have hIA : I * A = ∫ x, g x * h x ∂ρ := mul_inv_cancel_left₀ hI_pos.ne' _
    have hzero : (A ^ m - (m : ℝ) * A ^ (m - 1) * A) * I +
        (m : ℝ) * A ^ (m - 1) * (∫ x, g x * h x ∂ρ) = I * A ^ m := by
      rw [← hIA]; ring
    change (A ^ m - (m : ℝ) * A ^ (m - 1) * A) * I +
      (m : ℝ) * A ^ (m - 1) * (∫ x, g x * h x ∂ρ) ≤ ∫ x, g x * h x ^ m ∂ρ at hle
    rw [hzero] at hle
    have hpow_eq : (∫ x, g x * h x ∂ρ) ^ m = I ^ (m - 1) * (I * A ^ m) := by
      rw [← hIA, mul_pow, ← mul_assoc]
      congr 1; conv_lhs => rw [← Nat.sub_add_cancel hm, pow_add, pow_one]
    rw [hpow_eq]
    exact mul_le_mul_of_nonneg_left hle (pow_nonneg hI_pos.le _)

section WhiteNoiseMoments

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}

/-- Marginal law of $W(\psi)$ is centered Gaussian with variance $\int \psi^2 \, d\nu$. -/
theorem IsLineSpaceTimeWhiteNoise.map_eq_gaussianReal (hW : IsLineSpaceTimeWhiteNoise μ W)
    {ψ : ℝ × ℝ → ℝ} (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure) :
    μ.map (W ψ) = gaussianReal 0 (∫ z, ψ z ^ 2 ∂posHalfLineSpaceTimeMeasure).toNNReal := by
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  have hgl : HasGaussianLaw (W ψ) μ := hW.isGaussianProcess.hasGaussianLaw_eval ψ
  rw [hgl.map_eq_gaussianReal, hW.integral_eq_zero ψ hψ]
  congr 1
  rw [← covariance_self hgl.aemeasurable, hW.covariance_eq hψ hψ]
  congr 1; congr 1; ext z; ring

/-- Every natural $L^n$ moment of $W(\psi)$ is finite. -/
theorem IsLineSpaceTimeWhiteNoise.memLp_nat (hW : IsLineSpaceTimeWhiteNoise μ W)
    {ψ : ℝ × ℝ → ℝ} (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure) (n : ℕ) :
    MemLp (W ψ) (n : ℝ≥0∞) μ := by
  have hgl : HasGaussianLaw (W ψ) μ := hW.isGaussianProcess.hasGaussianLaw_eval ψ
  have hmap := hW.map_eq_gaussianReal hψ
  have hid : MemLp (id : ℝ → ℝ) (n : ℝ≥0∞) (μ.map (W ψ)) := by
    rw [hmap]; exact memLp_id_gaussianReal' (n : ℝ≥0∞) (by simp)
  exact (memLp_map_measure_iff hid.aestronglyMeasurable hgl.aemeasurable).mp hid

/-- Odd moments of $W(\psi)$ vanish. -/
theorem IsLineSpaceTimeWhiteNoise.integral_pow_odd (hW : IsLineSpaceTimeWhiteNoise μ W)
    {ψ : ℝ × ℝ → ℝ} (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure) (j : ℕ) :
    ∫ om, (W ψ om) ^ (2 * j + 1) ∂μ = 0 := by
  have hgl : HasGaussianLaw (W ψ) μ := hW.isGaussianProcess.hasGaussianLaw_eval ψ
  have hcomp : ∫ om, (W ψ om) ^ (2 * j + 1) ∂μ =
      ∫ x, x ^ (2 * j + 1) ∂(μ.map (W ψ)) :=
    (integral_map hgl.aemeasurable (continuous_pow _).aestronglyMeasurable).symm
  rw [hcomp, hW.map_eq_gaussianReal hψ]
  exact integral_pow_odd_gaussianReal_zero _ j

/-- Even moments of $W(\psi)$ satisfy $\mathbb{E}[W(\psi)^{2j}] = c_j (\int \psi^2\,d\nu)^j$. -/
theorem IsLineSpaceTimeWhiteNoise.integral_pow_even (hW : IsLineSpaceTimeWhiteNoise μ W)
    {ψ : ℝ × ℝ → ℝ} (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure) (j : ℕ) :
    ∫ om, (W ψ om) ^ (2 * j) ∂μ =
      gaussEvenMoment j * (∫ z, ψ z ^ 2 ∂posHalfLineSpaceTimeMeasure) ^ j := by
  have hgl : HasGaussianLaw (W ψ) μ := hW.isGaussianProcess.hasGaussianLaw_eval ψ
  have hcomp : ∫ om, (W ψ om) ^ (2 * j) ∂μ =
      ∫ x, x ^ (2 * j) ∂(μ.map (W ψ)) :=
    (integral_map hgl.aemeasurable (continuous_pow _).aestronglyMeasurable).symm
  rw [hcomp, hW.map_eq_gaussianReal hψ, integral_pow_even_gaussianReal_zero,
    Real.coe_toNNReal _ (integral_nonneg fun _ ↦ sq_nonneg _)]

/-- Finite-sum linearity of `IsLineSpaceTimeWhiteNoise`. -/
theorem IsLineSpaceTimeWhiteNoise.map_finset_sum {ι : Type*}
    (hW : IsLineSpaceTimeWhiteNoise μ W) (s : Finset ι) {φ : ι → ℝ × ℝ → ℝ}
    (hφ : ∀ i ∈ s, MemLp (φ i) 2 posHalfLineSpaceTimeMeasure) :
    W (∑ i ∈ s, φ i) =ᵐ[μ] fun om ↦ ∑ i ∈ s, W (φ i) om := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [hW.map_zero] with om hom; simpa using hom
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hs_lp : MemLp (∑ i ∈ s, φ i) 2 posHalfLineSpaceTimeMeasure :=
      memLp_finset_sum_pi s fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)
    have hadd := hW.map_add (φ a) (∑ i ∈ s, φ i) (hφ a (Finset.mem_insert_self a s)) hs_lp
    have ih' := ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)
    filter_upwards [hadd, ih'] with om h1 h2
    rw [Finset.sum_insert ha, ← h2]; exact h1

end WhiteNoiseMoments

end GaussianMomentsAndAlgebra

/-! ### 2. Discrete Gaussian-Increment Martingale BDG Inequality -/

section DiscreteGaussianMartingaleBDG

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
  {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}

private lemma integrable_pow_of_memLp_nat [IsFiniteMeasure μ] {f : Ω → ℝ} {p : ℕ}
    (hf : MemLp f (p : ℝ≥0∞) μ) : Integrable (fun om ↦ f om ^ p) μ :=
  Integrable.mono' hf.integrable_norm_pow' (hf.aestronglyMeasurable.pow p)
    (.of_forall fun om ↦ by simp [norm_pow])

private lemma memLp_mul_bdd_left {f g : Ω → ℝ} {p : ℝ≥0∞} {C : ℝ}
    (hf : MemLp f p μ) (hg_m : Measurable g) (hg_bdd : ∀ om, |g om| ≤ C) :
    MemLp (fun om ↦ g om * f om) p μ :=
  (hf.norm.const_mul (max C 0)).mono' (hg_m.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (.of_forall fun om ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((hg_bdd om).trans (le_max_left C 0)) (abs_nonneg _))

private lemma memLp_top_of_mem_finset {f : Ω → ℝ} (hf : Measurable f)
    {S : Finset ℝ} (hS : ∀ om, f om ∈ S) : MemLp f ⊤ μ := by
  let B : ℝ := ∑ x ∈ S, |x|
  refine memLp_top_of_bound hf.aestronglyMeasurable B (.of_forall fun om ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun x _ ↦ abs_nonneg x) (hS om)

private lemma measurable_partialSups_norm {f : ℕ → Ω → ℝ} (hf : ∀ n, Measurable (f n)) (K : ℕ) :
    Measurable (partialSups (fun n om ↦ ‖f n om‖) K) := by
  induction K with
  | zero => simpa [partialSups_zero] using (hf 0).norm
  | succ k ih =>
    have heq : partialSups (fun n om ↦ ‖f n om‖) (k + 1) =
        fun om ↦ max (partialSups (fun n om ↦ ‖f n om‖) k om) ‖f (k + 1) om‖ := by
      ext om; rw [← Order.succ_eq_add_one, partialSups_succ]; rfl
    rw [heq]; exact ih.max (hf (k + 1)).norm

omit mΩ in
private lemma exists_mem_range_eq_partialSups_norm (f : ℕ → Ω → ℝ) (K : ℕ) (om : Ω) :
    ∃ n ∈ Finset.range (K + 1), partialSups (fun n om ↦ ‖f n om‖) K om = ‖f n om‖ := by
  induction K with
  | zero => exact ⟨0, by simp, by simp [partialSups_zero]⟩
  | succ k ih =>
    have hps : partialSups (fun n om ↦ ‖f n om‖) (k + 1) om =
        max (partialSups (fun n om ↦ ‖f n om‖) k om) ‖f (k + 1) om‖ := by
      rw [← Order.succ_eq_add_one, partialSups_succ]; rfl
    rw [hps]
    rcases le_total (partialSups (fun n om ↦ ‖f n om‖) k om) ‖f (k + 1) om‖ with hle | hle
    · rw [max_eq_right hle]
      exact ⟨k + 1, Finset.mem_range.mpr (Nat.lt_succ_self _), rfl⟩
    · rw [max_eq_left hle]
      obtain ⟨n, hn, hneq⟩ := ih
      exact ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hn)), hneq⟩

/-- Discrete $L^{2m}$ Burkholder–Davis–Gundy inequality for orthogonal finite-range predictable
Walsh step integrands. -/
theorem walsh_bdg_step_finite_range
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {m : ℕ} (hm : 1 ≤ m)
    {K r : ℕ} {t : Fin (K + 1) → ℝ}
    (ht0 : 0 ≤ t 0) (ht_mono : ∀ k : Fin K, t k.castSucc ≤ t k.succ)
    (htT : t (Fin.last K) ≤ T)
    {φ : Fin r → ℝ → ℝ} (hφ_lp : ∀ j, MemLp (φ j) 2 (volume : Measure ℝ))
    (hφ_orth : ∀ i j : Fin r, i ≠ j → ∫ y, φ i y * φ j y = 0)
    {Y : Fin K → Fin r → Ω → ℝ}
    (hY_meas : ∀ k j, Measurable[ℱ (t k.castSucc)] (Y k j))
    (hY_fin : ∀ k j, ∃ S : Finset ℝ, ∀ om, Y k j om ∈ S) :
    let H : ℝ × ℝ → Ω → ℝ := fun z om ↦
      ∑ k : Fin K, ∑ j : Fin r,
        if t k.castSucc < z.1 ∧ z.1 ≤ t k.succ then φ j z.2 * Y k j om else 0
    IsLinePredictableWalshIntegrand μ ℱ T H ∧
      MemLp (J H) ((2 * m : ℕ) : ℝ≥0∞) μ ∧
      ∫ om, (J H om) ^ (2 * m) ∂μ ≤
        walshBdgConst m * ∫ om, (∫ z, (H z om) ^ 2 ∂posHalfLineSpaceTimeMeasure) ^ m ∂μ := by
  classical
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let ν := posHalfLineSpaceTimeMeasure
  have ht_monotone : Monotone t := Fin.monotone_iff_le_succ.mpr ht_mono
  have ht_nonneg : ∀ i : Fin (K + 1), 0 ≤ t i := fun i ↦ ht0.trans (ht_monotone (Fin.zero_le i))
  have ht_le_T : ∀ i : Fin (K + 1), t i ≤ T := fun i ↦ (ht_monotone (Fin.le_last i)).trans htT
  have hY_m : ∀ k j, Measurable (Y k j) := fun k j ↦ (hY_meas k j).mono (ℱ.le _) le_rfl
  choose S hS using hY_fin
  have hY_bdd : ∀ k j om, |Y k j om| ≤ ∑ x ∈ S k j, |x| := fun k j om ↦
    Finset.single_le_sum (fun x _ ↦ abs_nonneg x) (hS k j om)
  have hY_top : ∀ k j, MemLp (Y k j) ⊤ μ := fun k j ↦
    memLp_top_of_mem_finset (hY_m k j) (hS k j)
  -- Elementary integrand H and predictability
  let Hterm : Fin K → Fin r → ℝ × ℝ → Ω → ℝ := fun k j z om ↦
    if t k.castSucc < z.1 ∧ z.1 ≤ t k.succ then φ j z.2 * Y k j om else 0
  let H : ℝ × ℝ → Ω → ℝ := fun z om ↦ ∑ k : Fin K, ∑ j : Fin r, Hterm k j z om
  have hHterm_pred : ∀ k j, IsLinePredictableWalshIntegrand μ ℱ T (Hterm k j) := fun k j ↦
    isLinePredictableWalshIntegrand_of_rect (ht_nonneg k.castSucc) (ht_mono k) (ht_le_T k.succ)
      (hφ_lp j) (hY_meas k j) (hY_top k j)
  have hH_sum : H = ∑ k : Fin K, ∑ j : Fin r, Hterm k j := by
    ext z om; simp [H, Finset.sum_apply]
  have hH_pred : IsLinePredictableWalshIntegrand μ ℱ T H := by
    rw [hH_sum]
    exact IsLinePredictableWalshIntegrand.finset_sum Finset.univ fun k _ ↦
      IsLinePredictableWalshIntegrand.finset_sum Finset.univ fun j _ ↦ hHterm_pred k j
  refine ⟨hH_pred, ?_⟩
  -- Basis test functions ψ k j and adapted representatives Z' k j of W (ψ k j)
  let ψ : Fin K → Fin r → ℝ × ℝ → ℝ := fun k j z ↦
    if t k.castSucc < z.1 ∧ z.1 ≤ t k.succ then φ j z.2 else 0
  have hψ_lp : ∀ k j, MemLp (ψ k j) 2 ν := fun k j ↦ memLp_two_rect_spaceTime (hφ_lp j)
  have hψ_past : ∀ k j (z : ℝ × ℝ), t k.succ < z.1 → ψ k j z = 0 := fun k j z hz ↦
    ite_eq_right fun h ↦ not_lt.mpr h.2 hz
  have hψ_future : ∀ k j (z : ℝ × ℝ), z.1 ≤ t k.castSucc → ψ k j z = 0 := fun k j z hz ↦
    ite_eq_right fun h ↦ not_le.mpr h.1 hz
  have hZ_ex : ∀ k j, ∃ Z' : Ω → ℝ, Measurable[ℱ (t k.succ)] Z' ∧ W (ψ k j) =ᵐ[μ] Z' :=
    fun k j ↦ hJ.causal_past (t k.succ) (ht_nonneg k.succ) (ψ k j) (hψ_lp k j) (hψ_past k j)
  choose Z' hZ'_meas hZ'_ae using hZ_ex
  have hZ'_lp : ∀ k j (q : ℕ), MemLp (Z' k j) (q : ℝ≥0∞) μ := fun k j q ↦
    (hJ.whiteNoise.memLp_nat (hψ_lp k j) q).ae_eq (hZ'_ae k j)
  -- Discrete martingale increments d k and partial sums M n
  let d : Fin K → Ω → ℝ := fun k om ↦ ∑ j : Fin r, Y k j om * Z' k j om
  let M : ℕ → Ω → ℝ := fun n om ↦ ∑ k : Fin K, if k.1 < n then d k om else 0
  have hd_meas : ∀ k, Measurable[ℱ (t k.succ)] (d k) := fun k ↦
    Finset.measurable_sum Finset.univ fun j _ ↦
      ((hY_meas k j).mono (ℱ.mono (ht_mono k)) le_rfl).mul (hZ'_meas k j)
  have hd_lp : ∀ k (q : ℕ), MemLp (d k) (q : ℝ≥0∞) μ := fun k q ↦
    memLp_finset_sum_fun Finset.univ fun j _ ↦
      memLp_mul_bdd_left (hZ'_lp k j q) (hY_m k j) (hY_bdd k j)
  -- Discrete filtration 𝒢 n = ℱ (t (min n K))
  let idx : ℕ → Fin (K + 1) := fun n ↦ ⟨min n K, Nat.lt_succ_of_le (min_le_right n K)⟩
  have hidx_mono : Monotone idx := fun _ _ hab ↦ min_le_min hab le_rfl
  let 𝒢 : Filtration ℕ mΩ :=
    { seq := fun n ↦ ℱ (t (idx n))
      mono' := fun _ _ hab ↦ ℱ.mono (ht_monotone (hidx_mono hab))
      le' := fun n ↦ ℱ.le (t (idx n)) }
  have hM_adp : StronglyAdapted 𝒢 M := fun n ↦ by
    refine Measurable.stronglyMeasurable ?_
    refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
    by_cases hkn : k.1 < n
    · simp only [hkn, ↓reduceIte]
      have hle : k.succ ≤ idx n := Fin.le_def.mpr (le_min hkn k.2)
      exact (hd_meas k).mono (ℱ.mono (ht_monotone hle)) le_rfl
    · simp only [hkn, ↓reduceIte]; exact measurable_const
  have hM_lp : ∀ n (q : ℕ), MemLp (M n) (q : ℝ≥0∞) μ := fun n q ↦
    memLp_finset_sum_fun Finset.univ fun k _ ↦ by
      by_cases hkn : k.1 < n
      · simp only [hkn, ↓reduceIte]; exact hd_lp k q
      · simp only [hkn, ↓reduceIte]; exact MemLp.zero
  have hM_zero : M 0 = 0 := by ext om; simp [M]
  have hM_succ : ∀ k : Fin K, ∀ om, M (k.1 + 1) om = M k.1 om + d k om := fun k om ↦ by
    dsimp only [M]
    have hsplit : ∀ k' : Fin K, (if k'.1 < k.1 + 1 then d k' om else 0) =
        (if k'.1 < k.1 then d k' om else 0) + (if k' = k then d k' om else 0) := fun k' ↦ by
      by_cases hlt : k'.1 < k.1
      · have h1 : k'.1 < k.1 + 1 := Nat.lt_succ_of_lt hlt
        have hne : k' ≠ k := fun h ↦ by subst h; exact lt_irrefl _ hlt
        simp [hlt, h1, hne]
      · by_cases heq : k' = k
        · subst heq; simp
        · have hne_val : k'.1 ≠ k.1 := fun h ↦ heq (Fin.ext h)
          have hnot : ¬ k'.1 < k.1 + 1 := by omega
          simp [hlt, heq, hnot]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    simp only [ite_true]
  have hM_eq_after : ∀ n : ℕ, K ≤ n → M (n + 1) = M n := fun n hn ↦ by
    ext om; dsimp only [M]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : k.1 < n := lt_of_lt_of_le k.2 hn
    have h2 : k.1 < n + 1 := Nat.lt_succ_of_lt h1
    simp [h1, h2]
  -- Identify M K =ᵐ[μ] J H
  have hMK_ae : M K =ᵐ[μ] J H := by
    have hsumJ : J H =ᵐ[μ] fun om ↦ ∑ k : Fin K, ∑ j : Fin r, J (Hterm k j) om := by
      rw [hH_sum]
      have h1 := hJ.map_finset_sum Finset.univ fun k _ ↦
        IsLinePredictableWalshIntegrand.finset_sum Finset.univ fun j _ ↦ hHterm_pred k j
      have h2 : ∀ k : Fin K, J (∑ j : Fin r, Hterm k j) =ᵐ[μ]
          fun om ↦ ∑ j : Fin r, J (Hterm k j) om := fun k ↦
        hJ.map_finset_sum Finset.univ fun j _ ↦ hHterm_pred k j
      have hall : ∀ᵐ om ∂μ, ∀ k : Fin K,
          J (∑ j : Fin r, Hterm k j) om = ∑ j : Fin r, J (Hterm k j) om :=
        ae_all_iff.mpr h2
      filter_upwards [h1, hall] with om hom1 hom2
      rw [hom1]; exact Finset.sum_congr rfl fun k _ ↦ hom2 k
    have hrect : ∀ k j, J (Hterm k j) =ᵐ[μ] fun om ↦ Y k j om * Z' k j om := fun k j ↦ by
      have hr := hJ.rect_eq (t k.castSucc) (t k.succ) (ht_nonneg k.castSucc) (ht_mono k)
        (ht_le_T k.succ) (φ j) (hφ_lp j) (Y k j) (hY_meas k j) (hY_top k j)
      filter_upwards [hr, hZ'_ae k j] with om h1 h2
      rw [h1, h2]
    have hall_rect : ∀ᵐ om ∂μ, ∀ (k : Fin K) (j : Fin r),
        J (Hterm k j) om = Y k j om * Z' k j om :=
      ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun j ↦ hrect k j
    filter_upwards [hsumJ, hall_rect] with om h1 h2
    rw [h1]; dsimp only [M, d]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [k.2, ↓reduceIte]
    exact Finset.sum_congr rfl fun j _ ↦ (h2 k j).symm
  -- Quadratic variation of step k and total quadratic variation Q
  let v : Fin r → ℝ := fun j ↦ ∫ y, φ j y ^ 2
  let σsq : Fin K → Ω → ℝ := fun k om ↦
    (t k.succ - t k.castSucc) * ∑ j : Fin r, (Y k j om) ^ 2 * v j
  have hσsq_nn : ∀ k om, 0 ≤ σsq k om := fun k om ↦
    mul_nonneg (sub_nonneg.mpr (ht_mono k))
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
  have hσsq_bdd : ∀ k, ∃ B : ℝ, ∀ om, |σsq k om| ≤ B := fun k ↦ by
    let B : ℝ := (t k.succ - t k.castSucc) * ∑ j : Fin r, (∑ x ∈ S k j, |x|) ^ 2 * v j
    refine ⟨B, fun om ↦ ?_⟩
    rw [abs_of_nonneg (hσsq_nn k om)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (sub_nonneg.mpr (ht_mono k))
    have hsq : (Y k j om) ^ 2 ≤ (∑ x ∈ S k j, |x|) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hY_bdd k j om) 2
    exact mul_le_mul_of_nonneg_right hsq (integral_nonneg fun _ ↦ sq_nonneg _)
  have hσsq_m : ∀ k, Measurable (σsq k) := fun k ↦
    measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
      ((hY_m k j).pow_const 2).mul measurable_const)
  -- Compute L²(ν)-norm squared of ∑ j, c j • ψ k j using orthogonality of φ
  have hcomb_norm_sq : ∀ (k : Fin K) (c : Fin r → ℝ),
      ∫ z, (∑ j : Fin r, c j * ψ k j z) ^ 2 ∂ν =
        (t k.succ - t k.castSucc) * ∑ j : Fin r, c j ^ 2 * v j := fun k c ↦ by
    have hfactor : ∀ z : ℝ × ℝ, (∑ j : Fin r, c j * ψ k j z) ^ 2 =
        (Ioc (t k.castSucc) (t k.succ)).indicator (fun _ ↦ (1 : ℝ)) z.1 *
          (∑ j : Fin r, c j * φ j z.2) ^ 2 := fun z ↦ by
      by_cases hz : t k.castSucc < z.1 ∧ z.1 ≤ t k.succ
      · have hm : z.1 ∈ Ioc (t k.castSucc) (t k.succ) := hz
        simp [ψ, hz, hm]
      · have hm : z.1 ∉ Ioc (t k.castSucc) (t k.succ) := hz
        simp [ψ, hz, hm]
    simp_rw [hfactor]
    dsimp only [ν]
    rw [posHalfLineSpaceTimeMeasure_def,
      integral_prod_mul (f := fun s ↦ (Ioc (t k.castSucc) (t k.succ)).indicator (fun _ ↦ (1 : ℝ)) s)
        (g := fun y ↦ (∑ j : Fin r, c j * φ j y) ^ 2)]
    have ht_int : ∫ s, (Ioc (t k.castSucc) (t k.succ)).indicator (fun _ ↦ (1 : ℝ)) s
        ∂((volume : Measure ℝ).restrict (Ioi 0)) = t k.succ - t k.castSucc := by
      rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real_def, Measure.restrict_apply measurableSet_Ioc,
        inter_eq_self_of_subset_left
          (show Ioc (t k.castSucc) (t k.succ) ⊆ Ioi 0 from
            fun x hx ↦ lt_of_le_of_lt (ht_nonneg k.castSucc) hx.1),
        Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (ht_mono k))]
    rw [ht_int]; congr 1
    have hexp : ∀ y : ℝ, (∑ j : Fin r, c j * φ j y) ^ 2 =
        ∑ i : Fin r, ∑ j : Fin r, (c i * c j) * (φ i y * φ j y) := fun y ↦ by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hexp]
    have hint_ij : ∀ i j : Fin r, Integrable (fun y ↦ (c i * c j) * (φ i y * φ j y))
        (volume : Measure ℝ) := fun i j ↦ ((hφ_lp i).integrable_mul (hφ_lp j)).const_mul _
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hint_ij i j]
    rw [Finset.sum_eq_single i]
    · rw [integral_const_mul]; dsimp only [v]; simp_rw [sq]
    · intro j _ hji
      rw [integral_const_mul, hφ_orth i j hji.symm, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  -- Identify ∫ z, (H z om) ^ 2 ∂ν = ∑ k, σsq k om
  have hQ_eq : ∀ om : Ω, ∫ z, (H z om) ^ 2 ∂ν = ∑ k : Fin K, σsq k om := fun om ↦ by
    have hdisj : ∀ z : ℝ × ℝ, (H z om) ^ 2 =
        ∑ k : Fin K, (∑ j : Fin r, Y k j om * ψ k j z) ^ 2 := fun z ↦ by
      have hH_re : H z om = ∑ k : Fin K, ∑ j : Fin r, Y k j om * ψ k j z := by
        dsimp only [H, Hterm, ψ]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hz : t k.castSucc < z.1 ∧ z.1 ≤ t k.succ <;> simp [hz, mul_comm]
      rw [hH_re, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.sum_eq_single k₁]
      · rw [sq]
      · intro k₂ _ hk21
        by_cases h1 : t k₁.castSucc < z.1 ∧ z.1 ≤ t k₁.succ
        · have h2 : ¬ (t k₂.castSucc < z.1 ∧ z.1 ≤ t k₂.succ) := fun h2 ↦ by
            rcases lt_or_gt_of_ne hk21 with hlt | hgt
            · have hle : t k₂.succ ≤ t k₁.castSucc :=
                ht_monotone (Fin.le_def.mpr (Nat.succ_le_of_lt hlt))
              linarith
            · have hle : t k₁.succ ≤ t k₂.castSucc :=
                ht_monotone (Fin.le_def.mpr (Nat.succ_le_of_lt hgt))
              linarith
          have hs2 : ∑ j : Fin r, Y k₂ j om * ψ k₂ j z = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by simp [ψ, h2]
          rw [hs2, mul_zero]
        · have hs1 : ∑ j : Fin r, Y k₁ j om * ψ k₁ j z = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by simp [ψ, h1]
          rw [hs1, zero_mul]
      · intro h; exact absurd (Finset.mem_univ k₁) h
    simp_rw [hdisj]
    rw [integral_finsetSum _ fun k _ ↦ ?_]
    · exact Finset.sum_congr rfl fun k _ ↦ hcomb_norm_sq k (fun j ↦ Y k j om)
    · have hlp_k : MemLp (fun z ↦ ∑ j : Fin r, Y k j om * ψ k j z) 2 ν := by
        have heq : (fun z ↦ ∑ j : Fin r, Y k j om * ψ k j z) =
            ∑ j : Fin r, (Y k j om) • ψ k j := by ext z; simp [Finset.sum_apply, smul_eq_mul]
        rw [heq]; exact memLp_finset_sum_pi Finset.univ fun j _ ↦ (hψ_lp k j).const_smul _
      exact hlp_k.integrable_sq
  -- Unified conditional moment factorization for d k ^ q given ℱ (t k.castSucc)
  let Pset : Fin K → Finset (Fin r → ℝ) := fun k ↦ Fintype.piFinset fun j ↦ S k j
  let cell : Fin K → (Fin r → ℝ) → Set Ω := fun k c ↦ ⋂ j : Fin r, (Y k j) ⁻¹' {c j}
  have hcell_meas : ∀ k c, MeasurableSet[ℱ (t k.castSucc)] (cell k c) := fun k c ↦
    MeasurableSet.iInter fun j ↦ (hY_meas k j) (measurableSet_singleton (c j))
  have hcell_part : ∀ k om, ∑ c ∈ Pset k, (cell k c).indicator (fun _ ↦ (1 : ℝ)) om = 1 :=
    fun k om ↦ by
      let c₀ : Fin r → ℝ := fun j ↦ Y k j om
      have hc₀ : c₀ ∈ Pset k := Fintype.mem_piFinset.mpr fun j ↦ hS k j om
      rw [Finset.sum_eq_single c₀]
      · have hmem : om ∈ cell k c₀ := mem_iInter.mpr fun _ ↦ rfl
        simp [hmem]
      · intro c _ hne
        have hnot : om ∉ cell k c := fun hmem ↦ hne (funext fun j ↦ (mem_iInter.mp hmem j).symm)
        simp [hnot]
      · intro h; exact absurd hc₀ h
  have hcond_pow : ∀ (k : Fin K) (q : ℕ) (X : Ω → ℝ),
      Measurable[ℱ (t k.castSucc)] X → Integrable X μ →
      ∫ om, X om * (d k om) ^ q ∂μ =
        ∑ c ∈ Pset k, (∫ om, (cell k c).indicator X om ∂μ) *
          (∫ om, (W (∑ j : Fin r, c j • ψ k j) om) ^ q ∂μ) := fun k q X hXm hXint ↦ by
    have hsplit : ∀ om, X om * (d k om) ^ q =
        ∑ c ∈ Pset k, ((cell k c).indicator X om) * (d k om) ^ q := fun om ↦ by
      have h1 : X om = ∑ c ∈ Pset k, (cell k c).indicator X om := by
        have hmul := congrArg (fun u ↦ X om * u) (hcell_part k om)
        rw [mul_one, Finset.mul_sum] at hmul
        rw [← hmul]; refine Finset.sum_congr rfl fun c _ ↦ ?_
        by_cases hm : om ∈ cell k c <;> simp [hm]
      conv_lhs => rw [h1]
      rw [Finset.sum_mul]
    have hterm_ae : ∀ c : Fin r → ℝ,
        (fun om ↦ (cell k c).indicator X om * (d k om) ^ q) =ᵐ[μ]
          fun om ↦ (cell k c).indicator X om * (W (∑ j : Fin r, c j • ψ k j) om) ^ q := by
      intro c
      have hWsum := hJ.whiteNoise.map_finset_sum Finset.univ
        fun j (_ : j ∈ Finset.univ) ↦ (hψ_lp k j).const_smul (c j)
      have hWsmul : ∀ᵐ om ∂μ, ∀ j : Fin r, W (c j • ψ k j) om = c j * W (ψ k j) om :=
        ae_all_iff.mpr fun j ↦ hJ.whiteNoise.map_smul (c j) (ψ k j) (hψ_lp k j)
      have hZall : ∀ᵐ om ∂μ, ∀ j : Fin r, W (ψ k j) om = Z' k j om :=
        ae_all_iff.mpr fun j ↦ hZ'_ae k j
      filter_upwards [hWsum, hWsmul, hZall] with om h1 h2 h3
      by_cases hm : om ∈ cell k c
      · have hYc : ∀ j, Y k j om = c j := fun j ↦ mem_iInter.mp hm j
        have hd_eq : d k om = W (∑ j : Fin r, c j • ψ k j) om := by
          rw [h1]; dsimp only [d]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [h2 j, h3 j, hYc j]
        rw [hd_eq]
      · simp [hm]
    have hψc_lp : ∀ c : Fin r → ℝ, MemLp (∑ j : Fin r, c j • ψ k j) 2 ν := fun c ↦
      memLp_finset_sum_pi Finset.univ fun j _ ↦ (hψ_lp k j).const_smul (c j)
    have hψc_supp : ∀ (c : Fin r → ℝ) (z : ℝ × ℝ), z.1 ≤ t k.castSucc →
        (∑ j : Fin r, c j • ψ k j) z = 0 := fun c z hz ↦ by
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hψ_future k j z hz]
    have hterm_indep : ∀ c : Fin r → ℝ,
        IndepFun (fun om ↦ (cell k c).indicator X om)
          (fun om ↦ (W (∑ j : Fin r, c j • ψ k j) om) ^ q) μ := fun c ↦ by
      have hind1 : IndepFun (W (∑ j : Fin r, c j • ψ k j)) ((cell k c).indicator X) μ :=
        indepFun_of_indepFun_indicator (hXm.indicator (hcell_meas k c))
          (hJ.indep_future (t k.castSucc) (ht_nonneg k.castSucc) _ (hψc_lp c) (hψc_supp c))
      exact (hind1.comp (measurable_id.pow_const q) measurable_id).symm
    have hterm_int : ∀ c : Fin r → ℝ,
        Integrable (fun om ↦ (cell k c).indicator X om * (d k om) ^ q) μ := fun c ↦ by
      refine Integrable.congr ?_ (hterm_ae c).symm
      have hX_ind : Integrable ((cell k c).indicator X) μ :=
        hXint.indicator (ℱ.le _ _ (hcell_meas k c))
      have hW_pow : Integrable (fun om ↦ (W (∑ j : Fin r, c j • ψ k j) om) ^ q) μ :=
        integrable_pow_of_memLp_nat (hJ.whiteNoise.memLp_nat (hψc_lp c) q)
      exact (hterm_indep c).integrable_mul hX_ind hW_pow
    simp_rw [hsplit]
    rw [integral_finsetSum _ fun c _ ↦ hterm_int c]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [integral_congr_ae (hterm_ae c)]
    have hX_asm : AEStronglyMeasurable ((cell k c).indicator X) μ :=
      ((hXm.indicator (hcell_meas k c)).mono (ℱ.le _) le_rfl).aestronglyMeasurable
    have hW_asm : AEStronglyMeasurable (fun om ↦ (W (∑ j : Fin r, c j • ψ k j) om) ^ q) μ :=
      (hJ.whiteNoise.memLp_nat (hψc_lp c) q).aestronglyMeasurable.pow q
    exact (hterm_indep c).integral_fun_mul_eq_mul_integral hX_asm hW_asm
  have hcond_odd : ∀ (k : Fin K) (l : ℕ) (X : Ω → ℝ),
      Measurable[ℱ (t k.castSucc)] X → Integrable X μ →
      ∫ om, X om * (d k om) ^ (2 * l + 1) ∂μ = 0 := fun k l X hXm hXint ↦ by
    rw [hcond_pow k (2 * l + 1) X hXm hXint]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hψc : MemLp (∑ j : Fin r, c j • ψ k j) 2 ν :=
      memLp_finset_sum_pi Finset.univ fun j _ ↦ (hψ_lp k j).const_smul (c j)
    rw [hJ.whiteNoise.integral_pow_odd hψc l, mul_zero]
  have hcond_even : ∀ (k : Fin K) (l : ℕ) (X : Ω → ℝ),
      Measurable[ℱ (t k.castSucc)] X → Integrable X μ →
      ∫ om, X om * (d k om) ^ (2 * l) ∂μ =
        gaussEvenMoment l * ∫ om, X om * (σsq k om) ^ l ∂μ := fun k l X hXm hXint ↦ by
    rw [hcond_pow k (2 * l) X hXm hXint]
    have hsplitR : ∀ om, X om * (σsq k om) ^ l =
        ∑ c ∈ Pset k, ((cell k c).indicator X om) *
          ((t k.succ - t k.castSucc) * ∑ j : Fin r, c j ^ 2 * v j) ^ l := fun om ↦ by
      have h1 : X om * (σsq k om) ^ l =
          ∑ c ∈ Pset k, (cell k c).indicator (fun u ↦ X u * (σsq k u) ^ l) om := by
        have hmul := congrArg (fun u ↦ X om * (σsq k om) ^ l * u) (hcell_part k om)
        rw [mul_one, Finset.mul_sum] at hmul
        rw [← hmul]; refine Finset.sum_congr rfl fun c _ ↦ ?_
        by_cases hm : om ∈ cell k c <;> simp [hm]
      rw [h1]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hm : om ∈ cell k c
      · have hYc : ∀ j, Y k j om = c j := fun j ↦ mem_iInter.mp hm j
        simp [hm, σsq, hYc]
      · simp [hm]
    simp_rw [hsplitR]
    rw [integral_finsetSum _ fun c _ ↦
        (hXint.indicator (ℱ.le _ _ (hcell_meas k c))).mul_const _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hψc : MemLp (∑ j : Fin r, c j • ψ k j) 2 ν :=
      memLp_finset_sum_pi Finset.univ fun j _ ↦ (hψ_lp k j).const_smul (c j)
    rw [hJ.whiteNoise.integral_pow_even hψc l, integral_mul_const]
    have hnorm : ∫ z, ((∑ j : Fin r, c j • ψ k j) z) ^ 2 ∂ν =
        (t k.succ - t k.castSucc) * ∑ j : Fin r, c j ^ 2 * v j := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hcomb_norm_sq k c
    rw [hnorm]; ring
  -- Establish that M is a martingale wrt 𝒢
  have hM_mart : Martingale M 𝒢 μ := by
    refine martingale_of_setIntegral_eq_succ hM_adp (fun i ↦ (hM_lp i 1).integrable (by simp))
      fun i s hs ↦ ?_
    by_cases hi : i < K
    · let k : Fin K := ⟨i, hi⟩
      have hidx_eq : idx i = k.castSucc := Fin.ext (min_eq_left (Nat.le_of_lt hi))
      have h𝒢_eq : 𝒢 i = ℱ (t k.castSucc) := by dsimp only [𝒢]; rw [hidx_eq]
      have hs_k : MeasurableSet[ℱ (t k.castSucc)] s := h𝒢_eq ▸ hs
      have hsucc : M (i + 1) = fun om ↦ M i om + d k om := funext (hM_succ k)
      rw [hsucc, integral_add ((hM_lp i 1).integrable (by simp)).integrableOn
        ((hd_lp k 1).integrable (by simp)).integrableOn]
      have hd0 : ∫ om in s, d k om ∂μ = 0 := by
        rw [← integral_indicator (ℱ.le _ _ hs_k)]
        have hrew : (fun om ↦ s.indicator (d k) om) =
            fun om ↦ s.indicator (fun _ ↦ (1 : ℝ)) om * (d k om) ^ (2 * 0 + 1) := by
          ext om; by_cases hom : om ∈ s <;> simp [hom]
        rw [hrew]
        exact hcond_odd k 0 (s.indicator fun _ ↦ (1 : ℝ)) (measurable_const.indicator hs_k)
          ((integrable_const (1 : ℝ)).indicator (ℱ.le _ _ hs_k))
      rw [hd0, add_zero]
    · rw [hM_eq_after i (not_lt.mp hi)]
  -- Telescope E[(M K)^(2m)] via binomial expansion
  have hM_meas_k : ∀ k : Fin K, Measurable[ℱ (t k.castSucc)] (M k.1) := fun k ↦ by
    have hidx_eq : idx k.1 = k.castSucc := Fin.ext (min_eq_left (Nat.le_of_lt k.2))
    have h𝒢_eq : 𝒢 k.1 = ℱ (t k.castSucc) := by dsimp only [𝒢]; rw [hidx_eq]
    rw [← h𝒢_eq]; exact (hM_adp k.1).measurable
  have hstep_exp : ∀ k : Fin K,
      ∫ om, (M (k.1 + 1) om) ^ (2 * m) ∂μ - ∫ om, (M k.1 om) ^ (2 * m) ∂μ =
        ∑ j ∈ Finset.Icc 1 m, (Nat.choose (2 * m) (2 * j) : ℝ) * gaussEvenMoment j *
          ∫ om, (M k.1 om) ^ (2 * m - 2 * j) * (σsq k om) ^ j ∂μ := fun k ↦ by
    rw [← integral_sub (integrable_pow_of_memLp_nat (hM_lp (k.1 + 1) (2 * m)))
      (integrable_pow_of_memLp_nat (hM_lp k.1 (2 * m)))]
    have hbinom : ∀ om, (M (k.1 + 1) om) ^ (2 * m) - (M k.1 om) ^ (2 * m) =
        ∑ q ∈ Finset.Icc 1 (2 * m),
          ((Nat.choose (2 * m) q : ℝ) * ((M k.1 om) ^ (2 * m - q) * (d k om) ^ q)) := fun om ↦ by
      rw [hM_succ k om, add_comm, add_pow, Finset.sum_range_succ']
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
        add_sub_cancel_right]
      refine Finset.sum_nbij' (fun i ↦ i + 1) (fun q ↦ q - 1) ?_ ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
      · intro q hq; rw [Finset.mem_Icc] at hq; rw [Finset.mem_range]; omega
      · intro i _; omega
      · intro q hq; rw [Finset.mem_Icc] at hq; omega
      · intro i _; ring
    simp_rw [hbinom]
    have hterm_int : ∀ q ∈ Finset.Icc 1 (2 * m),
        Integrable (fun om ↦ (Nat.choose (2 * m) q : ℝ) *
          ((M k.1 om) ^ (2 * m - q) * (d k om) ^ q)) μ := fun q _ ↦ by
      have h1 : MemLp (fun om ↦ (M k.1 om) ^ (2 * m - q)) 2 μ := by
        have hlp := hM_lp k.1 (2 * (2 * m - q))
        have hasm : AEStronglyMeasurable (fun om ↦ (M k.1 om) ^ (2 * m - q)) μ :=
          hlp.aestronglyMeasurable.pow (2 * m - q)
        rw [memLp_two_iff_integrable_sq hasm]
        have hpow : (fun om ↦ ((M k.1 om) ^ (2 * m - q)) ^ 2) =
            fun om ↦ (M k.1 om) ^ (2 * (2 * m - q)) := by ext om; rw [← pow_mul, mul_comm]
        rw [hpow]; exact integrable_pow_of_memLp_nat hlp
      have h2 : MemLp (fun om ↦ (d k om) ^ q) 2 μ := by
        have hlp := hd_lp k (2 * q)
        have hasm : AEStronglyMeasurable (fun om ↦ (d k om) ^ q) μ :=
          hlp.aestronglyMeasurable.pow q
        rw [memLp_two_iff_integrable_sq hasm]
        have hpow : (fun om ↦ ((d k om) ^ q) ^ 2) = fun om ↦ (d k om) ^ (2 * q) := by
          ext om; rw [← pow_mul, mul_comm]
        rw [hpow]; exact integrable_pow_of_memLp_nat hlp
      exact (h1.integrable_mul h2).const_mul _
    rw [integral_finsetSum _ hterm_int]
    have hterm_eval : ∀ q ∈ Finset.Icc 1 (2 * m),
        ∫ om, (Nat.choose (2 * m) q : ℝ) * ((M k.1 om) ^ (2 * m - q) * (d k om) ^ q) ∂μ =
          if Even q then
            (Nat.choose (2 * m) q : ℝ) * gaussEvenMoment (q / 2) *
              ∫ om, (M k.1 om) ^ (2 * m - q) * (σsq k om) ^ (q / 2) ∂μ
          else 0 := fun q _ ↦ by
      rw [integral_const_mul]
      rcases Nat.even_or_odd q with ⟨l, hl⟩ | ⟨l, hl⟩
      · have hev : Even q := ⟨l, hl⟩
        have hq2 : q = 2 * l := by omega
        have hdiv : q / 2 = l := by omega
        rw [ite_eq_left hev, hdiv, hq2,
          hcond_even k l (fun om ↦ (M k.1 om) ^ (2 * m - 2 * l))
            ((hM_meas_k k).pow_const _) (integrable_pow_of_memLp_nat (hM_lp k.1 _))]
        ring
      · have hnot : ¬ Even q := Nat.not_even_iff_odd.mpr ⟨l, hl⟩
        rw [ite_eq_right hnot, hl,
          hcond_odd k l (fun om ↦ (M k.1 om) ^ (2 * m - (2 * l + 1)))
            ((hM_meas_k k).pow_const _) (integrable_pow_of_memLp_nat (hM_lp k.1 _)),
          mul_zero]
    rw [Finset.sum_congr rfl hterm_eval, ← Finset.sum_filter]
    refine (Finset.sum_nbij' (fun j ↦ 2 * j) (fun q ↦ q / 2) ?_ ?_ ?_ ?_ ?_).symm
    · intro j hj; rw [Finset.mem_Icc] at hj
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, ⟨j, by omega⟩⟩
    · intro q hq; rw [Finset.mem_filter, Finset.mem_Icc] at hq
      rcases hq.2 with ⟨l, hl⟩; rw [Finset.mem_Icc]; omega
    · intro j _; omega
    · intro q hq; rw [Finset.mem_filter] at hq; rcases hq.2 with ⟨l, hl⟩; omega
    · intro j _; simp
  -- Sum hstep_exp over k : Fin K
  have htelesc : ∫ om, (M K om) ^ (2 * m) ∂μ =
      ∑ j ∈ Finset.Icc 1 m, (Nat.choose (2 * m) (2 * j) : ℝ) * gaussEvenMoment j *
        ∑ k : Fin K, ∫ om, (M k.1 om) ^ (2 * m - 2 * j) * (σsq k om) ^ j ∂μ := by
    have hsum_k : ∑ k : Fin K,
        (∫ om, (M (k.1 + 1) om) ^ (2 * m) ∂μ - ∫ om, (M k.1 om) ^ (2 * m) ∂μ) =
        ∫ om, (M K om) ^ (2 * m) ∂μ := by
      rw [Fin.sum_univ_eq_sum_range
          (fun i ↦ ∫ om, (M (i + 1) om) ^ (2 * m) ∂μ - ∫ om, (M i om) ^ (2 * m) ∂μ) K,
        Finset.sum_range_sub (fun i ↦ ∫ om, (M i om) ^ (2 * m) ∂μ) K, hM_zero,
        show (fun om : Ω ↦ (0 : Ω → ℝ) om ^ (2 * m)) = fun _ ↦ (0 : ℝ) from by
          ext om; simp [show 2 * m ≠ 0 by omega],
        integral_zero, sub_zero]
    rw [← hsum_k, Finset.sum_congr rfl fun k _ ↦ hstep_exp k, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  -- Running maximum M* and Doob's L^(2m) maximal inequality
  let Mstar : Ω → ℝ := partialSups (fun n om ↦ ‖M n om‖) K
  let Q : Ω → ℝ := fun om ↦ ∑ k : Fin K, σsq k om
  have hMstar_nn : ∀ om, 0 ≤ Mstar om := fun om ↦
    (norm_nonneg (M 0 om)).trans
      (le_partialSups_of_le (f := fun n om ↦ ‖M n om‖) (Nat.zero_le K) om)
  have hQ_nn : ∀ om, 0 ≤ Q om := fun om ↦ Finset.sum_nonneg fun k _ ↦ hσsq_nn k om
  have hM_le_star : ∀ (k : Fin K) (om : Ω), |M k.1 om| ≤ Mstar om := fun k om ↦ by
    rw [← Real.norm_eq_abs]
    exact le_partialSups_of_le (f := fun n om ↦ ‖M n om‖) (Nat.le_of_lt k.2) om
  have hdoob : ∫ om, (Mstar om) ^ (2 * m) ∂μ ≤
      (2 : ℝ) ^ (2 * m) * ∫ om, (M K om) ^ (2 * m) ∂μ := by
    have h2m : (2 * (m : ℝ)) = ((2 * m : ℕ) : ℝ) := by push_cast; rfl
    have hp1 : (1 : ℝ) < (2 * m : ℝ) := by
      have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
      linarith
    have hMK_rpow : MemLp (M K) (ENNReal.ofReal (2 * m : ℝ)) μ := by
      rw [h2m, ENNReal.ofReal_natCast]; exact hM_lp K (2 * m)
    have hd := hM_mart.integral_rpow_partialSups_norm_le K hp1 hMK_rpow
    have hLHS : ∫ om, (Mstar om) ^ (2 * m) ∂μ =
        ∫ om, partialSups (fun n om ↦ ‖M n om‖) K om ^ (2 * m : ℝ) ∂μ := by
      refine integral_congr_ae (.of_forall fun om ↦ ?_)
      change (Mstar om) ^ (2 * m) = (Mstar om) ^ (2 * (m : ℝ))
      rw [h2m, Real.rpow_natCast]
    have hRHS : ∫ om, ‖M K om‖ ^ (2 * m : ℝ) ∂μ = ∫ om, (M K om) ^ (2 * m) ∂μ := by
      refine integral_congr_ae (.of_forall fun om ↦ ?_)
      dsimp only
      rw [h2m, Real.rpow_natCast, Real.norm_eq_abs, pow_mul, sq_abs, ← pow_mul]
    rw [← hLHS, hRHS] at hd
    have hratio : ((2 * (m : ℝ)) / (2 * (m : ℝ) - 1)) ^ (2 * (m : ℝ)) ≤ (2 : ℝ) ^ (2 * m) := by
      rw [h2m, Real.rpow_natCast]
      refine pow_le_pow_left₀ (div_nonneg (by positivity) (by linarith)) ?_ (2 * m)
      rw [div_le_iff₀ (by linarith)]
      have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
      linarith
    exact hd.trans (mul_le_mul_of_nonneg_right hratio (integral_nonneg fun _ ↦ by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m))
  -- Integrability of Mstar^(2m) and Q^m
  have hMstar_int : Integrable (fun om ↦ (Mstar om) ^ (2 * m)) μ := by
    have hMstar_meas : Measurable Mstar :=
      measurable_partialSups_norm (fun n ↦ (hM_adp n).measurable.mono (𝒢.le n) le_rfl) K
    have hdom : ∀ om, ‖(Mstar om) ^ (2 * m)‖ ≤ ∑ n ∈ Finset.range (K + 1), (M n om) ^ (2 * m) := by
      intro om
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hMstar_nn om) _)]
      obtain ⟨n, hn, hneq⟩ := exists_mem_range_eq_partialSups_norm M K om
      change (Mstar om) ^ (2 * m) ≤ _
      rw [show Mstar om = ‖M n om‖ from hneq, Real.norm_eq_abs, pow_mul, sq_abs, ← pow_mul]
      exact Finset.single_le_sum (f := fun i ↦ (M i om) ^ (2 * m))
        (fun i _ ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m) hn
    exact Integrable.mono'
      (integrable_finsetSum _ fun n _ ↦ integrable_pow_of_memLp_nat (hM_lp n (2 * m)))
      (hMstar_meas.pow_const _).aestronglyMeasurable (.of_forall hdom)
  choose Bσ hBσ using hσsq_bdd
  have hQ_int : Integrable (fun om ↦ (Q om) ^ m) μ := by
    let BQ : ℝ := ∑ k : Fin K, Bσ k
    have hQ_m : Measurable Q := Finset.measurable_sum Finset.univ fun k _ ↦ hσsq_m k
    have hQ_bdd : ∀ om, ‖(Q om) ^ m‖ ≤ BQ ^ m := fun om ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hQ_nn om) m)]
      refine pow_le_pow_left₀ (hQ_nn om) ?_ m
      refine Finset.sum_le_sum fun k _ ↦ ?_
      exact (le_abs_self _).trans (hBσ k om)
    exact Integrable.mono' (integrable_const (BQ ^ m))
      (hQ_m.pow_const m).aestronglyMeasurable (.of_forall hQ_bdd)
  -- Bound each j-term using Young's inequality
  let Amax : ℝ := max (walshBdgSum m) 1
  have hAmax_pos : 0 < Amax := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let ε : ℝ := (2 * (2 : ℝ) ^ (2 * m) * Amax)⁻¹
  have hε_pos : 0 < ε := by positivity
  have hε_le1 : ε ≤ 1 := by
    dsimp only [ε]; rw [inv_le_one₀ (by positivity)]
    have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * m) := one_le_pow₀ one_le_two
    have hA1 : (1 : ℝ) ≤ Amax := le_max_right _ _
    nlinarith
  have hj_bound : ∀ j ∈ Finset.Icc 1 m,
      ∑ k : Fin K, ∫ om, (M k.1 om) ^ (2 * m - 2 * j) * (σsq k om) ^ j ∂μ ≤
        ε * ∫ om, (Mstar om) ^ (2 * m) ∂μ + (ε⁻¹) ^ m * ∫ om, (Q om) ^ m ∂μ := fun j hj ↦ by
    rw [Finset.mem_Icc] at hj
    have hint_k : ∀ k : Fin K,
        Integrable (fun om ↦ (M k.1 om) ^ (2 * m - 2 * j) * (σsq k om) ^ j) μ := fun k ↦ by
      have h1 : Integrable (fun om ↦ (M k.1 om) ^ (2 * m - 2 * j)) μ :=
        integrable_pow_of_memLp_nat (hM_lp k.1 (2 * m - 2 * j))
      have hσ_bdd : ∀ om, |(σsq k om) ^ j| ≤ (Bσ k) ^ j := fun om ↦ by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hBσ k om) j
      have hmul := memLp_mul_bdd_left (memLp_one_iff_integrable.mpr h1)
        ((hσsq_m k).pow_const j) hσ_bdd
      exact (memLp_one_iff_integrable.mp hmul).congr (.of_forall fun om ↦ mul_comm _ _)
    rw [← integral_finsetSum _ fun k _ ↦ hint_k k]
    have hpt : ∀ om, ∑ k : Fin K, (M k.1 om) ^ (2 * m - 2 * j) * (σsq k om) ^ j ≤
        ε * (Mstar om) ^ (2 * m) + (ε⁻¹) ^ m * (Q om) ^ m := fun om ↦ by
      have h1 : ∑ k : Fin K, (M k.1 om) ^ (2 * m - 2 * j) * (σsq k om) ^ j ≤
          (Mstar om) ^ (2 * m - 2 * j) * ∑ k : Fin K, (σsq k om) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hpow_le : (M k.1 om) ^ (2 * m - 2 * j) ≤ (Mstar om) ^ (2 * m - 2 * j) := by
          have hev : 2 * m - 2 * j = 2 * (m - j) := by omega
          rw [hev, pow_mul, ← sq_abs, ← pow_mul]
          exact pow_le_pow_left₀ (abs_nonneg _) (hM_le_star k om) _
        exact mul_le_mul_of_nonneg_right hpow_le (pow_nonneg (hσsq_nn k om) j)
      have h2 : ∑ k : Fin K, (σsq k om) ^ j ≤ (Q om) ^ j :=
        sum_pow_le_pow_sum Finset.univ (fun k _ ↦ hσsq_nn k om) hj.1
      calc ∑ k : Fin K, (M k.1 om) ^ (2 * m - 2 * j) * (σsq k om) ^ j
          ≤ (Mstar om) ^ (2 * m - 2 * j) * ∑ k : Fin K, (σsq k om) ^ j := h1
        _ ≤ (Mstar om) ^ (2 * m - 2 * j) * (Q om) ^ j :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg (hMstar_nn om) _)
        _ ≤ ε * (Mstar om) ^ (2 * m) + (ε⁻¹) ^ m * (Q om) ^ m :=
            young_bdg_step hm hj.1 hj.2 hε_pos hε_le1 (hMstar_nn om) (hQ_nn om)
    have hle := integral_mono (integrable_finsetSum _ fun k _ ↦ hint_k k)
      ((hMstar_int.const_mul ε).add (hQ_int.const_mul _)) hpt
    dsimp only [Pi.add_apply] at hle
    rwa [integral_add (hMstar_int.const_mul ε) (hQ_int.const_mul _),
      integral_const_mul, integral_const_mul] at hle
  -- Combine htelesc, hj_bound, and hdoob to absorb 1/2 of LHS
  have hmain : ∫ om, (M K om) ^ (2 * m) ∂μ ≤
      walshBdgSum m * (ε * (2 : ℝ) ^ (2 * m) * ∫ om, (M K om) ^ (2 * m) ∂μ +
        (ε⁻¹) ^ m * ∫ om, (Q om) ^ m ∂μ) := by
    conv_lhs => rw [htelesc]
    calc ∑ j ∈ Finset.Icc 1 m, (Nat.choose (2 * m) (2 * j) : ℝ) * gaussEvenMoment j *
          ∑ k : Fin K, ∫ om, (M k.1 om) ^ (2 * m - 2 * j) * (σsq k om) ^ j ∂μ
        ≤ ∑ j ∈ Finset.Icc 1 m, (Nat.choose (2 * m) (2 * j) : ℝ) * gaussEvenMoment j *
          (ε * ∫ om, (Mstar om) ^ (2 * m) ∂μ + (ε⁻¹) ^ m * ∫ om, (Q om) ^ m ∂μ) :=
          Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hj_bound j hj)
            (mul_nonneg (Nat.cast_nonneg _) (gaussEvenMoment_pos j).le)
      _ = walshBdgSum m * (ε * ∫ om, (Mstar om) ^ (2 * m) ∂μ +
            (ε⁻¹) ^ m * ∫ om, (Q om) ^ m ∂μ) := by rw [← Finset.sum_mul, walshBdgSum_def]
      _ ≤ walshBdgSum m * (ε * ((2 : ℝ) ^ (2 * m) * ∫ om, (M K om) ^ (2 * m) ∂μ) +
            (ε⁻¹) ^ m * ∫ om, (Q om) ^ m ∂μ) := by
          refine mul_le_mul_of_nonneg_left ?_ (walshBdgSum_nonneg m)
          exact add_le_add (mul_le_mul_of_nonneg_left hdoob hε_pos.le) le_rfl
      _ = _ := by ring
  have hcoeff_half : walshBdgSum m * ε * (2 : ℝ) ^ (2 * m) ≤ 1 / 2 := by
    have hleA : walshBdgSum m ≤ Amax := le_max_left _ _
    have h1 : walshBdgSum m * ε * (2 : ℝ) ^ (2 * m) ≤ Amax * ε * (2 : ℝ) ^ (2 * m) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hleA hε_pos.le) (by positivity)
    have h2 : Amax * ε * (2 : ℝ) ^ (2 * m) = 1 / 2 := by
      have h2p : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
      dsimp only [ε]; field_simp [hAmax_pos.ne', h2p]
    linarith
  have hMK_nn : 0 ≤ ∫ om, (M K om) ^ (2 * m) ∂μ :=
    integral_nonneg fun om ↦ by rw [pow_mul]; positivity
  have hQ_int_nn : 0 ≤ ∫ om, (Q om) ^ m ∂μ :=
    integral_nonneg fun om ↦ pow_nonneg (hQ_nn om) m
  have hhalf : (1 / 2 : ℝ) * ∫ om, (M K om) ^ (2 * m) ∂μ ≤
      walshBdgSum m * (ε⁻¹) ^ m * ∫ om, (Q om) ^ m ∂μ := by
    have h1 : walshBdgSum m * (ε * (2 : ℝ) ^ (2 * m) * ∫ om, (M K om) ^ (2 * m) ∂μ) ≤
        (1 / 2 : ℝ) * ∫ om, (M K om) ^ (2 * m) ∂μ := by
      calc walshBdgSum m * (ε * (2 : ℝ) ^ (2 * m) * ∫ om, (M K om) ^ (2 * m) ∂μ)
          = (walshBdgSum m * ε * (2 : ℝ) ^ (2 * m)) * ∫ om, (M K om) ^ (2 * m) ∂μ := by ring
        _ ≤ (1 / 2 : ℝ) * ∫ om, (M K om) ^ (2 * m) ∂μ :=
            mul_le_mul_of_nonneg_right hcoeff_half hMK_nn
    linarith
  have hfinal_MK : ∫ om, (M K om) ^ (2 * m) ∂μ ≤ walshBdgConst m * ∫ om, (Q om) ^ m ∂μ := by
    have hc : 2 * walshBdgSum m * (ε⁻¹) ^ m ≤ walshBdgConst m := by
      rw [walshBdgConst_def]; dsimp only [ε, Amax]; rw [inv_inv]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) (by positivity)
    calc ∫ om, (M K om) ^ (2 * m) ∂μ
        ≤ 2 * walshBdgSum m * (ε⁻¹) ^ m * ∫ om, (Q om) ^ m ∂μ := by linarith
      _ ≤ walshBdgConst m * ∫ om, (Q om) ^ m ∂μ := mul_le_mul_of_nonneg_right hc hQ_int_nn
  have hJ_eq : ∫ om, (J H om) ^ (2 * m) ∂μ = ∫ om, (M K om) ^ (2 * m) ∂μ :=
    integral_congr_ae (hMK_ae.symm.mono fun om hom ↦ by dsimp only; rw [hom])
  have hQ_congr : ∫ om, (∫ z, (H z om) ^ 2 ∂ν) ^ m ∂μ = ∫ om, (Q om) ^ m ∂μ :=
    integral_congr_ae (.of_forall fun om ↦ by dsimp only; rw [hQ_eq om])
  refine ⟨(hM_lp K (2 * m)).ae_eq hMK_ae, ?_⟩
  rw [hJ_eq, hQ_congr]
  exact hfinal_MK

end DiscreteGaussianMartingaleBDG

end ProbabilityTheory
