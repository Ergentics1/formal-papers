module

public import PaperLib.Probability.Concentration.KmtSmoothDensity
public import PaperLib.Probability.Concentration.KmtStageOne

/-!
# Fourier Bounds and Characteristic Function Estimates

Provides elementary Taylor/binomial/Gaussian-moment inequalities and tilted characteristic
function bounds for `smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n` needed by the
uniform Cramér local CLT.
-/

open MeasureTheory ProbabilityTheory PaperLib.Probability Set Filter Real
open scoped ENNReal NNReal BigOperators

@[expose] public section

namespace PaperLib.Probability.Concentration

/-- Telescoping bound `‖a^n - b^n‖ ≤ n * r^(n-1) * ‖a - b‖` for complex numbers. -/
lemma norm_pow_sub_pow_le {a b : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ (n : ℝ) * r ^ (n - 1) * ‖a - b‖ := by
  induction n with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hsplit : a ^ (m + 2) - b ^ (m + 2) =
          a * (a ^ (m + 1) - b ^ (m + 1)) + (a - b) * b ^ (m + 1) := by ring
      rw [hsplit]
      calc ‖a * (a ^ (m + 1) - b ^ (m + 1)) + (a - b) * b ^ (m + 1)‖
          ≤ ‖a‖ * ‖a ^ (m + 1) - b ^ (m + 1)‖ + ‖a - b‖ * ‖b‖ ^ (m + 1) := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul, norm_pow]
        _ ≤ r * ((m + 1 : ℕ) * r ^ m * ‖a - b‖) + ‖a - b‖ * r ^ (m + 1) := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul ha ih (norm_nonneg _) hr
            · exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) hb _) (norm_nonneg _)
        _ = ((m + 2 : ℕ) : ℝ) * r ^ (m + 1) * ‖a - b‖ := by
            push_cast; ring

end PaperLib.Probability.Concentration

namespace ProbabilityTheory

open PaperLib.Probability (GaussianMixtureTruncation)

section LocalCLTHelpers

variable {ν : Measure ℝ} {t₀ : ℝ}

lemma nonneg_of_deriv_nonneg {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf0 : 0 ≤ f 0) (hd : ∀ x : ℝ, 0 ≤ x → 0 ≤ deriv f x) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hf.continuous.continuousOn
      hf.differentiableOn (fun y hy ↦ hd y (interior_subset hy))
  exact hf0.trans (hmono Set.self_mem_Ici hx hx)

/-- Fourth-order Taylor bound for `Complex.exp (I * u)` on `ℝ` using elementary real calculus. -/
lemma norm_cexp_I_mul_sub_taylor4 (u : ℝ) :
    ‖Complex.exp (Complex.I * (u : ℂ)) -
      (1 + Complex.I * (u : ℂ) - (u : ℂ) ^ 2 / 2 - Complex.I * ((u : ℂ) ^ 3 / 6))‖ ≤
      u ^ 4 / 12 := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.sin t := fun t ht ↦ by
    refine nonneg_of_deriv_nonneg (f := fun x : ℝ ↦ x - Real.sin x)
      (by fun_prop) (by simp) (fun y _ ↦ ?_) ht
    have hd : HasDerivAt (fun x : ℝ ↦ x - Real.sin x) (1 - Real.cos y) y :=
      (hasDerivAt_id y).sub (Real.hasDerivAt_sin y)
    rw [hd.deriv]; linarith [Real.cos_le_one y]
  have h2 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2) := fun t ht ↦ by
    refine nonneg_of_deriv_nonneg (f := fun x : ℝ ↦ Real.cos x - (1 - x ^ 2 / 2))
      (by fun_prop) (by simp) (fun y hy ↦ ?_) ht
    have hd : HasDerivAt (fun x : ℝ ↦ Real.cos x - (1 - x ^ 2 / 2)) (-Real.sin y + y) y := by
      have hsq : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2 / 2) (-y) y := by
        have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) y y := by
          convert (hasDerivAt_pow 2 y).div_const 2 using 1; ring
        convert (hasDerivAt_const y (1 : ℝ)).sub hp using 1; ring
      convert (Real.hasDerivAt_cos y).sub hsq using 1; ring
    rw [hd.deriv]; linarith [h1 y hy]
  have h3 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.sin t - (t - t ^ 3 / 6) := fun t ht ↦ by
    refine nonneg_of_deriv_nonneg (f := fun x : ℝ ↦ Real.sin x - (x - x ^ 3 / 6))
      (by fun_prop) (by simp) (fun y hy ↦ ?_) ht
    have hd : HasDerivAt (fun x : ℝ ↦ Real.sin x - (x - x ^ 3 / 6))
        (Real.cos y - (1 - y ^ 2 / 2)) y := by
      have hcb : HasDerivAt (fun x : ℝ ↦ x - x ^ 3 / 6) (1 - y ^ 2 / 2) y := by
        have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 6) (y ^ 2 / 2) y := by
          convert (hasDerivAt_pow 3 y).div_const 6 using 1; ring
        exact (hasDerivAt_id y).sub hpow
      exact (Real.hasDerivAt_sin y).sub hcb
    rw [hd.deriv]; exact h2 y hy
  have h4 : ∀ t : ℝ, 0 ≤ t →
      0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t := fun t ht ↦ by
    refine nonneg_of_deriv_nonneg
      (f := fun x : ℝ ↦ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x)
      (by fun_prop) (by simp) (fun y hy ↦ ?_) ht
    have hd : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x)
        (Real.sin y - (y - y ^ 3 / 6)) y := by
      have hp : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2 / 2 + x ^ 4 / 24) (-y + y ^ 3 / 6) y := by
        have h1' : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2 / 2) (-y) y := by
          have hp2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) y y := by
            convert (hasDerivAt_pow 2 y).div_const 2 using 1; ring
          convert (hasDerivAt_const y (1 : ℝ)).sub hp2 using 1; ring
        have h2' : HasDerivAt (fun x : ℝ ↦ x ^ 4 / 24) (y ^ 3 / 6) y := by
          convert (hasDerivAt_pow 4 y).div_const 24 using 1; ring
        exact h1'.add h2'
      convert hp.sub (Real.hasDerivAt_cos y) using 1; ring
    rw [hd.deriv]; exact h3 y hy
  have h5 : ∀ t : ℝ, 0 ≤ t →
      0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t := fun t ht ↦ by
    refine nonneg_of_deriv_nonneg
      (f := fun x : ℝ ↦ (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x)
      (by fun_prop) (by simp) (fun y hy ↦ ?_) ht
    have hd : HasDerivAt (fun x : ℝ ↦ (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x)
        ((1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y) y := by
      have hp : HasDerivAt (fun x : ℝ ↦ x - x ^ 3 / 6 + x ^ 5 / 120)
          (1 - y ^ 2 / 2 + y ^ 4 / 24) y := by
        have h1' : HasDerivAt (fun x : ℝ ↦ x - x ^ 3 / 6) (1 - y ^ 2 / 2) y := by
          have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 6) (y ^ 2 / 2) y := by
            convert (hasDerivAt_pow 3 y).div_const 6 using 1; ring
          exact (hasDerivAt_id y).sub hpow
        have h2' : HasDerivAt (fun x : ℝ ↦ x ^ 5 / 120) (y ^ 4 / 24) y := by
          convert (hasDerivAt_pow 5 y).div_const 120 using 1; ring
        exact h1'.add h2'
      exact hp.sub (Real.hasDerivAt_sin y)
    rw [hd.deriv]; exact h4 y hy
  have hcos : |Real.cos u - (1 - u ^ 2 / 2)| ≤ u ^ 4 / 24 := by
    have hnn := h2 |u| (abs_nonneg u)
    have hup := h4 |u| (abs_nonneg u)
    have hu4 : |u| ^ 4 = u ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
    rw [Real.cos_abs, sq_abs] at hnn
    rw [Real.cos_abs, sq_abs, hu4] at hup
    rw [abs_of_nonneg hnn]; linarith
  have hsin : |Real.sin u - (u - u ^ 3 / 6)| ≤ u ^ 4 / 24 := by
    have h_abs : |Real.sin u - (u - u ^ 3 / 6)| = Real.sin |u| - (|u| - |u| ^ 3 / 6) := by
      rcases le_total 0 u with hu | hu
      · rw [abs_of_nonneg hu, abs_of_nonneg (h3 u hu)]
      · have hmu : 0 ≤ -u := neg_nonneg.mpr hu
        rw [abs_of_nonpos hu]
        have heq : Real.sin u - (u - u ^ 3 / 6) = -(Real.sin (-u) - (-u - (-u) ^ 3 / 6)) := by
          rw [Real.sin_neg]; ring
        rw [heq, abs_neg, abs_of_nonneg (h3 (-u) hmu)]
    rw [h_abs]
    have ha1 : 0 ≤ Real.sin |u| - (|u| - |u| ^ 3 / 6) := h3 |u| (abs_nonneg u)
    have ha2 : Real.sin |u| - (|u| - |u| ^ 3 / 6) ≤ |u| ^ 3 / 6 := by
      linarith [h1 |u| (abs_nonneg u)]
    have ha3 : Real.sin |u| - (|u| - |u| ^ 3 / 6) ≤ |u| ^ 5 / 120 := by
      linarith [h5 |u| (abs_nonneg u)]
    have hsq : (Real.sin |u| - (|u| - |u| ^ 3 / 6)) ^ 2 ≤ (u ^ 4 / 24) ^ 2 := by
      have hpow4 : |u| ^ 8 = (u ^ 4) ^ 2 := by
        rw [show (8 : ℕ) = 2 * 4 from rfl, pow_mul, sq_abs, ← pow_mul,
          show 2 * 4 = 4 * 2 from rfl, pow_mul]
      calc (Real.sin |u| - (|u| - |u| ^ 3 / 6)) ^ 2
          = (Real.sin |u| - (|u| - |u| ^ 3 / 6)) *
              (Real.sin |u| - (|u| - |u| ^ 3 / 6)) := sq _
        _ ≤ (|u| ^ 3 / 6) * (|u| ^ 5 / 120) := mul_le_mul ha2 ha3 ha1 (by positivity)
        _ = |u| ^ 8 / 720 := by ring
        _ = (u ^ 4) ^ 2 / 720 := by rw [hpow4]
        _ ≤ (u ^ 4) ^ 2 / 576 :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by norm_num)
        _ = (u ^ 4 / 24) ^ 2 := by ring
    nlinarith [sq_nonneg (Real.sin |u| - (|u| - |u| ^ 3 / 6) - u ^ 4 / 24),
      pow_nonneg (sq_nonneg u) 2]
  have hdecomp : Complex.exp (Complex.I * (u : ℂ)) -
      (1 + Complex.I * (u : ℂ) - (u : ℂ) ^ 2 / 2 - Complex.I * ((u : ℂ) ^ 3 / 6)) =
      ((Real.cos u - (1 - u ^ 2 / 2) : ℝ) : ℂ) +
        ((Real.sin u - (u - u ^ 3 / 6) : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm Complex.I (u : ℂ), Complex.exp_mul_I]
    simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  rw [hdecomp]
  calc ‖((Real.cos u - (1 - u ^ 2 / 2) : ℝ) : ℂ) +
        ((Real.sin u - (u - u ^ 3 / 6) : ℝ) : ℂ) * Complex.I‖
      ≤ ‖((Real.cos u - (1 - u ^ 2 / 2) : ℝ) : ℂ)‖ +
        ‖((Real.sin u - (u - u ^ 3 / 6) : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |Real.cos u - (1 - u ^ 2 / 2)| + |Real.sin u - (u - u ^ 3 / 6)| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ u ^ 4 / 24 + u ^ 4 / 24 := add_le_add hcos hsin
    _ = u ^ 4 / 12 := by ring

/-- Binomial remainder bound
`‖(1 + ζ)^n - (1 + n * ζ)‖ ≤ (n * ‖ζ‖)^2 * exp (n * ‖ζ‖)`. -/
lemma norm_one_add_pow_sub_linear_le (ζ : ℂ) (n : ℕ) :
    ‖(1 + ζ) ^ n - (1 + (n : ℂ) * ζ)‖ ≤
      ((n : ℝ) * ‖ζ‖) ^ 2 * Real.exp ((n : ℝ) * ‖ζ‖) := by
  by_cases hn : n < 2
  · interval_cases n
    · simp only [pow_zero, Nat.cast_zero, zero_mul, add_zero, sub_self, norm_zero, sq,
        Real.exp_zero, mul_one, le_rfl]
    · simp only [pow_one, Nat.cast_one, one_mul, sub_self, norm_zero]
      positivity
  have hn2 : 2 ≤ n := Nat.le_of_not_lt hn
  have hadd := add_pow ζ 1 n
  rw [add_comm ζ 1] at hadd
  have hrange : Finset.range (n + 1) = insert 0 (insert 1 (Finset.Icc 2 n)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at hadd
  simp only [pow_zero, pow_one, one_pow, mul_one, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.cast_one] at hadd
  have hdiff : (1 + ζ) ^ n - (1 + (n : ℂ) * ζ) =
      ∑ k ∈ Finset.Icc 2 n, ζ ^ k * (n.choose k : ℂ) := by
    rw [hadd]; ring_nf
  rw [hdiff]
  have hchoose_le : ∀ k ∈ Finset.Icc 2 n,
      ((n.choose k : ℝ) * ‖ζ‖ ^ k) ≤
        ((n : ℝ) * ‖ζ‖) ^ 2 *
          (((n : ℝ) * ‖ζ‖) ^ (k - 2) / ((k - 2).factorial : ℝ)) := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hfac_choose : (n.choose k : ℝ) * (k.factorial : ℝ) ≤ (n : ℝ) ^ k := by
      have hnat : n.choose k * k.factorial ≤ n ^ k := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow n k
      exact_mod_cast hnat
    have hfac_mono : ((k - 2).factorial : ℝ) ≤ (k.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hfac_pos : (0 : ℝ) < ((k - 2).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hkfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hcle : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / ((k - 2).factorial : ℝ) := by
      have h1 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) :=
        (le_div_iff₀ hkfac_pos).mpr hfac_choose
      exact h1.trans (div_le_div_of_nonneg_left
        (pow_nonneg (Nat.cast_nonneg _) _) hfac_pos hfac_mono)
    calc (n.choose k : ℝ) * ‖ζ‖ ^ k
        ≤ ((n : ℝ) ^ k / ((k - 2).factorial : ℝ)) * ‖ζ‖ ^ k :=
          mul_le_mul_of_nonneg_right hcle (pow_nonneg (norm_nonneg _) _)
      _ = ((n : ℝ) * ‖ζ‖) ^ k / ((k - 2).factorial : ℝ) := by
          rw [mul_pow, div_mul_eq_mul_div]
      _ = ((n : ℝ) * ‖ζ‖) ^ 2 *
            (((n : ℝ) * ‖ζ‖) ^ (k - 2) / ((k - 2).factorial : ℝ)) := by
          rw [mul_div_assoc', ← pow_add, show 2 + (k - 2) = k by omega]
  calc ‖∑ k ∈ Finset.Icc 2 n, ζ ^ k * (n.choose k : ℂ)‖
      ≤ ∑ k ∈ Finset.Icc 2 n, ‖ζ ^ k * (n.choose k : ℂ)‖ := norm_sum_le _ _
    _ = ∑ k ∈ Finset.Icc 2 n, (n.choose k : ℝ) * ‖ζ‖ ^ k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [norm_mul, norm_pow, Complex.norm_natCast, mul_comm]
    _ ≤ ∑ k ∈ Finset.Icc 2 n,
          ((n : ℝ) * ‖ζ‖) ^ 2 *
            (((n : ℝ) * ‖ζ‖) ^ (k - 2) / ((k - 2).factorial : ℝ)) :=
        Finset.sum_le_sum hchoose_le
    _ = ((n : ℝ) * ‖ζ‖) ^ 2 *
          ∑ k ∈ Finset.Icc 2 n,
            ((n : ℝ) * ‖ζ‖) ^ (k - 2) / ((k - 2).factorial : ℝ) := by
        rw [← Finset.mul_sum]
    _ = ((n : ℝ) * ‖ζ‖) ^ 2 *
          ∑ m ∈ Finset.range (n - 1), ((n : ℝ) * ‖ζ‖) ^ m / (m.factorial : ℝ) := by
        congr 1
        refine Finset.sum_nbij (· - 2) ?_ ?_ ?_ ?_
        · intro k hk
          have hk' := Finset.mem_Icc.mp hk
          exact Finset.mem_range.mpr (by omega)
        · intro k₁ hk₁ k₂ hk₂ h
          have hk₁' := Finset.mem_Icc.mp hk₁
          have hk₂' := Finset.mem_Icc.mp hk₂
          dsimp only at h; omega
        · intro m hm
          have hm' := Finset.mem_range.mp hm
          exact ⟨m + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
        · intro k _; rfl
    _ ≤ ((n : ℝ) * ‖ζ‖) ^ 2 * Real.exp ((n : ℝ) * ‖ζ‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        exact Real.sum_le_exp_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) _

/-- Elementary moment bound `∫ t^(2m) * exp(-a * t^2) ≤ m! * (2/a)^m * √(π / (a/2))`. -/
lemma integral_even_pow_mul_exp_neg_mul_sq_le {a : ℝ} (ha : 0 < a) (m : ℕ) :
    ∫ t : ℝ, t ^ (2 * m) * Real.exp (-a * t ^ 2) ≤
      (m.factorial : ℝ) * (2 / a) ^ m * Real.sqrt (Real.pi / (a / 2)) := by
  have hpt : ∀ t : ℝ, t ^ (2 * m) * Real.exp (-a * t ^ 2) ≤
      (m.factorial : ℝ) * (2 / a) ^ m * Real.exp (-(a / 2) * t ^ 2) := fun t ↦ by
    have hu : 0 ≤ (a / 2) * t ^ 2 := by positivity
    have hexp := Real.pow_div_factorial_le_exp ((a / 2) * t ^ 2) hu m
    have hmul : ((a / 2) * t ^ 2) ^ m ≤ (m.factorial : ℝ) * Real.exp ((a / 2) * t ^ 2) := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))] at hexp
      linarith
    have h1 : t ^ (2 * m) = (2 / a) ^ m * ((a / 2) * t ^ 2) ^ m := by
      rw [← mul_pow, show (2 / a) * ((a / 2) * t ^ 2) = t ^ 2 by field_simp [ha.ne'], pow_mul]
    rw [h1]
    calc (2 / a) ^ m * ((a / 2) * t ^ 2) ^ m * Real.exp (-a * t ^ 2)
        ≤ (2 / a) ^ m * ((m.factorial : ℝ) * Real.exp ((a / 2) * t ^ 2)) *
            Real.exp (-a * t ^ 2) := by
          gcongr
      _ = (m.factorial : ℝ) * (2 / a) ^ m *
            (Real.exp ((a / 2) * t ^ 2) * Real.exp (-a * t ^ 2)) := by ring
      _ = (m.factorial : ℝ) * (2 / a) ^ m * Real.exp (-(a / 2) * t ^ 2) := by
          rw [← Real.exp_add]; congr 2; ring
  have hdom : Integrable (fun t : ℝ ↦
      (m.factorial : ℝ) * (2 / a) ^ m * Real.exp (-(a / 2) * t ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by linarith)).const_mul _
  have hint : Integrable (fun t : ℝ ↦ t ^ (2 * m) * Real.exp (-a * t ^ 2)) volume := by
    refine hdom.mono' (by fun_prop) (ae_of_all _ fun t ↦ ?_)
    have hnn : 0 ≤ t ^ (2 * m) * Real.exp (-a * t ^ 2) :=
      mul_nonneg (by rw [pow_mul]; positivity) (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hpt t
  calc ∫ t : ℝ, t ^ (2 * m) * Real.exp (-a * t ^ 2)
      ≤ ∫ t : ℝ, (m.factorial : ℝ) * (2 / a) ^ m * Real.exp (-(a / 2) * t ^ 2) :=
        integral_mono hint hdom hpt
    _ = (m.factorial : ℝ) * (2 / a) ^ m * ∫ t : ℝ, Real.exp (-(a / 2) * t ^ 2) :=
        integral_const_mul _ _
    _ = (m.factorial : ℝ) * (2 / a) ^ m * Real.sqrt (Real.pi / (a / 2)) := by
        rw [integral_gaussian (a / 2)]

lemma integrable_even_pow_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) (m : ℕ) :
    Integrable (fun t : ℝ ↦ t ^ (2 * m) * Real.exp (-a * t ^ 2)) volume := by
  have hdom : Integrable (fun t : ℝ ↦
      (m.factorial : ℝ) * (2 / a) ^ m * Real.exp (-(a / 2) * t ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by linarith)).const_mul _
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun t ↦ ?_)
  have hnn : 0 ≤ t ^ (2 * m) * Real.exp (-a * t ^ 2) :=
    mul_nonneg (by rw [pow_mul]; positivity) (Real.exp_pos _).le
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hu : 0 ≤ (a / 2) * t ^ 2 := by positivity
  have hexp := Real.pow_div_factorial_le_exp ((a / 2) * t ^ 2) hu m
  have hmul : ((a / 2) * t ^ 2) ^ m ≤ (m.factorial : ℝ) * Real.exp ((a / 2) * t ^ 2) := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))] at hexp
    linarith
  have h1 : t ^ (2 * m) = (2 / a) ^ m * ((a / 2) * t ^ 2) ^ m := by
    rw [← mul_pow, show (2 / a) * ((a / 2) * t ^ 2) = t ^ 2 by field_simp [ha.ne'], pow_mul]
  rw [h1]
  calc (2 / a) ^ m * ((a / 2) * t ^ 2) ^ m * Real.exp (-a * t ^ 2)
      ≤ (2 / a) ^ m * ((m.factorial : ℝ) * Real.exp ((a / 2) * t ^ 2)) *
          Real.exp (-a * t ^ 2) := by gcongr
    _ = (m.factorial : ℝ) * (2 / a) ^ m *
          (Real.exp ((a / 2) * t ^ 2) * Real.exp (-a * t ^ 2)) := by ring
    _ = (m.factorial : ℝ) * (2 / a) ^ m * Real.exp (-(a / 2) * t ^ 2) := by
        rw [← Real.exp_add]; congr 2; ring


/-- Existence of a tilting half-width `h₂ ≤ min P.h₁ (t₀ / 2)`
where `pS(h) ≥ 1/2` and `pB(h) ≤ 1/2`. -/
lemma exists_stage2_tilt_window (M : GaussianMixtureTruncation ν t₀) (hpS : 1 / 2 < M.pS)
    (ht₀ : 0 < t₀) (P : KmtTiltParams M.ν') :
    ∃ h₂ : ℝ, 0 < h₂ ∧ h₂ ≤ P.h₁ ∧ h₂ ≤ t₀ / 2 ∧
      ∀ h : ℝ, |h| ≤ h₂ →
        1 / 2 ≤ tiltedMixtureGaussianWeight M.pS M.pB M.μS M.vSNN M.νB h ∧
          tiltedMixtureTailWeight M.pS M.pB M.μS M.vSNN M.νB h ≤ 1 / 2 := by
  have hcont_mgf : ContinuousAt (mgf id M.ν') 0 := by
    have h0 : (0 : ℝ) ∈ interior (integrableExpSet id M.ν') :=
      Ioo_subset_interior_integrableExpSet_id M.ν'_exp ⟨by linarith, ht₀⟩
    exact (analyticAt_mgf h0).continuousAt
  have hν'_eq : M.ν' = gaussianMixtureLaw M.pS M.pB M.μS M.vSNN M.νB := by
    rw [M.ν'_eq, M.gS_eq]; rfl
  have hcont_pS : ContinuousAt (tiltedMixtureGaussianWeight M.pS M.pB M.μS M.vSNN M.νB) 0 := by
    have hfun : tiltedMixtureGaussianWeight M.pS M.pB M.μS M.vSNN M.νB =
        fun h ↦ M.pS * Real.exp (h * M.μS + h ^ 2 * M.vS / 2) / mgf id M.ν' h := by
      ext h
      rw [tiltedMixtureGaussianWeight_def, M.coe_vSNN, ← hν'_eq]
    rw [hfun]
    refine ContinuousAt.div ?_ hcont_mgf ?_
    · exact continuousAt_const.mul (Continuous.continuousAt (by fun_prop))
    · simp
  have hlim : ∀ᶠ h in nhds (0 : ℝ),
      1 / 2 < tiltedMixtureGaussianWeight M.pS M.pB M.μS M.vSNN M.νB h := by
    have h0 : 1 / 2 < tiltedMixtureGaussianWeight M.pS M.pB M.μS M.vSNN M.νB 0 := by
      rw [tiltedMixtureGaussianWeight_zero M.hpS_pos.le M.hpB_pos.le M.hp_sum M.μS M.vSNN M.νB]
      linarith
    exact hcont_pS.eventually (Ioi_mem_nhds h0)
  rw [Metric.eventually_nhds_iff] at hlim
  obtain ⟨r, hr_pos, hr⟩ := hlim
  refine ⟨min (min (r / 2) P.h₁) (t₀ / 2),
    lt_min (lt_min (half_pos hr_pos) P.h₁_pos) (half_pos ht₀),
    (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _, fun h hh ↦ ?_⟩
  have hdist : dist h 0 < r := by
    rw [Real.dist_eq, sub_zero]
    linarith [hh.trans ((min_le_left _ _).trans (min_le_left _ _))]
  have hpS : 1 / 2 ≤ tiltedMixtureGaussianWeight M.pS M.pB M.μS M.vSNN M.νB h := (hr hdist).le
  have hh_t0 : |h| ≤ t₀ := hh.trans ((min_le_right _ _).trans (by linarith))
  have hhB : Integrable (fun x : ℝ ↦ Real.exp (h * x)) M.νB :=
    kmt_integrable_exp_mul_of_abs_le M.hνB_exp hh_t0
  exact ⟨hpS, by
    linarith [tiltedMixtureGaussianWeight_add_tailWeight M.hpS_pos M.hpB_pos.le
      M.μS M.vSNN hhB]⟩

private lemma add_pow_four_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 4 ≤ 8 * a ^ 4 + 8 * b ^ 4 := by
  have hnn : 0 ≤ (a - b) ^ 2 * (7 * a ^ 2 + 10 * a * b + 7 * b ^ 2) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  have hid : 8 * a ^ 4 + 8 * b ^ 4 - (a + b) ^ 4 =
      (a - b) ^ 2 * (7 * a ^ 2 + 10 * a * b + 7 * b ^ 2) := by ring
  linarith

private lemma tilted_fourth_raw_moment_le (M : GaussianMixtureTruncation ν t₀)
    (ht₀ : 0 < t₀) (hmean : ∫ x, x ∂ν = 0) {h : ℝ} (hht : |h| ≤ t₀ / 2) :
    Integrable (fun u : ℝ ↦ |u| ^ 4) (M.ν'.tilted (h * ·)) ∧
    ∫ u, |u| ^ 4 ∂(M.ν'.tilted (h * ·)) ≤
      ((Nat.factorial 4 : ℝ) / (t₀ / 2) ^ 4) * ∫ x, Real.exp (t₀ * |x|) ∂M.ν' := by
  have hmean' : ∫ x, x ∂M.ν' = 0 := M.ν'_mean hmean
  have hht_le : |h| ≤ t₀ := hht.trans (by linarith)
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (h * x)) M.ν' :=
    kmt_integrable_exp_mul_of_abs_le M.ν'_exp hht_le
  have hmgf_ge : 1 ≤ mgf id M.ν' h := one_le_mgf_id_of_mean_zero hmean' ht₀ M.ν'_exp hht_le
  have h4 := integral_abs_pow_mul_exp_le (ν := M.ν') (k := 4) ht₀ M.ν'_exp hht
  have htil4_int : Integrable (fun u : ℝ ↦ |u| ^ 4) (M.ν'.tilted (h * ·)) := by
    rw [integrable_tilted_iff hint_exp]
    have heq : (fun x : ℝ ↦ Real.exp (h * x) • |x| ^ 4) =
        fun x : ℝ ↦ |x| ^ 4 * Real.exp (h * x) := by
      ext x; rw [smul_eq_mul, mul_comm]
    rw [heq]; exact h4.1
  refine ⟨htil4_int, ?_⟩
  change ∫ u, |u| ^ 4 ∂(M.ν'.tilted fun x ↦ h * id x) ≤ _
  have hint_eq : ∫ u, |u| ^ 4 ∂(M.ν'.tilted fun x ↦ h * id x) =
      (∫ ω, |ω| ^ 4 * Real.exp (h * ω) ∂M.ν') / mgf id M.ν' h := by
    rw [integral_tilted_mul_eq_mgf (X := id)]
    simp_rw [smul_eq_mul, div_mul_eq_mul_div, integral_div]
    congr 1; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only; rw [id_eq, mul_comm]
  rw [hint_eq]
  have hnn : 0 ≤ ∫ ω, |ω| ^ 4 * Real.exp (h * ω) ∂M.ν' :=
    integral_nonneg fun ω ↦ mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le
  calc (∫ ω, |ω| ^ 4 * Real.exp (h * ω) ∂M.ν') / mgf id M.ν' h
      ≤ (∫ ω, |ω| ^ 4 * Real.exp (h * ω) ∂M.ν') / 1 :=
        div_le_div_of_nonneg_left hnn zero_lt_one hmgf_ge
    _ = ∫ ω, |ω| ^ 4 * Real.exp (h * ω) ∂M.ν' := div_one _
    _ ≤ _ := h4.2

/-- Uniform bound on the fourth central moment of `M.ν'.tilted (h * ·)`
for `|h| ≤ min P.h₁ (t₀ / 2)`. -/
lemma stage2_tilted_fourth_moment_le (M : GaussianMixtureTruncation ν t₀)
    (ht₀ : 0 < t₀) (hmean : ∫ x, x ∂ν = 0) (P : KmtTiltParams M.ν') :
    ∃ ρ₄ : ℝ, 0 < ρ₄ ∧ ∀ h : ℝ, |h| ≤ P.h₁ → |h| ≤ t₀ / 2 →
      ∫ u, (u - deriv (cgf id M.ν') h) ^ 4 ∂(M.ν'.tilted (h * ·)) ≤ ρ₄ := by
  let B : ℝ := P.h₁ + (P.C₃ / 2) * P.h₁ ^ 2
  let M₄ : ℝ := ((Nat.factorial 4 : ℝ) / (t₀ / 2) ^ 4) * ∫ x, Real.exp (t₀ * |x|) ∂M.ν'
  have hB_nn : 0 ≤ B :=
    add_nonneg P.h₁_pos.le (mul_nonneg (div_nonneg (by linarith [P.C₃_ge_one]) two_pos.le)
      (sq_nonneg _))
  have hM4_nn : 0 ≤ M₄ :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (half_pos ht₀).le _))
      (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
  have hpos : 0 < 8 * M₄ + 8 * B ^ 4 + 1 := by
    have h1 : 0 ≤ 8 * M₄ := mul_nonneg (by norm_num) hM4_nn
    have h2 : 0 ≤ 8 * B ^ 4 := mul_nonneg (by norm_num) (pow_nonneg hB_nn _)
    linarith
  refine ⟨8 * M₄ + 8 * B ^ 4 + 1, hpos, fun h hh1 hht ↦ ?_⟩
  have hht_le : |h| ≤ t₀ := hht.trans (by linarith)
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (h * x)) M.ν' :=
    kmt_integrable_exp_mul_of_abs_le M.ν'_exp hht_le
  have hprob_til : IsProbabilityMeasure (M.ν'.tilted (h * ·)) :=
    isProbabilityMeasure_tilted hint_exp
  have hraw := tilted_fourth_raw_moment_le M ht₀ hmean hht
  have hμh : |deriv (cgf id M.ν') h| ≤ B := by
    have hsub := P.mean_sub_le h hh1
    have hsq : h ^ 2 ≤ P.h₁ ^ 2 := by
      rw [← sq_abs h, ← sq_abs P.h₁, abs_of_pos P.h₁_pos]
      exact pow_le_pow_left₀ (abs_nonneg _) hh1 2
    have htri : |deriv (cgf id M.ν') h| ≤ |deriv (cgf id M.ν') h - h| + |h| := by
      simpa only [sub_add_cancel] using abs_add_le (deriv (cgf id M.ν') h - h) h
    have hC3 : 0 ≤ P.C₃ / 2 := by linarith [P.C₃_ge_one]
    have h2 : (P.C₃ / 2) * h ^ 2 ≤ (P.C₃ / 2) * P.h₁ ^ 2 := mul_le_mul_of_nonneg_left hsq hC3
    exact htri.trans (add_le_add (hsub.trans h2) hh1) |>.trans_eq (add_comm _ _)
  have hpt : ∀ u : ℝ, (u - deriv (cgf id M.ν') h) ^ 4 ≤ 8 * |u| ^ 4 + 8 * B ^ 4 := fun u ↦ by
    have habs : |u - deriv (cgf id M.ν') h| ≤ |u| + B :=
      (abs_sub _ _).trans (add_le_add le_rfl hμh)
    have hpow : (u - deriv (cgf id M.ν') h) ^ 4 ≤ (|u| + B) ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, ← sq_abs (u - deriv (cgf id M.ν') h),
        ← pow_mul]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 4
    exact hpow.trans (add_pow_four_le (abs_nonneg u) hB_nn)
  have hconst : Integrable (fun _ : ℝ ↦ 8 * B ^ 4) (M.ν'.tilted (h * ·)) :=
    integrable_const (8 * B ^ 4)
  have hmul : Integrable (fun u : ℝ ↦ 8 * |u| ^ 4) (M.ν'.tilted (h * ·)) :=
    hraw.1.const_mul 8
  have hdom : Integrable (fun u : ℝ ↦ 8 * |u| ^ 4 + 8 * B ^ 4) (M.ν'.tilted (h * ·)) :=
    hmul.add hconst
  have hmeas4 : AEStronglyMeasurable (fun u : ℝ ↦ (u - deriv (cgf id M.ν') h) ^ 4)
      (M.ν'.tilted (h * ·)) :=
    ((continuous_id.sub continuous_const).pow 4).aestronglyMeasurable
  have hint4 : Integrable (fun u : ℝ ↦ (u - deriv (cgf id M.ν') h) ^ 4) (M.ν'.tilted (h * ·)) := by
    refine hdom.mono' hmeas4 (ae_of_all _ fun u ↦ ?_)
    have hnn : 0 ≤ (u - deriv (cgf id M.ν') h) ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; exact sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hpt u
  calc ∫ u, (u - deriv (cgf id M.ν') h) ^ 4 ∂(M.ν'.tilted (h * ·))
      ≤ ∫ u, (8 * |u| ^ 4 + 8 * B ^ 4) ∂(M.ν'.tilted (h * ·)) :=
        integral_mono hint4 hdom hpt
    _ = 8 * (∫ u, |u| ^ 4 ∂(M.ν'.tilted (h * ·))) + 8 * B ^ 4 := by
        rw [integral_add hmul hconst, integral_const_mul, integral_const, probReal_univ, one_smul]
    _ ≤ 8 * M₄ + 8 * B ^ 4 :=
        add_le_add (mul_le_mul_of_nonneg_left hraw.2 (by norm_num)) le_rfl
    _ ≤ 8 * M₄ + 8 * B ^ 4 + 1 := le_add_of_nonneg_right zero_le_one

/-- Outer-frequency bound
`‖φ_h(t)^n - (pB_h * φ_{b,h}(t))^n‖ ≤ n * q^(n-1) * exp(-vS * t^2 / 2)`. -/
lemma stage2_charFun_outer_bound (M : GaussianMixtureTruncation ν t₀) {h δ : ℝ}
    (hh : |h| ≤ t₀) (hδ : 0 < δ)
    (hpS : 1 / 2 ≤ tiltedMixtureGaussianWeight M.pS M.pB M.μS M.vSNN M.νB h)
    (hpB : tiltedMixtureTailWeight M.pS M.pB M.μS M.vSNN M.νB h ≤ 1 / 2)
    {t : ℝ} (ht : δ < |t|) (n : ℕ) :
    let φh : ℂ := ∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ∂(M.ν'.tilted (h * ·))
    let φbh : ℂ := (tiltedMixtureTailWeight M.pS M.pB M.μS M.vSNN M.νB h : ℂ) *
      ∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ∂(M.νB.tilted (h * ·))
    let q : ℝ := max (1 / 2) (1 - (1 / 2) * (1 - Real.exp (-(M.vS / 2) * δ ^ 2)))
    ‖φh ^ n - φbh ^ n‖ ≤ (n : ℝ) * q ^ (n - 1) * Real.exp (-(M.vS / 2) * t ^ 2) := by
  intro φh φbh q
  have hhB : Integrable (fun x : ℝ ↦ Real.exp (h * x)) M.νB :=
    kmt_integrable_exp_mul_of_abs_le M.hνB_exp hh
  have hνb_prob : IsProbabilityMeasure (M.νB.tilted (h * ·)) :=
    isProbabilityMeasure_tilted hhB
  have hnorm_b :
      ‖∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ∂(M.νB.tilted (h * ·))‖ ≤ 1 := by
    calc ‖∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ∂(M.νB.tilted (h * ·))‖
        ≤ ∫ u, ‖Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))‖ ∂(M.νB.tilted (h * ·)) :=
          norm_integral_le_integral_norm _
      _ = ∫ _u, (1 : ℝ) ∂(M.νB.tilted (h * ·)) := by
          refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
          dsimp only; rw [Complex.norm_exp]; simp [Complex.mul_re]
      _ = 1 := by rw [integral_const, probReal_univ, one_smul]
  have hnorm_g : ‖Complex.exp (Complex.I * (t : ℂ) * ((M.μS + h * M.vS : ℝ) : ℂ) -
      ((M.vS : ℂ) / 2) * (t : ℂ) ^ 2)‖ = Real.exp (-(M.vS / 2) * t ^ 2) := by
    rw [Complex.norm_exp]; congr 1; simp [sq, Complex.mul_re]
  have hν'_eq : M.ν' = gaussianMixtureLaw M.pS M.pB M.μS M.vSNN M.νB := by
    rw [M.ν'_eq, M.gS_eq]; rfl
  have hdiff : φh - φbh = (tiltedMixtureGaussianWeight M.pS M.pB M.μS M.vSNN M.νB h : ℂ) *
      Complex.exp (Complex.I * (t : ℂ) * ((M.μS + h * M.vS : ℝ) : ℂ) -
        ((M.vS : ℂ) / 2) * (t : ℂ) ^ 2) := by
    dsimp only [φh, φbh]
    rw [hν'_eq, integral_cexp_tilted_gaussianMixtureLaw M.hpS_pos M.hpB_pos.le M.μS
      (vS := M.vSNN) M.vSNN_pos hhB t, M.coe_vSNN]
    ring
  have hpS_pos : 0 < tiltedMixtureGaussianWeight M.pS M.pB M.μS M.vSNN M.νB h :=
    tiltedMixtureGaussianWeight_pos M.hpS_pos M.hpB_pos.le M.μS M.vSNN hhB
  have hpB_pos : 0 < tiltedMixtureTailWeight M.pS M.pB M.μS M.vSNN M.νB h :=
    tiltedMixtureTailWeight_pos M.hpS_pos M.hpB_pos M.μS M.vSNN hhB
  have hsum : tiltedMixtureGaussianWeight M.pS M.pB M.μS M.vSNN M.νB h +
      tiltedMixtureTailWeight M.pS M.pB M.μS M.vSNN M.νB h = 1 :=
    tiltedMixtureGaussianWeight_add_tailWeight M.hpS_pos M.hpB_pos.le M.μS M.vSNN hhB
  have hnorm_diff : ‖φh - φbh‖ ≤ Real.exp (-(M.vS / 2) * t ^ 2) := by
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpS_pos.le, hnorm_g]
    have hpS_le : tiltedMixtureGaussianWeight M.pS M.pB M.μS M.vSNN M.νB h ≤ 1 := by
      linarith
    exact mul_le_of_le_one_left (Real.exp_pos _).le hpS_le
  have hq_nn : 0 ≤ q := le_trans (by norm_num) (le_max_left _ _)
  have hφbh_le : ‖φbh‖ ≤ q := by
    have h1 : ‖φbh‖ ≤ 1 / 2 := by
      dsimp only [φbh]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpB_pos.le]
      calc tiltedMixtureTailWeight M.pS M.pB M.μS M.vSNN M.νB h *
            ‖∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ∂(M.νB.tilted (h * ·))‖
          ≤ tiltedMixtureTailWeight M.pS M.pB M.μS M.vSNN M.νB h * 1 :=
            mul_le_mul_of_nonneg_left hnorm_b hpB_pos.le
        _ ≤ 1 / 2 := by linarith
    exact h1.trans (le_max_left _ _)
  have hφh_le : ‖φh‖ ≤ q := by
    have htsq : δ ^ 2 ≤ t ^ 2 := by
      rw [← sq_abs t, ← sq_abs δ, abs_of_pos hδ]
      exact pow_le_pow_left₀ hδ.le ht.le 2
    have hexp_le : Real.exp (-(M.vS / 2) * t ^ 2) ≤ Real.exp (-(M.vS / 2) * δ ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [M.hvS_pos])
    have h1 : ‖φh‖ ≤
        tiltedMixtureGaussianWeight M.pS M.pB M.μS M.vSNN M.νB h *
          Real.exp (-(M.vS / 2) * t ^ 2) +
          tiltedMixtureTailWeight M.pS M.pB M.μS M.vSNN M.νB h := by
      dsimp only [φh]
      rw [hν'_eq, integral_cexp_tilted_gaussianMixtureLaw M.hpS_pos M.hpB_pos.le M.μS
        (vS := M.vSNN) M.vSNN_pos hhB t, M.coe_vSNN]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hpS_pos.le, Real.norm_of_nonneg hpB_pos.le, hnorm_g]
      gcongr
      exact mul_le_of_le_one_right hpB_pos.le hnorm_b
    have h2 :
        tiltedMixtureGaussianWeight M.pS M.pB M.μS M.vSNN M.νB h *
          Real.exp (-(M.vS / 2) * t ^ 2) +
          tiltedMixtureTailWeight M.pS M.pB M.μS M.vSNN M.νB h ≤
        1 - (1 / 2) * (1 - Real.exp (-(M.vS / 2) * δ ^ 2)) := by
      have hnonneg : 0 ≤ 1 - Real.exp (-(M.vS / 2) * δ ^ 2) := by
        have : Real.exp (-(M.vS / 2) * δ ^ 2) ≤ 1 := by
          rw [Real.exp_le_one_iff]; nlinarith [M.hvS_pos, sq_nonneg δ]
        linarith
      nlinarith
    exact (h1.trans h2).trans (le_max_right _ _)
  exact (PaperLib.Probability.Concentration.norm_pow_sub_pow_le hq_nn hφh_le hφbh_le n).trans
    (mul_le_mul_of_nonneg_left hnorm_diff (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq_nn _)))

/-- Purely algebraic central-frequency estimates separating Taylor, Gaussian, and cubic terms. -/
private lemma charFun_central_alg {σ2h κ3h ρ₃ ρ₄ C₄ t : ℝ} {z : ℂ}
    (hρ₃_pos : 0 < ρ₃) (hC₄_pos : 0 < C₄)
    (hC₄_eq : C₄ = ρ₄ / 12 + 2 + ρ₃ / 3)
    (hσ2_ge : 1 / 2 ≤ σ2h) (hσ2_le : σ2h ≤ 2) (hκ3_le : |κ3h| ≤ ρ₃)
    (ht_le1 : |t| ≤ 1) (ht_le8 : |t| ≤ 1 / 8)
    (ht_C4 : |t| ≤ 1 / (16 * (C₄ + 1) + 16))
    (ht_κ : (|κ3h| / 6) * |t| ≤ σ2h / 4)
    (hz_sub_p : ‖z - (1 - ((σ2h * t ^ 2 / 2 : ℝ) : ℂ) -
      Complex.I * (((κ3h / 6 : ℝ) : ℂ) * (t : ℂ) ^ 3))‖ ≤ (ρ₄ / 12) * t ^ 4) :
    let w : ℂ := ((Real.exp (-(σ2h * t ^ 2 / 2)) : ℝ) : ℂ) *
      (1 - Complex.I * (((κ3h / 6 : ℝ) : ℂ) * (t : ℂ) ^ 3))
    ‖z - w‖ ≤ C₄ * t ^ 4 ∧
    ‖z‖ ≤ Real.exp (-(σ2h * t ^ 2 / 4)) ∧
    ‖w‖ ≤ Real.exp (-(σ2h * t ^ 2 / 4)) := by
  intro w
  let p : ℂ := 1 - ((σ2h * t ^ 2 / 2 : ℝ) : ℂ) -
    Complex.I * (((κ3h / 6 : ℝ) : ℂ) * (t : ℂ) ^ 3)
  have htsq_le1 : t ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
  have hw_sub_p : ‖w - p‖ ≤ (2 + ρ₃ / 3) * t ^ 4 := by
    let a : ℝ := σ2h * t ^ 2 / 2
    have ha_nn : 0 ≤ a := by positivity
    have hexp_tay : |Real.exp (-a) - (1 - a)| ≤ a ^ 2 := by
      have h1 : 1 - a ≤ Real.exp (-a) := by linarith [Real.add_one_le_exp (-a)]
      have h2 : Real.exp (-a) ≤ 1 - a + a ^ 2 / 2 := by
        have hpos : 0 ≤ (1 - a + a ^ 2 / 2) - Real.exp (-a) := by
          refine nonneg_of_deriv_nonneg (f := fun x : ℝ ↦ (1 - x + x ^ 2 / 2) - Real.exp (-x))
            (by fun_prop) (by simp) (fun y hy ↦ ?_) ha_nn
          have hd : HasDerivAt (fun x : ℝ ↦ (1 - x + x ^ 2 / 2) - Real.exp (-x))
              ((-1 + y) + Real.exp (-y)) y := by
            have ha' : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) y := (hasDerivAt_id y).const_sub 1
            have hb' : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) y y := by
              convert (hasDerivAt_pow 2 y).div_const 2 using 1; ring
            have h1' : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2) (-1 + y) y := ha'.add hb'
            have h2' : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-y)) y := by
              have hc := (Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)
              simpa only [Function.comp_def, mul_neg_one] using hc
            convert h1'.sub h2' using 1; ring
          rw [hd.deriv]; linarith [Real.add_one_le_exp (-y)]
        linarith
      rw [abs_of_nonneg (by linarith)]; nlinarith [sq_nonneg a]
    have hexp_one : |Real.exp (-a) - 1| ≤ a := by
      have h1 : 1 - a ≤ Real.exp (-a) := by linarith [Real.add_one_le_exp (-a)]
      have h2 : Real.exp (-a) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
      rw [abs_le]; constructor <;> linarith
    have hsplit : w - p = ((Real.exp (-a) - (1 - a) : ℝ) : ℂ) -
        Complex.I * (((Real.exp (-a) - 1 : ℝ) : ℂ) * (((κ3h / 6 : ℝ) : ℂ) * (t : ℂ) ^ 3)) := by
      dsimp only [w, p, a]; push_cast; ring
    rw [hsplit]
    calc ‖((Real.exp (-a) - (1 - a) : ℝ) : ℂ) -
          Complex.I * (((Real.exp (-a) - 1 : ℝ) : ℂ) * (((κ3h / 6 : ℝ) : ℂ) * (t : ℂ) ^ 3))‖
        ≤ ‖((Real.exp (-a) - (1 - a) : ℝ) : ℂ)‖ +
          ‖Complex.I * (((Real.exp (-a) - 1 : ℝ) : ℂ) * (((κ3h / 6 : ℝ) : ℂ) * (t : ℂ) ^ 3))‖ :=
          norm_sub_le _ _
      _ = |Real.exp (-a) - (1 - a)| + |Real.exp (-a) - 1| * (|κ3h| / 6) * |t| ^ 3 := by
          rw [norm_mul, Complex.norm_I, one_mul, norm_mul, norm_mul, norm_pow,
            Complex.norm_real, Complex.norm_real, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
          ring
      _ ≤ a ^ 2 + a * (ρ₃ / 6) * |t| ^ 3 := by gcongr
      _ ≤ 2 * t ^ 4 + (ρ₃ / 3) * t ^ 4 := by
          have ha_sq : a ^ 2 ≤ 2 * t ^ 4 := by
            have hσsq : σ2h ^ 2 ≤ 4 := by nlinarith
            have ha_eq : a ^ 2 = (σ2h ^ 2 / 4) * t ^ 4 := by dsimp only [a]; ring
            rw [ha_eq]; nlinarith [pow_nonneg (sq_nonneg t) 2]
          have ht5 : |t| ^ 5 ≤ t ^ 4 := by
            have h1 : |t| ^ 4 = t ^ 4 := by
              rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
            calc |t| ^ 5 = |t| ^ 4 * |t| := by ring
              _ ≤ |t| ^ 4 * 1 := mul_le_mul_of_nonneg_left ht_le1 (pow_nonneg (abs_nonneg _) _)
              _ = t ^ 4 := by rw [mul_one, h1]
          have h2 : a * (ρ₃ / 6) * |t| ^ 3 ≤ (ρ₃ / 3) * t ^ 4 := by
            have htsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
            dsimp only [a]
            have hρ6 : 0 ≤ ρ₃ / 6 := div_nonneg hρ₃_pos.le (by norm_num)
            calc (σ2h * t ^ 2 / 2) * (ρ₃ / 6) * |t| ^ 3
                ≤ (2 * |t| ^ 2 / 2) * (ρ₃ / 6) * |t| ^ 3 := by
                  rw [htsq]
                  refine mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right ?_ hρ6) (pow_nonneg (abs_nonneg _) _)
                  nlinarith [sq_nonneg |t|]
              _ = (ρ₃ / 6) * |t| ^ 5 := by ring
              _ ≤ (ρ₃ / 6) * t ^ 4 := mul_le_mul_of_nonneg_left ht5 hρ6
              _ ≤ (ρ₃ / 3) * t ^ 4 := by nlinarith [pow_nonneg (sq_nonneg t) 2]
          linarith
      _ = (2 + ρ₃ / 3) * t ^ 4 := by ring
  have hzw : ‖z - w‖ ≤ C₄ * t ^ 4 := by
    have htri : ‖z - w‖ ≤ ‖z - p‖ + ‖w - p‖ := by
      have : z - w = (z - p) - (w - p) := by ring
      rw [this]; exact norm_sub_le _ _
    have hC4 : C₄ * t ^ 4 = (ρ₄ / 12) * t ^ 4 + (2 + ρ₃ / 3) * t ^ 4 := by rw [hC₄_eq]; ring
    exact htri.trans (by linarith [hz_sub_p, hw_sub_p])
  have hw_norm : ‖w‖ ≤ Real.exp (-(σ2h * t ^ 2 / 4)) := by
    dsimp only [w]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hlin_sq : ‖(1 : ℂ) - Complex.I * (((κ3h / 6 : ℝ) : ℂ) * (t : ℂ) ^ 3)‖ ^ 2 =
        1 + ((κ3h / 6) * t ^ 3) ^ 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hlin_le : ‖(1 : ℂ) - Complex.I * (((κ3h / 6 : ℝ) : ℂ) * (t : ℂ) ^ 3)‖ ≤
        Real.exp (σ2h * t ^ 2 / 4) := by
      have hsq_le : 1 + ((κ3h / 6) * t ^ 3) ^ 2 ≤ Real.exp (σ2h * t ^ 2 / 2) := by
        have ha : (|κ3h| / 6) * |t| ^ 3 ≤ (σ2h / 4) * t ^ 2 := by
          calc (|κ3h| / 6) * |t| ^ 3 = ((|κ3h| / 6) * |t|) * |t| ^ 2 := by ring
            _ ≤ (σ2h / 4) * |t| ^ 2 := mul_le_mul_of_nonneg_right ht_κ (sq_nonneg _)
            _ = (σ2h / 4) * t ^ 2 := by rw [sq_abs]
        have hb : (|κ3h| / 6) * |t| ^ 3 ≤ 1 := by nlinarith
        have hnn : 0 ≤ (|κ3h| / 6) * |t| ^ 3 := by positivity
        have h1 : ((κ3h / 6) * t ^ 3) ^ 2 ≤ σ2h * t ^ 2 / 2 := by
          have heq : ((κ3h / 6) * t ^ 3) ^ 2 = ((|κ3h| / 6) * |t| ^ 3) ^ 2 := by
            rw [mul_pow, mul_pow, div_pow, div_pow, sq_abs, ← pow_mul, ← pow_mul,
              show 3 * 2 = 2 * 3 from rfl, pow_mul, pow_mul, sq_abs]
          rw [heq]; nlinarith
        linarith [Real.add_one_le_exp (σ2h * t ^ 2 / 2)]
      have hsq2 : ‖(1 : ℂ) - Complex.I * (((κ3h / 6 : ℝ) : ℂ) * (t : ℂ) ^ 3)‖ ^ 2 ≤
          (Real.exp (σ2h * t ^ 2 / 4)) ^ 2 := by
        rw [hlin_sq, ← Real.exp_nat_mul]
        have h2e : ((2 : ℕ) : ℝ) * (σ2h * t ^ 2 / 4) = σ2h * t ^ 2 / 2 := by push_cast; ring
        rw [h2e]; exact hsq_le
      exact le_of_sq_le_sq hsq2 (Real.exp_pos _).le
    calc Real.exp (-(σ2h * t ^ 2 / 2)) *
          ‖(1 : ℂ) - Complex.I * (((κ3h / 6 : ℝ) : ℂ) * (t : ℂ) ^ 3)‖
        ≤ Real.exp (-(σ2h * t ^ 2 / 2)) * Real.exp (σ2h * t ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left hlin_le (Real.exp_pos _).le
      _ = Real.exp (-(σ2h * t ^ 2 / 4)) := by rw [← Real.exp_add]; congr 1; ring
  have hz_norm : ‖z‖ ≤ Real.exp (-(σ2h * t ^ 2 / 4)) := by
    have htsq_C : C₄ * t ^ 2 ≤ σ2h / 8 := by
      have h2 : t ^ 2 ≤ |t| := by rw [← sq_abs]; nlinarith [abs_nonneg t]
      have h3 : C₄ * |t| ≤ C₄ * (1 / (16 * (C₄ + 1) + 16)) :=
        mul_le_mul_of_nonneg_left ht_C4 hC₄_pos.le
      have h4 : C₄ * (1 / (16 * (C₄ + 1) + 16)) ≤ 1 / 16 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have h5 : C₄ * t ^ 2 ≤ C₄ * |t| := mul_le_mul_of_nonneg_left h2 hC₄_pos.le
      linarith
    have htsq_small : σ2h * t ^ 2 ≤ 1 / 4 := by
      have h2 : t ^ 2 ≤ 1 / 64 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
      nlinarith
    have htsq_nn : 0 ≤ σ2h * t ^ 2 := by positivity
    have hnorm_p_sq : ‖p‖ ^ 2 ≤ (1 - σ2h * t ^ 2 * (3 / 8)) ^ 2 := by
      have hp_sq : ‖p‖ ^ 2 = (1 - σ2h * t ^ 2 / 2) ^ 2 + ((κ3h / 6) * t ^ 3) ^ 2 := by
        dsimp only [p]
        rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re,
          Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hp_sq]
      have hκ_sq : ((κ3h / 6) * t ^ 3) ^ 2 ≤ (σ2h * t ^ 2) ^ 2 / 16 := by
        have heq : ((κ3h / 6) * t ^ 3) ^ 2 = (((|κ3h| / 6) * |t|) * t ^ 2) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, div_pow, div_pow, sq_abs, ← pow_mul, ← pow_mul]
          have : |t| ^ 2 = t ^ 2 := sq_abs t
          rw [this]; ring
        rw [heq]
        have ha : ((|κ3h| / 6) * |t|) * t ^ 2 ≤ (σ2h / 4) * t ^ 2 :=
          mul_le_mul_of_nonneg_right ht_κ (sq_nonneg _)
        have hnn : 0 ≤ ((|κ3h| / 6) * |t|) * t ^ 2 := by positivity
        nlinarith only [ha, hnn]
      nlinarith only [hκ_sq, htsq_small, htsq_nn]
    have hnorm_p : ‖p‖ ≤ 1 - σ2h * t ^ 2 * (3 / 8) :=
      le_of_sq_le_sq hnorm_p_sq (by linarith only [htsq_small])
    have htri : ‖z‖ ≤ ‖p‖ + ‖z - p‖ := by
      have : z = p + (z - p) := by ring
      conv_lhs => rw [this]
      exact norm_add_le _ _
    have hzp_le : ‖z - p‖ ≤ σ2h * t ^ 2 / 8 := by
      have h1 : ρ₄ / 12 ≤ C₄ := by linarith only [hC₄_eq, hρ₃_pos]
      calc ‖z - p‖ ≤ (ρ₄ / 12) * t ^ 4 := hz_sub_p
        _ = (ρ₄ / 12) * (t ^ 2 * t ^ 2) := by ring
        _ ≤ C₄ * (t ^ 2 * t ^ 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (C₄ * t ^ 2) * t ^ 2 := by ring
        _ ≤ (σ2h / 8) * t ^ 2 := mul_le_mul_of_nonneg_right htsq_C (sq_nonneg _)
        _ = σ2h * t ^ 2 / 8 := by ring
    have hlin : ‖z‖ ≤ 1 - σ2h * t ^ 2 / 4 := by
      calc ‖z‖ ≤ ‖p‖ + ‖z - p‖ := htri
        _ ≤ (1 - σ2h * t ^ 2 * (3 / 8)) + σ2h * t ^ 2 / 8 := add_le_add hnorm_p hzp_le
        _ = 1 - σ2h * t ^ 2 / 4 := by ring
    have hexp := Real.add_one_le_exp (-(σ2h * t ^ 2 / 4))
    linarith only [hlin, hexp]
  exact ⟨hzw, hz_norm, hw_norm⟩

/-- Central-frequency Taylor approximation of the centered tilted characteristic function. -/
lemma stage2_charFun_central_approx (M : GaussianMixtureTruncation ν t₀)
    (ht₀ : 0 < t₀) (P : KmtTiltParams M.ν')
    {h₂ ρ₄ : ℝ} (hh₂_le1 : h₂ ≤ P.h₁) (hh₂_let : h₂ ≤ t₀ / 2)
    (hρ₄_pos : 0 < ρ₄)
    (hρ₄ : ∀ h : ℝ, |h| ≤ P.h₁ → |h| ≤ t₀ / 2 →
      ∫ u, (u - deriv (cgf id M.ν') h) ^ 4 ∂(M.ν'.tilted (h * ·)) ≤ ρ₄) :
    ∃ (δ C₄ : ℝ), 0 < δ ∧ δ ≤ 1 ∧ 0 < C₄ ∧
      ∀ h : ℝ, |h| ≤ h₂ → ∀ t : ℝ, |t| ≤ δ →
        let μh := deriv (cgf id M.ν') h
        let σ2h := iteratedDeriv 2 (cgf id M.ν') h
        let κ3h := ∫ u, (u - μh) ^ 3 ∂(M.ν'.tilted (h * ·))
        let z : ℂ := Complex.exp (-Complex.I * (t : ℂ) * (μh : ℂ)) *
          ∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ∂(M.ν'.tilted (h * ·))
        let w : ℂ := ((Real.exp (-(σ2h * t ^ 2 / 2)) : ℝ) : ℂ) *
          (1 - Complex.I * (((κ3h / 6 : ℝ) : ℂ) * (t : ℂ) ^ 3))
        ‖z - w‖ ≤ C₄ * t ^ 4 ∧
        ‖z‖ ≤ Real.exp (-(σ2h * t ^ 2 / 4)) ∧
        ‖w‖ ≤ Real.exp (-(σ2h * t ^ 2 / 4)) ∧
        (|κ3h| / 6) * |t| ≤ σ2h / 4 := by
  let C₄ : ℝ := ρ₄ / 12 + 2 + P.ρ₃ / 3
  let δ : ℝ := min 1 (min (1 / (8 * P.ρ₃ + 8)) (1 / (16 * (C₄ + 1) + 16)))
  have hC₄_pos : 0 < C₄ := by positivity [P.ρ₃_pos]
  have hδ_pos : 0 < δ := by positivity [P.ρ₃_pos]
  refine ⟨δ, C₄, hδ_pos, min_le_left _ _, hC₄_pos, fun h hh t ht ↦ ?_⟩
  intro μh σ2h κ3h z w
  have hh1 : |h| ≤ P.h₁ := hh.trans hh₂_le1
  have hht : |h| ≤ t₀ / 2 := hh.trans hh₂_let
  have hht0 : |h| ≤ t₀ := hht.trans (by linarith)
  have hmem : h ∈ interior (integrableExpSet id M.ν') := P.mem_interior h hh1
  have hprob : IsProbabilityMeasure (M.ν'.tilted (h * ·)) :=
    isProbabilityMeasure_tilted (kmt_integrable_exp_mul_of_abs_le M.ν'_exp hht0)
  have hσ2_ge : 1 / 2 ≤ σ2h := P.var_ge_half h hh1
  have hσ2_le : σ2h ≤ 2 := P.var_le_two h hh1
  have hκ3_le : |κ3h| ≤ P.ρ₃ := by
    calc |∫ u, (u - μh) ^ 3 ∂(M.ν'.tilted (h * ·))|
        ≤ ∫ u, |(u - μh) ^ 3| ∂(M.ν'.tilted (h * ·)) := abs_integral_le_integral_abs
      _ = ∫ u, |u - μh| ^ 3 ∂(M.ν'.tilted (h * ·)) := by
          refine integral_congr_ae (ae_of_all _ fun u ↦ abs_pow _ 3)
      _ ≤ P.ρ₃ := P.third_moment_le h hh1
  have ht_le1 : |t| ≤ 1 := ht.trans (min_le_left _ _)
  have ht_κ : (|κ3h| / 6) * |t| ≤ σ2h / 4 := by
    have h1 : |t| ≤ 1 / (8 * P.ρ₃ + 8) := ht.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : |κ3h| * |t| ≤ P.ρ₃ * (1 / (8 * P.ρ₃ + 8)) :=
      mul_le_mul hκ3_le h1 (abs_nonneg _) P.ρ₃_pos.le
    have h3 : P.ρ₃ * (1 / (8 * P.ρ₃ + 8)) ≤ 1 / 8 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity [P.ρ₃_pos]) (by norm_num)]
      linarith [P.ρ₃_pos]
    linarith
  have hm1 : Integrable (fun u : ℝ ↦ u - μh) (M.ν'.tilted (h * ·)) :=
    ((memLp_tilted_mul (X := id) hmem 1).integrable le_rfl).sub (integrable_const μh)
  have hm2 : Integrable (fun u : ℝ ↦ (u - μh) ^ 2) (M.ν'.tilted (h * ·)) := by
    have hmp : MemLp (fun u : ℝ ↦ u - μh) 2 (M.ν'.tilted (h * ·)) :=
      (memLp_tilted_mul (X := id) hmem 2).sub (memLp_const μh)
    exact hmp.integrable_sq
  have hm3 : Integrable (fun u : ℝ ↦ (u - μh) ^ 3) (M.ν'.tilted (h * ·)) := by
    have hmp : MemLp (fun u : ℝ ↦ u - μh) 3 (M.ν'.tilted (h * ·)) :=
      (memLp_tilted_mul (X := id) hmem 3).sub (memLp_const μh)
    have h3 := hmp.integrable_norm_rpow (by norm_num) (by norm_num)
    refine h3.mono' (by fun_prop) (ae_of_all _ fun u ↦ ?_)
    simp [Real.norm_eq_abs]
  have hm4 : Integrable (fun u : ℝ ↦ (u - μh) ^ 4) (M.ν'.tilted (h * ·)) := by
    have hmp : MemLp (fun u : ℝ ↦ u - μh) 4 (M.ν'.tilted (h * ·)) :=
      (memLp_tilted_mul (X := id) hmem 4).sub (memLp_const μh)
    have h4 := hmp.integrable_norm_rpow (by norm_num) (by norm_num)
    refine h4.mono' (by fun_prop) (ae_of_all _ fun u ↦ ?_)
    simp [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 from rfl]
  have hint1 : ∫ u, (u - μh) ∂(M.ν'.tilted (h * ·)) = 0 := by
    have hid_int : Integrable (fun u : ℝ ↦ u) (M.ν'.tilted (h * ·)) :=
      (memLp_tilted_mul (X := id) hmem 1).integrable le_rfl
    rw [integral_sub hid_int (integrable_const μh),
      integral_const, probReal_univ, one_smul]
    have hmean_til : ∫ u, u ∂(M.ν'.tilted (h * ·)) = μh := integral_tilted_mul_self (X := id) hmem
    linarith
  have hint2 : ∫ u, (u - μh) ^ 2 ∂(M.ν'.tilted (h * ·)) = σ2h := by
    have hv := variance_tilted_mul (X := id) hmem
    rw [variance_eq_integral (memLp_tilted_mul (X := id) hmem 1).aestronglyMeasurable.aemeasurable,
      integral_tilted_mul_self (X := id) hmem] at hv
    exact hv
  have hz_eq : z = ∫ u, Complex.exp (Complex.I * (t : ℂ) * ((u - μh : ℝ) : ℂ))
      ∂(M.ν'.tilted (h * ·)) := by
    dsimp only [z]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  let p : ℂ := 1 - ((σ2h * t ^ 2 / 2 : ℝ) : ℂ) -
    Complex.I * (((κ3h / 6 : ℝ) : ℂ) * (t : ℂ) ^ 3)
  have hp_eq : p = ∫ u, (1 + Complex.I * (t : ℂ) * ((u - μh : ℝ) : ℂ) -
      (((t : ℂ) * ((u - μh : ℝ) : ℂ)) ^ 2 / 2) -
      Complex.I * ((((t : ℂ) * ((u - μh : ℝ) : ℂ)) ^ 3) / 6)) ∂(M.ν'.tilted (h * ·)) := by
    have hI0 : Integrable (fun _ : ℝ ↦ (1 : ℂ)) (M.ν'.tilted (h * ·)) := integrable_const (1 : ℂ)
    have hI1 : Integrable (fun u : ℝ ↦ Complex.I * (t : ℂ) * ((u - μh : ℝ) : ℂ))
        (M.ν'.tilted (h * ·)) := (hm1.ofReal).const_mul _
    have hI2 : Integrable (fun u : ℝ ↦ ((t : ℂ) * ((u - μh : ℝ) : ℂ)) ^ 2 / 2)
        (M.ν'.tilted (h * ·)) := by
      have heq : (fun u : ℝ ↦ ((t : ℂ) * ((u - μh : ℝ) : ℂ)) ^ 2 / 2) =
          fun u : ℝ ↦ (((t : ℂ) ^ 2 / 2) * (((u - μh) ^ 2 : ℝ) : ℂ)) := by
        ext u; push_cast; ring
      rw [heq]; exact (hm2.ofReal).const_mul _
    have hI3 : Integrable (fun u : ℝ ↦ Complex.I * (((t : ℂ) * ((u - μh : ℝ) : ℂ)) ^ 3 / 6))
        (M.ν'.tilted (h * ·)) := by
      have heq : (fun u : ℝ ↦ Complex.I * (((t : ℂ) * ((u - μh : ℝ) : ℂ)) ^ 3 / 6)) =
          fun u : ℝ ↦ ((Complex.I * (t : ℂ) ^ 3 / 6) * (((u - μh) ^ 3 : ℝ) : ℂ)) := by
        ext u; push_cast; ring
      rw [heq]; exact (hm3.ofReal).const_mul _
    have hI01 : Integrable (fun u : ℝ ↦ 1 + Complex.I * (t : ℂ) * ((u - μh : ℝ) : ℂ))
        (M.ν'.tilted (h * ·)) := hI0.add hI1
    have hI012 : Integrable (fun u : ℝ ↦ 1 + Complex.I * (t : ℂ) * ((u - μh : ℝ) : ℂ) -
        ((t : ℂ) * ((u - μh : ℝ) : ℂ)) ^ 2 / 2) (M.ν'.tilted (h * ·)) := hI01.sub hI2
    rw [integral_sub hI012 hI3, integral_sub hI01 hI2, integral_add hI0 hI1,
      integral_const, probReal_univ, one_smul]
    have h1 : ∫ u, Complex.I * (t : ℂ) * ((u - μh : ℝ) : ℂ) ∂(M.ν'.tilted (h * ·)) = 0 := by
      rw [integral_const_mul]
      simp_rw [← Complex.ofRealCLM_apply]
      rw [Complex.ofRealCLM.integral_comp_comm hm1]
      simp [hint1]
    have h2 : ∫ u, ((t : ℂ) * ((u - μh : ℝ) : ℂ)) ^ 2 / 2 ∂(M.ν'.tilted (h * ·)) =
        ((σ2h * t ^ 2 / 2 : ℝ) : ℂ) := by
      have heq : (fun u : ℝ ↦ ((t : ℂ) * ((u - μh : ℝ) : ℂ)) ^ 2 / 2) =
          fun u : ℝ ↦ (((t : ℂ) ^ 2 / 2) * (((u - μh) ^ 2 : ℝ) : ℂ)) := by
        ext u; push_cast; ring
      rw [heq, integral_const_mul]
      simp_rw [← Complex.ofRealCLM_apply]
      rw [Complex.ofRealCLM.integral_comp_comm hm2]
      simp only [Complex.ofRealCLM_apply, hint2]; push_cast; ring
    have h3 : ∫ u, Complex.I * (((t : ℂ) * ((u - μh : ℝ) : ℂ)) ^ 3 / 6) ∂(M.ν'.tilted (h * ·)) =
        Complex.I * (((κ3h / 6 : ℝ) : ℂ) * (t : ℂ) ^ 3) := by
      have heq : (fun u : ℝ ↦ Complex.I * (((t : ℂ) * ((u - μh : ℝ) : ℂ)) ^ 3 / 6)) =
          fun u : ℝ ↦ ((Complex.I * (t : ℂ) ^ 3 / 6) * (((u - μh) ^ 3 : ℝ) : ℂ)) := by
        ext u; push_cast; ring
      rw [heq, integral_const_mul]
      simp_rw [← Complex.ofRealCLM_apply]
      rw [Complex.ofRealCLM.integral_comp_comm hm3]
      simp only [Complex.ofRealCLM_apply]; dsimp only [κ3h]; push_cast; ring
    rw [h1, h2, h3, add_zero]
  have hz_sub_p : ‖z - p‖ ≤ (ρ₄ / 12) * t ^ 4 := by
    have hIe : Integrable (fun u : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * ((u - μh : ℝ) : ℂ)))
        (M.ν'.tilted (h * ·)) := by
      refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun u ↦ ?_)
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    have hIp : Integrable (fun u : ℝ ↦ 1 + Complex.I * (t : ℂ) * ((u - μh : ℝ) : ℂ) -
        ((t : ℂ) * ((u - μh : ℝ) : ℂ)) ^ 2 / 2 -
        Complex.I * (((t : ℂ) * ((u - μh : ℝ) : ℂ)) ^ 3 / 6)) (M.ν'.tilted (h * ·)) := by
      have hI1 : Integrable (fun u : ℝ ↦ Complex.I * (t : ℂ) * ((u - μh : ℝ) : ℂ))
          (M.ν'.tilted (h * ·)) := (hm1.ofReal).const_mul _
      have hI2 : Integrable (fun u : ℝ ↦ ((t : ℂ) * ((u - μh : ℝ) : ℂ)) ^ 2 / 2)
          (M.ν'.tilted (h * ·)) := by
        have heq : (fun u : ℝ ↦ ((t : ℂ) * ((u - μh : ℝ) : ℂ)) ^ 2 / 2) =
            fun u : ℝ ↦ (((t : ℂ) ^ 2 / 2) * (((u - μh) ^ 2 : ℝ) : ℂ)) := by
          ext u; push_cast; ring
        rw [heq]; exact (hm2.ofReal).const_mul _
      have hI3 : Integrable (fun u : ℝ ↦ Complex.I * (((t : ℂ) * ((u - μh : ℝ) : ℂ)) ^ 3 / 6))
          (M.ν'.tilted (h * ·)) := by
        have heq : (fun u : ℝ ↦ Complex.I * (((t : ℂ) * ((u - μh : ℝ) : ℂ)) ^ 3 / 6)) =
            fun u : ℝ ↦ ((Complex.I * (t : ℂ) ^ 3 / 6) * (((u - μh) ^ 3 : ℝ) : ℂ)) := by
          ext u; push_cast; ring
        rw [heq]; exact (hm3.ofReal).const_mul _
      exact (((integrable_const (1 : ℂ)).add hI1).sub hI2).sub hI3
    rw [hz_eq, hp_eq, ← integral_sub hIe hIp]
    calc ‖∫ u, (Complex.exp (Complex.I * (t : ℂ) * ((u - μh : ℝ) : ℂ)) -
            (1 + Complex.I * (t : ℂ) * ((u - μh : ℝ) : ℂ) -
              ((t : ℂ) * ((u - μh : ℝ) : ℂ)) ^ 2 / 2 -
              Complex.I * (((t : ℂ) * ((u - μh : ℝ) : ℂ)) ^ 3 / 6))) ∂(M.ν'.tilted (h * ·))‖
        ≤ ∫ u, ‖Complex.exp (Complex.I * (t : ℂ) * ((u - μh : ℝ) : ℂ)) -
            (1 + Complex.I * (t : ℂ) * ((u - μh : ℝ) : ℂ) -
              ((t : ℂ) * ((u - μh : ℝ) : ℂ)) ^ 2 / 2 -
              Complex.I * (((t : ℂ) * ((u - μh : ℝ) : ℂ)) ^ 3 / 6))‖ ∂(M.ν'.tilted (h * ·)) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u, (t ^ 4 / 12) * (u - μh) ^ 4 ∂(M.ν'.tilted (h * ·)) := by
          refine integral_mono (hIe.sub hIp).norm (hm4.const_mul _) fun u ↦ ?_
          have hb := norm_cexp_I_mul_sub_taylor4 (t * (u - μh))
          convert hb using 1
          · congr 1
            simp only [Complex.ofReal_mul, mul_assoc]
          · ring
      _ = (t ^ 4 / 12) * ∫ u, (u - μh) ^ 4 ∂(M.ν'.tilted (h * ·)) := integral_const_mul _ _
      _ ≤ (t ^ 4 / 12) * ρ₄ := by
          exact mul_le_mul_of_nonneg_left (hρ₄ h hh1 hht) (by positivity)
      _ = (ρ₄ / 12) * t ^ 4 := by ring
  have ht_le8 : |t| ≤ 1 / 8 :=
    (ht.trans ((min_le_right _ _).trans (min_le_left _ _))).trans
      (by rw [div_le_div_iff₀ (by positivity [P.ρ₃_pos]) (by norm_num)]; linarith [P.ρ₃_pos])
  have ht_C4 : |t| ≤ 1 / (16 * (C₄ + 1) + 16) :=
    ht.trans ((min_le_right _ _).trans (min_le_right _ _))
  have halg := charFun_central_alg P.ρ₃_pos hC₄_pos rfl hσ2_ge hσ2_le hκ3_le
    ht_le1 ht_le8 ht_C4 ht_κ hz_sub_p
  exact ⟨halg.1, halg.2.1, halg.2.2, ht_κ⟩

/-- Uniform exponential-vs-polynomial helper: for `0 ≤ r < 1`, there exists `C > 0` such that
`n * r ^ (n - 1) ≤ C / n ^ 2` for all `n ≥ 1`. -/
lemma exists_nat_mul_pow_le_div_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n : ℝ) * r ^ (n - 1) ≤ C / (n : ℝ) ^ 2 := by
  by_cases hrz : r = 0
  · refine ⟨2, by norm_num, fun n hn ↦ ?_⟩
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp [hrz]
    · have : n - 1 ≠ 0 := by omega
      rw [hrz, zero_pow this, mul_zero]; positivity
  have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hrz)
  set α : ℝ := -Real.log r
  have hα : 0 < α := by dsimp only [α]; linarith [Real.log_neg hrpos hr1]
  refine ⟨(Nat.factorial 3 : ℝ) / (r * α ^ 3), by positivity, fun n hn ↦ ?_⟩
  have hr_eq : r ^ (n - 1) = Real.exp (-α * (n : ℝ)) / r := by
    have h1 : Real.exp (-α * (n : ℝ)) = r ^ n := by
      dsimp only [α]
      rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hrpos]
    rw [h1]
    have hpow : r ^ n = r ^ (n - 1) * r := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [hpow, mul_div_cancel_right₀ _ hrpos.ne']
  rw [hr_eq]
  have hexp := Real.pow_div_factorial_le_exp (α * (n : ℝ)) (by positivity) 3
  have hbound : Real.exp (-α * (n : ℝ)) ≤ (Nat.factorial 3 : ℝ) / (α * (n : ℝ)) ^ 3 := by
    rw [show -α * (n : ℝ) = -(α * (n : ℝ)) by ring, Real.exp_neg,
      le_div_iff₀ (pow_pos (mul_pos hα (Nat.cast_pos.mpr (by omega))) 3)]
    have h1 : (α * (n : ℝ)) ^ 3 / (Nat.factorial 3 : ℝ) * Real.exp (-(α * (n : ℝ))) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv]
      exact (div_le_one (Real.exp_pos _)).mpr hexp
    have h2 : (α * (n : ℝ)) ^ 3 * Real.exp (-(α * (n : ℝ))) ≤ (Nat.factorial 3 : ℝ) := by
      have hfac : (0 : ℝ) < (Nat.factorial 3 : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 3)
      calc (α * (n : ℝ)) ^ 3 * Real.exp (-(α * (n : ℝ)))
          = ((α * (n : ℝ)) ^ 3 / (Nat.factorial 3 : ℝ) * Real.exp (-(α * (n : ℝ)))) *
              (Nat.factorial 3 : ℝ) := by field_simp [hfac.ne']
        _ ≤ 1 * (Nat.factorial 3 : ℝ) := mul_le_mul_of_nonneg_right h1 hfac.le
        _ = (Nat.factorial 3 : ℝ) := one_mul _
    rw [mul_comm]
    simpa [Real.exp_neg] using h2
  calc (n : ℝ) * (Real.exp (-α * (n : ℝ)) / r)
      ≤ (n : ℝ) * (((Nat.factorial 3 : ℝ) / (α * (n : ℝ)) ^ 3) / r) := by gcongr
    _ = ((Nat.factorial 3 : ℝ) / (r * α ^ 3)) / (n : ℝ) ^ 2 := by
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn0, hrpos.ne', hα.ne']


end LocalCLTHelpers

end ProbabilityTheory
