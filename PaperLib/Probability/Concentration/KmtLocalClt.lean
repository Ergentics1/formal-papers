module

public import PaperLib.Probability.Concentration.KmtFourierBounds

/-!
# Uniform Cramér Local CLT and Chernoff Density Bound

Establishes the uniform Cramér local CLT and global Chernoff upper bound for the Stage 2 smooth
density `smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n` on a symmetric tilting window
`[-h₂, h₂]`, without complex logarithms.
-/

open MeasureTheory ProbabilityTheory PaperLib.Probability Set Filter Real
open scoped ENNReal NNReal BigOperators

@[expose] public section

namespace ProbabilityTheory

open PaperLib.Probability (GaussianMixtureTruncation)

section LocalCLTMain

variable {ν : Measure ℝ} {t₀ : ℝ}

private lemma integrable_indicator_Icc_const (δ c : ℝ) :
    Integrable ((Set.Icc (-δ) δ).indicator (fun _ : ℝ ↦ c)) volume :=
  (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc

private lemma norm_charFun_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    ‖∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ∂μ‖ ≤ 1 := by
  calc ‖∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ∂μ‖
      ≤ ∫ u, ‖Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))‖ ∂μ := norm_integral_le_integral_norm _
    _ = 1 := by
        have h1 : (fun u : ℝ ↦ ‖Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))‖) =
            fun _ ↦ (1 : ℝ) := by
          ext u; rw [Complex.norm_exp]; simp [Complex.mul_re]
        rw [h1, integral_const, probReal_univ, one_smul]

private lemma abs_cube_le_one_add_pow_four (t : ℝ) : |t| ^ 3 ≤ 1 + t ^ 4 := by
  rcases le_or_gt |t| 1 with hle | hgt
  · have h3 : |t| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg t) hle
    have h4 : 0 ≤ t ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; exact sq_nonneg _
    linarith only [h3, h4]
  · have h4 : t ^ 4 = |t| ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
    rw [h4]
    have hle4 : |t| ^ 3 ≤ |t| ^ 4 := by
      calc |t| ^ 3 = |t| ^ 3 * 1 := (mul_one _).symm
        _ ≤ |t| ^ 3 * |t| := mul_le_mul_of_nonneg_left hgt.le (pow_nonneg (abs_nonneg _) _)
        _ = |t| ^ 4 := by ring
    linarith only [hle4]

private lemma stage2_chernoff_single
    (M : GaussianMixtureTruncation ν t₀)
    (P : KmtTiltParams M.ν')
    {h₂ δ C₄ Cq Chalf : ℝ}
    (hh₂_le1 : h₂ ≤ P.h₁) (hh₂_let : h₂ ≤ t₀ / 2)
    (hδ_pos : 0 < δ) (hCq_pos : 0 < Cq) (hChalf_pos : 0 < Chalf)
    (hp_win : ∀ h : ℝ, |h| ≤ h₂ →
      1 / 2 ≤ tiltedMixtureGaussianWeight M.pS M.pB M.μS M.vSNN M.νB h ∧
        tiltedMixtureTailWeight M.pS M.pB M.μS M.vSNN M.νB h ≤ 1 / 2)
    (hcentral : ∀ h : ℝ, |h| ≤ h₂ → ∀ t : ℝ, |t| ≤ δ →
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
      (|κ3h| / 6) * |t| ≤ σ2h / 4)
    (hCq : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * (max (1 / 2) (1 - (1 / 2) * (1 - Real.exp (-(M.vS / 2) * δ ^ 2)))) ^ (n - 1) ≤
        Cq / (n : ℝ) ^ 2)
    (hChalf : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * (1 / 2 : ℝ) ^ (n - 1) ≤ Chalf / (n : ℝ) ^ 2)
    {n : ℕ} (hn : 2 ≤ n) {h : ℝ} (hh : |h| ≤ h₂) (x : ℝ) :
    let B_outer : ℝ := Cq * Real.sqrt (Real.pi / (M.vS / 2))
    let B_pB : ℝ := 2 * δ * Chalf
    let Cup : ℝ := (2 * Real.pi)⁻¹ * (Real.sqrt (Real.pi * 8) + B_pB + B_outer) + 1
    smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n x ≤
      (Cup / Real.sqrt (n : ℝ)) * Real.exp (-(h * x - (n : ℝ) * cgf id M.ν' h)) := by
  intro B_outer B_pB Cup
  set q : ℝ := max (1 / 2) (1 - (1 / 2) * (1 - Real.exp (-(M.vS / 2) * δ ^ 2)))
  have hq_nn : 0 ≤ q := le_trans (by norm_num) (le_max_left _ _)
  have hh1 : |h| ≤ P.h₁ := hh.trans hh₂_le1
  have hht : |h| ≤ t₀ / 2 := hh.trans hh₂_let
  have hht0 : |h| ≤ t₀ := hht.trans (by linarith [abs_nonneg h])
  have hσ2_ge : 1 / 2 ≤ iteratedDeriv 2 (cgf id M.ν') h := P.var_ge_half h hh1
  have hwin := hp_win h hh
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let g : ℝ → ℂ := fun t ↦ Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) *
    ((∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ∂(M.ν'.tilted (h * ·))) ^ n -
      ((tiltedMixtureTailWeight M.pS M.pB M.μS M.vSNN M.νB h : ℂ) *
        ∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ∂(M.νB.tilted (h * ·))) ^ n)
  have hν'_eq : M.ν' = gaussianMixtureLaw M.pS M.pB M.μS M.vSNN M.νB := by
    rw [M.ν'_eq, M.gS_eq]; rfl
  have hfourier :
      ((Real.exp (h * x - (n : ℝ) * cgf id M.ν' h) *
          smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n x : ℝ) : ℂ) =
        (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, g t := by
    dsimp only [g]
    rw [hν'_eq]
    exact smoothMixtureSumDensity_tilted_fourier M.hpS_pos M.hpB_pos.le M.μS
      (vS := M.vSNN) M.vSNN_pos (by omega : 1 ≤ n)
      (kmt_integrable_exp_mul_of_abs_le M.hνB_exp hht0) x
  have hnorm_LHS :
      Real.exp (h * x - (n : ℝ) * cgf id M.ν' h) *
        smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n x =
      ‖((Real.exp (h * x - (n : ℝ) * cgf id M.ν' h) *
        smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n x : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg (Real.exp_pos _).le
        (smoothMixtureSumDensity_nonneg M.hpS_pos.le M.hpB_pos.le M.μS M.vSNN M.νB n x))]
  have hnorm_g : ∀ t : ℝ, ‖g t‖ ≤
      Real.exp (-((n : ℝ) / 8) * t ^ 2) +
      (Set.Icc (-δ) δ).indicator (fun _ ↦ (1 / 2 : ℝ) ^ n) t +
      (n : ℝ) * q ^ (n - 1) * Real.exp (-(M.vS / 2) * t ^ 2) := by
    intro t
    have he1 : ‖Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    dsimp only [g]; rw [norm_mul, he1, one_mul]
    by_cases ht : |t| ≤ δ
    · have hcent := hcentral h hh t ht
      have hνb_prob : IsProbabilityMeasure (M.νB.tilted (h * ·)) :=
        isProbabilityMeasure_tilted (kmt_integrable_exp_mul_of_abs_le M.hνB_exp hht0)
      have hφ_norm : ‖∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ∂(M.ν'.tilted (h * ·))‖ ≤
          Real.exp (-(iteratedDeriv 2 (cgf id M.ν') h * t ^ 2 / 4)) := by
        have hz_eq : ‖Complex.exp (-Complex.I * (t : ℂ) * ((deriv (cgf id M.ν') h : ℝ) : ℂ)) *
            ∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ∂(M.ν'.tilted (h * ·))‖ =
            ‖∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ∂(M.ν'.tilted (h * ·))‖ := by
          rw [norm_mul, Complex.norm_exp]; simp [Complex.mul_re]
        rw [← hz_eq]; exact hcent.2.1
      have hpow1 : ‖(∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))
          ∂(M.ν'.tilted (h * ·))) ^ n‖ ≤ Real.exp (-((n : ℝ) / 8) * t ^ 2) := by
        rw [norm_pow]
        calc ‖∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ∂(M.ν'.tilted (h * ·))‖ ^ n
            ≤ (Real.exp (-(iteratedDeriv 2 (cgf id M.ν') h * t ^ 2 / 4))) ^ n :=
              pow_le_pow_left₀ (norm_nonneg _) hφ_norm n
          _ = Real.exp (-((n : ℝ) * iteratedDeriv 2 (cgf id M.ν') h / 4) * t ^ 2) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (-((n : ℝ) / 8) * t ^ 2) :=
              Real.exp_le_exp.mpr
                (by nlinarith only [hσ2_ge, mul_nonneg hn_pos.le (sq_nonneg t)])
      have hpow2 : ‖((tiltedMixtureTailWeight M.pS M.pB M.μS M.vSNN M.νB h : ℂ) *
          ∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ∂(M.νB.tilted (h * ·))) ^ n‖ ≤
          (1 / 2 : ℝ) ^ n := by
        have hpB_pos := tiltedMixtureTailWeight_pos M.hpS_pos M.hpB_pos M.μS M.vSNN
          (kmt_integrable_exp_mul_of_abs_le M.hνB_exp hht0)
        rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpB_pos.le]
        have hnb := norm_charFun_le_one (M.νB.tilted (h * ·)) t
        refine pow_le_pow_left₀ (mul_nonneg hpB_pos.le (norm_nonneg _)) ?_ n
        calc tiltedMixtureTailWeight M.pS M.pB M.μS M.vSNN M.νB h *
              ‖∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ∂(M.νB.tilted (h * ·))‖
            ≤ tiltedMixtureTailWeight M.pS M.pB M.μS M.vSNN M.νB h * 1 :=
              mul_le_mul_of_nonneg_left hnb hpB_pos.le
          _ ≤ 1 / 2 := by linarith only [hwin.2]
      rw [Set.indicator_of_mem (abs_le.mp ht)]
      have hnn3 : 0 ≤ (n : ℝ) * q ^ (n - 1) * Real.exp (-(M.vS / 2) * t ^ 2) := by positivity
      exact (norm_sub_le _ _).trans (by linarith only [hpow1, hpow2, hnn3])
    · have hgt : δ < |t| := lt_of_not_ge ht
      have hout := stage2_charFun_outer_bound M hht0 hδ_pos hwin.1 hwin.2 hgt n
      have hnn1 : 0 ≤ Real.exp (-((n : ℝ) / 8) * t ^ 2) := (Real.exp_pos _).le
      have hnn2 : 0 ≤ (Set.Icc (-δ) δ).indicator (fun _ ↦ (1 / 2 : ℝ) ^ n) t :=
        Set.indicator_nonneg (fun _ _ ↦ by positivity) t
      linarith only [hout, hnn1, hnn2]
  have hI1 : Integrable (fun t : ℝ ↦ Real.exp (-((n : ℝ) / 8) * t ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by positivity)
  have hI2 : Integrable (fun t : ℝ ↦
      (Set.Icc (-δ) δ).indicator (fun _ ↦ (1 / 2 : ℝ) ^ n) t) volume :=
    integrable_indicator_Icc_const δ ((1 / 2 : ℝ) ^ n)
  have hI3 : Integrable (fun t : ℝ ↦
      (n : ℝ) * q ^ (n - 1) * Real.exp (-(M.vS / 2) * t ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by linarith [M.hvS_pos])).const_mul _
  have hI12 : Integrable (fun t : ℝ ↦ Real.exp (-((n : ℝ) / 8) * t ^ 2) +
      (Set.Icc (-δ) δ).indicator (fun _ ↦ (1 / 2 : ℝ) ^ n) t) volume := hI1.add hI2
  have hdom_int : Integrable (fun t : ℝ ↦ Real.exp (-((n : ℝ) / 8) * t ^ 2) +
      (Set.Icc (-δ) δ).indicator (fun _ ↦ (1 / 2 : ℝ) ^ n) t +
      (n : ℝ) * q ^ (n - 1) * Real.exp (-(M.vS / 2) * t ^ 2)) volume := hI12.add hI3
  have hg_cont : Continuous g := by
    have hνp_prob : IsProbabilityMeasure (M.ν'.tilted (h * ·)) :=
      isProbabilityMeasure_tilted (kmt_integrable_exp_mul_of_abs_le M.ν'_exp hht0)
    have hνb_prob : IsProbabilityMeasure (M.νB.tilted (h * ·)) :=
      isProbabilityMeasure_tilted (kmt_integrable_exp_mul_of_abs_le M.hνB_exp hht0)
    have hc1 := continuous_integral_cexp_I_mul (M.ν'.tilted (h * ·))
    have hc2 := continuous_integral_cexp_I_mul (M.νB.tilted (h * ·))
    dsimp only [g]
    exact (by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ))).mul
      ((hc1.pow n).sub ((continuous_const.mul hc2).pow n))
  have hg_int : Integrable g volume :=
    hdom_int.mono' hg_cont.aestronglyMeasurable (ae_of_all _ hnorm_g)
  have hsq_ge : Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hsq : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith only [hn1]⟩
    nlinarith only [hn1, hsq]
  have hbound_int : ‖∫ t : ℝ, g t‖ ≤
      (Real.sqrt (Real.pi * 8) + B_pB + B_outer) / Real.sqrt (n : ℝ) := by
    have h1 : ‖∫ t : ℝ, g t‖ ≤ ∫ t : ℝ, ‖g t‖ := norm_integral_le_integral_norm _
    have h2 : ∫ t : ℝ, ‖g t‖ ≤
        (∫ t : ℝ, Real.exp (-((n : ℝ) / 8) * t ^ 2)) +
        (∫ t : ℝ, (Set.Icc (-δ) δ).indicator (fun _ ↦ (1 / 2 : ℝ) ^ n) t) +
        (∫ t : ℝ, (n : ℝ) * q ^ (n - 1) * Real.exp (-(M.vS / 2) * t ^ 2)) := by
      calc ∫ t : ℝ, ‖g t‖
          ≤ ∫ t : ℝ, (Real.exp (-((n : ℝ) / 8) * t ^ 2) +
              (Set.Icc (-δ) δ).indicator (fun _ ↦ (1 / 2 : ℝ) ^ n) t +
              (n : ℝ) * q ^ (n - 1) * Real.exp (-(M.vS / 2) * t ^ 2)) :=
            integral_mono hg_int.norm hdom_int hnorm_g
        _ = _ := by rw [integral_add hI12 hI3, integral_add hI1 hI2]
    have hterm1 : ∫ t : ℝ, Real.exp (-((n : ℝ) / 8) * t ^ 2) =
        Real.sqrt (Real.pi * 8) / Real.sqrt (n : ℝ) := by
      rw [integral_gaussian ((n : ℝ) / 8),
        show Real.pi / ((n : ℝ) / 8) = Real.pi * 8 / (n : ℝ) by ring,
        Real.sqrt_div (by positivity)]
    have hterm2 : ∫ t : ℝ, (Set.Icc (-δ) δ).indicator (fun _ ↦ (1 / 2 : ℝ) ^ n) t ≤
        B_pB / Real.sqrt (n : ℝ) := by
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
        Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith only [hδ_pos])]
      have hlen : δ - -δ = 2 * δ := by ring
      rw [hlen]
      have hhalf := hChalf n (by omega)
      have h12 : (1 / 2 : ℝ) ^ n ≤ (n : ℝ) * (1 / 2 : ℝ) ^ (n - 1) := by
        have hpow : (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
        rw [hpow]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have hnn : 0 ≤ (1 / 2 : ℝ) ^ (n - 1) := pow_nonneg (by norm_num) _
        nlinarith only [hn1, hnn]
      have hdiv : Chalf / (n : ℝ) ^ 2 ≤ Chalf / Real.sqrt (n : ℝ) :=
        div_le_div_of_nonneg_left hChalf_pos.le (Real.sqrt_pos.mpr hn_pos) hsq_ge
      dsimp only [B_pB]
      calc 2 * δ * (1 / 2 : ℝ) ^ n ≤ 2 * δ * (Chalf / (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (h12.trans hhalf) (by positivity)
        _ ≤ 2 * δ * (Chalf / Real.sqrt (n : ℝ)) := mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = 2 * δ * Chalf / Real.sqrt (n : ℝ) := by ring
    have hterm3 : ∫ t : ℝ, (n : ℝ) * q ^ (n - 1) * Real.exp (-(M.vS / 2) * t ^ 2) ≤
        B_outer / Real.sqrt (n : ℝ) := by
      rw [integral_const_mul, integral_gaussian (M.vS / 2)]
      have hqn := hCq n (by omega)
      have hdiv : Cq / (n : ℝ) ^ 2 ≤ Cq / Real.sqrt (n : ℝ) :=
        div_le_div_of_nonneg_left hCq_pos.le (Real.sqrt_pos.mpr hn_pos) hsq_ge
      dsimp only [B_outer]
      calc (n : ℝ) * q ^ (n - 1) * Real.sqrt (Real.pi / (M.vS / 2))
          ≤ (Cq / Real.sqrt (n : ℝ)) * Real.sqrt (Real.pi / (M.vS / 2)) :=
            mul_le_mul_of_nonneg_right (hqn.trans hdiv) (Real.sqrt_nonneg _)
        _ = Cq * Real.sqrt (Real.pi / (M.vS / 2)) / Real.sqrt (n : ℝ) := by ring
    have hadd_div : (Real.sqrt (Real.pi * 8) + B_pB + B_outer) / Real.sqrt (n : ℝ) =
        Real.sqrt (Real.pi * 8) / Real.sqrt (n : ℝ) + B_pB / Real.sqrt (n : ℝ) +
        B_outer / Real.sqrt (n : ℝ) := by ring
    linarith only [h1, h2, hterm1, hterm2, hterm3, hadd_div]
  have hmain :
      Real.exp (h * x - (n : ℝ) * cgf id M.ν' h) *
        smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n x ≤
      Cup / Real.sqrt (n : ℝ) := by
    rw [hnorm_LHS, hfourier, norm_mul, norm_inv, show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]]
    calc (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, g t‖
        ≤ (2 * Real.pi)⁻¹ * ((Real.sqrt (Real.pi * 8) + B_pB + B_outer) / Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hbound_int (by positivity)
      _ = ((2 * Real.pi)⁻¹ * (Real.sqrt (Real.pi * 8) + B_pB + B_outer)) / Real.sqrt (n : ℝ) := by
          ring
      _ ≤ Cup / Real.sqrt (n : ℝ) := by
          dsimp only [Cup]
          exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  have hexp_inv : smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n x =
      Real.exp (-(h * x - (n : ℝ) * cgf id M.ν' h)) *
        (Real.exp (h * x - (n : ℝ) * cgf id M.ν' h) *
          smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n x) := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [hexp_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right hmain (Real.exp_pos _).le

private lemma stage2_clt_main_integral {n : ℕ} (hn : 2 ≤ n) {σ2h κ3h : ℝ} (hσ2_pos : 0 < σ2h) :
    let m : ℝ → ℂ := fun t ↦
      ((Real.exp (-((n : ℝ) * σ2h * t ^ 2 / 2)) : ℝ) : ℂ) *
        (1 - Complex.I * (((n : ℝ) * (κ3h / 6) : ℝ) : ℂ) * (t : ℂ) ^ 3)
    Integrable m volume ∧
      ∫ t : ℝ, m t = ((Real.sqrt (2 * Real.pi / ((n : ℝ) * σ2h)) : ℝ) : ℂ) := by
  intro m
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_split : m = fun t : ℝ ↦
      (((Real.exp (-((n : ℝ) * σ2h * t ^ 2 / 2)) : ℝ) : ℂ) +
      (-(Complex.I * (((n : ℝ) * (κ3h / 6) : ℝ) : ℂ)) *
        (((t ^ 3 * Real.exp (-((n : ℝ) * σ2h * t ^ 2 / 2)) : ℝ) : ℂ)))) := by
    ext t; dsimp only [m]; push_cast; ring
  have hint_m1 : Integrable (fun t : ℝ ↦ Real.exp (-((n : ℝ) * σ2h * t ^ 2 / 2))) volume := by
    simpa [show ∀ t : ℝ, -((n : ℝ) * σ2h * t ^ 2 / 2) = -((n : ℝ) * σ2h / 2) * t ^ 2 by
      intro t; ring] using integrable_exp_neg_mul_sq (b := (n : ℝ) * σ2h / 2) (by positivity)
  have hint_m2 : Integrable (fun t : ℝ ↦
      t ^ 3 * Real.exp (-((n : ℝ) * σ2h * t ^ 2 / 2))) volume := by
    have hdom : Integrable (fun t : ℝ ↦
        (1 + t ^ 4) * Real.exp (-((n : ℝ) * σ2h / 2) * t ^ 2)) volume := by
      have he4 :=
        integrable_even_pow_mul_exp_neg_mul_sq (a := (n : ℝ) * σ2h / 2) (by positivity) 2
      have he0 := integrable_exp_neg_mul_sq (b := (n : ℝ) * σ2h / 2) (by positivity)
      have heq : (fun t : ℝ ↦ (1 + t ^ 4) * Real.exp (-((n : ℝ) * σ2h / 2) * t ^ 2)) =
          fun t : ℝ ↦ Real.exp (-((n : ℝ) * σ2h / 2) * t ^ 2) +
            t ^ (2 * 2) * Real.exp (-((n : ℝ) * σ2h / 2) * t ^ 2) := by
        ext t; ring
      rw [heq]; exact he0.add he4
    refine hdom.mono' (by fun_prop) (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      show -((n : ℝ) * σ2h * t ^ 2 / 2) = -((n : ℝ) * σ2h / 2) * t ^ 2 by ring, abs_pow]
    exact mul_le_mul_of_nonneg_right (abs_cube_le_one_add_pow_four t) (Real.exp_pos _).le
  have hodd : ∫ t : ℝ, t ^ 3 * Real.exp (-((n : ℝ) * σ2h * t ^ 2 / 2)) = 0 := by
    have hcomp := integral_neg_eq_self
      (fun t : ℝ ↦ t ^ 3 * Real.exp (-((n : ℝ) * σ2h * t ^ 2 / 2))) (volume : Measure ℝ)
    have hneg : (fun t : ℝ ↦ (-t) ^ 3 * Real.exp (-((n : ℝ) * σ2h * (-t) ^ 2 / 2))) =
        fun t : ℝ ↦ -(t ^ 3 * Real.exp (-((n : ℝ) * σ2h * t ^ 2 / 2))) := by
      ext t; ring_nf
    rw [hneg, integral_neg] at hcomp
    linarith only [hcomp]
  refine ⟨by rw [hm_split]; exact hint_m1.ofReal.add (hint_m2.ofReal.const_mul _), ?_⟩
  rw [hm_split, integral_add hint_m1.ofReal (hint_m2.ofReal.const_mul _), integral_const_mul]
  simp_rw [← Complex.ofRealCLM_apply]
  rw [Complex.ofRealCLM.integral_comp_comm hint_m1, Complex.ofRealCLM.integral_comp_comm hint_m2]
  simp only [Complex.ofRealCLM_apply]
  rw [hodd, Complex.ofReal_zero, mul_zero, add_zero]
  congr 1
  have heq : (fun t : ℝ ↦ Real.exp (-((n : ℝ) * σ2h * t ^ 2 / 2))) =
      fun t : ℝ ↦ Real.exp (-((n : ℝ) * σ2h / 2) * t ^ 2) := by
    ext t; congr 1; ring
  rw [heq, integral_gaussian ((n : ℝ) * σ2h / 2)]
  congr 1; field_simp

private lemma stage2_clt_pointwise_diff
    (M : GaussianMixtureTruncation ν t₀) (P : KmtTiltParams M.ν')
    {h₂ δ C₄ : ℝ} (hh₂_le1 : h₂ ≤ P.h₁) (hh₂_let : h₂ ≤ t₀ / 2)
    (hδ_pos : 0 < δ)
    (hp_win : ∀ h : ℝ, |h| ≤ h₂ →
      1 / 2 ≤ tiltedMixtureGaussianWeight M.pS M.pB M.μS M.vSNN M.νB h ∧
        tiltedMixtureTailWeight M.pS M.pB M.μS M.vSNN M.νB h ≤ 1 / 2)
    (hcentral : ∀ h : ℝ, |h| ≤ h₂ → ∀ t : ℝ, |t| ≤ δ →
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
      (|κ3h| / 6) * |t| ≤ σ2h / 4)
    {n : ℕ} (hn : 2 ≤ n) {h : ℝ} (hh : |h| ≤ h₂) (t : ℝ) :
    let μh := deriv (cgf id M.ν') h
    let σ2h := iteratedDeriv 2 (cgf id M.ν') h
    let κ3h := ∫ u, (u - μh) ^ 3 ∂(M.ν'.tilted (h * ·))
    let q : ℝ := max (1 / 2) (1 - (1 / 2) * (1 - Real.exp (-(M.vS / 2) * δ ^ 2)))
    let rTail : ℝ := Real.exp (-(δ ^ 2 / 8))
    let g : ℝ → ℂ := fun u ↦ Complex.exp (-Complex.I * (u : ℂ) * (((n : ℝ) * μh : ℝ) : ℂ)) *
      ((∫ v, Complex.exp (Complex.I * (u : ℂ) * (v : ℂ)) ∂(M.ν'.tilted (h * ·))) ^ n -
        ((tiltedMixtureTailWeight M.pS M.pB M.μS M.vSNN M.νB h : ℂ) *
          ∫ v, Complex.exp (Complex.I * (u : ℂ) * (v : ℂ)) ∂(M.νB.tilted (h * ·))) ^ n)
    let m : ℝ → ℂ := fun u ↦
      ((Real.exp (-((n : ℝ) * σ2h * u ^ 2 / 2)) : ℝ) : ℂ) *
        (1 - Complex.I * (((n : ℝ) * (κ3h / 6) : ℝ) : ℂ) * (u : ℂ) ^ 3)
    ‖g t - m t‖ ≤
      (n : ℝ) * C₄ * t ^ 4 * Real.exp (-(((n : ℝ) - 1) / 8) * t ^ 2) +
      ((n : ℝ) * (P.ρ₃ / 6)) ^ 2 * t ^ 6 * Real.exp (-((n : ℝ) / 8) * t ^ 2) +
      (Set.Icc (-δ) δ).indicator (fun _ ↦ (1 / 2 : ℝ) ^ n) t +
      (n : ℝ) * q ^ (n - 1) * Real.exp (-(M.vS / 2) * t ^ 2) +
      rTail ^ n * (Real.exp (-((n : ℝ) / 8) * t ^ 2) +
        (n : ℝ) * (P.ρ₃ / 6) * |t| ^ 3 * Real.exp (-((n : ℝ) / 8) * t ^ 2)) := by
  intro μh σ2h κ3h q rTail g m
  have hh1 : |h| ≤ P.h₁ := hh.trans hh₂_le1
  have hht : |h| ≤ t₀ / 2 := hh.trans hh₂_let
  have hht0 : |h| ≤ t₀ := hht.trans (by linarith [abs_nonneg h])
  have hσ2_ge : 1 / 2 ≤ σ2h := P.var_ge_half h hh1
  have hwin := hp_win h hh
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hκ3_le : |κ3h| ≤ P.ρ₃ := by
    calc |∫ u, (u - μh) ^ 3 ∂(M.ν'.tilted (h * ·))|
        ≤ ∫ u, |(u - μh) ^ 3| ∂(M.ν'.tilted (h * ·)) := abs_integral_le_integral_abs
      _ = ∫ u, |u - μh| ^ 3 ∂(M.ν'.tilted (h * ·)) :=
          integral_congr_ae (ae_of_all _ fun u ↦ abs_pow _ 3)
      _ ≤ P.ρ₃ := P.third_moment_le h hh1
  have hq_nn : 0 ≤ q := le_trans (by norm_num) (le_max_left _ _)
  have hC₄_nn : 0 ≤ C₄ := by
    have h0 := (hcentral h hh 0 (by simpa using hδ_pos.le)).1
    have := norm_nonneg (Complex.exp (-Complex.I * (0 : ℂ) * (μh : ℂ)) *
      ∫ u, Complex.exp (Complex.I * (0 : ℂ) * (u : ℂ)) ∂(M.ν'.tilted (h * ·)) -
      ((Real.exp (-(σ2h * 0 ^ 2 / 2)) : ℝ) : ℂ) *
        (1 - Complex.I * (((κ3h / 6 : ℝ) : ℂ) * (0 : ℂ) ^ 3)))
    have ht0 := hcentral h hh δ (by rw [abs_of_pos hδ_pos])
    have hpos4 : 0 < δ ^ 4 := pow_pos hδ_pos 4
    have hnn : 0 ≤ C₄ * δ ^ 4 := (norm_nonneg _).trans ht0.1
    exact nonneg_of_mul_nonneg_left hnn hpos4
  by_cases ht : |t| ≤ δ
  · have hcent := hcentral h hh t ht
    set z : ℂ := Complex.exp (-Complex.I * (t : ℂ) * (μh : ℂ)) *
      ∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ∂(M.ν'.tilted (h * ·))
    set w : ℂ := ((Real.exp (-(σ2h * t ^ 2 / 2)) : ℝ) : ℂ) *
      (1 - Complex.I * (((κ3h / 6 : ℝ) : ℂ) * (t : ℂ) ^ 3))
    have hzn : Complex.exp (-Complex.I * (t : ℂ) * (((n : ℝ) * μh : ℝ) : ℂ)) *
        (∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ∂(M.ν'.tilted (h * ·))) ^ n =
        z ^ n := by
      dsimp only [z]
      rw [mul_pow, ← Complex.exp_nat_mul]
      congr 2; push_cast; ring
    have hgt_eq : g t = z ^ n -
        Complex.exp (-Complex.I * (t : ℂ) * (((n : ℝ) * μh : ℝ) : ℂ)) *
        ((tiltedMixtureTailWeight M.pS M.pB M.μS M.vSNN M.νB h : ℂ) *
          ∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ∂(M.νB.tilted (h * ·))) ^ n := by
      dsimp only [g]; rw [mul_sub, hzn]
    have h1 : ‖z ^ n - w ^ n‖ ≤
        (n : ℝ) * C₄ * t ^ 4 * Real.exp (-(((n : ℝ) - 1) / 8) * t ^ 2) := by
      have hr := PaperLib.Probability.Concentration.norm_pow_sub_pow_le
        (Real.exp_pos _).le hcent.2.1 hcent.2.2.1 n
      calc ‖z ^ n - w ^ n‖
          ≤ (n : ℝ) * (Real.exp (-(σ2h * t ^ 2 / 4))) ^ (n - 1) * (C₄ * t ^ 4) :=
            hr.trans (mul_le_mul_of_nonneg_left hcent.1 (by positivity))
        _ = (n : ℝ) * C₄ * t ^ 4 *
              Real.exp (-(((n - 1 : ℕ) : ℝ) * σ2h / 4) * t ^ 2) := by
            rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ (n : ℝ) * C₄ * t ^ 4 * Real.exp (-(((n : ℝ) - 1) / 8) * t ^ 2) := by
            have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
            rw [hcast]
            have hnn_lhs : 0 ≤ (n : ℝ) * C₄ * t ^ 4 := by
              have : 0 ≤ t ^ 4 := by
                rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; exact sq_nonneg _
              positivity
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hnn_lhs
            have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
              have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
              linarith only [this]
            nlinarith only [hσ2_ge, mul_nonneg hn1 (sq_nonneg t)]
    have h2 : ‖w ^ n - m t‖ ≤
        ((n : ℝ) * (P.ρ₃ / 6)) ^ 2 * t ^ 6 * Real.exp (-((n : ℝ) / 8) * t ^ 2) := by
      set ζ : ℂ := -Complex.I * (((κ3h / 6 : ℝ) : ℂ) * (t : ℂ) ^ 3)
      have hwn : w ^ n = ((Real.exp (-((n : ℝ) * σ2h * t ^ 2 / 2)) : ℝ) : ℂ) * (1 + ζ) ^ n := by
        dsimp only [w, ζ]
        rw [mul_pow, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
        congr 1
        · congr 2; ring
        · congr 1; ring
      have hmt : m t = ((Real.exp (-((n : ℝ) * σ2h * t ^ 2 / 2)) : ℝ) : ℂ) *
          (1 + (n : ℂ) * ζ) := by
        dsimp only [m, ζ]; push_cast; ring
      rw [hwn, hmt, ← mul_sub, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have hζ_norm : ‖ζ‖ = (|κ3h| / 6) * |t| ^ 3 := by
        dsimp only [ζ]
        rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_mul, norm_pow,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      have hnζ_le : (n : ℝ) * ‖ζ‖ ≤ (n : ℝ) * σ2h * t ^ 2 / 4 := by
        rw [hζ_norm]
        have htsq : |t| ^ 2 = t ^ 2 := sq_abs t
        calc (n : ℝ) * ((|κ3h| / 6) * |t| ^ 3)
            = (n : ℝ) * ((|κ3h| / 6) * |t|) * |t| ^ 2 := by ring
          _ ≤ (n : ℝ) * (σ2h / 4) * |t| ^ 2 := by gcongr; exact hcent.2.2.2
          _ = (n : ℝ) * σ2h * t ^ 2 / 4 := by rw [htsq]; ring
      have hbin := norm_one_add_pow_sub_linear_le ζ n
      calc Real.exp (-((n : ℝ) * σ2h * t ^ 2 / 2)) * ‖(1 + ζ) ^ n - (1 + (n : ℂ) * ζ)‖
          ≤ Real.exp (-((n : ℝ) * σ2h * t ^ 2 / 2)) *
              (((n : ℝ) * ‖ζ‖) ^ 2 * Real.exp ((n : ℝ) * ‖ζ‖)) :=
            mul_le_mul_of_nonneg_left hbin (Real.exp_pos _).le
        _ ≤ Real.exp (-((n : ℝ) * σ2h * t ^ 2 / 2)) *
              (((n : ℝ) * ((P.ρ₃ / 6) * |t| ^ 3)) ^ 2 *
                Real.exp ((n : ℝ) * σ2h * t ^ 2 / 4)) := by
            gcongr
            rw [hζ_norm]; gcongr
        _ = ((n : ℝ) * (P.ρ₃ / 6)) ^ 2 * t ^ 6 *
              Real.exp (-((n : ℝ) * σ2h * t ^ 2 / 4)) := by
            have ht6 : (|t| ^ 3) ^ 2 = t ^ 6 := by
              rw [← pow_mul, show 3 * 2 = 2 * 3 from rfl, pow_mul, sq_abs, ← pow_mul]
            have hexp_eq : Real.exp (-((n : ℝ) * σ2h * t ^ 2 / 2)) *
                Real.exp ((n : ℝ) * σ2h * t ^ 2 / 4) =
                Real.exp (-((n : ℝ) * σ2h * t ^ 2 / 4)) := by
              rw [← Real.exp_add]; congr 1; ring
            calc Real.exp (-((n : ℝ) * σ2h * t ^ 2 / 2)) *
                  (((n : ℝ) * ((P.ρ₃ / 6) * |t| ^ 3)) ^ 2 *
                    Real.exp ((n : ℝ) * σ2h * t ^ 2 / 4))
                = ((n : ℝ) * ((P.ρ₃ / 6) * |t| ^ 3)) ^ 2 *
                    (Real.exp (-((n : ℝ) * σ2h * t ^ 2 / 2)) *
                      Real.exp ((n : ℝ) * σ2h * t ^ 2 / 4)) := by ring
              _ = ((n : ℝ) * (P.ρ₃ / 6)) ^ 2 * t ^ 6 *
                    Real.exp (-((n : ℝ) * σ2h * t ^ 2 / 4)) := by
                  rw [hexp_eq, mul_pow, mul_pow, ht6]; ring
        _ ≤ ((n : ℝ) * (P.ρ₃ / 6)) ^ 2 * t ^ 6 * Real.exp (-((n : ℝ) / 8) * t ^ 2) := by
            gcongr
            nlinarith only [hσ2_ge, mul_nonneg hn_pos.le (sq_nonneg t)]
    have h3 : ‖Complex.exp (-Complex.I * (t : ℂ) * (((n : ℝ) * μh : ℝ) : ℂ)) *
        ((tiltedMixtureTailWeight M.pS M.pB M.μS M.vSNN M.νB h : ℂ) *
          ∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ∂(M.νB.tilted (h * ·))) ^ n‖ ≤
        (1 / 2 : ℝ) ^ n := by
      have hνb_prob : IsProbabilityMeasure (M.νB.tilted (h * ·)) :=
        isProbabilityMeasure_tilted (kmt_integrable_exp_mul_of_abs_le M.hνB_exp hht0)
      have hpB_pos := tiltedMixtureTailWeight_pos M.hpS_pos M.hpB_pos M.μS M.vSNN
        (kmt_integrable_exp_mul_of_abs_le M.hνB_exp hht0)
      rw [norm_mul, Complex.norm_exp, norm_pow, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hpB_pos.le]
      simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, neg_zero, Complex.ofReal_re,
        zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.mul_im, neg_mul, one_mul, Real.exp_zero]
      have hnb := norm_charFun_le_one (M.νB.tilted (h * ·)) t
      refine pow_le_pow_left₀ (mul_nonneg hpB_pos.le (norm_nonneg _)) ?_ n
      calc tiltedMixtureTailWeight M.pS M.pB M.μS M.vSNN M.νB h *
            ‖∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ∂(M.νB.tilted (h * ·))‖
          ≤ tiltedMixtureTailWeight M.pS M.pB M.μS M.vSNN M.νB h * 1 :=
            mul_le_mul_of_nonneg_left hnb hpB_pos.le
        _ ≤ 1 / 2 := by linarith only [hwin.2]
    have htri : ‖g t - m t‖ ≤ ‖z ^ n - w ^ n‖ + ‖w ^ n - m t‖ +
        ‖Complex.exp (-Complex.I * (t : ℂ) * (((n : ℝ) * μh : ℝ) : ℂ)) *
          ((tiltedMixtureTailWeight M.pS M.pB M.μS M.vSNN M.νB h : ℂ) *
            ∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ∂(M.νB.tilted (h * ·))) ^ n‖ := by
      rw [hgt_eq]
      have heq : z ^ n - Complex.exp (-Complex.I * (t : ℂ) * (((n : ℝ) * μh : ℝ) : ℂ)) *
          ((tiltedMixtureTailWeight M.pS M.pB M.μS M.vSNN M.νB h : ℂ) *
            ∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ∂(M.νB.tilted (h * ·))) ^ n - m t =
          ((z ^ n - w ^ n) + (w ^ n - m t)) -
          Complex.exp (-Complex.I * (t : ℂ) * (((n : ℝ) * μh : ℝ) : ℂ)) *
          ((tiltedMixtureTailWeight M.pS M.pB M.μS M.vSNN M.νB h : ℂ) *
            ∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ∂(M.νB.tilted (h * ·))) ^ n := by
        ring
      rw [heq]
      exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [Set.indicator_of_mem (abs_le.mp ht)]
    have hnn4 : 0 ≤ (n : ℝ) * q ^ (n - 1) * Real.exp (-(M.vS / 2) * t ^ 2) := by positivity
    have hnn5 : 0 ≤ rTail ^ n * (Real.exp (-((n : ℝ) / 8) * t ^ 2) +
        (n : ℝ) * (P.ρ₃ / 6) * |t| ^ 3 * Real.exp (-((n : ℝ) / 8) * t ^ 2)) := by
      positivity [P.ρ₃_pos]
    linarith only [htri, h1, h2, h3, hnn4, hnn5]
  · have hgt : δ < |t| := lt_of_not_ge ht
    have hout := stage2_charFun_outer_bound M hht0 hδ_pos hwin.1 hwin.2 hgt n
    have hg_le : ‖g t‖ ≤ (n : ℝ) * q ^ (n - 1) * Real.exp (-(M.vS / 2) * t ^ 2) := by
      dsimp only [g]
      have he1 : ‖Complex.exp (-Complex.I * (t : ℂ) * (((n : ℝ) * μh : ℝ) : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp [Complex.mul_re]
      rw [norm_mul, he1, one_mul]
      exact hout
    have hm_le : ‖m t‖ ≤ rTail ^ n * (Real.exp (-((n : ℝ) / 8) * t ^ 2) +
        (n : ℝ) * (P.ρ₃ / 6) * |t| ^ 3 * Real.exp (-((n : ℝ) / 8) * t ^ 2)) := by
      have htsq : δ ^ 2 ≤ t ^ 2 := by
        rw [← sq_abs t, ← sq_abs δ, abs_of_pos hδ_pos]
        exact pow_le_pow_left₀ hδ_pos.le hgt.le 2
      have hexp_split : Real.exp (-((n : ℝ) * σ2h * t ^ 2 / 2)) ≤
          rTail ^ n * Real.exp (-((n : ℝ) / 8) * t ^ 2) := by
        dsimp only [rTail]
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        have h1 : (n : ℝ) * δ ^ 2 ≤ (n : ℝ) * t ^ 2 := mul_le_mul_of_nonneg_left htsq hn_pos.le
        have h2 : (n : ℝ) * t ^ 2 / 2 ≤ (n : ℝ) * σ2h * t ^ 2 := by
          nlinarith only [hσ2_ge, mul_nonneg hn_pos.le (sq_nonneg t)]
        exact Real.exp_le_exp.mpr (by linarith only [h1, h2])
      dsimp only [m]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hfac : ‖(1 : ℂ) - Complex.I * (((n : ℝ) * (κ3h / 6) : ℝ) : ℂ) * (t : ℂ) ^ 3‖ ≤
          1 + (n : ℝ) * (P.ρ₃ / 6) * |t| ^ 3 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_pow,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 6)]
        gcongr
      calc Real.exp (-((n : ℝ) * σ2h * t ^ 2 / 2)) *
            ‖(1 : ℂ) - Complex.I * (((n : ℝ) * (κ3h / 6) : ℝ) : ℂ) * (t : ℂ) ^ 3‖
          ≤ (rTail ^ n * Real.exp (-((n : ℝ) / 8) * t ^ 2)) *
              (1 + (n : ℝ) * (P.ρ₃ / 6) * |t| ^ 3) :=
            mul_le_mul hexp_split hfac (norm_nonneg _) (by positivity)
        _ = rTail ^ n * (Real.exp (-((n : ℝ) / 8) * t ^ 2) +
              (n : ℝ) * (P.ρ₃ / 6) * |t| ^ 3 * Real.exp (-((n : ℝ) / 8) * t ^ 2)) := by ring
    have hnn1 : 0 ≤ (n : ℝ) * C₄ * t ^ 4 * Real.exp (-(((n : ℝ) - 1) / 8) * t ^ 2) := by
      have : 0 ≤ t ^ 4 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; exact sq_nonneg _
      positivity
    have hnn2 : 0 ≤ ((n : ℝ) * (P.ρ₃ / 6)) ^ 2 * t ^ 6 * Real.exp (-((n : ℝ) / 8) * t ^ 2) := by
      have : 0 ≤ t ^ 6 := by
        rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul]; exact pow_nonneg (sq_nonneg _) _
      positivity
    have hnn3 : 0 ≤ (Set.Icc (-δ) δ).indicator (fun _ ↦ (1 / 2 : ℝ) ^ n) t :=
      Set.indicator_nonneg (fun _ _ ↦ by positivity) t
    have hsub := norm_sub_le (g t) (m t)
    linarith only [hsub, hg_le, hm_le, hnn1, hnn2, hnn3]

private lemma stage2_clt_dom_bounds
    {vS ρ₃ δ C₄ q Cq Chalf rTail Ctail : ℝ}
    (hvS_pos : 0 < vS) (hρ₃_pos : 0 < ρ₃) (hδ_pos : 0 < δ) (hC₄_pos : 0 < C₄)
    (hCq_pos : 0 < Cq) (hChalf_pos : 0 < Chalf)
    (hrTail_nn : 0 ≤ rTail) (hrTail_lt1 : rTail < 1) (hCtail_pos : 0 < Ctail)
    (hCq : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * q ^ (n - 1) ≤ Cq / (n : ℝ) ^ 2)
    (hChalf : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * (1 / 2 : ℝ) ^ (n - 1) ≤ Chalf / (n : ℝ) ^ 2)
    (hCtail : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * rTail ^ (n - 1) ≤ Ctail / (n : ℝ) ^ 2)
    {n : ℕ} (hn : 2 ≤ n) :
    let f : ℝ → ℝ := fun t ↦
      (n : ℝ) * C₄ * t ^ 4 * Real.exp (-(((n : ℝ) - 1) / 8) * t ^ 2) +
      ((n : ℝ) * (ρ₃ / 6)) ^ 2 * t ^ 6 * Real.exp (-((n : ℝ) / 8) * t ^ 2) +
      (Set.Icc (-δ) δ).indicator (fun _ ↦ (1 / 2 : ℝ) ^ n) t +
      (n : ℝ) * q ^ (n - 1) * Real.exp (-(vS / 2) * t ^ 2) +
      rTail ^ n * (Real.exp (-((n : ℝ) / 8) * t ^ 2) +
        (n : ℝ) * (ρ₃ / 6) * |t| ^ 3 * Real.exp (-((n : ℝ) / 8) * t ^ 2))
    let B_outer : ℝ := Cq * Real.sqrt (Real.pi / (vS / 2))
    let B_pB : ℝ := 2 * δ * Chalf
    let B_z4 : ℝ := C₄ * 2048 * Real.sqrt (Real.pi * 32)
    let B_w6 : ℝ := (ρ₃ / 6) ^ 2 * 24576 * Real.sqrt (Real.pi * 16)
    let B_gtail : ℝ := Ctail * (1 + ρ₃ / 6) *
      (Real.sqrt (Real.pi * 8) + 512 * Real.sqrt (Real.pi * 16))
    Integrable f volume ∧
      ∫ t : ℝ, f t ≤
        (B_z4 + B_w6 + B_pB + B_outer + B_gtail) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
  intro f B_outer B_pB B_z4 B_w6 B_gtail
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith only [hn2]
  have ha1 : (0 : ℝ) < ((n : ℝ) - 1) / 8 := by linarith only [hn2]
  have hI1 : Integrable (fun t : ℝ ↦
      (n : ℝ) * C₄ * t ^ 4 * Real.exp (-(((n : ℝ) - 1) / 8) * t ^ 2)) volume := by
    simpa [mul_assoc] using (integrable_even_pow_mul_exp_neg_mul_sq ha1 2).const_mul ((n : ℝ) * C₄)
  have hI2 : Integrable (fun t : ℝ ↦
      ((n : ℝ) * (ρ₃ / 6)) ^ 2 * t ^ 6 * Real.exp (-((n : ℝ) / 8) * t ^ 2)) volume := by
    simpa [mul_assoc] using
      (integrable_even_pow_mul_exp_neg_mul_sq (a := (n : ℝ) / 8) (by positivity) 3).const_mul
        (((n : ℝ) * (ρ₃ / 6)) ^ 2)
  have hI3 : Integrable (fun t : ℝ ↦
      (Set.Icc (-δ) δ).indicator (fun _ ↦ (1 / 2 : ℝ) ^ n) t) volume :=
    integrable_indicator_Icc_const δ ((1 / 2 : ℝ) ^ n)
  have hI4 : Integrable (fun t : ℝ ↦
      (n : ℝ) * q ^ (n - 1) * Real.exp (-(vS / 2) * t ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by linarith only [hvS_pos])).const_mul _
  have hI5a : Integrable (fun t : ℝ ↦ Real.exp (-((n : ℝ) / 8) * t ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by positivity)
  have hI5b : Integrable (fun t : ℝ ↦
      (n : ℝ) * (ρ₃ / 6) * |t| ^ 3 * Real.exp (-((n : ℝ) / 8) * t ^ 2)) volume := by
    have he4 := integrable_even_pow_mul_exp_neg_mul_sq (a := (n : ℝ) / 8) (by positivity) 2
    have hdom : Integrable (fun t : ℝ ↦
        (n : ℝ) * (ρ₃ / 6) * (1 + t ^ 4) * Real.exp (-((n : ℝ) / 8) * t ^ 2)) volume := by
      have heq : (fun t : ℝ ↦ (n : ℝ) * (ρ₃ / 6) * (1 + t ^ 4) *
            Real.exp (-((n : ℝ) / 8) * t ^ 2)) =
          fun t : ℝ ↦ ((n : ℝ) * (ρ₃ / 6)) * Real.exp (-((n : ℝ) / 8) * t ^ 2) +
            ((n : ℝ) * (ρ₃ / 6)) * (t ^ (2 * 2) * Real.exp (-((n : ℝ) / 8) * t ^ 2)) := by
        ext t; ring
      rw [heq]
      exact (hI5a.const_mul ((n : ℝ) * (ρ₃ / 6))).add (he4.const_mul ((n : ℝ) * (ρ₃ / 6)))
    refine hdom.mono' (by fun_prop) (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_cube_le_one_add_pow_four t) (by positivity))
      (Real.exp_pos _).le
  have hI5 : Integrable (fun t : ℝ ↦
      rTail ^ n * (Real.exp (-((n : ℝ) / 8) * t ^ 2) +
        (n : ℝ) * (ρ₃ / 6) * |t| ^ 3 * Real.exp (-((n : ℝ) / 8) * t ^ 2))) volume :=
    (hI5a.add hI5b).const_mul _
  have hI12 : Integrable (fun t : ℝ ↦
      (n : ℝ) * C₄ * t ^ 4 * Real.exp (-(((n : ℝ) - 1) / 8) * t ^ 2) +
      ((n : ℝ) * (ρ₃ / 6)) ^ 2 * t ^ 6 * Real.exp (-((n : ℝ) / 8) * t ^ 2)) volume :=
    hI1.add hI2
  have hI123 : Integrable (fun t : ℝ ↦
      (n : ℝ) * C₄ * t ^ 4 * Real.exp (-(((n : ℝ) - 1) / 8) * t ^ 2) +
      ((n : ℝ) * (ρ₃ / 6)) ^ 2 * t ^ 6 * Real.exp (-((n : ℝ) / 8) * t ^ 2) +
      (Set.Icc (-δ) δ).indicator (fun _ ↦ (1 / 2 : ℝ) ^ n) t) volume :=
    hI12.add hI3
  have hI1234 : Integrable (fun t : ℝ ↦
      (n : ℝ) * C₄ * t ^ 4 * Real.exp (-(((n : ℝ) - 1) / 8) * t ^ 2) +
      ((n : ℝ) * (ρ₃ / 6)) ^ 2 * t ^ 6 * Real.exp (-((n : ℝ) / 8) * t ^ 2) +
      (Set.Icc (-δ) δ).indicator (fun _ ↦ (1 / 2 : ℝ) ^ n) t +
      (n : ℝ) * q ^ (n - 1) * Real.exp (-(vS / 2) * t ^ 2)) volume :=
    hI123.add hI4
  refine ⟨hI1234.add hI5, ?_⟩
  have hnsqrt_le_nsq : (n : ℝ) * Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hsq : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith only [hn1]⟩
    nlinarith only [hn1, hsq]
  have hbound1 : ∫ t : ℝ, (n : ℝ) * C₄ * t ^ 4 * Real.exp (-(((n : ℝ) - 1) / 8) * t ^ 2) ≤
      B_z4 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    have hrew : (fun t : ℝ ↦ (n : ℝ) * C₄ * t ^ 4 * Real.exp (-(((n : ℝ) - 1) / 8) * t ^ 2)) =
        fun t : ℝ ↦ ((n : ℝ) * C₄) * (t ^ (2 * 2) * Real.exp (-(((n : ℝ) - 1) / 8) * t ^ 2)) := by
      ext t; ring
    rw [hrew, integral_const_mul]
    have hm := integral_even_pow_mul_exp_neg_mul_sq_le ha1 2
    have hdiv_le : 2 / (((n : ℝ) - 1) / 8) ≤ 32 / (n : ℝ) := by
      rw [div_le_div_iff₀ ha1 hn_pos]; linarith only [hn2]
    have hsq_le : Real.sqrt (Real.pi / ((((n : ℝ) - 1) / 8) / 2)) ≤
        Real.sqrt (Real.pi * 32) / Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_div (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_div_iff₀ (by positivity) hn_pos]
      nlinarith only [hn2, Real.pi_pos]
    calc (n : ℝ) * C₄ * ∫ t : ℝ, t ^ (2 * 2) * Real.exp (-(((n : ℝ) - 1) / 8) * t ^ 2)
        ≤ (n : ℝ) * C₄ * ((Nat.factorial 2 : ℝ) * (2 / (((n : ℝ) - 1) / 8)) ^ 2 *
            Real.sqrt (Real.pi / ((((n : ℝ) - 1) / 8) / 2))) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ ≤ (n : ℝ) * C₄ * (2 * (32 / (n : ℝ)) ^ 2 *
            (Real.sqrt (Real.pi * 32) / Real.sqrt (n : ℝ))) := by
          have hfac2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num
          rw [hfac2]; gcongr
      _ = B_z4 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
          dsimp only [B_z4]
          field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
          ring
  have hbound2 : ∫ t : ℝ, ((n : ℝ) * (ρ₃ / 6)) ^ 2 * t ^ 6 *
      Real.exp (-((n : ℝ) / 8) * t ^ 2) ≤ B_w6 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    have ha : (0 : ℝ) < (n : ℝ) / 8 := by positivity
    have hrew : (fun t : ℝ ↦
          ((n : ℝ) * (ρ₃ / 6)) ^ 2 * t ^ 6 * Real.exp (-((n : ℝ) / 8) * t ^ 2)) =
        fun t : ℝ ↦
          (((n : ℝ) * (ρ₃ / 6)) ^ 2) * (t ^ (2 * 3) * Real.exp (-((n : ℝ) / 8) * t ^ 2)) := by
      ext t; ring
    rw [hrew, integral_const_mul]
    have hm := integral_even_pow_mul_exp_neg_mul_sq_le ha 3
    have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
    have hdiv_eq : 2 / ((n : ℝ) / 8) = 16 / (n : ℝ) := by field_simp [hn_pos.ne']; ring
    have hsq_eq : Real.sqrt (Real.pi / (((n : ℝ) / 8) / 2)) =
        Real.sqrt (Real.pi * 16) / Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_div (by positivity)]
      congr 1; field_simp [hn_pos.ne']; ring
    calc ((n : ℝ) * (ρ₃ / 6)) ^ 2 * ∫ t : ℝ, t ^ (2 * 3) * Real.exp (-((n : ℝ) / 8) * t ^ 2)
        ≤ ((n : ℝ) * (ρ₃ / 6)) ^ 2 * ((Nat.factorial 3 : ℝ) * (2 / ((n : ℝ) / 8)) ^ 3 *
            Real.sqrt (Real.pi / (((n : ℝ) / 8) / 2))) :=
          mul_le_mul_of_nonneg_left hm (sq_nonneg _)
      _ = B_w6 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
          rw [hfac3, hdiv_eq, hsq_eq]; dsimp only [B_w6]
          field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']; ring
  have hbound3 : ∫ t : ℝ, (Set.Icc (-δ) δ).indicator (fun _ ↦ (1 / 2 : ℝ) ^ n) t ≤
      B_pB / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith only [hδ_pos])]
    have hlen : δ - -δ = 2 * δ := by ring
    rw [hlen]
    have hhalf := hChalf n (by omega)
    have h12 : (1 / 2 : ℝ) ^ n ≤ (n : ℝ) * (1 / 2 : ℝ) ^ (n - 1) := by
      have hpow : (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
      rw [hpow]
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ (n - 1) := pow_nonneg (by norm_num) _
      nlinarith only [hn1, hnn]
    have hdiv : Chalf / (n : ℝ) ^ 2 ≤ Chalf / ((n : ℝ) * Real.sqrt (n : ℝ)) :=
      div_le_div_of_nonneg_left hChalf_pos.le (by positivity) hnsqrt_le_nsq
    dsimp only [B_pB]
    calc 2 * δ * (1 / 2 : ℝ) ^ n ≤ 2 * δ * (Chalf / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (h12.trans hhalf) (by positivity)
      _ ≤ 2 * δ * (Chalf / ((n : ℝ) * Real.sqrt (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = 2 * δ * Chalf / ((n : ℝ) * Real.sqrt (n : ℝ)) := by ring
  have hbound4 : ∫ t : ℝ, (n : ℝ) * q ^ (n - 1) * Real.exp (-(vS / 2) * t ^ 2) ≤
      B_outer / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    rw [integral_const_mul, integral_gaussian (vS / 2)]
    have hqn := hCq n (by omega)
    have hdiv : Cq / (n : ℝ) ^ 2 ≤ Cq / ((n : ℝ) * Real.sqrt (n : ℝ)) :=
      div_le_div_of_nonneg_left hCq_pos.le (by positivity) hnsqrt_le_nsq
    dsimp only [B_outer]
    calc (n : ℝ) * q ^ (n - 1) * Real.sqrt (Real.pi / (vS / 2))
        ≤ (Cq / ((n : ℝ) * Real.sqrt (n : ℝ))) * Real.sqrt (Real.pi / (vS / 2)) :=
          mul_le_mul_of_nonneg_right (hqn.trans hdiv) (Real.sqrt_nonneg _)
      _ = Cq * Real.sqrt (Real.pi / (vS / 2)) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by ring
  have hbound5 : ∫ t : ℝ, rTail ^ n * (Real.exp (-((n : ℝ) / 8) * t ^ 2) +
        (n : ℝ) * (ρ₃ / 6) * |t| ^ 3 * Real.exp (-((n : ℝ) / 8) * t ^ 2)) ≤
      B_gtail / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    rw [integral_const_mul, integral_add hI5a hI5b]
    have h5a : ∫ t : ℝ, Real.exp (-((n : ℝ) / 8) * t ^ 2) =
        Real.sqrt (Real.pi * 8) / Real.sqrt (n : ℝ) := by
      rw [integral_gaussian ((n : ℝ) / 8),
        show Real.pi / ((n : ℝ) / 8) = Real.pi * 8 / (n : ℝ) by ring,
        Real.sqrt_div (by positivity)]
    have h5b : ∫ t : ℝ, (n : ℝ) * (ρ₃ / 6) * |t| ^ 3 * Real.exp (-((n : ℝ) / 8) * t ^ 2) ≤
        (n : ℝ) * (ρ₃ / 6) *
          ((Real.sqrt (Real.pi * 8) + 512 * Real.sqrt (Real.pi * 16)) / Real.sqrt (n : ℝ)) := by
      have he4 := integrable_even_pow_mul_exp_neg_mul_sq (a := (n : ℝ) / 8) (by positivity) 2
      have hdom_int : Integrable (fun t : ℝ ↦
          ((n : ℝ) * (ρ₃ / 6)) *
            (Real.exp (-((n : ℝ) / 8) * t ^ 2) +
              t ^ (2 * 2) * Real.exp (-((n : ℝ) / 8) * t ^ 2))) volume :=
        (hI5a.add he4).const_mul _
      have hpt_le : ∀ t : ℝ,
          (n : ℝ) * (ρ₃ / 6) * |t| ^ 3 * Real.exp (-((n : ℝ) / 8) * t ^ 2) ≤
          ((n : ℝ) * (ρ₃ / 6)) *
            (Real.exp (-((n : ℝ) / 8) * t ^ 2) +
              t ^ (2 * 2) * Real.exp (-((n : ℝ) / 8) * t ^ 2)) := fun t ↦ by
        have h1 : (n : ℝ) * (ρ₃ / 6) * |t| ^ 3 * Real.exp (-((n : ℝ) / 8) * t ^ 2) ≤
            (n : ℝ) * (ρ₃ / 6) * (1 + t ^ (2 * 2)) * Real.exp (-((n : ℝ) / 8) * t ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (abs_cube_le_one_add_pow_four t) (by positivity))
            (Real.exp_pos _).le
        linarith only [h1]
      have hm4 := integral_even_pow_mul_exp_neg_mul_sq_le (a := (n : ℝ) / 8) (by positivity) 2
      have hm4_le : ∫ t : ℝ, t ^ (2 * 2) * Real.exp (-((n : ℝ) / 8) * t ^ 2) ≤
          512 * Real.sqrt (Real.pi * 16) / Real.sqrt (n : ℝ) := by
        have hfac2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num
        have hdiv_eq : 2 / ((n : ℝ) / 8) = 16 / (n : ℝ) := by field_simp [hn_pos.ne']; ring
        have hsq_eq : Real.sqrt (Real.pi / (((n : ℝ) / 8) / 2)) =
            Real.sqrt (Real.pi * 16) / Real.sqrt (n : ℝ) := by
          rw [← Real.sqrt_div (by positivity)]
          congr 1; field_simp [hn_pos.ne']; ring
        have hn1sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn1]
        calc ∫ t : ℝ, t ^ (2 * 2) * Real.exp (-((n : ℝ) / 8) * t ^ 2)
            ≤ (Nat.factorial 2 : ℝ) * (2 / ((n : ℝ) / 8)) ^ 2 *
                Real.sqrt (Real.pi / (((n : ℝ) / 8) / 2)) := hm4
          _ = (512 * Real.sqrt (Real.pi * 16) / Real.sqrt (n : ℝ)) / (n : ℝ) ^ 2 := by
              rw [hfac2, hdiv_eq, hsq_eq]
              field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']; ring
          _ ≤ (512 * Real.sqrt (Real.pi * 16) / Real.sqrt (n : ℝ)) / 1 :=
              div_le_div_of_nonneg_left (by positivity) zero_lt_one hn1sq
          _ = 512 * Real.sqrt (Real.pi * 16) / Real.sqrt (n : ℝ) := div_one _
      calc ∫ t : ℝ, (n : ℝ) * (ρ₃ / 6) * |t| ^ 3 * Real.exp (-((n : ℝ) / 8) * t ^ 2)
          ≤ ∫ t : ℝ, ((n : ℝ) * (ρ₃ / 6)) *
              (Real.exp (-((n : ℝ) / 8) * t ^ 2) +
                t ^ (2 * 2) * Real.exp (-((n : ℝ) / 8) * t ^ 2)) :=
            integral_mono hI5b hdom_int hpt_le
        _ = ((n : ℝ) * (ρ₃ / 6)) *
              ((∫ t : ℝ, Real.exp (-((n : ℝ) / 8) * t ^ 2)) +
                ∫ t : ℝ, t ^ (2 * 2) * Real.exp (-((n : ℝ) / 8) * t ^ 2)) := by
            rw [integral_const_mul, integral_add hI5a he4]
        _ ≤ ((n : ℝ) * (ρ₃ / 6)) *
              (Real.sqrt (Real.pi * 8) / Real.sqrt (n : ℝ) +
                512 * Real.sqrt (Real.pi * 16) / Real.sqrt (n : ℝ)) := by
            rw [h5a]
            exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hm4_le) (by positivity)
        _ = (n : ℝ) * (ρ₃ / 6) *
              ((Real.sqrt (Real.pi * 8) + 512 * Real.sqrt (Real.pi * 16)) /
                Real.sqrt (n : ℝ)) := by ring
    have hrt : rTail ^ n ≤ Ctail / (n : ℝ) ^ 2 := by
      have h1 : rTail ^ n ≤ (n : ℝ) * rTail ^ (n - 1) := by
        have hpow : rTail ^ n = rTail * rTail ^ (n - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
        rw [hpow]
        exact mul_le_mul_of_nonneg_right (hrTail_lt1.le.trans hn1) (pow_nonneg hrTail_nn _)
      exact h1.trans (hCtail n (by omega))
    have hsum_le : (∫ t : ℝ, Real.exp (-((n : ℝ) / 8) * t ^ 2)) +
          (∫ t : ℝ, (n : ℝ) * (ρ₃ / 6) * |t| ^ 3 * Real.exp (-((n : ℝ) / 8) * t ^ 2)) ≤
        (n : ℝ) * (1 + ρ₃ / 6) *
          ((Real.sqrt (Real.pi * 8) + 512 * Real.sqrt (Real.pi * 16)) / Real.sqrt (n : ℝ)) := by
      have h5a_le : Real.sqrt (Real.pi * 8) / Real.sqrt (n : ℝ) ≤
          (n : ℝ) * ((Real.sqrt (Real.pi * 8) + 512 * Real.sqrt (Real.pi * 16)) /
            Real.sqrt (n : ℝ)) := by
        have hle1 : Real.sqrt (Real.pi * 8) / Real.sqrt (n : ℝ) ≤
            (Real.sqrt (Real.pi * 8) + 512 * Real.sqrt (Real.pi * 16)) / Real.sqrt (n : ℝ) :=
          div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg (Real.pi * 16)])
            (Real.sqrt_nonneg _)
        have hle2 : (Real.sqrt (Real.pi * 8) + 512 * Real.sqrt (Real.pi * 16)) /
              Real.sqrt (n : ℝ) ≤
            (n : ℝ) * ((Real.sqrt (Real.pi * 8) + 512 * Real.sqrt (Real.pi * 16)) /
              Real.sqrt (n : ℝ)) := by
          calc (Real.sqrt (Real.pi * 8) + 512 * Real.sqrt (Real.pi * 16)) / Real.sqrt (n : ℝ)
              = 1 * ((Real.sqrt (Real.pi * 8) + 512 * Real.sqrt (Real.pi * 16)) /
                  Real.sqrt (n : ℝ)) := (one_mul _).symm
            _ ≤ (n : ℝ) * _ := mul_le_mul_of_nonneg_right hn1 (by positivity)
        exact hle1.trans hle2
      rw [h5a]; linarith only [h5a_le, h5b]
    calc rTail ^ n * ((∫ t : ℝ, Real.exp (-((n : ℝ) / 8) * t ^ 2)) +
            ∫ t : ℝ, (n : ℝ) * (ρ₃ / 6) * |t| ^ 3 * Real.exp (-((n : ℝ) / 8) * t ^ 2))
        ≤ (Ctail / (n : ℝ) ^ 2) * ((n : ℝ) * (1 + ρ₃ / 6) *
            ((Real.sqrt (Real.pi * 8) + 512 * Real.sqrt (Real.pi * 16)) /
              Real.sqrt (n : ℝ))) :=
          mul_le_mul hrt hsum_le
            (add_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
              (integral_nonneg fun _ ↦ by positivity))
            (by positivity)
      _ = B_gtail / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
          dsimp only [B_gtail]
          field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
  have hsplit : ∫ t : ℝ, f t =
      (∫ t : ℝ, (n : ℝ) * C₄ * t ^ 4 * Real.exp (-(((n : ℝ) - 1) / 8) * t ^ 2)) +
      (∫ t : ℝ, ((n : ℝ) * (ρ₃ / 6)) ^ 2 * t ^ 6 * Real.exp (-((n : ℝ) / 8) * t ^ 2)) +
      (∫ t : ℝ, (Set.Icc (-δ) δ).indicator (fun _ ↦ (1 / 2 : ℝ) ^ n) t) +
      (∫ t : ℝ, (n : ℝ) * q ^ (n - 1) * Real.exp (-(vS / 2) * t ^ 2)) +
      (∫ t : ℝ, rTail ^ n * (Real.exp (-((n : ℝ) / 8) * t ^ 2) +
        (n : ℝ) * (ρ₃ / 6) * |t| ^ 3 * Real.exp (-((n : ℝ) / 8) * t ^ 2))) := by
    dsimp only [f]
    rw [integral_add hI1234 hI5, integral_add hI123 hI4, integral_add hI12 hI3,
      integral_add hI1 hI2]
  have hdiv_add : (B_z4 + B_w6 + B_pB + B_outer + B_gtail) / ((n : ℝ) * Real.sqrt (n : ℝ)) =
      B_z4 / ((n : ℝ) * Real.sqrt (n : ℝ)) + B_w6 / ((n : ℝ) * Real.sqrt (n : ℝ)) +
      B_pB / ((n : ℝ) * Real.sqrt (n : ℝ)) + B_outer / ((n : ℝ) * Real.sqrt (n : ℝ)) +
      B_gtail / ((n : ℝ) * Real.sqrt (n : ℝ)) := by ring
  linarith only [hsplit, hbound1, hbound2, hbound3, hbound4, hbound5, hdiv_add]

private lemma stage2_local_clt_single
    (M : GaussianMixtureTruncation ν t₀) (P : KmtTiltParams M.ν')
    {h₂ δ C₄ Cq Chalf Ctail : ℝ}
    (hh₂_le1 : h₂ ≤ P.h₁) (hh₂_let : h₂ ≤ t₀ / 2)
    (hδ_pos : 0 < δ) (hC₄_pos : 0 < C₄)
    (hCq_pos : 0 < Cq) (hChalf_pos : 0 < Chalf) (hCtail_pos : 0 < Ctail)
    (hp_win : ∀ h : ℝ, |h| ≤ h₂ →
      1 / 2 ≤ tiltedMixtureGaussianWeight M.pS M.pB M.μS M.vSNN M.νB h ∧
        tiltedMixtureTailWeight M.pS M.pB M.μS M.vSNN M.νB h ≤ 1 / 2)
    (hcentral : ∀ h : ℝ, |h| ≤ h₂ → ∀ t : ℝ, |t| ≤ δ →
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
      (|κ3h| / 6) * |t| ≤ σ2h / 4)
    (hCq : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * (max (1 / 2) (1 - (1 / 2) * (1 - Real.exp (-(M.vS / 2) * δ ^ 2)))) ^ (n - 1) ≤
        Cq / (n : ℝ) ^ 2)
    (hChalf : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * (1 / 2 : ℝ) ^ (n - 1) ≤ Chalf / (n : ℝ) ^ 2)
    (hCtail : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * (Real.exp (-(δ ^ 2 / 8))) ^ (n - 1) ≤ Ctail / (n : ℝ) ^ 2)
    {n : ℕ} (hn : 2 ≤ n) {h : ℝ} (hh : |h| ≤ h₂) :
    let B_outer : ℝ := Cq * Real.sqrt (Real.pi / (M.vS / 2))
    let B_pB : ℝ := 2 * δ * Chalf
    let B_z4 : ℝ := C₄ * 2048 * Real.sqrt (Real.pi * 32)
    let B_w6 : ℝ := (P.ρ₃ / 6) ^ 2 * 24576 * Real.sqrt (Real.pi * 16)
    let B_gtail : ℝ := Ctail * (1 + P.ρ₃ / 6) *
      (Real.sqrt (Real.pi * 8) + 512 * Real.sqrt (Real.pi * 16))
    let Cclt : ℝ := (2 * Real.pi)⁻¹ * Real.sqrt (4 * Real.pi) *
      (B_z4 + B_w6 + B_pB + B_outer + B_gtail) + 1
    let μh := deriv (cgf id M.ν') h
    let σ2h := iteratedDeriv 2 (cgf id M.ν') h
    |smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n ((n : ℝ) * μh) /
      ((Real.sqrt (2 * Real.pi * (n : ℝ) * σ2h))⁻¹ *
        Real.exp (-((n : ℝ) * (h * μh - cgf id M.ν' h)))) - 1| ≤
      Cclt / (n : ℝ) := by
  intro B_outer B_pB B_z4 B_w6 B_gtail Cclt μh σ2h
  set κ3h := ∫ u, (u - μh) ^ 3 ∂(M.ν'.tilted (h * ·))
  set q : ℝ := max (1 / 2) (1 - (1 / 2) * (1 - Real.exp (-(M.vS / 2) * δ ^ 2)))
  set rTail : ℝ := Real.exp (-(δ ^ 2 / 8))
  have hh1 : |h| ≤ P.h₁ := hh.trans hh₂_le1
  have hht : |h| ≤ t₀ / 2 := hh.trans hh₂_let
  have hht0 : |h| ≤ t₀ := hht.trans (by linarith [abs_nonneg h])
  have hσ2_ge : 1 / 2 ≤ σ2h := P.var_ge_half h hh1
  have hσ2_le : σ2h ≤ 2 := P.var_le_two h hh1
  have hσ2_pos : 0 < σ2h := by linarith only [hσ2_ge]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_nn : 0 ≤ q := le_trans (by norm_num) (le_max_left _ _)
  have hrTail_nn : 0 ≤ rTail := (Real.exp_pos _).le
  have hrTail_lt1 : rTail < 1 := by
    dsimp only [rTail]; rw [Real.exp_lt_one_iff]; nlinarith [sq_pos_of_pos hδ_pos]
  let g : ℝ → ℂ := fun t ↦ Complex.exp (-Complex.I * (t : ℂ) * (((n : ℝ) * μh : ℝ) : ℂ)) *
    ((∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ∂(M.ν'.tilted (h * ·))) ^ n -
      ((tiltedMixtureTailWeight M.pS M.pB M.μS M.vSNN M.νB h : ℂ) *
        ∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ∂(M.νB.tilted (h * ·))) ^ n)
  have hν'_eq : M.ν' = gaussianMixtureLaw M.pS M.pB M.μS M.vSNN M.νB := by
    rw [M.ν'_eq, M.gS_eq]; rfl
  have hfourier :
      ((Real.exp (h * ((n : ℝ) * μh) - (n : ℝ) * cgf id M.ν' h) *
          smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n ((n : ℝ) * μh) : ℝ) : ℂ) =
        (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, g t := by
    dsimp only [g]
    rw [hν'_eq]
    exact smoothMixtureSumDensity_tilted_fourier M.hpS_pos M.hpB_pos.le M.μS
      (vS := M.vSNN) M.vSNN_pos (by omega : 1 ≤ n)
      (kmt_integrable_exp_mul_of_abs_le M.hνB_exp hht0) ((n : ℝ) * μh)
  let m : ℝ → ℂ := fun t ↦
    ((Real.exp (-((n : ℝ) * σ2h * t ^ 2 / 2)) : ℝ) : ℂ) *
      (1 - Complex.I * (((n : ℝ) * (κ3h / 6) : ℝ) : ℂ) * (t : ℂ) ^ 3)
  have hm_pair := stage2_clt_main_integral hn hσ2_pos (κ3h := κ3h)
  have hm_int : Integrable m volume := hm_pair.1
  have hm_int_val : ∫ t : ℝ, m t = ((Real.sqrt (2 * Real.pi / ((n : ℝ) * σ2h)) : ℝ) : ℂ) :=
    hm_pair.2
  have hdom_pair := stage2_clt_dom_bounds M.hvS_pos P.ρ₃_pos hδ_pos hC₄_pos
    hCq_pos hChalf_pos hrTail_nn hrTail_lt1 hCtail_pos hCq hChalf hCtail hn
  have hdiff_pt := fun t ↦ stage2_clt_pointwise_diff M P hh₂_le1 hh₂_let hδ_pos hp_win hcentral
    hn hh t
  have hgm_cont : Continuous (fun t : ℝ ↦ g t - m t) := by
    have hνp_prob : IsProbabilityMeasure (M.ν'.tilted (h * ·)) :=
      isProbabilityMeasure_tilted (kmt_integrable_exp_mul_of_abs_le M.ν'_exp hht0)
    have hνb_prob : IsProbabilityMeasure (M.νB.tilted (h * ·)) :=
      isProbabilityMeasure_tilted (kmt_integrable_exp_mul_of_abs_le M.hνB_exp hht0)
    have hc1 := continuous_integral_cexp_I_mul (M.ν'.tilted (h * ·))
    have hc2 := continuous_integral_cexp_I_mul (M.νB.tilted (h * ·))
    have hcg : Continuous g := by
      dsimp only [g]
      exact (by fun_prop : Continuous fun t : ℝ ↦
          Complex.exp (-Complex.I * (t : ℂ) * (((n : ℝ) * μh : ℝ) : ℂ))).mul
        ((hc1.pow n).sub ((continuous_const.mul hc2).pow n))
    have hcm : Continuous m := by dsimp only [m]; fun_prop
    exact hcg.sub hcm
  have hgm_int : Integrable (fun t : ℝ ↦ g t - m t) volume :=
    hdom_pair.1.mono' hgm_cont.aestronglyMeasurable (ae_of_all _ hdiff_pt)
  have hg_int : Integrable g volume := by
    have heq : g = fun t ↦ (g t - m t) + m t := by ext t; ring
    rw [heq]; exact hgm_int.add hm_int
  have hint_diff_le : ‖∫ t : ℝ, (g t - m t)‖ ≤
      (B_z4 + B_w6 + B_pB + B_outer + B_gtail) / ((n : ℝ) * Real.sqrt (n : ℝ)) :=
    (norm_integral_le_integral_norm _).trans
      ((integral_mono hgm_int.norm hdom_pair.1 hdiff_pt).trans hdom_pair.2)
  set D : ℝ := (Real.sqrt (2 * Real.pi * (n : ℝ) * σ2h))⁻¹
  set E : ℝ := Real.exp ((n : ℝ) * (h * μh - cgf id M.ν' h))
  have hD_pos : 0 < D := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hE_pos : 0 < E := Real.exp_pos _
  have hD_eq : ((D : ℝ) : ℂ) = ((2 * Real.pi : ℂ)⁻¹) * ∫ t : ℝ, m t := by
    rw [hm_int_val, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul]
    congr 1; dsimp only [D]
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hsqrt_eq : Real.sqrt (2 * Real.pi / ((n : ℝ) * σ2h)) =
        2 * Real.pi * (Real.sqrt (2 * Real.pi * (n : ℝ) * σ2h))⁻¹ := by
      rw [Real.sqrt_div h2pi_pos.le,
        show 2 * Real.pi * (n : ℝ) * σ2h = (2 * Real.pi) * ((n : ℝ) * σ2h) by ring,
        Real.sqrt_mul h2pi_pos.le, mul_inv]
      have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
        Real.mul_self_sqrt h2pi_pos.le
      have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr h2pi_pos).ne'
      field_simp [hne]; linarith only [hsq]
    rw [hsqrt_eq]; field_simp [h2pi_pos.ne']
  have hE_eq :
      ((E * smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n ((n : ℝ) * μh) : ℝ) : ℂ) =
        ((2 * Real.pi : ℂ)⁻¹) * ∫ t : ℝ, g t := by
    have hexp_arg : h * ((n : ℝ) * μh) - (n : ℝ) * cgf id M.ν' h =
        (n : ℝ) * (h * μh - cgf id M.ν' h) := by ring
    dsimp only [E]
    rw [← hexp_arg]
    exact hfourier
  have hdiff_real :
      |E * smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n ((n : ℝ) * μh) - D| ≤
      (2 * Real.pi)⁻¹ * (B_z4 + B_w6 + B_pB + B_outer + B_gtail) /
        ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    have hnorm :
        |E * smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n ((n : ℝ) * μh) - D| =
        ‖((E * smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n ((n : ℝ) * μh) : ℝ) : ℂ) -
          (D : ℂ)‖ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, hE_eq, hD_eq, ← mul_sub, ← integral_sub hg_int hm_int, norm_mul, norm_inv,
      show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]]
    calc (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, (g t - m t)‖
        ≤ (2 * Real.pi)⁻¹ *
            ((B_z4 + B_w6 + B_pB + B_outer + B_gtail) / ((n : ℝ) * Real.sqrt (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hint_diff_le (by positivity)
      _ = (2 * Real.pi)⁻¹ * (B_z4 + B_w6 + B_pB + B_outer + B_gtail) /
            ((n : ℝ) * Real.sqrt (n : ℝ)) := by ring
  have hratio : smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n ((n : ℝ) * μh) /
        (D * Real.exp (-((n : ℝ) * (h * μh - cgf id M.ν' h)))) - 1 =
      (E * smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n ((n : ℝ) * μh) - D) / D := by
    have hEinv : Real.exp (-((n : ℝ) * (h * μh - cgf id M.ν' h))) = E⁻¹ := Real.exp_neg _
    rw [hEinv]; field_simp [hD_pos.ne', hE_pos.ne']
  rw [hratio, abs_div, abs_of_pos hD_pos, div_eq_mul_inv,
    show D⁻¹ = Real.sqrt (2 * Real.pi * (n : ℝ) * σ2h) from inv_inv _]
  have hsqrt_le : Real.sqrt (2 * Real.pi * (n : ℝ) * σ2h) ≤
      Real.sqrt (4 * Real.pi) * Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hσ2_le, mul_nonneg Real.pi_pos.le hn_pos.le])
  have hB_nn : 0 ≤ B_z4 + B_w6 + B_pB + B_outer + B_gtail := by
    dsimp only [B_z4, B_w6, B_pB, B_outer, B_gtail]; positivity [P.ρ₃_pos]
  calc |E * smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n ((n : ℝ) * μh) - D| *
        Real.sqrt (2 * Real.pi * (n : ℝ) * σ2h)
      ≤ ((2 * Real.pi)⁻¹ * (B_z4 + B_w6 + B_pB + B_outer + B_gtail) /
            ((n : ℝ) * Real.sqrt (n : ℝ))) *
          (Real.sqrt (4 * Real.pi) * Real.sqrt (n : ℝ)) :=
        mul_le_mul hdiff_real hsqrt_le (Real.sqrt_nonneg _) (by positivity)
    _ = ((2 * Real.pi)⁻¹ * Real.sqrt (4 * Real.pi) *
          (B_z4 + B_w6 + B_pB + B_outer + B_gtail)) / (n : ℝ) := by
        field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
    _ ≤ Cclt / (n : ℝ) := by
        dsimp only [Cclt]
        exact div_le_div_of_nonneg_right (by linarith) hn_pos.le

/-- Joint uniform Cramér local CLT and global Chernoff upper bound for
`smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n`. -/
theorem stage2Density_cramer_local_clt_and_chernoff
    (M : GaussianMixtureTruncation ν t₀) (hpS : 1 / 2 < M.pS)
    (ht₀ : 0 < t₀) (hmean : ∫ x, x ∂ν = 0)
    (P : KmtTiltParams M.ν') :
    ∃ (h₂ Cclt Cup : ℝ), 0 < h₂ ∧ h₂ ≤ P.h₁ ∧ h₂ ≤ t₀ / 2 ∧ 0 < Cclt ∧ 0 < Cup ∧
      (∀ n : ℕ, 2 ≤ n → ∀ h : ℝ, |h| ≤ h₂ → ∀ x : ℝ,
        smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n x ≤
          (Cup / Real.sqrt (n : ℝ)) * Real.exp (-(h * x - (n : ℝ) * cgf id M.ν' h))) ∧
      (∀ n : ℕ, 2 ≤ n → ∀ h : ℝ, |h| ≤ h₂ →
        let μh := deriv (cgf id M.ν') h
        let σ2h := iteratedDeriv 2 (cgf id M.ν') h
        |smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n ((n : ℝ) * μh) /
          ((Real.sqrt (2 * Real.pi * (n : ℝ) * σ2h))⁻¹ *
            Real.exp (-((n : ℝ) * (h * μh - cgf id M.ν' h)))) - 1| ≤
          Cclt / (n : ℝ)) := by
  obtain ⟨h₂, hh₂_pos, hh₂_le1, hh₂_let, hp_win⟩ := exists_stage2_tilt_window M hpS ht₀ P
  obtain ⟨ρ₄, hρ₄_pos, hρ₄⟩ := stage2_tilted_fourth_moment_le M ht₀ hmean P
  obtain ⟨δ, C₄, hδ_pos, _hδ_le1, hC₄_pos, hcentral⟩ :=
    stage2_charFun_central_approx M ht₀ P hh₂_le1 hh₂_let hρ₄_pos hρ₄
  set q : ℝ := max (1 / 2) (1 - (1 / 2) * (1 - Real.exp (-(M.vS / 2) * δ ^ 2)))
  have hq_nn : 0 ≤ q := le_trans (by norm_num) (le_max_left _ _)
  have hq_lt1 : q < 1 := by
    refine max_lt (by norm_num) ?_
    have hexp_lt : Real.exp (-(M.vS / 2) * δ ^ 2) < 1 := by
      rw [Real.exp_lt_one_iff]; nlinarith [M.hvS_pos, sq_pos_of_pos hδ_pos]
    linarith
  obtain ⟨Cq, hCq_pos, hCq⟩ := exists_nat_mul_pow_le_div_sq hq_nn hq_lt1
  obtain ⟨Chalf, hChalf_pos, hChalf⟩ :=
    exists_nat_mul_pow_le_div_sq (r := 1 / 2) (by norm_num) (by norm_num)
  set rTail : ℝ := Real.exp (-(δ ^ 2 / 8))
  have hrTail_nn : 0 ≤ rTail := (Real.exp_pos _).le
  have hrTail_lt1 : rTail < 1 := by
    dsimp only [rTail]; rw [Real.exp_lt_one_iff]; nlinarith [sq_pos_of_pos hδ_pos]
  obtain ⟨Ctail, hCtail_pos, hCtail⟩ := exists_nat_mul_pow_le_div_sq hrTail_nn hrTail_lt1
  let B_outer : ℝ := Cq * Real.sqrt (Real.pi / (M.vS / 2))
  let B_pB : ℝ := 2 * δ * Chalf
  let B_z4 : ℝ := C₄ * 2048 * Real.sqrt (Real.pi * 32)
  let B_w6 : ℝ := (P.ρ₃ / 6) ^ 2 * 24576 * Real.sqrt (Real.pi * 16)
  let B_gtail : ℝ := Ctail * (1 + P.ρ₃ / 6) *
    (Real.sqrt (Real.pi * 8) + 512 * Real.sqrt (Real.pi * 16))
  let Cup : ℝ := (2 * Real.pi)⁻¹ * (Real.sqrt (Real.pi * 8) + B_pB + B_outer) + 1
  let Cclt : ℝ := (2 * Real.pi)⁻¹ * Real.sqrt (4 * Real.pi) *
    (B_z4 + B_w6 + B_pB + B_outer + B_gtail) + 1
  have hCup_pos : 0 < Cup := by
    have : 0 ≤ B_pB := by positivity
    have : 0 ≤ B_outer := by positivity
    dsimp only [Cup]; positivity
  have hCclt_pos : 0 < Cclt := by
    have : 0 ≤ B_z4 := by positivity
    have : 0 ≤ B_w6 := by positivity
    have : 0 ≤ B_pB := by positivity
    have : 0 ≤ B_outer := by positivity
    have : 0 ≤ B_gtail := by positivity [P.ρ₃_pos]
    dsimp only [Cclt]; positivity
  refine ⟨h₂, Cclt, Cup, hh₂_pos, hh₂_le1, hh₂_let, hCclt_pos, hCup_pos, ?_, ?_⟩
  · intro n hn h hh x
    exact stage2_chernoff_single M P hh₂_le1 hh₂_let hδ_pos hCq_pos hChalf_pos
      hp_win hcentral hCq hChalf hn hh x
  · intro n hn h hh
    exact stage2_local_clt_single M P hh₂_le1 hh₂_let hδ_pos hC₄_pos
      hCq_pos hChalf_pos hCtail_pos hp_win hcentral hCq hChalf hCtail hn hh

end LocalCLTMain

end ProbabilityTheory
