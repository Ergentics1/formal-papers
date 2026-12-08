module

public import PaperLib.Probability.SpikedSampleCovariance.EdgeKernel
public import PaperLib.Probability.SpikedSampleCovariance.EntryTruncation

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Outside-Support Eigenvalue Count Bound

This module establishes the Stage-0 mean bias transfer and the Stage-1 high-probability
sublinear upper bound on the number of eigenvalues of a standardized truncated bulk sample
covariance matrix exceeding the generalized Marchenko–Pastur upper bulk edge:

1. Elementary tail and asymptotic helpers in `ProbabilityTheory`
   (`exp_neg_le_factorial_div_pow`, `exists_exp_neg_rpow_le`, `tendsto_rpow_neg_zero`).
2. `ProbabilityTheory.stage0_mean_bias_le_of_residual_le`: Stage-0 Silverstein stability transfer
   from the Stage-0 residual bound `R_bd` to `‖E[m_n(z)] - m_k(z)‖ ≤ (2 * C_hi / η) * R_bd`.
3. `ProbabilityTheory.stage1_eigCount_highProb_bound`: for any `ε > 0`, eventually with
   probability at least `1 - C_p * (n k) ^ (-50)`, at most `C_N1 * (n k) ^ (13 / 20)` eigenvalues
   of the standardized truncated bulk sample covariance matrix exceed
   `generalizedMPBulkEdge c H + 3 * ε / 8`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### Section 1: Elementary tail and Stage-0 bias transfer helpers -/

/-- For `x > 0` and any `m : ℕ`, `exp (-x) ≤ m! / x ^ m`. -/
theorem exp_neg_le_factorial_div_pow (m : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ (Nat.factorial m : ℝ) / x ^ m := by
  have h1 : x ^ m / (Nat.factorial m : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x hx.le m
  have hpos : 0 < x ^ m / (Nat.factorial m : ℝ) :=
    div_pos (pow_pos hx m) (Nat.cast_pos.mpr (Nat.factorial_pos m))
  rw [Real.exp_neg]
  exact (inv_anti₀ hpos h1).trans_eq (inv_div _ _)

/-- Stretched-exponential tail is bounded by any negative polynomial power on `[1, ∞)`. -/
theorem exists_exp_neg_rpow_le {α β c₀ : ℝ} (hα : 0 < α) (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ x : ℝ, 1 ≤ x → Real.exp (-(c₀ * x ^ α)) ≤ C * x ^ (-β) := by
  let m : ℕ := Nat.ceil (β / α)
  refine ⟨(Nat.factorial m : ℝ) / c₀ ^ m,
    div_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) (pow_pos hc₀ m), fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have harg_pos : 0 < c₀ * x ^ α := mul_pos hc₀ (Real.rpow_pos_of_pos hx_pos α)
  have hm_ge : β ≤ (m : ℝ) * α := (div_le_iff₀ hα).mp (Nat.le_ceil _)
  calc Real.exp (-(c₀ * x ^ α))
      ≤ (Nat.factorial m : ℝ) / (c₀ * x ^ α) ^ m :=
        exp_neg_le_factorial_div_pow m harg_pos
    _ = ((Nat.factorial m : ℝ) / c₀ ^ m) * x ^ (-((m : ℝ) * α)) := by
        rw [mul_pow, div_mul_eq_div_div, div_eq_mul_inv,
          ← Real.rpow_natCast (x ^ α) m, ← Real.rpow_mul hx_pos.le,
          ← Real.rpow_neg hx_pos.le, mul_comm α]
    _ ≤ ((Nat.factorial m : ℝ) / c₀ ^ m) * x ^ (-β) := by
        refine mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg hm_ge)) ?_
        exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg hc₀.le m)

/-- For `n k → ∞` and `α > 0`, `(n k : ℝ) ^ (-α) → 0`. -/
theorem tendsto_rpow_neg_zero {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {α : ℝ}
    (hα : 0 < α) :
    Tendsto (fun k ↦ (n k : ℝ) ^ (-α)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hα).comp (tendsto_natCast_atTop_atTop.comp hn)

/-- **Stage-0 mean bias transfer**: if the Stage-0 Silverstein residual RHS `R_bd` satisfies
`R_bd ≤ min (1 / 2) ((z.im / 2) * c_m)` where `c_m` is the uniform `v`-independent lower bound on
`‖m̄‖`, then `‖E[m_n(z)] - m_k(z)‖ ≤ (2 * C_hi / η) * R_bd`. -/
theorem stage0_mean_bias_le_of_residual_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} [Nonempty (Fin p)] [Nonempty (Fin n)]
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef) {M4 B_ent : ℝ}
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} (hZ : IsStandardizedFourthMomentMatrix Z P M4)
    (hZ_bdd : ∀ ω i j, |Z ω i j| ≤ B_ent) (hB1 : 1 ≤ B_ent) (hM4 : 1 ≤ M4)
    {z : ℂ} (hz : 0 < z.im) {U c_hi Z_max η C_hi : ℝ}
    (hU0 : 0 ≤ U) (hB_U : ‖B‖ ≤ U) (hc_hi : (p : ℝ) / (n : ℝ) ≤ c_hi)
    (hz_le : ‖z‖ ≤ Z_max)
    (hη : 0 < η) (hC_hi : 0 < C_hi)
    (hstab : η ≤ 1 - silversteinStabFactor ((p : ℝ) / (n : ℝ))
      (B.spectralMeasure hB.isHermitian : Measure ℝ)
      (-(generalizedCompanionMPStieltjes ((p : ℝ) / (n : ℝ))
        (B.spectralMeasure hB.isHermitian : Measure ℝ) z)⁻¹))
    (hmk_hi : ‖generalizedCompanionMPStieltjes ((p : ℝ) / (n : ℝ))
      (B.spectralMeasure hB.isHermitian : Measure ℝ) z‖ ≤ C_hi)
    (hR_small :
      let R_bd := (‖z‖ ^ 2 / z.im ^ 2) * ‖B‖ *
        (Real.sqrt (4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ))) /
            (Real.sqrt (n : ℝ) * z.im) +
          (1 + 32 * burkholderEvenConst 1) / ((n : ℝ) * z.im))
      let c_m := min (1 / (2 * (U + 1))) (1 / (2 * (Z_max + 2 * c_hi * U)))
      R_bd ≤ min (1 / 2) ((z.im / 2) * c_m)) :
    let m : Ω → ℂ := fun ω ↦ resolventTransform
      ((Matrix.companionSampleCovariance B (Z ω)).spectralMeasure
        (Matrix.isHermitian_companionSampleCovariance hB (Z ω)) : Measure ℝ) z
    let mbar : ℂ := ∫ ω, m ω ∂P
    let mk := generalizedCompanionMPStieltjes ((p : ℝ) / (n : ℝ))
      (B.spectralMeasure hB.isHermitian : Measure ℝ) z
    ‖mbar - mk‖ ≤ (2 * C_hi / η) *
      ((‖z‖ ^ 2 / z.im ^ 2) * ‖B‖ *
        (Real.sqrt (4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ))) /
            (Real.sqrt (n : ℝ) * z.im) +
          (1 + 32 * burkholderEvenConst 1) / ((n : ℝ) * z.im))) := by
  intro m mbar mk
  set ck : ℝ := (p : ℝ) / (n : ℝ)
  set Hk : Measure ℝ := (B.spectralMeasure hB.isHermitian : Measure ℝ)
  have hck_nn : 0 ≤ ck := by positivity
  have hHk_cnp : IsCompactNonnegProbMeasure Hk :=
    isCompactNonnegProbMeasure_spectralMeasure_posSemidef hB
  have hHk_edge : upperSupportEdge Hk ≤ U := by
    rw [upperSupportEdge_spectralMeasure_posSemidef hB]; exact hB_U
  set Δ : ℂ :=
    1 + z * mbar - (ck : ℂ) * mbar * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * mbar) ∂Hk
  set R_bd : ℝ := (‖z‖ ^ 2 / z.im ^ 2) * ‖B‖ *
    (Real.sqrt (4 * quadMomentConst 0 * M4 * ck) / (Real.sqrt (n : ℝ) * z.im) +
      (1 + 32 * burkholderEvenConst 1) / ((n : ℝ) * z.im))
  set c_m : ℝ := min (1 / (2 * (U + 1))) (1 / (2 * (Z_max + 2 * c_hi * U)))
  have hΔ_le : ‖Δ‖ ≤ R_bd := silverstein_stage0_residual_bound hB hZ hZ_bdd hB1 hM4 hz
  have hR_half : R_bd ≤ 1 / 2 := hR_small.trans (min_le_left _ _)
  have hR_cm : R_bd ≤ (z.im / 2) * c_m := hR_small.trans (min_le_right _ _)
  have hmbar_lb1 : min (1 / (2 * (U + 1))) (1 / (2 * (‖z‖ + 2 * ck * U))) ≤ ‖mbar‖ :=
    norm_mbar_ge_of_residual_le_half hck_nn hHk_cnp hU0 hHk_edge rfl (hΔ_le.trans hR_half)
  have hcm_le : c_m ≤ ‖mbar‖ := by
    refine le_trans ?_ hmbar_lb1
    refine min_le_min le_rfl ?_
    have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hz (by
      have := Complex.abs_im_le_norm z; rwa [abs_of_pos hz] at this)
    have hden_pos : 0 < 2 * (‖z‖ + 2 * ck * U) := by positivity
    have hden_le : 2 * (‖z‖ + 2 * ck * U) ≤ 2 * (Z_max + 2 * c_hi * U) := by
      have h1 : ck * U ≤ c_hi * U := mul_le_mul_of_nonneg_right hc_hi hU0
      linarith
    exact one_div_le_one_div_of_le hden_pos hden_le
  have hΔ_stab : ‖Δ‖ ≤ (z.im / 2) * ‖mbar‖ :=
    (hΔ_le.trans hR_cm).trans (mul_le_mul_of_nonneg_left hcm_le (by positivity))
  have hmbar_im : 0 < mbar.im := (mean_companionStieltjes_props hB hZ.aemeasurable_entry hz).2.1
  have hdiff := norm_sub_generalizedCompanionMPStieltjes_le_of_mul_eq hck_nn hHk_cnp hz hmbar_im
    rfl hΔ_stab
  refine hdiff.trans ?_
  have hcoef : 2 * ‖mk‖ / (1 - silversteinStabFactor ck Hk (-mk⁻¹)) ≤ 2 * C_hi / η :=
    div_le_div₀ (by positivity) (by linarith) hη hstab
  exact mul_le_mul hcoef hΔ_le (norm_nonneg Δ) (by positivity)

/-! ### Section 2: Stage 1 outside-support eigenvalue count bound -/

/-- **Stage 1 high-probability eigenvalue count bound**: for any `ε > 0`, there exist constants
`C_N1, C_p > 0` such that eventually for all `k`, with probability at least
`1 - C_p * (n k) ^ (-50)`, the number of eigenvalues of the standardized truncated bulk sample
covariance matrix exceeding `generalizedMPBulkEdge c H + 3 * ε / 8` is at most
`C_N1 * (n k) ^ (13 / 20)`. -/
theorem stage1_eigCount_highProb_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
    [∀ k, Nonempty (Fin (n k))] {c M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hM₄ : 0 < M₄)
    {B : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} (hB_psd : ∀ k, (B k).PosSemidef)
    {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H)
    (hB_norm_lim : Tendsto (fun k ↦ ‖B k‖) atTop (𝓝 (upperSupportEdge H)))
    (hB_spec : Tendsto (fun k ↦ (B k).spectralMeasure (hB_psd k).isHermitian)
      atTop (𝓝 (⟨H, hH.isProbabilityMeasure⟩ : ProbabilityMeasure ℝ)))
    {X : Ω → ℕ × ℕ → ℝ} (hX : IsStandardizedFourthMomentIIDArray X P M₄)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (C_N1 C_p : ℝ), 0 < C_N1 ∧ 0 < C_p ∧
      ∀ᶠ k in atTop,
        P {ω | C_N1 * (n k : ℝ) ^ ((13 : ℝ) / 20) <
            (eigCountGt (Matrix.isHermitian_anisotropicSampleCovariance (B k)
              (stdTruncMatrix X P (p k) (n k) ω))
              (generalizedMPBulkEdge c H + 3 * ε / 8) : ℝ)} ≤
          ENNReal.ofReal (C_p * ((n k : ℝ) ^ 50)⁻¹) := by
  have hc : 0 < c := hS.aspectRatio_pos
  have hn_top : Tendsto n atTop atTop := hS.tendsto_sampleSize_atTop
  set b : ℝ := generalizedMPBulkEdge c H
  have hb_nn : 0 ≤ b := generalizedMPBulkEdge_nonneg hH hc.le
  set U : ℝ := upperSupportEdge H + 1
  have hU_pos : 0 < U := by linarith [hH.upperSupportEdge_nonneg]
  set K_ceil : ℕ := Nat.ceil c + 1
  set K : ℝ := max (b + ε + 1) (32 * (K_ceil : ℝ) * U + 1)
  have hK_ge_b : b + ε + 1 ≤ K := le_max_left _ _
  have hK_ge_op : 32 * (K_ceil : ℝ) * U + 1 ≤ K := le_max_right _ _
  have hK_pos : 0 < K := by linarith
  set a₀ : ℝ := b + ε / 8
  set a₁ : ℝ := b + 3 * ε / 8
  set δ : ℝ := ε / 4
  have hδ_pos : 0 < δ := by positivity
  have ha₁_pos : 0 < a₁ := by dsimp only [a₁]; linarith
  have ha₀δ : a₀ + δ = a₁ := by dsimp only [a₀, δ, a₁]; ring
  -- Apply outside-support Silverstein stability with `ε' = ε / 2` and `K' = K + 1`.
  let c_seq : ℕ → ℝ := fun k ↦ (p k : ℝ) / (n k : ℝ)
  let H_seq : ℕ → Measure ℝ :=
    fun k ↦ ((B k).spectralMeasure (hB_psd k).isHermitian : Measure ℝ)
  have hc_pos : ∀ k, 0 < c_seq k := fun k ↦
    div_pos (Nat.cast_pos.mpr (hS.featureDim_pos k)) (Nat.cast_pos.mpr (hS.sampleSize_pos k))
  have hH_seq : ∀ k, IsCompactNonnegProbMeasure (H_seq k) := fun k ↦
    isCompactNonnegProbMeasure_spectralMeasure_posSemidef (hB_psd k)
  have hu_lim :
      Tendsto (fun k ↦ upperSupportEdge (H_seq k)) atTop (𝓝 (upperSupportEdge H)) := by
    simpa only [H_seq, upperSupportEdge_spectralMeasure_posSemidef (hB_psd _)] using hB_norm_lim
  obtain ⟨η, c_low, C_hi, v_max, gap, hη, _, hC_hi, hv_max, _, hev_silv⟩ :=
    eventually_outside_support_silverstein_bounds hc_pos hc hS.tendsto_aspectRatio
      hH_seq hH hB_spec hu_lim (ε := ε / 2) (K := K + 1) (by positivity) (by linarith)
  -- Fixed Stage-0 / Stage-1 constants (independent of `k`)
  set M4' : ℝ := 32 * M₄ + 32
  have hM4'_ge1 : 1 ≤ M4' := by dsimp only [M4']; linarith
  set Z_max : ℝ := K + 3
  have hZ_max_pos : 0 < Z_max := by dsimp only [Z_max]; linarith
  set c_hi : ℝ := c + 1
  have hc_hi_pos : 0 < c_hi := by dsimp only [c_hi]; linarith
  set C_res_num : ℝ :=
    Real.sqrt (4 * quadMomentConst 0 * M4' * c_hi) + (1 + 32 * burkholderEvenConst 1)
  have hC_res_num_pos : 0 < C_res_num := by
    have h1 := burkholderEvenConst_pos 1
    dsimp only [C_res_num]; positivity
  set C_res : ℝ := Z_max ^ 2 * U * C_res_num
  have hC_res_pos : 0 < C_res := by positivity
  set C_bias : ℝ := (2 * C_hi / η) * C_res
  have hC_bias_pos : 0 < C_bias := by positivity
  set c_m : ℝ := min (1 / (2 * (U + 1))) (1 / (2 * (Z_max + 2 * c_hi * U)))
  have hc_m_pos : 0 < c_m := lt_min (by positivity) (by positivity)
  set C_N1 : ℝ :=
    (K + 2) * (20 * (8 * (1 + C_bias) + 6 / δ ^ 8))
  have hC_N1_pos : 0 < C_N1 := by positivity
  set C_p : ℝ := 2 * (K_ceil : ℝ) + 1
  have hC_p_pos : 0 < C_p := by positivity
  refine ⟨C_N1, C_p, hC_N1_pos, hC_p_pos, ?_⟩
  -- Gather all `∀ᶠ k` conditions
  have hev_B : ∀ᶠ k in atTop, ‖B k‖ ≤ U := by
    have h := hB_norm_lim.eventually (Iio_mem_nhds (show upperSupportEdge H < U by
      dsimp only [U]; linarith))
    exact h.mono fun k hk ↦ hk.le
  have hev_c : ∀ᶠ k in atTop, c_seq k ≤ c_hi := by
    have h := hS.tendsto_aspectRatio.eventually (Iio_mem_nhds (show c < c_hi by
      dsimp only [c_hi]; linarith))
    exact h.mono fun k hk ↦ hk.le
  have hev_var : ∀ᶠ k in atTop, 1 / 2 ≤ truncVar X P (n k) :=
    (tendsto_truncVar_one hX hS.sampleSize_pos hn_top).eventually
      (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hev_mean : ∀ᶠ k in atTop, |truncMean X P (n k)| ≤ 1 := by
    filter_upwards [(tendsto_truncMean_zero hX hS.sampleSize_pos hn_top).eventually
      (Metric.ball_mem_nhds 0 zero_lt_one)] with k hk
    simpa [Real.dist_eq] using hk.le
  have hev_op := eventually_measure_l2_opNorm_stdTruncMatrix_gt_le hS hX 50
  -- Stretched-exponential tail constant (avoids huge literal factorials in context)
  obtain ⟨C_exp, hC_exp_pos, hC_exp⟩ :=
    exists_exp_neg_rpow_le (α := (1 : ℝ) / 5) (β := 52) (c₀ := 1 / 4)
      (by norm_num) (by norm_num)
  -- Asymptotic inequalities for powers of `n k`
  have hev_v0_le :
      ∀ᶠ k in atTop, (n k : ℝ) ^ (-(1 : ℝ) / 20) ≤ min (1 / 3) (v_max / 2) := by
    have hpos : (0 : ℝ) < min (1 / 3) (v_max / 2) := lt_min (by norm_num) (half_pos hv_max)
    have h := (tendsto_rpow_neg_zero hn_top (show (0 : ℝ) < 1 / 20 by norm_num)).eventually
      (Iio_mem_nhds hpos)
    exact h.mono fun k hk ↦ by rw [show -(1 : ℝ) / 20 = -((1 : ℝ) / 20) by ring]; exact hk.le
  have hev_res_half : ∀ᶠ k in atTop, C_res * (n k : ℝ) ^ (-(7 : ℝ) / 20) ≤ 1 / 2 := by
    have hpos : C_res * 0 < (1 / 2 : ℝ) := by rw [mul_zero]; norm_num
    have h := ((tendsto_rpow_neg_zero hn_top (show (0 : ℝ) < 7 / 20 by norm_num)).const_mul
      C_res).eventually (Iio_mem_nhds hpos)
    exact h.mono fun k hk ↦ by rw [show -(7 : ℝ) / 20 = -((7 : ℝ) / 20) by ring]; exact hk.le
  have hev_res_cm : ∀ᶠ k in atTop, C_res * (n k : ℝ) ^ (-(3 : ℝ) / 10) ≤ c_m / 2 := by
    have hpos : C_res * 0 < c_m / 2 := by rw [mul_zero]; exact half_pos hc_m_pos
    have h := ((tendsto_rpow_neg_zero hn_top (show (0 : ℝ) < 3 / 10 by norm_num)).const_mul
      C_res).eventually (Iio_mem_nhds hpos)
    exact h.mono fun k hk ↦ by rw [show -(3 : ℝ) / 10 = -((3 : ℝ) / 10) by ring]; exact hk.le
  have hev_tail : ∀ᶠ k in atTop,
      16 * (K + 2) * C_exp * (n k : ℝ) ^ (-(39 : ℝ) / 20) ≤ 1 := by
    set C_t : ℝ := 16 * (K + 2) * C_exp
    have hpos : C_t * 0 < (1 : ℝ) := by rw [mul_zero]; norm_num
    have h := ((tendsto_rpow_neg_zero hn_top (show (0 : ℝ) < 39 / 20 by norm_num)).const_mul
      C_t).eventually (Iio_mem_nhds hpos)
    exact h.mono fun k hk ↦ by
      rw [show -(39 : ℝ) / 20 = -((39 : ℝ) / 20) by ring]
      exact hk.le
  filter_upwards [hev_silv, hev_B, hev_c, hev_var, hev_mean, hev_op,
    hev_v0_le, hev_res_half, hev_res_cm, hev_tail]
    with k hsilv_k hBk_U hck_le hvar_k hmean_k hop_k hv0_le hres_half hres_cm htail_k
  rcases hsilv_k with ⟨hsupp_k, hsilv_pts⟩
  have hn_posN : 0 < n k := hS.sampleSize_pos k
  have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr hn_posN
  have hn_ge1 : (1 : ℝ) ≤ n k := by exact_mod_cast hn_posN
  set v₀ : ℝ := (n k : ℝ) ^ (-(1 : ℝ) / 20)
  have hv0_pos : 0 < v₀ := Real.rpow_pos_of_pos hn_pos _
  have hv0_le_third : v₀ ≤ 1 / 3 := hv0_le.trans (min_le_left _ _)
  have hv0_le_vmax : 2 * v₀ ≤ v_max := by linarith [hv0_le.trans (min_le_right _ _)]
  set t_fluc : ℝ := (n k : ℝ) ^ (-(7 : ℝ) / 20)
  have ht_pos : 0 < t_fluc := Real.rpow_pos_of_pos hn_pos _
  set Zk : Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ := stdTruncMatrix X P (p k) (n k)
  have hZk : IsStandardizedFourthMomentMatrix Zk P M4' :=
    isStandardizedFourthMomentMatrix_stdTruncMatrix hX hn_posN hvar_k hmean_k
  have hL1 : 1 ≤ truncLevel (n k) := truncLevel_ge_one hn_posN
  have hBent_ge1 : 1 ≤ 4 * truncLevel (n k) := by linarith
  have hZk_bdd : ∀ ω i j, |Zk ω i j| ≤ 4 * truncLevel (n k) := fun ω i j ↦ by
    simpa [Zk, stdTruncMatrix_apply] using
      abs_stdTruncEntry_le hn_posN hvar_k (hmean_k.trans hL1) (X ω (i.val, j.val))
  -- Grid parameters covering `(a₁, K]`
  set M_k : ℕ := Nat.ceil ((K - a₁) / (2 * v₀)) + 1
  let u_grid : ℕ → ℝ := fun l ↦ a₁ + (2 * (l : ℝ) + 1) * v₀
  let z_grid : ℕ → ℕ → ℂ := fun l j ↦
    (u_grid l : ℂ) + ((Real.sqrt ((j : ℝ) + 1) * v₀ : ℝ) : ℂ) * I
  have hcover_k : K ≤ a₁ + 2 * (M_k : ℝ) * v₀ := by
    have h1 :
        (K - a₁) / (2 * v₀) ≤ (Nat.ceil ((K - a₁) / (2 * v₀)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((K - a₁) / (2 * v₀)) : ℝ) ≤ (M_k : ℝ) := by
      dsimp only [M_k]; push_cast; linarith
    have h3 : K - a₁ ≤ (M_k : ℝ) * (2 * v₀) :=
      (div_le_iff₀ (by positivity)).mp (h1.trans h2)
    linarith
  have hMk_mul_v0 : (M_k : ℝ) * v₀ ≤ K + 2 := by
    have hKa₁_pos : 0 ≤ (K - a₁) / (2 * v₀) :=
      div_nonneg (by dsimp only [a₁]; linarith) (by positivity)
    have hceil_lt : (Nat.ceil ((K - a₁) / (2 * v₀)) : ℝ) < (K - a₁) / (2 * v₀) + 1 :=
      Nat.ceil_lt_add_one hKa₁_pos
    have hMk_le : (M_k : ℝ) ≤ (K - a₁) / (2 * v₀) + 2 := by
      dsimp only [M_k]; push_cast; linarith
    calc (M_k : ℝ) * v₀ ≤ ((K - a₁) / (2 * v₀) + 2) * v₀ :=
          mul_le_mul_of_nonneg_right hMk_le hv0_pos.le
      _ = (K - a₁) / 2 + 2 * v₀ := by field_simp [hv0_pos.ne']
      _ ≤ K + 2 := by linarith
  -- Stage-0 bias bound at every grid point `(l, j)` with `l < M_k` and `j < 4`
  have hbias_pt (l : ℕ) (hl : l ∈ Finset.range M_k) (j : ℕ) (hj : j ∈ Finset.range 4) :
      let z := z_grid l j
      let m : Ω → ℂ := fun ω ↦ resolventTransform
        ((Matrix.companionSampleCovariance (B k) (Zk ω)).spectralMeasure
          (Matrix.isHermitian_companionSampleCovariance (hB_psd k) (Zk ω)) : Measure ℝ) z
      ‖(∫ ω, m ω ∂P) - generalizedCompanionMPStieltjes (c_seq k) (H_seq k) z‖ ≤
        C_bias * t_fluc := by
    intro z m
    set vj : ℝ := Real.sqrt ((j : ℝ) + 1) * v₀
    have hj_le3 : (j : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsq_ge1 : 1 ≤ Real.sqrt ((j : ℝ) + 1) :=
      Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have hsq_le2 : Real.sqrt ((j : ℝ) + 1) ≤ 2 := by
      calc Real.sqrt ((j : ℝ) + 1) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by linarith)
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hvj_ge : v₀ ≤ vj := by
      simpa [vj] using mul_le_mul_of_nonneg_right hsq_ge1 hv0_pos.le
    have hvj_le : vj ≤ 2 * v₀ := mul_le_mul_of_nonneg_right hsq_le2 hv0_pos.le
    have hvj_pos : 0 < vj := lt_of_lt_of_le hv0_pos hvj_ge
    have hz_im : z.im = vj := by simp [z, z_grid, vj]
    have hz_pos : 0 < z.im := by rw [hz_im]; exact hvj_pos
    have hu_ge : b + (ε / 2) / 2 ≤ u_grid l := by
      dsimp only [u_grid, a₁]
      have : (0 : ℝ) ≤ (2 * (l : ℝ) + 1) * v₀ := by positivity
      linarith
    have hu_le : u_grid l ≤ K + 1 := by
      have hl_le : (l : ℝ) ≤ (Nat.ceil ((K - a₁) / (2 * v₀)) : ℝ) := by
        have : l < Nat.ceil ((K - a₁) / (2 * v₀)) + 1 := Finset.mem_range.mp hl
        exact_mod_cast Nat.lt_succ_iff.mp this
      have hKa₁_nn : 0 ≤ (K - a₁) / (2 * v₀) :=
        div_nonneg (by dsimp only [a₁]; linarith) (by positivity)
      have hceil_lt := Nat.ceil_lt_add_one hKa₁_nn
      have h2lv : 2 * (l : ℝ) * v₀ ≤ K - a₁ + 2 * v₀ := by
        have h1 : (l : ℝ) ≤ (K - a₁) / (2 * v₀) + 1 := hl_le.trans hceil_lt.le
        calc 2 * (l : ℝ) * v₀ = (l : ℝ) * (2 * v₀) := by ring
          _ ≤ ((K - a₁) / (2 * v₀) + 1) * (2 * v₀) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = K - a₁ + 2 * v₀ := by field_simp [hv0_pos.ne']
      dsimp only [u_grid]
      linarith
    have hsilv_lj :=
      hsilv_pts (u_grid l) ⟨hu_ge, hu_le⟩ vj ⟨hvj_pos, hvj_le.trans hv0_le_vmax⟩
    have hz_norm : ‖z‖ ≤ Z_max := by
      have hre : ‖(u_grid l : ℂ)‖ ≤ K + 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by dsimp only [u_grid]; positivity)]
        exact hu_le
      have him : ‖((vj : ℂ) * I)‖ ≤ 2 := by
        rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hvj_pos.le]
        linarith
      calc ‖z‖ ≤ ‖(u_grid l : ℂ)‖ + ‖(vj : ℂ) * I‖ := norm_add_le _ _
        _ ≤ (K + 1) + 2 := add_le_add hre him
        _ = Z_max := by dsimp only [Z_max]; ring
    -- Bound the Stage-0 residual RHS by `C_res * t_fluc`
    set R_bd : ℝ := (‖z‖ ^ 2 / z.im ^ 2) * ‖B k‖ *
      (Real.sqrt (4 * quadMomentConst 0 * M4' * c_seq k) / (Real.sqrt (n k : ℝ) * z.im) +
        (1 + 32 * burkholderEvenConst 1) / ((n k : ℝ) * z.im))
    have hR_le : R_bd ≤ C_res * t_fluc := by
      have hsqrt_le : Real.sqrt (n k : ℝ) ≤ (n k : ℝ) := by
        calc Real.sqrt (n k : ℝ) ≤ Real.sqrt ((n k : ℝ) ^ 2) :=
              Real.sqrt_le_sqrt (by rw [sq]; exact le_mul_of_one_le_right hn_pos.le hn_ge1)
          _ = (n k : ℝ) := Real.sqrt_sq hn_pos.le
      have hterm1 :
          Real.sqrt (4 * quadMomentConst 0 * M4' * c_seq k) / (Real.sqrt (n k : ℝ) * z.im) ≤
            Real.sqrt (4 * quadMomentConst 0 * M4' * c_hi) / (Real.sqrt (n k : ℝ) * v₀) := by
        refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
        · exact Real.sqrt_le_sqrt (by
            have hq := (quadMomentConst_pos 0).le
            gcongr)
        · rw [hz_im]; gcongr
      have hterm2 :
          (1 + 32 * burkholderEvenConst 1) / ((n k : ℝ) * z.im) ≤
            (1 + 32 * burkholderEvenConst 1) / (Real.sqrt (n k : ℝ) * v₀) := by
        have hb1 := (burkholderEvenConst_pos 1).le
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        rw [hz_im]
        exact mul_le_mul hsqrt_le hvj_ge hv0_pos.le hn_pos.le
      have hsum_le :
          Real.sqrt (4 * quadMomentConst 0 * M4' * c_seq k) / (Real.sqrt (n k : ℝ) * z.im) +
              (1 + 32 * burkholderEvenConst 1) / ((n k : ℝ) * z.im) ≤
            C_res_num / (Real.sqrt (n k : ℝ) * v₀) := by
        calc Real.sqrt (4 * quadMomentConst 0 * M4' * c_seq k) / (Real.sqrt (n k : ℝ) * z.im) +
              (1 + 32 * burkholderEvenConst 1) / ((n k : ℝ) * z.im)
            ≤ Real.sqrt (4 * quadMomentConst 0 * M4' * c_hi) / (Real.sqrt (n k : ℝ) * v₀) +
                (1 + 32 * burkholderEvenConst 1) / (Real.sqrt (n k : ℝ) * v₀) :=
              add_le_add hterm1 hterm2
          _ = C_res_num / (Real.sqrt (n k : ℝ) * v₀) := by
              dsimp only [C_res_num]; ring
      have hpow_eq : (Real.sqrt (n k : ℝ) * v₀ ^ 3)⁻¹ = t_fluc := by
        rw [Real.sqrt_eq_rpow]
        dsimp only [v₀, t_fluc]
        rw [← Real.rpow_natCast ((n k : ℝ) ^ (-(1 : ℝ) / 20)) 3, ← Real.rpow_mul hn_pos.le,
          ← Real.rpow_add hn_pos, ← Real.rpow_neg hn_pos.le]
        congr 1; norm_num
      have hinv_z : ‖z‖ ^ 2 / z.im ^ 2 ≤ Z_max ^ 2 / v₀ ^ 2 := by
        rw [hz_im]
        exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg z) hz_norm 2)
          (by positivity) (pow_le_pow_left₀ hv0_pos.le hvj_ge 2)
      calc R_bd ≤ (Z_max ^ 2 / v₀ ^ 2) * U * (C_res_num / (Real.sqrt (n k : ℝ) * v₀)) := by
            refine mul_le_mul (mul_le_mul hinv_z hBk_U (norm_nonneg _) (by positivity))
              hsum_le (by
                have hb1 := (burkholderEvenConst_pos 1).le
                exact add_nonneg (by positivity) (by positivity)) (by positivity)
        _ = C_res * (Real.sqrt (n k : ℝ) * v₀ ^ 3)⁻¹ := by
            dsimp only [C_res]; field_simp [hv0_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
        _ = C_res * t_fluc := by rw [hpow_eq]
    have hR_small : R_bd ≤ min (1 / 2) ((z.im / 2) * c_m) := by
      refine le_min (hR_le.trans hres_half) ?_
      have hrat : t_fluc = v₀ * (n k : ℝ) ^ (-(3 : ℝ) / 10) := by
        dsimp only [t_fluc, v₀]
        rw [← Real.rpow_add hn_pos]; congr 1; norm_num
      calc R_bd ≤ C_res * t_fluc := hR_le
        _ = v₀ * (C_res * (n k : ℝ) ^ (-(3 : ℝ) / 10)) := by rw [hrat]; ring
        _ ≤ z.im * (c_m / 2) := by
            rw [hz_im]
            exact mul_le_mul hvj_ge hres_cm (by positivity) hvj_pos.le
        _ = (z.im / 2) * c_m := by ring
    have hbias := stage0_mean_bias_le_of_residual_le (hB_psd k) hZk hZk_bdd hBent_ge1 hM4'_ge1
      hz_pos hU_pos.le hBk_U hck_le hz_norm hη hC_hi hsilv_lj.1 hsilv_lj.2.2.1 hR_small
    dsimp only [C_bias]
    rw [mul_assoc]
    exact hbias.trans
      (mul_le_mul_of_nonneg_left hR_le (div_nonneg (mul_nonneg zero_le_two hC_hi.le) hη.le))
  -- Define bad event sets for the union bound
  let E_op : Set Ω :=
    {ω | 32 * (K_ceil : ℝ) < ‖((n k : ℝ)⁻¹) • (Zk ω * (Zk ω)ᵀ)‖}
  let E_st : ℕ → ℕ → Set Ω := fun l j ↦
    {ω | t_fluc ≤ ‖resolventTransform
        ((Matrix.companionSampleCovariance (B k) (Zk ω)).spectralMeasure
          (Matrix.isHermitian_companionSampleCovariance (hB_psd k) (Zk ω)) : Measure ℝ)
        (z_grid l j) -
      ∫ ω', resolventTransform
        ((Matrix.companionSampleCovariance (B k) (Zk ω')).spectralMeasure
          (Matrix.isHermitian_companionSampleCovariance (hB_psd k) (Zk ω')) : Measure ℝ)
        (z_grid l j) ∂P‖}
  let E_bad : Set Ω := E_op ∪ ⋃ l ∈ Finset.range M_k, ⋃ j ∈ Finset.range 4, E_st l j
  -- Outside `E_bad`, the deterministic grid kernel gives `eigCountGt ≤ C_N1 * n^(13/20)`
  have hsub_bad :
      {ω | C_N1 * (n k : ℝ) ^ ((13 : ℝ) / 20) <
          (eigCountGt
            (Matrix.isHermitian_anisotropicSampleCovariance (B k) (Zk ω)) a₁ : ℝ)} ⊆
        E_bad := by
    intro ω hω
    by_contra hnot
    have hnot_op : ω ∉ E_op := fun h ↦ hnot (Or.inl h)
    have hnot_st : ∀ l ∈ Finset.range M_k, ∀ j ∈ Finset.range 4, ω ∉ E_st l j :=
      fun l hl j hj h ↦ hnot (Or.inr (Set.mem_biUnion hl (Set.mem_biUnion hj h)))
    have hop_le :
        ‖((n k : ℝ)⁻¹) • (Zk ω * (Zk ω)ᵀ)‖ ≤ 32 * (K_ceil : ℝ) := not_lt.mp hnot_op
    have hcomp_op : ‖Matrix.companionSampleCovariance (B k) (Zk ω)‖ ≤ K := by
      rw [l2_opNorm_companionSampleCovariance_eq_anisotropic (hB_psd k)]
      calc ‖Matrix.anisotropicSampleCovariance (B k) (Zk ω)‖
          ≤ ‖B k‖ * ‖((n k : ℝ)⁻¹) • (Zk ω * (Zk ω)ᵀ)‖ :=
            l2_opNorm_anisotropicSampleCovariance_le_mul (hB_psd k) (Zk ω)
        _ ≤ U * (32 * (K_ceil : ℝ)) :=
            mul_le_mul hBk_U hop_le (norm_nonneg _) hU_pos.le
        _ ≤ K := by linarith
    have herr_all : ∀ l ∈ Finset.range M_k, ∀ j ∈ Finset.range (3 + 1),
        let u := a₁ + (2 * (l : ℝ) + 1) * v₀
        ‖resolventTransform
            ((Matrix.companionSampleCovariance (B k) (Zk ω)).spectralMeasure
              (Matrix.isHermitian_companionSampleCovariance (hB_psd k) (Zk ω)) : Measure ℝ)
            ((u : ℂ) + ((Real.sqrt ((j : ℝ) + 1) * v₀ : ℝ) : ℂ) * I) -
          resolventTransform (generalizedCompanionMPMeasure (c_seq k) (H_seq k))
            ((u : ℂ) + ((Real.sqrt ((j : ℝ) + 1) * v₀ : ℝ) : ℂ) * I)‖ ≤
          (1 + C_bias) * t_fluc := by
      intro l hl j hj u
      have hfluc_lt : ‖resolventTransform
            ((Matrix.companionSampleCovariance (B k) (Zk ω)).spectralMeasure
              (Matrix.isHermitian_companionSampleCovariance (hB_psd k) (Zk ω)) : Measure ℝ)
            (z_grid l j) -
          ∫ ω', resolventTransform
            ((Matrix.companionSampleCovariance (B k) (Zk ω')).spectralMeasure
              (Matrix.isHermitian_companionSampleCovariance (hB_psd k) (Zk ω')) : Measure ℝ)
            (z_grid l j) ∂P‖ < t_fluc := not_le.mp (hnot_st l hl j hj)
      have hz_im_pos : 0 < (z_grid l j).im := by
        simp only [z_grid, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
        exact mul_pos (Real.sqrt_pos.mpr (by positivity)) hv0_pos
      have hres_eq : resolventTransform (generalizedCompanionMPMeasure (c_seq k) (H_seq k))
            (z_grid l j) = generalizedCompanionMPStieltjes (c_seq k) (H_seq k) (z_grid l j) :=
        resolventTransform_generalizedCompanionMPMeasure (hc_pos k).le (hH_seq k) hz_im_pos
      have htri := norm_sub_le_norm_sub_add_norm_sub
        (resolventTransform
          ((Matrix.companionSampleCovariance (B k) (Zk ω)).spectralMeasure
            (Matrix.isHermitian_companionSampleCovariance (hB_psd k) (Zk ω)) : Measure ℝ)
          (z_grid l j))
        (∫ ω', resolventTransform
          ((Matrix.companionSampleCovariance (B k) (Zk ω')).spectralMeasure
            (Matrix.isHermitian_companionSampleCovariance (hB_psd k) (Zk ω')) : Measure ℝ)
          (z_grid l j) ∂P)
        (generalizedCompanionMPStieltjes (c_seq k) (H_seq k) (z_grid l j))
      have hbias_lj := hbias_pt l hl j hj
      dsimp only at hbias_lj
      change ‖resolventTransform _ (z_grid l j) -
        resolventTransform (generalizedCompanionMPMeasure (c_seq k) (H_seq k)) (z_grid l j)‖ ≤ _
      rw [hres_eq]
      linarith
    have hsupp_ae : ∀ᵐ s ∂generalizedCompanionMPMeasure (c_seq k) (H_seq k), s ≤ a₀ := by
      refine ae_le_of_support_subset_Icc ?_
      simpa only [a₀, div_div, show (2 : ℝ) * 4 = 8 by norm_num] using hsupp_k
    have := isProbabilityMeasure_generalizedCompanionMPMeasure (hc_pos k).le (hH_seq k)
    have hcnt := eigCountGt_le_of_grid_stieltjes_err
      (Matrix.posSemidef_companionSampleCovariance (hB_psd k) (Zk ω)) hcomp_op 3 M_k
      hsupp_ae hδ_pos hv0_pos ha₀δ.le hcover_k herr_all
    have hcnt_eq : eigCountGt (Matrix.isHermitian_anisotropicSampleCovariance (B k) (Zk ω)) a₁ =
        eigCountGt (Matrix.isHermitian_companionSampleCovariance (hB_psd k) (Zk ω)) a₁ :=
      eigCountGt_anisotropicSampleCovariance_eq_companion (hB_psd k) (Zk ω) ha₁_pos
    have hv0_pow7 : v₀ ^ 7 = t_fluc := by
      dsimp only [v₀, t_fluc]
      rw [← Real.rpow_natCast ((n k : ℝ) ^ (-(1 : ℝ) / 20)) 7, ← Real.rpow_mul hn_pos.le]
      congr 1; norm_num
    have hn_tfluc : (n k : ℝ) * t_fluc = (n k : ℝ) ^ ((13 : ℝ) / 20) := by
      calc (n k : ℝ) * t_fluc
          = (n k : ℝ) ^ (1 : ℝ) * (n k : ℝ) ^ (-(7 : ℝ) / 20) := by rw [Real.rpow_one]
        _ = (n k : ℝ) ^ ((13 : ℝ) / 20) := by rw [← Real.rpow_add hn_pos]; congr 1; norm_num
    have hcnt_le : (eigCountGt (Matrix.isHermitian_anisotropicSampleCovariance (B k) (Zk ω)) a₁ :
        ℝ) ≤ C_N1 * (n k : ℝ) ^ ((13 : ℝ) / 20) := by
      rw [hcnt_eq]
      refine hcnt.trans ?_
      have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
      rw [show 2 * 3 + 1 = 7 by norm_num, show 2 * 3 + 2 = 8 by norm_num, Nat.cast_ofNat, hfac3,
        hv0_pow7]
      have hrew :
          (M_k : ℝ) * (((3 + 1 : ℝ) * (3 + 2 : ℝ)) * (n k : ℝ) * v₀ *
            ((2 : ℝ) ^ 3 * ((1 + C_bias) * t_fluc) + 6 * t_fluc / δ ^ 8)) =
          ((M_k : ℝ) * v₀) * (20 * (8 * (1 + C_bias) + 6 / δ ^ 8)) *
            ((n k : ℝ) * t_fluc) := by
        ring
      rw [hrew, hn_tfluc]
      have hpos2 : 0 ≤ 20 * (8 * (1 + C_bias) + 6 / δ ^ 8) := by positivity
      dsimp only [C_N1]
      gcongr
    exact not_lt.mpr hcnt_le hω
  -- Bound the probability of each Stieltjes bad event via McDiarmid
  have hP_st (l : ℕ) (j : ℕ) :
      P (E_st l j) ≤ ENNReal.ofReal (4 * C_exp * (n k : ℝ) ^ (-(52 : ℝ))) := by
    have hvj_ge : v₀ ≤ (z_grid l j).im := by
      simp only [z_grid, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
      have hsq1 : 1 ≤ Real.sqrt ((j : ℝ) + 1) :=
        Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
      simpa using mul_le_mul_of_nonneg_right hsq1 hv0_pos.le
    have hz_im_pos : 0 < (z_grid l j).im := lt_of_lt_of_le hv0_pos hvj_ge
    have hmc := measureReal_norm_resolventTransform_companionSampleCovariance_sub_mean_ge_le
      (hB_psd k) hZk.aemeasurable_entry hZk.iIndepFun hz_im_pos.ne' ht_pos.le
    have hexp_arg : (1 / 4 : ℝ) * (n k : ℝ) ^ ((1 : ℝ) / 5) ≤
        (n k : ℝ) * (z_grid l j).im ^ 2 * t_fluc ^ 2 / 4 := by
      have hv_sq : v₀ ^ 2 ≤ (z_grid l j).im ^ 2 := pow_le_pow_left₀ hv0_pos.le hvj_ge 2
      have hprod : (n k : ℝ) * v₀ ^ 2 * t_fluc ^ 2 = (n k : ℝ) ^ ((1 : ℝ) / 5) := by
        dsimp only [v₀, t_fluc]
        rw [← Real.rpow_natCast ((n k : ℝ) ^ (-(1 : ℝ) / 20)) 2,
          ← Real.rpow_natCast ((n k : ℝ) ^ (-(7 : ℝ) / 20)) 2,
          ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hn_pos.le]
        calc (n k : ℝ) * (n k : ℝ) ^ (-(1 : ℝ) / 20 * (2 : ℕ)) *
              (n k : ℝ) ^ (-(7 : ℝ) / 20 * (2 : ℕ))
            = (n k : ℝ) ^ (1 : ℝ) * (n k : ℝ) ^ (-(1 : ℝ) / 20 * (2 : ℕ)) *
                (n k : ℝ) ^ (-(7 : ℝ) / 20 * (2 : ℕ)) := by rw [Real.rpow_one]
          _ = (n k : ℝ) ^ ((1 : ℝ) / 5) := by
              rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; norm_num
      rw [← hprod, one_div_mul_eq_div]
      gcongr
    have hexp_le : Real.exp (-(n k : ℝ) * (z_grid l j).im ^ 2 * t_fluc ^ 2 / 4) ≤
        C_exp * (n k : ℝ) ^ (-(52 : ℝ)) := by
      calc Real.exp (-(n k : ℝ) * (z_grid l j).im ^ 2 * t_fluc ^ 2 / 4)
          = Real.exp (-((n k : ℝ) * (z_grid l j).im ^ 2 * t_fluc ^ 2 / 4)) := by ring_nf
        _ ≤ Real.exp (-((1 / 4 : ℝ) * (n k : ℝ) ^ ((1 : ℝ) / 5))) :=
            Real.exp_le_exp.mpr (neg_le_neg hexp_arg)
        _ ≤ C_exp * (n k : ℝ) ^ (-(52 : ℝ)) := hC_exp (n k : ℝ) hn_ge1
    have hreal_le : P.real (E_st l j) ≤
        4 * C_exp * (n k : ℝ) ^ (-(52 : ℝ)) := by
      refine hmc.trans ?_
      calc 4 * Real.exp (-(n k : ℝ) * (z_grid l j).im ^ 2 * t_fluc ^ 2 / 4)
          ≤ 4 * (C_exp * (n k : ℝ) ^ (-(52 : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_le (by norm_num)
        _ = 4 * C_exp * (n k : ℝ) ^ (-(52 : ℝ)) := by ring
    rw [← ENNReal.ofReal_toReal (measure_ne_top P (E_st l j))]
    exact ENNReal.ofReal_le_ofReal (by simpa [Measure.real] using hreal_le)
  -- Combine operator-norm tail and union bound over all `4 * M_k` grid points
  have hP_union :
      P (⋃ l ∈ Finset.range M_k, ⋃ j ∈ Finset.range 4, E_st l j) ≤
        ENNReal.ofReal (((n k : ℝ) ^ 50)⁻¹) := by
    set p_one : ℝ := 4 * C_exp * (n k : ℝ) ^ (-(52 : ℝ))
    have hp_one_nn : 0 ≤ p_one := by positivity
    calc P (⋃ l ∈ Finset.range M_k, ⋃ j ∈ Finset.range 4, E_st l j)
        ≤ ∑ l ∈ Finset.range M_k, P (⋃ j ∈ Finset.range 4, E_st l j) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ l ∈ Finset.range M_k, ∑ j ∈ Finset.range 4, P (E_st l j) :=
          Finset.sum_le_sum fun l _ ↦ measure_biUnion_finset_le _ _
      _ ≤ ∑ _l ∈ Finset.range M_k, ∑ _j ∈ Finset.range 4, ENNReal.ofReal p_one :=
          Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun j _ ↦ hP_st l j
      _ = ENNReal.ofReal ((M_k : ℝ) * (4 * p_one)) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]
          rw [← ENNReal.ofReal_natCast M_k, ← ENNReal.ofReal_ofNat 4,
            ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg M_k)]
      _ ≤ ENNReal.ofReal (((n k : ℝ) ^ 50)⁻¹) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hMk_le : (M_k : ℝ) ≤ (K + 2) * (n k : ℝ) ^ ((1 : ℝ) / 20) := by
            have hv0_inv : v₀⁻¹ = (n k : ℝ) ^ ((1 : ℝ) / 20) := by
              dsimp only [v₀]; rw [← Real.rpow_neg hn_pos.le]; congr 1; norm_num
            calc (M_k : ℝ) = ((M_k : ℝ) * v₀) * v₀⁻¹ := by field_simp [hv0_pos.ne']
              _ ≤ (K + 2) * v₀⁻¹ := mul_le_mul_of_nonneg_right hMk_mul_v0 (by positivity)
              _ = (K + 2) * (n k : ℝ) ^ ((1 : ℝ) / 20) := by rw [hv0_inv]
          have hpow_comb :
              (n k : ℝ) ^ ((1 : ℝ) / 20) * (n k : ℝ) ^ (-(52 : ℝ)) =
                (n k : ℝ) ^ (-(39 : ℝ) / 20) * ((n k : ℝ) ^ 50)⁻¹ := by
            rw [← Real.rpow_natCast (n k : ℝ) 50, ← Real.rpow_neg hn_pos.le,
              ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
            congr 1; norm_num
          calc (M_k : ℝ) * (4 * p_one)
              ≤ ((K + 2) * (n k : ℝ) ^ ((1 : ℝ) / 20)) * (4 * p_one) :=
                mul_le_mul_of_nonneg_right hMk_le (by positivity)
            _ = (16 * (K + 2) * C_exp) *
                  ((n k : ℝ) ^ ((1 : ℝ) / 20) * (n k : ℝ) ^ (-(52 : ℝ))) := by
                dsimp only [p_one]; ring
            _ = (16 * (K + 2) * C_exp * (n k : ℝ) ^ (-(39 : ℝ) / 20)) *
                  ((n k : ℝ) ^ 50)⁻¹ := by
                rw [hpow_comb]; ring
            _ ≤ 1 * ((n k : ℝ) ^ 50)⁻¹ :=
                mul_le_mul_of_nonneg_right htail_k (by positivity)
            _ = ((n k : ℝ) ^ 50)⁻¹ := one_mul _
  calc P {ω | C_N1 * (n k : ℝ) ^ ((13 : ℝ) / 20) <
          (eigCountGt (Matrix.isHermitian_anisotropicSampleCovariance (B k) (Zk ω)) a₁ : ℝ)}
      ≤ P E_bad := measure_mono hsub_bad
    _ ≤ P E_op + P (⋃ l ∈ Finset.range M_k, ⋃ j ∈ Finset.range 4, E_st l j) :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (2 * (K_ceil : ℝ) * ((n k : ℝ) ^ 50)⁻¹) +
          ENNReal.ofReal (((n k : ℝ) ^ 50)⁻¹) := add_le_add hop_k hP_union
    _ = ENNReal.ofReal (C_p * ((n k : ℝ) ^ 50)⁻¹) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; dsimp only [C_p]; ring

end ProbabilityTheory
