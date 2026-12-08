module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeStrongDobrushin
public import PaperLib.Probability.RandomMatrixUniversality.EdgeFluctAvg
public import PaperLib.Probability.RandomMatrixUniversality.EdgeLocalLaw

/-!
# Strong Edge Iteration Helpers on `[3 / 2, 4] × [N ^ (-1 + γ), 2]`

This file provides analytic stability, vertical bootstrap, and algebraic domination helpers for the
strong edge local law iteration:
1. Analytic semicircle stability and Lipschitz lemmas: lower bounds on
   `‖semicircleStabilityDenom 0 1 z‖` (`sqrt_abs_re_sub_two_add_im_le_norm_stabilityDenom` and
   `two_le_norm_semicircleStabilityDenom_of_im_eq_two`), outside-edge imaginary-part decay
   (`im_resolventTransform_le_outside_edge`), and a Lipschitz bound for
   `E.res g z a b - blockResolvent E.B z a b` (`lip_res_sub_blockResolvent_B`).
2. `strong_vertical_bootstrap`: 1D downward continuity bootstrap in `z.im` along a fixed real part,
   propagating the small-root branch of `quadratic_stability_sharp`.
3. Algebraic domination helpers: polynomial domination of the fluctuation-averaging prefactor
   (`fluctAvg_bad_factor_le`) and comparison of the weak-law error with the strong-iteration base
   bound (`weak_err_le_strong_base`).
-/

open MeasureTheory ProbabilityTheory Matrix Complex TauCeti.Probability Filter
open scoped BigOperators NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

public section

/-! ### Section 1: Analytic Semicircle Stability & Lipschitz Helpers -/

/-- Lower bound `√(|z.re - 2| + z.im) ≤ ‖semicircleStabilityDenom 0 1 z‖` for `3 / 2 ≤ z.re` and
`0 < z.im`. -/
theorem sqrt_abs_re_sub_two_add_im_le_norm_stabilityDenom {z : ℂ}
    (hre : 3 / 2 ≤ z.re) (hz : 0 < z.im) :
    Real.sqrt (|z.re - 2| + z.im) ≤ ‖semicircleStabilityDenom 0 1 z‖ := by
  refine (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp ?_
  have hsq : semicircleStabilityDenom 0 1 z ^ 2 = z ^ 2 - 4 := by
    simpa using semicircleStabilityDenom_sq (a := 0) (v := 1) hz
  rw [Real.sq_sqrt (by positivity), ← norm_pow, hsq]
  have hfac : z ^ 2 - 4 = (z - 2) * (z + 2) := by ring
  rw [hfac, norm_mul]
  have hp : (7 / 2 : ℝ) ≤ ‖z + 2‖ := by
    calc (7 / 2 : ℝ) ≤ (z + 2).re := by simp; linarith
      _ ≤ |(z + 2).re| := le_abs_self _
      _ ≤ ‖z + 2‖ := Complex.abs_re_le_norm _
  have hm : (|z.re - 2| + z.im) / 2 ≤ ‖z - 2‖ := by
    have h1 : |z.re - 2| ≤ ‖z - 2‖ := by
      have := Complex.abs_re_le_norm (z - 2); simpa using this
    have h2 : z.im ≤ ‖z - 2‖ := by
      have := Complex.abs_im_le_norm (z - 2); simpa [abs_of_pos hz] using this
    linarith
  have hnn : 0 ≤ (|z.re - 2| + z.im) / 2 := by positivity
  nlinarith only [hp, hm, hnn, mul_le_mul hm hp (by norm_num) (norm_nonneg _)]

/-- At `z.im = 2`, the semicircle stability denominator satisfies `2 ≤ ‖a(z)‖`. -/
theorem two_le_norm_semicircleStabilityDenom_of_im_eq_two {z : ℂ} (hz2 : z.im = 2) :
    2 ≤ ‖semicircleStabilityDenom 0 1 z‖ := by
  have hz : 0 < z.im := by linarith
  have him : 0 < (resolventTransform (semicircleReal 0 1) z).im :=
    im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  rw [semicircleStabilityDenom_def]
  simp only [NNReal.coe_one, ofReal_one, mul_one, ofReal_zero, sub_zero]
  have h1 : 2 ≤ (2 * resolventTransform (semicircleReal 0 1) z + z).im := by
    simp only [Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, add_zero, hz2]
    linarith
  exact h1.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))

/-- Sharp outside-edge imaginary-part decay: for `2 < z.re`, `0 < z.im`, and `z.im² ≤ z.re - 2`,
`Im m_sc(z) ≤ z.re * z.im / (2 * √(3 * (z.re - 2)))`. -/
theorem im_resolventTransform_le_outside_edge {z : ℂ}
    (hre : 2 < z.re) (hz : 0 < z.im) (hη_sq : z.im ^ 2 ≤ z.re - 2) :
    (resolventTransform (semicircleReal 0 1) z).im ≤
      z.re * z.im / (2 * Real.sqrt (3 * (z.re - 2))) := by
  set a := semicircleStabilityDenom 0 1 z
  set m := resolventTransform (semicircleReal 0 1) z
  have ha_sq : a ^ 2 = z ^ 2 - 4 := by
    simpa [a] using semicircleStabilityDenom_sq (a := 0) (v := 1) hz
  have hm_im : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  have ha_im_eq : a.im = z.im + 2 * m.im := by
    dsimp only [a]; rw [semicircleStabilityDenom_def]
    simp [Complex.add_im, Complex.mul_im]; ring
  have ha_im_pos : 0 < a.im := by linarith
  have hprod : a.re * a.im = z.re * z.im := by
    have him := congrArg Complex.im ha_sq
    simp only [sq, Complex.mul_im, Complex.sub_im, Complex.im_ofNat, sub_zero] at him
    linarith
  have ha_re_pos : 0 < a.re := by
    by_contra hle; push Not at hle
    have : a.re * a.im ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle ha_im_pos.le
    nlinarith [hprod, hre, hz]
  have ha_re_sq : 3 * (z.re - 2) ≤ a.re ^ 2 := by
    have hre_eq := congrArg Complex.re ha_sq
    simp only [sq, Complex.mul_re, Complex.sub_re, Complex.re_ofNat] at hre_eq
    have hdiff : 3 * (z.re - 2) ≤ z.re ^ 2 - 4 - z.im ^ 2 := by
      nlinarith only [hre, hη_sq]
    nlinarith only [hre_eq, hdiff, sq_nonneg a.im]
  have ha_re_ge : Real.sqrt (3 * (z.re - 2)) ≤ a.re :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) ha_re_pos.le).mp (by rwa [Real.sq_sqrt (by linarith)])
  have hrt_pos : 0 < Real.sqrt (3 * (z.re - 2)) := Real.sqrt_pos.mpr (by linarith)
  have h1 : 2 * m.im ≤ z.re * z.im / Real.sqrt (3 * (z.re - 2)) := by
    calc 2 * m.im ≤ a.im := by linarith
      _ = z.re * z.im / a.re := by rw [← hprod, mul_div_cancel_left₀ _ ha_re_pos.ne']
      _ ≤ z.re * z.im / Real.sqrt (3 * (z.re - 2)) :=
          div_le_div_of_nonneg_left (by positivity) hrt_pos ha_re_ge
  rw [show z.re * z.im / (2 * Real.sqrt (3 * (z.re - 2))) =
    (z.re * z.im / Real.sqrt (3 * (z.re - 2))) / 2 by ring]
  linarith

/-- Lipschitz bound on `E.res g z a b - blockResolvent E.B z a b` for `‖z₁ - z₂‖ ≤ 2 * N^(-6)`
and `z₁.im, z₂.im ≥ ηmin` with `1 / ηmin ≤ N`. -/
theorem lip_res_sub_blockResolvent_B {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (g : Fin N × Fin N → ℝ)
    {ηmin : ℝ} (hηmin_pos : 0 < ηmin) (hη_inv : 1 / ηmin ≤ (N : ℝ))
    {z₁ z₂ : ℂ} (h1 : ηmin ≤ z₁.im) (h2 : ηmin ≤ z₂.im)
    (hdist : ‖z₁ - z₂‖ ≤ 2 * (N : ℝ) ^ (-6 : ℤ)) (a b : Fin N) :
    ‖(E.res g z₁ a b - blockResolvent E.B z₁ a b) -
      (E.res g z₂ a b - blockResolvent E.B z₂ a b)‖ ≤ 6 * (N : ℝ) ^ (-3 : ℤ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  have hNge1 : (1 : ℝ) ≤ N := by exact_mod_cast E.hN
  have hz1 : 0 < z₁.im := hηmin_pos.trans_le h1
  have hz2 : 0 < z₂.im := hηmin_pos.trans_le h2
  have hG : ‖(E.res g z₁ - E.res g z₂) a b‖ ≤ ‖z₁ - z₂‖ / (z₁.im * z₂.im) := by
    refine (Matrix.norm_apply_le_l2_opNorm (E.res g z₁ - E.res g z₂) a b).trans ?_
    rw [E.res_def, E.res_def]
    exact l2_opNorm_inv_sub_smul_one_sub_le (E.isHermitian_mat g) hz1 hz2
  have hM := (Matrix.norm_apply_le_l2_opNorm
    (blockResolvent E.B z₁ - blockResolvent E.B z₂) a b).trans
    (l2_opNorm_blockResolvent_sub_le_lipschitz E.hB_herm hz1 hz2)
  have hrew : (E.res g z₁ a b - blockResolvent E.B z₁ a b) -
      (E.res g z₂ a b - blockResolvent E.B z₂ a b) =
      (E.res g z₁ - E.res g z₂) a b - (blockResolvent E.B z₁ - blockResolvent E.B z₂) a b := by
    simp [Matrix.sub_apply]; ring
  rw [hrew]
  have hinv1 : 1 / z₁.im ≤ N := (one_div_le_one_div_of_le hηmin_pos h1).trans hη_inv
  have hinv2 : 1 / z₂.im ≤ N := (one_div_le_one_div_of_le hηmin_pos h2).trans hη_inv
  have hprod : 1 / (z₁.im * z₂.im) ≤ (N : ℝ) ^ 2 := by
    rw [← one_div_mul_one_div, sq]; exact mul_le_mul hinv1 hinv2 (by positivity) hNpos.le
  have hN43 : (N : ℝ) ^ (-4 : ℤ) ≤ (N : ℝ) ^ (-3 : ℤ) := zpow_le_zpow_right₀ hNge1 (by norm_num)
  have hN2z : (N : ℝ) ^ 2 = (N : ℝ) ^ (2 : ℤ) := by norm_cast
  have hG2 : ‖z₁ - z₂‖ / (z₁.im * z₂.im) ≤ 2 * (N : ℝ) ^ (-3 : ℤ) := by
    calc ‖z₁ - z₂‖ / (z₁.im * z₂.im) = ‖z₁ - z₂‖ * (1 / (z₁.im * z₂.im)) := by ring
      _ ≤ (2 * (N : ℝ) ^ (-6 : ℤ)) * (N : ℝ) ^ 2 :=
          mul_le_mul hdist hprod (by positivity) (by positivity)
      _ = 2 * ((N : ℝ) ^ (-6 : ℤ) * (N : ℝ) ^ (2 : ℤ)) := by rw [hN2z]; ring
      _ = 2 * (N : ℝ) ^ (-4 : ℤ) := by rw [← zpow_add₀ hNpos.ne']; norm_num
      _ ≤ 2 * (N : ℝ) ^ (-3 : ℤ) := mul_le_mul_of_nonneg_left hN43 (by norm_num)
  have hM2 : (1 + 1 / z₁.im) * ‖z₁ - z₂‖ / (z₁.im * z₂.im) ≤ 4 * (N : ℝ) ^ (-3 : ℤ) := by
    have h1_im : 1 + 1 / z₁.im ≤ 2 * N := by linarith
    calc (1 + 1 / z₁.im) * ‖z₁ - z₂‖ / (z₁.im * z₂.im)
        = ((1 + 1 / z₁.im) * ‖z₁ - z₂‖) * (1 / (z₁.im * z₂.im)) := by ring
      _ ≤ ((2 * N) * (2 * (N : ℝ) ^ (-6 : ℤ))) * (N : ℝ) ^ 2 :=
          mul_le_mul (mul_le_mul h1_im hdist (norm_nonneg _) (by positivity)) hprod
            (by positivity) (by positivity)
      _ = 4 * ((N : ℝ) ^ (1 : ℤ) * (N : ℝ) ^ (-6 : ℤ) * (N : ℝ) ^ (2 : ℤ)) := by
          rw [hN2z, zpow_one]; ring
      _ = 4 * (N : ℝ) ^ (-3 : ℤ) := by
          rw [← zpow_add₀ hNpos.ne', ← zpow_add₀ hNpos.ne']; norm_num
  exact (norm_sub_le _ _).trans (by linarith only [hG, hM, hG2, hM2])

/-! ### Section 2: Vertical 1D Continuity Bootstrap -/

/-- Vertical 1D downward continuity bootstrap in `z.im` along a fixed real part `E`:
because `‖a(E + i η)‖` decreases and `B(k)` increases as `η` steps down from `2` to `ηmin`,
staying on the small root branch of `quadratic_stability_sharp` propagates inductively across
all `k ≤ Kη`, yielding both `‖vbar(k)‖ ≤ 35 √(B k)` and `‖vbar(k)‖ ≤ 1050 * B k / ‖a(k)‖`. -/
theorem strong_vertical_bootstrap {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (g : Fin N × Fin N → ℝ)
    {E_re ηmin : ℝ} (hηmin_pos : 0 < ηmin) (hηmin_le2 : ηmin ≤ 2) (hη_inv : 1 / ηmin ≤ (N : ℝ))
    (Kη : ℕ) {B : ℕ → ℝ}
    (hB_pos : ∀ k ≤ Kη, 0 < B k)
    (hB_mono : ∀ k < Kη, B k ≤ B (k + 1))
    (hstep_small : 6 * (N : ℝ) ^ (-3 : ℤ) ≤ (1 / 4) * Real.sqrt (B 0))
    (hinit : ‖(N : ℂ)⁻¹ * ∑ i : Fin N,
      (E.res g ⟨E_re, 2⟩ i i - blockResolvent E.B ⟨E_re, 2⟩ i i)‖ ≤ 1 / 20000)
    (hquad : ∀ k ≤ Kη,
      let z : ℂ := ⟨E_re, natGrid ηmin 2 ((N : ℝ) ^ (-6 : ℤ)) k⟩
      let vbar : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, (E.res g z i i - blockResolvent E.B z i i)
      ‖vbar * (vbar + semicircleStabilityDenom 0 1 z)‖ ≤ (1 / 100) * ‖vbar‖ ^ 2 + B k) :
    ∀ k ≤ Kη,
      let z : ℂ := ⟨E_re, natGrid ηmin 2 ((N : ℝ) ^ (-6 : ℤ)) k⟩
      let vbar : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, (E.res g z i i - blockResolvent E.B z i i)
      ‖vbar‖ ≤ 35 * Real.sqrt (B k) ∧
      ‖vbar‖ ≤ 1050 * B k / ‖semicircleStabilityDenom 0 1 z‖ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  set h : ℝ := (N : ℝ) ^ (-6 : ℤ)
  have hh_nn : 0 ≤ h := by positivity
  have hlip (k : ℕ) :
      let z₁ : ℂ := ⟨E_re, natGrid ηmin 2 h k⟩
      let z₂ : ℂ := ⟨E_re, natGrid ηmin 2 h (k + 1)⟩
      let v₁ : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, (E.res g z₁ i i - blockResolvent E.B z₁ i i)
      let v₂ : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, (E.res g z₂ i i - blockResolvent E.B z₂ i i)
      ‖v₂ - v₁‖ ≤ 6 * (N : ℝ) ^ (-3 : ℤ) := by
    intro z₁ z₂ v₁ v₂
    have hdist : ‖z₂ - z₁‖ ≤ 2 * (N : ℝ) ^ (-6 : ℤ) := by
      have hsub : z₂ - z₁ = ⟨0, natGrid ηmin 2 h (k + 1) - natGrid ηmin 2 h k⟩ := by
        apply Complex.ext <;> simp [z₁, z₂]
      rw [hsub]
      have h1 := Complex.norm_le_abs_re_add_abs_im
        ⟨0, natGrid ηmin 2 h (k + 1) - natGrid ηmin 2 h k⟩
      simp only [abs_zero, zero_add] at h1
      have hant := natGrid_antitone (a := ηmin) (b := 2) hh_nn k
      have hst := natGrid_step (a := ηmin) (b := 2) hh_nn k
      rw [abs_of_nonpos (by linarith)] at h1
      linarith only [h1, hst, hh_nn]
    have hm1 := (natGrid_mem hηmin_le2 hh_nn k).1
    have hm2 := (natGrid_mem hηmin_le2 hh_nn (k + 1)).1
    have hrew : v₂ - v₁ = (N : ℂ)⁻¹ * ∑ i : Fin N,
        ((E.res g z₂ i i - blockResolvent E.B z₂ i i) -
          (E.res g z₁ i i - blockResolvent E.B z₁ i i)) := by
      dsimp only [v₁, v₂]; rw [← mul_sub, ← Finset.sum_sub_distrib]
    rw [hrew, norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, ((E.res g z₂ i i - blockResolvent E.B z₂ i i) -
            (E.res g z₁ i i - blockResolvent E.B z₁ i i))‖
        ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (6 * (N : ℝ) ^ (-3 : ℤ)) := mul_le_mul_of_nonneg_left
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
            lip_res_sub_blockResolvent_B E g hηmin_pos hη_inv hm2 hm1 hdist i i)) (by positivity)
      _ = 6 * (N : ℝ) ^ (-3 : ℤ) := by simp [Finset.sum_const, nsmul_eq_mul, hNpos.ne']
  have hB0_le : ∀ m ≤ Kη, B 0 ≤ B m := by
    intro m
    induction m with
    | zero => intro _; exact le_rfl
    | succ m ihm =>
      intro hm
      exact (ihm (Nat.le_of_succ_le hm)).trans (hB_mono m (Nat.lt_of_succ_le hm))
  have hind : ∀ k ≤ Kη,
      let z : ℂ := ⟨E_re, natGrid ηmin 2 h k⟩
      let vbar : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, (E.res g z i i - blockResolvent E.B z i i)
      (30 * Real.sqrt (B k) < ‖semicircleStabilityDenom 0 1 z‖ →
        ‖vbar‖ ≤ 3 * B k / ‖semicircleStabilityDenom 0 1 z‖) := by
    intro k
    induction k with
    | zero =>
      intro hk z vbar hgt
      have hz0 : z = ⟨E_re, 2⟩ := by dsimp only [z]; rw [natGrid_zero hηmin_le2]
      have ha2 : 2 ≤ ‖semicircleStabilityDenom 0 1 z‖ :=
        two_le_norm_semicircleStabilityDenom_of_im_eq_two (by rw [hz0])
      have hv_le : ‖vbar‖ ≤ ‖semicircleStabilityDenom 0 1 z‖ / 2 := by
        rw [show vbar = (N : ℂ)⁻¹ * ∑ i : Fin N,
          (E.res g ⟨E_re, 2⟩ i i - blockResolvent E.B ⟨E_re, 2⟩ i i) by simp only [vbar, hz0]]
        linarith only [hinit, ha2]
      exact ((quadratic_stability_sharp (hB_pos 0 hk).le (hquad 0 hk)).2 hgt hv_le).1
    | succ k ih =>
      intro hk z vbar hgt
      have hk_lt : k < Kη := Nat.lt_of_succ_le hk
      have hk_le : k ≤ Kη := hk_lt.le
      set z_prev : ℂ := ⟨E_re, natGrid ηmin 2 h k⟩
      set v_prev : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N,
        (E.res g z_prev i i - blockResolvent E.B z_prev i i)
      have ha_mono : ‖semicircleStabilityDenom 0 1 z‖ ≤ ‖semicircleStabilityDenom 0 1 z_prev‖ :=
        norm_scStabDenom_mono_im
          (hηmin_pos.trans_le (natGrid_mem hηmin_le2 hh_nn (k + 1)).1)
          (natGrid_antitone hh_nn k)
      have hB_le : B k ≤ B (k + 1) := hB_mono k hk_lt
      have hrt_le : Real.sqrt (B k) ≤ Real.sqrt (B (k + 1)) := Real.sqrt_le_sqrt hB_le
      have hrt0_le : Real.sqrt (B 0) ≤ Real.sqrt (B (k + 1)) :=
        Real.sqrt_le_sqrt (hB0_le (k + 1) hk)
      have hgt_prev : 30 * Real.sqrt (B k) < ‖semicircleStabilityDenom 0 1 z_prev‖ := by
        linarith only [hrt_le, hgt, ha_mono]
      have hv_prev := ih hk_le hgt_prev
      have hv_prev_rt : ‖v_prev‖ ≤ (1 / 10) * Real.sqrt (B (k + 1)) := by
        have ha_pos : 0 < ‖semicircleStabilityDenom 0 1 z_prev‖ := by
          have := Real.sqrt_pos.mpr (hB_pos k hk_le); linarith
        have h1 : 3 * B k / ‖semicircleStabilityDenom 0 1 z_prev‖ ≤ (1 / 10) * Real.sqrt (B k) := by
          rw [div_le_iff₀ ha_pos]
          have hsq : Real.sqrt (B k) * Real.sqrt (B k) = B k :=
            Real.mul_self_sqrt (hB_pos k hk_le).le
          nlinarith only [hgt_prev, hsq, Real.sqrt_nonneg (B k)]
        linarith only [hv_prev, h1, hrt_le]
      have hv_tri : ‖vbar‖ ≤ ‖v_prev‖ + ‖vbar - v_prev‖ := by
        have := norm_add_le v_prev (vbar - v_prev); rwa [add_sub_cancel] at this
      have hv_le : ‖vbar‖ ≤ ‖semicircleStabilityDenom 0 1 z‖ / 2 := by
        have hrt_pos : 0 < Real.sqrt (B (k + 1)) := Real.sqrt_pos.mpr (hB_pos (k + 1) hk)
        linarith only [hv_tri, hv_prev_rt, hlip k, hstep_small, hrt0_le, hgt, hrt_pos]
      exact ((quadratic_stability_sharp (hB_pos (k + 1) hk).le (hquad (k + 1) hk)).2 hgt hv_le).1
  intro k hk z vbar
  have hBnn := (hB_pos k hk).le
  have hrt_pos : 0 < Real.sqrt (B k) := Real.sqrt_pos.mpr (hB_pos k hk)
  have hsq : Real.sqrt (B k) * Real.sqrt (B k) = B k := Real.mul_self_sqrt hBnn
  have ha_pos : 0 < ‖semicircleStabilityDenom 0 1 z‖ := by
    have hz : 0 < z.im := hηmin_pos.trans_le (natGrid_mem hηmin_le2 hh_nn k).1
    have hm_im : 0 < (resolventTransform (semicircleReal 0 1) z).im :=
      im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
    have h1 : 0 < (semicircleStabilityDenom 0 1 z).im := by
      rw [semicircleStabilityDenom_def]
      simp only [NNReal.coe_one, ofReal_one, mul_one, ofReal_zero, sub_zero, Complex.add_im,
        Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero]
      linarith
    exact h1.trans_le ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  by_cases hgt : 30 * Real.sqrt (B k) < ‖semicircleStabilityDenom 0 1 z‖
  · have h1 := hind k hk hgt
    refine ⟨?_, h1.trans (div_le_div_of_nonneg_right (by linarith) ha_pos.le)⟩
    have h2 : 3 * B k / ‖semicircleStabilityDenom 0 1 z‖ ≤ (1 / 10) * Real.sqrt (B k) := by
      rw [div_le_iff₀ ha_pos]; nlinarith only [hgt, hsq, hrt_pos]
    linarith only [h1, h2, hrt_pos]
  · push Not at hgt
    have h1 := (quadratic_stability_sharp hBnn (hquad k hk)).1 hgt
    refine ⟨h1, h1.trans ?_⟩
    rw [le_div_iff₀ ha_pos]; nlinarith only [hgt, hsq, hrt_pos]

/-! ### Section 3: Algebraic & Probabilistic Domination Helpers -/

/-- Elementary domination of the `C_bad / t^(2p)` prefactor in `prob_fluctuation_averaging_gt_le`
by a single polynomial power `N ^ (80 * p ^ 2 + 25 * p)`. -/
theorem fluctAvg_bad_factor_le {N : ℕ} {C_B C_M C_v C_4 : ℝ}
    (hC_B : 0 < C_B) (hC_M : 0 < C_M) (hC_v : 0 < C_v) (hC_4 : 0 < C_4)
    {p : ℕ} (hp : 1 ≤ p) {z : ℂ} (hre : 3 / 2 ≤ z.re) (hre_le : z.re ≤ 5 * (N : ℝ))
    (hz : 1 / (N : ℝ) ≤ z.im) (hz2 : z.im ≤ 2)
    {Φ_Z t : ℝ} (hΦZ_le1 : Φ_Z ≤ 1) (ht_ge : (1 / (2 * (N : ℝ))) ^ 2 ≤ t)
    (hN20 : 20 ≤ N) (hN_CB : C_B + C_M ≤ (N : ℝ))
    (hN_CU : 1 + (2 * (p : ℝ)) * (70000 + 18 * C_v) + 2 * C_M ≤ (N : ℝ))
    (hN_p1 : 600 * (640 * (2 * (p : ℝ) + 4)) ^ (8 * p + 1) ≤ (N : ℝ))
    (hN_p2 : ((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) * (8 * (p : ℝ)) ≤ (N : ℝ)) :
    let C_U : ℝ := 1 + (2 * (p : ℝ)) * (70000 + 18 * C_v) + 2 * C_M
    let M_det : ℝ := 3 * (N : ℝ) + C_B + C_M
    let B_inv : ℝ := max 1 (M_det + ‖z‖ + M_det ^ 2 / z.im)
    let B_body : ℝ := (max 1 z.im⁻¹) ^ (8 * p + 1) * B_inv ^ (8 * p + 2)
    let B_all : ℝ := max (2 * B_body)
      (max (C_U * Φ_Z) (2 * (60 * z.re) * (640 * (2 * (p : ℝ) + 4)) ^ (8 * p + 1)))
    let C_bad : ℝ :=
      ((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) * (8 * (p : ℝ) * B_body * B_all ^ (2 * p - 1))
    C_bad / t ^ (2 * p) ≤ (N : ℝ) ^ (80 * p ^ 2 + 25 * p) := by
  intro C_U M_det B_inv B_body B_all C_bad
  have _ := hC_4
  have hN20r : (20 : ℝ) ≤ N := by exact_mod_cast hN20
  have hN16r : (16 : ℝ) ≤ N := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hz_pos : 0 < z.im := (by positivity : (0 : ℝ) < 1 / N).trans_le hz
  have hinv_im : z.im⁻¹ ≤ N := by
    rw [inv_le_comm₀ hz_pos hNpos]; rwa [← one_div]
  have hmax_im : max 1 z.im⁻¹ ≤ N := max_le hN1 hinv_im
  have hM_le : M_det ≤ 4 * (N : ℝ) := by dsimp only [M_det]; linarith
  have hz_norm : ‖z‖ ≤ 6 * (N : ℝ) := by
    have h1 := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos (by linarith : 0 < z.re), abs_of_pos hz_pos] at h1
    linarith
  have hBinv_le : B_inv ≤ (N : ℝ) ^ 4 := by
    dsimp only [B_inv]; refine max_le (one_le_pow₀ hN1) ?_
    have hdiv : M_det ^ 2 / z.im ≤ 16 * (N : ℝ) ^ 3 := by
      rw [div_eq_mul_inv]
      calc M_det ^ 2 * z.im⁻¹ ≤ (4 * (N : ℝ)) ^ 2 * (N : ℝ) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hM_le 2) hinv_im (by positivity)
              (by positivity)
        _ = 16 * (N : ℝ) ^ 3 := by ring
    have hN1_3 : 10 * (N : ℝ) + 16 * (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 4 := by
      have hsq : (20 : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by nlinarith
      have h3 : (20 : ℝ) * (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 4 := by nlinarith [pow_nonneg hNpos.le 3]
      nlinarith [sq_nonneg (N : ℝ)]
    linarith only [hM_le, hz_norm, hdiv, hN1_3]
  have hBbody_le : B_body ≤ (N : ℝ) ^ (40 * p + 9) := by
    dsimp only [B_body]
    calc (max 1 z.im⁻¹) ^ (8 * p + 1) * B_inv ^ (8 * p + 2)
        ≤ (N : ℝ) ^ (8 * p + 1) * ((N : ℝ) ^ 4) ^ (8 * p + 2) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hmax_im _)
            (pow_le_pow_left₀ (by positivity) hBinv_le _) (by positivity) (by positivity)
      _ = (N : ℝ) ^ (40 * p + 9) := by rw [← pow_mul, ← pow_add]; congr 1; omega
  have hBall_le : B_all ≤ (N : ℝ) ^ (40 * p + 10) := by
    dsimp only [B_all]
    have h1 : 2 * B_body ≤ (N : ℝ) ^ (40 * p + 10) := by
      calc 2 * B_body ≤ (N : ℝ) * (N : ℝ) ^ (40 * p + 9) :=
            mul_le_mul (by linarith) hBbody_le (by positivity) hNpos.le
        _ = (N : ℝ) ^ (40 * p + 10) := by rw [← pow_succ']
    have h2 : C_U * Φ_Z ≤ (N : ℝ) ^ (40 * p + 10) := by
      have hCU_nn : 0 ≤ C_U := by dsimp only [C_U]; positivity
      have hle1 : C_U * Φ_Z ≤ C_U := by nlinarith
      exact hle1.trans (hN_CU.trans (by
        conv_lhs => rw [← pow_one (N : ℝ)]
        exact pow_le_pow_right₀ hN1 (by omega)))
    have h3 : 2 * (60 * z.re) * (640 * (2 * (p : ℝ) + 4)) ^ (8 * p + 1) ≤
        (N : ℝ) ^ (40 * p + 10) := by
      calc 2 * (60 * z.re) * (640 * (2 * (p : ℝ) + 4)) ^ (8 * p + 1)
          ≤ 2 * (60 * (5 * (N : ℝ))) * (640 * (2 * (p : ℝ) + 4)) ^ (8 * p + 1) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (N : ℝ) * (600 * (640 * (2 * (p : ℝ) + 4)) ^ (8 * p + 1)) := by ring
        _ ≤ (N : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_left hN_p1 hNpos.le
        _ = (N : ℝ) ^ 2 := by ring
        _ ≤ (N : ℝ) ^ (40 * p + 10) := pow_le_pow_right₀ hN1 (by omega)
    exact max_le h1 (max_le h2 h3)
  have hCbad_le : C_bad ≤ (N : ℝ) ^ (80 * p ^ 2 + 20 * p) := by
    dsimp only [C_bad]
    have hB_all_nn : 0 ≤ B_all := le_trans (by positivity) (le_max_left _ _)
    calc ((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) * (8 * (p : ℝ) * B_body * B_all ^ (2 * p - 1))
        = (((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) * (8 * (p : ℝ))) *
            (B_body * B_all ^ (2 * p - 1)) := by ring
      _ ≤ (N : ℝ) * ((N : ℝ) ^ (40 * p + 9) * ((N : ℝ) ^ (40 * p + 10)) ^ (2 * p - 1)) :=
          mul_le_mul hN_p2 (mul_le_mul hBbody_le (pow_le_pow_left₀ hB_all_nn hBall_le _)
            (by positivity) (by positivity)) (by positivity) hNpos.le
      _ = (N : ℝ) ^ (1 + (40 * p + 9) + (40 * p + 10) * (2 * p - 1)) := by
          rw [← pow_mul, ← pow_add, ← pow_succ']
          congr 1; omega
      _ = (N : ℝ) ^ (80 * p ^ 2 + 20 * p) := by
          congr 1
          have h2p1 : 1 ≤ 2 * p := by omega
          zify [h2p1]
          ring
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_ge
  have hpow_t : ((1 / (2 * (N : ℝ))) ^ 2) ^ (2 * p) ≤ t ^ (2 * p) :=
    pow_le_pow_left₀ (by positivity) ht_ge (2 * p)
  have h2pow : (2 : ℝ) ^ (4 * p) ≤ (N : ℝ) ^ p := by
    calc (2 : ℝ) ^ (4 * p) = ((2 : ℝ) ^ 4) ^ p := by rw [← pow_mul]
      _ = (16 : ℝ) ^ p := by norm_num
      _ ≤ (N : ℝ) ^ p := pow_le_pow_left₀ (by norm_num) hN16r p
  calc C_bad / t ^ (2 * p)
      ≤ (N : ℝ) ^ (80 * p ^ 2 + 20 * p) / ((1 / (2 * (N : ℝ))) ^ 2) ^ (2 * p) :=
        div_le_div₀ (by positivity) hCbad_le (by positivity) hpow_t
    _ = (N : ℝ) ^ (80 * p ^ 2 + 20 * p) * ((2 : ℝ) ^ (4 * p) * (N : ℝ) ^ (4 * p)) := by
        rw [← pow_mul, one_div, inv_pow, div_inv_eq_mul, mul_pow, show 2 * (2 * p) = 4 * p by omega]
    _ ≤ (N : ℝ) ^ (80 * p ^ 2 + 20 * p) * ((N : ℝ) ^ p * (N : ℝ) ^ (4 * p)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2pow (by positivity)) (by positivity)
    _ = (N : ℝ) ^ (80 * p ^ 2 + 25 * p) := by
        rw [← pow_add, ← pow_add]; congr 1; omega

/-- Comparison of the weak-law error with `min (N ^ (-ρ₀)) (N ^ (1 / 3) * edgeControl N ε z)`
on `[3 / 2, 4] × [N ^ (-1 + γ), 2]`. -/
theorem weak_err_le_strong_base {N : ℕ} {ε γ ρ₀ : ℝ}
    (hN2 : 2 ≤ N) (hε : 0 < ε) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hρ₀ : ρ₀ = min (γ / 8) (1 / 12))
    (hN_base : 2 * (N : ℝ) ^ (-(min (ρ₀ / 4) (1 / 24))) ≤ 1)
    {z : ℂ} (hη_lo : (N : ℝ) ^ (-1 + γ) ≤ z.im) :
    (N : ℝ) ^ (ρ₀ / 4) * ((N * z.im) ^ (-(1 : ℝ) / 4) +
        (N : ℝ) ^ (-(1 : ℝ) / 6 - stage2Delta ε / 2)) ≤
      min ((N : ℝ) ^ (-ρ₀)) ((N : ℝ) ^ ((1 : ℝ) / 3) * edgeControl N ε z) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hδ₂_pos : 0 < stage2Delta ε := by
    rw [stage2Delta_def]; have := lt_min hε zero_lt_one; positivity
  have hδ₂_le : stage2Delta ε ≤ 1 / 48 := by
    rw [stage2Delta_def]; have : min ε 1 ≤ 1 := min_le_right _ _; linarith
  have hρ₀_pos : 0 < ρ₀ := by rw [hρ₀]; exact lt_min (by positivity) (by norm_num)
  have hρ₀_γ : ρ₀ ≤ γ / 8 := by rw [hρ₀]; exact min_le_left _ _
  have hρ₀_12 : ρ₀ ≤ 1 / 12 := by rw [hρ₀]; exact min_le_right _ _
  have hNη_ge : (N : ℝ) ^ γ ≤ (N : ℝ) * z.im := by
    calc (N : ℝ) ^ γ = (N : ℝ) * (N : ℝ) ^ (-1 + γ) := by
          conv_lhs => rw [show γ = 1 + (-1 + γ) by ring]
          rw [Real.rpow_add hNpos, Real.rpow_one]
      _ ≤ (N : ℝ) * z.im := mul_le_mul_of_nonneg_left hη_lo hNpos.le
  have hNη_pos : 0 < (N : ℝ) * z.im := lt_of_lt_of_le (by positivity) hNη_ge
  have hN_dec : 2 * (N : ℝ) ^ (-(ρ₀ / 4)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1
      (neg_le_neg (min_le_left _ _))) (by norm_num)).trans hN_base
  have hN_dec24 : 2 * (N : ℝ) ^ (-(1 : ℝ) / 24) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1
      (by linarith [min_le_right (ρ₀ / 4) (1 / 24)])) (by norm_num)).trans hN_base
  refine le_min ?_ ?_
  · have ht1 : ((N : ℝ) * z.im) ^ (-(1 : ℝ) / 4) ≤ (N : ℝ) ^ (-(2 * ρ₀)) := by
      calc ((N : ℝ) * z.im) ^ (-(1 : ℝ) / 4)
          ≤ ((N : ℝ) ^ γ) ^ (-(1 : ℝ) / 4) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hNη_ge (by norm_num)
        _ = (N : ℝ) ^ (-(γ / 4)) := by rw [← Real.rpow_mul hNpos.le]; congr 1; ring
        _ ≤ (N : ℝ) ^ (-(2 * ρ₀)) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have ht2 : (N : ℝ) ^ (-(1 : ℝ) / 6 - stage2Delta ε / 2) ≤ (N : ℝ) ^ (-(2 * ρ₀)) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    calc (N : ℝ) ^ (ρ₀ / 4) * (((N : ℝ) * z.im) ^ (-(1 : ℝ) / 4) +
            (N : ℝ) ^ (-(1 : ℝ) / 6 - stage2Delta ε / 2))
        ≤ (N : ℝ) ^ (ρ₀ / 4) * (2 * (N : ℝ) ^ (-(2 * ρ₀))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (2 * (N : ℝ) ^ (-(3 * ρ₀ / 4))) * (N : ℝ) ^ (-ρ₀) := by
          rw [mul_left_comm, ← Real.rpow_add hNpos, mul_assoc, ← Real.rpow_add hNpos]
          congr 2; ring
      _ ≤ (2 * (N : ℝ) ^ (-(ρ₀ / 4))) * (N : ℝ) ^ (-ρ₀) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) (by norm_num)) (by positivity)
      _ ≤ 1 * (N : ℝ) ^ (-ρ₀) := mul_le_mul_of_nonneg_right hN_dec (by positivity)
      _ = (N : ℝ) ^ (-ρ₀) := one_mul _
  · have hΨ_ge1 : 1 / ((N : ℝ) * z.im) ≤ edgeControl N ε z := by
      rw [edgeControl_def, edgePsi_def]
      have : 0 ≤ Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) :=
        Real.sqrt_nonneg _
      have : 0 ≤ (N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε) := by positivity
      linarith
    have hΨ_ge2 : (N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε) ≤ edgeControl N ε z := by
      rw [edgeControl_def, edgePsi_def]
      have : 0 ≤ Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) :=
        Real.sqrt_nonneg _
      have : 0 ≤ 1 / ((N : ℝ) * z.im) := by positivity
      linarith
    have ht1 : ((N : ℝ) * z.im) ^ (-(1 : ℝ) / 4) ≤
        (N : ℝ) ^ ((1 : ℝ) / 4 + stage2Delta ε) * edgeControl N ε z := by
      by_cases hbig : (N : ℝ) * z.im ≤ (N : ℝ) ^ ((1 : ℝ) / 3)
      · calc ((N : ℝ) * z.im) ^ (-(1 : ℝ) / 4)
            = ((N : ℝ) * z.im) ^ ((3 : ℝ) / 4) * (1 / ((N : ℝ) * z.im)) := by
              rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hNη_pos]; congr 1; ring
          _ ≤ ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 4) * edgeControl N ε z :=
              mul_le_mul (Real.rpow_le_rpow hNη_pos.le hbig (by norm_num)) hΨ_ge1
                (by positivity) (by positivity)
          _ = (N : ℝ) ^ ((1 : ℝ) / 4) * edgeControl N ε z := by
              rw [← Real.rpow_mul hNpos.le]; norm_num
          _ ≤ (N : ℝ) ^ ((1 : ℝ) / 4 + stage2Delta ε) * edgeControl N ε z :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
                ((by positivity : (0 : ℝ) ≤ 1 / ((N : ℝ) * z.im)).trans hΨ_ge1)
      · push Not at hbig
        calc ((N : ℝ) * z.im) ^ (-(1 : ℝ) / 4)
            ≤ ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ (-(1 : ℝ) / 4) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hbig.le (by norm_num)
          _ = (N : ℝ) ^ (-(1 : ℝ) / 12) := by rw [← Real.rpow_mul hNpos.le]; norm_num
          _ = (N : ℝ) ^ ((1 : ℝ) / 4 + stage2Delta ε) *
                (N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε) := by
              rw [← Real.rpow_add hNpos]; congr 1; ring
          _ ≤ (N : ℝ) ^ ((1 : ℝ) / 4 + stage2Delta ε) * edgeControl N ε z :=
              mul_le_mul_of_nonneg_left hΨ_ge2 (by positivity)
    have ht2 : (N : ℝ) ^ (-(1 : ℝ) / 6 - stage2Delta ε / 2) ≤
        (N : ℝ) ^ ((1 : ℝ) / 4 + stage2Delta ε) * edgeControl N ε z := by
      calc (N : ℝ) ^ (-(1 : ℝ) / 6 - stage2Delta ε / 2)
          = (N : ℝ) ^ ((1 : ℝ) / 6 + stage2Delta ε / 2) *
              (N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε) := by
            rw [← Real.rpow_add hNpos]; congr 1; ring
        _ ≤ (N : ℝ) ^ ((1 : ℝ) / 4 + stage2Delta ε) * edgeControl N ε z :=
            mul_le_mul (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) hΨ_ge2
              (by positivity) (by positivity)
    have hΨ_nn : 0 ≤ edgeControl N ε z :=
      (by positivity : (0 : ℝ) ≤ 1 / ((N : ℝ) * z.im)).trans hΨ_ge1
    calc (N : ℝ) ^ (ρ₀ / 4) * (((N : ℝ) * z.im) ^ (-(1 : ℝ) / 4) +
            (N : ℝ) ^ (-(1 : ℝ) / 6 - stage2Delta ε / 2))
        ≤ (N : ℝ) ^ (ρ₀ / 4) * (2 * ((N : ℝ) ^ ((1 : ℝ) / 4 + stage2Delta ε) *
            edgeControl N ε z)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (2 * (N : ℝ) ^ (ρ₀ / 4 + stage2Delta ε - 1 / 12)) *
            ((N : ℝ) ^ ((1 : ℝ) / 3) * edgeControl N ε z) := by
          have hadd : (N : ℝ) ^ (ρ₀ / 4) * (N : ℝ) ^ ((1 : ℝ) / 4 + stage2Delta ε) =
              (N : ℝ) ^ (ρ₀ / 4 + stage2Delta ε - 1 / 12) * (N : ℝ) ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1; ring
          linear_combination 2 * edgeControl N ε z * hadd
      _ ≤ (2 * (N : ℝ) ^ (-(1 : ℝ) / 24)) *
            ((N : ℝ) ^ ((1 : ℝ) / 3) * edgeControl N ε z) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) (by norm_num)) (by positivity)
      _ ≤ 1 * ((N : ℝ) ^ ((1 : ℝ) / 3) * edgeControl N ε z) :=
          mul_le_mul_of_nonneg_right hN_dec24 (by positivity)
      _ = (N : ℝ) ^ ((1 : ℝ) / 3) * edgeControl N ε z := one_mul _

end

end ProbabilityTheory
