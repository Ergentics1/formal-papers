module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeFluctAvg

/-!
# Strong Edge Local Semicircle Step: Semicircle Bounds and Sharp LDI

This file builds semicircle bounds, quadratic stability, and single-point large-deviation
machinery for the strong edge local semicircle law:
1. Block-total collapse `E.blockTotal g = E.B` on `supportEvent E`, semicircle decay and
   monotonicity bounds, `edgeControl` stability, and sharp two-branch quadratic stability.
2. Refined minor-bound event `MinorOffBdd`, its derivation from strong a priori resolvent
   estimates, and sharp fiberwise LDI tail bounds (peeled off-block linear form and left
   `M₂`-linear form), combined into `StrongPointLdi` with a union bound on its failure
   probability.
-/

open MeasureTheory ProbabilityTheory Matrix Complex TauCeti.Probability
open scoped BigOperators NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

public section

/-! ### Section 1: Support collapse, semicircle bounds, and sharp quadratic stability -/

/-- On `supportEvent E`, every coordinate in a `blockVerts × blockVerts` two-step-adjacent pair
belongs to `blockCoords E.T`, so `E.blockTotal g = E.B`. -/
theorem blockTotal_eq_B_of_mem_support {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    {g : Fin N × Fin N → ℝ} (hg : g ∈ supportEvent E) :
    E.blockTotal g = E.B := by
  rw [mem_supportEvent_iff] at hg
  ext i j
  rw [EdgeEnsembleHyp.blockTotal_def]
  suffices h0 : (if i ∈ blockVerts E.T ∧ j ∈ blockVerts E.T ∧ twoStepAdj E.T i j
      then hermOfCoord g i j else 0) = 0 by rw [h0, add_zero]
  split_ifs with h
  · rcases h with ⟨hiB, _, hadj⟩
    have hij_blk : (i, j) ∈ blockCoords E.T := by
      by_cases hij : i = j
      · subst hij
        rw [blockVerts_def, Finset.mem_union] at hiB
        have hex : ∃ k : Fin N, (i, k) ∈ blockCoords E.T := by
          rcases hiB with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨⟨u, v⟩, huv, rfl⟩; exact ⟨v, huv⟩
          · rcases Finset.mem_image.mp h2 with ⟨⟨u, v⟩, huv, rfl⟩
            exact ⟨u, blockCoords_symm E.hT huv⟩
        rcases hex with ⟨k, hik⟩
        rw [mem_blockCoords_iff] at hik ⊢
        rcases hik with ⟨_, hd⟩ | ⟨hne, hts⟩ | ⟨_, hdeg⟩
        · exact Or.inl ⟨rfl, hd⟩
        · right; right; refine ⟨rfl, ?_⟩
          rw [twoStepAdj_def] at hts
          have hnb : ∃ m : Fin N, offAdj E.T i m := by
            rcases hts with heq | h1 | ⟨m, h1, _⟩
            · exact (hne heq).elim
            · exact ⟨k, h1⟩
            · exact ⟨m, h1⟩
          rcases hnb with ⟨m, hm⟩
          rw [offDeg_def]
          exact Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
        · exact Or.inr (Or.inr ⟨rfl, hdeg⟩)
      · exact (mem_blockCoords_iff E.T (i, j)).mpr (Or.inr (Or.inl ⟨hij, hadj⟩))
    have hji_blk : (j, i) ∈ blockCoords E.T := blockCoords_symm E.hT hij_blk
    have hg1 : g (i, j) = 0 := hg.1 (i, j) hij_blk
    have hg2 : g (j, i) = 0 := hg.1 (j, i) hji_blk
    rw [hermOfCoord_def]
    split_ifs with h1 h2
    · exact Complex.ext (by simpa using hg1) (by simpa using hg2)
    · subst h2; exact Complex.ext (by simpa using hg1) (by simp)
    · exact Complex.ext (by simpa using hg2) (by simp [hg1])
  · rfl

/-- Upper bound `‖m_sc(z)‖ ≤ 3 / z.re` for `3 / 2 ≤ z.re` and `0 < z.im`. -/
theorem norm_resolventTransform_le_div_re {z : ℂ} (hre : 3 / 2 ≤ z.re) (hz : 0 < z.im) :
    ‖resolventTransform (semicircleReal 0 1) z‖ ≤ 3 / z.re := by
  refine (norm_resolventTransform_semicircleReal_le_inv_re_sub (by linarith) hz).trans ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- Lower bound `1 / (3 * z.re) ≤ ‖m_sc(z)‖` for `3 / 2 ≤ z.re` and `0 < z.im ≤ 2`. -/
theorem norm_resolventTransform_ge_div_re {z : ℂ} (hre : 3 / 2 ≤ z.re) (hz : 0 < z.im)
    (hz2 : z.im ≤ 2) :
    1 / (3 * z.re) ≤ ‖resolventTransform (semicircleReal 0 1) z‖ := by
  refine le_trans ?_ (norm_resTrans_scReal_ge hz)
  refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
  have h1 := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_pos (by linarith : 0 < z.re), abs_of_pos hz] at h1
  linarith

/-- Large-`Re z` imaginary-part decay: for `3 ≤ z.re` and `0 < z.im`,
`(m_sc(z)).im ≤ 4 * z.im / z.re ^ 2`. -/
theorem im_resolventTransform_le_div_re_sq {z : ℂ} (hre : 3 ≤ z.re) (hz : 0 < z.im) :
    (resolventTransform (semicircleReal 0 1) z).im ≤ 4 * z.im / z.re ^ 2 := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hq : m * m + z * m + 1 = 0 := by
    have h := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
    rw [semicircleResidual_def] at h; simpa [m, sq] using h
  have him_q : m.im * (z.re + 2 * m.re) = z.im * (-m.re) := by
    have h := congrArg Complex.im hq
    simp only [add_im, mul_im, one_im, zero_im] at h; linarith
  have hm_le : ‖m‖ ≤ 2 / z.re := by
    refine (norm_resolventTransform_semicircleReal_le_inv_re_sub (by linarith) hz).trans ?_
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have hm_re : |m.re| ≤ 2 / z.re := (Complex.abs_re_le_norm m).trans hm_le
  have hden : z.re / 2 ≤ z.re + 2 * m.re := by
    have h4 : 4 / z.re ≤ z.re / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
    have h2m : -(4 / z.re) ≤ 2 * m.re := by
      have hlow := (abs_le.mp hm_re).1
      linarith [show 2 * (-(2 / z.re)) = -(4 / z.re) by ring]
    linarith
  have him_pos : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < z.re ^ 2)]
  have h1 : m.im * (z.re / 2) ≤ z.im * (2 / z.re) := by
    calc m.im * (z.re / 2) ≤ m.im * (z.re + 2 * m.re) :=
          mul_le_mul_of_nonneg_left hden him_pos.le
      _ = z.im * (-m.re) := him_q
      _ ≤ z.im * (2 / z.re) := mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hm_re).1]) hz.le
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2 * z.re by linarith)
  have h3 : z.im * (2 / z.re) * (2 * z.re) = 4 * z.im := by
    have hz0 : z.re ≠ 0 := by linarith
    field_simp [hz0]; ring
  nlinarith

/-- Monotonicity of `Im m_sc(E + i η) / η` in `η`: nonincreasing as `η` increases. -/
theorem im_resolventTransform_div_im_antitone {E η₁ η₂ : ℝ} (h₁ : 0 < η₁) (h12 : η₁ ≤ η₂) :
    (resolventTransform (semicircleReal 0 1) (⟨E, η₂⟩ : ℂ)).im / η₂ ≤
      (resolventTransform (semicircleReal 0 1) (⟨E, η₁⟩ : ℂ)).im / η₁ := by
  have h₂ : 0 < η₂ := h₁.trans_le h12
  have hformula (η : ℝ) (hη : 0 < η) :
      (resolventTransform (semicircleReal 0 1) (⟨E, η⟩ : ℂ)).im / η =
        ∫ x, 1 / ((x - E) ^ 2 + η ^ 2) ∂(semicircleReal 0 1) := by
    rw [MeasureTheory.im_resolventTransform]
    have hpull : (fun x : ℝ ↦ η / ((x - E) ^ 2 + η ^ 2)) =
        fun x ↦ η * (1 / ((x - E) ^ 2 + η ^ 2)) := funext fun x ↦ by ring
    change (∫ x, η / ((x - E) ^ 2 + η ^ 2) ∂(semicircleReal 0 1)) / η = _
    rw [hpull, integral_const_mul, mul_div_cancel_left₀ _ hη.ne']
  rw [hformula η₂ h₂, hformula η₁ h₁]
  have hint (η : ℝ) (hη : 0 < η) :
      Integrable (fun x : ℝ ↦ 1 / ((x - E) ^ 2 + η ^ 2)) (semicircleReal 0 1) := by
    have hcont : Continuous (fun x : ℝ ↦ 1 / ((x - E) ^ 2 + η ^ 2)) :=
      continuous_const.div ((continuous_id.sub continuous_const).pow 2 |>.add continuous_const)
        fun x ↦ by positivity
    exact Integrable.of_bound hcont.aestronglyMeasurable (1 / η ^ 2) (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (by nlinarith [sq_nonneg (x - E)]))
  refine integral_mono (hint η₂ h₂) (hint η₁ h₁) fun x ↦ ?_
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (by nlinarith [pow_le_pow_left₀ h₁.le h12 2])

/-- `edgeControl N ε ⟨E, η⟩` is nonincreasing in `η > 0`. -/
theorem edgeControl_antitone_im (N : ℕ) (ε : ℝ) {E η₁ η₂ : ℝ} (h₁ : 0 < η₁) (h12 : η₁ ≤ η₂) :
    edgeControl N ε (⟨E, η₂⟩ : ℂ) ≤ edgeControl N ε (⟨E, η₁⟩ : ℂ) := by
  have h₂ : 0 < η₂ := h₁.trans_le h12
  rw [edgeControl_def, edgeControl_def, edgePsi_def, edgePsi_def]
  have h1 : (resolventTransform (semicircleReal 0 1) (⟨E, η₂⟩ : ℂ)).im / ((N : ℝ) * η₂) ≤
      (resolventTransform (semicircleReal 0 1) (⟨E, η₁⟩ : ℂ)).im / ((N : ℝ) * η₁) := by
    rw [← div_div, ← div_div, div_right_comm _ (N : ℝ) η₂, div_right_comm _ (N : ℝ) η₁]
    exact div_le_div_of_nonneg_right (im_resolventTransform_div_im_antitone h₁ h12)
      (Nat.cast_nonneg N)
  have h2 : 1 / ((N : ℝ) * η₂) ≤ 1 / ((N : ℝ) * η₁) := by
    by_cases hN : N = 0
    · simp [hN]
    · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_left h12 hNpos.le)
  have hsq : Real.sqrt
      ((resolventTransform (semicircleReal 0 1) (⟨E, η₂⟩ : ℂ)).im / ((N : ℝ) * η₂)) ≤
      Real.sqrt ((resolventTransform (semicircleReal 0 1) (⟨E, η₁⟩ : ℂ)).im / ((N : ℝ) * η₁)) :=
    Real.sqrt_le_sqrt h1
  exact add_le_add (add_le_add hsq h2) le_rfl

/-- Comparing `edgeControl` across two nearby spectral points `z, z₀` with `‖z - z₀‖ ≤ 2 * N⁻⁶`
and `1 / N ≤ z.im, z₀.im`: `edgeControl N ε z₀ ≤ 3 * edgeControl N ε z`. -/
theorem edgeControl_le_three_mul_of_close {N : ℕ} (hN : 4 ≤ N) {ε : ℝ}
    {z z₀ : ℂ} (hz : (1 : ℝ) / N ≤ z.im) (hz₀ : (1 : ℝ) / N ≤ z₀.im)
    (hdist : ‖z - z₀‖ ≤ 2 * (N : ℝ) ^ (-6 : ℤ)) :
    edgeControl N ε z₀ ≤ 3 * edgeControl N ε z := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (by omega)
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hz_pos : 0 < z.im := lt_of_lt_of_le (by positivity) hz
  have hz₀_pos : 0 < z₀.im := lt_of_lt_of_le (by positivity) hz₀
  have hstep_le : 2 * (N : ℝ) ^ (-6 : ℤ) ≤ 1 / (2 * (N : ℝ)) := by
    rw [_root_.zpow_neg, show (6 : ℤ) = (6 : ℕ) from rfl, zpow_natCast,
      le_div_iff₀ (by positivity : (0 : ℝ) < 2 * N)]
    have h4 : (4 : ℝ) ≤ (N : ℝ) ^ 5 :=
      (show (4 : ℝ) ≤ (N : ℝ) ^ 1 by simpa using hN4).trans (pow_le_pow_right₀ hN1 (by norm_num))
    have hN6 : (N : ℝ) ^ 6 = (N : ℝ) * (N : ℝ) ^ 5 := by ring
    rw [hN6, mul_inv]
    have hsimp : 2 * ((N : ℝ)⁻¹ * ((N : ℝ) ^ 5)⁻¹) * (2 * (N : ℝ)) = 4 / (N : ℝ) ^ 5 := by
      field_simp [hNpos.ne']; ring
    rw [hsimp]
    exact (div_le_one (by positivity)).mpr h4
  have him_diff : |z.im - z₀.im| ≤ 2 * (N : ℝ) ^ (-6 : ℤ) :=
    (show |z.im - z₀.im| = |(z - z₀).im| by simp).trans_le
      ((Complex.abs_im_le_norm _).trans hdist)
  have hz_le_2z0 : z.im ≤ 2 * z₀.im := by
    have hhalf : 1 / (2 * (N : ℝ)) ≤ z₀.im := by
      have : (1 : ℝ) / (2 * (N : ℝ)) ≤ 1 / (N : ℝ) :=
        div_le_div_of_nonneg_left zero_le_one hNpos (by linarith)
      linarith
    linarith [(abs_le.mp him_diff).2, hstep_le, hhalf]
  have hinv_le : 1 / ((N : ℝ) * z₀.im) ≤ 2 / ((N : ℝ) * z.im) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hNpos]
  have hm_diff : |(resolventTransform (semicircleReal 0 1) z₀).im -
      (resolventTransform (semicircleReal 0 1) z).im| ≤ 2 * (N : ℝ) ^ (-5 : ℤ) := by
    have hlip := norm_resTrans_scReal_sub_le hz₀_pos hz_pos
    have h1 : |(resolventTransform (semicircleReal 0 1) z₀).im -
        (resolventTransform (semicircleReal 0 1) z).im| ≤ ‖z₀ - z‖ / z₀.im :=
      ((show |(resolventTransform (semicircleReal 0 1) z₀).im -
        (resolventTransform (semicircleReal 0 1) z).im| =
        |(resolventTransform (semicircleReal 0 1) z₀ -
          resolventTransform (semicircleReal 0 1) z).im| by simp).trans_le
        (Complex.abs_im_le_norm _)).trans hlip
    refine h1.trans ?_
    rw [norm_sub_rev]
    have hinv_z0 : z₀.im⁻¹ ≤ (N : ℝ) := by simpa using inv_anti₀ (by positivity) hz₀
    calc ‖z - z₀‖ / z₀.im = ‖z - z₀‖ * z₀.im⁻¹ := div_eq_mul_inv _ _
      _ ≤ (2 * (N : ℝ) ^ (-6 : ℤ)) * (N : ℝ) :=
          mul_le_mul hdist hinv_z0 (inv_nonneg.mpr hz₀_pos.le) (by positivity)
      _ = 2 * (N : ℝ) ^ (-5 : ℤ) := by
          rw [mul_assoc, ← zpow_add_one₀ hNpos.ne']; norm_num
  have hm_im_le : (resolventTransform (semicircleReal 0 1) z₀).im ≤
      (resolventTransform (semicircleReal 0 1) z).im + 2 * (N : ℝ) ^ (-5 : ℤ) := by
    linarith [(abs_le.mp hm_diff).2]
  have hNz0_ge1 : (1 : ℝ) ≤ (N : ℝ) * z₀.im := by
    simpa [hNpos.ne'] using mul_le_mul_of_nonneg_left hz₀ hNpos.le
  have hm_nn : 0 ≤ (resolventTransform (semicircleReal 0 1) z).im :=
    (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz_pos).le
  have hquot : (resolventTransform (semicircleReal 0 1) z₀).im / ((N : ℝ) * z₀.im) ≤
      2 * ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) +
        2 * (N : ℝ) ^ (-5 : ℤ) := by
    calc (resolventTransform (semicircleReal 0 1) z₀).im / ((N : ℝ) * z₀.im)
        ≤ ((resolventTransform (semicircleReal 0 1) z).im + 2 * (N : ℝ) ^ (-5 : ℤ)) /
            ((N : ℝ) * z₀.im) := div_le_div_of_nonneg_right hm_im_le (by positivity)
      _ = (resolventTransform (semicircleReal 0 1) z).im * (1 / ((N : ℝ) * z₀.im)) +
            2 * (N : ℝ) ^ (-5 : ℤ) / ((N : ℝ) * z₀.im) := by ring
      _ ≤ (resolventTransform (semicircleReal 0 1) z).im * (2 / ((N : ℝ) * z.im)) +
            2 * (N : ℝ) ^ (-5 : ℤ) := add_le_add (mul_le_mul_of_nonneg_left hinv_le hm_nn)
            (div_le_self (by positivity) hNz0_ge1)
      _ = _ := by ring
  have hsqrt_le :
      Real.sqrt ((resolventTransform (semicircleReal 0 1) z₀).im / ((N : ℝ) * z₀.im)) ≤
        2 * Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) +
          2 * (N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε) := by
    have hrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h2n5 : Real.sqrt (2 * (N : ℝ) ^ (-5 : ℤ)) ≤
        2 * (N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε) := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _),
        ← Real.rpow_mul hNpos.le, show (N : ℝ) ^ (-5 : ℤ) = (N : ℝ) ^ (-5 : ℝ) by norm_cast]
      have hexp : (-5 : ℝ) ≤ (-(1 : ℝ) / 3 - stage2Delta ε) * (2 : ℕ) := by
        rw [stage2Delta_def]; have : min ε 1 ≤ 1 := min_le_right _ _
        push_cast; linarith
      have hrp := Real.rpow_nonneg hNpos.le ((-(1 : ℝ) / 3 - stage2Delta ε) * (2 : ℕ))
      calc 2 * (N : ℝ) ^ (-5 : ℝ)
          ≤ 2 * (N : ℝ) ^ ((-(1 : ℝ) / 3 - stage2Delta ε) * (2 : ℕ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 hexp) (by norm_num)
        _ ≤ 2 ^ 2 * (N : ℝ) ^ ((-(1 : ℝ) / 3 - stage2Delta ε) * (2 : ℕ)) := by nlinarith
    have ha_nn : 0 ≤ 2 * ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) := by
      positivity
    have hb_nn : 0 ≤ 2 * (N : ℝ) ^ (-5 : ℤ) := by positivity
    have hsplit : Real.sqrt (2 * ((resolventTransform (semicircleReal 0 1) z).im /
        ((N : ℝ) * z.im)) + 2 * (N : ℝ) ^ (-5 : ℤ)) ≤
        Real.sqrt (2 * ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im))) +
          Real.sqrt (2 * (N : ℝ) ^ (-5 : ℤ)) := by
      refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
      rw [Real.sq_sqrt (by linarith)]
      nlinarith [Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn, Real.sqrt_nonneg
        (2 * ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im))),
        Real.sqrt_nonneg (2 * (N : ℝ) ^ (-5 : ℤ))]
    have hrtmul : Real.sqrt (2 * ((resolventTransform (semicircleReal 0 1) z).im /
        ((N : ℝ) * z.im))) ≤
        2 * Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) := by
      rw [Real.sqrt_mul (by norm_num)]
      exact mul_le_mul_of_nonneg_right hrt2 (Real.sqrt_nonneg _)
    exact ((Real.sqrt_le_sqrt hquot).trans hsplit).trans (add_le_add hrtmul h2n5)
  rw [edgeControl_def, edgeControl_def, edgePsi_def, edgePsi_def]
  have h1 : 0 ≤ Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) :=
    Real.sqrt_nonneg _
  have h2 : 0 ≤ 1 / ((N : ℝ) * z.im) := by positivity
  have h3 : 0 ≤ (N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε) := Real.rpow_nonneg hNpos.le _
  have h2div : 2 / ((N : ℝ) * z.im) = 2 * (1 / ((N : ℝ) * z.im)) := by ring
  linarith [hsqrt_le, hinv_le, h2div]

/-- Sharp two-branch quadratic stability: from `‖w * (w + a)‖ ≤ (1 / 100) * ‖w‖ ^ 2 + B`:
1. If `‖a‖ ≤ 30 * √B`, then `‖w‖ ≤ 35 * √B` unconditionally.
2. If `30 * √B < ‖a‖` and `‖w‖ ≤ ‖a‖ / 2`, then `‖w‖ ≤ 3 * B / ‖a‖` and `‖w‖ ≤ (1 / 10) * √B`. -/
theorem quadratic_stability_sharp {w a : ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hq : ‖w * (w + a)‖ ≤ (1 / 100) * ‖w‖ ^ 2 + B) :
    (‖a‖ ≤ 30 * Real.sqrt B → ‖w‖ ≤ 35 * Real.sqrt B) ∧
    (30 * Real.sqrt B < ‖a‖ → ‖w‖ ≤ ‖a‖ / 2 →
      ‖w‖ ≤ 3 * B / ‖a‖ ∧ ‖w‖ ≤ (1 / 10) * Real.sqrt B) := by
  rw [norm_mul] at hq
  constructor
  · intro ha
    by_contra hgt; push Not at hgt
    have hwa : (1 / 7) * ‖w‖ ≤ ‖w + a‖ := by
      have htri : ‖w‖ - ‖a‖ ≤ ‖w + a‖ := by
        have h1 := norm_add_le (w + a) (-a)
        rw [add_neg_cancel_right, norm_neg] at h1; linarith
      linarith
    have hmul : (1 / 7) * ‖w‖ ^ 2 ≤ (1 / 100) * ‖w‖ ^ 2 + B := by
      calc (1 / 7) * ‖w‖ ^ 2 = ‖w‖ * ((1 / 7) * ‖w‖) := by ring
        _ ≤ ‖w‖ * ‖w + a‖ := mul_le_mul_of_nonneg_left hwa (norm_nonneg w)
        _ ≤ (1 / 100) * ‖w‖ ^ 2 + B := hq
    have hsq : (35 * Real.sqrt B) ^ 2 < ‖w‖ ^ 2 :=
      pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
    rw [mul_pow, Real.sq_sqrt hB] at hsq
    nlinarith
  · intro ha hw
    have ha_pos : 0 < ‖a‖ := lt_of_le_of_lt (by positivity) ha
    have hwa : ‖a‖ / 2 ≤ ‖w + a‖ := by
      have htri : ‖a‖ - ‖w‖ ≤ ‖w + a‖ := by
        have h1 := norm_add_le (w + a) (-w)
        have heq : w + a + -w = a := by ring
        rw [heq, norm_neg] at h1; linarith
      linarith
    have h1 : (‖a‖ / 2) * ‖w‖ ≤ (1 / 100) * ‖w‖ ^ 2 + B := by
      calc (‖a‖ / 2) * ‖w‖ = ‖w‖ * (‖a‖ / 2) := by ring
        _ ≤ ‖w‖ * ‖w + a‖ := mul_le_mul_of_nonneg_left hwa (norm_nonneg w)
        _ ≤ _ := hq
    have h2 : ‖w‖ ^ 2 ≤ (‖a‖ / 2) * ‖w‖ := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hw (norm_nonneg w)
    have h3 : (99 / 200) * ‖a‖ * ‖w‖ ≤ B := by linarith
    have hw_div : ‖w‖ ≤ 3 * B / ‖a‖ := by
      rw [le_div_iff₀ ha_pos]; linarith [mul_nonneg ha_pos.le (norm_nonneg w)]
    refine ⟨hw_div, ?_⟩
    by_cases hB0 : B = 0
    · subst hB0; simp only [mul_zero, zero_div, Real.sqrt_zero] at hw_div ⊢; exact hw_div
    · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have hrt_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hBpos
      calc ‖w‖ ≤ 3 * B / ‖a‖ := hw_div
        _ ≤ 3 * B / (30 * Real.sqrt B) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) ha.le
        _ = (1 / 10) * Real.sqrt B := by
            have hsq := Real.mul_self_sqrt hB
            field_simp [hrt_pos.ne']; linarith

/-! ### Section 2: `MinorOffBdd`, peeled linear & left-`M₂` LDI, and `StrongPointLdi` -/

private lemma continuous_hermOfCoord_apply {N : ℕ} (a b : Fin N) :
    Continuous (fun g : Fin N × Fin N → ℝ ↦ hermOfCoord g a b) :=
  (continuous_apply b).comp ((continuous_apply a).comp (continuous_hermOfCoord N))

/-- Strengthened minor-resolvent bound event: in addition to `MinorBdd E z C I_G M_G`, every
non-two-step-adjacent entry of the minor resolvent `G^{(C)}` has norm at most `M_off`. -/
def MinorOffBdd {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (z : ℂ) (C : Finset (Fin N))
    (I_G M_G M_off : ℝ) : Set (Fin N × Fin N → ℝ) :=
  MinorBdd E z C I_G M_G ∩
    {g | ∀ k l : {k // k ∉ C}, ¬ twoStepAdj E.T k.1 l.1 →
      ‖((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
        (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ k l‖ ≤ M_off}

/-- Definitional membership characterization of `MinorOffBdd`. -/
@[simp] theorem mem_minorOffBdd_iff {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (z : ℂ) (C : Finset (Fin N))
    (I_G M_G M_off : ℝ) (g : Fin N × Fin N → ℝ) :
    g ∈ MinorOffBdd E z C I_G M_G M_off ↔
      g ∈ MinorBdd E z C I_G M_G ∧
      ∀ k l : {k // k ∉ C}, ¬ twoStepAdj E.T k.1 l.1 →
        ‖((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
          (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ k l‖ ≤ M_off := Iff.rfl

/-- `MinorOffBdd E z C I_G M_G M_off` is measurable whenever `z.im ≠ 0`. -/
theorem measurableSet_minorOffBdd {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {z : ℂ} (hz : z.im ≠ 0)
    (C : Finset (Fin N)) (I_G M_G M_off : ℝ) :
    MeasurableSet (MinorOffBdd E z C I_G M_G M_off) := by
  refine (measurableSet_minorBdd E hz C I_G M_G).inter ?_
  have heq : {g : Fin N × Fin N → ℝ | ∀ k l : {k // k ∉ C}, ¬ twoStepAdj E.T k.1 l.1 →
      ‖((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
        (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ k l‖ ≤ M_off} =
      ⋂ k : {k // k ∉ C}, ⋂ l : {k // k ∉ C}, ⋂ (_ : ¬ twoStepAdj E.T k.1 l.1),
        {g | ‖((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
          (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ k l‖ ≤ M_off} := by
    ext g; simp
  rw [heq]
  exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun l ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_le
      (continuous_norm.measurable.comp (continuous_minorResolvent_apply E hz C k l).measurable)
      measurable_const

/-- Deduces sharp `MinorOffBdd E z (comp E.T i) I_G (4 / z.re) M_off` and diagonal imaginary
bounds from the strong a priori resolvent estimates on `supportEvent E`. -/
theorem minorOffBdd_of_strong_apriori {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {g : Fin N × Fin N → ℝ}
    (hg_supp : g ∈ supportEvent E) (hB_op : ‖E.B‖ ≤ 1 / 8)
    {z : ℂ} (hre : 3 / 2 ≤ z.re) (hz : 0 < z.im) (hz2 : z.im ≤ 2)
    {Λ : ℝ} (hΛ_nn : 0 ≤ Λ) (hΛ_re : 180 * z.re * Λ ≤ 1)
    (hN_sq : 180 * 432 ^ 2 * (N : ℝ) ^ (-2 * stage2OffExp ε) ≤ (N : ℝ) ^ (-stage2DiagExp ε))
    (hclose : ∀ a b : Fin N,
      z.re * ‖E.res g z a b - blockResolvent E.B z a b‖ ≤ 1 / 50)
    (hΛ_in : ∀ a b : Fin N, twoStepAdj E.T a b →
      ‖E.res g z a b - blockResolvent E.B z a b‖ ≤ Λ)
    (hΛ_off : ∀ a b : Fin N, ¬ twoStepAdj E.T a b →
      ‖E.res g z a b‖ ≤ Λ + (16 / z.re ^ 2) *
        ∑ c ∈ comp E.T a, ∑ d ∈ comp E.T b, ‖hermOfCoord g c d‖) :
    let I_G : ℝ := 90 * (resolventTransform (semicircleReal 0 1) z).im +
      2 * Λ + (N : ℝ) ^ (-stage2DiagExp ε)
    let M_off : ℝ := 3 * (Λ + 192 * (N : ℝ) ^ (-stage2OffExp ε))
    (∀ k : Fin N, (E.res g z k k).im ≤ I_G) ∧
    (∀ i : Fin N, g ∈ MinorOffBdd E z (comp E.T i) I_G (4 / z.re) M_off) := by
  intro I_G M_off
  have hbt : E.blockTotal g = E.B := blockTotal_eq_B_of_mem_support E hg_supp
  have heq_rel := equivalence_twoStepAdj_of_goodGraph E.hT
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  have hdiag_im (k : Fin N) : (E.res g z k k).im ≤
      90 * (resolventTransform (semicircleReal 0 1) z).im + Λ := by
    have h1 := im_blockResolvent_diag_le E.hB_herm hB_op hre hz hz2 k
    have h2 : (E.res g z k k - blockResolvent E.B z k k).im ≤ Λ :=
      ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (hΛ_in k k (heq_rel.refl k))
    rw [Complex.sub_im] at h2; linarith
  have hdiag_im_le (k : Fin N) : (E.res g z k k).im ≤ I_G := by
    have hnn : 0 ≤ (N : ℝ) ^ (-stage2DiagExp ε) := Real.rpow_nonneg hNpos.le _
    dsimp only [I_G]; linarith [hdiag_im k]
  refine ⟨hdiag_im_le, fun i ↦ ?_⟩
  let C := comp E.T i
  have hmin0 := minorBdd_of_entrywise_close E (by rwa [hbt]) hre hz hz2
    (by simpa only [hbt] using hclose) i
  have hGC_inv : ‖((E.res g z).submatrix (Subtype.val : {a // a ∈ C} → Fin N)
      (Subtype.val : {a // a ∈ C} → Fin N))⁻¹‖ ≤ 10 * z.re := hmin0.2.1
  have hmin_bdd : ∀ k l : {k // k ∉ C},
      ‖((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
        (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ k l‖ ≤ 4 / z.re :=
    ((mem_minorBdd_iff E z C (4 / z.re) (4 / z.re) g).mp hmin0.2.2).2
  have hcardC : (Fintype.card {a // a ∈ C} : ℝ) ≤ 3 := by
    rw [Fintype.card_coe]; exact_mod_cast card_comp_le_three_of_goodGraph E.hT i
  have hoff_re (a b : Fin N) (hab : ¬ twoStepAdj E.T a b) :
      ‖E.res g z a b‖ ≤ Λ + (432 / z.re ^ 2) * (N : ℝ) ^ (-stage2OffExp ε) := by
    have hsum_le : ∑ c ∈ comp E.T a, ∑ d ∈ comp E.T b, ‖hermOfCoord g c d‖ ≤
        27 * (N : ℝ) ^ (-stage2OffExp ε) := by
      have ha3 : ((comp E.T a).card : ℝ) ≤ 3 := by
        exact_mod_cast card_comp_le_three_of_goodGraph E.hT a
      have hb3 : ((comp E.T b).card : ℝ) ≤ 3 := by
        exact_mod_cast card_comp_le_three_of_goodGraph E.hT b
      calc ∑ c ∈ comp E.T a, ∑ d ∈ comp E.T b, ‖hermOfCoord g c d‖
          ≤ ∑ _c ∈ comp E.T a, ∑ _d ∈ comp E.T b, (3 * (N : ℝ) ^ (-stage2OffExp ε)) :=
            Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun d _ ↦
              norm_hermOfCoord_le_of_support hg_supp c d
        _ = ((comp E.T a).card : ℝ) * ((comp E.T b).card : ℝ) *
              (3 * (N : ℝ) ^ (-stage2OffExp ε)) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 3 * 3 * (3 * (N : ℝ) ^ (-stage2OffExp ε)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul ha3 hb3 (Nat.cast_nonneg _) (by norm_num))
              (by positivity)
        _ = 27 * (N : ℝ) ^ (-stage2OffExp ε) := by ring
    exact (hΛ_off a b hab).trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left hsum_le
      (by positivity)).trans_eq (by ring)))
  have hoff_unif (a b : Fin N) (hab : ¬ twoStepAdj E.T a b) :
      ‖E.res g z a b‖ ≤ Λ + 192 * (N : ℝ) ^ (-stage2OffExp ε) := by
    have hdiv : 432 / z.re ^ 2 ≤ 192 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < z.re ^ 2)]; nlinarith
    have hnn : 0 ≤ (N : ℝ) ^ (-stage2OffExp ε) := Real.rpow_nonneg hNpos.le _
    exact (hoff_re a b hab).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hdiv hnn))
  have hnot_adj (k : {k // k ∉ C}) (c : {c // c ∈ C}) : ¬ twoStepAdj E.T k.1 c.1 := fun h ↦ by
    have hc_mem : c.1 ∈ comp E.T i := c.2
    rw [comp_def, Finset.mem_filter] at hc_mem
    have hik : twoStepAdj E.T i k.1 := heq_rel.trans hc_mem.2 (heq_rel.symm h)
    have hk_mem : k.1 ∈ comp E.T i := by
      rw [comp_def, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hik⟩
    exact k.2 hk_mem
  have hnot_adj' (c : {c // c ∈ C}) (k : {k // k ∉ C}) : ¬ twoStepAdj E.T c.1 k.1 :=
    fun h ↦ hnot_adj k c (heq_rel.symm h)
  have hdiff_res (k l : {k // k ∉ C}) :
      E.res g z k.1 l.1 - ((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
          (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ k l =
        ∑ d : {d // d ∈ C}, ∑ c : {c // c ∈ C}, E.res g z k.1 c.1 *
          ((E.res g z).submatrix (Subtype.val : {a // a ∈ C} → Fin N)
            (Subtype.val : {a // a ∈ C} → Fin N))⁻¹ c d * E.res g z d.1 l.1 := by
    have hsub := congrFun (congrFun
      (submatrix_inv_sub_smul_one_sub_minor (E.isHermitian_mat g) hz.ne' C) k) l
    simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.mul_apply,
      EdgeEnsembleHyp.res_def, Finset.sum_mul] at hsub ⊢
    exact hsub
  have hclose_off (k : {k // k ∉ C}) (c : {c // c ∈ C}) :
      ‖E.res g z c.1 k.1‖ ≤ 1 / (50 * z.re) := by
    have hM2 : blockResolvent E.B z c.1 k.1 = 0 :=
      blockResolvent_apply_eq_zero_of_not_rel heq_rel E.hB_herm
        (fun x y hxy ↦ E.b_eq_zero_of_not_twoStepAdj hxy) hz (hnot_adj' c k)
    have h1 := hclose c.1 k.1; rw [hM2, sub_zero] at h1
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 50 * z.re)]; linarith
  rw [mem_minorOffBdd_iff, mem_minorBdd_iff]
  refine ⟨⟨fun k ↦ ?_, hmin_bdd⟩, fun k l hkl ↦ ?_⟩
  · set u : ℝ := Λ + (432 / z.re ^ 2) * (N : ℝ) ^ (-stage2OffExp ε)
    have hu_nn : 0 ≤ u := by positivity
    have hdiff_le : ‖E.res g z k.1 k.1 - ((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
        (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ k k‖ ≤ 90 * z.re * u ^ 2 := by
      rw [hdiff_res k k]
      calc ‖∑ d : {d // d ∈ C}, ∑ c : {c // c ∈ C}, E.res g z k.1 c.1 *
              ((E.res g z).submatrix (Subtype.val : {a // a ∈ C} → Fin N)
                (Subtype.val : {a // a ∈ C} → Fin N))⁻¹ c d * E.res g z d.1 k.1‖
          ≤ ∑ _d : {d // d ∈ C}, ∑ _c : {c // c ∈ C}, (u * (10 * z.re) * u) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ by
                rw [norm_mul, norm_mul]
                exact mul_le_mul (mul_le_mul (hoff_re k.1 c.1 (hnot_adj k c))
                  ((Matrix.norm_apply_le_l2_opNorm _ c d).trans hGC_inv)
                  (norm_nonneg _) hu_nn) (hoff_re d.1 k.1 (hnot_adj' d k))
                  (norm_nonneg _) (by positivity)))
        _ = (Fintype.card {c // c ∈ C} : ℝ) ^ 2 * (10 * z.re * u ^ 2) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 3 ^ 2 * (10 * z.re * u ^ 2) :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (Nat.cast_nonneg _) hcardC 2) (by positivity)
        _ = 90 * z.re * u ^ 2 := by ring
    have h90_le : 90 * z.re * u ^ 2 ≤ Λ + (N : ℝ) ^ (-stage2DiagExp ε) := by
      have hsq : u ^ 2 ≤ 2 * Λ ^ 2 +
          2 * ((432 / z.re ^ 2) * (N : ℝ) ^ (-stage2OffExp ε)) ^ 2 := by
        dsimp only [u]; nlinarith [sq_nonneg (Λ - (432 / z.re ^ 2) * (N : ℝ) ^ (-stage2OffExp ε))]
      have ht1 : 180 * z.re * Λ ^ 2 ≤ Λ := by nlinarith
      have hrpow : ((N : ℝ) ^ (-stage2OffExp ε)) ^ 2 = (N : ℝ) ^ (-2 * stage2OffExp ε) := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]; congr 1; push_cast; ring
      have hz3 : (1 : ℝ) ≤ z.re ^ 3 := by nlinarith
      have hre_div : 90 * z.re * (2 * ((432 / z.re ^ 2) * (N : ℝ) ^ (-stage2OffExp ε)) ^ 2) =
          (180 * 432 ^ 2 * (N : ℝ) ^ (-2 * stage2OffExp ε)) / z.re ^ 3 := by
        rw [mul_pow, hrpow]; field_simp [show z.re ≠ 0 by linarith]; ring
      have ht2 : 90 * z.re * (2 * ((432 / z.re ^ 2) * (N : ℝ) ^ (-stage2OffExp ε)) ^ 2) ≤
          (N : ℝ) ^ (-stage2DiagExp ε) := by
        rw [hre_div]; exact (div_le_self (by positivity) hz3).trans hN_sq
      nlinarith
    have him_sub : (((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
        (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ k k).im - (E.res g z k.1 k.1).im ≤
        90 * z.re * u ^ 2 := by
      have h1 := abs_le.mp ((Complex.abs_im_le_norm _).trans hdiff_le)
      rw [Complex.sub_im] at h1; linarith [h1.1]
    dsimp only [I_G]; linarith [hdiag_im k.1, h90_le, him_sub]
  · set u : ℝ := Λ + 192 * (N : ℝ) ^ (-stage2OffExp ε)
    have hu_nn : 0 ≤ u := by positivity
    have hdiff_le : ‖E.res g z k.1 l.1 - ((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
        (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ k l‖ ≤ 2 * u := by
      rw [hdiff_res k l]
      calc ‖∑ d : {d // d ∈ C}, ∑ c : {c // c ∈ C}, E.res g z k.1 c.1 *
              ((E.res g z).submatrix (Subtype.val : {a // a ∈ C} → Fin N)
                (Subtype.val : {a // a ∈ C} → Fin N))⁻¹ c d * E.res g z d.1 l.1‖
          ≤ ∑ _d : {d // d ∈ C}, ∑ _c : {c // c ∈ C}, (u * (10 * z.re) * (1 / (50 * z.re))) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ by
                rw [norm_mul, norm_mul]
                exact mul_le_mul (mul_le_mul (hoff_unif k.1 c.1 (hnot_adj k c))
                  ((Matrix.norm_apply_le_l2_opNorm _ c d).trans hGC_inv)
                  (norm_nonneg _) hu_nn) (hclose_off l d)
                  (norm_nonneg _) (by positivity)))
        _ = (Fintype.card {c // c ∈ C} : ℝ) ^ 2 * ((1 / 5) * u) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have hz0 : z.re ≠ 0 := by linarith
            field_simp [hz0]; ring
        _ ≤ 3 ^ 2 * ((1 / 5) * u) :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (Nat.cast_nonneg _) hcardC 2) (by positivity)
        _ ≤ 2 * u := by linarith
    have htri := norm_sub_le (E.res g z k.1 l.1)
      (E.res g z k.1 l.1 - ((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
        (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ k l)
    rw [sub_sub_cancel] at htri
    have hkl_bd := hoff_unif k.1 l.1 hkl
    dsimp only [M_off]; linarith

private lemma iIndepFun_cut_row {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (C : Finset (Fin N))
    (g₂ : {p // p ∉ rowCutCoords C} → ℝ) {a : Fin N} (ha : a ∈ C) :
    iIndepFun (fun (k : {k // k ∉ C}) (g₁ : {p // p ∈ rowCutCoords C} → ℝ) ↦
        hermOfCoord ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N × Fin N ↦ ℝ)
          (· ∈ rowCutCoords C)).symm (g₁, g₂)) a k.1)
      (Measure.pi (fun p : {p // p ∈ rowCutCoords C} ↦ E.ν p.1)) :=
  (iIndepFun_hermOfCoord_cut E C g₂).precomp
    (g := fun k : {k // k ∉ C} ↦ ((⟨a, ha⟩ : {u // u ∈ C}), k)) fun _ _ h ↦
      (Prod.mk.inj h).2

/-- Conditional LDI tail bound for the peeled off-block linear form
`∑_{k ∉ C, ¬ twoStepAdj E.T k j} hermOfCoord g a k * G^{(C)}_{k, j}` on `MinorOffBdd`. -/
theorem prob_offdiag_peeled_linear_bad_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {z : ℂ} (hz : 0 < z.im)
    {i a j : Fin N} (ha : a ∈ comp E.T i) (hj : j ∉ comp E.T i)
    {I_G M_G M_off t : ℝ} (hM : 0 ≤ M_off) (ht : 0 < t) {m : ℕ} (hm : 1 ≤ m) :
    let C := comp E.T i
    (Measure.pi E.ν).real (MinorOffBdd E z C I_G M_G M_off ∩ {g |
      t < ‖∑ k ∈ Finset.univ.filter (fun k : {k // k ∉ C} ↦ ¬ twoStepAdj E.T k.1 j),
        hermOfCoord g a k.1 * ((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
          (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ k ⟨j, hj⟩‖}) ≤
      (8 * (m : ℝ) * (Real.sqrt (2 * C_v * I_G / (N * z.im)) +
        3 * (N : ℝ) ^ (-stage2OffExp ε) * M_off) / t) ^ (2 * m) := by
  let _ := E.hν_prob
  intro C
  refine prob_inter_le_of_fiber (rowCutCoords C)
    (measurableSet_minorOffBdd E hz.ne' C I_G M_G M_off)
    (measurableSet_lt measurable_const (continuous_norm.measurable.comp
      (Finset.measurable_sum _ fun k _ ↦ (continuous_hermOfCoord_apply a k.1).measurable.mul
        (continuous_minorResolvent_apply E hz.ne' C k ⟨j, hj⟩).measurable)))
    (fun g g' heq ↦ by
      simp only [mem_minorOffBdd_iff, mem_minorBdd_iff,
        mat_submatrix_compl_eq_of_eq_compl E C heq])
    (by positivity) fun g₂ hg₂ ↦ ?_
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N × Fin N ↦ ℝ) (· ∈ rowCutCoords C)
  let R := ((E.mat (e.symm (0, g₂))).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
    (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹
  have hR_eq (g₁ : {p // p ∈ rowCutCoords C} → ℝ) :
      ((E.mat (e.symm (g₁, g₂))).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
        (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ = R := by
    congr 2; refine mat_submatrix_compl_eq_of_eq_compl E C fun p hp ↦ by simp [e, hp]
  let w (k : {k // k ∉ C}) : ℂ := if twoStepAdj E.T k.1 j then 0 else R k ⟨j, hj⟩
  have hset : {g₁ | e.symm (g₁, g₂) ∈ {g | t < ‖∑ k ∈ Finset.univ.filter
      (fun k : {k // k ∉ C} ↦ ¬ twoStepAdj E.T k.1 j),
      hermOfCoord g a k.1 * ((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
        (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ k ⟨j, hj⟩‖}} =
      {g₁ | t < ‖∑ k : {k // k ∉ C}, w k * hermOfCoord (e.symm (g₁, g₂)) a k.1‖} := by
    ext g₁; change (t < ‖∑ k ∈ Finset.univ.filter
      (fun k : {k // k ∉ C} ↦ ¬ twoStepAdj E.T k.1 j),
      hermOfCoord (e.symm (g₁, g₂)) a k.1 * ((E.mat (e.symm (g₁, g₂))).submatrix
        (Subtype.val : {k // k ∉ C} → Fin N) (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹
          k ⟨j, hj⟩‖) ↔ _
    refine iff_of_eq (congrArg (t < ‖·‖) ?_)
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [w]
    by_cases hkj : twoStepAdj E.T k.1 j
    · rw [ite_eq_right (fun h ↦ h hkj), ite_eq_left hkj, zero_mul]
    · rw [ite_eq_left hkj, ite_eq_right hkj, congrFun (congrFun (hR_eq g₁) k) ⟨j, hj⟩, mul_comm]
  change (Measure.pi _).real {g₁ | e.symm (g₁, g₂) ∈ {g | t < ‖∑ k ∈ Finset.univ.filter
      (fun k : {k // k ∉ C} ↦ ¬ twoStepAdj E.T k.1 j),
      hermOfCoord g a k.1 * ((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
        (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ k ⟨j, hj⟩‖}} ≤ _
  rw [hset]
  have hmom (k : {k // k ∉ C}) := hermOfCoord_cut_moments E g₂ ha k.2
  have hw_bdd (k : {k // k ∉ C}) : ‖w k‖ ≤ M_off := by
    dsimp only [w]
    split_ifs with hkj
    · rwa [norm_zero]
    · exact ((mem_minorOffBdd_iff E z C I_G M_G M_off _).mp hg₂).2 k ⟨j, hj⟩ hkj
  have hprob := prob_linear_gt_le (iIndepFun_cut_row E C g₂ ha)
    (fun k ↦ (hmom k).1) (fun k ↦ (hmom k).2.1)
    (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg N) _))
    (fun k ↦ (hmom k).2.2.1) (Real.sqrt_nonneg (2 * C_v / N))
    (fun k ↦ by
      rw [Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) E.hC_v.le) (Nat.cast_nonneg N))]
      exact (hmom k).2.2.2.2.1)
    hM hw_bdd hm ht
  have hward : ∑ k : {k // k ∉ C}, ‖w k‖ ^ 2 ≤ I_G / z.im := by
    have hle : ∑ k : {k // k ∉ C}, ‖w k‖ ^ 2 ≤ ∑ k : {k // k ∉ C}, ‖R k ⟨j, hj⟩‖ ^ 2 :=
      Finset.sum_le_sum fun k _ ↦ by
        dsimp only [w]; split_ifs <;> [simp; exact le_rfl]
    have hAherm := (E.isHermitian_mat (e.symm (0, g₂))).submatrix
      (Subtype.val : {k // k ∉ C} → Fin N)
    have him := ((mem_minorBdd_iff E z C I_G M_G _).mp
      ((mem_minorOffBdd_iff E z C I_G M_G M_off _).mp hg₂).1).1 ⟨j, hj⟩
    exact hle.trans ((sum_norm_inv_sub_smul_one_col_sq hAherm hz.ne' ⟨j, hj⟩).le.trans
      (div_le_div_of_nonneg_right him hz.le))
  have hinner : Real.sqrt (2 * C_v / N) * Real.sqrt (∑ k : {k // k ∉ C}, ‖w k‖ ^ 2) ≤
      Real.sqrt (2 * C_v * I_G / (N * z.im)) :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hward) (Real.sqrt_nonneg _)).trans_eq (by
      rw [← Real.sqrt_mul (div_nonneg (mul_nonneg (by norm_num) E.hC_v.le) (Nat.cast_nonneg N)),
        div_mul_div_comm])
  exact hprob.trans (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add hinner le_rfl) (by positivity)) ht.le) _)

/-- Conditional LDI tail bound for the left `M₂`-linear form
`∑_{l ∉ C} star (hermOfCoord g b l) * ∑_{k ∉ C} E.M₂ a k * G^{(C)}_{k, l}` (`a, b ∈ comp E.T i`).
-/
theorem prob_block_linear_M2_left_bad_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {z : ℂ} (hz : 0 < z.im)
    {i a b : Fin N} (ha : a ∈ comp E.T i) (hb : b ∈ comp E.T i)
    {I_G M_G t : ℝ} (hI : 0 ≤ I_G) (ht : 0 < t) {m : ℕ} (hm : 1 ≤ m) :
    let C := comp E.T i
    (Measure.pi E.ν).real (MinorBdd E z C I_G M_G ∩ {g |
      t < ‖∑ l : {l // l ∉ C}, star (hermOfCoord g b l.1) *
        ∑ k : {k // k ∉ C}, E.M₂ a k.1 *
          ((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
            (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ k l‖}) ≤
      (8 * (m : ℝ) * (Real.sqrt (2 * C_v * C_M * I_G / ((N : ℝ) ^ 2 * z.im)) +
        3 * (N : ℝ) ^ (-stage2OffExp ε) * Real.sqrt (C_M * I_G / ((N : ℝ) ^ 2 * z.im))) / t) ^
        (2 * m) := by
  let _ := E.hν_prob
  intro C
  refine prob_inter_le_of_fiber (rowCutCoords C) (measurableSet_minorBdd E hz.ne' C I_G M_G)
    (measurableSet_lt measurable_const (continuous_norm.measurable.comp
      (Finset.measurable_sum _ fun l _ ↦
        (continuous_star.comp (continuous_hermOfCoord_apply b l.1)).measurable.mul
        (Finset.measurable_sum _ fun k _ ↦
          measurable_const.mul (continuous_minorResolvent_apply E hz.ne' C k l).measurable))))
    (fun g g' heq ↦ by simp only [mem_minorBdd_iff, mat_submatrix_compl_eq_of_eq_compl E C heq])
    (by positivity) fun g₂ hg₂ ↦ ?_
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N × Fin N ↦ ℝ) (· ∈ rowCutCoords C)
  let R := ((E.mat (e.symm (0, g₂))).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
    (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹
  have hR_eq (g₁ : {p // p ∈ rowCutCoords C} → ℝ) :
      ((E.mat (e.symm (g₁, g₂))).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
        (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ = R := by
    congr 2; refine mat_submatrix_compl_eq_of_eq_compl E C fun p hp ↦ by simp [e, hp]
  let w (l : {l // l ∉ C}) : ℂ := star (∑ k : {k // k ∉ C}, E.M₂ a k.1 * R k l)
  have hset : {g₁ | e.symm (g₁, g₂) ∈ {g | t < ‖∑ l : {l // l ∉ C},
      star (hermOfCoord g b l.1) * ∑ k : {k // k ∉ C}, E.M₂ a k.1 *
        ((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
          (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ k l‖}} =
      {g₁ | t < ‖∑ l : {l // l ∉ C}, w l * hermOfCoord (e.symm (g₁, g₂)) b l.1‖} := by
    ext g₁; change (t < ‖∑ l : {l // l ∉ C}, star (hermOfCoord (e.symm (g₁, g₂)) b l.1) *
      ∑ k : {k // k ∉ C}, E.M₂ a k.1 * ((E.mat (e.symm (g₁, g₂))).submatrix
        (Subtype.val : {k // k ∉ C} → Fin N) (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹
          k l‖) ↔ _
    have hst : ‖∑ l : {l // l ∉ C}, star (hermOfCoord (e.symm (g₁, g₂)) b l.1) *
        ∑ k : {k // k ∉ C}, E.M₂ a k.1 * R k l‖ =
        ‖∑ l : {l // l ∉ C}, w l * hermOfCoord (e.symm (g₁, g₂)) b l.1‖ := by
      rw [← norm_star, star_sum]
      congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [star_mul, star_star]
    refine iff_of_eq (congrArg (t < ·) ?_)
    rw [← hst]; congr 1
    exact Finset.sum_congr rfl fun l _ ↦ by
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [congrFun (congrFun (hR_eq g₁) k) l]
  change (Measure.pi _).real {g₁ | e.symm (g₁, g₂) ∈ {g | t < ‖∑ l : {l // l ∉ C},
      star (hermOfCoord g b l.1) * ∑ k : {k // k ∉ C}, E.M₂ a k.1 *
        ((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
          (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ k l‖}} ≤ _
  rw [hset]
  have hmom (l : {l // l ∉ C}) := hermOfCoord_cut_moments E g₂ hb l.2
  have hM2_sq : ∑ k : {k // k ∉ C}, ‖E.M₂ a k.1‖ ^ 2 ≤ C_M / (N : ℝ) ^ 2 := by
    have hsub : ∑ k : {k // k ∉ C}, ‖E.M₂ a k.1‖ ^ 2 = ∑ k ∈ Cᶜ, ‖E.M₂ a k‖ ^ 2 := by
      rw [← Finset.sum_coe_sort Cᶜ]
      exact Finset.sum_bij (fun k _ ↦ ⟨k.1, Finset.mem_compl.mpr k.2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
        (fun y _ ↦ ⟨⟨y.1, Finset.mem_compl.mp y.2⟩, Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl
    rw [hsub]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_erase.mpr
      ⟨fun hka ↦ Finset.mem_compl.mp hk (hka ▸ ha), Finset.mem_univ k⟩)
      (fun _ _ _ ↦ sq_nonneg _)).trans (E.hM₂_row a)
  have hAherm := (E.isHermitian_mat (e.symm (0, g₂))).submatrix
    (Subtype.val : {k // k ∉ C} → Fin N)
  have hw_pt (l : {l // l ∉ C}) : ‖w l‖ ≤ Real.sqrt (C_M * I_G / ((N : ℝ) ^ 2 * z.im)) := by
    rw [show ‖w l‖ = ‖∑ k : {k // k ∉ C}, E.M₂ a k.1 * R k l‖ by
      dsimp only [w]; exact norm_star _]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun k : {k // k ∉ C} ↦ ‖E.M₂ a k.1‖) (fun k : {k // k ∉ C} ↦ ‖R k l‖)
    have hward : ∑ k : {k // k ∉ C}, ‖R k l‖ ^ 2 ≤ I_G / z.im :=
      (sum_norm_inv_sub_smul_one_col_sq hAherm hz.ne' l).le.trans
        (div_le_div_of_nonneg_right (((mem_minorBdd_iff E z C I_G M_G _).mp hg₂).1 l) hz.le)
    have hnorm : ‖∑ k : {k // k ∉ C}, E.M₂ a k.1 * R k l‖ ≤
        ∑ k : {k // k ∉ C}, ‖E.M₂ a k.1‖ * ‖R k l‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by rw [norm_mul])
    have hsq : ‖∑ k : {k // k ∉ C}, E.M₂ a k.1 * R k l‖ ^ 2 ≤
        C_M * I_G / ((N : ℝ) ^ 2 * z.im) := by
      calc ‖∑ k : {k // k ∉ C}, E.M₂ a k.1 * R k l‖ ^ 2
          ≤ (∑ k : {k // k ∉ C}, ‖E.M₂ a k.1‖ * ‖R k l‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ ≤ (∑ k : {k // k ∉ C}, ‖E.M₂ a k.1‖ ^ 2) * (∑ k : {k // k ∉ C}, ‖R k l‖ ^ 2) := hcs
        _ ≤ (C_M / (N : ℝ) ^ 2) * (I_G / z.im) :=
            mul_le_mul hM2_sq hward (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              (div_nonneg E.hC_M.le (sq_nonneg _))
        _ = C_M * I_G / ((N : ℝ) ^ 2 * z.im) := by ring
    exact Real.le_sqrt_of_sq_le hsq
  have hw_l2 : ∑ l : {l // l ∉ C}, ‖w l‖ ^ 2 ≤ C_M * I_G / ((N : ℝ) * z.im) := by
    have hcard : (Fintype.card {l // l ∉ C} : ℝ) ≤ N := by
      have hle : Fintype.card {l // l ∉ C} ≤ Fintype.card (Fin N) := Fintype.card_subtype_le _
      rw [Fintype.card_fin] at hle; exact_mod_cast hle
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
    have hCM_nn : 0 ≤ C_M := E.hC_M.le
    calc ∑ l : {l // l ∉ C}, ‖w l‖ ^ 2
        ≤ ∑ _l : {l // l ∉ C}, (C_M * I_G / ((N : ℝ) ^ 2 * z.im)) :=
          Finset.sum_le_sum fun l _ ↦ by
            have h1 := pow_le_pow_left₀ (norm_nonneg _) (hw_pt l) 2
            rwa [Real.sq_sqrt (by positivity)] at h1
      _ = (Fintype.card {l // l ∉ C} : ℝ) * (C_M * I_G / ((N : ℝ) ^ 2 * z.im)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (C_M * I_G / ((N : ℝ) ^ 2 * z.im)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = C_M * I_G / ((N : ℝ) * z.im) := by field_simp [hNpos.ne', hz.ne']
  have hprob := prob_linear_gt_le (iIndepFun_cut_row E C g₂ hb)
    (fun l ↦ (hmom l).1) (fun l ↦ (hmom l).2.1)
    (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg N) _))
    (fun l ↦ (hmom l).2.2.1) (Real.sqrt_nonneg (2 * C_v / N))
    (fun l ↦ by
      rw [Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) E.hC_v.le) (Nat.cast_nonneg N))]
      exact (hmom l).2.2.2.2.1)
    (Real.sqrt_nonneg _) hw_pt hm ht
  have hinner : Real.sqrt (2 * C_v / N) * Real.sqrt (∑ l : {l // l ∉ C}, ‖w l‖ ^ 2) ≤
      Real.sqrt (2 * C_v * C_M * I_G / ((N : ℝ) ^ 2 * z.im)) :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hw_l2) (Real.sqrt_nonneg _)).trans_eq (by
      rw [← Real.sqrt_mul (div_nonneg (mul_nonneg (by norm_num) E.hC_v.le) (Nat.cast_nonneg N)),
        div_mul_div_comm]; congr 1; ring)
  exact hprob.trans (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add hinner le_rfl) (by positivity)) ht.le) _)

/-- Combined single-point strong LDI event at spectral parameter `z`: conditioned on
`MinorOffBdd` / `MinorBdd`, all peeled off-block linear sums, left/right `M₂`-linear sums,
off-diagonal block quadratic sums, and diagonal block quadratic sums satisfy their thresholds. -/
def StrongPointLdi {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (z : ℂ)
    (I_G M_G M_off τ_L τ_M τ_Q τ_D : ℝ) : Set (Fin N × Fin N → ℝ) :=
  {g | ∀ i : Fin N,
    let C := comp E.T i
    let R := ((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
      (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹
    (g ∈ MinorOffBdd E z C I_G M_G M_off →
      ∀ (a : {a // a ∈ C}) (j : {j // j ∉ C}),
        ‖∑ k ∈ Finset.univ.filter (fun k : {k // k ∉ C} ↦ ¬ twoStepAdj E.T k.1 j.1),
          hermOfCoord g a.1 k.1 * R k j‖ ≤ τ_L) ∧
    (g ∈ MinorBdd E z C I_G M_G →
      (∀ a b : {a // a ∈ C},
        ‖∑ k : {k // k ∉ C}, hermOfCoord g a.1 k.1 *
          ∑ l : {l // l ∉ C}, R k l * E.M₂ l.1 b.1‖ ≤ τ_M ∧
        ‖∑ l : {l // l ∉ C}, star (hermOfCoord g b.1 l.1) *
          ∑ k : {k // k ∉ C}, E.M₂ a.1 k.1 * R k l‖ ≤ τ_M) ∧
      (∀ a b : {a // a ∈ C},
        ‖∑ k : {k // k ∉ C}, ∑ l : {l // l ∉ C},
          (if a.1 = b.1 ∧ k = l then (0 : ℂ) else R k l) *
            hermOfCoord g a.1 k.1 * star (hermOfCoord g b.1 l.1)‖ ≤ τ_Q) ∧
      (∀ a : {a // a ∈ C},
        ‖∑ k : {k // k ∉ C}, R k k *
          ((‖hermOfCoord g a.1 k.1‖ ^ 2 -
            ((∫ x, x ^ 2 ∂(E.ν (a.1, k.1))) +
              ∫ x, x ^ 2 ∂(E.ν (k.1, a.1))) : ℝ) : ℂ)‖ ≤ τ_D))}

/-- Definitional membership characterization of `StrongPointLdi`. -/
@[simp] theorem mem_strongPointLdi_iff {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (z : ℂ)
    (I_G M_G M_off τ_L τ_M τ_Q τ_D : ℝ) (g : Fin N × Fin N → ℝ) :
    g ∈ StrongPointLdi E z I_G M_G M_off τ_L τ_M τ_Q τ_D ↔
      ∀ i : Fin N,
        let C := comp E.T i
        let R := ((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
          (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹
        (g ∈ MinorOffBdd E z C I_G M_G M_off →
          ∀ (a : {a // a ∈ C}) (j : {j // j ∉ C}),
            ‖∑ k ∈ Finset.univ.filter (fun k : {k // k ∉ C} ↦ ¬ twoStepAdj E.T k.1 j.1),
              hermOfCoord g a.1 k.1 * R k j‖ ≤ τ_L) ∧
        (g ∈ MinorBdd E z C I_G M_G →
          (∀ a b : {a // a ∈ C},
            ‖∑ k : {k // k ∉ C}, hermOfCoord g a.1 k.1 *
              ∑ l : {l // l ∉ C}, R k l * E.M₂ l.1 b.1‖ ≤ τ_M ∧
            ‖∑ l : {l // l ∉ C}, star (hermOfCoord g b.1 l.1) *
              ∑ k : {k // k ∉ C}, E.M₂ a.1 k.1 * R k l‖ ≤ τ_M) ∧
          (∀ a b : {a // a ∈ C},
            ‖∑ k : {k // k ∉ C}, ∑ l : {l // l ∉ C},
              (if a.1 = b.1 ∧ k = l then (0 : ℂ) else R k l) *
                hermOfCoord g a.1 k.1 * star (hermOfCoord g b.1 l.1)‖ ≤ τ_Q) ∧
          (∀ a : {a // a ∈ C},
            ‖∑ k : {k // k ∉ C}, R k k *
              ((‖hermOfCoord g a.1 k.1‖ ^ 2 -
                ((∫ x, x ^ 2 ∂(E.ν (a.1, k.1))) +
                  ∫ x, x ^ 2 ∂(E.ν (k.1, a.1))) : ℝ) : ℂ)‖ ≤ τ_D)) := Iff.rfl

/-- `StrongPointLdi` is measurable whenever `z.im ≠ 0`. -/
theorem measurableSet_strongPointLdi {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {z : ℂ} (hz : z.im ≠ 0)
    (I_G M_G M_off τ_L τ_M τ_Q τ_D : ℝ) :
    MeasurableSet (StrongPointLdi E z I_G M_G M_off τ_L τ_M τ_Q τ_D) := by
  let S_L (i : Fin N) := (MinorOffBdd E z (comp E.T i) I_G M_G M_off)ᶜ ∪
    ⋂ a : {a // a ∈ comp E.T i}, ⋂ j : {j // j ∉ comp E.T i}, {g |
      ‖∑ k ∈ Finset.univ.filter (fun k : {k // k ∉ comp E.T i} ↦ ¬ twoStepAdj E.T k.1 j.1),
        hermOfCoord g a.1 k.1 * ((E.mat g).submatrix (Subtype.val : {k // k ∉ comp E.T i} → Fin N)
          (Subtype.val : {k // k ∉ comp E.T i} → Fin N) - z • 1)⁻¹ k j‖ ≤ τ_L}
  let S_M1 (i : Fin N) := ⋂ a : {a // a ∈ comp E.T i}, ⋂ b : {b // b ∈ comp E.T i}, {g |
    ‖∑ k : {k // k ∉ comp E.T i}, hermOfCoord g a.1 k.1 *
      ∑ l : {l // l ∉ comp E.T i}, ((E.mat g).submatrix
        (Subtype.val : {k // k ∉ comp E.T i} → Fin N)
        (Subtype.val : {k // k ∉ comp E.T i} → Fin N) - z • 1)⁻¹ k l * E.M₂ l.1 b.1‖ ≤ τ_M}
  let S_M2 (i : Fin N) := ⋂ a : {a // a ∈ comp E.T i}, ⋂ b : {b // b ∈ comp E.T i}, {g |
    ‖∑ l : {l // l ∉ comp E.T i}, star (hermOfCoord g b.1 l.1) *
      ∑ k : {k // k ∉ comp E.T i}, E.M₂ a.1 k.1 * ((E.mat g).submatrix
        (Subtype.val : {k // k ∉ comp E.T i} → Fin N)
        (Subtype.val : {k // k ∉ comp E.T i} → Fin N) - z • 1)⁻¹ k l‖ ≤ τ_M}
  let S_Q (i : Fin N) := ⋂ a : {a // a ∈ comp E.T i}, ⋂ b : {b // b ∈ comp E.T i}, {g |
    ‖∑ k : {k // k ∉ comp E.T i}, ∑ l : {l // l ∉ comp E.T i},
      (if a.1 = b.1 ∧ k = l then (0 : ℂ) else ((E.mat g).submatrix
        (Subtype.val : {k // k ∉ comp E.T i} → Fin N)
        (Subtype.val : {k // k ∉ comp E.T i} → Fin N) - z • 1)⁻¹ k l) *
        hermOfCoord g a.1 k.1 * star (hermOfCoord g b.1 l.1)‖ ≤ τ_Q}
  let S_D (i : Fin N) := ⋂ a : {a // a ∈ comp E.T i}, {g |
    ‖∑ k : {k // k ∉ comp E.T i}, ((E.mat g).submatrix
        (Subtype.val : {k // k ∉ comp E.T i} → Fin N)
        (Subtype.val : {k // k ∉ comp E.T i} → Fin N) - z • 1)⁻¹ k k *
      ((‖hermOfCoord g a.1 k.1‖ ^ 2 -
        ((∫ x, x ^ 2 ∂(E.ν (a.1, k.1))) + ∫ x, x ^ 2 ∂(E.ν (k.1, a.1))) : ℝ) : ℂ)‖ ≤ τ_D}
  have heq : StrongPointLdi E z I_G M_G M_off τ_L τ_M τ_Q τ_D =
      ⋂ i : Fin N, S_L i ∩ ((MinorBdd E z (comp E.T i) I_G M_G)ᶜ ∪
        ((S_M1 i ∩ S_M2 i) ∩ (S_Q i ∩ S_D i))) := by
    ext g
    simp only [mem_strongPointLdi_iff, S_L, S_M1, S_M2, S_Q, S_D, Set.mem_iInter,
      Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, imp_iff_not_or,
      forall_and]
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.inter ?_
    ((measurableSet_minorBdd E hz _ _ _).compl.union
      ((MeasurableSet.inter ?_ ?_).inter (MeasurableSet.inter ?_ ?_)))
  · exact (measurableSet_minorOffBdd E hz _ _ _ _).compl.union
      (MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun j ↦
        measurableSet_le (continuous_norm.measurable.comp (Finset.measurable_sum _ fun k _ ↦
          (continuous_hermOfCoord_apply a.1 k.1).measurable.mul
            (continuous_minorResolvent_apply E hz _ k j).measurable)) measurable_const)
  · exact MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
      measurableSet_le (continuous_norm.measurable.comp (Finset.measurable_sum _ fun k _ ↦
        (continuous_hermOfCoord_apply a.1 k.1).measurable.mul
          (Finset.measurable_sum _ fun l _ ↦
            (continuous_minorResolvent_apply E hz _ k l).measurable.mul measurable_const)))
        measurable_const
  · exact MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
      measurableSet_le (continuous_norm.measurable.comp (Finset.measurable_sum _ fun l _ ↦
        (continuous_star.comp (continuous_hermOfCoord_apply b.1 l.1)).measurable.mul
          (Finset.measurable_sum _ fun k _ ↦
            measurable_const.mul (continuous_minorResolvent_apply E hz _ k l).measurable)))
        measurable_const
  · exact MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
      measurableSet_le (continuous_norm.measurable.comp (Finset.measurable_sum _ fun k _ ↦
        Finset.measurable_sum _ fun l _ ↦ by
          have hmR : Measurable (fun g : Fin N × Fin N → ℝ ↦
              if a.1 = b.1 ∧ k = l then (0 : ℂ) else ((E.mat g).submatrix
                (Subtype.val : {k // k ∉ comp E.T i} → Fin N)
                (Subtype.val : {k // k ∉ comp E.T i} → Fin N) - z • 1)⁻¹ k l) := by
            split_ifs
            · exact measurable_const
            · exact (continuous_minorResolvent_apply E hz _ k l).measurable
          exact (hmR.mul (continuous_hermOfCoord_apply a.1 k.1).measurable).mul
            (continuous_star.comp (continuous_hermOfCoord_apply b.1 l.1)).measurable))
        measurable_const
  · exact MeasurableSet.iInter fun a ↦
      measurableSet_le (continuous_norm.measurable.comp (Finset.measurable_sum _ fun k _ ↦
        (continuous_minorResolvent_apply E hz _ k k).measurable.mul
          (Complex.continuous_ofReal.measurable.comp
            (((continuous_norm.comp (continuous_hermOfCoord_apply a.1 k.1)).pow 2).measurable.sub
              measurable_const)))) measurable_const

/-- Union bound on the failure probability of `StrongPointLdi`. -/
theorem prob_compl_strongPointLdi_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {z : ℂ} (hz : 0 < z.im)
    {I_G M_G M_off τ_L τ_M τ_Q τ_D : ℝ} (hI : 0 ≤ I_G) (hMG : 0 ≤ M_G) (hMoff : 0 ≤ M_off)
    (hL : 0 < τ_L) (hM : 0 < τ_M) (hQ : 0 < τ_Q) (hD : 0 < τ_D)
    {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    (Measure.pi E.ν).real (StrongPointLdi E z I_G M_G M_off τ_L τ_M τ_Q τ_D)ᶜ ≤
      3 * (N : ℝ) ^ 2 * (8 * (m : ℝ) * (Real.sqrt (2 * C_v * I_G / (N * z.im)) +
        3 * (N : ℝ) ^ (-stage2OffExp ε) * M_off) / τ_L) ^ (2 * m) +
      18 * (N : ℝ) * (8 * (m : ℝ) * (Real.sqrt (2 * C_v * C_M * I_G / ((N : ℝ) ^ 2 * z.im)) +
        3 * (N : ℝ) ^ (-stage2OffExp ε) *
          Real.sqrt (C_M * I_G / ((N : ℝ) ^ 2 * z.im))) / τ_M) ^ (2 * m) +
      9 * (N : ℝ) * (quadLdiConst r * quadLdiScale (Real.sqrt (2 * C_v / N))
        (3 * (N : ℝ) ^ (-stage2OffExp ε)) (Real.sqrt ((N : ℝ) * I_G / z.im))
        (Real.sqrt (I_G / z.im)) (Real.sqrt (I_G / z.im)) M_G / τ_Q) ^ (2 ^ r) +
      3 * (N : ℝ) * (8 * (m : ℝ) * (2 * Real.sqrt C_4 * M_G / Real.sqrt N +
        18 * (N : ℝ) ^ (-2 * stage2OffExp ε) * M_G) / τ_D) ^ (2 * m) := by
  let _ := E.hν_prob
  set pL := (8 * (m : ℝ) * (Real.sqrt (2 * C_v * I_G / (N * z.im)) +
      3 * (N : ℝ) ^ (-stage2OffExp ε) * M_off) / τ_L) ^ (2 * m)
  set pM := (8 * (m : ℝ) * (Real.sqrt (2 * C_v * C_M * I_G / ((N : ℝ) ^ 2 * z.im)) +
      3 * (N : ℝ) ^ (-stage2OffExp ε) *
        Real.sqrt (C_M * I_G / ((N : ℝ) ^ 2 * z.im))) / τ_M) ^ (2 * m)
  set pQ := (quadLdiConst r * quadLdiScale (Real.sqrt (2 * C_v / N))
      (3 * (N : ℝ) ^ (-stage2OffExp ε)) (Real.sqrt ((N : ℝ) * I_G / z.im))
      (Real.sqrt (I_G / z.im)) (Real.sqrt (I_G / z.im)) M_G / τ_Q) ^ (2 ^ r)
  set pD := (8 * (m : ℝ) * (2 * Real.sqrt C_4 * M_G / Real.sqrt N +
      18 * (N : ℝ) ^ (-2 * stage2OffExp ε) * M_G) / τ_D) ^ (2 * m)
  have hpL_nn : 0 ≤ pL := by positivity
  have hpM_nn : 0 ≤ pM := by positivity
  have hpQ_nn : 0 ≤ pQ :=
    pow_nonneg (div_nonneg (mul_nonneg (quadLdiConst_pos r).le
      (quadLdiScale_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg N) _))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hMG)) hQ.le) _
  have hpD_nn : 0 ≤ pD := by positivity
  let bL (i : Fin N) := ⋃ (a : {a // a ∈ comp E.T i}) (j : {j // j ∉ comp E.T i}),
    MinorOffBdd E z (comp E.T i) I_G M_G M_off ∩ {g |
      τ_L < ‖∑ k ∈ Finset.univ.filter (fun k : {k // k ∉ comp E.T i} ↦ ¬ twoStepAdj E.T k.1 j.1),
        hermOfCoord g a.1 k.1 * ((E.mat g).submatrix (Subtype.val : {k // k ∉ comp E.T i} → Fin N)
          (Subtype.val : {k // k ∉ comp E.T i} → Fin N) - z • 1)⁻¹ k j‖}
  let bM1 (i : Fin N) := ⋃ (a : {a // a ∈ comp E.T i}) (b : {b // b ∈ comp E.T i}),
    MinorBdd E z (comp E.T i) I_G M_G ∩ {g |
      τ_M < ‖∑ k : {k // k ∉ comp E.T i}, hermOfCoord g a.1 k.1 *
        ∑ l : {l // l ∉ comp E.T i}, ((E.mat g).submatrix
          (Subtype.val : {k // k ∉ comp E.T i} → Fin N)
          (Subtype.val : {k // k ∉ comp E.T i} → Fin N) - z • 1)⁻¹ k l * E.M₂ l.1 b.1‖}
  let bM2 (i : Fin N) := ⋃ (a : {a // a ∈ comp E.T i}) (b : {b // b ∈ comp E.T i}),
    MinorBdd E z (comp E.T i) I_G M_G ∩ {g |
      τ_M < ‖∑ l : {l // l ∉ comp E.T i}, star (hermOfCoord g b.1 l.1) *
        ∑ k : {k // k ∉ comp E.T i}, E.M₂ a.1 k.1 * ((E.mat g).submatrix
          (Subtype.val : {k // k ∉ comp E.T i} → Fin N)
          (Subtype.val : {k // k ∉ comp E.T i} → Fin N) - z • 1)⁻¹ k l‖}
  let bQ (i : Fin N) := ⋃ (a : {a // a ∈ comp E.T i}) (b : {b // b ∈ comp E.T i}),
    MinorBdd E z (comp E.T i) I_G M_G ∩ {g |
      τ_Q < ‖∑ k : {k // k ∉ comp E.T i}, ∑ l : {l // l ∉ comp E.T i},
        (if a.1 = b.1 ∧ k = l then (0 : ℂ) else ((E.mat g).submatrix
          (Subtype.val : {k // k ∉ comp E.T i} → Fin N)
          (Subtype.val : {k // k ∉ comp E.T i} → Fin N) - z • 1)⁻¹ k l) *
          hermOfCoord g a.1 k.1 * star (hermOfCoord g b.1 l.1)‖}
  let bD (i : Fin N) := ⋃ (a : {a // a ∈ comp E.T i}),
    MinorBdd E z (comp E.T i) I_G M_G ∩ {g |
      τ_D < ‖∑ k : {k // k ∉ comp E.T i}, ((E.mat g).submatrix
          (Subtype.val : {k // k ∉ comp E.T i} → Fin N)
          (Subtype.val : {k // k ∉ comp E.T i} → Fin N) - z • 1)⁻¹ k k *
        ((‖hermOfCoord g a.1 k.1‖ ^ 2 -
          ((∫ x, x ^ 2 ∂(E.ν (a.1, k.1))) + ∫ x, x ^ 2 ∂(E.ν (k.1, a.1))) : ℝ) : ℂ)‖}
  have hsub : (StrongPointLdi E z I_G M_G M_off τ_L τ_M τ_Q τ_D)ᶜ ⊆
      ⋃ i : Fin N, ((bL i ∪ (bM1 i ∪ bM2 i)) ∪ (bQ i ∪ bD i)) := by
    intro g hg
    rw [Set.mem_compl_iff, mem_strongPointLdi_iff] at hg
    push Not at hg
    rcases hg with ⟨i, hi⟩
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    by_contra hnot
    simp only [Set.mem_union, bL, bM1, bM2, bQ, bD, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hnot
    rcases hnot with ⟨⟨hL_ok, hM1_ok, hM2_ok⟩, hQ_ok, hD_ok⟩
    exact hi ⟨fun hmin a j ↦ hL_ok a j hmin, fun hmin ↦
      ⟨fun a b ↦ ⟨hM1_ok a b hmin, hM2_ok a b hmin⟩,
        fun a b ↦ hQ_ok a b hmin, fun a ↦ hD_ok a hmin⟩⟩
  have hBadI_le (i : Fin N) :
      (Measure.pi E.ν).real ((bL i ∪ (bM1 i ∪ bM2 i)) ∪ (bQ i ∪ bD i)) ≤
        3 * (N : ℝ) * pL + 18 * pM + 9 * pQ + 3 * pD := by
    have hcardC : (Fintype.card {a // a ∈ comp E.T i} : ℝ) ≤ 3 := by
      rw [Fintype.card_coe]; exact_mod_cast card_comp_le_three_of_goodGraph E.hT i
    have hcardCc : (Fintype.card {j // j ∉ comp E.T i} : ℝ) ≤ N := by
      have : Fintype.card {j // j ∉ comp E.T i} ≤ Fintype.card (Fin N) := Fintype.card_subtype_le _
      rw [Fintype.card_fin] at this; exact_mod_cast this
    have hL_le : (Measure.pi E.ν).real (bL i) ≤ 3 * (N : ℝ) * pL := by
      calc (Measure.pi E.ν).real (bL i)
          ≤ ∑ a : {a // a ∈ comp E.T i}, ∑ j : {j // j ∉ comp E.T i}, pL :=
            (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun a _ ↦
              (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun j _ ↦
                prob_offdiag_peeled_linear_bad_le E hz a.2 j.2 hMoff hL hm))
        _ = (Fintype.card {a // a ∈ comp E.T i} : ℝ) *
              (Fintype.card {j // j ∉ comp E.T i} : ℝ) * pL := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 3 * (N : ℝ) * pL := mul_le_mul_of_nonneg_right
            (mul_le_mul hcardC hcardCc (Nat.cast_nonneg _) (by norm_num)) hpL_nn
    have hM1_le : (Measure.pi E.ν).real (bM1 i) ≤ 9 * pM := by
      calc (Measure.pi E.ν).real (bM1 i)
          ≤ ∑ _a : {a // a ∈ comp E.T i}, ∑ _b : {b // b ∈ comp E.T i}, pM :=
            (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun a _ ↦
              (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun b _ ↦
                prob_block_linear_M2_bad_le E hz a.2 b.2 hI hM hm))
        _ = (Fintype.card {a // a ∈ comp E.T i} : ℝ) ^ 2 * pM := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 3 ^ 2 * pM := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hcardC 2) hpM_nn
        _ = 9 * pM := by ring
    have hM2_le : (Measure.pi E.ν).real (bM2 i) ≤ 9 * pM := by
      calc (Measure.pi E.ν).real (bM2 i)
          ≤ ∑ _a : {a // a ∈ comp E.T i}, ∑ _b : {b // b ∈ comp E.T i}, pM :=
            (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun a _ ↦
              (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun b _ ↦
                prob_block_linear_M2_left_bad_le E hz a.2 b.2 hI hM hm))
        _ = (Fintype.card {a // a ∈ comp E.T i} : ℝ) ^ 2 * pM := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 3 ^ 2 * pM := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hcardC 2) hpM_nn
        _ = 9 * pM := by ring
    have hQ_le : (Measure.pi E.ν).real (bQ i) ≤ 9 * pQ := by
      calc (Measure.pi E.ν).real (bQ i)
          ≤ ∑ _a : {a // a ∈ comp E.T i}, ∑ _b : {b // b ∈ comp E.T i}, pQ :=
            (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun a _ ↦
              (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun b _ ↦
                prob_block_offdiag_quad_bad_le E hz a.2 b.2 hI hMG hQ hr))
        _ = (Fintype.card {a // a ∈ comp E.T i} : ℝ) ^ 2 * pQ := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 3 ^ 2 * pQ := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hcardC 2) hpQ_nn
        _ = 9 * pQ := by ring
    have hD_le : (Measure.pi E.ν).real (bD i) ≤ 3 * pD := by
      calc (Measure.pi E.ν).real (bD i)
          ≤ ∑ _a : {a // a ∈ comp E.T i}, pD :=
            (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun a _ ↦
              prob_block_diag_quad_bad_le E hz a.2 hMG hD hm)
        _ = (Fintype.card {a // a ∈ comp E.T i} : ℝ) * pD := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 3 * pD := mul_le_mul_of_nonneg_right hcardC hpD_nn
    have hu1 := measureReal_union_le (μ := Measure.pi E.ν) (bL i ∪ (bM1 i ∪ bM2 i)) (bQ i ∪ bD i)
    have hu2 := measureReal_union_le (μ := Measure.pi E.ν) (bL i) (bM1 i ∪ bM2 i)
    have hu3 := measureReal_union_le (μ := Measure.pi E.ν) (bM1 i) (bM2 i)
    have hu4 := measureReal_union_le (μ := Measure.pi E.ν) (bQ i) (bD i)
    linarith
  calc (Measure.pi E.ν).real (StrongPointLdi E z I_G M_G M_off τ_L τ_M τ_Q τ_D)ᶜ
      ≤ (Measure.pi E.ν).real (⋃ i : Fin N, ((bL i ∪ (bM1 i ∪ bM2 i)) ∪ (bQ i ∪ bD i))) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ i : Fin N, (Measure.pi E.ν).real ((bL i ∪ (bM1 i ∪ bM2 i)) ∪ (bQ i ∪ bD i)) :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin N, (3 * (N : ℝ) * pL + 18 * pM + 9 * pQ + 3 * pD) :=
        Finset.sum_le_sum fun i _ ↦ hBadI_le i
    _ = 3 * (N : ℝ) ^ 2 * pL + 18 * (N : ℝ) * pM +
          9 * (N : ℝ) * pQ + 3 * (N : ℝ) * pD := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end

end ProbabilityTheory
