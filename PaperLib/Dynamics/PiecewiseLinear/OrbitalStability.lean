module

public import PaperLib.Dynamics.PiecewiseLinear.LimitCycleStability

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Orbital Stability, Attraction, and Equilibrium Switch of Planar Two-Zone Limit Cycles

This module extends `PaperLib.Dynamics.PiecewiseLinear.LimitCycleStability` to establish
stability, asymptotic attraction, and instability for both equilibria and limit cycles of the planar
continuous two-zone piecewise-linear Liénard flow `Dynamics.planarTwoZoneFlow tL tR z₀` in the
focus-focus regime `-2 < tL < 0 < tR < 2`:

1. **Global Lipschitz stability and `z₀ = 0` dichotomy**: Lipschitz growth bound
   `dist (φ t u) (φ t v) ≤ exp ((max |tL| |tR| + 2) * |t|) * dist u v`, global asymptotic and
   Lyapunov stability of the origin at `z₀ = 0` when `tL + tR < 0`, and global norm blow-up /
   repulsion for every nonzero state when `0 < tL + tR`.
2. **Equilibrium stability switch for `z₀ ≠ 0`**: quadratic bounds for `Dynamics.focusQuadForm`
   proving Lyapunov stability, local asymptotic attraction (`stable_planarTwoZoneEq_of_neg`), and
   local exponential decay (`expAttracting_planarTwoZoneEq_of_neg`) to `planarTwoZoneEq tL tR z₀`
   for all `z₀ < 0`, and Lyapunov instability (escape from `ball eq (z₀ / 2)`) for all `0 < z₀`.
3. **Unique primitive closed orbits and orbital stability / instability**: existence and uniqueness
   of primitive closed orbits (`Flow.ClosedOrbit.IsPrimitive`), orbital Lyapunov stability and
   orbital asymptotic attraction on the bifurcating side (`tL + tR < 0, 0 < z₀`), and orbital
   instability with unbounded outer escape on the subcritical bifurcating side (`0 < tL + tR`,
   `z₀ < 0`).
-/

public section

open Filter Function Set Metric
open scoped Topology

namespace Dynamics

/-! ### Private Euclidean, Lipschitz, and Poincaré-section helpers -/

private theorem euclideanTwo_ext {u v : EuclideanSpace ℝ (Fin 2)}
    (h0 : u.ofLp 0 = v.ofLp 0) (h1 : u.ofLp 1 = v.ofLp 1) : u = v := by
  ext i; fin_cases i; exacts [h0, h1]

private theorem norm_sq_euclideanTwo (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private theorem norm_toLp_zero_pos {y : ℝ} (hy : 0 ≤ y) :
    ‖(WithLp.toLp 2 ![0, y] : EuclideanSpace ℝ (Fin 2))‖ = y := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_euclideanTwo]
  simpa using Real.sqrt_sq hy

private theorem mul_focusFreq_pi_lt_two_pi {s τ : ℝ} (hs : |s| < 2)
    (hτ : τ ∈ Set.Ioo (Real.pi / focusFreq s) (2 * Real.pi / focusFreq s)) :
    Real.pi < focusFreq s * τ ∧ focusFreq s * τ < 2 * Real.pi := by
  have hξ := focusFreq_pos hs
  exact ⟨(mul_div_cancel₀ Real.pi hξ.ne').symm.trans_lt (mul_lt_mul_of_pos_left hτ.1 hξ),
    (mul_lt_mul_of_pos_left hτ.2 hξ).trans_eq (mul_div_cancel₀ (2 * Real.pi) hξ.ne')⟩

private theorem sin_neg_of_pi_lt_of_lt_two_pi {x : ℝ}
    (h1 : Real.pi < x) (h2 : x < 2 * Real.pi) : Real.sin x < 0 := by
  have hpos : 0 < Real.sin (x - Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 h1) (by linarith)
  rw [Real.sin_sub_pi] at hpos; linarith

/-! ### 1. Global Lipschitz growth bound and `z₀ = 0` stability / repulsion -/

/-- Global exponential Lipschitz bound along `Dynamics.planarTwoZoneFlow`: for all `t, u, v`,
`dist (planarTwoZoneFlow tL tR z₀ t u) (planarTwoZoneFlow tL tR z₀ t v) ≤
  exp ((max |tL| |tR| + 2) * |t|) * dist u v`. -/
theorem dist_planarTwoZoneFlow_le (tL tR z₀ t : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    dist (planarTwoZoneFlow tL tR z₀ t u) (planarTwoZoneFlow tL tR z₀ t v) ≤
      Real.exp ((max |tL| |tR| + 2) * |t|) * dist u v := by
  have h := (TauCeti.lipschitzWith_flowOfLipschitz
    (lipschitzWith_planarTwoZoneField tL tR z₀) t).dist_le_mul u v
  rw [Real.coe_toNNReal _ (Real.exp_pos _).le] at h
  simpa [planarTwoZoneFlow_def] using h

private theorem exists_planarTwoZoneFlow_zero_pos_y_axis_le {tL tR : ℝ}
    (htL : |tL| < 2) (htR : |tR| < 2) {w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ 0) :
    ∃ r ∈ Set.Ico (0 : ℝ) (Real.pi / focusFreq tL + Real.pi / focusFreq tR),
      ∃ y > 0, planarTwoZoneFlow tL tR 0 r w = WithLp.toLp 2 ![0, y] := by
  set T₀ := Real.pi / focusFreq tL + Real.pi / focusFreq tR
  have hT₀ : 0 < T₀ :=
    add_pos (div_pos Real.pi_pos (focusFreq_pos htL)) (div_pos Real.pi_pos (focusFreq_pos htR))
  obtain ⟨τ, hτ_nn, y, hy, hτ_eq⟩ := exists_planarTwoZoneFlow_zero_eq_pos_y_axis htL htR hw
  set n : ℕ := ⌊τ / T₀⌋₊
  set r : ℝ := τ - (n : ℝ) * T₀
  have hr_nn : 0 ≤ r := sub_nonneg.2 ((le_div_iff₀ hT₀).1 (Nat.floor_le (div_nonneg hτ_nn hT₀.le)))
  have hr_lt : r < T₀ := by
    have hlt := (div_lt_iff₀ hT₀).1 (Nat.lt_floor_add_one (τ / T₀))
    dsimp [r]; linarith
  set ρ := Real.exp ((weightedTrace tL + weightedTrace tR) * Real.pi)
  have hρ_pos : 0 < ρ := Real.exp_pos _
  set y' := ρ⁻¹ ^ n * y
  have hy' : 0 < y' := mul_pos (pow_pos (inv_pos.2 hρ_pos) n) hy
  have hmul_id : ρ ^ n * y' = y := by
    dsimp [y']; rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hρ_pos.ne', one_pow, one_mul]
  have hret := planarTwoZoneFlow_zero_nsmul_full_return htL htR hy' n
  rw [show Real.exp ((weightedTrace tL + weightedTrace tR) * Real.pi) ^ n * y' = y from hmul_id,
    ← hτ_eq, show τ = (n : ℕ) • T₀ + r by rw [nsmul_eq_mul]; dsimp [r]; ring, Flow.map_add] at hret
  exact ⟨r, ⟨hr_nn, hr_lt⟩, y', hy', ((planarTwoZoneFlow tL tR 0).toHomeomorph (n • T₀)).injective
    hret.symm⟩

/-- **Global stability and attraction at `z₀ = 0` (`tL + tR < 0`)**: for `|tL| < 2`, `|tR| < 2`,
and `tL + tR < 0`, the equilibrium `0` is Lyapunov stable and attracts every point of `ℝ²`. -/
theorem tendsto_planarTwoZoneFlow_zero_of_add_neg {tL tR : ℝ}
    (htL : |tL| < 2) (htR : |tR| < 2) (hsum : tL + tR < 0) :
    (∀ ε > 0, ∃ δ > 0, ∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ < δ →
      ∀ t ≥ 0, ‖planarTwoZoneFlow tL tR 0 t w‖ < ε) ∧
    (∀ w : EuclideanSpace ℝ (Fin 2),
      Tendsto (fun t ↦ planarTwoZoneFlow tL tR 0 t w) atTop (𝓝 0)) := by
  let φ := planarTwoZoneFlow tL tR 0
  set T₀ := Real.pi / focusFreq tL + Real.pi / focusFreq tR
  have hT₀ : 0 < T₀ :=
    add_pos (div_pos Real.pi_pos (focusFreq_pos htL)) (div_pos Real.pi_pos (focusFreq_pos htR))
  set L := max |tL| |tR| + 2
  have hL_nn : 0 ≤ L := by dsimp [L]; positivity
  set C := Real.exp (2 * L * T₀)
  have hC_pos : 0 < C := Real.exp_pos _
  have hw_neg : weightedTrace tL + weightedTrace tR < 0 :=
    (add_neg_iff_weightedTrace_add_neg (abs_lt.1 htL) (abs_lt.1 htR)).1 hsum
  set ρ := Real.exp ((weightedTrace tL + weightedTrace tR) * Real.pi)
  have hρ_pos : 0 < ρ := Real.exp_pos _
  have hρ_lt : ρ < 1 := Real.exp_lt_one_iff.2 (mul_neg_of_neg_of_pos hw_neg Real.pi_pos)
  have hstep_norm : ∀ {w : EuclideanSpace ℝ (Fin 2)} {r y t : ℝ},
      r ∈ Set.Ico (0 : ℝ) T₀ → 0 < y → φ r w = WithLp.toLp 2 ![0, y] → T₀ ≤ t →
      ‖φ t w‖ ≤ C * ‖w‖ * ρ ^ ⌊(t - r) / T₀⌋₊ := by
    intro w r y t hr hy hr_eq ht
    have htr_nn : 0 ≤ t - r := by linarith [hr.2]
    set n : ℕ := ⌊(t - r) / T₀⌋₊
    set s : ℝ := t - r - (n : ℝ) * T₀
    have hs_nn : 0 ≤ s :=
      sub_nonneg.2 ((le_div_iff₀ hT₀).1 (Nat.floor_le (div_nonneg htr_nn hT₀.le)))
    have hs_lt : s < T₀ := by
      have hlt := (div_lt_iff₀ hT₀).1 (Nat.lt_floor_add_one ((t - r) / T₀))
      dsimp [s]; linarith
    have hy_norm : y ≤ Real.exp (L * T₀) * ‖w‖ := by
      have hdist := dist_planarTwoZoneFlow_le tL tR 0 r w 0
      rw [planarTwoZoneFlow_zero_zero, dist_zero_right, dist_zero_right, hr_eq,
        norm_toLp_zero_pos hy.le, abs_of_nonneg hr.1] at hdist
      exact hdist.trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hr.2.le hL_nn)) (norm_nonneg w))
    have hdecomp : t = s + ((n : ℕ) • T₀ + r) := by rw [nsmul_eq_mul]; dsimp [s]; ring
    have hstep : φ ((n : ℕ) • T₀ + r) w = (ρ ^ n * y) • WithLp.toLp 2 ![0, 1] := by
      rw [Flow.map_add, hr_eq, planarTwoZoneFlow_zero_nsmul_full_return htL htR hy n]
      apply euclideanTwo_ext <;> simp [ρ, smul_eq_mul]
    have hflow : φ t w = (ρ ^ n * y) • φ s (WithLp.toLp 2 ![0, 1]) := by
      have hsm := planarTwoZoneFlow_smul (mul_pos (pow_pos hρ_pos n) hy) tL tR 0 s
        (WithLp.toLp 2 ![0, 1])
      rw [mul_zero] at hsm
      rw [hdecomp, Flow.map_add, hstep, ← hsm]
    have hs_unit : ‖φ s (WithLp.toLp 2 ![0, 1])‖ ≤ Real.exp (L * T₀) := by
      have hdist := dist_planarTwoZoneFlow_le tL tR 0 s (WithLp.toLp 2 ![0, 1]) 0
      rw [planarTwoZoneFlow_zero_zero, dist_zero_right, dist_zero_right,
        norm_toLp_zero_pos zero_le_one, mul_one, abs_of_nonneg hs_nn] at hdist
      exact hdist.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs_lt.le hL_nn))
    rw [hflow, norm_smul, Real.norm_of_nonneg (mul_pos (pow_pos hρ_pos n) hy).le]
    calc ρ ^ n * y * ‖φ s (WithLp.toLp 2 ![0, 1])‖
        ≤ ρ ^ n * (Real.exp (L * T₀) * ‖w‖) * Real.exp (L * T₀) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hy_norm (pow_pos hρ_pos n).le) hs_unit
            (norm_nonneg _) (by positivity)
      _ = (Real.exp (L * T₀) * Real.exp (L * T₀)) * ‖w‖ * ρ ^ n := by ring
      _ = C * ‖w‖ * ρ ^ n := by
          dsimp [C]; rw [← Real.exp_add, show L * T₀ + L * T₀ = 2 * L * T₀ by ring]
  have hbound : ∀ (w : EuclideanSpace ℝ (Fin 2)) {t : ℝ}, 0 ≤ t → ‖φ t w‖ ≤ C * ‖w‖ := by
    intro w t ht
    by_cases hw : w = 0
    · subst hw; simp [φ, planarTwoZoneFlow_zero_zero]
    rcases le_or_gt t T₀ with ht_le | ht_gt
    · have hdist := dist_planarTwoZoneFlow_le tL tR 0 t w 0
      rw [planarTwoZoneFlow_zero_zero, dist_zero_right, dist_zero_right, abs_of_nonneg ht] at hdist
      have hle1 : Real.exp (L * t) ≤ C := by
        dsimp [C]; exact Real.exp_le_exp.2 (by nlinarith)
      exact hdist.trans (mul_le_mul_of_nonneg_right hle1 (norm_nonneg w))
    · obtain ⟨r, hr, y, hy, hr_eq⟩ := exists_planarTwoZoneFlow_zero_pos_y_axis_le htL htR hw
      have h1 := hstep_norm hr hy hr_eq ht_gt.le
      have hρn : ρ ^ ⌊(t - r) / T₀⌋₊ ≤ 1 := pow_le_one₀ hρ_pos.le hρ_lt.le
      exact h1.trans (mul_le_of_le_one_right (mul_nonneg hC_pos.le (norm_nonneg w)) hρn)
  refine ⟨fun ε hε ↦ ⟨ε / C, div_pos hε hC_pos, fun w hw t ht ↦ ?_⟩, fun w ↦ ?_⟩
  · exact (hbound w ht).trans_lt (by rwa [← lt_div_iff₀' hC_pos])
  · by_cases hw : w = 0
    · subst hw; simp [planarTwoZoneFlow_zero_zero]
    obtain ⟨r, hr, y, hy, hr_eq⟩ := exists_planarTwoZoneFlow_zero_pos_y_axis_le htL htR hw
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hpow_lim : Tendsto (fun t : ℝ ↦ C * ‖w‖ * ρ ^ ⌊(t - r) / T₀⌋₊) atTop (𝓝 0) := by
      have hsub : Tendsto (fun t : ℝ ↦ t - r) atTop atTop :=
        Filter.tendsto_atTop.2 fun b ↦ eventually_atTop.2 ⟨b + r, fun x hx ↦ by linarith⟩
      have hfloor : Tendsto (fun t : ℝ ↦ ⌊(t - r) / T₀⌋₊) atTop atTop :=
        tendsto_nat_floor_atTop.comp (hsub.atTop_div_const hT₀)
      simpa [mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt).comp
        hfloor).const_mul (C * ‖w‖)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow_lim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop T₀] with t ht
    exact hstep_norm hr hy hr_eq ht

/-- **Global repulsion and blow-up at `z₀ = 0` (`0 < tL + tR`)**: for `|tL| < 2`, `|tR| < 2`,
and `0 < tL + tR`, every nonzero trajectory satisfies `‖planarTwoZoneFlow tL tR 0 t w‖ → +∞`,
hence `0` is repelling. -/
theorem tendsto_norm_planarTwoZoneFlow_zero_of_add_pos {tL tR : ℝ}
    (htL : |tL| < 2) (htR : |tR| < 2) (hsum : 0 < tL + tR) :
    (∀ {w : EuclideanSpace ℝ (Fin 2)}, w ≠ 0 →
      Tendsto (fun t ↦ ‖planarTwoZoneFlow tL tR 0 t w‖) atTop atTop) ∧
    (∀ δ > 0, ∀ M > 0, ∃ w : EuclideanSpace ℝ (Fin 2), ‖w‖ < δ ∧
      ∃ t > 0, M ≤ ‖planarTwoZoneFlow tL tR 0 t w‖) := by
  let φ := planarTwoZoneFlow tL tR 0
  set T₀ := Real.pi / focusFreq tL + Real.pi / focusFreq tR
  have hT₀ : 0 < T₀ :=
    add_pos (div_pos Real.pi_pos (focusFreq_pos htL)) (div_pos Real.pi_pos (focusFreq_pos htR))
  have hw_pos : 0 < weightedTrace tL + weightedTrace tR :=
    (add_pos_iff_weightedTrace_add_pos (abs_lt.1 htL) (abs_lt.1 htR)).1 hsum
  set ρ := Real.exp ((weightedTrace tL + weightedTrace tR) * Real.pi)
  have hρ_gt : 1 < ρ := Real.one_lt_exp_iff.2 (mul_pos hw_pos Real.pi_pos)
  obtain ⟨s₀, -, hs₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hT₀.le⟩
    ((continuous_norm.comp (φ.continuous continuous_id continuous_const)).continuousOn)
  set m₀ := ‖φ s₀ (WithLp.toLp 2 ![0, 1])‖
  have hm₀ : 0 < m₀ := norm_pos_iff.2 fun h0 ↦ by
    have h1 := congrArg (φ (-s₀)) h0
    rw [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply, planarTwoZoneFlow_zero_zero] at h1
    have h1' : (1 : ℝ) = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h1
    norm_num at h1'
  have hdiv : ∀ {w : EuclideanSpace ℝ (Fin 2)}, w ≠ 0 →
      Tendsto (fun t ↦ ‖φ t w‖) atTop atTop := by
    intro w hw
    obtain ⟨r, hr, y, hy, hr_eq⟩ := exists_planarTwoZoneFlow_zero_pos_y_axis_le htL htR hw
    have hlow : Tendsto (fun t : ℝ ↦ (m₀ * y) * ρ ^ ⌊(t - r) / T₀⌋₊) atTop atTop := by
      have hsub : Tendsto (fun t : ℝ ↦ t - r) atTop atTop :=
        Filter.tendsto_atTop.2 fun b ↦ eventually_atTop.2 ⟨b + r, fun x hx ↦ by linarith⟩
      have hfloor : Tendsto (fun t : ℝ ↦ ⌊(t - r) / T₀⌋₊) atTop atTop :=
        tendsto_nat_floor_atTop.comp (hsub.atTop_div_const hT₀)
      exact ((tendsto_pow_atTop_atTop_of_one_lt hρ_gt).comp hfloor).const_mul_atTop
        (mul_pos hm₀ hy)
    refine tendsto_atTop_mono' _ ?_ hlow
    filter_upwards [eventually_ge_atTop T₀] with t ht
    have htr_nn : 0 ≤ t - r := by linarith [hr.2]
    set n : ℕ := ⌊(t - r) / T₀⌋₊
    set s : ℝ := t - r - (n : ℝ) * T₀
    have hs_nn : 0 ≤ s :=
      sub_nonneg.2 ((le_div_iff₀ hT₀).1 (Nat.floor_le (div_nonneg htr_nn hT₀.le)))
    have hs_lt : s < T₀ := by
      have hlt := (div_lt_iff₀ hT₀).1 (Nat.lt_floor_add_one ((t - r) / T₀))
      dsimp [s]; linarith
    have hdecomp : t = s + ((n : ℕ) • T₀ + r) := by rw [nsmul_eq_mul]; dsimp [s]; ring
    have hstep : φ ((n : ℕ) • T₀ + r) w = (ρ ^ n * y) • WithLp.toLp 2 ![0, 1] := by
      rw [Flow.map_add, hr_eq, planarTwoZoneFlow_zero_nsmul_full_return htL htR hy n]
      apply euclideanTwo_ext <;> simp [ρ, smul_eq_mul]
    have hflow : φ t w = (ρ ^ n * y) • φ s (WithLp.toLp 2 ![0, 1]) := by
      have hsm := planarTwoZoneFlow_smul (mul_pos (pow_pos (zero_lt_one.trans hρ_gt) n) hy)
        tL tR 0 s (WithLp.toLp 2 ![0, 1])
      rw [mul_zero] at hsm
      rw [hdecomp, Flow.map_add, hstep, ← hsm]
    rw [hflow, norm_smul, Real.norm_of_nonneg (mul_pos (pow_pos (zero_lt_one.trans hρ_gt) n) hy).le]
    have hm_le : m₀ ≤ ‖φ s (WithLp.toLp 2 ![0, 1])‖ := hs₀_min ⟨hs_nn, hs_lt.le⟩
    calc (m₀ * y) * ρ ^ n = (ρ ^ n * y) * m₀ := by ring
      _ ≤ (ρ ^ n * y) * ‖φ s (WithLp.toLp 2 ![0, 1])‖ :=
          mul_le_mul_of_nonneg_left hm_le (mul_pos (pow_pos (zero_lt_one.trans hρ_gt) n) hy).le
  refine ⟨hdiv, fun δ hδ M hM ↦ ?_⟩
  set w : EuclideanSpace ℝ (Fin 2) := (δ / 2) • WithLp.toLp 2 ![0, 1]
  have hw_norm : ‖w‖ < δ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_toLp_zero_pos zero_le_one, mul_one]
    linarith
  have hw_ne : w ≠ 0 := by
    intro h0; have : δ / 2 = 0 := by
      simpa [w] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h0
    linarith
  obtain ⟨t, htM, ht_pos⟩ := ((tendsto_atTop.1 (hdiv hw_ne) M).and (eventually_gt_atTop 0)).exists
  exact ⟨w, hw_norm, t, ht_pos, htM⟩

/-! ### 2. Equilibrium stability switch for `z₀ ≠ 0` -/

/-- Positive-definite quadratic bounds for `Dynamics.focusQuadForm s z₀` (`|s| < 2`):
both `(1 - |s|/2)‖w - eq‖² ≤ Q(w) ≤ (1 + |s|/2)‖w - eq‖²`,
`((4 - s²)/4)(w₀ - z₀)² ≤ Q(w)`, and positivity `0 < 1 - |s|/2`, `0 < (4 - s²)/4`. -/
theorem focusQuadForm_bounds {s : ℝ} (hs : |s| < 2) (z₀ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    (1 - |s| / 2) * ‖w - WithLp.toLp 2 ![z₀, s * z₀]‖ ^ 2 ≤ focusQuadForm s z₀ w ∧
    focusQuadForm s z₀ w ≤ (1 + |s| / 2) * ‖w - WithLp.toLp 2 ![z₀, s * z₀]‖ ^ 2 ∧
    (4 - s ^ 2) / 4 * (w.ofLp 0 - z₀) ^ 2 ≤ focusQuadForm s z₀ w ∧
    0 < 1 - |s| / 2 ∧ 0 < (4 - s ^ 2) / 4 := by
  set eq := (WithLp.toLp 2 ![z₀, s * z₀] : EuclideanSpace ℝ (Fin 2))
  set u := w.ofLp 0 - z₀
  set v := w.ofLp 1 - s * z₀
  have hnorm : ‖w - eq‖ ^ 2 = u ^ 2 + v ^ 2 := by rw [norm_sq_euclideanTwo]; simp [u, v, eq]
  have hQ : focusQuadForm s z₀ w = u ^ 2 - s * u * v + v ^ 2 := by rw [focusQuadForm_def]
  have hcs : |s * u * v| ≤ (|s| / 2) * (u ^ 2 + v ^ 2) := by
    have h2 : 2 * |u * v| ≤ u ^ 2 + v ^ 2 := by
      have hsq : 0 ≤ (|u| - |v|) ^ 2 := sq_nonneg _
      rw [sub_sq, sq_abs, sq_abs, mul_assoc, ← abs_mul] at hsq; linarith
    have heq : |s * u * v| = |s| / 2 * (2 * |u * v|) := by rw [mul_assoc, abs_mul]; ring
    rw [heq]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
  obtain ⟨hlo, hhi⟩ := abs_le.1 hcs
  have h4 : 0 < (4 - s ^ 2) / 4 := by
    have hsq : s ^ 2 < 4 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg s]
    linarith
  refine ⟨?_, ?_, ?_, by linarith, h4⟩
  · rw [hQ, hnorm]; linarith
  · rw [hQ, hnorm]; linarith
  · have hid : focusQuadForm s z₀ w = (v - s / 2 * u) ^ 2 + (4 - s ^ 2) / 4 * u ^ 2 := by
      rw [hQ]; ring
    rw [hid]; linarith [sq_nonneg (v - s / 2 * u)]

/-- **Local exponential attraction for `z₀ < 0`**: when `-2 < tL < 0` and `z₀ < 0`,
trajectories starting sufficiently close to `Dynamics.planarTwoZoneEq tL tR z₀` decay
exponentially to it at rate `tL / 2 < 0`, with explicit prefactor `√((2 - tL) / (2 + tL))`. -/
theorem expAttracting_planarTwoZoneEq_of_neg {tL : ℝ} (htL₁ : -2 < tL) (htL₂ : tL < 0)
    (tR : ℝ) {z₀ : ℝ} (hz₀ : z₀ < 0) :
    ∃ δ > 0, ∀ w ∈ Metric.ball (planarTwoZoneEq tL tR z₀) δ,
      ∀ t ≥ 0, dist (planarTwoZoneFlow tL tR z₀ t w) (planarTwoZoneEq tL tR z₀) ≤
        Real.sqrt ((2 - tL) / (2 + tL)) * Real.exp (tL / 2 * t) *
          dist w (planarTwoZoneEq tL tR z₀) := by
  have htL_abs : |tL| < 2 := abs_lt.2 ⟨htL₁, htL₂.trans (by norm_num)⟩
  have habs_eq : |tL| = -tL := abs_of_neg htL₂
  have h4 : 0 < (4 - tL ^ 2) / 4 := by nlinarith
  have h1_lo : 0 < 1 - |tL| / 2 := by linarith
  have h1_hi : 0 < 1 + |tL| / 2 := by linarith [abs_nonneg tL]
  have h2_add : 0 < 2 + tL := by linarith
  have h2_sub : 0 < 2 - tL := by linarith
  have heq_eq : planarTwoZoneEq tL tR z₀ = WithLp.toLp 2 ![z₀, tL * z₀] := by
    apply euclideanTwo_ext <;> simp [planarTwoZoneSlope_of_nonpos hz₀.le]
  set r₀ := (4 - tL ^ 2) / 4 * z₀ ^ 2
  have hr₀ : 0 < r₀ := mul_pos h4 (sq_pos_of_neg hz₀)
  set δ := Real.sqrt (r₀ / (1 + |tL| / 2))
  refine ⟨δ, Real.sqrt_pos.2 (div_pos hr₀ h1_hi), fun w hw t ht ↦ ?_⟩
  have hw_sq : ‖w - WithLp.toLp 2 ![z₀, tL * z₀]‖ ^ 2 < δ ^ 2 := by
    rw [← heq_eq]; rw [Metric.mem_ball, dist_eq_norm] at hw
    exact pow_lt_pow_left₀ hw (norm_nonneg _) two_ne_zero
  have hQw : focusQuadForm tL z₀ w < r₀ := by
    have h1 := (focusQuadForm_bounds htL_abs z₀ w).2.1
    have hδ_sq : δ ^ 2 = r₀ / (1 + |tL| / 2) := Real.sq_sqrt (div_pos hr₀ h1_hi).le
    calc focusQuadForm tL z₀ w ≤ (1 + |tL| / 2) * ‖w - WithLp.toLp 2 ![z₀, tL * z₀]‖ ^ 2 := h1
      _ < (1 + |tL| / 2) * δ ^ 2 := mul_lt_mul_of_pos_left hw_sq h1_hi
      _ = r₀ := by rw [hδ_sq, mul_div_cancel₀ _ h1_hi.ne']
  have hsol_neg : ∀ s ∈ Set.uIcc 0 t, (planarFocusSol tL z₀ s w).ofLp 0 ≤ 0 := by
    rw [Set.uIcc_of_le ht]; intro s hs
    have hQs : focusQuadForm tL z₀ (planarFocusSol tL z₀ s w) < r₀ := by
      rw [focusQuadForm_planarFocusSol htL_abs z₀ s w]
      have hexp : Real.exp (tL * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hs.1])
      calc Real.exp (tL * s) * focusQuadForm tL z₀ w
          ≤ 1 * focusQuadForm tL z₀ w :=
            mul_le_mul_of_nonneg_right hexp (focusQuadForm_nonneg htL_abs z₀ w)
        _ < r₀ := by linarith
    have hxb := (focusQuadForm_bounds htL_abs z₀ (planarFocusSol tL z₀ s w)).2.2.1
    have hsq : ((planarFocusSol tL z₀ s w).ofLp 0 - z₀) ^ 2 < z₀ ^ 2 := by
      have hlt : (4 - tL ^ 2) / 4 * ((planarFocusSol tL z₀ s w).ofLp 0 - z₀) ^ 2 <
          (4 - tL ^ 2) / 4 * z₀ ^ 2 := hxb.trans_lt hQs
      exact (mul_lt_mul_iff_right₀ h4).1 hlt
    have habs : |(planarFocusSol tL z₀ s w).ofLp 0 - z₀| < -z₀ := by
      rw [← abs_of_neg hz₀, ← sq_lt_sq]; exact hsq
    linarith [(abs_lt.1 habs).2]
  have hfl := @planarTwoZoneFlow_eq_planarFocusSol_left_of_sol_mem tL tR z₀ t w htL_abs hsol_neg
  have hlo := (focusQuadForm_bounds htL_abs z₀ (planarTwoZoneFlow tL tR z₀ t w)).1
  have hhi := (focusQuadForm_bounds htL_abs z₀ w).2.1
  rw [hfl, focusQuadForm_planarFocusSol htL_abs z₀ t w] at hlo
  rw [heq_eq, dist_eq_norm, dist_eq_norm, hfl]
  have hratio : (1 + |tL| / 2) / (1 - |tL| / 2) = (2 - tL) / (2 + tL) := by
    rw [habs_eq]; field_simp [h2_add.ne']; ring
  have hsq_le : ‖planarFocusSol tL z₀ t w - WithLp.toLp 2 ![z₀, tL * z₀]‖ ^ 2 ≤
      (Real.sqrt ((2 - tL) / (2 + tL)) * Real.exp (tL / 2 * t) *
        ‖w - WithLp.toLp 2 ![z₀, tL * z₀]‖) ^ 2 := by
    have h1 : (1 - |tL| / 2) *
        ‖planarFocusSol tL z₀ t w - WithLp.toLp 2 ![z₀, tL * z₀]‖ ^ 2 ≤
        Real.exp (tL * t) *
          ((1 + |tL| / 2) * ‖w - WithLp.toLp 2 ![z₀, tL * z₀]‖ ^ 2) :=
      hlo.trans (mul_le_mul_of_nonneg_left hhi (Real.exp_pos _).le)
    have h2 : ‖planarFocusSol tL z₀ t w - WithLp.toLp 2 ![z₀, tL * z₀]‖ ^ 2 ≤
        ((2 - tL) / (2 + tL)) * Real.exp (tL * t) *
          ‖w - WithLp.toLp 2 ![z₀, tL * z₀]‖ ^ 2 := by
      rw [← hratio]
      calc ‖planarFocusSol tL z₀ t w - WithLp.toLp 2 ![z₀, tL * z₀]‖ ^ 2
          ≤ Real.exp (tL * t) * ((1 + |tL| / 2) * ‖w - WithLp.toLp 2 ![z₀, tL * z₀]‖ ^ 2) /
              (1 - |tL| / 2) := (le_div_iff₀' h1_lo).2 h1
        _ = (1 + |tL| / 2) / (1 - |tL| / 2) * Real.exp (tL * t) *
              ‖w - WithLp.toLp 2 ![z₀, tL * z₀]‖ ^ 2 := by ring
    refine h2.trans_eq ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg h2_sub.le h2_add.le), ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_le

/-- **Equilibrium stability for `z₀ < 0`**: when `-2 < tL < 0` and `z₀ < 0`,
`Dynamics.planarTwoZoneEq tL tR z₀` is Lyapunov stable and locally asymptotically attracting
(see `expAttracting_planarTwoZoneEq_of_neg` for the quantitative exponential decay bound). -/
theorem stable_planarTwoZoneEq_of_neg {tL : ℝ} (htL₁ : -2 < tL) (htL₂ : tL < 0)
    (tR : ℝ) {z₀ : ℝ} (hz₀ : z₀ < 0) :
    (∀ ε > 0, ∃ δ > 0, ∀ w ∈ Metric.ball (planarTwoZoneEq tL tR z₀) δ,
      ∀ t ≥ 0, planarTwoZoneFlow tL tR z₀ t w ∈ Metric.ball (planarTwoZoneEq tL tR z₀) ε) ∧
    (∃ δ > 0, ∀ w ∈ Metric.ball (planarTwoZoneEq tL tR z₀) δ,
      Tendsto (fun t ↦ planarTwoZoneFlow tL tR z₀ t w) atTop (𝓝 (planarTwoZoneEq tL tR z₀))) := by
  obtain ⟨δ₀, hδ₀, hexp⟩ := expAttracting_planarTwoZoneEq_of_neg htL₁ htL₂ tR hz₀
  set C := Real.sqrt ((2 - tL) / (2 + tL))
  have hC : 0 < C := Real.sqrt_pos.2 (div_pos (by linarith) (by linarith))
  refine ⟨fun ε hε ↦ ?_, δ₀, hδ₀, fun w hw ↦ ?_⟩
  · refine ⟨min δ₀ (ε / C), lt_min hδ₀ (div_pos hε hC), fun w hw t ht ↦ ?_⟩
    rw [Metric.mem_ball] at hw ⊢
    have h1 := hexp w (Metric.mem_ball.2 (hw.trans_le (min_le_left _ _))) t ht
    have h2 : Real.exp (tL / 2 * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    calc dist (planarTwoZoneFlow tL tR z₀ t w) (planarTwoZoneEq tL tR z₀)
        ≤ C * Real.exp (tL / 2 * t) * dist w (planarTwoZoneEq tL tR z₀) := h1
      _ ≤ C * 1 * dist w (planarTwoZoneEq tL tR z₀) := by gcongr
      _ = C * dist w (planarTwoZoneEq tL tR z₀) := by rw [mul_one]
      _ < C * (ε / C) := mul_lt_mul_of_pos_left (hw.trans_le (min_le_right _ _)) hC
      _ = ε := mul_div_cancel₀ _ hC.ne'
  · rw [tendsto_iff_dist_tendsto_zero]
    have hlim : Tendsto (fun t : ℝ ↦
        C * Real.exp (tL / 2 * t) * dist w (planarTwoZoneEq tL tR z₀)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ Real.exp (tL / 2 * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
      simpa [mul_zero, zero_mul] using
        (h0.const_mul C).mul_const (dist w (planarTwoZoneEq tL tR z₀))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hexp w hw t ht

/-- **Equilibrium instability for `0 < z₀`**: when `0 < tR < 2` and `0 < z₀`, every
non-equilibrium point in `ball (planarTwoZoneEq tL tR z₀) (z₀ / 2)` leaves that ball in finite
positive time, so `planarTwoZoneEq tL tR z₀` is Lyapunov unstable. -/
theorem unstable_planarTwoZoneEq_of_pos {tR : ℝ} (htR₁ : 0 < tR) (htR₂ : tR < 2)
    (tL : ℝ) {z₀ : ℝ} (hz₀ : 0 < z₀) :
    (∀ w ∈ Metric.ball (planarTwoZoneEq tL tR z₀) (z₀ / 2), w ≠ planarTwoZoneEq tL tR z₀ →
      ∃ t > 0, planarTwoZoneFlow tL tR z₀ t w ∉ Metric.ball (planarTwoZoneEq tL tR z₀) (z₀ / 2)) ∧
    (∃ ε₀ > 0, ∀ δ > 0, ∃ w ∈ Metric.ball (planarTwoZoneEq tL tR z₀) δ,
      ∃ t > 0, ε₀ ≤ dist (planarTwoZoneFlow tL tR z₀ t w) (planarTwoZoneEq tL tR z₀)) := by
  have htR_abs : |tR| < 2 := abs_lt.2 ⟨(by norm_num : (-2 : ℝ) < 0).trans htR₁, htR₂⟩
  have heq_eq : planarTwoZoneEq tL tR z₀ = WithLp.toLp 2 ![z₀, tR * z₀] := by
    apply euclideanTwo_ext <;> simp [planarTwoZoneSlope_of_nonneg hz₀.le]
  have h_esc : ∀ w ∈ Metric.ball (planarTwoZoneEq tL tR z₀) (z₀ / 2),
      w ≠ planarTwoZoneEq tL tR z₀ →
      ∃ t > 0, planarTwoZoneFlow tL tR z₀ t w ∉
        Metric.ball (planarTwoZoneEq tL tR z₀) (z₀ / 2) := by
    intro w hw_mem hw_ne
    by_contra! hall
    have hpos_x : ∀ t ≥ 0, 0 ≤ (planarTwoZoneFlow tL tR z₀ t w).ofLp 0 := fun t ht ↦ by
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · rw [Flow.map_zero_apply]
        rw [Metric.mem_ball, dist_eq_norm] at hw_mem
        have hx := (abs_le.1 ((PiLp.norm_apply_le (w - planarTwoZoneEq tL tR z₀) 0).trans
          hw_mem.le)).1
        simp only [PiLp.sub_apply, planarTwoZoneEq_ofLp_zero] at hx; linarith
      · have hmem := hall t ht_pos
        rw [Metric.mem_ball, dist_eq_norm] at hmem
        have hx := (abs_le.1 ((PiLp.norm_apply_le
          (planarTwoZoneFlow tL tR z₀ t w - planarTwoZoneEq tL tR z₀) 0).trans hmem.le)).1
        simp only [PiLp.sub_apply, planarTwoZoneEq_ofLp_zero] at hx; linarith
    have hflow_sol : ∀ t ≥ 0, planarTwoZoneFlow tL tR z₀ t w = planarFocusSol tR z₀ t w :=
      fun t ht ↦ by
        refine @planarTwoZoneFlow_eq_planarFocusSol_right_of_flow_mem tL tR z₀ t w htR_abs ?_
        rw [Set.uIcc_of_le ht]; exact fun s hs ↦ hpos_x s hs.1
    have hQw : 0 < focusQuadForm tR z₀ w := (focusQuadForm_pos_iff htR_abs).2 (heq_eq ▸ hw_ne)
    set B := (1 + |tR| / 2) * (z₀ / 2) ^ 2
    have hlim : Tendsto (fun t : ℝ ↦ Real.exp (tR * t) * focusQuadForm tR z₀ w) atTop atTop :=
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop htR₁)).atTop_mul_const hQw
    obtain ⟨t, htB, ht_pos⟩ := ((tendsto_atTop.1 hlim (B + 1)).and (eventually_gt_atTop 0)).exists
    have hupper : focusQuadForm tR z₀ (planarTwoZoneFlow tL tR z₀ t w) ≤ B := by
      have h1 := (focusQuadForm_bounds htR_abs z₀ (planarTwoZoneFlow tL tR z₀ t w)).2.1
      rw [← heq_eq] at h1
      have hmem := hall t ht_pos
      rw [Metric.mem_ball, dist_eq_norm] at hmem
      have hsq : ‖planarTwoZoneFlow tL tR z₀ t w - planarTwoZoneEq tL tR z₀‖ ^ 2 ≤ (z₀ / 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hmem.le 2
      exact h1.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
    rw [hflow_sol t ht_pos.le, focusQuadForm_planarFocusSol htR_abs z₀ t w] at hupper
    linarith
  refine ⟨h_esc, z₀ / 2, half_pos hz₀, fun δ hδ ↦ ?_⟩
  set r := min (δ / 2) (z₀ / 4)
  have hr : 0 < r := lt_min (half_pos hδ) (by positivity)
  set w : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![(planarTwoZoneEq tL tR z₀).ofLp 0 + r, (planarTwoZoneEq tL tR z₀).ofLp 1]
  have hw_dist : dist w (planarTwoZoneEq tL tR z₀) = r := by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sq_euclideanTwo]
    simp [w, Real.sqrt_sq hr.le]
  have hw_ne : w ≠ planarTwoZoneEq tL tR z₀ := fun heq ↦ by
    rw [heq, dist_self] at hw_dist; linarith
  have hw_z : w ∈ Metric.ball (planarTwoZoneEq tL tR z₀) (z₀ / 2) := by
    rw [Metric.mem_ball, hw_dist]; exact (min_le_right _ _).trans_lt (by linarith)
  have hw_δ : w ∈ Metric.ball (planarTwoZoneEq tL tR z₀) δ := by
    rw [Metric.mem_ball, hw_dist]; exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  obtain ⟨t, ht_pos, ht_out⟩ := h_esc w hw_z hw_ne
  rw [Metric.mem_ball, not_lt] at ht_out
  exact ⟨w, hw_δ, t, ht_pos, ht_out⟩

/-! ### 3. Unique primitive closed orbits and orbital stability / instability -/

/-- **Existence and uniqueness of the primitive limit cycle (supercritical regime)**: when
`-2 < tL < 0 < tR < 2`, `tL + tR < 0`, and `0 < z₀`, `planarTwoZoneFlow tL tR z₀` admits a unique
primitive closed orbit `c`, and every closed orbit shares `c.support` and `c.minimalPeriod`. -/
theorem existsUnique_primitive_closedOrbit_planarTwoZoneFlow_of_pos_of_add_neg {tL tR z₀ : ℝ}
    (htL₁ : -2 < tL) (htL₂ : tL < 0) (htR₁ : 0 < tR) (htR₂ : tR < 2)
    (hsum : tL + tR < 0) (hz₀ : 0 < z₀) :
    ∃ c : Flow.ClosedOrbit (planarTwoZoneFlow tL tR z₀), c.IsPrimitive ∧
      (∀ c' : Flow.ClosedOrbit (planarTwoZoneFlow tL tR z₀), c'.IsPrimitive → c' = c) ∧
      (∀ c' : Flow.ClosedOrbit (planarTwoZoneFlow tL tR z₀),
        c'.support = c.support ∧ c'.minimalPeriod = c.minimalPeriod) := by
  obtain ⟨p, _⟩ := exists_periodicTrajectory_planarTwoZoneFlow_of_pos_of_add_neg
    htL₁ htL₂ htR₁ htR₂ hsum hz₀
  let c := (Flow.ClosedOrbit.mk p).primitive
  have hsub := subsingleton_isPrimitive_closedOrbit_planarTwoZoneFlow_of_pos_of_add_neg
    htL₁ htL₂ htR₁ htR₂ hsum hz₀
  refine ⟨c, Flow.ClosedOrbit.isPrimitive_primitive _, fun c' hc' ↦ ?_, fun c' ↦ ?_⟩
  · exact congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨c', hc'⟩ ⟨c,
      Flow.ClosedOrbit.isPrimitive_primitive _⟩)
  · exact ⟨closedOrbit_support_eq_of_pos_of_add_neg htL₁ htL₂ htR₁ htR₂ hsum hz₀ c' c,
      closedOrbit_minimalPeriod_eq_of_pos_of_add_neg htL₁ htL₂ htR₁ htR₂ hsum hz₀ c' c⟩

/-- **Existence and uniqueness of the primitive limit cycle (subcritical regime)**: when
`-2 < tL < 0 < tR < 2`, `0 < tL + tR`, and `z₀ < 0`, `planarTwoZoneFlow tL tR z₀` admits a unique
primitive closed orbit `c`, and every closed orbit shares `c.support` and `c.minimalPeriod`. -/
theorem existsUnique_primitive_closedOrbit_planarTwoZoneFlow_of_neg_of_add_pos {tL tR z₀ : ℝ}
    (htL₁ : -2 < tL) (htL₂ : tL < 0) (htR₁ : 0 < tR) (htR₂ : tR < 2)
    (hsum : 0 < tL + tR) (hz₀ : z₀ < 0) :
    ∃ c : Flow.ClosedOrbit (planarTwoZoneFlow tL tR z₀), c.IsPrimitive ∧
      (∀ c' : Flow.ClosedOrbit (planarTwoZoneFlow tL tR z₀), c'.IsPrimitive → c' = c) ∧
      (∀ c' : Flow.ClosedOrbit (planarTwoZoneFlow tL tR z₀),
        c'.support = c.support ∧ c'.minimalPeriod = c.minimalPeriod) := by
  obtain ⟨p, _⟩ := exists_periodicTrajectory_planarTwoZoneFlow_of_neg_of_add_pos
    htL₁ htL₂ htR₁ htR₂ hsum hz₀
  let c := (Flow.ClosedOrbit.mk p).primitive
  have hsub := subsingleton_isPrimitive_closedOrbit_planarTwoZoneFlow_of_neg_of_add_pos
    htL₁ htL₂ htR₁ htR₂ hsum hz₀
  refine ⟨c, Flow.ClosedOrbit.isPrimitive_primitive _, fun c' hc' ↦ ?_, fun c' ↦ ?_⟩
  · exact congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨c', hc'⟩ ⟨c,
      Flow.ClosedOrbit.isPrimitive_primitive _⟩)
  · exact ⟨closedOrbit_support_eq_of_neg_of_add_pos htL₁ htL₂ htR₁ htR₂ hsum hz₀ c' c,
      closedOrbit_minimalPeriod_eq_of_neg_of_add_pos htL₁ htL₂ htR₁ htR₂ hsum hz₀ c' c⟩

private theorem flow_nsmul_fix {E : Type*} [TopologicalSpace E] {φ : Flow ℝ E}
    {T : ℝ} {x : E} (hfix : φ T x = x) (n : ℕ) : φ (n • T) x = x := by
  induction n with
  | zero => simp [Flow.map_zero_apply]
  | succ k ih => rw [add_nsmul, one_nsmul, add_comm, Flow.map_add, ih, hfix]

private theorem flow_zsmul_fix {E : Type*} [TopologicalSpace E] {φ : Flow ℝ E}
    {T : ℝ} {x : E} (hfix : φ T x = x) (k : ℤ) : φ (k • T) x = x := by
  induction k using Int.induction_on with
  | zero => simp [Flow.map_zero_apply]
  | succ _ ih => rw [add_zsmul, one_zsmul, add_comm, Flow.map_add, ih, hfix]
  | pred i ih =>
    apply (φ.toHomeomorph T).injective
    simp only [Flow.toHomeomorph_apply, ← Flow.map_add, hfix]
    rw [show T + (-(i : ℤ) - 1) • T = (-(i : ℤ)) • T by rw [sub_zsmul, one_zsmul]; abel, ih]

private theorem infDist_smul_image {c : ℝ} (hc : 0 < c) {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : S.Nonempty) (u : EuclideanSpace ℝ (Fin 2)) :
    Metric.infDist (c • u) ((fun x ↦ c • x) '' S) = c * Metric.infDist u S := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨q, hqS, hdist⟩ := (Metric.infDist_lt_iff hS).1
      (lt_add_of_pos_right _ (div_pos hε hc))
    have hmem : c • q ∈ (fun x ↦ c • x) '' S := ⟨q, hqS, rfl⟩
    refine (Metric.infDist_le_dist_of_mem hmem).trans_lt ?_
    rw [dist_smul₀, Real.norm_of_nonneg hc.le]
    calc c * dist u q < c * (Metric.infDist u S + ε / c) := mul_lt_mul_of_pos_left hdist hc
      _ = c * Metric.infDist u S + ε := by field_simp [hc.ne']
  · refine (le_div_iff₀' hc).1 (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
    obtain ⟨q', ⟨q, hqS, rfl⟩, hdist⟩ := (Metric.infDist_lt_iff (hS.image (fun x ↦ c • x))).1
      (lt_add_of_pos_right _ (mul_pos hc hε))
    rw [dist_smul₀, Real.norm_of_nonneg hc.le] at hdist
    refine (Metric.infDist_le_dist_of_mem hqS).trans_lt ?_
    calc dist u q < (Metric.infDist (c • u) ((fun x ↦ c • x) '' S) + c * ε) / c :=
          (lt_div_iff₀' hc).2 hdist
      _ = Metric.infDist (c • u) ((fun x ↦ c • x) '' S) / c + ε := by field_simp [hc.ne']

private theorem exists_cross_pos_y_axis_near_fixedPoint {tL tR yStar : ℝ} (hyStar : 0 < yStar)
    {ε_y T_cap : ℝ} (hε_y : 0 < ε_y) (hT_cap : 0 < T_cap) :
    ∃ δ_u > 0, ∃ δ_t > 0, δ_t ≤ T_cap ∧
      ∀ u ∈ Metric.ball (WithLp.toLp 2 ![0, yStar]) δ_u,
        ∃ t ∈ Set.Icc (-δ_t) δ_t, ∃ y > 0,
          planarTwoZoneFlow tL tR 1 t u = WithLp.toLp 2 ![0, y] ∧ |y - yStar| < ε_y := by
  let φ := planarTwoZoneFlow tL tR 1
  let wStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, yStar]
  set M := max |tL| |tR| + 1
  have hM : 1 ≤ M := by dsimp [M]; linarith [abs_nonneg tL, le_max_left |tL| |tR|]
  set η_x := min (yStar / 4) (yStar / (4 * M))
  have hη_x : 0 < η_x := lt_min (by positivity) (div_pos hyStar (by positivity))
  have hfield_neg : ∀ v ∈ Metric.ball wStar η_x,
      (planarTwoZoneField tL tR 1 v).ofLp 0 < -yStar / 2 := fun v hv ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hv
    have hx : |v.ofLp 0| < η_x := by
      simpa [wStar] using (PiLp.norm_apply_le (v - wStar) 0).trans_lt hv
    have hy : |v.ofLp 1 - yStar| < η_x := by
      simpa [wStar] using (PiLp.norm_apply_le (v - wStar) 1).trans_lt hv
    have hslope : |planarTwoZoneSlope tL tR (v.ofLp 0)| ≤ max |tL| |tR| * |v.ofLp 0| := by
      rcases le_total (v.ofLp 0) 0 with h | h
      · rw [planarTwoZoneSlope_of_nonpos h, abs_mul]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
      · rw [planarTwoZoneSlope_of_nonneg h, abs_mul]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
    have hx_le : max |tL| |tR| * |v.ofLp 0| ≤ yStar / 4 := by
      have h1 : |v.ofLp 0| ≤ yStar / (4 * M) := hx.le.trans (min_le_right _ _)
      have h2 : max |tL| |tR| ≤ M := by dsimp [M]; linarith
      calc max |tL| |tR| * |v.ofLp 0| ≤ M * (yStar / (4 * M)) :=
            mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
        _ = yStar / 4 := by field_simp [show (M : ℝ) ≠ 0 by linarith]
    have hy_gt : 3 * yStar / 4 < v.ofLp 1 := by
      have := (abs_lt.1 (hy.trans_le (min_le_left _ _))).1; linarith
    have hs_le := (abs_le.1 (hslope.trans hx_le)).2
    simp only [planarTwoZoneField_ofLp_zero]; linarith
  set L := max |tL| |tR| + 2
  set r_min := min η_x (min (yStar / 2) ε_y)
  have hr_min : 0 < r_min := lt_min hη_x (lt_min (half_pos hyStar) hε_y)
  have hcont0 : ContinuousAt (fun t ↦ φ t wStar) 0 :=
    (φ.continuous continuous_id continuous_const).continuousAt
  obtain ⟨δ_t0, hδ_t0, hδ_t0_ball⟩ :=
    Metric.continuousAt_iff.1 hcont0 (r_min / 2) (half_pos hr_min)
  set δ_t := min (min 1 T_cap) (δ_t0 / 2)
  have hδ_t : 0 < δ_t := lt_min (lt_min one_pos hT_cap) (half_pos hδ_t0)
  have hδ_t_le1 : δ_t ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  set δ_u := min (r_min / (2 * Real.exp L)) (δ_t * (yStar / 4))
  have hδ_u : 0 < δ_u := lt_min (div_pos hr_min (by positivity)) (mul_pos hδ_t (by positivity))
  refine ⟨δ_u, hδ_u, δ_t, hδ_t, (min_le_left _ _).trans (min_le_right _ _), fun u hu ↦ ?_⟩
  have h_in_ball : ∀ s ∈ Set.Icc (-δ_t) δ_t, dist (φ s u) wStar < r_min := fun s hs ↦ by
    have hs_abs : |s| ≤ 1 := (abs_le.2 hs).trans hδ_t_le1
    have h1 : dist (φ s u) (φ s wStar) < r_min / 2 := by
      have hd := dist_planarTwoZoneFlow_le tL tR 1 s u wStar
      have hexp : Real.exp (L * |s|) ≤ Real.exp L :=
        Real.exp_le_exp.2 (mul_le_of_le_one_right (by dsimp [L]; positivity) hs_abs)
      have hu_lt : dist u wStar < r_min / (2 * Real.exp L) :=
        (Metric.mem_ball.1 hu).trans_le (min_le_left _ _)
      calc dist (φ s u) (φ s wStar) ≤ Real.exp L * dist u wStar :=
            hd.trans (mul_le_mul_of_nonneg_right hexp dist_nonneg)
        _ < Real.exp L * (r_min / (2 * Real.exp L)) :=
            mul_lt_mul_of_pos_left hu_lt (Real.exp_pos _)
        _ = r_min / 2 := by field_simp [(Real.exp_pos L).ne']
    have h2 : dist (φ s wStar) wStar < r_min / 2 := by
      have hs0 : dist s 0 < δ_t0 := by
        rw [Real.dist_eq, sub_zero]
        exact (abs_le.2 hs).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ_t0))
      simpa [φ] using hδ_t0_ball hs0
    exact (dist_triangle _ (φ s wStar) _).trans_lt (by linarith)
  let X : ℝ → ℝ := fun s ↦ (φ s u).ofLp 0
  let pr0 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hXc : ContinuousOn X (Set.Icc (-δ_t) δ_t) :=
    (pr0.continuous.comp (φ.continuous continuous_id continuous_const)).continuousOn
  have hXd : ∀ s, HasDerivAt X ((planarTwoZoneField tL tR 1 (φ s u)).ofLp 0) s := fun s ↦
    (pr0.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_planarTwoZoneFlow tL tR 1 u s)).congr_deriv rfl
  let X' : ℝ → ℝ := fun s ↦ (planarTwoZoneField tL tR 1 (φ s u)).ofLp 0
  obtain ⟨c₁, hc₁, hc₁_eq⟩ := exists_hasDerivAt_eq_slope X X' (neg_lt_zero.2 hδ_t)
    (hXc.mono (Set.Icc_subset_Icc_right hδ_t.le)) fun s _ ↦ hXd s
  obtain ⟨c₂, hc₂, hc₂_eq⟩ := exists_hasDerivAt_eq_slope X X' hδ_t
    (hXc.mono (Set.Icc_subset_Icc_left (neg_nonpos.2 hδ_t.le))) fun s _ ↦ hXd s
  have hXc₁ : X' c₁ < -yStar / 2 :=
    hfield_neg _ (Metric.mem_ball.2 ((h_in_ball c₁ ⟨hc₁.1.le, hc₁.2.le.trans hδ_t.le⟩).trans_le
      (min_le_left _ _)))
  have hXc₂ : X' c₂ < -yStar / 2 :=
    hfield_neg _ (Metric.mem_ball.2 ((h_in_ball c₂ ⟨(neg_nonpos.2 hδ_t.le).trans hc₂.1.le,
      hc₂.2.le⟩).trans_le (min_le_left _ _)))
  have hX0_abs : |X 0| < δ_t * (yStar / 4) := by
    have h0 : |X 0| ≤ dist u wStar := by
      simpa [X, φ, wStar, Flow.map_zero_apply, dist_eq_norm] using PiLp.norm_apply_le (u - wStar) 0
    exact h0.trans_lt ((Metric.mem_ball.1 hu).trans_le (min_le_right _ _))
  obtain ⟨hX0_lo, hX0_hi⟩ := abs_lt.1 hX0_abs
  have hX_lo : 0 < X (-δ_t) := by
    rw [hc₁_eq, sub_neg_eq_add, zero_add] at hXc₁
    have h1 := (div_lt_iff₀ hδ_t).1 hXc₁
    linarith
  have hX_hi : X δ_t < 0 := by
    rw [hc₂_eq, sub_zero] at hXc₂
    have h1 := (div_lt_iff₀ hδ_t).1 hXc₂
    linarith
  obtain ⟨t, ht_mem, ht0⟩ := intermediate_value_Icc' (show -δ_t ≤ δ_t by linarith) hXc
    ⟨hX_hi.le, hX_lo.le⟩
  set y := (φ t u).ofLp 1
  have hy_diff : |y - yStar| < min (yStar / 2) ε_y := by
    have h1 : |y - yStar| ≤ dist (φ t u) wStar := by
      simpa [y, wStar, dist_eq_norm] using PiLp.norm_apply_le (φ t u - wStar) 1
    exact h1.trans_lt ((h_in_ball t ht_mem).trans_le (min_le_right _ _))
  have hy_ε : |y - yStar| < ε_y := hy_diff.trans_le (min_le_right _ _)
  have hy_pos : 0 < y := by linarith [(abs_lt.1 (hy_diff.trans_le (min_le_left _ _))).1]
  exact ⟨t, ht_mem, y, hy_pos, euclideanTwo_ext ht0 rfl, hy_ε⟩

private theorem tendsto_hopfLikePoincare_atTop_of_add_neg {tL tR yStar : ℝ}
    (htL₁ : -2 < tL) (htL₂ : tL < 0) (htR₁ : 0 < tR) (htR₂ : tR < 2) (hsum : tL + tR < 0)
    (hyStar : 0 < yStar) (hfp : hopfLikePoincare tL tR yStar = yStar) (y₀ : ℝ) (hy₀ : 0 < y₀) :
    Tendsto (fun n : ℕ ↦ (hopfLikePoincare tL tR)^[n] y₀) atTop (𝓝 yStar) ∧
      (∀ n : ℕ, |(hopfLikePoincare tL tR)^[n] y₀ - yStar| ≤ |y₀ - yStar|) := by
  obtain ⟨yS, hyS_pos, hyS_fp, huniq, hlt_br, hgt_br⟩ :=
    existsUnique_hopfLikePoincare_fixedPoint_of_add_neg htL₁ htL₂ htR₁ htR₂ hsum
  have hyS_eq : yS = yStar := (huniq yStar hyStar hfp).symm
  rw [hyS_eq] at hyS_pos hyS_fp huniq hlt_br hgt_br
  let P := hopfLikePoincare tL tR
  let ySeq : ℕ → ℝ := fun n ↦ P^[n] y₀
  rcases lt_trichotomy y₀ yStar with hlt | heq | hgt
  · have hstep : ∀ n : ℕ, y₀ ≤ ySeq n ∧ ySeq n < ySeq (n + 1) ∧ ySeq (n + 1) < yStar := by
      intro n; induction n with
      | zero =>
        have h := hlt_br y₀ hy₀ hlt
        exact ⟨le_rfl, by simpa [ySeq, P] using h.1, by simpa [ySeq, P] using h.2⟩
      | succ k ih =>
        have hyk_pos : 0 < ySeq (k + 1) := hy₀.trans_le (ih.1.trans_lt ih.2.1).le
        have h := hlt_br (ySeq (k + 1)) hyk_pos ih.2.2
        exact ⟨ih.1.trans ih.2.1.le, by simpa [ySeq, P, Function.iterate_succ_apply'] using h.1,
          by simpa [ySeq, P, Function.iterate_succ_apply'] using h.2⟩
    have hmono : Monotone ySeq := (strictMono_nat_of_lt_succ fun n ↦ (hstep n).2.1).monotone
    have hbdd : BddAbove (Set.range ySeq) := ⟨yStar, forall_mem_range.2 fun n ↦ by
      cases n with
      | zero => exact hlt.le
      | succ k => exact (hstep k).2.2.le⟩
    have hlim := tendsto_atTop_ciSup hmono hbdd
    set L := ⨆ n, ySeq n
    have hL_ge : y₀ ≤ L := (hstep 0).1.trans (le_ciSup hbdd 0)
    have hL_le : L ≤ yStar := ciSup_le fun n ↦ by
      cases n with
      | zero => exact hlt.le
      | succ k => exact (hstep k).2.2.le
    have hL_pos : 0 < L := hy₀.trans_le hL_ge
    have hcont : ContinuousAt P L :=
      (continuousOn_hopfLikePoincare htL₁ htL₂ htR₁ htR₂).continuousAt (Ioi_mem_nhds hL_pos)
    have hP_lim : Tendsto (fun n ↦ P (ySeq n)) atTop (𝓝 (P L)) := hcont.tendsto.comp hlim
    have hP_lim2 : Tendsto (fun n ↦ ySeq (n + 1)) atTop (𝓝 L) :=
      (tendsto_add_atTop_iff_nat 1).2 hlim
    have heq_fn : (fun n ↦ P (ySeq n)) = (fun n ↦ ySeq (n + 1)) :=
      funext fun n ↦ (Function.iterate_succ_apply' P n y₀).symm
    have hL_fp : P L = L := tendsto_nhds_unique (heq_fn ▸ hP_lim) hP_lim2
    have hL_eq : L = yStar := huniq L hL_pos hL_fp
    refine ⟨hL_eq ▸ hlim, fun n ↦ ?_⟩
    have hn_le : ySeq n ≤ yStar := by
      cases n with
      | zero => exact hlt.le
      | succ k => exact (hstep k).2.2.le
    rw [abs_of_nonpos (sub_nonpos.2 hn_le), abs_of_nonpos (sub_nonpos.2 hlt.le)]
    linarith [(hstep n).1]
  · have hfix : ∀ n : ℕ, ySeq n = yStar := fun n ↦ by
      dsimp [ySeq]; rw [heq, Function.iterate_fixed hfp n]
    have hfun : (fun n : ℕ ↦ (hopfLikePoincare tL tR)^[n] y₀) = fun _ ↦ yStar := funext hfix
    rw [hfun]
    exact ⟨tendsto_const_nhds, fun n ↦ by
      change |ySeq n - yStar| ≤ |y₀ - yStar|; rw [hfix n, heq]⟩
  · have hstep : ∀ n : ℕ, yStar < ySeq (n + 1) ∧ ySeq (n + 1) < ySeq n ∧ ySeq n ≤ y₀ := by
      intro n; induction n with
      | zero =>
        have h := hgt_br y₀ hgt
        exact ⟨by simpa [ySeq, P] using h.1, by simpa [ySeq, P] using h.2, le_rfl⟩
      | succ k ih =>
        have h := hgt_br (ySeq (k + 1)) ih.1
        exact ⟨by simpa [ySeq, P, Function.iterate_succ_apply'] using h.1,
          by simpa [ySeq, P, Function.iterate_succ_apply'] using h.2, ih.2.1.le.trans ih.2.2⟩
    have hanti : Antitone ySeq := (strictAnti_nat_of_succ_lt fun n ↦ (hstep n).2.1).antitone
    have hbdd : BddBelow (Set.range ySeq) := ⟨yStar, forall_mem_range.2 fun n ↦ by
      cases n with
      | zero => exact hgt.le
      | succ k => exact (hstep k).1.le⟩
    have hlim := tendsto_atTop_ciInf hanti hbdd
    set L := ⨅ n, ySeq n
    have hL_ge : yStar ≤ L := le_ciInf fun n ↦ by
      cases n with
      | zero => exact hgt.le
      | succ k => exact (hstep k).1.le
    have hL_pos : 0 < L := hyStar.trans_le hL_ge
    have hcont : ContinuousAt P L :=
      (continuousOn_hopfLikePoincare htL₁ htL₂ htR₁ htR₂).continuousAt (Ioi_mem_nhds hL_pos)
    have hP_lim : Tendsto (fun n ↦ P (ySeq n)) atTop (𝓝 (P L)) := hcont.tendsto.comp hlim
    have hP_lim2 : Tendsto (fun n ↦ ySeq (n + 1)) atTop (𝓝 L) :=
      (tendsto_add_atTop_iff_nat 1).2 hlim
    have heq_fn : (fun n ↦ P (ySeq n)) = (fun n ↦ ySeq (n + 1)) :=
      funext fun n ↦ (Function.iterate_succ_apply' P n y₀).symm
    have hL_fp : P L = L := tendsto_nhds_unique (heq_fn ▸ hP_lim) hP_lim2
    have hL_eq : L = yStar := huniq L hL_pos hL_fp
    refine ⟨hL_eq ▸ hlim, fun n ↦ ?_⟩
    have hn_ge : yStar ≤ ySeq n := by
      cases n with
      | zero => exact hgt.le
      | succ k => exact (hstep k).1.le
    rw [abs_of_nonneg (sub_nonneg.2 hn_ge), abs_of_nonneg (sub_nonneg.2 hgt.le)]
    linarith [(hstep n).2.2]

private theorem orbitalAsympStable_unit_of_add_neg {tL tR : ℝ}
    (htL₁ : -2 < tL) (htL₂ : tL < 0) (htR₁ : 0 < tR) (htR₂ : tR < 2) (hsum : tL + tR < 0) :
    let φ := planarTwoZoneFlow tL tR 1
    ∃ yStar > 0, hopfLikePoincare tL tR yStar = yStar ∧
      let Γ₁ := Flow.orbit φ (WithLp.toLp 2 ![0, yStar])
      (∀ ε > 0, ∃ δ > 0, ∀ w : EuclideanSpace ℝ (Fin 2),
        Metric.infDist w Γ₁ < δ → ∀ t ≥ 0, Metric.infDist (φ t w) Γ₁ < ε) ∧
      (∃ δ > 0, ∀ w : EuclideanSpace ℝ (Fin 2),
        Metric.infDist w Γ₁ < δ → Tendsto (fun t ↦ Metric.infDist (φ t w) Γ₁) atTop (𝓝 0)) := by
  intro φ
  obtain ⟨yStar, hyStar_pos, hyStar_fp, _⟩ :=
    existsUnique_hopfLikePoincare_fixedPoint_of_add_neg htL₁ htL₂ htR₁ htR₂ hsum
  refine ⟨yStar, hyStar_pos, hyStar_fp, ?_⟩
  intro Γ₁
  have htR_abs : |tR| < 2 := abs_lt.2 ⟨(by norm_num : (-2 : ℝ) < 0).trans htR₁, htR₂⟩
  let wStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, yStar]
  have hwStar_mem : wStar ∈ Γ₁ := Flow.mem_orbit_self φ wStar
  have hΓ₁_ne : Γ₁.Nonempty := ⟨wStar, hwStar_mem⟩
  set TStar := hopfLikeLeftTime tL yStar + hopfLikeRightTime tL tR yStar
  have hTStar_pos : 0 < TStar := add_pos
    (hopfLikeLeftTime_spec htL₁ htL₂ hyStar_pos).1.1
    ((div_pos Real.pi_pos (focusFreq_pos htR_abs)).trans
      (hopfLikeRightTime_spec htL₁ htL₂ htR₁ htR₂ hyStar_pos).1.1)
  have hTStar_per : φ TStar wStar = wStar := by
    dsimp [TStar, φ, wStar]
    rw [planarTwoZoneFlow_one_full_return htL₁ htL₂ htR₁ htR₂ hyStar_pos, hyStar_fp]
  set T₁ := Real.pi / focusFreq tR
  have hT₁_pos : 0 < T₁ := div_pos Real.pi_pos (focusFreq_pos htR_abs)
  set T_max := hopfLikeLeftTime tL (3 * yStar / 2) + hopfLikeRightTime tL tR (yStar / 2)
  have hT_max_pos : 0 < T_max := add_pos
    (hopfLikeLeftTime_spec htL₁ htL₂ (by positivity)).1.1
    ((div_pos Real.pi_pos (focusFreq_pos htR_abs)).trans
      (hopfLikeRightTime_spec htL₁ htL₂ htR₁ htR₂ (by positivity)).1.1)
  have hstep_le : ∀ {y : ℝ}, y ∈ Set.Icc (yStar / 2) (3 * yStar / 2) →
      hopfLikeLeftTime tL y + hopfLikeRightTime tL tR y ≤ T_max := fun {y} hy ↦ by
    have h3y : (3 * yStar / 2) ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.2 (by positivity)
    have hL : hopfLikeLeftTime tL y ≤ hopfLikeLeftTime tL (3 * yStar / 2) :=
      (hopfLikeLeftTime_strictMono htL₁ htL₂).monotoneOn
        ((half_pos hyStar_pos).trans_le hy.1) h3y hy.2
    have hR : hopfLikeRightTime tL tR y ≤ hopfLikeRightTime tL tR (yStar / 2) :=
      (hopfLikeRightTime_strictAnti htL₁ htL₂ htR₁ htR₂).antitoneOn (half_pos hyStar_pos)
        ((half_pos hyStar_pos).trans_le hy.1) hy.1
    dsimp [T_max]; linarith
  set L := max |tL| |tR| + 2
  have hL_nn : 0 ≤ L := by dsimp [L]; positivity
  set C_max := Real.exp (L * T_max)
  have hC_max_pos : 0 < C_max := Real.exp_pos _
  have h_traj_step : ∀ {y₀ : ℝ}, 0 < y₀ → |y₀ - yStar| < yStar / 2 →
      (∀ t ≥ 0, Metric.infDist (φ t (WithLp.toLp 2 ![0, y₀])) Γ₁ ≤
        C_max * |y₀ - yStar|) ∧
      Tendsto (fun t ↦ Metric.infDist (φ t (WithLp.toLp 2 ![0, y₀])) Γ₁) atTop (𝓝 0) := by
    intro y₀ hy₀ hclose
    obtain ⟨hy_lim, hy_dist⟩ := tendsto_hopfLikePoincare_atTop_of_add_neg
      htL₁ htL₂ htR₁ htR₂ hsum hyStar_pos hyStar_fp y₀ hy₀
    let ySeq : ℕ → ℝ := fun n ↦ (hopfLikePoincare tL tR)^[n] y₀
    have hySeq_pos : ∀ n : ℕ, 0 < ySeq n := by
      intro n
      induction n with
      | zero => exact hy₀
      | succ k ih =>
        simpa [ySeq, Function.iterate_succ_apply'] using
          (half_pos htR₁).trans (half_lt_hopfLikePoincare htL₁ htL₂ htR₁ htR₂ ih)
    have hySeq_Icc : ∀ n : ℕ, ySeq n ∈ Set.Icc (yStar / 2) (3 * yStar / 2) := fun n ↦ by
      have hd := (hy_dist n).trans_lt hclose
      obtain ⟨h1, h2⟩ := abs_lt.1 hd
      exact ⟨by linarith, by linarith⟩
    let stepT : ℕ → ℝ := fun n ↦
      hopfLikeLeftTime tL (ySeq n) + hopfLikeRightTime tL tR (ySeq n)
    let timeSeq : ℕ → ℝ := Nat.rec 0 fun n acc ↦ acc + stepT n
    have hstep_gt : ∀ n : ℕ, T₁ < stepT n := fun n ↦ by
      have hs := (hopfLikeLeftTime_spec htL₁ htL₂ (hySeq_pos n)).1.1
      have hτ := (hopfLikeRightTime_spec htL₁ htL₂ htR₁ htR₂ (hySeq_pos n)).1.1
      dsimp [stepT, T₁]; linarith
    have hstep_ub : ∀ n : ℕ, stepT n ≤ T_max := fun n ↦ hstep_le (hySeq_Icc n)
    have htime_mono : Monotone timeSeq := monotone_nat_of_le_succ fun n ↦ by
      dsimp [timeSeq]; linarith [hT₁_pos.trans (hstep_gt n)]
    have htime_lb : ∀ n : ℕ, (n : ℝ) * T₁ ≤ timeSeq n := fun n ↦ by
      induction n with
      | zero => simp [timeSeq]
      | succ k ih => dsimp [timeSeq]; push_cast; linarith [hstep_gt k]
    have htime_eq : ∀ n : ℕ, φ (timeSeq n) (WithLp.toLp 2 ![0, y₀]) =
        WithLp.toLp 2 ![0, ySeq n] := fun n ↦ by
      induction n with
      | zero => simp [timeSeq, ySeq, Flow.map_zero_apply]
      | succ k ih =>
        dsimp [timeSeq]; rw [add_comm _ (stepT k), Flow.map_add, ih]
        simpa [stepT, ySeq, Function.iterate_succ_apply'] using
          planarTwoZoneFlow_one_full_return htL₁ htL₂ htR₁ htR₂ (hySeq_pos k)
    have hbracket_bound : ∀ {n : ℕ} {t : ℝ}, timeSeq n ≤ t → t ≤ timeSeq (n + 1) →
        Metric.infDist (φ t (WithLp.toLp 2 ![0, y₀])) Γ₁ ≤ C_max * |ySeq n - yStar| := by
      intro n t ht_lo ht_hi
      set r := t - timeSeq n
      have hr_nn : 0 ≤ r := sub_nonneg.2 ht_lo
      have hr_le : r ≤ T_max := (sub_le_sub_right ht_hi _).trans (by
        dsimp [timeSeq]; linarith [hstep_ub n])
      have hflow_r : φ t (WithLp.toLp 2 ![0, y₀]) = φ r (WithLp.toLp 2 ![0, ySeq n]) := by
        rw [show t = r + timeSeq n by ring, Flow.map_add, htime_eq n]
      have hmem_orb : φ r wStar ∈ Γ₁ := (Flow.mem_orbit_iff φ).2 ⟨r, rfl⟩
      refine (Metric.infDist_le_dist_of_mem hmem_orb).trans ?_
      rw [hflow_r]
      have hd := dist_planarTwoZoneFlow_le tL tR 1 r (WithLp.toLp 2 ![0, ySeq n]) wStar
      have hexp : Real.exp (L * |r|) ≤ C_max := by
        rw [abs_of_nonneg hr_nn]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hr_le hL_nn)
      have hpt_dist : dist (WithLp.toLp 2 ![0, ySeq n]) wStar = |ySeq n - yStar| := by
        rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sq_euclideanTwo]
        simpa [wStar, sq_abs] using Real.sqrt_sq (abs_nonneg (ySeq n - yStar))
      rw [hpt_dist] at hd
      exact hd.trans (mul_le_mul_of_nonneg_right hexp (abs_nonneg _))
    have hfind : ∀ (N : ℕ) {t : ℝ}, timeSeq N ≤ t →
        ∃ n ≥ N, timeSeq n ≤ t ∧ t < timeSeq (n + 1) := by
      intro N t htN
      have hex : ∃ k : ℕ, t < timeSeq (k + 1) := by
        refine ⟨⌊max t 0 / T₁⌋₊ + 1, ?_⟩
        have hlt := (div_lt_iff₀ hT₁_pos).1 (Nat.lt_floor_add_one (max t 0 / T₁))
        have hmul := htime_lb (⌊max t 0 / T₁⌋₊ + 2)
        push_cast at hmul
        linarith [le_max_left t 0, hT₁_pos]
      classical
      let n := Nat.find hex
      have hn_lt : t < timeSeq (n + 1) := Nat.find_spec hex
      have hn_ge_N : N ≤ n := by
        by_contra! hlt
        exact hn_lt.not_ge (htN.trans' (htime_mono hlt))
      have hn_le : timeSeq n ≤ t := by
        by_cases hn0 : n = 0
        · rw [hn0]; exact (htime_mono (Nat.zero_le N)).trans htN
        · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
          have hm : n - 1 < n := Nat.sub_lt hn_pos one_pos
          have hmin := le_of_not_gt (Nat.find_min hex hm)
          rwa [Nat.sub_add_cancel hn_pos] at hmin
      exact ⟨n, hn_ge_N, hn_le, hn_lt⟩
    refine ⟨fun t ht ↦ ?_, ?_⟩
    · obtain ⟨n, -, hn_lo, hn_hi⟩ := hfind 0 (by simpa [timeSeq] using ht)
      exact (hbracket_bound hn_lo hn_hi.le).trans
        (mul_le_mul_of_nonneg_left (hy_dist n) hC_max_pos.le)
    · rw [Metric.tendsto_nhds]
      intro ε hε
      have hy_dist_lim : Tendsto (fun n : ℕ ↦ |ySeq n - yStar|) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.1 hy_lim
      obtain ⟨N, hN⟩ := eventually_atTop.1
        (Metric.tendsto_nhds.1 hy_dist_lim (ε / (2 * C_max)) (by positivity))
      filter_upwards [eventually_ge_atTop (timeSeq N)] with t ht
      obtain ⟨n, hn_ge, hn_lo, hn_hi⟩ := hfind N ht
      have hn_small : |ySeq n - yStar| < ε / (2 * C_max) := by
        simpa [Real.dist_eq] using hN n hn_ge
      rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
      calc Metric.infDist (φ t (WithLp.toLp 2 ![0, y₀])) Γ₁ ≤ C_max * |ySeq n - yStar| :=
            hbracket_bound hn_lo hn_hi.le
        _ < C_max * (ε / (2 * C_max)) := mul_lt_mul_of_pos_left hn_small hC_max_pos
        _ = ε / 2 := by field_simp [hC_max_pos.ne']
        _ < ε := half_lt_self hε
  have h_stab : ∀ ε > 0, ∃ δ > 0, ∀ w : EuclideanSpace ℝ (Fin 2),
      Metric.infDist w Γ₁ < δ → ∀ t ≥ 0, Metric.infDist (φ t w) Γ₁ < ε := by
    intro ε hε
    set ε_y := min (yStar / 2) (ε / (2 * C_max))
    have hε_y : 0 < ε_y := lt_min (half_pos hyStar_pos) (by positivity)
    obtain ⟨δ_u, hδ_u, δ_t, hδ_t, hδ_t_cap, hcross⟩ :=
      exists_cross_pos_y_axis_near_fixedPoint hyStar_pos hε_y (half_pos hTStar_pos)
    set T_span := 2 * TStar + δ_t
    set C_span := Real.exp (L * T_span)
    have hC_span : 0 < C_span := Real.exp_pos _
    set δ := min (δ_u / C_span) (ε / (2 * C_span))
    have hδ : 0 < δ := lt_min (div_pos hδ_u hC_span) (div_pos hε (by positivity))
    refine ⟨δ, hδ, fun w hw t ht ↦ ?_⟩
    obtain ⟨q, hq_mem, hqw⟩ := (Metric.infDist_lt_iff hΓ₁_ne).1 hw
    obtain ⟨s, rfl⟩ := (Flow.mem_orbit_iff φ).1 hq_mem
    set s₀ := Int.fract (s / TStar) * TStar
    have hs₀_nn : 0 ≤ s₀ := mul_nonneg (Int.fract_nonneg _) hTStar_pos.le
    have hs₀_lt : s₀ < TStar := mul_lt_of_lt_one_left hTStar_pos (Int.fract_lt_one _)
    have hs_eq : φ s wStar = φ s₀ wStar := by
      have hdecomp : s = s₀ + (⌊s / TStar⌋ : ℤ) • TStar := by
        simp only [s₀, Int.fract, zsmul_eq_mul, sub_mul, div_mul_cancel₀ _ hTStar_pos.ne',
          sub_add_cancel]
      rw [hdecomp, Flow.map_add, flow_zsmul_fix hTStar_per]
    set T₀ := 2 * TStar - s₀
    have hT₀_ge : TStar ≤ T₀ := by dsimp [T₀]; linarith
    have hT₀_le : T₀ ≤ 2 * TStar := by dsimp [T₀]; linarith
    have hsum_T : T₀ + s₀ = (2 : ℕ) • TStar := by dsimp [T₀]; rw [nsmul_eq_mul]; ring
    have hφT₀_q : φ T₀ (φ s wStar) = wStar := by
      rw [hs_eq, ← Flow.map_add, hsum_T, flow_nsmul_fix hTStar_per]
    have hu_mem : φ T₀ w ∈ Metric.ball wStar δ_u := by
      rw [Metric.mem_ball, ← hφT₀_q]
      have hd := dist_planarTwoZoneFlow_le tL tR 1 T₀ w (φ s wStar)
      have hexp : Real.exp (L * |T₀|) ≤ C_span := by
        rw [abs_of_nonneg (hTStar_pos.le.trans hT₀_ge)]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by dsimp [T_span]; linarith) hL_nn)
      have hqw' : dist w (φ s wStar) < δ_u / C_span := hqw.trans_le (min_le_left _ _)
      calc dist (φ T₀ w) (φ T₀ (φ s wStar)) ≤ C_span * dist w (φ s wStar) :=
            hd.trans (mul_le_mul_of_nonneg_right hexp dist_nonneg)
        _ < C_span * (δ_u / C_span) := mul_lt_mul_of_pos_left hqw' hC_span
        _ = δ_u := by field_simp [hC_span.ne']
    obtain ⟨t_c, ht_c, y₀, hy₀, hcross_eq, hy₀_close⟩ := hcross (φ T₀ w) hu_mem
    set T_hit := T₀ + t_c
    have hT_hit_pos : 0 < T_hit := by linarith [ht_c.1, hTStar_pos, hδ_t_cap, hT₀_ge]
    have hT_hit_le : T_hit ≤ T_span := by dsimp [T_span]; linarith [ht_c.2, hT₀_le]
    have hφT_hit : φ T_hit w = WithLp.toLp 2 ![0, y₀] := by
      dsimp [T_hit]; rw [add_comm T₀ t_c, Flow.map_add, hcross_eq]
    rcases le_or_gt t T_hit with ht_le | ht_gt
    · have hmem_orb : φ t (φ s wStar) ∈ Γ₁ := by
        rw [← Flow.map_add]; exact (Flow.mem_orbit_iff φ).2 ⟨t + s, rfl⟩
      refine (Metric.infDist_le_dist_of_mem hmem_orb).trans_lt ?_
      have hd := dist_planarTwoZoneFlow_le tL tR 1 t w (φ s wStar)
      have hexp : Real.exp (L * |t|) ≤ C_span := by
        rw [abs_of_nonneg ht]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (ht_le.trans hT_hit_le) hL_nn)
      have hqw' : dist w (φ s wStar) < ε / (2 * C_span) := hqw.trans_le (min_le_right _ _)
      calc dist (φ t w) (φ t (φ s wStar)) ≤ C_span * dist w (φ s wStar) :=
            hd.trans (mul_le_mul_of_nonneg_right hexp dist_nonneg)
        _ < C_span * (ε / (2 * C_span)) := mul_lt_mul_of_pos_left hqw' hC_span
        _ = ε / 2 := by field_simp [hC_span.ne']
        _ < ε := half_lt_self hε
    · have hdecomp : φ t w = φ (t - T_hit) (WithLp.toLp 2 ![0, y₀]) := by
        rw [← hφT_hit, ← Flow.map_add, sub_add_cancel]
      rw [hdecomp]
      have hbound := (h_traj_step hy₀ (hy₀_close.trans_le (min_le_left _ _))).1 (t - T_hit)
        (sub_nonneg.2 ht_gt.le)
      have h1 : C_max * |y₀ - yStar| < ε / 2 := by
        calc C_max * |y₀ - yStar| < C_max * (ε / (2 * C_max)) :=
              mul_lt_mul_of_pos_left (hy₀_close.trans_le (min_le_right _ _)) hC_max_pos
          _ = ε / 2 := by field_simp [hC_max_pos.ne']
      exact hbound.trans_lt (h1.trans (half_lt_self hε))
  have h_attr : ∃ δ > 0, ∀ w : EuclideanSpace ℝ (Fin 2),
      Metric.infDist w Γ₁ < δ → Tendsto (fun t ↦ Metric.infDist (φ t w) Γ₁) atTop (𝓝 0) := by
    obtain ⟨δ_u, hδ_u, δ_t, hδ_t, hδ_t_cap, hcross⟩ :=
      exists_cross_pos_y_axis_near_fixedPoint hyStar_pos (half_pos hyStar_pos) (half_pos hTStar_pos)
    set T_span := 2 * TStar + δ_t
    set C_span := Real.exp (L * T_span)
    have hC_span : 0 < C_span := Real.exp_pos _
    refine ⟨δ_u / C_span, div_pos hδ_u hC_span, fun w hw ↦ ?_⟩
    obtain ⟨q, hq_mem, hqw⟩ := (Metric.infDist_lt_iff hΓ₁_ne).1 hw
    obtain ⟨s, rfl⟩ := (Flow.mem_orbit_iff φ).1 hq_mem
    set s₀ := Int.fract (s / TStar) * TStar
    have hs_eq : φ s wStar = φ s₀ wStar := by
      have hdecomp : s = s₀ + (⌊s / TStar⌋ : ℤ) • TStar := by
        simp only [s₀, Int.fract, zsmul_eq_mul, sub_mul, div_mul_cancel₀ _ hTStar_pos.ne',
          sub_add_cancel]
      rw [hdecomp, Flow.map_add, flow_zsmul_fix hTStar_per]
    set T₀ := 2 * TStar - s₀
    have hT₀_ge : TStar ≤ T₀ := by
      dsimp [T₀, s₀]; linarith [mul_lt_of_lt_one_left hTStar_pos (Int.fract_lt_one (s / TStar))]
    have hT₀_le : T₀ ≤ 2 * TStar := by
      dsimp [T₀, s₀]; linarith [mul_nonneg (Int.fract_nonneg (s / TStar)) hTStar_pos.le]
    have hsum_T : T₀ + s₀ = (2 : ℕ) • TStar := by dsimp [T₀]; rw [nsmul_eq_mul]; ring
    have hφT₀_q : φ T₀ (φ s wStar) = wStar := by
      rw [hs_eq, ← Flow.map_add, hsum_T, flow_nsmul_fix hTStar_per]
    have hu_mem : φ T₀ w ∈ Metric.ball wStar δ_u := by
      rw [Metric.mem_ball, ← hφT₀_q]
      have hd := dist_planarTwoZoneFlow_le tL tR 1 T₀ w (φ s wStar)
      have hexp : Real.exp (L * |T₀|) ≤ C_span := by
        rw [abs_of_nonneg (hTStar_pos.le.trans hT₀_ge)]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by dsimp [T_span]; linarith) hL_nn)
      calc dist (φ T₀ w) (φ T₀ (φ s wStar)) ≤ C_span * dist w (φ s wStar) :=
            hd.trans (mul_le_mul_of_nonneg_right hexp dist_nonneg)
        _ < C_span * (δ_u / C_span) := mul_lt_mul_of_pos_left hqw hC_span
        _ = δ_u := by field_simp [hC_span.ne']
    obtain ⟨t_c, ht_c, y₀, hy₀, hcross_eq, hy₀_close⟩ := hcross (φ T₀ w) hu_mem
    set T_hit := T₀ + t_c
    have hφT_hit : φ T_hit w = WithLp.toLp 2 ![0, y₀] := by
      dsimp [T_hit]; rw [add_comm T₀ t_c, Flow.map_add, hcross_eq]
    have hlim_y := (h_traj_step hy₀ hy₀_close).2
    have hshift : Tendsto (fun t : ℝ ↦ Metric.infDist (φ (t - T_hit) (WithLp.toLp 2 ![0, y₀])) Γ₁)
        atTop (𝓝 0) :=
      hlim_y.comp (Filter.tendsto_atTop.2 fun b ↦ eventually_atTop.2 ⟨b + T_hit, fun x hx ↦
        by linarith⟩)
    refine hshift.congr' (Eventually.of_forall fun t ↦ ?_)
    rw [← hφT_hit, ← Flow.map_add, sub_add_cancel]
  exact ⟨h_stab, h_attr⟩

/-- **Orbital asymptotic stability of the unique limit cycle (supercritical regime)**: when
`-2 < tL < 0 < tR < 2`, `tL + tR < 0`, and `0 < z₀`, every closed orbit `c` of
`Dynamics.planarTwoZoneFlow tL tR z₀` is orbitally Lyapunov stable and attracts every trajectory in
an open tubular neighborhood `Metric.infDist w c.support < δ`. -/
theorem orbitalAsympStable_closedOrbit_planarTwoZoneFlow_of_pos_of_add_neg {tL tR z₀ : ℝ}
    (htL₁ : -2 < tL) (htL₂ : tL < 0) (htR₁ : 0 < tR) (htR₂ : tR < 2)
    (hsum : tL + tR < 0) (hz₀ : 0 < z₀)
    (c : Flow.ClosedOrbit (planarTwoZoneFlow tL tR z₀)) :
    (∀ ε > 0, ∃ δ > 0, ∀ w : EuclideanSpace ℝ (Fin 2), Metric.infDist w c.support < δ →
      ∀ t ≥ 0, Metric.infDist (planarTwoZoneFlow tL tR z₀ t w) c.support < ε) ∧
    (∃ δ > 0, ∀ w : EuclideanSpace ℝ (Fin 2), Metric.infDist w c.support < δ →
      Tendsto (fun t ↦ Metric.infDist (planarTwoZoneFlow tL tR z₀ t w) c.support) atTop (𝓝 0)) := by
  obtain ⟨yStar, hyStar_pos, hyStar_fp, hstab₁, hattr₁⟩ :=
    orbitalAsympStable_unit_of_add_neg htL₁ htL₂ htR₁ htR₂ hsum
  have htR_abs : |tR| < 2 := abs_lt.2 ⟨(by norm_num : (-2 : ℝ) < 0).trans htR₁, htR₂⟩
  set wStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, yStar]
  set TStar := hopfLikeLeftTime tL yStar + hopfLikeRightTime tL tR yStar
  have hTStar_pos : 0 < TStar := add_pos
    (hopfLikeLeftTime_spec htL₁ htL₂ hyStar_pos).1.1
    ((div_pos Real.pi_pos (focusFreq_pos htR_abs)).trans
      (hopfLikeRightTime_spec htL₁ htL₂ htR₁ htR₂ hyStar_pos).1.1)
  have hTStar_per : planarTwoZoneFlow tL tR 1 TStar wStar = wStar := by
    dsimp [TStar, wStar]
    rw [planarTwoZoneFlow_one_full_return htL₁ htL₂ htR₁ htR₂ hyStar_pos, hyStar_fp]
  have hnot_rest : ∃ t, planarTwoZoneFlow tL tR 1 t wStar ≠ wStar := by
    rw [← not_forall, forall_planarTwoZoneFlow_eq_self_iff]
    intro heq
    have h0 : wStar.ofLp 0 = (planarTwoZoneEq tL tR 1).ofLp 0 := congrArg (fun v ↦ v.ofLp 0) heq
    simp [wStar, planarTwoZoneEq_ofLp_zero] at h0
  let p₁ : Flow.PeriodicTrajectory (planarTwoZoneFlow tL tR 1) :=
    ⟨wStar, TStar, hTStar_pos, hTStar_per, hnot_rest⟩
  let p_z : Flow.PeriodicTrajectory (planarTwoZoneFlow tL tR z₀) := by
    refine ⟨z₀ • wStar, TStar, hTStar_pos, ?_, ?_⟩
    · have hsm := planarTwoZoneFlow_smul hz₀ tL tR 1 TStar wStar
      rw [mul_one] at hsm; rw [hsm, hTStar_per]
    · obtain ⟨t, ht⟩ := hnot_rest
      refine ⟨t, fun heq ↦ ht ?_⟩
      have hsm := planarTwoZoneFlow_smul hz₀ tL tR 1 t wStar
      rw [mul_one] at hsm; rw [hsm] at heq
      exact smul_right_injective _ hz₀.ne' heq
  let Γ₁ := Flow.orbit (planarTwoZoneFlow tL tR 1) wStar
  have hΓ₁_ne : Γ₁.Nonempty := ⟨wStar, Flow.mem_orbit_self _ wStar⟩
  have hc_sup : c.support = (fun x ↦ z₀ • x) '' Γ₁ := by
    have h1 := closedOrbit_support_eq_of_pos_of_add_neg htL₁ htL₂ htR₁ htR₂ hsum hz₀
      c (Flow.ClosedOrbit.mk p_z)
    rw [h1, Flow.ClosedOrbit.support_mk]
    ext v
    simp only [Flow.mem_orbit_iff, Γ₁, mem_image, p_z]
    constructor
    · rintro ⟨t, rfl⟩
      have hsm := planarTwoZoneFlow_smul hz₀ tL tR 1 t wStar
      rw [mul_one] at hsm
      exact ⟨planarTwoZoneFlow tL tR 1 t wStar, ⟨t, rfl⟩, hsm.symm⟩
    · rintro ⟨u, ⟨t, rfl⟩, rfl⟩
      have hsm := planarTwoZoneFlow_smul hz₀ tL tR 1 t wStar
      rw [mul_one] at hsm
      exact ⟨t, hsm⟩
  have hflow_scale : ∀ (t : ℝ) (w : EuclideanSpace ℝ (Fin 2)),
      Metric.infDist (planarTwoZoneFlow tL tR z₀ t w) c.support =
        z₀ * Metric.infDist (planarTwoZoneFlow tL tR 1 t (z₀⁻¹ • w)) Γ₁ := fun t w ↦ by
    have hw_eq : z₀ • (z₀⁻¹ • w) = w := by rw [← mul_smul, mul_inv_cancel₀ hz₀.ne', one_smul]
    have hsm := planarTwoZoneFlow_smul hz₀ tL tR 1 t (z₀⁻¹ • w)
    rw [mul_one, hw_eq] at hsm
    rw [hsm, hc_sup, infDist_smul_image hz₀ hΓ₁_ne]
  have hdist_scale : ∀ w : EuclideanSpace ℝ (Fin 2),
      Metric.infDist w c.support = z₀ * Metric.infDist (z₀⁻¹ • w) Γ₁ := fun w ↦ by
    have h := hflow_scale 0 w
    simpa [Flow.map_zero_apply] using h
  refine ⟨fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨δ₁, hδ₁, hst⟩ := hstab₁ (ε / z₀) (div_pos hε hz₀)
    refine ⟨z₀ * δ₁, mul_pos hz₀ hδ₁, fun w hw t ht ↦ ?_⟩
    rw [hdist_scale] at hw
    have hw₁ : Metric.infDist (z₀⁻¹ • w) Γ₁ < δ₁ := (mul_lt_mul_iff_right₀ hz₀).1 hw
    rw [hflow_scale]
    exact (mul_lt_mul_iff_right₀ hz₀).2 (hst (z₀⁻¹ • w) hw₁ t ht) |>
      fun h ↦ h.trans_eq (mul_div_cancel₀ _ hz₀.ne')
  · obtain ⟨δ₁, hδ₁, hat⟩ := hattr₁
    refine ⟨z₀ * δ₁, mul_pos hz₀ hδ₁, fun w hw ↦ ?_⟩
    rw [hdist_scale] at hw
    have hw₁ : Metric.infDist (z₀⁻¹ • w) Γ₁ < δ₁ := (mul_lt_mul_iff_right₀ hz₀).1 hw
    have hlim := (hat (z₀⁻¹ • w) hw₁).const_mul z₀
    rw [mul_zero] at hlim
    exact hlim.congr' (Eventually.of_forall fun t ↦ (hflow_scale t w).symm)

private theorem hopfLikeRightEntry_lt_hopfLikeRightExit {tR τ : ℝ} (htR₁ : 0 < tR) (htR₂ : tR < 2)
    (hτ : τ ∈ Set.Ioo (Real.pi / focusFreq tR) (2 * Real.pi / focusFreq tR)) :
    hopfLikeRightEntry tR τ < hopfLikeRightExit tR τ := by
  have htR_abs : |tR| < 2 := abs_lt.2 ⟨(by norm_num : (-2 : ℝ) < 0).trans htR₁, htR₂⟩
  have hξ := focusFreq_pos htR_abs
  obtain ⟨hpi, h2pi⟩ := mul_focusFreq_pi_lt_two_pi htR_abs hτ
  have hsin_neg : Real.sin (focusFreq tR * τ) < 0 := sin_neg_of_pi_lt_of_lt_two_pi hpi h2pi
  have hτ_pos : 0 < τ := (div_pos Real.pi_pos hξ).trans hτ.1
  have hexp_lt : Real.exp (-tR * τ / 2) < Real.exp (tR * τ / 2) :=
    Real.exp_lt_exp.2 (by nlinarith)
  have hquot : 0 < focusFreq tR * (Real.exp (-tR * τ / 2) - Real.exp (tR * τ / 2)) /
      Real.sin (focusFreq tR * τ) :=
    div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hξ (sub_neg.2 hexp_lt)) hsin_neg
  rw [hopfLikeRightEntry_def, hopfLikeRightExit_def]
  have hdiff :
      (tR / 2 + focusFreq tR * (Real.cos (focusFreq tR * τ) - Real.exp (tR * τ / 2)) /
        Real.sin (focusFreq tR * τ)) -
      (-tR / 2 + focusFreq tR * (Real.cos (focusFreq tR * τ) - Real.exp (-tR * τ / 2)) /
        Real.sin (focusFreq tR * τ)) =
      tR + focusFreq tR * (Real.exp (-tR * τ / 2) - Real.exp (tR * τ / 2)) /
        Real.sin (focusFreq tR * τ) := by ring
  linarith

private theorem exists_hopfLikePoincare_preimage_of_add_neg {tL tR yStar u : ℝ}
    (htL₁ : -2 < tL) (htL₂ : tL < 0) (htR₁ : 0 < tR) (htR₂ : tR < 2)
    (hsum : tL + tR < 0) (hyStar : 0 < yStar) (hfp : hopfLikePoincare tL tR yStar = yStar)
    (hu : yStar < u) :
    ∃ v : ℝ, yStar < v ∧ hopfLikePoincare tL tR v = u ∧ u < v := by
  have hyStar_u : 0 < u := hyStar.trans hu
  have hioo : Set.Ioo 0 (Real.pi / focusFreq tL) ∈ 𝓝[<] (Real.pi / focusFreq tL) :=
    Ioo_mem_nhdsLT (div_pos Real.pi_pos (focusFreq_pos (abs_lt.2 ⟨htL₁, htL₂.trans (by norm_num)⟩)))
  obtain ⟨s, hs_exit, hs_mem⟩ :=
    ((tendsto_atTop.1 (tendsto_hopfLikeLeftExit_nhdsLT_pi htL₁ htL₂) (u + 1)).and hioo).exists
  set y_hi := hopfLikeLeftEntry tL s
  have hy_hi_pos : 0 < y_hi := hopfLikeLeftEntry_pos htL₁ htL₂ hs_mem
  have hs_eq : hopfLikeLeftTime tL y_hi = s := hopfLikeLeftTime_eq_of_eq htL₁ htL₂ hs_mem rfl
  have hr_spec := hopfLikeRightTime_spec htL₁ htL₂ htR₁ htR₂ hy_hi_pos
  have hP_hi : u < hopfLikePoincare tL tR y_hi := by
    rw [hopfLikePoincare_def]
    have hlt := hopfLikeRightEntry_lt_hopfLikeRightExit htR₁ htR₂ hr_spec.1
    rw [hr_spec.2.1, hs_eq] at hlt
    linarith
  have hy_star_lt : yStar < y_hi := by
    by_contra! hle
    have hP_le := (strictMonoOn_hopfLikePoincare htL₁ htL₂ htR₁ htR₂).monotoneOn
      hy_hi_pos hyStar hle
    linarith
  have hcont : ContinuousOn (hopfLikePoincare tL tR) (Set.Icc yStar y_hi) :=
    (continuousOn_hopfLikePoincare htL₁ htL₂ htR₁ htR₂).mono
      fun _ hx ↦ hyStar.trans_le hx.1
  obtain ⟨v, hv_mem, hv_eq⟩ := intermediate_value_Icc hy_star_lt.le hcont
    ⟨hfp.symm ▸ hu.le, hP_hi.le⟩
  have hv_gt : yStar < v := hv_mem.1.lt_of_ne fun heq ↦ by rw [← heq, hfp] at hv_eq; linarith
  obtain ⟨yS, hyS_pos, hyS_fp, huniq, _, hgt_br⟩ :=
    existsUnique_hopfLikePoincare_fixedPoint_of_add_neg htL₁ htL₂ htR₁ htR₂ hsum
  rw [(huniq yStar hyStar hfp).symm] at hgt_br
  exact ⟨v, hv_gt, hv_eq, hv_eq ▸ (hgt_br v hv_gt).2⟩

/-- **Orbital instability and unbounded outer escape (subcritical regime)**: when
`-2 < tL < 0 < tR < 2`, `0 < tL + tR`, and `z₀ < 0`, every closed orbit `c` of
`Dynamics.planarTwoZoneFlow tL tR z₀` is orbitally unstable with arbitrarily close initial states
escaping arbitrarily far from `c.support`. -/
theorem orbitalUnstable_closedOrbit_planarTwoZoneFlow_of_neg_of_add_pos {tL tR z₀ : ℝ}
    (htL₁ : -2 < tL) (htL₂ : tL < 0) (htR₁ : 0 < tR) (htR₂ : tR < 2)
    (hsum : 0 < tL + tR) (hz₀ : z₀ < 0)
    (c : Flow.ClosedOrbit (planarTwoZoneFlow tL tR z₀)) :
    (∀ δ > 0, ∀ M > 0, ∃ w : EuclideanSpace ℝ (Fin 2), Metric.infDist w c.support < δ ∧
      ∃ t > 0, M ≤ Metric.infDist (planarTwoZoneFlow tL tR z₀ t w) c.support) ∧
    (∃ ε₀ > 0, ∀ δ > 0, ∃ w : EuclideanSpace ℝ (Fin 2), Metric.infDist w c.support < δ ∧
      ∃ t > 0, ε₀ ≤ Metric.infDist (planarTwoZoneFlow tL tR z₀ t w) c.support) := by
  have htL'_1 : -2 < -tR := neg_lt_neg htR₂
  have htL'_2 : -tR < 0 := neg_lt_zero.2 htR₁
  have htR'_1 : 0 < -tL := neg_pos.2 htL₂
  have htR'_2 : -tL < 2 := neg_lt.2 htL₁
  have hsum' : -tR + -tL < 0 := by linarith
  have htR'_abs : |-tL| < 2 := abs_lt.2 ⟨by linarith, htR'_2⟩
  obtain ⟨yStar, hyStar_pos, hyStar_fp, huniq, _, _⟩ :=
    existsUnique_hopfLikePoincare_fixedPoint_of_add_neg htL'_1 htL'_2 htR'_1 htR'_2 hsum'
  set wStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, yStar]
  set TStar := hopfLikeLeftTime (-tR) yStar + hopfLikeRightTime (-tR) (-tL) yStar
  have hTStar_pos : 0 < TStar := add_pos
    (hopfLikeLeftTime_spec htL'_1 htL'_2 hyStar_pos).1.1
    ((div_pos Real.pi_pos (focusFreq_pos htR'_abs)).trans
      (hopfLikeRightTime_spec htL'_1 htL'_2 htR'_1 htR'_2 hyStar_pos).1.1)
  have hTStar_per : planarTwoZoneFlow (-tR) (-tL) 1 TStar wStar = wStar := by
    dsimp [TStar, wStar]
    rw [planarTwoZoneFlow_one_full_return htL'_1 htL'_2 htR'_1 htR'_2 hyStar_pos, hyStar_fp]
  have hnot_rest : ∃ t, planarTwoZoneFlow (-tR) (-tL) 1 t wStar ≠ wStar := by
    rw [← not_forall, forall_planarTwoZoneFlow_eq_self_iff]
    intro heq
    have h0 : wStar.ofLp 0 = (planarTwoZoneEq (-tR) (-tL) 1).ofLp 0 :=
      congrArg (fun v ↦ v.ofLp 0) heq
    simp [wStar, planarTwoZoneEq_ofLp_zero] at h0
  have hz_pos : 0 < -z₀ := neg_pos.2 hz₀
  have hwStar_ref : planarReflectX wStar = wStar :=
    euclideanTwo_ext (by simp [wStar, planarReflectX_ofLp_zero])
      (by simp [wStar, planarReflectX_ofLp_one])
  have hneg1_per : planarTwoZoneFlow tL tR (-1) TStar wStar = wStar := by
    have hconj := planarTwoZoneFlow_neg_planarReflectX tL tR 1 TStar wStar
    rw [hwStar_ref, hTStar_per, hwStar_ref] at hconj
    have h1 := congrArg (planarTwoZoneFlow tL tR (-1) TStar) hconj
    rw [← Flow.map_add, add_neg_cancel, Flow.map_zero_apply] at h1
    exact h1.symm
  let p_z : Flow.PeriodicTrajectory (planarTwoZoneFlow tL tR z₀) := by
    refine ⟨(-z₀) • wStar, TStar, hTStar_pos, ?_, ?_⟩
    · have hsm := planarTwoZoneFlow_smul hz_pos tL tR (-1) TStar wStar
      rw [mul_neg_one, neg_neg] at hsm; rw [hsm, hneg1_per]
    · obtain ⟨t, ht⟩ := hnot_rest
      refine ⟨-t, fun heq ↦ ht ?_⟩
      have hsm := planarTwoZoneFlow_smul hz_pos tL tR (-1) (-t) wStar
      rw [mul_neg_one, neg_neg] at hsm; rw [hsm] at heq
      have hneg1 : planarTwoZoneFlow tL tR (-1) (-t) wStar = wStar :=
        smul_right_injective _ hz_pos.ne' heq
      have hconj := planarTwoZoneFlow_neg_planarReflectX tL tR 1 t wStar
      rw [hwStar_ref, hneg1] at hconj
      have h2 := congrArg planarReflectX hconj
      rw [planarReflectX_planarReflectX, hwStar_ref] at h2
      exact h2.symm
  have hw_mem_sup : (-z₀) • wStar ∈ c.support := by
    have hsup := closedOrbit_support_eq_of_neg_of_add_pos htL₁ htL₂ htR₁ htR₂ hsum hz₀
      c (Flow.ClosedOrbit.mk p_z)
    rw [hsup, Flow.ClosedOrbit.support_mk]
    exact Flow.mem_orbit_self _ p_z.point
  have hc_bdd : ∃ R : ℝ, ∀ q ∈ c.support, ‖q‖ ≤ R := by
    induction c using Flow.ClosedOrbit.ind with | h pc => ?_
    rw [Flow.ClosedOrbit.support_mk]
    have hcompact :
        IsCompact ((fun t ↦ planarTwoZoneFlow tL tR z₀ t pc.point) '' Set.Icc 0 pc.period) :=
      isCompact_Icc.image ((planarTwoZoneFlow tL tR z₀).continuous continuous_id continuous_const)
    obtain ⟨R, hR⟩ := hcompact.isBounded.subset_ball 0
    refine ⟨R, fun q hq ↦ ?_⟩
    obtain ⟨s, rfl⟩ := (Flow.mem_orbit_iff _).1 hq
    set s₀ := Int.fract (s / pc.period) * pc.period
    have hs₀_mem : s₀ ∈ Set.Icc 0 pc.period := ⟨mul_nonneg (Int.fract_nonneg _) pc.period_pos.le,
      mul_le_of_le_one_left pc.period_pos.le (Int.fract_lt_one _).le⟩
    have hs_eq : planarTwoZoneFlow tL tR z₀ s pc.point =
        planarTwoZoneFlow tL tR z₀ s₀ pc.point := by
      have hdecomp : s = s₀ + (⌊s / pc.period⌋ : ℤ) • pc.period := by
        simp only [s₀, Int.fract, zsmul_eq_mul, sub_mul, div_mul_cancel₀ _ pc.period_pos.ne',
          sub_add_cancel]
      rw [hdecomp, Flow.map_add]
      have hfix : ∀ k : ℤ, planarTwoZoneFlow tL tR z₀ (k • pc.period) pc.point = pc.point := by
        intro k; induction k using Int.induction_on with
        | zero => simp
        | succ _ ih => rw [add_zsmul, one_zsmul, add_comm, Flow.map_add, ih, pc.apply_period]
        | pred i ih =>
          apply ((planarTwoZoneFlow tL tR z₀).toHomeomorph pc.period).injective
          simp only [Flow.toHomeomorph_apply, ← Flow.map_add, pc.apply_period]
          rw [show pc.period + (-(i : ℤ) - 1) • pc.period = (-(i : ℤ)) • pc.period by
            rw [sub_zsmul, one_zsmul]; abel, ih]
      rw [hfix]
    rw [hs_eq]
    have hmem := hR ⟨s₀, hs₀_mem, rfl⟩
    rw [Metric.mem_ball, dist_zero_right] at hmem
    exact hmem.le
  obtain ⟨R, hR⟩ := hc_bdd
  have hc_ne : c.support.Nonempty := ⟨(-z₀) • wStar, hw_mem_sup⟩
  classical
  let stepInv : ℝ → ℝ := fun u ↦ if hu : yStar < u then
    Classical.choose (exists_hopfLikePoincare_preimage_of_add_neg htL'_1 htL'_2 htR'_1 htR'_2
      hsum' hyStar_pos hyStar_fp hu) else u
  have hstepInv_spec : ∀ {u : ℝ}, yStar < u →
      yStar < stepInv u ∧ hopfLikePoincare (-tR) (-tL) (stepInv u) = u ∧ u < stepInv u := by
    intro u hu
    simpa [stepInv, hu] using Classical.choose_spec
      (exists_hopfLikePoincare_preimage_of_add_neg htL'_1 htL'_2 htR'_1 htR'_2
        hsum' hyStar_pos hyStar_fp hu)
  have h_unbounded_esc : ∀ δ > 0, ∀ M > 0, ∃ w : EuclideanSpace ℝ (Fin 2),
      Metric.infDist w c.support < δ ∧
      ∃ t > 0, M ≤ Metric.infDist (planarTwoZoneFlow tL tR z₀ t w) c.support := by
    intro δ hδ M hM
    set y₀ := yStar + δ / (2 * (-z₀))
    have hy₀ : yStar < y₀ := by
      dsimp [y₀]; exact lt_add_of_pos_right _ (div_pos hδ (mul_pos two_pos hz_pos))
    set w : EuclideanSpace ℝ (Fin 2) := (-z₀) • WithLp.toLp 2 ![0, y₀]
    have hw_dist : Metric.infDist w c.support < δ := by
      refine (Metric.infDist_le_dist_of_mem hw_mem_sup).trans_lt ?_
      dsimp [w]
      rw [dist_smul₀, Real.norm_of_nonneg hz_pos.le, dist_eq_norm]
      have hnorm : ‖WithLp.toLp 2 ![0, y₀] - wStar‖ = δ / (2 * (-z₀)) := by
        rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_euclideanTwo]
        simpa [wStar, y₀] using Real.sqrt_sq (div_pos hδ (mul_pos two_pos hz_pos)).le
      rw [hnorm]
      have hhalf : (-z₀) * (δ / (2 * (-z₀))) = δ / 2 := by
        field_simp [hz_pos.ne', hz₀.ne]
      linarith
    let ySeq : ℕ → ℝ := fun n ↦ stepInv^[n] y₀
    have hySeq_prop : ∀ n : ℕ, yStar < ySeq n ∧ ySeq n < ySeq (n + 1) ∧
        hopfLikePoincare (-tR) (-tL) (ySeq (n + 1)) = ySeq n := by
      intro n; induction n with
      | zero =>
        have hs := hstepInv_spec hy₀
        exact ⟨hy₀, by simpa [ySeq] using hs.2.2, by simpa [ySeq] using hs.2.1⟩
      | succ k ih =>
        have hyk1 : yStar < ySeq (k + 1) := ih.1.trans ih.2.1
        have hs := hstepInv_spec hyk1
        exact ⟨hyk1, by simpa [ySeq, Function.iterate_succ_apply'] using hs.2.2,
          by simpa [ySeq, Function.iterate_succ_apply'] using hs.2.1⟩
    have hySeq_unbdd : ∃ n : ℕ, n ≥ 1 ∧ M + |R| ≤ (-z₀) * ySeq n := by
      by_contra! hbdd_all
      have hmono : Monotone ySeq := (strictMono_nat_of_lt_succ fun n ↦ (hySeq_prop n).2.1).monotone
      have hbdd : BddAbove (Set.range ySeq) :=
        ⟨(M + |R|) / (-z₀) + y₀, forall_mem_range.2 fun n ↦ by
        cases n with
        | zero =>
          simp only [ySeq, Function.iterate_zero, id_eq]
          exact le_add_of_nonneg_left (div_nonneg (add_nonneg hM.le (abs_nonneg R)) hz_pos.le)
        | succ k =>
          have hk := (hbdd_all (k + 1) (Nat.succ_pos k)).le
          exact ((le_div_iff₀' hz_pos).2 hk).trans (by linarith [hy₀.trans_le' hyStar_pos.le])⟩
      have hlim := tendsto_atTop_ciSup hmono hbdd
      set L := ⨆ n, ySeq n
      have hL_gt : yStar < L := hy₀.trans_le (le_ciSup hbdd 0)
      have hL_pos : 0 < L := hyStar_pos.trans hL_gt
      have hcont : ContinuousAt (hopfLikePoincare (-tR) (-tL)) L :=
        (continuousOn_hopfLikePoincare htL'_1 htL'_2 htR'_1 htR'_2).continuousAt
          (Ioi_mem_nhds hL_pos)
      have hP_lim : Tendsto (fun n ↦ hopfLikePoincare (-tR) (-tL) (ySeq (n + 1))) atTop
          (𝓝 (hopfLikePoincare (-tR) (-tL) L)) :=
        hcont.tendsto.comp ((tendsto_add_atTop_iff_nat 1).2 hlim)
      have heq_fn : (fun n ↦ hopfLikePoincare (-tR) (-tL) (ySeq (n + 1))) = ySeq :=
        funext fun n ↦ (hySeq_prop n).2.2
      rw [heq_fn] at hP_lim
      have hL_fp : hopfLikePoincare (-tR) (-tL) L = L :=
        (tendsto_nhds_unique hlim hP_lim).symm
      exact hL_gt.ne' (huniq L hL_pos hL_fp)
    obtain ⟨n, hn_pos, hn_big⟩ := hySeq_unbdd
    have hex_time : ∀ k : ℕ, ∃ t ≥ 0, (k ≥ 1 → 0 < t) ∧
        planarTwoZoneFlow tL tR (-1) t (WithLp.toLp 2 ![0, y₀]) =
          WithLp.toLp 2 ![0, ySeq k] := by
      intro k; induction k with
      | zero => exact ⟨0, le_rfl, fun h ↦ by omega, by simp [ySeq, Flow.map_zero_apply]⟩
      | succ k ih =>
        obtain ⟨t_k, ht_k_nn, _, ht_k_eq⟩ := ih
        have hyk1_pos : 0 < ySeq (k + 1) :=
          hyStar_pos.trans ((hySeq_prop k).1.trans (hySeq_prop k).2.1)
        set step_T := hopfLikeLeftTime (-tR) (ySeq (k + 1)) +
          hopfLikeRightTime (-tR) (-tL) (ySeq (k + 1))
        have hstep_T_pos : 0 < step_T := add_pos
          (hopfLikeLeftTime_spec htL'_1 htL'_2 hyk1_pos).1.1
          ((div_pos Real.pi_pos (focusFreq_pos htR'_abs)).trans
            (hopfLikeRightTime_spec htL'_1 htL'_2 htR'_1 htR'_2 hyk1_pos).1.1)
        have hret := planarTwoZoneFlow_one_full_return htL'_1 htL'_2 htR'_1 htR'_2 hyk1_pos
        rw [(hySeq_prop k).2.2] at hret
        have hconj := planarTwoZoneFlow_neg_planarReflectX tL tR 1 step_T
          (WithLp.toLp 2 ![0, ySeq (k + 1)])
        have href_pt : planarReflectX (WithLp.toLp 2 ![0, ySeq (k + 1)]) =
            WithLp.toLp 2 ![0, ySeq (k + 1)] :=
          euclideanTwo_ext (by simp [planarReflectX_ofLp_zero]) (by simp [planarReflectX_ofLp_one])
        have href_end : planarReflectX (WithLp.toLp 2 ![0, ySeq k]) =
            WithLp.toLp 2 ![0, ySeq k] :=
          euclideanTwo_ext (by simp [planarReflectX_ofLp_zero]) (by simp [planarReflectX_ofLp_one])
        rw [href_pt, hret, href_end] at hconj
        have hfwd : planarTwoZoneFlow tL tR (-1) step_T (WithLp.toLp 2 ![0, ySeq k]) =
            WithLp.toLp 2 ![0, ySeq (k + 1)] := by
          rw [← hconj, ← Flow.map_add, add_neg_cancel, Flow.map_zero_apply]
        refine ⟨step_T + t_k, add_nonneg hstep_T_pos.le ht_k_nn,
          fun _ ↦ by linarith, ?_⟩
        rw [Flow.map_add, ht_k_eq, hfwd]
    obtain ⟨t, _, ht_pos_fn, ht_eq⟩ := hex_time n
    have ht_pos : 0 < t := ht_pos_fn hn_pos
    have hflow_w : planarTwoZoneFlow tL tR z₀ t w = (-z₀) • WithLp.toLp 2 ![0, ySeq n] := by
      dsimp [w]
      have hsm := planarTwoZoneFlow_smul hz_pos tL tR (-1) t (WithLp.toLp 2 ![0, y₀])
      rw [mul_neg_one, neg_neg] at hsm
      rw [hsm, ht_eq]
    have hinf_ge : M ≤ Metric.infDist (planarTwoZoneFlow tL tR z₀ t w) c.support := by
      refine (Metric.le_infDist hc_ne).2 fun q hq ↦ ?_
      rw [hflow_w, dist_eq_norm]
      have hnorm_pt : ‖(-z₀) • (WithLp.toLp 2 ![0, ySeq n] : EuclideanSpace ℝ (Fin 2))‖ =
          (-z₀) * ySeq n := by
        have hy_nn : 0 ≤ ySeq n := (hyStar_pos.trans (hySeq_prop n).1).le
        rw [norm_smul, Real.norm_of_nonneg hz_pos.le, norm_toLp_zero_pos hy_nn]
      have htri := norm_sub_norm_le
        ((-z₀) • (WithLp.toLp 2 ![0, ySeq n] : EuclideanSpace ℝ (Fin 2))) q
      have hq_le := hR q hq
      linarith [le_abs_self R]
    exact ⟨w, hw_dist, t, ht_pos, hinf_ge⟩
  exact ⟨h_unbounded_esc, 1, one_pos, fun δ hδ ↦ h_unbounded_esc δ hδ 1 one_pos⟩

end Dynamics
