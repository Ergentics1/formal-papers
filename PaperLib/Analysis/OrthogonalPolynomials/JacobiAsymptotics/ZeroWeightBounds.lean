module

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiAsymptotics.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiLobatto
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiQuadrature

import PaperLib.Analysis.OrthogonalPolynomials.JacobiBernstein.Prufer
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Polynomial

/-!
# Uniform Zero Spacing and Boundary-Factor Equivalence

Establishes uniform angular and algebraic zero-spacing bounds, extreme-zero boundary-gap
estimates, and uniform two-sided boundary-factor and `jacobiWeight` comparisons across
consecutive zero intervals for classical Jacobi polynomials (`-1 < γ`, `-1 < δ`).

## Main declarations

* `Polynomial.exists_pos_arccos_jacobiZero_bounds`
* `Polynomial.exists_pos_one_sub_jacobiLargestZero_bounds`,
  `Polynomial.exists_pos_one_add_jacobiSmallestZero_bounds`
* `Polynomial.exists_pos_one_sub_jacobiZero_equiv`,
  `Polynomial.exists_pos_one_add_jacobiZero_equiv`,
  `Polynomial.exists_pos_jacobiWeight_equiv_on_jacobiZero_Icc`,
  `Polynomial.exists_pos_jacobiZero_succ_sub_bounds`

## References

* G. Szegő, *Orthogonal Polynomials*, 4th ed., Amer. Math. Soc., 1975.
* P. Nevai, *Orthogonal Polynomials*, Mem. Amer. Math. Soc. **18** (1979), no. 213.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set Real
open scoped Nat Topology

namespace Polynomial

section SmallNatHelper

private lemma exists_pos_bounds_split {P : ℕ → ℕ → ℝ} {Q : ℕ → ℕ → ℝ}
    (hPpos : ∀ n ≥ 1, ∀ k : Fin n, 0 < P n k)
    (hQpos : ∀ n ≥ 1, ∀ k : Fin n, 0 < Q n k)
    {N₀ : ℕ} {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hAsym : ∀ n ≥ N₀, ∀ k : Fin n, c₀ * Q n k ≤ P n k ∧ P n k ≤ C₀ * Q n k) :
    ∃ c > 0, ∃ C > 0, ∀ n ≥ 1, ∀ k : Fin n, c * Q n k ≤ P n k ∧ P n k ≤ C * Q n k := by
  let S : Finset (Σ n : ℕ, Fin n) := (Finset.Ico 1 N₀).sigma fun _ ↦ Finset.univ
  let ratio : (Σ n : ℕ, Fin n) → ℝ := fun p ↦ P p.1 p.2 / Q p.1 p.2
  have hrat_pos : ∀ p ∈ S, 0 < ratio p := by
    intro p hp
    have hn : 1 ≤ p.1 := (Finset.mem_Ico.mp (Finset.mem_sigma.mp hp).1).1
    exact div_pos (hPpos p.1 hn p.2) (hQpos p.1 hn p.2)
  by_cases hS : S.Nonempty
  · let c : ℝ := min c₀ (S.inf' hS ratio)
    let C : ℝ := max C₀ (S.sup' hS ratio)
    have hc : 0 < c := lt_min hc₀ ((Finset.lt_inf'_iff hS).mpr hrat_pos)
    have hC : 0 < C := lt_of_lt_of_le hC₀ (le_max_left _ _)
    refine ⟨c, hc, C, hC, fun n hn k ↦ ?_⟩
    by_cases hlt : n < N₀
    · have hmem : (⟨n, k⟩ : Σ m : ℕ, Fin m) ∈ S :=
        Finset.mem_sigma.mpr ⟨Finset.mem_Ico.mpr ⟨hn, hlt⟩, Finset.mem_univ k⟩
      have hmin : c ≤ P n k / Q n k := (min_le_right _ _).trans (Finset.inf'_le ratio hmem)
      have hmax : P n k / Q n k ≤ C := (Finset.le_sup' ratio hmem).trans (le_max_right _ _)
      have hQ := hQpos n hn k
      exact ⟨(le_div_iff₀ hQ).mp hmin, (div_le_iff₀ hQ).mp hmax⟩
    · have hge : N₀ ≤ n := by omega
      obtain ⟨h1, h2⟩ := hAsym n hge k
      have hQ := (hQpos n hn k).le
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hQ).trans h1,
        h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hQ)⟩
  · refine ⟨c₀, hc₀, C₀, hC₀, fun n hn k ↦ ?_⟩
    have hge : N₀ ≤ n := by
      by_contra hlt
      push Not at hlt
      exact hS ⟨⟨n, k⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Ico.mpr ⟨hn, hlt⟩, Finset.mem_univ k⟩⟩
    exact hAsym n hge k

end SmallNatHelper

section SturmComparisonAndThetaGaps

private lemma sin_half_ge_mul {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ π) :
    θ / π ≤ Real.sin (θ / 2) := by
  have h := Real.mul_le_sin (x := θ / 2) (by linarith) (by linarith)
  rw [show θ / π = 2 / π * (θ / 2) by ring]
  exact h

private lemma cos_half_ge_mul {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ π) :
    (π - θ) / π ≤ Real.cos (θ / 2) := by
  have h := sin_half_ge_mul (θ := π - θ) (by linarith) (by linarith)
  rw [show (π - θ) / 2 = π / 2 - θ / 2 by ring, Real.sin_pi_div_two_sub] at h
  exact h

private lemma one_sub_cos_le_half_sq (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  have h := Real.one_sub_sq_div_two_le_cos (x := θ)
  linarith

private lemma one_add_cos_le_half_sq (θ : ℝ) : 1 + Real.cos θ ≤ (π - θ) ^ 2 / 2 := by
  have h := one_sub_cos_le_half_sq (π - θ)
  rwa [Real.cos_pi_sub, sub_neg_eq_add] at h

private lemma one_sub_cos_ge {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ π) :
    2 * (θ / π) ^ 2 ≤ 1 - Real.cos θ := by
  have hid : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have hc := Real.cos_two_mul (θ / 2)
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at hc
    linarith
  rw [hid]
  have h := sin_half_ge_mul hθ0 hθπ
  have h0 : 0 ≤ θ / π := div_nonneg hθ0 Real.pi_pos.le
  nlinarith

private lemma one_add_cos_ge {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ π) :
    2 * ((π - θ) / π) ^ 2 ≤ 1 + Real.cos θ := by
  have h := one_sub_cos_ge (θ := π - θ) (by linarith) (by linarith)
  rwa [Real.cos_pi_sub, sub_neg_eq_add] at h

private lemma sin_bounds_on_Icc_zero_pi {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ π) :
    2 / π ^ 2 * (θ * (π - θ)) ≤ Real.sin θ ∧ Real.sin θ ≤ 1 / 2 * (θ * (π - θ)) := by
  have hid : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa [show 2 * (θ / 2) = θ by ring] using Real.sin_two_mul (θ / 2)
  have hs_lo : θ / π ≤ Real.sin (θ / 2) := sin_half_ge_mul hθ0 hθπ
  have hc_lo : (π - θ) / π ≤ Real.cos (θ / 2) := cos_half_ge_mul hθ0 hθπ
  have hs_hi : Real.sin (θ / 2) ≤ θ / 2 := by
    simpa using Real.sin_le (by linarith : 0 ≤ θ / 2)
  have hc_hi : Real.cos (θ / 2) ≤ (π - θ) / 2 := by
    have h := Real.sin_le (by linarith : 0 ≤ (π - θ) / 2)
    rw [show (π - θ) / 2 = π / 2 - θ / 2 by ring, Real.sin_pi_div_two_sub] at h
    linarith
  have hs_nn : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hc_nn : 0 ≤ Real.cos (θ / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  rw [hid]
  constructor
  · calc 2 / π ^ 2 * (θ * (π - θ)) = 2 * (θ / π) * ((π - θ) / π) := by ring
      _ ≤ 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
          gcongr
  · calc 2 * Real.sin (θ / 2) * Real.cos (θ / 2) ≤ 2 * (θ / 2) * ((π - θ) / 2) := by gcongr
      _ = 1 / 2 * (θ * (π - θ)) := by ring

private lemma sturm_upper_zero_gap_pos {y y' Q : ℝ → ℝ} {a' M : ℝ}
    (hM : 0 < M)
    (hy : ∀ t ∈ Icc a' (a' + π / M), HasDerivAt y (y' t) t ∧ HasDerivAt y' (-Q t * y t) t)
    (hQ : ∀ t ∈ Icc a' (a' + π / M), M ^ 2 ≤ Q t)
    (hypos : ∀ t ∈ Icc a' (a' + π / M), 0 < y t) : False := by
  let b' : ℝ := a' + π / M
  have ha'b' : a' < b' := by dsimp only [b']; linarith [div_pos Real.pi_pos hM]
  let v : ℝ → ℝ := fun t ↦ Real.sin (M * (t - a'))
  let v' : ℝ → ℝ := fun t ↦ M * Real.cos (M * (t - a'))
  have hv : ∀ t, HasDerivAt v (v' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun τ ↦ M * (τ - a')) M t := by
      simpa using ((hasDerivAt_id t).sub_const a').const_mul M
    simpa [v, v', mul_comm] using h1.sin
  have hv' : ∀ t, HasDerivAt v' (-M ^ 2 * v t) t := fun t ↦ by
    have h1 : HasDerivAt (fun τ ↦ M * (τ - a')) M t := by
      simpa using ((hasDerivAt_id t).sub_const a').const_mul M
    exact ((h1.cos).const_mul M).congr_deriv (by dsimp only [v]; ring)
  let W : ℝ → ℝ := fun t ↦ y' t * v t - y t * v' t
  have hW_deriv : ∀ t ∈ Icc a' b', HasDerivAt W ((M ^ 2 - Q t) * y t * v t) t := fun t ht ↦ by
    have ht1 := (hy t ht).1
    have ht2 := (hy t ht).2
    exact ((ht2.mul (hv t)).sub (ht1.mul (hv' t))).congr_deriv (by ring)
  have hW_anti : AntitoneOn W (Icc a' b') := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a' b')
      (fun t ht ↦ (hW_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hW_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have ht' := interior_subset ht
    rw [(hW_deriv t ht').deriv]
    have hM_le : M ^ 2 - Q t ≤ 0 := by linarith [hQ t ht']
    have hv_nn : 0 ≤ v t := by
      refine Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_
      · exact mul_nonneg hM.le (sub_nonneg.mpr ht'.1)
      · have hle : t - a' ≤ π / M := by linarith [ht'.2]
        calc M * (t - a') ≤ M * (π / M) := mul_le_mul_of_nonneg_left hle hM.le
          _ = π := mul_div_cancel₀ π hM.ne'
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hM_le (hypos t ht').le) hv_nn
  have hWa : W a' = -M * y a' := by
    dsimp only [W, v, v']
    simp [mul_comm]
  have hWb : W b' = M * y b' := by
    dsimp only [W, v, v', b']
    rw [show a' + π / M - a' = π / M by ring, mul_div_cancel₀ π hM.ne',
      Real.sin_pi, Real.cos_pi]
    ring
  have hle : W b' ≤ W a' :=
    hW_anti (left_mem_Icc.mpr ha'b'.le) (right_mem_Icc.mpr ha'b'.le) ha'b'.le
  have hya := hypos a' (left_mem_Icc.mpr ha'b'.le)
  have hyb := hypos b' (right_mem_Icc.mpr ha'b'.le)
  rw [hWa, hWb] at hle
  nlinarith

private lemma sturm_upper_zero_gap {y y' Q : ℝ → ℝ} {a b M : ℝ}
    (hM : 0 < M) (hab : π / M < b - a)
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (y' t) t ∧ HasDerivAt y' (-Q t * y t) t)
    (hQ : ∀ t ∈ Icc a b, M ^ 2 ≤ Q t) :
    ∃ t ∈ Ioo a b, y t = 0 := by
  by_contra hno
  push Not at hno
  let a' : ℝ := (a + (b - π / M)) / 2
  have ha'_gt : a < a' := by dsimp only [a']; linarith
  have hb'_lt : a' + π / M < b := by dsimp only [a']; linarith
  let b' : ℝ := a' + π / M
  have ha'b' : a' < b' := by dsimp only [b']; linarith [div_pos Real.pi_pos hM]
  have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha'_gt.le hb'_lt.le
  have hne : ∀ t ∈ Icc a' b', y t ≠ 0 := fun t ht ↦
    hno t ⟨lt_of_lt_of_le ha'_gt ht.1, lt_of_le_of_lt ht.2 hb'_lt⟩
  have hy_cont : ContinuousOn y (Icc a' b') := fun t ht ↦
    (hy t (hsub ht)).1.continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne (hne a' (left_mem_Icc.mpr ha'b'.le)) with hneg | hpos
  · have hyneg : ∀ t ∈ Icc a' b', y t < 0 := fun t ht ↦ by
      by_contra hge
      push Not at hge
      have hlt : 0 < y t := lt_of_le_of_ne hge (hne t ht).symm
      obtain ⟨c, hc, hce⟩ := intermediate_value_Icc ht.1 (hy_cont.mono (Icc_subset_Icc le_rfl ht.2))
        ⟨hneg.le, hlt.le⟩
      exact hne c ⟨hc.1, hc.2.trans ht.2⟩ hce
    exact sturm_upper_zero_gap_pos hM
      (fun t ht ↦ ⟨(hy t (hsub ht)).1.neg,
        ((hy t (hsub ht)).2.neg).congr_deriv (by dsimp only [Pi.neg_apply]; ring)⟩)
      (fun t ht ↦ hQ t (hsub ht)) (fun t ht ↦ neg_pos.mpr (hyneg t ht))
  · have hypos : ∀ t ∈ Icc a' b', 0 < y t := fun t ht ↦ by
      by_contra hle
      push Not at hle
      have hlt : y t < 0 := lt_of_le_of_ne hle (hne t ht)
      obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' ht.1
        (hy_cont.mono (Icc_subset_Icc le_rfl ht.2)) ⟨hlt.le, hpos.le⟩
      exact hne c ⟨hc.1, hc.2.trans ht.2⟩ hce
    exact sturm_upper_zero_gap_pos hM (fun t ht ↦ hy t (hsub ht))
      (fun t ht ↦ hQ t (hsub ht)) hypos

private lemma sturm_lower_zero_gap_pos {y y' Q : ℝ → ℝ} {a b M : ℝ}
    (hM : 0 < M) (hab : a < b) (hlen : b - a < π / M)
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (y' t) t ∧ HasDerivAt y' (-Q t * y t) t)
    (hQ : ∀ t ∈ Icc a b, Q t < M ^ 2)
    (hya : y a = 0) (hyb : y b = 0) (hypos : ∀ t ∈ Ioo a b, 0 < y t) : False := by
  let v : ℝ → ℝ := fun t ↦ Real.sin (M * (t - a))
  let v' : ℝ → ℝ := fun t ↦ M * Real.cos (M * (t - a))
  have hv : ∀ t, HasDerivAt v (v' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun τ ↦ M * (τ - a)) M t := by
      simpa using ((hasDerivAt_id t).sub_const a).const_mul M
    simpa [v, v', mul_comm] using h1.sin
  have hv' : ∀ t, HasDerivAt v' (-M ^ 2 * v t) t := fun t ↦ by
    have h1 : HasDerivAt (fun τ ↦ M * (τ - a)) M t := by
      simpa using ((hasDerivAt_id t).sub_const a).const_mul M
    exact ((h1.cos).const_mul M).congr_deriv (by dsimp only [v]; ring)
  let W : ℝ → ℝ := fun t ↦ y' t * v t - y t * v' t
  have hW_deriv : ∀ t ∈ Icc a b, HasDerivAt W ((M ^ 2 - Q t) * y t * v t) t := fun t ht ↦ by
    have ht1 := (hy t ht).1
    have ht2 := (hy t ht).2
    exact ((ht2.mul (hv t)).sub (ht1.mul (hv' t))).congr_deriv (by ring)
  have hW_strict : StrictMonoOn W (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b)
      (fun t ht ↦ (hW_deriv t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    have ht_ioo : t ∈ Ioo a b := by simpa [interior_Icc] using ht
    have ht_icc : t ∈ Icc a b := Ioo_subset_Icc_self ht_ioo
    rw [(hW_deriv t ht_icc).deriv]
    have hMQ : 0 < M ^ 2 - Q t := sub_pos.mpr (hQ t ht_icc)
    have hvt : 0 < v t := by
      refine Real.sin_pos_of_pos_of_lt_pi (mul_pos hM (sub_pos.mpr ht_ioo.1)) ?_
      have hsub : t - a < π / M := by linarith [ht_ioo.2, hlen]
      calc M * (t - a) < M * (π / M) := mul_lt_mul_of_pos_left hsub hM
        _ = π := mul_div_cancel₀ π hM.ne'
    exact mul_pos (mul_pos hMQ (hypos t ht_ioo)) hvt
  have hWa : W a = 0 := by
    dsimp only [W, v, v']
    simp [hya]
  have hWb_gt : 0 < W b := hWa ▸ hW_strict (left_mem_Icc.mpr hab.le)
    (right_mem_Icc.mpr hab.le) hab
  have hvb_pos : 0 < v b := by
    refine Real.sin_pos_of_pos_of_lt_pi (mul_pos hM (sub_pos.mpr hab)) ?_
    calc M * (b - a) < M * (π / M) := mul_lt_mul_of_pos_left hlen hM
      _ = π := mul_div_cancel₀ π hM.ne'
  have hy'b_nonpos : y' b ≤ 0 := by
    have hslope := hasDerivAt_iff_tendsto_slope.mp (hy b (right_mem_Icc.mpr hab.le)).1
    have hlim : Tendsto (fun t ↦ (y t - y b) / (t - b)) (𝓝[<] b) (𝓝 (y' b)) :=
      (hslope.mono_left (nhdsWithin_mono b fun _ ht ↦ ne_of_lt ht)).congr
        fun _ ↦ by simp [slope_def_field]
    have hev : ∀ᶠ t in 𝓝[<] b, (y t - y b) / (t - b) ≤ 0 := by
      filter_upwards [Ioo_mem_nhdsLT hab] with t ht
      rw [hyb, sub_zero]
      exact div_nonpos_of_nonneg_of_nonpos (hypos t ht).le (sub_neg.mpr ht.2).le
    exact le_of_tendsto hlim hev
  have hWb_le : W b ≤ 0 := by
    dsimp only [W]
    rw [hyb, zero_mul, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hy'b_nonpos hvb_pos.le
  linarith

private lemma sturm_lower_zero_gap {y y' Q : ℝ → ℝ} {a b M : ℝ}
    (hM : 0 < M) (hab : a < b)
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (y' t) t ∧ HasDerivAt y' (-Q t * y t) t)
    (hQ : ∀ t ∈ Icc a b, Q t < M ^ 2)
    (hya : y a = 0) (hyb : y b = 0) (hyne : ∀ t ∈ Ioo a b, y t ≠ 0) :
    π / M ≤ b - a := by
  by_contra hlen
  push Not at hlen
  let m : ℝ := (a + b) / 2
  have hm_gt : a < m := by dsimp only [m]; linarith
  have hm_lt : m < b := by dsimp only [m]; linarith
  have hm : m ∈ Ioo a b := ⟨hm_gt, hm_lt⟩
  have hy_cont : ContinuousOn y (Ioo a b) := fun t ht ↦
    (hy t (Ioo_subset_Icc_self ht)).1.continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne (hyne m hm) with hneg | hpos
  · have hyneg : ∀ t ∈ Ioo a b, y t < 0 := fun t ht ↦ by
      by_contra hge
      push Not at hge
      have hlt : 0 < y t := lt_of_le_of_ne hge (hyne t ht).symm
      rcases le_total t m with htm | hmt
      · obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' htm
          (hy_cont.mono (Icc_subset_Ioo ht.1 hm_lt)) ⟨hneg.le, hlt.le⟩
        exact hyne c ⟨lt_of_lt_of_le ht.1 hc.1, lt_of_le_of_lt hc.2 hm_lt⟩ hce
      · obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hmt
          (hy_cont.mono (Icc_subset_Ioo hm_gt ht.2)) ⟨hneg.le, hlt.le⟩
        exact hyne c ⟨lt_of_lt_of_le hm_gt hc.1, lt_of_le_of_lt hc.2 ht.2⟩ hce
    exact sturm_lower_zero_gap_pos hM hab hlen
      (fun t ht ↦ ⟨(hy t ht).1.neg,
        ((hy t ht).2.neg).congr_deriv (by dsimp only [Pi.neg_apply]; ring)⟩)
      hQ (by simp [hya]) (by simp [hyb]) (fun t ht ↦ neg_pos.mpr (hyneg t ht))
  · have hypos : ∀ t ∈ Ioo a b, 0 < y t := fun t ht ↦ by
      by_contra hle
      push Not at hle
      have hlt : y t < 0 := lt_of_le_of_ne hle (hyne t ht)
      rcases le_total t m with htm | hmt
      · obtain ⟨c, hc, hce⟩ := intermediate_value_Icc htm
          (hy_cont.mono (Icc_subset_Ioo ht.1 hm_lt)) ⟨hlt.le, hpos.le⟩
        exact hyne c ⟨lt_of_lt_of_le ht.1 hc.1, lt_of_le_of_lt hc.2 hm_lt⟩ hce
      · obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' hmt
          (hy_cont.mono (Icc_subset_Ioo hm_gt ht.2)) ⟨hlt.le, hpos.le⟩
        exact hyne c ⟨lt_of_lt_of_le hm_gt hc.1, lt_of_le_of_lt hc.2 ht.2⟩ hce
    exact sturm_lower_zero_gap_pos hM hab hlen hy hQ hya hyb hypos

private lemma arccos_jacobiZero_mem_Ioo {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ)
    (n : ℕ) (k : Fin n) :
    Real.arccos (jacobiZero γ δ n k) ∈ Ioo 0 π := by
  have hx := jacobiZero_mem_Ioo hγ hδ n k
  exact ⟨Real.arccos_pos.mpr hx.2, Real.arccos_lt_pi.mpr hx.1⟩

private lemma exists_pos_arccos_jacobiZero_interior_margin {γ δ : ℝ} (hγ : -1 < γ)
    (hδ : -1 < δ) :
    ∃ c > 0, ∀ n ≥ 1, ∀ k : Fin n,
      c / (n : ℝ) ≤ Real.arccos (jacobiZero γ δ n k) ∧
        Real.arccos (jacobiZero γ δ n k) ≤ π - c / (n : ℝ) := by
  obtain ⟨c₁, hc₁, hlo1⟩ := exists_pos_one_sub_jacobiLargestZero_ge hγ hδ
  obtain ⟨c₂, hc₂, hlo2⟩ := exists_pos_one_add_jacobiSmallestZero_ge hγ hδ
  let c : ℝ := Real.sqrt (2 * min c₁ c₂)
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  refine ⟨c, hc, fun n hn k ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let θ : ℝ := Real.arccos (jacobiZero γ δ n k)
  have hθ_mem : θ ∈ Ioo 0 π := arccos_jacobiZero_mem_Ioo hγ hδ n k
  have hcos : Real.cos θ = jacobiZero γ δ n k :=
    Real.cos_arccos (jacobiZero_mem_Ioo hγ hδ n k).1.le (jacobiZero_mem_Ioo hγ hδ n k).2.le
  have hmin : c ^ 2 / 2 ≤ min c₁ c₂ := by
    dsimp only [c]
    rw [Real.sq_sqrt (by positivity)]
    linarith
  have hmin_div : (c ^ 2 / 2) / (n : ℝ) ^ 2 ≤ min c₁ c₂ / (n : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right hmin (sq_nonneg _)
  rw [div_div] at hmin_div
  have h1 : c ^ 2 / (2 * (n : ℝ) ^ 2) ≤ θ ^ 2 / 2 := by
    have hgap1 : c₁ / (n : ℝ) ^ 2 ≤ 1 - Real.cos θ := by rw [hcos]; exact hlo1 n hn k
    have hcos_le : 1 - Real.cos θ ≤ θ ^ 2 / 2 := one_sub_cos_le_half_sq θ
    have hle : min c₁ c₂ / (n : ℝ) ^ 2 ≤ c₁ / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    linarith
  have h2 : c ^ 2 / (2 * (n : ℝ) ^ 2) ≤ (π - θ) ^ 2 / 2 := by
    have hgap2 : c₂ / (n : ℝ) ^ 2 ≤ 1 + Real.cos θ := by rw [hcos]; exact hlo2 n hn k
    have hcos_le : 1 + Real.cos θ ≤ (π - θ) ^ 2 / 2 := one_add_cos_le_half_sq θ
    have hle : min c₁ c₂ / (n : ℝ) ^ 2 ≤ c₂ / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    linarith
  have hsq1 : (c / (n : ℝ)) ^ 2 ≤ θ ^ 2 := by
    rw [div_pow, show c ^ 2 / (n : ℝ) ^ 2 = 2 * (c ^ 2 / (2 * (n : ℝ) ^ 2)) by ring]
    linarith
  have hsq2 : (c / (n : ℝ)) ^ 2 ≤ (π - θ) ^ 2 := by
    rw [div_pow, show c ^ 2 / (n : ℝ) ^ 2 = 2 * (c ^ 2 / (2 * (n : ℝ) ^ 2)) by ring]
    linarith
  have hc_le1 : c / (n : ℝ) ≤ θ := by
    nlinarith [hθ_mem.1, div_nonneg hc.le hn_pos.le]
  have hc_le2 : c / (n : ℝ) ≤ π - θ := by
    nlinarith [sub_pos.mpr hθ_mem.2, div_nonneg hc.le hn_pos.le]
  exact ⟨hc_le1, by linarith⟩

private lemma jacPhi_upper_bound {γ δ : ℝ} {c : ℝ} (hc : 0 < c) :
    ∃ M_hi > 0, ∀ n : ℕ, 1 ≤ n → ∀ θ ∈ Icc (c / (n : ℝ)) (π - c / (n : ℝ)),
      JacobiBernstein.jacPhi ((n : ℝ) + (γ + δ + 1) / 2) (1 / 4 - γ ^ 2) (1 / 4 - δ ^ 2) θ <
        (M_hi * (n : ℝ)) ^ 2 := by
  let K_N : ℝ := 1 + (|γ + δ + 1| + 1) / 2
  let M_A : ℝ := |1 / 4 - γ ^ 2| + 1
  let M_B : ℝ := |1 / 4 - δ ^ 2| + 1
  let M_hi : ℝ := Real.sqrt (K_N ^ 2 + (M_A + M_B) * (π / c) ^ 2 / 4 + 1)
  have hKN : 0 < K_N := by dsimp only [K_N]; positivity
  have hMA : 0 < M_A := by dsimp only [M_A]; positivity
  have hMB : 0 < M_B := by dsimp only [M_B]; positivity
  have hMhi : 0 < M_hi := Real.sqrt_pos.mpr (by positivity)
  refine ⟨M_hi, hMhi, fun n hn θ hθ ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hθ0 : 0 ≤ θ := le_trans (by positivity) hθ.1
  have hθπ : θ ≤ π := le_trans hθ.2 (by linarith [div_pos hc hn_pos])
  have hs_lo : c / (π * (n : ℝ)) ≤ Real.sin (θ / 2) := by
    calc c / (π * (n : ℝ)) = (c / (n : ℝ)) / π := by ring
      _ ≤ θ / π := div_le_div_of_nonneg_right hθ.1 Real.pi_pos.le
      _ ≤ Real.sin (θ / 2) := sin_half_ge_mul hθ0 hθπ
  have hc_lo : c / (π * (n : ℝ)) ≤ Real.cos (θ / 2) := by
    calc c / (π * (n : ℝ)) = (c / (n : ℝ)) / π := by ring
      _ ≤ (π - θ) / π := div_le_div_of_nonneg_right (by linarith [hθ.2]) Real.pi_pos.le
      _ ≤ Real.cos (θ / 2) := cos_half_ge_mul hθ0 hθπ
  have hs_pos : 0 < c / (π * (n : ℝ)) := by positivity
  have hc_sq : (c / (π * (n : ℝ))) ^ 2 ≤ Real.cos (θ / 2) ^ 2 := by nlinarith
  have hs_sq : (c / (π * (n : ℝ))) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by nlinarith
  have hN_abs : |(n : ℝ) + (γ + δ + 1) / 2| ≤ K_N * (n : ℝ) := by
    have h1 : |(n : ℝ) + (γ + δ + 1) / 2| ≤ (n : ℝ) + |γ + δ + 1| / 2 := by
      calc |(n : ℝ) + (γ + δ + 1) / 2| ≤ |(n : ℝ)| + |(γ + δ + 1) / 2| := abs_add_le _ _
        _ = (n : ℝ) + |γ + δ + 1| / 2 := by
          rw [abs_of_pos hn_pos, abs_div (γ + δ + 1) 2, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have h2 : |γ + δ + 1| / 2 ≤ (|γ + δ + 1| + 1) / 2 * (n : ℝ) := by
      nlinarith [abs_nonneg (γ + δ + 1)]
    dsimp only [K_N]
    linarith
  have hN_sq : ((n : ℝ) + (γ + δ + 1) / 2) ^ 2 ≤ (K_N * (n : ℝ)) ^ 2 := by
    rw [← sq_abs ((n : ℝ) + (γ + δ + 1) / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hN_abs 2
  have hA_bd : (1 / 4 - γ ^ 2) / (4 * Real.sin (θ / 2) ^ 2) ≤
      M_A * (π / c) ^ 2 / 4 * (n : ℝ) ^ 2 := by
    have hle1 : (1 / 4 - γ ^ 2) / (4 * Real.sin (θ / 2) ^ 2) ≤
        M_A / (4 * (c / (π * (n : ℝ))) ^ 2) := by
      calc (1 / 4 - γ ^ 2) / (4 * Real.sin (θ / 2) ^ 2)
          ≤ |1 / 4 - γ ^ 2| / (4 * Real.sin (θ / 2) ^ 2) :=
            div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ M_A / (4 * Real.sin (θ / 2) ^ 2) :=
            div_le_div_of_nonneg_right (by dsimp only [M_A]; linarith) (by positivity)
        _ ≤ M_A / (4 * (c / (π * (n : ℝ))) ^ 2) :=
            div_le_div_of_nonneg_left hMA.le (by positivity) (by linarith)
    refine hle1.trans_eq ?_
    field_simp [hc.ne', Real.pi_pos.ne', hn_pos.ne']
  have hB_bd : (1 / 4 - δ ^ 2) / (4 * Real.cos (θ / 2) ^ 2) ≤
      M_B * (π / c) ^ 2 / 4 * (n : ℝ) ^ 2 := by
    have hle1 : (1 / 4 - δ ^ 2) / (4 * Real.cos (θ / 2) ^ 2) ≤
        M_B / (4 * (c / (π * (n : ℝ))) ^ 2) := by
      calc (1 / 4 - δ ^ 2) / (4 * Real.cos (θ / 2) ^ 2)
          ≤ |1 / 4 - δ ^ 2| / (4 * Real.cos (θ / 2) ^ 2) :=
            div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ M_B / (4 * Real.cos (θ / 2) ^ 2) :=
            div_le_div_of_nonneg_right (by dsimp only [M_B]; linarith) (by positivity)
        _ ≤ M_B / (4 * (c / (π * (n : ℝ))) ^ 2) :=
            div_le_div_of_nonneg_left hMB.le (by positivity) (by linarith)
    refine hle1.trans_eq ?_
    field_simp [hc.ne', Real.pi_pos.ne', hn_pos.ne']
  have hPhi_eq : JacobiBernstein.jacPhi ((n : ℝ) + (γ + δ + 1) / 2)
        (1 / 4 - γ ^ 2) (1 / 4 - δ ^ 2) θ =
      ((n : ℝ) + (γ + δ + 1) / 2) ^ 2 + (1 / 4 - γ ^ 2) / (4 * Real.sin (θ / 2) ^ 2) +
        (1 / 4 - δ ^ 2) / (4 * Real.cos (θ / 2) ^ 2) := rfl
  rw [hPhi_eq]
  have hMhi_sq : (M_hi * (n : ℝ)) ^ 2 =
      (K_N ^ 2 + (M_A + M_B) * (π / c) ^ 2 / 4 + 1) * (n : ℝ) ^ 2 := by
    rw [mul_pow]
    dsimp only [M_hi]
    rw [Real.sq_sqrt (by positivity)]
  have hpos_n2 : 0 < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
  linarith

private lemma jacPhi_lower_bound {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ) :
    ∃ C₀ > 0, ∀ n : ℕ, 1 ≤ n → ∀ θ ∈ Icc (C₀ / (n : ℝ)) (π - C₀ / (n : ℝ)),
      ((1 / 3 : ℝ) * (n : ℝ)) ^ 2 ≤
        JacobiBernstein.jacPhi ((n : ℝ) + (γ + δ + 1) / 2) (1 / 4 - γ ^ 2) (1 / 4 - δ ^ 2) θ := by
  let M_A : ℝ := |1 / 4 - γ ^ 2| + 1
  let M_B : ℝ := |1 / 4 - δ ^ 2| + 1
  let C₀ : ℝ := 2 * π * Real.sqrt (M_A + M_B) + 1
  have hMA : 0 < M_A := by dsimp only [M_A]; positivity
  have hMB : 0 < M_B := by dsimp only [M_B]; positivity
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  refine ⟨C₀, hC₀, fun n hn θ hθ ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hθ0 : 0 ≤ θ := le_trans (by positivity) hθ.1
  have hθπ : θ ≤ π := le_trans hθ.2 (by linarith [div_pos hC₀ hn_pos])
  have hs_lo : C₀ / (π * (n : ℝ)) ≤ Real.sin (θ / 2) := by
    calc C₀ / (π * (n : ℝ)) = (C₀ / (n : ℝ)) / π := by ring
      _ ≤ θ / π := div_le_div_of_nonneg_right hθ.1 Real.pi_pos.le
      _ ≤ Real.sin (θ / 2) := sin_half_ge_mul hθ0 hθπ
  have hc_lo : C₀ / (π * (n : ℝ)) ≤ Real.cos (θ / 2) := by
    calc C₀ / (π * (n : ℝ)) = (C₀ / (n : ℝ)) / π := by ring
      _ ≤ (π - θ) / π := div_le_div_of_nonneg_right (by linarith [hθ.2]) Real.pi_pos.le
      _ ≤ Real.cos (θ / 2) := cos_half_ge_mul hθ0 hθπ
  have hs_pos : 0 < C₀ / (π * (n : ℝ)) := by positivity
  have hs_sq : (C₀ / (π * (n : ℝ))) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by nlinarith
  have hc_sq : (C₀ / (π * (n : ℝ))) ^ 2 ≤ Real.cos (θ / 2) ^ 2 := by nlinarith
  have hC₀_sq : 16 * π ^ 2 * (M_A + M_B) ≤ 4 * C₀ ^ 2 := by
    have h1 : 2 * π * Real.sqrt (M_A + M_B) ≤ C₀ := by dsimp only [C₀]; linarith
    have h2 : (2 * π * Real.sqrt (M_A + M_B)) ^ 2 ≤ C₀ ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at h2
    linarith
  have hA_lo : -((M_A * π ^ 2) / (4 * C₀ ^ 2) * (n : ℝ) ^ 2) ≤
      (1 / 4 - γ ^ 2) / (4 * Real.sin (θ / 2) ^ 2) := by
    have h1 : |1 / 4 - γ ^ 2| / (4 * Real.sin (θ / 2) ^ 2) ≤
        M_A / (4 * (C₀ / (π * (n : ℝ))) ^ 2) := by
      calc |1 / 4 - γ ^ 2| / (4 * Real.sin (θ / 2) ^ 2)
          ≤ M_A / (4 * Real.sin (θ / 2) ^ 2) :=
            div_le_div_of_nonneg_right (by dsimp only [M_A]; linarith) (by positivity)
        _ ≤ M_A / (4 * (C₀ / (π * (n : ℝ))) ^ 2) :=
            div_le_div_of_nonneg_left hMA.le (by positivity) (by linarith)
    have h2 : -(M_A / (4 * (C₀ / (π * (n : ℝ))) ^ 2)) ≤
        (1 / 4 - γ ^ 2) / (4 * Real.sin (θ / 2) ^ 2) := by
      calc -(M_A / (4 * (C₀ / (π * (n : ℝ))) ^ 2))
          ≤ -(|1 / 4 - γ ^ 2| / (4 * Real.sin (θ / 2) ^ 2)) := neg_le_neg h1
        _ = (-|1 / 4 - γ ^ 2|) / (4 * Real.sin (θ / 2) ^ 2) := (neg_div _ _).symm
        _ ≤ (1 / 4 - γ ^ 2) / (4 * Real.sin (θ / 2) ^ 2) :=
            div_le_div_of_nonneg_right (neg_abs_le _) (by positivity)
    have h3 : -(M_A / (4 * (C₀ / (π * (n : ℝ))) ^ 2)) =
        -((M_A * π ^ 2) / (4 * C₀ ^ 2) * (n : ℝ) ^ 2) := by
      field_simp [hC₀.ne', Real.pi_pos.ne', hn_pos.ne']
    linarith
  have hB_lo : -((M_B * π ^ 2) / (4 * C₀ ^ 2) * (n : ℝ) ^ 2) ≤
      (1 / 4 - δ ^ 2) / (4 * Real.cos (θ / 2) ^ 2) := by
    have h1 : |1 / 4 - δ ^ 2| / (4 * Real.cos (θ / 2) ^ 2) ≤
        M_B / (4 * (C₀ / (π * (n : ℝ))) ^ 2) := by
      calc |1 / 4 - δ ^ 2| / (4 * Real.cos (θ / 2) ^ 2)
          ≤ M_B / (4 * Real.cos (θ / 2) ^ 2) :=
            div_le_div_of_nonneg_right (by dsimp only [M_B]; linarith) (by positivity)
        _ ≤ M_B / (4 * (C₀ / (π * (n : ℝ))) ^ 2) :=
            div_le_div_of_nonneg_left hMB.le (by positivity) (by linarith)
    have h2 : -(M_B / (4 * (C₀ / (π * (n : ℝ))) ^ 2)) ≤
        (1 / 4 - δ ^ 2) / (4 * Real.cos (θ / 2) ^ 2) := by
      calc -(M_B / (4 * (C₀ / (π * (n : ℝ))) ^ 2))
          ≤ -(|1 / 4 - δ ^ 2| / (4 * Real.cos (θ / 2) ^ 2)) := neg_le_neg h1
        _ = (-|1 / 4 - δ ^ 2|) / (4 * Real.cos (θ / 2) ^ 2) := (neg_div _ _).symm
        _ ≤ (1 / 4 - δ ^ 2) / (4 * Real.cos (θ / 2) ^ 2) :=
            div_le_div_of_nonneg_right (neg_abs_le _) (by positivity)
    have h3 : -(M_B / (4 * (C₀ / (π * (n : ℝ))) ^ 2)) =
        -((M_B * π ^ 2) / (4 * C₀ ^ 2) * (n : ℝ) ^ 2) := by
      field_simp [hC₀.ne', Real.pi_pos.ne', hn_pos.ne']
    linarith
  have hAB_sum : (M_A + M_B) * π ^ 2 / (4 * C₀ ^ 2) ≤ 1 / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hN_lo : (1 / 2 : ℝ) * (n : ℝ) ≤ (n : ℝ) + (γ + δ + 1) / 2 := by linarith
  have hN_sq : (1 / 4 : ℝ) * (n : ℝ) ^ 2 ≤ ((n : ℝ) + (γ + δ + 1) / 2) ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hN_lo 2
    linarith
  have hPhi_eq : JacobiBernstein.jacPhi ((n : ℝ) + (γ + δ + 1) / 2)
        (1 / 4 - γ ^ 2) (1 / 4 - δ ^ 2) θ =
      ((n : ℝ) + (γ + δ + 1) / 2) ^ 2 + (1 / 4 - γ ^ 2) / (4 * Real.sin (θ / 2) ^ 2) +
        (1 / 4 - δ ^ 2) / (4 * Real.cos (θ / 2) ^ 2) := rfl
  rw [hPhi_eq]
  have hAB_mul : ((M_A * π ^ 2) / (4 * C₀ ^ 2) + (M_B * π ^ 2) / (4 * C₀ ^ 2)) * (n : ℝ) ^ 2 ≤
      (1 / 16 : ℝ) * (n : ℝ) ^ 2 := by
    have heq : (M_A * π ^ 2) / (4 * C₀ ^ 2) + (M_B * π ^ 2) / (4 * C₀ ^ 2) =
        (M_A + M_B) * π ^ 2 / (4 * C₀ ^ 2) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hAB_sum (sq_nonneg _)
  nlinarith

private lemma jacU_eq_zero_iff_jacobiPoly_eq_zero {γ δ : ℝ} {n : ℕ} {θ : ℝ}
    (hθ : θ ∈ Ioo 0 π) :
    JacobiBernstein.jacU γ δ n θ = 0 ↔ (jacobiPoly ℝ γ δ n).eval (Real.cos θ) = 0 := by
  have hs : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (half_pos hθ.1)
    (by linarith [hθ.2, Real.pi_pos])
  have hc : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
  have hw_pos : 0 < Real.sin (θ / 2) ^ (γ + 1 / 2) * Real.cos (θ / 2) ^ (δ + 1 / 2) :=
    mul_pos (Real.rpow_pos_of_pos hs _) (Real.rpow_pos_of_pos hc _)
  have hU_eq : JacobiBernstein.jacU γ δ n θ =
      Real.sin (θ / 2) ^ (γ + 1 / 2) * Real.cos (θ / 2) ^ (δ + 1 / 2) *
        (jacobiPoly ℝ γ δ n).eval (Real.cos θ) := rfl
  rw [hU_eq]
  exact mul_eq_zero_iff_left hw_pos.ne'

private lemma jacobiPoly_eval_cos_ne_zero_between {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ)
    (n : ℕ) (k : Fin n) (hk : k.val + 1 < n) {θ : ℝ}
    (hθ1 : Real.arccos (jacobiZero γ δ n ⟨k.val + 1, hk⟩) < θ)
    (hθ2 : θ < Real.arccos (jacobiZero γ δ n k)) :
    (jacobiPoly ℝ γ δ n).eval (Real.cos θ) ≠ 0 := by
  intro h0
  have hθ_mem : θ ∈ Ioo 0 π := by
    have hm1 := arccos_jacobiZero_mem_Ioo hγ hδ n ⟨k.val + 1, hk⟩
    have hm2 := arccos_jacobiZero_mem_Ioo hγ hδ n k
    exact ⟨lt_trans hm1.1 hθ1, lt_trans hθ2 hm2.2⟩
  have hcos_lt : jacobiZero γ δ n k < Real.cos θ := by
    have hk_mem := jacobiZero_mem_Ioo hγ hδ n k
    rw [← Real.cos_arccos hk_mem.1.le hk_mem.2.le]
    exact Real.strictAntiOn_cos ⟨hθ_mem.1.le, hθ_mem.2.le⟩
      ⟨(arccos_jacobiZero_mem_Ioo hγ hδ n k).1.le, (arccos_jacobiZero_mem_Ioo hγ hδ n k).2.le⟩ hθ2
  have hcos_gt : Real.cos θ < jacobiZero γ δ n ⟨k.val + 1, hk⟩ := by
    have hk1_mem := jacobiZero_mem_Ioo hγ hδ n ⟨k.val + 1, hk⟩
    rw [← Real.cos_arccos hk1_mem.1.le hk1_mem.2.le]
    exact Real.strictAntiOn_cos
      ⟨(arccos_jacobiZero_mem_Ioo hγ hδ n ⟨k.val + 1, hk⟩).1.le,
        (arccos_jacobiZero_mem_Ioo hγ hδ n ⟨k.val + 1, hk⟩).2.le⟩
      ⟨hθ_mem.1.le, hθ_mem.2.le⟩ hθ1
  have hmem_roots : Real.cos θ ∈ (jacobiPoly ℝ γ δ n).roots :=
    (mem_roots (jacobiPoly_ne_zero_of_gt_neg_one hγ δ n)).mpr h0
  obtain ⟨j, hj⟩ := (mem_roots_jacobiPoly_iff_exists_jacobiZero hγ hδ).mp hmem_roots
  rw [← hj] at hcos_lt hcos_gt
  have hj1 : k.val < j.val := by
    by_contra hle
    push Not at hle
    have := (strictMono_jacobiZero hγ hδ n).monotone (show j ≤ k from hle)
    linarith
  have hj2 : j.val < k.val + 1 := by
    by_contra hle
    push Not at hle
    have := (strictMono_jacobiZero hγ hδ n).monotone (show (⟨k.val + 1, hk⟩ : Fin n) ≤ j from hle)
    linarith
  omega

/-- Uniform angular zero-spacing and boundary-gap bounds in `θ = arccos x` for `-1 < γ`,
`-1 < δ`:
1. Every zero angle satisfies `c / n ≤ arccos (x_{n, k}) ≤ π - c / n`.
2. The extreme zero angles satisfy `arccos (x_{n, n-1}) ≤ C / n` and
   `π - arccos (x_{n, 0}) ≤ C / n`.
3. Every consecutive angular gap satisfies
   `c / n ≤ arccos (x_{n, k}) - arccos (x_{n, k+1}) ≤ C / n`. -/
theorem exists_pos_arccos_jacobiZero_bounds {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ) :
    ∃ c > 0, ∃ C > 0, ∀ n ≥ 1,
      (∀ k : Fin n,
        c / (n : ℝ) ≤ Real.arccos (jacobiZero γ δ n k) ∧
          Real.arccos (jacobiZero γ δ n k) ≤ π - c / (n : ℝ)) ∧
      Real.arccos (jacobiLargestZero γ δ n) ≤ C / (n : ℝ) ∧
      π - Real.arccos (jacobiSmallestZero γ δ n) ≤ C / (n : ℝ) ∧
      (∀ (k : Fin n) (hk : k.val + 1 < n),
        c / (n : ℝ) ≤
          Real.arccos (jacobiZero γ δ n k) - Real.arccos (jacobiZero γ δ n ⟨k.val + 1, hk⟩) ∧
        Real.arccos (jacobiZero γ δ n k) - Real.arccos (jacobiZero γ δ n ⟨k.val + 1, hk⟩) ≤
          C / (n : ℝ)) := by
  obtain ⟨c_m, hc_m, hmargin⟩ := exists_pos_arccos_jacobiZero_interior_margin hγ hδ
  obtain ⟨M_hi, hM_hi, hPhi_hi⟩ := jacPhi_upper_bound (γ := γ) (δ := δ) hc_m
  obtain ⟨C₀, hC₀, hPhi_lo⟩ := jacPhi_lower_bound hγ hδ
  let c_gap : ℝ := min c_m (π / M_hi)
  have hc_gap : 0 < c_gap := lt_min hc_m (div_pos Real.pi_pos hM_hi)
  let N₀ : ℕ := max (Nat.ceil (4 * C₀ / π) + 1) 13
  let C_asym : ℝ := 2 * C₀ + 4 * π
  have hC_asym : 0 < C_asym := by positivity
  let C : ℝ := max C_asym (π * (N₀ : ℝ))
  have hC : 0 < C := lt_of_lt_of_le hC_asym (le_max_left _ _)
  refine ⟨c_gap, hc_gap, C, hC, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmarg : ∀ k : Fin n,
      c_gap / (n : ℝ) ≤ Real.arccos (jacobiZero γ δ n k) ∧
        Real.arccos (jacobiZero γ δ n k) ≤ π - c_gap / (n : ℝ) := fun k ↦ by
    have hcm := hmargin n hn k
    have hdiv : c_gap / (n : ℝ) ≤ c_m / (n : ℝ) :=
      div_le_div_of_nonneg_right (min_le_left _ _) hn_pos.le
    exact ⟨hdiv.trans hcm.1, hcm.2.trans (by linarith)⟩
  have hgap_lo : ∀ (k : Fin n) (hk : k.val + 1 < n),
      c_gap / (n : ℝ) ≤
        Real.arccos (jacobiZero γ δ n k) - Real.arccos (jacobiZero γ δ n ⟨k.val + 1, hk⟩) := by
    intro k hk
    let θ₁ : ℝ := Real.arccos (jacobiZero γ δ n ⟨k.val + 1, hk⟩)
    let θ₂ : ℝ := Real.arccos (jacobiZero γ δ n k)
    have hθ₁_mem : θ₁ ∈ Icc (c_m / (n : ℝ)) (π - c_m / (n : ℝ)) := hmargin n hn ⟨k.val + 1, hk⟩
    have hθ₂_mem : θ₂ ∈ Icc (c_m / (n : ℝ)) (π - c_m / (n : ℝ)) := hmargin n hn k
    have hθ₁₂ : θ₁ < θ₂ :=
      Real.strictAntiOn_arccos
        (Ioo_subset_Icc_self (jacobiZero_mem_Ioo hγ hδ n k))
        (Ioo_subset_Icc_self (jacobiZero_mem_Ioo hγ hδ n ⟨k.val + 1, hk⟩))
        (strictMono_jacobiZero hγ hδ n (by change k.val < k.val + 1; omega))
    have hsub_icc : Icc θ₁ θ₂ ⊆ Ioo 0 π := fun t ht ↦ by
      have hm1 := arccos_jacobiZero_mem_Ioo hγ hδ n ⟨k.val + 1, hk⟩
      have hm2 := arccos_jacobiZero_mem_Ioo hγ hδ n k
      exact ⟨lt_of_lt_of_le hm1.1 ht.1, lt_of_le_of_lt ht.2 hm2.2⟩
    have hsub_marg : Icc θ₁ θ₂ ⊆ Icc (c_m / (n : ℝ)) (π - c_m / (n : ℝ)) :=
      Icc_subset_Icc hθ₁_mem.1 hθ₂_mem.2
    have hode : ∀ t ∈ Icc θ₁ θ₂,
        HasDerivAt (JacobiBernstein.jacU γ δ n) (JacobiBernstein.jacUDeriv γ δ n t) t ∧
          HasDerivAt (JacobiBernstein.jacUDeriv γ δ n)
            (-JacobiBernstein.jacPhi ((n : ℝ) + (γ + δ + 1) / 2)
              (1 / 4 - γ ^ 2) (1 / 4 - δ ^ 2) t * JacobiBernstein.jacU γ δ n t) t :=
      fun t ht ↦ JacobiBernstein.hasDerivAt_jacU_and_ode γ δ n (hsub_icc ht)
    have hu_lo := sturm_lower_zero_gap (M := M_hi * (n : ℝ)) (by positivity) hθ₁₂ hode
      (fun t ht ↦ hPhi_hi n hn t (hsub_marg ht))
      ((jacU_eq_zero_iff_jacobiPoly_eq_zero (hsub_icc (left_mem_Icc.mpr hθ₁₂.le))).mpr (by
        have hz := jacobiZero_mem_Ioo hγ hδ n ⟨k.val + 1, hk⟩
        rw [Real.cos_arccos hz.1.le hz.2.le]
        exact eval_jacobiZero hγ hδ n ⟨k.val + 1, hk⟩))
      ((jacU_eq_zero_iff_jacobiPoly_eq_zero (hsub_icc (right_mem_Icc.mpr hθ₁₂.le))).mpr (by
        have hz := jacobiZero_mem_Ioo hγ hδ n k
        rw [Real.cos_arccos hz.1.le hz.2.le]
        exact eval_jacobiZero hγ hδ n k))
      (fun t ht h0 ↦
        jacobiPoly_eval_cos_ne_zero_between hγ hδ n k hk ht.1 ht.2
          ((jacU_eq_zero_iff_jacobiPoly_eq_zero (hsub_icc (Ioo_subset_Icc_self ht))).mp h0))
    have hdiv_le : c_gap / (n : ℝ) ≤ π / (M_hi * (n : ℝ)) := by
      rw [show π / (M_hi * (n : ℝ)) = (π / M_hi) / (n : ℝ) by ring]
      exact div_le_div_of_nonneg_right (min_le_right _ _) hn_pos.le
    exact hdiv_le.trans hu_lo
  have htriv : ∀ θ ∈ Ioo 0 π, θ ≤ π * (N₀ : ℝ) / (n : ℝ) ∨ N₀ ≤ n := by
    intro θ hθ
    by_cases hlt : n < N₀
    · left
      have h1 : (1 : ℝ) ≤ (N₀ : ℝ) / (n : ℝ) := by
        rw [one_le_div hn_pos]
        exact_mod_cast hlt.le
      calc θ ≤ π := hθ.2.le
        _ = π * 1 := (mul_one _).symm
        _ ≤ π * ((N₀ : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
        _ = π * (N₀ : ℝ) / (n : ℝ) := by ring
    · exact Or.inr (by omega)
  have hlarge : ∀ θ₁ θ₂, θ₁ ∈ Icc 0 π → θ₂ ∈ Icc 0 π → θ₁ < θ₂ →
      N₀ ≤ n → (∀ t ∈ Ioo θ₁ θ₂, (jacobiPoly ℝ γ δ n).eval (Real.cos t) ≠ 0) →
      θ₂ - θ₁ ≤ C_asym / (n : ℝ) := by
    intro θ₁ θ₂ hθ₁ hθ₂ hlt hnN hno
    by_contra hbig
    push Not at hbig
    have hC₀_lt : 4 * C₀ / π < (n : ℝ) := by
      have hceil : Nat.ceil (4 * C₀ / π) < n := by omega
      exact (Nat.le_ceil (4 * C₀ / π)).trans_lt (by exact_mod_cast hceil)
    have hC₀_div : C₀ / (n : ℝ) < π / 4 := by
      rw [div_lt_iff₀ hn_pos]
      have := (div_lt_iff₀ Real.pi_pos).mp hC₀_lt
      linarith
    let u : ℝ := max θ₁ (C₀ / (n : ℝ))
    let w : ℝ := min θ₂ (π - C₀ / (n : ℝ))
    have hu_sub : u - θ₁ ≤ C₀ / (n : ℝ) := by
      dsimp only [u]
      rcases le_total θ₁ (C₀ / (n : ℝ)) with h | h
      · rw [max_eq_right h]; linarith [hθ₁.1]
      · rw [max_eq_left h, sub_self]; positivity
    have hw_sub : θ₂ - w ≤ C₀ / (n : ℝ) := by
      dsimp only [w]
      rcases le_total θ₂ (π - C₀ / (n : ℝ)) with h | h
      · rw [min_eq_left h, sub_self]; positivity
      · rw [min_eq_right h]; linarith [hθ₂.2]
    have hwu_gt : π / ((1 / 3 : ℝ) * (n : ℝ)) < w - u := by
      have h1 : 3 * π / (n : ℝ) < 4 * π / (n : ℝ) :=
        div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hn_pos
      have h2 : 4 * π / (n : ℝ) < (θ₂ - θ₁) - 2 * (C₀ / (n : ℝ)) := by
        dsimp only [C_asym] at hbig
        linarith [show (2 * C₀ + 4 * π) / (n : ℝ) = 2 * (C₀ / (n : ℝ)) + 4 * π / (n : ℝ) by ring]
      have h3 : (θ₂ - θ₁) - 2 * (C₀ / (n : ℝ)) ≤ w - u := by linarith
      rw [show π / ((1 / 3 : ℝ) * (n : ℝ)) = 3 * π / (n : ℝ) by ring]
      linarith
    have huw_sub : Icc u w ⊆ Icc (C₀ / (n : ℝ)) (π - C₀ / (n : ℝ)) :=
      Icc_subset_Icc (le_max_right _ _) (min_le_right _ _)
    have huw_ioo : Icc u w ⊆ Ioo 0 π := fun t ht ↦ by
      have hmem := huw_sub ht
      exact ⟨lt_of_lt_of_le (by positivity) hmem.1,
        lt_of_le_of_lt hmem.2 (by linarith [div_pos hC₀ hn_pos])⟩
    have hode : ∀ t ∈ Icc u w,
        HasDerivAt (JacobiBernstein.jacU γ δ n) (JacobiBernstein.jacUDeriv γ δ n t) t ∧
          HasDerivAt (JacobiBernstein.jacUDeriv γ δ n)
            (-JacobiBernstein.jacPhi ((n : ℝ) + (γ + δ + 1) / 2)
              (1 / 4 - γ ^ 2) (1 / 4 - δ ^ 2) t * JacobiBernstein.jacU γ δ n t) t :=
      fun t ht ↦ JacobiBernstein.hasDerivAt_jacU_and_ode γ δ n (huw_ioo ht)
    obtain ⟨t₀, ht₀_mem, ht₀_zero⟩ := sturm_upper_zero_gap (M := (1 / 3 : ℝ) * (n : ℝ))
      (by positivity) hwu_gt hode (fun t ht ↦ hPhi_lo n hn t (huw_sub ht))
    have ht₀_ioo : t₀ ∈ Ioo θ₁ θ₂ :=
      ⟨lt_of_le_of_lt (le_max_left _ _) ht₀_mem.1, lt_of_lt_of_le ht₀_mem.2 (min_le_left _ _)⟩
    exact hno t₀ ht₀_ioo
      ((jacU_eq_zero_iff_jacobiPoly_eq_zero (huw_ioo (Ioo_subset_Icc_self ht₀_mem))).mp ht₀_zero)
  refine ⟨hmarg, ?_, ?_, fun k hk ↦ ⟨hgap_lo k hk, ?_⟩⟩
  · let kL : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
    have hL_eq : jacobiLargestZero γ δ n = jacobiZero γ δ n kL := by
      simp [jacobiLargestZero_def, show 0 < n by omega, kL]
    rw [hL_eq]
    have hmem := arccos_jacobiZero_mem_Ioo hγ hδ n kL
    rcases htriv (Real.arccos (jacobiZero γ δ n kL)) hmem with hsmall | hnN
    · exact hsmall.trans (div_le_div_of_nonneg_right (le_max_right _ _) hn_pos.le)
    · have hno : ∀ t ∈ Ioo (0 : ℝ) (Real.arccos (jacobiZero γ δ n kL)),
          (jacobiPoly ℝ γ δ n).eval (Real.cos t) ≠ 0 := by
        intro t ht h0
        have ht_ioo : t ∈ Ioo 0 π := ⟨ht.1, ht.2.trans hmem.2⟩
        have hcos_gt : jacobiZero γ δ n kL < Real.cos t := by
          have hz := jacobiZero_mem_Ioo hγ hδ n kL
          rw [← Real.cos_arccos hz.1.le hz.2.le]
          exact Real.strictAntiOn_cos ⟨ht_ioo.1.le, ht_ioo.2.le⟩ ⟨hmem.1.le, hmem.2.le⟩ ht.2
        have hmr : Real.cos t ∈ (jacobiPoly ℝ γ δ n).roots :=
          (mem_roots (jacobiPoly_ne_zero_of_gt_neg_one hγ δ n)).mpr h0
        obtain ⟨j, hj⟩ := (mem_roots_jacobiPoly_iff_exists_jacobiZero hγ hδ).mp hmr
        have hle := (strictMono_jacobiZero hγ hδ n).monotone (show j ≤ kL from by
          change j.val ≤ n - 1; omega)
        linarith
      have hbd := hlarge 0 (Real.arccos (jacobiZero γ δ n kL)) ⟨le_rfl, Real.pi_pos.le⟩
        (Ioo_subset_Icc_self hmem) hmem.1 hnN hno
      rw [sub_zero] at hbd
      exact hbd.trans (div_le_div_of_nonneg_right (le_max_left _ _) hn_pos.le)
  · let kS : Fin n := ⟨0, hn⟩
    have hS_eq : jacobiSmallestZero γ δ n = jacobiZero γ δ n kS := by
      simp [jacobiSmallestZero_def, show 0 < n by omega, kS]
    rw [hS_eq]
    have hmem := arccos_jacobiZero_mem_Ioo hγ hδ n kS
    have hsub_pos : π - Real.arccos (jacobiZero γ δ n kS) ∈ Ioo 0 π :=
      ⟨sub_pos.mpr hmem.2, by linarith [hmem.1]⟩
    rcases htriv (π - Real.arccos (jacobiZero γ δ n kS)) hsub_pos with hsmall | hnN
    · exact hsmall.trans (div_le_div_of_nonneg_right (le_max_right _ _) hn_pos.le)
    · have hno : ∀ t ∈ Ioo (Real.arccos (jacobiZero γ δ n kS)) π,
          (jacobiPoly ℝ γ δ n).eval (Real.cos t) ≠ 0 := by
        intro t ht h0
        have ht_ioo : t ∈ Ioo 0 π := ⟨hmem.1.trans ht.1, ht.2⟩
        have hcos_lt : Real.cos t < jacobiZero γ δ n kS := by
          have hz := jacobiZero_mem_Ioo hγ hδ n kS
          rw [← Real.cos_arccos hz.1.le hz.2.le]
          exact Real.strictAntiOn_cos ⟨hmem.1.le, hmem.2.le⟩ ⟨ht_ioo.1.le, ht_ioo.2.le⟩ ht.1
        have hmr : Real.cos t ∈ (jacobiPoly ℝ γ δ n).roots :=
          (mem_roots (jacobiPoly_ne_zero_of_gt_neg_one hγ δ n)).mpr h0
        obtain ⟨j, hj⟩ := (mem_roots_jacobiPoly_iff_exists_jacobiZero hγ hδ).mp hmr
        have hle := (strictMono_jacobiZero hγ hδ n).monotone (show kS ≤ j from by
          change 0 ≤ j.val; omega)
        linarith
      have hbd := hlarge (Real.arccos (jacobiZero γ δ n kS)) π (Ioo_subset_Icc_self hmem)
        ⟨Real.pi_pos.le, le_rfl⟩ hmem.2 hnN hno
      exact hbd.trans (div_le_div_of_nonneg_right (le_max_left _ _) hn_pos.le)
  · have hm1 := arccos_jacobiZero_mem_Ioo hγ hδ n ⟨k.val + 1, hk⟩
    have hm2 := arccos_jacobiZero_mem_Ioo hγ hδ n k
    have hθ₁₂ : Real.arccos (jacobiZero γ δ n ⟨k.val + 1, hk⟩) <
        Real.arccos (jacobiZero γ δ n k) :=
      Real.strictAntiOn_arccos
        (Ioo_subset_Icc_self (jacobiZero_mem_Ioo hγ hδ n k))
        (Ioo_subset_Icc_self (jacobiZero_mem_Ioo hγ hδ n ⟨k.val + 1, hk⟩))
        (strictMono_jacobiZero hγ hδ n (by change k.val < k.val + 1; omega))
    have hdiff_mem : Real.arccos (jacobiZero γ δ n k) -
        Real.arccos (jacobiZero γ δ n ⟨k.val + 1, hk⟩) ∈ Ioo 0 π :=
      ⟨sub_pos.mpr hθ₁₂, by linarith [hm1.1, hm2.2]⟩
    rcases htriv _ hdiff_mem with hsmall | hnN
    · exact hsmall.trans (div_le_div_of_nonneg_right (le_max_right _ _) hn_pos.le)
    · have hbd := hlarge (Real.arccos (jacobiZero γ δ n ⟨k.val + 1, hk⟩))
        (Real.arccos (jacobiZero γ δ n k)) (Ioo_subset_Icc_self hm1) (Ioo_subset_Icc_self hm2)
        hθ₁₂ hnN (fun t ht ↦ jacobiPoly_eval_cos_ne_zero_between hγ hδ n k hk ht.1 ht.2)
      exact hbd.trans (div_le_div_of_nonneg_right (le_max_left _ _) hn_pos.le)

end SturmComparisonAndThetaGaps

section AlgebraicZeroAndFactorBounds

/-- Two-sided `Θ(n⁻²)` bounds for `1 - jacobiLargestZero γ δ n` (`-1 < γ`, `-1 < δ`, `n ≥ 1`).
-/
theorem exists_pos_one_sub_jacobiLargestZero_bounds {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ) :
    ∃ c > 0, ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      c / (n : ℝ) ^ 2 ≤ 1 - jacobiLargestZero γ δ n ∧
        1 - jacobiLargestZero γ δ n ≤ C / (n : ℝ) ^ 2 := by
  obtain ⟨c₁, hc₁, hlo⟩ := exists_pos_one_sub_jacobiLargestZero_ge hγ hδ
  obtain ⟨_, _, Cθ, hCθ, hθ_bd⟩ := exists_pos_arccos_jacobiZero_bounds hγ hδ
  refine ⟨c₁, hc₁, Cθ ^ 2 / 2, by positivity, fun n hn ↦ ?_⟩
  let kL : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  have hL : jacobiLargestZero γ δ n = jacobiZero γ δ n kL := by
    simp [jacobiLargestZero_def, show 0 < n by omega, kL]
  refine ⟨?_, ?_⟩
  · rw [hL]; exact hlo n hn kL
  · have hmem := jacobiZero_mem_Ioo hγ hδ n kL
    have hcos : Real.cos (Real.arccos (jacobiLargestZero γ δ n)) = jacobiLargestZero γ δ n := by
      rw [hL]; exact Real.cos_arccos hmem.1.le hmem.2.le
    have hle1 : 1 - jacobiLargestZero γ δ n ≤
        (Real.arccos (jacobiLargestZero γ δ n)) ^ 2 / 2 := by
      conv_lhs => rw [← hcos]
      exact one_sub_cos_le_half_sq _
    have hle2 : Real.arccos (jacobiLargestZero γ δ n) ≤ Cθ / (n : ℝ) := (hθ_bd n hn).2.1
    have hnn : 0 ≤ Real.arccos (jacobiLargestZero γ δ n) := Real.arccos_nonneg _
    have hsq : (Real.arccos (jacobiLargestZero γ δ n)) ^ 2 ≤ (Cθ / (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hnn hle2 2
    rw [div_pow] at hsq
    calc 1 - jacobiLargestZero γ δ n
        ≤ (Real.arccos (jacobiLargestZero γ δ n)) ^ 2 / 2 := hle1
      _ ≤ (Cθ ^ 2 / (n : ℝ) ^ 2) / 2 := by linarith
      _ = (Cθ ^ 2 / 2) / (n : ℝ) ^ 2 := by ring

/-- Two-sided `Θ(n⁻²)` bounds for `1 + jacobiSmallestZero γ δ n` (`-1 < γ`, `-1 < δ`, `n ≥ 1`).
-/
theorem exists_pos_one_add_jacobiSmallestZero_bounds {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ) :
    ∃ c > 0, ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      c / (n : ℝ) ^ 2 ≤ 1 + jacobiSmallestZero γ δ n ∧
        1 + jacobiSmallestZero γ δ n ≤ C / (n : ℝ) ^ 2 := by
  obtain ⟨c, hc, C, hC, hbd⟩ := exists_pos_one_sub_jacobiLargestZero_bounds hδ hγ
  refine ⟨c, hc, C, hC, fun n hn ↦ ?_⟩
  rw [one_add_jacobiSmallestZero_eq_one_sub_jacobiLargestZero hγ hδ n]
  exact hbd n hn

private lemma exists_pos_arccos_jacobiZero_equiv {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ) :
    ∃ K ≥ (1 : ℝ), ∀ n ≥ 1, ∀ (k : Fin n) (hk : k.val + 1 < n),
      ∀ t ∈ Icc (jacobiZero γ δ n k) (jacobiZero γ δ n ⟨k.val + 1, hk⟩),
        K⁻¹ * Real.arccos t ≤ Real.arccos (jacobiZero γ δ n ⟨k.val + 1, hk⟩) ∧
        Real.arccos (jacobiZero γ δ n k) ≤ K * Real.arccos t ∧
        K⁻¹ * (π - Real.arccos t) ≤ π - Real.arccos (jacobiZero γ δ n k) ∧
        π - Real.arccos (jacobiZero γ δ n ⟨k.val + 1, hk⟩) ≤ K * (π - Real.arccos t) := by
  obtain ⟨c, hc, C, hC, hbd⟩ := exists_pos_arccos_jacobiZero_bounds hγ hδ
  let K : ℝ := 1 + C / c
  have hK1 : 1 ≤ K := by dsimp only [K]; linarith [div_pos hC hc]
  have hKpos : 0 < K := by linarith
  refine ⟨K, hK1, fun n hn k hk t ht ↦ ?_⟩
  let θ₁ : ℝ := Real.arccos (jacobiZero γ δ n ⟨k.val + 1, hk⟩)
  let θ₂ : ℝ := Real.arccos (jacobiZero γ δ n k)
  let θ : ℝ := Real.arccos t
  have hk_mem := jacobiZero_mem_Ioo hγ hδ n k
  have hk1_mem := jacobiZero_mem_Ioo hγ hδ n ⟨k.val + 1, hk⟩
  have hθ₁_le : θ₁ ≤ θ := Real.antitone_arccos ht.2
  have hθ_le : θ ≤ θ₂ := Real.antitone_arccos ht.1
  have hmarg1 := (hbd n hn).1 ⟨k.val + 1, hk⟩
  have hmarg2 := (hbd n hn).1 k
  have hgap := ((hbd n hn).2.2.2 k hk).2
  have hθ₂_le : θ₂ ≤ K * θ₁ := by
    have hratio : θ₂ - θ₁ ≤ (C / c) * θ₁ := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      calc θ₂ - θ₁ ≤ C / (n : ℝ) := hgap
        _ = (C / c) * (c / (n : ℝ)) := by field_simp [hc.ne']
        _ ≤ (C / c) * θ₁ := mul_le_mul_of_nonneg_left hmarg1.1 (by positivity)
    dsimp only [K]
    linarith
  have hpi₁_le : π - θ₁ ≤ K * (π - θ₂) := by
    have hratio : (π - θ₁) - (π - θ₂) ≤ (C / c) * (π - θ₂) := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      calc (π - θ₁) - (π - θ₂) = θ₂ - θ₁ := by ring
        _ ≤ C / (n : ℝ) := hgap
        _ = (C / c) * (c / (n : ℝ)) := by field_simp [hc.ne']
        _ ≤ (C / c) * (π - θ₂) := mul_le_mul_of_nonneg_left (by linarith [hmarg2.2]) (by positivity)
    dsimp only [K]
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [inv_mul_le_iff₀ hKpos]
    exact hθ_le.trans hθ₂_le
  · exact hθ₂_le.trans (mul_le_mul_of_nonneg_left hθ₁_le hKpos.le)
  · rw [inv_mul_le_iff₀ hKpos]
    exact (by linarith : π - θ ≤ π - θ₁).trans hpi₁_le
  · exact hpi₁_le.trans (mul_le_mul_of_nonneg_left (by linarith : π - θ₂ ≤ π - θ) hKpos.le)

/-- Uniform two-sided comparison of `(1 - x)` across any interior interval `[x_{n,k}, x_{n,k+1}]`
(`-1 < γ`, `-1 < δ`). -/
theorem exists_pos_one_sub_jacobiZero_equiv {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ) :
    ∃ c > 0, ∃ C > 0, ∀ n ≥ 1, ∀ (k : Fin n) (hk : k.val + 1 < n),
      ∀ t ∈ Icc (jacobiZero γ δ n k) (jacobiZero γ δ n ⟨k.val + 1, hk⟩),
        c * (1 - t) ≤ 1 - jacobiZero γ δ n k ∧
        1 - jacobiZero γ δ n k ≤ C * (1 - t) ∧
        c * (1 - t) ≤ 1 - jacobiZero γ δ n ⟨k.val + 1, hk⟩ ∧
        1 - jacobiZero γ δ n ⟨k.val + 1, hk⟩ ≤ C * (1 - t) := by
  obtain ⟨K, hK1, heq⟩ := exists_pos_arccos_jacobiZero_equiv hγ hδ
  have hKpos : 0 < K := by linarith
  let c : ℝ := 4 / (π ^ 2 * K ^ 2)
  let C : ℝ := π ^ 2 * K ^ 2 / 4
  refine ⟨c, by positivity, C, by positivity, fun n hn k hk t ht ↦ ?_⟩
  let x₁ := jacobiZero γ δ n k
  let x₂ := jacobiZero γ δ n ⟨k.val + 1, hk⟩
  have hx₁ := jacobiZero_mem_Ioo hγ hδ n k
  have hx₂ := jacobiZero_mem_Ioo hγ hδ n ⟨k.val + 1, hk⟩
  have htm : t ∈ Ioo (-1 : ℝ) 1 := ⟨lt_of_lt_of_le hx₁.1 ht.1, lt_of_le_of_lt ht.2 hx₂.2⟩
  let θ₁ := Real.arccos x₂
  let θ₂ := Real.arccos x₁
  let θ := Real.arccos t
  have hθ₁_mem := arccos_jacobiZero_mem_Ioo hγ hδ n ⟨k.val + 1, hk⟩
  have hθ₂_mem := arccos_jacobiZero_mem_Ioo hγ hδ n k
  have hθ_mem : θ ∈ Ioo 0 π := ⟨Real.arccos_pos.mpr htm.2, Real.arccos_lt_pi.mpr htm.1⟩
  have hc1 : Real.cos θ₁ = x₂ := Real.cos_arccos hx₂.1.le hx₂.2.le
  have hc2 : Real.cos θ₂ = x₁ := Real.cos_arccos hx₁.1.le hx₁.2.le
  have hct : Real.cos θ = t := Real.cos_arccos htm.1.le htm.2.le
  obtain ⟨hlo, hhi, _, _⟩ := heq n hn k hk t ht
  have hsub_mono1 : 1 - t ≤ 1 - x₁ := by linarith [ht.1]
  have hsub_mono2 : 1 - x₂ ≤ 1 - t := by linarith [ht.2]
  have h1mx₁_le : 1 - x₁ ≤ C * (1 - t) := by
    calc 1 - x₁ = 1 - Real.cos θ₂ := by rw [hc2]
      _ ≤ θ₂ ^ 2 / 2 := one_sub_cos_le_half_sq θ₂
      _ ≤ (K * θ) ^ 2 / 2 := by
          gcongr
          exact hθ₂_mem.1.le
      _ = (π ^ 2 * K ^ 2 / 4) * (2 * (θ / π) ^ 2) := by field_simp [Real.pi_pos.ne']; ring
      _ ≤ C * (1 - Real.cos θ) := by
          gcongr
          exact one_sub_cos_ge hθ_mem.1.le hθ_mem.2.le
      _ = C * (1 - t) := by rw [hct]
  have hc_le_1mx₂ : c * (1 - t) ≤ 1 - x₂ := by
    have hθ_le_Kθ₁ : θ ≤ K * θ₁ := (inv_mul_le_iff₀ hKpos).mp hlo
    calc c * (1 - t) = c * (1 - Real.cos θ) := by rw [hct]
      _ ≤ c * (θ ^ 2 / 2) := mul_le_mul_of_nonneg_left (one_sub_cos_le_half_sq θ) (by positivity)
      _ ≤ c * ((K * θ₁) ^ 2 / 2) := by
          gcongr
          exact hθ_mem.1.le
      _ = 2 * (θ₁ / π) ^ 2 := by
          dsimp only [c]; field_simp [Real.pi_pos.ne', hKpos.ne']; ring
      _ ≤ 1 - Real.cos θ₁ := one_sub_cos_ge hθ₁_mem.1.le hθ₁_mem.2.le
      _ = 1 - x₂ := by rw [hc1]
  have hc_le_1 : c ≤ 1 := by
    dsimp only [c]
    have hpi : 4 ≤ π ^ 2 := by nlinarith [Real.two_le_pi]
    have hKsq : 1 ≤ K ^ 2 := by nlinarith
    rw [div_le_one (by positivity)]
    nlinarith
  have h1_le_C : 1 ≤ C := by
    dsimp only [C]
    have hpi : 4 ≤ π ^ 2 := by nlinarith [Real.two_le_pi]
    have hKsq : 1 ≤ K ^ 2 := by nlinarith
    linarith [show 4 ≤ π ^ 2 * K ^ 2 by nlinarith]
  have ht_pos : 0 ≤ 1 - t := sub_nonneg.mpr htm.2.le
  refine ⟨?_, h1mx₁_le, hc_le_1mx₂, ?_⟩
  · calc c * (1 - t) ≤ 1 * (1 - t) := mul_le_mul_of_nonneg_right hc_le_1 ht_pos
      _ ≤ 1 - x₁ := by linarith
  · calc 1 - x₂ ≤ 1 - t := hsub_mono2
      _ = 1 * (1 - t) := (one_mul _).symm
      _ ≤ C * (1 - t) := mul_le_mul_of_nonneg_right h1_le_C ht_pos

/-- Uniform two-sided comparison of `(1 + x)` across any interior interval `[x_{n,k}, x_{n,k+1}]`
(`-1 < γ`, `-1 < δ`). -/
theorem exists_pos_one_add_jacobiZero_equiv {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ) :
    ∃ c > 0, ∃ C > 0, ∀ n ≥ 1, ∀ (k : Fin n) (hk : k.val + 1 < n),
      ∀ t ∈ Icc (jacobiZero γ δ n k) (jacobiZero γ δ n ⟨k.val + 1, hk⟩),
        c * (1 + t) ≤ 1 + jacobiZero γ δ n k ∧
        1 + jacobiZero γ δ n k ≤ C * (1 + t) ∧
        c * (1 + t) ≤ 1 + jacobiZero γ δ n ⟨k.val + 1, hk⟩ ∧
        1 + jacobiZero γ δ n ⟨k.val + 1, hk⟩ ≤ C * (1 + t) := by
  obtain ⟨c, hc, C, hC, hbd⟩ := exists_pos_one_sub_jacobiZero_equiv hδ hγ
  refine ⟨c, hc, C, hC, fun n hn k hk t ht ↦ ?_⟩
  let j₁ : Fin n := (⟨k.val + 1, hk⟩ : Fin n).rev
  have hj₁ : j₁.val + 1 < n := by
    have hval : j₁.val = n - (k.val + 1 + 1) := rfl
    omega
  have hj₂ : (⟨j₁.val + 1, hj₁⟩ : Fin n) = k.rev := by
    ext
    have hval1 : j₁.val = n - (k.val + 1 + 1) := rfl
    have hval2 : k.rev.val = n - (k.val + 1) := rfl
    change j₁.val + 1 = k.rev.val
    omega
  have hmem : -t ∈ Icc (jacobiZero δ γ n j₁) (jacobiZero δ γ n ⟨j₁.val + 1, hj₁⟩) := by
    refine ⟨?_, ?_⟩
    · have h1 := jacobiZero_eq_neg_jacobiZero_rev hγ hδ n ⟨k.val + 1, hk⟩
      change -t ≥ jacobiZero δ γ n (⟨k.val + 1, hk⟩ : Fin n).rev
      linarith [ht.2]
    · rw [hj₂]
      have h2 := jacobiZero_eq_neg_jacobiZero_rev hγ hδ n k
      linarith [ht.1]
  obtain ⟨h1, h2, h3, h4⟩ := hbd n hn j₁ hj₁ (-t) hmem
  rw [hj₂] at h3 h4
  have hxk : jacobiZero γ δ n k = -jacobiZero δ γ n k.rev :=
    jacobiZero_eq_neg_jacobiZero_rev hγ hδ n k
  have hxk1 : jacobiZero γ δ n ⟨k.val + 1, hk⟩ = -jacobiZero δ γ n j₁ :=
    jacobiZero_eq_neg_jacobiZero_rev hγ hδ n ⟨k.val + 1, hk⟩
  rw [hxk, hxk1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Uniform two-sided equivalence of `jacobiWeight α β` across any interior interval
`[x_{n, k}, x_{n, k+1}]` of `jacobiZero γ δ n` (`-1 < γ`, `-1 < δ`, and arbitrary `α, β : ℝ`). -/
theorem exists_pos_jacobiWeight_equiv_on_jacobiZero_Icc {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ)
    (α β : ℝ) :
    ∃ c > 0, ∃ C > 0, ∀ n ≥ 1, ∀ (k : Fin n) (hk : k.val + 1 < n),
      ∀ t ∈ Icc (jacobiZero γ δ n k) (jacobiZero γ δ n ⟨k.val + 1, hk⟩),
        c * jacobiWeight α β t ≤ jacobiWeight α β (jacobiZero γ δ n k) ∧
        jacobiWeight α β (jacobiZero γ δ n k) ≤ C * jacobiWeight α β t ∧
        c * jacobiWeight α β t ≤ jacobiWeight α β (jacobiZero γ δ n ⟨k.val + 1, hk⟩) ∧
        jacobiWeight α β (jacobiZero γ δ n ⟨k.val + 1, hk⟩) ≤ C * jacobiWeight α β t := by
  obtain ⟨c₁, hc₁, C₁, hC₁, hsub⟩ := exists_pos_one_sub_jacobiZero_equiv hγ hδ
  obtain ⟨c₂, hc₂, C₂, hC₂, hadd⟩ := exists_pos_one_add_jacobiZero_equiv hγ hδ
  let cα : ℝ := min (c₁ ^ α) (C₁ ^ α)
  let Cα : ℝ := max (c₁ ^ α) (C₁ ^ α)
  let cβ : ℝ := min (c₂ ^ β) (C₂ ^ β)
  let Cβ : ℝ := max (c₂ ^ β) (C₂ ^ β)
  have hcα : 0 < cα := lt_min (Real.rpow_pos_of_pos hc₁ α) (Real.rpow_pos_of_pos hC₁ α)
  have hcβ : 0 < cβ := lt_min (Real.rpow_pos_of_pos hc₂ β) (Real.rpow_pos_of_pos hC₂ β)
  have hCα : 0 < Cα := lt_of_lt_of_le (Real.rpow_pos_of_pos hc₁ α) (le_max_left _ _)
  have hCβ : 0 < Cβ := lt_of_lt_of_le (Real.rpow_pos_of_pos hc₂ β) (le_max_left _ _)
  refine ⟨cα * cβ, mul_pos hcα hcβ, Cα * Cβ, mul_pos hCα hCβ, fun n hn k hk t ht ↦ ?_⟩
  have hx₁ := jacobiZero_mem_Ioo hγ hδ n k
  have hx₂ := jacobiZero_mem_Ioo hγ hδ n ⟨k.val + 1, hk⟩
  have htm : t ∈ Ioo (-1 : ℝ) 1 := ⟨lt_of_lt_of_le hx₁.1 ht.1, lt_of_le_of_lt ht.2 hx₂.2⟩
  have h1mt : 0 < 1 - t := sub_pos.mpr htm.2
  have h1pt : 0 < 1 + t := by linarith [htm.1]
  obtain ⟨hs1, hs2, hs3, hs4⟩ := hsub n hn k hk t ht
  obtain ⟨ha1, ha2, ha3, ha4⟩ := hadd n hn k hk t ht
  have rpow_pair : ∀ {A B c₀ C₀ p : ℝ}, 0 < c₀ → 0 < C₀ → 0 < A → 0 < B →
      c₀ * A ≤ B → B ≤ C₀ * A →
      min (c₀ ^ p) (C₀ ^ p) * A ^ p ≤ B ^ p ∧ B ^ p ≤ max (c₀ ^ p) (C₀ ^ p) * A ^ p := by
    intro A B c₀ C₀ p hc₀ hC₀ hA hB hlo hhi
    rcases le_total p 0 with hp | hp
    · have hr1 : C₀ ^ p * A ^ p ≤ B ^ p := by
        rw [← Real.mul_rpow hC₀.le hA.le]
        exact Real.rpow_le_rpow_of_nonpos hB hhi hp
      have hr2 : B ^ p ≤ c₀ ^ p * A ^ p := by
        rw [← Real.mul_rpow hc₀.le hA.le]
        exact Real.rpow_le_rpow_of_nonpos (mul_pos hc₀ hA) hlo hp
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hA.le p)).trans hr1,
        hr2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hA.le p))⟩
    · have hr1 : c₀ ^ p * A ^ p ≤ B ^ p := by
        rw [← Real.mul_rpow hc₀.le hA.le]
        exact Real.rpow_le_rpow (mul_pos hc₀ hA).le hlo hp
      have hr2 : B ^ p ≤ C₀ ^ p * A ^ p := by
        rw [← Real.mul_rpow hC₀.le hA.le]
        exact Real.rpow_le_rpow hB.le hhi hp
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hA.le p)).trans hr1,
        hr2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hA.le p))⟩
  obtain ⟨p1, p2⟩ := rpow_pair hc₁ hC₁ h1mt (sub_pos.mpr hx₁.2) hs1 hs2
  obtain ⟨q1, q2⟩ := rpow_pair hc₂ hC₂ h1pt (by linarith [hx₁.1]) ha1 ha2
  obtain ⟨r1, r2⟩ := rpow_pair hc₁ hC₁ h1mt (sub_pos.mpr hx₂.2) hs3 hs4
  obtain ⟨s1, s2⟩ := rpow_pair hc₂ hC₂ h1pt (by linarith [hx₂.1]) ha3 ha4
  have h_nn1 : 0 ≤ (1 - t) ^ α := Real.rpow_nonneg h1mt.le α
  have h_nn2 : 0 ≤ (1 + t) ^ β := Real.rpow_nonneg h1pt.le β
  have h_x1a : 0 ≤ (1 - jacobiZero γ δ n k) ^ α := Real.rpow_nonneg (sub_pos.mpr hx₁.2).le α
  have h_x1b : 0 ≤ (1 + jacobiZero γ δ n k) ^ β :=
    Real.rpow_nonneg (by linarith [hx₁.1] : (0 : ℝ) ≤ 1 + jacobiZero γ δ n k) β
  have h_x2a : 0 ≤ (1 - jacobiZero γ δ n ⟨k.val + 1, hk⟩) ^ α :=
    Real.rpow_nonneg (sub_pos.mpr hx₂.2).le α
  have h_x2b : 0 ≤ (1 + jacobiZero γ δ n ⟨k.val + 1, hk⟩) ^ β :=
    Real.rpow_nonneg (by linarith [hx₂.1] : (0 : ℝ) ≤ 1 + jacobiZero γ δ n ⟨k.val + 1, hk⟩) β
  simp only [jacobiWeight_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (cα * cβ) * ((1 - t) ^ α * (1 + t) ^ β)
        = (cα * (1 - t) ^ α) * (cβ * (1 + t) ^ β) := by ring
      _ ≤ (1 - jacobiZero γ δ n k) ^ α * (1 + jacobiZero γ δ n k) ^ β :=
          mul_le_mul p1 q1 (mul_nonneg hcβ.le h_nn2) h_x1a
  · calc (1 - jacobiZero γ δ n k) ^ α * (1 + jacobiZero γ δ n k) ^ β
        ≤ (Cα * (1 - t) ^ α) * (Cβ * (1 + t) ^ β) :=
          mul_le_mul p2 q2 h_x1b (mul_nonneg hCα.le h_nn1)
      _ = (Cα * Cβ) * ((1 - t) ^ α * (1 + t) ^ β) := by ring
  · calc (cα * cβ) * ((1 - t) ^ α * (1 + t) ^ β)
        = (cα * (1 - t) ^ α) * (cβ * (1 + t) ^ β) := by ring
      _ ≤ (1 - jacobiZero γ δ n ⟨k.val + 1, hk⟩) ^ α *
            (1 + jacobiZero γ δ n ⟨k.val + 1, hk⟩) ^ β :=
          mul_le_mul r1 s1 (mul_nonneg hcβ.le h_nn2) h_x2a
  · calc (1 - jacobiZero γ δ n ⟨k.val + 1, hk⟩) ^ α *
            (1 + jacobiZero γ δ n ⟨k.val + 1, hk⟩) ^ β
        ≤ (Cα * (1 - t) ^ α) * (Cβ * (1 + t) ^ β) :=
          mul_le_mul r2 s2 h_x2b (mul_nonneg hCα.le h_nn1)
      _ = (Cα * Cβ) * ((1 - t) ^ α * (1 + t) ^ β) := by ring

/-- **Uniform interior zero-spacing estimate**: for `-1 < γ` and
`-1 < δ`, there exist constants `0 < c ≤ C` such that for every `n ≥ 1`, `k : Fin n` with
`k + 1 < n`, and `t ∈ [x_{n, k}, x_{n, k+1}]`,
`c * √(1 - t²) / n ≤ x_{n, k+1} - x_{n, k} ≤ C * √(1 - t²) / n`. -/
theorem exists_pos_jacobiZero_succ_sub_bounds {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ) :
    ∃ c > 0, ∃ C > 0, ∀ n ≥ 1, ∀ (k : Fin n) (hk : k.val + 1 < n),
      ∀ t ∈ Icc (jacobiZero γ δ n k) (jacobiZero γ δ n ⟨k.val + 1, hk⟩),
        c * Real.sqrt (1 - t ^ 2) / (n : ℝ) ≤
          jacobiZero γ δ n ⟨k.val + 1, hk⟩ - jacobiZero γ δ n k ∧
        jacobiZero γ δ n ⟨k.val + 1, hk⟩ - jacobiZero γ δ n k ≤
          C * Real.sqrt (1 - t ^ 2) / (n : ℝ) := by
  obtain ⟨cθ, hcθ, Cθ, hCθ, hθ_bd⟩ := exists_pos_arccos_jacobiZero_bounds hγ hδ
  obtain ⟨K, hK1, hK_eq⟩ := exists_pos_arccos_jacobiZero_equiv hγ hδ
  have hKpos : 0 < K := by linarith
  let c : ℝ := 8 * cθ / (π ^ 3 * K ^ 2)
  let C : ℝ := π ^ 2 * K ^ 2 * Cθ / 4
  refine ⟨c, by positivity, C, by positivity, fun n hn k hk t ht ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let x₁ := jacobiZero γ δ n k
  let x₂ := jacobiZero γ δ n ⟨k.val + 1, hk⟩
  have hx₁ := jacobiZero_mem_Ioo hγ hδ n k
  have hx₂ := jacobiZero_mem_Ioo hγ hδ n ⟨k.val + 1, hk⟩
  have htm : t ∈ Ioo (-1 : ℝ) 1 := ⟨lt_of_lt_of_le hx₁.1 ht.1, lt_of_le_of_lt ht.2 hx₂.2⟩
  let θ₁ := Real.arccos x₂
  let θ₂ := Real.arccos x₁
  let θ := Real.arccos t
  let θm := (θ₁ + θ₂) / 2
  have hθ₁_mem := arccos_jacobiZero_mem_Ioo hγ hδ n ⟨k.val + 1, hk⟩
  have hθ₂_mem := arccos_jacobiZero_mem_Ioo hγ hδ n k
  have hθ_mem : θ ∈ Ioo 0 π := ⟨Real.arccos_pos.mpr htm.2, Real.arccos_lt_pi.mpr htm.1⟩
  have hθ₁₂ : θ₁ < θ₂ :=
    Real.strictAntiOn_arccos (Ioo_subset_Icc_self hx₁) (Ioo_subset_Icc_self hx₂)
      (strictMono_jacobiZero hγ hδ n (by change k.val < k.val + 1; omega))
  have hθm_mem : θm ∈ Icc θ₁ θ₂ := ⟨by dsimp only [θm]; linarith, by dsimp only [θm]; linarith⟩
  have hθm_ioo : θm ∈ Ioo 0 π :=
    ⟨lt_of_lt_of_le hθ₁_mem.1 hθm_mem.1, lt_of_le_of_lt hθm_mem.2 hθ₂_mem.2⟩
  have hcos_sub : x₂ - x₁ =
      2 * Real.sin θm * Real.sin ((θ₂ - θ₁) / 2) := by
    have hc1 : Real.cos θ₁ = x₂ := Real.cos_arccos hx₂.1.le hx₂.2.le
    have hc2 : Real.cos θ₂ = x₁ := Real.cos_arccos hx₁.1.le hx₁.2.le
    rw [← hc1, ← hc2, Real.cos_sub_cos]
    have hsin_neg : Real.sin ((θ₁ - θ₂) / 2) = -Real.sin ((θ₂ - θ₁) / 2) := by
      rw [← Real.sin_neg]; congr 1; ring
    rw [hsin_neg]
    dsimp only [θm]
    ring
  have hsqrt_sin : Real.sqrt (1 - t ^ 2) = Real.sin θ := by
    have hct : Real.cos θ = t := Real.cos_arccos htm.1.le htm.2.le
    rw [← hct, ← Real.sin_sq, Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi
      hθ_mem.1.le hθ_mem.2.le)]
  have hθ_equiv_m : K⁻¹ * θ ≤ θm ∧ θm ≤ K * θ ∧
      K⁻¹ * (π - θ) ≤ π - θm ∧ π - θm ≤ K * (π - θ) := by
    obtain ⟨a1, a2, a3, a4⟩ := hK_eq n hn k hk t ht
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact a1.trans hθm_mem.1
    · exact hθm_mem.2.trans a2
    · exact a3.trans (by linarith [hθm_mem.2])
    · exact le_trans (by linarith [hθm_mem.1]) a4
  have hsin_m_equiv :
      (4 / (π ^ 2 * K ^ 2)) * Real.sin θ ≤ Real.sin θm ∧
      Real.sin θm ≤ (π ^ 2 * K ^ 2 / 4) * Real.sin θ := by
    obtain ⟨hm_lo, hm_hi⟩ := sin_bounds_on_Icc_zero_pi hθm_ioo.1.le hθm_ioo.2.le
    obtain ⟨ht_lo, ht_hi⟩ := sin_bounds_on_Icc_zero_pi hθ_mem.1.le hθ_mem.2.le
    have hKinv_nn : 0 ≤ K⁻¹ := inv_nonneg.mpr hKpos.le
    have hprod_lo : K⁻¹ ^ 2 * (θ * (π - θ)) ≤ θm * (π - θm) := by
      calc K⁻¹ ^ 2 * (θ * (π - θ)) = (K⁻¹ * θ) * (K⁻¹ * (π - θ)) := by ring
        _ ≤ θm * (π - θm) :=
            mul_le_mul hθ_equiv_m.1 hθ_equiv_m.2.2.1
              (mul_nonneg hKinv_nn (sub_nonneg.mpr hθ_mem.2.le))
              (le_trans (mul_nonneg hKinv_nn hθ_mem.1.le) hθ_equiv_m.1)
    have hprod_hi : θm * (π - θm) ≤ K ^ 2 * (θ * (π - θ)) := by
      calc θm * (π - θm) ≤ (K * θ) * (K * (π - θ)) :=
            mul_le_mul hθ_equiv_m.2.1 hθ_equiv_m.2.2.2
              (sub_nonneg.mpr hθm_ioo.2.le) (mul_nonneg hKpos.le hθ_mem.1.le)
        _ = K ^ 2 * (θ * (π - θ)) := by ring
    constructor
    · calc (4 / (π ^ 2 * K ^ 2)) * Real.sin θ
          ≤ (4 / (π ^ 2 * K ^ 2)) * (1 / 2 * (θ * (π - θ))) :=
              mul_le_mul_of_nonneg_left ht_hi (by positivity)
        _ = (2 / π ^ 2) * (K⁻¹ ^ 2 * (θ * (π - θ))) := by
            field_simp [Real.pi_pos.ne', hKpos.ne']; ring
        _ ≤ (2 / π ^ 2) * (θm * (π - θm)) :=
            mul_le_mul_of_nonneg_left hprod_lo (by positivity)
        _ ≤ Real.sin θm := hm_lo
    · calc Real.sin θm ≤ 1 / 2 * (θm * (π - θm)) := hm_hi
        _ ≤ 1 / 2 * (K ^ 2 * (θ * (π - θ))) :=
            mul_le_mul_of_nonneg_left hprod_hi (by norm_num)
        _ = (π ^ 2 * K ^ 2 / 4) * (2 / π ^ 2 * (θ * (π - θ))) := by
            field_simp [Real.pi_pos.ne']; ring
        _ ≤ (π ^ 2 * K ^ 2 / 4) * Real.sin θ :=
            mul_le_mul_of_nonneg_left ht_lo (by positivity)
  obtain ⟨hgap_lo, hgap_hi⟩ := (hθ_bd n hn).2.2.2 k hk
  have hd_nn : 0 ≤ (θ₂ - θ₁) / 2 := by linarith
  have hd_pi : (θ₂ - θ₁) / 2 ≤ π / 2 := by linarith [hθ₁_mem.1, hθ₂_mem.2]
  have hsin_d_lo : (θ₂ - θ₁) / π ≤ Real.sin ((θ₂ - θ₁) / 2) := by
    have h := Real.mul_le_sin hd_nn hd_pi
    rw [show (θ₂ - θ₁) / π = 2 / π * ((θ₂ - θ₁) / 2) by ring]
    exact h
  have hsin_d_hi : Real.sin ((θ₂ - θ₁) / 2) ≤ (θ₂ - θ₁) / 2 := Real.sin_le hd_nn
  have hsin_t_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ_mem.1.le hθ_mem.2.le
  have hsin_m_nn : 0 ≤ Real.sin θm :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθm_ioo.1.le hθm_ioo.2.le
  have hsin_d_nn : 0 ≤ Real.sin ((θ₂ - θ₁) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hd_nn (hd_pi.trans (by linarith [Real.pi_pos]))
  rw [hcos_sub, hsqrt_sin]
  constructor
  · calc c * Real.sin θ / (n : ℝ)
        = 2 * ((4 / (π ^ 2 * K ^ 2)) * Real.sin θ) * ((cθ / (n : ℝ)) / π) := by
          dsimp only [c]; field_simp [Real.pi_pos.ne', hKpos.ne', hn_pos.ne']; ring
      _ ≤ 2 * Real.sin θm * Real.sin ((θ₂ - θ₁) / 2) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left hsin_m_equiv.1 two_pos.le)
            ((div_le_div_of_nonneg_right hgap_lo Real.pi_pos.le).trans hsin_d_lo)
            (div_nonneg (div_nonneg hcθ.le hn_pos.le) Real.pi_pos.le)
            (mul_nonneg two_pos.le hsin_m_nn)
  · calc 2 * Real.sin θm * Real.sin ((θ₂ - θ₁) / 2)
        ≤ 2 * ((π ^ 2 * K ^ 2 / 4) * Real.sin θ) * ((Cθ / (n : ℝ)) / 2) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left hsin_m_equiv.2 two_pos.le)
            (hsin_d_hi.trans (div_le_div_of_nonneg_right hgap_hi two_pos.le))
            hsin_d_nn
            (mul_nonneg two_pos.le (mul_nonneg (by positivity) hsin_t_nn))
      _ = C * Real.sin θ / (n : ℝ) := by
          dsimp only [C]; field_simp [hn_pos.ne']

end AlgebraicZeroAndFactorBounds

end Polynomial

