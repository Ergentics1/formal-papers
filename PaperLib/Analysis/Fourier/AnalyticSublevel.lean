/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Fourier.OscillatoryDerivativeBound
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Real-Analytic Sublevel Non-Concentration and Periodic Frostman Bounds

This module proves uniform Hölder sublevel-set non-concentration bounds for non-constant
real-analytic functions on compact intervals and small-scale Frostman exponent estimates for
periodic real-analytic profiles on the unit circle (Stein, *Harmonic Analysis: Real-Variable
Methods, Orthogonality, and Oscillatory Integrals*, Chapter VIII, §1).

## Main declarations

- `MeasureTheory.exists_sublevel_rpow_of_analyticOnNhd`: uniform Hölder sublevel non-concentration
  bound for any non-constant real-analytic function on a compact interval.
- `MeasureTheory.exists_small_scale_sublevel_rpow_of_analyticOnNhd`: small-scale Frostman
  sublevel bound with arbitrary prefactor $\varepsilon > 0$ on any compact interval $[a, b]$.
- `MeasureTheory.exists_frostman_sublevel_of_periodic_analytic`: small-scale Frostman sublevel
  estimate for non-constant $1$-periodic real-analytic functions on $[0, 1]$ and $[0, 1)$.
- `MeasureTheory.exists_frostman_sublevel_cos_two_pi`: concrete witness for $f(x) = \cos(2\pi x)$.
- `MeasureTheory.not_exists_sublevel_rpow_const`: sharpness witness showing constant functions fail
  any power sublevel estimate $C (v - u)^\gamma$ ($\gamma > 0$) at $u = v = 0$.
-/

public section

open scoped Topology

namespace MeasureTheory

private lemma volume_ne_top_of_subset_Icc {s : Set ℝ} {a b : ℝ} (hs : s ⊆ Set.Icc a b) :
    volume s ≠ ⊤ :=
  ((measure_mono hs).trans_lt measure_Icc_lt_top).ne

private lemma continuousAt_iteratedDeriv_of_contDiffAt {n k : ℕ} {g : ℝ → ℝ} {x : ℝ}
    (hg : ContDiffAt ℝ n g x) (hk : k ≤ n) :
    ContinuousAt (iteratedDeriv k g) x := by
  rw [iteratedDeriv_eq_equiv_comp]
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).symm.continuous.continuousAt.comp
    (hg.continuousAt_iteratedFDeriv (Nat.cast_le.mpr hk))

private lemma exists_iteratedDeriv_ne_zero_of_analyticOnNhd {f : ℝ → ℝ} {a b : ℝ}
    (hf : AnalyticOnNhd ℝ f (Set.Icc a b))
    (hnc : ∃ x ∈ Set.Icc a b, ∃ y ∈ Set.Icc a b, f x ≠ f y)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) :
    ∃ k : ℕ, 1 ≤ k ∧ iteratedDeriv k f x₀ ≠ 0 := by
  by_contra hall
  push Not at hall
  have hev_sum := hasFPowerSeriesAt_iff'.mp (hf x₀ hx₀).hasFPowerSeriesAt
  have hev_const : f =ᶠ[𝓝 x₀] fun _ ↦ f x₀ := by
    filter_upwards [hev_sum] with z hz
    have hterm : (fun n : ℕ ↦ (z - x₀) ^ n •
        (FormalMultilinearSeries.ofScalars ℝ
          (fun n ↦ iteratedDeriv n f x₀ / (n.factorial : ℝ))).coeff n) =
        fun n : ℕ ↦ if n = 0 then f x₀ else 0 := by
      ext n
      simp only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn.ne'), hall n hn, zero_div, mul_zero]
    rw [hterm] at hz
    exact hz.unique (hasSum_ite_eq 0 (f x₀))
  have heqOn := hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    isPreconnected_Icc hx₀ hev_const
  obtain ⟨x, hx, y, hy, hne⟩ := hnc
  exact hne ((heqOn hx).trans (heqOn hy).symm)

/-- **Real-analytic Hölder sublevel non-concentration bound**: if $f : \mathbb{R} \to \mathbb{R}$ is
real-analytic on a neighborhood of every point of $U \supseteq [a, b]$ and is non-constant on
$[a, b]$, then there exist $k_{\max} \in \mathbb{N}$ with $1 \le k_{\max}$ and $C > 0$ such that
for all $u \le v$,
$\mathrm{Leb}(\{x \in [a, b] : f(x) \in [u, v]\}) \le C (v - u)^{1 / k_{\max}}$. -/
theorem exists_sublevel_rpow_of_analyticOnNhd
    {f : ℝ → ℝ} {U : Set ℝ} {a b : ℝ}
    (hf : AnalyticOnNhd ℝ f U) (hU : Set.Icc a b ⊆ U)
    (hnc : ∃ x ∈ Set.Icc a b, ∃ y ∈ Set.Icc a b, f x ≠ f y) :
    ∃ k_max : ℕ, 1 ≤ k_max ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {u v : ℝ}, u ≤ v →
        volume.real (Set.Icc a b ∩ f ⁻¹' Set.Icc u v) ≤ C * (v - u) ^ (1 / (k_max : ℝ)) := by
  classical
  have hab : a < b := by
    obtain ⟨x, hx, y, hy, hne⟩ := hnc
    by_contra hle
    exact hne ((show x = y by linarith [hx.1, hx.2, hy.1, hy.2]) ▸ rfl)
  have hf_Icc : AnalyticOnNhd ℝ f (Set.Icc a b) := hf.mono hU
  have hlocal : ∀ x : Set.Icc a b, ∃ k : ℕ, 1 ≤ k ∧ ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∈ Set.Icc (max a (x.1 - δ)) (min b (x.1 + δ)), c ≤ |iteratedDeriv k f y| := by
    intro x
    obtain ⟨k, hk, hne⟩ := exists_iteratedDeriv_ne_zero_of_analyticOnNhd hf_Icc hnc x.2
    let c : ℝ := |iteratedDeriv k f x.1| / 2
    have hc : 0 < c := half_pos (abs_pos.mpr hne)
    have hcont : ContinuousAt (fun y ↦ |iteratedDeriv k f y|) x.1 :=
      continuous_abs.continuousAt.comp
        (continuousAt_iteratedDeriv_of_contDiffAt (n := k) (hf_Icc x.1 x.2).contDiffAt le_rfl)
    obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hcont c hc
    refine ⟨k, hk, c, hc, r / 2, half_pos hr, fun y hy ↦ ?_⟩
    have hdist : dist y x.1 < r := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [(le_max_right a (x.1 - r / 2)).trans hy.1],
        by linarith [hy.2.trans (min_le_right b (x.1 + r / 2))]⟩
    have hlow := (abs_lt.mp (by simpa only [Real.dist_eq] using hball hdist)).1
    dsimp only [c] at hlow ⊢; linarith
  choose k_of hk_of c_of hc_of δ_of hδ_of hge_of using hlocal
  obtain ⟨t, ht_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun x : Set.Icc a b ↦ Set.Ioo (x.1 - δ_of x) (x.1 + δ_of x)) (fun _ ↦ isOpen_Ioo)
    (fun z hz ↦ Set.mem_iUnion.mpr ⟨⟨z, hz⟩, by linarith [hδ_of ⟨z, hz⟩],
      by linarith [hδ_of ⟨z, hz⟩]⟩)
  let k_max : ℕ := max 1 (t.sup k_of)
  have hk_max : 1 ≤ k_max := le_max_left _ _
  have hk_le : ∀ x ∈ t, k_of x ≤ k_max := fun x hx ↦
    (Finset.le_sup hx).trans (le_max_right _ _)
  let K : Set.Icc a b → ℝ := fun x ↦
    sublevelConst (k_of x) * (1 / c_of x) ^ (1 / (k_of x : ℝ))
  let C : ℝ := max (b - a) (∑ x ∈ t, K x) + 1
  have hC_pos : 0 < C := by
    have : b - a ≤ max (b - a) (∑ x ∈ t, K x) := le_max_left _ _
    linarith [sub_pos.mpr hab]
  refine ⟨k_max, hk_max, C, hC_pos, fun {u v} huv ↦ ?_⟩
  by_cases hvu1 : v - u ≤ 1
  · let J : Set.Icc a b → Set ℝ := fun x ↦ Set.Icc (max a (x.1 - δ_of x)) (min b (x.1 + δ_of x))
    have hJx_sub : ∀ x, J x ⊆ Set.Icc a b := fun x ↦
      Set.Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
    have hcov_sub : Set.Icc a b ∩ f ⁻¹' Set.Icc u v ⊆ ⋃ x ∈ t, (J x ∩ f ⁻¹' Set.Icc u v) := by
      intro z ⟨hz_ab, hz_uv⟩
      obtain ⟨x, hxt, hzx⟩ := Set.mem_iUnion₂.mp (ht_cov hz_ab)
      exact Set.mem_iUnion₂.mpr ⟨x, hxt, ⟨⟨max_le hz_ab.1 hzx.1.le,
        le_min hz_ab.2 hzx.2.le⟩, hz_uv⟩⟩
    have hfin_union : volume (⋃ x ∈ t, (J x ∩ f ⁻¹' Set.Icc u v)) ≠ ⊤ :=
      volume_ne_top_of_subset_Icc
        (Set.iUnion₂_subset fun x _ ↦ Set.inter_subset_left.trans (hJx_sub x))
    have hpiece : ∀ x ∈ t,
        volume.real (J x ∩ f ⁻¹' Set.Icc u v) ≤ K x * (v - u) ^ (1 / (k_max : ℝ)) := by
      intro x hxt
      have hJx_le : max a (x.1 - δ_of x) ≤ min b (x.1 + δ_of x) :=
        max_le (le_min hab.le (by linarith [x.2.1, hδ_of x]))
          (le_min (by linarith [x.2.2, hδ_of x]) (by linarith [hδ_of x]))
      have hvol_x := volume_Icc_inter_preimage_Icc_le_of_contDiffAt_iteratedDeriv_ge
        (hk_of x) hJx_le (hc_of x) huv
        (fun y hy ↦ (hf_Icc y (hJx_sub x hy)).contDiffAt) (hge_of x)
      have hdiv_split : ((v - u) / c_of x) ^ (1 / (k_of x : ℝ)) =
          (1 / c_of x) ^ (1 / (k_of x : ℝ)) * (v - u) ^ (1 / (k_of x : ℝ)) := by
        have h1 : (v - u) / c_of x = 1 / c_of x * (v - u) := by ring
        rw [h1, Real.mul_rpow (div_nonneg zero_le_one (hc_of x).le) (sub_nonneg.mpr huv)]
      have hexp_le : 1 / (k_max : ℝ) ≤ 1 / (k_of x : ℝ) :=
        one_div_le_one_div_of_le (Nat.cast_pos.mpr (hk_of x)) (Nat.cast_le.mpr (hk_le x hxt))
      have hrpow_le : (v - u) ^ (1 / (k_of x : ℝ)) ≤ (v - u) ^ (1 / (k_max : ℝ)) := by
        rcases (sub_nonneg.mpr huv).eq_or_lt with h0 | hpos
        · have hk1 : 1 / (k_of x : ℝ) ≠ 0 :=
            one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hk_of x)))
          have hk2 : 1 / (k_max : ℝ) ≠ 0 :=
            one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hk_max))
          rw [← h0, Real.zero_rpow hk1, Real.zero_rpow hk2]
        · exact Real.rpow_le_rpow_of_exponent_ge hpos hvu1 hexp_le
      have hK_nn : 0 ≤ K x :=
        mul_nonneg (sublevelConst_nonneg _)
          (Real.rpow_nonneg (div_nonneg zero_le_one (hc_of x).le) _)
      calc volume.real (J x ∩ f ⁻¹' Set.Icc u v)
          ≤ K x * (v - u) ^ (1 / (k_of x : ℝ)) := by
            simpa only [K, hdiv_split, mul_assoc] using hvol_x
        _ ≤ K x * (v - u) ^ (1 / (k_max : ℝ)) := mul_le_mul_of_nonneg_left hrpow_le hK_nn
    calc volume.real (Set.Icc a b ∩ f ⁻¹' Set.Icc u v)
        ≤ volume.real (⋃ x ∈ t, (J x ∩ f ⁻¹' Set.Icc u v)) :=
          measureReal_mono hcov_sub hfin_union
      _ ≤ ∑ x ∈ t, volume.real (J x ∩ f ⁻¹' Set.Icc u v) := measureReal_biUnion_finset_le t _
      _ ≤ ∑ x ∈ t, K x * (v - u) ^ (1 / (k_max : ℝ)) := Finset.sum_le_sum hpiece
      _ = (∑ x ∈ t, K x) * (v - u) ^ (1 / (k_max : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ ≤ C * (v - u) ^ (1 / (k_max : ℝ)) := by
          have hsum_le : ∑ x ∈ t, K x ≤ C := by
            have : ∑ x ∈ t, K x ≤ max (b - a) (∑ x ∈ t, K x) := le_max_right _ _
            linarith
          exact mul_le_mul_of_nonneg_right hsum_le (Real.rpow_nonneg (sub_nonneg.mpr huv) _)
  · push Not at hvu1
    have h1_le : (1 : ℝ) ≤ (v - u) ^ (1 / (k_max : ℝ)) :=
      Real.one_le_rpow hvu1.le (by positivity)
    have hba_le : b - a ≤ C := by
      have : b - a ≤ max (b - a) (∑ x ∈ t, K x) := le_max_left _ _
      linarith
    calc volume.real (Set.Icc a b ∩ f ⁻¹' Set.Icc u v)
        ≤ volume.real (Set.Icc a b) := measureReal_mono Set.inter_subset_left measure_Icc_lt_top.ne
      _ = b - a := Real.volume_real_Icc_of_le hab.le
      _ ≤ C * 1 := by linarith
      _ ≤ C * (v - u) ^ (1 / (k_max : ℝ)) := mul_le_mul_of_nonneg_left h1_le hC_pos.le

/-- **Small-scale Frostman sublevel bound with arbitrary prefactor**: if
$f : \mathbb{R} \to \mathbb{R}$ is real-analytic on a neighborhood of every point of
$U \supseteq [a, b]$ and is non-constant on $[a, b]$, then there exists $\gamma \in (0, 1)$ such
that for every $\varepsilon > 0$ there exists $L \in (0, 1)$ so that for all $u \le v$ with
$v - u \le L$, $\mathrm{Leb}(\{x \in [a, b] : f(x) \in [u, v]\}) \le \varepsilon (v - u)^\gamma$. -/
theorem exists_small_scale_sublevel_rpow_of_analyticOnNhd
    {f : ℝ → ℝ} {U : Set ℝ} {a b : ℝ}
    (hf : AnalyticOnNhd ℝ f U) (hU : Set.Icc a b ⊆ U)
    (hnc : ∃ x ∈ Set.Icc a b, ∃ y ∈ Set.Icc a b, f x ≠ f y) :
    ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ {ε : ℝ}, 0 < ε → ∃ L ∈ Set.Ioo (0 : ℝ) 1,
      ∀ {u v : ℝ}, u ≤ v → v - u ≤ L →
        volume.real (Set.Icc a b ∩ f ⁻¹' Set.Icc u v) ≤ ε * (v - u) ^ γ := by
  obtain ⟨k_max, hk_max, C, hC, hbd⟩ := exists_sublevel_rpow_of_analyticOnNhd hf hU hnc
  let γ : ℝ := 1 / (2 * (k_max : ℝ))
  have h2k_pos : (0 : ℝ) < 2 * (k_max : ℝ) := by
    have : (0 : ℝ) < (k_max : ℝ) := Nat.cast_pos.mpr hk_max
    positivity
  have hγ_pos : 0 < γ := div_pos zero_lt_one h2k_pos
  have hγ_lt_one : γ < 1 := by
    have h1 : (1 : ℝ) ≤ (k_max : ℝ) := Nat.one_le_cast.mpr hk_max
    exact (div_lt_one h2k_pos).mpr (by linarith)
  refine ⟨γ, ⟨hγ_pos, hγ_lt_one⟩, fun {ε} hε ↦ ?_⟩
  let M : ℝ := max (C / ε) 1 + 1
  have hM_ge_two : 2 ≤ M := by linarith [le_max_right (C / ε) 1]
  have hM_pos : 0 < M := by linarith
  have hC_le : C ≤ ε * M := by
    have hdiv : C / ε ≤ M := by linarith [le_max_left (C / ε) 1]
    have hmul := (div_le_iff₀ hε).mp hdiv
    linarith
  let L : ℝ := (1 / M) ^ (2 * k_max)
  have hbase_pos : 0 < 1 / M := div_pos zero_lt_one hM_pos
  have hL_pos : 0 < L := pow_pos hbase_pos _
  have hL_lt_one : L < 1 := pow_lt_one₀ hbase_pos.le ((div_lt_one hM_pos).mpr (by linarith))
    (by omega)
  have hL_rpow : L ^ γ = 1 / M := by
    dsimp only [L, γ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le]
    have hexp : ((2 * k_max : ℕ) : ℝ) * (1 / (2 * (k_max : ℝ))) = 1 := by
      push_cast; exact mul_one_div_cancel h2k_pos.ne'
    rw [hexp, Real.rpow_one]
  refine ⟨L, ⟨hL_pos, hL_lt_one⟩, fun {u v} huv hvu_le ↦ ?_⟩
  have ht_nn : 0 ≤ v - u := sub_nonneg.mpr huv
  have hrpow_split : (v - u) ^ (1 / (k_max : ℝ)) = (v - u) ^ γ * (v - u) ^ γ := by
    rw [show 1 / (k_max : ℝ) = γ + γ by dsimp only [γ]; ring]
    exact Real.rpow_add' ht_nn (by linarith)
  have htγ_le : (v - u) ^ γ ≤ 1 / M := by
    rw [← hL_rpow]; exact Real.rpow_le_rpow ht_nn hvu_le hγ_pos.le
  have hCM_le : C * (v - u) ^ γ ≤ ε := by
    calc C * (v - u) ^ γ ≤ C * (1 / M) := mul_le_mul_of_nonneg_left htγ_le hC.le
      _ ≤ (ε * M) * (1 / M) := mul_le_mul_of_nonneg_right hC_le hbase_pos.le
      _ = ε := by field_simp [hM_pos.ne']
  calc volume.real (Set.Icc a b ∩ f ⁻¹' Set.Icc u v)
      ≤ C * (v - u) ^ (1 / (k_max : ℝ)) := hbd huv
    _ = (C * (v - u) ^ γ) * (v - u) ^ γ := by rw [hrpow_split, mul_assoc]
    _ ≤ ε * (v - u) ^ γ := mul_le_mul_of_nonneg_right hCM_le (Real.rpow_nonneg ht_nn _)

/-- **Small-scale Frostman sublevel bound for periodic real-analytic functions**: if
$f : \mathbb{R} \to \mathbb{R}$ is real-analytic on $\mathbb{R}$, $1$-periodic, and non-constant,
then there exist $\gamma \in (0, 1)$ and $L \in (0, 1)$ such that for all $u \le v$ with
$v - u \le L$, both $[0, 1] \cap f^{-1}([u, v])$ and $[0, 1) \cap f^{-1}([u, v])$ have Lebesgue
measure at most $\frac{1}{10} (v - u)^\gamma$. -/
theorem exists_frostman_sublevel_of_periodic_analytic
    {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ) (hper : Function.Periodic f 1)
    (hnc : ∃ x y : ℝ, f x ≠ f y) :
    ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∃ L ∈ Set.Ioo (0 : ℝ) 1,
      ∀ {u v : ℝ}, u ≤ v → v - u ≤ L →
        volume.real (Set.Icc 0 1 ∩ f ⁻¹' Set.Icc u v) ≤ (1 / 10 : ℝ) * (v - u) ^ γ ∧
        volume.real (Set.Ico 0 1 ∩ f ⁻¹' Set.Icc u v) ≤ (1 / 10 : ℝ) * (v - u) ^ γ := by
  have hfract_eq : ∀ x : ℝ, f (Int.fract x) = f x := fun x ↦ by
    have h := hper.int_mul ⌊x⌋ (Int.fract x)
    rw [mul_one, Int.fract_add_floor] at h
    exact h.symm
  have hnc_Icc : ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ Set.Icc (0 : ℝ) 1, f x ≠ f y := by
    obtain ⟨x, y, hxy⟩ := hnc
    refine ⟨Int.fract x, ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩,
      Int.fract y, ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩, ?_⟩
    rwa [hfract_eq, hfract_eq]
  obtain ⟨γ, hγ, hsmall⟩ :=
    exists_small_scale_sublevel_rpow_of_analyticOnNhd hf (Set.subset_univ _) hnc_Icc
  obtain ⟨L, hL, hbd⟩ := hsmall (ε := 1 / 10) (by norm_num)
  refine ⟨γ, hγ, L, hL, fun {u v} huv hvu_le ↦ ?_⟩
  have hmain := hbd huv hvu_le
  exact ⟨hmain, (measureReal_mono (Set.inter_subset_inter_left _ Set.Ico_subset_Icc_self)
    (volume_ne_top_of_subset_Icc Set.inter_subset_left)).trans hmain⟩

/-! ### Concrete witnesses and sharpness -/

/-- **Periodic real-analytic Frostman witness**: the $1$-periodic real-analytic profile
$f(x) = \cos(2\pi x)$ satisfies the small-scale Frostman sublevel estimate on $[0, 1]$ and
$[0, 1)$. -/
theorem exists_frostman_sublevel_cos_two_pi :
    ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∃ L ∈ Set.Ioo (0 : ℝ) 1,
      ∀ {u v : ℝ}, u ≤ v → v - u ≤ L →
        volume.real (Set.Icc 0 1 ∩ (fun x ↦ Real.cos (2 * Real.pi * x)) ⁻¹' Set.Icc u v) ≤
          (1 / 10 : ℝ) * (v - u) ^ γ ∧
        volume.real (Set.Ico 0 1 ∩ (fun x ↦ Real.cos (2 * Real.pi * x)) ⁻¹' Set.Icc u v) ≤
          (1 / 10 : ℝ) * (v - u) ^ γ := by
  refine exists_frostman_sublevel_of_periodic_analytic
    (fun x _ ↦ Real.analyticAt_cos.comp (analyticAt_const.mul analyticAt_id)) (fun x ↦ ?_)
    ⟨0, 1 / 2, ?_⟩
  · rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring, Real.cos_add_two_pi]
  · rw [mul_zero, Real.cos_zero, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
    norm_num

/-- **Constant-function negative sharpness witness**: on any non-degenerate compact interval
$[a, b]$ ($a < b$), the constant function $f(x) = 0$ fails every power sublevel bound
$C (v - u)^\gamma$ with $\gamma > 0$ (tested at $u = v = 0$), showing that the non-constancy
hypothesis in `MeasureTheory.exists_sublevel_rpow_of_analyticOnNhd` is indispensable. -/
theorem not_exists_sublevel_rpow_const {a b : ℝ} (hab : a < b) :
    ¬ ∃ γ : ℝ, 0 < γ ∧ ∃ C : ℝ, ∀ {u v : ℝ}, u ≤ v →
      volume.real (Set.Icc a b ∩ (fun _ : ℝ ↦ (0 : ℝ)) ⁻¹' Set.Icc u v) ≤
        C * (v - u) ^ γ := by
  rintro ⟨γ, hγ, C, hbd⟩
  have h0 := hbd (u := 0) (v := 0) le_rfl
  have hpre : (fun _ : ℝ ↦ (0 : ℝ)) ⁻¹' Set.Icc (0 : ℝ) 0 = Set.univ := by
    ext x; simp
  rw [hpre, Set.inter_univ, Real.volume_real_Icc_of_le hab.le,
    sub_self, Real.zero_rpow hγ.ne', mul_zero] at h0
  linarith

end MeasureTheory
