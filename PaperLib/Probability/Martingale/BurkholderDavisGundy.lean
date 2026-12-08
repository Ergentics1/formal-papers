module

public import PaperLib.Probability.Martingale.Transform.Basic

import PaperLib.Probability.Martingale.ConvexComposition
import PaperLib.Probability.Martingale.SteinDualDoob
import PaperLib.Probability.Martingale.Trajectorial.DiscreteDoob
import PaperLib.Probability.Martingale.Transform.Isometry
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Discrete-Time Upper Burkholder–Davis–Gundy Inequality

This module establishes the discrete-time upper Burkholder–Davis–Gundy (BDG) moment inequality for
real-valued martingales $M : \mathbb{N} \to \Omega \to \mathbb{R}$ on a finite measure space for
all real exponents $p \ge 1$, together with fair-coin non-vacuity and sharpness witnesses:

* **Explicit BDG constant**: `MeasureTheory.discreteBdgConst` ($C_p > 0$, with $C_2 = 4$).
* **Upper discrete BDG inequalities**: for every real martingale $M$ and $p \ge 1$,
  `MeasureTheory.Martingale.integral_partialSups_abs_rpow_le_quadraticVariation` proves
  $\int (\sup_{k \le N} |M_k|)^p \, d\mu \le C_p \int [M]_N^{p/2} \, d\mu$ when $M_0 = 0$ a.e.
  (via Doob $L^2$ + Pythagorean identity for $p = 2$, predictable good-$\lambda$ for $p > 2$, and
  Davis jump decomposition + predictable quadratic-variation cutoff + Stein's dual Doob inequality
  from `PaperLib.Probability.Martingale.SteinDualDoob` for $1 \le p < 2$), with general
  initial-value and terminal-value corollaries.
* **Witnesses**: `MeasureTheory.exists_nontrivial_martingale_discrete_bdg` (strict non-vacuity on
  `fairCoinWalk` at $p \in \{3/2, 3\}$) and `MeasureTheory.exists_nonzero_initial_not_discrete_bdg`
  (sharpness of $M_0 =_{\text{a.e.}} 0$).

## Main declarations

* `MeasureTheory.discreteBdgConst`, `MeasureTheory.discreteBdgConst_def`,
  `MeasureTheory.discreteBdgConst_two`, `MeasureTheory.discreteBdgConst_pos`.
* `MeasureTheory.Martingale.integral_partialSups_abs_rpow_le_quadraticVariation`,
  `MeasureTheory.Martingale.integral_partialSups_abs_rpow_le_add_quadraticVariation`,
  `MeasureTheory.Martingale.integral_abs_rpow_le_quadraticVariation`,
  `MeasureTheory.Martingale.integral_abs_rpow_le_add_quadraticVariation`.
* `MeasureTheory.exists_nontrivial_martingale_discrete_bdg`,
  `MeasureTheory.exists_nonzero_initial_not_discrete_bdg`.
-/

public section

open Filter Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace MeasureTheory

/-! ### Explicit BDG constant and elementary real-power inequalities -/

section ConstantsAndScalarHelpers

/-- Explicit strictly positive constant $C_p$ in the discrete-time upper Burkholder–Davis–Gundy
inequality for real exponent $p \ge 1$, equal to $4$ at $p = 2$. -/
noncomputable def discreteBdgConst (p : ℝ) : ℝ :=
  if p < 2 then 189 + 360 / (2 - p)
  else if p = 2 then 4
  else 2 * ((16 * (2 : ℝ) ^ (p / 2)) ^ p +
    (16 * (2 : ℝ) ^ p * (p / (p - 2))) ^ (p / 2) * (2 : ℝ) ^ (p - 2))

/-- Definitional formula for `discreteBdgConst`. -/
theorem discreteBdgConst_def (p : ℝ) :
    discreteBdgConst p =
      if p < 2 then 189 + 360 / (2 - p)
      else if p = 2 then 4
      else 2 * ((16 * (2 : ℝ) ^ (p / 2)) ^ p +
        (16 * (2 : ℝ) ^ p * (p / (p - 2))) ^ (p / 2) * (2 : ℝ) ^ (p - 2)) :=
  (rfl)

/-- At exponent $p = 2$, the BDG constant simplifies to Doob's $L^2$ constant $4$. -/
@[simp, grind =]
theorem discreteBdgConst_two : discreteBdgConst 2 = 4 := by simp [discreteBdgConst_def]

/-- The explicit discrete BDG constant is strictly positive for every real $p$. -/
theorem discreteBdgConst_pos (p : ℝ) : 0 < discreteBdgConst p := by
  rw [discreteBdgConst_def]; split_ifs with h1 h2
  · have : 0 < 2 - p := sub_pos.mpr h1; positivity
  · norm_num
  · have : 0 < p - 2 := sub_pos.mpr (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2))
    have : 0 < p := by linarith
    positivity

private lemma add_rpow_le_two_rpow_mul {p a b : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := by
  have hconv := (convexOn_rpow hp).2 (mem_Ici.mpr ha) (mem_Ici.mpr hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  rw [show (1 / 2 : ℝ) * a + 1 / 2 * b = (a + b) / 2 by ring,
    Real.div_rpow (add_nonneg ha hb) zero_le_two] at hconv
  have h2pos : (0 : ℝ) < 2 ^ p := Real.rpow_pos_of_pos two_pos p
  have hmul := mul_le_mul_of_nonneg_left hconv h2pos.le
  rw [mul_div_cancel₀ _ h2pos.ne',
    show (2 : ℝ) ^ p * (1 / 2 * a ^ p + 1 / 2 * b ^ p) = 2 ^ (p - 1) * (a ^ p + b ^ p) by
      rw [Real.rpow_sub two_pos, Real.rpow_one]; ring] at hmul
  exact hmul

private lemma add_three_rpow_le {p a b c : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b + c) ^ p ≤ 3 ^ p * (a ^ p + b ^ p + c ^ p) := by
  set m := max (max a b) c
  have hm : 0 ≤ m := ha.trans ((le_max_left a b).trans (le_max_left _ c))
  have hmp : m ^ p ≤ a ^ p + b ^ p + c ^ p := by
    have := Real.rpow_nonneg ha p; have := Real.rpow_nonneg hb p; have := Real.rpow_nonneg hc p
    rcases le_total (max a b) c with h1 | h1
    · rw [show m = c from max_eq_right h1]; linarith
    · rw [show m = max a b from max_eq_left h1]
      rcases le_total a b with h2 | h2 <;> [rw [max_eq_right h2]; rw [max_eq_left h2]] <;> linarith
  have h3m : a + b + c ≤ 3 * m := by
    linarith [le_trans (le_max_left a b) (le_max_left _ c),
      le_trans (le_max_right a b) (le_max_left _ c), le_max_right (max a b) c]
  exact (Real.rpow_le_rpow (by linarith) h3m hp).trans
    (by rw [Real.mul_rpow (by norm_num) hm]; gcongr)

private lemma young_sq_rpow_sub_two {p C u v : ℝ} (hp : 2 < p) (hC : 0 < C)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    C * (v ^ 2 * u ^ (p - 2)) ≤ C ^ (p / 2) * (2 : ℝ) ^ (p - 2) * v ^ p + (1 / 4) * u ^ p := by
  have hp0 : 0 < p := by linarith
  have hpm2 : 0 < p - 2 := sub_pos.mpr hp
  set a : ℝ := C * (4 : ℝ) ^ ((p - 2) / p) * v ^ 2
  set b : ℝ := (4 : ℝ) ^ (-((p - 2) / p)) * u ^ (p - 2)
  have hconj : (p / 2).HolderConjugate (p / (p - 2)) :=
    Real.holderConjugate_iff.mpr ⟨by linarith, by field_simp [hp0.ne', hpm2.ne']; ring⟩
  have hy := Real.young_inequality_of_nonneg (by positivity : 0 ≤ a) (by positivity : 0 ≤ b) hconj
  have hab : a * b = C * (v ^ 2 * u ^ (p - 2)) := by
    have h4 : (4 : ℝ) ^ ((p - 2) / p) * (4 : ℝ) ^ (-((p - 2) / p)) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4), add_neg_cancel, Real.rpow_zero]
    dsimp only [a, b]; linear_combination C * (v ^ 2 * u ^ (p - 2)) * h4
  have ha_pow : a ^ (p / 2) / (p / 2) ≤ C ^ (p / 2) * (2 : ℝ) ^ (p - 2) * v ^ p :=
    (div_le_self (by positivity) (by linarith)).trans (le_of_eq (by
      dsimp only [a]
      rw [Real.mul_rpow (by positivity) (sq_nonneg _), Real.mul_rpow hC.le (by positivity),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
        show (p - 2) / p * (p / 2) = (p - 2) / 2 by field_simp [hp0.ne'],
        show (4 : ℝ) ^ ((p - 2) / 2) = (2 : ℝ) ^ (p - 2) by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]; congr 1; ring,
        ← Real.rpow_natCast v 2, ← Real.rpow_mul hv,
        show ((2 : ℕ) : ℝ) * (p / 2) = p by push_cast; ring]))
  have hb_pow : b ^ (p / (p - 2)) / (p / (p - 2)) ≤ (1 / 4) * u ^ p :=
    (div_le_self (by positivity) ((one_le_div hpm2).mpr (by linarith))).trans (le_of_eq (by
      dsimp only [b]
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hu _),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
        show -((p - 2) / p) * (p / (p - 2)) = -1 by field_simp [hp0.ne', hpm2.ne'],
        Real.rpow_neg_one, one_div, ← Real.rpow_mul hu,
        show (p - 2) * (p / (p - 2)) = p by field_simp [hpm2.ne']]))
  linarith

private lemma lintegral_min_sq_le {p x : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) (hx : 0 ≤ x) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (4 * p * t ^ (p - 3) * min (x ^ 2) (5 * t ^ 2)) ≤
      ENNReal.ofReal (40 / (2 - p) * x ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1; have h2p : 0 < 2 - p := sub_pos.mpr hp2
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [fun t : ℝ ↦ min_eq_left (by positivity : (0 : ℝ) ≤ 5 * t ^ 2), Real.zero_rpow hp0.ne']
  set c : ℝ := x / Real.sqrt 5
  have hc_pos : 0 < c := div_pos hx_pos (Real.sqrt_pos.mpr (by norm_num))
  have hx_eq : x ^ 2 = 5 * c ^ 2 := by
    dsimp only [c]; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; field_simp
  let g : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (4 * p * t ^ (p - 3) * min (x ^ 2) (5 * t ^ 2))
  change ∫⁻ t in Ioi (0 : ℝ), g t ≤ _
  rw [(Ioc_union_Ioi_eq_Ioi hc_pos.le).symm,
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  have h1 : ∫⁻ t in Ioc (0 : ℝ) c, g t = ENNReal.ofReal (20 * c ^ p) := by
    rw [show ∫⁻ t in Ioc (0 : ℝ) c, g t = ∫⁻ t in Ioc (0 : ℝ) c,
          ENNReal.ofReal (20 * p * t ^ (p - 1)) from
        setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
          dsimp only [g]
          rw [min_eq_right (hx_eq ▸ mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ ht.1.le ht.2 2) (by norm_num))]
          have hpow : t ^ (p - 3) * t ^ 2 = t ^ (p - 1) := by
            rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht.1]; congr 1; norm_num; ring
          congr 1; linear_combination 20 * p * hpow,
      ← ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1)).const_mul _).1
        (by filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
            exact mul_nonneg (by positivity) (Real.rpow_nonneg ht.1.le _)),
      ← intervalIntegral.integral_of_le hc_pos.le, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < p - 1)),
      show p - 1 + 1 = p by ring, Real.zero_rpow hp0.ne', sub_zero]
    congr 1; field_simp [hp0.ne']
  have h2 : ∫⁻ t in Ioi c, g t = ENNReal.ofReal (20 * p / (2 - p) * c ^ p) := by
    rw [show ∫⁻ t in Ioi c, g t = ∫⁻ t in Ioi c, ENNReal.ofReal (4 * p * x ^ 2 * t ^ (p - 3)) from
        setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
          dsimp only [g]; rw [min_eq_left (by rw [hx_eq]; gcongr; exact ht.le)]; congr 1; ring,
      ← ofReal_integral_eq_lintegral_ofReal
        ((integrableOn_Ioi_rpow_of_lt (by linarith : p - 3 < -1) hc_pos).const_mul _)
        (by filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
            exact mul_nonneg (by positivity) (Real.rpow_nonneg (hc_pos.trans ht).le _)),
      integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : p - 3 < -1) hc_pos]
    congr 1
    have hpow : c ^ 2 * c ^ (p - 3 + 1) = c ^ p := by
      rw [← Real.rpow_natCast c 2, ← Real.rpow_add hc_pos]; congr 1; norm_num; ring
    rw [hx_eq, show 4 * p * (5 * c ^ 2) * (-c ^ (p - 3 + 1) / (p - 3 + 1)) =
      20 * p / (2 - p) * (c ^ 2 * c ^ (p - 3 + 1)) by
        rw [show p - 3 + 1 = -(2 - p) by ring]; field_simp [h2p.ne']; ring, hpow]
  rw [h1, h2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show 20 * c ^ p + 20 * p / (2 - p) * c ^ p = 40 / (2 - p) * c ^ p by
    field_simp [h2p.ne']; ring]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hc_pos.le
    (div_le_self hx_pos.le (by rw [Real.le_sqrt zero_le_one (by norm_num)]; norm_num)) hp0.le)
    (by positivity)

end ConstantsAndScalarHelpers

/-! ### Horizon stopping, pathwise bounds, and $L^2$ maximal-variation estimates -/

section InternalHelpers

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

private lemma stronglyAdapted_abs {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X) :
    StronglyAdapted ℱ (fun k ω ↦ |X k ω|) :=
  fun k ↦ continuous_abs.comp_stronglyMeasurable (hX k)

private lemma martingale_stopped_sub_zero [SigmaFiniteFiltration μ ℱ]
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (N : ℕ) :
    Martingale (fun n ω ↦ M (min n N) ω - M 0 ω) ℱ μ := by
  refine Martingale.sub ⟨fun n ↦ (hM.stronglyMeasurable (min n N)).mono (ℱ.mono (min_le_left n N)),
    fun s t hst ↦ ?_⟩ ⟨fun n ↦ (hM.stronglyMeasurable 0).mono (ℱ.mono (Nat.zero_le n)),
      fun s _ _ ↦ (condExp_of_stronglyMeasurable (ℱ.le s)
        ((hM.stronglyMeasurable 0).mono (ℱ.mono (Nat.zero_le s))) (hM.integrable 0)).eventuallyEq⟩
  dsimp only
  by_cases hs : s ≤ N
  · rw [min_eq_left hs]; exact hM.condExp_ae_eq (le_min hst hs)
  · have hN : N < s := not_le.mp hs
    rw [min_eq_right hN.le, min_eq_right (hN.le.trans hst)]
    exact (condExp_of_stronglyMeasurable (ℱ.le s)
      ((hM.stronglyMeasurable N).mono (ℱ.mono hN.le)) (hM.integrable N)).eventuallyEq

private lemma quadraticVariation_stopped_sub_zero (M : ℕ → Ω → ℝ) (N : ℕ) {n : ℕ} (hn : n ≤ N)
    (ω : Ω) :
    quadraticVariation (fun k ω' ↦ M (min k N) ω' - M 0 ω') n ω = quadraticVariation M n ω := by
  simp only [quadraticVariation_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k + 1 ≤ N := (Finset.mem_range.mp hk).trans_le hn
  rw [min_eq_left hkN, min_eq_left (Nat.le_of_succ_le hkN), sub_sub_sub_cancel_right]

private lemma abs_sub_le_sqrt_quadraticVariation (M : ℕ → Ω → ℝ) {k N : ℕ} (hk : k < N) (ω : Ω) :
    |M (k + 1) ω - M k ω| ≤ Real.sqrt (quadraticVariation M N ω) := by
  rw [← Real.sqrt_sq (abs_nonneg _), quadraticVariation_def]
  exact Real.sqrt_le_sqrt (by
    simpa only [Real.norm_eq_abs] using
      Finset.single_le_sum (f := fun j ↦ ‖M (j + 1) ω - M j ω‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr hk))

private lemma partialSups_abs_le_mul_sqrt_quadraticVariation (M : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω)
    (hM0 : M 0 ω = 0) :
    partialSups (fun k ω' ↦ |M k ω'|) N ω ≤ (N : ℝ) * Real.sqrt (quadraticVariation M N ω) := by
  rw [Pi.partialSups_apply]
  refine partialSups_le _ _ _ fun n hn ↦ ?_
  rw [show M n ω = ∑ k ∈ Finset.range n, (M (k + 1) ω - M k ω) by
    rw [Finset.sum_range_sub (fun k ↦ M k ω) n, hM0, sub_zero]]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k hk ↦
    abs_sub_le_sqrt_quadraticVariation M ((Finset.mem_range.mp hk).trans_le hn) ω).trans (by
      simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (Real.sqrt_nonneg _)))

private lemma sqrt_quadraticVariation_rpow_eq (M : ℕ → Ω → ℝ) (N : ℕ) (p : ℝ) (ω : Ω) :
    Real.sqrt (quadraticVariation M N ω) ^ p = quadraticVariation M N ω ^ (p / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (quadraticVariation_nonneg M N ω)]; congr 1; ring

private lemma memLp_sqrt_quadraticVariation {M : ℕ → Ω → ℝ} {p : ℝ}
    (hM : Martingale M ℱ μ) (hp : 1 ≤ p) (N : ℕ)
    (hquad : Integrable (fun ω ↦ quadraticVariation M N ω ^ (p / 2)) μ) :
    MemLp (fun ω ↦ Real.sqrt (quadraticVariation M N ω)) (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine (integrable_norm_rpow_iff (Real.continuous_sqrt.comp_stronglyMeasurable
    ((hM.stronglyAdapted.quadraticVariation N).mono (ℱ.le N))).aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top).mp ?_
  rw [ENNReal.toReal_ofReal hp0.le]
  exact hquad.congr (.of_forall fun ω ↦ by
    dsimp only; rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), sqrt_quadraticVariation_rpow_eq])

private lemma integrable_partialSups_abs_rpow_of_zero {M : ℕ → Ω → ℝ} {p : ℝ}
    (hM : Martingale M ℱ μ) (hM0 : ∀ ω, M 0 ω = 0) (hp : 1 ≤ p) (N : ℕ)
    (hquad : Integrable (fun ω ↦ quadraticVariation M N ω ^ (p / 2)) μ) :
    Integrable (fun ω ↦ partialSups (fun k ω' ↦ |M k ω'|) N ω ^ p) μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hnn : ∀ ω, 0 ≤ partialSups (fun k ω' ↦ |M k ω'|) N ω := fun ω ↦
    (abs_nonneg _).trans (le_partialSups_of_le (fun k ω' ↦ |M k ω'|) (Nat.zero_le N) ω)
  have hLp : MemLp (partialSups (fun k ω' ↦ |M k ω'|) N) (ENNReal.ofReal p) μ :=
    ((memLp_sqrt_quadraticVariation hM hp N hquad).const_mul (N : ℝ)).mono'
      (((stronglyAdapted_abs hM.stronglyAdapted).partialSups N).mono (ℱ.le N)).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hnn ω)]
        exact partialSups_abs_le_mul_sqrt_quadraticVariation M N ω (hM0 ω))
  have h1 := (integrable_norm_rpow_iff hLp.aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top).mpr hLp
  rw [ENNReal.toReal_ofReal hp0.le] at h1
  exact h1.congr (.of_forall fun ω ↦ by dsimp only; rw [Real.norm_of_nonneg (hnn ω)])

private lemma integral_sq_partialSups_abs_le_four_quadraticVariation [IsFiniteMeasure μ]
    {Y : ℕ → Ω → ℝ} (hY : Martingale Y ℱ μ) (hY0 : ∀ ω, Y 0 ω = 0)
    (hL2 : ∀ n, MemLp (Y n) 2 μ) (N : ℕ) :
    ∫ ω, partialSups (fun k ω' ↦ |Y k ω'|) N ω ^ 2 ∂μ ≤
      4 * ∫ ω, quadraticVariation Y N ω ∂μ := by
  have hdoob := hY.integral_rpow_partialSups_norm_le N one_lt_two
    ((show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num).symm ▸ hL2 N)
  have hpyth := hY.integral_norm_sq_eq_add_quadraticVariation hL2 N
  simp only [hY0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero, zero_add] at hpyth
  rw [show ((2 : ℝ) / (2 - 1)) ^ (2 : ℝ) = 4 by norm_num] at hdoob
  have hL : (fun ω ↦ partialSups (fun k ω' ↦ |Y k ω'|) N ω ^ 2) =
      fun ω ↦ partialSups (fun k ω' ↦ ‖Y k ω'‖) N ω ^ (2 : ℝ) := by
    ext ω; simp only [Pi.partialSups_apply, Real.norm_eq_abs, ← Real.rpow_natCast, Nat.cast_ofNat]
  rw [hL, ← hpyth]
  simpa only [show (fun ω ↦ ‖Y N ω‖ ^ (2 : ℝ)) = fun ω ↦ ‖Y N ω‖ ^ 2 by
    ext ω; simp only [← Real.rpow_natCast, Nat.cast_ofNat]] using hdoob

private lemma markov_partialSups_abs_sq_le [IsFiniteMeasure μ]
    {Y : ℕ → Ω → ℝ} (hY : Martingale Y ℱ μ) (hY0 : ∀ ω, Y 0 ω = 0)
    (hL2 : ∀ n, MemLp (Y n) 2 μ) (N : ℕ) {a : ℝ} (ha : 0 < a) :
    ENNReal.ofReal (a ^ 2) * μ {ω | a < partialSups (fun k ω' ↦ |Y k ω'|) N ω} ≤
      ENNReal.ofReal (4 * ∫ ω, quadraticVariation Y N ω ∂μ) := by
  let Ystar : Ω → ℝ := partialSups (fun k ω' ↦ |Y k ω'|) N
  have hYstar_sm : StronglyMeasurable Ystar :=
    ((stronglyAdapted_abs hY.stronglyAdapted).partialSups N).mono (ℱ.le N)
  have hYstar_sq_int : Integrable (fun ω ↦ Ystar ω ^ 2) μ :=
    ((hY.memLp_partialSups_norm one_le_two (hL2 N)).ae_eq (.of_forall fun ω ↦ by
      simp only [Ystar, Pi.partialSups_apply, Real.norm_eq_abs])).integrable_sq
  have hmarkov : ENNReal.ofReal (a ^ 2) * μ {ω | a < Ystar ω} ≤
      ∫⁻ ω, ENNReal.ofReal (Ystar ω ^ 2) ∂μ := by
    rw [← setLIntegral_const]
    exact (setLIntegral_mono' (measurableSet_lt measurable_const hYstar_sm.measurable) fun ω hω ↦
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ha.le (le_of_lt hω) 2)).trans
        (setLIntegral_le_lintegral _ _)
  rw [← ofReal_integral_eq_lintegral_ofReal hYstar_sq_int (.of_forall fun _ ↦ sq_nonneg _)]
    at hmarkov
  exact hmarkov.trans (ENNReal.ofReal_le_ofReal
    (integral_sq_partialSups_abs_le_four_quadraticVariation hY hY0 hL2 N))

private lemma lintegral_meas_lt_mul_scale {f : Ω → ℝ} {c p : ℝ}
    (hc : 0 < c) (hp : 0 < p) (hf_nn : ∀ ω, 0 ≤ f ω) (hf_meas : Measurable f) :
    ENNReal.ofReal p *
        ∫⁻ t in Ioi (0 : ℝ), μ {ω | c * t < f ω} * ENNReal.ofReal (t ^ (p - 1)) =
      ENNReal.ofReal ((1 / c) ^ p) * ∫⁻ ω, ENNReal.ofReal (f ω ^ p) ∂μ := by
  have heq := lintegral_rpow_eq_lintegral_meas_lt_mul μ (f := fun ω ↦ f ω / c)
    (.of_forall fun ω ↦ div_nonneg (hf_nn ω) hc.le) (hf_meas.div_const c).aemeasurable hp
  simp_rw [show ∀ t : ℝ, {ω | t < f ω / c} = {ω | c * t < f ω} from fun t ↦ by
    ext ω; simp only [Set.mem_ofPred_eq]; rw [lt_div_iff₀ hc, mul_comm]] at heq
  rw [← heq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun ω ↦ by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (hf_nn ω)]
    congr 2; ring

private lemma integral_sub_condExp_sq_le [IsFiniteMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ m0) {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    ∫ ω, (X ω - μ[X | m] ω) ^ 2 ∂μ ≤ ∫ ω, X ω ^ 2 ∂μ := by
  set Y : Ω → ℝ := μ[X | m]
  have hY : MemLp Y 2 μ := hX.condExp one_le_two
  have hcross : Integrable (fun ω ↦ Y ω * (X ω - Y ω)) μ := hY.integrable_mul (hX.sub hY)
  have hcross_zero : ∫ ω, Y ω * (X ω - Y ω) ∂μ = 0 :=
    (integral_condExp hm).symm.trans (integral_eq_zero_of_ae (by
      have hpull := condExp_mul_of_stronglyMeasurable_left (m := m) (f := Y) (g := X - Y)
        stronglyMeasurable_condExp hcross ((hX.integrable one_le_two).sub integrable_condExp)
      have hceY : μ[Y | m] = Y :=
        condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp integrable_condExp
      filter_upwards [hpull,
        condExp_sub (hX.integrable one_le_two) (integrable_condExp (m := m) (f := X)) m]
        with ω hp hsub
      change μ[Y * (X - Y) | m] ω = 0
      rw [hp, Pi.mul_apply, hsub, Pi.sub_apply, hceY, sub_self, mul_zero]))
  have h1 : Integrable (fun ω ↦ (X ω - Y ω) ^ 2) μ := (hX.sub hY).integrable_sq
  have h2 : Integrable (fun ω ↦ 2 * (Y ω * (X ω - Y ω))) μ := hcross.const_mul 2
  have h12 : Integrable (fun ω ↦ (X ω - Y ω) ^ 2 + 2 * (Y ω * (X ω - Y ω))) μ := h1.add h2
  have heq : ∫ ω, X ω ^ 2 ∂μ = ∫ ω, (X ω - Y ω) ^ 2 ∂μ + ∫ ω, Y ω ^ 2 ∂μ := by
    rw [show ∫ ω, X ω ^ 2 ∂μ = ∫ ω, (((X ω - Y ω) ^ 2 + 2 * (Y ω * (X ω - Y ω))) + Y ω ^ 2) ∂μ
        from integral_congr_ae (.of_forall fun _ ↦ by ring),
      integral_add h12 hY.integrable_sq, integral_add h1 h2, integral_const_mul,
      hcross_zero]; ring
  linarith [integral_nonneg (μ := μ) fun ω ↦ sq_nonneg (Y ω)]

end InternalHelpers

/-! ### Case $p > 2$: Good-$\lambda$ inequality via predictable martingale transform -/

section CaseGtTwo

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

private lemma bdg_gt_two_tail_sub {M : ℕ → Ω → ℝ} (hM0 : ∀ ω, M 0 ω = 0) (N : ℕ)
    {δ t : ℝ} (ht : 0 < t) :
    let A : ℕ → Set Ω := fun k ↦
      {ω | t < partialSups (fun j ω' ↦ |M j ω'|) k ω ∧ quadraticVariation M k ω ≤ (δ * t) ^ 2}
    let H : ℕ → Ω → ℝ := fun n ω ↦ match n with | 0 => 0 | k + 1 => (A k).indicator 1 ω
    {ω | 2 * t < partialSups (fun k ω' ↦ |M k ω'|) N ω} ⊆
      {ω | δ * t < Real.sqrt (quadraticVariation M N ω)} ∪
        {ω | (1 - δ) * t < partialSups (fun k ω' ↦ |martingaleTransform H M k ω'|) N ω} := by
  intro A H ω hUω
  have hUω' : 2 * t < partialSups (fun k ω' ↦ |M k ω'|) N ω := hUω
  by_cases hVω : δ * t < Real.sqrt (quadraticVariation M N ω)
  · exact Or.inl hVω
  right
  have hV_le : Real.sqrt (quadraticVariation M N ω) ≤ δ * t := not_lt.mp hVω
  have hqv_le : quadraticVariation M N ω ≤ (δ * t) ^ 2 := by
    simpa only [Real.sq_sqrt (quadraticVariation_nonneg M N ω)] using
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hV_le 2
  classical
  have hex : ∃ m, t < partialSups (fun j ω' ↦ |M j ω'|) m ω := ⟨N, by linarith⟩
  let m := Nat.find hex
  have hm_spec : t < partialSups (fun j ω' ↦ |M j ω'|) m ω := Nat.find_spec hex
  have hm_min : ∀ k < m, partialSups (fun j ω' ↦ |M j ω'|) k ω ≤ t :=
    fun k hk ↦ not_lt.mp (Nat.find_min hex hk)
  have hm_le_N : m ≤ N := Nat.find_min' hex (by linarith)
  have hm_pos : 0 < m := by
    by_contra hm0
    rw [show m = 0 by omega, Pi.partialSups_apply, partialSups_zero, hM0 ω, abs_zero] at hm_spec
    linarith
  have hY_eq : ∀ n, m ≤ n → n ≤ N →
      martingaleTransform H M n ω = M n ω - M m ω := fun n hmn hnN ↦ by
    induction n, hmn using Nat.le_induction with
    | base =>
      simp only [martingaleTransform_def, sub_self]
      exact Finset.sum_eq_zero fun k hk ↦ by
        have : ω ∉ A k := fun h ↦ not_lt.mpr (hm_min k (Finset.mem_range.mp hk)) h.1
        simp [H, this]
    | succ k hmk ih =>
      rw [martingaleTransform_succ, ih (Nat.le_of_succ_le hnN)]
      have hmem : ω ∈ A k :=
        ⟨hm_spec.trans_le (by simpa only [Pi.partialSups_apply] using
            (partialSups (fun j ↦ |M j ω|)).monotone hmk),
          (monotone_quadraticVariation M ω (Nat.le_of_succ_le hnN)).trans hqv_le⟩
      simp [H, hmem]
  have hMm_le : |M m ω| ≤ (1 + δ) * t := by
    have hm1 : m - 1 < m := Nat.sub_lt hm_pos Nat.one_pos
    have hprev := (le_partialSups_of_le (fun j ω' ↦ |M j ω'|) le_rfl ω).trans (hm_min _ hm1)
    have hjump : |M m ω - M (m - 1) ω| ≤ δ * t := by
      have hj := abs_sub_le_sqrt_quadraticVariation M (hm1.trans_le hm_le_N) ω
      rw [Nat.sub_add_cancel hm_pos] at hj; exact hj.trans hV_le
    linarith [show |M m ω| ≤ |M (m - 1) ω| + |M m ω - M (m - 1) ω| by
      simpa only [add_sub_cancel] using abs_add_le (M (m - 1) ω) (M m ω - M (m - 1) ω)]
  obtain ⟨n, hn, heq⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_Iic (fun j ↦ |M j ω|)
  have hnN : n ≤ N := Finset.mem_Iic.mp hn
  have hn_gt : 2 * t < |M n ω| := by
    rw [Pi.partialSups_apply, partialSups_apply, heq] at hUω'; exact hUω'
  have hmn : m ≤ n := by
    by_contra hlt
    linarith [(le_partialSups_of_le (fun j ω' ↦ |M j ω'|) le_rfl ω).trans
      (hm_min n (not_le.mp hlt))]
  have hYn_gt : (1 - δ) * t < |martingaleTransform H M n ω| := by
    rw [hY_eq n hmn hnN]
    linarith [show |M n ω| ≤ |M n ω - M m ω| + |M m ω| by
      simpa only [sub_add_cancel] using abs_add_le (M n ω - M m ω) (M m ω)]
  exact hYn_gt.trans_le (le_partialSups_of_le (fun k ω' ↦ |martingaleTransform H M k ω'|) hnN ω)

private lemma bdg_gt_two_tail [IsFiniteMeasure μ]
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (hM0 : ∀ ω, M 0 ω = 0)
    (N : ℕ) (hM_L2 : ∀ n, MemLp (M n) 2 μ)
    {δ t : ℝ} (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2) (ht : 0 < t) :
    μ {ω | 2 * t < partialSups (fun k ω' ↦ |M k ω'|) N ω} ≤
      μ {ω | δ * t < Real.sqrt (quadraticVariation M N ω)} +
      ENNReal.ofReal (16 * δ ^ 2) * μ {ω | t < partialSups (fun k ω' ↦ |M k ω'|) N ω} +
      ENNReal.ofReal (16 / t ^ 2) *
        ∫⁻ ω in {ω | t < partialSups (fun k ω' ↦ |M k ω'|) N ω},
          ENNReal.ofReal (quadraticVariation M N ω) ∂μ := by
  let U : Ω → ℝ := partialSups (fun k ω' ↦ |M k ω'|) N
  let A : ℕ → Set Ω := fun k ↦
    {ω | t < partialSups (fun j ω' ↦ |M j ω'|) k ω ∧ quadraticVariation M k ω ≤ (δ * t) ^ 2}
  let H : ℕ → Ω → ℝ := fun n ω ↦ match n with | 0 => 0 | k + 1 => (A k).indicator 1 ω
  have hH_sm : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1)) := fun k ↦
    stronglyMeasurable_const.indicator
      ((measurableSet_lt measurable_const
        ((stronglyAdapted_abs hM.stronglyAdapted).partialSups k).measurable).inter
        (measurableSet_le (hM.stronglyAdapted.quadraticVariation k).measurable measurable_const))
  have hH_le1 : ∀ k ω, |H (k + 1) ω| ≤ 1 := fun k ω ↦ by
    dsimp only [H]; by_cases h : ω ∈ A k <;> simp [h]
  let Y : ℕ → Ω → ℝ := martingaleTransform H M
  have hY_mg := hM.martingaleTransform_of_bdd hH_sm fun k ↦ .of_forall (hH_le1 k)
  have hY_L2 : ∀ n, MemLp (Y n) 2 μ := Martingale.memLp_two_martingaleTransform fun k ↦
    ((hM_L2 (k + 1)).sub (hM_L2 k)).mono
      ((((hH_sm k).mono (ℱ.le k)).smul (((hM.stronglyMeasurable (k + 1)).mono (ℱ.le (k + 1))).sub
        ((hM.stronglyMeasurable k).mono (ℱ.le k)))).aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        simp only [smul_eq_mul, Pi.sub_apply, Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hH_le1 k ω))
  have hqvY_le : ∀ ω, quadraticVariation Y N ω ≤
      {ω' | t < U ω'}.indicator (fun ω' ↦ (δ * t) ^ 2 + quadraticVariation M N ω') ω := fun ω ↦ by
    rw [quadraticVariation_martingaleTransform]
    by_cases hUω : t < U ω
    · rw [Set.indicator_of_mem hUω]
      let K : Finset ℕ := (Finset.range N).filter fun k ↦ ω ∈ A k
      rw [show ∑ k ∈ Finset.range N, H (k + 1) ω ^ 2 * ‖M (k + 1) ω - M k ω‖ ^ 2 =
          ∑ k ∈ K, ‖M (k + 1) ω - M k ω‖ ^ 2 by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun k _ ↦ by
          dsimp only [H]; by_cases h : ω ∈ A k <;> simp [h]]
      rcases K.eq_empty_or_nonempty with hK | hKne
      · rw [hK, Finset.sum_empty]; exact add_nonneg (sq_nonneg _) (quadraticVariation_nonneg M N ω)
      · set kstar := K.max' hKne; have hkstar := Finset.max'_mem K hKne
        have h1 : ∑ k ∈ K, ‖M (k + 1) ω - M k ω‖ ^ 2 ≤ quadraticVariation M (kstar + 1) ω := by
          rw [quadraticVariation_def]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' K k hk)))
            fun _ _ _ ↦ sq_nonneg _
        rw [quadraticVariation_succ] at h1
        have hjump_sq : ‖M (kstar + 1) ω - M kstar ω‖ ^ 2 ≤ quadraticVariation M N ω := by
          rw [quadraticVariation_def]
          exact Finset.single_le_sum (f := fun j ↦ ‖M (j + 1) ω - M j ω‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_filter.mp hkstar).1
        linarith [(Finset.mem_filter.mp hkstar).2.2]
    · rw [Set.indicator_of_notMem hUω]
      exact le_of_eq (Finset.sum_eq_zero fun k hk ↦ by
        have : ω ∉ A k := fun hmem ↦ hUω (hmem.1.trans_le (by
          simpa only [U, Pi.partialSups_apply] using
            (partialSups (fun j ↦ |M j ω|)).monotone (Finset.mem_range.mp hk).le))
        simp [H, this])
  have ha_pos : 0 < (1 - δ) * t := mul_pos (by linarith) ht
  have hqvY_int : Integrable (quadraticVariation Y N) μ := by
    rw [show quadraticVariation Y N = ∑ k ∈ Finset.range N, fun ω ↦ ‖Y (k + 1) ω - Y k ω‖ ^ 2 by
      ext ω; simp [quadraticVariation_def]]
    exact integrable_finsetSum' _ fun k _ ↦
      ((hY_L2 (k + 1)).sub (hY_L2 k)).integrable_norm_pow (by norm_num)
  have hU_mset : MeasurableSet {ω | t < U ω} := measurableSet_lt measurable_const
    (((stronglyAdapted_abs hM.stronglyAdapted).partialSups N).mono (ℱ.le N)).measurable
  have hmarkov := markov_partialSups_abs_sq_le hY_mg (fun ω ↦ martingaleTransform_zero H M ω)
    hY_L2 N ha_pos
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
    ofReal_integral_eq_lintegral_ofReal hqvY_int
      (.of_forall fun ω ↦ quadraticVariation_nonneg Y N ω)] at hmarkov
  have hlint_qv : ∫⁻ ω, ENNReal.ofReal (quadraticVariation Y N ω) ∂μ ≤
      ENNReal.ofReal ((δ * t) ^ 2) * μ {ω | t < U ω} +
      ∫⁻ ω in {ω | t < U ω}, ENNReal.ofReal (quadraticVariation M N ω) ∂μ :=
    (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hqvY_le ω)).trans (by
      rw [← setLIntegral_const, ← lintegral_add_left measurable_const,
        ← lintegral_indicator hU_mset]
      exact le_of_eq (lintegral_congr fun ω ↦ by
        by_cases h : ω ∈ {ω' | t < U ω'}
        · simp [h, ENNReal.ofReal_add (sq_nonneg _) (quadraticVariation_nonneg M N ω)]
        · simp [h]))
  have hinv_pos : 0 < (((1 - δ) * t) ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos ha_pos)
  have h4le : (((1 - δ) * t) ^ 2)⁻¹ * 4 ≤ 16 / t ^ 2 := by
    rw [inv_mul_eq_div, div_le_div_iff₀ (sq_pos_of_pos ha_pos) (sq_pos_of_pos ht)]
    nlinarith [sq_pos_of_pos ht, show ((1 - δ) * t) ^ 2 = (1 - δ) ^ 2 * t ^ 2 by ring,
      show (1 / 4 : ℝ) ≤ (1 - δ) ^ 2 by nlinarith]
  have h4dle : (((1 - δ) * t) ^ 2)⁻¹ * 4 * (δ * t) ^ 2 ≤ 16 * δ ^ 2 :=
    (mul_le_mul_of_nonneg_right h4le (sq_nonneg _)).trans (le_of_eq (by field_simp [ht.ne']))
  have hcheb : μ {ω | (1 - δ) * t < partialSups (fun k ω' ↦ |Y k ω'|) N ω} ≤
      ENNReal.ofReal (16 * δ ^ 2) * μ {ω | t < U ω} +
      ENNReal.ofReal (16 / t ^ 2) *
        ∫⁻ ω in {ω | t < U ω}, ENNReal.ofReal (quadraticVariation M N ω) ∂μ := by
    have hcomb : ENNReal.ofReal (((1 - δ) * t) ^ 2) *
          μ {ω | (1 - δ) * t < partialSups (fun k ω' ↦ |Y k ω'|) N ω} ≤
        ENNReal.ofReal 4 * (ENNReal.ofReal ((δ * t) ^ 2) * μ {ω | t < U ω} +
          ∫⁻ ω in {ω | t < U ω}, ENNReal.ofReal (quadraticVariation M N ω) ∂μ) :=
      hmarkov.trans (by gcongr)
    have hmul := mul_le_mul_right hcomb (ENNReal.ofReal (((1 - δ) * t) ^ 2)⁻¹)
    rw [← mul_assoc, ← ENNReal.ofReal_mul hinv_pos.le, inv_mul_cancel₀ (sq_pos_of_pos ha_pos).ne',
      ENNReal.ofReal_one, one_mul, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul hinv_pos.le, ← ENNReal.ofReal_mul (by positivity)] at hmul
    exact hmul.trans (by gcongr)
  exact ((measure_mono (bdg_gt_two_tail_sub hM0 N ht)).trans (measure_union_le _ _)).trans
    (by rw [add_assoc]; gcongr)

private lemma bdg_gt_two [IsFiniteMeasure μ]
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (hM0 : ∀ ω, M 0 ω = 0)
    (N : ℕ) (hstop : ∀ n, M n = M (min n N)) {p : ℝ} (hp : 2 < p)
    (hquad : Integrable (fun ω ↦ quadraticVariation M N ω ^ (p / 2)) μ) :
    ∫ ω, partialSups (fun k ω' ↦ |M k ω'|) N ω ^ p ∂μ ≤
      discreteBdgConst p * ∫ ω, quadraticVariation M N ω ^ (p / 2) ∂μ := by
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  have hpm2 : 0 < p - 2 := sub_pos.mpr hp
  let U : Ω → ℝ := partialSups (fun k ω' ↦ |M k ω'|) N
  let V : Ω → ℝ := fun ω ↦ Real.sqrt (quadraticVariation M N ω)
  have hU_nn : ∀ ω, 0 ≤ U ω := fun ω ↦
    (abs_nonneg _).trans (le_partialSups_of_le (fun k ω' ↦ |M k ω'|) (Nat.zero_le N) ω)
  have hV_nn : ∀ ω, 0 ≤ V ω := fun _ ↦ Real.sqrt_nonneg _
  have hU_sm : StronglyMeasurable U :=
    ((stronglyAdapted_abs hM.stronglyAdapted).partialSups N).mono (ℱ.le N)
  have hV_sm : StronglyMeasurable V := Real.continuous_sqrt.comp_stronglyMeasurable
    ((hM.stronglyAdapted.quadraticVariation N).mono (ℱ.le N))
  have hV_L2 : MemLp V 2 μ := (memLp_sqrt_quadraticVariation hM hp1 N hquad).mono_exponent (by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]; exact ENNReal.ofReal_le_ofReal hp.le)
  have hM_L2 : ∀ n, MemLp (M n) 2 μ := fun n ↦
    (hV_L2.const_mul (N : ℝ)).mono'
      ((hM.stronglyMeasurable n).mono (ℱ.le n)).aestronglyMeasurable (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, congrFun (hstop n) ω]
        exact (le_partialSups_of_le (fun k ω' ↦ |M k ω'|) (min_le_right n N) ω).trans
          (partialSups_abs_le_mul_sqrt_quadraticVariation M N ω (hM0 ω)))
  set δ : ℝ := 1 / (8 * (2 : ℝ) ^ (p / 2))
  have hδ_pos : 0 < δ := by positivity
  have hδ_half : δ ≤ 1 / 2 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (p / 2) := Real.one_le_rpow one_le_two (by positivity)
    dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
  let ν : Measure Ω := μ.withDensity (fun ω ↦ ENNReal.ofReal (quadraticVariation M N ω))
  set LU := ∫⁻ ω, ENNReal.ofReal (U ω ^ p) ∂μ; set LV := ∫⁻ ω, ENNReal.ofReal (V ω ^ p) ∂μ
  set L3 := ∫⁻ ω, ENNReal.ofReal (V ω ^ 2 * U ω ^ (p - 2)) ∂μ
  have hT3 : ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
      (ENNReal.ofReal (16 / t ^ 2) *
        ∫⁻ ω in {ω | t < U ω}, ENNReal.ofReal (quadraticVariation M N ω) ∂μ) *
        ENNReal.ofReal (t ^ (p - 1)) = ENNReal.ofReal (16 * p / (p - 2)) * L3 := by
    have hcongr : ∫⁻ t in Ioi (0 : ℝ),
        (ENNReal.ofReal (16 / t ^ 2) *
          ∫⁻ ω in {ω | t < U ω}, ENNReal.ofReal (quadraticVariation M N ω) ∂μ) *
          ENNReal.ofReal (t ^ (p - 1)) =
        ENNReal.ofReal (16 / (p - 2)) *
          (ENNReal.ofReal (p - 2) *
            ∫⁻ t in Ioi (0 : ℝ), ν {ω | t < U ω} * ENNReal.ofReal (t ^ (p - 2 - 1))) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hpm2.ne',
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [withDensity_apply _ (measurableSet_lt measurable_const hU_sm.measurable)]
      have hpow : 16 / t ^ 2 * t ^ (p - 1) = 16 * t ^ (p - 2 - 1) := by
        rw [div_mul_eq_mul_div, mul_div_assoc, ← Real.rpow_natCast t 2,
          ← Real.rpow_sub (mem_Ioi.mp ht)]; congr 2; norm_num; ring
      rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity), hpow,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16)]; ring
    rw [hcongr, ← lintegral_rpow_eq_lintegral_meas_lt_mul ν (.of_forall hU_nn)
        hU_sm.measurable.aemeasurable hpm2,
      lintegral_withDensity_eq_lintegral_mul _
        ((hM.stronglyAdapted.quadraticVariation N).mono (ℱ.le N)).measurable.ennreal_ofReal
        (hU_sm.measurable.pow_const (p - 2)).ennreal_ofReal,
      ← mul_assoc, ← ENNReal.ofReal_mul hp0.le, show p * (16 / (p - 2)) = 16 * p / (p - 2) by ring]
    congr 2 with ω; simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (quadraticVariation_nonneg M N ω),
      Real.sq_sqrt (quadraticVariation_nonneg M N ω)]
  have hm1 : AEMeasurable (fun t : ℝ ↦ μ {ω | δ * t < V ω} * ENNReal.ofReal (t ^ (p - 1)))
      (volume.restrict (Ioi 0)) :=
    ((Antitone.measurable fun _ _ hst ↦ measure_mono fun _ h ↦
        (mul_le_mul_of_nonneg_left hst hδ_pos.le).trans_lt h).mul
      (measurable_id.pow_const (p - 1)).ennreal_ofReal).aemeasurable
  have hm2 : AEMeasurable (fun t : ℝ ↦
      (ENNReal.ofReal (16 * δ ^ 2) * μ {ω | t < U ω}) * ENNReal.ofReal (t ^ (p - 1)))
      (volume.restrict (Ioi 0)) :=
    ((measurable_const.mul (Antitone.measurable fun _ _ hst ↦ measure_mono fun _ h ↦
        hst.trans_lt h)).mul (measurable_id.pow_const (p - 1)).ennreal_ofReal).aemeasurable
  have hlint : ENNReal.ofReal ((1 / 2) ^ p) * LU ≤ ENNReal.ofReal ((1 / δ) ^ p) * LV +
      ENNReal.ofReal (16 * δ ^ 2) * LU + ENNReal.ofReal (16 * p / (p - 2)) * L3 := by
    rw [← lintegral_meas_lt_mul_scale two_pos hp0 hU_nn hU_sm.measurable,
      ← lintegral_meas_lt_mul_scale hδ_pos hp0 hV_nn hV_sm.measurable, ← hT3]
    have hT2 : ENNReal.ofReal (16 * δ ^ 2) * LU = ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
        (ENNReal.ofReal (16 * δ ^ 2) * μ {ω | t < U ω}) * ENNReal.ofReal (t ^ (p - 1)) := by
      dsimp only [LU]
      rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ (.of_forall hU_nn)
          hU_sm.measurable.aemeasurable hp0, ← mul_assoc, mul_comm (ENNReal.ofReal (16 * δ ^ 2)),
        mul_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 2 with t; ring
    have hm12 : AEMeasurable (fun t : ℝ ↦ μ {ω | δ * t < V ω} * ENNReal.ofReal (t ^ (p - 1)) +
        (ENNReal.ofReal (16 * δ ^ 2) * μ {ω | t < U ω}) * ENNReal.ofReal (t ^ (p - 1)))
        (volume.restrict (Ioi 0)) := hm1.add hm2
    rw [hT2, ← mul_add, ← mul_add]; gcongr
    rw [← lintegral_add_left' hm1, ← lintegral_add_left' hm12]
    exact setLIntegral_mono' measurableSet_Ioi fun t ht ↦ by
      have := bdg_gt_two_tail hM hM0 N hM_L2 hδ_pos hδ_half (mem_Ioi.mp ht)
      rw [← add_mul, ← add_mul]; gcongr
  set C3 : ℝ := 16 * (2 : ℝ) ^ p * (p / (p - 2))
  have hC3_pos : 0 < C3 := by positivity
  have hmul2p : LU ≤ ENNReal.ofReal ((16 * (2 : ℝ) ^ (p / 2)) ^ p) * LV +
      ENNReal.ofReal (1 / 4) * LU + ENNReal.ofReal C3 * L3 := by
    have hstep := mul_le_mul_right hlint (ENNReal.ofReal ((2 : ℝ) ^ p))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← Real.mul_rpow (by norm_num) (by norm_num), show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      Real.one_rpow, ENNReal.ofReal_one, one_mul, mul_add, mul_add, ← mul_assoc, ← mul_assoc,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)] at hstep
    have h16d : (2 : ℝ) ^ p * (16 * δ ^ 2) = 1 / 4 := by
      dsimp only [δ]
      rw [div_pow, one_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (p / 2)) 2,
        ← Real.rpow_mul zero_le_two, show p / 2 * (2 : ℕ) = p by norm_num]
      field_simp [(Real.rpow_pos_of_pos two_pos p).ne']; norm_num
    have h2d : (2 : ℝ) ^ p * (1 / δ) ^ p = (16 * (2 : ℝ) ^ (p / 2)) ^ p := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]; congr 1; dsimp only [δ]; field_simp; ring
    rwa [h16d, h2d, show (2 : ℝ) ^ p * (16 * p / (p - 2)) = C3 by dsimp only [C3]; ring] at hstep
  have hterm3 : ENNReal.ofReal C3 * L3 ≤
      ENNReal.ofReal (C3 ^ (p / 2) * (2 : ℝ) ^ (p - 2)) * LV + ENNReal.ofReal (1 / 4) * LU := by
    have hmV : AEMeasurable (fun ω ↦ ENNReal.ofReal (C3 ^ (p / 2) * (2 : ℝ) ^ (p - 2)) *
        ENNReal.ofReal (V ω ^ p)) μ :=
      (measurable_const.mul (hV_sm.measurable.pow_const p).ennreal_ofReal).aemeasurable
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left' hmV]
    refine lintegral_mono fun ω ↦ ?_
    rw [← ENNReal.ofReal_mul hC3_pos.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (mul_nonneg (by positivity) (Real.rpow_nonneg (hV_nn ω) p))
        (mul_nonneg (by norm_num) (Real.rpow_nonneg (hU_nn ω) p))]
    exact ENNReal.ofReal_le_ofReal (young_sq_rpow_sub_two hp hC3_pos (hU_nn ω) (hV_nn ω))
  have hfin : LU ≤ ENNReal.ofReal ((16 * (2 : ℝ) ^ (p / 2)) ^ p) * LV +
      ENNReal.ofReal (1 / 4) * LU +
      (ENNReal.ofReal (C3 ^ (p / 2) * (2 : ℝ) ^ (p - 2)) * LV + ENNReal.ofReal (1 / 4) * LU) :=
    hmul2p.trans (by gcongr)
  set IU : ℝ := ∫ ω, U ω ^ p ∂μ; set IV : ℝ := ∫ ω, V ω ^ p ∂μ
  have hIU_nn : 0 ≤ IU := integral_nonneg fun ω ↦ Real.rpow_nonneg (hU_nn ω) p
  have hIV_nn : 0 ≤ IV := integral_nonneg fun ω ↦ Real.rpow_nonneg (hV_nn ω) p
  have hLU : LU = ENNReal.ofReal IU := (ofReal_integral_eq_lintegral_ofReal
    (integrable_partialSups_abs_rpow_of_zero hM hM0 hp1 N hquad)
    (.of_forall fun ω ↦ Real.rpow_nonneg (hU_nn ω) p)).symm
  have hLV : LV = ENNReal.ofReal IV := (ofReal_integral_eq_lintegral_ofReal
    (hquad.congr (.of_forall fun ω ↦ (sqrt_quadraticVariation_rpow_eq M N p ω).symm))
    (.of_forall fun ω ↦ Real.rpow_nonneg (hV_nn ω) p)).symm
  rw [hLU, hLV, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at hfin
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfin
  rw [discreteBdgConst_def, ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr hp.le h).elim),
    ite_eq_right_iff.mpr (fun h ↦ (hp.ne' h).elim),
    show ∫ ω, quadraticVariation M N ω ^ (p / 2) ∂μ = IV from
      integral_congr_ae (.of_forall fun ω ↦ (sqrt_quadraticVariation_rpow_eq M N p ω).symm)]
  linarith

end CaseGtTwo

/-! ### Case $1 \le p < 2$: Davis decomposition and predictable quadratic-variation cutoff -/

section CaseLtTwo

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

/-- Running maximum of martingale jump magnitudes: $d_0^* = 0$,
$d_{k+1}^* = \max(d_k^*, |\Delta_k|)$. -/
private def jumpMax (M : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | k + 1, ω => max (jumpMax M k ω) |M (k + 1) ω - M k ω|

private lemma jumpMax_nonneg (M : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : 0 ≤ jumpMax M k ω := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (le_max_left _ _)

private lemma jumpMax_le_sqrt_quadraticVariation (M : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    jumpMax M k ω ≤ Real.sqrt (quadraticVariation M k ω) := by
  induction k with
  | zero => simp [jumpMax]
  | succ k ih =>
    refine max_le (ih.trans (Real.sqrt_le_sqrt (monotone_quadraticVariation M ω (Nat.le_succ k))))
      (abs_sub_le_sqrt_quadraticVariation M (Nat.lt_succ_self k) ω)

private lemma stronglyAdapted_jumpMax {M : ℕ → Ω → ℝ} (hM : StronglyAdapted ℱ M) :
    StronglyAdapted ℱ (jumpMax M) := by
  intro k
  induction k with
  | zero =>
    let _ : MeasurableSpace Ω := ℱ 0
    exact stronglyMeasurable_const
  | succ k ih =>
    let _ : MeasurableSpace Ω := ℱ (k + 1)
    exact (ih.mono (ℱ.mono (Nat.le_succ k))).sup
      (continuous_abs.comp_stronglyMeasurable
        ((hM (k + 1)).sub ((hM k).mono (ℱ.mono (Nat.le_succ k)))))

private lemma davis_good_tail [IsFiniteMeasure μ]
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (N : ℕ) {Δ' c : ℕ → Ω → ℝ}
    (hΔ'_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Δ' k)) (hΔ'_int : ∀ k, Integrable (Δ' k) μ)
    (hΔ'_le : ∀ k ω, |Δ' k ω| ≤ |M (k + 1) ω - M k ω|)
    (hΔ'_jump : ∀ k ω, |Δ' k ω| ≤ 2 * jumpMax M k ω)
    (hc_eq : ∀ k, c k =ᵐ[μ] -μ[Δ' k | ℱ k])
    (hMt_mg : Martingale (fun n ω ↦ ∑ k ∈ Finset.range n, (Δ' k ω + c k ω)) ℱ μ)
    {t : ℝ} (ht : 0 < t) :
    μ {ω | t < partialSups (fun k ω' ↦ |∑ j ∈ Finset.range k, (Δ' j ω' + c j ω')|) N ω} ≤
      μ {ω | t < Real.sqrt (quadraticVariation M N ω)} +
      ∫⁻ ω, ENNReal.ofReal (4 * min (quadraticVariation M N ω) (5 * t ^ 2) / t ^ 2) ∂μ := by
  let Mtilde : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, (Δ' k ω + c k ω)
  let H : ℕ → Ω → ℝ := fun n ω ↦
    match n with | 0 => 0 | k + 1 => {ω' | quadraticVariation M k ω' ≤ t ^ 2}.indicator 1 ω
  have hH_sm : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1)) := fun k ↦
    stronglyMeasurable_const.indicator
      (measurableSet_le (hM.stronglyAdapted.quadraticVariation k).measurable measurable_const)
  have hH_le1 : ∀ k ω, |H (k + 1) ω| ≤ 1 := fun k ω ↦ by
    dsimp only [H]; by_cases h : quadraticVariation M k ω ≤ t ^ 2 <;> simp [h]
  let Y : ℕ → Ω → ℝ := martingaleTransform H Mtilde
  have hY_mg := hMt_mg.martingaleTransform_of_bdd hH_sm fun k ↦ .of_forall (hH_le1 k)
  have hHΔ'_bdd : ∀ k ω, |H (k + 1) ω * Δ' k ω| ≤ 2 * t := fun k ω ↦ by
    dsimp only [H]
    by_cases hqv : quadraticVariation M k ω ≤ t ^ 2
    · rw [Set.indicator_of_mem hqv, Pi.one_apply, one_mul]
      have := (jumpMax_le_sqrt_quadraticVariation M k ω).trans
        ((Real.sqrt_le_sqrt hqv).trans (le_of_eq (Real.sqrt_sq ht.le)))
      linarith [hΔ'_jump k ω]
    · rw [Set.indicator_of_notMem hqv, zero_mul, abs_zero]; positivity
  have hHΔ'_L2 : ∀ k, MemLp (fun ω ↦ H (k + 1) ω * Δ' k ω) 2 μ := fun k ↦
    MemLp.of_bound
      ((((hH_sm k).mono (ℱ.le k)).mul ((hΔ'_sm k).mono (ℱ.le (k + 1)))).aestronglyMeasurable)
      (2 * t) (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hHΔ'_bdd k ω)
  have hHA_ae : ∀ k, (fun ω ↦ H (k + 1) ω • (Mtilde (k + 1) ω - Mtilde k ω)) =ᵐ[μ]
      fun ω ↦ (H (k + 1) ω * Δ' k ω) - μ[fun ω' ↦ H (k + 1) ω' * Δ' k ω' | ℱ k] ω := fun k ↦ by
    have hpull := condExp_mul_of_stronglyMeasurable_left (hH_sm k)
      ((hHΔ'_L2 k).integrable one_le_two) (hΔ'_int k)
    filter_upwards [hc_eq k, hpull] with ω hneg hp
    have hinc : Mtilde (k + 1) ω - Mtilde k ω = Δ' k ω + c k ω := by
      simp [Mtilde, Finset.sum_range_succ]
    simp only [smul_eq_mul, hinc, Pi.neg_apply, Pi.mul_apply] at hneg hp ⊢
    rw [hneg, mul_add, mul_neg, ← hp]; rfl
  have hY_L2 : ∀ n, MemLp (Y n) 2 μ := Martingale.memLp_two_martingaleTransform fun k ↦
    ((hHΔ'_L2 k).sub ((hHΔ'_L2 k).condExp one_le_two)).ae_eq (hHA_ae k).symm
  have hsub : {ω | t < partialSups (fun k ω' ↦ |Mtilde k ω'|) N ω} ⊆
      {ω | t < Real.sqrt (quadraticVariation M N ω)} ∪
        {ω | t < partialSups (fun k ω' ↦ |Y k ω'|) N ω} := by
    intro ω hMt
    by_cases hVω : t < Real.sqrt (quadraticVariation M N ω)
    · exact Or.inl hVω
    · right
      have hqvN : quadraticVariation M N ω ≤ t ^ 2 := by
        simpa only [Real.sq_sqrt (quadraticVariation_nonneg M N ω)] using
          pow_le_pow_left₀ (Real.sqrt_nonneg _) (not_lt.mp hVω) 2
      have hY_eq : ∀ n ≤ N, Y n ω = Mtilde n ω := fun n hn ↦ by
        induction n with
        | zero => simp [Y, Mtilde]
        | succ k ih =>
          have hqv_k := (monotone_quadraticVariation M ω (Nat.le_of_succ_le hn)).trans hqvN
          rw [show Y (k + 1) ω = Y k ω + H (k + 1) ω * (Mtilde (k + 1) ω - Mtilde k ω) from
            martingaleTransform_succ H Mtilde k ω, show H (k + 1) ω = 1 by simp [H, hqv_k],
            one_mul, ih (Nat.le_of_succ_le hn), add_sub_cancel]
      have hstar_eq : partialSups (fun k ω' ↦ |Y k ω'|) N ω =
          partialSups (fun k ω' ↦ |Mtilde k ω'|) N ω := by
        rw [Pi.partialSups_apply, Pi.partialSups_apply, partialSups_apply, partialSups_apply]
        exact Finset.sup'_congr Finset.nonempty_Iic rfl fun k hk ↦ by
          rw [hY_eq k (Finset.mem_Iic.mp hk)]
      change t < partialSups (fun k ω' ↦ |Y k ω'|) N ω; rwa [hstar_eq]
  have hmin_int : Integrable (fun ω ↦ min (quadraticVariation M N ω) (5 * t ^ 2)) μ :=
    (integrable_const (5 * t ^ 2)).mono'
      (((hM.stronglyAdapted.quadraticVariation N).mono (ℱ.le N)).inf
        stronglyMeasurable_const).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        change ‖min (quadraticVariation M N ω) (5 * t ^ 2)‖ ≤ 5 * t ^ 2
        rw [Real.norm_of_nonneg (le_min (quadraticVariation_nonneg M N ω) (by positivity))]
        exact min_le_right _ _)
  have hqvY_int_le : ∫ ω, quadraticVariation Y N ω ∂μ ≤
      ∫ ω, min (quadraticVariation M N ω) (5 * t ^ 2) ∂μ := by
    have hpt_sum : ∀ ω, ∑ k ∈ Finset.range N, (H (k + 1) ω * Δ' k ω) ^ 2 ≤
        min (quadraticVariation M N ω) (5 * t ^ 2) := fun ω ↦ by
      refine le_min ?_ ?_
      · rw [quadraticVariation_def]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [← sq_abs (H (k + 1) ω * Δ' k ω), abs_mul, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (by positivity)
          ((mul_le_of_le_one_left (abs_nonneg _) (hH_le1 k ω)).trans (hΔ'_le k ω)) 2
      · let K : Finset ℕ := (Finset.range N).filter fun k ↦ quadraticVariation M k ω ≤ t ^ 2
        rw [show ∑ k ∈ Finset.range N, (H (k + 1) ω * Δ' k ω) ^ 2 = ∑ k ∈ K, Δ' k ω ^ 2 by
          rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun k _ ↦ by
            dsimp only [H]; by_cases h : quadraticVariation M k ω ≤ t ^ 2 <;> simp [h]]
        rcases K.eq_empty_or_nonempty with hK | hKne
        · rw [hK, Finset.sum_empty]; positivity
        · set kstar := K.max' hKne
          have hkstar_mem := Finset.max'_mem K hKne
          have hqv_kstar := (Finset.mem_filter.mp hkstar_mem).2
          rw [← Finset.sum_erase_add K _ hkstar_mem]
          have hpart_lt : ∑ k ∈ K.erase kstar, Δ' k ω ^ 2 ≤ quadraticVariation M kstar ω := by
            rw [quadraticVariation_def]
            refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
              (fun k hk ↦ Finset.mem_range.mpr (lt_of_le_of_ne
                (Finset.le_max' K k (Finset.mem_erase.mp hk).2) (Finset.mem_erase.mp hk).1))
              fun _ _ _ ↦ sq_nonneg _)
            rw [← sq_abs (Δ' k ω), Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hΔ'_le k ω) 2
          have hlast : Δ' kstar ω ^ 2 ≤ 4 * t ^ 2 := by
            have hbd := hHΔ'_bdd kstar ω
            have hqv_ks : quadraticVariation M kstar ω ≤ t ^ 2 := hqv_kstar
            rw [show H (kstar + 1) ω = 1 by simp [H, hqv_ks], one_mul] at hbd
            rw [← sq_abs]; nlinarith [abs_nonneg (Δ' kstar ω)]
          linarith
    calc ∫ ω, quadraticVariation Y N ω ∂μ
        = ∑ k ∈ Finset.range N, ∫ ω, ‖Y (k + 1) ω - Y k ω‖ ^ 2 ∂μ := by
          simp_rw [quadraticVariation_def]
          exact integral_finsetSum _ fun k _ ↦
            ((hY_L2 (k + 1)).sub (hY_L2 k)).integrable_norm_pow (by norm_num)
      _ ≤ ∑ k ∈ Finset.range N, ∫ ω, (H (k + 1) ω * Δ' k ω) ^ 2 ∂μ :=
          Finset.sum_le_sum fun k _ ↦ by
            have hcongr : (fun ω ↦ ‖Y (k + 1) ω - Y k ω‖ ^ 2) =ᵐ[μ]
                fun ω ↦ ((H (k + 1) ω * Δ' k ω) -
                  μ[fun ω' ↦ H (k + 1) ω' * Δ' k ω' | ℱ k] ω) ^ 2 :=
              (hHA_ae k).mono fun ω hω ↦ by
                have hω' : H (k + 1) ω • (Mtilde (k + 1) ω - Mtilde k ω) =
                    H (k + 1) ω * Δ' k ω - μ[fun ω' ↦ H (k + 1) ω' * Δ' k ω' | ℱ k] ω := hω
                dsimp only; rw [martingaleTransform_sub_prev, hω', Real.norm_eq_abs, sq_abs]
            rw [integral_congr_ae hcongr]; exact integral_sub_condExp_sq_le (ℱ.le k) (hHΔ'_L2 k)
      _ = ∫ ω, ∑ k ∈ Finset.range N, (H (k + 1) ω * Δ' k ω) ^ 2 ∂μ :=
          (integral_finsetSum _ fun k _ ↦ (hHΔ'_L2 k).integrable_sq).symm
      _ ≤ ∫ ω, min (quadraticVariation M N ω) (5 * t ^ 2) ∂μ :=
          integral_mono (integrable_finsetSum _ fun k _ ↦ (hHΔ'_L2 k).integrable_sq)
            hmin_int hpt_sum
  have hYstar_meas : μ {ω | t < partialSups (fun k ω' ↦ |Y k ω'|) N ω} ≤
      ∫⁻ ω, ENNReal.ofReal (4 * min (quadraticVariation M N ω) (5 * t ^ 2) / t ^ 2) ∂μ := by
    have hmarkov := markov_partialSups_abs_sq_le hY_mg (fun ω ↦ martingaleTransform_zero H Mtilde ω)
      hY_L2 N ht
    have hbound : ENNReal.ofReal (4 * ∫ ω, quadraticVariation Y N ω ∂μ) ≤
        ∫⁻ ω, ENNReal.ofReal (4 * min (quadraticVariation M N ω) (5 * t ^ 2)) ∂μ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hmin_int.const_mul 4) (.of_forall fun ω ↦
          mul_nonneg (by norm_num) (le_min (quadraticVariation_nonneg M N ω) (by positivity))),
        integral_const_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hqvY_int_le (by norm_num))
    have hinv : ENNReal.ofReal (t ^ 2)⁻¹ *
          (ENNReal.ofReal (t ^ 2) * μ {ω | t < partialSups (fun k ω' ↦ |Y k ω'|) N ω}) ≤
        ENNReal.ofReal (t ^ 2)⁻¹ *
          ∫⁻ ω, ENNReal.ofReal (4 * min (quadraticVariation M N ω) (5 * t ^ 2)) ∂μ := by
      have := hmarkov.trans hbound; gcongr
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      inv_mul_cancel₀ (sq_pos_of_pos ht).ne', ENNReal.ofReal_one, one_mul,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hinv
    exact hinv.trans (le_of_eq (lintegral_congr fun ω ↦ by
      rw [← ENNReal.ofReal_mul (by positivity), inv_mul_eq_div]))
  exact ((measure_mono hsub).trans (measure_union_le _ _)).trans (by gcongr)

private lemma bdg_lt_two [IsFiniteMeasure μ]
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (hM0 : ∀ ω, M 0 ω = 0)
    (N : ℕ) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2)
    (hquad : Integrable (fun ω ↦ quadraticVariation M N ω ^ (p / 2)) μ) :
    ∫ ω, partialSups (fun k ω' ↦ |M k ω'|) N ω ^ p ∂μ ≤
      discreteBdgConst p * ∫ ω, quadraticVariation M N ω ^ (p / 2) ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have h2p : 0 < 2 - p := sub_pos.mpr hp2
  let U : Ω → ℝ := partialSups (fun k ω' ↦ |M k ω'|) N
  let V : Ω → ℝ := fun ω ↦ Real.sqrt (quadraticVariation M N ω)
  have hU_nn : ∀ ω, 0 ≤ U ω := fun ω ↦
    (abs_nonneg _).trans (le_partialSups_of_le (fun k ω' ↦ |M k ω'|) (Nat.zero_le N) ω)
  have hV_nn : ∀ ω, 0 ≤ V ω := fun ω ↦ Real.sqrt_nonneg _
  have hV_sm : StronglyMeasurable V := Real.continuous_sqrt.comp_stronglyMeasurable
    ((hM.stronglyAdapted.quadraticVariation N).mono (ℱ.le N))
  have hV_rpow_int : Integrable (fun ω ↦ V ω ^ p) μ :=
    hquad.congr (.of_forall fun ω ↦ (sqrt_quadraticVariation_rpow_eq M N p ω).symm)
  let Δ : ℕ → Ω → ℝ := fun k ω ↦ M (k + 1) ω - M k ω
  let E : ℕ → Set Ω := fun k ↦ {ω | |Δ k ω| ≤ 2 * jumpMax M k ω}
  let Δ' : ℕ → Ω → ℝ := fun k ω ↦ (E k).indicator (Δ k) ω
  let Δ'' : ℕ → Ω → ℝ := fun k ω ↦ (E k)ᶜ.indicator (Δ k) ω
  have hΔ_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Δ k) := fun k ↦
    (hM.stronglyMeasurable (k + 1)).sub ((hM.stronglyMeasurable k).mono (ℱ.mono (Nat.le_succ k)))
  have hE_meas : ∀ k, MeasurableSet[ℱ (k + 1)] (E k) := fun k ↦
    measurableSet_le (continuous_abs.measurable.comp (hΔ_sm k).measurable)
      (measurable_const.mul
        ((stronglyAdapted_jumpMax hM.stronglyAdapted k).mono (ℱ.mono (Nat.le_succ k))).measurable)
  have hΔ'_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Δ' k) := fun k ↦ (hΔ_sm k).indicator (hE_meas k)
  have hΔ''_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Δ'' k) :=
    fun k ↦ (hΔ_sm k).indicator (hE_meas k).compl
  have hΔ_split : ∀ k ω, Δ k ω = Δ' k ω + Δ'' k ω := fun k ω ↦ by
    dsimp only [Δ', Δ'']; by_cases h : ω ∈ E k <;> simp [h]
  have hΔ'_int : ∀ k, Integrable (Δ' k) μ := fun k ↦
    ((hM.integrable (k + 1)).sub (hM.integrable k)).indicator (ℱ.le (k + 1) _ (hE_meas k))
  have hΔ''_int : ∀ k, Integrable (Δ'' k) μ := fun k ↦
    ((hM.integrable (k + 1)).sub (hM.integrable k)).indicator (ℱ.le (k + 1) _ (hE_meas k).compl)
  have hsum_Δ'' : ∀ ω, ∑ k ∈ Finset.range N, |Δ'' k ω| ≤ 2 * V ω := fun ω ↦
    calc ∑ k ∈ Finset.range N, |Δ'' k ω|
        ≤ ∑ k ∈ Finset.range N, 2 * (jumpMax M (k + 1) ω - jumpMax M k ω) :=
          Finset.sum_le_sum fun k _ ↦ by
            dsimp only [Δ'']
            by_cases h : ω ∈ E k
            · simp only [Set.mem_compl_iff, h, not_true_eq_false, not_false_eq_true,
                Set.indicator_of_notMem, abs_zero]
              linarith [show jumpMax M k ω ≤ jumpMax M (k + 1) ω from le_max_left _ _]
            · simp only [Set.mem_compl_iff, h, not_false_eq_true, Set.indicator_of_mem]
              have hgt : 2 * jumpMax M k ω < |Δ k ω| := not_le.mp h
              rw [show jumpMax M (k + 1) ω = |Δ k ω| from
                max_eq_right (by linarith [jumpMax_nonneg M k ω])]; linarith
      _ = 2 * jumpMax M N ω := by
          rw [← Finset.mul_sum, Finset.sum_range_sub (fun n ↦ jumpMax M n ω) N]; simp [jumpMax]
      _ ≤ 2 * V ω :=
          mul_le_mul_of_nonneg_left (jumpMax_le_sqrt_quadraticVariation M N ω) zero_le_two
  let c : ℕ → Ω → ℝ := fun k ↦ μ[Δ'' k | ℱ k]
  have hc_eq_neg : ∀ k, c k =ᵐ[μ] -μ[Δ' k | ℱ k] := fun k ↦ by
    have hce_Δ : μ[Δ k | ℱ k] =ᵐ[μ] 0 :=
      (condExp_sub (hM.integrable (k + 1)) (hM.integrable k) (ℱ k)).trans (by
        filter_upwards [hM.condExp_ae_eq (Nat.le_succ k),
          (condExp_of_stronglyMeasurable (ℱ.le k) (hM.stronglyMeasurable k)
            (hM.integrable k)).eventuallyEq] with ω h1 h2
        simp only [Pi.sub_apply, Pi.zero_apply, h1, h2, sub_self])
    have hsum := condExp_add (hΔ'_int k) (hΔ''_int k) (ℱ k)
    rw [show Δ' k + Δ'' k = Δ k by ext ω; exact (hΔ_split k ω).symm] at hsum
    filter_upwards [hce_Δ, hsum] with ω h0 hs
    simp only [Pi.zero_apply, Pi.add_apply, Pi.neg_apply] at h0 hs ⊢
    change μ[Δ'' k | ℱ k] ω = -μ[Δ' k | ℱ k] ω; linarith
  let Mtilde : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, (Δ' k ω + c k ω)
  have hMtilde_mg : Martingale Mtilde ℱ μ := by
    have hadp : StronglyAdapted ℱ Mtilde := fun n ↦ by
      rw [show Mtilde n = ∑ k ∈ Finset.range n, (Δ' k + c k) by ext ω; simp [Mtilde]]
      exact Finset.stronglyMeasurable_sum _ fun k hk ↦
        ((hΔ'_sm k).mono (ℱ.mono (Finset.mem_range.mp hk))).add
          (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_of_succ_le (Finset.mem_range.mp hk))))
    have hint : ∀ n, Integrable (Mtilde n) μ := fun n ↦ by
      rw [show Mtilde n = ∑ k ∈ Finset.range n, (Δ' k + c k) by ext ω; simp [Mtilde]]
      exact integrable_finsetSum' _ fun k _ ↦
        (hΔ'_int k).add (integrable_condExp (m := ℱ k) (f := Δ'' k))
    have hce_A : ∀ k, μ[Δ' k + c k | ℱ k] =ᵐ[μ] 0 := fun k ↦ by
      have hce_c : μ[c k | ℱ k] = c k := condExp_of_stronglyMeasurable (ℱ.le k)
        stronglyMeasurable_condExp (integrable_condExp (m := ℱ k) (f := Δ'' k))
      filter_upwards [condExp_add (hΔ'_int k) (integrable_condExp (m := ℱ k) (f := Δ'' k)) (ℱ k),
        hc_eq_neg k] with ω hadd hneg
      simp only [Pi.add_apply, Pi.zero_apply, Pi.neg_apply] at hadd hneg ⊢
      rw [hadd, show μ[c k | ℱ k] ω = c k ω from congrFun hce_c ω, hneg]; ring
    refine ⟨hadp, fun s t hst ↦ ?_⟩
    induction t, hst using Nat.le_induction with
    | base => exact (condExp_of_stronglyMeasurable (ℱ.le s) (hadp s) (hint s)).eventuallyEq
    | succ k hsk ih =>
      rw [show Mtilde (k + 1) = Mtilde k + (Δ' k + c k) by
        ext ω; simp [Mtilde, Finset.sum_range_succ]]
      have htower : μ[Δ' k + c k | ℱ s] =ᵐ[μ] 0 :=
        (ℱ.condExp_condExp _ hsk).symm.trans
          ((condExp_congr_ae (hce_A k)).trans (by simp only [condExp_zero]; rfl))
      filter_upwards [condExp_add (hint k)
          ((hΔ'_int k).add (integrable_condExp (m := ℱ k) (f := Δ'' k))) (ℱ s),
        ih, htower] with ω hadd hih htw
      simp only [Pi.add_apply, Pi.zero_apply] at hadd hih htw; rw [hadd, hih, htw, add_zero]
  let Mtstar : Ω → ℝ := partialSups (fun k ω' ↦ |Mtilde k ω'|) N
  have hMtstar_nn : ∀ ω, 0 ≤ Mtstar ω := fun ω ↦
    (abs_nonneg _).trans (le_partialSups_of_le (fun k ω' ↦ |Mtilde k ω'|) (Nat.zero_le N) ω)
  have hMtstar_sm : StronglyMeasurable Mtstar :=
    ((stronglyAdapted_abs hMtilde_mg.stronglyAdapted).partialSups N).mono (ℱ.le N)
  have hMtstar_lint : ∫⁻ ω, ENNReal.ofReal (Mtstar ω ^ p) ∂μ ≤
      ENNReal.ofReal (1 + 40 / (2 - p)) * ∫⁻ ω, ENNReal.ofReal (V ω ^ p) ∂μ := by
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ (.of_forall hMtstar_nn)
        hMtstar_sm.measurable.aemeasurable hp0]
    have hmeas1 : AEMeasurable (fun t : ℝ ↦ μ {ω | t < V ω} * ENNReal.ofReal (t ^ (p - 1)))
        (volume.restrict (Ioi 0)) :=
      ((Antitone.measurable fun _ _ hst ↦ measure_mono fun _ h ↦ hst.trans_lt h).mul
        (measurable_id.pow_const (p - 1)).ennreal_ofReal).aemeasurable
    have hmeas_prod : Measurable (fun q : ℝ × Ω ↦
        ENNReal.ofReal (4 * min (quadraticVariation M N q.2) (5 * q.1 ^ 2) / q.1 ^ 2) *
          ENNReal.ofReal (p * q.1 ^ (p - 1))) :=
      (((((((hM.stronglyAdapted.quadraticVariation N).mono (ℱ.le N)).measurable.comp
          measurable_snd).min (measurable_const.mul (measurable_fst.pow_const 2))).const_mul 4).div
        (measurable_fst.pow_const 2)).ennreal_ofReal).mul
        (((measurable_fst.pow_const (p - 1)).const_mul p).ennreal_ofReal)
    have htonelli : ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
        (∫⁻ ω, ENNReal.ofReal (4 * min (quadraticVariation M N ω) (5 * t ^ 2) / t ^ 2) ∂μ) *
          ENNReal.ofReal (t ^ (p - 1)) ≤
        ENNReal.ofReal (40 / (2 - p)) * ∫⁻ ω, ENNReal.ofReal (V ω ^ p) ∂μ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        show ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal p *
            ((∫⁻ ω, ENNReal.ofReal (4 * min (quadraticVariation M N ω) (5 * t ^ 2) / t ^ 2) ∂μ) *
              ENNReal.ofReal (t ^ (p - 1))) =
          ∫⁻ t in Ioi (0 : ℝ), ∫⁻ ω,
            ENNReal.ofReal (4 * min (quadraticVariation M N ω) (5 * t ^ 2) / t ^ 2) *
              ENNReal.ofReal (p * t ^ (p - 1)) ∂μ from
          setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
            rw [mul_comm (ENNReal.ofReal p), mul_assoc, mul_comm (ENNReal.ofReal (t ^ (p - 1))),
              ← ENNReal.ofReal_mul hp0.le, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top],
        lintegral_lintegral_swap hmeas_prod.aemeasurable,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun ω ↦ ?_
      rw [show ∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal (4 * min (quadraticVariation M N ω) (5 * t ^ 2) / t ^ 2) *
              ENNReal.ofReal (p * t ^ (p - 1)) =
          ∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal (4 * p * t ^ (p - 3) * min (V ω ^ 2) (5 * t ^ 2)) from
          setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
            rw [← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (by norm_num)
                  (le_min (quadraticVariation_nonneg M N ω) (by positivity))) (sq_nonneg t)),
              Real.sq_sqrt (quadraticVariation_nonneg M N ω)]
            congr 1
            have hpow : t ^ (p - 1) / t ^ 2 = t ^ (p - 3) := by
              rw [← Real.rpow_natCast t 2, ← Real.rpow_sub (mem_Ioi.mp ht)]; congr 1; norm_num; ring
            calc 4 * min (quadraticVariation M N ω) (5 * t ^ 2) / t ^ 2 * (p * t ^ (p - 1))
                = 4 * p * (t ^ (p - 1) / t ^ 2) * min (quadraticVariation M N ω) (5 * t ^ 2) := by
                  ring
              _ = 4 * p * t ^ (p - 3) * min (quadraticVariation M N ω) (5 * t ^ 2) := by rw [hpow],
        ← ENNReal.ofReal_mul (by positivity)]
      exact lintegral_min_sq_le hp1 hp2 (hV_nn ω)
    have hstep_lint : ∫⁻ t in Ioi (0 : ℝ), μ {ω | t < Mtstar ω} * ENNReal.ofReal (t ^ (p - 1)) ≤
        ∫⁻ t in Ioi (0 : ℝ), (μ {ω | t < V ω} * ENNReal.ofReal (t ^ (p - 1)) +
          (∫⁻ ω, ENNReal.ofReal (4 * min (quadraticVariation M N ω) (5 * t ^ 2) / t ^ 2) ∂μ) *
            ENNReal.ofReal (t ^ (p - 1))) :=
      setLIntegral_mono' measurableSet_Ioi fun t ht ↦ by
        have := davis_good_tail hM N hΔ'_sm hΔ'_int
          (fun k ω ↦ by dsimp only [Δ']; by_cases h : ω ∈ E k <;> simp [h, Δ])
          (fun k ω ↦ by
            dsimp only [Δ']; by_cases h : ω ∈ E k
            · rw [Set.indicator_of_mem h]; exact h
            · rw [Set.indicator_of_notMem h, abs_zero]; linarith [jumpMax_nonneg M k ω])
          hc_eq_neg hMtilde_mg (mem_Ioi.mp ht)
        rw [← add_mul]; gcongr
    calc ENNReal.ofReal p *
            ∫⁻ t in Ioi (0 : ℝ), μ {ω | t < Mtstar ω} * ENNReal.ofReal (t ^ (p - 1))
        ≤ (ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ), μ {ω | t < V ω} * ENNReal.ofReal (t ^ (p - 1))) +
          ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
            (∫⁻ ω, ENNReal.ofReal (4 * min (quadraticVariation M N ω) (5 * t ^ 2) / t ^ 2) ∂μ) *
              ENNReal.ofReal (t ^ (p - 1)) := by
          rw [← mul_add, ← lintegral_add_left' hmeas1]; gcongr
      _ ≤ ∫⁻ ω, ENNReal.ofReal (V ω ^ p) ∂μ +
            ENNReal.ofReal (40 / (2 - p)) * ∫⁻ ω, ENNReal.ofReal (V ω ^ p) ∂μ := by
          rw [← lintegral_rpow_eq_lintegral_meas_lt_mul μ (.of_forall hV_nn)
            hV_sm.measurable.aemeasurable hp0]; gcongr
      _ = ENNReal.ofReal (1 + 40 / (2 - p)) * ∫⁻ ω, ENNReal.ofReal (V ω ^ p) ∂μ := by
          rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul]
  let Zc : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range N, μ[fun ω' ↦ |Δ'' k ω'| | ℱ k] ω
  have hΔ''_abs_sm : ∀ k, StronglyMeasurable (fun ω ↦ |Δ'' k ω|) := fun k ↦
    continuous_abs.comp_stronglyMeasurable ((hΔ''_sm k).mono (ℱ.le (k + 1)))
  have hsum_abs_sm : StronglyMeasurable (fun ω ↦ ∑ k ∈ Finset.range N, |Δ'' k ω|) := by
    rw [show (fun ω ↦ ∑ k ∈ Finset.range N, |Δ'' k ω|) = ∑ k ∈ Finset.range N, fun ω ↦ |Δ'' k ω|
      by ext ω; simp]
    exact Finset.stronglyMeasurable_sum _ fun k _ ↦ hΔ''_abs_sm k
  have hsum_abs_int : Integrable (fun ω ↦ (∑ k ∈ Finset.range N, |Δ'' k ω|) ^ p) μ :=
    (hV_rpow_int.const_mul ((2 : ℝ) ^ p)).mono'
      (hsum_abs_sm.measurable.pow_const p).aestronglyMeasurable (.of_forall fun ω ↦ by
        have hnn : 0 ≤ ∑ k ∈ Finset.range N, |Δ'' k ω| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn p), ← Real.mul_rpow zero_le_two (hV_nn ω)]
        exact Real.rpow_le_rpow hnn (hsum_Δ'' ω) hp0.le)
  have hZc_nn : 0 ≤ᵐ[μ] Zc :=
    ((ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦
      condExp_nonneg (.of_forall fun _ ↦ abs_nonneg _)).mono fun _ hω ↦ Finset.sum_nonneg hω
  have hZc_int : Integrable (fun ω ↦ Zc ω ^ p) μ := by
    have hS_Lp : MemLp (fun ω ↦ ∑ k ∈ Finset.range N, |Δ'' k ω|) (ENNReal.ofReal p) μ :=
      (integrable_norm_rpow_iff hsum_abs_sm.aestronglyMeasurable
        (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top).mp (by
        rw [ENNReal.toReal_ofReal hp0.le]
        exact hsum_abs_int.congr (.of_forall fun ω ↦ by
          dsimp only; rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]))
    have hZc_Lp : MemLp Zc (ENNReal.ofReal p) μ :=
      memLp_finsetSum (Finset.range N) fun k hk ↦
        (hS_Lp.mono' (hΔ''_abs_sm k).aestronglyMeasurable (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _)]
          exact Finset.single_le_sum (f := fun j ↦ |Δ'' j ω|)
            (fun _ _ ↦ abs_nonneg _) hk)).condExp
          (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp1)
    have h1 := (integrable_norm_rpow_iff hZc_Lp.aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top).mpr hZc_Lp
    rw [ENNReal.toReal_ofReal hp0.le] at h1
    exact h1.congr (hZc_nn.mono fun ω hω ↦ by dsimp only; rw [Real.norm_of_nonneg hω])
  have hZc_lint : ∫⁻ ω, ENNReal.ofReal (Zc ω ^ p) ∂μ ≤
      ENNReal.ofReal ((2 * p) ^ p) * ∫⁻ ω, ENNReal.ofReal (V ω ^ p) ∂μ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hZc_int (hZc_nn.mono fun _ h ↦ Real.rpow_nonneg h p),
      ← ofReal_integral_eq_lintegral_ofReal hV_rpow_int
        (.of_forall fun ω ↦ Real.rpow_nonneg (hV_nn ω) p),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2V_eq : (fun ω ↦ (2 * V ω) ^ p) = fun ω ↦ (2 : ℝ) ^ p * V ω ^ p := by
      ext ω; exact Real.mul_rpow zero_le_two (hV_nn ω)
    calc ∫ ω, Zc ω ^ p ∂μ
        ≤ p ^ p * ∫ ω, (∑ k ∈ Finset.range N, |Δ'' k ω|) ^ p ∂μ :=
          integral_sum_condExp_rpow_le (ℱ := ℱ) (X := fun k ω ↦ |Δ'' k ω|) hp1 N
            (fun k _ ↦ (hΔ''_abs_sm k).aestronglyMeasurable)
            (fun _ _ ↦ .of_forall fun _ ↦ abs_nonneg _) hsum_abs_int
      _ ≤ p ^ p * ∫ ω, (2 * V ω) ^ p ∂μ := mul_le_mul_of_nonneg_left
          (integral_mono hsum_abs_int (h2V_eq.symm ▸ hV_rpow_int.const_mul _) fun ω ↦
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (hsum_Δ'' ω) hp0.le)
          (by positivity)
      _ = (2 * p) ^ p * ∫ ω, V ω ^ p ∂μ := by
          rw [h2V_eq, integral_const_mul, ← mul_assoc, ← Real.mul_rpow hp0.le zero_le_two,
            mul_comm p 2]
  have hU_ae_le : ∀ᵐ ω ∂μ, U ω ≤ Mtstar ω + 2 * V ω + Zc ω := by
    filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦
      (norm_condExp_le (m := ℱ k) (μ := μ) (Δ'' k)).mono fun ω hω ↦ by
        simpa only [Real.norm_eq_abs] using hω] with ω hω
    rw [show U ω = partialSups (fun k ω' ↦ |M k ω'|) N ω from rfl, Pi.partialSups_apply]
    refine partialSups_le _ _ _ fun n hn ↦ ?_
    have hM_eq : M n ω = Mtilde n ω + ∑ k ∈ Finset.range n, (Δ'' k ω - c k ω) := by
      rw [show M n ω = ∑ k ∈ Finset.range n, Δ k ω by
            rw [Finset.sum_range_sub (fun k ↦ M k ω) n, hM0 ω, sub_zero],
          show Mtilde n ω = ∑ k ∈ Finset.range n, (Δ' k ω + c k ω) from rfl,
          ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hΔ_split k ω]; ring
    rw [hM_eq]
    have h2 : |∑ k ∈ Finset.range n, (Δ'' k ω - c k ω)| ≤
        (∑ k ∈ Finset.range N, |Δ'' k ω|) + ∑ k ∈ Finset.range N, |c k ω| :=
      calc |∑ k ∈ Finset.range n, (Δ'' k ω - c k ω)|
          ≤ ∑ k ∈ Finset.range n, (|Δ'' k ω| + |c k ω|) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ abs_sub _ _)
        _ ≤ (∑ k ∈ Finset.range N, |Δ'' k ω|) + ∑ k ∈ Finset.range N, |c k ω| := by
            rw [Finset.sum_add_distrib]
            exact add_le_add
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
                fun _ _ _ ↦ abs_nonneg _)
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
                fun _ _ _ ↦ abs_nonneg _)
    linarith [abs_add_le (Mtilde n ω) (∑ k ∈ Finset.range n, (Δ'' k ω - c k ω)),
      le_partialSups_of_le (fun k ω' ↦ |Mtilde k ω'|) hn ω, hsum_Δ'' ω, Finset.sum_le_sum hω]
  have hU_lint : ∫⁻ ω, ENNReal.ofReal (U ω ^ p) ∂μ ≤
      ENNReal.ofReal (3 ^ p * (1 + 40 / (2 - p) + 2 ^ p + (2 * p) ^ p)) *
        ∫⁻ ω, ENNReal.ofReal (V ω ^ p) ∂μ := by
    have hmMt : AEMeasurable (fun ω ↦ ENNReal.ofReal (Mtstar ω ^ p)) μ :=
      (hMtstar_sm.measurable.pow_const p).ennreal_ofReal.aemeasurable
    have hm2V : AEMeasurable (fun ω ↦ ENNReal.ofReal ((2 * V ω) ^ p)) μ :=
      ((measurable_const.mul hV_sm.measurable).pow_const p).ennreal_ofReal.aemeasurable
    have hmMt2V : AEMeasurable (fun ω ↦
        ENNReal.ofReal (Mtstar ω ^ p) + ENNReal.ofReal ((2 * V ω) ^ p)) μ := hmMt.add hm2V
    have h1 : ∫⁻ ω, ENNReal.ofReal (U ω ^ p) ∂μ ≤
        ENNReal.ofReal (3 ^ p) * (∫⁻ ω, ENNReal.ofReal (Mtstar ω ^ p) ∂μ +
          ∫⁻ ω, ENNReal.ofReal ((2 * V ω) ^ p) ∂μ + ∫⁻ ω, ENNReal.ofReal (Zc ω ^ p) ∂μ) := by
      rw [← lintegral_add_left' hmMt, ← lintegral_add_left' hmMt2V,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [hU_ae_le, hZc_nn] with ω hle hZnn
      have hMt_nn : 0 ≤ Mtstar ω ^ p := Real.rpow_nonneg (hMtstar_nn ω) p
      have h2V_nn : 0 ≤ (2 * V ω) ^ p := Real.rpow_nonneg (mul_nonneg zero_le_two (hV_nn ω)) p
      rw [← ENNReal.ofReal_add hMt_nn h2V_nn,
        ← ENNReal.ofReal_add (add_nonneg hMt_nn h2V_nn) (Real.rpow_nonneg hZnn p),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (hU_nn ω) hle hp0.le).trans
        (add_three_rpow_le hp0.le (hMtstar_nn ω) (by positivity) hZnn))
    have h2V_lint : ∫⁻ ω, ENNReal.ofReal ((2 * V ω) ^ p) ∂μ =
        ENNReal.ofReal (2 ^ p) * ∫⁻ ω, ENNReal.ofReal (V ω ^ p) ∂μ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun ω ↦ by
        rw [Real.mul_rpow zero_le_two (hV_nn ω), ENNReal.ofReal_mul (by positivity)]
    calc ∫⁻ ω, ENNReal.ofReal (U ω ^ p) ∂μ
        ≤ ENNReal.ofReal (3 ^ p) *
            (ENNReal.ofReal (1 + 40 / (2 - p)) * ∫⁻ ω, ENNReal.ofReal (V ω ^ p) ∂μ +
              ENNReal.ofReal (2 ^ p) * ∫⁻ ω, ENNReal.ofReal (V ω ^ p) ∂μ +
              ENNReal.ofReal ((2 * p) ^ p) * ∫⁻ ω, ENNReal.ofReal (V ω ^ p) ∂μ) :=
          h1.trans (by rw [h2V_lint]; gcongr)
      _ = ENNReal.ofReal (3 ^ p * (1 + 40 / (2 - p) + 2 ^ p + (2 * p) ^ p)) *
            ∫⁻ ω, ENNReal.ofReal (V ω ^ p) ∂μ := by
          rw [← add_mul, ← add_mul, ← mul_assoc,
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
  rw [← ofReal_integral_eq_lintegral_ofReal
        (integrable_partialSups_abs_rpow_of_zero hM hM0 hp1 N hquad)
        (.of_forall fun ω ↦ Real.rpow_nonneg (hU_nn ω) p),
      ← ofReal_integral_eq_lintegral_ofReal hV_rpow_int
        (.of_forall fun ω ↦ Real.rpow_nonneg (hV_nn ω) p),
      ← ENNReal.ofReal_mul (by positivity)] at hU_lint
  have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
    (integral_nonneg fun ω ↦ Real.rpow_nonneg (hV_nn ω) p))).mp hU_lint
  have hconst_le : 3 ^ p * (1 + 40 / (2 - p) + 2 ^ p + (2 * p) ^ p) ≤ discreteBdgConst p := by
    rw [discreteBdgConst_def, ite_eq_left_iff.mpr fun h ↦ (h hp2).elim]
    have h3p : (3 : ℝ) ^ p ≤ 9 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp2.le).trans (by norm_num)
    have h2p_le : (2 : ℝ) ^ p ≤ 4 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two hp2.le).trans (by norm_num)
    have h2pp_le : (2 * p) ^ p ≤ 16 :=
      calc (2 * p) ^ p ≤ (4 : ℝ) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp0.le
        _ ≤ (4 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp2.le
        _ = 16 := by norm_num
    calc 3 ^ p * (1 + 40 / (2 - p) + 2 ^ p + (2 * p) ^ p)
        ≤ 9 * (21 + 40 / (2 - p)) := mul_le_mul h3p (by linarith) (by positivity) (by norm_num)
      _ = 189 + 360 / (2 - p) := by ring
  rw [show ∫ ω, quadraticVariation M N ω ^ (p / 2) ∂μ = ∫ ω, V ω ^ p ∂μ from
    integral_congr_ae (.of_forall fun ω ↦ (sqrt_quadraticVariation_rpow_eq M N p ω).symm)]
  exact hreal.trans (mul_le_mul_of_nonneg_right hconst_le
    (integral_nonneg fun ω ↦ Real.rpow_nonneg (hV_nn ω) p))

end CaseLtTwo

/-! ### Main discrete-time upper Burkholder–Davis–Gundy theorems -/

section MainTheorems

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

private lemma integrable_partialSups_abs_rpow_of_add {M : ℕ → Ω → ℝ} {p : ℝ}
    (hM : Martingale M ℱ μ) (hp : 1 ≤ p) (N : ℕ) [SigmaFiniteFiltration μ ℱ]
    (hM0_int : Integrable (fun ω ↦ |M 0 ω| ^ p) μ)
    (hquad : Integrable (fun ω ↦ quadraticVariation M N ω ^ (p / 2)) μ) :
    Integrable (fun ω ↦ partialSups (fun k ω' ↦ |M k ω'|) N ω ^ p) μ := by
  let M' : ℕ → Ω → ℝ := fun n ω ↦ M (min n N) ω - M 0 ω
  have hM'_sup := integrable_partialSups_abs_rpow_of_zero (martingale_stopped_sub_zero hM N)
    (fun _ ↦ by simp) hp N
    (hquad.congr (.of_forall fun ω ↦ by
      dsimp only; rw [quadraticVariation_stopped_sub_zero M N le_rfl ω]))
  refine ((hM0_int.add hM'_sup).const_mul (2 ^ (p - 1))).mono'
    ((((stronglyAdapted_abs hM.stronglyAdapted).partialSups N).mono (ℱ.le N)).measurable.pow_const
      p).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  have hnn : 0 ≤ partialSups (fun k ω' ↦ |M k ω'|) N ω :=
    (abs_nonneg _).trans (le_partialSups_of_le (fun k ω' ↦ |M k ω'|) (Nat.zero_le N) ω)
  have hnn' : 0 ≤ partialSups (fun k ω' ↦ |M' k ω'|) N ω :=
    (abs_nonneg _).trans (le_partialSups_of_le (fun k ω' ↦ |M' k ω'|) (Nat.zero_le N) ω)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn p)]
  refine (Real.rpow_le_rpow hnn ?_ (zero_lt_one.trans_le hp).le).trans
    (add_rpow_le_two_rpow_mul hp (abs_nonneg _) hnn')
  rw [Pi.partialSups_apply]
  refine partialSups_le _ _ _ fun k hk ↦ ?_
  have htri : |M k ω| ≤ |M 0 ω| + |M' k ω| := by
    simpa only [show M 0 ω + M' k ω = M k ω by simp [M', min_eq_left hk]] using
      abs_add_le (M 0 ω) (M' k ω)
  linarith [le_partialSups_of_le (fun j ω' ↦ |M' j ω'|) hk ω]

private lemma integral_abs_rpow_le_integral_partialSups {M : ℕ → Ω → ℝ} {p : ℝ}
    (hM : Martingale M ℱ μ) (hp : 1 ≤ p) (N : ℕ)
    (hsup : Integrable (fun ω ↦ partialSups (fun k ω' ↦ |M k ω'|) N ω ^ p) μ) :
    ∫ ω, |M N ω| ^ p ∂μ ≤ ∫ ω, partialSups (fun k ω' ↦ |M k ω'|) N ω ^ p ∂μ := by
  have hpt : ∀ ω, |M N ω| ^ p ≤ partialSups (fun k ω' ↦ |M k ω'|) N ω ^ p := fun ω ↦
    Real.rpow_le_rpow (abs_nonneg _) (le_partialSups_of_le (fun k ω' ↦ |M k ω'|) le_rfl ω)
      (zero_lt_one.trans_le hp).le
  exact integral_mono (hsup.mono' ((continuous_abs.comp_stronglyMeasurable
    ((hM.stronglyMeasurable N).mono (ℱ.le N))).measurable.pow_const p).aestronglyMeasurable
    (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]; exact hpt ω))
    hsup hpt

/-- **Discrete-time upper Burkholder–Davis–Gundy inequality** for real-valued martingales with
zero initial value ($M_0 = 0$ $\mu$-a.e.) and all real exponents $p \ge 1$:
$\int_\Omega (\sup_{k \le N} |M_k(\omega)|)^p \, d\mu(\omega) \le
C_p \int_\Omega [M]_N(\omega)^{p/2} \, d\mu(\omega)$. -/
theorem Martingale.integral_partialSups_abs_rpow_le_quadraticVariation [IsFiniteMeasure μ]
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0) {p : ℝ} (hp : 1 ≤ p) (N : ℕ)
    (hquad : Integrable (fun ω ↦ quadraticVariation M N ω ^ (p / 2)) μ) :
    ∫ ω, partialSups (fun k ω' ↦ |M k ω'|) N ω ^ p ∂μ ≤
      discreteBdgConst p * ∫ ω, quadraticVariation M N ω ^ (p / 2) ∂μ := by
  let M' : ℕ → Ω → ℝ := fun n ω ↦ M (min n N) ω - M 0 ω
  have hM'_mg := martingale_stopped_sub_zero hM N
  have hM'0 : ∀ ω, M' 0 ω = 0 := fun _ ↦ by simp [M']
  have hM'_stop : ∀ n, M' n = M' (min n N) := fun _ ↦ by ext ω; simp [M']
  have hqv_eq : ∀ ω, quadraticVariation M' N ω = quadraticVariation M N ω :=
    fun ω ↦ quadraticVariation_stopped_sub_zero M N le_rfl ω
  have hquad' : Integrable (fun ω ↦ quadraticVariation M' N ω ^ (p / 2)) μ :=
    hquad.congr (.of_forall fun ω ↦ by dsimp only; rw [hqv_eq ω])
  have hsup_ae : (fun ω ↦ partialSups (fun k ω' ↦ |M k ω'|) N ω ^ p) =ᵐ[μ]
      fun ω ↦ partialSups (fun k ω' ↦ |M' k ω'|) N ω ^ p :=
    hM0.mono fun ω hω ↦ congrArg (· ^ p) (by
      simp only [Pi.partialSups_apply, partialSups_apply]
      exact Finset.sup'_congr Finset.nonempty_Iic rfl fun k hk ↦ by
        have hω0 : M 0 ω = 0 := hω
        simp only [M', min_eq_left (Finset.mem_Iic.mp hk), hω0, sub_zero])
  rw [integral_congr_ae hsup_ae,
    integral_congr_ae (.of_forall fun ω ↦ congrArg (· ^ (p / 2)) (hqv_eq ω).symm)]
  rcases lt_trichotomy p 2 with hlt | rfl | hgt
  · exact bdg_lt_two hM'_mg hM'0 N hp hlt hquad'
  · rw [discreteBdgConst_two]
    have hV_L2 : MemLp (fun ω ↦ Real.sqrt (quadraticVariation M' N ω)) 2 μ := by
      simpa only [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] using
        memLp_sqrt_quadraticVariation hM'_mg one_le_two N hquad'
    have hL2 : ∀ n, MemLp (M' n) 2 μ := fun n ↦
      (hV_L2.const_mul (N : ℝ)).mono'
        ((hM'_mg.stronglyMeasurable n).mono (ℱ.le n)).aestronglyMeasurable (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, congrFun (hM'_stop n) ω]
          exact (le_partialSups_of_le (fun k ω' ↦ |M' k ω'|) (min_le_right n N) ω).trans
            (partialSups_abs_le_mul_sqrt_quadraticVariation M' N ω (hM'0 ω)))
    simpa only [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one,
      show ∀ x : ℝ, x ^ (2 : ℝ) = x ^ 2 from fun x ↦ by
        rw [← Real.rpow_natCast, Nat.cast_ofNat]] using
      integral_sq_partialSups_abs_le_four_quadraticVariation hM'_mg hM'0 hL2 N
  · exact bdg_gt_two hM'_mg hM'0 N hM'_stop hgt hquad'

/-- **General initial-value discrete-time upper BDG inequality**: for any real martingale $M$ on a
finite measure space, any $p \ge 1$, and any horizon $N$ with $|M_0|^p, [M]_N^{p/2} \in L^1(\mu)$,
$\int_\Omega (\sup_{k \le N} |M_k|)^p \, d\mu \le
2^{p - 1} \left(\int_\Omega |M_0|^p \, d\mu + C_p \int_\Omega [M]_N^{p/2} \, d\mu\right)$. -/
theorem Martingale.integral_partialSups_abs_rpow_le_add_quadraticVariation [IsFiniteMeasure μ]
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) {p : ℝ} (hp : 1 ≤ p) (N : ℕ)
    (hM0_int : Integrable (fun ω ↦ |M 0 ω| ^ p) μ)
    (hquad : Integrable (fun ω ↦ quadraticVariation M N ω ^ (p / 2)) μ) :
    ∫ ω, partialSups (fun k ω' ↦ |M k ω'|) N ω ^ p ∂μ ≤
      2 ^ (p - 1) * (∫ ω, |M 0 ω| ^ p ∂μ +
        discreteBdgConst p * ∫ ω, quadraticVariation M N ω ^ (p / 2) ∂μ) := by
  let M' : ℕ → Ω → ℝ := fun n ω ↦ M (min n N) ω - M 0 ω
  have hM'_mg := martingale_stopped_sub_zero hM N
  have hM'0 : ∀ ω, M' 0 ω = 0 := fun _ ↦ by simp [M']
  have hqv_eq : ∀ ω, quadraticVariation M' N ω = quadraticVariation M N ω :=
    fun ω ↦ quadraticVariation_stopped_sub_zero M N le_rfl ω
  have hquad' : Integrable (fun ω ↦ quadraticVariation M' N ω ^ (p / 2)) μ :=
    hquad.congr (.of_forall fun ω ↦ by dsimp only; rw [hqv_eq ω])
  have hbdg' := hM'_mg.integral_partialSups_abs_rpow_le_quadraticVariation (.of_forall hM'0)
    hp N hquad'
  have hM'_sup := integrable_partialSups_abs_rpow_of_zero hM'_mg hM'0 hp N hquad'
  have hmono := integral_mono (integrable_partialSups_abs_rpow_of_add hM hp N hM0_int hquad)
    ((hM0_int.add hM'_sup).const_mul (2 ^ (p - 1))) fun ω ↦ by
      have hnn : 0 ≤ partialSups (fun k ω' ↦ |M k ω'|) N ω :=
        (abs_nonneg _).trans (le_partialSups_of_le (fun k ω' ↦ |M k ω'|) (Nat.zero_le N) ω)
      have hnn' : 0 ≤ partialSups (fun k ω' ↦ |M' k ω'|) N ω :=
        (abs_nonneg _).trans (le_partialSups_of_le (fun k ω' ↦ |M' k ω'|) (Nat.zero_le N) ω)
      refine (Real.rpow_le_rpow hnn ?_ (zero_lt_one.trans_le hp).le).trans
        (add_rpow_le_two_rpow_mul hp (abs_nonneg _) hnn')
      rw [Pi.partialSups_apply]
      refine partialSups_le _ _ _ fun k hk ↦ ?_
      have htri : |M k ω| ≤ |M 0 ω| + |M' k ω| := by
        simpa only [show M 0 ω + M' k ω = M k ω by simp [M', min_eq_left hk]] using
          abs_add_le (M 0 ω) (M' k ω)
      linarith [le_partialSups_of_le (fun j ω' ↦ |M' j ω'|) hk ω]
  rw [integral_const_mul, show ∫ ω, ((fun ω ↦ |M 0 ω| ^ p) +
      fun ω ↦ partialSups (fun k ω' ↦ |M' k ω'|) N ω ^ p) ω ∂μ =
      (∫ ω, |M 0 ω| ^ p ∂μ) + ∫ ω, partialSups (fun k ω' ↦ |M' k ω'|) N ω ^ p ∂μ from
    integral_add hM0_int hM'_sup] at hmono
  rw [show ∫ ω, quadraticVariation M' N ω ^ (p / 2) ∂μ =
      ∫ ω, quadraticVariation M N ω ^ (p / 2) ∂μ from
    integral_congr_ae (.of_forall fun ω ↦ congrArg (· ^ (p / 2)) (hqv_eq ω))] at hbdg'
  exact hmono.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

/-- **Terminal-value discrete-time upper BDG inequality** for martingales with $M_0 = 0$ $\mu$-a.e.:
$\int_\Omega |M_N(\omega)|^p \, d\mu(\omega) \le
C_p \int_\Omega [M]_N(\omega)^{p/2} \, d\mu(\omega)$. -/
theorem Martingale.integral_abs_rpow_le_quadraticVariation [IsFiniteMeasure μ]
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0) {p : ℝ} (hp : 1 ≤ p) (N : ℕ)
    (hquad : Integrable (fun ω ↦ quadraticVariation M N ω ^ (p / 2)) μ) :
    ∫ ω, |M N ω| ^ p ∂μ ≤
      discreteBdgConst p * ∫ ω, quadraticVariation M N ω ^ (p / 2) ∂μ :=
  (integral_abs_rpow_le_integral_partialSups hM hp N
    (integrable_partialSups_abs_rpow_of_add hM hp N
      ((integrable_zero _ _ _).congr (hM0.mono fun ω hω ↦ by
        have hω0 : M 0 ω = 0 := hω
        simp [hω0, Real.zero_rpow (zero_lt_one.trans_le hp).ne'])) hquad)).trans
    (hM.integral_partialSups_abs_rpow_le_quadraticVariation hM0 hp N hquad)

/-- **General initial-value terminal discrete-time upper BDG inequality**:
$\int_\Omega |M_N|^p \, d\mu \le
2^{p - 1} \left(\int_\Omega |M_0|^p \, d\mu + C_p \int_\Omega [M]_N^{p/2} \, d\mu\right)$. -/
theorem Martingale.integral_abs_rpow_le_add_quadraticVariation [IsFiniteMeasure μ]
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) {p : ℝ} (hp : 1 ≤ p) (N : ℕ)
    (hM0_int : Integrable (fun ω ↦ |M 0 ω| ^ p) μ)
    (hquad : Integrable (fun ω ↦ quadraticVariation M N ω ^ (p / 2)) μ) :
    ∫ ω, |M N ω| ^ p ∂μ ≤
      2 ^ (p - 1) * (∫ ω, |M 0 ω| ^ p ∂μ +
        discreteBdgConst p * ∫ ω, quadraticVariation M N ω ^ (p / 2) ∂μ) :=
  (integral_abs_rpow_le_integral_partialSups hM hp N
    (integrable_partialSups_abs_rpow_of_add hM hp N hM0_int hquad)).trans
    (hM.integral_partialSups_abs_rpow_le_add_quadraticVariation hp N hM0_int hquad)

end MainTheorems

/-! ### Non-vacuity and sharpness witnesses on the fair-coin space `Bool` -/

section Witnesses

/-- Non-vacuity witness on the nontrivial fair-coin probability space over `Bool`: at horizon
$N = 2$, `fairCoinWalk` satisfies the zero-initial discrete BDG inequality with strictly positive
$L^p$ maximal moment for both $p = 3/2$ (sub-quadratic regime) and $p = 3$ (super-quadratic
regime). -/
theorem exists_nontrivial_martingale_discrete_bdg :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (M : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ Martingale M ℱ μ ∧ M 0 =ᵐ[μ] 0 ∧
      (∀ p ∈ ({(3 / 2 : ℝ), (3 : ℝ)} : Set ℝ),
        0 < ∫ ω, partialSups (fun k ω' ↦ |M k ω'|) 2 ω ^ p ∂μ ∧
        ∫ ω, partialSups (fun k ω' ↦ |M k ω'|) 2 ω ^ p ∂μ ≤
          discreteBdgConst p * ∫ ω, quadraticVariation M 2 ω ^ (p / 2) ∂μ) := by
  let μ : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  refine ⟨μ, fairCoinFiltration, fairCoinWalk, inferInstance, martingale_fairCoinWalk,
    .of_forall fairCoinWalk_zero, fun p hp ↦ ?_⟩
  have hp1 : 1 ≤ p := by rcases hp with rfl | rfl <;> norm_num
  have hsup_one : ∀ b : Bool, partialSups (fun k ω' ↦ |fairCoinWalk k ω'|) 2 b = 1 := fun b ↦ by
    rw [Pi.partialSups_apply, partialSups_apply]
    refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ by
      cases k with
      | zero => simp [fairCoinWalk_zero]
      | succ k => cases b <;> simp [fairCoinWalk_succ]) ?_
    have h1 : |fairCoinWalk 1 b| ≤
        (Finset.Iic 2).sup' Finset.nonempty_Iic fun k ↦ |fairCoinWalk k b| :=
      Finset.le_sup' (fun k ↦ |fairCoinWalk k b|) (by decide : (1 : ℕ) ∈ Finset.Iic 2)
    cases b <;> simpa [fairCoinWalk_succ] using h1
  refine ⟨?_, martingale_fairCoinWalk.integral_partialSups_abs_rpow_le_quadraticVariation
      (.of_forall fairCoinWalk_zero) hp1 2 (ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _)⟩
  simp_rw [hsup_one, Real.one_rpow]; rw [ProbabilityTheory.integral_bernoulliMeasure]; norm_num

/-- Sharpness witness on the fair-coin probability space over `Bool`: the zero-initial-value
hypothesis $M_0 = 0$ $\mu$-a.e. cannot be omitted from
`Martingale.integral_partialSups_abs_rpow_le_quadraticVariation`, as witnessed by the constant
martingale $M_n \equiv 1$ whose quadratic variation vanishes identically while its maximal $L^p$
moment equals $1$ for every $p \ge 1$ and $N \in \mathbb{N}$. -/
theorem exists_nonzero_initial_not_discrete_bdg :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (M : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ Martingale M ℱ μ ∧
      ∀ (p : ℝ), 1 ≤ p → ∀ N : ℕ,
        (∀ ω, quadraticVariation M N ω = 0) ∧
        discreteBdgConst p * ∫ ω, quadraticVariation M N ω ^ (p / 2) ∂μ <
          ∫ ω, partialSups (fun k ω' ↦ |M k ω'|) N ω ^ p ∂μ := by
  let μ : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  refine ⟨μ, fairCoinFiltration, fun _ _ ↦ (1 : ℝ), inferInstance,
    martingale_const fairCoinFiltration μ 1, fun p hp N ↦ ?_⟩
  have hqv0 : ∀ b : Bool, quadraticVariation (fun _ _ ↦ (1 : ℝ)) N b = 0 := fun _ ↦ by
    simp [quadraticVariation_def]
  have hsup1 : ∀ b : Bool, partialSups (fun _ _ ↦ |(1 : ℝ)|) N b = 1 := fun _ ↦ by
    rw [Pi.partialSups_apply, partialSups_apply]; simp
  refine ⟨hqv0, ?_⟩
  simp_rw [hqv0, Real.zero_rpow (by linarith : p / 2 ≠ 0), integral_zero, mul_zero,
    hsup1, Real.one_rpow]
  rw [ProbabilityTheory.integral_bernoulliMeasure]; norm_num

end Witnesses

end MeasureTheory
