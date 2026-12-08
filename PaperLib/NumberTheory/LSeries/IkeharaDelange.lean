module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.NumberTheory.LSeries.Basic

import PaperLib.Analysis.LaplaceTransform.WienerIkehara.Basic
import PaperLib.Analysis.LaplaceTransform.WienerIkehara.BoundaryBridge
import PaperLib.Analysis.LaplaceTransform.WienerIkehara.Defs
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Linearity

/-!
# Ikehara–Delange Tauberian Theorem for Dirichlet Series

This module establishes the Ikehara–Delange Tauberian theorem for Laplace transforms and Dirichlet
series (`LSeries`) with an algebraic singularity $(s - \alpha)^{-w}$ ($w > 0$) plus an additive
analytic boundary remainder on $\{\mathrm{Re}\,s \ge \alpha\}$ ($\alpha > 0$), under standard Lean
axioms:
- the Laplace Ikehara–Delange theorem with additive analytic remainder
  `LaplaceTransform.ikehara_delange_add_analytic` and
  `LaplaceTransform.ikehara_delange_add_analytic_halfPlane`, showing that an additive analytic
  term $H(s)$ contributes an $O(T^{-1})$ smooth oscillatory boundary integral after integration by
  parts and is therefore negligible relative to $T^l$ for every $l > -1$;
- the Mellin–Laplace summation bridge `LSeries.integrableOn_exp_neg_mul_sum_Icc_floor_exp` and
  `LSeries.integral_sum_Icc_floor_exp_mul_cexp` connecting partial sums of non-negative Dirichlet
  coefficients to `LSeriesHasSum`;
- the Dirichlet-series Ikehara–Delange theorem `LSeries.ikehara_delange`, its real and complex
  little-$o$ forms `LSeries.ikehara_delange_isLittleO_real` and
  `LSeries.ikehara_delange_isLittleO`, and the simple-pole specializations
  `LSeries.ikehara_delange_simple_pole` and `LSeries.ikehara_delange_simple_pole_nat`;
- an explicit sign-changing counterexample `LSeries.exists_not_ikehara_delange_of_sign_changing`
  demonstrating that the non-negativity hypothesis $a_n \ge 0$ cannot be omitted.

## Main declarations

- `LaplaceTransform.ikehara_delange_add_analytic`,
  `LaplaceTransform.ikehara_delange_add_analytic_halfPlane`: Laplace Ikehara–Delange Tauberian
  theorem with additive analytic boundary remainder.
- `LSeries.integrableOn_exp_neg_mul_sum_Icc_floor_exp`,
  `LSeries.integral_sum_Icc_floor_exp_mul_cexp`: Mellin–Laplace representation of non-negative
  Dirichlet series via `LSeriesSummable` and `LSeriesHasSum`.
- `LSeries.ikehara_delange`, `LSeries.ikehara_delange_isLittleO_real`,
  `LSeries.ikehara_delange_isLittleO`: Ikehara–Delange Tauberian theorem for Dirichlet series with
  singularity $g(s)(s - \alpha)^{-w} + h(s)$ ($\alpha > 0$, $w > 0$).
- `LSeries.ikehara_delange_simple_pole`, `LSeries.ikehara_delange_simple_pole_nat`: simple-pole
  Wiener–Ikehara corollary at $\alpha = 1$, $w = 1$.
- `LSeries.exists_not_ikehara_delange_of_sign_changing`: sharpness of the coefficient
  non-negativity hypothesis via lacunary dipole perturbations of $\zeta(s)$.
-/

public section

section LaplaceAddAnalytic

open Filter MeasureTheory Set
open scoped Topology

namespace LaplaceTransform

private lemma continuousOn_cpow_ofReal_nonneg_aux {γ : ℝ} (hγ : 0 ≤ γ) :
    ContinuousOn (fun z : ℂ ↦ z ^ (γ : ℂ)) {z : ℂ | 0 ≤ z.re} := by
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · simp only [Complex.ofReal_zero, Complex.cpow_zero]
    exact continuousOn_const
  · intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      refine ContinuousAt.continuousWithinAt ?_
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hcont : ContinuousAt (fun x : ℝ ↦ x ^ γ) 0 :=
        continuousAt_id.rpow_const (Or.inr hγ_pos.le)
      obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hcont ε hε
      refine ⟨δ₀, hδ₀_pos, fun w hw ↦ ?_⟩
      rw [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hγ_pos.ne'), dist_zero_right]
      by_cases hw0 : w = 0
      · subst hw0; simp [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hγ_pos.ne'), hε]
      · rw [norm_cpow_ofReal_of_ne_zero hw0 γ]
        have hlt := hδ₀ (x := ‖w‖) (by simpa [dist_zero_right] using hw)
        simpa [Real.zero_rpow hγ_pos.ne', abs_of_nonneg (Real.rpow_nonneg (norm_nonneg w) γ)]
          using hlt
    · have hslit : z ∈ Complex.slitPlane := by
        rcases eq_or_lt_of_le (show 0 ≤ z.re from hz) with hre0 | hre_pos
        · exact Or.inr fun him0 ↦ hz0 (Complex.ext hre0.symm him0)
        · exact Or.inl hre_pos
      exact (ContinuousAt.cpow continuousAt_id continuousAt_const hslit).continuousWithinAt

private lemma tendsto_real_seq_laplace_add_analytic {S : ℝ → ℝ} {a l δ : ℝ} {G H : ℂ → ℂ}
    (hl : -1 < l) (hδ : 0 < δ)
    (hS_int : ∀ σ ∈ Ioo a (a + δ), IntegrableOn (fun x : ℝ ↦ Real.exp (-σ * x) * S x) (Ioi 0))
    (hG_anal : AnalyticOnNhd ℂ G {s : ℂ | a ≤ s.re ∧ s.re < a + δ})
    (hH_anal : AnalyticOnNhd ℂ H {s : ℂ | a ≤ s.re ∧ s.re < a + δ})
    (h_eq : ∀ s : ℂ, a < s.re → s.re < a + δ →
      (∫ x : ℝ in Ioi 0, (S x : ℂ) * Complex.exp (-s * x)) =
        G s / (s - a) ^ ((l + 1 : ℝ) : ℂ) + H s) :
    Tendsto (fun n : ℕ ↦
      (((δ / 2 / ((n : ℝ) + 2)) ^ (l + 1) *
        ∫ x in Ioi 0, Real.exp (-(a + δ / 2 / ((n : ℝ) + 2)) * x) * S x : ℝ) : ℂ))
      atTop (𝓝 (G a)) := by
  have hl1 : 0 < l + 1 := by linarith
  let σ : ℕ → ℝ := fun n ↦ δ / 2 / ((n : ℝ) + 2)
  have hσ_mem : ∀ n : ℕ, σ n ∈ Ioo 0 (δ / 2) := fun n ↦
    ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hσ_lim : Tendsto σ atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa only [σ, Function.comp_def, div_eq_mul_inv, mul_zero] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h1)
  have ha_mem : (a : ℂ) ∈ {s : ℂ | a ≤ s.re ∧ s.re < a + δ} := ⟨by simp, by simp [hδ]⟩
  have hseq : Tendsto (fun n : ℕ ↦ (a : ℂ) + σ n) atTop (𝓝 (a : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofReal_zero, add_zero] using
      tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).comp hσ_lim)
  have hG_seq : Tendsto (fun n : ℕ ↦ G (a + σ n)) atTop (𝓝 (G a)) :=
    (hG_anal a ha_mem).continuousAt.tendsto.comp hseq
  have hH_seq : Tendsto (fun n : ℕ ↦ H (a + σ n)) atTop (𝓝 (H a)) :=
    (hH_anal a ha_mem).continuousAt.tendsto.comp hseq
  have hpow_lim : Tendsto (fun n : ℕ ↦ ((σ n ^ (l + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have hrpow : Tendsto (fun n : ℕ ↦ σ n ^ (l + 1)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, Real.zero_rpow hl1.ne'] using
        (continuousAt_id.rpow_const (Or.inr hl1.le)).tendsto.comp hσ_lim
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp hrpow
  have htot : Tendsto (fun n : ℕ ↦ G (a + σ n) + ((σ n ^ (l + 1) : ℝ) : ℂ) * H (a + σ n))
      atTop (𝓝 (G a)) := by
    simpa only [zero_mul, add_zero] using hG_seq.add (hpow_lim.mul hH_seq)
  refine htot.congr fun n ↦ ?_
  have hsn := hσ_mem n
  have ha_lt : a < a + σ n := by linarith [hsn.1]
  have ha_ub : a + σ n < a + δ := by linarith [hsn.2]
  have heq_n := h_eq (a + σ n) (by simp [hsn.1]) (by simp; linarith [hsn.2])
  have hsub : (a : ℂ) + (σ n : ℂ) - a = (σ n : ℂ) := by ring
  rw [hsub, ← Complex.ofReal_cpow hsn.1.le] at heq_n
  have hpow_ne : ((σ n ^ (l + 1) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hsn.1 _).ne'
  have hint_real : (∫ x : ℝ in Ioi 0, (S x : ℂ) * Complex.exp (-((a : ℂ) + σ n) * x)) =
      ((∫ x in Ioi 0, Real.exp (-(a + σ n) * x) * S x : ℝ) : ℂ) := by
    have hcomm := (Complex.ofRealCLM.integral_comp_comm (hS_int (a + σ n) ⟨ha_lt, ha_ub⟩)).symm
    simp_rw [Complex.ofRealCLM_apply] at hcomm
    rw [hcomm]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp only [Complex.ofReal_mul, Complex.ofReal_exp, mul_comm (S x : ℂ)]
    congr 2; push_cast; ring
  rw [hint_real] at heq_n
  rw [Complex.ofReal_mul, heq_n, mul_add, mul_div_cancel₀ _ hpow_ne]

private lemma tendsto_oscillatory_analytic_div_rpow {R l δ : ℝ} {H₀ : ℂ → ℂ}
    (hR : 0 < R) (hl : -1 < l) (hδ : 0 < δ)
    (hH₀ : AnalyticOnNhd ℂ H₀ {z : ℂ | 0 ≤ z.re ∧ z.re ≤ δ}) :
    Tendsto (fun T : ℝ ↦
      (∫ u in (-R)..R, tauberianSymbol (u / R) *
        Complex.exp (2 * Real.pi * Complex.I * u * T) *
        H₀ (2 * Real.pi * Complex.I * u)) / ((T ^ l : ℝ) : ℂ)) atTop (𝓝 0) := by
  let cI : ℂ := 2 * Real.pi * Complex.I
  have hcI_ne : cI ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have him_mem : ∀ u : ℝ, cI * u ∈ {z : ℂ | 0 ≤ z.re ∧ z.re ≤ δ} := fun u ↦
    ⟨by simp [cI], by simp [cI, hδ.le]⟩
  let W : ℝ → ℂ := fun u ↦ tauberianSymbol (u / R) * H₀ (cI * u)
  let W' : ℝ → ℂ := fun u ↦
    (deriv tauberianSymbol (u / R) * ((R⁻¹ : ℝ) : ℂ)) * H₀ (cI * u) +
      tauberianSymbol (u / R) * (deriv H₀ (cI * u) * cI)
  have hW_cont : Continuous W :=
    (continuous_tauberianSymbol.comp (continuous_id.div_const R)).mul
      (hH₀.continuousOn.comp_continuous (by fun_prop) him_mem)
  have hW'_cont : Continuous W' :=
    (((continuous_deriv_tauberianSymbol.comp (continuous_id.div_const R)).mul
      continuous_const).mul
        (hH₀.continuousOn.comp_continuous (by fun_prop) him_mem)).add
      ((continuous_tauberianSymbol.comp (continuous_id.div_const R)).mul
        ((hH₀.deriv.continuousOn.comp_continuous (by fun_prop) him_mem).mul continuous_const))
  have hofReal_deriv : ∀ u : ℝ, HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 u := fun u ↦ by
    simpa using (hasDerivAt_id u).ofReal_comp
  have hW_deriv : ∀ u : ℝ, HasDerivAt W (W' u) u := fun u ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ tauberianSymbol (x / R))
        (deriv tauberianSymbol (u / R) * ((R⁻¹ : ℝ) : ℂ)) u := by
      have hs := (hasDerivAt_tauberianSymbol (u / R)).deriv ▸ hasDerivAt_tauberianSymbol (u / R)
      refine (hs.scomp u ((hasDerivAt_id u).div_const R)).congr_deriv ?_
      simp [Complex.real_smul, div_eq_mul_inv, mul_comm]
    have hd2 : HasDerivAt (fun x : ℝ ↦ H₀ (cI * x)) (deriv H₀ (cI * u) * cI) u := by
      have hg : HasDerivAt H₀ (deriv H₀ (cI * u)) (cI * u) :=
        (hH₀ (cI * u) (him_mem u)).differentiableAt.hasDerivAt
      exact hg.comp u (by simpa only [mul_one] using (hofReal_deriv u).const_mul cI)
    exact hd1.mul hd2
  have hW_negR : W (-R) = 0 := by
    simp [W, neg_div, div_self hR.ne',
      tauberianSymbol_eq_zero_of_one_le_abs (u := -1) (by norm_num)]
  have hW_R : W R = 0 := by
    simp [W, div_self hR.ne', tauberianSymbol_eq_zero_of_one_le_abs (u := 1) (by norm_num)]
  have hW'_int : IntervalIntegrable W' volume (-R) R := hW'_cont.intervalIntegrable (-R) R
  have hle : -R ≤ R := by linarith
  let C_int : ℝ := ∫ u in (-R)..R, ‖W' u‖
  have hdom_lim : Tendsto (fun T : ℝ ↦ (C_int / (2 * Real.pi)) * T ^ (-(l + 1)))
      atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < l + 1)).const_mul _
  refine squeeze_zero_norm' ?_ hdom_lim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hcIT_ne : cI * (T : ℂ) ≠ 0 := mul_ne_zero hcI_ne (Complex.ofReal_ne_zero.mpr hT.ne')
  let v : ℝ → ℂ := fun u ↦ Complex.exp (cI * u * T) / (cI * T)
  let v' : ℝ → ℂ := fun u ↦ Complex.exp (cI * u * T)
  have hv_deriv : ∀ u : ℝ, HasDerivAt v (v' u) u := fun u ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ cI * (x : ℂ) * T) (cI * T) u := by
      simpa only [mul_one] using ((hofReal_deriv u).const_mul cI).mul_const (T : ℂ)
    simpa only [v, v', mul_div_cancel_right₀ _ hcIT_ne] using hlin.cexp.div_const (cI * T)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := -R) (b := R) hW_cont.continuousOn (by dsimp only [v]; fun_prop)
    (fun u _ ↦ hW_deriv u) (fun u _ ↦ hv_deriv u) hW'_int
    (Continuous.intervalIntegrable (by dsimp only [v']; fun_prop) (-R) R)
  simp only [hW_negR, hW_R, zero_mul, sub_zero, zero_sub] at hibp
  have hrew : (∫ u in (-R)..R, tauberianSymbol (u / R) *
      Complex.exp (2 * Real.pi * Complex.I * u * T) * H₀ (2 * Real.pi * Complex.I * u)) =
      ∫ u in (-R)..R, W u * v' u :=
    intervalIntegral.integral_congr fun u _ ↦ by dsimp only [W, v', cI]; ring
  have hv_norm : ∀ u : ℝ, ‖v u‖ = (2 * Real.pi * T)⁻¹ := fun u ↦ by
    dsimp only [v]
    have hexp1 : ‖Complex.exp (cI * u * T)‖ = 1 := by
      have harg : cI * (u : ℂ) * T = ↑(2 * Real.pi * u * T) * Complex.I := by
        dsimp only [cI]; push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have hden : ‖cI * (T : ℂ)‖ = 2 * Real.pi * T := by
      simp [cI, abs_of_pos Real.pi_pos, abs_of_pos hT]
    rw [norm_div, hexp1, hden, one_div]
  have hnorm_int : ‖∫ u in (-R)..R, tauberianSymbol (u / R) *
      Complex.exp (2 * Real.pi * Complex.I * u * T) * H₀ (2 * Real.pi * Complex.I * u)‖ ≤
      C_int * (2 * Real.pi * T)⁻¹ := by
    rw [hrew, hibp, norm_neg]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le (f := fun u ↦ W' u * v u)
      (g := fun u ↦ ‖W' u‖ * (2 * Real.pi * T)⁻¹) hle
      (Eventually.of_forall fun u _ ↦ by rw [norm_mul, hv_norm u])
      (hW'_int.norm.mul_const _)
    rwa [intervalIntegral.integral_mul_const] at h1
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos hT l).le]
  refine (div_le_div_of_nonneg_right hnorm_int (Real.rpow_pos_of_pos hT l).le).trans_eq ?_
  rw [show (C_int * (2 * Real.pi * T)⁻¹) / T ^ l =
    (C_int / (2 * Real.pi)) * (T⁻¹ * (T ^ l)⁻¹) by ring,
    ← Real.rpow_neg_one, ← Real.rpow_neg hT.le, ← Real.rpow_add hT]
  congr 2; ring

private lemma tendsto_sum_gamma_poles_div_rpow_aux
    {l R : ℝ} {m : ℕ} {d : ℕ → ℂ} (hl : -1 < l) (hR : 0 < R) (hm_pos : 0 < m)
    (hα_pos : ∀ k < m, 0 < l + 1 - (k : ℝ)) :
    Tendsto (fun T : ℝ ↦ ∑ k ∈ Finset.range m, d k *
      (((∫ x in Ioi 0, x ^ ((l + 1 - (k : ℝ)) - 1) * tauberianKernelScale R (T - x)) /
        T ^ l : ℝ) : ℂ)) atTop (𝓝 (d 0)) := by
  have hsum_lim : Tendsto (fun T : ℝ ↦ ∑ k ∈ Finset.range m, d k *
      (((∫ x in Ioi 0, x ^ ((l + 1 - (k : ℝ)) - 1) * tauberianKernelScale R (T - x)) /
        T ^ l : ℝ) : ℂ))
      atTop (𝓝 (∑ k ∈ Finset.range m, if k = 0 then d 0 else 0)) := by
    refine tendsto_finsetSum _ fun k hk ↦ ?_
    have hk_lt := Finset.mem_range.mp hk
    have hβk : -1 < (l + 1 - (k : ℝ)) - 1 := by linarith [hα_pos k hk_lt]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte, Nat.cast_zero, sub_zero, add_sub_cancel_right]
      simpa only [Function.comp_def, Complex.ofReal_one, mul_one] using
        ((Complex.continuous_ofReal.tendsto 1).comp
          (tendsto_rpow_tauberianKernelScale_div_rpow hl hR)).const_mul (d 0)
    · simp only [hk0, ↓reduceIte]
      have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      have hprod : Tendsto (fun T : ℝ ↦
          ((∫ x in Ioi 0, x ^ ((l + 1 - (k : ℝ)) - 1) * tauberianKernelScale R (T - x)) /
            T ^ ((l + 1 - (k : ℝ)) - 1)) * T ^ (-(k : ℝ))) atTop (𝓝 (1 * 0)) :=
        (tendsto_rpow_tauberianKernelScale_div_rpow hβk hR).mul (tendsto_rpow_neg_atTop hk_pos)
      rw [mul_zero] at hprod
      have hreal0 : Tendsto (fun T : ℝ ↦
          (∫ x in Ioi 0, x ^ ((l + 1 - (k : ℝ)) - 1) * tauberianKernelScale R (T - x)) / T ^ l)
          atTop (𝓝 0) := by
        refine hprod.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        have hpow_eq : T ^ l = T ^ ((l + 1 - (k : ℝ)) - 1) * T ^ (k : ℝ) := by
          rw [← Real.rpow_add hT]; congr 1; ring
        rw [hpow_eq, Real.rpow_neg hT.le]; ring
      simpa only [Function.comp_def, Complex.ofReal_zero, mul_zero] using
        ((Complex.continuous_ofReal.tendsto 0).comp hreal0).const_mul (d k)
  simpa [Finset.mem_range.mpr hm_pos] using hsum_lim

/-- **Ikehara–Delange Laplace Tauberian Theorem with Additive Analytic Remainder** (strip
version): let $S : \mathbb{R} \to \mathbb{R}$ be non-negative and non-decreasing on $[0, \infty)$,
and let $a > 0$, $l > -1$, and $\delta > 0$. Suppose $x \mapsto \mathrm{e}^{-\sigma x} S(x)$ is
integrable on $(0, \infty)$ for all $\sigma \in (a, a + \delta)$, and
$G, H : \mathbb{C} \to \mathbb{C}$ are analytic on a neighborhood of
$\{s \in \mathbb{C} \mid a \le \mathrm{Re}\,s < a + \delta\}$ with
$\int_0^\infty S(x) \mathrm{e}^{-s x}\,\mathrm{d}x = \frac{G(s)}{(s - a)^{l + 1}} + H(s)$ for all
$a < \mathrm{Re}\,s < a + \delta$. Then $\mathrm{Im}\,G(a) = 0$, $\mathrm{Re}\,G(a) \ge 0$, and
$\lim_{T \to +\infty} \frac{S(T)}{T^l \mathrm{e}^{a T}} =
\frac{\mathrm{Re}\,G(a)}{\Gamma(l + 1)}$. -/
theorem ikehara_delange_add_analytic {S : ℝ → ℝ} {a l δ : ℝ} {G H : ℂ → ℂ}
    (ha : 0 < a) (hl : -1 < l) (hδ : 0 < δ)
    (hS_nonneg : ∀ x ∈ Ici (0 : ℝ), 0 ≤ S x) (hS_mono : MonotoneOn S (Ici 0))
    (hS_int : ∀ σ ∈ Ioo a (a + δ), IntegrableOn (fun x : ℝ ↦ Real.exp (-σ * x) * S x) (Ioi 0))
    (hG_anal : AnalyticOnNhd ℂ G {s : ℂ | a ≤ s.re ∧ s.re < a + δ})
    (hH_anal : AnalyticOnNhd ℂ H {s : ℂ | a ≤ s.re ∧ s.re < a + δ})
    (h_eq : ∀ s : ℂ, a < s.re → s.re < a + δ →
      (∫ x : ℝ in Ioi 0, (S x : ℂ) * Complex.exp (-s * x)) =
        G s / (s - a) ^ ((l + 1 : ℝ) : ℂ) + H s) :
    (G a).im = 0 ∧ 0 ≤ (G a).re ∧
      Tendsto (fun T : ℝ ↦ S T / (T ^ l * Real.exp (a * T))) atTop
        (𝓝 ((G a).re / Real.Gamma (l + 1))) := by
  have hδ₀ : 0 < δ / 2 := half_pos hδ
  have hl1 : 0 < l + 1 := by linarith
  have hseq := tendsto_real_seq_laplace_add_analytic hl hδ hS_int hG_anal hH_anal h_eq
  have hGa_im : (G a).im = 0 := by
    have him : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 (G a).im) := by
      simpa only [Function.comp_def, Complex.ofReal_im] using
        (Complex.continuous_im.tendsto (G a)).comp hseq
    exact (tendsto_nhds_unique tendsto_const_nhds him).symm
  have hGa_re : 0 ≤ (G a).re := by
    have hre : Tendsto (fun n : ℕ ↦ (δ / 2 / ((n : ℝ) + 2)) ^ (l + 1) *
        ∫ x in Ioi 0, Real.exp (-(a + δ / 2 / ((n : ℝ) + 2)) * x) * S x) atTop (𝓝 (G a).re) := by
      simpa only [Function.comp_def, Complex.ofReal_re] using
        (Complex.continuous_re.tendsto (G a)).comp hseq
    exact ge_of_tendsto' hre fun n ↦ mul_nonneg
      (Real.rpow_pos_of_pos (div_pos (half_pos hδ) (by positivity)) _).le
      (setIntegral_nonneg measurableSet_Ioi fun x hx ↦
        mul_nonneg (Real.exp_pos _).le (hS_nonneg x (mem_Ici.mpr hx.le)))
  refine ⟨hGa_im, hGa_re, ?_⟩
  let f : ℝ → ℝ := fun x ↦ Real.exp (-a * x) * S x
  have hf_nn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x := fun x hx ↦
    mul_nonneg (Real.exp_pos _).le (hS_nonneg x (mem_Ici.mpr hx.le))
  have hf_int : ∀ σ ∈ Ioo 0 (δ / 2),
      IntegrableOn (fun x : ℝ ↦ Real.exp (-σ * x) * f x) (Ioi 0) := by
    intro σ hσ
    refine (hS_int (a + σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩).congr_fun (fun x _ ↦ ?_)
      measurableSet_Ioi
    dsimp only [f]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  let G₀ : ℂ → ℂ := fun z ↦ G (a + z)
  let H₀ : ℂ → ℂ := fun z ↦ H (a + z)
  have hG₀_anal : AnalyticOnNhd ℂ G₀ {z : ℂ | 0 ≤ z.re ∧ z.re ≤ δ / 2} := fun z hz ↦ by
    have hmem : (a : ℂ) + z ∈ {s : ℂ | a ≤ s.re ∧ s.re < a + δ} :=
      ⟨by simp [hz.1], by simp; linarith [hz.2]⟩
    exact (hG_anal _ hmem).comp (analyticAt_const.add analyticAt_id)
  have hH₀_anal : AnalyticOnNhd ℂ H₀ {z : ℂ | 0 ≤ z.re ∧ z.re ≤ δ / 2} := fun z hz ↦ by
    have hmem : (a : ℂ) + z ∈ {s : ℂ | a ≤ s.re ∧ s.re < a + δ} :=
      ⟨by simp [hz.1], by simp; linarith [hz.2]⟩
    exact (hH_anal _ hmem).comp (analyticAt_const.add analyticAt_id)
  let m : ℕ := Nat.ceil (l + 1)
  have hm_pos : 0 < m := Nat.ceil_pos.mpr hl1
  have hm_ge : l + 1 ≤ (m : ℝ) := Nat.le_ceil (l + 1)
  have hm_lt : (m : ℝ) < l + 1 + 1 := Nat.ceil_lt_add_one hl1.le
  let γ : ℝ := (m : ℝ) - (l + 1)
  have hγ0 : 0 ≤ γ := sub_nonneg.mpr hm_ge
  have hlγ : l < 0 → 0 < γ := fun hl_neg ↦ by
    have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm_pos
    dsimp only [γ]; linarith
  let Gm : ℂ → ℂ := dslopeIter G₀ m
  have hGm : AnalyticOnNhd ℂ Gm {z : ℂ | 0 ≤ z.re ∧ z.re ≤ δ / 2} :=
    analyticOnNhd_dslopeIter (s := {z : ℂ | 0 ≤ z.re ∧ z.re ≤ δ / 2})
      ⟨by simp, by simp [hδ₀.le]⟩ hG₀_anal m
  let α : ℕ → ℝ := fun k ↦ l + 1 - k
  have hα_pos : ∀ k < m, 0 < α k := fun k hk ↦ by
    have hk1 : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show k + 1 ≤ m from hk)
    dsimp only [α]; linarith
  let d : ℕ → ℂ := fun k ↦ dslopeIter G₀ k 0 / Complex.Gamma (α k)
  let Q : ℂ → ℂ := fun z ↦ z ^ (γ : ℂ) * Gm z + H₀ z
  have hQ_cont : ContinuousOn Q {z : ℂ | 0 ≤ z.re ∧ z.re ≤ δ / 2} :=
    (((continuousOn_cpow_ofReal_nonneg_aux hγ0).mono fun _ hz ↦ And.left hz).mul
      hGm.continuousOn).add hH₀_anal.continuousOn
  have heq_f : ∀ z : ℂ, 0 < z.re → z.re ≤ δ / 2 →
      (∫ x : ℝ in Ioi 0, (f x : ℂ) * Complex.exp (-z * x)) =
        (∑ k ∈ Finset.range m, d k * Complex.Gamma (α k) * z ^ (-(α k : ℂ))) + Q z := by
    intro z hz0 hzδ₀
    have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz0
    have hlap_f : (∫ x : ℝ in Ioi 0, (f x : ℂ) * Complex.exp (-z * x)) =
        ∫ x : ℝ in Ioi 0, (S x : ℂ) * Complex.exp (-((a : ℂ) + z) * x) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      dsimp only [f]
      rw [Complex.ofReal_mul, Complex.ofReal_exp, mul_comm _ (S x : ℂ), mul_assoc,
        ← Complex.exp_add]
      congr 2; push_cast; ring
    have hg_z := h_eq (a + z) (by simp [hz0]) (by simp; linarith [hzδ₀])
    have hsub : (a : ℂ) + z - a = z := by ring
    rw [hlap_f, hg_z, hsub, show G (a + z) = G₀ z from rfl, show H (a + z) = H₀ z from rfl,
      eq_sum_dslopeIter_add_pow_mul G₀ m z, add_div, Finset.sum_div, add_assoc]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hαk := hα_pos k (Finset.mem_range.mp hk)
      have hG_ne : Complex.Gamma (α k) ≠ 0 := by
        rw [Complex.Gamma_ofReal]
        exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hαk).ne'
      dsimp only [d]
      rw [div_mul_cancel₀ _ hG_ne, mul_div_assoc]
      congr 1
      rw [← Complex.cpow_natCast z k, ← Complex.cpow_sub _ _ hz_ne]
      congr 1; dsimp only [α]; push_cast; ring
    · dsimp only [Q, Gm]
      congr 1
      rw [mul_div_right_comm, ← Complex.cpow_natCast z m, ← Complex.cpow_sub _ _ hz_ne]
      congr 2; dsimp only [γ]; push_cast; ring
  have hc_nonneg : 0 ≤ (G a).re / Real.Gamma (l + 1) :=
    div_nonneg hGa_re (Real.Gamma_pos_of_pos hl1).le
  refine tendsto_div_rpow_of_tauberianKernelScale_tendsto ha hl hS_nonneg hS_mono hc_nonneg
    (fun R hR T ↦ integrableOn_tauberianKernelScale_of_sum_rpow_add_boundary
      hδ₀ hf_nn hf_int hα_pos hQ_cont heq_f hR T) fun R hR ↦ ?_
  have hc_lim : Tendsto (fun T : ℝ ↦
      (((∫ x in Ioi 0, f x * tauberianKernelScale R (T - x) : ℝ) / T ^ l : ℝ) : ℂ))
      atTop (𝓝 (d 0)) := by
    have hsum_lim :=
      tendsto_sum_gamma_poles_div_rpow_aux (d := d) hl hR hm_pos hα_pos
    have hrem1 := tendsto_oscillatory_cpow_remainder_div_rpow hR hl hδ₀ (by linarith) hlγ hGm
    have hrem2 := tendsto_oscillatory_analytic_div_rpow hR hl hδ₀ hH₀_anal
    have htot := hsum_lim.add (hrem1.add hrem2)
    rw [add_zero, add_zero] at htot
    refine htot.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T _
    have him_mem : ∀ u : ℝ, (2 * Real.pi * Complex.I * u : ℂ) ∈
        {z : ℂ | 0 ≤ z.re ∧ z.re ≤ δ / 2} := fun u ↦ ⟨by simp, by simp [hδ₀.le]⟩
    have hcont1 : Continuous (fun u : ℝ ↦ tauberianSymbol (u / R) *
        Complex.exp (2 * Real.pi * Complex.I * u * T) *
        ((2 * Real.pi * Complex.I * u) ^ (γ : ℂ) * Gm (2 * Real.pi * Complex.I * u))) :=
      ((continuous_tauberianSymbol.comp (continuous_id.div_const R)).mul (by fun_prop)).mul
        (((continuousOn_cpow_ofReal_nonneg_aux hγ0).comp_continuous (by fun_prop)
          fun u ↦ by simp).mul
          (hGm.continuousOn.comp_continuous (by fun_prop) him_mem))
    have hcont2 : Continuous (fun u : ℝ ↦ tauberianSymbol (u / R) *
        Complex.exp (2 * Real.pi * Complex.I * u * T) * H₀ (2 * Real.pi * Complex.I * u)) :=
      ((continuous_tauberianSymbol.comp (continuous_id.div_const R)).mul (by fun_prop)).mul
        (hH₀_anal.continuousOn.comp_continuous (by fun_prop) him_mem)
    have hsplit : (∫ u in (-R)..R, tauberianSymbol (u / R) *
        Complex.exp (2 * Real.pi * Complex.I * u * T) * Q (2 * Real.pi * Complex.I * u)) =
        (∫ u in (-R)..R, tauberianSymbol (u / R) *
          Complex.exp (2 * Real.pi * Complex.I * u * T) *
          ((2 * Real.pi * Complex.I * u) ^ (γ : ℂ) * Gm (2 * Real.pi * Complex.I * u))) +
        (∫ u in (-R)..R, tauberianSymbol (u / R) *
          Complex.exp (2 * Real.pi * Complex.I * u * T) * H₀ (2 * Real.pi * Complex.I * u)) := by
      rw [← intervalIntegral.integral_add (hcont1.intervalIntegrable (-R) R)
        (hcont2.intervalIntegrable (-R) R)]
      exact intervalIntegral.integral_congr fun u _ ↦ by dsimp only [Q]; ring
    rw [Complex.ofReal_div,
      tauberianKernelScale_eq_sum_rpow_add_boundary hδ₀ hf_nn hf_int hα_pos hQ_cont heq_f hR T,
      hsplit, add_div, add_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.ofReal_div, mul_div_assoc]
  have hd0_re : (d 0).re = (G a).re / Real.Gamma (l + 1) := by
    have hα0 : α 0 = l + 1 := by dsimp only [α]; simp
    have hG0 : dslopeIter G₀ 0 0 = ((G a).re : ℂ) := by
      rw [dslopeIter_zero]
      dsimp only [G₀]
      rw [add_zero]
      apply Complex.ext <;> simp [hGa_im]
    dsimp only [d]
    rw [hα0, hG0, Complex.Gamma_ofReal, ← Complex.ofReal_div, Complex.ofReal_re]
  simpa only [Function.comp_def, Complex.ofReal_re, hd0_re] using
    (Complex.continuous_re.tendsto (d 0)).comp hc_lim

/-- **Ikehara–Delange Laplace Tauberian Theorem with Additive Analytic Remainder** (closed
half-plane version): if $S \ge 0$ is non-decreasing on $[0, \infty)$, $a > 0$, $l > -1$,
$x \mapsto \mathrm{e}^{-\sigma x} S(x)$ is integrable on $(0, \infty)$ for all $\sigma > a$, and
$G, H : \mathbb{C} \to \mathbb{C}$ are analytic on a neighborhood of
$\{s \in \mathbb{C} \mid \mathrm{Re}\,s \ge a\}$ with
$\int_0^\infty S(x) \mathrm{e}^{-s x}\,\mathrm{d}x = G(s) / (s - a)^{l + 1} + H(s)$ for all
$\mathrm{Re}\,s > a$, then $\mathrm{Im}\,G(a) = 0$, $\mathrm{Re}\,G(a) \ge 0$, and
$\lim_{T \to +\infty} \frac{S(T)}{T^l \mathrm{e}^{a T}} =
\frac{\mathrm{Re}\,G(a)}{\Gamma(l + 1)}$. -/
theorem ikehara_delange_add_analytic_halfPlane {S : ℝ → ℝ} {a l : ℝ} {G H : ℂ → ℂ}
    (ha : 0 < a) (hl : -1 < l)
    (hS_nonneg : ∀ x ∈ Ici (0 : ℝ), 0 ≤ S x) (hS_mono : MonotoneOn S (Ici 0))
    (hS_int : ∀ σ > a, IntegrableOn (fun x : ℝ ↦ Real.exp (-σ * x) * S x) (Ioi 0))
    (hG_anal : AnalyticOnNhd ℂ G {s : ℂ | a ≤ s.re})
    (hH_anal : AnalyticOnNhd ℂ H {s : ℂ | a ≤ s.re})
    (h_eq : ∀ s : ℂ, a < s.re →
      (∫ x : ℝ in Ioi 0, (S x : ℂ) * Complex.exp (-s * x)) =
        G s / (s - a) ^ ((l + 1 : ℝ) : ℂ) + H s) :
    (G a).im = 0 ∧ 0 ≤ (G a).re ∧
      Tendsto (fun T : ℝ ↦ S T / (T ^ l * Real.exp (a * T))) atTop
        (𝓝 ((G a).re / Real.Gamma (l + 1))) :=
  ikehara_delange_add_analytic ha hl one_pos hS_nonneg hS_mono (fun σ hσ ↦ hS_int σ hσ.1)
    (hG_anal.mono fun _ hs ↦ And.left hs) (hH_anal.mono fun _ hs ↦ And.left hs)
    (fun s hs _ ↦ h_eq s hs)

end LaplaceTransform

end LaplaceAddAnalytic

section LSeriesIkeharaDelange

open Asymptotics Filter MeasureTheory Set
open scoped Topology

namespace LSeries

private lemma restrict_Ioi_zero_restrict_Ici {t : ℝ} (ht : 0 ≤ t) :
    (volume.restrict (Ioi (0 : ℝ))).restrict (Ici t) = volume.restrict (Ioi t) := by
  rw [Measure.restrict_restrict measurableSet_Ici]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have heq : Ici (0 : ℝ) ∩ Ioi 0 = Ioi 0 :=
      Set.ext fun x ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨le_of_lt h, h⟩⟩
    rw [heq]
  · have heq : Ici t ∩ Ioi 0 = Ici t :=
      Set.ext fun x ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, lt_of_lt_of_le ht_pos h⟩⟩
    rw [heq, restrict_Ioi_eq_restrict_Ici]

private noncomputable def stepLaplaceTerm (a : ℕ → ℝ) (s : ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  if n = 0 then 0 else indicator (Ici (Real.log n)) (fun y ↦ (a n : ℂ) * Complex.exp (-s * y)) x

private lemma tsum_stepLaplaceTerm_eq (a : ℕ → ℝ) (s : ℂ) (x : ℝ) :
    (∑' n : ℕ, stepLaplaceTerm a s n x) =
      ((∑ n ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, a n : ℝ) : ℂ) * Complex.exp (-s * x) := by
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊Real.exp x⌋₊)]
  · rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnx⟩
    have hn0 : n ≠ 0 := by omega
    have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlog_le : Real.log (n : ℝ) ≤ x :=
      (Real.log_le_iff_le_exp hn_pos).mpr ((Nat.le_floor_iff (Real.exp_pos x).le).mp hnx)
    simp only [stepLaplaceTerm, hn0, ↓reduceIte, indicator_of_mem (mem_Ici.mpr hlog_le)]
  · intro n hn
    by_cases hn0 : n = 0
    · simp [stepLaplaceTerm, hn0]
    · have hn1 : 1 ≤ n := by omega
      have hgt : ⌊Real.exp x⌋₊ < n := by
        by_contra hle
        exact hn (Finset.mem_Icc.mpr ⟨hn1, not_lt.mp hle⟩)
      have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hx_lt : x < Real.log (n : ℝ) :=
        (Real.lt_log_iff_exp_lt hn_pos).mpr ((Nat.floor_lt (Real.exp_pos x).le).mp hgt)
      simp only [stepLaplaceTerm, hn0, ↓reduceIte,
        indicator_of_notMem (show x ∉ Ici (Real.log n) by simp [hx_lt])]

private lemma integrableOn_and_integral_stepLaplaceTerm {a : ℕ → ℝ}
    (ha : ∀ n, 1 ≤ n → 0 ≤ a n) {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    IntegrableOn (stepLaplaceTerm a s n) (Ioi 0) ∧
      (∫ x in Ioi 0, stepLaplaceTerm a s n x) = LSeries.term (fun k ↦ (a k : ℂ)) s n / s ∧
      (∫ x in Ioi 0, ‖stepLaplaceTerm a s n x‖) =
        ‖LSeries.term (fun k ↦ (a k : ℂ)) s n‖ / s.re := by
  by_cases hn0 : n = 0
  · subst hn0
    have hz : stepLaplaceTerm a s 0 = fun _ ↦ 0 := by ext x; simp [stepLaplaceTerm]
    rw [hz]
    exact ⟨integrableOn_zero, by simp, by simp⟩
  · have hn1 : 1 ≤ n := by omega
    have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have ha_nn : 0 ≤ a n := ha n hn1
    have hint_cexp : IntegrableOn (fun y : ℝ ↦ (a n : ℂ) * Complex.exp (-s * y))
        (Ioi (Real.log n)) := by
      have h1 : IntegrableOn (fun y : ℝ ↦ Complex.exp (-s * y)) (Ioi (Real.log n)) := by
        have hb := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) (Real.log n)
        refine hb.norm.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
        rw [Complex.norm_exp, Real.norm_of_nonneg (Real.exp_pos _).le]
        simp
      exact h1.const_mul (a n : ℂ)
    have hint_step : IntegrableOn (stepLaplaceTerm a s n) (Ioi 0) := by
      have h : stepLaplaceTerm a s n =
          indicator (Ici (Real.log n)) (fun y : ℝ ↦ (a n : ℂ) * Complex.exp (-s * y)) := by
        ext x; simp [stepLaplaceTerm, hn0]
      rw [h, IntegrableOn, integrable_indicator_iff measurableSet_Ici, IntegrableOn,
        restrict_Ioi_zero_restrict_Ici hlog_nn]
      exact hint_cexp
    have hexp_log : Complex.exp (-s * (Real.log (n : ℝ) : ℂ)) = (n : ℂ) ^ (-s) := by
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      rw [Complex.cpow_def_of_ne_zero hnC, ← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le,
        mul_comm]
    have hval : (∫ x in Ioi 0, stepLaplaceTerm a s n x) =
        LSeries.term (fun k ↦ (a k : ℂ)) s n / s := by
      have h : stepLaplaceTerm a s n =
          indicator (Ici (Real.log n)) (fun y : ℝ ↦ (a n : ℂ) * Complex.exp (-s * y)) := by
        ext x; simp [stepLaplaceTerm, hn0]
      rw [h, integral_indicator measurableSet_Ici, restrict_Ioi_zero_restrict_Ici hlog_nn,
        integral_const_mul, integral_exp_mul_complex_Ioi (by simp [hs]) (Real.log n),
        neg_div_neg_eq, hexp_log, LSeries.term_of_ne_zero hn0, Complex.cpow_neg]
      ring
    have hnorm : (∫ x in Ioi 0, ‖stepLaplaceTerm a s n x‖) =
        ‖LSeries.term (fun k ↦ (a k : ℂ)) s n‖ / s.re := by
      have h : (fun x : ℝ ↦ ‖stepLaplaceTerm a s n x‖) =
          indicator (Ici (Real.log n)) (fun y : ℝ ↦ a n * Real.exp (-s.re * y)) := by
        ext x
        simp only [stepLaplaceTerm, hn0, ↓reduceIte, norm_indicator_eq_indicator_norm]
        congr 1 with y
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha_nn, Complex.norm_exp]
        simp
      have hexp_re : Real.exp (-s.re * Real.log (n : ℝ)) = (n : ℝ) ^ (-s.re) := by
        rw [Real.rpow_def_of_pos hn_pos, mul_comm]
      have hterm_norm : ‖LSeries.term (fun k ↦ (a k : ℂ)) s n‖ = a n * (n : ℝ) ^ (-s.re) := by
        rw [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_real, Real.norm_of_nonneg ha_nn,
          ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, div_eq_mul_inv,
          ← Real.rpow_neg hn_pos.le]
      rw [h, integral_indicator measurableSet_Ici, restrict_Ioi_zero_restrict_Ici hlog_nn,
        integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hs) (Real.log n),
        neg_div_neg_eq, hexp_re, hterm_norm, mul_div_assoc]
    exact ⟨hint_step, hval, hnorm⟩

/-- If $a : \mathbb{N} \to \mathbb{R}$ has non-negative coefficients for $n \ge 1$ and its
Dirichlet series converges absolutely at $\sigma > 0$, then
$x \mapsto \mathrm{e}^{-\sigma x} \sum_{1 \le n \le \mathrm{e}^x} a_n$ is integrable on
$(0, \infty)$. -/
theorem integrableOn_exp_neg_mul_sum_Icc_floor_exp {a : ℕ → ℝ} {σ : ℝ}
    (hσ : 0 < σ) (ha : ∀ n, 1 ≤ n → 0 ≤ a n)
    (hsum : LSeriesSummable (fun n ↦ (a n : ℂ)) σ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-σ * x) * ∑ n ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, a n)
      (Ioi 0) := by
  let S : ℝ → ℝ := fun x ↦ ∑ n ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, a n
  have hS_mono : Monotone S := fun x y hxy ↦
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (Nat.floor_mono (Real.exp_le_exp.mpr hxy)))
      fun n hn _ ↦ ha n (Finset.mem_Icc.mp hn).1
  have hmeas : Measurable (fun x : ℝ ↦ Real.exp (-σ * x) * S x) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
      hS_mono.measurable
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hstep := fun n ↦
    integrableOn_and_integral_stepLaplaceTerm ha (s := (σ : ℂ)) (by simp [hσ]) n
  have hnorm_sum : Summable (fun n : ℕ ↦ ∫ x in Ioi 0, ‖stepLaplaceTerm a (σ : ℂ) n x‖) := by
    simp_rw [fun n ↦ (hstep n).2.2, Complex.ofReal_re]
    exact hsum.norm.div_const σ
  have hlhs_eq : (∫⁻ x in Ioi 0, ‖Real.exp (-σ * x) * ∑ n ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, a n‖ₑ) =
      ∫⁻ x in Ioi 0, ‖∑' n : ℕ, stepLaplaceTerm a (σ : ℂ) n x‖ₑ := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [tsum_stepLaplaceTerm_eq a (σ : ℂ) x]
    have hexp : Complex.exp (-(σ : ℂ) * (x : ℂ)) = (Real.exp (-σ * x) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hexp, ← Complex.ofReal_mul, mul_comm _ (Real.exp (-σ * x)), eNorm_eq_nnNorm,
      eNorm_eq_nnNorm, Complex.nnNorm_real]
  rw [hlhs_eq]
  calc
    (∫⁻ x in Ioi 0, ‖∑' n : ℕ, stepLaplaceTerm a (σ : ℂ) n x‖ₑ) ≤
        ∫⁻ x in Ioi 0, ∑' n : ℕ, ‖stepLaplaceTerm a (σ : ℂ) n x‖ₑ :=
      lintegral_mono fun x ↦ eNorm_tsum_le_tsum_eNorm
    _ = ∑' n : ℕ, ∫⁻ x in Ioi 0, ‖stepLaplaceTerm a (σ : ℂ) n x‖ₑ :=
      lintegral_tsum fun n ↦ (hstep n).1.1.aemeasurable.eNorm
    _ < ⊤ := by
      have heq : (fun n : ℕ ↦ ∫⁻ x in Ioi 0, ‖stepLaplaceTerm a (σ : ℂ) n x‖ₑ) =
          fun n : ℕ ↦ ‖∫ x in Ioi 0, ‖stepLaplaceTerm a (σ : ℂ) n x‖‖ₑ := by
        ext n
        rw [← ofReal_integral_norm_eq_lintegral_eNorm (hstep n).1,
          Real.eNorm_eq_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      rw [heq, lt_top_iff_ne_top]
      exact ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp hnorm_sum.abs)

/-- Mellin–Laplace identity for non-negative Dirichlet series: if $a_n \ge 0$ for $n \ge 1$,
$\mathrm{Re}\,s > 0$, and $\sum_{n=1}^\infty a_n n^{-s} = v$, then
$\int_0^\infty \bigl(\sum_{1 \le n \le \mathrm{e}^x} a_n\bigr) \mathrm{e}^{-s x}\,\mathrm{d}x =
v / s$. -/
theorem integral_sum_Icc_floor_exp_mul_cexp {a : ℕ → ℝ} {s v : ℂ}
    (hs : 0 < s.re) (ha : ∀ n, 1 ≤ n → 0 ≤ a n)
    (hhas : LSeriesHasSum (fun n ↦ (a n : ℂ)) s v) :
    (∫ x : ℝ in Ioi 0,
      ((∑ n ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, a n : ℝ) : ℂ) * Complex.exp (-s * x)) = v / s := by
  have hstep := fun n ↦ integrableOn_and_integral_stepLaplaceTerm ha hs n
  have hnorm_sum : Summable (fun n : ℕ ↦ ∫ x in Ioi 0, ‖stepLaplaceTerm a s n x‖) := by
    simp_rw [fun n ↦ (hstep n).2.2]
    exact hhas.LSeriesSummable.norm.div_const s.re
  have hhas_int := hasSum_integral_of_summable_integral_norm (fun n ↦ (hstep n).1) hnorm_sum
  simp_rw [fun n ↦ (hstep n).2.1] at hhas_int
  have hcongr : (∫ x : ℝ in Ioi 0, ∑' n : ℕ, stepLaplaceTerm a s n x) =
      ∫ x : ℝ in Ioi 0,
        ((∑ n ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, a n : ℝ) : ℂ) * Complex.exp (-s * x) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ tsum_stepLaplaceTerm_eq a s x
  rw [hcongr] at hhas_int
  exact hhas_int.unique (hhas.div_const s)

/-- **Ikehara–Delange Tauberian Theorem for Dirichlet Series**: let
$a : \mathbb{N} \to \mathbb{R}$ satisfy $a_n \ge 0$ for all $n \ge 1$, let $\alpha > 0$ and
$w > 0$, and let $g, h : \mathbb{C} \to \mathbb{C}$ be analytic on a neighborhood of
$\{s \in \mathbb{C} \mid \mathrm{Re}\,s \ge \alpha\}$. If
$\sum_{n=1}^\infty a_n n^{-s} = g(s) (s - \alpha)^{-w} + h(s)$ for all $\mathrm{Re}\,s > \alpha$,
then $\mathrm{Im}\,g(\alpha) = 0$, $\mathrm{Re}\,g(\alpha) \ge 0$, and
$\lim_{X \to +\infty} \frac{\sum_{1 \le n \le X} a_n}{X^\alpha (\log X)^{w - 1}} =
\frac{\mathrm{Re}\,g(\alpha)}{\alpha\,\Gamma(w)}$. -/
theorem ikehara_delange {a : ℕ → ℝ} {α w : ℝ} {g h : ℂ → ℂ}
    (hα : 0 < α) (hw : 0 < w) (ha : ∀ n, 1 ≤ n → 0 ≤ a n)
    (hg : AnalyticOnNhd ℂ g {s : ℂ | α ≤ s.re})
    (hh : AnalyticOnNhd ℂ h {s : ℂ | α ≤ s.re})
    (hL : ∀ s : ℂ, α < s.re →
      LSeriesHasSum (fun n ↦ (a n : ℂ)) s (g s * (s - α) ^ (-(w : ℂ)) + h s)) :
    (g α).im = 0 ∧ 0 ≤ (g α).re ∧
      Tendsto (fun X : ℝ ↦
        (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n) / (X ^ α * (Real.log X) ^ (w - 1)))
        atTop (𝓝 ((g α).re / (α * Real.Gamma w))) := by
  let S : ℝ → ℝ := fun x ↦ ∑ n ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, a n
  have hS_nonneg : ∀ x ∈ Ici (0 : ℝ), 0 ≤ S x := fun x _ ↦
    Finset.sum_nonneg fun n hn ↦ ha n (Finset.mem_Icc.mp hn).1
  have hS_mono : MonotoneOn S (Ici 0) := fun x _ y _ hxy ↦
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (Nat.floor_mono (Real.exp_le_exp.mpr hxy)))
      fun n hn _ ↦ ha n (Finset.mem_Icc.mp hn).1
  have hS_int : ∀ σ > α, IntegrableOn (fun x : ℝ ↦ Real.exp (-σ * x) * S x) (Ioi 0) :=
    fun σ hσ ↦ integrableOn_exp_neg_mul_sum_Icc_floor_exp (hα.trans hσ) ha
      (hL σ (by simpa using hσ)).LSeriesSummable
  let G : ℂ → ℂ := fun s ↦ g s / s
  let H : ℂ → ℂ := fun s ↦ h s / s
  have hs_ne : ∀ s ∈ {s : ℂ | α ≤ s.re}, s ≠ 0 := by
    rintro s hs rfl; simp at hs; linarith
  have hG_anal : AnalyticOnNhd ℂ G {s : ℂ | α ≤ s.re} :=
    fun s hs ↦ (hg s hs).div analyticAt_id (hs_ne s hs)
  have hH_anal : AnalyticOnNhd ℂ H {s : ℂ | α ≤ s.re} :=
    fun s hs ↦ (hh s hs).div analyticAt_id (hs_ne s hs)
  have hl : -1 < w - 1 := by linarith
  have h_eq : ∀ s : ℂ, α < s.re →
      (∫ x : ℝ in Ioi 0, (S x : ℂ) * Complex.exp (-s * x)) =
        G s / (s - α) ^ ((w - 1 + 1 : ℝ) : ℂ) + H s := by
    intro s hs
    rw [integral_sum_Icc_floor_exp_mul_cexp (hα.trans hs) ha (hL s hs), sub_add_cancel,
      Complex.cpow_neg, add_div]
    dsimp only [G, H]
    ring
  obtain ⟨hGim, hGre, hTlim⟩ :=
    LaplaceTransform.ikehara_delange_add_analytic_halfPlane hα hl hS_nonneg hS_mono hS_int
      hG_anal hH_anal h_eq
  have hGα : G α = ((α⁻¹ : ℝ) : ℂ) * g α := by
    dsimp only [G]; rw [Complex.ofReal_inv, div_eq_inv_mul]
  have hα_inv_pos : 0 < α⁻¹ := inv_pos.mpr hα
  have hg_im : (g α).im = 0 := by
    rw [hGα, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hGim
    exact (mul_eq_zero.mp hGim).resolve_left hα_inv_pos.ne'
  have hg_re : 0 ≤ (g α).re := by
    rw [hGα, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hGre
    exact nonneg_of_mul_nonneg_right hGre hα_inv_pos
  refine ⟨hg_im, hg_re, ?_⟩
  have hrhs : (G α).re / Real.Gamma (w - 1 + 1) = (g α).re / (α * Real.Gamma w) := by
    rw [sub_add_cancel, hGα, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, inv_mul_eq_div, div_div]
  rw [hrhs] at hTlim
  refine (hTlim.comp Real.tendsto_log_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
  have hX0 : 0 < X := zero_lt_one.trans hX
  dsimp only [Function.comp_def, S]
  rw [Real.exp_log hX0, mul_comm α (Real.log X), ← Real.rpow_def_of_pos hX0,
    mul_comm _ (X ^ α)]

/-- Real little-$o$ form of `LSeries.ikehara_delange`: under the hypotheses of
`LSeries.ikehara_delange`,
$\sum_{1 \le n \le X} a_n - \frac{\mathrm{Re}\,g(\alpha)}{\alpha\,\Gamma(w)} X^\alpha
(\log X)^{w - 1} = o\bigl(X^\alpha (\log X)^{w - 1}\bigr)$ as $X \to +\infty$. -/
theorem ikehara_delange_isLittleO_real {a : ℕ → ℝ} {α w : ℝ} {g h : ℂ → ℂ}
    (hα : 0 < α) (hw : 0 < w) (ha : ∀ n, 1 ≤ n → 0 ≤ a n)
    (hg : AnalyticOnNhd ℂ g {s : ℂ | α ≤ s.re})
    (hh : AnalyticOnNhd ℂ h {s : ℂ | α ≤ s.re})
    (hL : ∀ s : ℂ, α < s.re →
      LSeriesHasSum (fun n ↦ (a n : ℂ)) s (g s * (s - α) ^ (-(w : ℂ)) + h s)) :
    (fun X : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n) -
      ((g α).re / (α * Real.Gamma w)) * (X ^ α * (Real.log X) ^ (w - 1))) =o[atTop]
      fun X : ℝ ↦ X ^ α * (Real.log X) ^ (w - 1) := by
  obtain ⟨_, _, hlim⟩ := ikehara_delange hα hw ha hg hh hL
  have hden_pos : ∀ᶠ X : ℝ in atTop, 0 < X ^ α * (Real.log X) ^ (w - 1) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
    exact mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hX) α)
      (Real.rpow_pos_of_pos (Real.log_pos hX) (w - 1))
  refine isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [hden_pos] with X hX h0
    exact absurd h0 hX.ne'
  · have hsub : Tendsto (fun X : ℝ ↦
        (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n) / (X ^ α * (Real.log X) ^ (w - 1)) -
          (g α).re / (α * Real.Gamma w)) atTop (𝓝 0) := by
      simpa only [sub_self] using hlim.sub_const ((g α).re / (α * Real.Gamma w))
    refine hsub.congr' ?_
    filter_upwards [hden_pos] with X hX
    rw [sub_div, mul_div_cancel_right₀ _ hX.ne']

/-- Complex little-$o$ form of `LSeries.ikehara_delange`: under the hypotheses of
`LSeries.ikehara_delange`,
$\sum_{1 \le n \le X} a_n - \frac{g(\alpha)}{\alpha\,\Gamma(w)} X^\alpha (\log X)^{w - 1} =
o\bigl(X^\alpha (\log X)^{w - 1}\bigr)$ in $\mathbb{C}$ as $X \to +\infty$. -/
theorem ikehara_delange_isLittleO {a : ℕ → ℝ} {α w : ℝ} {g h : ℂ → ℂ}
    (hα : 0 < α) (hw : 0 < w) (ha : ∀ n, 1 ≤ n → 0 ≤ a n)
    (hg : AnalyticOnNhd ℂ g {s : ℂ | α ≤ s.re})
    (hh : AnalyticOnNhd ℂ h {s : ℂ | α ≤ s.re})
    (hL : ∀ s : ℂ, α < s.re →
      LSeriesHasSum (fun n ↦ (a n : ℂ)) s (g s * (s - α) ^ (-(w : ℂ)) + h s)) :
    (fun X : ℝ ↦ ((∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n : ℝ) : ℂ) -
      (g α / ((α : ℂ) * Complex.Gamma w)) * ((X ^ α * (Real.log X) ^ (w - 1) : ℝ) : ℂ)) =o[atTop]
      fun X : ℝ ↦ ((X ^ α * (Real.log X) ^ (w - 1) : ℝ) : ℂ) := by
  obtain ⟨him, _, _⟩ := ikehara_delange hα hw ha hg hh hL
  have hreal := ikehara_delange_isLittleO_real hα hw ha hg hh hL
  have hcoef : (((g α).re / (α * Real.Gamma w) : ℝ) : ℂ) =
      g α / ((α : ℂ) * Complex.Gamma w) := by
    have hgα : ((g α).re : ℂ) = g α := by apply Complex.ext <;> simp [him]
    rw [Complex.ofReal_div, Complex.ofReal_mul, hgα, Complex.Gamma_ofReal]
  rw [isLittleO_iff] at hreal ⊢
  intro ε hε
  filter_upwards [hreal hε] with X hX
  rw [← hcoef, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real]
  exact hX

/-- Simple-pole specialization of `LSeries.ikehara_delange` at $\alpha = 1$, $w = 1$: if
$a_n \ge 0$ for all $n \ge 1$, $h : \mathbb{C} \to \mathbb{C}$ is analytic on a neighborhood of
$\{\mathrm{Re}\,s \ge 1\}$, and $\sum_{n=1}^\infty a_n n^{-s} = r / (s - 1) + h(s)$ for all
$\mathrm{Re}\,s > 1$, then $\mathrm{Im}\,r = 0$, $\mathrm{Re}\,r \ge 0$, and
$\sum_{1 \le n \le X} a_n - (\mathrm{Re}\,r) X = o(X)$ as $X \to +\infty$. -/
theorem ikehara_delange_simple_pole {a : ℕ → ℝ} {r : ℂ} {h : ℂ → ℂ}
    (ha : ∀ n, 1 ≤ n → 0 ≤ a n)
    (hh : AnalyticOnNhd ℂ h {s : ℂ | 1 ≤ s.re})
    (hL : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n ↦ (a n : ℂ)) s (r / (s - 1) + h s)) :
    r.im = 0 ∧ 0 ≤ r.re ∧
      ((fun X : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n) - r.re * X) =o[atTop] fun X : ℝ ↦ X) := by
  have hg : AnalyticOnNhd ℂ (fun _ : ℂ ↦ r) {s : ℂ | (1 : ℝ) ≤ s.re} :=
    fun _ _ ↦ analyticAt_const
  have hL' : ∀ s : ℂ, (1 : ℝ) < s.re →
      LSeriesHasSum (fun n ↦ (a n : ℂ)) s
        (r * (s - (1 : ℝ)) ^ (-((1 : ℝ) : ℂ)) + h s) := by
    intro s hs
    simpa only [Complex.ofReal_one, Complex.cpow_neg_one, div_eq_mul_inv] using hL s hs
  obtain ⟨him, hre, _⟩ := ikehara_delange one_pos one_pos ha hg hh hL'
  have ho := ikehara_delange_isLittleO_real one_pos one_pos ha hg hh hL'
  rw [Real.Gamma_one, mul_one, div_one, sub_self] at ho
  refine ⟨him, hre, ?_⟩
  refine (ho.congr' ?_ ?_)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    rw [Real.rpow_one, Real.rpow_zero, mul_one]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    rw [Real.rpow_one, Real.rpow_zero, mul_one]

/-- Natural-number partial-sum form of `LSeries.ikehara_delange_simple_pole`: under the same
hypotheses, $\sum_{1 \le n \le N} a_n - (\mathrm{Re}\,r) N = o(N)$ as $N \to \infty$ in
$\mathbb{N}$. -/
theorem ikehara_delange_simple_pole_nat {a : ℕ → ℝ} {r : ℂ} {h : ℂ → ℂ}
    (ha : ∀ n, 1 ≤ n → 0 ≤ a n)
    (hh : AnalyticOnNhd ℂ h {s : ℂ | 1 ≤ s.re})
    (hL : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n ↦ (a n : ℂ)) s (r / (s - 1) + h s)) :
    (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, a n) - r.re * (N : ℝ)) =o[atTop] fun N : ℕ ↦ (N : ℝ) := by
  obtain ⟨_, _, ho⟩ := ikehara_delange_simple_pole ha hh hL
  simpa only [Function.comp_def, Nat.floor_natCast] using
    ho.comp_tendsto tendsto_natCast_atTop_atTop

/-! ### Sharpness of coefficient non-negativity -/

private def dipoleCoeffTerm (k n : ℕ) : ℝ :=
  if n = 4 ^ (k + 1) then (4 : ℝ) ^ (k + 1)
  else if n = 4 ^ (k + 1) + 1 then -((4 : ℝ) ^ (k + 1))
  else 0

private noncomputable def dipoleCoeff (n : ℕ) : ℝ :=
  ∑' k : ℕ, dipoleCoeffTerm k n

private noncomputable def dipoleDirichletTerm (k : ℕ) (s : ℂ) : ℂ :=
  (4 : ℂ) ^ (k + 1) *
    (((4 ^ (k + 1) : ℕ) : ℂ) ^ (-s) - ((4 ^ (k + 1) + 1 : ℕ) : ℂ) ^ (-s))

private def dipoleIndex (m : ℕ) : ℕ :=
  4 ^ (m / 2 + 1) + m % 2

private lemma strictMono_dipoleIndex : StrictMono dipoleIndex := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  dsimp only [dipoleIndex]
  rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
  · have hdiv : (m + 1) / 2 = m / 2 := by omega
    have hmod : (m + 1) % 2 = 1 := by omega
    rw [hm0, hdiv, hmod]
    omega
  · have hdiv : (m + 1) / 2 = m / 2 + 1 := by omega
    have hmod : (m + 1) % 2 = 0 := by omega
    have hpow : 1 ≤ 4 ^ (m / 2 + 1) := Nat.one_le_pow _ _ (by norm_num)
    have hmul : 4 ^ (m / 2 + 1 + 1) = 4 ^ (m / 2 + 1) * 4 := rfl
    rw [hm1, hdiv, hmod, hmul]
    omega

private lemma dipoleCoeff_eq_sum_range (K : ℕ) {n : ℕ} (hn : n ≤ 4 ^ (K + 1)) :
    dipoleCoeff n = ∑ k ∈ Finset.range (K + 1), dipoleCoeffTerm k n := by
  rw [dipoleCoeff, tsum_eq_sum (s := Finset.range (K + 1))]
  intro k hk
  have hge : K + 1 ≤ k := not_lt.mp (mt Finset.mem_range.mpr hk)
  have hpow : 4 ^ (K + 2) ≤ 4 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlt1 : n < 4 ^ (k + 1) := by
    have h4 : 4 ^ (K + 1) < 4 ^ (K + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  simp [dipoleCoeffTerm, hlt1.ne, (show n ≠ 4 ^ (k + 1) + 1 by omega)]

private lemma dipoleCoeff_of_notMem_range {n : ℕ} (hn : n ∉ Set.range dipoleIndex) :
    dipoleCoeff n = 0 := by
  have h0 : ∀ k : ℕ, dipoleCoeffTerm k n = 0 := fun k ↦ by
    have hne1 : n ≠ 4 ^ (k + 1) := fun h ↦ hn ⟨2 * k, by simp [dipoleIndex, h]⟩
    have hne2 : n ≠ 4 ^ (k + 1) + 1 := fun h ↦
      hn ⟨2 * k + 1, by
        have hd : (2 * k + 1) / 2 = k := by omega
        have hm : (2 * k + 1) % 2 = 1 := by omega
        rw [dipoleIndex, hd, hm, h]⟩
    simp [dipoleCoeffTerm, hne1, hne2]
  simp [dipoleCoeff, h0]

private lemma dipoleCoeff_dipoleIndex_even (k : ℕ) :
    dipoleCoeff (dipoleIndex (2 * k)) = (4 : ℝ) ^ (k + 1) := by
  have hidx : dipoleIndex (2 * k) = 4 ^ (k + 1) := by simp [dipoleIndex]
  rw [hidx, dipoleCoeff, tsum_eq_single k]
  · simp [dipoleCoeffTerm]
  · intro j hj
    have hne1 : 4 ^ (k + 1) ≠ 4 ^ (j + 1) := fun h ↦ by
      have hk_eq := Nat.pow_right_injective (by norm_num : 2 ≤ 4) h
      omega
    have hne2 : 4 ^ (k + 1) ≠ 4 ^ (j + 1) + 1 := fun h ↦ by
      rw [pow_succ, pow_succ] at h; omega
    simp [dipoleCoeffTerm, hne1, hne2]

private lemma dipoleCoeff_dipoleIndex_odd (k : ℕ) :
    dipoleCoeff (dipoleIndex (2 * k + 1)) = -((4 : ℝ) ^ (k + 1)) := by
  have hd : (2 * k + 1) / 2 = k := by omega
  have hm : (2 * k + 1) % 2 = 1 := by omega
  have hidx : dipoleIndex (2 * k + 1) = 4 ^ (k + 1) + 1 := by simp [dipoleIndex, hd, hm]
  rw [hidx, dipoleCoeff, tsum_eq_single k]
  · simp [dipoleCoeffTerm]
  · intro j hj
    have hne1 : 4 ^ (k + 1) + 1 ≠ 4 ^ (j + 1) := fun h ↦ by
      rw [pow_succ, pow_succ] at h; omega
    have hne2 : k ≠ j := hj.symm
    simp [dipoleCoeffTerm, hne1, hne2]

private lemma sum_Icc_dipoleCoeff_four_pow (K : ℕ) :
    (∑ n ∈ Finset.Icc 1 (4 ^ (K + 1)), dipoleCoeff n) = (4 : ℝ) ^ (K + 1) := by
  have hcongr : (∑ n ∈ Finset.Icc 1 (4 ^ (K + 1)), dipoleCoeff n) =
      ∑ n ∈ Finset.Icc 1 (4 ^ (K + 1)), ∑ k ∈ Finset.range (K + 1), dipoleCoeffTerm k n :=
    Finset.sum_congr rfl fun n hn ↦ dipoleCoeff_eq_sum_range K (Finset.mem_Icc.mp hn).2
  rw [hcongr, Finset.sum_comm]
  have hinner : ∀ k ∈ Finset.range (K + 1),
      (∑ n ∈ Finset.Icc 1 (4 ^ (K + 1)), dipoleCoeffTerm k n) =
        if k = K then (4 : ℝ) ^ (K + 1) else 0 := by
    intro k hk
    have hk_le : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hkK : k = K
    · subst hkK
      have hm1 : 4 ^ (k + 1) ∈ Finset.Icc 1 (4 ^ (k + 1)) :=
        Finset.mem_Icc.mpr ⟨Nat.one_le_pow _ _ (by norm_num), le_rfl⟩
      rw [← Finset.add_sum_erase _ _ hm1]
      have hrest : ∑ x ∈ (Finset.Icc 1 (4 ^ (k + 1))).erase (4 ^ (k + 1)),
          dipoleCoeffTerm k x = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hne : x ≠ 4 ^ (k + 1) := (Finset.mem_erase.mp hx).1
        have hle : x ≤ 4 ^ (k + 1) := (Finset.mem_Icc.mp (Finset.mem_erase.mp hx).2).2
        simp [dipoleCoeffTerm, hne, show x ≠ 4 ^ (k + 1) + 1 by omega]
      rw [hrest]
      simp [dipoleCoeffTerm]
    · have hpos_k : 1 ≤ 4 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
      have hpow_le : 4 ^ (k + 1) + 1 ≤ 4 ^ (K + 1) := by
        have h1 : 4 ^ (k + 1) * 4 ≤ 4 ^ (K + 1) := by
          calc
            4 ^ (k + 1) * 4 = 4 ^ (k + 2) := rfl
            _ ≤ 4 ^ (K + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hm1 : 4 ^ (k + 1) ∈ Finset.Icc 1 (4 ^ (K + 1)) :=
        Finset.mem_Icc.mpr ⟨hpos_k, by omega⟩
      have hm2 : 4 ^ (k + 1) + 1 ∈ (Finset.Icc 1 (4 ^ (K + 1))).erase (4 ^ (k + 1)) :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, hpow_le⟩⟩
      rw [← Finset.add_sum_erase _ _ hm1, ← Finset.add_sum_erase _ _ hm2]
      have hrest : ∑ x ∈ ((Finset.Icc 1 (4 ^ (K + 1))).erase (4 ^ (k + 1))).erase
          (4 ^ (k + 1) + 1), dipoleCoeffTerm k x = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hne2 : x ≠ 4 ^ (k + 1) + 1 := (Finset.mem_erase.mp hx).1
        have hne1 : x ≠ 4 ^ (k + 1) := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [dipoleCoeffTerm, hne1, hne2]
      rw [hrest]
      simp [dipoleCoeffTerm, hkK]
  rw [Finset.sum_congr rfl hinner]
  simp

private lemma lseriesHasSum_dipoleCoeff {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n ↦ (dipoleCoeff n : ℂ)) s (∑' k : ℕ, dipoleDirichletTerm k s) := by
  rw [LSeriesHasSum, ← strictMono_dipoleIndex.injective.hasSum_iff fun n hn ↦ by
    by_cases hn0 : n = 0
    · simp [hn0]
    · simp [LSeries.term_of_ne_zero hn0, dipoleCoeff_of_notMem_range hn]]
  let b : ℕ → ℂ := LSeries.term (fun n ↦ (dipoleCoeff n : ℂ)) s ∘ dipoleIndex
  have h_even_eq : ∀ k : ℕ,
      b (2 * k) = (4 : ℂ) ^ (k + 1) * ((4 ^ (k + 1) : ℕ) : ℂ) ^ (-s) := fun k ↦ by
    have hidx : dipoleIndex (2 * k) = 4 ^ (k + 1) := by simp [dipoleIndex]
    have hne0 : dipoleIndex (2 * k) ≠ 0 := by rw [hidx]; positivity
    dsimp only [b, Function.comp_apply]
    rw [LSeries.term_of_ne_zero hne0, dipoleCoeff_dipoleIndex_even k, hidx, Complex.cpow_neg,
      div_eq_mul_inv]
    push_cast; rfl
  have h_odd_eq : ∀ k : ℕ,
      b (2 * k + 1) = -((4 : ℂ) ^ (k + 1) * ((4 ^ (k + 1) + 1 : ℕ) : ℂ) ^ (-s)) := fun k ↦ by
    have hd : (2 * k + 1) / 2 = k := by omega
    have hm : (2 * k + 1) % 2 = 1 := by omega
    have hidx : dipoleIndex (2 * k + 1) = 4 ^ (k + 1) + 1 := by simp [dipoleIndex, hd, hm]
    have hne0 : dipoleIndex (2 * k + 1) ≠ 0 := by rw [hidx]; positivity
    dsimp only [b, Function.comp_apply]
    rw [LSeries.term_of_ne_zero hne0, dipoleCoeff_dipoleIndex_odd k, hidx, Complex.ofReal_neg,
      Complex.cpow_neg, neg_div, div_eq_mul_inv]
    push_cast; rfl
  have hr_lt : (4 : ℝ) ^ (1 - s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hr_nn : 0 ≤ (4 : ℝ) ^ (1 - s.re) := by positivity
  have hgeom : Summable (fun k : ℕ ↦ ((4 : ℝ) ^ (1 - s.re)) ^ (k + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr_nn hr_lt)
  have hpow_id : ∀ k : ℕ,
      (4 : ℝ) ^ (k + 1) * ((4 : ℝ) ^ (k + 1)) ^ (-s.re) = ((4 : ℝ) ^ (1 - s.re)) ^ (k + 1) :=
    fun k ↦ by
      calc
        (4 : ℝ) ^ (k + 1) * ((4 : ℝ) ^ (k + 1)) ^ (-s.re) =
            ((4 : ℝ) ^ (k + 1)) ^ (1 : ℝ) * ((4 : ℝ) ^ (k + 1)) ^ (-s.re) := by
          rw [Real.rpow_one]
        _ = ((4 : ℝ) ^ (k + 1)) ^ (1 + -s.re) :=
          (Real.rpow_add (by positivity) 1 (-s.re)).symm
        _ = ((4 : ℝ) ^ (1 - s.re)) ^ (k + 1) := by
          rw [← Real.rpow_natCast (4 : ℝ), ← Real.rpow_mul (by positivity),
            ← Real.rpow_natCast ((4 : ℝ) ^ (1 - s.re)), ← Real.rpow_mul (by positivity)]
          congr 1; ring
  have h_even_sum : Summable (fun k : ℕ ↦ b (2 * k)) := by
    refine .of_norm_bounded hgeom fun k ↦ ?_
    rw [h_even_eq k, norm_mul, norm_pow, Complex.norm_ofNat, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.neg_re, Nat.cast_pow,
      Nat.cast_ofNat, hpow_id k]
  have h_odd_sum : Summable (fun k : ℕ ↦ b (2 * k + 1)) := by
    refine .of_norm_bounded hgeom fun k ↦ ?_
    have hs0 : 0 ≤ s.re := by linarith
    have hbase_le : ((4 ^ (k + 1) + 1 : ℕ) : ℝ) ^ (-s.re) ≤ ((4 : ℝ) ^ (k + 1)) ^ (-s.re) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) s.re)
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_succ _) hs0)
    rw [h_odd_eq k, norm_neg, norm_mul, norm_pow, Complex.norm_ofNat,
      ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
      Complex.neg_re]
    exact (mul_le_mul_of_nonneg_left hbase_le (by positivity)).trans_eq (hpow_id k)
  have hpair : ∀ k : ℕ, b (2 * k) + b (2 * k + 1) = dipoleDirichletTerm k s := fun k ↦ by
    rw [h_even_eq k, h_odd_eq k]
    dsimp only [dipoleDirichletTerm]
    ring
  have htot := h_even_sum.hasSum.even_add_odd h_odd_sum.hasSum
  have hsum_eq : (∑' k : ℕ, b (2 * k)) + (∑' k : ℕ, b (2 * k + 1)) =
      ∑' k : ℕ, dipoleDirichletTerm k s := by
    rw [← (h_even_sum.hasSum.add h_odd_sum.hasSum).tsum_eq]
    exact tsum_congr hpair
  rwa [hsum_eq] at htot

private lemma norm_dipoleDirichletTerm_le (k : ℕ) {w : ℂ} (hw : 1 / 2 < w.re) :
    ‖dipoleDirichletTerm k w‖ ≤ ‖w‖ * (1 / 2 : ℝ) ^ (k + 1) := by
  let N : ℕ := 4 ^ (k + 1)
  have hN_pos : 0 < (N : ℝ) := by dsimp [N]; positivity
  have hN_ge1 : 1 ≤ (N : ℝ) := by
    dsimp [N]; exact_mod_cast Nat.one_le_pow (k + 1) 4 (by norm_num)
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw; linarith
  have hr_ne : -(w + 1) ≠ -1 := fun h ↦ hw_ne (by linear_combination -h)
  have h0_notMem : (0 : ℝ) ∉ uIcc (N : ℝ) ((N : ℝ) + 1) := by
    rw [uIcc_of_le (by linarith), mem_Icc]
    rintro ⟨h1, _⟩; linarith
  have hint_eq : ((N : ℂ) ^ (-w) - ((N + 1 : ℕ) : ℂ) ^ (-w)) =
      w * ∫ x : ℝ in (N : ℝ)..((N : ℝ) + 1), (x : ℂ) ^ (-(w + 1)) := by
    rw [integral_cpow (Or.inr ⟨hr_ne, h0_notMem⟩)]
    have hexp : -(w + 1) + 1 = -w := by ring
    rw [hexp, Complex.ofReal_natCast,
      show (((N : ℝ) + 1 : ℝ) : ℂ) = ((N + 1 : ℕ) : ℂ) by push_cast; rfl]
    field_simp [hw_ne]
    ring
  have hdiff_le : ‖(N : ℂ) ^ (-w) - ((N + 1 : ℕ) : ℂ) ^ (-w)‖ ≤
      ‖w‖ * (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [hint_eq, norm_mul]
    have hbnd : ‖∫ x : ℝ in (N : ℝ)..((N : ℝ) + 1), (x : ℂ) ^ (-(w + 1))‖ ≤
        (N : ℝ) ^ (-(3 / 2 : ℝ)) * |((N : ℝ) + 1) - (N : ℝ)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
      rw [uIoc_of_le (by linarith)] at hx
      have hx_pos : 0 < x := lt_trans hN_pos hx.1
      have hx_ge1 : 1 ≤ x := le_trans hN_ge1 hx.1.le
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
      have hre_le : (-(w + 1)).re ≤ -(3 / 2 : ℝ) := by simp; linarith
      calc
        x ^ (-(w + 1)).re ≤ x ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hx_ge1 hre_le
        _ ≤ (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [Real.rpow_neg hx_pos.le, Real.rpow_neg hN_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hN_pos _)
            (Real.rpow_le_rpow hN_pos.le hx.1.le (by norm_num))
    have hlen : |((N : ℝ) + 1) - (N : ℝ)| = 1 := by ring_nf; exact abs_one
    rw [hlen, mul_one] at hbnd
    exact mul_le_mul_of_nonneg_left hbnd (norm_nonneg w)
  have hpow_simp : (4 : ℝ) ^ (k + 1) * (N : ℝ) ^ (-(3 / 2 : ℝ)) = (1 / 2 : ℝ) ^ (k + 1) := by
    have hN4 : (N : ℝ) = ((2 : ℝ) ^ 2) ^ (k + 1) := by dsimp [N]; norm_num
    rw [hN4, ← pow_mul, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by positivity),
      show (4 : ℝ) ^ (k + 1) = ((2 : ℝ) ^ 2) ^ (k + 1) by norm_num, ← pow_mul,
      ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_add (by positivity),
      show (1 / 2 : ℝ) ^ (k + 1) = ((2 : ℝ)⁻¹) ^ (k + 1) by norm_num,
      inv_pow, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_neg (by positivity)]
    congr 1; push_cast; ring
  dsimp only [dipoleDirichletTerm]
  rw [norm_mul, norm_pow, Complex.norm_ofNat]
  calc
    (4 : ℝ) ^ (k + 1) * ‖((N : ℂ) ^ (-w) - ((N + 1 : ℕ) : ℂ) ^ (-w))‖ ≤
        (4 : ℝ) ^ (k + 1) * (‖w‖ * (N : ℝ) ^ (-(3 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_left hdiff_le (by positivity)
    _ = ‖w‖ * ((4 : ℝ) ^ (k + 1) * (N : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
    _ = ‖w‖ * (1 / 2 : ℝ) ^ (k + 1) := by rw [hpow_simp]

private lemma analyticOnNhd_tsum_dipoleDirichletTerm :
    AnalyticOnNhd ℂ (fun s : ℂ ↦ ∑' k : ℕ, dipoleDirichletTerm k s) {s : ℂ | 1 ≤ s.re} := by
  intro s₀ hs₀
  change 1 ≤ s₀.re at hs₀
  let U : Set ℂ := Metric.ball s₀ (1 / 2 : ℝ)
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hs₀U : s₀ ∈ U := Metric.mem_ball_self (by norm_num)
  have hdiffU : DifferentiableOn ℂ (fun w : ℂ ↦ ∑' k : ℕ, dipoleDirichletTerm k w) U := by
    let u : ℕ → ℝ := fun k ↦ (‖s₀‖ + 1 / 2) * (1 / 2 : ℝ) ^ (k + 1)
    have hu : Summable u :=
      ((summable_nat_add_iff 1).mpr
        (summable_geometric_of_lt_one (by norm_num) (by norm_num))).mul_left _
    refine Complex.differentiableOn_tsum_of_summable_norm hu (fun k ↦ ?_) hU_open
      (fun k w hw ↦ ?_)
    · have h1 : ((4 ^ (k + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      have h2 : ((4 ^ (k + 1) + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      refine (Differentiable.differentiableOn ?_)
      intro z
      refine (differentiableAt_const _).mul (DifferentiableAt.sub ?_ ?_)
      · exact differentiableAt_id.neg.const_cpow (.inl h1)
      · exact differentiableAt_id.neg.const_cpow (.inl h2)
    · rw [Metric.mem_ball, dist_eq_norm] at hw
      have hw_re : 1 / 2 < w.re := by
        have h1 : s₀.re - w.re ≤ |w.re - s₀.re| := by linarith [neg_le_abs (w.re - s₀.re)]
        have h2 : |w.re - s₀.re| ≤ ‖w - s₀‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - s₀)
        linarith
      have hw_norm : ‖w‖ ≤ ‖s₀‖ + 1 / 2 := by
        have htri := norm_le_norm_sub_add w s₀
        linarith
      exact (norm_dipoleDirichletTerm_le k hw_re).trans
        (mul_le_mul_of_nonneg_right hw_norm (by positivity))
  exact (hdiffU.analyticOnNhd hU_open) s₀ hs₀U

private lemma analyticOnNhd_zetaReg :
    AnalyticOnNhd ℂ
      (Function.update (fun s : ℂ ↦ riemannZeta s - 1 / (s - 1)) 1
        (Real.eulerMascheroniConstant : ℂ))
      {s : ℂ | 1 ≤ s.re} := by
  let ζReg : ℂ → ℂ :=
    Function.update (fun s : ℂ ↦ riemannZeta s - 1 / (s - 1)) 1
      (Real.eulerMascheroniConstant : ℂ)
  have hdiff_univ : DifferentiableOn ℂ ζReg univ := by
    rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff (c := 1) Filter.univ_mem]
    refine ⟨?_, ?_⟩
    · refine DifferentiableOn.congr ?_ fun s hs ↦
        Function.update_of_ne hs.2 (Real.eulerMascheroniConstant : ℂ)
          (fun z : ℂ ↦ riemannZeta z - 1 / (z - 1))
      intro s hs
      have hs1 : s ≠ 1 := hs.2
      refine ((differentiableAt_riemannZeta hs1).sub ?_).differentiableWithinAt
      exact (differentiableAt_const 1).div (differentiableAt_id.sub (differentiableAt_const 1))
        (sub_ne_zero.mpr hs1)
    · exact continuousAt_update_same.mpr tendsto_riemannZeta_sub_one_div
  exact (hdiff_univ.analyticOnNhd isOpen_univ).mono (subset_univ _)

/-- Sharpness of coefficient non-negativity in `LSeries.ikehara_delange_simple_pole`: there exist
a real-valued arithmetic sequence $a : \mathbb{N} \to \mathbb{R}$ and a function
$h : \mathbb{C} \to \mathbb{C}$ analytic on a neighborhood of $\{\mathrm{Re}\,s \ge 1\}$ such that
$\sum_{n=1}^\infty a_n n^{-s} = 1 / (s - 1) + h(s)$ for all $\mathrm{Re}\,s > 1$, yet neither
$\sum_{1 \le n \le N} a_n - N = o(N)$ as $N \to \infty$ nor
$\sum_{1 \le n \le X} a_n - X = o(X)$ as $X \to +\infty$ holds. -/
theorem exists_not_ikehara_delange_of_sign_changing :
    ∃ (a : ℕ → ℝ) (h : ℂ → ℂ),
      AnalyticOnNhd ℂ h {s : ℂ | 1 ≤ s.re} ∧
      (∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n ↦ (a n : ℂ)) s (1 / (s - 1) + h s)) ∧
      ¬ ((fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, a n) - (N : ℝ)) =o[atTop] fun N : ℕ ↦ (N : ℝ)) ∧
      ¬ ((fun X : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n) - X) =o[atTop] fun X : ℝ ↦ X) := by
  let a : ℕ → ℝ := fun n ↦ if n = 0 then 0 else 1 + dipoleCoeff n
  let ζReg : ℂ → ℂ :=
    Function.update (fun s : ℂ ↦ riemannZeta s - 1 / (s - 1)) 1
      (Real.eulerMascheroniConstant : ℂ)
  let h : ℂ → ℂ := fun s ↦ ζReg s + ∑' k : ℕ, dipoleDirichletTerm k s
  have hh_anal : AnalyticOnNhd ℂ h {s : ℂ | 1 ≤ s.re} :=
    analyticOnNhd_zetaReg.add analyticOnNhd_tsum_dipoleDirichletTerm
  have hL : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n ↦ (a n : ℂ)) s (1 / (s - 1) + h s) := by
    intro s hs
    have hs1 : s ≠ 1 := fun h0 ↦ by simp [h0] at hs
    have hzeta := LSeriesHasSum.add (LSeriesHasSum_one hs) (lseriesHasSum_dipoleCoeff hs)
    have hval : 1 / (s - 1) + h s =
        riemannZeta s + ∑' k : ℕ, dipoleDirichletTerm k s := by
      dsimp only [h, ζReg]
      rw [Function.update_of_ne hs1]
      ring
    rw [hval]
    refine (LSeriesHasSum_congr s _ ?_).mpr hzeta
    intro n hn0
    simp [a, hn0, Pi.add_apply]
  have hnot_nat :
      ¬ ((fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, a n) - (N : ℝ)) =o[atTop] fun N : ℕ ↦ (N : ℝ)) := by
    intro ho
    rw [isLittleO_iff] at ho
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (ho (by norm_num : (0 : ℝ) < 1 / 2))
    let N₀ : ℕ := 4 ^ (M + 1)
    have hN₀_ge : M ≤ N₀ := by
      dsimp only [N₀]
      calc
        M ≤ M + 1 := Nat.le_succ M
        _ ≤ 4 ^ (M + 1) := (Nat.lt_pow_self (by norm_num : 1 < 4)).le
    have hsum_N₀ : (∑ n ∈ Finset.Icc 1 N₀, a n) = 2 * (N₀ : ℝ) := by
      have hcongr : (∑ n ∈ Finset.Icc 1 N₀, a n) =
          ∑ n ∈ Finset.Icc 1 N₀, ((1 : ℝ) + dipoleCoeff n) := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn0 : n ≠ 0 := by linarith [(Finset.mem_Icc.mp hn).1]
        simp [a, hn0]
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      dsimp only [N₀]
      rw [sum_Icc_dipoleCoeff_four_pow M]
      push_cast; ring
    have hb := hM N₀ hN₀_ge
    have hN₀_pos : 0 < (N₀ : ℝ) := by dsimp only [N₀]; positivity
    rw [hsum_N₀, show 2 * (N₀ : ℝ) - (N₀ : ℝ) = (N₀ : ℝ) by ring,
      Real.norm_of_nonneg hN₀_pos.le] at hb
    linarith
  have hnot_real :
      ¬ ((fun X : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n) - X) =o[atTop] fun X : ℝ ↦ X) := by
    intro ho
    apply hnot_nat
    simpa only [Function.comp_def, Nat.floor_natCast] using
      ho.comp_tendsto tendsto_natCast_atTop_atTop
  exact ⟨a, h, hh_anal, hL, hnot_nat, hnot_real⟩

end LSeries

end LSeriesIkeharaDelange
