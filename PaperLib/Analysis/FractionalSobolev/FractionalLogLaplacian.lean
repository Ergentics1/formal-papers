module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import TauCeti.MeasureTheory.Integral.NormRpow

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Fractional-Logarithmic Laplacian Symbol, Radial Integrals, and Dirichlet Spectral Theory

On a finite-dimensional real inner product space $E$ of dimension $d = \dim_{\mathbb{R}} E \ge 1$
and order $s > 0$, this module develops the Fourier multiplier symbol
$$m_{s,\ln}(\xi) = \lVert\xi\rVert^{2s} \ln(\lVert\xi\rVert^2)$$
of the fractional-logarithmic Laplacian $(-\Delta)^{s+\ln}$, together with:

1. **Symbol bounds (`fracLogSymbol`)**: global lower bound $-1/(s e) \le m_{s,\ln}(\xi)$,
   nonpositivity on the unit ball, nonnegativity and radial monotonicity outside the unit ball,
   and quadratic growth domination for $0 < s < 1$.
2. **Exact ball symbol integral (`integral_fracLogSymbol_ball`)**:
   $$\int_{B_R(0)} \lVert\xi\rVert^{2s} \ln(\lVert\xi\rVert^2)\,d\xi
     = d\,\omega_d\,R^{d+2s}\left(\frac{\ln(R^2)}{d+2s} - \frac{2}{(d+2s)^2}\right).$$
3. **Berezin–Li–Yau symbol integral lower bounds**: sharp lower bounds for
   $\int_E m_{s,\ln}(\xi) f(\xi)\,d\xi$ over measurable densities $0 \le f \le M_1$.
4. **Fractional-logarithmic energy form and Dirichlet spectrum (`MemFracLogEnergy`,
   `fracLogEnergyForm`, `IsFracLogDirichletSpectrum`)**: Plancherel quadratic form, Rayleigh–Ritz
   variational lower bound on orthogonal complements of the first $k$ eigenfunctions, and
   plane-wave spectral projection identities.

## Main declarations

- `fracLogSymbol`, `fracLogSymbol_def`, `neg_inv_mul_exp_le_fracLogSymbol`,
  `fracLogSymbol_monotoneOn_norm`: symbol definition, global lower bound, and radial monotonicity.
- `integral_fracLogSymbol_ball`, `integral_fracLogSymbol_ball_one`,
  `integral_fracLogSymbol_ball_pos`: exact ball integral of $m_{s,\ln}$.
- `berezin_li_yau_fracLog_lower_global`, `berezin_li_yau_fracLog_lower`: Berezin–Li–Yau bounds.
- `sum_norm_sq_bochnerFourier_le_of_orthonormal`, `bochnerFourier_mul_exp_neg_inner`: Bessel
  inequality and modulation-translation identity for `MeasureTheory.bochnerFourier`.
- `bochnerPlancherel`, `bochnerPlancherel_ae_eq_bochnerFourier`,
  `integral_norm_sq_bochnerPlancherel`, `integral_conj_mul_bochnerPlancherel`,
  `bochnerPlancherel_mul_exp_neg_inner`: unitary $L^2$ Plancherel transform representative,
  agreement with `bochnerFourier` on $L^1 \cap L^2$, Plancherel/Parseval, and modulation law.
- `MemFracLogEnergy`, `fracLogEnergyForm`, `fracLogEnergyForm_def`, `re_fracLogEnergyForm_self`,
  `neg_inv_mul_exp_mul_norm_sq_le_re_fracLogEnergyForm`: $L^2$ Plancherel energy domain
  $H^{s+\ln}(E)$, sesquilinear form, and global lower bound.
- `IsFracLogDirichletSpectrum`, `IsFracLogDirichletSpectrum.eigenvalue_eq_integral`,
  `IsFracLogDirichletSpectrum.rayleighRitz_lower`,
  `IsFracLogDirichletSpectrum.rayleighRitz_upper_span`,
  `IsFracLogDirichletSpectrum.tsum_norm_sq_bochnerFourier_eq`,
  `IsFracLogDirichletSpectrum.planeWave_proj_norm_sq`,
  `IsFracLogDirichletSpectrum.planeWave_proj_energy`,
  `IsFracLogDirichletSpectrum.planeWave_rayleighRitz`: Dirichlet spectrum predicate, eigenvalue
  energy identities, Rayleigh–Ritz bounds, and plane-wave spectral projection identities.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal FourierTransform InnerProductSpace Real Topology

namespace FractionalLogLaplacian

section Symbol

variable {E : Type*} [NormedAddCommGroup E]

/-- Fourier symbol `ξ ↦ ‖ξ‖ ^ (2 * s) * Real.log (‖ξ‖ ^ 2)` of the fractional-logarithmic
Laplacian `(-Δ)^{s + ln}`. -/
@[expose]
def fracLogSymbol (s : ℝ) (ξ : E) : ℝ :=
  ‖ξ‖ ^ (2 * s) * Real.log (‖ξ‖ ^ 2)

/-- Definitional unfolding of `fracLogSymbol`. -/
theorem fracLogSymbol_def (s : ℝ) (ξ : E) :
    fracLogSymbol s ξ = ‖ξ‖ ^ (2 * s) * Real.log (‖ξ‖ ^ 2) := rfl

@[simp]
theorem fracLogSymbol_zero (s : ℝ) : fracLogSymbol s (0 : E) = 0 := by simp [fracLogSymbol]

@[simp]
theorem fracLogSymbol_of_norm_eq_one (s : ℝ) {ξ : E} (hξ : ‖ξ‖ = 1) :
    fracLogSymbol s ξ = 0 := by simp [fracLogSymbol, hξ]

/-- On the unit ball `‖ξ‖ ≤ 1`, `fracLogSymbol s ξ ≤ 0` for all `s : ℝ`. -/
theorem fracLogSymbol_nonpos_of_norm_le_one (s : ℝ) {ξ : E} (hξ : ‖ξ‖ ≤ 1) :
    fracLogSymbol s ξ ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (norm_nonneg ξ) _)
    (Real.log_nonpos (sq_nonneg _) (by nlinarith [norm_nonneg ξ]))

/-- Outside the open unit ball `1 ≤ ‖ξ‖`, `0 ≤ fracLogSymbol s ξ` for all `s : ℝ`. -/
theorem fracLogSymbol_nonneg_of_one_le_norm (s : ℝ) {ξ : E} (hξ : 1 ≤ ‖ξ‖) :
    0 ≤ fracLogSymbol s ξ :=
  mul_nonneg (Real.rpow_nonneg (norm_nonneg ξ) _) (Real.log_nonneg (by nlinarith))

/-- Radial monotonicity on `{1 ≤ ‖ξ‖}`: for `s ≥ 0` and `1 ≤ ‖ξ‖ ≤ ‖η‖`,
`fracLogSymbol s ξ ≤ fracLogSymbol s η`. -/
theorem fracLogSymbol_monotoneOn_norm {s : ℝ} (hs : 0 ≤ s) {ξ η : E}
    (hξ : 1 ≤ ‖ξ‖) (hξη : ‖ξ‖ ≤ ‖η‖) :
    fracLogSymbol s ξ ≤ fracLogSymbol s η :=
  mul_le_mul (Real.rpow_le_rpow (by positivity) hξη (by positivity))
    (Real.log_le_log (by positivity) (by nlinarith))
    (Real.log_nonneg (by nlinarith)) (Real.rpow_nonneg (by positivity) _)

private theorem neg_inv_mul_exp_le_rpow_mul_log {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    -(1 / (q * Real.exp 1)) ≤ x ^ q * Real.log x := by
  have hpow : 0 < x ^ q := Real.rpow_pos_of_pos hx q
  have hy := Real.log_le_sub_one_of_pos (show 0 < 1 / (x ^ q * Real.exp 1) by positivity)
  rw [one_div, Real.log_inv, Real.log_mul hpow.ne' (Real.exp_pos 1).ne', Real.log_exp,
    Real.log_rpow hx] at hy
  have hmul := mul_le_mul_of_nonneg_left (show -((x ^ q * Real.exp 1)⁻¹) ≤ q * Real.log x by
    linarith) hpow.le
  rw [show x ^ q * -((x ^ q * Real.exp 1)⁻¹) = -(Real.exp 1)⁻¹ by
    field_simp [hpow.ne', (Real.exp_pos 1).ne']] at hmul
  have hdiv : -(Real.exp 1)⁻¹ / q ≤ x ^ q * Real.log x := (div_le_iff₀ hq).mpr (by linarith)
  rwa [show -(Real.exp 1)⁻¹ / q = -(1 / (q * Real.exp 1)) by
    field_simp [hq.ne', (Real.exp_pos 1).ne']] at hdiv

/-- Global lower bound: for `s > 0` and all `ξ : E`,
`-(1 / (s * Real.exp 1)) ≤ fracLogSymbol s ξ`. -/
theorem neg_inv_mul_exp_le_fracLogSymbol {s : ℝ} (hs : 0 < s) (ξ : E) :
    -(1 / (s * Real.exp 1)) ≤ fracLogSymbol s ξ := by
  by_cases h0 : ξ = 0
  · subst h0; simp only [fracLogSymbol_zero]
    have hpos : 0 < 1 / (s * Real.exp 1) := by positivity
    linarith
  have h := neg_inv_mul_exp_le_rpow_mul_log (by positivity : 0 < 2 * s) (norm_pos_iff.mpr h0)
  rw [fracLogSymbol_def, Real.log_pow]; push_cast
  have h2 : -(1 / (s * Real.exp 1)) = 2 * -(1 / (2 * s * Real.exp 1)) := by
    field_simp [hs.ne', (Real.exp_pos 1).ne']
  linarith

/-- Quadratic growth bound on `[0, 1)`: for `0 < s < 1`, there is `C > 0` such that
`|fracLogSymbol s ξ| ≤ C * (1 + ‖ξ‖ ^ 2)` for all `ξ : E`. -/
theorem exists_const_abs_fracLogSymbol_le {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ C > 0, ∀ ξ : E, |fracLogSymbol s ξ| ≤ C * (1 + ‖ξ‖ ^ 2) := by
  let δ : ℝ := 2 - 2 * s
  have hδ : 0 < δ := by dsimp [δ]; linarith
  refine ⟨max (1 / (s * Real.exp 1)) (2 / δ), by positivity, fun ξ ↦ ?_⟩
  by_cases h1 : ‖ξ‖ ≤ 1
  · rw [abs_of_nonpos (fracLogSymbol_nonpos_of_norm_le_one s h1)]
    have hlow := neg_inv_mul_exp_le_fracLogSymbol hs₀ ξ
    calc -fracLogSymbol s ξ ≤ 1 / (s * Real.exp 1) := by linarith
      _ ≤ max (1 / (s * Real.exp 1)) (2 / δ) * 1 := by rw [mul_one]; exact le_max_left _ _
      _ ≤ max (1 / (s * Real.exp 1)) (2 / δ) * (1 + ‖ξ‖ ^ 2) := by gcongr; linarith [sq_nonneg ‖ξ‖]
  push Not at h1
  rw [abs_of_nonneg (fracLogSymbol_nonneg_of_one_le_norm s h1.le), fracLogSymbol_def]
  have hnorm_pos : 0 < ‖ξ‖ := zero_lt_one.trans h1
  have hlog_le : Real.log (‖ξ‖ ^ δ) ≤ ‖ξ‖ ^ δ :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hnorm_pos δ)).trans (by linarith)
  rw [Real.log_rpow hnorm_pos δ] at hlog_le
  have hlog_bound : Real.log ‖ξ‖ ≤ ‖ξ‖ ^ δ / δ := (le_div_iff₀' hδ).mpr hlog_le
  have hprod : ‖ξ‖ ^ (2 * s) * Real.log (‖ξ‖ ^ 2) ≤ (2 / δ) * ‖ξ‖ ^ 2 := by
    rw [Real.log_pow]; push_cast
    calc ‖ξ‖ ^ (2 * s) * (2 * Real.log ‖ξ‖) ≤ ‖ξ‖ ^ (2 * s) * (2 * (‖ξ‖ ^ δ / δ)) := by gcongr
      _ = (2 / δ) * (‖ξ‖ ^ (2 * s) * ‖ξ‖ ^ δ) := by ring
      _ = (2 / δ) * ‖ξ‖ ^ (2 : ℝ) := by rw [← Real.rpow_add hnorm_pos]; dsimp [δ]; ring_nf
      _ = (2 / δ) * ‖ξ‖ ^ 2 := by norm_cast
  have hmax_pos : 0 < max (1 / (s * Real.exp 1)) (2 / δ) := by positivity
  have hc_le : 2 / δ ≤ max (1 / (s * Real.exp 1)) (2 / δ) := le_max_right _ _
  nlinarith [sq_nonneg ‖ξ‖]

end Symbol

section RadialIntegral

/-- Radial 1D antiderivative identity for `∫ r in 0..R, r ^ (p - 1) * Real.log (r ^ 2)` when
`p > 0` and `R > 0`. -/
theorem integral_rpow_mul_log_sq {p R : ℝ} (hp : 0 < p) (hR : 0 < R) :
    ∫ r in (0 : ℝ)..R, r ^ (p - 1) * Real.log (r ^ 2) =
      R ^ p * (Real.log (R ^ 2) / p - 2 / p ^ 2) := by
  let F : ℝ → ℝ := fun r ↦ if r = 0 then 0 else r ^ p * (Real.log (r ^ 2) / p - 2 / p ^ 2)
  have hF_deriv : ∀ r ∈ Ioo (0 : ℝ) R, HasDerivAt F (r ^ (p - 1) * Real.log (r ^ 2)) r := by
    intro r hr; have hr0 : 0 < r := hr.1
    refine HasDerivAt.congr_of_eventuallyEq ?_ (show ∀ᶠ x in 𝓝 r,
        F x = x ^ p * (2 * Real.log x / p - 2 / p ^ 2) by
      filter_upwards [eventually_gt_nhds hr0] with x hx
      simp only [F, hx.ne', ↓reduceIte, Real.log_pow]; push_cast; ring)
    convert (Real.hasDerivAt_rpow_const (Or.inl hr0.ne')).mul
      ((((Real.hasDerivAt_log hr0.ne').const_mul 2).div_const p).sub_const (2 / p ^ 2)) using 1
    rw [Real.log_pow]; push_cast
    rw [show r ^ p = r * r ^ (p - 1) by
      conv_lhs => rw [show p = 1 + (p - 1) by ring]
      rw [Real.rpow_add hr0, Real.rpow_one]]
    field_simp [hp.ne', hr0.ne']; ring
  have h0_lim : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := by
    rw [show F 0 = 0 by simp [F]]
    have h2 : Tendsto (fun x : ℝ ↦ x ^ p) (𝓝[>] 0) (𝓝 0) :=
      ((Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.mono_left
        nhdsWithin_le_nhds).trans (by simp [Real.zero_rpow hp.ne'])
    have h1 : Tendsto (fun x : ℝ ↦ x ^ p * Real.log x) (𝓝[>] 0) (𝓝 0) := by
      let q : ℝ := p / 2; have hq : 0 < q := half_pos hp
      have hq_lim : Tendsto (fun x : ℝ ↦ x ^ q * (1 / (q * Real.exp 1))) (𝓝[>] 0) (𝓝 0) := by
        have hq0 : Tendsto (fun x : ℝ ↦ x ^ q) (𝓝[>] 0) (𝓝 0) :=
          ((Real.continuousAt_rpow_const 0 q (Or.inr hq.le)).tendsto.mono_left
            nhdsWithin_le_nhds).trans (by simp [Real.zero_rpow hq.ne'])
        simpa using hq0.mul_const (1 / (q * Real.exp 1))
      refine squeeze_zero_norm' ?_ hq_lim
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx.1 _),
        abs_of_nonpos (Real.log_nonpos hx.1.le hx.2.le)]
      have hlog_b := neg_inv_mul_exp_le_rpow_mul_log hq hx.1
      have hxp : x ^ p = x ^ q * x ^ q := by rw [← Real.rpow_add hx.1]; congr 1; dsimp [q]; ring
      calc x ^ p * (-Real.log x) = x ^ q * (x ^ q * (-Real.log x)) := by rw [hxp]; ring
        _ ≤ x ^ q * (1 / (q * Real.exp 1)) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_pos_of_pos hx.1 q).le
    have h_lim : Tendsto (fun x : ℝ ↦ x ^ p * (2 * Real.log x / p - 2 / p ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      simpa [sub_zero] using ((h1.const_mul (2 / p)).sub (h2.const_mul (2 / p ^ 2))).congr' <|
        eventually_nhdsWithin_of_forall fun x (_ : 0 < x) ↦ by ring
    refine h_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    simp only [F, hx.ne', ↓reduceIte, Real.log_pow]; push_cast; ring
  have hR_lim : Tendsto F (𝓝[<] R) (𝓝 (F R)) := by
    have h_eq : (fun x ↦ x ^ p * (Real.log (x ^ 2) / p - 2 / p ^ 2)) =ᶠ[𝓝 R] F := by
      filter_upwards [eventually_gt_nhds hR] with x hx; simp [F, hx.ne']
    exact (ContinuousAt.congr ((Real.continuousAt_rpow_const R p (Or.inl hR.ne')).mul
      ((((continuous_pow 2).continuousAt).log (pow_ne_zero 2 hR.ne')).div_const p
        |>.sub continuousAt_const)) h_eq).tendsto.mono_left nhdsWithin_le_nhds
  have hint_dom : IntervalIntegrable (fun r : ℝ ↦ r ^ (p - 1) * Real.log (r ^ 2)) volume 0 R := by
    let m : ℝ := min 1 R
    have h_left : IntervalIntegrable (fun r : ℝ ↦ r ^ (p - 1) * Real.log (r ^ 2)) volume 0 m := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_min zero_le_one hR.le)]
      let q : ℝ := p / 2; have hq : 0 < q := half_pos hp
      refine ((intervalIntegral.intervalIntegrable_rpow' (r := q - 1) (by linarith)).1.const_mul
        (2 / (q * Real.exp 1))).mono'
        (show Measurable (fun r : ℝ ↦ r ^ (p - 1) * Real.log (r ^ 2)) by
          fun_prop).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr.1 _), Real.log_pow]
      push_cast
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonpos (Real.log_nonpos hr.1.le (hr.2.trans (min_le_left 1 R)))]
      have h1 := neg_inv_mul_exp_le_rpow_mul_log hq hr.1
      have hrp : r ^ (p - 1) = r ^ (q - 1) * r ^ q := by
        rw [← Real.rpow_add hr.1]; congr 1; dsimp [q]; ring
      calc r ^ (p - 1) * (2 * -Real.log r) = 2 * (r ^ (q - 1) * (r ^ q * (-Real.log r))) := by
            rw [hrp]; ring
        _ ≤ 2 * (r ^ (q - 1) * (1 / (q * Real.exp 1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith)
              (Real.rpow_pos_of_pos hr.1 _).le) zero_le_two
        _ = 2 / (q * Real.exp 1) * r ^ (q - 1) := by ring
    have h_right : IntervalIntegrable (fun r : ℝ ↦ r ^ (p - 1) * Real.log (r ^ 2)) volume m R := by
      by_cases hlt : R ≤ 1
      · rw [show m = R from min_eq_right hlt]
      · push Not at hlt; rw [show m = 1 from min_eq_left hlt.le]
        refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hlt.le]; intro r hr
        have hr0 : 0 < r := zero_lt_one.trans_le hr.1
        exact ((Real.continuousAt_rpow_const r (p - 1) (Or.inl hr0.ne')).mul
          (((continuous_pow 2).continuousAt).log (pow_ne_zero 2 hr0.ne'))).continuousWithinAt
    exact h_left.trans h_right
  simpa [F, hR.ne'] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hR hF_deriv
    hint_dom h0_lim hR_lim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Exact ball integral of `fracLogSymbol s` on `Metric.ball (0 : E) R` for `1 ≤ finrank ℝ E`,
`s > 0`, and `R > 0`:
`∫ ξ in ball 0 R, fracLogSymbol s ξ = n * ω_n * R^(n + 2s) * (log(R^2)/(n + 2s) - 2/(n + 2s)^2)`. -/
theorem integral_fracLogSymbol_ball (hd : 1 ≤ Module.finrank ℝ E) {s R : ℝ}
    (hs : 0 < s) (hR : 0 < R) :
    ∫ ξ in ball (0 : E) R, fracLogSymbol s ξ =
      (Module.finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) *
        R ^ ((Module.finrank ℝ E : ℝ) + 2 * s) *
        (Real.log (R ^ 2) / ((Module.finrank ℝ E : ℝ) + 2 * s) -
          2 / ((Module.finrank ℝ E : ℝ) + 2 * s) ^ 2) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) hd
  let d := Module.finrank ℝ E
  let f : ℝ → ℝ := fun r ↦ if 0 < r ∧ r < R then r ^ (2 * s) * Real.log (r ^ 2) else 0
  have hconv : ∫ ξ in ball (0 : E) R, fracLogSymbol s ξ = ∫ ξ : E, f ‖ξ‖ := by
    rw [← integral_indicator measurableSet_ball]; refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with ξ hξ
    simp only [f, fracLogSymbol_def, indicator, mem_ball, dist_zero_right, norm_pos_iff.mpr hξ,
      true_and]
  have hdp : 0 < (d : ℝ) + 2 * s := by positivity
  have hrad_int : ∫ r in Ioi (0 : ℝ), r ^ (d - 1) • f r =
      R ^ ((d : ℝ) + 2 * s) * (Real.log (R ^ 2) / ((d : ℝ) + 2 * s) -
        2 / ((d : ℝ) + 2 * s) ^ 2) := by
    have heq : Set.EqOn (fun r : ℝ ↦ r ^ (d - 1) • f r)
        ((Ioo (0 : ℝ) R).indicator fun r ↦ r ^ (((d : ℝ) + 2 * s) - 1) * Real.log (r ^ 2))
        (Ioi 0) := fun r hr ↦ by
      simp only [mem_Ioi] at hr; simp only [f, smul_eq_mul, indicator, mem_Ioo]
      split_ifs with h
      · rw [← Real.rpow_natCast r (d - 1), Nat.cast_sub hd, Nat.cast_one, ← mul_assoc,
          ← Real.rpow_add hr]; congr 2; ring
      · simp
    rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr Ioo_subset_Ioi_self, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hR.le, integral_rpow_mul_log_sq hdp hR]
  rw [hconv, integral_fun_norm_addHaar volume f, hrad_int]
  simp only [nsmul_eq_mul, smul_eq_mul, d]; ring

/-- Unit ball specialization `R = 1` of `integral_fracLogSymbol_ball`:
`∫ ξ in ball 0 1, fracLogSymbol s ξ = -(2 * n * ω_n / (n + 2s)^2)`. -/
theorem integral_fracLogSymbol_ball_one (hd : 1 ≤ Module.finrank ℝ E) {s : ℝ} (hs : 0 < s) :
    ∫ ξ in ball (0 : E) 1, fracLogSymbol s ξ =
      -(2 * (Module.finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) /
        ((Module.finrank ℝ E : ℝ) + 2 * s) ^ 2) := by
  rw [integral_fracLogSymbol_ball hd hs zero_lt_one]
  simp only [one_pow, Real.log_one, Real.one_rpow, zero_div, zero_sub, mul_one]; ring

/-- Strict positivity of `∫ ξ in ball 0 R, fracLogSymbol s ξ` for `R > exp (1 / (n + 2s))`. -/
theorem integral_fracLogSymbol_ball_pos (hd : 1 ≤ Module.finrank ℝ E) {s R : ℝ}
    (hs : 0 < s) (hR : Real.exp (1 / ((Module.finrank ℝ E : ℝ) + 2 * s)) < R) :
    0 < ∫ ξ in ball (0 : E) R, fracLogSymbol s ξ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) hd
  have hR_pos : 0 < R := (Real.exp_pos _).trans hR
  rw [integral_fracLogSymbol_ball hd hs hR_pos]
  have hd_pos : 0 < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr (by omega)
  have hvol_pos : 0 < volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) zero_lt_one).ne' measure_ball_lt_top.ne
  have hdp : 0 < (Module.finrank ℝ E : ℝ) + 2 * s := by positivity
  have hlog : 1 / ((Module.finrank ℝ E : ℝ) + 2 * s) < Real.log R := by
    have h1 := Real.log_lt_log (Real.exp_pos _) hR; rwa [Real.log_exp] at h1
  have hfactor : 0 < Real.log (R ^ 2) / ((Module.finrank ℝ E : ℝ) + 2 * s) -
      2 / ((Module.finrank ℝ E : ℝ) + 2 * s) ^ 2 := by
    rw [Real.log_pow, sub_pos, div_lt_div_iff₀ (sq_pos_of_pos hdp) hdp]; push_cast
    have hmul := (div_lt_iff₀ hdp).mp hlog; nlinarith [sq_pos_of_pos hdp]
  positivity

end RadialIntegral

section BerezinLiYau

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Global Berezin–Li–Yau lower bound for `fracLogSymbol s` against any measurable density
`0 ≤ f ≤ M₁`:
`-(2 * n * ω_n / (n + 2s)^2) * M₁ ≤ ∫ ξ, fracLogSymbol s ξ * f ξ`. -/
theorem berezin_li_yau_fracLog_lower_global (hd : 1 ≤ Module.finrank ℝ E) {s M₁ : ℝ}
    (hs : 0 < s) {f : E → ℝ}
    (hf_range : ∀ ξ, 0 ≤ f ξ ∧ f ξ ≤ M₁)
    (hf_int : Integrable (fun ξ ↦ fracLogSymbol s ξ * f ξ) volume) :
    -(2 * (Module.finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) /
        ((Module.finrank ℝ E : ℝ) + 2 * s) ^ 2) * M₁ ≤
      ∫ ξ, fracLogSymbol s ξ * f ξ := by
  have hint_ball : IntegrableOn (fun ξ ↦ fracLogSymbol s ξ) (ball (0 : E) 1) volume := by
    refine (integrableOn_const (C := 1 / (s * Real.exp 1)) measure_ball_lt_top.ne).mono'
      (show Measurable (fun ξ : E ↦ fracLogSymbol s ξ) by
        unfold fracLogSymbol; fun_prop).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with ξ hξ
    rw [Real.norm_eq_abs,
      abs_of_nonpos (fracLogSymbol_nonpos_of_norm_le_one s (mem_ball_zero_iff.mp hξ).le)]
    linarith [neg_inv_mul_exp_le_fracLogSymbol hs ξ]
  have hsplit := integral_add_compl (measurableSet_ball (x := (0 : E)) (ε := 1)) hf_int
  have hcompl_nonneg : 0 ≤ ∫ ξ in (ball (0 : E) 1)ᶜ, fracLogSymbol s ξ * f ξ :=
    setIntegral_nonneg (measurableSet_ball (x := (0 : E)) (ε := 1)).compl fun ξ hξ ↦
      mul_nonneg (fracLogSymbol_nonneg_of_one_le_norm s
        (not_lt.mp (by rwa [mem_compl_iff, mem_ball, dist_zero_right] at hξ))) (hf_range ξ).1
  have hball_ge : M₁ * ∫ ξ in ball (0 : E) 1, fracLogSymbol s ξ ≤
      ∫ ξ in ball (0 : E) 1, fracLogSymbol s ξ * f ξ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hint_ball.const_mul M₁) hf_int.integrableOn
      (measurableSet_ball (x := (0 : E)) (ε := 1)) fun ξ hξ ↦ ?_
    have hnonpos := fracLogSymbol_nonpos_of_norm_le_one s (mem_ball_zero_iff.mp hξ).le
    nlinarith [(hf_range ξ).2]
  rw [integral_fracLogSymbol_ball_one hd hs] at hball_ge; linarith

/-- Quantitative Berezin–Li–Yau lower bound for `fracLogSymbol s` when
`A = ∫ ξ, f ξ ≥ M₁ * ω_n`:
`M₂ ≥ (2 / (n + 2s)) * (M₁ * ω_n)^(-2s / n) * A^(1 + 2s / n) *
  (log (A / (M₁ * ω_n)) - n / (n + 2s))`. -/
theorem berezin_li_yau_fracLog_lower (hd : 1 ≤ Module.finrank ℝ E) {s M₁ : ℝ}
    (hs : 0 < s) (hM₁ : 0 < M₁) {f : E → ℝ}
    (hf_range : ∀ ξ, 0 ≤ f ξ ∧ f ξ ≤ M₁)
    (hf_int : Integrable f (volume : Measure E))
    (hf_sym_int : Integrable (fun ξ ↦ fracLogSymbol s ξ * f ξ) (volume : Measure E))
    (hA_ge : M₁ * (volume : Measure E).real (ball (0 : E) 1) ≤ ∫ ξ, f ξ) :
    (2 / ((Module.finrank ℝ E : ℝ) + 2 * s)) *
        (M₁ * (volume : Measure E).real (ball (0 : E) 1)) ^
          (-2 * s / (Module.finrank ℝ E : ℝ)) *
        (∫ ξ, f ξ) ^ (1 + 2 * s / (Module.finrank ℝ E : ℝ)) *
        (Real.log ((∫ ξ, f ξ) / (M₁ * (volume : Measure E).real (ball (0 : E) 1))) -
          (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 2 * s)) ≤
      ∫ ξ, fracLogSymbol s ξ * f ξ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) hd
  let d : ℝ := (Module.finrank ℝ E : ℝ)
  let ω : ℝ := (volume : Measure E).real (ball (0 : E) 1)
  let A : ℝ := ∫ ξ, f ξ
  have hd_pos : 0 < d := Nat.cast_pos.mpr (by omega)
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) zero_lt_one).ne' measure_ball_lt_top.ne
  have hMω_pos : 0 < M₁ * ω := mul_pos hM₁ hω_pos
  have hA_pos : 0 < A := hMω_pos.trans_le hA_ge
  let R : ℝ := (A / (M₁ * ω)) ^ (1 / d)
  have hR_ge_one : 1 ≤ R := Real.one_le_rpow ((one_le_div hMω_pos).mpr hA_ge) (by positivity)
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge_one
  let wR : ℝ := R ^ (2 * s) * Real.log (R ^ 2)
  have hle_wR : ∀ {ξ : E}, ‖ξ‖ ≤ R → fracLogSymbol s ξ ≤ wR := fun {ξ} hξ ↦ by
    by_cases hξ1 : 1 ≤ ‖ξ‖
    · rw [fracLogSymbol_def]
      exact mul_le_mul (Real.rpow_le_rpow (by positivity) hξ (by positivity))
        (Real.log_le_log (by positivity) (by nlinarith))
        (Real.log_nonneg (by nlinarith)) (Real.rpow_nonneg hR_pos.le _)
    · have h1 := fracLogSymbol_nonpos_of_norm_le_one s (le_of_not_ge hξ1)
      have h2 : 0 ≤ wR :=
        mul_nonneg (Real.rpow_nonneg hR_pos.le _) (Real.log_nonneg (by nlinarith))
      linarith
  have h_ptwise : ∀ ξ : E, 0 ≤ (fracLogSymbol s ξ - wR) *
      (f ξ - (ball (0 : E) R).indicator (fun _ ↦ M₁) ξ) := fun ξ ↦ by
    by_cases hξ : ξ ∈ ball (0 : E) R
    · rw [indicator_of_mem hξ]
      exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hle_wR (mem_ball_zero_iff.mp hξ).le)) (sub_nonpos.mpr (hf_range ξ).2)
    · rw [indicator_of_notMem hξ, sub_zero]
      have hge : R ≤ ‖ξ‖ := not_lt.mp (by rwa [mem_ball, dist_zero_right] at hξ)
      have hw_ge : wR ≤ fracLogSymbol s ξ := mul_le_mul
        (Real.rpow_le_rpow hR_pos.le hge (by positivity))
        (Real.log_le_log (sq_pos_of_pos hR_pos) (by nlinarith))
        (Real.log_nonneg (by nlinarith)) (Real.rpow_nonneg (by positivity) _)
      exact mul_nonneg (sub_nonneg.mpr hw_ge) (hf_range ξ).1
  have hint_ball_sym : IntegrableOn (fun ξ ↦ fracLogSymbol s ξ) (ball (0 : E) R) volume := by
    let C : ℝ := max (1 / (s * Real.exp 1)) wR
    refine (integrableOn_const (C := C) measure_ball_lt_top.ne).mono'
      (show Measurable (fun ξ : E ↦ fracLogSymbol s ξ) by
        unfold fracLogSymbol; fun_prop).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with ξ hξ
    rw [mem_ball, dist_zero_right] at hξ; rw [Real.norm_eq_abs]
    by_cases hξ1 : 1 ≤ ‖ξ‖
    · rw [abs_of_nonneg (fracLogSymbol_nonneg_of_one_le_norm s hξ1)]
      exact (hle_wR hξ.le).trans (le_max_right _ _)
    · rw [abs_of_nonpos (fracLogSymbol_nonpos_of_norm_le_one s (le_of_not_ge hξ1))]
      linarith [neg_inv_mul_exp_le_fracLogSymbol hs ξ, le_max_left (1 / (s * Real.exp 1)) wR]
  have hint_ind : Integrable ((ball (0 : E) R).indicator (fun _ : E ↦ M₁)) volume :=
    (integrableOn_const (C := M₁) measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  have hint_sym_ind : Integrable (fun ξ ↦ fracLogSymbol s ξ *
      (ball (0 : E) R).indicator (fun _ : E ↦ M₁) ξ) volume := by
    rw [show (fun ξ ↦ fracLogSymbol s ξ * (ball (0 : E) R).indicator (fun _ : E ↦ M₁) ξ) =
      (ball (0 : E) R).indicator (fun ξ ↦ fracLogSymbol s ξ * M₁) by
        ext ξ; by_cases hξ : ξ ∈ ball (0 : E) R <;> simp [hξ]]
    have hint_on : IntegrableOn (fun ξ ↦ fracLogSymbol s ξ * M₁) (ball (0 : E) R) volume :=
      hint_ball_sym.mul_const M₁
    exact hint_on.integrable_indicator measurableSet_ball
  have hint_12 : Integrable (fun ξ ↦ fracLogSymbol s ξ * f ξ - wR * f ξ) volume :=
    hf_sym_int.sub (hf_int.const_mul wR)
  have hint_sym_diff : Integrable (fun ξ ↦ fracLogSymbol s ξ * f ξ - wR * f ξ -
      fracLogSymbol s ξ * (ball (0 : E) R).indicator (fun _ ↦ M₁) ξ) volume :=
    hint_12.sub hint_sym_ind
  have h_expand : ∫ ξ, (fracLogSymbol s ξ - wR) *
      (f ξ - (ball (0 : E) R).indicator (fun _ ↦ M₁) ξ) =
      (∫ ξ, fracLogSymbol s ξ * f ξ) - wR * A -
        M₁ * (∫ ξ in ball (0 : E) R, fracLogSymbol s ξ) +
        wR * (M₁ * (volume : Measure E).real (ball (0 : E) R)) := by
    rw [show (fun ξ ↦ (fracLogSymbol s ξ - wR) *
        (f ξ - (ball (0 : E) R).indicator (fun _ ↦ M₁) ξ)) =
        fun ξ ↦ (fracLogSymbol s ξ * f ξ - wR * f ξ -
          fracLogSymbol s ξ * (ball (0 : E) R).indicator (fun _ ↦ M₁) ξ) +
          wR * (ball (0 : E) R).indicator (fun _ ↦ M₁) ξ by ext ξ; ring,
      integral_add hint_sym_diff (hint_ind.const_mul wR), integral_sub hint_12 hint_sym_ind,
      integral_sub hf_sym_int (hf_int.const_mul wR), integral_const_mul, integral_const_mul,
      show ∫ ξ, fracLogSymbol s ξ * (ball (0 : E) R).indicator (fun _ ↦ M₁) ξ =
          M₁ * ∫ ξ in ball (0 : E) R, fracLogSymbol s ξ by
        rw [show (fun ξ ↦ fracLogSymbol s ξ * (ball (0 : E) R).indicator (fun _ ↦ M₁) ξ) =
            (ball (0 : E) R).indicator (fun ξ ↦ M₁ * fracLogSymbol s ξ) by
              ext ξ; by_cases hξ : ξ ∈ ball (0 : E) R <;> simp [hξ, mul_comm],
          integral_indicator measurableSet_ball, integral_const_mul],
      integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul]; ring
  have hMvolR : M₁ * (volume : Measure E).real (ball (0 : E) R) = A := by
    rw [measureReal_def, Measure.addHaar_ball volume (0 : E) hR_pos.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hR_pos.le _), ← Real.rpow_natCast, ← measureReal_def,
      show R ^ d = A / (M₁ * ω) by
        dsimp [R]; rw [← Real.rpow_mul (div_nonneg hA_pos.le hMω_pos.le),
          one_div_mul_cancel hd_pos.ne', Real.rpow_one]]
    change M₁ * (A / (M₁ * ω) * ω) = A; field_simp [hM₁.ne', hω_pos.ne']
  have h_alg : M₁ * (∫ ξ in ball (0 : E) R, fracLogSymbol s ξ) =
      (2 / (d + 2 * s)) * (M₁ * ω) ^ (-2 * s / d) * A ^ (1 + 2 * s / d) *
        (Real.log (A / (M₁ * ω)) - d / (d + 2 * s)) := by
    rw [integral_fracLogSymbol_ball hd hs hR_pos]
    change M₁ * (d * ω * R ^ (d + 2 * s) *
      (Real.log (R ^ 2) / (d + 2 * s) - 2 / (d + 2 * s) ^ 2)) = _
    have hinv : (M₁ * ω) ^ (-2 * s / d) = ((M₁ * ω) ^ (1 + 2 * s / d))⁻¹ * (M₁ * ω) := by
      rw [show -2 * s / d = -(1 + 2 * s / d) + 1 by ring, Real.rpow_add hMω_pos,
        Real.rpow_neg hMω_pos.le, Real.rpow_one]
    rw [show R ^ (d + 2 * s) = (A / (M₁ * ω)) ^ (1 + 2 * s / d) by
        dsimp [R]; rw [← Real.rpow_mul (div_nonneg hA_pos.le hMω_pos.le)]; congr 1
        field_simp [hd_pos.ne'],
      show Real.log (R ^ 2) = (2 / d) * Real.log (A / (M₁ * ω)) by
        rw [Real.log_pow]; dsimp [R]; rw [Real.log_rpow (div_pos hA_pos hMω_pos)]; ring,
      Real.div_rpow hA_pos.le hMω_pos.le, hinv]
    have hdp_pos : 0 < d + 2 * s := by positivity
    field_simp [hd_pos.ne', hdp_pos.ne', hMω_pos.ne', (Real.rpow_pos_of_pos hMω_pos _).ne']
  have h_int_nonneg : 0 ≤ ∫ ξ, (fracLogSymbol s ξ - wR) *
      (f ξ - (ball (0 : E) R).indicator (fun _ ↦ M₁) ξ) := integral_nonneg h_ptwise
  dsimp [d, ω, A] at h_alg hMvolR
  linarith [h_int_nonneg, h_expand, congrArg (wR * ·) hMvolR, h_alg]

end BerezinLiYau

section FourierBesselAndSpectrum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Modulation identity for `MeasureTheory.bochnerFourier`: multiplying by `exp (-i ⟪x, z⟫)`
translates the frequency argument by `+ z`. -/
theorem bochnerFourier_mul_exp_neg_inner (w : E → ℂ) (z ξ : E) :
    bochnerFourier (fun x : E ↦ w x * Complex.exp (-(⟪x, z⟫_ℝ : ℂ) * Complex.I)) ξ =
      bochnerFourier w (ξ + z) := by
  rw [bochnerFourier_def, bochnerFourier_def]; congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; rw [smul_eq_mul, smul_eq_mul, mul_comm (w x), ← mul_assoc, ← Complex.exp_add]
  congr 2; rw [inner_add_right]; push_cast; ring

/-- Inner-product pairing identity for `w * exp (-i ⟪x, z⟫)` against `φ` on `Ω`:
`∫ x in Ω, starRingEnd ℂ (w x * exp (-i ⟪x, z⟫)) * φ x =
  (2π)^{d/2} * bochnerFourier (Ω.indicator (fun x ↦ starRingEnd ℂ (w x) * φ x)) (-z)`. -/
theorem setIntegral_conj_mul_exp_neg_inner_eq_bochnerFourier {Ω : Set E} (hΩ : MeasurableSet Ω)
    (w φ : E → ℂ) (z : E) :
    ∫ x in Ω, starRingEnd ℂ (w x * Complex.exp (-(⟪x, z⟫_ℝ : ℂ) * Complex.I)) * φ x =
      (((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
        bochnerFourier (Ω.indicator (fun x ↦ starRingEnd ℂ (w x) * φ x)) (-z) := by
  rw [bochnerFourier_def, ← integral_indicator hΩ]
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  change _ = (((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
    ((((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) * _)
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hpi_pos,
    show (Module.finrank ℝ E : ℝ) / 2 + -(Module.finrank ℝ E : ℝ) / 2 = 0 by ring,
    Real.rpow_zero, Complex.ofReal_one, one_mul]
  congr 1; ext x; simp only [smul_eq_mul (α := ℂ)]
  by_cases hx : x ∈ Ω
  · simp only [indicator_of_mem hx, map_mul, map_neg, ← Complex.exp_conj, Complex.conj_ofReal,
      Complex.conj_I]
    rw [show Complex.exp (-↑⟪x, z⟫_ℝ * -Complex.I) = Complex.exp (-↑⟪x, -z⟫_ℝ * Complex.I) by
      congr 1; simp only [inner_neg_right, Complex.ofReal_neg]; ring,
      mul_comm (starRingEnd ℂ (w x)), mul_assoc]
  · simp [indicator_of_notMem hx]

/-- Bessel's inequality for `bochnerFourier` of an `L²(Ω)`-orthonormal family extended by zero
outside a finite-measure measurable set `Ω`:
`∑ j ∈ Finset.range k, ‖bochnerFourier (φ j) ξ‖ ^ 2 ≤ (2π)^{-d} * volume.real Ω`. -/
theorem sum_norm_sq_bochnerFourier_le_of_orthonormal {Ω : Set E} (hΩ : MeasurableSet Ω)
    (hΩ_fin : volume Ω ≠ ⊤) {φ : ℕ → E → ℂ}
    (hsupp : ∀ j, ∀ᵐ x ∂volume, x ∉ Ω → φ j x = 0)
    (hmem : ∀ j, MemLp (φ j) 2 volume)
    (horth : Orthonormal ℂ fun j : ℕ ↦ (hmem j).toLp (φ j))
    (k : ℕ) (ξ : E) :
    ∑ j ∈ Finset.range k, ‖bochnerFourier (φ j) ξ‖ ^ 2 ≤
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) * volume.real Ω := by
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  let c : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  let ψ : E → ℂ := Ω.indicator fun x ↦ Complex.exp ((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)
  have hψ_mem : MemLp ψ 2 volume :=
    (memLp_indicator_const 2 hΩ.nullMeasurableSet (1 : ℂ) (Or.inr hΩ_fin)).mono
      ((show Continuous fun x : E ↦ Complex.exp ((⟪x, ξ⟫_ℝ : ℂ) * Complex.I) by
        fun_prop).aestronglyMeasurable.indicator hΩ)
      (.of_forall fun x ↦ by by_cases hx : x ∈ Ω <;> simp [ψ, hx, Complex.norm_exp])
  let g : Lp ℂ 2 volume := hψ_mem.toLp ψ
  have h_inner_val : ∀ j : ℕ, ⟪g, (hmem j).toLp (φ j)⟫_ℂ * (c : ℂ) = bochnerFourier (φ j) ξ := by
    intro j
    have hae : (fun a : E ↦ ⟪g a, (hmem j).toLp (φ j) a⟫_ℂ) =ᵐ[volume]
        fun x : E ↦ Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • φ j x := by
      filter_upwards [hψ_mem.coeFn_toLp, (hmem j).coeFn_toLp, hsupp j] with x hx1 hx2 hx3
      rw [hx1, hx2]; simp only [smul_eq_mul (α := ℂ)]
      by_cases hx : x ∈ Ω
      · simp only [ψ, indicator_of_mem hx, RCLike.inner_apply, ← Complex.exp_conj, map_mul,
          Complex.conj_ofReal, Complex.conj_I]
        rw [show Complex.exp (↑⟪x, ξ⟫_ℝ * -Complex.I) =
          Complex.exp (-↑⟪x, ξ⟫_ℝ * Complex.I) by congr 1; ring, mul_comm]
      · simp [ψ, indicator_of_notMem hx, hx3 hx]
    rw [L2.inner_def, bochnerFourier_def, integral_congr_ae hae]
    change (∫ x : E, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • φ j x) * (c : ℂ) = (c : ℂ) * _
    rw [mul_comm]
  have hbessel := horth.sum_inner_products_le (s := Finset.range k) g
  have hg_norm_sq : ‖g‖ ^ 2 = volume.real Ω := by
    rw [← show (⟪g, g⟫_ℂ).re = ‖g‖ ^ 2 by
        rw [← RCLike.re_to_complex, inner_self_eq_norm_sq_to_K]; norm_cast,
      L2.inner_def, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (L2.integrable_inner g g),
      integral_congr_ae (show (fun x : E ↦ Complex.reCLM ⟪g x, g x⟫_ℂ) =ᵐ[volume]
        Ω.indicator (fun _ ↦ (1 : ℝ)) from hψ_mem.coeFn_toLp.mono fun x hx ↦ by
          dsimp only [g]; rw [hx]; by_cases hxΩ : x ∈ Ω <;> simp [ψ, hxΩ, Complex.reCLM_apply]),
      integral_indicator hΩ, setIntegral_const, smul_eq_mul, mul_one]
  calc ∑ j ∈ Finset.range k, ‖bochnerFourier (φ j) ξ‖ ^ 2
      = ∑ j ∈ Finset.range k, c ^ 2 * ‖⟪g, (hmem j).toLp (φ j)⟫_ℂ‖ ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [← h_inner_val j, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (by positivity), mul_pow, mul_comm]
    _ = c ^ 2 * ∑ j ∈ Finset.range k, ‖⟪(hmem j).toLp (φ j), g⟫_ℂ‖ ^ 2 := by
          rw [← Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [norm_inner_symm]
    _ ≤ c ^ 2 * ‖g‖ ^ 2 := by gcongr
    _ = (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) * volume.real Ω := by
          rw [hg_norm_sq]; dsimp [c]
          rw [← Real.rpow_natCast ((2 * Real.pi) ^ _), ← Real.rpow_mul hpi_pos.le]
          congr 2; push_cast; ring

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem lp_norm_sq_eq {μ : Measure E} (g : Lp (α := E) ℂ 2 μ) :
    ‖g‖ ^ 2 = ∫ x : E, ‖g x‖ ^ 2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) g, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) g g)]
  exact integral_congr_ae (.of_forall fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (g x))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem l2_inner_eq_integral {μ : Measure E} {u v : E → ℂ} {uL vL : Lp (α := E) ℂ 2 μ}
    (hu : (⇑uL : E → ℂ) =ᵐ[μ] u) (hv : (⇑vL : E → ℂ) =ᵐ[μ] v) :
    ⟪uL, vL⟫_ℂ = ∫ x : E, starRingEnd ℂ (u x) * v x ∂μ := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [hu, hv] with x h1 h2; rw [h1, h2, RCLike.inner_apply, mul_comm]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem integrable_conj_mul_of_memLp {μ : Measure E} {u v : E → ℂ}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun x : E ↦ starRingEnd ℂ (u x) * v x) μ := by
  refine (L2.integrable_inner (𝕜 := ℂ) (hu.toLp u) (hv.toLp v)).congr ?_
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_mul_exp_neg_inner (w : E → ℂ) (z x : E) :
    ‖w x * Complex.exp (-(⟪x, z⟫_ℝ : ℂ) * Complex.I)‖ = ‖w x‖ := by
  rw [norm_mul, Complex.norm_exp]; simp

/-- The unitary `L²` Bochner–Fourier transform representative of `u : E → ℂ`, defined via
`MeasureTheory.Lp.bochnerPlancherelEquiv E ℂ` when `MemLp u 2 volume` and `0` otherwise. -/
@[expose]
def bochnerPlancherel (u : E → ℂ) : E → ℂ :=
  open scoped Classical in
  if hu : MemLp u 2 volume then (Lp.bochnerPlancherelEquiv E ℂ (hu.toLp u) : E → ℂ) else 0

private theorem bochnerPlancherel_of_memLp {u : E → ℂ} (hu : MemLp u 2 volume) :
    bochnerPlancherel u = (Lp.bochnerPlancherelEquiv E ℂ (hu.toLp u) : E → ℂ) := by
  classical simp [bochnerPlancherel, hu]

/-- `bochnerPlancherel u` belongs to `L²(E; ℂ)` for every `u : E → ℂ`. -/
theorem memLp_bochnerPlancherel (u : E → ℂ) : MemLp (bochnerPlancherel u) 2 volume := by
  classical by_cases hu : MemLp u 2 volume
  · rw [bochnerPlancherel_of_memLp hu]; exact Lp.memLp _
  · simp [bochnerPlancherel, hu]

/-- On `L¹(E; ℂ) ∩ L²(E; ℂ)`, `bochnerPlancherel u` agrees a.e. with `bochnerFourier u`. -/
theorem bochnerPlancherel_ae_eq_bochnerFourier {u : E → ℂ}
    (hu₁ : Integrable u volume) (hu₂ : MemLp u 2 volume) :
    bochnerPlancherel u =ᵐ[volume] bochnerFourier u := by
  rw [bochnerPlancherel_of_memLp hu₂]; exact hu₁.coeFn_bochnerPlancherelEquiv_toLp hu₂

/-- `bochnerPlancherel 0` vanishes almost everywhere. -/
theorem bochnerPlancherel_zero : bochnerPlancherel (0 : E → ℂ) =ᵐ[volume] 0 :=
  (bochnerPlancherel_ae_eq_bochnerFourier (integrable_zero E ℂ volume)
    (MemLp.zero (p := 2) (μ := volume))).mono fun _ h ↦ by rw [h, bochnerFourier_zero]; rfl

/-- Linearity of `bochnerPlancherel` under addition of `L²` functions (a.e.). -/
theorem bochnerPlancherel_add {u v : E → ℂ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    bochnerPlancherel (u + v) =ᵐ[volume] bochnerPlancherel u + bochnerPlancherel v := by
  have huv := hu.add hv
  rw [bochnerPlancherel_of_memLp huv, bochnerPlancherel_of_memLp hu, bochnerPlancherel_of_memLp hv,
    show huv.toLp (u + v) = hu.toLp u + hv.toLp v from Lp.ext_iff.mpr <| by
      filter_upwards [huv.coeFn_toLp, Lp.coeFn_add (hu.toLp u) (hv.toLp v),
        hu.coeFn_toLp, hv.coeFn_toLp] with x h1 h2 h3 h4
      rw [h1, h2, Pi.add_apply, Pi.add_apply, h3, h4],
    map_add]
  exact Lp.coeFn_add _ _

/-- Linearity of `bochnerPlancherel` under scalar multiplication of `L²` functions (a.e.). -/
theorem bochnerPlancherel_smul (c : ℂ) {u : E → ℂ} (hu : MemLp u 2 volume) :
    bochnerPlancherel (c • u) =ᵐ[volume] c • bochnerPlancherel u := by
  have hcu := hu.const_smul c
  rw [bochnerPlancherel_of_memLp hcu, bochnerPlancherel_of_memLp hu,
    show hcu.toLp (c • u) = c • hu.toLp u from Lp.ext_iff.mpr <| by
      filter_upwards [hcu.coeFn_toLp, Lp.coeFn_smul c (hu.toLp u), hu.coeFn_toLp] with x h1 h2 h3
      rw [h1, h2, Pi.smul_apply, Pi.smul_apply, h3],
    map_smul]
  exact Lp.coeFn_smul _ _

/-- **Plancherel Norm Identity** on all of `L²(E; ℂ)` (no `L¹` hypothesis required). -/
theorem integral_norm_sq_bochnerPlancherel {u : E → ℂ} (hu : MemLp u 2 volume) :
    ∫ ξ : E, ‖bochnerPlancherel u ξ‖ ^ 2 = ∫ x : E, ‖u x‖ ^ 2 := by
  rw [bochnerPlancherel_of_memLp hu, ← lp_norm_sq_eq, Lp.norm_bochnerPlancherelEquiv, lp_norm_sq_eq]
  exact integral_congr_ae (hu.coeFn_toLp.mono fun _ h ↦ by dsimp only; rw [h])

/-- **Parseval Inner-Product Identity** on all of `L²(E; ℂ)` (no `L¹` hypothesis required). -/
theorem integral_conj_mul_bochnerPlancherel {u v : E → ℂ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    ∫ ξ : E, starRingEnd ℂ (bochnerPlancherel u ξ) * bochnerPlancherel v ξ =
      ∫ x : E, starRingEnd ℂ (u x) * v x := by
  rw [bochnerPlancherel_of_memLp hu, bochnerPlancherel_of_memLp hv,
    ← l2_inner_eq_integral EventuallyEq.rfl EventuallyEq.rfl, Lp.inner_bochnerPlancherelEquiv,
    l2_inner_eq_integral hu.coeFn_toLp hv.coeFn_toLp]

/-- Modulation by `exp (-i ⟪x, z⟫)` preserves `MemLp _ 2 volume`. -/
theorem memLp_mul_exp_neg_inner {w : E → ℂ} (hw : MemLp w 2 volume) (z : E) :
    MemLp (fun x : E ↦ w x * Complex.exp (-(⟪x, z⟫_ℝ : ℂ) * Complex.I)) 2 volume :=
  hw.mono (hw.aestronglyMeasurable.mul (show Continuous fun x : E ↦
    Complex.exp (-(⟪x, z⟫_ℝ : ℂ) * Complex.I) by fun_prop).aestronglyMeasurable)
    (.of_forall fun x ↦ by rw [norm_mul_exp_neg_inner])

/-- **Modulation-Translation Identity** on all of `L²(E; ℂ)`: multiplying by `exp (-i ⟪x, z⟫)`
translates the `L²` Plancherel Fourier transform by `+ z` almost everywhere. -/
theorem bochnerPlancherel_mul_exp_neg_inner {w : E → ℂ} (hw : MemLp w 2 volume) (z : E) :
    bochnerPlancherel (fun x : E ↦ w x * Complex.exp (-(⟪x, z⟫_ℝ : ℂ) * Complex.I)) =ᵐ[volume]
      fun ξ : E ↦ bochnerPlancherel w (ξ + z) := by
  have hmp := measurePreserving_add_right (volume : Measure E) z
  let M : Lp (α := E) ℂ 2 volume → Lp (α := E) ℂ 2 volume := fun g ↦
    (memLp_mul_exp_neg_inner (Lp.memLp g) z).toLp
      (fun x ↦ g x * Complex.exp (-(⟪x, z⟫_ℝ : ℂ) * Complex.I))
  let T : Lp (α := E) ℂ 2 volume → Lp (α := E) ℂ 2 volume := fun g ↦
    ((Lp.memLp g).comp_measurePreserving hmp).toLp ((g : E → ℂ) ∘ (· + z))
  have hM_cont : Continuous M := (Isometry.of_dist_eq fun f g ↦ by
    rw [dist_eq_norm, dist_eq_norm, Lp.norm_def, Lp.norm_def]; congr 1
    rw [eLpNorm_congr_ae (show (⇑(M f - M g) : E → ℂ) =ᵐ[volume]
      fun x ↦ (f - g) x * Complex.exp (-(⟪x, z⟫_ℝ : ℂ) * Complex.I) by
        filter_upwards [Lp.coeFn_sub (M f) (M g),
          (memLp_mul_exp_neg_inner (Lp.memLp f) z).coeFn_toLp,
          (memLp_mul_exp_neg_inner (Lp.memLp g) z).coeFn_toLp, Lp.coeFn_sub f g]
          with x h1 h2 h3 h4
        rw [h1, Pi.sub_apply, h2, h3, h4, Pi.sub_apply, sub_mul])]
    exact eLpNorm_congr_norm_ae
      (memLp_mul_exp_neg_inner (Lp.memLp (f - g)) z).aestronglyMeasurable
      (Lp.aestronglyMeasurable _)
      (.of_forall fun x ↦ norm_mul_exp_neg_inner (f - g) z x)).continuous
  have hT_cont : Continuous T := (Isometry.of_dist_eq fun f g ↦ by
    rw [dist_eq_norm, dist_eq_norm, Lp.norm_def, Lp.norm_def]; congr 1
    rw [eLpNorm_congr_ae (show (⇑(T f - T g) : E → ℂ) =ᵐ[volume]
        ((f - g : Lp (α := E) ℂ 2 volume) ∘ (· + z)) by
      filter_upwards [Lp.coeFn_sub (T f) (T g),
        ((Lp.memLp f).comp_measurePreserving hmp).coeFn_toLp,
        ((Lp.memLp g).comp_measurePreserving hmp).coeFn_toLp,
        hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_sub f g)] with ξ h1 h2 h3 h4
      dsimp only [T, Function.comp_apply] at h1 h2 h3 h4 ⊢
      rw [h1, Pi.sub_apply, h2, h3, h4, Pi.sub_apply]),
      eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _) hmp]).continuous
  have hOp : ∀ g : Lp (α := E) ℂ 2 volume,
      Lp.bochnerPlancherelEquiv E ℂ (M g) = T (Lp.bochnerPlancherelEquiv E ℂ g) := fun g ↦ by
    refine DenseRange.induction_on
      (p := fun h ↦ Lp.bochnerPlancherelEquiv E ℂ (M h) = T (Lp.bochnerPlancherelEquiv E ℂ h))
      (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) g
      (isClosed_eq ((Lp.bochnerPlancherelEquiv E ℂ).continuous.comp hM_cont)
        (hT_cont.comp (Lp.bochnerPlancherelEquiv E ℂ).continuous)) fun φ ↦ ?_
    have hφ₁ : Integrable (φ : E → ℂ) volume := φ.integrable
    have hφ₂ : MemLp (φ : E → ℂ) 2 volume := φ.memLp 2 volume
    let ψ : E → ℂ := fun x ↦ (φ : E → ℂ) x * Complex.exp (-(⟪x, z⟫_ℝ : ℂ) * Complex.I)
    have hψ₁ : Integrable ψ volume := hφ₁.mono
      (hφ₁.aestronglyMeasurable.mul (show Continuous fun x : E ↦
        Complex.exp (-(⟪x, z⟫_ℝ : ℂ) * Complex.I) by fun_prop).aestronglyMeasurable)
      (.of_forall fun x ↦ by rw [norm_mul_exp_neg_inner])
    have hψ₂ : MemLp ψ 2 volume := memLp_mul_exp_neg_inner hφ₂ z
    apply Lp.ext_iff.mpr
    rw [show (SchwartzMap.toLpCLM ℝ ℂ 2 volume φ) = hφ₂.toLp (φ : E → ℂ) from
        Lp.ext_iff.mpr ((φ.coeFn_toLp 2 volume).trans hφ₂.coeFn_toLp.symm),
      show M (hφ₂.toLp (φ : E → ℂ)) = hψ₂.toLp ψ from Lp.ext_iff.mpr <| by
        filter_upwards [(memLp_mul_exp_neg_inner (Lp.memLp (hφ₂.toLp (φ : E → ℂ))) z).coeFn_toLp,
          hφ₂.coeFn_toLp, hψ₂.coeFn_toLp] with x h1 h2 h3; rw [h1, h2, h3]]
    filter_upwards [hψ₁.coeFn_bochnerPlancherelEquiv_toLp hψ₂,
      ((Lp.memLp (Lp.bochnerPlancherelEquiv E ℂ (hφ₂.toLp (φ : E → ℂ)))).comp_measurePreserving
        hmp).coeFn_toLp,
      hmp.quasiMeasurePreserving.ae_eq_comp (hφ₁.coeFn_bochnerPlancherelEquiv_toLp hφ₂)]
      with ξ hL hR1 hR2
    dsimp only [T, Function.comp_apply] at hR1 hR2 ⊢
    rw [hL, hR1, hR2]; exact bochnerFourier_mul_exp_neg_inner (φ : E → ℂ) z ξ
  have hwz := memLp_mul_exp_neg_inner hw z
  rw [bochnerPlancherel_of_memLp hwz, bochnerPlancherel_of_memLp hw,
    ← show M (hw.toLp w) = hwz.toLp
      (fun x : E ↦ w x * Complex.exp (-(⟪x, z⟫_ℝ : ℂ) * Complex.I)) from Lp.ext_iff.mpr <| by
        filter_upwards [(memLp_mul_exp_neg_inner (Lp.memLp (hw.toLp w)) z).coeFn_toLp,
          hw.coeFn_toLp, hwz.coeFn_toLp] with x h1 h2 h3; rw [h1, h2, h3],
    hOp (hw.toLp w)]
  exact ((Lp.memLp _).comp_measurePreserving hmp).coeFn_toLp

/-- An `L²(E; ℂ)` function vanishing a.e. outside a finite-measure set `Ω` is integrable on `E`. -/
theorem integrable_of_memLp_two_of_ae_supp {Ω : Set E} (hΩ_fin : volume Ω ≠ ⊤)
    {u : E → ℂ} (hu : MemLp u 2 volume) (hsupp : ∀ᵐ x ∂volume, x ∉ Ω → u x = 0) :
    Integrable u volume := by
  let g := hu.aestronglyMeasurable.mk u
  have hug : u =ᵐ[volume] g := hu.aestronglyMeasurable.ae_eq_mk
  let T : Set E := Function.support g
  have hT_meas : MeasurableSet T := hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    isClosed_singleton.isOpen_compl.measurableSet
  have hT_diff : volume (T \ Ω) = 0 := by
    rw [show T \ Ω = {x : E | ¬ x ∉ T \ Ω} by ext; simp, ← ae_iff]
    filter_upwards [hug, hsupp] with x h1 h2 hmem; exact hmem.1 (h1 ▸ h2 hmem.2)
  have hT_fin : volume T < ⊤ := calc
    volume T ≤ volume (T ∩ Ω) + volume (T \ Ω) := (measure_mono fun x hx ↦ by
      by_cases h : x ∈ Ω
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩).trans (measure_union_le _ _)
    _ ≤ volume Ω + 0 := add_le_add (measure_mono inter_subset_right) (le_of_eq hT_diff)
    _ < ⊤ := by simpa using hΩ_fin.lt_top
  have : IsFiniteMeasure (volume.restrict T) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hT_fin⟩
  have hg_int_T : IntegrableOn g T volume := ((hu.ae_eq hug).restrict T).integrable one_le_two
  have hg_eq : T.indicator g = g := by ext x; by_cases hx : g x = 0 <;> simp [indicator, T, hx]
  exact (hg_eq ▸ hg_int_T.integrable_indicator hT_meas).congr hug.symm

/-- Membership in the fractional-logarithmic Sobolev energy domain `H^{s+ln}(E)`:
`u ∈ L²(E; ℂ)` and `ξ ↦ fracLogSymbol s ξ * ‖bochnerPlancherel u ξ‖^2` is integrable. -/
@[expose]
def MemFracLogEnergy (s : ℝ) (u : E → ℂ) : Prop :=
  MemLp u 2 volume ∧
    Integrable (fun ξ : E ↦ fracLogSymbol s ξ * ‖bochnerPlancherel u ξ‖ ^ 2) volume

/-- Sesquilinear fractional-logarithmic energy form
`ℰ_{s,ln}(u, v) =
  ∫ ξ, fracLogSymbol s ξ * starRingEnd ℂ (bochnerPlancherel u ξ) * bochnerPlancherel v ξ`. -/
@[expose]
def fracLogEnergyForm (s : ℝ) (u v : E → ℂ) : ℂ :=
  ∫ ξ : E, (fracLogSymbol s ξ : ℂ) *
    starRingEnd ℂ (bochnerPlancherel u ξ) * bochnerPlancherel v ξ

/-- Definitional unfolding of `fracLogEnergyForm`. -/
theorem fracLogEnergyForm_def (s : ℝ) (u v : E → ℂ) :
    fracLogEnergyForm s u v =
      ∫ ξ : E, (fracLogSymbol s ξ : ℂ) *
        starRingEnd ℂ (bochnerPlancherel u ξ) * bochnerPlancherel v ξ := rfl

/-- On `L¹(E; ℂ)`, `MemFracLogEnergy` agrees with the `bochnerFourier` integrability condition. -/
theorem memFracLogEnergy_iff_bochnerFourier {s : ℝ} {u : E → ℂ} (hu₁ : Integrable u volume) :
    MemFracLogEnergy s u ↔
      MemLp u 2 volume ∧
        Integrable (fun ξ : E ↦ fracLogSymbol s ξ * ‖bochnerFourier u ξ‖ ^ 2) volume :=
  ⟨fun ⟨h2, hi⟩ ↦ ⟨h2, hi.congr <| (bochnerPlancherel_ae_eq_bochnerFourier hu₁ h2).mono
      fun _ h ↦ by dsimp only; rw [h]⟩,
   fun ⟨h2, hi⟩ ↦ ⟨h2, hi.congr <| (bochnerPlancherel_ae_eq_bochnerFourier hu₁ h2).symm.mono
      fun _ h ↦ by dsimp only; rw [h]⟩⟩

/-- On `L¹(E; ℂ) ∩ L²(E; ℂ)`, `fracLogEnergyForm` agrees with the `bochnerFourier` integral. -/
theorem fracLogEnergyForm_eq_bochnerFourier {s : ℝ} {u v : E → ℂ}
    (hu₁ : Integrable u volume) (hu₂ : MemLp u 2 volume)
    (hv₁ : Integrable v volume) (hv₂ : MemLp v 2 volume) :
    fracLogEnergyForm s u v =
      ∫ ξ : E, (fracLogSymbol s ξ : ℂ) *
        starRingEnd ℂ (bochnerFourier u ξ) * bochnerFourier v ξ := by
  rw [fracLogEnergyForm_def]; refine integral_congr_ae ?_
  filter_upwards [bochnerPlancherel_ae_eq_bochnerFourier hu₁ hu₂,
    bochnerPlancherel_ae_eq_bochnerFourier hv₁ hv₂] with ξ h1 h2; rw [h1, h2]

/-- Real part of the diagonal energy `ℰ_{s,ln}(u, u)` equals
`∫ ξ, fracLogSymbol s ξ * ‖bochnerPlancherel u ξ‖^2`. -/
theorem re_fracLogEnergyForm_self (s : ℝ) (u : E → ℂ) :
    (fracLogEnergyForm s u u).re =
      ∫ ξ : E, fracLogSymbol s ξ * ‖bochnerPlancherel u ξ‖ ^ 2 := by
  have heq : (fun ξ : E ↦ (fracLogSymbol s ξ : ℂ) *
      starRingEnd ℂ (bochnerPlancherel u ξ) * bochnerPlancherel u ξ) =
      fun ξ : E ↦ ((fracLogSymbol s ξ * ‖bochnerPlancherel u ξ‖ ^ 2 : ℝ) : ℂ) := by
    ext ξ; rw [mul_assoc, mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_mul, Complex.ofReal_pow]
  rw [fracLogEnergyForm_def, heq, integral_complex_ofReal, Complex.ofReal_re]

/-- Conjugate symmetry: `ℰ_{s,ln}(v, u) = starRingEnd ℂ (ℰ_{s,ln}(u, v))`. -/
theorem fracLogEnergyForm_conj_symm (s : ℝ) (u v : E → ℂ) :
    fracLogEnergyForm s v u = starRingEnd ℂ (fracLogEnergyForm s u v) := by
  rw [fracLogEnergyForm_def, fracLogEnergyForm_def, ← integral_conj]
  refine integral_congr_ae (.of_forall fun _ ↦ ?_)
  simp only [map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring

/-- Global coercivity lower bound for the diagonal energy form when `s > 0`:
`-(1 / (s * Real.exp 1)) * ∫ x, ‖u x‖ ^ 2 ≤ (fracLogEnergyForm s u u).re`. -/
theorem neg_inv_mul_exp_mul_norm_sq_le_re_fracLogEnergyForm {s : ℝ} (hs : 0 < s)
    {u : E → ℂ} (hu : MemFracLogEnergy s u) :
    -(1 / (s * Real.exp 1)) * ∫ x : E, ‖u x‖ ^ 2 ≤ (fracLogEnergyForm s u u).re := by
  rw [re_fracLogEnergyForm_self, ← integral_norm_sq_bochnerPlancherel hu.1, ← integral_const_mul]
  exact integral_mono (((memLp_two_iff_integrable_sq_norm
    (memLp_bochnerPlancherel u).aestronglyMeasurable).mp (memLp_bochnerPlancherel u)).const_mul _)
    hu.2 fun ξ ↦ mul_le_mul_of_nonneg_right (neg_inv_mul_exp_le_fracLogSymbol hs ξ) (sq_nonneg _)

/-- The zero function belongs to `MemFracLogEnergy s`. -/
theorem MemFracLogEnergy.zero (s : ℝ) : MemFracLogEnergy s (0 : E → ℂ) :=
  ⟨MemLp.zero, (integrable_zero E ℝ volume).congr <|
    bochnerPlancherel_zero.mono fun _ h ↦ by simp [h]⟩

/-- `MemFracLogEnergy s` is closed under complex scalar multiplication. -/
theorem MemFracLogEnergy.smul {s : ℝ} (c : ℂ) {u : E → ℂ} (hu : MemFracLogEnergy s u) :
    MemFracLogEnergy s (c • u) :=
  ⟨hu.1.const_smul c, (hu.2.const_mul (‖c‖ ^ 2)).congr <| (bochnerPlancherel_smul c hu.1).mono
    fun _ h ↦ by simp only [h, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]; ring⟩

private theorem MemFracLogEnergy.integrable_shifted {s : ℝ} {u : E → ℂ}
    (hu : MemFracLogEnergy s u) :
    Integrable (fun ξ : E ↦ (fracLogSymbol s ξ + 1 / (s * Real.exp 1)) *
      ‖bochnerPlancherel u ξ‖ ^ 2) volume :=
  (hu.2.add (((memLp_two_iff_integrable_sq_norm
    (memLp_bochnerPlancherel u).aestronglyMeasurable).mp (memLp_bochnerPlancherel u)).const_mul
    (1 / (s * Real.exp 1)))).congr (.of_forall fun _ ↦ by simp only [Pi.add_apply]; ring)

/-- `MemFracLogEnergy s` is closed under addition when `s > 0`. -/
theorem MemFracLogEnergy.add {s : ℝ} (hs : 0 < s) {u v : E → ℂ}
    (hu : MemFracLogEnergy s u) (hv : MemFracLogEnergy s v) : MemFracLogEnergy s (u + v) := by
  refine ⟨hu.1.add hv.1, ?_⟩
  let M : ℝ := 1 / (s * Real.exp 1)
  have hsh : Integrable (fun ξ : E ↦ (fracLogSymbol s ξ + M) *
      ‖bochnerPlancherel (u + v) ξ‖ ^ 2) volume := by
    refine ((hu.integrable_shifted.add hv.integrable_shifted).const_mul 2).mono'
      ((show Measurable (fun ξ : E ↦ fracLogSymbol s ξ + M) by
          unfold fracLogSymbol; fun_prop).aestronglyMeasurable.mul
        (((memLp_bochnerPlancherel (u + v)).aestronglyMeasurable.norm).pow 2)) ?_
    filter_upwards [bochnerPlancherel_add hu.1 hv.1] with ξ hξ
    have hn : 0 ≤ fracLogSymbol s ξ + M := by
      dsimp [M]; linarith [neg_inv_mul_exp_le_fracLogSymbol hs ξ]
    rw [hξ, Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hn (sq_nonneg _))]
    have htri : ‖bochnerPlancherel u ξ + bochnerPlancherel v ξ‖ ^ 2 ≤
        2 * (‖bochnerPlancherel u ξ‖ ^ 2 + ‖bochnerPlancherel v ξ‖ ^ 2) := by
      have h1 := norm_add_le (bochnerPlancherel u ξ) (bochnerPlancherel v ξ)
      nlinarith [sq_nonneg (‖bochnerPlancherel u ξ‖ - ‖bochnerPlancherel v ξ‖),
        norm_nonneg (bochnerPlancherel u ξ + bochnerPlancherel v ξ)]
    simp only [Pi.add_apply]; linarith [mul_le_mul_of_nonneg_left htri hn]
  exact (hsh.sub (((memLp_two_iff_integrable_sq_norm
    (memLp_bochnerPlancherel (u + v)).aestronglyMeasurable).mp
    (memLp_bochnerPlancherel (u + v))).const_mul M)).congr
    (.of_forall fun _ ↦ by simp only [Pi.sub_apply]; ring)

/-- `MemFracLogEnergy s` is closed under subtraction when `s > 0`. -/
theorem MemFracLogEnergy.sub {s : ℝ} (hs : 0 < s) {u v : E → ℂ}
    (hu : MemFracLogEnergy s u) (hv : MemFracLogEnergy s v) : MemFracLogEnergy s (u - v) := by
  rw [show u - v = u + (-1 : ℂ) • v by ext x; simp [sub_eq_add_neg]]; exact hu.add hs (hv.smul (-1))

/-- `MemFracLogEnergy s` is closed under finite sums when `s > 0`. -/
theorem MemFracLogEnergy.sum {ι : Type*} {s : ℝ} (hs : 0 < s) (t : Finset ι)
    {f : ι → E → ℂ} (hf : ∀ i ∈ t, MemFracLogEnergy s (f i)) :
    MemFracLogEnergy s (fun x ↦ ∑ i ∈ t, f i x) := by
  classical induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact MemFracLogEnergy.zero s
  | @insert a r ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a r, f i x) = f a + fun x ↦ ∑ i ∈ r, f i x by
      ext x; simp [Finset.sum_insert ha]]
    exact (hf a (Finset.mem_insert_self a r)).add hs
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- For `s > 0` and `u, v ∈ H^{s+ln}(E)`, the integrand of `fracLogEnergyForm s u v` is
integrable on `E`. -/
theorem MemFracLogEnergy.integrable_form {s : ℝ} (hs : 0 < s) {u v : E → ℂ}
    (hu : MemFracLogEnergy s u) (hv : MemFracLogEnergy s v) :
    Integrable (fun ξ : E ↦ (fracLogSymbol s ξ : ℂ) *
      starRingEnd ℂ (bochnerPlancherel u ξ) * bochnerPlancherel v ξ) volume := by
  let M : ℝ := 1 / (s * Real.exp 1)
  have hsh : Integrable (fun ξ : E ↦ ((fracLogSymbol s ξ + M : ℝ) : ℂ) *
      starRingEnd ℂ (bochnerPlancherel u ξ) * bochnerPlancherel v ξ) volume := by
    refine (hu.integrable_shifted.add hv.integrable_shifted).mono'
      (((show Measurable (fun ξ : E ↦ ((fracLogSymbol s ξ + M : ℝ) : ℂ)) by
          unfold fracLogSymbol; fun_prop).aestronglyMeasurable.mul
        (Complex.conjCLE.continuous.comp_aestronglyMeasurable
          (memLp_bochnerPlancherel u).aestronglyMeasurable)).mul
        (memLp_bochnerPlancherel v).aestronglyMeasurable) (.of_forall fun ξ ↦ ?_)
    have hn : 0 ≤ fracLogSymbol s ξ + M := by
      dsimp [M]; linarith [neg_inv_mul_exp_le_fracLogSymbol hs ξ]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hn, RCLike.norm_conj]
    have hab : ‖bochnerPlancherel u ξ‖ * ‖bochnerPlancherel v ξ‖ ≤
        ‖bochnerPlancherel u ξ‖ ^ 2 + ‖bochnerPlancherel v ξ‖ ^ 2 := by
      nlinarith [sq_nonneg (‖bochnerPlancherel u ξ‖ - ‖bochnerPlancherel v ξ‖),
        norm_nonneg (bochnerPlancherel u ξ), norm_nonneg (bochnerPlancherel v ξ)]
    simp only [Pi.add_apply]; linarith [mul_le_mul_of_nonneg_left hab hn]
  have hM : Integrable (fun ξ : E ↦ (M : ℂ) *
      starRingEnd ℂ (bochnerPlancherel u ξ) * bochnerPlancherel v ξ) volume :=
    ((integrable_conj_mul_of_memLp (memLp_bochnerPlancherel u)
      (memLp_bochnerPlancherel v)).const_mul (M : ℂ)).congr (.of_forall fun _ ↦ by ring)
  exact (hsh.sub hM).congr (.of_forall fun _ ↦ by simp only [Pi.sub_apply]; push_cast; ring)

/-- Additivity in the second argument of `fracLogEnergyForm` on `H^{s+ln}(E)`. -/
theorem fracLogEnergyForm_add_right {s : ℝ} (hs : 0 < s) {u v w : E → ℂ}
    (hu : MemFracLogEnergy s u) (hv : MemFracLogEnergy s v) (hw : MemFracLogEnergy s w) :
    fracLogEnergyForm s u (v + w) = fracLogEnergyForm s u v + fracLogEnergyForm s u w := by
  rw [fracLogEnergyForm_def, fracLogEnergyForm_def, fracLogEnergyForm_def,
    ← integral_add (hu.integrable_form hs hv) (hu.integrable_form hs hw)]
  exact integral_congr_ae ((bochnerPlancherel_add hv.1 hw.1).mono
    fun _ h ↦ by dsimp only; rw [h, Pi.add_apply]; ring)

/-- Additivity in the first argument of `fracLogEnergyForm` on `H^{s+ln}(E)`. -/
theorem fracLogEnergyForm_add_left {s : ℝ} (hs : 0 < s) {u v w : E → ℂ}
    (hu : MemFracLogEnergy s u) (hv : MemFracLogEnergy s v) (hw : MemFracLogEnergy s w) :
    fracLogEnergyForm s (u + v) w = fracLogEnergyForm s u w + fracLogEnergyForm s v w := by
  rw [fracLogEnergyForm_conj_symm, fracLogEnergyForm_add_right hs hw hu hv, map_add,
    ← fracLogEnergyForm_conj_symm, ← fracLogEnergyForm_conj_symm]

/-- Linearity in the second argument under scalar multiplication. -/
theorem fracLogEnergyForm_smul_right {s : ℝ} (c : ℂ) {u v : E → ℂ} (hv : MemLp v 2 volume) :
    fracLogEnergyForm s u (c • v) = c * fracLogEnergyForm s u v := by
  rw [fracLogEnergyForm_def, fracLogEnergyForm_def, ← integral_const_mul]
  exact integral_congr_ae ((bochnerPlancherel_smul c hv).mono
    fun _ h ↦ by dsimp only; rw [h, Pi.smul_apply, smul_eq_mul]; ring)

/-- Conjugate-linearity in the first argument under scalar multiplication. -/
theorem fracLogEnergyForm_smul_left {s : ℝ} (c : ℂ) {u v : E → ℂ} (hu : MemLp u 2 volume) :
    fracLogEnergyForm s (c • u) v = starRingEnd ℂ c * fracLogEnergyForm s u v := by
  rw [fracLogEnergyForm_conj_symm, fracLogEnergyForm_smul_right c hu, map_mul,
    ← fracLogEnergyForm_conj_symm]

/-- Subtractivity in the second argument of `fracLogEnergyForm` on `H^{s+ln}(E)`. -/
theorem fracLogEnergyForm_sub_right {s : ℝ} (hs : 0 < s) {u v w : E → ℂ}
    (hu : MemFracLogEnergy s u) (hv : MemFracLogEnergy s v) (hw : MemFracLogEnergy s w) :
    fracLogEnergyForm s u (v - w) = fracLogEnergyForm s u v - fracLogEnergyForm s u w := by
  rw [show v - w = v + (-1 : ℂ) • w by ext x; simp [sub_eq_add_neg],
    fracLogEnergyForm_add_right hs hu hv (hw.smul (-1)),
    fracLogEnergyForm_smul_right (-1) hw.1]; ring

/-- Subtractivity in the first argument of `fracLogEnergyForm` on `H^{s+ln}(E)`. -/
theorem fracLogEnergyForm_sub_left {s : ℝ} (hs : 0 < s) {u v w : E → ℂ}
    (hu : MemFracLogEnergy s u) (hv : MemFracLogEnergy s v) (hw : MemFracLogEnergy s w) :
    fracLogEnergyForm s (u - v) w = fracLogEnergyForm s u w - fracLogEnergyForm s v w := by
  rw [fracLogEnergyForm_conj_symm, fracLogEnergyForm_sub_right hs hw hu hv, map_sub,
    ← fracLogEnergyForm_conj_symm, ← fracLogEnergyForm_conj_symm]

/-- Finite-sum linearity in the second argument of `fracLogEnergyForm` on `H^{s+ln}(E)`. -/
theorem fracLogEnergyForm_sum_right {ι : Type*} {s : ℝ} (hs : 0 < s) (t : Finset ι)
    {u : E → ℂ} (hu : MemFracLogEnergy s u) {f : ι → E → ℂ}
    (hf : ∀ i ∈ t, MemFracLogEnergy s (f i)) :
    fracLogEnergyForm s u (fun x ↦ ∑ i ∈ t, f i x) = ∑ i ∈ t, fracLogEnergyForm s u (f i) := by
  classical induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]; rw [fracLogEnergyForm_def]
    exact (integral_congr_ae (bochnerPlancherel_zero.mono fun ξ hξ ↦ by
      change (fracLogSymbol s ξ : ℂ) * _ * bochnerPlancherel (0 : E → ℂ) ξ = 0
      simp [hξ])).trans (integral_zero E ℂ)
  | @insert a r ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a r, f i x) = f a + fun x ↦ ∑ i ∈ r, f i x by
        ext x; simp [Finset.sum_insert ha],
      fracLogEnergyForm_add_right hs hu (hf a (Finset.mem_insert_self a r))
        (MemFracLogEnergy.sum hs r fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- Finite-sum linearity in the first argument of `fracLogEnergyForm` on `H^{s+ln}(E)`. -/
theorem fracLogEnergyForm_sum_left {ι : Type*} {s : ℝ} (hs : 0 < s) (t : Finset ι)
    {f : ι → E → ℂ} (hf : ∀ i ∈ t, MemFracLogEnergy s (f i))
    {v : E → ℂ} (hv : MemFracLogEnergy s v) :
    fracLogEnergyForm s (fun x ↦ ∑ i ∈ t, f i x) v = ∑ i ∈ t, fracLogEnergyForm s (f i) v := by
  rw [fracLogEnergyForm_conj_symm, fracLogEnergyForm_sum_right hs t hv hf, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (fracLogEnergyForm_conj_symm s v (f i)).symm

/-- Modulation-translation characterization of `MemFracLogEnergy`. -/
theorem memFracLogEnergy_mul_exp_neg_inner_iff (s : ℝ) (w : E → ℂ) (z : E) :
    MemFracLogEnergy s (fun x : E ↦ w x * Complex.exp (-(⟪x, z⟫_ℝ : ℂ) * Complex.I)) ↔
      MemLp w 2 volume ∧
        Integrable (fun ξ : E ↦ fracLogSymbol s (ξ - z) * ‖bochnerPlancherel w ξ‖ ^ 2) volume := by
  have hmem : MemLp (fun x : E ↦ w x * Complex.exp (-(⟪x, z⟫_ℝ : ℂ) * Complex.I)) 2 volume ↔
      MemLp w 2 volume := by
    refine ⟨fun h ↦ MemLp.ae_eq (.of_forall fun x ↦ ?_) (memLp_mul_exp_neg_inner h (-z)),
      fun h ↦ memLp_mul_exp_neg_inner h z⟩
    rw [mul_assoc, ← Complex.exp_add,
      show -(⟪x, z⟫_ℝ : ℂ) * Complex.I + -(⟪x, -z⟫_ℝ : ℂ) * Complex.I = 0 by
        simp only [inner_neg_right, Complex.ofReal_neg]; ring,
      Complex.exp_zero, mul_one]
  refine ⟨fun ⟨hwz, hi⟩ ↦ ?_, fun ⟨hw, hi⟩ ↦ ?_⟩
  · have hw := hmem.mp hwz
    have h1 : Integrable (fun ξ : E ↦ fracLogSymbol s ξ * ‖bochnerPlancherel w (ξ + z)‖ ^ 2)
        volume := hi.congr ((bochnerPlancherel_mul_exp_neg_inner hw z).mono
      fun _ h ↦ by dsimp only at h ⊢; rw [h])
    exact ⟨hw, (h1.comp_sub_right z).congr (.of_forall fun _ ↦ by simp)⟩
  · have h1 : Integrable (fun ξ : E ↦ fracLogSymbol s ξ * ‖bochnerPlancherel w (ξ + z)‖ ^ 2)
        volume := (hi.comp_add_right z).congr (.of_forall fun _ ↦ by simp)
    exact ⟨hmem.mpr hw, h1.congr ((bochnerPlancherel_mul_exp_neg_inner hw z).symm.mono
      fun _ h ↦ by dsimp only at h ⊢; rw [h])⟩

/-- Modulation-translation identity for the diagonal fractional-logarithmic energy form. -/
theorem re_fracLogEnergyForm_mul_exp_neg_inner (s : ℝ) {w : E → ℂ} (hw : MemLp w 2 volume)
    (z : E) :
    (fracLogEnergyForm s (fun x ↦ w x * Complex.exp (-(⟪x, z⟫_ℝ : ℂ) * Complex.I))
        (fun x ↦ w x * Complex.exp (-(⟪x, z⟫_ℝ : ℂ) * Complex.I))).re =
      ∫ ξ : E, fracLogSymbol s (ξ - z) * ‖bochnerPlancherel w ξ‖ ^ 2 := by
  have h1 : ∫ ξ : E, fracLogSymbol s ξ *
        ‖bochnerPlancherel (fun x ↦ w x * Complex.exp (-(⟪x, z⟫_ℝ : ℂ) * Complex.I)) ξ‖ ^ 2 =
      ∫ ξ : E, fracLogSymbol s ξ * ‖bochnerPlancherel w (ξ + z)‖ ^ 2 :=
    integral_congr_ae ((bochnerPlancherel_mul_exp_neg_inner hw z).mono
      fun _ h ↦ by dsimp only at h ⊢; rw [h])
  rw [re_fracLogEnergyForm_self, h1, ← integral_sub_right_eq_self
    (fun ξ : E ↦ fracLogSymbol s ξ * ‖bochnerPlancherel w (ξ + z)‖ ^ 2) z]
  exact integral_congr_ae (.of_forall fun _ ↦ by simp)

/-- Predicate asserting that `lam : ℕ → ℝ` and `φ : ℕ → E → ℂ` form the nondecreasing sequence
of Dirichlet eigenvalues `λ₁ ≤ λ₂ ≤ ⋯ → +∞` and associated `L²(Ω)`-orthonormal eigenbasis of
`(-Δ)^{s + ln}` on `Ω` (extended by zero outside `Ω`). -/
structure IsFracLogDirichletSpectrum (s : ℝ) (Ω : Set E) (lam : ℕ → ℝ) (φ : ℕ → E → ℂ) : Prop where
  /-- Each eigenfunction vanishes a.e. outside `Ω`. -/
  supp_ae : ∀ j, ∀ᵐ x ∂volume, x ∉ Ω → φ j x = 0
  /-- Each eigenfunction belongs to the fractional-logarithmic energy space. -/
  mem_energy : ∀ j, MemFracLogEnergy s (φ j)
  /-- `φ` forms a Hilbert basis of `L²(Ω; ℂ)`. -/
  hilbertBasis : ∃ b : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume.restrict Ω)),
    ∀ j, (⇑(b j) : E → ℂ) =ᵐ[volume.restrict Ω] φ j
  /-- The eigenvalues are nondecreasing. -/
  monotone : Monotone lam
  /-- The eigenvalues diverge to `+∞`. -/
  tendsto_atTop : Tendsto lam atTop atTop
  /-- Weak eigenvalue equation `ℰ_{s,ln}(φ_j, v) = λ_j ⟪φ_j, v⟫_{L²(Ω)}` for all
  `v ∈ H_0^{s+ln}(Ω)`. -/
  weak_eigen : ∀ (j : ℕ) (v : E → ℂ),
    (∀ᵐ x ∂volume, x ∉ Ω → v x = 0) → MemFracLogEnergy s v →
      fracLogEnergyForm s (φ j) v =
        (lam j : ℂ) * ∫ x in Ω, starRingEnd ℂ (φ j x) * v x

/-- Orthonormality of the Dirichlet eigenfunctions in `L²(Ω; ℂ)`. -/
theorem IsFracLogDirichletSpectrum.inner_eigenfunctions {s : ℝ} {Ω : Set E}
    {lam : ℕ → ℝ} {φ : ℕ → E → ℂ} (hspec : IsFracLogDirichletSpectrum s Ω lam φ) (i j : ℕ) :
    ∫ x in Ω, starRingEnd ℂ (φ i x) * φ j x = if i = j then 1 else 0 := by
  obtain ⟨b, hb⟩ := hspec.hilbertBasis; rw [← l2_inner_eq_integral (hb i) (hb j)]
  by_cases hij : i = j
  · subst hij; simp [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
  · simp [hij, b.orthonormal.2 hij]

/-- Diagonal energy identity for the `j`-th Dirichlet eigenfunction (valid for any `Ω`, including
infinite-measure domains): `λ_j = ∫ ξ, fracLogSymbol s ξ * ‖bochnerPlancherel (φ j) ξ‖^2`. -/
theorem IsFracLogDirichletSpectrum.eigenvalue_eq_integral {s : ℝ} {Ω : Set E}
    {lam : ℕ → ℝ} {φ : ℕ → E → ℂ} (hspec : IsFracLogDirichletSpectrum s Ω lam φ) (j : ℕ) :
    lam j = ∫ ξ : E, fracLogSymbol s ξ * ‖bochnerPlancherel (φ j) ξ‖ ^ 2 := by
  have heq := hspec.weak_eigen j (φ j) (hspec.supp_ae j) (hspec.mem_energy j)
  rw [hspec.inner_eigenfunctions j j] at heq; simp only [↓reduceIte, mul_one] at heq
  have hre := congrArg Complex.re heq
  rw [re_fracLogEnergyForm_self, Complex.ofReal_re] at hre; exact hre.symm

/-- Diagonal energy identity in terms of `bochnerFourier` on any finite-measure domain `Ω`. -/
theorem IsFracLogDirichletSpectrum.eigenvalue_eq_integral_bochnerFourier {s : ℝ} {Ω : Set E}
    (hΩ_fin : volume Ω ≠ ⊤) {lam : ℕ → ℝ} {φ : ℕ → E → ℂ}
    (hspec : IsFracLogDirichletSpectrum s Ω lam φ) (j : ℕ) :
    lam j = ∫ ξ : E, fracLogSymbol s ξ * ‖bochnerFourier (φ j) ξ‖ ^ 2 := by
  have hφ_int := integrable_of_memLp_two_of_ae_supp hΩ_fin (hspec.mem_energy j).1 (hspec.supp_ae j)
  rw [hspec.eigenvalue_eq_integral j]
  exact integral_congr_ae ((bochnerPlancherel_ae_eq_bochnerFourier hφ_int
    (hspec.mem_energy j).1).mono fun _ h ↦ by dsimp only; rw [h])

/-- Global spectral lower bound: every Dirichlet eigenvalue satisfies `-(1 / (s * e)) ≤ λ_j`. -/
theorem IsFracLogDirichletSpectrum.neg_inv_mul_exp_le_eigenvalue {s : ℝ} (hs : 0 < s)
    {Ω : Set E} {lam : ℕ → ℝ} {φ : ℕ → E → ℂ}
    (hspec : IsFracLogDirichletSpectrum s Ω lam φ) (j : ℕ) :
    -(1 / (s * Real.exp 1)) ≤ lam j := by
  obtain ⟨b, hb⟩ := hspec.hilbertBasis
  have hlow := neg_inv_mul_exp_mul_norm_sq_le_re_fracLogEnergyForm hs (hspec.mem_energy j)
  have hnorm_sq : ∫ x : E, ‖φ j x‖ ^ 2 = 1 := by
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero
      ((hspec.supp_ae j).mono fun _ h hΩ ↦ by simp [h hΩ]),
      ← integral_congr_ae ((hb j).mono fun _ h ↦ congrArg (‖·‖ ^ 2) h),
      ← lp_norm_sq_eq, b.orthonormal.1 j, one_pow]
  rwa [hnorm_sq, mul_one, re_fracLogEnergyForm_self, ← hspec.eigenvalue_eq_integral j] at hlow

/-- Parseval identity for expanding `v ∈ L²(Ω)` in the Dirichlet eigenbasis `φ`. -/
theorem IsFracLogDirichletSpectrum.hasSum_norm_sq_inner_eigenfunction {s : ℝ} {Ω : Set E}
    {lam : ℕ → ℝ} {φ : ℕ → E → ℂ} (hspec : IsFracLogDirichletSpectrum s Ω lam φ)
    {v : E → ℂ} (hv : MemLp v 2 (volume.restrict Ω)) :
    HasSum (fun j : ℕ ↦ ‖∫ x in Ω, starRingEnd ℂ (φ j x) * v x‖ ^ 2)
      (∫ x in Ω, ‖v x‖ ^ 2) := by
  obtain ⟨b, hb⟩ := hspec.hilbertBasis; let vL := hv.toLp v
  have hv_norm : (⟪vL, vL⟫_ℂ).re = ∫ x in Ω, ‖v x‖ ^ 2 := by
    rw [← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ) vL, lp_norm_sq_eq]
    exact integral_congr_ae (hv.coeFn_toLp.mono fun _ h ↦ by dsimp only; rw [h])
  have hsum := Complex.reCLM.hasSum (b.hasSum_inner_mul_inner vL vL)
  rw [Complex.reCLM_apply, hv_norm] at hsum
  refine hsum.congr_fun fun j ↦ ?_
  rw [Complex.reCLM_apply, ← inner_conj_symm vL (b j), l2_inner_eq_integral (hb j) hv.coeFn_toLp,
    mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private theorem coeFn_finsetSum_smul {Ω : Set E} {φ : ℕ → E → ℂ}
    {b : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume.restrict Ω))}
    (hb : ∀ j, (⇑(b j) : E → ℂ) =ᵐ[volume.restrict Ω] φ j) (m : ℕ) (c : ℕ → ℂ) :
    (⇑(∑ j ∈ Finset.range m, c j • b j) : E → ℂ) =ᵐ[volume.restrict Ω]
      fun x ↦ ∑ j ∈ Finset.range m, c j * φ j x := by
  have hall : ∀ᵐ x ∂(volume.restrict Ω), ∀ j ∈ Finset.range m, (c j • b j) x = c j * φ j x :=
    (Filter.eventually_all_finset _).mpr fun j _ ↦ by
      filter_upwards [Lp.coeFn_smul (c j) (b j), hb j] with x h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2]
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range m) (fun j ↦ c j • b j), hall] with x h1 h2
  rw [h1]; exact Finset.sum_congr rfl fun j hj ↦ h2 j hj

private theorem IsFracLogDirichletSpectrum.finset_sum_energy {s : ℝ} (hs : 0 < s) {Ω : Set E}
    {lam : ℕ → ℝ} {φ : ℕ → E → ℂ} (hspec : IsFracLogDirichletSpectrum s Ω lam φ)
    (m : ℕ) (c : ℕ → ℂ) :
    fracLogEnergyForm s (fun x ↦ ∑ j ∈ Finset.range m, (c j • φ j) x)
        (fun x ↦ ∑ j ∈ Finset.range m, (c j • φ j) x) =
      ∑ j ∈ Finset.range m, ((lam j * ‖c j‖ ^ 2 : ℝ) : ℂ) := by
  have hu := MemFracLogEnergy.sum hs (Finset.range m) fun j _ ↦ (hspec.mem_energy j).smul (c j)
  rw [fracLogEnergyForm_sum_left hs (Finset.range m) (fun j _ ↦ (hspec.mem_energy j).smul (c j)) hu]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [fracLogEnergyForm_smul_left (c i) (hspec.mem_energy i).1,
    fracLogEnergyForm_sum_right hs (Finset.range m) (hspec.mem_energy i)
      (fun j _ ↦ (hspec.mem_energy j).smul (c j)),
    Finset.sum_congr rfl (fun j _ ↦ show fracLogEnergyForm s (φ i) (c j • φ j) =
      if i = j then (lam i : ℂ) * c j else 0 by
        rw [fracLogEnergyForm_smul_right (c j) (hspec.mem_energy j).1,
          hspec.weak_eigen i (φ j) (hspec.supp_ae j) (hspec.mem_energy j),
          hspec.inner_eigenfunctions i j]; split_ifs <;> ring),
    Finset.sum_ite_eq (Finset.range m) i]
  simp only [hi, ↓reduceIte]
  rw [mul_left_comm, mul_comm (starRingEnd ℂ (c i)), Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_mul, Complex.ofReal_pow]

private theorem finset_sum_inner_self {Ω : Set E}
    (b : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume.restrict Ω))) (m : ℕ) (c : ℕ → ℂ) :
    ⟪∑ j ∈ Finset.range m, c j • b j, ∑ j ∈ Finset.range m, c j • b j⟫_ℂ =
      ∑ j ∈ Finset.range m, ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
  rw [sum_inner]; refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [inner_sum]
  rw [Finset.sum_congr rfl (fun j _ ↦ show ⟪c i • b i, c j • b j⟫_ℂ =
      if i = j then ((‖c i‖ ^ 2 : ℝ) : ℂ) else 0 by
        rw [inner_smul_left, inner_smul_right]; by_cases hij : i = j
        · subst hij; simp [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i,
            mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
        · simp [hij, b.orthonormal.2 hij]),
    Finset.sum_ite_eq (Finset.range m) i]; simp [hi]

/-- Orthogonal projection of `ψ` onto `span {φ_0, ..., φ_{k-1}}^\perp` is orthogonal to each of
the first `k` eigenfunctions in `L²(Ω)`. -/
theorem IsFracLogDirichletSpectrum.spectralProj_orth {s : ℝ} {Ω : Set E}
    {lam : ℕ → ℝ} {φ : ℕ → E → ℂ} (hspec : IsFracLogDirichletSpectrum s Ω lam φ)
    (k : ℕ) {ψ : E → ℂ} (hψ : MemLp ψ 2 (volume.restrict Ω)) {i : ℕ} (hi : i < k) :
    ∫ x in Ω, starRingEnd ℂ (φ i x) *
        (ψ x - ∑ j ∈ Finset.range k,
          (∫ y in Ω, starRingEnd ℂ (φ j y) * ψ y) * φ j x) = 0 := by
  let c : ℕ → ℂ := fun j ↦ ∫ y in Ω, starRingEnd ℂ (φ j y) * ψ y
  have hip : ∀ u : E → ℂ, MemLp u 2 (volume.restrict Ω) →
      IntegrableOn (fun x ↦ starRingEnd ℂ (φ i x) * u x) Ω volume :=
    fun _ hu ↦ integrable_conj_mul_of_memLp ((hspec.mem_energy i).1.restrict Ω) hu
  have heq : (fun x ↦ starRingEnd ℂ (φ i x) * (ψ x - ∑ j ∈ Finset.range k, c j * φ j x)) =
      fun x ↦ starRingEnd ℂ (φ i x) * ψ x -
        ∑ j ∈ Finset.range k, c j * (starRingEnd ℂ (φ i x) * φ j x) := by
    ext x; rw [mul_sub, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [heq, integral_sub (hip ψ hψ) (integrable_finsetSum _ fun j _ ↦
      (hip (φ j) ((hspec.mem_energy j).1.restrict Ω)).const_mul (c j)),
    integral_finsetSum _ fun j _ ↦ (hip (φ j) ((hspec.mem_energy j).1.restrict Ω)).const_mul (c j),
    Finset.sum_congr rfl (fun j _ ↦ show ∫ x in Ω, c j * (starRingEnd ℂ (φ i x) * φ j x) =
      if i = j then c j else 0 by
        rw [integral_const_mul, hspec.inner_eigenfunctions i j]; split_ifs <;> simp),
    Finset.sum_ite_eq (Finset.range k) i]
  simp [Finset.mem_range.mpr hi, c]

/-- Pythagorean `L²(Ω)` norm identity for projecting `ψ` onto `span {φ_0, ..., φ_{k-1}}^\perp`. -/
theorem IsFracLogDirichletSpectrum.spectralProj_norm_sq {s : ℝ} {Ω : Set E}
    {lam : ℕ → ℝ} {φ : ℕ → E → ℂ} (hspec : IsFracLogDirichletSpectrum s Ω lam φ)
    (k : ℕ) {ψ : E → ℂ} (hψ : MemLp ψ 2 (volume.restrict Ω)) :
    ∫ x in Ω, ‖ψ x - ∑ j ∈ Finset.range k,
          (∫ y in Ω, starRingEnd ℂ (φ j y) * ψ y) * φ j x‖ ^ 2 =
      (∫ x in Ω, ‖ψ x‖ ^ 2) -
        ∑ j ∈ Finset.range k, ‖∫ y in Ω, starRingEnd ℂ (φ j y) * ψ y‖ ^ 2 := by
  obtain ⟨b, hb⟩ := hspec.hilbertBasis
  let c : ℕ → ℂ := fun j ↦ ∫ y in Ω, starRingEnd ℂ (φ j y) * ψ y
  let ψL := hψ.toLp ψ; let uL := ∑ j ∈ Finset.range k, c j • b j
  have hLHS : ‖ψL - uL‖ ^ 2 = ∫ x in Ω, ‖ψ x - ∑ j ∈ Finset.range k, c j * φ j x‖ ^ 2 := by
    rw [lp_norm_sq_eq]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ψL uL, hψ.coeFn_toLp, coeFn_finsetSum_smul hb k c] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have hψ_norm : ‖ψL‖ ^ 2 = ∫ x in Ω, ‖ψ x‖ ^ 2 := by
    rw [lp_norm_sq_eq]; exact integral_congr_ae (hψ.coeFn_toLp.mono fun _ h ↦ by dsimp only; rw [h])
  have hu_norm : ‖uL‖ ^ 2 = ∑ j ∈ Finset.range k, ‖c j‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) uL, finset_sum_inner_self b k c,
      RCLike.re_to_complex, Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Complex.ofReal_re _
  have hre_inner : (⟪ψL, uL⟫_ℂ).re = ∑ j ∈ Finset.range k, ‖c j‖ ^ 2 := by
    have h1 : ⟪uL, ψL⟫_ℂ = ∑ j ∈ Finset.range k, ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
      rw [sum_inner]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_left, l2_inner_eq_integral (hb j) hψ.coeFn_toLp]
      change starRingEnd ℂ (c j) * c j = _
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← inner_conj_symm ψL uL, h1, map_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Complex.conj_ofReal, Complex.ofReal_re]
  rw [← hLHS, norm_sub_sq (𝕜 := ℂ) ψL uL, RCLike.re_to_complex, hψ_norm, hu_norm, hre_inner]; ring

/-- Energy form identity for projecting `ψ ∈ H_0^{s+ln}(Ω)` onto
`span {φ_0, ..., φ_{k-1}}^\perp`. -/
theorem IsFracLogDirichletSpectrum.spectralProj_energy {s : ℝ} (hs : 0 < s) {Ω : Set E}
    {lam : ℕ → ℝ} {φ : ℕ → E → ℂ} (hspec : IsFracLogDirichletSpectrum s Ω lam φ)
    (k : ℕ) {ψ : E → ℂ} (hψ_supp : ∀ᵐ x ∂volume, x ∉ Ω → ψ x = 0)
    (hψ_energy : MemFracLogEnergy s ψ) :
    (fracLogEnergyForm s
        (fun x ↦ ψ x - ∑ j ∈ Finset.range k,
          (∫ y in Ω, starRingEnd ℂ (φ j y) * ψ y) * φ j x)
        (fun x ↦ ψ x - ∑ j ∈ Finset.range k,
          (∫ y in Ω, starRingEnd ℂ (φ j y) * ψ y) * φ j x)).re =
      (fracLogEnergyForm s ψ ψ).re -
        ∑ j ∈ Finset.range k, lam j * ‖∫ y in Ω, starRingEnd ℂ (φ j y) * ψ y‖ ^ 2 := by
  let c : ℕ → ℂ := fun j ↦ ∫ y in Ω, starRingEnd ℂ (φ j y) * ψ y
  let u : E → ℂ := fun x ↦ ∑ j ∈ Finset.range k, (c j • φ j) x
  have hu_e : MemFracLogEnergy s u :=
    MemFracLogEnergy.sum hs (Finset.range k) fun j _ ↦ (hspec.mem_energy j).smul (c j)
  rw [show (fun x ↦ ψ x - ∑ j ∈ Finset.range k, c j * φ j x) = ψ - u by ext x; simp [u],
    fracLogEnergyForm_sub_left hs hψ_energy hu_e (hψ_energy.sub hs hu_e),
    fracLogEnergyForm_sub_right hs hψ_energy hψ_energy hu_e,
    fracLogEnergyForm_sub_right hs hu_e hψ_energy hu_e]
  have huψ : fracLogEnergyForm s u ψ = ∑ j ∈ Finset.range k, ((lam j * ‖c j‖ ^ 2 : ℝ) : ℂ) := by
    rw [fracLogEnergyForm_sum_left hs (Finset.range k)
      (fun j _ ↦ (hspec.mem_energy j).smul (c j)) hψ_energy]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fracLogEnergyForm_smul_left (c j) (hspec.mem_energy j).1,
      hspec.weak_eigen j ψ hψ_supp hψ_energy]
    change starRingEnd ℂ (c j) * ((lam j : ℂ) * c j) = _
    rw [mul_left_comm, mul_comm (starRingEnd ℂ (c j)), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_mul, Complex.ofReal_pow]
  have huu : fracLogEnergyForm s u u = ∑ j ∈ Finset.range k, ((lam j * ‖c j‖ ^ 2 : ℝ) : ℂ) :=
    hspec.finset_sum_energy hs k c
  rw [fracLogEnergyForm_conj_symm s u ψ, huψ, huu, map_sum,
    Finset.sum_congr rfl (fun _ _ ↦ Complex.conj_ofReal _)]
  simp only [Complex.sub_re, Complex.re_sum, Complex.ofReal_re]; ring

/-- **Rayleigh–Ritz Variational Lower Bound** on the orthogonal complement of the first `k`
Dirichlet eigenfunctions: for `s > 0` and any `v ∈ H_0^{s+ln}(Ω)` orthogonal to
`φ_0, ..., φ_{k-1}` in `L²(Ω)`, `λ_k * ∫ x in Ω, ‖v x‖ ^ 2 ≤ (fracLogEnergyForm s v v).re`. -/
theorem IsFracLogDirichletSpectrum.rayleighRitz_lower {s : ℝ} (hs : 0 < s) {Ω : Set E}
    {lam : ℕ → ℝ} {φ : ℕ → E → ℂ} (hspec : IsFracLogDirichletSpectrum s Ω lam φ)
    (k : ℕ) {v : E → ℂ} (hv_supp : ∀ᵐ x ∂volume, x ∉ Ω → v x = 0)
    (hv_energy : MemFracLogEnergy s v)
    (hv_orth : ∀ j < k, ∫ x in Ω, starRingEnd ℂ (φ j x) * v x = 0) :
    lam k * ∫ x in Ω, ‖v x‖ ^ 2 ≤ (fracLogEnergyForm s v v).re := by
  let M : ℝ := 1 / (s * Real.exp 1)
  let c : ℕ → ℂ := fun j ↦ ∫ x in Ω, starRingEnd ℂ (φ j x) * v x
  have hsh : ∀ N : ℕ, ∑ j ∈ Finset.range N, (lam j + M) * ‖c j‖ ^ 2 ≤
      (fracLogEnergyForm s v v).re + M * ∫ x in Ω, ‖v x‖ ^ 2 := fun N ↦ by
    let w : E → ℂ := fun x ↦ v x - ∑ j ∈ Finset.range N, c j * φ j x
    have hw_e : MemFracLogEnergy s w := by
      rw [show w = v - fun x ↦ ∑ j ∈ Finset.range N, (c j • φ j) x by ext x; simp [w]]
      exact hv_energy.sub hs
        (MemFracLogEnergy.sum hs (Finset.range N) fun j _ ↦ (hspec.mem_energy j).smul (c j))
    have hw_supp : ∀ᵐ x ∂volume, x ∉ Ω → ‖w x‖ ^ 2 = 0 := by
      filter_upwards [hv_supp, (Filter.eventually_all_finset (Finset.range N)).mpr
        fun j _ ↦ hspec.supp_ae j] with x h1 h2 hxΩ
      have h0 : w x = 0 := by
        simp only [w, h1 hxΩ, zero_sub, neg_eq_zero]
        exact Finset.sum_eq_zero fun j hj ↦ by simp [h2 j hj hxΩ]
      simp [h0]
    have hlow := neg_inv_mul_exp_mul_norm_sq_le_re_fracLogEnergyForm hs hw_e
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hw_supp,
      hspec.spectralProj_norm_sq N (hv_energy.1.restrict Ω),
      hspec.spectralProj_energy hs N hv_supp hv_energy] at hlow
    rw [show ∑ j ∈ Finset.range N, (lam j + M) * ‖c j‖ ^ 2 =
        (∑ j ∈ Finset.range N, lam j * ‖c j‖ ^ 2) + M * ∑ j ∈ Finset.range N, ‖c j‖ ^ 2 by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    linarith
  have hbound : ∀ N : ℕ, (lam k + M) * ∑ j ∈ Finset.range N, ‖c j‖ ^ 2 ≤
      (fracLogEnergyForm s v v).re + M * ∫ x in Ω, ‖v x‖ ^ 2 := fun N ↦ calc
    (lam k + M) * ∑ j ∈ Finset.range N, ‖c j‖ ^ 2
        = ∑ j ∈ Finset.range N, (lam k + M) * ‖c j‖ ^ 2 := Finset.mul_sum _ _ _
    _ ≤ ∑ j ∈ Finset.range N, (lam j + M) * ‖c j‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
        by_cases hjk : j < k
        · simp [c, hv_orth j hjk]
        · exact mul_le_mul_of_nonneg_right
            (add_le_add_left (hspec.monotone (not_lt.mp hjk)) M) (sq_nonneg _)
    _ ≤ (fracLogEnergyForm s v v).re + M * ∫ x in Ω, ‖v x‖ ^ 2 := hsh N
  linarith [le_of_tendsto (((hspec.hasSum_norm_sq_inner_eigenfunction
    (hv_energy.1.restrict Ω)).tendsto_sum_nat).const_mul (lam k + M)) (.of_forall hbound)]

/-- **Rayleigh–Ritz Variational Upper Bound** on the span of the first `k + 1` eigenfunctions:
for `u = ∑_{j ≤ k} c_j φ_j`, `Re ℰ_{s,ln}(u, u) ≤ λ_k * ∫ x in Ω, ‖u x‖ ^ 2`. -/
theorem IsFracLogDirichletSpectrum.rayleighRitz_upper_span {s : ℝ} (hs : 0 < s) {Ω : Set E}
    {lam : ℕ → ℝ} {φ : ℕ → E → ℂ} (hspec : IsFracLogDirichletSpectrum s Ω lam φ)
    (k : ℕ) (c : ℕ → ℂ) :
    (fracLogEnergyForm s (fun x ↦ ∑ j ∈ Finset.range (k + 1), c j * φ j x)
        (fun x ↦ ∑ j ∈ Finset.range (k + 1), c j * φ j x)).re ≤
      lam k * ∫ x in Ω, ‖∑ j ∈ Finset.range (k + 1), c j * φ j x‖ ^ 2 := by
  obtain ⟨b, hb⟩ := hspec.hilbertBasis
  let uL : Lp ℂ 2 (volume.restrict Ω) := ∑ j ∈ Finset.range (k + 1), c j • b j
  have hu_norm : ∫ x in Ω, ‖∑ j ∈ Finset.range (k + 1), c j * φ j x‖ ^ 2 =
      ∑ j ∈ Finset.range (k + 1), ‖c j‖ ^ 2 := by
    have h1 : ‖uL‖ ^ 2 = ∫ x in Ω, ‖∑ j ∈ Finset.range (k + 1), c j * φ j x‖ ^ 2 := by
      rw [lp_norm_sq_eq]
      exact integral_congr_ae ((coeFn_finsetSum_smul hb (k + 1) c).mono fun _ h ↦ by
        dsimp only; rw [h])
    rw [← h1, ← inner_self_eq_norm_sq (𝕜 := ℂ) uL, finset_sum_inner_self b (k + 1) c,
      RCLike.re_to_complex, Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Complex.ofReal_re _
  have hene := hspec.finset_sum_energy hs (k + 1) c
  simp only [Pi.smul_apply, smul_eq_mul] at hene
  rw [hene, hu_norm, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_; rw [Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_right (hspec.monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    (sq_nonneg _)

/-- **Off-diagonal plane-wave spectral projection identity** on a finite-measure set `Ω`. -/
theorem IsFracLogDirichletSpectrum.hasSum_bochnerFourier_mul_conj {s : ℝ} {Ω : Set E}
    (hΩ_fin : volume Ω ≠ ⊤) {lam : ℕ → ℝ} {φ : ℕ → E → ℂ}
    (hspec : IsFracLogDirichletSpectrum s Ω lam φ) (ξ η : E) :
    HasSum (fun j : ℕ ↦ bochnerFourier (φ j) ξ * starRingEnd ℂ (bochnerFourier (φ j) η))
      ((((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) : ℂ) *
        ∫ x in Ω, Complex.exp (-(⟪x, ξ - η⟫_ℝ : ℂ) * Complex.I)) := by
  obtain ⟨b, hb⟩ := hspec.hilbertBasis
  have hpi : 0 < 2 * Real.pi := by positivity
  let c : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hΩ_fin.lt_top⟩
  have hplane : ∀ ζ : E,
      MemLp (fun x : E ↦ Complex.exp ((⟪x, ζ⟫_ℝ : ℂ) * Complex.I)) 2 (volume.restrict Ω) := fun ζ ↦
    (memLp_const (1 : ℂ)).mono (show Continuous fun x : E ↦
      Complex.exp ((⟪x, ζ⟫_ℝ : ℂ) * Complex.I) by fun_prop).aestronglyMeasurable
      (.of_forall fun _ ↦ by simp [Complex.norm_exp])
  let mkPlane : E → Lp ℂ 2 (volume.restrict Ω) := fun ζ ↦ (hplane ζ).toLp _
  have hinner_b : ∀ (ζ : E) (j : ℕ), ⟪mkPlane ζ, b j⟫_ℂ * (c : ℂ) = bochnerFourier (φ j) ζ := by
    intro ζ j; rw [l2_inner_eq_integral (hplane ζ).coeFn_toLp (hb j), bochnerFourier_def]
    rw [integral_congr_ae (.of_forall fun x ↦ show
        starRingEnd ℂ (Complex.exp ((⟪x, ζ⟫_ℝ : ℂ) * Complex.I)) * φ j x =
          Complex.exp (-(⟪x, ζ⟫_ℝ : ℂ) * Complex.I) * φ j x by
          rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]; congr 2; ring),
      setIntegral_eq_integral_of_ae_compl_eq_zero
        ((hspec.supp_ae j).mono fun _ h hΩ' ↦ by simp [h hΩ'])]
    change (∫ x : E, Complex.exp (-(⟪x, ζ⟫_ℝ : ℂ) * Complex.I) • φ j x) * (c : ℂ) = (c : ℂ) * _
    rw [mul_comm]
  have hplanes : ⟪mkPlane ξ, mkPlane η⟫_ℂ =
      ∫ x in Ω, Complex.exp (-(⟪x, ξ - η⟫_ℝ : ℂ) * Complex.I) := by
    rw [l2_inner_eq_integral (hplane ξ).coeFn_toLp (hplane η).coeFn_toLp]
    refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
    congr 1; rw [inner_sub_right]; push_cast; ring
  have hc_sq : c * c = (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) := by
    dsimp [c]; rw [← Real.rpow_add hpi]; congr 1; ring
  have hparseval := (b.hasSum_inner_mul_inner (mkPlane ξ) (mkPlane η)).mul_left ((c * c : ℝ) : ℂ)
  rw [hc_sq, hplanes] at hparseval
  refine hparseval.congr_fun fun j ↦ ?_
  have h2 := congrArg (starRingEnd ℂ) (hinner_b η j)
  rw [map_mul, inner_conj_symm, Complex.conj_ofReal] at h2
  rw [← hinner_b ξ j, ← h2, ← hc_sq, Complex.ofReal_mul]; ring

/-- **Plane-wave Parseval identity** on a finite-measure set `Ω`. -/
theorem IsFracLogDirichletSpectrum.hasSum_norm_sq_bochnerFourier {s : ℝ} {Ω : Set E}
    (hΩ_fin : volume Ω ≠ ⊤) {lam : ℕ → ℝ} {φ : ℕ → E → ℂ}
    (hspec : IsFracLogDirichletSpectrum s Ω lam φ) (ξ : E) :
    HasSum (fun j : ℕ ↦ ‖bochnerFourier (φ j) ξ‖ ^ 2)
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) * volume.real Ω) := by
  have h := Complex.reCLM.hasSum (hspec.hasSum_bochnerFourier_mul_conj hΩ_fin ξ ξ)
  have hR : Complex.reCLM ((((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) : ℂ) *
        ∫ x in Ω, Complex.exp (-(⟪x, ξ - ξ⟫_ℝ : ℂ) * Complex.I)) =
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) * volume.real Ω := by
    rw [show ∫ x in Ω, Complex.exp (-(⟪x, ξ - ξ⟫_ℝ : ℂ) * Complex.I) =
      ((volume.real Ω : ℝ) : ℂ) by simp, ← Complex.ofReal_mul, Complex.reCLM_apply,
      Complex.ofReal_re]
  rw [hR] at h; refine h.congr_fun fun j ↦ ?_
  rw [Complex.reCLM_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Exact `tsum` form of the plane-wave Parseval identity on a finite-measure set `Ω`. -/
theorem IsFracLogDirichletSpectrum.tsum_norm_sq_bochnerFourier_eq {s : ℝ} {Ω : Set E}
    (hΩ_fin : volume Ω ≠ ⊤) {lam : ℕ → ℝ} {φ : ℕ → E → ℂ}
    (hspec : IsFracLogDirichletSpectrum s Ω lam φ) (ξ : E) :
    ∑' j : ℕ, ‖bochnerFourier (φ j) ξ‖ ^ 2 =
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) * volume.real Ω :=
  (hspec.hasSum_norm_sq_bochnerFourier hΩ_fin ξ).tsum_eq

/-- **Plane-wave spectral projection norm identity**: projecting `w(x) exp(-i ⟪x, z⟫)` onto
`span {φ_0, ..., φ_{k-1}}^\perp`. -/
theorem IsFracLogDirichletSpectrum.planeWave_proj_norm_sq {s : ℝ} {Ω : Set E}
    {lam : ℕ → ℝ} {φ : ℕ → E → ℂ} (hspec : IsFracLogDirichletSpectrum s Ω lam φ)
    (k : ℕ) {w : E → ℂ} (hw : MemLp w 2 volume) (z : E) :
    ∫ x in Ω, ‖w x * Complex.exp (-(⟪x, z⟫_ℝ : ℂ) * Complex.I) -
        ∑ j ∈ Finset.range k,
          (∫ y in Ω, starRingEnd ℂ (φ j y) *
            (w y * Complex.exp (-(⟪y, z⟫_ℝ : ℂ) * Complex.I))) * φ j x‖ ^ 2 =
      (∫ x in Ω, ‖w x‖ ^ 2) -
        ∑ j ∈ Finset.range k,
          ‖∫ y in Ω, starRingEnd ℂ (φ j y) *
            (w y * Complex.exp (-(⟪y, z⟫_ℝ : ℂ) * Complex.I))‖ ^ 2 := by
  rw [hspec.spectralProj_norm_sq k ((memLp_mul_exp_neg_inner hw z).restrict Ω)]; congr 1
  exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [norm_mul_exp_neg_inner])

/-- **Plane-wave spectral projection energy identity**: for `s > 0` and
`ψ_z(x) = w(x) exp(-i ⟪x, z⟫) ∈ H_0^{s+ln}(Ω)`, projecting onto
`span {φ_0, ..., φ_{k-1}}^\perp`. -/
theorem IsFracLogDirichletSpectrum.planeWave_proj_energy {s : ℝ} (hs : 0 < s) {Ω : Set E}
    {lam : ℕ → ℝ} {φ : ℕ → E → ℂ} (hspec : IsFracLogDirichletSpectrum s Ω lam φ)
    (k : ℕ) {w : E → ℂ} (hw_supp : ∀ᵐ x ∂volume, x ∉ Ω → w x = 0) (z : E)
    (hψ_energy : MemFracLogEnergy s
      (fun x : E ↦ w x * Complex.exp (-(⟪x, z⟫_ℝ : ℂ) * Complex.I))) :
    (fracLogEnergyForm s
        (fun x ↦ w x * Complex.exp (-(⟪x, z⟫_ℝ : ℂ) * Complex.I) -
          ∑ j ∈ Finset.range k,
            (∫ y in Ω, starRingEnd ℂ (φ j y) *
              (w y * Complex.exp (-(⟪y, z⟫_ℝ : ℂ) * Complex.I))) * φ j x)
        (fun x ↦ w x * Complex.exp (-(⟪x, z⟫_ℝ : ℂ) * Complex.I) -
          ∑ j ∈ Finset.range k,
            (∫ y in Ω, starRingEnd ℂ (φ j y) *
              (w y * Complex.exp (-(⟪y, z⟫_ℝ : ℂ) * Complex.I))) * φ j x)).re =
      (∫ ξ : E, fracLogSymbol s (ξ - z) * ‖bochnerPlancherel w ξ‖ ^ 2) -
        ∑ j ∈ Finset.range k,
          lam j * ‖∫ y in Ω, starRingEnd ℂ (φ j y) *
            (w y * Complex.exp (-(⟪y, z⟫_ℝ : ℂ) * Complex.I))‖ ^ 2 := by
  have hw := ((memFracLogEnergy_mul_exp_neg_inner_iff s w z).mp hψ_energy).1
  rw [hspec.spectralProj_energy hs k (hw_supp.mono fun _ h hΩ ↦ by simp [h hΩ]) hψ_energy,
    re_fracLogEnergyForm_mul_exp_neg_inner s hw z]

/-- **Plane-wave Rayleigh–Ritz spectral inequality** (Kröger-type variational inequality):
for `s > 0` and `ψ_z(x) = w(x) exp(-i ⟪x, z⟫) ∈ H_0^{s+ln}(Ω)`. -/
theorem IsFracLogDirichletSpectrum.planeWave_rayleighRitz {s : ℝ} (hs : 0 < s) {Ω : Set E}
    {lam : ℕ → ℝ} {φ : ℕ → E → ℂ} (hspec : IsFracLogDirichletSpectrum s Ω lam φ)
    (k : ℕ) {w : E → ℂ} (hw_supp : ∀ᵐ x ∂volume, x ∉ Ω → w x = 0) (z : E)
    (hψ_energy : MemFracLogEnergy s
      (fun x : E ↦ w x * Complex.exp (-(⟪x, z⟫_ℝ : ℂ) * Complex.I))) :
    lam k * ((∫ x in Ω, ‖w x‖ ^ 2) -
        ∑ j ∈ Finset.range k,
          ‖∫ y in Ω, starRingEnd ℂ (φ j y) *
            (w y * Complex.exp (-(⟪y, z⟫_ℝ : ℂ) * Complex.I))‖ ^ 2) ≤
      (∫ ξ : E, fracLogSymbol s (ξ - z) * ‖bochnerPlancherel w ξ‖ ^ 2) -
        ∑ j ∈ Finset.range k,
          lam j * ‖∫ y in Ω, starRingEnd ℂ (φ j y) *
            (w y * Complex.exp (-(⟪y, z⟫_ℝ : ℂ) * Complex.I))‖ ^ 2 := by
  let ψ : E → ℂ := fun x ↦ w x * Complex.exp (-(⟪x, z⟫_ℝ : ℂ) * Complex.I)
  let c : ℕ → ℂ := fun j ↦ ∫ y in Ω, starRingEnd ℂ (φ j y) * ψ y
  let v : E → ℂ := fun x ↦ ψ x - ∑ j ∈ Finset.range k, c j * φ j x
  have hw := ((memFracLogEnergy_mul_exp_neg_inner_iff s w z).mp hψ_energy).1
  have hv_supp : ∀ᵐ x ∂volume, x ∉ Ω → v x = 0 := by
    filter_upwards [hw_supp, (Filter.eventually_all_finset (Finset.range k)).mpr
      fun j _ ↦ hspec.supp_ae j] with x h1 h2 hxΩ
    simp only [v, ψ, h1 hxΩ, zero_mul, zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero fun j hj ↦ by simp [h2 j hj hxΩ]
  have hv_energy : MemFracLogEnergy s v := by
    have : v = ψ - fun x ↦ ∑ j ∈ Finset.range k, (c j • φ j) x := by ext x; simp [v]
    rw [this]; exact hψ_energy.sub hs
      (MemFracLogEnergy.sum hs (Finset.range k) fun j _ ↦ (hspec.mem_energy j).smul (c j))
  have hrr := hspec.rayleighRitz_lower hs k hv_supp hv_energy
    (fun _ hj ↦ hspec.spectralProj_orth k (hψ_energy.1.restrict Ω) hj)
  rwa [hspec.planeWave_proj_norm_sq k hw z,
    hspec.planeWave_proj_energy hs k hw_supp z hψ_energy] at hrr

end FourierBesselAndSpectrum

end FractionalLogLaplacian
