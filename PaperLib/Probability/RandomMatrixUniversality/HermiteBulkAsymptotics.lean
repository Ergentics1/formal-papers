module

public import PaperLib.Probability.RandomMatrixUniversality.BulkCorrelation
public import PaperLib.Probability.RandomMatrixUniversality.HermiteEdgeLimit
public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder

/-!
# Bulk Hermite Kernel Identities and Saddle-Point Setup

Exact Christoffel--Darboux and diagonal identities for the finite-`N` Hermite kernel
`hermiteKernel`, together with the analytic estimates, contour-shifted integral representation,
and uniform outer-tail decay needed for the bulk Plancherel--Rotach saddle-point expansion of
`TauCeti.hermiteFunction`.

## Main declarations

* `ProbabilityTheory.hermiteKernel_christoffel_darboux`: exact Christoffel--Darboux identity for
  `hermiteKernel N x y` (`x ≠ y`).
* `ProbabilityTheory.hermiteKernel_diag_eq`: derivative-free exact formula for `hermiteKernel N x x`
  in terms of `ψ_N`, `ψ_{N - 1}`, `ψ_{N - 2}`.
* `ProbabilityTheory.hermiteBulkPhase`: Plancherel--Rotach bulk phase
  `Φ_N(θ) = (N / 2) * sin (2 θ) - (N + 1 / 2) * θ + π / 4`.
* `ProbabilityTheory.abs_inv_sqrt_stirlingSeq_sub_le`: quantitative Stirling bound
  `|(stirlingSeq N)^(-1/2) - π^(-1/4)| ≤ C / N`.
* `ProbabilityTheory.integral_gaussian_complex_bulk`: exact complex Gaussian saddle-point integral
  for the bulk Hermite asymptotics.
* `ProbabilityTheory.bulkIntegrand` and `ProbabilityTheory.hermiteFunction_bulk_shifted_eq`:
  contour-shifted saddle-point integral representation for `ψ_{N - k}(√(2 N) cos θ)`.
* `ProbabilityTheory.norm_outer_bulkIntegrand_integral_le`: uniform `O(N^{-3/2})` outer-tail decay
  of `bulkIntegrand N k θ` outside `|u - sin θ| ≤ N^{-2/5}`.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators Matrix Polynomial

namespace ProbabilityTheory

/-! ### Exact Christoffel--Darboux and diagonal Hermite kernel identities -/

/-- **Christoffel--Darboux formula** for `hermiteKernel N x y`: for `N ≥ 1` and `x ≠ y`,
`K_N(x, y) = √(N / 2) * (ψ_N(x) ψ_{N - 1}(y) - ψ_{N - 1}(x) ψ_N(y)) / (x - y)`. -/
theorem hermiteKernel_christoffel_darboux {N : ℕ} (hN : 1 ≤ N) {x y : ℝ} (hxy : x ≠ y) :
    hermiteKernel N x y =
      Real.sqrt ((N : ℝ) / 2) *
        (TauCeti.hermiteFunction N x * TauCeti.hermiteFunction (N - 1) y -
          TauCeti.hermiteFunction (N - 1) x * TauCeti.hermiteFunction N y) / (x - y) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hN)
  have hxy' : x - y ≠ 0 := sub_ne_zero.mpr hxy
  suffices hmul : (x - y) * hermiteKernel (m + 1) x y =
      Real.sqrt (((m + 1 : ℕ) : ℝ) / 2) *
        (TauCeti.hermiteFunction (m + 1) x * TauCeti.hermiteFunction m y -
          TauCeti.hermiteFunction m x * TauCeti.hermiteFunction (m + 1) y) by
    rw [eq_div_iff hxy', mul_comm]; simpa using hmul
  let T : ℕ → ℝ := fun k ↦ Real.sqrt ((k : ℝ) / 2) *
    (TauCeti.hermiteFunction k x * TauCeti.hermiteFunction (k - 1) y -
      TauCeti.hermiteFunction (k - 1) x * TauCeti.hermiteFunction k y)
  have hstep : ∀ j : ℕ,
      (x - y) * (TauCeti.hermiteFunction j x * TauCeti.hermiteFunction j y) =
        T (j + 1) - T j := fun j ↦ by
    have hx := TauCeti.mul_hermiteFunction j x
    have hy := TauCeti.mul_hermiteFunction j y
    simp only [T, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    linear_combination TauCeti.hermiteFunction j y * hx - TauCeti.hermiteFunction j x * hy
  have hsum : (x - y) * hermiteKernel (m + 1) x y =
      ∑ j ∈ Finset.range (m + 1), (T (j + 1) - T j) := by
    rw [hermiteKernel_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hstep j
  rw [hsum, Finset.sum_range_sub T (m + 1)]
  have hT0 : T 0 = 0 := by simp [T]
  rw [hT0, sub_zero]; simp [T]

/-- **Derivative-free diagonal Hermite kernel identity**: for `N ≥ 2`,
`K_N(x, x) = N ψ_{N - 1}(x)^2 - √(N (N - 1)) ψ_N(x) ψ_{N - 2}(x)`. -/
theorem hermiteKernel_diag_eq {N : ℕ} (hN : 2 ≤ N) (x : ℝ) :
    hermiteKernel N x x =
      (N : ℝ) * TauCeti.hermiteFunction (N - 1) x ^ 2 -
        Real.sqrt ((N : ℝ) * ((N : ℝ) - 1)) *
          TauCeti.hermiteFunction N x * TauCeti.hermiteFunction (N - 2) x := by
  have hN1 : 1 ≤ N := by omega
  let num : ℝ → ℝ := fun a ↦ Real.sqrt ((N : ℝ) / 2) *
    (TauCeti.hermiteFunction N a * TauCeti.hermiteFunction (N - 1) x -
      TauCeti.hermiteFunction (N - 1) a * TauCeti.hermiteFunction N x)
  have hderiv : HasDerivAt num
      ((N : ℝ) * TauCeti.hermiteFunction (N - 1) x ^ 2 -
        Real.sqrt ((N : ℝ) * ((N : ℝ) - 1)) *
          TauCeti.hermiteFunction N x * TauCeti.hermiteFunction (N - 2) x) x := by
    have h1 := ((TauCeti.hasDerivAt_hermiteFunction N x).congr_deriv
      (TauCeti.deriv_hermiteFunction N x).symm).mul_const (TauCeti.hermiteFunction (N - 1) x)
    have h2 := ((TauCeti.hasDerivAt_hermiteFunction (N - 1) x).congr_deriv
      (TauCeti.deriv_hermiteFunction (N - 1) x).symm).mul_const (TauCeti.hermiteFunction N x)
    have hnum := (h1.sub h2).const_mul (Real.sqrt ((N : ℝ) / 2))
    convert hnum using 1
    have hannN := TauCeti.mul_add_deriv_hermiteFunction N x
    have hannN1 := TauCeti.mul_add_deriv_hermiteFunction (N - 1) x
    have hNsub1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN1, Nat.cast_one]
    have hNsub2 : N - 1 - 1 = N - 2 := by omega
    rw [hNsub2, hNsub1] at hannN1
    have hNm1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hsqrt1 : Real.sqrt ((N : ℝ) / 2) * Real.sqrt (2 * (N : ℝ)) = (N : ℝ) := by
      rw [← Real.sqrt_mul (by positivity),
        show (N : ℝ) / 2 * (2 * (N : ℝ)) = (N : ℝ) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hsqrt2 : Real.sqrt ((N : ℝ) / 2) * Real.sqrt (2 * ((N : ℝ) - 1)) =
        Real.sqrt ((N : ℝ) * ((N : ℝ) - 1)) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    linear_combination
      -(Real.sqrt ((N : ℝ) / 2) * TauCeti.hermiteFunction (N - 1) x) * hannN
      + (Real.sqrt ((N : ℝ) / 2) * TauCeti.hermiteFunction N x) * hannN1
      - TauCeti.hermiteFunction (N - 1) x ^ 2 * hsqrt1
      + TauCeti.hermiteFunction N x * TauCeti.hermiteFunction (N - 2) x * hsqrt2
  have hslope := hderiv.tendsto_slope_zero
  have hK_cont : Continuous (fun a : ℝ ↦ hermiteKernel N a x) := by
    suffices ∀ m : ℕ, Continuous (fun a : ℝ ↦ hermiteKernel m a x) from this N
    intro m; simp_rw [hermiteKernel_def]
    induction m with
    | zero => simpa using continuous_const
    | succ k ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add ((TauCeti.continuous_hermiteFunction k).mul continuous_const)
  have hK_lim : Tendsto (fun t : ℝ ↦ hermiteKernel N (x + t) x) (𝓝[≠] 0)
      (𝓝 (hermiteKernel N x x)) := by
    have hshift : Tendsto (fun t : ℝ ↦ x + t) (𝓝 (0 : ℝ)) (𝓝 x) := by
      simpa only [add_zero] using
        (Continuous.continuousAt (f := fun t : ℝ ↦ x + t) (by fun_prop) (x := (0 : ℝ))).tendsto
    exact ((hK_cont.continuousAt (x := x)).tendsto.comp hshift).mono_left nhdsWithin_le_nhds
  have hEq : ∀ᶠ t : ℝ in 𝓝[≠] 0, t⁻¹ • (num (x + t) - num x) = hermiteKernel N (x + t) x := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    have hne : x + t ≠ x := fun h ↦ ht0 (by linarith)
    rw [hermiteKernel_christoffel_darboux hN1 hne, smul_eq_mul,
      show num x = 0 by simp only [num]; ring,
      sub_zero, show x + t - x = t by ring, div_eq_inv_mul]
  exact tendsto_nhds_unique hK_lim (hslope.congr' hEq)

/-! ### Elementary analytic estimates for the bulk saddle-point expansion -/

/-- The Plancherel--Rotach bulk phase
`Φ_N(θ) = (N / 2) * sin (2 θ) - (N + 1 / 2) * θ + π / 4`. -/
def hermiteBulkPhase (N : ℕ) (θ : ℝ) : ℝ :=
  ((N : ℝ) / 2) * Real.sin (2 * θ) - ((N : ℝ) + 1 / 2) * θ + Real.pi / 4

/-- Definitional expansion of `ProbabilityTheory.hermiteBulkPhase`. -/
theorem hermiteBulkPhase_def (N : ℕ) (θ : ℝ) :
    hermiteBulkPhase N θ =
      ((N : ℝ) / 2) * Real.sin (2 * θ) - ((N : ℝ) + 1 / 2) * θ + Real.pi / 4 := (rfl)

private lemma log_stirlingSeq_sub_log_sqrt_pi_le {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ Real.log (Stirling.stirlingSeq N) - Real.log (Real.sqrt Real.pi) ∧
      Real.log (Stirling.stirlingSeq N) - Real.log (Real.sqrt Real.pi) ≤
        1 / (12 * (N : ℝ)) := by
  have hst_pos : 0 < Stirling.stirlingSeq N := by
    cases N with | zero => omega | succ m => exact Stirling.stirlingSeq'_pos m
  have hsq_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hlo : 0 ≤ Real.log (Stirling.stirlingSeq N) - Real.log (Real.sqrt Real.pi) :=
    sub_nonneg.mpr <| (Real.log_le_log_iff hsq_pos hst_pos).mpr
      (Stirling.sqrt_pi_le_stirlingSeq (by omega))
  refine ⟨hlo, ?_⟩
  have htele : ∀ m : ℕ, Real.log (Stirling.stirlingSeq N) -
      Real.log (Stirling.stirlingSeq (N + m)) ≤ 1 / (12 * (N : ℝ)) := fun m ↦ by
    let f : ℕ → ℝ := fun j ↦ Real.log (Stirling.stirlingSeq (N + j))
    let g : ℕ → ℝ := fun j ↦ 1 / (12 * ((N + j : ℕ) : ℝ))
    have hstep : ∀ j ∈ Finset.range m, f j - f (j + 1) ≤ g j - g (j + 1) := fun j _ ↦ by
      have h1 := Stirling.log_stirlingSeq_sdiff_le (N + j)
      have hpos1 : (0 : ℝ) < ((N + j : ℕ) : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((N + j : ℕ) : ℝ) + 1 := by positivity
      have hsub : g j - g (j + 1) = 1 / (12 * ((N + j : ℕ) : ℝ) * (((N + j : ℕ) : ℝ) + 1)) := by
        simp only [g, Nat.cast_add, Nat.cast_one]
        field_simp [hpos1.ne', hpos2.ne']; ring
      simpa only [f, Nat.add_assoc, hsub] using h1
    have hsum := Finset.sum_le_sum hstep
    rw [Finset.sum_range_sub' f m, Finset.sum_range_sub' g m] at hsum
    simp only [f, g, add_zero] at hsum
    have hgm_nonneg : 0 ≤ 1 / (12 * ((N + m : ℕ) : ℝ)) := by positivity
    linarith
  have hlim : Tendsto (fun m : ℕ ↦ Real.log (Stirling.stirlingSeq N) -
      Real.log (Stirling.stirlingSeq (N + m))) atTop
      (𝓝 (Real.log (Stirling.stirlingSeq N) - Real.log (Real.sqrt Real.pi))) := by
    have hshift : Tendsto (fun m : ℕ ↦ N + m) atTop atTop :=
      (tendsto_add_atTop_nat N).congr fun m ↦ Nat.add_comm m N
    have h1 : Tendsto (fun m : ℕ ↦ Real.log (Stirling.stirlingSeq (N + m))) atTop
        (𝓝 (Real.log (Real.sqrt Real.pi))) :=
      (Real.continuousAt_log hsq_pos.ne').tendsto.comp
        (Stirling.tendsto_stirlingSeq_sqrt_pi.comp hshift)
    exact tendsto_const_nhds.sub h1
  exact le_of_tendsto hlim (Eventually.of_forall htele)

/-- Quantitative Stirling approximation `|(stirlingSeq N)^(-1/2) - π^(-1/4)| ≤ C / N`. -/
theorem abs_inv_sqrt_stirlingSeq_sub_le {N : ℕ} (hN : 1 ≤ N) :
    |(Stirling.stirlingSeq N) ^ (-(1 : ℝ) / 2) - Real.pi ^ (-(1 : ℝ) / 4)| ≤
      (1 / (24 * Real.pi ^ ((1 : ℝ) / 4))) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hst_pos : 0 < Stirling.stirlingSeq N := by
    cases N with | zero => omega | succ m => exact Stirling.stirlingSeq'_pos m
  have ⟨h0, h1⟩ := log_stirlingSeq_sub_log_sqrt_pi_le hN
  set δ : ℝ := Real.log (Stirling.stirlingSeq N) - Real.log (Real.sqrt Real.pi)
  have hratio : (Stirling.stirlingSeq N) ^ (-(1 : ℝ) / 2) =
      Real.pi ^ (-(1 : ℝ) / 4) * Real.exp (-δ / 2) := by
    rw [Real.rpow_def_of_pos hst_pos, Real.rpow_def_of_pos Real.pi_pos, ← Real.exp_add]
    congr 1
    have hlogsq : Real.log (Real.sqrt Real.pi) = Real.log Real.pi / 2 :=
      Real.log_sqrt Real.pi_pos.le
    simp only [δ, hlogsq]; ring
  rw [hratio, show Real.pi ^ (-(1 : ℝ) / 4) * Real.exp (-δ / 2) - Real.pi ^ (-(1 : ℝ) / 4) =
      -(Real.pi ^ (-(1 : ℝ) / 4) * (1 - Real.exp (-δ / 2))) by ring, abs_neg, abs_mul]
  have hpi_neg : Real.pi ^ (-(1 : ℝ) / 4) = (Real.pi ^ ((1 : ℝ) / 4))⁻¹ := by
    rw [neg_div, Real.rpow_neg Real.pi_pos.le]
  have hexp_le : 0 ≤ 1 - Real.exp (-δ / 2) ∧ 1 - Real.exp (-δ / 2) ≤ δ / 2 := by
    constructor
    · linarith [Real.exp_le_one_iff.mpr (by linarith : -δ / 2 ≤ 0)]
    · linarith [Real.add_one_le_exp (-δ / 2)]
  rw [abs_of_pos (Real.rpow_pos_of_pos Real.pi_pos _), abs_of_nonneg hexp_le.1, hpi_neg]
  calc (Real.pi ^ ((1 : ℝ) / 4))⁻¹ * (1 - Real.exp (-δ / 2))
      ≤ (Real.pi ^ ((1 : ℝ) / 4))⁻¹ * (δ / 2) := by gcongr; exact hexp_le.2
    _ ≤ (Real.pi ^ ((1 : ℝ) / 4))⁻¹ * ((1 / (12 * (N : ℝ))) / 2) := by gcongr
    _ = (1 / (24 * Real.pi ^ ((1 : ℝ) / 4))) / (N : ℝ) := by
        field_simp [(Real.rpow_pos_of_pos Real.pi_pos _).ne', hNpos.ne']; ring

/-- Elementary bound `‖exp z - 1‖ ≤ ‖z‖` for `z.re ≤ 0`. -/
theorem norm_exp_sub_one_le_of_re_nonpos {z : ℂ} (hre : z.re ≤ 0) :
    ‖Complex.exp z - 1‖ ≤ ‖z‖ := by
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * z)) (z * Complex.exp ((t : ℂ) * z)) t :=
    fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
      simpa [mul_comm] using h1.cexp
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖z * Complex.exp ((t : ℂ) * z)‖ ≤ ‖z‖ := fun t ht ↦ by
    rw [norm_mul, Complex.norm_exp]
    have hret : ((t : ℂ) * z).re ≤ 0 := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos ht.1 hre
    exact mul_le_of_le_one_right (norm_nonneg z) (Real.exp_le_one_iff.mpr hret)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ ↦ Complex.exp ((s : ℂ) * z))
    (f' := fun t : ℝ ↦ z * Complex.exp ((t : ℂ) * z))
    (s := Set.Icc (0 : ℝ) 1) (x := (0 : ℝ)) (y := (1 : ℝ)) (C := ‖z‖)
    (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) hbound (convex_Icc 0 1)
    (by simp) (by simp)
  simpa [Real.norm_eq_abs] using hmvt

/-- Any odd complex-valued function on `ℝ` has vanishing Bochner integral. -/
theorem integral_odd_eq_zero {f : ℝ → ℂ} (hodd : ∀ x : ℝ, f (-x) = -f x) :
    ∫ x : ℝ, f x = 0 := by
  have h1 : ∫ x : ℝ, f (-x) = ∫ x : ℝ, f x := by
    have h := Measure.integral_comp_mul_left f (-1 : ℝ)
    simpa [abs_neg, abs_one, inv_one, one_smul] using h
  have h2 : ∫ x : ℝ, f (-x) = -(∫ x : ℝ, f x) := by
    simp_rw [hodd, integral_neg]
  have h3 : (2 : ℂ) * (∫ x : ℝ, f x) = 0 := by
    linear_combination h2 - h1
  exact (mul_eq_zero.mp h3).resolve_left (by norm_num)

/-- Integrability of `|x|^m * exp (-a x^2)` for `m : ℕ`, `a > 0`. -/
theorem integrable_abs_pow_exp_neg_sq (m : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ |x| ^ m * Real.exp (-a * x ^ 2)) := by
  have ha2 : 0 < a / 2 := half_pos ha
  set C : ℝ := (m.factorial : ℝ) * (2 / a) ^ m + 1
  have hle : ∀ x : ℝ, |x| ^ m * Real.exp (-a * x ^ 2) ≤ C * Real.exp (-(a / 2) * x ^ 2) :=
    fun x ↦ by
    have hpow : |x| ^ m ≤ (m.factorial : ℝ) * (2 / a) ^ m * Real.exp ((a / 2) * x ^ 2) + 1 := by
      rcases le_total |x| 1 with hx | hx
      · have h1 : |x| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
        have h2 : 0 ≤ (m.factorial : ℝ) * (2 / a) ^ m * Real.exp ((a / 2) * x ^ 2) := by positivity
        linarith
      · have hxsq : |x| ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
        have hstep : |x| ^ m ≤ (x ^ 2) ^ m := pow_le_pow_left₀ (abs_nonneg x) hxsq m
        have hexp := Real.pow_div_factorial_le_exp ((a / 2) * x ^ 2) (by positivity) m
        rw [mul_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (m.factorial : ℝ))] at hexp
        have hkey : (x ^ 2) ^ m ≤ (m.factorial : ℝ) * (2 / a) ^ m * Real.exp ((a / 2) * x ^ 2) := by
          have hmul : (a / 2) ^ m * (2 / a) ^ m = 1 := by
            rw [← mul_pow, show a / 2 * (2 / a) = 1 by field_simp [ha.ne'], one_pow]
          have h1 := mul_le_mul_of_nonneg_right hexp (by positivity : 0 ≤ (2 / a) ^ m)
          calc (x ^ 2) ^ m = ((a / 2) ^ m * (x ^ 2) ^ m) * (2 / a) ^ m := by
                rw [mul_right_comm, hmul, one_mul]
            _ ≤ (Real.exp ((a / 2) * x ^ 2) * (m.factorial : ℝ)) * (2 / a) ^ m := h1
            _ = _ := by ring
        linarith
    have hprod := mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-a * x ^ 2)).le
    have hcomb : Real.exp ((a / 2) * x ^ 2) * Real.exp (-a * x ^ 2) =
        Real.exp (-(a / 2) * x ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    have htail : Real.exp (-a * x ^ 2) ≤ Real.exp (-(a / 2) * x ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x])
    calc |x| ^ m * Real.exp (-a * x ^ 2)
        ≤ ((m.factorial : ℝ) * (2 / a) ^ m * Real.exp ((a / 2) * x ^ 2) + 1) *
            Real.exp (-a * x ^ 2) := hprod
      _ = (m.factorial : ℝ) * (2 / a) ^ m * Real.exp (-(a / 2) * x ^ 2) +
            Real.exp (-a * x ^ 2) := by rw [add_mul, mul_assoc, hcomb, one_mul]
      _ ≤ (m.factorial : ℝ) * (2 / a) ^ m * Real.exp (-(a / 2) * x ^ 2) +
            Real.exp (-(a / 2) * x ^ 2) := by linarith
      _ = C * Real.exp (-(a / 2) * x ^ 2) := by simp only [C]; ring
  exact Integrable.mono' ((integrable_exp_neg_mul_sq ha2).const_mul C)
    (by fun_prop : Continuous _).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hle x)

/-- Exact complex Gaussian saddle-point integral for the bulk Hermite asymptotics. -/
theorem integral_gaussian_complex_bulk {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    ∫ u : ℝ, Complex.exp (-(((Real.sin θ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((θ - Real.pi / 2 : ℝ) : ℂ))) * (u : ℂ) ^ 2) =
      ((Real.sqrt (Real.pi / Real.sin θ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((Real.pi / 4 - θ / 2 : ℝ) : ℂ))) := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  set α : ℝ := θ - Real.pi / 2
  set b : ℂ := ((Real.sin θ : ℝ) : ℂ) * Complex.exp (Complex.I * (α : ℂ))
  have hb_re : b.re = Real.sin θ ^ 2 := by
    simp only [b, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      mul_comm Complex.I (α : ℂ), Complex.exp_ofReal_mul_I_re]
    have hcos_α : Real.cos α = Real.sin θ := by
      simp only [α]
      rw [show θ - Real.pi / 2 = -(Real.pi / 2 - θ) by ring, Real.cos_neg,
        Real.cos_pi_div_two_sub]
    rw [hcos_α, sq]
  have hbre : 0 < b.re := by rw [hb_re]; positivity
  rw [integral_gaussian_complex hbre]
  set r : ℝ := Real.sqrt (Real.pi / Real.sin θ)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos Real.pi_pos hsin)
  set w : ℂ := (r : ℂ) * Complex.exp (Complex.I * (((Real.pi / 4 - θ / 2 : ℝ) : ℂ)))
  have hw_sq : w ^ 2 = (Real.pi : ℂ) / b := by
    have hsinC : ((Real.sin θ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin.ne'
    have hexp_ne : Complex.exp (Complex.I * (α : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hr2 : ((r : ℂ) ^ 2) = (Real.pi : ℂ) / ((Real.sin θ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (div_nonneg Real.pi_pos.le hsin.le),
        Complex.ofReal_div]
    rw [show w ^ 2 = (r : ℂ) ^ 2 * Complex.exp (-(Complex.I * (α : ℂ))) by
      simp only [w, mul_pow, ← Complex.exp_nat_mul]; congr 2; simp only [α]; push_cast; ring]
    rw [hr2, Complex.exp_neg]
    simp only [b]; field_simp [hsinC, hexp_ne]
  have hw_re : 0 < w.re := by
    have hre : w.re = r * Real.cos (Real.pi / 4 - θ / 2) := by
      have heq : Complex.I * ((Real.pi / 4 - θ / 2 : ℝ) : ℂ) =
          (((Real.pi / 4 - θ / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      simp only [w, heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
    rw [hre]
    have hcos : 0 < Real.cos (Real.pi / 4 - θ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    exact mul_pos hr_pos hcos
  have hsq : (((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ)) ^ 2 = w ^ 2 := by
    rw [← Complex.cpow_nat_mul, show (2 : ℕ) * (1 / 2 : ℂ) = 1 by norm_num, Complex.cpow_one, hw_sq]
  have hre_lhs : 0 < (((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ)).re := by
    have hdiv_re : 0 < ((Real.pi : ℂ) / b).re := by
      rw [Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
      exact div_pos (mul_pos Real.pi_pos hbre) (Complex.normSq_pos.mpr (by
        intro h0; rw [h0, Complex.zero_re] at hbre; exact lt_irrefl 0 hbre))
    have hne : (Real.pi : ℂ) / b ≠ 0 := by
      intro h0; rw [h0, Complex.zero_re] at hdiv_re; exact lt_irrefl 0 hdiv_re
    have harg_half : |((Real.pi : ℂ) / b).arg / 2| < Real.pi / 2 := by
      have harg_ne_pi : ((Real.pi : ℂ) / b).arg ≠ Real.pi := by
        intro hpi
        have := Complex.arg_eq_pi_iff.mp hpi
        linarith [this.1]
      have harg_lt : |((Real.pi : ℂ) / b).arg| < Real.pi :=
        abs_lt.mpr ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) harg_ne_pi⟩
      rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      linarith
    rw [Complex.cpow_def_of_ne_zero hne, Complex.exp_re]
    have hmul_im : (Complex.log ((Real.pi : ℂ) / b) * (1 / 2 : ℂ)).im =
        ((Real.pi : ℂ) / b).arg / 2 := by
      simp [Complex.log_im]; ring
    rw [hmul_im]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp harg_half))
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · exfalso
    have hre_neg := congrArg Complex.re h
    rw [Complex.neg_re] at hre_neg
    linarith

/-- Quartic remainder bound for `log (1 + z) - (z - z^2 / 2 + z^3 / 3)` on `‖z‖ ≤ 1 / 2`. -/
theorem norm_log_one_add_sub_cubic_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.log (1 + z) - (z - z ^ 2 / 2 + z ^ 3 / 3)‖ ≤ ‖z‖ ^ 4 / 2 := by
  have hz1 : ‖z‖ < 1 := by linarith
  have h := Complex.norm_log_sub_logTaylor_le 3 hz1
  have hT : Complex.logTaylor 4 z = z - z ^ 2 / 2 + z ^ 3 / 3 := by
    simp only [Complex.logTaylor_succ, Complex.logTaylor_zero, Pi.add_apply]
    push_cast; ring
  have h4 : (3 : ℕ) + 1 = 4 := rfl
  have h4r : ((3 : ℕ) : ℝ) + 1 = 4 := by norm_num
  rw [h4, hT, h4r] at h
  have hinv : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  calc ‖Complex.log (1 + z) - (z - z ^ 2 / 2 + z ^ 3 / 3)‖
      ≤ ‖z‖ ^ 4 * (1 - ‖z‖)⁻¹ / 4 := h
    _ ≤ ‖z‖ ^ 4 * 2 / 4 := by gcongr
    _ = ‖z‖ ^ 4 / 2 := by ring

/-- Quadratic remainder bound for `(1 + z)^(-k) - (1 - k z)` on `‖z‖ ≤ 1 / 2`. -/
theorem norm_inv_pow_sub_one_sub_linear_le (k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖(1 + z)⁻¹ ^ k - (1 - (k : ℂ) * z)‖ ≤ (2 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) ^ 2 * ‖z‖ ^ 2 := by
  have h1z_ne : 1 + z ≠ 0 := by
    intro h0
    have : (1 : ℝ) = ‖z‖ := by
      calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
        _ = ‖-z‖ := by rw [show (1 : ℂ) = -z by linear_combination h0]
        _ = ‖z‖ := norm_neg z
    linarith
  have hinv_norm : ‖(1 + z)⁻¹‖ ≤ 2 := by
    have h1 := Complex.norm_one_add_mul_inv_le (t := 1) (by simp) (by linarith : ‖z‖ < 1)
    rw [Complex.ofReal_one, one_mul] at h1
    have h2 : (1 - ‖z‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    exact h1.trans h2
  induction k with
  | zero => simp
  | succ m ih =>
    have hstep : (1 + z)⁻¹ ^ (m + 1) - (1 - ((m + 1 : ℕ) : ℂ) * z) =
        ((1 + z)⁻¹ ^ m - (1 - (m : ℂ) * z)) * (1 + z)⁻¹ +
          ((1 + z)⁻¹ - (1 - z)) + (m : ℂ) * z ^ 2 * (1 + z)⁻¹ := by
      push_cast; rw [pow_succ]
      field_simp [h1z_ne]; ring
    have hbase : ‖(1 + z)⁻¹ - (1 - z)‖ ≤ 2 * ‖z‖ ^ 2 := by
      have heq : (1 + z)⁻¹ - (1 - z) = z ^ 2 * (1 + z)⁻¹ := by field_simp [h1z_ne]; ring
      rw [heq, norm_mul, norm_pow]
      calc ‖z‖ ^ 2 * ‖(1 + z)⁻¹‖ ≤ ‖z‖ ^ 2 * 2 := by gcongr
        _ = 2 * ‖z‖ ^ 2 := by ring
    rw [hstep]
    calc ‖((1 + z)⁻¹ ^ m - (1 - (m : ℂ) * z)) * (1 + z)⁻¹ +
            ((1 + z)⁻¹ - (1 - z)) + (m : ℂ) * z ^ 2 * (1 + z)⁻¹‖
        ≤ ‖((1 + z)⁻¹ ^ m - (1 - (m : ℂ) * z)) * (1 + z)⁻¹‖ +
            ‖(1 + z)⁻¹ - (1 - z)‖ + ‖(m : ℂ) * z ^ 2 * (1 + z)⁻¹‖ := by
          refine (norm_add_le _ _).trans ?_; gcongr; exact norm_add_le _ _
      _ = ‖(1 + z)⁻¹ ^ m - (1 - (m : ℂ) * z)‖ * ‖(1 + z)⁻¹‖ +
            ‖(1 + z)⁻¹ - (1 - z)‖ + (m : ℝ) * ‖z‖ ^ 2 * ‖(1 + z)⁻¹‖ := by
          rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
      _ ≤ ((2 : ℝ) ^ (m + 1) * ((m : ℝ) + 1) ^ 2 * ‖z‖ ^ 2) * 2 +
            2 * ‖z‖ ^ 2 + (m : ℝ) * ‖z‖ ^ 2 * 2 := by gcongr
      _ ≤ (2 : ℝ) ^ (m + 1 + 1) * (((m + 1 : ℕ) : ℝ) + 1) ^ 2 * ‖z‖ ^ 2 := by
          push_cast; rw [pow_succ (2 : ℝ) (m + 1)]
          have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
          have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by rw [pow_succ]; linarith
          have hcoef : (2 : ℝ) ^ (m + 1) * ((m : ℝ) + 1) ^ 2 * 2 + 2 + (m : ℝ) * 2 ≤
              (2 : ℝ) ^ (m + 1) * 2 * ((m : ℝ) + 1 + 1) ^ 2 := by nlinarith
          have hmul := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖z‖)
          linarith

/-! ### Bulk contour shift and saddle-point integral representation -/

/-- Contour-shifted bulk Hermite saddle-point integrand for `ψ_{N - k}(√(2 N) cos θ)`. -/
def bulkIntegrand (N k : ℕ) (θ u : ℝ) : ℂ :=
  (((Real.cos θ : ℝ) : ℂ) - Complex.I * (u : ℂ)) ^ (N - k) *
    Complex.exp (((N : ℝ) : ℂ) * (-(u : ℂ) ^ 2 / 2 + ((Real.sin θ ^ 2 / 2 : ℝ) : ℂ) +
      Complex.I * ((Real.cos θ : ℝ) : ℂ) * (u : ℂ)))

/-- Definitional expansion of `bulkIntegrand`. -/
theorem bulkIntegrand_def (N k : ℕ) (θ u : ℝ) :
    bulkIntegrand N k θ u =
      (((Real.cos θ : ℝ) : ℂ) - Complex.I * (u : ℂ)) ^ (N - k) *
        Complex.exp (((N : ℝ) : ℂ) * (-(u : ℂ) ^ 2 / 2 + ((Real.sin θ ^ 2 / 2 : ℝ) : ℂ) +
          Complex.I * ((Real.cos θ : ℝ) : ℂ) * (u : ℂ))) := by rfl

/-- Conjugate reflection symmetry `bulkIntegrand N k θ (-u) = conj (bulkIntegrand N k θ u)`. -/
theorem bulkIntegrand_neg (N k : ℕ) (θ u : ℝ) :
    bulkIntegrand N k θ (-u) = starRingEnd ℂ (bulkIntegrand N k θ u) := by
  simp only [bulkIntegrand, Complex.ofReal_neg, mul_neg, sub_neg_eq_add, neg_sq, map_mul,
    map_pow, ← Complex.exp_conj]
  congr 2
  · simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  · congr 1
    · simp
    · simp only [map_add, map_mul, map_div₀, map_neg, map_pow, Complex.conj_ofReal,
        Complex.conj_I, map_ofNat]
      ring

private lemma norm_cos_sub_I_mul_eq (θ u : ℝ) :
    ‖((Real.cos θ : ℝ) : ℂ) - Complex.I * (u : ℂ)‖ = Real.sqrt (Real.cos θ ^ 2 + u ^ 2) := by
  have h : ((Real.cos θ : ℝ) : ℂ) - Complex.I * (u : ℂ) = ⟨Real.cos θ, -u⟩ := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, mul_zero, sub_zero]
    · simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul, zero_add, zero_sub]
  rw [h, Complex.norm_def, Complex.normSq_mk]; congr 1; ring

/-- Modulus formula for `bulkIntegrand N k θ u`. -/
theorem norm_bulkIntegrand_eq (N k : ℕ) (θ u : ℝ) :
    ‖bulkIntegrand N k θ u‖ =
      Real.sqrt (Real.cos θ ^ 2 + u ^ 2) ^ (N - k) *
        Real.exp ((N : ℝ) * (-u ^ 2 / 2 + Real.sin θ ^ 2 / 2)) := by
  simp only [bulkIntegrand, norm_mul, norm_pow, norm_cos_sub_I_mul_eq, Complex.norm_exp]
  congr 2
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.add_re, Complex.div_ofNat, Complex.neg_re, ← Complex.ofReal_pow, Complex.I_re,
    Complex.I_im, mul_zero, add_zero]

/-- Integrability of `bulkIntegrand N k θ` on `ℝ` for `N ≥ 1`. -/
theorem integrable_bulkIntegrand {N k : ℕ} (hN : 1 ≤ N) (θ : ℝ) :
    Integrable (bulkIntegrand N k θ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hcont : Continuous (bulkIntegrand N k θ) := by unfold bulkIntegrand; fun_prop
  set C0 : ℝ := (2 : ℝ) ^ (N - k) * Real.exp ((N : ℝ) * (Real.sin θ ^ 2 / 2))
  have hdom : Integrable (fun u : ℝ ↦ C0 * (1 + |u| ^ (N - k)) *
      Real.exp (-((N : ℝ) / 2) * u ^ 2)) := by
    have h1 := integrable_exp_neg_mul_sq (half_pos hNpos)
    have h2 := integrable_abs_pow_exp_neg_sq (N - k) (half_pos hNpos)
    refine ((h1.add h2).const_mul C0).congr (ae_of_all _ fun u ↦ ?_)
    simp only [Pi.add_apply]; ring
  refine Integrable.mono' hdom hcont.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  rw [norm_bulkIntegrand_eq]
  have hsq_le : Real.sqrt (Real.cos θ ^ 2 + u ^ 2) ≤ 1 + |u| := by
    have hcos : Real.cos θ ^ 2 ≤ 1 := Real.cos_sq_le_one θ
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [sq_abs u, abs_nonneg u]
  have hpow_le : Real.sqrt (Real.cos θ ^ 2 + u ^ 2) ^ (N - k) ≤
      (2 : ℝ) ^ (N - k) * (1 + |u| ^ (N - k)) := by
    calc Real.sqrt (Real.cos θ ^ 2 + u ^ 2) ^ (N - k)
        ≤ (1 + |u|) ^ (N - k) := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq_le _
      _ ≤ (2 * max 1 |u|) ^ (N - k) := by
          refine pow_le_pow_left₀ (by positivity) ?_ _
          linarith [le_max_left 1 |u|, le_max_right 1 |u|]
      _ = (2 : ℝ) ^ (N - k) * (max 1 |u|) ^ (N - k) := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ (N - k) * (1 + |u| ^ (N - k)) := by
          gcongr
          rcases le_total 1 |u| with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (abs_nonneg u) (N - k)]
  calc Real.sqrt (Real.cos θ ^ 2 + u ^ 2) ^ (N - k) *
          Real.exp ((N : ℝ) * (-u ^ 2 / 2 + Real.sin θ ^ 2 / 2))
      ≤ ((2 : ℝ) ^ (N - k) * (1 + |u| ^ (N - k))) *
          (Real.exp ((N : ℝ) * (Real.sin θ ^ 2 / 2)) * Real.exp (-((N : ℝ) / 2) * u ^ 2)) := by
        rw [← Real.exp_add, show (N : ℝ) * (Real.sin θ ^ 2 / 2) + -((N : ℝ) / 2) * u ^ 2 =
          (N : ℝ) * (-u ^ 2 / 2 + Real.sin θ ^ 2 / 2) by ring]
        exact mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
    _ = C0 * (1 + |u| ^ (N - k)) * Real.exp (-((N : ℝ) / 2) * u ^ 2) := by
        simp only [C0]; ring

/-- Exact contour-shifted integral representation for `ψ_{N - k}(√(2 N) cos θ)`. -/
theorem hermiteFunction_bulk_shifted_eq {N k : ℕ} (hN1 : 1 ≤ N) (hk : k ≤ N)
    (θ : ℝ) :
    TauCeti.hermiteFunction (N - k) (Real.sqrt (2 * (N : ℝ)) * Real.cos θ) =
      (N : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ (-(3 : ℝ) / 4) * Real.pi ^ (-(3 : ℝ) / 4) *
        (Stirling.stirlingSeq N) ^ (-(1 : ℝ) / 2) *
        (∏ j ∈ Finset.range k, Real.sqrt (1 - (j : ℝ) / (N : ℝ))) *
        2 * (∫ u in Set.Ioi (0 : ℝ), bulkIntegrand N k θ u).re := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsqrtN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  set x : ℝ := Real.sqrt (2 * (N : ℝ)) * Real.cos θ
  set y : ℝ := x * Real.sqrt 2
  set c : ℝ := Real.sqrt (N : ℝ) * Real.cos θ
  have hy : y = 2 * c := by
    simp only [y, x, c, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    linear_combination Real.sqrt (N : ℝ) * Real.cos θ * h2
  have hx2 : x ^ 2 / 2 = (N : ℝ) * Real.cos θ ^ 2 := by
    simp only [x, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ))]; ring
  have hfac_prod : (N.factorial : ℝ) =
      ((N - k).factorial : ℝ) * (N : ℝ) ^ k *
        (∏ j ∈ Finset.range k, (1 - (j : ℝ) / (N : ℝ))) := by
    have hrec : ∀ m : ℕ, m ≤ N → (N.factorial : ℝ) =
        ((N - m).factorial : ℝ) * (N : ℝ) ^ m *
          (∏ j ∈ Finset.range m, (1 - (j : ℝ) / (N : ℝ))) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [ih (by omega), Finset.prod_range_succ, pow_succ]
        have hstep : ((N - m).factorial : ℝ) =
            ((N - (m + 1)).factorial : ℝ) * ((N : ℝ) - (m : ℝ)) := by
          have heq : N - m = (N - (m + 1)) + 1 := by omega
          rw [heq, Nat.factorial_succ]
          push_cast
          have hcast : ((N - (m + 1) : ℕ) : ℝ) + 1 = (N : ℝ) - (m : ℝ) := by
            rw [Nat.cast_sub hm, Nat.cast_add, Nat.cast_one]; ring
          rw [hcast]; ring
        have h1 : (N : ℝ) * (1 - (m : ℝ) / (N : ℝ)) = (N : ℝ) - (m : ℝ) := by
          field_simp [hNpos.ne']
        rw [hstep]
        linear_combination
          (((N - (m + 1)).factorial : ℝ) * (N : ℝ) ^ m *
            (∏ j ∈ Finset.range m, (1 - (j : ℝ) / (N : ℝ)))) * (-h1)
    exact hrec k hk
  have hsqrt_prod : Real.sqrt (∏ j ∈ Finset.range k, (1 - (j : ℝ) / (N : ℝ))) =
      ∏ j ∈ Finset.range k, Real.sqrt (1 - (j : ℝ) / (N : ℝ)) := by
    have hrec : ∀ m : ℕ, m ≤ N →
        Real.sqrt (∏ j ∈ Finset.range m, (1 - (j : ℝ) / (N : ℝ))) =
          ∏ j ∈ Finset.range m, Real.sqrt (1 - (j : ℝ) / (N : ℝ)) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ, Real.sqrt_mul ?_, ih (by omega)]
        refine Finset.prod_nonneg fun j hj ↦ ?_
        have hj_lt : j < N := lt_of_lt_of_le (Finset.mem_range.mp hj) (by omega)
        have : (j : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hj_lt.le)
        linarith
    exact hrec k hk
  have hst_pos : 0 < Stirling.stirlingSeq N := by
    cases N with | zero => omega | succ m => exact Stirling.stirlingSeq'_pos m
  have hst_fac : (N.factorial : ℝ) =
      Stirling.stirlingSeq N * Real.sqrt (2 * (N : ℝ)) * (N : ℝ) ^ N * Real.exp (-(N : ℝ)) := by
    rw [Stirling.stirlingSeq]
    have hexpN : (Real.exp 1) ^ N = Real.exp (N : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    rw [div_pow, hexpN, Real.exp_neg]
    field_simp [(by positivity : Real.sqrt (2 * (N : ℝ)) ≠ 0), (Real.exp_pos (N : ℝ)).ne']
  have hshift := hermite_fourier_integral_shift (N - k) y c
  let f : ℝ → ℂ := fun s ↦ (-Complex.I * ((s : ℂ) + Complex.I * (c : ℂ))) ^ (N - k) *
    Complex.exp (-(((s : ℂ) + Complex.I * (c : ℂ)) ^ 2 / 2) +
      Complex.I * (y : ℂ) * ((s : ℂ) + Complex.I * (c : ℂ)))
  have hcov := Measure.integral_comp_mul_right f (Real.sqrt (N : ℝ))
  rw [abs_of_pos (inv_pos.mpr hsqrtN), Complex.real_smul] at hcov
  have hpt : ∀ u : ℝ, f (u * Real.sqrt (N : ℝ)) =
      (((Real.sqrt (N : ℝ)) ^ (N - k) *
        Real.exp (-((N : ℝ) * (3 * Real.cos θ ^ 2 / 2 + Real.sin θ ^ 2 / 2))) : ℝ) : ℂ) *
        bulkIntegrand N k θ u := fun u ↦ by
    set cs : ℂ := ((Real.cos θ : ℝ) : ℂ)
    set sn : ℂ := ((Real.sin θ : ℝ) : ℂ)
    set rN : ℂ := ((Real.sqrt (N : ℝ) : ℝ) : ℂ)
    have hsqN : rN ^ 2 = (N : ℂ) := by
      simp only [rN]; rw [← Complex.ofReal_pow, Real.sq_sqrt hNpos.le, Complex.ofReal_natCast]
    have h1 : -Complex.I * (((u * Real.sqrt (N : ℝ) : ℝ) : ℂ) + Complex.I * (c : ℂ)) =
        rN * (cs - Complex.I * (u : ℂ)) := by
      have hcC : (c : ℂ) = rN * cs := by simp only [c, rN, cs, Complex.ofReal_mul]
      rw [Complex.ofReal_mul, hcC]
      linear_combination -(rN * cs) * Complex.I_sq
    have h2 : -((((u * Real.sqrt (N : ℝ) : ℝ) : ℂ) + Complex.I * (c : ℂ)) ^ 2 / 2) +
        Complex.I * (y : ℂ) * (((u * Real.sqrt (N : ℝ) : ℝ) : ℂ) + Complex.I * (c : ℂ)) =
        (((-((N : ℝ) * (3 * Real.cos θ ^ 2 / 2 + Real.sin θ ^ 2 / 2))) : ℝ) : ℂ) +
          ((N : ℝ) : ℂ) * (-(u : ℂ) ^ 2 / 2 + ((Real.sin θ ^ 2 / 2 : ℝ) : ℂ) +
            Complex.I * cs * (u : ℂ)) := by
      have hcC : (c : ℂ) = rN * cs := by simp only [c, rN, cs, Complex.ofReal_mul]
      have hyC : (y : ℂ) = 2 * rN * cs := by
        rw [hy]; simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, hcC]; ring
      have hrNC : (((u * Real.sqrt (N : ℝ) : ℝ) : ℂ)) = (u : ℂ) * rN := by
        simp only [rN, Complex.ofReal_mul]
      have hrhs_cast : (((-((N : ℝ) * (3 * Real.cos θ ^ 2 / 2 + Real.sin θ ^ 2 / 2))) : ℝ) : ℂ) =
          -(N : ℂ) * (3 * cs ^ 2 / 2 + sn ^ 2 / 2) := by
        simp only [cs, sn, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_natCast,
          Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_pow]
        ring
      have hsnC : (((Real.sin θ ^ 2 / 2 : ℝ) : ℂ)) = sn ^ 2 / 2 := by
        simp only [sn, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_pow]
      rw [hrNC, hcC, hyC, hrhs_cast, hsnC, Complex.ofReal_natCast]
      linear_combination
        (3 / 2 * cs ^ 2 * rN ^ 2) * Complex.I_sq +
        (-(u : ℂ) ^ 2 / 2 - 3 / 2 * cs ^ 2 + Complex.I * (u : ℂ) * cs) * hsqN
    dsimp only [f, bulkIntegrand]
    rw [h1, h2, mul_pow, Complex.exp_add, ← Complex.ofReal_exp]
    have hpow_cast : (((Real.sqrt (N : ℝ)) ^ (N - k) *
        Real.exp (-((N : ℝ) * (3 * Real.cos θ ^ 2 / 2 + Real.sin θ ^ 2 / 2))) : ℝ) : ℂ) =
        rN ^ (N - k) *
          (((Real.exp (-((N : ℝ) * (3 * Real.cos θ ^ 2 / 2 + Real.sin θ ^ 2 / 2))) : ℝ) : ℂ)) := by
      simp only [rN, Complex.ofReal_mul, Complex.ofReal_pow]
    rw [hpow_cast]
    simp only [cs]; ring
  have hint_full : (∫ s : ℝ, f s).re =
      Real.sqrt (N : ℝ) * (Real.sqrt (N : ℝ)) ^ (N - k) *
        Real.exp (-((N : ℝ) * (3 * Real.cos θ ^ 2 / 2 + Real.sin θ ^ 2 / 2))) *
        (2 * (∫ u in Set.Ioi (0 : ℝ), bulkIntegrand N k θ u).re) := by
    have hsplit : ∫ u : ℝ, bulkIntegrand N k θ u =
        (∫ u in Set.Ioi (0 : ℝ), bulkIntegrand N k θ u) +
          (∫ u in (Set.Ioi (0 : ℝ))ᶜ, bulkIntegrand N k θ u) :=
      (integral_add_compl measurableSet_Ioi (integrable_bulkIntegrand hN1 θ)).symm
    have hcompl_eq : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic (0 : ℝ) := Set.compl_Ioi
    have hneg_part : (∫ u in Set.Iic (0 : ℝ), bulkIntegrand N k θ u).re =
        (∫ u in Set.Ioi (0 : ℝ), bulkIntegrand N k θ u).re := by
      have hc := integral_comp_neg_Ioi (c := (0 : ℝ)) (bulkIntegrand N k θ)
      rw [neg_zero] at hc
      rw [← hc]
      simp_rw [bulkIntegrand_neg]
      have hconj : ∫ x in Set.Ioi (0 : ℝ), (starRingEnd ℂ) (bulkIntegrand N k θ x) =
          (starRingEnd ℂ) (∫ x in Set.Ioi (0 : ℝ), bulkIntegrand N k θ x) := integral_conj
      rw [hconj, Complex.conj_re]
    have hre_two : (∫ u : ℝ, bulkIntegrand N k θ u).re =
        2 * (∫ u in Set.Ioi (0 : ℝ), bulkIntegrand N k θ u).re := by
      rw [hsplit, hcompl_eq, Complex.add_re, hneg_part]; ring
    have hcov2 : ∫ s : ℝ, f s = ((Real.sqrt (N : ℝ) : ℝ) : ℂ) *
        ∫ u : ℝ, f (u * Real.sqrt (N : ℝ)) := by
      have hne : ((Real.sqrt (N : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrtN.ne'
      rw [Complex.ofReal_inv] at hcov
      rw [hcov]; field_simp [hne]
    rw [hcov2]
    simp_rw [hpt, integral_const_mul, ← mul_assoc]
    have hcast_mul : ((Real.sqrt (N : ℝ) : ℝ) : ℂ) *
        ((((Real.sqrt (N : ℝ)) ^ (N - k) *
          Real.exp (-((N : ℝ) * (3 * Real.cos θ ^ 2 / 2 + Real.sin θ ^ 2 / 2))) : ℝ) : ℂ)) =
        (((Real.sqrt (N : ℝ) * (Real.sqrt (N : ℝ)) ^ (N - k) *
          Real.exp (-((N : ℝ) * (3 * Real.cos θ ^ 2 / 2 + Real.sin θ ^ 2 / 2))) : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hcast_mul, Complex.re_ofReal_mul, hre_two]; ring
  change TauCeti.hermiteFunction (N - k) x = _
  rw [TauCeti.hermiteFunction_def, hermite_mul_exp_eq_fourier_re,
    show x * Real.sqrt 2 = y from rfl, hshift,
    show (∫ s : ℝ, (-Complex.I * ((s : ℂ) + Complex.I * (c : ℂ))) ^ (N - k) *
      Complex.exp (-(((s : ℂ) + Complex.I * (c : ℂ)) ^ 2 / 2) +
        Complex.I * (y : ℂ) * ((s : ℂ) + Complex.I * (c : ℂ)))) = ∫ s : ℝ, f s from rfl,
    hint_full, hx2]
  have h2pos : (0 : ℝ) < 2 := two_pos
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  set P : ℝ := ∏ j ∈ Finset.range k, (1 - (j : ℝ) / (N : ℝ))
  have hP_nonneg : 0 ≤ P := by
    refine Finset.prod_nonneg fun j hj ↦ ?_
    have hj_lt : j < N := lt_of_lt_of_le (Finset.mem_range.mp hj) hk
    have : (j : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hj_lt.le)
    linarith
  have hden_prod : Real.sqrt (((N - k).factorial : ℝ) * Real.sqrt Real.pi) *
      Real.sqrt (2 * Real.pi) * Real.sqrt P =
      (N : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ ((3 : ℝ) / 4) * Real.pi ^ ((3 : ℝ) / 4) *
        (Stirling.stirlingSeq N) ^ ((1 : ℝ) / 2) *
        (Real.sqrt (N : ℝ)) ^ (N - k) * Real.exp (-((N : ℝ) / 2)) := by
    have hcomb1 : Real.sqrt (((N - k).factorial : ℝ) * Real.sqrt Real.pi) * Real.sqrt P *
        (Real.sqrt (N : ℝ)) ^ k =
        Real.sqrt ((N.factorial : ℝ) * Real.sqrt Real.pi) := by
      have hpow_k : (Real.sqrt (N : ℝ)) ^ k = Real.sqrt ((N : ℝ) ^ k) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul hNpos.le, ← Real.rpow_mul hNpos.le, mul_comm]
      rw [hpow_k, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      congr 1; simp only [P] at hfac_prod ⊢; linear_combination -Real.sqrt Real.pi * hfac_prod
    have hcomb2 : Real.sqrt ((N.factorial : ℝ) * Real.sqrt Real.pi) * Real.sqrt (2 * Real.pi) =
        (N : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ ((3 : ℝ) / 4) * Real.pi ^ ((3 : ℝ) / 4) *
          (Stirling.stirlingSeq N) ^ ((1 : ℝ) / 2) *
          (Real.sqrt (N : ℝ)) ^ N * Real.exp (-((N : ℝ) / 2)) := by
      have hpow_N : Real.sqrt ((N : ℝ) ^ N) = (Real.sqrt (N : ℝ)) ^ N := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul hNpos.le, ← Real.rpow_mul hNpos.le, mul_comm]
      have hexp_sq : Real.exp (-(N : ℝ)) = (Real.exp (-((N : ℝ) / 2))) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hst_fac, hexp_sq,
        show Stirling.stirlingSeq N * Real.sqrt (2 * (N : ℝ)) * (N : ℝ) ^ N *
            (Real.exp (-((N : ℝ) / 2))) ^ 2 * Real.sqrt Real.pi =
            Stirling.stirlingSeq N * Real.sqrt (2 * (N : ℝ)) * Real.sqrt Real.pi *
              (N : ℝ) ^ N * (Real.exp (-((N : ℝ) / 2))) ^ 2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), hpow_N]
      have hs1 : Real.sqrt (Stirling.stirlingSeq N) = (Stirling.stirlingSeq N) ^ ((1 : ℝ) / 2) :=
        Real.sqrt_eq_rpow _
      have hs2 : Real.sqrt (Real.sqrt (2 * (N : ℝ))) =
          (2 : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [Real.sqrt_mul h2pos.le, Real.sqrt_mul (Real.sqrt_nonneg 2),
          Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          ← Real.rpow_mul h2pos.le, ← Real.rpow_mul hNpos.le]; norm_num
      have hs3 : Real.sqrt (Real.sqrt Real.pi) * Real.sqrt (2 * Real.pi) =
          (2 : ℝ) ^ ((1 : ℝ) / 2) * Real.pi ^ ((3 : ℝ) / 4) := by
        have hss : Real.sqrt (Real.sqrt Real.pi) = Real.pi ^ ((1 : ℝ) / 4) := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hpi_pos.le]; norm_num
        rw [hss, Real.sqrt_mul h2pos.le, Real.sqrt_eq_rpow 2, Real.sqrt_eq_rpow Real.pi]
        calc Real.pi ^ ((1 : ℝ) / 4) * ((2 : ℝ) ^ (1 / 2 : ℝ) * Real.pi ^ (1 / 2 : ℝ))
            = (2 : ℝ) ^ ((1 : ℝ) / 2) * (Real.pi ^ ((1 : ℝ) / 4) * Real.pi ^ ((1 : ℝ) / 2)) := by
              ring
          _ = (2 : ℝ) ^ ((1 : ℝ) / 2) * Real.pi ^ ((3 : ℝ) / 4) := by
              rw [← Real.rpow_add hpi_pos]; norm_num
      have h2comb : (2 : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ ((1 : ℝ) / 2) =
          (2 : ℝ) ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_add h2pos]; norm_num
      rw [hs1, hs2]
      calc (Stirling.stirlingSeq N) ^ ((1 : ℝ) / 2) *
              ((2 : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4)) *
              Real.sqrt (Real.sqrt Real.pi) * (Real.sqrt (N : ℝ)) ^ N *
              Real.exp (-((N : ℝ) / 2)) * Real.sqrt (2 * Real.pi)
          = (N : ℝ) ^ ((1 : ℝ) / 4) *
              ((2 : ℝ) ^ ((1 : ℝ) / 4) *
                (Real.sqrt (Real.sqrt Real.pi) * Real.sqrt (2 * Real.pi))) *
              (Stirling.stirlingSeq N) ^ ((1 : ℝ) / 2) *
              (Real.sqrt (N : ℝ)) ^ N * Real.exp (-((N : ℝ) / 2)) := by ring
        _ = _ := by rw [hs3, ← mul_assoc ((2 : ℝ) ^ ((1 : ℝ) / 4)), h2comb]; ring
    have hpow_split : (Real.sqrt (N : ℝ)) ^ N =
        (Real.sqrt (N : ℝ)) ^ (N - k) * (Real.sqrt (N : ℝ)) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk]
    have hmul_k : (Real.sqrt (((N - k).factorial : ℝ) * Real.sqrt Real.pi) *
        Real.sqrt (2 * Real.pi) * Real.sqrt P) * (Real.sqrt (N : ℝ)) ^ k =
        ((N : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ ((3 : ℝ) / 4) * Real.pi ^ ((3 : ℝ) / 4) *
          (Stirling.stirlingSeq N) ^ ((1 : ℝ) / 2) *
          (Real.sqrt (N : ℝ)) ^ (N - k) * Real.exp (-((N : ℝ) / 2))) *
          (Real.sqrt (N : ℝ)) ^ k := by
      calc (Real.sqrt (((N - k).factorial : ℝ) * Real.sqrt Real.pi) *
              Real.sqrt (2 * Real.pi) * Real.sqrt P) * (Real.sqrt (N : ℝ)) ^ k
          = (Real.sqrt (((N - k).factorial : ℝ) * Real.sqrt Real.pi) * Real.sqrt P *
              (Real.sqrt (N : ℝ)) ^ k) * Real.sqrt (2 * Real.pi) := by ring
        _ = _ := by rw [hcomb1, hcomb2, hpow_split]; ring
    exact mul_right_cancel₀ (pow_ne_zero k hsqrtN.ne') hmul_k
  have hexp_cancel : Real.exp ((N : ℝ) * Real.cos θ ^ 2) *
      Real.exp (-((N : ℝ) * (3 * Real.cos θ ^ 2 / 2 + Real.sin θ ^ 2 / 2))) =
      Real.exp (-((N : ℝ) / 2)) := by
    rw [← Real.exp_add]; congr 1
    have htrig := Real.cos_sq_add_sin_sq θ
    linear_combination -((N : ℝ) / 2) * htrig
  rw [← hsqrt_prod]
  have hden1_ne : Real.sqrt (((N - k).factorial : ℝ) * Real.sqrt Real.pi) ≠ 0 :=
    TauCeti.sqrt_factorial_mul_sqrt_pi_ne_zero (N - k)
  have hden2_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  rw [div_eq_iff hden1_ne]
  apply mul_right_cancel₀ hden2_ne
  have hmul2 : (1 / Real.sqrt (2 * Real.pi) * Real.exp ((N : ℝ) * Real.cos θ ^ 2) *
      (Real.sqrt (N : ℝ) * (Real.sqrt (N : ℝ)) ^ (N - k) *
        Real.exp (-((N : ℝ) * (3 * Real.cos θ ^ 2 / 2 + Real.sin θ ^ 2 / 2))) *
        (2 * (∫ u in Set.Ioi (0 : ℝ), bulkIntegrand N k θ u).re))) * Real.sqrt (2 * Real.pi) =
      Real.sqrt (N : ℝ) * (Real.sqrt (N : ℝ)) ^ (N - k) * Real.exp (-((N : ℝ) / 2)) *
        (2 * (∫ u in Set.Ioi (0 : ℝ), bulkIntegrand N k θ u).re) := by
    calc _ = (1 / Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) *
            (Real.exp ((N : ℝ) * Real.cos θ ^ 2) *
              Real.exp (-((N : ℝ) * (3 * Real.cos θ ^ 2 / 2 + Real.sin θ ^ 2 / 2)))) *
            Real.sqrt (N : ℝ) * (Real.sqrt (N : ℝ)) ^ (N - k) *
            (2 * (∫ u in Set.Ioi (0 : ℝ), bulkIntegrand N k θ u).re) := by ring
      _ = _ := by rw [one_div_mul_cancel hden2_ne, one_mul, hexp_cancel]; ring
  rw [hmul2]
  have hn1 : (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) = Real.sqrt (N : ℝ) := by
    rw [← Real.rpow_add hNpos, Real.sqrt_eq_rpow]; norm_num
  have hn2 : (2 : ℝ) ^ (-(3 : ℝ) / 4) * (2 : ℝ) ^ ((3 : ℝ) / 4) = 1 := by
    rw [← Real.rpow_add h2pos]; norm_num
  have hn3 : Real.pi ^ (-(3 : ℝ) / 4) * Real.pi ^ ((3 : ℝ) / 4) = 1 := by
    rw [← Real.rpow_add hpi_pos]; norm_num
  have hn4 : (Stirling.stirlingSeq N) ^ (-(1 : ℝ) / 2) *
      (Stirling.stirlingSeq N) ^ ((1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hst_pos]; norm_num
  have hprod_id : ((N : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ (-(3 : ℝ) / 4) * Real.pi ^ (-(3 : ℝ) / 4) *
      (Stirling.stirlingSeq N) ^ (-(1 : ℝ) / 2)) *
      ((N : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ ((3 : ℝ) / 4) * Real.pi ^ ((3 : ℝ) / 4) *
        (Stirling.stirlingSeq N) ^ ((1 : ℝ) / 2)) = Real.sqrt (N : ℝ) := by
    calc _ = ((N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4)) *
            ((2 : ℝ) ^ (-(3 : ℝ) / 4) * (2 : ℝ) ^ ((3 : ℝ) / 4)) *
            (Real.pi ^ (-(3 : ℝ) / 4) * Real.pi ^ ((3 : ℝ) / 4)) *
            ((Stirling.stirlingSeq N) ^ (-(1 : ℝ) / 2) *
              (Stirling.stirlingSeq N) ^ ((1 : ℝ) / 2)) := by ring
      _ = Real.sqrt (N : ℝ) := by rw [hn1, hn2, hn3, hn4]; ring
  calc Real.sqrt (N : ℝ) * (Real.sqrt (N : ℝ)) ^ (N - k) * Real.exp (-((N : ℝ) / 2)) *
          (2 * (∫ u in Set.Ioi (0 : ℝ), bulkIntegrand N k θ u).re)
      = ((N : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ (-(3 : ℝ) / 4) * Real.pi ^ (-(3 : ℝ) / 4) *
          (Stirling.stirlingSeq N) ^ (-(1 : ℝ) / 2) *
          ((N : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ ((3 : ℝ) / 4) * Real.pi ^ ((3 : ℝ) / 4) *
            (Stirling.stirlingSeq N) ^ ((1 : ℝ) / 2) *
            (Real.sqrt (N : ℝ)) ^ (N - k) * Real.exp (-((N : ℝ) / 2)))) *
          (2 * (∫ u in Set.Ioi (0 : ℝ), bulkIntegrand N k θ u).re) := by
        rw [← hprod_id]; ring
    _ = ((N : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ (-(3 : ℝ) / 4) * Real.pi ^ (-(3 : ℝ) / 4) *
          (Stirling.stirlingSeq N) ^ (-(1 : ℝ) / 2) *
          (Real.sqrt (((N - k).factorial : ℝ) * Real.sqrt Real.pi) *
            Real.sqrt (2 * Real.pi) * Real.sqrt P)) *
          (2 * (∫ u in Set.Ioi (0 : ℝ), bulkIntegrand N k θ u).re) := by rw [hden_prod]
    _ = (N : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ (-(3 : ℝ) / 4) * Real.pi ^ (-(3 : ℝ) / 4) *
          (Stirling.stirlingSeq N) ^ (-(1 : ℝ) / 2) * Real.sqrt P * 2 *
          (∫ u in Set.Ioi (0 : ℝ), bulkIntegrand N k θ u).re *
          Real.sqrt (((N - k).factorial : ℝ) * Real.sqrt Real.pi) * Real.sqrt (2 * Real.pi) := by
        ring

private lemma sqrt_cos_sq_add_sq_mul_exp_le {θ u : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi)
    (hu_pos : 0 ≤ u) :
    Real.sqrt (Real.cos θ ^ 2 + u ^ 2) * Real.exp ((Real.sin θ ^ 2 - u ^ 2) / 2) ≤
      Real.exp (if u ≤ 2 then -((u ^ 2 - Real.sin θ ^ 2) ^ 2 / 20)
        else -(1 / 20 : ℝ) - (u ^ 2 - 4) / 4) := by
  rcases eq_or_lt_of_le (by positivity : 0 ≤ Real.cos θ ^ 2 + u ^ 2) with hzero | hpos1t
  · rw [← hzero, Real.sqrt_zero, zero_mul]; exact (Real.exp_pos _).le
  · rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos1t, mul_comm (Real.log _), ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
    have hsin_le : Real.sin θ ≤ 1 := Real.sin_le_one θ
    have htrig : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
      linear_combination Real.cos_sq_add_sin_sq θ
    set t : ℝ := u ^ 2 - Real.sin θ ^ 2
    have h1t : Real.cos θ ^ 2 + u ^ 2 = 1 + t := by simp only [t]; linarith [htrig]
    have ht_gt : -1 < t := by linarith
    split_ifs with hu2
    · rw [h1t, show (Real.sin θ ^ 2 - u ^ 2) / 2 = -(t / 2) by simp only [t]; ring]
      rcases le_total t 0 with ht0 | ht0
      · set s : ℝ := -t
        have hs0 : 0 ≤ s := by simp only [s]; linarith
        have hs1 : s < 1 := by simp only [s]; linarith
        have hf : ∀ y ∈ Set.Icc (0 : ℝ) s,
            HasDerivAt (fun w : ℝ ↦ -w - w ^ 2 / 2 - Real.log (1 - w))
              (y ^ 2 / (1 - y)) y := fun y hy ↦ by
          have hy1 : 0 < 1 - y := by linarith [hy.2]
          have hd_log : HasDerivAt (fun w : ℝ ↦ Real.log (1 - w)) (-1 / (1 - y)) y := by
            have hsub : HasDerivAt (fun w : ℝ ↦ 1 - w) (-1) y := by
              simpa using (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id' y)
            simpa [div_eq_mul_inv] using hsub.log hy1.ne'
          have hd_poly : HasDerivAt (fun w : ℝ ↦ -w - w ^ 2 / 2) (-1 - y) y := by
            convert (hasDerivAt_id' y).neg.fun_sub ((hasDerivAt_pow 2 y).div_const 2) using 1
            ring
          convert hd_poly.fun_sub hd_log using 1; field_simp [hy1.ne']; ring
        have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
          (fun y hy ↦ (hf y hy).continuousAt.continuousWithinAt)
          (fun y hy ↦ (hf y (interior_subset hy)).differentiableAt.differentiableWithinAt)
          (fun y hy ↦ by
            rw [(hf y (interior_subset hy)).deriv]
            exact div_nonneg (sq_nonneg y) (by linarith [(interior_subset hy).2]))
          (by simp [hs0]) (by simp [hs0]) hs0
        simp only [neg_zero, zero_pow two_ne_zero, zero_div, sub_zero, Real.log_one] at hmono
        have hquad : Real.log (1 + t) ≤ t - t ^ 2 / 2 := by
          rw [show 1 - s = 1 + t by simp only [s]; ring,
            show -s - s ^ 2 / 2 = t - t ^ 2 / 2 by simp only [s]; ring] at hmono
          linarith
        nlinarith [sq_nonneg t]
      · have ht4 : t ≤ 4 := by simp only [t]; nlinarith
        have hf : ∀ y ∈ Set.Icc (0 : ℝ) t,
            HasDerivAt (fun w : ℝ ↦ w - w ^ 2 / 10 - Real.log (1 + w))
              (y * (4 - y) / (5 * (1 + y))) y := fun y hy ↦ by
          have hy1 : 0 < 1 + y := by linarith [hy.1]
          have hd_log : HasDerivAt (fun w : ℝ ↦ Real.log (1 + w)) (1 / (1 + y)) y := by
            simpa using ((hasDerivAt_id' y).const_add (1 : ℝ)).log hy1.ne'
          have hd_poly : HasDerivAt (fun w : ℝ ↦ w - w ^ 2 / 10) (1 - y / 5) y := by
            convert (hasDerivAt_id' y).fun_sub ((hasDerivAt_pow 2 y).div_const 10) using 1
            ring
          convert hd_poly.fun_sub hd_log using 1; field_simp [hy1.ne']; ring
        have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
          (fun y hy ↦ (hf y hy).continuousAt.continuousWithinAt)
          (fun y hy ↦ (hf y (interior_subset hy)).differentiableAt.differentiableWithinAt)
          (fun y hy ↦ by
            rw [(hf y (interior_subset hy)).deriv]
            have hy_in := interior_subset hy
            exact div_nonneg (mul_nonneg hy_in.1 (by linarith [hy_in.2])) (by linarith [hy_in.1]))
          (by simp [ht0]) (by simp [ht0]) ht0
        simp only [zero_pow two_ne_zero, zero_div, sub_zero, add_zero, Real.log_one] at hmono
        linarith
    · push Not at hu2
      rw [h1t, show (Real.sin θ ^ 2 - u ^ 2) / 2 = -(t / 2) by simp only [t]; ring]
      have ht3 : 3 ≤ t := by simp only [t]; nlinarith
      have hlog_half : Real.log (1 + t) ≤ t / 2 := by
        have hf : ∀ y ∈ Set.Icc (3 : ℝ) t,
            HasDerivAt (fun w : ℝ ↦ w / 2 - Real.log (1 + w))
              ((y - 1) / (2 * (1 + y))) y := fun y hy ↦ by
          have hy1 : 0 < 1 + y := by linarith [hy.1]
          have hd_log : HasDerivAt (fun w : ℝ ↦ Real.log (1 + w)) (1 / (1 + y)) y := by
            simpa using ((hasDerivAt_id' y).const_add (1 : ℝ)).log hy1.ne'
          convert ((hasDerivAt_id' y).div_const 2).fun_sub hd_log using 1
          field_simp [hy1.ne']; ring
        have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 3 t)
          (fun y hy ↦ (hf y hy).continuousAt.continuousWithinAt)
          (fun y hy ↦ (hf y (interior_subset hy)).differentiableAt.differentiableWithinAt)
          (fun y hy ↦ by
            rw [(hf y (interior_subset hy)).deriv]
            have hy_in := interior_subset hy
            exact div_nonneg (by linarith [hy_in.1]) (by linarith [hy_in.1]))
          (by simp [ht3]) (by simp [ht3]) ht3
        have hlog4 : Real.log (1 + 3) ≤ 3 / 2 := by
          rw [show (1 + 3 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          linarith [Real.log_two_lt_d9]
        linarith
      have htsub : u ^ 2 - 4 ≤ t - 3 := by simp only [t]; nlinarith [sq_nonneg (Real.sin θ)]
      linarith

/-- Super-algebraic decay `exp (-c N^(1/5)) ≤ C / N^(3/2)` for `c > 0`, `N ≥ 1`. -/
theorem exp_neg_mul_rpow_le {c : ℝ} (hc : 0 < c) {N : ℕ} (hN : 1 ≤ N) :
    Real.exp (-c * (N : ℝ) ^ ((1 : ℝ) / 5)) ≤
      (24 / (c / 2) ^ 4) ^ 2 / (N : ℝ) ^ ((3 : ℝ) / 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hc2 : 0 < c / 2 := half_pos hc
  have hexp4 : Real.exp (-(c / 2) * (N : ℝ) ^ ((1 : ℝ) / 5)) ≤
      (24 / (c / 2) ^ 4) / (N : ℝ) ^ ((3 : ℝ) / 4) := by
    have hp := Real.pow_div_factorial_le_exp ((c / 2) * (N : ℝ) ^ ((1 : ℝ) / 5)) (by positivity) 4
    have hfac4 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num
    rw [hfac4, mul_pow, div_le_iff₀ (by norm_num : (0 : ℝ) < 24)] at hp
    have h45 : ((N : ℝ) ^ ((1 : ℝ) / 5)) ^ 4 = (N : ℝ) ^ ((4 : ℝ) / 5) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
    have h34 : (N : ℝ) ^ ((3 : ℝ) / 4) ≤ (N : ℝ) ^ ((4 : ℝ) / 5) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    rw [h45] at hp
    rw [show -(c / 2) * (N : ℝ) ^ ((1 : ℝ) / 5) = -((c / 2) * (N : ℝ) ^ ((1 : ℝ) / 5)) by ring,
      Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    calc 1 * (N : ℝ) ^ ((3 : ℝ) / 4)
        ≤ (N : ℝ) ^ ((4 : ℝ) / 5) := by linarith
      _ = ((c / 2) ^ 4 * (N : ℝ) ^ ((4 : ℝ) / 5)) / (c / 2) ^ 4 := by field_simp [hc2.ne']
      _ ≤ (Real.exp ((c / 2) * (N : ℝ) ^ ((1 : ℝ) / 5)) * 24) / (c / 2) ^ 4 := by gcongr
      _ = (24 / (c / 2) ^ 4) * Real.exp ((c / 2) * (N : ℝ) ^ ((1 : ℝ) / 5)) := by ring
  have hsq_exp : Real.exp (-c * (N : ℝ) ^ ((1 : ℝ) / 5)) =
      (Real.exp (-(c / 2) * (N : ℝ) ^ ((1 : ℝ) / 5))) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hsq_rpow : ((N : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 = (N : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
  rw [hsq_exp]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le hexp4 2).trans_eq (by rw [div_pow, hsq_rpow])

/-- Uniform outer-tail decay `O(N^(-3/2))` of `bulkIntegrand N k θ` outside
`|u - sin θ| ≤ N^(-2/5)`. -/
theorem norm_outer_bulkIntegrand_integral_le {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi / 2)
    (k : ℕ) :
    ∃ C_out > 0, ∀ N : ℕ, 2 * k + 1 ≤ N → ∀ θ ∈ Set.Icc δ (Real.pi - δ),
      ‖∫ u in {u : ℝ | 0 < u ∧ (N : ℝ) ^ (-(2 : ℝ) / 5) < |u - Real.sin θ|},
          bulkIntegrand N k θ u‖ ≤ C_out / (N : ℝ) ^ ((3 : ℝ) / 2) := by
  have hsinδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith)
  set cδ : ℝ := Real.sin δ ^ 2 / 40
  have hcδ : 0 < cδ := by positivity
  set C1 : ℝ := 2 * (24 / (cδ / 2) ^ 4) ^ 2
  set C2 : ℝ := Real.exp 1 * (24 / ((1 / 80 : ℝ)) ^ 4) ^ 2 *
    Real.sqrt (Real.pi / (1 / 4 : ℝ))
  refine ⟨(2 : ℝ) ^ k * (C1 + C2) + 1, by positivity, fun N hkN θ hθ ↦ ?_⟩
  set rN : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 5)
  have hθ0 : 0 < θ := lt_of_lt_of_le hδ0 hθ.1
  have hθpi : θ < Real.pi := lt_of_le_of_lt hθ.2 (by linarith)
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hsin_ge : Real.sin δ ≤ Real.sin θ := by
    rcases le_total θ (Real.pi / 2) with hhalf | hhalf
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hhalf hθ.1
    · rw [← Real.sin_pi_sub θ]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [hθ.2])
        (by linarith [hθ.2])
  have hsin_le1 : Real.sin θ ≤ 1 := Real.sin_le_one θ
  have h2m : (N : ℝ) ≤ 2 * ((N - k : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ 2 * (N - k))
  set S1 : Set ℝ := {u : ℝ | 0 < u ∧ u ≤ 2 ∧ rN < |u - Real.sin θ|}
  set S2 : Set ℝ := {u : ℝ | 2 < u ∧ rN < |u - Real.sin θ|}
  have hS2_meas : MeasurableSet S2 :=
    measurableSet_Ioi.inter
      (isOpen_lt continuous_const
        (continuous_abs.comp (continuous_id.sub continuous_const))).measurableSet
  have hS_union : {u : ℝ | 0 < u ∧ rN < |u - Real.sin θ|} = S1 ∪ S2 := by
    ext u; simp only [S1, S2, mem_ofPred_eq, mem_union]
    rcases le_or_gt u 2 with h | h
    · exact ⟨fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1, h, h2⟩,
        fun h' ↦ h'.elim (fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩) (fun ⟨h1, _⟩ ↦ by linarith)⟩
    · exact ⟨fun ⟨_, h2⟩ ↦ Or.inr ⟨h, h2⟩,
        fun h' ↦ h'.elim (fun ⟨_, h1, _⟩ ↦ by linarith) (fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩)⟩
  have hS_disj : Disjoint S1 S2 :=
    Set.disjoint_left.mpr fun u hu1 hu2 ↦ by linarith [hu1.2.1, hu2.1]
  have hk_exp : ∀ u : ℝ, Real.exp ((k : ℝ) * ((Real.sin θ ^ 2 - u ^ 2) / 2)) ≤ (2 : ℝ) ^ k :=
    fun u ↦ by
      have h1 : (Real.sin θ ^ 2 - u ^ 2) / 2 ≤ 1 / 2 := by nlinarith [sq_nonneg u]
      have hexp2 : Real.exp (1 / 2) ≤ 2 := by
        have hsq : Real.exp (1 / 2) ^ 2 ≤ (2 : ℝ) ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2)]
      calc Real.exp ((k : ℝ) * ((Real.sin θ ^ 2 - u ^ 2) / 2))
          ≤ Real.exp ((k : ℝ) * (1 / 2)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k))
        _ = (Real.exp (1 / 2)) ^ k := by rw [← Real.exp_nat_mul]
        _ ≤ (2 : ℝ) ^ k := pow_le_pow_left₀ (Real.exp_pos _).le hexp2 k
  have hnorm_split : ∀ u : ℝ, ‖bulkIntegrand N k θ u‖ =
      (Real.sqrt (Real.cos θ ^ 2 + u ^ 2) * Real.exp ((Real.sin θ ^ 2 - u ^ 2) / 2)) ^ (N - k) *
        Real.exp ((k : ℝ) * ((Real.sin θ ^ 2 - u ^ 2) / 2)) := fun u ↦ by
    rw [norm_bulkIntegrand_eq, mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    congr 2; rw [Nat.cast_sub (by omega : k ≤ N)]; ring
  have hpt1 : ∀ u ∈ S1, ‖bulkIntegrand N k θ u‖ ≤
      (2 : ℝ) ^ k * Real.exp (-cδ * (N : ℝ) ^ ((1 : ℝ) / 5)) := fun u hu ↦ by
    rw [hnorm_split u]
    have hbase := sqrt_cos_sq_add_sq_mul_exp_le hθ0 hθpi (u := u) hu.1.le
    simp only [hu.2.1, ↓reduceIte] at hbase
    have hpow := (pow_le_pow_left₀ (by positivity) hbase (N - k)).trans_eq
      (Real.exp_nat_mul _ (N - k)).symm
    have hsinθ_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
    have ht_lb : Real.sin δ * rN ≤ |u ^ 2 - Real.sin θ ^ 2| := by
      have hu_add : 0 < u + Real.sin θ := by linarith [hu.1]
      rw [show u ^ 2 - Real.sin θ ^ 2 = (u - Real.sin θ) * (u + Real.sin θ) by ring,
        abs_mul, abs_of_pos hu_add]
      calc Real.sin δ * rN = rN * Real.sin δ := mul_comm _ _
        _ ≤ |u - Real.sin θ| * (u + Real.sin θ) :=
            mul_le_mul hu.2.2.le (by linarith [hu.1]) hsinδ.le (abs_nonneg _)
    have ht2_lb : Real.sin δ ^ 2 * rN ^ 2 ≤ (u ^ 2 - Real.sin θ ^ 2) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) ht_lb 2
      rwa [mul_pow, sq_abs] at this
    have hrN2 : (N : ℝ) * rN ^ 2 = (N : ℝ) ^ ((1 : ℝ) / 5) := by
      simp only [rN]
      rw [← Real.rpow_natCast ((N : ℝ) ^ (-(2 : ℝ) / 5)), ← Real.rpow_mul hNpos.le]
      nth_rw 1 [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hNpos]; norm_num
    have hexp_le : Real.exp (((N - k : ℕ) : ℝ) * -((u ^ 2 - Real.sin θ ^ 2) ^ 2 / 20)) ≤
        Real.exp (-cδ * (N : ℝ) ^ ((1 : ℝ) / 5)) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : cδ * (N : ℝ) ^ ((1 : ℝ) / 5) = (Real.sin δ ^ 2 * rN ^ 2 / 40) * (N : ℝ) := by
        rw [← hrN2]; simp only [cδ]; ring
      have h2 := mul_le_mul_of_nonneg_left h2m (by positivity : 0 ≤ Real.sin δ ^ 2 * rN ^ 2 / 40)
      have h3 := mul_le_mul_of_nonneg_right (by linarith : Real.sin δ ^ 2 * rN ^ 2 / 20 ≤
        (u ^ 2 - Real.sin θ ^ 2) ^ 2 / 20) (Nat.cast_nonneg (N - k))
      linarith
    exact (mul_le_mul (hpow.trans hexp_le) (hk_exp u) (Real.exp_pos _).le (by positivity)).trans_eq
      (mul_comm _ _)
  have hpt2 : ∀ u ∈ S2, ‖bulkIntegrand N k θ u‖ ≤
      (2 : ℝ) ^ k * Real.exp 1 * Real.exp (-(1 / 40 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 5)) *
        Real.exp (-(1 / 4 : ℝ) * u ^ 2) := fun u hu ↦ by
    rw [hnorm_split u]
    have hbase := sqrt_cos_sq_add_sq_mul_exp_le hθ0 hθpi (u := u) (by linarith [hu.1])
    simp only [not_le.mpr hu.1, ↓reduceIte] at hbase
    have hpow := (pow_le_pow_left₀ (by positivity) hbase (N - k)).trans_eq
      (Real.exp_nat_mul _ (N - k)).symm
    have hrpow_le : (N : ℝ) ^ ((1 : ℝ) / 5) ≤ (N : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num : (1 : ℝ) / 5 ≤ 1)
    have hexp_le : Real.exp (((N - k : ℕ) : ℝ) * (-(1 / 20 : ℝ) - (u ^ 2 - 4) / 4)) ≤
        Real.exp 1 * Real.exp (-(1 / 40 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 5)) *
          Real.exp (-(1 / 4 : ℝ) * u ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hm1 : (1 : ℝ) ≤ ((N - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N - k)
      have h1 := le_mul_of_one_le_left (by nlinarith [hu.1] : 0 ≤ (u ^ 2 - 4) / 4) hm1
      linarith
    exact (mul_le_mul (hpow.trans hexp_le) (hk_exp u) (Real.exp_pos _).le (by positivity)).trans_eq
      (by ring)
  have hint_all := integrable_bulkIntegrand (k := k) hN1 θ
  have hint1 : ‖∫ u in S1, bulkIntegrand N k θ u‖ ≤
      (2 : ℝ) ^ k * C1 / (N : ℝ) ^ ((3 : ℝ) / 2) := by
    have hsub : S1 ⊆ Set.Ioc 0 2 := fun u hu ↦ ⟨hu.1, hu.2.1⟩
    have hfin_Ioc : volume (Set.Ioc (0 : ℝ) 2) ≠ ⊤ := by simp [Real.volume_Ioc]
    have hvol : volume.real S1 ≤ 2 := by
      refine (measureReal_mono hsub hfin_Ioc).trans_eq ?_
      simp [measureReal_def, Real.volume_Ioc]
    have hbd := norm_setIntegral_le_of_norm_le_const
      (lt_of_le_of_lt (measure_mono hsub) hfin_Ioc.lt_top) hpt1
    calc ‖∫ u in S1, bulkIntegrand N k θ u‖
        ≤ (2 : ℝ) ^ k * Real.exp (-cδ * (N : ℝ) ^ ((1 : ℝ) / 5)) * volume.real S1 := hbd
      _ ≤ (2 : ℝ) ^ k * ((24 / (cδ / 2) ^ 4) ^ 2 / (N : ℝ) ^ ((3 : ℝ) / 2)) * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (exp_neg_mul_rpow_le hcδ hN1) (by positivity))
            hvol measureReal_nonneg (by positivity)
      _ = (2 : ℝ) ^ k * C1 / (N : ℝ) ^ ((3 : ℝ) / 2) := by simp only [C1]; ring
  have hint2 : ‖∫ u in S2, bulkIntegrand N k θ u‖ ≤
      (2 : ℝ) ^ k * C2 / (N : ℝ) ^ ((3 : ℝ) / 2) := by
    have hg_int : Integrable (fun u : ℝ ↦
        (2 : ℝ) ^ k * Real.exp 1 * Real.exp (-(1 / 40 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 5)) *
          Real.exp (-(1 / 4 : ℝ) * u ^ 2)) :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
    have hnorm_le : ‖∫ u in S2, bulkIntegrand N k θ u‖ ≤
        ∫ u : ℝ, (2 : ℝ) ^ k * Real.exp 1 * Real.exp (-(1 / 40 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 5)) *
          Real.exp (-(1 / 4 : ℝ) * u ^ 2) :=
      (norm_integral_le_integral_norm _).trans <|
        (setIntegral_mono_on hint_all.norm.integrableOn hg_int.integrableOn hS2_meas hpt2).trans <|
          setIntegral_le_integral hg_int (ae_of_all _ fun u ↦ by positivity)
    rw [integral_const_mul, integral_gaussian (1 / 4 : ℝ)] at hnorm_le
    have hexp2 := exp_neg_mul_rpow_le (by norm_num : (0 : ℝ) < 1 / 40) hN1
    rw [show (1 / 40 : ℝ) / 2 = 1 / 80 by norm_num] at hexp2
    calc ‖∫ u in S2, bulkIntegrand N k θ u‖
        ≤ (2 : ℝ) ^ k * Real.exp 1 * Real.exp (-(1 / 40 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 5)) *
            Real.sqrt (Real.pi / (1 / 4 : ℝ)) := hnorm_le
      _ ≤ (2 : ℝ) ^ k * Real.exp 1 *
            ((24 / ((1 / 80 : ℝ)) ^ 4) ^ 2 / (N : ℝ) ^ ((3 : ℝ) / 2)) *
            Real.sqrt (Real.pi / (1 / 4 : ℝ)) := by gcongr
      _ = (2 : ℝ) ^ k * C2 / (N : ℝ) ^ ((3 : ℝ) / 2) := by simp only [C2]; ring
  rw [hS_union, setIntegral_union hS_disj hS2_meas hint_all.integrableOn hint_all.integrableOn]
  calc ‖(∫ u in S1, bulkIntegrand N k θ u) + ∫ u in S2, bulkIntegrand N k θ u‖
      ≤ ‖∫ u in S1, bulkIntegrand N k θ u‖ + ‖∫ u in S2, bulkIntegrand N k θ u‖ :=
        norm_add_le _ _
    _ ≤ (2 : ℝ) ^ k * C1 / (N : ℝ) ^ ((3 : ℝ) / 2) +
          (2 : ℝ) ^ k * C2 / (N : ℝ) ^ ((3 : ℝ) / 2) := add_le_add hint1 hint2
    _ ≤ ((2 : ℝ) ^ k * (C1 + C2) + 1) / (N : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end ProbabilityTheory

end
end
