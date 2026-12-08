/-
Copyright (c) 2026 PaperLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib Formalization Team
-/
module

public import PaperLib.Analysis.ODE.PainleveI.PositiveRayStokes
public import PaperLib.Analysis.PainleveI.FormalTruncation
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Saddle-Point Geometry for $\psi_0$ and $\psi_2$

Along the positive real axis $x = 6 s^2 \to +\infty$, the turning point $\lambda = s$ is a
simple saddle point of the Painlevé I Lax phase $\Phi(\lambda)$. This module establishes:

1. **Exact saddle-point identities**: for $\|y - s\| \le s/4$,
   $u_2(s) = -u_0(s)$, $\Phi_2(s) = \Phi_0(s)$, and
   $\det(\psi_0(s), \psi_2(s)) = e^{-2 \Phi_0(s)} \det(m_0, m_2)$.
   Moreover, $\Phi_0(s)|_{y=s} = -\frac{1}{2} \xi(x)$ where $\xi(x) = \frac{4}{5} 24^{1/4} x^{5/4}$
   is the Boutroux variable `ODE.boutrouxVar x`, and $\Phi_0(s; y)$ has quadratic sensitivity
   $O(\sqrt{s}\,\|y - s\|^2)$ near $y = s$.
2. **Straight-ray phase geometry from the saddle**: along $\gamma_k(r) = s + r e_k$
   ($k \in \{0, 2\}$), the phase satisfies
   $\mathrm{Re}(e_k \Phi_k'(\gamma_k(r))) \ge \frac{1}{20} r \sqrt{s+r} - 2/s$,
   yielding Gaussian, exponential, and tail bounds on the saddle-ray kernel integral together
   with the explicit integrable majorant `saddleKernelMajorant`.
3. **Gaussian integrals and tail estimates**: the exact complex Gaussian half-line integral
   $e_k \int_0^\infty e^{-b_k t^2}\,dt$ along the saddle rays $k \in \{0, 2\}$, together with
   $\int_0^\infty t e^{-a t^2}\,dt = \frac{1}{2a}$ and the tail bound
   $\int_R^\infty e^{-a t^2}\,dt \le \frac{1}{a^2 R^3}$.

## References

- A. A. Kapaev, *Quasi-linear Stokes phenomenon for the Painlevé first equation*,
  J. Phys. A: Math. Gen. **37** (2004), 11149–11167, DOI: `10.1088/0305-4470/37/46/005`.
- A. S. Fokas, A. R. Its, A. A. Kapaev, V. Yu. Novokshenov,
  *Painlevé Transcendents: The Riemann–Hilbert Approach*, AMS Math. Surveys Monogr. **128** (2006).
-/

public section

namespace PaperLib.Analysis.PainleveI

open Filter Topology MeasureTheory Set

/-! ### 1. Exact Identities at the Saddle Point $\lambda = s$ -/

section SaddlePoint

lemma cos_pi_div_five_bounds :
    (4 / 5 : ℝ) ≤ Real.cos (Real.pi / 5) ∧ Real.cos (Real.pi / 5) ≤ 5 / 6 := by
  rw [Real.cos_pi_div_five]
  have hlo : (11 / 5 : ℝ) ≤ Real.sqrt 5 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hhi : Real.sqrt 5 ≤ 9 / 4 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  constructor <;> linarith

private lemma sin_pi_div_five_bounds :
    (1 / 2 : ℝ) ≤ Real.sin (Real.pi / 5) ∧ Real.sin (Real.pi / 5) ≤ 1 := by
  refine ⟨?_, Real.sin_le_one _⟩
  have hpos : 0 ≤ Real.sin (Real.pi / 5) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have hsq : (Real.sin (Real.pi / 5)) ^ 2 = 1 - (Real.cos (Real.pi / 5)) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (Real.pi / 5)]
  have hcos := cos_pi_div_five_bounds.2
  have hcos_nn : 0 ≤ Real.cos (Real.pi / 5) := by linarith [cos_pi_div_five_bounds.1]
  nlinarith [sq_nonneg (Real.sin (Real.pi / 5) - 1 / 2)]

lemma stokesDir_two_inv_re_im :
    ((stokesDir 2)⁻¹).re = -Real.cos (Real.pi / 5) ∧
      ((stokesDir 2)⁻¹).im = -Real.sin (Real.pi / 5) := by
  have he : (stokesDir 2)⁻¹ = Complex.exp (((-(4 * Real.pi / 5) : ℝ) : ℂ) * Complex.I) := by
    rw [stokesDir_def, ← Complex.exp_neg, stokesAngle_def]
    congr 1; push_cast; ring
  rw [he, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  have harg : 4 * Real.pi / 5 = Real.pi - Real.pi / 5 := by ring
  rw [harg, Real.cos_pi_sub, Real.sin_pi_sub]
  exact ⟨rfl, rfl⟩

private lemma cpow_quarter_polar {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioc (-Real.pi) Real.pi) :
    ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (1 / 4 : ℂ) =
      ((r ^ (1 / 4 : ℝ) : ℝ) : ℂ) * Complex.exp (((θ / 4 : ℝ) : ℂ) * Complex.I) := by
  set z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hz_ne : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  have hz_norm : ‖z‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  have hz_arg : z.arg = θ := by
    rw [Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I]
    exact (toIocMod_eq_self Real.two_pi_pos).mpr ⟨hθ.1, by linarith [hθ.2]⟩
  rw [Complex.cpow_def_of_ne_zero hz_ne, Complex.log, hz_norm, hz_arg]
  have h1 : (((Real.log r : ℝ) : ℂ) + (θ : ℂ) * Complex.I) * (1 / 4 : ℂ) =
      ((Real.log r * (1 / 4) : ℝ) : ℂ) + ((θ / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, Complex.exp_add, ← Complex.ofReal_exp, Real.rpow_def_of_pos hr]

/-- At the saddle point $\lambda = s > 0$, whenever $\|y - s\| \le s / 4$, the canonical
fourth-root branches satisfy $u_2(s) = -u_0(s)$. -/
theorem stokesU_two_eq_neg_zero {s : ℝ} (hs : 0 < s) {y : ℂ} (hy : ‖y - (s : ℂ)‖ ≤ s / 4) :
    stokesU 2 y (s : ℂ) = -stokesU 0 y (s : ℂ) := by
  set z : ℂ := (s : ℂ) + 2 * y
  have hz_sub : ‖z - ((3 * s : ℝ) : ℂ)‖ ≤ s / 2 := by
    have h1 : z - ((3 * s : ℝ) : ℂ) = 2 * (y - (s : ℂ)) := by dsimp [z]; push_cast; ring
    rw [h1, norm_mul, Complex.norm_ofNat]; linarith
  have hz_re : (5 / 2 : ℝ) * s ≤ z.re := by
    have h := (abs_le.mp (le_trans (Complex.abs_re_le_norm (z - ((3 * s : ℝ) : ℂ))) hz_sub)).1
    rw [Complex.sub_re, Complex.ofReal_re] at h; linarith
  have hz_im : |z.im| ≤ s / 2 := by
    have h := le_trans (Complex.abs_im_le_norm (z - ((3 * s : ℝ) : ℂ))) hz_sub
    rwa [Complex.sub_im, Complex.ofReal_im, sub_zero] at h
  have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz_re; linarith
  have hz_norm_lo : (5 / 2 : ℝ) * s ≤ ‖z‖ :=
    le_trans hz_re (le_trans (le_abs_self _) (Complex.abs_re_le_norm z))
  have hz_arg_abs : |z.arg| < Real.pi / 5 := by
    have hlt : |z.arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith))
    have hsin : |Real.sin z.arg| ≤ 1 / 5 := by
      rw [Complex.sin_arg, abs_div, abs_of_pos (norm_pos_iff.mpr hz_ne)]
      calc |z.im| / ‖z‖ ≤ (s / 2) / ((5 / 2) * s) :=
            div_le_div₀ (by positivity) hz_im (by positivity) hz_norm_lo
        _ = 1 / 5 := by field_simp [hs.ne']
    have hsin_eq : |Real.sin z.arg| = Real.sin |z.arg| := by
      rcases le_total 0 z.arg with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
          (by linarith [(abs_lt.mp hlt).2, Real.pi_pos]))]
      · have hpos : 0 ≤ Real.sin (-z.arg) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h)
            (by linarith [(abs_lt.mp hlt).1, Real.pi_pos])
        have hneg : Real.sin z.arg ≤ 0 := by rw [Real.sin_neg] at hpos; linarith
        rw [abs_of_nonpos h, abs_of_nonpos hneg, Real.sin_neg]
    have hge : (2 / Real.pi) * |z.arg| ≤ |Real.sin z.arg| := by
      rw [hsin_eq]; exact Real.mul_le_sin (abs_nonneg z.arg) hlt.le
    have h3 := mul_le_mul_of_nonneg_left (le_trans hge hsin) (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    have h4 : Real.pi / 2 * (2 / Real.pi * |z.arg|) = |z.arg| := by field_simp [Real.pi_ne_zero]
    linarith [Real.pi_pos]
  have hz_polar : z = ((‖z‖ : ℝ) : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I z).symm
  have he2_inv : (stokesDir 2)⁻¹ = Complex.exp (((-(4 * Real.pi / 5) : ℝ) : ℂ) * Complex.I) := by
    rw [stokesDir_def, ← Complex.exp_neg, stokesAngle_def]; congr 1; push_cast; ring
  have hw_polar : (stokesDir 2)⁻¹ * z =
      ((‖z‖ : ℝ) : ℂ) * Complex.exp (((z.arg - 4 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by
    calc (stokesDir 2)⁻¹ * z
      _ = Complex.exp (((-(4 * Real.pi / 5) : ℝ) : ℂ) * Complex.I) *
          (((‖z‖ : ℝ) : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I)) := by rw [he2_inv, ← hz_polar]
      _ = ((‖z‖ : ℝ) : ℂ) * (Complex.exp (((-(4 * Real.pi / 5) : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((z.arg : ℂ) * Complex.I)) := by ring
      _ = ((‖z‖ : ℝ) : ℂ) * Complex.exp (((z.arg - 4 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
  have hθ0 : z.arg ∈ Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [(abs_lt.mp hz_arg_abs).1, Real.pi_pos],
      by linarith [(abs_lt.mp hz_arg_abs).2, Real.pi_pos]⟩
  have hθ2 : z.arg - 4 * Real.pi / 5 ∈ Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [(abs_lt.mp hz_arg_abs).1, Real.pi_pos],
      by linarith [(abs_lt.mp hz_arg_abs).2, Real.pi_pos]⟩
  have hu0 : stokesU 0 y (s : ℂ) =
      ((‖z‖ ^ (1 / 4 : ℝ) : ℝ) : ℂ) * Complex.exp (((z.arg / 4 : ℝ) : ℂ) * Complex.I) := by
    rw [stokesU_def, stokesUPref_def, stokesDir_zero, inv_one, one_mul]
    simp only [Int.cast_zero, mul_zero, zero_div, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      one_mul]
    conv_lhs => rw [show (s : ℂ) + 2 * y = z from rfl, hz_polar]
    exact cpow_quarter_polar (norm_pos_iff.mpr hz_ne) hθ0
  have hu2 : stokesU 2 y (s : ℂ) =
      stokesUPref 2 * (((‖z‖ ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        Complex.exp ((((z.arg - 4 * Real.pi / 5) / 4 : ℝ) : ℂ) * Complex.I)) := by
    rw [stokesU_def, show (s : ℂ) + 2 * y = z from rfl, hw_polar,
      cpow_quarter_polar (norm_pos_iff.mpr hz_ne) hθ2]
  rw [hu2, hu0, stokesUPref_def]
  have hexp : Complex.exp (((3 * Real.pi * ((2 : ℤ) : ℝ) / 5 : ℝ) : ℂ) * Complex.I) *
      Complex.exp ((((z.arg - 4 * Real.pi / 5) / 4 : ℝ) : ℂ) * Complex.I) =
      -Complex.exp (((z.arg / 4 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    have h1 : (((3 * Real.pi * ((2 : ℤ) : ℝ) / 5 : ℝ) : ℂ) * Complex.I) +
        ((((z.arg - 4 * Real.pi / 5) / 4 : ℝ) : ℂ) * Complex.I) =
        (((z.arg / 4 : ℝ) : ℂ) * Complex.I) + Real.pi * Complex.I := by push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  calc Complex.exp (((3 * Real.pi * ((2 : ℤ) : ℝ) / 5 : ℝ) : ℂ) * Complex.I) *
        (((‖z‖ ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
          Complex.exp ((((z.arg - 4 * Real.pi / 5) / 4 : ℝ) : ℂ) * Complex.I))
    _ = ((‖z‖ ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        (Complex.exp (((3 * Real.pi * ((2 : ℤ) : ℝ) / 5 : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((((z.arg - 4 * Real.pi / 5) / 4 : ℝ) : ℂ) * Complex.I)) := by ring
    _ = -(((‖z‖ ^ (1 / 4 : ℝ) : ℝ) : ℂ) * Complex.exp (((z.arg / 4 : ℝ) : ℂ) * Complex.I)) := by
        rw [hexp]; ring

/-- At the saddle point $\lambda = s > 0$, the phases $\Phi_2(s)$ and $\Phi_0(s)$ coincide. -/
lemma laxPhase_two_eq_zero {s : ℝ} (hs : 0 < s) {y ypp : ℂ} (hy : ‖y - (s : ℂ)‖ ≤ s / 4) :
    laxPhase y ypp (stokesU 2 y (s : ℂ)) (s : ℂ) =
      laxPhase y ypp (stokesU 0 y (s : ℂ)) (s : ℂ) := by
  rw [stokesU_two_eq_neg_zero hs hy, laxPhase_def, laxPhase_def, neg_sq]

/-- Wronskian of $\psi_0$ and $\psi_2$ evaluated at the saddle point $\lambda = s$: the minus
sign from $u_2(s) = -u_0(s)$ cancels the sign in `laxDet_laxGaugeT`, yielding
$\det(\psi_0(s), \psi_2(s)) = e^{-2 \Phi_0(s)} \det(m_0, m_2)$. -/
theorem laxDet_stokes_saddle {s : ℝ} (hs : 0 < s) {x y yp : ℂ} (hy : ‖y - (s : ℂ)‖ ≤ s / 4)
    {m₀ m₂ : ℂ × ℂ}
    (h0 : stokesSolution 0 x y yp (s : ℂ) =
      Complex.exp (-laxPhase y (6 * y ^ 2 - x) (stokesU 0 y (s : ℂ)) (s : ℂ)) •
        laxGaugeT (stokesU 0 y (s : ℂ)) m₀)
    (h2 : stokesSolution 2 x y yp (s : ℂ) =
      Complex.exp (-laxPhase y (6 * y ^ 2 - x) (stokesU 2 y (s : ℂ)) (s : ℂ)) •
        laxGaugeT (stokesU 2 y (s : ℂ)) m₂) :
    laxDet (stokesSolution 0 x y yp (s : ℂ)) (stokesSolution 2 x y yp (s : ℂ)) =
      Complex.exp (-2 * laxPhase y (6 * y ^ 2 - x) (stokesU 0 y (s : ℂ)) (s : ℂ)) *
        laxDet m₀ m₂ := by
  have hne : (s : ℂ) + 2 * y ≠ 0 := by
    intro h0_eq
    have h1 : ‖(s : ℂ) + 2 * y - ((3 * s : ℝ) : ℂ)‖ ≤ s / 2 := by
      have : (s : ℂ) + 2 * y - ((3 * s : ℝ) : ℂ) = 2 * (y - (s : ℂ)) := by push_cast; ring
      rw [this, norm_mul, Complex.norm_ofNat]; linarith
    rw [h0_eq, zero_sub, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
    linarith
  have hu0_ne : stokesU 0 y (s : ℂ) ≠ 0 := stokesU_ne_zero 0 hne
  rw [h0, h2, laxPhase_two_eq_zero hs hy, stokesU_two_eq_neg_zero hs hy, laxGaugeT_neg]
  set Φ : ℂ := laxPhase y (6 * y ^ 2 - x) (stokesU 0 y (s : ℂ)) (s : ℂ)
  rw [laxDet_smul_left, laxDet_smul_right]
  have hneg : laxDet (laxGaugeT (stokesU 0 y (s : ℂ)) m₀) (-laxGaugeT (stokesU 0 y (s : ℂ)) m₂) =
      -laxDet (laxGaugeT (stokesU 0 y (s : ℂ)) m₀) (laxGaugeT (stokesU 0 y (s : ℂ)) m₂) := by
    rw [laxDet_def, laxDet_def]; simp; ring
  rw [hneg, laxDet_laxGaugeT hu0_ne, neg_neg, ← mul_assoc, ← Complex.exp_add]
  congr 2; ring

/-- Exact value of the Lax phase at the saddle point $y = \lambda = s = \sqrt{x/6}$:
$\Phi_0(s)|_{y=s} = -\frac{1}{2} \xi(x)$ where $\xi(x) = \text{ODE.boutrouxVar}(x)$. -/
theorem laxPhase_saddle_at_s {x : ℝ} (hx : 0 < x) :
    let s : ℝ := Real.sqrt (x / 6)
    laxPhase (s : ℂ) 0 (stokesU 0 (s : ℂ) (s : ℂ)) (s : ℂ) =
      -(((1 / 2 : ℝ) * ODE.boutrouxVar x : ℝ) : ℂ) := by
  dsimp only
  set s : ℝ := Real.sqrt (x / 6)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = x / 6 := Real.sq_sqrt (by positivity)
  have hu2 : (stokesU 0 (s : ℂ) (s : ℂ)) ^ 2 = ((Real.sqrt (3 * s) : ℝ) : ℂ) := by
    rw [stokesU_def, stokesUPref_def, stokesDir_zero, inv_one, one_mul]
    simp only [Int.cast_zero, mul_zero, zero_div, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      one_mul]
    have h3s : (s : ℂ) + 2 * (s : ℂ) = ((3 * s : ℝ) : ℂ) := by push_cast; ring
    rw [h3s, ← Complex.cpow_nat_mul, show ((2 : ℕ) : ℂ) * (1 / 4 : ℂ) = ((1 / 2 : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_cpow (by positivity), Real.sqrt_eq_rpow]
  rw [laxPhase_def, hu2]
  have hpoly : (4 / 5 : ℂ) * ((s : ℂ) + 2 * (s : ℂ)) ^ 2 -
      4 * (s : ℂ) * ((s : ℂ) + 2 * (s : ℂ)) + 0 = (((-(24 / 5) * s ^ 2 : ℝ) : ℂ)) := by
    push_cast; ring
  rw [hpoly, ← Complex.ofReal_mul, ← Complex.ofReal_neg]
  congr 1
  rw [ODE.boutrouxVar_def, ODE.boutrouxScale_def]
  have hx_eq : x = 6 * s ^ 2 := by linarith
  have hpos_rhs : 0 ≤ (1 / 2 : ℝ) * (4 / 5 * (24 : ℝ) ^ (1 / 4 : ℝ) * x ^ (5 / 4 : ℝ)) := by
    positivity
  have hpos_lhs : 0 ≤ Real.sqrt (3 * s) * ((24 / 5 : ℝ) * s ^ 2) := by positivity
  suffices h : Real.sqrt (3 * s) * ((24 / 5 : ℝ) * s ^ 2) =
      (1 / 2 : ℝ) * (4 / 5 * (24 : ℝ) ^ (1 / 4 : ℝ) * x ^ (5 / 4 : ℝ)) by linarith
  have hpow4 : (Real.sqrt (3 * s) * ((24 / 5 : ℝ) * s ^ 2)) ^ 4 =
      ((1 / 2 : ℝ) * (4 / 5 * (24 : ℝ) ^ (1 / 4 : ℝ) * x ^ (5 / 4 : ℝ))) ^ 4 := by
    have h1 : (Real.sqrt (3 * s)) ^ 4 = (3 * s) ^ 2 := by
      calc (Real.sqrt (3 * s)) ^ 4 = ((Real.sqrt (3 * s)) ^ 2) ^ 2 := by ring
        _ = (3 * s) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
    have h2 : ((24 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 24 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have h3 : (x ^ (5 / 4 : ℝ)) ^ 4 = x ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
    calc (Real.sqrt (3 * s) * ((24 / 5 : ℝ) * s ^ 2)) ^ 4
      _ = (Real.sqrt (3 * s)) ^ 4 * (24 / 5 : ℝ) ^ 4 * (s ^ 2) ^ 4 := by ring
      _ = (3 * s) ^ 2 * (24 / 5 : ℝ) ^ 4 * (s ^ 2) ^ 4 := by rw [h1]
      _ = 9 * (24 / 5 : ℝ) ^ 4 * (s ^ 2) ^ 5 := by ring
      _ = 9 * (24 / 5 : ℝ) ^ 4 * (x / 6) ^ 5 := by rw [hs_sq]
      _ = (2 / 5 : ℝ) ^ 4 * 24 * x ^ 5 := by ring
      _ = (1 / 2 : ℝ) ^ 4 * ((4 / 5 : ℝ) ^ 4 * ((24 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 *
          (x ^ (5 / 4 : ℝ)) ^ 4) := by rw [h2, h3]; ring
      _ = ((1 / 2 : ℝ) * (4 / 5 * (24 : ℝ) ^ (1 / 4 : ℝ) * x ^ (5 / 4 : ℝ))) ^ 4 := by ring
  exact (pow_left_inj₀ hpos_lhs hpos_rhs (by norm_num : 4 ≠ 0)).mp hpow4

/-- Quadratic sensitivity of the saddle-point phase $\Phi_0(s; y)$ with respect to $y$ near
$s = \sqrt{x/6}$: because $\partial_y \Phi_0(s; y) = (6 y^2 - x) / u_0(s)^2$ vanishes at $y = s$,
we have $\|\Phi_0(s; y_1) - \Phi_0(s; y_2)\| \le 30 \sqrt{s} \max(\|y_1 - s\|, \|y_2 - s\|)
\|y_1 - y_2\|$. -/
theorem norm_laxPhase_saddle_sub_le {x : ℝ} (hx : 1 ≤ x) {y₁ y₂ : ℂ}
    (hy₁ : ‖y₁ - (Real.sqrt (x / 6) : ℂ)‖ ≤ Real.sqrt (x / 6) / 4)
    (hy₂ : ‖y₂ - (Real.sqrt (x / 6) : ℂ)‖ ≤ Real.sqrt (x / 6) / 4) :
    let s : ℝ := Real.sqrt (x / 6)
    ‖laxPhase y₁ (6 * y₁ ^ 2 - (x : ℂ)) (stokesU 0 y₁ (s : ℂ)) (s : ℂ) -
        laxPhase y₂ (6 * y₂ ^ 2 - (x : ℂ)) (stokesU 0 y₂ (s : ℂ)) (s : ℂ)‖ ≤
      30 * Real.sqrt s * max ‖y₁ - (s : ℂ)‖ ‖y₂ - (s : ℂ)‖ * ‖y₁ - y₂‖ := by
  dsimp only
  set s : ℝ := Real.sqrt (x / 6)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = x / 6 := Real.sq_sqrt (by positivity)
  set M : ℝ := max ‖y₁ - (s : ℂ)‖ ‖y₂ - (s : ℂ)‖
  let yseg : ℝ → ℂ := fun t ↦ y₂ + (t : ℂ) * (y₁ - y₂)
  let F : ℝ → ℂ := fun t ↦
    laxPhase (yseg t) (6 * (yseg t) ^ 2 - (x : ℂ)) (stokesU 0 (yseg t) (s : ℂ)) (s : ℂ)
  have hseg_d : ∀ t : ℝ, HasDerivAt yseg (y₁ - y₂) t := fun t ↦ by
    simpa [yseg] using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (y₁ - y₂)).const_add y₂
  have hseg_dist : ∀ t ∈ Icc (0 : ℝ) 1, ‖yseg t - (s : ℂ)‖ ≤ M := fun t ht ↦ by
    have heq : yseg t - (s : ℂ) = ((1 - t : ℝ) : ℂ) * (y₂ - (s : ℂ)) +
        (t : ℂ) * (y₁ - (s : ℂ)) := by dsimp [yseg]; push_cast; ring
    rw [heq]
    calc ‖((1 - t : ℝ) : ℂ) * (y₂ - (s : ℂ)) + (t : ℂ) * (y₁ - (s : ℂ))‖
      _ ≤ ‖((1 - t : ℝ) : ℂ) * (y₂ - (s : ℂ))‖ + ‖(t : ℂ) * (y₁ - (s : ℂ))‖ := norm_add_le _ _
      _ = (1 - t) * ‖y₂ - (s : ℂ)‖ + t * ‖y₁ - (s : ℂ)‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (by linarith [ht.2]), Real.norm_of_nonneg ht.1]
      _ ≤ (1 - t) * M + t * M := by
          nlinarith [ht.1, ht.2, le_max_left ‖y₁ - (s : ℂ)‖ ‖y₂ - (s : ℂ)‖,
            le_max_right ‖y₁ - (s : ℂ)‖ ‖y₂ - (s : ℂ)‖]
      _ = M := by ring
  have hM_le : M ≤ s / 4 := max_le hy₁ hy₂
  have hF_d : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt F ((y₁ - y₂) * ((6 * (yseg t) ^ 2 - (x : ℂ)) /
        (stokesU 0 (yseg t) (s : ℂ)) ^ 2)) t := fun t ht ↦ by
    have hdist : ‖yseg t - (s : ℂ)‖ ≤ s / 4 := le_trans (hseg_dist t ht) hM_le
    have hw_re : (5 / 2 : ℝ) * s ≤ ((s : ℂ) + 2 * yseg t).re := by
      have hsub : ‖(s : ℂ) + 2 * yseg t - ((3 * s : ℝ) : ℂ)‖ ≤ s / 2 := by
        have : (s : ℂ) + 2 * yseg t - ((3 * s : ℝ) : ℂ) = 2 * (yseg t - (s : ℂ)) := by
          push_cast; ring
        rw [this, norm_mul, Complex.norm_ofNat]; linarith
      have h := (abs_le.mp (le_trans (Complex.abs_re_le_norm _) hsub)).1
      rw [Complex.sub_re, Complex.ofReal_re] at h; linarith
    have hw_slit : (s : ℂ) + 2 * yseg t ∈ Complex.slitPlane := Or.inl (by linarith)
    have hw_ne : (s : ℂ) + 2 * yseg t ≠ 0 := Complex.slitPlane_ne_zero hw_slit
    have hu_d : HasDerivAt (fun y ↦ stokesU 0 y (s : ℂ))
        (2 * stokesU 0 (yseg t) (s : ℂ) / (4 * ((s : ℂ) + 2 * yseg t))) (yseg t) := by
      have hfun : (fun y ↦ stokesU 0 y (s : ℂ)) = fun y ↦ ((s : ℂ) + 2 * y) ^ (1 / 4 : ℂ) := by
        funext y
        rw [stokesU_def, stokesUPref_def, stokesDir_zero, inv_one, one_mul]
        simp only [Int.cast_zero, mul_zero, zero_div, Complex.ofReal_zero, zero_mul,
          Complex.exp_zero, one_mul]
      rw [hfun]
      have hlin : HasDerivAt (fun y : ℂ ↦ (s : ℂ) + 2 * y) 2 (yseg t) := by
        simpa using ((hasDerivAt_id (yseg t)).const_mul (2 : ℂ)).const_add (s : ℂ)
      have hcp := hlin.cpow_const (c := (1 / 4 : ℂ)) hw_slit
      refine hcp.congr_deriv ?_
      have hcp_eq : ((s : ℂ) + 2 * yseg t) ^ (1 / 4 : ℂ) = stokesU 0 (yseg t) (s : ℂ) :=
        (congr_fun hfun (yseg t)).symm
      rw [← hcp_eq]
      have hsub : (1 / 4 : ℂ) - 1 = (1 / 4 : ℂ) + (-1 : ℂ) := by ring
      rw [hsub, Complex.cpow_add _ _ hw_ne, Complex.cpow_neg_one]
      field_simp [hw_ne]
    have hΦ_y := hasDerivAt_laxPhase_y (x := (x : ℂ)) (ζ := (s : ℂ))
      (u := fun y ↦ stokesU 0 y (s : ℂ)) (y₀ := yseg t)
      (stokesU_ne_zero 0 hw_ne) (stokesU_pow_four 0 hw_ne) hu_d
    have hcomp := (hΦ_y.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hseg_d t)
    simpa [F, Function.comp_def, smul_eq_mul, mul_comm] using hcomp
  have hF_bd : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(y₁ - y₂) * ((6 * (yseg t) ^ 2 - (x : ℂ)) / (stokesU 0 (yseg t) (s : ℂ)) ^ 2)‖ ≤
        30 * Real.sqrt s * M * ‖y₁ - y₂‖ := fun t ht ↦ by
    have hdist : ‖yseg t - (s : ℂ)‖ ≤ M := hseg_dist t ht
    have hdist_s : ‖yseg t - (s : ℂ)‖ ≤ s / 4 := le_trans hdist hM_le
    have hfac : 6 * (yseg t) ^ 2 - (x : ℂ) =
        6 * (yseg t - (s : ℂ)) * (yseg t + (s : ℂ)) := by
      have hx_c : (x : ℂ) = 6 * (s : ℂ) ^ 2 := by
        rw [← Complex.ofReal_pow, hs_sq]; push_cast; ring
      rw [hx_c]; ring
    have hadd_le : ‖yseg t + (s : ℂ)‖ ≤ 9 / 4 * s := by
      have heq : yseg t + (s : ℂ) = (yseg t - (s : ℂ)) + ((2 * s : ℝ) : ℂ) := by push_cast; ring
      rw [heq]
      calc ‖(yseg t - (s : ℂ)) + ((2 * s : ℝ) : ℂ)‖
        _ ≤ ‖yseg t - (s : ℂ)‖ + ‖((2 * s : ℝ) : ℂ)‖ := norm_add_le _ _
        _ ≤ s / 4 + 2 * s := by
            rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
        _ = 9 / 4 * s := by ring
    have hnum : ‖6 * (yseg t) ^ 2 - (x : ℂ)‖ ≤ 27 / 2 * s * M := by
      rw [hfac, norm_mul, norm_mul, Complex.norm_ofNat]
      have := mul_le_mul hdist hadd_le (norm_nonneg _) (le_trans (norm_nonneg _) hdist)
      nlinarith
    have hden_ge : Real.sqrt s ≤ ‖(stokesU 0 (yseg t) (s : ℂ)) ^ 2‖ := by
      rw [norm_pow, norm_stokesU, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
        show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      refine Real.sqrt_le_sqrt ?_
      have hsub : ‖(s : ℂ) + 2 * yseg t - ((3 * s : ℝ) : ℂ)‖ ≤ s / 2 := by
        have : (s : ℂ) + 2 * yseg t - ((3 * s : ℝ) : ℂ) = 2 * (yseg t - (s : ℂ)) := by
          push_cast; ring
        rw [this, norm_mul, Complex.norm_ofNat]; linarith
      have h := norm_sub_norm_le ((3 * s : ℝ) : ℂ) ((s : ℂ) + 2 * yseg t)
      rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h; linarith
    have hquot : ‖(6 * (yseg t) ^ 2 - (x : ℂ)) / (stokesU 0 (yseg t) (s : ℂ)) ^ 2‖ ≤
        30 * Real.sqrt s * M := by
      rw [norm_div]
      calc ‖6 * (yseg t) ^ 2 - (x : ℂ)‖ / ‖(stokesU 0 (yseg t) (s : ℂ)) ^ 2‖
        _ ≤ (27 / 2 * s * M) / Real.sqrt s :=
            div_le_div₀ (by positivity) hnum (Real.sqrt_pos.mpr hs_pos) hden_ge
        _ = 27 / 2 * Real.sqrt s * M := by
            rw [div_eq_iff (Real.sqrt_pos.mpr hs_pos).ne']
            nlinarith [Real.mul_self_sqrt hs_pos.le]
        _ ≤ 30 * Real.sqrt s * M := by
            have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (le_max_left _ _)
            nlinarith [Real.sqrt_nonneg s]
    rw [norm_mul]
    calc ‖y₁ - y₂‖ * ‖(6 * (yseg t) ^ 2 - (x : ℂ)) / (stokesU 0 (yseg t) (s : ℂ)) ^ 2‖
      _ ≤ ‖y₁ - y₂‖ * (30 * Real.sqrt s * M) := mul_le_mul_of_nonneg_left hquot (norm_nonneg _)
      _ = 30 * Real.sqrt s * M * ‖y₁ - y₂‖ := by ring
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hF_d t ht).hasDerivWithinAt) hF_bd (convex_Icc 0 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hF0 : F 0 = laxPhase y₂ (6 * y₂ ^ 2 - (x : ℂ)) (stokesU 0 y₂ (s : ℂ)) (s : ℂ) := by
    simp [F, yseg]
  have hF1 : F 1 = laxPhase y₁ (6 * y₁ ^ 2 - (x : ℂ)) (stokesU 0 y₁ (s : ℂ)) (s : ℂ) := by
    simp [F, yseg]
  rw [hF1, hF0] at hmv
  simpa using hmv

end SaddlePoint

/-! ### 2. Straight-Ray Phase Geometry from the Saddle Point -/

section SaddleRayGeometry

lemma cpow_half_re_pos_of_slit {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    0 < (w ^ (1 / 2 : ℂ)).re := by
  have hne : w ≠ 0 := Complex.slitPlane_ne_zero hw
  have harg : |w.arg| < Real.pi := by
    rcases hw with hre | him
    · exact lt_trans (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))
        (by linarith [Real.pi_pos])
    · have hle := Complex.abs_arg_le_pi w
      refine lt_of_le_of_ne hle fun heq ↦ him ?_
      rw [← Complex.norm_mul_exp_arg_mul_I w]
      rcases eq_or_eq_neg_of_abs_eq heq with h | h
      · rw [h]; simp [Complex.exp_pi_mul_I]
      · rw [h]; simp [Complex.exp_neg, Complex.exp_pi_mul_I]
  rw [Complex.cpow_def_of_ne_zero hne, Complex.log]
  have h1 : (((Real.log ‖w‖ : ℝ) : ℂ) + (w.arg : ℂ) * Complex.I) * (1 / 2 : ℂ) =
      ((Real.log ‖w‖ / 2 : ℝ) : ℂ) + ((w.arg / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, Complex.exp_add, ← Complex.ofReal_exp, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re]
  exact mul_pos (Real.exp_pos _)
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp harg).1], by linarith [(abs_lt.mp harg).2]⟩)

private lemma cpow_half_two_re_sq {w : ℂ} :
    2 * ((w ^ (1 / 2 : ℂ)).re) ^ 2 = ‖w‖ + w.re := by
  set ξ : ℂ := w ^ (1 / 2 : ℂ)
  have hsq : ξ ^ 2 = w := by
    dsimp [ξ]; rw [← Complex.cpow_nat_mul]; norm_num
  have hre : ξ.re ^ 2 - ξ.im ^ 2 = w.re := by
    have := congr_arg Complex.re hsq
    simpa [sq, Complex.mul_re] using this
  have hnorm : ξ.re ^ 2 + ξ.im ^ 2 = ‖w‖ := by
    have h1 : ‖ξ‖ ^ 2 = ‖w‖ := by rw [← norm_pow, hsq]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1
    linarith
  linarith

/-- Uniform bounds on $w(r) = e_k^{-1} (s + r e_k + 2 y)$ along the straight ray from the saddle
point for $k \in \{0, 2\}$. -/
theorem saddleRay_w_bounds {k : ℤ} (hk : k = 0 ∨ k = 2) {s : ℝ} (hs : 100 ≤ s)
    {y : ℂ} (hy : ‖y - (s : ℂ)‖ ≤ 1) {r : ℝ} (hr : 0 ≤ r) :
    let e := stokesDir k
    let w := e⁻¹ * (((s : ℂ) + (r : ℂ) * e) + 2 * y)
    (1 / 5 : ℝ) * (s + r) ≤ ‖w‖ ∧ ‖w‖ ≤ 4 * (s + r) ∧
      w ∈ Complex.slitPlane ∧ (1 / 20 : ℝ) * Real.sqrt (s + r) ≤ (w ^ (1 / 2 : ℂ)).re := by
  dsimp only
  set e := stokesDir k
  set w := e⁻¹ * (((s : ℂ) + (r : ℂ) * e) + 2 * y)
  have hw_eq : w = (r : ℂ) + e⁻¹ * ((3 * s : ℝ) : ℂ) + e⁻¹ * (2 * (y - (s : ℂ))) := by
    dsimp [w]
    have hmul : e⁻¹ * ((r : ℂ) * e) = (r : ℂ) := by
      rw [← mul_assoc, mul_comm e⁻¹ (r : ℂ), mul_assoc, inv_mul_cancel₀ (stokesDir_ne_zero k),
        mul_one]
    calc e⁻¹ * ((s : ℂ) + (r : ℂ) * e + 2 * y)
      _ = e⁻¹ * ((r : ℂ) * e) + e⁻¹ * (((3 * s : ℝ) : ℂ) + 2 * (y - (s : ℂ))) := by
          push_cast; ring
      _ = (r : ℂ) + e⁻¹ * ((3 * s : ℝ) : ℂ) + e⁻¹ * (2 * (y - (s : ℂ))) := by
          rw [hmul, mul_add]; ring
  have herr_norm : ‖e⁻¹ * (2 * (y - (s : ℂ)))‖ ≤ 2 := by
    rw [norm_mul, norm_inv, norm_stokesDir, inv_one, one_mul, norm_mul, Complex.norm_ofNat]
    linarith
  have hw_hi : ‖w‖ ≤ 4 * (s + r) := by
    rw [hw_eq]
    calc ‖(r : ℂ) + e⁻¹ * ((3 * s : ℝ) : ℂ) + e⁻¹ * (2 * (y - (s : ℂ)))‖
      _ ≤ ‖(r : ℂ) + e⁻¹ * ((3 * s : ℝ) : ℂ)‖ + ‖e⁻¹ * (2 * (y - (s : ℂ)))‖ := norm_add_le _ _
      _ ≤ ‖(r : ℂ)‖ + ‖e⁻¹ * ((3 * s : ℝ) : ℂ)‖ + 2 := by
          linarith [norm_add_le (r : ℂ) (e⁻¹ * ((3 * s : ℝ) : ℂ))]
      _ = r + 3 * s + 2 := by
          rw [norm_mul, norm_inv, norm_stokesDir, inv_one, one_mul,
            Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr,
            Real.norm_of_nonneg (by linarith)]
      _ ≤ 4 * (s + r) := by linarith
  rcases hk with rfl | rfl
  · have hw_re : s + r ≤ w.re := by
      have he0 : e⁻¹ = 1 := by simp [e, stokesDir_zero]
      rw [hw_eq, he0, one_mul, one_mul, Complex.add_re, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_re]
      have hre_err := (abs_le.mp (le_trans (Complex.abs_re_le_norm _) herr_norm)).1
      rw [he0, one_mul] at hre_err; linarith
    have hw_slit : w ∈ Complex.slitPlane := Or.inl (by linarith)
    have hw_lo : (1 / 5 : ℝ) * (s + r) ≤ ‖w‖ := by
      have := le_trans (le_abs_self w.re) (Complex.abs_re_le_norm w); linarith
    have hξ_pos : 0 < (w ^ (1 / 2 : ℂ)).re := cpow_half_re_pos_of_slit hw_slit
    have hξ_sq : 2 * ((w ^ (1 / 2 : ℂ)).re) ^ 2 = ‖w‖ + w.re := cpow_half_two_re_sq
    have hξ_ge : (1 / 20 : ℝ) * Real.sqrt (s + r) ≤ (w ^ (1 / 2 : ℂ)).re := by
      have h1 : ((1 / 20 : ℝ) * Real.sqrt (s + r)) ^ 2 ≤ ((w ^ (1 / 2 : ℂ)).re) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith
      nlinarith [sq_nonneg ((w ^ (1 / 2 : ℂ)).re - (1 / 20 : ℝ) * Real.sqrt (s + r)),
        Real.sqrt_nonneg (s + r)]
    exact ⟨hw_lo, hw_hi, hw_slit, hξ_ge⟩
  · have hcos := cos_pi_div_five_bounds
    have hsin := sin_pi_div_five_bounds
    have he2 := stokesDir_two_inv_re_im
    have hw_im : w.im ≤ -s := by
      rw [hw_eq, Complex.add_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, zero_add]
      have he2_im : e⁻¹.im = -Real.sin (Real.pi / 5) := he2.2
      rw [he2_im]
      have him_err := (abs_le.mp (le_trans (Complex.abs_im_le_norm _) herr_norm)).2
      nlinarith
    have hw_re_lo : r - 5 / 2 * s - 2 ≤ w.re := by
      rw [hw_eq, Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      have he2_re : e⁻¹.re = -Real.cos (Real.pi / 5) := he2.1
      rw [he2_re]
      have hre_err := (abs_le.mp (le_trans (Complex.abs_re_le_norm _) herr_norm)).1
      nlinarith
    have hw_slit : w ∈ Complex.slitPlane := Or.inr (by linarith)
    have hw_lo : (1 / 5 : ℝ) * (s + r) ≤ ‖w‖ := by
      rcases le_or_gt r (4 * s) with hle | hgt
      · have h1 : s ≤ |w.im| := by rw [abs_of_nonpos (by linarith)]; linarith
        have h2 := le_trans h1 (Complex.abs_im_le_norm w); linarith
      · have h1 : (1 / 5 : ℝ) * (s + r) ≤ w.re := by linarith
        have h2 := le_trans (le_abs_self w.re) (Complex.abs_re_le_norm w); linarith
    have hξ_pos : 0 < (w ^ (1 / 2 : ℂ)).re := cpow_half_re_pos_of_slit hw_slit
    have hξ_sq : 2 * ((w ^ (1 / 2 : ℂ)).re) ^ 2 = ‖w‖ + w.re := cpow_half_two_re_sq
    have h2ξ_ge : (1 / 200 : ℝ) * (s + r) ≤ ‖w‖ + w.re := by
      rcases le_or_gt r (4 * s) with hle | hgt
      · have hprod : (‖w‖ + w.re) * (‖w‖ - w.re) = w.im ^ 2 := by
          have h1 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
          nlinarith
        have hdiff_le : ‖w‖ - w.re ≤ 40 * s := by
          have := (abs_le.mp (Complex.abs_re_le_norm w)).1; linarith
        have hsum_nn : 0 ≤ ‖w‖ + w.re := by linarith [(abs_le.mp (Complex.abs_re_le_norm w)).1]
        have h1 : s ^ 2 ≤ (‖w‖ + w.re) * (40 * s) := by
          calc s ^ 2 ≤ w.im ^ 2 := by nlinarith
            _ = (‖w‖ + w.re) * (‖w‖ - w.re) := hprod.symm
            _ ≤ (‖w‖ + w.re) * (40 * s) := mul_le_mul_of_nonneg_left hdiff_le hsum_nn
        nlinarith
      · have hre_pos : (1 / 5 : ℝ) * (s + r) ≤ w.re := by linarith
        have hnorm_ge : w.re ≤ ‖w‖ := le_trans (le_abs_self w.re) (Complex.abs_re_le_norm w)
        linarith
    have hξ_ge : (1 / 20 : ℝ) * Real.sqrt (s + r) ≤ (w ^ (1 / 2 : ℂ)).re := by
      have h1 : ((1 / 20 : ℝ) * Real.sqrt (s + r)) ^ 2 ≤ ((w ^ (1 / 2 : ℂ)).re) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith
      nlinarith [sq_nonneg ((w ^ (1 / 2 : ℂ)).re - (1 / 20 : ℝ) * Real.sqrt (s + r)),
        Real.sqrt_nonneg (s + r)]
    exact ⟨hw_lo, hw_hi, hw_slit, hξ_ge⟩

/-- Lower bound on the real part of the phase derivative along $\gamma_k(r) = s + r e_k$
for $k \in \{0, 2\}$. -/
theorem saddleRay_phaseDeriv_re_ge {k : ℤ} (hk : k = 0 ∨ k = 2) {s : ℝ} (hs : 100 ≤ s)
    {x y : ℂ} (hy : ‖y - (s : ℂ)‖ ≤ 1 / s ^ 2) (hypp : ‖6 * y ^ 2 - x‖ ≤ 1 / s)
    {r : ℝ} (hr : 0 ≤ r) :
    let e := stokesDir k
    let γ := (s : ℂ) + (r : ℂ) * e
    (1 / 20 : ℝ) * r * Real.sqrt (s + r) - 2 / s ≤
      (e * laxPhaseDeriv y (6 * y ^ 2 - x) (stokesU k y γ) γ).re := by
  dsimp only
  set e := stokesDir k
  set γ := (s : ℂ) + (r : ℂ) * e
  set u := stokesU k y γ
  set w := e⁻¹ * (γ + 2 * y)
  have hy1 : ‖y - (s : ℂ)‖ ≤ 1 := by
    refine le_trans hy ?_; rw [div_le_one (by positivity)]; nlinarith
  have hw := saddleRay_w_bounds hk hs hy1 hr
  have hu2_eq : e ^ 2 * u ^ 2 = w ^ (1 / 2 : ℂ) := by
    dsimp [u, w]
    rw [stokesU_def, mul_pow, ← Complex.cpow_nat_mul,
      show ((2 : ℕ) : ℂ) * (1 / 4 : ℂ) = 1 / 2 by push_cast; ring, ← mul_assoc,
      mul_comm (e ^ 2), stokesUPref_sq_mul_stokesDir_sq k, one_mul]
  have hsplit : e * laxPhaseDeriv y (6 * y ^ 2 - x) u γ =
      2 * (r : ℂ) * (w ^ (1 / 2 : ℂ)) + 2 * e * u ^ 2 * ((s : ℂ) - y) +
        e * (6 * y ^ 2 - x) / (2 * u ^ 2) := by
    rw [laxPhaseDeriv_def, show γ - y = (r : ℂ) * e + ((s : ℂ) - y) by dsimp [γ]; ring]
    rw [← hu2_eq]; ring
  rw [hsplit, Complex.add_re, Complex.add_re]
  have hmain_re : (1 / 10 : ℝ) * r * Real.sqrt (s + r) ≤ (2 * (r : ℂ) * w ^ (1 / 2 : ℂ)).re := by
    have h1 : (2 * (r : ℂ) * w ^ (1 / 2 : ℂ)).re = 2 * r * (w ^ (1 / 2 : ℂ)).re := by
      rw [show (2 : ℂ) * (r : ℂ) = ((2 * r : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
    rw [h1]; nlinarith [hw.2.2.2]
  have hu2_norm : ‖u ^ 2‖ = Real.sqrt ‖w‖ := by
    have hγ2y : ‖γ + 2 * y‖ = ‖w‖ := by
      dsimp [w]; rw [norm_mul, norm_inv, norm_stokesDir, inv_one, one_mul]
    rw [norm_pow, norm_stokesU, hγ2y, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
      show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have herr1 : ‖2 * e * u ^ 2 * ((s : ℂ) - y)‖ ≤ 4 * Real.sqrt (s + r) / s ^ 2 := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, norm_stokesDir, mul_one, hu2_norm,
      norm_sub_rev]
    have hsq : Real.sqrt ‖w‖ ≤ 2 * Real.sqrt (s + r) := by
      calc Real.sqrt ‖w‖ ≤ Real.sqrt (4 * (s + r)) := Real.sqrt_le_sqrt hw.2.1
        _ = 2 * Real.sqrt (s + r) := by
            rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
              rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
    calc 2 * Real.sqrt ‖w‖ * ‖y - (s : ℂ)‖
      _ ≤ 2 * (2 * Real.sqrt (s + r)) * (1 / s ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num)) hy (norm_nonneg _)
            (by positivity)
      _ = 4 * Real.sqrt (s + r) / s ^ 2 := by ring
  have herr2 : ‖e * (6 * y ^ 2 - x) / (2 * u ^ 2)‖ ≤ 1 / s := by
    rw [norm_div, norm_mul, norm_stokesDir, one_mul, norm_mul, Complex.norm_ofNat, hu2_norm]
    have hden : (1 : ℝ) ≤ 2 * Real.sqrt ‖w‖ := by
      have h1 : (1 / 4 : ℝ) ≤ ‖w‖ := by linarith [hw.1]
      have h2 : (1 / 2 : ℝ) ≤ Real.sqrt ‖w‖ := by
        rw [Real.le_sqrt (by norm_num) (norm_nonneg _)]; linarith
      linarith
    calc ‖6 * y ^ 2 - x‖ / (2 * Real.sqrt ‖w‖)
      _ ≤ (1 / s) / 1 := div_le_div₀ (by positivity) hypp zero_lt_one hden
      _ = 1 / s := div_one _
  have hre1 := (abs_le.mp (le_trans (Complex.abs_re_le_norm _) herr1)).1
  have hre2 := (abs_le.mp (le_trans (Complex.abs_re_le_norm _) herr2)).1
  have hmul : (1 / 10 : ℝ) * r * Real.sqrt (s + r) =
      2 * ((1 / 20 : ℝ) * r * Real.sqrt (s + r)) := by ring
  have hs2 : (2 : ℝ) / s = 2 * (1 / s) := by ring
  rcases le_or_gt r 1 with hle | hgt
  · have hbd : 4 * Real.sqrt (s + r) / s ^ 2 ≤ 1 / s := by
      have hsq : Real.sqrt (s + r) ≤ Real.sqrt (2 * s) := Real.sqrt_le_sqrt (by linarith)
      have h2 : 4 * Real.sqrt (2 * s) ≤ s := by
        have h3 : (4 * Real.sqrt (2 * s)) ^ 2 ≤ s ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith
        nlinarith [Real.sqrt_nonneg (2 * s)]
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith
    have h0 : 0 ≤ (1 / 20 : ℝ) * r * Real.sqrt (s + r) := by positivity
    linarith
  · have hbd : 4 * Real.sqrt (s + r) / s ^ 2 ≤ (1 / 20 : ℝ) * r * Real.sqrt (s + r) := by
      have h1 : (4 : ℝ) / s ^ 2 ≤ (1 / 20 : ℝ) * r := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (s + r))
      have h3 : 4 * Real.sqrt (s + r) / s ^ 2 = 4 / s ^ 2 * Real.sqrt (s + r) := by ring
      linarith
    have hinv_pos : 0 ≤ 1 / s := by positivity
    linarith

/-- Integrated phase difference bound along $\gamma_k(r) = s + r e_k$: for all $0 \le r \le t$,
$2 (\mathrm{Re}\,\Phi_k(\gamma_k(r)) - \mathrm{Re}\,\Phi_k(\gamma_k(t))) \le
1 - \frac{1}{40} \sqrt{s + r}\,(t^2 - r^2)$. -/
theorem saddleRay_phase_re_sub_le {k : ℤ} (hk : k = 0 ∨ k = 2) {s : ℝ} (hs : 100 ≤ s)
    {x y : ℂ} (hy : ‖y - (s : ℂ)‖ ≤ 1 / s ^ 2) (hypp : ‖6 * y ^ 2 - x‖ ≤ 1 / s)
    {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) :
    let e := stokesDir k
    let φ : ℝ → ℂ := fun τ ↦
      laxPhase y (6 * y ^ 2 - x) (stokesU k y ((s : ℂ) + (τ : ℂ) * e)) ((s : ℂ) + (τ : ℂ) * e)
    2 * ((φ r).re - (φ t).re) ≤ 1 - (1 / 40 : ℝ) * Real.sqrt (s + r) * (t ^ 2 - r ^ 2) := by
  dsimp only
  set e := stokesDir k
  let γ : ℝ → ℂ := fun τ ↦ (s : ℂ) + (τ : ℂ) * e
  let φ : ℝ → ℂ := fun τ ↦ laxPhase y (6 * y ^ 2 - x) (stokesU k y (γ τ)) (γ τ)
  have hy1 : ‖y - (s : ℂ)‖ ≤ 1 := le_trans hy (by rw [div_le_one (by positivity)]; nlinarith)
  have hγ_d : ∀ τ : ℝ, HasDerivAt γ e τ := fun τ ↦ by
    simpa [γ] using ((Complex.ofRealCLM.hasDerivAt (x := τ)).mul_const e).const_add (s : ℂ)
  have hφ_re_d : ∀ τ ≥ 0, HasDerivAt (fun ξ ↦ (φ ξ).re)
      (e * laxPhaseDeriv y (6 * y ^ 2 - x) (stokesU k y (γ τ)) (γ τ)).re τ := fun τ hτ ↦ by
    have hw := saddleRay_w_bounds hk hs hy1 hτ
    have hγ2y_ne : γ τ + 2 * y ≠ 0 := by
      intro h0
      have h1 := hw.1; rw [h0, mul_zero, norm_zero] at h1; linarith
    have hu_d : HasDerivAt (fun ξ ↦ stokesU k y (γ ξ))
        (e * stokesU k y (γ τ) / (4 * (γ τ + 2 * y))) τ :=
      hasDerivAt_stokesU_comp k y (hγ_d τ) hw.2.2.1
    have hφ_d : HasDerivAt φ (e * laxPhaseDeriv y (6 * y ^ 2 - x) (stokesU k y (γ τ)) (γ τ)) τ :=
      hasDerivAt_laxPhase_lambda (y := y) (ypp := 6 * y ^ 2 - x) (γ := γ)
        (u := fun ξ ↦ stokesU k y (γ ξ))
        (stokesU_ne_zero k hγ2y_ne) (stokesU_pow_four k hγ2y_ne) (hγ_d τ) hu_d
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hφ_d
  let g : ℝ → ℝ := fun τ ↦ (φ τ).re - ((1 / 40 : ℝ) * Real.sqrt (s + r) * τ ^ 2 - (2 / s) * τ)
  have hg_mono : MonotoneOn g (Icc r t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc r t)
      (fun τ hτ ↦ ((hφ_re_d τ (le_trans hr hτ.1)).sub
        ((((hasDerivAt_pow 2 τ).const_mul ((1 / 40 : ℝ) * Real.sqrt (s + r))).sub
          ((hasDerivAt_id τ).const_mul (2 / s))))).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ by
        rw [interior_Icc] at hτ
        exact ((hφ_re_d τ (le_trans hr hτ.1.le)).sub
          ((((hasDerivAt_pow 2 τ).const_mul ((1 / 40 : ℝ) * Real.sqrt (s + r))).sub
            ((hasDerivAt_id τ).const_mul (2 / s))))).differentiableAt.differentiableWithinAt)
      (fun τ hτ ↦ by
        rw [interior_Icc] at hτ
        have hτ_nn : 0 ≤ τ := le_trans hr hτ.1.le
        have hd : HasDerivAt g
            ((e * laxPhaseDeriv y (6 * y ^ 2 - x) (stokesU k y (γ τ)) (γ τ)).re -
              ((1 / 20 : ℝ) * Real.sqrt (s + r) * τ - 2 / s)) τ := by
          have h1 := (hφ_re_d τ hτ_nn).sub
            (((hasDerivAt_pow 2 τ).const_mul ((1 / 40 : ℝ) * Real.sqrt (s + r))).sub
              ((hasDerivAt_id τ).const_mul (2 / s)))
          exact h1.congr_deriv (by ring)
        rw [hd.deriv]
        have hlb := saddleRay_phaseDeriv_re_ge hk hs hy hypp hτ_nn
        have hsq : Real.sqrt (s + r) ≤ Real.sqrt (s + τ) := Real.sqrt_le_sqrt (by linarith [hτ.1])
        nlinarith)
  have hge : g r ≤ g t := hg_mono (left_mem_Icc.mpr hrt) (right_mem_Icc.mpr hrt) hrt
  dsimp [g, φ, γ] at hge
  set a : ℝ := (1 / 40 : ℝ) * Real.sqrt (s + r)
  set u : ℝ := t - r
  have ha_ge : (1 / 4 : ℝ) ≤ a := by
    have hsq : (10 : ℝ) ≤ Real.sqrt (s + r) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    dsimp [a]; linarith
  have hu2_le : u ^ 2 ≤ t ^ 2 - r ^ 2 := by dsimp [u]; nlinarith
  have hcomp : (4 / s) * u ≤ 1 + a * u ^ 2 := by
    have hs_inv_nn : 0 ≤ 4 / s := by positivity
    have h1 : (4 / s) ^ 2 ≤ 4 * a := by
      have hs_inv : 4 / s ≤ 1 / 25 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      nlinarith
    nlinarith [sq_nonneg (2 * a * u - 4 / s)]
  have ha_nn : 0 ≤ a := by linarith
  have h3 : a * u ^ 2 ≤ a * (t ^ 2 - r ^ 2) := mul_le_mul_of_nonneg_left hu2_le ha_nn
  dsimp [u] at hcomp h3
  have hlin1 : 2 * (a * t ^ 2 - 2 / s * t - (a * r ^ 2 - 2 / s * r)) =
      2 * a * (t ^ 2 - r ^ 2) - 4 / s * (t - r) := by ring
  linarith

private lemma integrableOn_Ioi_comp_sub {f : ℝ → ℝ} {r : ℝ}
    (hf : IntegrableOn f (Ioi 0) volume) :
    IntegrableOn (fun t : ℝ ↦ f (t - r)) (Ioi r) volume := by
  rw [← integrable_indicator_iff measurableSet_Ioi] at hf ⊢
  have h := hf.comp_sub_right r
  refine h.congr (Eventually.of_forall fun t ↦ ?_)
  simp [Set.indicator, sub_pos]

private lemma setIntegral_Ioi_comp_sub (f : ℝ → ℝ) (r : ℝ) :
    ∫ t in Ioi r, f (t - r) = ∫ u in Ioi (0 : ℝ), f u := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  have h : (fun t : ℝ ↦ (Ioi r).indicator (fun x ↦ f (x - r)) t) =
      fun t : ℝ ↦ (Ioi (0 : ℝ)).indicator f (t - r) := by
    funext t; simp [Set.indicator, sub_pos]
  rw [h, integral_sub_right_eq_self (fun u ↦ (Ioi (0 : ℝ)).indicator f u) r]

/-- Gaussian bound on the saddle-ray kernel integral for all $r \ge 0$. -/
lemma saddleKernel_bound_gauss {s r : ℝ} (hs : 1 ≤ s) (hr : 0 ≤ r) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(1 / 40 : ℝ) * Real.sqrt (s + r) * (t ^ 2 - r ^ 2)))
      (Ioi r) volume ∧
    ∫ t in Ioi r, Real.exp (-(1 / 40 : ℝ) * Real.sqrt (s + r) * (t ^ 2 - r ^ 2)) ≤
      10 / (s + r) ^ (1 / 4 : ℝ) := by
  set b : ℝ := (1 / 40 : ℝ) * Real.sqrt (s + r)
  have hb_pos : 0 < b := mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))
  have hdom_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-b * (t - r) ^ 2)) (Ioi r) volume :=
    integrableOn_Ioi_comp_sub (f := fun u : ℝ ↦ Real.exp (-b * u ^ 2))
      (integrable_exp_neg_mul_sq hb_pos).integrableOn
  have hdom_le : ∀ t ∈ Ioi r,
      Real.exp (-b * (t ^ 2 - r ^ 2)) ≤ Real.exp (-b * (t - r) ^ 2) := fun t ht ↦ by
    refine Real.exp_le_exp.mpr ?_
    have htr : r < t := mem_Ioi.mp ht
    have hsq : (t - r) ^ 2 ≤ t ^ 2 - r ^ 2 := by nlinarith
    nlinarith
  have hf_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-b * (t ^ 2 - r ^ 2))) (Ioi r) volume := by
    refine hdom_int.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hdom_le t ht
  have heq_f : (fun t : ℝ ↦ Real.exp (-(1 / 40 : ℝ) * Real.sqrt (s + r) * (t ^ 2 - r ^ 2))) =
      fun t : ℝ ↦ Real.exp (-b * (t ^ 2 - r ^ 2)) := by
    funext t; dsimp [b]; ring_nf
  rw [heq_f]
  refine ⟨hf_int, ?_⟩
  have hint_dom : ∫ t in Ioi r, Real.exp (-b * (t - r) ^ 2) = Real.sqrt (Real.pi / b) / 2 := by
    rw [setIntegral_Ioi_comp_sub (fun u : ℝ ↦ Real.exp (-b * u ^ 2)) r, integral_gaussian_Ioi]
  have hle := setIntegral_mono_on hf_int hdom_int measurableSet_Ioi hdom_le
  rw [hint_dom] at hle
  refine le_trans hle ?_
  have hsq_eq : Real.sqrt (Real.pi / b) = Real.sqrt (40 * Real.pi) / (s + r) ^ (1 / 4 : ℝ) := by
    have h1 : Real.pi / b = (40 * Real.pi) / Real.sqrt (s + r) := by dsimp [b]; field_simp
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_eq_rpow (Real.sqrt (s + r)),
      Real.sqrt_eq_rpow (s + r), ← Real.rpow_mul (by linarith)]
    norm_num
  rw [hsq_eq, div_div, mul_comm ((s + r) ^ (1 / 4 : ℝ)) 2, ← div_div]
  have hnum : Real.sqrt (40 * Real.pi) / 2 ≤ 10 := by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hsq : Real.sqrt (40 * Real.pi) ≤ 20 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith
    linarith
  exact div_le_div_of_nonneg_right hnum (Real.rpow_nonneg (by linarith) _)

/-- Exponential bound on the saddle-ray kernel integral for $r > 0$. -/
lemma saddleKernel_bound_pos {s r : ℝ} (hs : 1 ≤ s) (hr : 0 < r) :
    ∫ t in Ioi r, Real.exp (-(1 / 40 : ℝ) * Real.sqrt (s + r) * (t ^ 2 - r ^ 2)) ≤
      20 / (Real.sqrt (s + r) * r) := by
  set c : ℝ := (1 / 20 : ℝ) * Real.sqrt (s + r) * r
  have hc_pos : 0 < c := by positivity
  have hdom := integral_Ioi_exp_neg_sub (r := r) hc_pos
  have hf_int := (saddleKernel_bound_gauss hs hr.le).1
  have hle : ∀ t ∈ Ioi r,
      Real.exp (-(1 / 40 : ℝ) * Real.sqrt (s + r) * (t ^ 2 - r ^ 2)) ≤
        Real.exp (-c * (t - r)) := fun t ht ↦ by
    refine Real.exp_le_exp.mpr ?_
    have htr : r < t := mem_Ioi.mp ht
    have hsq : 2 * r * (t - r) ≤ t ^ 2 - r ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hsq
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 40) (Real.sqrt_nonneg (s + r)))
    dsimp [c]; linarith
  calc ∫ t in Ioi r, Real.exp (-(1 / 40 : ℝ) * Real.sqrt (s + r) * (t ^ 2 - r ^ 2))
    _ ≤ ∫ t in Ioi r, Real.exp (-c * (t - r)) :=
        setIntegral_mono_on hf_int hdom.1 measurableSet_Ioi hle
    _ = 1 / c := hdom.2
    _ = 20 / (Real.sqrt (s + r) * r) := by dsimp [c]; field_simp

/-- Tail bound on the saddle-ray kernel integral for $r \ge s$. -/
lemma saddleKernel_bound_tail {s r : ℝ} (hs : 1 ≤ s) (hrs : s ≤ r) :
    ∫ t in Ioi r, Real.exp (-(1 / 40 : ℝ) * Real.sqrt (s + r) * (t ^ 2 - r ^ 2)) ≤
      40 / (s + r) ^ (3 / 2 : ℝ) := by
  have hr_pos : 0 < r := by linarith
  refine le_trans (saddleKernel_bound_pos hs hr_pos) ?_
  have h32 : (s + r) ^ (3 / 2 : ℝ) = Real.sqrt (s + r) * (s + r) := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add (by linarith), Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hsq_ne : Real.sqrt (s + r) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hsr_ne : s + r ≠ 0 := by linarith
  have heq : 40 / (Real.sqrt (s + r) * (s + r)) = 20 / (Real.sqrt (s + r) * ((s + r) / 2)) := by
    field_simp [hsq_ne, hsr_ne]; norm_num
  rw [h32, heq]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _))

/-- Explicit integrable majorant $J_s(r)$ for the saddle-ray kernel integral on $(0, \infty)$. -/
noncomputable def saddleKernelMajorant (s r : ℝ) : ℝ :=
  if r ≤ 1 then 10 / s ^ (1 / 4 : ℝ)
  else if r ≤ s then 20 / (Real.sqrt s * r)
  else 40 / (s + r) ^ (3 / 2 : ℝ)

/-- `saddleKernelMajorant s r` is nonnegative for $s > 0$ and $r \ge 0$. -/
theorem saddleKernelMajorant_nonneg {s r : ℝ} (hs : 0 < s) (hr : 0 ≤ r) :
    0 ≤ saddleKernelMajorant s r := by
  dsimp [saddleKernelMajorant]
  split_ifs with h1 h2 <;> positivity

/-- Value of `saddleKernelMajorant` at the saddle point $r = 0$. -/
theorem saddleKernelMajorant_zero (s : ℝ) :
    saddleKernelMajorant s 0 = 10 / s ^ (1 / 4 : ℝ) := by
  simp [saddleKernelMajorant]

/-- Every saddle-ray kernel integral is pointwise bounded by `saddleKernelMajorant s r`,
which is integrable on $(0, \infty)$ with total integral at most $170 / s^{1/4}$. -/
theorem saddleKernelMajorant_spec {s : ℝ} (hs : 2 ≤ s) :
    (∀ r ≥ 0, ∫ t in Ioi r, Real.exp (-(1 / 40 : ℝ) * Real.sqrt (s + r) * (t ^ 2 - r ^ 2)) ≤
      saddleKernelMajorant s r) ∧
    IntegrableOn (saddleKernelMajorant s) (Ioi 0) volume ∧
    ∫ r in Ioi 0, saddleKernelMajorant s r ≤ 170 / s ^ (1 / 4 : ℝ) := by
  have hs1 : 1 ≤ s := by linarith
  have hs_pos : 0 < s := by linarith
  have hpt : ∀ r ≥ 0,
      ∫ t in Ioi r, Real.exp (-(1 / 40 : ℝ) * Real.sqrt (s + r) * (t ^ 2 - r ^ 2)) ≤
        saddleKernelMajorant s r := fun r hr ↦ by
    dsimp [saddleKernelMajorant]
    split_ifs with h1 h2
    · refine le_trans (saddleKernel_bound_gauss hs1 hr).2 ?_
      exact div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hs_pos _)
        (Real.rpow_le_rpow hs_pos.le (by linarith) (by norm_num))
    · have hr_pos : 0 < r := by linarith
      refine le_trans (saddleKernel_bound_pos hs1 hr_pos) ?_
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) hr_pos.le)
    · exact saddleKernel_bound_tail hs1 (le_of_not_ge h2)
  have hsplit1 : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hsplit2 : Ioi (1 : ℝ) = Ioc 1 s ∪ Ioi s := (Ioc_union_Ioi_eq_Ioi hs1).symm
  have hdisj1 : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) := Ioc_disjoint_Ioi le_rfl
  have hdisj2 : Disjoint (Ioc (1 : ℝ) s) (Ioi s) := Ioc_disjoint_Ioi le_rfl
  have hI1 : IntegrableOn (saddleKernelMajorant s) (Ioc 0 1) volume ∧
      ∫ r in Ioc 0 1, saddleKernelMajorant s r = 10 / s ^ (1 / 4 : ℝ) := by
    have hcongr : EqOn (saddleKernelMajorant s) (fun _ ↦ 10 / s ^ (1 / 4 : ℝ)) (Ioc 0 1) :=
      fun r hr ↦ by simp [saddleKernelMajorant, hr.2]
    refine ⟨(integrableOn_const (hs := measure_Ioc_lt_top.ne)).congr_fun hcongr.symm
      measurableSet_Ioc, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_const,
      Real.volume_real_Ioc_of_le zero_le_one]
    simp
  have hI2 : IntegrableOn (saddleKernelMajorant s) (Ioc 1 s) volume ∧
      ∫ r in Ioc 1 s, saddleKernelMajorant s r = (20 / Real.sqrt s) * Real.log s := by
    have hcongr : EqOn (saddleKernelMajorant s) (fun r ↦ (20 / Real.sqrt s) * r⁻¹) (Ioc 1 s) :=
      fun r hr ↦ by
        simp [saddleKernelMajorant, not_le.mpr hr.1, hr.2]; ring
    have hint_inv : IntegrableOn (fun r : ℝ ↦ r⁻¹) (Ioc 1 s) volume :=
      (continuousOn_inv₀.mono (t := Icc (1 : ℝ) s) fun r (hr : r ∈ Icc (1 : ℝ) s) ↦
        Set.mem_compl_singleton_iff.mpr
          (ne_of_gt (lt_of_lt_of_le zero_lt_one hr.1))).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hint_mul : IntegrableOn (fun r : ℝ ↦ (20 / Real.sqrt s) * r⁻¹) (Ioc 1 s) volume :=
      hint_inv.const_mul (20 / Real.sqrt s)
    refine ⟨hint_mul.congr_fun hcongr.symm measurableSet_Ioc, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_const_mul,
      ← intervalIntegral.integral_of_le hs1, integral_inv_of_pos zero_lt_one hs_pos, div_one]
  have hI3 : IntegrableOn (saddleKernelMajorant s) (Ioi s) volume ∧
      ∫ r in Ioi s, saddleKernelMajorant s r = 80 / Real.sqrt (2 * s) := by
    have hcongr : EqOn (saddleKernelMajorant s) (fun r ↦ 40 * (s + r) ^ (-(3 / 2 : ℝ))) (Ioi s) :=
      fun r hr ↦ by
        have hgt1 : ¬r ≤ 1 := by linarith [mem_Ioi.mp hr]
        have hgts : ¬r ≤ s := not_le.mpr (mem_Ioi.mp hr)
        simp only [saddleKernelMajorant, hgt1, hgts, ↓reduceIte, div_eq_mul_inv]
        rw [Real.rpow_neg (by linarith [mem_Ioi.mp hr])]
    have hshift := integral_Ioi_add_rpow_neg (a := 2 * s) (p := 3 / 2) (by linarith) (by norm_num)
    have heq_f : (fun r : ℝ ↦ (2 * s + (r - s)) ^ (-(3 / 2 : ℝ))) =
        fun r : ℝ ↦ (s + r) ^ (-(3 / 2 : ℝ)) := by funext r; ring_nf
    have hcomp_int : IntegrableOn (fun r : ℝ ↦ (s + r) ^ (-(3 / 2 : ℝ))) (Ioi s) volume := by
      rw [← heq_f]; exact integrableOn_Ioi_comp_sub hshift.1
    have hmul_int : IntegrableOn (fun r : ℝ ↦ 40 * (s + r) ^ (-(3 / 2 : ℝ))) (Ioi s) volume :=
      hcomp_int.const_mul 40
    refine ⟨hmul_int.congr_fun hcongr.symm measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
    have hint_eq : ∫ r in Ioi s, (s + r) ^ (-(3 / 2 : ℝ)) = 2 / Real.sqrt (2 * s) := by
      rw [← heq_f, setIntegral_Ioi_comp_sub (fun u : ℝ ↦ (2 * s + u) ^ (-(3 / 2 : ℝ))) s,
        hshift.2, show (1 - 3 / 2 : ℝ) = -(1 / 2) by norm_num,
        show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num, Real.rpow_neg (by linarith),
        ← Real.sqrt_eq_rpow]
      ring
    rw [hint_eq]; ring
  have hint_1inf : IntegrableOn (saddleKernelMajorant s) (Ioi 1) volume := by
    rw [hsplit2]; exact hI2.1.union hI3.1
  have hint_all : IntegrableOn (saddleKernelMajorant s) (Ioi 0) volume := by
    rw [hsplit1]; exact hI1.1.union hint_1inf
  refine ⟨hpt, hint_all, ?_⟩
  rw [hsplit1, setIntegral_union hdisj1 measurableSet_Ioi hI1.1 hint_1inf,
    hsplit2, setIntegral_union hdisj2 measurableSet_Ioi hI2.1 hI3.1, hI1.2, hI2.2, hI3.2]
  have hlog : Real.log s ≤ 4 * s ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hs_pos (1 / 4 : ℝ))
    rw [Real.log_rpow hs_pos] at h1; linarith
  have hterm2 : (20 / Real.sqrt s) * Real.log s ≤ 80 / s ^ (1 / 4 : ℝ) := by
    have hsq : Real.sqrt s = s ^ (1 / 4 : ℝ) * s ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hs_pos]; norm_num
    calc (20 / Real.sqrt s) * Real.log s
      _ ≤ (20 / Real.sqrt s) * (4 * s ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 80 / s ^ (1 / 4 : ℝ) := by
          rw [hsq]; field_simp [(Real.rpow_pos_of_pos hs_pos (1 / 4 : ℝ)).ne']; ring
  have hterm3 : 80 / Real.sqrt (2 * s) ≤ 80 / s ^ (1 / 4 : ℝ) := by
    refine div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hs_pos _) ?_
    have h1 : s ^ (1 / 4 : ℝ) ≤ s ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
    rw [← Real.sqrt_eq_rpow] at h1
    exact le_trans h1 (Real.sqrt_le_sqrt (by linarith))
  calc 10 / s ^ (1 / 4 : ℝ) + ((20 / Real.sqrt s) * Real.log s + 80 / Real.sqrt (2 * s))
    _ ≤ 10 / s ^ (1 / 4 : ℝ) + (80 / s ^ (1 / 4 : ℝ) + 80 / s ^ (1 / 4 : ℝ)) := by linarith
    _ = 170 / s ^ (1 / 4 : ℝ) := by ring

end SaddleRayGeometry

/-! ### 3. Gaussian Integrals and Elementary Tail Estimates -/

section SaddleIntegrals

private lemma cpow_half_polar {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioc (-Real.pi) Real.pi) :
    ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (1 / 2 : ℂ) =
      ((Real.sqrt r : ℝ) : ℂ) * Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) := by
  set z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hz_ne : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  have hz_norm : ‖z‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  have hz_arg : z.arg = θ := by
    rw [Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I]
    exact (toIocMod_eq_self Real.two_pi_pos).mpr ⟨hθ.1, by linarith [hθ.2]⟩
  rw [Complex.cpow_def_of_ne_zero hz_ne, Complex.log, hz_norm, hz_arg]
  have h1 : (((Real.log r : ℝ) : ℂ) + (θ : ℂ) * Complex.I) * (1 / 2 : ℂ) =
      ((Real.log r * (1 / 2) : ℝ) : ℂ) + ((θ / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hr, ← Real.sqrt_eq_rpow]

/-- Exact complex Gaussian half-line integral along the saddle rays $k \in \{0, 2\}$:
with $b_k = 2 \sqrt{3s}\, e_k^2$ (having $\mathrm{Re}\, b_k > 0$),
$e_k \int_0^\infty e^{-b_k t^2}\,dt = \sigma_k \frac{\sqrt{\pi}}{2 (12 s)^{1/4}}$
where $\sigma_0 = +1$ and $\sigma_2 = -1$. -/
lemma saddle_gaussian_integral {k : ℤ} (hk : k = 0 ∨ k = 2) {s : ℝ} (hs : 0 < s) :
    let e := stokesDir k
    let b : ℂ := ((2 * Real.sqrt (3 * s) : ℝ) : ℂ) * e ^ 2
    0 < b.re ∧
    e * ∫ t in Ioi (0 : ℝ), Complex.exp (-b * (t : ℂ) ^ 2) =
      (if k = 0 then (1 : ℂ) else -1) *
        ((Real.sqrt Real.pi / (2 * (12 * s) ^ (1 / 4 : ℝ)) : ℝ) : ℂ) := by
  dsimp only
  set e := stokesDir k
  set b : ℂ := ((2 * Real.sqrt (3 * s) : ℝ) : ℂ) * e ^ 2
  have h2sq_pos : 0 < 2 * Real.sqrt (3 * s) := by positivity
  have hsq_12 : Real.sqrt (2 * Real.sqrt (3 * s)) = (12 * s) ^ (1 / 4 : ℝ) := by
    have h1 : 2 * Real.sqrt (3 * s) = (12 * s) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (3 * s))]
      congr 1; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [h1, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; norm_num
  have hsqrt_rat : Real.sqrt (Real.pi / (2 * Real.sqrt (3 * s))) / 2 =
      Real.sqrt Real.pi / (2 * (12 * s) ^ (1 / 4 : ℝ)) := by
    rw [Real.sqrt_div Real.pi_pos.le, hsq_12, div_div, mul_comm ((12 * s) ^ (1 / 4 : ℝ)) 2]
  rcases hk with rfl | rfl
  · have he0 : e = 1 := stokesDir_zero
    have hb_eq : b = ((2 * Real.sqrt (3 * s) : ℝ) : ℂ) := by dsimp [b]; rw [he0]; ring
    have hb_re : 0 < b.re := by rw [hb_eq, Complex.ofReal_re]; exact h2sq_pos
    refine ⟨hb_re, ?_⟩
    rw [integral_gaussian_complex_Ioi hb_re, he0, one_mul, hb_eq]
    simp only [↓reduceIte, one_mul]
    rw [← Complex.ofReal_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
    have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [h2, ← Complex.ofReal_div, hsqrt_rat]
  · have he2 : e = Complex.exp (((4 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by
      dsimp [e]; rw [stokesDir_def, stokesAngle_def]; congr 1; push_cast; ring
    have he2_sq : e ^ 2 = Complex.exp (((-(2 * Real.pi / 5) : ℝ) : ℂ) * Complex.I) := by
      rw [he2, sq, ← Complex.exp_add]
      have h1 : ((4 * Real.pi / 5 : ℝ) : ℂ) * Complex.I +
          ((4 * Real.pi / 5 : ℝ) : ℂ) * Complex.I =
          ((-(2 * Real.pi / 5) : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [h1, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hb_re : 0 < b.re := by
      dsimp [b]
      rw [he2_sq, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      exact mul_pos h2sq_pos
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
    refine ⟨hb_re, ?_⟩
    rw [integral_gaussian_complex_Ioi hb_re]
    have hdiv : (Real.pi : ℂ) / b =
        ((Real.pi / (2 * Real.sqrt (3 * s)) : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by
      dsimp [b]
      rw [he2_sq, div_mul_eq_div_div, ← Complex.ofReal_div, div_eq_mul_inv, ← Complex.exp_neg]
      congr 2; push_cast; ring
    rw [hdiv, cpow_half_polar (by positivity)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
    have hprod : e * Complex.exp ((((2 * Real.pi / 5) / 2 : ℝ) : ℂ) * Complex.I) = -1 := by
      rw [he2, ← Complex.exp_add]
      have h1 : ((4 * Real.pi / 5 : ℝ) : ℂ) * Complex.I +
          (((2 * Real.pi / 5) / 2 : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I := by
        push_cast; ring
      rw [h1, Complex.exp_pi_mul_I]
    simp only [show (2 : ℤ) ≠ 0 by decide, ↓reduceIte]
    have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    calc e * (((Real.sqrt (Real.pi / (2 * Real.sqrt (3 * s))) : ℝ) : ℂ) *
            Complex.exp ((((2 * Real.pi / 5) / 2 : ℝ) : ℂ) * Complex.I) / 2)
      _ = (e * Complex.exp ((((2 * Real.pi / 5) / 2 : ℝ) : ℂ) * Complex.I)) *
            (((Real.sqrt (Real.pi / (2 * Real.sqrt (3 * s))) : ℝ) : ℂ) / 2) := by ring
      _ = -1 * (((Real.sqrt (Real.pi / (2 * Real.sqrt (3 * s))) / 2 : ℝ) : ℂ)) := by
            rw [hprod, h2, ← Complex.ofReal_div]
      _ = -1 * ((Real.sqrt Real.pi / (2 * (12 * s) ^ (1 / 4 : ℝ)) : ℝ) : ℂ) := by rw [hsqrt_rat]

/-- Exact integral $\int_0^\infty t e^{-a t^2}\,dt = \frac{1}{2a}$ for $a > 0$. -/
lemma integral_Ioi_mul_exp_neg_sq {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t * Real.exp (-a * t ^ 2)) (Ioi 0) volume ∧
    ∫ t in Ioi (0 : ℝ), t * Real.exp (-a * t ^ 2) = 1 / (2 * a) := by
  let F : ℝ → ℝ := fun t ↦ -Real.exp (-a * t ^ 2) / (2 * a)
  have hF_d : ∀ t : ℝ, HasDerivAt F (t * Real.exp (-a * t ^ 2)) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -a * x ^ 2) (-a * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul (-a)
    have h2 : HasDerivAt (fun x : ℝ ↦ -Real.exp (-a * x ^ 2) / (2 * a))
        (-(Real.exp (-a * t ^ 2) * (-a * (2 * t))) / (2 * a)) t :=
      (h1.exp.neg).div_const (2 * a)
    refine h2.congr_deriv ?_
    field_simp [ha.ne']
  have hF_top : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-a * t ^ 2)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun t : ℝ ↦ a * t ^ 2) atTop atTop :=
        Tendsto.const_mul_atTop ha (tendsto_pow_atTop (by norm_num))
      have hneg : Tendsto (fun t : ℝ ↦ -(a * t ^ 2)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp hsq
      exact (Real.tendsto_exp_atBot.comp hneg).congr fun t ↦ by
        dsimp only [Function.comp_apply]; congr 1; ring
    simpa [F] using (h1.neg).div_const (2 * a)
  have hnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ t * Real.exp (-a * t ^ 2) := fun t ht ↦
    mul_nonneg (mem_Ioi.mp ht).le (Real.exp_pos _).le
  have hint := integrableOn_Ioi_deriv_of_nonneg' (fun t _ ↦ hF_d t) hnn hF_top
  have heq := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hF_d t) hint hF_top
  rw [show F 0 = -(1 / (2 * a)) by dsimp [F]; simp [neg_div], zero_sub, neg_neg] at heq
  exact ⟨hint, heq⟩

/-- Elementary tail bound $\int_R^\infty e^{-a t^2}\,dt \le \frac{1}{a^2 R^3}$ for $a, R > 0$. -/
lemma integral_Ioi_exp_neg_sq_tail_le {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    ∫ t in Ioi R, Real.exp (-a * t ^ 2) ≤ 1 / (a ^ 2 * R ^ 3) := by
  have hdom := integral_Ioi_exp_neg_sub (r := R) (mul_pos ha hR)
  have hf_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t ^ 2)) (Ioi R) volume :=
    (integrable_exp_neg_mul_sq ha).integrableOn
  have hpt : ∀ t ∈ Ioi R,
      Real.exp (-a * t ^ 2) ≤ Real.exp (-a * R ^ 2) * Real.exp (-(a * R) * (t - R)) := by
    intro t ht
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hRt : R < t := mem_Ioi.mp ht
    have h1 : 0 ≤ a * (t - R) * (t - R) := by positivity
    have h2 : 0 ≤ a * R * (t - R) := by positivity
    nlinarith
  have hmono := setIntegral_mono_on hf_int (hdom.1.const_mul (Real.exp (-a * R ^ 2)))
    measurableSet_Ioi hpt
  rw [integral_const_mul, hdom.2] at hmono
  have hexp : Real.exp (-a * R ^ 2) ≤ 1 / (a * R ^ 2) := by
    rw [show -a * R ^ 2 = -(a * R ^ 2) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (a * R ^ 2)])
  calc ∫ t in Ioi R, Real.exp (-a * t ^ 2)
    _ ≤ Real.exp (-a * R ^ 2) * (1 / (a * R)) := hmono
    _ ≤ (1 / (a * R ^ 2)) * (1 / (a * R)) := mul_le_mul_of_nonneg_right hexp (by positivity)
    _ = 1 / (a ^ 2 * R ^ 3) := by field_simp [ha.ne', hR.ne']

end SaddleIntegrals

end PaperLib.Analysis.PainleveI
