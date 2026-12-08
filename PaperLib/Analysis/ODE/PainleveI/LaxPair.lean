module

public import PaperLib.Analysis.ODE.PainleveI.StokesJump

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Lax Pair, Exact Gauge Transformation, and Abstract Linear Resolvent for Painlevé I

This module develops the isomonodromic Lax pair formalism for the first Painlevé equation
$y'' = 6y^2 - x$ (Jimbo–Miwa 1981; Kapaev 1988, 2004; Fokas–Its–Kapaev–Novokshenov 2006):

1. **Lax pair algebra and exact gauge transform (`laxA`, `laxB`, `laxDet`, `laxGaugeT`,
   `laxPhase`)**: zero-curvature identity $\partial_x A - \partial_\lambda B + AB - BA = 0$,
   constancy of Wronskians, five-fold rotational symmetry, and the exact diagonalization
   $T_y^{-1} A T_y - T_y^{-1} T_y' = \begin{pmatrix} \Phi_y' & q_+ \\ q_- & -\Phi_y' \end{pmatrix}$
   with zero diagonal error.
2. **Global linear ODE existence and uniqueness (`existsUnique_lax_entire`, `laxFlow`)**:
   unique entire solution of $\partial_\lambda \psi = A(\lambda; x, y, y')\psi$ with prescribed
   initial value, constancy of Wronskians (`laxDet_const_of_lax_ode`), and proportionality of
   solutions with vanishing Wronskian (`eq_smul_of_laxDet_eq_zero`).
3. **Abstract linear resolvent (`linResolvent`, `hasDerivAt_linResolvent`)**: fixed-point
   resolvent $(I - K)^{-1} g_0$ on a complex Banach space for $\|K\| \le 1/2$, together with
   norm bounds, exact resolvent difference estimates (`norm_linResolvent_diff_le`), and
   parameter differentiability.

## References

* M. Jimbo and T. Miwa, *Monodromy preserving deformation of linear ordinary differential equations
  with rational coefficients. II*, *Physica D* **2** (1981), no. 3, 407–448,
  DOI: 10.1016/0167-2789(81)90021-X.
* A. A. Kapaev, *Asymptotic behavior of the solutions of the Painlevé equation of the first
  kind*, *Differential Equations* **24** (1988), no. 10, 1107–1115.
* A. A. Kapaev, *Quasi-linear Stokes phenomenon for the Painlevé first equation*,
  *J. Phys. A: Math. Gen.* **37** (2004), no. 46, 11149–11167,
  DOI: 10.1088/0305-4470/37/46/005 (MR2101869).
* A. S. Fokas, A. R. Its, A. A. Kapaev, and V. Yu. Novokshenov, *Painlevé Transcendents:
  The Riemann–Hilbert Approach*, Mathematical Surveys and Monographs **128**, AMS,
  Providence, RI, 2006, ISBN 978-0-8218-3651-4 (MR2264522).
-/

public section

namespace PaperLib.Analysis.PainleveI

open Complex Filter MeasureTheory Set
open scoped Topology Interval BoundedContinuousFunction

/-! ### 1. Lax Pair Algebra, Wronskian, Zero Curvature, and Exact Gauge Transform -/

section LaxAlgebra

/-- Spectral Lax matrix $A(\lambda; x, y, y')$ acting on $\mathbb{C} \times \mathbb{C}$ for
Painlevé I $y'' = 6 y^2 - x$:
$$A(\lambda) \begin{pmatrix} u \\ v \end{pmatrix} =
  \begin{pmatrix} y' u + (2\lambda^2 + 2y\lambda + 2y^2 - x) v \\
                  2(\lambda - y) u - y' v \end{pmatrix}.$$ -/
def laxA (x y yp ζ : ℂ) (v : ℂ × ℂ) : ℂ × ℂ :=
  (yp * v.1 + (2 * ζ ^ 2 + 2 * y * ζ + 2 * y ^ 2 - x) * v.2,
    2 * (ζ - y) * v.1 - yp * v.2)

/-- Deformation Lax matrix $B(\lambda; y)$ acting on $\mathbb{C} \times \mathbb{C}$:
$$B(\lambda) \begin{pmatrix} u \\ v \end{pmatrix} =
  \begin{pmatrix} -(\lambda + 2y) v \\ -u \end{pmatrix}.$$ -/
def laxB (y ζ : ℂ) (v : ℂ × ℂ) : ℂ × ℂ :=
  (-(ζ + 2 * y) * v.2, -v.1)

/-- Wronskian determinant $\det(u, v) = u_1 v_2 - u_2 v_1$ on $\mathbb{C} \times \mathbb{C}$. -/
def laxDet (u v : ℂ × ℂ) : ℂ := u.1 * v.2 - u.2 * v.1

lemma laxA_def (x y yp ζ : ℂ) (v : ℂ × ℂ) :
    laxA x y yp ζ v =
      (yp * v.1 + (2 * ζ ^ 2 + 2 * y * ζ + 2 * y ^ 2 - x) * v.2,
        2 * (ζ - y) * v.1 - yp * v.2) := by rfl

lemma laxB_def (y ζ : ℂ) (v : ℂ × ℂ) :
    laxB y ζ v = (-(ζ + 2 * y) * v.2, -v.1) := by rfl

lemma laxDet_def (u v : ℂ × ℂ) : laxDet u v = u.1 * v.2 - u.2 * v.1 := by rfl

@[simp] lemma laxA_zero (x y yp ζ : ℂ) : laxA x y yp ζ 0 = 0 := by
  ext <;> simp [laxA]

lemma laxA_add (x y yp ζ : ℂ) (u v : ℂ × ℂ) :
    laxA x y yp ζ (u + v) = laxA x y yp ζ u + laxA x y yp ζ v := by
  ext <;> simp [laxA] <;> ring

lemma laxA_sub (x y yp ζ : ℂ) (u v : ℂ × ℂ) :
    laxA x y yp ζ (u - v) = laxA x y yp ζ u - laxA x y yp ζ v := by
  ext <;> simp [laxA] <;> ring

lemma laxA_smul (x y yp ζ c : ℂ) (v : ℂ × ℂ) :
    laxA x y yp ζ (c • v) = c • laxA x y yp ζ v := by
  ext <;> simp [laxA] <;> ring

lemma laxB_add (y ζ : ℂ) (u v : ℂ × ℂ) :
    laxB y ζ (u + v) = laxB y ζ u + laxB y ζ v := by
  ext <;> simp [laxB] <;> ring

lemma laxB_smul (y ζ c : ℂ) (v : ℂ × ℂ) :
    laxB y ζ (c • v) = c • laxB y ζ v := by
  ext <;> simp [laxB, mul_left_comm]

@[simp] lemma laxDet_self (u : ℂ × ℂ) : laxDet u u = 0 := by
  simp [laxDet]; ring

lemma laxDet_antisymm (u v : ℂ × ℂ) : laxDet u v = -laxDet v u := by
  simp [laxDet]; ring

lemma laxDet_add_left (u₁ u₂ v : ℂ × ℂ) :
    laxDet (u₁ + u₂) v = laxDet u₁ v + laxDet u₂ v := by
  simp [laxDet]; ring

lemma laxDet_add_right (u v₁ v₂ : ℂ × ℂ) :
    laxDet u (v₁ + v₂) = laxDet u v₁ + laxDet u v₂ := by
  simp [laxDet]; ring

lemma laxDet_smul_left (c : ℂ) (u v : ℂ × ℂ) :
    laxDet (c • u) v = c * laxDet u v := by
  simp [laxDet]; ring

lemma laxDet_smul_right (c : ℂ) (u v : ℂ × ℂ) :
    laxDet u (c • v) = c * laxDet u v := by
  simp [laxDet]; ring

lemma laxDet_neg_left (u v : ℂ × ℂ) : laxDet (-u) v = -laxDet u v := by
  simp [laxDet]; ring

lemma laxDet_neg_right (u v : ℂ × ℂ) : laxDet u (-v) = -laxDet u v := by
  simp [laxDet]; ring

/-- Two-dimensional basis expansion via Wronskian determinants (Cramer / Plücker rule). -/
lemma laxDet_basis_expand {u v : ℂ × ℂ} (huv : laxDet u v ≠ 0) (w : ℂ × ℂ) :
    w = (laxDet w v / laxDet u v) • u + (laxDet u w / laxDet u v) • v := by
  have huv' : v.2 * u.1 - v.1 * u.2 ≠ 0 := by
    simp only [laxDet] at huv; convert huv using 1; ring
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    simp only [laxDet] at huv ⊢ <;> field_simp [huv, huv'] <;> ring

/-- Tracelessness of $A$: $W(A u, v) + W(u, A v) = 0$. -/
lemma laxDet_laxA_add (x y yp ζ : ℂ) (u v : ℂ × ℂ) :
    laxDet (laxA x y yp ζ u) v + laxDet u (laxA x y yp ζ v) = 0 := by
  simp [laxDet, laxA]; ring

/-- Tracelessness of $B$: $W(B u, v) + W(u, B v) = 0$. -/
lemma laxDet_laxB_add (y ζ : ℂ) (u v : ℂ × ℂ) :
    laxDet (laxB y ζ u) v + laxDet u (laxB y ζ v) = 0 := by
  simp [laxDet, laxB]; ring

/-- Derivative of the Wronskian of two $\lambda$-solutions of the Lax pair vanishes. -/
lemma hasDerivAt_laxDet_laxA {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {x y yp : ℂ} {γ : 𝕜 → ℂ} {u v : 𝕜 → ℂ × ℂ} {t₀ : 𝕜} {γ' : ℂ}
    (hu : HasDerivAt u (γ' • laxA x y yp (γ t₀) (u t₀)) t₀)
    (hv : HasDerivAt v (γ' • laxA x y yp (γ t₀) (v t₀)) t₀) :
    HasDerivAt (fun t ↦ laxDet (u t) (v t)) 0 t₀ := by
  have hu1 : HasDerivAt (fun t ↦ (u t).1) (γ' * (laxA x y yp (γ t₀) (u t₀)).1) t₀ :=
    (ContinuousLinearMap.fst 𝕜 ℂ ℂ).hasFDerivAt.comp_hasDerivAt t₀ hu
  have hu2 : HasDerivAt (fun t ↦ (u t).2) (γ' * (laxA x y yp (γ t₀) (u t₀)).2) t₀ :=
    (ContinuousLinearMap.snd 𝕜 ℂ ℂ).hasFDerivAt.comp_hasDerivAt t₀ hu
  have hv1 : HasDerivAt (fun t ↦ (v t).1) (γ' * (laxA x y yp (γ t₀) (v t₀)).1) t₀ :=
    (ContinuousLinearMap.fst 𝕜 ℂ ℂ).hasFDerivAt.comp_hasDerivAt t₀ hv
  have hv2 : HasDerivAt (fun t ↦ (v t).2) (γ' * (laxA x y yp (γ t₀) (v t₀)).2) t₀ :=
    (ContinuousLinearMap.snd 𝕜 ℂ ℂ).hasFDerivAt.comp_hasDerivAt t₀ hv
  refine ((hu1.mul hv2).sub (hu2.mul hv1)).congr_deriv ?_
  have htr := laxDet_laxA_add x y yp (γ t₀) (u t₀) (v t₀)
  simp only [laxDet] at htr
  linear_combination γ' * htr

/-- Derivative of the Wronskian of two $x$-solutions of $\partial_x \psi = B \psi$ vanishes. -/
lemma hasDerivAt_laxDet_laxB {y : ℂ → ℂ} {ζ : ℂ} {u v : ℂ → ℂ × ℂ} {x₀ : ℂ}
    (hu : HasDerivAt u (laxB (y x₀) ζ (u x₀)) x₀)
    (hv : HasDerivAt v (laxB (y x₀) ζ (v x₀)) x₀) :
    HasDerivAt (fun x ↦ laxDet (u x) (v x)) 0 x₀ := by
  have hu1 : HasDerivAt (fun x ↦ (u x).1) (laxB (y x₀) ζ (u x₀)).1 x₀ :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x₀ hu
  have hu2 : HasDerivAt (fun x ↦ (u x).2) (laxB (y x₀) ζ (u x₀)).2 x₀ :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x₀ hu
  have hv1 : HasDerivAt (fun x ↦ (v x).1) (laxB (y x₀) ζ (v x₀)).1 x₀ :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x₀ hv
  have hv2 : HasDerivAt (fun x ↦ (v x).2) (laxB (y x₀) ζ (v x₀)).2 x₀ :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x₀ hv
  refine ((hu1.mul hv2).sub (hu2.mul hv1)).congr_deriv ?_
  have htr := laxDet_laxB_add (y x₀) ζ (u x₀) (v x₀)
  simp only [laxDet] at htr
  linear_combination htr

/-- Exact algebraic zero-curvature identity $\partial_x A - \partial_\lambda B + AB - BA = 0$
when $y'' = 6y^2 - x$. Here `dAx` is $\partial_x A$ and `dBl` is $\partial_\lambda B$. -/
def laxDAx (y yp ypp ζ : ℂ) (v : ℂ × ℂ) : ℂ × ℂ :=
  (ypp * v.1 + (2 * yp * ζ + 4 * y * yp - 1) * v.2,
    -2 * yp * v.1 - ypp * v.2)

/-- Derivative $\partial_\lambda B(\lambda; y) v = (-v_2, 0)$. -/
def laxDBl (v : ℂ × ℂ) : ℂ × ℂ := (-v.2, 0)

lemma laxDAx_def (y yp ypp ζ : ℂ) (v : ℂ × ℂ) :
    laxDAx y yp ypp ζ v =
      (ypp * v.1 + (2 * yp * ζ + 4 * y * yp - 1) * v.2, -2 * yp * v.1 - ypp * v.2) := by rfl

lemma laxDBl_def (v : ℂ × ℂ) : laxDBl v = (-v.2, 0) := by rfl

lemma lax_zero_curvature {x y yp ypp : ℂ} (hpi : ypp = 6 * y ^ 2 - x) (ζ : ℂ) (v : ℂ × ℂ) :
    laxDAx y yp ypp ζ v - laxDBl v +
      laxA x y yp ζ (laxB y ζ v) - laxB y ζ (laxA x y yp ζ v) = 0 := by
  subst hpi
  ext <;> simp [laxDAx, laxDBl, laxA, laxB] <;> ring

/-- Five-fold rotational symmetry of the Lax matrix $A$: for $\alpha = e^{i\pi/5}$
($\alpha^2 = \omega = e^{2\pi i/5}$, $\alpha^5 = -1$), the diagonal gauge
$D = \mathrm{diag}(\alpha, \alpha^{-1})$ satisfies
$\omega^2 D^{-1} A(\omega^2 \lambda; x, \omega^2 y, \omega^3 y') D =
A(\lambda; \omega x, y, y')$. -/
noncomputable def rotAlpha : ℂ := Complex.exp (((Real.pi / 5 : ℝ) : ℂ) * Complex.I)

lemma rotAlpha_def : rotAlpha = Complex.exp (((Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by rfl

lemma rotAlpha_sq : rotAlpha ^ 2 = rotOmega := by
  rw [rotAlpha, rotOmega_def, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

lemma rotAlpha_pow_five : rotAlpha ^ 5 = -1 := by
  rw [rotAlpha, ← Complex.exp_nat_mul]
  have h : (5 : ℕ) * (((Real.pi / 5 : ℝ) : ℂ) * Complex.I) = (Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_pi_mul_I]

lemma rotAlpha_ne_zero : rotAlpha ≠ 0 := Complex.exp_ne_zero _

/-- Diagonal gauge $D_\alpha(u, v) = (\alpha u, \alpha^{-1} v)$ for five-fold rotation. -/
noncomputable def laxRotGauge (α : ℂ) (v : ℂ × ℂ) : ℂ × ℂ := (α * v.1, α⁻¹ * v.2)

lemma laxRotGauge_def (α : ℂ) (v : ℂ × ℂ) : laxRotGauge α v = (α * v.1, α⁻¹ * v.2) := by rfl

lemma laxDet_laxRotGauge {α : ℂ} (hα : α ≠ 0) (u v : ℂ × ℂ) :
    laxDet (laxRotGauge α u) (laxRotGauge α v) = laxDet u v := by
  simp only [laxDet, laxRotGauge]
  field_simp

lemma laxA_rot_symm {α : ℂ} (hα : α ≠ 0) (hα10 : α ^ 10 = 1) (x y yp ζ : ℂ) (v : ℂ × ℂ) :
    α ^ 4 • laxA x (α ^ 4 * y) (α ^ 6 * yp) (α ^ 4 * ζ) (laxRotGauge α v) =
      laxRotGauge α (laxA (α ^ 2 * x) y yp ζ v) := by
  ext
  · simp only [Prod.smul_fst, smul_eq_mul, laxA, laxRotGauge]
    field_simp
    linear_combination (yp * v.1 + 2 * (ζ ^ 2 + y * ζ + y ^ 2) * v.2) * hα10
  · simp only [Prod.smul_snd, smul_eq_mul, laxA, laxRotGauge]
    field_simp
    linear_combination (2 * (ζ - y) * v.1 - yp * v.2) * hα10

/-- Exact gauge transformation $T(u) = \frac{1}{\sqrt{2}} \begin{pmatrix} u & u \\
u^{-1} & -u^{-1} \end{pmatrix}$ acting on $\mathbb{C} \times \mathbb{C}$. -/
noncomputable def laxGaugeT (u : ℂ) (m : ℂ × ℂ) : ℂ × ℂ :=
  (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * u * (m.1 + m.2),
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * u⁻¹ * (m.1 - m.2))

/-- Inverse of the gauge transformation $T(u)$:
$T(u)^{-1} = \frac{1}{\sqrt{2}} \begin{pmatrix} u^{-1} & u \\ u^{-1} & -u \end{pmatrix}$. -/
noncomputable def laxGaugeTInv (u : ℂ) (v : ℂ × ℂ) : ℂ × ℂ :=
  (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (u⁻¹ * v.1 + u * v.2),
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (u⁻¹ * v.1 - u * v.2))

lemma laxGaugeT_def (u : ℂ) (m : ℂ × ℂ) :
    laxGaugeT u m =
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * u * (m.1 + m.2),
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * u⁻¹ * (m.1 - m.2)) := by rfl

lemma laxGaugeTInv_def (u : ℂ) (v : ℂ × ℂ) :
    laxGaugeTInv u v =
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (u⁻¹ * v.1 + u * v.2),
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (u⁻¹ * v.1 - u * v.2)) := by rfl

private lemma csqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private lemma csqrt2_ne_zero : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'

lemma laxGaugeT_inv_left {u : ℂ} (hu : u ≠ 0) (m : ℂ × ℂ) :
    laxGaugeTInv u (laxGaugeT u m) = m := by
  have h2 := csqrt2_sq
  have h2ne := csqrt2_ne_zero
  ext
  · simp only [laxGaugeTInv, laxGaugeT]
    field_simp
    linear_combination -m.1 * h2
  · simp only [laxGaugeTInv, laxGaugeT]
    field_simp
    linear_combination -m.2 * h2

lemma laxGaugeT_inv_right {u : ℂ} (hu : u ≠ 0) (v : ℂ × ℂ) :
    laxGaugeT u (laxGaugeTInv u v) = v := by
  have h2 := csqrt2_sq
  have h2ne := csqrt2_ne_zero
  ext
  · simp only [laxGaugeT, laxGaugeTInv]
    field_simp
    linear_combination -v.1 * h2
  · simp only [laxGaugeT, laxGaugeTInv]
    field_simp
    linear_combination -u ^ 2 * v.2 * h2

lemma laxDet_laxGaugeT {u : ℂ} (hu : u ≠ 0) (m n : ℂ × ℂ) :
    laxDet (laxGaugeT u m) (laxGaugeT u n) = -laxDet m n := by
  have h2 := csqrt2_sq
  have h2ne := csqrt2_ne_zero
  simp only [laxDet, laxGaugeT]
  field_simp
  linear_combination (m.1 * n.2 - m.2 * n.1) * h2

lemma laxGaugeT_neg (u : ℂ) (m : ℂ × ℂ) : laxGaugeT (-u) m = -laxGaugeT u m := by
  ext <;> simp [laxGaugeT]

lemma laxGaugeT_smul (u c : ℂ) (m : ℂ × ℂ) : laxGaugeT u (c • m) = c • laxGaugeT u m := by
  ext <;> simp [laxGaugeT] <;> ring

/-- Exact WKB phase $\Phi_y(\lambda; u) = u^2 (\frac{4}{5}(\lambda+2y)^2 - 4y(\lambda+2y) + y'')$,
where $u^4 = \lambda + 2y$ and $y'' = 6y^2 - x$. -/
noncomputable def laxPhase (y ypp u ζ : ℂ) : ℂ :=
  u ^ 2 * ((4 / 5 : ℂ) * (ζ + 2 * y) ^ 2 - 4 * y * (ζ + 2 * y) + ypp)

lemma laxPhase_def (y ypp u ζ : ℂ) :
    laxPhase y ypp u ζ =
      u ^ 2 * ((4 / 5 : ℂ) * (ζ + 2 * y) ^ 2 - 4 * y * (ζ + 2 * y) + ypp) := by rfl

/-- Derivative $\Phi_y'(\lambda; u) = 2 u^2 (\lambda - y) + y'' / (2 u^2)$ of `laxPhase`. -/
noncomputable def laxPhaseDeriv (y ypp u ζ : ℂ) : ℂ :=
  2 * u ^ 2 * (ζ - y) + ypp / (2 * u ^ 2)

lemma laxPhaseDeriv_def (y ypp u ζ : ℂ) :
    laxPhaseDeriv y ypp u ζ = 2 * u ^ 2 * (ζ - y) + ypp / (2 * u ^ 2) := by rfl

/-- Off-diagonal $(1, 2)$ entry $q_+(\lambda) = y' - \frac{y''}{2 u^2} - \frac{1}{4(\lambda+2y)}$
of the exact gauge-transformed spectral matrix. -/
noncomputable def laxQPlus (y yp ypp u ζ : ℂ) : ℂ :=
  yp - ypp / (2 * u ^ 2) - 1 / (4 * (ζ + 2 * y))

lemma laxQPlus_def (y yp ypp u ζ : ℂ) :
    laxQPlus y yp ypp u ζ = yp - ypp / (2 * u ^ 2) - 1 / (4 * (ζ + 2 * y)) := by rfl

/-- Off-diagonal $(2, 1)$ entry $q_-(\lambda) = y' + \frac{y''}{2 u^2} - \frac{1}{4(\lambda+2y)}$
of the exact gauge-transformed spectral matrix. -/
noncomputable def laxQMinus (y yp ypp u ζ : ℂ) : ℂ :=
  yp + ypp / (2 * u ^ 2) - 1 / (4 * (ζ + 2 * y))

lemma laxQMinus_def (y yp ypp u ζ : ℂ) :
    laxQMinus y yp ypp u ζ = yp + ypp / (2 * u ^ 2) - 1 / (4 * (ζ + 2 * y)) := by rfl

/-- Exact algebraic gauge identity for the $\lambda$-equation:
when $u^4 = \lambda + 2y$, $u \neq 0$, and $y'' = 6y^2 - x$, if
$m_1' = \gamma' (2 \Phi' m_1 + q_+ m_2)$ and $m_2' = \gamma' q_- m_1$,
then $\psi = e^{-\Phi} T(u) m$ satisfies $\psi' = \gamma' A \psi$. -/
lemma hasDerivAt_lax_gauge_ode {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {x y yp ypp : ℂ} (hpi : ypp = 6 * y ^ 2 - x)
    {γ u φ : 𝕜 → ℂ} {m : 𝕜 → ℂ × ℂ} {t₀ : 𝕜} {γ' : ℂ}
    (hu_ne : u t₀ ≠ 0) (hu4 : (u t₀) ^ 4 = γ t₀ + 2 * y)
    (hu : HasDerivAt u (γ' * u t₀ / (4 * (γ t₀ + 2 * y))) t₀)
    (hφ : HasDerivAt φ (γ' * laxPhaseDeriv y ypp (u t₀) (γ t₀)) t₀)
    (hm1 : HasDerivAt (fun t ↦ (m t).1)
      (γ' * (2 * laxPhaseDeriv y ypp (u t₀) (γ t₀) * (m t₀).1 +
        laxQPlus y yp ypp (u t₀) (γ t₀) * (m t₀).2)) t₀)
    (hm2 : HasDerivAt (fun t ↦ (m t).2)
      (γ' * (laxQMinus y yp ypp (u t₀) (γ t₀) * (m t₀).1)) t₀) :
    HasDerivAt (fun t ↦ Complex.exp (-φ t) • laxGaugeT (u t) (m t))
      (γ' • laxA x y yp (γ t₀) (Complex.exp (-φ t₀) • laxGaugeT (u t₀) (m t₀))) t₀ := by
  have hw_ne : γ t₀ + 2 * y ≠ 0 := by rw [← hu4]; exact pow_ne_zero 4 hu_ne
  have h2ne := csqrt2_ne_zero
  have hexp : HasDerivAt (fun t ↦ Complex.exp (-φ t))
      (Complex.exp (-φ t₀) * -(γ' * laxPhaseDeriv y ypp (u t₀) (γ t₀))) t₀ :=
    hφ.neg.cexp
  have hu_inv : HasDerivAt (fun t ↦ (u t)⁻¹)
      (-(γ' * u t₀ / (4 * (γ t₀ + 2 * y))) / (u t₀) ^ 2) t₀ := hu.inv hu_ne
  have h1 : HasDerivAt (fun t ↦ Complex.exp (-φ t) *
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * u t * ((m t).1 + (m t).2)))
      ((γ' • laxA x y yp (γ t₀) (Complex.exp (-φ t₀) • laxGaugeT (u t₀) (m t₀))).1) t₀ := by
    have hd := hexp.mul (((hu.const_mul (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)).mul (hm1.add hm2)))
    refine hd.congr_deriv ?_
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.mul_apply, Pi.add_apply,
      smul_eq_mul, laxA, laxGaugeT, laxPhaseDeriv, laxQPlus, laxQMinus]
    subst hpi
    field_simp
    have h4 : γ t₀ = (u t₀) ^ 4 - 2 * y := eq_sub_of_add_eq hu4.symm
    rw [h4]; ring
  have h2 : HasDerivAt (fun t ↦ Complex.exp (-φ t) *
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (u t)⁻¹ * ((m t).1 - (m t).2)))
      ((γ' • laxA x y yp (γ t₀) (Complex.exp (-φ t₀) • laxGaugeT (u t₀) (m t₀))).2) t₀ := by
    have hd := hexp.mul (((hu_inv.const_mul (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)).mul (hm1.sub hm2)))
    refine hd.congr_deriv ?_
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.mul_apply, Pi.sub_apply,
      smul_eq_mul, laxA, laxGaugeT, laxPhaseDeriv, laxQPlus, laxQMinus]
    subst hpi
    field_simp
    have h4 : γ t₀ = (u t₀) ^ 4 - 2 * y := eq_sub_of_add_eq hu4.symm
    rw [h4]; ring
  exact h1.prodMk h2

/-- Derivative of `laxPhase` with respect to the spectral parameter $\lambda$ along a
curve $\gamma$. -/
lemma hasDerivAt_laxPhase_lambda {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {y ypp : ℂ} {γ u : 𝕜 → ℂ} {t₀ : 𝕜} {γ' : ℂ}
    (hu_ne : u t₀ ≠ 0) (hu4 : (u t₀) ^ 4 = γ t₀ + 2 * y)
    (hγ : HasDerivAt γ γ' t₀)
    (hu : HasDerivAt u (γ' * u t₀ / (4 * (γ t₀ + 2 * y))) t₀) :
    HasDerivAt (fun t ↦ laxPhase y ypp (u t) (γ t))
      (γ' * laxPhaseDeriv y ypp (u t₀) (γ t₀)) t₀ := by
  have hw_ne : γ t₀ + 2 * y ≠ 0 := by rw [← hu4]; exact pow_ne_zero 4 hu_ne
  have hu2 : HasDerivAt (fun t ↦ (u t) ^ 2)
      (2 * (u t₀) ^ 1 * (γ' * u t₀ / (4 * (γ t₀ + 2 * y)))) t₀ := hu.pow 2
  have hw : HasDerivAt (fun t ↦ γ t + 2 * y) γ' t₀ := hγ.add_const (2 * y)
  have hpoly : HasDerivAt (fun t ↦ (4 / 5 : ℂ) * (γ t + 2 * y) ^ 2 - 4 * y * (γ t + 2 * y) + ypp)
      ((4 / 5 : ℂ) * (2 * (γ t₀ + 2 * y) ^ 1 * γ') - 4 * y * γ') t₀ :=
    (((hw.pow 2).const_mul (4 / 5 : ℂ)).sub (hw.const_mul (4 * y))).add_const ypp
  refine (hu2.mul hpoly).congr_deriv ?_
  simp only [laxPhaseDeriv]
  field_simp
  have h4 : γ t₀ = (u t₀) ^ 4 - 2 * y := eq_sub_of_add_eq hu4.symm
  rw [h4]; ring

/-- Exact $x$-derivative of `laxPhase` for a Painlevé I solution $y(x)$:
$\partial_x \Phi_y(\lambda, x) = -u^2 + y' y'' / u^2$. -/
lemma hasDerivAt_laxPhase_x {y : ℂ → ℂ} {u : ℂ → ℂ} {ζ x₀ : ℂ}
    (hy1 : HasDerivAt y (deriv y x₀) x₀)
    (hy3 : HasDerivAt (fun x ↦ 6 * (y x) ^ 2 - x) (12 * y x₀ * deriv y x₀ - 1) x₀)
    (hu_ne : u x₀ ≠ 0) (hu4 : (u x₀) ^ 4 = ζ + 2 * y x₀)
    (hu : HasDerivAt u (2 * deriv y x₀ * u x₀ / (4 * (ζ + 2 * y x₀))) x₀) :
    HasDerivAt (fun x ↦ laxPhase (y x) (6 * (y x) ^ 2 - x) (u x) ζ)
      (-(u x₀) ^ 2 + deriv y x₀ * (6 * (y x₀) ^ 2 - x₀) / (u x₀) ^ 2) x₀ := by
  have hw_ne : ζ + 2 * y x₀ ≠ 0 := by rw [← hu4]; exact pow_ne_zero 4 hu_ne
  have hu2 : HasDerivAt (fun x ↦ (u x) ^ 2)
      (2 * (u x₀) ^ 1 * (2 * deriv y x₀ * u x₀ / (4 * (ζ + 2 * y x₀)))) x₀ := hu.pow 2
  have hw : HasDerivAt (fun x ↦ ζ + 2 * y x) (2 * deriv y x₀) x₀ :=
    (hy1.const_mul 2).const_add ζ
  have hpoly : HasDerivAt
      (fun x ↦ (4 / 5 : ℂ) * (ζ + 2 * y x) ^ 2 - 4 * y x * (ζ + 2 * y x) + (6 * (y x) ^ 2 - x))
      ((4 / 5 : ℂ) * (2 * (ζ + 2 * y x₀) ^ 1 * (2 * deriv y x₀)) -
        (4 * deriv y x₀ * (ζ + 2 * y x₀) + 4 * y x₀ * (2 * deriv y x₀)) +
        (12 * y x₀ * deriv y x₀ - 1)) x₀ :=
    ((((hw.pow 2).const_mul (4 / 5 : ℂ)).sub ((hy1.const_mul 4).mul hw)).add hy3)
  refine (hu2.mul hpoly).congr_deriv ?_
  field_simp
  have h4 : ζ = (u x₀) ^ 4 - 2 * y x₀ := eq_sub_of_add_eq hu4.symm
  rw [h4]; ring

/-- Exact gauge-transformed $B$-matrix:
$T(u)^{-1} B(\lambda; y) T(u) = \mathrm{diag}(-u^2, u^2)$
when $u^4 = \lambda + 2y$. -/
lemma laxGaugeTInv_laxB_laxGaugeT {y u ζ : ℂ} (hu_ne : u ≠ 0) (hu4 : u ^ 4 = ζ + 2 * y)
    (m : ℂ × ℂ) :
    laxGaugeTInv u (laxB y ζ (laxGaugeT u m)) = (-u ^ 2 * m.1, u ^ 2 * m.2) := by
  have h2 := csqrt2_sq
  have h2ne := csqrt2_ne_zero
  ext
  · simp only [laxGaugeTInv, laxB, laxGaugeT]
    field_simp
    have h4 : ζ = u ^ 4 - 2 * y := eq_sub_of_add_eq hu4.symm
    rw [h4]; linear_combination (u ^ 4 * m.1) * h2
  · simp only [laxGaugeTInv, laxB, laxGaugeT]
    field_simp
    have h4 : ζ = u ^ 4 - 2 * y := eq_sub_of_add_eq hu4.symm
    rw [h4]; linear_combination -(u ^ 4 * m.2) * h2

/-- Exact $y$-derivative of `laxPhase` at fixed $\lambda$ and $x$:
$\frac{\partial}{\partial y} \Phi_y(\lambda) = (6y^2 - x) u^{-2}$. -/
lemma hasDerivAt_laxPhase_y {x ζ : ℂ} {u : ℂ → ℂ} {y₀ : ℂ}
    (hu_ne : u y₀ ≠ 0) (hu4 : (u y₀) ^ 4 = ζ + 2 * y₀)
    (hu : HasDerivAt u (2 * u y₀ / (4 * (ζ + 2 * y₀))) y₀) :
    HasDerivAt (fun y ↦ laxPhase y (6 * y ^ 2 - x) (u y) ζ)
      ((6 * y₀ ^ 2 - x) / (u y₀) ^ 2) y₀ := by
  have hw_ne : ζ + 2 * y₀ ≠ 0 := by rw [← hu4]; exact pow_ne_zero 4 hu_ne
  have hu2 : HasDerivAt (fun y ↦ (u y) ^ 2)
      (2 * (u y₀) ^ 1 * (2 * u y₀ / (4 * (ζ + 2 * y₀)))) y₀ := hu.pow 2
  have hw : HasDerivAt (fun y ↦ ζ + 2 * y) 2 y₀ := by
    simpa using ((hasDerivAt_id y₀).const_mul (2 : ℂ)).const_add ζ
  have hypp : HasDerivAt (fun y ↦ 6 * y ^ 2 - x) (6 * (2 * y₀ ^ 1 * 1)) y₀ :=
    (((hasDerivAt_id y₀).pow 2).const_mul (6 : ℂ)).sub_const x
  have hpoly : HasDerivAt
      (fun y ↦ (4 / 5 : ℂ) * (ζ + 2 * y) ^ 2 - 4 * y * (ζ + 2 * y) + (6 * y ^ 2 - x))
      ((4 / 5 : ℂ) * (2 * (ζ + 2 * y₀) ^ 1 * 2) -
        ((4 * 1) * (ζ + 2 * y₀) + 4 * y₀ * 2) + 6 * (2 * y₀ ^ 1 * 1)) y₀ :=
    ((((hw.pow 2).const_mul (4 / 5 : ℂ)).sub
      (((hasDerivAt_id y₀).const_mul (4 : ℂ)).mul hw)).add hypp)
  refine (hu2.mul hpoly).congr_deriv ?_
  field_simp
  have h4 : ζ = (u y₀) ^ 4 - 2 * y₀ := eq_sub_of_add_eq hu4.symm
  rw [h4]; ring

end LaxAlgebra

/-! ### 2. Global Linear ODE Existence and Uniqueness for the Lax Equation -/

section LinearOdeGlobal

/-- Operator norm bound for `laxA x y yp ζ`. -/
lemma norm_laxA_le (x y yp ζ : ℂ) (v : ℂ × ℂ) :
    ‖laxA x y yp ζ v‖ ≤
      (‖yp‖ + 2 * ‖ζ‖ ^ 2 + 2 * ‖y‖ * ‖ζ‖ + 2 * ‖y‖ ^ 2 + ‖x‖ + 2 * ‖ζ‖ + 2 * ‖y‖) * ‖v‖ := by
  have hv1 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
  have hv2 : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
  rw [Prod.norm_def]
  apply max_le
  · dsimp [laxA]
    have hpoly : ‖2 * ζ ^ 2 + 2 * y * ζ + 2 * y ^ 2 - x‖ ≤
        2 * ‖ζ‖ ^ 2 + 2 * ‖y‖ * ‖ζ‖ + 2 * ‖y‖ ^ 2 + ‖x‖ := by
      calc ‖2 * ζ ^ 2 + 2 * y * ζ + 2 * y ^ 2 - x‖
        _ ≤ ‖2 * ζ ^ 2 + 2 * y * ζ + 2 * y ^ 2‖ + ‖x‖ := norm_sub_le _ _
        _ ≤ ‖2 * ζ ^ 2 + 2 * y * ζ‖ + ‖2 * y ^ 2‖ + ‖x‖ := by gcongr; exact norm_add_le _ _
        _ ≤ ‖2 * ζ ^ 2‖ + ‖2 * y * ζ‖ + ‖2 * y ^ 2‖ + ‖x‖ := by gcongr; exact norm_add_le _ _
        _ = 2 * ‖ζ‖ ^ 2 + 2 * ‖y‖ * ‖ζ‖ + 2 * ‖y‖ ^ 2 + ‖x‖ := by
          simp only [norm_mul, norm_pow, Complex.norm_ofNat]
    calc ‖yp * v.1 + (2 * ζ ^ 2 + 2 * y * ζ + 2 * y ^ 2 - x) * v.2‖
      _ ≤ ‖yp‖ * ‖v.1‖ + ‖2 * ζ ^ 2 + 2 * y * ζ + 2 * y ^ 2 - x‖ * ‖v.2‖ :=
        (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ ‖yp‖ * ‖v‖ + (2 * ‖ζ‖ ^ 2 + 2 * ‖y‖ * ‖ζ‖ + 2 * ‖y‖ ^ 2 + ‖x‖) * ‖v‖ := by
        gcongr
      _ ≤ _ := by
        have hnn : 0 ≤ ‖v‖ := norm_nonneg v
        nlinarith [norm_nonneg ζ, norm_nonneg y]
  · dsimp [laxA]
    have hlin : ‖2 * (ζ - y)‖ ≤ 2 * ‖ζ‖ + 2 * ‖y‖ := by
      rw [norm_mul, Complex.norm_ofNat]
      linarith [norm_sub_le ζ y]
    calc ‖2 * (ζ - y) * v.1 - yp * v.2‖
      _ ≤ ‖2 * (ζ - y)‖ * ‖v.1‖ + ‖yp‖ * ‖v.2‖ :=
        (norm_sub_le _ _).trans (by rw [norm_mul (2 * (ζ - y)), norm_mul yp])
      _ ≤ (2 * ‖ζ‖ + 2 * ‖y‖) * ‖v‖ + ‖yp‖ * ‖v‖ := by gcongr
      _ ≤ _ := by
        have hnn : 0 ≤ ‖v‖ := norm_nonneg v
        have h0 : 0 ≤ 2 * ‖ζ‖ ^ 2 + 2 * ‖y‖ * ‖ζ‖ + 2 * ‖y‖ ^ 2 + ‖x‖ := by positivity
        nlinarith

/-- Uniform Lipschitz constant for `laxA x y yp` on a closed disk of radius `R`. -/
def laxABound (x y yp R : ℝ) : ℝ :=
  yp + 2 * R ^ 2 + 2 * y * R + 2 * y ^ 2 + x + 2 * R + 2 * y + 1

lemma laxABound_def (x y yp R : ℝ) :
    laxABound x y yp R = yp + 2 * R ^ 2 + 2 * y * R + 2 * y ^ 2 + x + 2 * R + 2 * y + 1 := by rfl

lemma laxABound_pos {x y yp R : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hyp : 0 ≤ yp)
    (hR : 0 ≤ R) : 0 < laxABound x y yp R := by
  dsimp [laxABound]; positivity

/-- Uniqueness of solutions of the linear Lax ODE along a real segment $[0, 1]$ via
Grönwall / exponential weighting. -/
lemma lax_ode_unique_segment {x y yp ζ₀ ζ₁ : ℂ} {u v : ℝ → ℂ × ℂ}
    (hu_cont : ContinuousOn u (Icc 0 1)) (hv_cont : ContinuousOn v (Icc 0 1))
    (hu_d : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt u ((ζ₁ - ζ₀) • laxA x y yp (ζ₀ + (t : ℂ) * (ζ₁ - ζ₀)) (u t)) (Icc 0 1) t)
    (hv_d : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt v ((ζ₁ - ζ₀) • laxA x y yp (ζ₀ + (t : ℂ) * (ζ₁ - ζ₀)) (v t)) (Icc 0 1) t)
    (h0 : u 0 = v 0) : ∀ t ∈ Icc (0 : ℝ) 1, u t = v t := by
  let R : ℝ := ‖ζ₀‖ + ‖ζ₁ - ζ₀‖
  let L : ℝ := ‖ζ₁ - ζ₀‖ * laxABound ‖x‖ ‖y‖ ‖yp‖ R + 1
  have hL_pos : 0 < L := by
    dsimp [L]; have := laxABound_pos (norm_nonneg x) (norm_nonneg y) (norm_nonneg yp)
      (add_nonneg (norm_nonneg ζ₀) (norm_nonneg (ζ₁ - ζ₀)))
    positivity
  let d : ℝ → ℂ × ℂ := fun t ↦ u t - v t
  have hd_cont : ContinuousOn d (Icc 0 1) := hu_cont.sub hv_cont
  have hd_d : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt d ((ζ₁ - ζ₀) • laxA x y yp (ζ₀ + (t : ℂ) * (ζ₁ - ζ₀)) (d t))
        (Icc 0 1) t := fun t ht ↦ by
    have h := (hu_d t ht).sub (hv_d t ht)
    rwa [← smul_sub, ← laxA_sub] at h
  have hd_int : ∀ t ∈ Icc (0 : ℝ) 1,
      d t = ∫ s in (0 : ℝ)..t,
        (ζ₁ - ζ₀) • laxA x y yp (ζ₀ + (s : ℂ) * (ζ₁ - ζ₀)) (d s) := by
    intro t ht
    have hcont_rhs : ContinuousOn
        (fun s : ℝ ↦ (ζ₁ - ζ₀) • laxA x y yp (ζ₀ + (s : ℂ) * (ζ₁ - ζ₀)) (d s)) (Icc 0 1) := by
      have hγ : ContinuousOn (fun s : ℝ ↦ ζ₀ + (s : ℂ) * (ζ₁ - ζ₀)) (Icc 0 1) :=
        continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      have h1 : ContinuousOn
          (fun s : ℝ ↦ (laxA x y yp (ζ₀ + (s : ℂ) * (ζ₁ - ζ₀)) (d s)).1) (Icc 0 1) :=
        (continuousOn_const.mul (continuous_fst.comp_continuousOn hd_cont)).add
          (((((continuousOn_const.mul (hγ.pow 2)).add
            (continuousOn_const.mul hγ)).add continuousOn_const).sub continuousOn_const).mul
            (continuous_snd.comp_continuousOn hd_cont))
      have h2 : ContinuousOn
          (fun s : ℝ ↦ (laxA x y yp (ζ₀ + (s : ℂ) * (ζ₁ - ζ₀)) (d s)).2) (Icc 0 1) :=
        ((continuousOn_const.mul (hγ.sub continuousOn_const)).mul
            (continuous_fst.comp_continuousOn hd_cont)).sub
          (continuousOn_const.mul (continuous_snd.comp_continuousOn hd_cont))
      exact (continuousOn_const (c := ζ₁ - ζ₀)).smul (h1.prodMk h2)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hd_cont.mono (Icc_subset_Icc le_rfl ht.2))
      (fun s hs ↦ (hd_d s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt
        (Icc_mem_nhds hs.1 (lt_of_lt_of_le hs.2 ht.2)))
      (hcont_rhs.mono (by
        rw [Set.uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)).intervalIntegrable
    have hd0 : d 0 = 0 := sub_eq_zero.mpr h0
    rw [hd0, sub_zero] at hftc
    exact hftc.symm
  -- Weighted sup norm M = sup_{t ∈ [0,1]} e^{-2 L t} ‖d t‖ satisfies M ≤ (1/2) M
  let w : ℝ → ℝ := fun t ↦ Real.exp (-2 * L * t) * ‖d t‖
  have hw_cont : ContinuousOn w (Icc 0 1) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hd_cont.norm
  obtain ⟨t_max, ht_max, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one) hw_cont
  have hM_le : w t_max ≤ (1 / 2 : ℝ) * w t_max := by
    nth_rw 1 [show w t_max = Real.exp (-2 * L * t_max) * ‖d t_max‖ from rfl]
    rw [hd_int t_max ht_max]
    have hbound : ‖∫ s in (0 : ℝ)..t_max,
        (ζ₁ - ζ₀) • laxA x y yp (ζ₀ + (s : ℂ) * (ζ₁ - ζ₀)) (d s)‖ ≤
        ∫ s in (0 : ℝ)..t_max, L * (Real.exp (2 * L * s) * w t_max) := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht_max.1 ?_
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          continuous_const).const_mul L).continuousOn.intervalIntegrable
      filter_upwards with s hs
      have hs_icc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans ht_max.2⟩
      have hγ_le : ‖ζ₀ + (s : ℂ) * (ζ₁ - ζ₀)‖ ≤ R := by
        calc ‖ζ₀ + (s : ℂ) * (ζ₁ - ζ₀)‖
          _ ≤ ‖ζ₀‖ + ‖(s : ℂ) * (ζ₁ - ζ₀)‖ := norm_add_le _ _
          _ = ‖ζ₀‖ + s * ‖ζ₁ - ζ₀‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs_icc.1]
          _ ≤ ‖ζ₀‖ + 1 * ‖ζ₁ - ζ₀‖ := by gcongr; exact hs_icc.2
          _ = R := by dsimp [R]; ring
      have hA_le := norm_laxA_le x y yp (ζ₀ + (s : ℂ) * (ζ₁ - ζ₀)) (d s)
      have hA_R : ‖yp‖ + 2 * ‖ζ₀ + (s : ℂ) * (ζ₁ - ζ₀)‖ ^ 2 +
            2 * ‖y‖ * ‖ζ₀ + (s : ℂ) * (ζ₁ - ζ₀)‖ + 2 * ‖y‖ ^ 2 + ‖x‖ +
            2 * ‖ζ₀ + (s : ℂ) * (ζ₁ - ζ₀)‖ + 2 * ‖y‖ ≤
          laxABound ‖x‖ ‖y‖ ‖yp‖ R := by
        dsimp [laxABound]
        have hsq : ‖ζ₀ + (s : ℂ) * (ζ₁ - ζ₀)‖ ^ 2 ≤ R ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hγ_le 2
        nlinarith [norm_nonneg y]
      have hds_le : ‖d s‖ ≤ Real.exp (2 * L * s) * w t_max := by
        have h1 : Real.exp (-2 * L * s) * ‖d s‖ ≤ w t_max := hmax hs_icc
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (2 * L * s)).le
        have hexp : Real.exp (2 * L * s) * Real.exp (-2 * L * s) = 1 := by
          rw [← Real.exp_add]; simp
        calc ‖d s‖ = (Real.exp (2 * L * s) * Real.exp (-2 * L * s)) * ‖d s‖ := by rw [hexp, one_mul]
          _ = Real.exp (2 * L * s) * (Real.exp (-2 * L * s) * ‖d s‖) := by ring
          _ ≤ Real.exp (2 * L * s) * w t_max := h2
      calc ‖(ζ₁ - ζ₀) • laxA x y yp (ζ₀ + (s : ℂ) * (ζ₁ - ζ₀)) (d s)‖
        _ = ‖ζ₁ - ζ₀‖ * ‖laxA x y yp (ζ₀ + (s : ℂ) * (ζ₁ - ζ₀)) (d s)‖ := norm_smul _ _
        _ ≤ ‖ζ₁ - ζ₀‖ * (laxABound ‖x‖ ‖y‖ ‖yp‖ R * ‖d s‖) := by
          gcongr; exact hA_le.trans (mul_le_mul_of_nonneg_right hA_R (norm_nonneg _))
        _ ≤ L * ‖d s‖ := by
          have : ‖ζ₁ - ζ₀‖ * laxABound ‖x‖ ‖y‖ ‖yp‖ R ≤ L := by dsimp [L]; linarith
          calc ‖ζ₁ - ζ₀‖ * (laxABound ‖x‖ ‖y‖ ‖yp‖ R * ‖d s‖)
            _ = (‖ζ₁ - ζ₀‖ * laxABound ‖x‖ ‖y‖ ‖yp‖ R) * ‖d s‖ := by ring
            _ ≤ L * ‖d s‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
        _ ≤ L * (Real.exp (2 * L * s) * w t_max) := mul_le_mul_of_nonneg_left hds_le hL_pos.le
    have hint_eval : ∫ s in (0 : ℝ)..t_max, L * (Real.exp (2 * L * s) * w t_max) =
        (1 / 2 : ℝ) * (Real.exp (2 * L * t_max) - 1) * w t_max := by
      have hderiv : ∀ s ∈ uIcc (0 : ℝ) t_max,
          HasDerivAt (fun r ↦ (1 / 2 : ℝ) * Real.exp (2 * L * r) * w t_max)
            (L * (Real.exp (2 * L * s) * w t_max)) s := fun s _ ↦ by
        have h := (((hasDerivAt_id s).const_mul (2 * L)).exp.const_mul (1 / 2 : ℝ)).mul_const
          (w t_max)
        refine h.congr_deriv ?_; simp only [id_eq]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          continuous_const).const_mul L).continuousOn.intervalIntegrable)]
      simp; ring
    have hw_nn : 0 ≤ w t_max := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    have hexp_c : Real.exp (-2 * L * t_max) * Real.exp (2 * L * t_max) = 1 := by
      rw [← Real.exp_add]; simp
    calc Real.exp (-2 * L * t_max) *
          ‖∫ s in (0 : ℝ)..t_max, (ζ₁ - ζ₀) • laxA x y yp (ζ₀ + (s : ℂ) * (ζ₁ - ζ₀)) (d s)‖
      _ ≤ Real.exp (-2 * L * t_max) *
          ((1 / 2 : ℝ) * (Real.exp (2 * L * t_max) - 1) * w t_max) := by
        rw [← hint_eval]; exact mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
      _ = (1 / 2 : ℝ) * (1 - Real.exp (-2 * L * t_max)) * w t_max := by
        calc Real.exp (-2 * L * t_max) *
              ((1 / 2 : ℝ) * (Real.exp (2 * L * t_max) - 1) * w t_max)
          _ = (1 / 2 : ℝ) * (Real.exp (-2 * L * t_max) * Real.exp (2 * L * t_max) -
                Real.exp (-2 * L * t_max)) * w t_max := by ring
          _ = (1 / 2 : ℝ) * (1 - Real.exp (-2 * L * t_max)) * w t_max := by rw [hexp_c]
      _ ≤ (1 / 2 : ℝ) * 1 * w t_max := by
        gcongr; linarith [Real.exp_pos (-2 * L * t_max)]
      _ = (1 / 2 : ℝ) * w t_max := by ring
  have hw_zero : w t_max = 0 := by
    have hw_nn : 0 ≤ w t_max := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    linarith
  intro t ht
  have hwt : w t = 0 := le_antisymm ((hmax ht).trans hw_zero.le)
    (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  have hd0 : ‖d t‖ = 0 := (mul_eq_zero.mp hwt).resolve_left (Real.exp_pos _).ne'
  exact sub_eq_zero.mp (norm_eq_zero.mp hd0)

/-- Taylor-series coefficients $c_n$ for $\partial_\lambda \psi = A(\lambda; x, y, y')\psi$
centered at $\lambda_0$ with $c_0 = v_0$. -/
private noncomputable def laxTaylorCoeff (x y yp ζ₀ : ℂ) (v₀ : ℂ × ℂ) : ℕ → ℂ × ℂ
  | 0 => v₀
  | 1 => laxA x y yp ζ₀ v₀
  | 2 =>
    let c0 := v₀
    let c1 := laxA x y yp ζ₀ v₀
    (2 : ℂ)⁻¹ • (laxA x y yp ζ₀ c1 + ((4 * ζ₀ + 2 * y) * c0.2, 2 * c0.1))
  | n + 3 =>
    let c2 := laxTaylorCoeff x y yp ζ₀ v₀ (n + 2)
    let c1 := laxTaylorCoeff x y yp ζ₀ v₀ (n + 1)
    let c0 := laxTaylorCoeff x y yp ζ₀ v₀ n
    ((n + 3 : ℂ))⁻¹ •
      (laxA x y yp ζ₀ c2 + ((4 * ζ₀ + 2 * y) * c1.2, 2 * c1.1) + (2 * c0.2, 0))

private lemma laxA_shift (x y yp ζ₀ z : ℂ) (v : ℂ × ℂ) :
    laxA x y yp (ζ₀ + z) v =
      laxA x y yp ζ₀ v + z • ((4 * ζ₀ + 2 * y) * v.2, 2 * v.1) + z ^ 2 • (2 * v.2, 0) := by
  ext <;> simp [laxA] <;> ring

private lemma laxTaylorCoeff_norm_bound (x y yp ζ₀ : ℂ) (v₀ : ℂ × ℂ) (R : ℝ) (hR : 1 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ‖laxTaylorCoeff x y yp ζ₀ v₀ n‖ * (2 * R) ^ n ≤ K := by
  let A₀B : ℝ := laxABound ‖x‖ ‖y‖ ‖yp‖ ‖ζ₀‖
  let A₁B : ℝ := 4 * ‖ζ₀‖ + 2 * ‖y‖ + 2
  let M : ℝ := max (max A₀B A₁B) 2
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  let N₀ : ℕ := Nat.ceil (M * (2 * R + (2 * R) ^ 2 + (2 * R) ^ 3)) + 3
  let S : Finset ℕ := Finset.range (N₀ + 1)
  let f : ℕ → ℝ := fun k ↦ ‖laxTaylorCoeff x y yp ζ₀ v₀ k‖ * (2 * R) ^ k
  let K : ℝ := S.sup' ⟨0, Finset.mem_range.mpr (by positivity)⟩ f
  have hK_nn : 0 ≤ K := by
    have h0 : f 0 ≤ K := Finset.le_sup' f (Finset.mem_range.mpr (by positivity))
    have hf0 : 0 ≤ f 0 := by dsimp [f]; positivity
    exact hf0.trans h0
  refine ⟨K, hK_nn, fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hlt : n ≤ N₀
    · exact Finset.le_sup' f (Finset.mem_range.mpr (Nat.lt_succ_of_le hlt))
    · have hge : N₀ + 1 ≤ n := by omega
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      have hm_ge : M * (2 * R + (2 * R) ^ 2 + (2 * R) ^ 3) ≤ ((m + 3 : ℕ) : ℝ) := by
        have h1 : (N₀ : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast (show N₀ ≤ m + 3 by omega)
        have h2 : M * (2 * R + (2 * R) ^ 2 + (2 * R) ^ 3) ≤ (N₀ : ℝ) := by
          dsimp [N₀]
          have := Nat.le_ceil (M * (2 * R + (2 * R) ^ 2 + (2 * R) ^ 3))
          push_cast; linarith
        exact h2.trans h1
      have h2R_pos : 0 < 2 * R := by linarith
      have hc2 := ih (m + 2) (by omega)
      have hc1 := ih (m + 1) (by omega)
      have hc0 := ih m (by omega)
      let c2 := laxTaylorCoeff x y yp ζ₀ v₀ (m + 2)
      let c1 := laxTaylorCoeff x y yp ζ₀ v₀ (m + 1)
      let c0 := laxTaylorCoeff x y yp ζ₀ v₀ m
      have hA0 : ‖laxA x y yp ζ₀ c2‖ ≤ M * ‖c2‖ := by
        have h1 := norm_laxA_le x y yp ζ₀ c2
        have h2 : ‖yp‖ + 2 * ‖ζ₀‖ ^ 2 + 2 * ‖y‖ * ‖ζ₀‖ + 2 * ‖y‖ ^ 2 + ‖x‖ + 2 * ‖ζ₀‖ + 2 * ‖y‖ ≤
            A₀B := by dsimp [A₀B, laxABound]; linarith
        exact h1.trans (mul_le_mul_of_nonneg_right
          (h2.trans ((le_max_left _ _).trans (le_max_left _ _))) (norm_nonneg _))
      have hA1 : ‖((4 * ζ₀ + 2 * y) * c1.2, (2 : ℂ) * c1.1)‖ ≤ M * ‖c1‖ := by
        have hle : A₁B ≤ M := (le_max_right _ _).trans (le_max_left _ _)
        rw [Prod.norm_def]
        apply max_le
        · calc ‖(4 * ζ₀ + 2 * y) * c1.2‖
            _ = ‖4 * ζ₀ + 2 * y‖ * ‖c1.2‖ := norm_mul _ _
            _ ≤ (4 * ‖ζ₀‖ + 2 * ‖y‖) * ‖c1‖ := by
              gcongr
              · calc ‖4 * ζ₀ + 2 * y‖ ≤ ‖4 * ζ₀‖ + ‖2 * y‖ := norm_add_le _ _
                  _ = 4 * ‖ζ₀‖ + 2 * ‖y‖ := by simp
              · exact norm_snd_le c1
            _ ≤ M * ‖c1‖ := by
              have : 4 * ‖ζ₀‖ + 2 * ‖y‖ ≤ A₁B := by dsimp [A₁B]; linarith
              exact mul_le_mul_of_nonneg_right (this.trans hle) (norm_nonneg _)
        · calc ‖(2 : ℂ) * c1.1‖ = 2 * ‖c1.1‖ := by rw [norm_mul, Complex.norm_ofNat]
            _ ≤ 2 * ‖c1‖ := by gcongr; exact norm_fst_le c1
            _ ≤ M * ‖c1‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
      have hA2 : ‖((2 : ℂ) * c0.2, (0 : ℂ))‖ ≤ M * ‖c0‖ := by
        rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
        calc ‖(2 : ℂ) * c0.2‖ = 2 * ‖c0.2‖ := by rw [norm_mul, Complex.norm_ofNat]
          _ ≤ 2 * ‖c0‖ := by gcongr; exact norm_snd_le c0
          _ ≤ M * ‖c0‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
      have hrec : ‖laxTaylorCoeff x y yp ζ₀ v₀ (m + 3)‖ ≤
          ((m + 3 : ℕ) : ℝ)⁻¹ * (M * ‖c2‖ + M * ‖c1‖ + M * ‖c0‖) := by
        rw [laxTaylorCoeff, norm_smul, norm_inv]
        have hnc : ‖((m : ℂ) + 3)‖ = ((m + 3 : ℕ) : ℝ) := by
          have : (m : ℂ) + 3 = (((m + 3 : ℕ) : ℝ) : ℂ) := by push_cast; ring
          rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        rw [hnc]
        gcongr
        calc ‖laxA x y yp ζ₀ c2 + ((4 * ζ₀ + 2 * y) * c1.2, 2 * c1.1) + (2 * c0.2, (0 : ℂ))‖
          _ ≤ ‖laxA x y yp ζ₀ c2 + ((4 * ζ₀ + 2 * y) * c1.2, 2 * c1.1)‖ +
                ‖(2 * c0.2, (0 : ℂ))‖ := norm_add_le _ _
          _ ≤ ‖laxA x y yp ζ₀ c2‖ + ‖((4 * ζ₀ + 2 * y) * c1.2, 2 * c1.1)‖ +
                ‖(2 * c0.2, (0 : ℂ))‖ := by gcongr; exact norm_add_le _ _
          _ ≤ M * ‖c2‖ + M * ‖c1‖ + M * ‖c0‖ := by linarith
      have hm3_pos : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := by positivity
      calc ‖laxTaylorCoeff x y yp ζ₀ v₀ (m + 3)‖ * (2 * R) ^ (m + 3)
        _ ≤ (((m + 3 : ℕ) : ℝ)⁻¹ * (M * ‖c2‖ + M * ‖c1‖ + M * ‖c0‖)) * (2 * R) ^ (m + 3) :=
          mul_le_mul_of_nonneg_right hrec (by positivity)
        _ = ((m + 3 : ℕ) : ℝ)⁻¹ * M *
            (2 * R * (‖c2‖ * (2 * R) ^ (m + 2)) +
             (2 * R) ^ 2 * (‖c1‖ * (2 * R) ^ (m + 1)) +
             (2 * R) ^ 3 * (‖c0‖ * (2 * R) ^ m)) := by ring
        _ ≤ ((m + 3 : ℕ) : ℝ)⁻¹ * M *
            (2 * R * K + (2 * R) ^ 2 * K + (2 * R) ^ 3 * K) := by
          gcongr
        _ = (M * (2 * R + (2 * R) ^ 2 + (2 * R) ^ 3) / ((m + 3 : ℕ) : ℝ)) * K := by ring
        _ ≤ 1 * K := by
          gcongr
          exact (div_le_one hm3_pos).mpr hm_ge
        _ = K := one_mul K

/-- Global existence and uniqueness of the entire fundamental flow $\psi(\lambda)$ of
$\partial_\lambda \psi = A(\lambda; x, y, y')\psi$ with $\psi(\lambda_0) = v_0$. -/
theorem existsUnique_lax_entire (x y yp ζ₀ : ℂ) (v₀ : ℂ × ℂ) :
    ∃! ψ : ℂ → ℂ × ℂ, ψ ζ₀ = v₀ ∧ ∀ ζ : ℂ, HasDerivAt ψ (laxA x y yp ζ (ψ ζ)) ζ := by
  let c := laxTaylorCoeff x y yp ζ₀ v₀
  let ψ : ℂ → ℂ × ℂ := fun ζ ↦ ∑' n : ℕ, (ζ - ζ₀) ^ n • c n
  have hψ0 : ψ ζ₀ = v₀ := by
    dsimp [ψ]
    rw [tsum_eq_single 0]
    · simp [c, laxTaylorCoeff]
    · intro n hn; simp [zero_pow hn]
  have hψ_deriv : ∀ ζ : ℂ, HasDerivAt ψ (laxA x y yp ζ (ψ ζ)) ζ := by
    intro ζ
    let R : ℝ := max 1 (‖ζ - ζ₀‖ + 1)
    have hR1 : 1 ≤ R := le_max_left _ _
    have hζ_lt : ‖ζ - ζ₀‖ < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    obtain ⟨K, hK_nn, hK⟩ := laxTaylorCoeff_norm_bound x y yp ζ₀ v₀ R hR1
    have hterm_le : ∀ (w : ℂ) (n : ℕ), ‖w - ζ₀‖ ≤ R →
        ‖(w - ζ₀) ^ n • c n‖ ≤ K * (1 / 2 : ℝ) ^ n := fun w n hw ↦ by
      rw [norm_smul, norm_pow]
      have h2R_pos : 0 < 2 * R := by linarith
      calc ‖w - ζ₀‖ ^ n * ‖c n‖
        _ ≤ R ^ n * ‖c n‖ := by gcongr
        _ = (‖c n‖ * (2 * R) ^ n) * (1 / 2 : ℝ) ^ n := by
          have h2r : (2 * R) ^ n * (1 / 2 : ℝ) ^ n = R ^ n := by rw [← mul_pow]; congr 1; ring
          rw [mul_assoc, h2r, mul_comm]
        _ ≤ K * (1 / 2 : ℝ) ^ n := by gcongr; exact hK n
    have hsumm_c : ∀ w : ℂ, ‖w - ζ₀‖ ≤ R → Summable (fun n : ℕ ↦ (w - ζ₀) ^ n • c n) :=
      fun w hw ↦ Summable.of_norm_bounded (g := fun n : ℕ ↦ K * (1 / 2 : ℝ) ^ n)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left K)
        (fun n ↦ hterm_le w n hw)
    -- Termwise differentiation on Metric.ball ζ₀ R
    let u : ℕ → ℝ := fun n ↦ (n : ℝ) * K * (1 / 2 : ℝ) ^ n / R
    have hu_summ : Summable u := by
      have h1 : Summable (fun n : ℕ ↦ (n : ℝ) * (1 / 2 : ℝ) ^ n) :=
        Summable.of_nonneg_of_le (fun _ ↦ by positivity)
          (fun n ↦ by
            simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))
          (summable_choose_mul_geometric_of_norm_lt_one 1 (r := (1 / 2 : ℝ))
            (by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num))
      have h2 := (h1.mul_right K).div_const R
      exact h2.congr fun n ↦ by dsimp [u]; ring
    have hderiv_tsum : HasDerivAt ψ
        (∑' n : ℕ, ((n : ℂ) * (ζ - ζ₀) ^ (n - 1)) • c n) ζ := by
      have hopen : IsOpen (Metric.ball ζ₀ R) := Metric.isOpen_ball
      have hζ_mem : ζ ∈ Metric.ball ζ₀ R := by simpa [Metric.mem_ball, dist_eq_norm] using hζ_lt
      refine hasDerivAt_tsum_of_isPreconnected (g := fun n w ↦ (w - ζ₀) ^ n • c n)
        (g' := fun n w ↦ ((n : ℂ) * (w - ζ₀) ^ (n - 1)) • c n)
        hu_summ hopen (convex_ball ζ₀ R).isPreconnected ?_ ?_
        (Metric.mem_ball_self (by linarith)) (hsumm_c ζ₀ (by simp; linarith)) hζ_mem
      · intro n w _
        have hp := ((hasDerivAt_id w).sub_const ζ₀).pow n
        exact (hp.smul_const (c n)).congr_deriv (by simp)
      · intro n w hw
        have hw_le : ‖w - ζ₀‖ ≤ R := by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hw).le
        cases n with
        | zero => simp [u]
        | succ k =>
          simp only [Nat.add_sub_cancel, norm_smul, norm_mul, norm_pow, Complex.norm_natCast]
          have h2R_pos : 0 < 2 * R := by linarith
          calc ((k + 1 : ℕ) : ℝ) * ‖w - ζ₀‖ ^ k * ‖c (k + 1)‖
            _ ≤ ((k + 1 : ℕ) : ℝ) * R ^ k * ‖c (k + 1)‖ := by gcongr
            _ = ((k + 1 : ℕ) : ℝ) * (‖c (k + 1)‖ * (2 * R) ^ (k + 1)) *
                  (1 / 2 : ℝ) ^ (k + 1) / R := by
              have h2r : (2 * R) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 1) = R ^ (k + 1) := by
                rw [← mul_pow]; congr 1; ring
              have hRne : R ≠ 0 := by linarith
              calc ((k + 1 : ℕ) : ℝ) * R ^ k * ‖c (k + 1)‖
                _ = ((k + 1 : ℕ) : ℝ) * ‖c (k + 1)‖ * (R ^ (k + 1)) / R := by
                  rw [pow_succ]; field_simp
                _ = _ := by rw [← h2r]; ring
            _ ≤ ((k + 1 : ℕ) : ℝ) * K * (1 / 2 : ℝ) ^ (k + 1) / R := by gcongr; exact hK (k + 1)
    refine hderiv_tsum.congr_deriv ?_
    -- Shift index by 1 and expand using the recurrence for c (n + 1)
    have hs_deriv : Summable (fun n : ℕ ↦ ((n : ℂ) * (ζ - ζ₀) ^ (n - 1)) • c n) := by
      refine Summable.of_norm_bounded hu_summ fun n ↦ ?_
      cases n with
      | zero => simp [u]
      | succ k =>
        simp only [Nat.add_sub_cancel, norm_smul, norm_mul, norm_pow, Complex.norm_natCast]
        have h2R_pos : 0 < 2 * R := by linarith
        calc ((k + 1 : ℕ) : ℝ) * ‖ζ - ζ₀‖ ^ k * ‖c (k + 1)‖
          _ ≤ ((k + 1 : ℕ) : ℝ) * R ^ k * ‖c (k + 1)‖ := by gcongr
          _ = ((k + 1 : ℕ) : ℝ) * (‖c (k + 1)‖ * (2 * R) ^ (k + 1)) *
                (1 / 2 : ℝ) ^ (k + 1) / R := by
            have h2r : (2 * R) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 1) = R ^ (k + 1) := by
              rw [← mul_pow]; congr 1; ring
            have hRne : R ≠ 0 := by linarith
            calc ((k + 1 : ℕ) : ℝ) * R ^ k * ‖c (k + 1)‖
              _ = ((k + 1 : ℕ) : ℝ) * ‖c (k + 1)‖ * (R ^ (k + 1)) / R := by
                rw [pow_succ]; field_simp
              _ = _ := by rw [← h2r]; ring
          _ ≤ ((k + 1 : ℕ) : ℝ) * K * (1 / 2 : ℝ) ^ (k + 1) / R := by gcongr; exact hK (k + 1)
    rw [hs_deriv.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_smul, zero_add, Nat.add_sub_cancel]
    -- Apply continuous linear map laxA x y yp ζ to ψ ζ = ∑' n, (ζ - ζ₀)^n • c n
    let z := ζ - ζ₀
    have hζ_eq : ζ = ζ₀ + z := by dsimp [z]; ring
    have hs0 : Summable (fun n : ℕ ↦ z ^ n • c n) := hsumm_c ζ hζ_lt.le
    let L0 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
      LinearMap.mkContinuous
        { toFun := laxA x y yp ζ₀
          map_add' := laxA_add x y yp ζ₀
          map_smul' := fun r v ↦ laxA_smul x y yp ζ₀ r v }
        (laxABound ‖x‖ ‖y‖ ‖yp‖ ‖ζ₀‖)
        (fun v ↦ (norm_laxA_le x y yp ζ₀ v).trans
          (mul_le_mul_of_nonneg_right (by dsimp [laxABound]; linarith) (norm_nonneg _)))
    let L1 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
      LinearMap.mkContinuous
        { toFun := fun v ↦ ((4 * ζ₀ + 2 * y) * v.2, 2 * v.1)
          map_add' := fun u v ↦ by ext <;> simp <;> ring
          map_smul' := fun r v ↦ by ext <;> simp <;> ring }
        (4 * ‖ζ₀‖ + 2 * ‖y‖ + 2)
        (fun v ↦ by
          rw [Prod.norm_def]; apply max_le
          · calc ‖(4 * ζ₀ + 2 * y) * v.2‖ = ‖4 * ζ₀ + 2 * y‖ * ‖v.2‖ := norm_mul _ _
              _ ≤ (4 * ‖ζ₀‖ + 2 * ‖y‖) * ‖v‖ := by
                gcongr
                · calc ‖4 * ζ₀ + 2 * y‖ ≤ ‖4 * ζ₀‖ + ‖2 * y‖ := norm_add_le _ _
                    _ = 4 * ‖ζ₀‖ + 2 * ‖y‖ := by simp
                · exact norm_snd_le v
              _ ≤ (4 * ‖ζ₀‖ + 2 * ‖y‖ + 2) * ‖v‖ := by nlinarith [norm_nonneg v]
          · calc ‖(2 : ℂ) * v.1‖ = 2 * ‖v.1‖ := by rw [norm_mul, Complex.norm_ofNat]
              _ ≤ 2 * ‖v‖ := by gcongr; exact norm_fst_le v
              _ ≤ (4 * ‖ζ₀‖ + 2 * ‖y‖ + 2) * ‖v‖ := by
                nlinarith [norm_nonneg v, norm_nonneg ζ₀, norm_nonneg y])
    let L2 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
      LinearMap.mkContinuous
        { toFun := fun v ↦ (2 * v.2, 0)
          map_add' := fun u v ↦ by ext <;> simp; ring
          map_smul' := fun r v ↦ by ext <;> simp; ring }
        2
        (fun v ↦ by
          dsimp; rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _),
            norm_mul, Complex.norm_ofNat]
          gcongr; exact norm_snd_le v)
    have hA_eq : laxA x y yp ζ (ψ ζ) = L0 (ψ ζ) + z • L1 (ψ ζ) + z ^ 2 • L2 (ψ ζ) := by
      rw [hζ_eq, laxA_shift]; rfl
    rw [hA_eq]
    have hL0_sum : L0 (ψ ζ) = ∑' n : ℕ, z ^ n • L0 (c n) := by
      dsimp [ψ]; rw [L0.map_tsum hs0]; congr 1; funext n; exact L0.map_smul (z ^ n) (c n)
    have hL1_sum : z • L1 (ψ ζ) = ∑' n : ℕ, z ^ (n + 1) • L1 (c n) := by
      dsimp [ψ]; rw [L1.map_tsum hs0, ← (L1.summable hs0).tsum_const_smul z]
      congr 1; funext n; rw [L1.map_smul, smul_smul, pow_succ']
    have hL2_sum : z ^ 2 • L2 (ψ ζ) = ∑' n : ℕ, z ^ (n + 2) • L2 (c n) := by
      dsimp [ψ]; rw [L2.map_tsum hs0, ← (L2.summable hs0).tsum_const_smul (z ^ 2)]
      congr 1; funext n; rw [L2.map_smul, smul_smul]; congr 1; ring
    have hsL0 : Summable (fun n : ℕ ↦ z ^ n • L0 (c n)) :=
      (L0.summable hs0).congr fun n ↦ L0.map_smul (z ^ n) (c n)
    have hsL1 : Summable (fun n : ℕ ↦ z ^ (n + 1) • L1 (c n)) :=
      ((L1.summable hs0).const_smul z).congr fun n ↦ by rw [L1.map_smul, smul_smul, pow_succ']
    have hsL2 : Summable (fun n : ℕ ↦ z ^ (n + 2) • L2 (c n)) :=
      ((L2.summable hs0).const_smul (z ^ 2)).congr fun n ↦ by
        rw [L2.map_smul, smul_smul]; congr 1; ring
    have hshift : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℂ) * z ^ n) • c (n + 1)) :=
      (summable_nat_add_iff 1).mpr hs_deriv
    -- Split first two terms of LHS and RHS and compare from n + 2 onward
    rw [hshift.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hshift).tsum_eq_zero_add]
    rw [hL0_sum, hL1_sum, hL2_sum]
    rw [hsL0.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsL0).tsum_eq_zero_add]
    rw [hsL1.tsum_eq_zero_add]
    have htail :
        (∑' n : ℕ, ((((n + 2 : ℕ) + 1 : ℕ) : ℂ) * z ^ (n + 2)) • c (n + 3)) =
        (∑' n : ℕ, z ^ (n + 2) • L0 (c (n + 2))) +
        (∑' n : ℕ, z ^ (n + 2) • L1 (c (n + 1))) +
        (∑' n : ℕ, z ^ (n + 2) • L2 (c n)) := by
      have hA := (summable_nat_add_iff 2).mpr hsL0
      have hB := (summable_nat_add_iff 1).mpr hsL1
      rw [← hA.tsum_add hB, ← (hA.add hB).tsum_add hsL2]
      congr 1; funext n
      have hc3 : (((n + 3 : ℕ) : ℂ)) • c (n + 3) = L0 (c (n + 2)) + L1 (c (n + 1)) + L2 (c n) := by
        dsimp [c, laxTaylorCoeff, L0, L1, L2]
        rw [smul_smul]
        have hne : ((n + 3 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have : ((n + 3 : ℕ) : ℂ) * ((n : ℂ) + 3)⁻¹ = 1 := by
          have heq : ((n + 3 : ℕ) : ℂ) = (n : ℂ) + 3 := by push_cast; ring
          rw [heq, mul_inv_cancel₀ (by rw [← heq]; exact hne)]
        rw [this, one_smul]
      calc ((((n + 2 : ℕ) + 1 : ℕ) : ℂ) * z ^ (n + 2)) • c (n + 3)
        _ = z ^ (n + 2) • (((n + 3 : ℕ) : ℂ) • c (n + 3)) := by rw [smul_smul, mul_comm]
        _ = z ^ (n + 2) • (L0 (c (n + 2)) + L1 (c (n + 1)) + L2 (c n)) := by rw [hc3]
        _ = z ^ (n + 2) • L0 (c (n + 2)) + z ^ (n + 2) • L1 (c (n + 1)) +
              z ^ (n + 2) • L2 (c n) := by rw [smul_add, smul_add]
    have hterm0 : (((0 + 1 : ℕ) : ℂ) * z ^ 0) • c 1 = z ^ 0 • L0 (c 0) := by
      simp [c, laxTaylorCoeff, L0]
    have hterm1 : ((((0 + 1 : ℕ) + 1 : ℕ) : ℂ) * z ^ 1) • c 2 =
        z ^ 1 • L0 (c 1) + z ^ 1 • L1 (c 0) := by
      have hc2 : (2 : ℂ) • c 2 = L0 (c 1) + L1 (c 0) := by
        dsimp [c, laxTaylorCoeff, L0, L1]
        rw [smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
      calc ((((0 + 1 : ℕ) + 1 : ℕ) : ℂ) * z ^ 1) • c 2
        _ = z ^ 1 • ((2 : ℂ) • c 2) := by rw [smul_smul]; congr 1; push_cast; ring
        _ = z ^ 1 • (L0 (c 1) + L1 (c 0)) := by rw [hc2]
        _ = z ^ 1 • L0 (c 1) + z ^ 1 • L1 (c 0) := smul_add _ _ _
    rw [hterm0, hterm1, htail]; abel
  refine ⟨ψ, ⟨hψ0, hψ_deriv⟩, ?_⟩
  rintro φ ⟨hφ0, hφ_d⟩
  funext ζ
  have hseg := lax_ode_unique_segment (x := x) (y := y) (yp := yp) (ζ₀ := ζ₀) (ζ₁ := ζ)
    (u := fun t : ℝ ↦ φ (ζ₀ + (t : ℂ) * (ζ - ζ₀)))
    (v := fun t : ℝ ↦ ψ (ζ₀ + (t : ℂ) * (ζ - ζ₀)))
    (fun t _ ↦ ((hφ_d _).continuousAt.comp
      (continuousAt_const.add
        (Complex.continuous_ofReal.continuousAt.mul continuousAt_const))).continuousWithinAt)
    (fun t _ ↦ ((hψ_deriv _).continuousAt.comp
      (continuousAt_const.add
        (Complex.continuous_ofReal.continuousAt.mul continuousAt_const))).continuousWithinAt)
    (fun t _ ↦ by
      have hγ : HasDerivAt (fun s : ℝ ↦ ζ₀ + (s : ℂ) * (ζ - ζ₀)) (ζ - ζ₀) t := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (ζ - ζ₀)).const_add ζ₀
      have h := ((hφ_d (ζ₀ + (t : ℂ) * (ζ - ζ₀))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
        t hγ
      simpa [Function.comp_def, smul_eq_mul] using h.hasDerivWithinAt)
    (fun t _ ↦ by
      have hγ : HasDerivAt (fun s : ℝ ↦ ζ₀ + (s : ℂ) * (ζ - ζ₀)) (ζ - ζ₀) t := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (ζ - ζ₀)).const_add ζ₀
      have h := ((hψ_deriv (ζ₀ + (t : ℂ) * (ζ - ζ₀))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
        t hγ
      simpa [Function.comp_def, smul_eq_mul] using h.hasDerivWithinAt)
    (by simp [hφ0, hψ0])
  have h1 := hseg 1 (right_mem_Icc.mpr zero_le_one)
  simpa using h1

/-- The unique entire solution `laxFlow x y yp ζ₀ v₀ : ℂ → ℂ × ℂ` of
$\partial_\lambda \psi = A(\lambda; x, y, y')\psi$ with $\psi(\lambda_0) = v_0$. -/
noncomputable def laxFlow (x y yp ζ₀ : ℂ) (v₀ : ℂ × ℂ) : ℂ → ℂ × ℂ :=
  (existsUnique_lax_entire x y yp ζ₀ v₀).choose

lemma laxFlow_eval_self (x y yp ζ₀ : ℂ) (v₀ : ℂ × ℂ) :
    laxFlow x y yp ζ₀ v₀ ζ₀ = v₀ :=
  (existsUnique_lax_entire x y yp ζ₀ v₀).choose_spec.1.1

lemma hasDerivAt_laxFlow (x y yp ζ₀ : ℂ) (v₀ : ℂ × ℂ) (ζ : ℂ) :
    HasDerivAt (laxFlow x y yp ζ₀ v₀) (laxA x y yp ζ (laxFlow x y yp ζ₀ v₀ ζ)) ζ :=
  (existsUnique_lax_entire x y yp ζ₀ v₀).choose_spec.1.2 ζ

lemma laxFlow_unique {x y yp ζ₀ : ℂ} {v₀ : ℂ × ℂ} {ψ : ℂ → ℂ × ℂ}
    (h0 : ψ ζ₀ = v₀) (hd : ∀ ζ : ℂ, HasDerivAt ψ (laxA x y yp ζ (ψ ζ)) ζ) :
    ψ = laxFlow x y yp ζ₀ v₀ :=
  (existsUnique_lax_entire x y yp ζ₀ v₀).choose_spec.2 ψ ⟨h0, hd⟩

/-- Wronskian of any two global Lax solutions is constant on $\mathbb{C}$. -/
lemma laxDet_const_of_lax_ode {x y yp : ℂ} {u v : ℂ → ℂ × ℂ}
    (hu : ∀ ζ : ℂ, HasDerivAt u (laxA x y yp ζ (u ζ)) ζ)
    (hv : ∀ ζ : ℂ, HasDerivAt v (laxA x y yp ζ (v ζ)) ζ) (ζ₁ ζ₂ : ℂ) :
    laxDet (u ζ₁) (v ζ₁) = laxDet (u ζ₂) (v ζ₂) := by
  have hd : ∀ ζ : ℂ, HasDerivAt (fun w ↦ laxDet (u w) (v w)) 0 ζ := fun ζ ↦ by
    have h := hasDerivAt_laxDet_laxA (γ := id) (γ' := 1)
      (by simpa using hu ζ) (by simpa using hv ζ)
    exact h
  exact is_const_of_deriv_eq_zero (fun ζ ↦ (hd ζ).differentiableAt) (fun ζ ↦ (hd ζ).deriv) ζ₁ ζ₂

/-- Two global Lax solutions with vanishing Wronskian where the second is nonzero are
proportional. -/
lemma eq_smul_of_laxDet_eq_zero {x y yp : ℂ} {u v : ℂ → ℂ × ℂ}
    (hu : ∀ ζ : ℂ, HasDerivAt u (laxA x y yp ζ (u ζ)) ζ)
    (hv : ∀ ζ : ℂ, HasDerivAt v (laxA x y yp ζ (v ζ)) ζ)
    {ζ₀ : ℂ} (hv_ne : v ζ₀ ≠ 0) (hdet : laxDet (u ζ₀) (v ζ₀) = 0) :
    ∃ α : ℂ, ∀ ζ : ℂ, u ζ = α • v ζ := by
  have hα : ∃ α : ℂ, u ζ₀ = α • v ζ₀ := by
    by_cases h1 : (v ζ₀).1 ≠ 0
    · refine ⟨(u ζ₀).1 / (v ζ₀).1, ?_⟩
      ext
      · simp [div_mul_cancel₀ _ h1]
      · simp only [Prod.smul_snd, smul_eq_mul]
        simp only [laxDet] at hdet
        field_simp; linear_combination -hdet
    · push Not at h1
      have h2 : (v ζ₀).2 ≠ 0 := fun h2 ↦ hv_ne (Prod.ext h1 h2)
      refine ⟨(u ζ₀).2 / (v ζ₀).2, ?_⟩
      ext
      · simp only [Prod.smul_fst, smul_eq_mul, h1, mul_zero]
        simp only [laxDet, h1, mul_zero, sub_zero] at hdet
        exact (mul_eq_zero.mp hdet).resolve_right h2
      · simp [div_mul_cancel₀ _ h2]
  obtain ⟨α, hα_eq⟩ := hα
  refine ⟨α, fun ζ ↦ ?_⟩
  have h1 := laxFlow_unique hα_eq hu
  have h2 := laxFlow_unique (ψ := fun w ↦ α • v w) (v₀ := α • v ζ₀) rfl (fun w ↦ by
    have h := (hv w).const_smul α
    rwa [← laxA_smul] at h)
  exact congrFun (h1.trans h2.symm) ζ

end LinearOdeGlobal

/-! ### 3. Abstract Linear Resolvent -/

section RayVolterra

/-- For any bounded linear operator $K : E \to E$ on a Banach space with $\|K\| \le 1/2$,
the affine map $g \mapsto g_0 + K g$ has a unique fixed point `linResolvent K hK g₀`. -/
lemma linResolvent_contracting {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (K : E →L[ℂ] E) (hK : ‖K‖ ≤ 1 / 2) (g₀ : E) :
    ContractingWith ⟨1 / 2, by norm_num⟩ (fun g : E ↦ g₀ + K g) := by
  refine ⟨by change (1 / 2 : ℝ) < 1; norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub]
  exact (K.le_opNorm (x - y)).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))

/-- Unique fixed point $g = g_0 + K g$ of a linear contraction $\|K\| \le 1/2$. -/
noncomputable def linResolvent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (K : E →L[ℂ] E) (hK : ‖K‖ ≤ 1 / 2) (g₀ : E) : E :=
  (linResolvent_contracting K hK g₀).fixedPoint (fun g ↦ g₀ + K g)

lemma linResolvent_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (K : E →L[ℂ] E) (hK : ‖K‖ ≤ 1 / 2) (g₀ : E) :
    linResolvent K hK g₀ = g₀ + K (linResolvent K hK g₀) :=
  ((linResolvent_contracting K hK g₀).fixedPoint_isFixedPt).symm

lemma linResolvent_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (K : E →L[ℂ] E) (hK : ‖K‖ ≤ 1 / 2) (g₀ g : E) (hg : g = g₀ + K g) :
    g = linResolvent K hK g₀ :=
  (linResolvent_contracting K hK g₀).fixedPoint_unique hg.symm

lemma norm_linResolvent_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (K : E →L[ℂ] E) (hK : ‖K‖ ≤ 1 / 2) (g₀ : E) :
    ‖linResolvent K hK g₀‖ ≤ 2 * ‖g₀‖ := by
  set g := linResolvent K hK g₀ with hg_def
  have h1 : ‖g‖ ≤ ‖g₀‖ + (1 / 2 : ℝ) * ‖g‖ := by
    calc ‖g‖ = ‖g₀ + K g‖ := congrArg norm (linResolvent_eq K hK g₀)
      _ ≤ ‖g₀‖ + ‖K g‖ := norm_add_le _ _
      _ ≤ ‖g₀‖ + ‖K‖ * ‖g‖ := by gcongr; exact K.le_opNorm g
      _ ≤ ‖g₀‖ + (1 / 2 : ℝ) * ‖g‖ := by gcongr
  linarith

lemma norm_linResolvent_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (K : E →L[ℂ] E) (hK : ‖K‖ ≤ 1 / 2) (g₀ : E) :
    ‖linResolvent K hK g₀ - g₀‖ ≤ 2 * ‖K g₀‖ := by
  set g := linResolvent K hK g₀ with hg_def
  have hdiff : g - g₀ = K g₀ + K (g - g₀) := by
    have h : g = g₀ + K g := linResolvent_eq K hK g₀
    rw [map_sub]; nth_rw 1 [h]; abel
  have huniq := linResolvent_unique K hK (K g₀) (g - g₀) hdiff
  rw [huniq]
  exact norm_linResolvent_le K hK (K g₀)

/-- Exact resolvent difference estimate for two linear contractions $K_1, K_2$ with
$\|K_1\|, \|K_2\| \le 1/2$ and the same right-hand side $g_0$. -/
lemma norm_linResolvent_diff_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (K₁ K₂ : E →L[ℂ] E) (hK₁ : ‖K₁‖ ≤ 1 / 2) (hK₂ : ‖K₂‖ ≤ 1 / 2) (g₀ : E) :
    let g₁ := linResolvent K₁ hK₁ g₀
    let g₂ := linResolvent K₂ hK₂ g₀
    ‖(g₁ - g₂) - (K₁ - K₂) g₂‖ ≤ 2 * ‖K₁‖ * ‖(K₁ - K₂) g₂‖ := by
  intro g₁ g₂
  have hsub : g₁ - g₂ = (K₁ - K₂) g₂ + K₁ (g₁ - g₂) := by
    have h1 := linResolvent_eq K₁ hK₁ g₀
    have h2 := linResolvent_eq K₂ hK₂ g₀
    simp only [FunLike.coe_sub, Pi.sub_apply, map_sub]
    calc g₁ - g₂ = (g₀ + K₁ g₁) - (g₀ + K₂ g₂) := by rw [← h1, ← h2]
      _ = (K₁ g₂ - K₂ g₂) + (K₁ g₁ - K₁ g₂) := by abel
  have hnorm : ‖g₁ - g₂‖ ≤ 2 * ‖(K₁ - K₂) g₂‖ := by
    rw [linResolvent_unique K₁ hK₁ ((K₁ - K₂) g₂) (g₁ - g₂) hsub]
    exact norm_linResolvent_le K₁ hK₁ ((K₁ - K₂) g₂)
  have hrem : (g₁ - g₂) - (K₁ - K₂) g₂ = K₁ (g₁ - g₂) := sub_eq_of_eq_add' hsub
  rw [hrem]
  calc ‖K₁ (g₁ - g₂)‖ ≤ ‖K₁‖ * ‖g₁ - g₂‖ := K₁.le_opNorm _
    _ ≤ ‖K₁‖ * (2 * ‖(K₁ - K₂) g₂‖) := mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
    _ = 2 * ‖K₁‖ * ‖(K₁ - K₂) g₂‖ := by ring

/-- Parameter differentiability of the linear resolvent $x \mapsto (I - K_x)^{-1} g_0(x)$:
if $K_x$ has operator-norm derivative $K'$ at $x_0$ and $g_0$ has derivative $g_0'$ at $x_0$,
then $g(x) = (I - K_x)^{-1} g_0(x)$ has derivative $(I - K_{x_0})^{-1} (g_0' + K'(g(x_0)))$. -/
lemma hasDerivAt_linResolvent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {K : ℂ → (E →L[ℂ] E)} {g₀ : ℂ → E} {x₀ : ℂ}
    {K' : E →L[ℂ] E} {g₀' : E}
    (hK_ev : ∀ᶠ x in 𝓝 x₀, ‖K x‖ ≤ 1 / 2)
    (hK_x₀ : ‖K x₀‖ ≤ 1 / 2)
    (hK_d : HasDerivAt K K' x₀)
    (hg₀_d : HasDerivAt g₀ g₀' x₀)
    (g : ℂ → E) (hg : ∀ᶠ x in 𝓝 x₀, g x = g₀ x + K x (g x)) :
    HasDerivAt g (linResolvent (K x₀) hK_x₀ (g₀' + K' (g x₀))) x₀ := by
  let v := linResolvent (K x₀) hK_x₀ (g₀' + K' (g x₀))
  have hv_eq : v = g₀' + K' (g x₀) + K x₀ v := linResolvent_eq (K x₀) hK_x₀ _
  have hg_x₀ : g x₀ = g₀ x₀ + K x₀ (g x₀) := hg.self_of_nhds
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hK_o := (hasDerivAt_iff_isLittleO_nhds_zero.mp hK_d).bound
    (show 0 < c / (6 * (‖g x₀‖ + 1)) by positivity)
  have hg₀_o := (hasDerivAt_iff_isLittleO_nhds_zero.mp hg₀_d).bound
    (show 0 < c / 6 by positivity)
  have hadd0 : Tendsto (fun h : ℂ ↦ x₀ + h) (𝓝 0) (𝓝 x₀) := by
    simpa using (tendsto_const_nhds (x := x₀)).add (tendsto_id (x := 𝓝 (0 : ℂ)))
  have hK_cont : Tendsto (fun h : ℂ ↦ ‖K (x₀ + h) - K x₀‖) (𝓝 0) (𝓝 0) := by
    have hK0 : Tendsto (fun h : ℂ ↦ K (x₀ + h)) (𝓝 0) (𝓝 (K x₀)) :=
      hK_d.continuousAt.tendsto.comp hadd0
    have hsub0 : Tendsto (fun h : ℂ ↦ K (x₀ + h) - K x₀) (𝓝 0) (𝓝 0) := by
      simpa using hK0.sub (tendsto_const_nhds (x := K x₀))
    simpa using hsub0.norm
  have hK_small : ∀ᶠ h in 𝓝 (0 : ℂ), ‖K (x₀ + h) - K x₀‖ ≤ c / (6 * (‖v‖ + 1)) :=
    (hK_cont.eventually (Metric.ball_mem_nhds (0 : ℝ)
      (show 0 < c / (6 * (‖v‖ + 1)) by positivity))).mono fun h hh ↦ by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hh
      exact hh.le
  have hK_ev' : ∀ᶠ h in 𝓝 (0 : ℂ), ‖K (x₀ + h)‖ ≤ 1 / 2 := hadd0.eventually hK_ev
  have hg_ev' : ∀ᶠ h in 𝓝 (0 : ℂ), g (x₀ + h) = g₀ (x₀ + h) + K (x₀ + h) (g (x₀ + h)) :=
    hadd0.eventually hg
  filter_upwards [hK_o, hg₀_o, hK_small, hK_ev', hg_ev'] with h hKo hgo hKs hKh hgh
  -- Algebraic identity: e = g(x₀+h) - g(x₀) - h • v satisfies e = r + K(x₀+h) e
  let e : E := g (x₀ + h) - g x₀ - h • v
  let r : E := (g₀ (x₀ + h) - g₀ x₀ - h • g₀') +
    ((K (x₀ + h) - K x₀ - h • K') (g x₀)) +
    (K (x₀ + h) - K x₀) (h • v)
  have he_eq : e = r + K (x₀ + h) e := by
    dsimp [e, r]
    simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, map_sub,
      map_smul, smul_sub]
    calc g (x₀ + h) - g x₀ - h • v
      _ = (g₀ (x₀ + h) + K (x₀ + h) (g (x₀ + h))) - (g₀ x₀ + K x₀ (g x₀)) -
            h • (g₀' + K' (g x₀) + K x₀ v) := by rw [← hgh, ← hg_x₀, ← hv_eq]
      _ = (g₀ (x₀ + h) - g₀ x₀ - h • g₀') +
            (K (x₀ + h) (g x₀) - K x₀ (g x₀) - h • K' (g x₀)) +
            (h • K (x₀ + h) v - h • K x₀ v) +
            (K (x₀ + h) (g (x₀ + h)) - K (x₀ + h) (g x₀) - h • K (x₀ + h) v) := by
        rw [smul_add, smul_add]; abel
  have he_le : ‖e‖ ≤ 2 * ‖r‖ := by
    have h1 : ‖e‖ ≤ ‖r‖ + (1 / 2 : ℝ) * ‖e‖ := by
      calc ‖e‖ = ‖r + K (x₀ + h) e‖ := congrArg norm he_eq
        _ ≤ ‖r‖ + ‖K (x₀ + h) e‖ := norm_add_le _ _
        _ ≤ ‖r‖ + ‖K (x₀ + h)‖ * ‖e‖ := by gcongr; exact (K (x₀ + h)).le_opNorm e
        _ ≤ ‖r‖ + (1 / 2 : ℝ) * ‖e‖ := by gcongr
    linarith
  have hr1 : ‖g₀ (x₀ + h) - g₀ x₀ - h • g₀'‖ ≤ c / 6 * ‖h‖ := hgo
  have hr2 : ‖(K (x₀ + h) - K x₀ - h • K') (g x₀)‖ ≤ c / 6 * ‖h‖ := by
    calc ‖(K (x₀ + h) - K x₀ - h • K') (g x₀)‖
      _ ≤ ‖K (x₀ + h) - K x₀ - h • K'‖ * ‖g x₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (c / (6 * (‖g x₀‖ + 1)) * ‖h‖) * ‖g x₀‖ := mul_le_mul_of_nonneg_right hKo (norm_nonneg _)
      _ ≤ c / 6 * ‖h‖ := by
        have hpos : 0 < ‖g x₀‖ + 1 := by positivity
        have hfrac : ‖g x₀‖ / (‖g x₀‖ + 1) ≤ 1 := (div_le_one hpos).mpr (by linarith)
        have : c / (6 * (‖g x₀‖ + 1)) * ‖h‖ * ‖g x₀‖ =
            (c / 6 * ‖h‖) * (‖g x₀‖ / (‖g x₀‖ + 1)) := by field_simp
        rw [this]
        exact mul_le_of_le_one_right (by positivity) hfrac
  have hr3 : ‖(K (x₀ + h) - K x₀) (h • v)‖ ≤ c / 6 * ‖h‖ := by
    calc ‖(K (x₀ + h) - K x₀) (h • v)‖
      _ ≤ ‖K (x₀ + h) - K x₀‖ * ‖h • v‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖K (x₀ + h) - K x₀‖ * (‖h‖ * ‖v‖) := by rw [norm_smul]
      _ ≤ (c / (6 * (‖v‖ + 1))) * (‖h‖ * ‖v‖) := mul_le_mul_of_nonneg_right hKs (by positivity)
      _ ≤ c / 6 * ‖h‖ := by
        have hpos : 0 < ‖v‖ + 1 := by positivity
        have hfrac : ‖v‖ / (‖v‖ + 1) ≤ 1 := (div_le_one hpos).mpr (by linarith)
        have : c / (6 * (‖v‖ + 1)) * (‖h‖ * ‖v‖) =
            (c / 6 * ‖h‖) * (‖v‖ / (‖v‖ + 1)) := by field_simp
        rw [this]
        exact mul_le_of_le_one_right (by positivity) hfrac
  have hr_le : ‖r‖ ≤ c / 2 * ‖h‖ := by
    calc ‖r‖
      _ ≤ ‖(g₀ (x₀ + h) - g₀ x₀ - h • g₀') + (K (x₀ + h) - K x₀ - h • K') (g x₀)‖ +
            ‖(K (x₀ + h) - K x₀) (h • v)‖ := norm_add_le _ _
      _ ≤ ‖g₀ (x₀ + h) - g₀ x₀ - h • g₀'‖ + ‖(K (x₀ + h) - K x₀ - h • K') (g x₀)‖ +
            ‖(K (x₀ + h) - K x₀) (h • v)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ c / 6 * ‖h‖ + c / 6 * ‖h‖ + c / 6 * ‖h‖ := by linarith
      _ = c / 2 * ‖h‖ := by ring
  calc ‖e‖ ≤ 2 * ‖r‖ := he_le
    _ ≤ 2 * (c / 2 * ‖h‖) := by gcongr
    _ = c * ‖h‖ := by ring


end RayVolterra

end PaperLib.Analysis.PainleveI

end
