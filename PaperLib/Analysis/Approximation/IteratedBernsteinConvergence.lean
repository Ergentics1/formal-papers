module

public import PaperLib.Analysis.Approximation.DitzianTotikBernstein

import PaperLib.Analysis.Approximation.IteratedBernstein.SmoothnessStep
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Convergence and Saturation of Iterated Bernstein Boolean Sums on Ditzian--Totik Spaces

Operator-power and Neumann-series representations for iterated Boolean sums
$B_{m, \ell}^{[a, b]} = I - (I - B_m^{[a, b]})^\ell$ of interval Bernstein operators, unconditional
base cases (exact affine reproduction and explicit quadratic convergence rates),
hypothesis-sharpness counterexamples (the saturation barrier beyond order $r = 2\ell$ and failure
at degree $m = 0$), exact affine pullback invariance of Ditzian--Totik weighted Sobolev spaces
$W_r([a, b])$, and the Gonska--Zhou convergence rate of order $m^{-r/2}$ on $[0, 1]$ and general
compact intervals $[a, b]$.

## Main declarations
- `Approximation.sub_iteratedBernsteinOp_eq_iterate`,
  `Approximation.iteratedBernsteinMatrix_eq_sum_pow`: operator-power remainder identity
  $I - B_{m, \ell}^{[a, b]} = (I - B_m^{[a, b]})^\ell$ and truncated Neumann series
  $C_{m, \ell} = \sum_{s = 0}^{\ell - 1} (I - A)^s$.
- `Approximation.iteratedBernsteinOp_affine`,
  `Approximation.intervalSupNorm_sub_iteratedBernsteinOp_affine`,
  `Approximation.intervalSupNorm_sub_iteratedBernsteinOp_sobolev_two_seminorm`,
  `Approximation.intervalSupNorm_sub_iteratedBernsteinOp_unit_sq_le`: unconditional base cases for
  affine polynomials, the $W_2$-seminorm rate, and the quadratic monomial on $[0, 1]$.
- `Approximation.not_iteratedBernsteinOp_rate_beyond_saturation`,
  `Approximation.iteratedBernsteinOp_zero_degree`,
  `Approximation.intervalSupNorm_sub_iteratedBernsteinOp_zero_degree_affine`,
  `Approximation.not_iteratedBernsteinOp_bound_at_zero_degree`: sharpness counterexamples when the
  saturation threshold $r \le 2\ell$ or positive-degree hypothesis $1 \le m$ is omitted.
- `Approximation.intervalSupNorm_affine_pullback`,
  `Approximation.iteratedBernsteinOp_affine_pullback`,
  `Approximation.ditzianTotikSeminorm_affine_pullback`,
  `Approximation.ditzianTotikSobolevNorm_affine_pullback`,
  `Approximation.InDitzianTotikSobolev.affine_pullback`: affine invariance between $[0, 1]$ and
  $[a, b]$ ($a < b$).
- `Approximation.gonska_zhou_iteratedBernstein_unit`,
  `Approximation.gonska_zhou_iteratedBernstein`,
  `Approximation.gonska_zhou_iteratedBernstein_rpow`: the Gonska--Zhou theorem on $[0, 1]$ and its
  scale-invariant corollaries on $[a, b]$.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Approximation

/-! ### Operator-Power Remainder and Collocation Neumann Series -/

private lemma intervalBernsteinApprox_sub_apply (a b : ℝ) (m : ℕ) (f g : ℝ → ℝ) (x : ℝ) :
    Polynomial.intervalBernsteinApprox a b m (fun t ↦ f t - g t) x =
      Polynomial.intervalBernsteinApprox a b m f x -
        Polynomial.intervalBernsteinApprox a b m g x := by
  simp only [Polynomial.intervalBernsteinApprox_apply, sub_mul, Finset.sum_sub_distrib]

/-- Remainder-power representation of the $\ell$-iterated Bernstein Boolean sum:
$f(x) - B_{m, \ell}^{[a, b]} f(x) = ((I - B_m^{[a, b]})^\ell f)(x)$ for all $a, b \in \mathbb{R}$,
$m, \ell \in \mathbb{N}$, $f \colon \mathbb{R} \to \mathbb{R}$, and $x \in \mathbb{R}$. -/
theorem sub_iteratedBernsteinOp_eq_iterate (a b : ℝ) (m ℓ : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    f x - iteratedBernsteinOp a b m ℓ f x =
      (((fun g t ↦ g t - Polynomial.intervalBernsteinApprox a b m g t)^[ℓ]) f) x := by
  induction ℓ generalizing f x with
  | zero => simp
  | succ ℓ ih =>
      rw [Function.iterate_succ_apply']
      have hprev :
          ((fun g t ↦ g t - Polynomial.intervalBernsteinApprox a b m g t)^[ℓ]) f =
            fun t ↦ f t - iteratedBernsteinOp a b m ℓ f t := by
        ext t
        exact (ih f t).symm
      rw [hprev, intervalBernsteinApprox_sub_apply, iteratedBernsteinOp_succ]
      ring

/-- Truncated Neumann-series expansion of the Boolean sum collocation matrix:
$C_{m, \ell} = \sum_{s = 0}^{\ell - 1} (I - A)^s$ for all $a, b \in \mathbb{R}$ and
$m, \ell \in \mathbb{N}$. -/
theorem iteratedBernsteinMatrix_eq_sum_pow (a b : ℝ) (m ℓ : ℕ) :
    iteratedBernsteinMatrix a b m ℓ =
      ∑ s ∈ Finset.range ℓ, (1 - bernsteinCollocationMatrix a b m) ^ s := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
      rw [iteratedBernsteinMatrix_add a b m ℓ 1, iteratedBernsteinMatrix_one, mul_one,
        Finset.sum_range_succ, ih]

/-! ### Unconditional Base Cases and Hypothesis-Sharpness Counterexamples -/

private lemma intervalBernsteinApprox_affine {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 1 ≤ m)
    (α β x : ℝ) :
    Polynomial.intervalBernsteinApprox a b m (fun t ↦ α * t + β) x = α * x + β := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hlin : (fun t : ℝ ↦ α * (a + t * (b - a)) + β) =
      fun t : ℝ ↦ (α * (b - a)) * t + (α * a + β) := by
    ext t
    ring
  rw [Polynomial.intervalBernsteinApprox_def, hlin,
    PaperLib.Polynomial.bernsteinOperator_affine hm0]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  calc α * (b - a) * ((x - a) / (b - a)) + (α * a + β)
      = α * ((b - a) * ((x - a) / (b - a))) + (α * a + β) := by ring
    _ = α * (x - a) + (α * a + β) := by rw [mul_div_cancel₀ _ hba]
    _ = α * x + β := by ring

/-- Exact reproduction of every affine function $t \mapsto \alpha t + \beta$ by the iterated
Bernstein Boolean sum $B_{m, \ell}^{[a, b]}$ when $a < b$, $1 \le m$, and $1 \le \ell$. -/
theorem iteratedBernsteinOp_affine {a b : ℝ} (hab : a < b) {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ)
    (α β x : ℝ) :
    iteratedBernsteinOp a b m ℓ (fun t ↦ α * t + β) x = α * x + β := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hℓ)
  clear hℓ
  induction k generalizing x with
  | zero =>
      rw [Nat.succ_eq_add_one, zero_add, iteratedBernsteinOp_one]
      exact intervalBernsteinApprox_affine hab hm α β x
  | succ k ih =>
      have hprev : iteratedBernsteinOp a b m (k + 1) (fun t ↦ α * t + β) =
          fun t ↦ α * t + β := by
        ext t
        exact ih t
      rw [iteratedBernsteinOp_succ, hprev, intervalBernsteinApprox_affine hab hm α β x]
      ring

/-- Vanishing uniform approximation error on $[a, b]$ ($a < b$) for every affine function under
$B_{m, \ell}^{[a, b]}$ ($1 \le m$, $1 \le \ell$). -/
theorem intervalSupNorm_sub_iteratedBernsteinOp_affine {a b : ℝ} (hab : a < b) {m ℓ : ℕ}
    (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ) (α β : ℝ) :
    intervalSupNorm a b (fun x ↦
      (α * x + β) - iteratedBernsteinOp a b m ℓ (fun t ↦ α * t + β) x) = 0 := by
  have hzero : (fun x ↦ (α * x + β) - iteratedBernsteinOp a b m ℓ (fun t ↦ α * t + β) x) =
      fun _ ↦ 0 := by
    ext x
    rw [iteratedBernsteinOp_affine hab hm hℓ α β x, sub_self]
  rw [hzero, intervalSupNorm_zero]

private lemma mul_one_sub_le_quarter (x : ℝ) : x * (1 - x) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (2 * x - 1)]

/-- Explicit convergence rate on $[0, 1]$ for the quadratic monomial $t \mapsto t^2$: for all
$1 \le \ell$, $1 \le r \le 2\ell$, and $1 \le m$, the uniform error satisfies
$\|t^2 - B_{m, \ell}^{[0, 1]}(t^2)\|_{C([0, 1])} \le \frac{1}{4 m^{r / 2}} \|t^2\|_{W_r([0, 1])}$.
-/
theorem intervalSupNorm_sub_iteratedBernsteinOp_unit_sq_le {ℓ r m : ℕ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r)
    (hrℓ : r ≤ 2 * ℓ) (hm : 1 ≤ m) :
    intervalSupNorm 0 1 (fun x ↦ x ^ 2 - iteratedBernsteinOp 0 1 m ℓ (fun t ↦ t ^ 2) x) ≤
      (1 / 4 : ℝ) / (Real.sqrt m) ^ r * ditzianTotikSobolevNorm 0 1 r (fun t ↦ t ^ 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ge_one : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hsqrt_ge_one : 1 ≤ Real.sqrt m := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hm_ge_one
  have hpow_le : (Real.sqrt m) ^ r ≤ (m : ℝ) ^ ℓ := by
    calc (Real.sqrt m) ^ r ≤ (Real.sqrt m) ^ (2 * ℓ) := pow_le_pow_right₀ hsqrt_ge_one hrℓ
      _ = ((Real.sqrt m) ^ 2) ^ ℓ := pow_mul (Real.sqrt m) 2 ℓ
      _ = (m : ℝ) ^ ℓ := by rw [Real.sq_sqrt hm_pos.le]
  have hf_dt : InDitzianTotikSobolev 0 1 r (fun t ↦ t ^ 2) :=
    (InDitzianTotikSobolev.of_contDiffOn zero_lt_one hr (contDiff_id.pow 2).contDiffOn).1
  have hf_cont : ContinuousOn (fun t : ℝ ↦ t ^ 2) (Set.Icc 0 1) := by
    rw [inDitzianTotikSobolev_def] at hf_dt
    exact hf_dt.2.1
  have hnorm_ge_one : 1 ≤ ditzianTotikSobolevNorm 0 1 r (fun t ↦ t ^ 2) := by
    have hsup : 1 ≤ intervalSupNorm 0 1 (fun t ↦ t ^ 2) := by
      have h1 := abs_le_intervalSupNorm hf_cont (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1)
      simpa using h1
    have hsemi : 0 ≤ ditzianTotikSeminorm 0 1 r (fun t ↦ t ^ 2) :=
      ditzianTotikSeminorm_nonneg 0 1 r _
    rw [ditzianTotikSobolevNorm_def]
    linarith
  have hrhs_nonneg :
      0 ≤ (1 / 4 : ℝ) / (Real.sqrt m) ^ r * ditzianTotikSobolevNorm 0 1 r (fun t ↦ t ^ 2) :=
    mul_nonneg (by positivity) (ditzianTotikSobolevNorm_nonneg 0 1 r _)
  refine intervalSupNorm_le hrhs_nonneg fun x hx ↦ ?_
  have hx_nonneg : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  rw [iteratedBernsteinOp_unit_sq hm hℓ x, abs_neg, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / (m : ℝ)) ^ ℓ), abs_of_nonneg hx_nonneg]
  calc (1 / (m : ℝ)) ^ ℓ * (x * (1 - x))
      ≤ (1 / (m : ℝ)) ^ ℓ * (1 / 4) :=
        mul_le_mul_of_nonneg_left (mul_one_sub_le_quarter x) (by positivity)
    _ = (1 / 4 : ℝ) / (m : ℝ) ^ ℓ := by
        rw [one_div_pow]
        ring
    _ ≤ (1 / 4 : ℝ) / (Real.sqrt m) ^ r :=
        div_le_div_of_nonneg_left (by norm_num) (pow_pos hsqrt_pos r) hpow_le
    _ = (1 / 4 : ℝ) / (Real.sqrt m) ^ r * 1 := (mul_one _).symm
    _ ≤ (1 / 4 : ℝ) / (Real.sqrt m) ^ r * ditzianTotikSobolevNorm 0 1 r (fun t ↦ t ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm_ge_one (by positivity)

/-- Saturation barrier beyond smoothness order $r = 2\ell$: for every $\ell \ge 1$, there is no
constant $C > 0$ such that $\|f - B_{m, \ell}^{[0, 1]} f\|_{C([0, 1])} \le C m^{-(2\ell + 1)/2}
\|f\|_{W_{2\ell + 1}([0, 1])}$ holds for all $m \ge 1$ and $f \in W_{2\ell + 1}([0, 1])$. -/
theorem not_iteratedBernsteinOp_rate_beyond_saturation {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 1 ≤ m → ∀ (f : ℝ → ℝ),
      InDitzianTotikSobolev 0 1 (2 * ℓ + 1) f →
        intervalSupNorm 0 1 (fun x ↦ f x - iteratedBernsteinOp 0 1 m ℓ f x) ≤
          C / (Real.sqrt m) ^ (2 * ℓ + 1) * ditzianTotikSobolevNorm 0 1 (2 * ℓ + 1) f := by
  rintro ⟨C, hC_pos, hbound⟩
  let r : ℕ := 2 * ℓ + 1
  have hr : 1 ≤ r := by omega
  let f : ℝ → ℝ := fun t ↦ t ^ 2
  have hf_dt : InDitzianTotikSobolev 0 1 r f :=
    (InDitzianTotikSobolev.of_contDiffOn zero_lt_one hr (contDiff_id.pow 2).contDiffOn).1
  let K : ℝ := ditzianTotikSobolevNorm 0 1 r f
  have hK_nonneg : 0 ≤ K := ditzianTotikSobolevNorm_nonneg 0 1 r f
  let m : ℕ := Nat.ceil ((4 * C * K + 1) ^ 2) + 1
  have hm : 1 ≤ m := Nat.le_add_left 1 _
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have herr_cont : ContinuousOn (fun x ↦ f x - iteratedBernsteinOp 0 1 m ℓ f x) (Set.Icc 0 1) :=
    ((continuous_pow 2).sub (continuous_iteratedBernsteinOp 0 1 m ℓ f)).continuousOn
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hpt := abs_le_intervalSupNorm herr_cont hhalf_mem
  have hval : |f (1 / 2) - iteratedBernsteinOp 0 1 m ℓ f (1 / 2)| = 1 / (4 * (m : ℝ) ^ ℓ) := by
    dsimp only [f]
    rw [iteratedBernsteinOp_unit_sq hm hℓ (1 / 2), one_div_pow,
      show (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 by norm_num, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (m : ℝ) ^ ℓ * (1 / 4))]
    ring
  have hpow : (Real.sqrt m) ^ (2 * ℓ + 1) = (m : ℝ) ^ ℓ * Real.sqrt m := by
    rw [pow_succ, pow_mul, Real.sq_sqrt hm_pos.le]
  have hineq : 1 / (4 * (m : ℝ) ^ ℓ) ≤ C / ((m : ℝ) ^ ℓ * Real.sqrt m) * K := by
    have hb := hbound m hm f hf_dt
    rw [hval] at hpt
    rw [hpow] at hb
    exact hpt.trans hb
  have hsqrt_le : Real.sqrt m ≤ 4 * C * K := by
    have hpos_den : (0 : ℝ) < 4 * (m : ℝ) ^ ℓ * Real.sqrt m := by positivity
    have hm4_ne : 4 * (m : ℝ) ^ ℓ ≠ 0 := by positivity
    have hms_ne : (m : ℝ) ^ ℓ * Real.sqrt m ≠ 0 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hineq hpos_den.le
    have hlhs : 4 * (m : ℝ) ^ ℓ * Real.sqrt m * (1 / (4 * (m : ℝ) ^ ℓ)) = Real.sqrt m := by
      calc 4 * (m : ℝ) ^ ℓ * Real.sqrt m * (1 / (4 * (m : ℝ) ^ ℓ))
          = Real.sqrt m * (4 * (m : ℝ) ^ ℓ / (4 * (m : ℝ) ^ ℓ)) := by ring
        _ = Real.sqrt m := by rw [div_self hm4_ne, mul_one]
    have hrhs :
        4 * (m : ℝ) ^ ℓ * Real.sqrt m * (C / ((m : ℝ) ^ ℓ * Real.sqrt m) * K) = 4 * C * K := by
      calc 4 * (m : ℝ) ^ ℓ * Real.sqrt m * (C / ((m : ℝ) ^ ℓ * Real.sqrt m) * K)
          = 4 * K * (((m : ℝ) ^ ℓ * Real.sqrt m) * (C / ((m : ℝ) ^ ℓ * Real.sqrt m))) := by ring
        _ = 4 * K * C := by rw [mul_div_cancel₀ _ hms_ne]
        _ = 4 * C * K := by ring
    linarith
  have hsqrt_gt : 4 * C * K + 1 ≤ Real.sqrt m := by
    have hpos_CK : 0 ≤ 4 * C * K + 1 := by positivity
    rw [← Real.sqrt_sq hpos_CK]
    refine Real.sqrt_le_sqrt ?_
    have hceil : (4 * C * K + 1) ^ 2 ≤ (Nat.ceil ((4 * C * K + 1) ^ 2) : ℝ) :=
      Nat.le_ceil _
    have hm_cast : (Nat.ceil ((4 * C * K + 1) ^ 2) : ℝ) < (m : ℝ) := by
      dsimp only [m]
      push_cast
      linarith
    linarith
  linarith

private lemma intervalSupNorm_le_ditzianTotikSeminorm_two {g : ℝ → ℝ}
    (hg : InDitzianTotikSobolev 0 1 2 g) (hg0 : g 0 = 0) (hg1 : g 1 = 0) :
    intervalSupNorm 0 1 g ≤ ditzianTotikSeminorm 0 1 2 g := by
  have hg_orig := hg
  rw [inDitzianTotikSobolev_def] at hg
  rcases hg with ⟨_, hg_cont, hg_cd1, _⟩
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, zero_le_one⟩⟩ hg_cont.abs
  refine intervalSupNorm_le (ditzianTotikSeminorm_nonneg 0 1 2 g) fun x hx ↦ ?_
  refine (hx₀_max hx).trans ?_
  by_cases hx0 : x₀ = 0
  · subst hx0
    simp [hg0, ditzianTotikSeminorm_nonneg]
  by_cases hx1 : x₀ = 1
  · subst hx1
    simp [hg1, ditzianTotikSeminorm_nonneg]
  have hx₀_oo : x₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hx₀_mem.1 (Ne.symm hx0), lt_of_le_of_ne hx₀_mem.2 hx1⟩
  have hderiv_zero : deriv g x₀ = 0 := by
    rcases le_total 0 (g x₀) with hge | hle
    · have hloc : IsLocalMax g x₀ := by
        filter_upwards [isOpen_Ioo.mem_nhds hx₀_oo] with y hy
        calc g y ≤ |g y| := le_abs_self (g y)
          _ ≤ |g x₀| := hx₀_max (Set.Ioo_subset_Icc_self hy)
          _ = g x₀ := abs_of_nonneg hge
      exact hloc.deriv_eq_zero
    · have hloc : IsLocalMin g x₀ := by
        filter_upwards [isOpen_Ioo.mem_nhds hx₀_oo] with y hy
        have h1 : |g y| ≤ |g x₀| := hx₀_max (Set.Ioo_subset_Icc_self hy)
        rw [abs_of_nonpos hle] at h1
        linarith [neg_le_abs (g y)]
      exact hloc.deriv_eq_zero
  have htay_oo : ∀ v ∈ Set.Ioo (0 : ℝ) 1,
      |g v - g x₀| ≤ ditzianTotikSeminorm 0 1 2 g * ((v - x₀) ^ 2 / (x₀ * (1 - x₀))) := by
    intro v hv
    have hψ_cont : ContinuousOn (fun s ↦ 1 / ditzianTotikWeight 0 1 s ^ 2) (Set.Ioo 0 1) := by
      refine continuousOn_const.div ?_ fun s hs ↦
        pow_ne_zero 2 (ditzianTotikWeight_pos_of_mem_Ioo hs).ne'
      exact (((continuous_id.sub continuous_const).mul
        (continuous_const.sub continuous_id)).sqrt.pow 2).continuousOn
    have hmaj := abs_sub_deriv_le_taylorIntegralRem hx₀_oo hv hg_cd1 hψ_cont
      (fun s _ ↦ div_nonneg zero_le_one (pow_nonneg (ditzianTotikWeight_nonneg 0 1 s) 2))
      fun t ht ↦ by
        have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 :=
          Set.Icc_subset_Ioo (lt_min hx₀_oo.1 hv.1) (max_lt hx₀_oo.2 hv.2) ht
        have hinc :=
          abs_iteratedDeriv_sub_le_integral_of_inDitzianTotikSobolev hg_orig hx₀_oo ht_oo
        have h21 : (2 : ℕ) - 1 = 1 := rfl
        rw [h21, iteratedDeriv_one] at hinc
        exact hinc
    rw [hderiv_zero, zero_mul, sub_zero] at hmaj
    exact hmaj.trans (mul_le_mul_of_nonneg_left (taylorIntegralRem_inv_weight_sq_le hx₀_oo hv)
      (ditzianTotikSeminorm_nonneg 0 1 2 g))
  have htay_cc : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |g u - g x₀| ≤ ditzianTotikSeminorm 0 1 2 g * ((u - x₀) ^ 2 / (x₀ * (1 - x₀))) := by
    intro u hu
    have hu_cl : u ∈ closure (Set.Ioo (0 : ℝ) 1) := by
      rwa [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
    have : (𝓝[Set.Ioo (0 : ℝ) 1] u).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hu_cl
    have hL : ContinuousOn (fun v ↦ |g v - g x₀|) (Set.Icc 0 1) :=
      (hg_cont.sub continuousOn_const).abs
    have hR : ContinuousOn
        (fun v ↦ ditzianTotikSeminorm 0 1 2 g * ((v - x₀) ^ 2 / (x₀ * (1 - x₀))))
        (Set.Icc 0 1) :=
      continuousOn_const.mul (((continuousOn_id.sub continuousOn_const).pow 2).div_const _)
    exact le_of_tendsto_of_tendsto ((hL u hu).mono Set.Ioo_subset_Icc_self)
      ((hR u hu).mono Set.Ioo_subset_Icc_self) (eventually_nhdsWithin_of_forall htay_oo)
  have hx₀_pos : 0 < x₀ := hx₀_oo.1
  have h1x₀_pos : 0 < 1 - x₀ := sub_pos.mpr hx₀_oo.2
  rcases le_total x₀ (1 / 2) with hle | hge
  · have h0 := htay_cc 0 ⟨le_rfl, zero_le_one⟩
    rw [hg0, zero_sub, abs_neg] at h0
    have hratio : (0 - x₀) ^ 2 / (x₀ * (1 - x₀)) ≤ 1 := by
      rw [div_le_one (mul_pos hx₀_pos h1x₀_pos)]
      nlinarith
    calc |g x₀| ≤ ditzianTotikSeminorm 0 1 2 g * ((0 - x₀) ^ 2 / (x₀ * (1 - x₀))) := h0
      _ ≤ ditzianTotikSeminorm 0 1 2 g * 1 :=
          mul_le_mul_of_nonneg_left hratio (ditzianTotikSeminorm_nonneg 0 1 2 g)
      _ = ditzianTotikSeminorm 0 1 2 g := mul_one _
  · have h1 := htay_cc 1 ⟨zero_le_one, le_rfl⟩
    rw [hg1, zero_sub, abs_neg] at h1
    have hratio : (1 - x₀) ^ 2 / (x₀ * (1 - x₀)) ≤ 1 := by
      rw [div_le_one (mul_pos hx₀_pos h1x₀_pos)]
      nlinarith
    calc |g x₀| ≤ ditzianTotikSeminorm 0 1 2 g * ((1 - x₀) ^ 2 / (x₀ * (1 - x₀))) := h1
      _ ≤ ditzianTotikSeminorm 0 1 2 g * 1 :=
          mul_le_mul_of_nonneg_left hratio (ditzianTotikSeminorm_nonneg 0 1 2 g)
      _ = ditzianTotikSeminorm 0 1 2 g := mul_one _

/-- Explicit $W_2$-seminorm convergence bound for positive degree $m \ge 1$ and $\ell \ge 1$:
for every $f \in W_2([0, 1])$,
$\|f - B_{m, \ell}^{[0, 1]} f\|_{C([0, 1])} \le \frac{2^\ell}{m} |f|_{W_2([0, 1])}$.
Because $B_{m, \ell}^{[0, 1]}$ reproduces affine functions for $m \ge 1$, the bound depends
purely on the weighted second-derivative seminorm $|f|_{W_2([0, 1])}$, contrasting sharply with
degree $m = 0$ (`not_iteratedBernsteinOp_bound_at_zero_degree`). -/
theorem intervalSupNorm_sub_iteratedBernsteinOp_sobolev_two_seminorm {m ℓ : ℕ}
    (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ) {f : ℝ → ℝ} (hf : InDitzianTotikSobolev 0 1 2 f) :
    intervalSupNorm 0 1 (fun x ↦ f x - iteratedBernsteinOp 0 1 m ℓ f x) ≤
      (2 : ℝ) ^ ℓ / (m : ℝ) * ditzianTotikSeminorm 0 1 2 f := by
  let α : ℝ := f 1 - f 0
  let β : ℝ := f 0
  let L : ℝ → ℝ := fun t ↦ α * t + β
  let g : ℝ → ℝ := fun t ↦ f t - L t
  have hL_cd : ContDiff ℝ 2 L :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  have hL_dt : InDitzianTotikSobolev 0 1 2 L :=
    (InDitzianTotikSobolev.of_contDiffOn zero_lt_one (by norm_num) hL_cd.contDiffOn).1
  have hg_dt : InDitzianTotikSobolev 0 1 2 g := hf.sub hL_dt
  have hg0 : g 0 = 0 := by simp [g, L, β]
  have hg1 : g 1 = 0 := by simp [g, L, α, β]
  have hf_cd1 : ContDiffOn ℝ 1 f (Set.Ioo 0 1) := by
    have hf' := hf
    rw [inDitzianTotikSobolev_def] at hf'
    exact hf'.2.2.1
  have hsemi_eq : ditzianTotikSeminorm 0 1 2 g = ditzianTotikSeminorm 0 1 2 f := by
    rw [ditzianTotikSeminorm_def, ditzianTotikSeminorm_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hderiv_g : deriv g =ᶠ[𝓝 x] fun t ↦ deriv f t - α := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      have hdf : DifferentiableAt ℝ f t :=
        ((hf_cd1.differentiableOn one_ne_zero) t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
      have hdL : HasDerivAt L α t := by
        simpa [L, mul_one] using ((hasDerivAt_id t).const_mul α).add_const β
      exact (hdf.hasDerivAt.sub hdL).deriv
    have hiter2 : iteratedDeriv 2 g x = iteratedDeriv 2 f x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
        hderiv_g.deriv_eq, deriv_sub_const]
    rw [hiter2]
  have hg_norm_le : ditzianTotikSobolevNorm 0 1 2 g ≤ 2 * ditzianTotikSeminorm 0 1 2 f := by
    rw [ditzianTotikSobolevNorm_def]
    linarith [intervalSupNorm_le_ditzianTotikSeminorm_two hg_dt hg0 hg1, hsemi_eq]
  have hstep_fn : (fun h t ↦ h t - Polynomial.intervalBernsteinApprox 0 1 m h t) =
      bernsteinRemainder m := by
    ext h t
    exact (bernsteinRemainder_def m h t).symm
  have herr_g : ∀ x : ℝ,
      f x - iteratedBernsteinOp 0 1 m ℓ f x = ((bernsteinRemainder m)^[ℓ] g) x := by
    have hlin : ∀ (p : ℕ) (x : ℝ),
        ((bernsteinRemainder m)^[p] f) x = ((bernsteinRemainder m)^[p] g) x +
          ((bernsteinRemainder m)^[p] L) x := by
      intro p
      induction p with
      | zero =>
          intro x
          simp [g]
      | succ p ih =>
          intro x
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            Function.iterate_succ_apply']
          have hfp : (bernsteinRemainder m)^[p] f =
              fun t ↦ ((bernsteinRemainder m)^[p] g) t + ((bernsteinRemainder m)^[p] L) t := by
            ext t
            exact ih t
          rw [hfp, bernsteinRemainder_add]
    have hL_zero : ∀ x : ℝ, ((bernsteinRemainder m)^[ℓ] L) x = 0 := by
      intro x
      rw [← hstep_fn, ← sub_iteratedBernsteinOp_eq_iterate 0 1 m ℓ L x]
      dsimp only [L]
      rw [iteratedBernsteinOp_affine zero_lt_one hm hℓ α β x, sub_self]
    intro x
    rw [sub_iteratedBernsteinOp_eq_iterate 0 1 m ℓ f x, hstep_fn, hlin ℓ x, hL_zero x, add_zero]
  have hfun_eq : (fun x ↦ f x - iteratedBernsteinOp 0 1 m ℓ f x) =
      (bernsteinRemainder m)^[ℓ - 1] (bernsteinRemainder m g) := by
    ext x
    rw [herr_g x, ← Function.iterate_succ_apply (bernsteinRemainder m) (ℓ - 1) g,
      Nat.succ_eq_add_one, Nat.sub_add_cancel hℓ]
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    have hg' := hg_dt
    rw [inDitzianTotikSobolev_def] at hg'
    exact hg'.2.1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [hfun_eq]
  calc intervalSupNorm 0 1 ((bernsteinRemainder m)^[ℓ - 1] (bernsteinRemainder m g))
      ≤ (2 : ℝ) ^ (ℓ - 1) * intervalSupNorm 0 1 (bernsteinRemainder m g) :=
        intervalSupNorm_iterate_bernsteinRemainder_le m (ℓ - 1)
          (continuousOn_bernsteinRemainder m hg_cont)
    _ ≤ (2 : ℝ) ^ (ℓ - 1) * (1 / (Real.sqrt m) ^ 2 * ditzianTotikSobolevNorm 0 1 2 g) :=
        mul_le_mul_of_nonneg_left (intervalSupNorm_bernsteinRemainder_le_of_sobolev_two hm hg_dt)
          (by positivity)
    _ ≤ (2 : ℝ) ^ (ℓ - 1) * (1 / (m : ℝ) * (2 * ditzianTotikSeminorm 0 1 2 f)) := by
        rw [Real.sq_sqrt hm_pos.le]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hg_norm_le (by positivity)) (by positivity)
    _ = (2 : ℝ) ^ ℓ / (m : ℝ) * ditzianTotikSeminorm 0 1 2 f := by
        have h2pow : (2 : ℝ) ^ ℓ = (2 : ℝ) ^ (ℓ - 1) * 2 := by
          conv_lhs => rw [← Nat.sub_add_cancel hℓ, pow_succ]
        rw [h2pow]
        ring

/-- Exact zero-degree collapse: at degree $m = 0$ and $\ell \ge 1$, the iterated Bernstein
Boolean sum $B_{0, \ell}^{[a, b]} f$ is identically equal to the constant left-endpoint value
$f(a)$. -/
theorem iteratedBernsteinOp_zero_degree {a b : ℝ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (f : ℝ → ℝ)
    (x : ℝ) :
    iteratedBernsteinOp a b 0 ℓ f x = f a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hℓ)
  clear hℓ
  induction k generalizing x with
  | zero =>
      rw [Nat.succ_eq_add_one, zero_add, iteratedBernsteinOp_one,
        Polynomial.intervalBernsteinApprox_zero]
  | succ k ih =>
      have hprev : iteratedBernsteinOp a b 0 (k + 1) f = fun _ ↦ f a := by
        ext t
        exact ih t
      rw [iteratedBernsteinOp_succ, hprev, Polynomial.intervalBernsteinApprox_zero,
        Polynomial.intervalBernsteinApprox_const]
      ring

/-- Sharpness of $1 \le m$ for affine reproduction: at degree $m = 0$ and $\ell \ge 1$, an affine
function $t \mapsto \alpha t + \beta$ on $[a, b]$ ($a < b$) has uniform approximation error
$\|(\alpha\,\mathrm{id} + \beta) - B_{0, \ell}^{[a, b]}(\alpha\,\mathrm{id} + \beta)\|_{C([a, b])}
= |\alpha|(b - a)$, which is strictly positive whenever $\alpha \neq 0$ (contrasting with
`intervalSupNorm_sub_iteratedBernsteinOp_affine` for $m \ge 1$). -/
theorem intervalSupNorm_sub_iteratedBernsteinOp_zero_degree_affine {a b : ℝ} (hab : a < b)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (α β : ℝ) :
    intervalSupNorm a b (fun x ↦
      (α * x + β) - iteratedBernsteinOp a b 0 ℓ (fun t ↦ α * t + β) x) = |α| * (b - a) := by
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab.le
  have hfun : (fun x : ℝ ↦
      (α * x + β) - iteratedBernsteinOp a b 0 ℓ (fun t ↦ α * t + β) x) =
      fun x ↦ α * (x - a) := by
    ext x
    rw [iteratedBernsteinOp_zero_degree hℓ]
    ring
  rw [hfun]
  refine le_antisymm ?_ ?_
  · refine intervalSupNorm_le (mul_nonneg (abs_nonneg α) hba) fun x hx ↦ ?_
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hx.1)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 a) (abs_nonneg α)
  · have hcont : ContinuousOn (fun x : ℝ ↦ α * (x - a)) (Set.Icc a b) :=
      continuousOn_const.mul (continuousOn_id.sub continuousOn_const)
    have hb := abs_le_intervalSupNorm hcont (⟨hab.le, le_rfl⟩ : b ∈ Set.Icc a b)
    simpa [abs_mul, abs_of_nonneg hba] using hb

/-- Sharpness of $1 \le m$ for Ditzian--Totik seminorm bounds: at degree $m = 0$, for every
$\ell \ge 1$ and $r \ge 2$, no constant $C \in \mathbb{R}$ satisfies
$\|f - B_{0, \ell}^{[0, 1]} f\|_{C([0, 1])} \le C |f|_{W_r([0, 1])}$ across all
$f \in W_r([0, 1])$. Indeed, $f = \mathrm{id} \in W_r([0, 1])$ has $r$-th derivative $0$ and hence
$|f|_{W_r([0, 1])} = 0$, while $\|\mathrm{id} - B_{0, \ell}^{[0, 1]} \mathrm{id}\|_{C([0, 1])} = 1$.
This contrasts directly with `intervalSupNorm_sub_iteratedBernsteinOp_sobolev_two_seminorm` at
$r = 2$ and $m \ge 1$. -/
theorem not_iteratedBernsteinOp_bound_at_zero_degree {ℓ r : ℕ} (hℓ : 1 ≤ ℓ) (hr : 2 ≤ r) :
    ¬ ∃ C : ℝ, ∀ f : ℝ → ℝ, InDitzianTotikSobolev 0 1 r f →
      intervalSupNorm 0 1 (fun x ↦ f x - iteratedBernsteinOp 0 1 0 ℓ f x) ≤
        C * ditzianTotikSeminorm 0 1 r f := by
  rintro ⟨C, hbound⟩
  have hr1 : 1 ≤ r := le_trans (by norm_num) hr
  have hid_dt : InDitzianTotikSobolev 0 1 r id :=
    (InDitzianTotikSobolev.of_contDiffOn zero_lt_one hr1 contDiff_id.contDiffOn).1
  have hb := hbound id hid_dt
  have hderiv_zero : ∀ x : ℝ, iteratedDeriv r (id : ℝ → ℝ) x = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
    intro x
    rw [show (2 : ℕ) + k = (k + 1) + 1 by omega, iteratedDeriv_succ', deriv_id',
      iteratedDeriv_succ', deriv_const']
    exact iteratedDeriv_const_zero
  have hsemi_zero : ditzianTotikSeminorm 0 1 r id = 0 := by
    rw [ditzianTotikSeminorm_def]
    simp [hderiv_zero]
  rw [hsemi_zero, mul_zero] at hb
  have herr_eq : (fun x : ℝ ↦ id x - iteratedBernsteinOp 0 1 0 ℓ id x) = id := by
    ext x
    simp [iteratedBernsteinOp_zero_degree hℓ id x]
  rw [herr_eq] at hb
  have h1 : (1 : ℝ) ≤ intervalSupNorm 0 1 id := by
    simpa using abs_le_intervalSupNorm continuousOn_id (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)
  linarith

/-! ### Affine Invariance of Ditzian--Totik Spaces and Iterated Bernstein Operators -/

private lemma image_affine_Icc {a b : ℝ} (hab : a < b) :
    (fun u : ℝ ↦ a + u * (b - a)) '' Set.Icc 0 1 = Set.Icc a b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  ext x
  simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hax, hxb⟩
    refine ⟨(x - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr hax) hba.le,
      (div_le_one hba).mpr (sub_le_sub_right hxb a)⟩, ?_⟩
    rw [div_mul_cancel₀ _ hba.ne', add_sub_cancel]

private lemma preimage_affine_Ioo {a b : ℝ} (hab : a < b) :
    (fun u : ℝ ↦ a + u * (b - a)) ⁻¹' Set.Ioo a b = Set.Ioo 0 1 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  ext u
  simp only [Set.mem_preimage, Set.mem_Ioo]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩

/-- Affine pullback invariance of `intervalSupNorm` between $[0, 1]$ and $[a, b]$ ($a < b$). -/
theorem intervalSupNorm_affine_pullback {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    intervalSupNorm 0 1 (fun u ↦ f (a + u * (b - a))) = intervalSupNorm a b f := by
  rw [intervalSupNorm_def, intervalSupNorm_def]
  have hcomp : ((fun u ↦ |f (a + u * (b - a))|) '' Set.Icc 0 1) =
      ((fun x ↦ |f x|) '' ((fun u ↦ a + u * (b - a)) '' Set.Icc 0 1)) := by
    rw [Set.image_image]
  rw [hcomp, image_affine_Icc hab]

private lemma intervalBernsteinApprox_affine_pullback {a b : ℝ} (hab : a < b) (m : ℕ)
    (f : ℝ → ℝ) (u : ℝ) :
    Polynomial.intervalBernsteinApprox 0 1 m (fun t ↦ f (a + t * (b - a))) u =
      Polynomial.intervalBernsteinApprox a b m f (a + u * (b - a)) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [Polynomial.intervalBernsteinApprox_def, Polynomial.intervalBernsteinApprox_def]
  have hfun : (fun t : ℝ ↦ f (a + (0 + t * (1 - 0)) * (b - a))) =
      fun t : ℝ ↦ f (a + t * (b - a)) := by
    ext t
    congr 1
    ring
  have harg : (u - 0) / (1 - 0) = (a + u * (b - a) - a) / (b - a) := by
    rw [add_sub_cancel_left, mul_div_cancel_right₀ u hba]
    ring
  rw [hfun, harg]

/-- Affine pullback equivariance of `iteratedBernsteinOp` between $[0, 1]$ and $[a, b]$
($a < b$). -/
theorem iteratedBernsteinOp_affine_pullback {a b : ℝ} (hab : a < b) (m ℓ : ℕ) (f : ℝ → ℝ)
    (u : ℝ) :
    iteratedBernsteinOp 0 1 m ℓ (fun t ↦ f (a + t * (b - a))) u =
      iteratedBernsteinOp a b m ℓ f (a + u * (b - a)) := by
  induction ℓ generalizing u with
  | zero => simp
  | succ ℓ ih =>
      have hprev : iteratedBernsteinOp 0 1 m ℓ (fun t ↦ f (a + t * (b - a))) =
          fun t ↦ iteratedBernsteinOp a b m ℓ f (a + t * (b - a)) := by
        ext t
        exact ih t
      rw [iteratedBernsteinOp_succ, iteratedBernsteinOp_succ,
        intervalBernsteinApprox_affine_pullback hab m f u, ih u, hprev,
        intervalBernsteinApprox_affine_pullback hab m (iteratedBernsteinOp a b m ℓ f) u]

private lemma iteratedDeriv_affine_pullback (a b : ℝ) (k : ℕ) (f : ℝ → ℝ) (u : ℝ) :
    iteratedDeriv k (fun t ↦ f (a + t * (b - a))) u =
      (b - a) ^ k * iteratedDeriv k f (a + u * (b - a)) := by
  have hfun : (fun t : ℝ ↦ f (a + t * (b - a))) =
      fun t : ℝ ↦ (fun y ↦ f (a + y)) ((b - a) * t) := by
    ext t
    dsimp only
    congr 1
    ring
  rw [hfun]
  have hm := congrFun (TauCeti.iteratedDeriv_comp_mul_left k (b - a) (fun y ↦ f (a + y))) u
  simp only [smul_eq_mul] at hm
  rw [hm, iteratedDeriv_comp_const_add, mul_comm (b - a) u]

private lemma eLpNorm_top_affine_pullback {a b : ℝ} (hab : a < b) (H : ℝ → ℝ) :
    eLpNorm (fun u ↦ H (a + u * (b - a))) ⊤ (volume.restrict (Set.Ioo 0 1)) =
      eLpNorm H ⊤ (volume.restrict (Set.Ioo a b)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let Φ : ℝ ≃ₜ ℝ := (Homeomorph.mulRight₀ (b - a) hba.ne').trans (Homeomorph.addLeft a)
  have hcomp : (fun u ↦ H (a + u * (b - a))) = H ∘ Φ := rfl
  have hmap_vol : Measure.map Φ volume = ENNReal.ofReal |(b - a)⁻¹| • volume := by
    calc Measure.map Φ volume
        = Measure.map ((a + ·) ∘ (· * (b - a))) volume := rfl
      _ = Measure.map (a + ·) (Measure.map (· * (b - a)) volume) :=
          (Measure.map_map (measurable_const_add a) (measurable_mul_const (b - a))).symm
      _ = Measure.map (a + ·) (ENNReal.ofReal |(b - a)⁻¹| • volume) := by
          rw [Real.map_volume_mul_right hba.ne']
      _ = ENNReal.ofReal |(b - a)⁻¹| • Measure.map (a + ·) volume :=
          Measure.map_smul _ (measurable_const_add a).aemeasurable
      _ = ENNReal.ofReal |(b - a)⁻¹| • volume := by rw [map_add_left_eq_self]
  have hpre : Φ ⁻¹' Set.Ioo a b = Set.Ioo 0 1 := preimage_affine_Ioo hab
  have hmap_rest : Measure.map Φ (volume.restrict (Set.Ioo 0 1)) =
      ENNReal.ofReal |(b - a)⁻¹| • (volume.restrict (Set.Ioo a b)) := by
    rw [← hpre, ← Φ.measurableEmbedding.restrict_map volume (Set.Ioo a b), hmap_vol,
      Measure.restrict_smul]
  have hc_ne : ENNReal.ofReal |(b - a)⁻¹| ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (abs_pos.mpr (inv_ne_zero hba.ne'))
  rw [hcomp, ← Φ.measurableEmbedding.eLpNorm_map_measure, hmap_rest,
    eLpNorm_smul_measure_of_ne_zero hc_ne]
  simp

/-- Scale invariance of the Ditzian--Totik weighted $r$-th Sobolev seminorm under affine pullback
from $[a, b]$ to $[0, 1]$ ($a < b$). -/
theorem ditzianTotikSeminorm_affine_pullback {a b : ℝ} (hab : a < b) (r : ℕ) (f : ℝ → ℝ) :
    ditzianTotikSeminorm 0 1 r (fun u ↦ f (a + u * (b - a))) = ditzianTotikSeminorm a b r f := by
  rw [ditzianTotikSeminorm_def, ditzianTotikSeminorm_def]
  let H : ℝ → ℝ := fun x ↦ ditzianTotikWeight a b x ^ r * iteratedDeriv r f x
  have hint : (fun u ↦ ditzianTotikWeight 0 1 u ^ r *
        iteratedDeriv r (fun t ↦ f (a + t * (b - a))) u) =
      fun u ↦ H (a + u * (b - a)) := by
    ext u
    dsimp only [H]
    rw [iteratedDeriv_affine_pullback, ditzianTotikWeight_affine_pullback hab.le u, mul_pow]
    ring
  rw [hint, eLpNorm_top_affine_pullback hab H]

/-- Scale invariance of the full Ditzian--Totik Sobolev norm $\|f\|_{W_r([a, b])}$ under affine
pullback from $[a, b]$ to $[0, 1]$ ($a < b$). -/
theorem ditzianTotikSobolevNorm_affine_pullback {a b : ℝ} (hab : a < b) (r : ℕ) (f : ℝ → ℝ) :
    ditzianTotikSobolevNorm 0 1 r (fun u ↦ f (a + u * (b - a))) =
      ditzianTotikSobolevNorm a b r f := by
  rw [ditzianTotikSobolevNorm_def, ditzianTotikSobolevNorm_def,
    intervalSupNorm_affine_pullback hab, ditzianTotikSeminorm_affine_pullback hab]

/-- Affine pullback preserves membership in the Ditzian--Totik weighted Sobolev space: if
$f \in W_r([a, b])$ with $a < b$, then $u \mapsto f(a + u(b - a))$ belongs to $W_r([0, 1])$. -/
theorem InDitzianTotikSobolev.affine_pullback {a b : ℝ} (hab : a < b) {r : ℕ} {f : ℝ → ℝ}
    (hf : InDitzianTotikSobolev a b r f) :
    InDitzianTotikSobolev 0 1 r (fun u ↦ f (a + u * (b - a))) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [inDitzianTotikSobolev_def] at hf ⊢
  rcases hf with ⟨hr, hf_cont, hf_cd, g, _, hg_int, hg_ftc, hg_lp⟩
  have hφ_cont : Continuous (fun u : ℝ ↦ a + u * (b - a)) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hφ_cd : ContDiff ℝ (r - 1) (fun u : ℝ ↦ a + u * (b - a)) :=
    contDiff_const.add (contDiff_id.mul contDiff_const)
  have hcont01 : ContinuousOn (fun u ↦ f (a + u * (b - a))) (Set.Icc 0 1) :=
    hf_cont.comp hφ_cont.continuousOn fun u hu ↦ ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hcd01 : ContDiffOn ℝ (r - 1) (fun u ↦ f (a + u * (b - a))) (Set.Ioo 0 1) :=
    hf_cd.comp hφ_cd.contDiffOn fun u hu ↦ ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  let g₀ : ℝ → ℝ := fun u ↦ (b - a) ^ r * g (a + u * (b - a))
  let H : ℝ → ℝ := fun x ↦ ditzianTotikWeight a b x ^ r * g x
  have hwt_eq : (fun u ↦ ditzianTotikWeight 0 1 u ^ r * g₀ u) =
      fun u ↦ H (a + u * (b - a)) := by
    ext u
    dsimp only [g₀, H]
    rw [ditzianTotikWeight_affine_pullback hab.le u, mul_pow]
    ring
  have hlp01 : eLpNorm (fun u ↦ ditzianTotikWeight 0 1 u ^ r * g₀ u) ⊤
      (volume.restrict (Set.Ioo 0 1)) ≠ ⊤ := by
    rw [hwt_eq, eLpNorm_top_affine_pullback hab H]
    exact hg_lp
  have hmeas01 : AEStronglyMeasurable (fun u ↦ ditzianTotikWeight 0 1 u ^ r * g₀ u)
      (volume.restrict (Set.Ioo 0 1)) :=
    aestronglyMeasurable_of_eLpNorm_ne_top hlp01
  refine ⟨hr, hcont01, hcd01, g₀, hmeas01, ?_, ?_, hlp01⟩
  · intro c d hc0 hcd hd1
    have hac' : a < a + c * (b - a) := by nlinarith
    have hcd' : a + c * (b - a) ≤ a + d * (b - a) := by nlinarith
    have hdb' : a + d * (b - a) < b := by nlinarith
    have hint_ab := hg_int (a + c * (b - a)) (a + d * (b - a)) hac' hcd' hdb'
    have hint_shift : IntervalIntegrable (fun y ↦ g (a + y)) volume
        (c * (b - a)) (d * (b - a)) := by
      simpa using hint_ab.comp_add_left a eNorm_ne_top
    have hint_mul : IntervalIntegrable (fun u ↦ g (a + u * (b - a))) volume c d := by
      simpa [mul_div_cancel_right₀ _ hba.ne'] using
        hint_shift.comp_mul_right (c := b - a) eNorm_ne_top eNorm_ne_top
    exact hint_mul.const_mul ((b - a) ^ r)
  · intro c d hc0 hcd hd1 u hu
    have hac' : a < a + c * (b - a) := by nlinarith
    have hcd' : a + c * (b - a) ≤ a + d * (b - a) := by nlinarith
    have hdb' : a + d * (b - a) < b := by nlinarith
    have hu' : a + u * (b - a) ∈ Set.Icc (a + c * (b - a)) (a + d * (b - a)) :=
      ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    have hftc := hg_ftc (a + c * (b - a)) (a + d * (b - a)) hac' hcd' hdb' (a + u * (b - a)) hu'
    rw [iteratedDeriv_affine_pullback, iteratedDeriv_affine_pullback, ← mul_sub, hftc]
    dsimp only [g₀]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_right (fun y ↦ g (a + y)) hba.ne',
      intervalIntegral.integral_comp_add_left g a, smul_eq_mul, ← mul_assoc]
    congr 1
    have hpow : (b - a) ^ r = (b - a) ^ (r - 1) * (b - a) := by
      conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ]
    rw [hpow, mul_inv_cancel_right₀ hba.ne']

/-! ### Gonska--Zhou Convergence Theorem and Interval Corollaries -/

/-- **Gonska--Zhou convergence theorem on $[0, 1]$** (H. H. Gonska and X.-l. Zhou,
"Approximation theorems for the iterated Boolean sums of Bernstein operators", *Journal of
Computational and Applied Mathematics* 53(1):21--31, 1994, Theorem 2.1; Z. Ditzian and V. Totik,
*Moduli of Smoothness*, Springer Series in Computational Mathematics, Vol. 9, Springer-Verlag,
New York, 1987, Theorem 2.1.1): for every iteration order $\ell \ge 1$ and smoothness index
$1 \le r \le 2\ell$, there exists a constant $C > 0$ depending only on $\ell$ and $r$ such that
for every degree $m \ge 1$ and every $f \in W_r([0, 1])$,
$\|f - B_{m, \ell}^{[0, 1]} f\|_{C([0, 1])} \le C m^{-r / 2} \|f\|_{W_r([0, 1])}$. -/
theorem gonska_zhou_iteratedBernstein_unit (ℓ r : ℕ) (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r)
    (hrℓ : r ≤ 2 * ℓ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 1 ≤ m → ∀ (f : ℝ → ℝ), InDitzianTotikSobolev 0 1 r f →
      intervalSupNorm 0 1 (fun x ↦ f x - iteratedBernsteinOp 0 1 m ℓ f x) ≤
        C / (Real.sqrt m) ^ r * ditzianTotikSobolevNorm 0 1 r f := by
  obtain ⟨C, hC_pos, hbd⟩ := intervalSupNorm_iteratedBernsteinRemainder_le ℓ r hℓ hr hrℓ
  refine ⟨C, hC_pos, fun m hm f hf ↦ ?_⟩
  have heq : (fun x ↦ f x - iteratedBernsteinOp 0 1 m ℓ f x) =
      iteratedBernsteinRemainder m ℓ f := by
    have hstep_fn : (fun g t ↦ g t - Polynomial.intervalBernsteinApprox 0 1 m g t) =
        bernsteinRemainder m := by
      ext g t
      exact (bernsteinRemainder_def m g t).symm
    ext x
    rw [sub_iteratedBernsteinOp_eq_iterate 0 1 m ℓ f x, hstep_fn,
      iteratedBernsteinRemainder_def]
  rw [heq]
  exact hbd hm hf

/-- Scale-invariant Gonska--Zhou convergence rate on arbitrary compact intervals $[a, b]$
($a < b$): for $\ell \ge 1$ and $1 \le r \le 2\ell$, there exists a universal constant $C > 0$
independent of $a, b, m, f$ such that
$\|f - B_{m, \ell}^{[a, b]} f\|_{C([a, b])} \le C (\sqrt{m})^{-r} \|f\|_{W_r([a, b])}$ for all
$a < b$, $m \ge 1$, and $f \in W_r([a, b])$. -/
theorem gonska_zhou_iteratedBernstein (ℓ r : ℕ) (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) (hrℓ : r ≤ 2 * ℓ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b : ℝ}, a < b → ∀ (m : ℕ), 1 ≤ m → ∀ (f : ℝ → ℝ),
      InDitzianTotikSobolev a b r f →
        intervalSupNorm a b (fun x ↦ f x - iteratedBernsteinOp a b m ℓ f x) ≤
          C / (Real.sqrt m) ^ r * ditzianTotikSobolevNorm a b r f := by
  obtain ⟨C, hC_pos, hunit⟩ := gonska_zhou_iteratedBernstein_unit ℓ r hℓ hr hrℓ
  refine ⟨C, hC_pos, fun {a b} hab m hm f hf ↦ ?_⟩
  let f₀ : ℝ → ℝ := fun u ↦ f (a + u * (b - a))
  have herr_pull :
      intervalSupNorm a b (fun x ↦ f x - iteratedBernsteinOp a b m ℓ f x) =
        intervalSupNorm 0 1 (fun u ↦ f₀ u - iteratedBernsteinOp 0 1 m ℓ f₀ u) := by
    rw [← intervalSupNorm_affine_pullback hab]
    congr 1
    ext u
    rw [iteratedBernsteinOp_affine_pullback hab m ℓ f u]
  rw [herr_pull, ← ditzianTotikSobolevNorm_affine_pullback hab r f]
  exact hunit m hm f₀ (hf.affine_pullback hab)

/-- Real-power formulation of the Gonska--Zhou convergence rate on $[a, b]$ ($a < b$): for
$\ell \ge 1$ and $1 \le r \le 2\ell$, there exists $C > 0$ independent of $a, b, m, f$ such that
$\|f - B_{m, \ell}^{[a, b]} f\|_{C([a, b])} \le C m^{-r / 2} \|f\|_{W_r([a, b])}$ for all
$a < b$, $m \ge 1$, and $f \in W_r([a, b])$. -/
theorem gonska_zhou_iteratedBernstein_rpow (ℓ r : ℕ) (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r)
    (hrℓ : r ≤ 2 * ℓ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b : ℝ}, a < b → ∀ (m : ℕ), 1 ≤ m → ∀ (f : ℝ → ℝ),
      InDitzianTotikSobolev a b r f →
        intervalSupNorm a b (fun x ↦ f x - iteratedBernsteinOp a b m ℓ f x) ≤
          C * (m : ℝ) ^ (-(r : ℝ) / 2) * ditzianTotikSobolevNorm a b r f := by
  obtain ⟨C, hC_pos, hbound⟩ := gonska_zhou_iteratedBernstein ℓ r hℓ hr hrℓ
  refine ⟨C, hC_pos, fun {a b} hab m hm f hf ↦ ?_⟩
  have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hrpow : C / (Real.sqrt m) ^ r = C * (m : ℝ) ^ (-(r : ℝ) / 2) := by
    rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hm_nonneg,
      ← Real.rpow_neg hm_nonneg]
    congr 2
    ring
  rw [← hrpow]
  exact hbound hab m hm f hf

end Approximation
