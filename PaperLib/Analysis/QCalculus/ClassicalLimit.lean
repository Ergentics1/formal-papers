module

public import PaperLib.Analysis.QCalculus.Basic
public import PaperLib.Analysis.SpecialFunctions.Racah

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Classical $q \uparrow 1$ Limits in $q$-Calculus and Basic Hypergeometric Series

Reusable Layer 3 theory of classical $q \uparrow 1$ limits along `𝓝[<] (1 : ℝ)` (casting
`q : ℝ` to `(q : ℂ)`) built on `TauCeti.qPochhammer`, `TauCeti.qPochhammerInf`,
`QAnalogue.qInt`, `QAnalogue.qFactorial`, `QAnalogue.qBinom`, `QCalculus.basicHypergeom`, and
`Hypergeometric.generalized`:

1. **Elementary $q$-bracket, $q$-Pochhammer, and $q$-binomial limits**:
   $(1 - q^a)/(1 - q) \to a$, $[n]_q \to n$, $[n]_q! \to n!$, $\binom{n}{k}_q \to \binom{n}{k}$,
   $(q; q)_n / (1 - q)^n \to n!$, $(1 - q)^n / (q; q)_n \to (n!)^{-1}$,
   $(q^a; q)_k / (1 - q)^k \to (a)_k$, and $(q^{-n}; q)_k / (1 - q)^k \to (-n)_k$.
2. **Logarithmic expansion and infinite $q$-Pochhammer limits**:
   $(w; q)_\infty = \exp\bigl(-\sum_{m=1}^\infty \frac{w^m}{m(1 - q^m)}\bigr)$ on the open bidisk,
   $(t(1 - q); q)_\infty \to e^{-t}$, $(t(1 - q); q)_\infty^{-1} \to e^t$, and
   $(q^a t; q)_\infty / (t; q)_\infty \to (1 - t)^{-a}$ (with its reciprocal $(1 - t)^a$) for
   $\lVert t \rVert < 1$.
3. **Basic hypergeometric to generalized hypergeometric limits**:
   termwise limits of `QCalculus.basicHypergeomTerm` to `Hypergeometric.generalizedCoeff`,
   terminating limits to `Hypergeometric.terminatingGeneralized` at $a_{i_0} = -n$, and the
   infinite-series ${}_2\phi_2 \to {}_2F_2$ limit by dominated convergence.
4. **Non-vacuity and sharpness witnesses**:
   explicit evaluations at $(a, t) = (1, 1/2)$ and ${}_2\phi_2(q, q; q, q; q, q - 1) \to e$, plus a
   sharpness counterexample at $(a, t) = (1 / 2, 2)$ showing that $\lVert t \rVert < 1$ cannot be
   dropped even away from zeros of the denominator.

## Main declarations

* `QCalculus.tendsto_one_sub_cpow_div_one_sub_nhdsLT_one`, `QCalculus.tendsto_qInt_nhdsLT_one`,
  `QCalculus.tendsto_qFactorial_nhdsLT_one`, `QCalculus.tendsto_qBinom_nhdsLT_one`,
  `QCalculus.tendsto_qPochhammer_self_div_one_sub_pow_nhdsLT_one`,
  `QCalculus.tendsto_one_sub_pow_div_qPochhammer_nhdsLT_one`,
  `QCalculus.tendsto_qPochhammer_cpow_div_one_sub_pow_nhdsLT_one`,
  `QCalculus.tendsto_qPochhammer_inv_pow_div_one_sub_pow_nhdsLT_one`.
* `QCalculus.qPochhammerInf_eq_exp_neg_tsum`,
  `QCalculus.tendsto_qPochhammerInf_mul_one_sub_nhdsLT_one`,
  `QCalculus.tendsto_inv_qPochhammerInf_mul_one_sub_nhdsLT_one`,
  `QCalculus.tendsto_qPochhammerInf_cpow_div_nhdsLT_one`,
  `QCalculus.tendsto_qPochhammerInf_div_cpow_nhdsLT_one`.
* `QCalculus.tendsto_basicHypergeomTerm_of_tendsto_arg`,
  `QCalculus.tendsto_basicHypergeomTerm_nhdsLT_one`,
  `QCalculus.tendsto_basicHypergeom_terminating_of_tendsto_arg`,
  `QCalculus.tendsto_basicHypergeom_terminating_nhdsLT_one`,
  `QCalculus.tendsto_basicHypergeom_two_two_nhdsLT_one`.
* `QCalculus.tendsto_qPochhammerInf_cpow_div_one_half_witness`,
  `QCalculus.tendsto_qPochhammerInf_div_cpow_one_half_witness`,
  `QCalculus.tendsto_basicHypergeom_two_two_exp_witness`,
  `QCalculus.not_tendsto_qPochhammerInf_cpow_div_two_nhdsLT_one`.
-/

@[expose] public section

namespace QCalculus

open Filter Finset Polynomial
open scoped Topology

/-! ### Elementary $q$-bracket, $q$-Pochhammer, and $q$-binomial classical limits -/

section ElementaryLimits

private lemma tendsto_ofReal_nhdsLT_one :
    Tendsto (fun q : ℝ ↦ (q : ℂ)) (𝓝[<] 1) (𝓝 (1 : ℂ)) :=
  (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds

private lemma tendsto_cpow_nhdsLT_one (a : ℂ) :
    Tendsto (fun q : ℝ ↦ (q : ℂ) ^ a) (𝓝[<] 1) (𝓝 (1 : ℂ)) := by
  have hcont : ContinuousAt (fun z : ℂ ↦ z ^ a) 1 :=
    (Complex.hasStrictDerivAt_cpow_const Complex.one_mem_slitPlane).hasDerivAt.continuousAt
  simpa only [Function.comp_def, Complex.one_cpow] using
    hcont.tendsto.comp tendsto_ofReal_nhdsLT_one

/-- Classical $q \uparrow 1$ limit of the complex $q$-bracket:
$\lim_{q \to 1^-} \frac{1 - q^a}{1 - q} = a$ for all $a \in \mathbb{C}$. -/
theorem tendsto_one_sub_cpow_div_one_sub_nhdsLT_one (a : ℂ) :
    Tendsto (fun q : ℝ ↦ (1 - (q : ℂ) ^ a) / (1 - (q : ℂ))) (𝓝[<] 1) (𝓝 a) := by
  have hderiv : HasDerivAt (fun z : ℂ ↦ z ^ a) a 1 := by
    simpa only [Complex.one_cpow, mul_one] using
      (Complex.hasStrictDerivAt_cpow_const (c := a) Complex.one_mem_slitPlane).hasDerivAt
  have hslope : Tendsto (fun z : ℂ ↦ (z ^ a - 1) / (z - 1)) (𝓝[≠] 1) (𝓝 a) :=
    (hasDerivAt_iff_tendsto_slope.mp hderiv).congr fun _ ↦ by simp [slope_def_field]
  have hmap : Tendsto (fun q : ℝ ↦ (q : ℂ)) (𝓝[<] 1) (𝓝[≠] (1 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_ofReal_nhdsLT_one
      (by filter_upwards [self_mem_nhdsWithin] with q hq; exact Complex.ofReal_ne_one.mpr hq.ne)
  refine (hslope.comp hmap).congr fun q ↦ ?_
  dsimp only [Function.comp_apply]; rw [← neg_div_neg_eq, neg_sub, neg_sub]

/-- Classical $q \uparrow 1$ limit of the $q$-integer: $[n]_q \to n$ as $q \to 1^-$. -/
theorem tendsto_qInt_nhdsLT_one (n : ℕ) :
    Tendsto (fun q : ℝ ↦ QAnalogue.qInt (q : ℂ) n) (𝓝[<] 1) (𝓝 (n : ℂ)) := by
  have hsum : Tendsto (fun q : ℝ ↦ ∑ i ∈ range n, (q : ℂ) ^ i) (𝓝[<] 1)
      (𝓝 (∑ _i ∈ range n, (1 : ℂ))) :=
    tendsto_finsetSum (range n) fun i _ ↦ by
      simpa only [one_pow] using tendsto_ofReal_nhdsLT_one.pow i
  simpa only [QAnalogue.qInt_def, sum_const, card_range, nsmul_eq_mul, mul_one] using hsum

/-- Classical $q \uparrow 1$ limit of the $q$-factorial: $[n]_q! \to n!$ as $q \to 1^-$. -/
theorem tendsto_qFactorial_nhdsLT_one (n : ℕ) :
    Tendsto (fun q : ℝ ↦ QAnalogue.qFactorial (q : ℂ) n)
      (𝓝[<] 1) (𝓝 (n.factorial : ℂ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, mul_comm ((n + 1 : ℕ) : ℂ)]
    simpa only [QAnalogue.qFactorial_succ] using ih.mul (tendsto_qInt_nhdsLT_one (n + 1))

/-- Classical $q \uparrow 1$ limit of the Gaussian $q$-binomial coefficient:
$\binom{n}{k}_q \to \binom{n}{k}$ as $q \to 1^-$. -/
theorem tendsto_qBinom_nhdsLT_one (n k : ℕ) :
    Tendsto (fun q : ℝ ↦ QAnalogue.qBinom (q : ℂ) n k)
      (𝓝[<] 1) (𝓝 (n.choose k : ℂ)) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hadd := ((tendsto_ofReal_nhdsLT_one.pow (k + 1)).mul (ih (k + 1))).add (ih k)
      rw [one_pow, one_mul, ← Nat.cast_add, add_comm (n.choose (k + 1)), ← Nat.choose_succ_succ]
        at hadd
      simpa only [QAnalogue.qBinom_succ_succ] using hadd

/-- Classical $q \uparrow 1$ limit of the normalized base $q$-Pochhammer symbol:
$(q; q)_n / (1 - q)^n \to n!$ as $q \to 1^-$. -/
theorem tendsto_qPochhammer_self_div_one_sub_pow_nhdsLT_one (n : ℕ) :
    Tendsto (fun q : ℝ ↦ TauCeti.qPochhammer (q : ℂ) (q : ℂ) n / (1 - (q : ℂ)) ^ n)
      (𝓝[<] 1) (𝓝 (n.factorial : ℂ)) := by
  refine (tendsto_qFactorial_nhdsLT_one n).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have h1q : (1 - (q : ℂ)) ^ n ≠ 0 :=
    pow_ne_zero n (sub_ne_zero.mpr (Complex.ofReal_ne_one.mpr hq.ne).symm)
  rw [qPochhammer_self_eq_one_sub_pow_mul_qFactorial, mul_div_cancel_left₀ _ h1q]

/-- Classical $q \uparrow 1$ limit of $(1 - q)^n / (q; q)_n \to (n!)^{-1}$. -/
theorem tendsto_one_sub_pow_div_qPochhammer_nhdsLT_one (n : ℕ) :
    Tendsto (fun q : ℝ ↦ (1 - (q : ℂ)) ^ n / TauCeti.qPochhammer (q : ℂ) (q : ℂ) n)
      (𝓝[<] 1) (𝓝 ((n.factorial : ℂ)⁻¹)) :=
  ((tendsto_qPochhammer_self_div_one_sub_pow_nhdsLT_one n).inv₀
    (Nat.cast_ne_zero.mpr n.factorial_ne_zero)).congr fun _ ↦ inv_div _ _

/-- Classical $q \uparrow 1$ limit of the normalized finite $q$-Pochhammer symbol:
$(q^a; q)_k / (1 - q)^k \to (a)_k$ as $q \to 1^-$ for all $a \in \mathbb{C}$ and
$k \in \mathbb{N}$. -/
theorem tendsto_qPochhammer_cpow_div_one_sub_pow_nhdsLT_one (a : ℂ) (k : ℕ) :
    Tendsto (fun q : ℝ ↦ TauCeti.qPochhammer ((q : ℂ) ^ a) (q : ℂ) k / (1 - (q : ℂ)) ^ k)
      (𝓝[<] 1) (𝓝 ((ascPochhammer ℂ k).eval a)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : Tendsto (fun q : ℝ ↦ (1 - (q : ℂ) ^ a * (q : ℂ) ^ k) / (1 - (q : ℂ)))
        (𝓝[<] 1) (𝓝 (a + (k : ℂ))) := by
      refine (tendsto_one_sub_cpow_div_one_sub_nhdsLT_one (a + (k : ℂ))).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
      rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hq.1.ne'), Complex.cpow_natCast]
    have hmul := ih.mul hstep
    rw [← ascPochhammer_succ_eval] at hmul
    exact hmul.congr fun q ↦ by rw [TauCeti.qPochhammer_succ, pow_succ, div_mul_div_comm]

/-- Classical $q \uparrow 1$ limit of the negative-power finite $q$-Pochhammer symbol:
$(q^{-n}; q)_k / (1 - q)^k \to (-n)_k$ as $q \to 1^-$ for all $n, k \in \mathbb{N}$. -/
theorem tendsto_qPochhammer_inv_pow_div_one_sub_pow_nhdsLT_one (n k : ℕ) :
    Tendsto
      (fun q : ℝ ↦ TauCeti.qPochhammer (((q : ℂ) ^ n)⁻¹) (q : ℂ) k / (1 - (q : ℂ)) ^ k)
      (𝓝[<] 1) (𝓝 ((ascPochhammer ℂ k).eval (-(n : ℂ)))) := by
  refine (tendsto_qPochhammer_cpow_div_one_sub_pow_nhdsLT_one (-(n : ℂ)) k).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q _
  rw [Complex.cpow_neg, Complex.cpow_natCast]

end ElementaryLimits

/-! ### Logarithmic expansion and infinite $q$-Pochhammer classical limits -/

section InfiniteQPochhammerLimits

private lemma norm_one_sub_ofReal_eq {q : ℝ} (hq1 : q ≤ 1) :
    ‖(1 : ℂ) - (q : ℂ)‖ = 1 - q := by
  rw [show (1 : ℂ) - (q : ℂ) = ((1 - q : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_of_nonneg (sub_nonneg.mpr hq1)]

private lemma norm_one_sub_cpow_div_one_sub_le (a : ℂ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ‖(1 - (x : ℂ) ^ a) / (1 - (x : ℂ))‖ ≤ ‖a‖ * max 1 (x ^ (a.re - 1)) := by
  have hderiv : ∀ u ∈ Set.Icc x 1,
      HasDerivWithinAt (fun t : ℝ ↦ (t : ℂ) ^ a) (a * (u : ℂ) ^ (a - 1)) (Set.Icc x 1) u :=
    fun u hu ↦ ((Complex.hasStrictDerivAt_cpow_const
      (Complex.ofReal_mem_slitPlane.mpr (lt_of_lt_of_le hx0 hu.1))).hasDerivAt.comp_ofReal)
      |>.hasDerivWithinAt
  have hbound : ∀ u ∈ Set.Icc x 1,
      ‖a * (u : ℂ) ^ (a - 1)‖ ≤ ‖a‖ * max 1 (x ^ (a.re - 1)) := fun u hu ↦ by
    have hu_pos : 0 < u := lt_of_lt_of_le hx0 hu.1
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos, Complex.sub_re, Complex.one_re]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg a)
    rcases le_total 0 (a.re - 1) with hpos | hneg
    · exact ((Real.rpow_le_rpow hu_pos.le hu.2 hpos).trans_eq (Real.one_rpow _)).trans
        (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hx0 hu.1 hneg).trans (le_max_right _ _)
  have hmvt := (convex_Icc x 1).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (Set.left_mem_Icc.mpr hx1.le) (Set.right_mem_Icc.mpr hx1.le)
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
  rw [Complex.ofReal_one, Complex.one_cpow, Real.norm_of_nonneg h1x_pos.le] at hmvt
  rw [norm_div, norm_one_sub_ofReal_eq hx1.le, div_le_iff₀ h1x_pos]; exact hmvt

private lemma cpow_pow_eq_ofReal_pow_cpow {q : ℝ} (hq0 : 0 < q) (a : ℂ) (n : ℕ) :
    ((q : ℂ) ^ a) ^ n = (((q ^ n : ℝ) : ℂ)) ^ a := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq0.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (pow_pos hq0 n).ne'),
    ← Complex.exp_nat_mul, ← Complex.ofReal_log hq0.le,
    ← Complex.ofReal_log (pow_pos hq0 n).le, Real.log_pow]
  congr 1; push_cast; ring

private lemma summable_double_log_series {q w : ℂ} (hq : ‖q‖ < 1) (hw : ‖w‖ < 1) :
    Summable fun p : ℕ × ℕ ↦ (w * q ^ p.1) ^ (p.2 + 1) / ((p.2 + 1 : ℕ) : ℂ) := by
  have hq_sum : Summable fun k : ℕ ↦ ‖q‖ ^ k :=
    summable_geometric_of_lt_one (norm_nonneg q) hq
  have hw_sum : Summable fun m : ℕ ↦ ‖w‖ ^ (m + 1) := by
    simpa only [pow_succ'] using (summable_geometric_of_lt_one (norm_nonneg w) hw).mul_left ‖w‖
  have hprod : Summable fun p : ℕ × ℕ ↦ ‖q‖ ^ p.1 * ‖w‖ ^ (p.2 + 1) := by
    rw [summable_prod_of_nonneg fun _ ↦ by positivity]
    dsimp only; refine ⟨fun k ↦ hw_sum.mul_left (‖q‖ ^ k), ?_⟩
    simp_rw [tsum_mul_left]; exact hq_sum.mul_right (∑' m : ℕ, ‖w‖ ^ (m + 1))
  refine hprod.of_norm_bounded fun p ↦ ?_
  rw [norm_div, norm_pow, norm_mul, norm_pow, Complex.norm_natCast]
  have hqm : (‖q‖ ^ p.1) ^ (p.2 + 1) ≤ ‖q‖ ^ p.1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity)
      (pow_le_of_le_one (norm_nonneg q) hq.le (Nat.succ_ne_zero p.2)) p.1
  calc
    (‖w‖ * ‖q‖ ^ p.1) ^ (p.2 + 1) / ((p.2 + 1 : ℕ) : ℝ)
        ≤ (‖w‖ * ‖q‖ ^ p.1) ^ (p.2 + 1) :=
          div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos p.2)
    _ = (‖q‖ ^ p.1) ^ (p.2 + 1) * ‖w‖ ^ (p.2 + 1) := by rw [mul_pow, mul_comm]
    _ ≤ ‖q‖ ^ p.1 * ‖w‖ ^ (p.2 + 1) := mul_le_mul_of_nonneg_right hqm (by positivity)

/-- Logarithmic Lambert-series representation of the infinite $q$-Pochhammer symbol on the bidisk:
for $\lVert q \rVert < 1$ and $\lVert w \rVert < 1$,
$(w; q)_\infty = \exp\bigl(-\sum_{m=0}^\infty \frac{w^{m+1}}{(m + 1)(1 - q^{m+1})}\bigr)$. -/
theorem qPochhammerInf_eq_exp_neg_tsum {q w : ℂ} (hq : ‖q‖ < 1) (hw : ‖w‖ < 1) :
    TauCeti.qPochhammerInf w q =
      Complex.exp (-∑' m : ℕ, w ^ (m + 1) / (((m + 1 : ℕ) : ℂ) * (1 - q ^ (m + 1)))) := by
  have hwqk : ∀ k : ℕ, ‖w * q ^ k‖ < 1 := fun k ↦ by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg w)
      (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hw
  have hlog_eq : ∀ k : ℕ,
      Complex.log (1 - w * q ^ k) =
        -∑' m : ℕ, (w * q ^ k) ^ (m + 1) / ((m + 1 : ℕ) : ℂ) := fun k ↦ by
    have hts : ∑' m : ℕ, (w * q ^ k) ^ (m + 1) / ((m + 1 : ℕ) : ℂ) =
        -Complex.log (1 - w * q ^ k) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (Complex.hasSum_taylorSeries_neg_log' (hwqk k)).tsum_eq
    rw [hts, neg_neg]
  have hdouble : Summable (Function.uncurry fun k m : ℕ ↦
      (w * q ^ k) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) := summable_double_log_series hq hw
  have hlog_sum : Summable fun k : ℕ ↦ Complex.log (1 - w * q ^ k) :=
    hdouble.prod.neg.congr fun k ↦ (hlog_eq k).symm
  have hpoch_exp : ∀ N : ℕ,
      TauCeti.qPochhammer w q N = Complex.exp (∑ k ∈ range N, Complex.log (1 - w * q ^ k)) := by
    intro N; rw [TauCeti.qPochhammer_def, Complex.exp_sum]
    refine prod_congr rfl fun k _ ↦ (Complex.exp_log (sub_ne_zero.mpr fun h ↦ ?_)).symm
    have := hwqk k; rw [← h, norm_one] at this; exact lt_irrefl 1 this
  have htend_exp := ((Complex.continuous_exp.tendsto _).comp
    hlog_sum.hasSum.tendsto_sum_nat).congr fun N ↦ (hpoch_exp N).symm
  rw [tendsto_nhds_unique (TauCeti.tendsto_qPochhammer hq w) htend_exp]
  congr 1
  rw [tsum_congr hlog_eq, tsum_neg, ← hdouble.tsum_comm]
  congr 1; refine tsum_congr fun m ↦ ?_
  have hqm : ‖q ^ (m + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)
  have hterm : (fun k : ℕ ↦ (w * q ^ k) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) =
      fun k : ℕ ↦ (w ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) * (q ^ (m + 1)) ^ k :=
    funext fun k ↦ by
      rw [mul_pow, ← pow_mul, mul_comm k (m + 1), pow_mul, div_mul_eq_mul_div]
  rw [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hqm, div_mul_eq_div_div,
    ← div_eq_mul_inv]

private lemma summable_lambert_series {q w : ℂ} (hq : ‖q‖ < 1) (hw : ‖w‖ < 1) :
    Summable fun m : ℕ ↦ w ^ (m + 1) / (((m + 1 : ℕ) : ℂ) * (1 - q ^ (m + 1))) := by
  have hq1_pos : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  have hmaj : Summable fun m : ℕ ↦ ‖w‖ ^ (m + 1) / (1 - ‖q‖) := by
    simpa only [pow_succ'] using
      ((summable_geometric_of_lt_one (norm_nonneg w) hw).mul_left ‖w‖).div_const (1 - ‖q‖)
  refine hmaj.of_norm_bounded fun m ↦ ?_
  rw [norm_div, norm_pow, norm_mul, Complex.norm_natCast]
  have h1q : 1 - ‖q‖ ≤ ‖1 - q ^ (m + 1)‖ := by
    have hrev := norm_sub_norm_le (1 : ℂ) (q ^ (m + 1))
    rw [norm_one, norm_pow] at hrev
    have hpow : ‖q‖ ^ (m + 1) ≤ ‖q‖ := by
      simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.succ_pos m)
    linarith
  have hden : 1 - ‖q‖ ≤ ((m + 1 : ℕ) : ℝ) * ‖1 - q ^ (m + 1)‖ := by
    simpa only [one_mul] using
      mul_le_mul (by exact_mod_cast Nat.succ_pos m : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)) h1q
        hq1_pos.le (by positivity)
  exact div_le_div_of_nonneg_left (by positivity) hq1_pos hden

/-- Classical $q \uparrow 1$ limit of the $q$-exponential infinite product:
$(t (1 - q); q)_\infty \to e^{-t}$ as $q \to 1^-$ for all $t \in \mathbb{C}$. -/
theorem tendsto_qPochhammerInf_mul_one_sub_nhdsLT_one (t : ℂ) :
    Tendsto (fun q : ℝ ↦ TauCeti.qPochhammerInf (t * (1 - (q : ℂ))) (q : ℂ))
      (𝓝[<] 1) (𝓝 (Complex.exp (-t))) := by
  let f : ℝ → ℕ → ℂ := fun q m ↦
    (t * (1 - (q : ℂ))) ^ (m + 1) / (((m + 1 : ℕ) : ℂ) * (1 - (q : ℂ) ^ (m + 1)))
  have h1q_tend : Tendsto (fun q : ℝ ↦ 1 - q) (𝓝[<] 1) (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, id_eq] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun q : ℝ ↦ q) (𝓝[<] 1) (𝓝 (1 : ℝ)))
  have ht1q_ev : ∀ᶠ q : ℝ in 𝓝[<] 1, ‖t‖ * (1 - q) < 1 / 2 :=
    (by simpa only [mul_zero] using h1q_tend.const_mul ‖t‖ :
      Tendsto (fun q : ℝ ↦ ‖t‖ * (1 - q)) (𝓝[<] 1) (𝓝 (0 : ℝ))).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have htail_tend :
      Tendsto (fun q : ℝ ↦ ∑' m : ℕ, f q (m + 1)) (𝓝[<] 1) (𝓝 (0 : ℂ)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [mul_zero] using h1q_tend.const_mul (2 * ‖t‖ ^ 2))
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one, ht1q_ev] with q hq hsmall
    have h1q_pos : 0 < 1 - q := sub_pos.mpr hq.2
    have hterm_le :
        ∀ m : ℕ, ‖f q (m + 1)‖ ≤ ‖t‖ ^ 2 * (1 - q) * (1 / 2 : ℝ) ^ m := fun m ↦ by
      dsimp only [f]
      rw [norm_div, norm_pow, norm_mul, norm_one_sub_ofReal_eq hq.2.le, norm_mul,
        Complex.norm_natCast]
      have hqint_ge1 : (1 : ℝ) ≤ QAnalogue.qInt q (m + 2) := by
        rw [QAnalogue.qInt_succ']
        linarith [mul_nonneg hq.1.le (qInt_pos hq.1.le (Nat.succ_pos m)).le]
      have hden_ge : 1 - q ≤ ((m + 2 : ℕ) : ℝ) * ‖1 - (q : ℂ) ^ (m + 2)‖ := by
        have hfac :
            1 - (q : ℂ) ^ (m + 2) = (((1 - q) * QAnalogue.qInt q (m + 2) : ℝ) : ℂ) := by
          exact_mod_cast (QAnalogue.one_sub_mul_qInt q (m + 2)).symm
        rw [hfac, Complex.norm_of_nonneg (mul_nonneg h1q_pos.le (zero_le_one.trans hqint_ge1))]
        simpa only [one_mul, mul_one] using mul_le_mul
          (by exact_mod_cast Nat.succ_pos (m + 1) : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ))
          (mul_le_mul_of_nonneg_left hqint_ge1 h1q_pos.le) (by positivity) (by positivity)
      calc
        (‖t‖ * (1 - q)) ^ (m + 2) / (((m + 2 : ℕ) : ℝ) * ‖1 - (q : ℂ) ^ (m + 2)‖)
            ≤ (‖t‖ * (1 - q)) ^ (m + 2) / (1 - q) :=
              div_le_div_of_nonneg_left (by positivity) h1q_pos hden_ge
        _ = ‖t‖ ^ 2 * (1 - q) * (‖t‖ * (1 - q)) ^ m := by
              rw [pow_add, mul_pow]; field_simp [h1q_pos.ne']
        _ ≤ ‖t‖ ^ 2 * (1 - q) * (1 / 2 : ℝ) ^ m :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsmall.le m)
                (by positivity)
    have hgeom : Summable fun m : ℕ ↦ ‖t‖ ^ 2 * (1 - q) * (1 / 2 : ℝ) ^ m :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left _
    have hsum_norm : Summable fun m : ℕ ↦ ‖f q (m + 1)‖ :=
      hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
    calc
      ‖∑' m : ℕ, f q (m + 1)‖ ≤ ∑' m : ℕ, ‖f q (m + 1)‖ :=
          norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' m : ℕ, ‖t‖ ^ 2 * (1 - q) * (1 / 2 : ℝ) ^ m :=
          hsum_norm.tsum_le_tsum hterm_le hgeom
      _ = 2 * ‖t‖ ^ 2 * (1 - q) := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num; ring
  have hexp : Tendsto (fun q : ℝ ↦ Complex.exp (-(t + ∑' m : ℕ, f q (m + 1))))
      (𝓝[<] 1) (𝓝 (Complex.exp (-t))) := by
    simpa only [Function.comp_def, add_zero] using
      (Complex.continuous_exp.tendsto _).comp (tendsto_const_nhds.add htail_tend).neg
  refine hexp.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one, ht1q_ev] with q hq hsmall
  have hq_norm : ‖(q : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hq.1.le]; exact hq.2
  have hw_norm : ‖t * (1 - (q : ℂ))‖ < 1 := by
    rw [norm_mul, norm_one_sub_ofReal_eq hq.2.le]; linarith
  have h1q : 1 - (q : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_ne_one.mpr hq.2.ne).symm
  have hs : Summable (f q) := summable_lambert_series hq_norm hw_norm
  rw [qPochhammerInf_eq_exp_neg_tsum hq_norm hw_norm]
  congr 2; rw [hs.tsum_eq_zero_add]; congr 1
  simp [f, mul_div_cancel_right₀ t h1q]

/-- Classical $q \uparrow 1$ limit of the reciprocal $q$-exponential infinite product:
$(t (1 - q); q)_\infty^{-1} \to e^t$ as $q \to 1^-$ for all $t \in \mathbb{C}$. -/
theorem tendsto_inv_qPochhammerInf_mul_one_sub_nhdsLT_one (t : ℂ) :
    Tendsto (fun q : ℝ ↦ (TauCeti.qPochhammerInf (t * (1 - (q : ℂ))) (q : ℂ))⁻¹)
      (𝓝[<] 1) (𝓝 (Complex.exp t)) := by
  simpa only [Complex.exp_neg, inv_inv] using
    (tendsto_qPochhammerInf_mul_one_sub_nhdsLT_one t).inv₀ (Complex.exp_ne_zero (-t))

/-- Classical $q \uparrow 1$ limit of the $q$-binomial infinite-product ratio on the open unit disk:
for all $a \in \mathbb{C}$ and $t \in \mathbb{C}$ with $\lVert t \rVert < 1$,
$\frac{(q^a t; q)_\infty}{(t; q)_\infty} \to (1 - t)^{-a}$ as $q \to 1^-$. -/
theorem tendsto_qPochhammerInf_cpow_div_nhdsLT_one (a : ℂ) {t : ℂ} (ht : ‖t‖ < 1) :
    Tendsto (fun q : ℝ ↦
        TauCeti.qPochhammerInf ((q : ℂ) ^ a * t) (q : ℂ) / TauCeti.qPochhammerInf t (q : ℂ))
      (𝓝[<] 1) (𝓝 ((1 - t) ^ (-a))) := by
  let r : ℝ := (‖t‖ + 1) / 2
  have hr_gt : ‖t‖ < r := by dsimp only [r]; linarith
  have hr_lt : r < 1 := by dsimp only [r]; linarith
  have hqat_ev : ∀ᶠ q : ℝ in 𝓝[<] 1, ‖(q : ℂ) ^ a * t‖ < 1 :=
    (by simpa only [one_mul] using ((tendsto_cpow_nhdsLT_one a).mul_const t).norm :
      Tendsto (fun q : ℝ ↦ ‖(q : ℂ) ^ a * t‖) (𝓝[<] 1) (𝓝 ‖t‖)).eventually
      (gt_mem_nhds ht)
  have hqre_ev : ∀ᶠ q : ℝ in 𝓝[<] 1, q ^ (a.re - 1) * ‖t‖ ≤ r := by
    have h1 : Tendsto (fun q : ℝ ↦ q ^ (a.re - 1)) (𝓝[<] 1) (𝓝 (1 : ℝ)) := by
      simpa only [Real.one_rpow] using
        ((Real.continuousAt_rpow_const (1 : ℝ) (a.re - 1) (Or.inl one_ne_zero)).tendsto).mono_left
          nhdsWithin_le_nhds
    filter_upwards [(by simpa only [one_mul] using h1.mul_const ‖t‖ :
      Tendsto (fun q : ℝ ↦ q ^ (a.re - 1) * ‖t‖) (𝓝[<] 1) (𝓝 ‖t‖)).eventually
      (gt_mem_nhds hr_gt)] with q hq using hq.le
  let g : ℝ → ℕ → ℂ := fun q m ↦
    (t ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) *
      ((1 - ((q : ℂ) ^ a) ^ (m + 1)) / (1 - (q : ℂ) ^ (m + 1)))
  have hterm_tend : ∀ m : ℕ,
      Tendsto (fun q : ℝ ↦ g q m) (𝓝[<] 1)
        (𝓝 ((t ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) * a)) :=
    fun m ↦ by
      have hpow_map : Tendsto (fun q : ℝ ↦ q ^ (m + 1)) (𝓝[<] 1) (𝓝[<] (1 : ℝ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa only [one_pow] using
            ((continuous_pow (m + 1)).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds)
          (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
              exact pow_lt_one₀ hq.1.le hq.2 (Nat.succ_ne_zero m))
      refine tendsto_const_nhds.mul
        (((tendsto_one_sub_cpow_div_one_sub_nhdsLT_one a).comp hpow_map).congr' ?_)
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
      dsimp only [Function.comp_apply]
      rw [cpow_pow_eq_ofReal_pow_cpow hq.1 a (m + 1), Complex.ofReal_pow]
  have hmaj_sum : Summable fun m : ℕ ↦ 2 * ‖a‖ * r ^ (m + 1) := by
    simpa only [pow_succ', ← mul_assoc] using
      (summable_geometric_of_lt_one
        ((norm_nonneg t).trans hr_gt.le) hr_lt).mul_left (2 * ‖a‖ * r)
  have htsum_tend : Tendsto (fun q : ℝ ↦ ∑' m : ℕ, g q m) (𝓝[<] 1)
      (𝓝 (∑' m : ℕ, (t ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) * a)) := by
    refine tendsto_tsum_of_dominated_convergence hmaj_sum hterm_tend ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hqre_ev] with q hq hqre m
    have hrat_le : ‖(1 - ((q : ℂ) ^ a) ^ (m + 1)) / (1 - (q : ℂ) ^ (m + 1))‖ ≤
        ‖a‖ * (1 + (q ^ (a.re - 1)) ^ (m + 1)) := by
      rw [cpow_pow_eq_ofReal_pow_cpow hq.1 a (m + 1), ← Complex.ofReal_pow]
      refine (norm_one_sub_cpow_div_one_sub_le a (pow_pos hq.1 _)
        (pow_lt_one₀ hq.1.le hq.2 (Nat.succ_ne_zero m))).trans
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg a))
      rw [← Real.rpow_natCast q (m + 1), ← Real.rpow_mul hq.1.le, mul_comm,
        Real.rpow_mul hq.1.le, Real.rpow_natCast]
      exact max_le (le_add_of_nonneg_right (pow_nonneg (Real.rpow_nonneg hq.1.le _) _))
        (le_add_of_nonneg_left zero_le_one)
    dsimp only [g]; rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    calc
      ‖t‖ ^ (m + 1) / ((m + 1 : ℕ) : ℝ) *
          ‖(1 - ((q : ℂ) ^ a) ^ (m + 1)) / (1 - (q : ℂ) ^ (m + 1))‖
          ≤ ‖t‖ ^ (m + 1) * (‖a‖ * (1 + (q ^ (a.re - 1)) ^ (m + 1))) :=
            mul_le_mul (div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos m))
              hrat_le (norm_nonneg _) (by positivity)
      _ = ‖a‖ * (‖t‖ ^ (m + 1) + (q ^ (a.re - 1) * ‖t‖) ^ (m + 1)) := by
            rw [mul_pow]; ring
      _ ≤ 2 * ‖a‖ * r ^ (m + 1) := by
            have h1 := pow_le_pow_left₀ (norm_nonneg t) hr_gt.le (m + 1)
            have h2 := pow_le_pow_left₀
              (mul_nonneg (Real.rpow_nonneg hq.1.le _) (norm_nonneg t)) hqre (m + 1)
            nlinarith [norm_nonneg a]
  have hlim_val :
      ∑' m : ℕ, (t ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) * a = Complex.log (1 - t) * (-a) := by
    have hts :
        ∑' m : ℕ, (t ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) * a = (-Complex.log (1 - t)) * a := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        ((Complex.hasSum_taylorSeries_neg_log' ht).mul_right a).tsum_eq
    rw [hts]; ring
  have h1t_ne : 1 - t ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at ht; exact lt_irrefl 1 ht
  have hexp_tend : Tendsto (fun q : ℝ ↦ Complex.exp (∑' m : ℕ, g q m)) (𝓝[<] 1)
      (𝓝 ((1 - t) ^ (-a))) := by
    rw [Complex.cpow_def_of_ne_zero h1t_ne, ← hlim_val]
    exact (Complex.continuous_exp.tendsto _).comp htsum_tend
  refine hexp_tend.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hqat_ev] with q hq hqat
  have hq_norm : ‖(q : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hq.1.le]; exact hq.2
  rw [qPochhammerInf_eq_exp_neg_tsum hq_norm hqat, qPochhammerInf_eq_exp_neg_tsum hq_norm ht,
    ← Complex.exp_sub]
  congr 1
  rw [neg_sub_neg, ← (summable_lambert_series hq_norm ht).tsum_sub
    (summable_lambert_series hq_norm hqat)]
  refine tsum_congr fun m ↦ ?_
  dsimp only [g]; rw [mul_pow, div_mul_div_comm, ← sub_div]; congr 1; ring

/-- Classical $q \uparrow 1$ limit of the inverse $q$-binomial infinite-product ratio on the open
unit disk: for all $a \in \mathbb{C}$ and $t \in \mathbb{C}$ with $\lVert t \rVert < 1$,
$\frac{(t; q)_\infty}{(q^a t; q)_\infty} \to (1 - t)^a$ as $q \to 1^-$. -/
theorem tendsto_qPochhammerInf_div_cpow_nhdsLT_one (a : ℂ) {t : ℂ} (ht : ‖t‖ < 1) :
    Tendsto (fun q : ℝ ↦
        TauCeti.qPochhammerInf t (q : ℂ) / TauCeti.qPochhammerInf ((q : ℂ) ^ a * t) (q : ℂ))
      (𝓝[<] 1) (𝓝 ((1 - t) ^ a)) := by
  have h1t_ne : 1 - t ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at ht; exact lt_irrefl 1 ht
  have hne : (1 - t) ^ (-a) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero h1t_ne]; exact Complex.exp_ne_zero _
  have hinv := (tendsto_qPochhammerInf_cpow_div_nhdsLT_one a ht).inv₀ hne
  rw [Complex.cpow_neg, inv_inv] at hinv
  exact hinv.congr fun _ ↦ inv_div _ _

end InfiniteQPochhammerLimits

/-! ### Basic hypergeometric to generalized hypergeometric classical limits -/

section HypergeometricLimits

private lemma ascPochhammer_eval_ne_zero_of_le {x : ℂ} {k n : ℕ} (hkn : k ≤ n)
    (hn : (ascPochhammer ℂ n).eval x ≠ 0) : (ascPochhammer ℂ k).eval x ≠ 0 := by
  have hprod :
      ∀ m : ℕ, (ascPochhammer ℂ m).eval x = ∏ j ∈ range m, (x + (j : ℂ)) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ]
  rw [hprod, prod_ne_zero_iff] at hn ⊢
  exact fun j hj ↦ hn j (mem_range.mpr (lt_of_lt_of_le (mem_range.mp hj) hkn))

private lemma tendsto_mul_sub_one_zpow_div_nhdsLT_one (t : ℂ) (d : ℤ) :
    Tendsto (fun q : ℝ ↦ (t * ((q : ℂ) - 1) ^ d) / ((q : ℂ) - 1) ^ d)
      (𝓝[<] 1) (𝓝 t) := by
  refine (tendsto_const_nhds (x := t)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact (mul_div_cancel_right₀ t (zpow_ne_zero d
    (sub_ne_zero.mpr (Complex.ofReal_ne_one.mpr hq.ne)))).symm

/-- Termwise classical $q \uparrow 1$ limit of `QCalculus.basicHypergeomTerm` with a general
scaling argument `w q` satisfying `w q / (q - 1) ^ (1 + s - r) → t`. -/
theorem tendsto_basicHypergeomTerm_of_tendsto_arg {r s : ℕ} (a : Fin r → ℂ)
    (b : Fin s → ℂ) {w : ℝ → ℂ} {t : ℂ} (k : ℕ)
    (hb : ∀ j : Fin s, (ascPochhammer ℂ k).eval (b j) ≠ 0)
    (hw : Tendsto (fun q : ℝ ↦ w q / ((q : ℂ) - 1) ^ ((1 : ℤ) + s - r))
      (𝓝[<] 1) (𝓝 t)) :
    Tendsto
      (fun q : ℝ ↦ basicHypergeomTerm
        (fun i ↦ (q : ℂ) ^ (a i)) (fun j ↦ (q : ℂ) ^ (b j)) (q : ℂ) (w q) k)
      (𝓝[<] 1) (𝓝 (Hypergeometric.generalizedCoeff a b t k)) := by
  let d : ℤ := (1 : ℤ) + s - r
  have hnum := tendsto_finsetProd (univ : Finset (Fin r)) fun i _ ↦
    tendsto_qPochhammer_cpow_div_one_sub_pow_nhdsLT_one (a i) k
  have hden := (tendsto_qPochhammer_self_div_one_sub_pow_nhdsLT_one k).mul
    (tendsto_finsetProd (univ : Finset (Fin s)) fun j _ ↦
      tendsto_qPochhammer_cpow_div_one_sub_pow_nhdsLT_one (b j) k)
  have hden_ne : (k.factorial : ℂ) * ∏ j : Fin s, (ascPochhammer ℂ k).eval (b j) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero) (prod_ne_zero_iff.mpr fun j _ ↦ hb j)
  have hqpow :
      Tendsto (fun q : ℝ ↦ ((q : ℂ) ^ (k.choose 2)) ^ d) (𝓝[<] 1) (𝓝 (1 : ℂ)) := by
    have hbase :
        Tendsto (fun q : ℝ ↦ (q : ℂ) ^ (k.choose 2)) (𝓝[<] 1) (𝓝 (1 : ℂ)) := by
      simpa only [one_pow] using tendsto_ofReal_nhdsLT_one.pow (k.choose 2)
    simpa only [one_zpow] using hbase.zpow₀ d (Or.inl one_ne_zero)
  have hcomb := ((hnum.div hden hden_ne).mul hqpow).mul (hw.pow k)
  rw [mul_one, div_mul_eq_mul_div, ← Hypergeometric.generalizedCoeff_def] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
  have h1qk : (1 - (q : ℂ)) ^ k ≠ 0 :=
    pow_ne_zero k (sub_ne_zero.mpr (Complex.ofReal_ne_one.mpr hq.2.ne).symm)
  dsimp only [Pi.div_apply]
  rw [basicHypergeomTerm_def, prod_div_distrib, prod_div_distrib, prod_const, prod_const,
    card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
  have hneg_inv : (((-1 : ℂ) ^ k) ^ d)⁻¹ = ((-1 : ℂ) ^ k) ^ d :=
    inv_eq_of_mul_eq_one_right <| by
      rw [← mul_zpow, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_zpow]
  have hscale :
      (((1 - (q : ℂ)) ^ k) ^ r)⁻¹ * (((1 - (q : ℂ)) ^ k) * ((1 - (q : ℂ)) ^ k) ^ s) =
        ((1 - (q : ℂ)) ^ k) ^ d := by
    rw [← pow_succ', ← div_eq_inv_mul, ← zpow_natCast ((1 - (q : ℂ)) ^ k) (s + 1),
      ← zpow_natCast ((1 - (q : ℂ)) ^ k) r, ← zpow_sub₀ h1qk]
    congr 1; dsimp only [d]; omega
  have hw_eq : (w q / ((q : ℂ) - 1) ^ d) ^ k =
      w q ^ k * (((-1 : ℂ) ^ k) ^ d)⁻¹ * (((1 - (q : ℂ)) ^ k) ^ d)⁻¹ := by
    rw [div_pow, ← zpow_natCast (((q : ℂ) - 1) ^ d) k, ← zpow_mul, mul_comm d (k : ℤ),
      zpow_mul, zpow_natCast, show (q : ℂ) - 1 = (-1 : ℂ) * (1 - (q : ℂ)) by ring,
      mul_pow, mul_zpow, div_eq_mul_inv, mul_inv, mul_assoc]
  rw [mul_zpow, hw_eq]
  set P := ∏ i : Fin r, TauCeti.qPochhammer ((q : ℂ) ^ (a i)) (q : ℂ) k
  set Q := TauCeti.qPochhammer (q : ℂ) (q : ℂ) k *
    ∏ j : Fin s, TauCeti.qPochhammer ((q : ℂ) ^ (b j)) (q : ℂ) k
  have hrearr :
      P / ((1 - (q : ℂ)) ^ k) ^ r /
          (TauCeti.qPochhammer (q : ℂ) (q : ℂ) k / (1 - (q : ℂ)) ^ k *
            ((∏ j : Fin s, TauCeti.qPochhammer ((q : ℂ) ^ (b j)) (q : ℂ) k) /
              ((1 - (q : ℂ)) ^ k) ^ s)) *
          ((q : ℂ) ^ k.choose 2) ^ d *
          (w q ^ k * (((-1 : ℂ) ^ k) ^ d)⁻¹ * (((1 - (q : ℂ)) ^ k) ^ d)⁻¹) =
        (P / Q) * (((((1 - (q : ℂ)) ^ k) ^ r)⁻¹ *
          (((1 - (q : ℂ)) ^ k) * ((1 - (q : ℂ)) ^ k) ^ s) *
          (((-1 : ℂ) ^ k) ^ d)⁻¹ * (((1 - (q : ℂ)) ^ k) ^ d)⁻¹) *
          ((q : ℂ) ^ k.choose 2) ^ d) * w q ^ k := by dsimp only [Q]; field_simp [h1qk]
  rw [hrearr, hscale, hneg_inv, mul_right_comm (((1 - (q : ℂ)) ^ k) ^ d),
    mul_inv_cancel₀ (zpow_ne_zero d h1qk), one_mul]

/-- Termwise classical $q \uparrow 1$ limit of `QCalculus.basicHypergeomTerm` with canonical
argument `t * (q - 1) ^ (1 + s - r)`. -/
theorem tendsto_basicHypergeomTerm_nhdsLT_one {r s : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ)
    (t : ℂ) (k : ℕ) (hb : ∀ j : Fin s, (ascPochhammer ℂ k).eval (b j) ≠ 0) :
    Tendsto
      (fun q : ℝ ↦
        basicHypergeomTerm (fun i ↦ (q : ℂ) ^ (a i)) (fun j ↦ (q : ℂ) ^ (b j)) (q : ℂ)
          (t * ((q : ℂ) - 1) ^ ((1 : ℤ) + s - r)) k)
      (𝓝[<] 1) (𝓝 (Hypergeometric.generalizedCoeff a b t k)) :=
  tendsto_basicHypergeomTerm_of_tendsto_arg a b k hb
    (tendsto_mul_sub_one_zpow_div_nhdsLT_one t _)

/-- Terminating classical $q \uparrow 1$ limit of `QCalculus.basicHypergeom` to
`Hypergeometric.terminatingGeneralized` when an upper parameter equals `-(n : ℂ)` and the scaled
argument `w q / (q - 1) ^ (1 + s - r)` tends to `t`. -/
theorem tendsto_basicHypergeom_terminating_of_tendsto_arg {r s : ℕ} {a : Fin r → ℂ}
    (b : Fin s → ℂ) {w : ℝ → ℂ} {t : ℂ} {n : ℕ} {i₀ : Fin r}
    (ha : a i₀ = -(n : ℂ)) (hb : ∀ j : Fin s, (ascPochhammer ℂ n).eval (b j) ≠ 0)
    (hw : Tendsto (fun q : ℝ ↦ w q / ((q : ℂ) - 1) ^ ((1 : ℤ) + s - r))
      (𝓝[<] 1) (𝓝 t)) :
    Tendsto
      (fun q : ℝ ↦
        basicHypergeom (fun i ↦ (q : ℂ) ^ (a i)) (fun j ↦ (q : ℂ) ^ (b j)) (q : ℂ) (w q))
      (𝓝[<] 1) (𝓝 (Hypergeometric.terminatingGeneralized n a b t)) := by
  rw [Hypergeometric.terminatingGeneralized_def]
  have hsum := tendsto_finsetSum (range (n + 1)) fun k hk ↦
    tendsto_basicHypergeomTerm_of_tendsto_arg a b k
      (fun j ↦ ascPochhammer_eval_ne_zero_of_le (Nat.lt_succ_iff.mp (mem_range.mp hk)) (hb j)) hw
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
  have hi₀ : (q : ℂ) ^ (a i₀) = ((q : ℂ) ^ n)⁻¹ := by
    rw [ha, Complex.cpow_neg, Complex.cpow_natCast]
  exact (basicHypergeom_eq_sum_range_of_inv_pow _
    (Complex.ofReal_ne_zero.mpr hq.1.ne') (w q) n i₀ hi₀).symm

/-- Terminating classical $q \uparrow 1$ limit of `QCalculus.basicHypergeom` to
`Hypergeometric.terminatingGeneralized` with canonical argument `t * (q - 1) ^ (1 + s - r)`. -/
theorem tendsto_basicHypergeom_terminating_nhdsLT_one {r s : ℕ} {a : Fin r → ℂ}
    (b : Fin s → ℂ) (t : ℂ) {n : ℕ} {i₀ : Fin r}
    (ha : a i₀ = -(n : ℂ)) (hb : ∀ j : Fin s, (ascPochhammer ℂ n).eval (b j) ≠ 0) :
    Tendsto
      (fun q : ℝ ↦
        basicHypergeom (fun i ↦ (q : ℂ) ^ (a i)) (fun j ↦ (q : ℂ) ^ (b j)) (q : ℂ)
          (t * ((q : ℂ) - 1) ^ ((1 : ℤ) + s - r)))
      (𝓝[<] 1) (𝓝 (Hypergeometric.terminatingGeneralized n a b t)) :=
  tendsto_basicHypergeom_terminating_of_tendsto_arg b ha hb
    (tendsto_mul_sub_one_zpow_div_nhdsLT_one t _)

private lemma one_sub_cpow_mul_pow_eq_qInt {q : ℝ} (hq1 : q < 1) (w : ℂ) (j : ℕ) :
    1 - (q : ℂ) ^ w * (q : ℂ) ^ j =
      (1 - (q : ℂ)) * (((QAnalogue.qInt q j : ℝ) : ℂ) +
        (q : ℂ) ^ j * ((1 - (q : ℂ) ^ w) / (1 - (q : ℂ)))) := by
  have h1q : 1 - (q : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_ne_one.mpr hq1.ne).symm
  have hqint : (1 - (q : ℂ)) * ((QAnalogue.qInt q j : ℝ) : ℂ) = 1 - (q : ℂ) ^ j := by
    exact_mod_cast QAnalogue.one_sub_mul_qInt q j
  rw [mul_add, hqint, ← mul_assoc (1 - (q : ℂ)),
    mul_comm (1 - (q : ℂ)) ((q : ℂ) ^ j), mul_assoc, mul_div_cancel₀ _ h1q]; ring

private lemma qInt_real_ge_mul_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (j : ℕ) :
    (j : ℝ) * q ^ j ≤ QAnalogue.qInt q j := by
  rw [QAnalogue.qInt_def]
  calc (j : ℝ) * q ^ j = ∑ _i ∈ range j, q ^ j := by simp [sum_const]
    _ ≤ ∑ i ∈ range j, q ^ i :=
      sum_le_sum fun i hi ↦ pow_le_pow_of_le_one hq0 hq1 (Nat.le_of_lt (mem_range.mp hi))

private lemma norm_one_sub_cpow_mul_pow_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {w : ℂ}
    (hw : ‖(1 - (q : ℂ) ^ w) / (1 - (q : ℂ))‖ ≤ ‖w‖ + 1) {j : ℕ} (hj : 1 ≤ j) :
    ‖1 - (q : ℂ) ^ w * (q : ℂ) ^ j‖ ≤ (1 - q) * ((‖w‖ + 2) * QAnalogue.qInt q j) := by
  have hS_ge1 : (1 : ℝ) ≤ QAnalogue.qInt q j := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨m, rfl⟩
    rw [QAnalogue.qInt_succ']
    have hnn : 0 ≤ QAnalogue.qInt q m := by
      rw [QAnalogue.qInt_def]; exact sum_nonneg fun _ _ ↦ pow_nonneg hq0.le _
    linarith [mul_nonneg hq0.le hnn]
  have hqj_le : q ^ j ≤ QAnalogue.qInt q j := (pow_le_one₀ hq0.le hq1.le).trans hS_ge1
  rw [one_sub_cpow_mul_pow_eq_qInt hq1 w j, norm_mul, norm_one_sub_ofReal_eq hq1.le]
  refine mul_le_mul_of_nonneg_left ?_ (sub_pos.mpr hq1).le
  have htri :
      ‖((QAnalogue.qInt q j : ℝ) : ℂ) +
          (q : ℂ) ^ j * ((1 - (q : ℂ) ^ w) / (1 - (q : ℂ)))‖ ≤
        QAnalogue.qInt q j + q ^ j * (‖w‖ + 1) := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_of_nonneg (zero_le_one.trans hS_ge1), norm_mul, norm_pow,
      Complex.norm_of_nonneg hq0.le]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hw (pow_nonneg hq0.le j)) _
  exact htri.trans (by nlinarith [norm_nonneg w])

private lemma norm_one_sub_cpow_mul_pow_ge {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {w : ℂ}
    (hw : ‖(1 - (q : ℂ) ^ w) / (1 - (q : ℂ))‖ ≤ ‖w‖ + 1) {j : ℕ}
    (hjw : 2 * (‖w‖ + 1) ≤ (j : ℝ)) :
    (1 - q) * (QAnalogue.qInt q j / 2) ≤ ‖1 - (q : ℂ) ^ w * (q : ℂ) ^ j‖ := by
  have hS_nn : 0 ≤ QAnalogue.qInt q j := by
    rw [QAnalogue.qInt_def]; exact sum_nonneg fun _ _ ↦ pow_nonneg hq0.le _
  rw [one_sub_cpow_mul_pow_eq_qInt hq1 w j, norm_mul, norm_one_sub_ofReal_eq hq1.le]
  refine mul_le_mul_of_nonneg_left ?_ (sub_pos.mpr hq1).le
  have hrev := norm_sub_norm_le ((QAnalogue.qInt q j : ℝ) : ℂ)
    (-((q : ℂ) ^ j * ((1 - (q : ℂ) ^ w) / (1 - (q : ℂ)))))
  rw [sub_neg_eq_add, norm_neg, Complex.norm_of_nonneg hS_nn, norm_mul, norm_pow,
    Complex.norm_of_nonneg hq0.le] at hrev
  linarith [mul_le_mul_of_nonneg_left hw (pow_nonneg hq0.le j),
    mul_le_mul_of_nonneg_left hjw (pow_nonneg hq0.le j), qInt_real_ge_mul_pow hq0.le hq1.le j]

private lemma basicHypergeomTerm_two_two_succ (a₁ a₂ b₁ b₂ q z : ℂ) (j : ℕ) :
    basicHypergeomTerm ![a₁, a₂] ![b₁, b₂] q z (j + 1) =
      basicHypergeomTerm ![a₁, a₂] ![b₁, b₂] q z j *
        (((1 - a₁ * q ^ j) * (1 - a₂ * q ^ j)) /
          ((1 - q ^ (j + 1)) * ((1 - b₁ * q ^ j) * (1 - b₂ * q ^ j)))) * ((-q ^ j) * z) := by
  have hexp : (1 : ℤ) + (2 : ℕ) - (2 : ℕ) = 1 := rfl
  have hcho : (j + 1).choose 2 = j.choose 2 + j := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  simp only [basicHypergeomTerm_def, hexp, zpow_one, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, TauCeti.qPochhammer_succ, hcho, pow_add, pow_succ]
  rw [← pow_succ' q j]
  set P1 := TauCeti.qPochhammer a₁ q j; set P2 := TauCeti.qPochhammer a₂ q j
  set Pq := TauCeti.qPochhammer q q j; set Q1 := TauCeti.qPochhammer b₁ q j
  set Q2 := TauCeti.qPochhammer b₂ q j
  rw [mul_mul_mul_comm P1 _ P2 _, mul_mul_mul_comm Q1 _ Q2 _, mul_mul_mul_comm Pq _ (Q1 * Q2) _,
    ← div_mul_div_comm]; ring

private lemma basicHypergeomTerm_two_two_step_norm_le (a b c d t : ℂ) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1)
    (hqa : ‖(1 - (q : ℂ) ^ a) / (1 - (q : ℂ))‖ ≤ ‖a‖ + 1)
    (hqb : ‖(1 - (q : ℂ) ^ b) / (1 - (q : ℂ))‖ ≤ ‖b‖ + 1)
    (hqc : ‖(1 - (q : ℂ) ^ c) / (1 - (q : ℂ))‖ ≤ ‖c‖ + 1)
    (hqd : ‖(1 - (q : ℂ) ^ d) / (1 - (q : ℂ))‖ ≤ ‖d‖ + 1)
    {j : ℕ} (hj1 : 1 ≤ j)
    (hjc : 2 * (‖c‖ + 1) ≤ (j : ℝ)) (hjd : 2 * (‖d‖ + 1) ≤ (j : ℝ)) :
    ‖basicHypergeomTerm ![(q : ℂ) ^ a, (q : ℂ) ^ b] ![(q : ℂ) ^ c, (q : ℂ) ^ d]
        (q : ℂ) (t * ((q : ℂ) - 1)) (j + 1)‖ ≤
      ‖basicHypergeomTerm ![(q : ℂ) ^ a, (q : ℂ) ^ b] ![(q : ℂ) ^ c, (q : ℂ) ^ d]
        (q : ℂ) (t * ((q : ℂ) - 1)) j‖ *
        ((4 * (‖a‖ + 2) * (‖b‖ + 2) * ‖t‖ + 1) / ((j : ℝ) + 1)) := by
  let S : ℝ := QAnalogue.qInt q j; let S1 : ℝ := QAnalogue.qInt q (j + 1)
  have hS_pos : 0 < S := qInt_pos hq0.le (Nat.lt_of_lt_of_le zero_lt_one hj1)
  have hS1_ge : ((j : ℝ) + 1) * q ^ j ≤ S1 := by
    dsimp only [S1]; rw [QAnalogue.qInt_succ]; linarith [qInt_real_ge_mul_pow hq0.le hq1.le j]
  have hS1_pos : 0 < S1 := lt_of_lt_of_le (by positivity) hS1_ge
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  have h1qj1 : ‖1 - (q : ℂ) ^ (j + 1)‖ = (1 - q) * S1 := by
    have hfac : 1 - (q : ℂ) ^ (j + 1) = (((1 - q) * S1 : ℝ) : ℂ) := by
      exact_mod_cast (QAnalogue.one_sub_mul_qInt q (j + 1)).symm
    rw [hfac, Complex.norm_of_nonneg (mul_nonneg h1q_pos.le hS1_pos.le)]
  have hstep := congrArg norm (basicHypergeomTerm_two_two_succ ((q : ℂ) ^ a) ((q : ℂ) ^ b)
    ((q : ℂ) ^ c) ((q : ℂ) ^ d) (q : ℂ) (t * ((q : ℂ) - 1)) j)
  rw [norm_mul, norm_mul, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, norm_pow,
    Complex.norm_of_nonneg hq0.le, norm_mul,
    show ‖(q : ℂ) - 1‖ = 1 - q by rw [← norm_neg, neg_sub, norm_one_sub_ofReal_eq hq1.le],
    h1qj1] at hstep
  have hnum_ub :
      ‖1 - (q : ℂ) ^ a * (q : ℂ) ^ j‖ * ‖1 - (q : ℂ) ^ b * (q : ℂ) ^ j‖ ≤
        (1 - q) ^ 2 * ((‖a‖ + 2) * (‖b‖ + 2) * S ^ 2) := by
    calc _ ≤ ((1 - q) * ((‖a‖ + 2) * S)) * ((1 - q) * ((‖b‖ + 2) * S)) :=
            mul_le_mul (norm_one_sub_cpow_mul_pow_le hq0 hq1 hqa hj1)
              (norm_one_sub_cpow_mul_pow_le hq0 hq1 hqb hj1) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hden_lb : (1 - q) ^ 3 * (S1 * (S / 2) * (S / 2)) ≤
      (1 - q) * S1 *
        (‖1 - (q : ℂ) ^ c * (q : ℂ) ^ j‖ * ‖1 - (q : ℂ) ^ d * (q : ℂ) ^ j‖) := by
    calc _ = (1 - q) * S1 * (((1 - q) * (S / 2)) * ((1 - q) * (S / 2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_mul (norm_one_sub_cpow_mul_pow_ge hq0 hq1 hqc hjc)
              (norm_one_sub_cpow_mul_pow_ge hq0 hq1 hqd hjd) (by positivity) (norm_nonneg _))
            (by positivity)
  rw [hstep, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc
    _ ≤ ((1 - q) ^ 2 * ((‖a‖ + 2) * (‖b‖ + 2) * S ^ 2) /
          ((1 - q) ^ 3 * (S1 * (S / 2) * (S / 2)))) * (q ^ j * (‖t‖ * (1 - q))) :=
          mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right hnum_ub (by positivity)).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lb)) (by positivity)
    _ = (4 * (‖a‖ + 2) * (‖b‖ + 2) * ‖t‖) * (q ^ j / S1) := by
          field_simp [h1q_pos.ne', hS_pos.ne', hS1_pos.ne']; ring
    _ ≤ (4 * (‖a‖ + 2) * (‖b‖ + 2) * ‖t‖) * (q ^ j / (((j : ℝ) + 1) * q ^ j)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (pow_nonneg hq0.le j) (by positivity) hS1_ge) (by positivity)
    _ = (4 * (‖a‖ + 2) * (‖b‖ + 2) * ‖t‖) / ((j : ℝ) + 1) := by
          field_simp [(pow_pos hq0 j).ne', (by positivity : (j : ℝ) + 1 ≠ 0)]
    _ ≤ (4 * (‖a‖ + 2) * (‖b‖ + 2) * ‖t‖ + 1) / ((j : ℝ) + 1) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Classical $q \uparrow 1$ limit of the complex ${}_2\phi_2$ basic hypergeometric series:
for all $a, b, c, d, t \in \mathbb{C}$ with $c + k \ne 0$ and $d + k \ne 0$ for all
$k \in \mathbb{N}$,
${}_2\phi_2(q^a, q^b; q^c, q^d; q, t(q - 1)) \to {}_2F_2(a, b; c, d; t)$ as $q \to 1^-$. -/
theorem tendsto_basicHypergeom_two_two_nhdsLT_one (a b : ℂ) {c d : ℂ}
    (hc : ∀ k : ℕ, c + (k : ℂ) ≠ 0) (hd : ∀ k : ℕ, d + (k : ℂ) ≠ 0) (t : ℂ) :
    Tendsto
      (fun q : ℝ ↦
        basicHypergeom ![(q : ℂ) ^ a, (q : ℂ) ^ b] ![(q : ℂ) ^ c, (q : ℂ) ^ d]
          (q : ℂ) (t * ((q : ℂ) - 1)))
      (𝓝[<] 1) (𝓝 (Hypergeometric.generalized ![a, b] ![c, d] t)) := by
  let term : ℝ → ℕ → ℂ := fun q k ↦
    basicHypergeomTerm ![(q : ℂ) ^ a, (q : ℂ) ^ b] ![(q : ℂ) ^ c, (q : ℂ) ^ d]
      (q : ℂ) (t * ((q : ℂ) - 1)) k
  let cTerm : ℕ → ℂ := Hypergeometric.generalizedCoeff ![a, b] ![c, d] t
  have hbc :
      ∀ k : ℕ, ∀ j : Fin 2, (ascPochhammer ℂ k).eval ((![c, d] : Fin 2 → ℂ) j) ≠ 0 :=
    fun k j ↦ by
      have hne : ∀ {x : ℂ},
          (∀ m : ℕ, x + (m : ℂ) ≠ 0) → (ascPochhammer ℂ k).eval x ≠ 0 :=
        fun hx ↦ by
          induction k with
          | zero => simp
          | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_ne_zero ih (hx k)
      fin_cases j <;> [exact hne hc; exact hne hd]
  have hterm_tend :
      ∀ k : ℕ, Tendsto (fun q : ℝ ↦ term q k) (𝓝[<] 1) (𝓝 (cTerm k)) := fun k ↦ by
    have ht0 := tendsto_basicHypergeomTerm_nhdsLT_one ![a, b] ![c, d] t k (hbc k)
    have hexp : (1 : ℤ) + (2 : ℕ) - (2 : ℕ) = 1 := rfl
    simp only [hexp, zpow_one] at ht0
    refine ht0.congr fun q ↦ ?_
    dsimp only [term]
    congr 1 <;> [ (ext i; fin_cases i <;> rfl); (ext j; fin_cases j <;> rfl) ]
  let J₀ : ℕ := max 1 (max (Nat.ceil (2 * (‖c‖ + 1))) (Nat.ceil (2 * (‖d‖ + 1))))
  let R₁ : ℝ := 4 * (‖a‖ + 2) * (‖b‖ + 2) * ‖t‖ + 1
  have hR₁_ge1 : 1 ≤ R₁ := by
    dsimp only [R₁]
    linarith [show 0 ≤ 4 * (‖a‖ + 2) * (‖b‖ + 2) * ‖t‖ by positivity]
  let B₀ : ℝ := 1 + ∑ m ∈ range (J₀ + 1), (‖cTerm m‖ + 1) * (m.factorial : ℝ)
  have hB₀_ge1 : 1 ≤ B₀ := by
    dsimp only [B₀]
    linarith [sum_nonneg fun m (_ : m ∈ range (J₀ + 1)) ↦
      mul_nonneg (by positivity : 0 ≤ ‖cTerm m‖ + 1) (Nat.cast_nonneg m.factorial)]
  have hqnum_ev : ∀ w : ℂ, ∀ᶠ q : ℝ in 𝓝[<] 1,
      ‖(1 - (q : ℂ) ^ w) / (1 - (q : ℂ))‖ ≤ ‖w‖ + 1 := fun w ↦ by
    filter_upwards [(tendsto_one_sub_cpow_div_one_sub_nhdsLT_one w).norm.eventually
      (gt_mem_nhds (lt_add_one ‖w‖))] with q hq using hq.le
  have hinit_ev : ∀ᶠ q : ℝ in 𝓝[<] 1,
      ∀ m ∈ range (J₀ + 1), ‖term q m‖ ≤ ‖cTerm m‖ + 1 := by
    rw [eventually_all_finset]; intro m _
    filter_upwards [(hterm_tend m).norm.eventually (gt_mem_nhds (lt_add_one _))]
      with q hq using hq.le
  simp only [basicHypergeom_def, Hypergeometric.generalized_def]
  refine tendsto_tsum_of_dominated_convergence
    ((Real.summable_pow_div_factorial R₁).mul_left B₀) hterm_tend ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hqnum_ev a, hqnum_ev b, hqnum_ev c, hqnum_ev d,
    hinit_ev] with q hq hqa hqb hqc hqd hinit k
  induction k with
  | zero => simpa [term] using hB₀_ge1
  | succ j ih =>
    by_cases hj : j + 1 ≤ J₀
    · have hj_mem : j + 1 ∈ range (J₀ + 1) := mem_range.mpr (Nat.lt_succ_of_le hj)
      have hterm_le_B0 : (‖cTerm (j + 1)‖ + 1) * ((j + 1).factorial : ℝ) ≤ B₀ := by
        dsimp only [B₀]
        linarith [single_le_sum (f := fun m ↦ (‖cTerm m‖ + 1) * (m.factorial : ℝ))
          (fun _ _ ↦ by positivity) hj_mem]
      have hfac_pos : (0 : ℝ) < ((j + 1).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      calc ‖term q (j + 1)‖ ≤ ‖cTerm (j + 1)‖ + 1 := hinit (j + 1) hj_mem
        _ = ((‖cTerm (j + 1)‖ + 1) * ((j + 1).factorial : ℝ)) / ((j + 1).factorial : ℝ) :=
              (mul_div_cancel_right₀ _ hfac_pos.ne').symm
        _ ≤ B₀ / ((j + 1).factorial : ℝ) := div_le_div_of_nonneg_right hterm_le_B0 hfac_pos.le
        _ ≤ B₀ * (R₁ ^ (j + 1) / ((j + 1).factorial : ℝ)) := by
              rw [← mul_div_assoc]
              refine div_le_div_of_nonneg_right ?_ hfac_pos.le
              simpa only [mul_one] using
                mul_le_mul_of_nonneg_left (one_le_pow₀ hR₁_ge1) (zero_le_one.trans hB₀_ge1)
    · have hj_ge : J₀ ≤ j := by omega
      have hstep_le := basicHypergeomTerm_two_two_step_norm_le a b c d t hq.1 hq.2
        hqa hqb hqc hqd ((le_max_left 1 _).trans hj_ge)
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr
          (((le_max_left _ _).trans (le_max_right 1 _)).trans hj_ge)))
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr
          (((le_max_right _ _).trans (le_max_right 1 _)).trans hj_ge)))
      calc ‖term q (j + 1)‖ ≤ ‖term q j‖ * (R₁ / ((j : ℝ) + 1)) := hstep_le
        _ ≤ (B₀ * (R₁ ^ j / (j.factorial : ℝ))) * (R₁ / ((j : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right ih
                (div_nonneg (zero_le_one.trans hR₁_ge1) (by positivity))
        _ = B₀ * (R₁ ^ (j + 1) / ((j + 1).factorial : ℝ)) := by
              rw [pow_succ R₁ j, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
              field_simp [Nat.cast_ne_zero.mpr j.factorial_ne_zero,
                (by positivity : (j : ℝ) + 1 ≠ 0)]

end HypergeometricLimits

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete evaluation witness for `QCalculus.tendsto_qPochhammerInf_cpow_div_nhdsLT_one` at
$a = 1$ and $t = 1/2$: $(q / 2; q)_\infty / (1 / 2; q)_\infty \to (1 - 1 / 2)^{-1} = 2$. -/
theorem tendsto_qPochhammerInf_cpow_div_one_half_witness :
    Tendsto (fun q : ℝ ↦
        TauCeti.qPochhammerInf ((q : ℂ) ^ (1 : ℂ) * (1 / 2 : ℂ)) (q : ℂ) /
          TauCeti.qPochhammerInf (1 / 2 : ℂ) (q : ℂ))
      (𝓝[<] 1) (𝓝 (2 : ℂ)) := by
  have h := tendsto_qPochhammerInf_cpow_div_nhdsLT_one (1 : ℂ) (t := (1 / 2 : ℂ)) (by norm_num)
  rwa [show (1 - (1 / 2 : ℂ)) ^ (-(1 : ℂ)) = 2 by
    rw [Complex.cpow_neg, Complex.cpow_one]; norm_num] at h

/-- Concrete evaluation witness for `QCalculus.tendsto_qPochhammerInf_div_cpow_nhdsLT_one` at
$a = 1$ and $t = 1/2$: $(1 / 2; q)_\infty / (q / 2; q)_\infty \to 1 / 2$. -/
theorem tendsto_qPochhammerInf_div_cpow_one_half_witness :
    Tendsto (fun q : ℝ ↦
        TauCeti.qPochhammerInf (1 / 2 : ℂ) (q : ℂ) /
          TauCeti.qPochhammerInf ((q : ℂ) ^ (1 : ℂ) * (1 / 2 : ℂ)) (q : ℂ))
      (𝓝[<] 1) (𝓝 (1 / 2 : ℂ)) := by
  have h := tendsto_qPochhammerInf_div_cpow_nhdsLT_one (1 : ℂ) (t := (1 / 2 : ℂ)) (by norm_num)
  rwa [show (1 - (1 / 2 : ℂ)) ^ (1 : ℂ) = 1 / 2 by rw [Complex.cpow_one]; norm_num] at h

/-- Concrete non-vacuity witness for `QCalculus.tendsto_basicHypergeom_two_two_nhdsLT_one`:
at $a = b = c = d = 1$ and $t = 1$,
${}_2\phi_2(q, q; q, q; q, q - 1) \to {}_2F_2(1, 1; 1, 1; 1) = e$. -/
theorem tendsto_basicHypergeom_two_two_exp_witness :
    Tendsto
      (fun q : ℝ ↦
        basicHypergeom ![(q : ℂ) ^ (1 : ℂ), (q : ℂ) ^ (1 : ℂ)]
          ![(q : ℂ) ^ (1 : ℂ), (q : ℂ) ^ (1 : ℂ)] (q : ℂ) ((q : ℂ) - 1))
      (𝓝[<] 1) (𝓝 (Complex.exp 1)) := by
  have h1 : ∀ k : ℕ, (1 : ℂ) + (k : ℂ) ≠ 0 := fun k ↦ by norm_cast; omega
  have hlim := tendsto_basicHypergeom_two_two_nhdsLT_one 1 1 h1 h1 1
  have hexp : Hypergeometric.generalized ![(1 : ℂ), 1] ![1, 1] 1 = Complex.exp 1 := by
    rw [Hypergeometric.generalized_def, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    refine tsum_congr fun k ↦ ?_
    have hp : (ascPochhammer ℂ k).eval (1 : ℂ) ≠ 0 := by
      induction k with
      | zero => simp
      | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_ne_zero ih (h1 k)
    rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]; field_simp [hp]
  simpa only [one_mul, hexp] using hlim

/-- Sharpness witness for `QCalculus.tendsto_qPochhammerInf_cpow_div_nhdsLT_one`: outside the open
unit disk (at $a = 1 / 2$ and $t = 2$, where $\lVert t \rVert = 2 > 1$), the ratio
$(q^{1 / 2} \cdot 2; q)_\infty / (2; q)_\infty$ does not converge to any limit $L \in \mathbb{C}$
as $q \to 1^-$, even when restricted to $\{q \in \mathbb{R} : (2; q)_\infty \ne 0\}$ where the
quotient never divides by zero. Along the sequence $p_N = 2^{-1 / (N + 1)} \to 1^-$, the
denominator $(2; p_N)_\infty$ vanishes while the numerator $(2 p_N^{1 / 2}; p_N)_\infty$ is nonzero,
so the ratio is unbounded on every interval $(p_N, p_{N + 1}) \subseteq \{q < 1 : (2; q)_\infty \ne
0\}$. -/
theorem not_tendsto_qPochhammerInf_cpow_div_two_nhdsLT_one (L : ℂ) :
    ¬ Tendsto
        (fun q : ℝ ↦
          TauCeti.qPochhammerInf ((q : ℂ) ^ (1 / 2 : ℂ) * 2) (q : ℂ) /
            TauCeti.qPochhammerInf 2 (q : ℂ))
        (𝓝[<] 1 ⊓ Filter.principal {q : ℝ | TauCeti.qPochhammerInf 2 (q : ℂ) ≠ 0}) (𝓝 L) := by
  intro hlim
  let gNum : ℝ → ℂ := fun q ↦ TauCeti.qPochhammerInf ((q : ℂ) ^ (1 / 2 : ℂ) * 2) (q : ℂ)
  let gDen : ℝ → ℂ := fun q ↦ TauCeti.qPochhammerInf 2 (q : ℂ)
  let p : ℕ → ℝ := fun N ↦ (1 / 2 : ℝ) ^ (1 / ((N : ℝ) + 1))
  have hp_pos : ∀ N : ℕ, 0 < p N := fun _ ↦ Real.rpow_pos_of_pos (by norm_num) _
  have hp_lt1 : ∀ N : ℕ, p N < 1 := fun _ ↦
    Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hp_pow : ∀ N : ℕ, (p N) ^ (N + 1) = (1 / 2 : ℝ) := fun N ↦ by
    dsimp only [p]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      show (1 / ((N : ℝ) + 1)) * ((N + 1 : ℕ) : ℝ) = 1 by
        push_cast; field_simp [(by positivity : (N : ℝ) + 1 ≠ 0)], Real.rpow_one]
  have hp_strict : ∀ N : ℕ, p N < p (N + 1) := fun N ↦ by
    dsimp only [p]
    refine Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) ?_
    exact one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
  have hp_tend : Tendsto p atTop (𝓝 (1 : ℝ)) := by
    have hrpow := (Real.continuousAt_const_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)).tendsto.comp
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [Function.comp_def, Real.rpow_zero] using hrpow
  have hbound_ev : ∀ᶠ q : ℝ in 𝓝[<] 1, gDen q ≠ 0 → ‖gNum q / gDen q‖ < ‖L‖ + 1 := by
    simpa only [Filter.eventually_inf_principal, Set.mem_ofPred_eq] using
      hlim.norm.eventually (gt_mem_nhds (lt_add_one ‖L‖))
  obtain ⟨δ, hδ_lt, hδ_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hbound_ev
  obtain ⟨N, hN⟩ := (hp_tend.eventually (lt_mem_nhds hδ_lt)).exists
  have hden_ne_Ioo : ∀ q ∈ Set.Ioo (p N) (p (N + 1)), gDen q ≠ 0 := fun q hq ↦ by
    have hq0 : 0 < q := (hp_pos N).trans hq.1
    have hq1 : q < 1 := hq.2.trans (hp_lt1 (N + 1))
    have hq_norm : ‖(q : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hq0.le]; exact hq1
    refine TauCeti.qPochhammerInf_ne_zero hq_norm fun k hk ↦ ?_
    have hkR : (2 : ℝ) * q ^ k = 1 := by
      exact_mod_cast (show (((2 : ℝ) * q ^ k : ℝ) : ℂ) = ((1 : ℝ) : ℂ) by simpa using hk)
    by_cases hk0 : k = 0
    · subst hk0; norm_num at hkR
    · by_cases hk_le : k ≤ N + 1
      · have h1 : (1 / 2 : ℝ) < q ^ (N + 1) := by
          rw [← hp_pow N]
          exact pow_lt_pow_left₀ hq.1 (hp_pos N).le (Nat.succ_ne_zero N)
        have h2 : q ^ (N + 1) ≤ q ^ k := pow_le_pow_of_le_one hq0.le hq1.le hk_le
        linarith
      · have hk_ge : N + 2 ≤ k := by omega
        have h1 : q ^ k ≤ q ^ (N + 2) := pow_le_pow_of_le_one hq0.le hq1.le hk_ge
        have h2 : q ^ (N + 2) < (1 / 2 : ℝ) := by
          rw [← hp_pow (N + 1)]
          exact pow_lt_pow_left₀ hq.2 hq0.le (Nat.succ_ne_zero (N + 1))
        linarith
  have hden_zero : gDen (p N) = 0 := by
    have hp_norm : ‖(p N : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg (hp_pos N).le]; exact hp_lt1 N
    dsimp only [gDen]
    rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hp_norm 2 (N + 2)]
    have hfactor : TauCeti.qPochhammer (2 : ℂ) (p N : ℂ) (N + 2) = 0 :=
      TauCeti.qPochhammer_eq_zero_iff.mpr ⟨N + 1, by omega, by
        rw [← Complex.ofReal_pow, hp_pow N]; norm_num⟩
    rw [hfactor, zero_mul]
  have hnum_ne : gNum (p N) ≠ 0 := by
    have hp_norm : ‖(p N : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg (hp_pos N).le]; exact hp_lt1 N
    refine TauCeti.qPochhammerInf_ne_zero hp_norm fun k hk ↦ ?_
    have hnorm := congrArg norm hk
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hp_pos N), norm_pow,
      Complex.norm_of_nonneg (hp_pos N).le, norm_one] at hnorm
    have hre : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
    have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [hre, hnorm2] at hnorm
    have hpow_eq : (1 / 2 : ℝ) ^ ((1 / ((N : ℝ) + 1)) * ((k : ℝ) + 1 / 2)) =
        (1 / 2 : ℝ) ^ (1 : ℝ) := by
      rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.rpow_add (hp_pos N),
        Real.rpow_natCast, Real.rpow_one]
      linarith
    have hexp_eq : (1 / ((N : ℝ) + 1)) * ((k : ℝ) + 1 / 2) = 1 :=
      (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)).mp hpow_eq
    have hmul : (2 : ℝ) * (k : ℝ) + 1 = 2 * (N : ℝ) + 2 := by
      have hpos : (N : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hpos] at hexp_eq
      linarith
    have hnat : 2 * k + 1 = 2 * N + 2 := by exact_mod_cast hmul
    omega
  let U : Set ℂ := {z : ℂ | ‖z‖ < 1} ∩ Complex.slitPlane
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_norm continuous_const).inter Complex.isOpen_slitPlane
  have hp_mem_U : (p N : ℂ) ∈ U :=
    ⟨show ‖(p N : ℂ)‖ < 1 by rw [Complex.norm_of_nonneg (hp_pos N).le]; exact hp_lt1 N,
      Complex.ofReal_mem_slitPlane.mpr (hp_pos N)⟩
  have hcpow_diff : DifferentiableOn ℂ (fun z : ℂ ↦ z ^ (1 / 2 : ℂ) * 2) U :=
    (show DifferentiableOn ℂ (fun z : ℂ ↦ z ^ (1 / 2 : ℂ)) U from fun z hz ↦
      (Complex.hasStrictDerivAt_cpow_const hz.2).hasDerivAt.differentiableAt.differentiableWithinAt)
      |>.mul (differentiableOn_const 2)
  have hgNum_cont : ContinuousAt gNum (p N) := by
    have hprod := (TauCeti.differentiableOn_tprod_one_sub_pow_mul hU_open differentiableOn_id
      (fun z hz ↦ hz.1) hcpow_diff).continuousOn
    have hfull : ContinuousOn
        (fun z : ℂ ↦ TauCeti.qPochhammerInf (z ^ (1 / 2 : ℂ) * 2) z) U := by
      simpa only [TauCeti.qPochhammerInf_def, id_eq] using
        (continuousOn_const.fun_sub hcpow_diff.continuousOn).fun_mul hprod
    exact (hfull.continuousAt (hU_open.mem_nhds hp_mem_U)).comp
      Complex.continuous_ofReal.continuousAt
  have hgDen_cont : ContinuousAt gDen (p N) := by
    have hprod := (TauCeti.differentiableOn_tprod_one_sub_pow_mul hU_open differentiableOn_id
      (fun z hz ↦ hz.1) (differentiableOn_const 2)).continuousOn
    have hfull : ContinuousOn (fun z : ℂ ↦ TauCeti.qPochhammerInf 2 z) U := by
      simpa only [TauCeti.qPochhammerInf_def, id_eq] using continuousOn_const.fun_mul hprod
    exact (hfull.continuousAt (hU_open.mem_nhds hp_mem_U)).comp
      Complex.continuous_ofReal.continuousAt
  have hineq_ev : ∀ᶠ q : ℝ in 𝓝[>] (p N), ‖gNum q‖ ≤ (‖L‖ + 1) * ‖gDen q‖ := by
    filter_upwards [Ioo_mem_nhdsGT (hp_strict N)] with q hq
    have hq_mem : q ∈ Set.Ioo δ 1 := ⟨hN.trans hq.1, hq.2.trans (hp_lt1 (N + 1))⟩
    have hden_ne : gDen q ≠ 0 := hden_ne_Ioo q hq
    have hlt : ‖gNum q / gDen q‖ < ‖L‖ + 1 := hδ_sub hq_mem hden_ne
    rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr hden_ne)] at hlt
    exact hlt.le
  have hnum_tend : Tendsto (fun q : ℝ ↦ ‖gNum q‖) (𝓝[>] (p N)) (𝓝 ‖gNum (p N)‖) :=
    hgNum_cont.norm.tendsto.mono_left nhdsWithin_le_nhds
  have hden_tend : Tendsto (fun q : ℝ ↦ (‖L‖ + 1) * ‖gDen q‖) (𝓝[>] (p N)) (𝓝 0) := by
    simpa only [hden_zero, norm_zero, mul_zero] using
      (hgDen_cont.norm.tendsto.mono_left nhdsWithin_le_nhds).const_mul (‖L‖ + 1)
  have hle_zero : ‖gNum (p N)‖ ≤ 0 := le_of_tendsto_of_tendsto hnum_tend hden_tend hineq_ev
  exact hnum_ne (norm_le_zero_iff.mp hle_zero)

end Witnesses

end QCalculus
