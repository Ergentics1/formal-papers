module

public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Tricomi
public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Complex
public import PaperLib.Analysis.SpecialFunctions.IncompleteGammaPochhammer

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# The Complex Upper Incomplete Gamma Function $\Gamma(a, z)$

This module defines and develops the complex upper incomplete Gamma function
`Complex.incompleteGamma (a z : ℂ)` for arbitrary complex order `a : ℂ` and complex argument
`z : ℂ` off the branch cut $(-\infty, 0]$, together with its multivalued universal-cover lifts on
the logarithmic covering $\mathbb{C}$:

- **Definition and branch evaluation**: for $z \ne 0$ and $a \notin \{0, -1, -2, \dots\}$,
  $$\Gamma(a, z) = \Gamma(a)\bigl(1 - z^a \gamma^*(a, z)\bigr)$$
  via Tricomi's entire function `Complex.tricomiIncompleteGamma`; at nonpositive integers
  $a = -n$ ($n \in \mathbb{N}$),
  $$\Gamma(-n, z) = \frac{(-1)^n}{n!}\Bigl(E_1(z) - e^{-z}\sum_{k=0}^{n-1}
    \frac{(-1)^k k!}{z^{k+1}}\Bigr)$$
  via `Complex.expIntegralE1`; and at $z = 0$, $\Gamma(a, 0) = \Gamma(a)$ for $\mathrm{Re}(a) > 0$
  and $0$ otherwise.
- **Special values and recurrence**: `Complex.incompleteGamma_zero_left`
  ($\Gamma(0, z) = E_1(z)$),
  `Complex.incompleteGamma_one_left` ($\Gamma(1, z) = e^{-z}$),
  `Complex.incompleteGamma_nat_add_one` (Erlang series), and the global recurrence
  `Complex.incompleteGamma_add_one`:
  $\Gamma(a + 1, z) = a\,\Gamma(a, z) + z^a e^{-z}$ for all $a \in \mathbb{C}$ and $z \ne 0$.
- **Real specialization and right-half-plane Laplace integral**: compatibility with
  `PaperLib.IncompleteGamma.upperIncompleteGamma` and `Real.upperIncompleteGamma` for $x > 0$
  (and $x \ge 0$), and analytic continuation of the scaled Laplace tail integral
  $$\Gamma(a, z) = z^a \int_1^\infty t^{a-1} e^{-z t}\,dt \qquad (\mathrm{Re}(z) > 0)$$
  for every $a \in \mathbb{C}$.
- **Analyticity in both variables**: holomorphicity in $z$ on `Complex.slitPlane` with derivative
  $-z^{a-1} e^{-z}$, and entirety in $a \in \mathbb{C}$ for every fixed $z \ne 0$ via removal of
  the apparent singularities at $a \in \{0, -1, -2, \dots\}$.
- **Universal-cover monodromy (DLMF 8.2.9--8.2.10)**: `Complex.lowerIncompleteGammaLog` and
  `Complex.incompleteGammaLog`, shifting by $2\pi i m$ ($m \in \mathbb{Z}$) on the universal
  logarithmic cover $z = e^w$.

## Main declarations

- `Complex.incompleteGamma`, `Complex.incompleteGamma_def`,
  `Complex.incompleteGamma_zero_right_of_re_pos`,
  `Complex.incompleteGamma_zero_right_of_re_nonpos`,
  `Complex.incompleteGamma_of_ne_neg_nat`, `Complex.incompleteGamma_neg_nat`.
- `Complex.incompleteGamma_zero_left`, `Complex.incompleteGamma_one_left`,
  `Complex.incompleteGamma_nat_add_one`, `Complex.incompleteGamma_add_one`.
- `Complex.incompleteGamma_eq_upperIncompleteGamma`, `Complex.incompleteGamma_ofReal_eq`.
- `PaperLib.IncompleteGamma.integrableOn_cpow_mul_exp_neg_mul_Ioi_one`,
  `Complex.incompleteGamma_eq_cpow_mul_integral`.
- `Complex.hasDerivAt_incompleteGamma_right`, `Complex.differentiableOn_incompleteGamma_right`.
- `Complex.differentiable_incompleteGamma_left`, `Complex.analyticOnNhd_incompleteGamma_left`.
- `Complex.lowerIncompleteGammaLog`, `Complex.lowerIncompleteGammaLog_def`,
  `Complex.incompleteGammaLog`, `Complex.incompleteGammaLog_def`,
  `Complex.lowerIncompleteGammaLog_add_two_pi_I_mul`,
  `Complex.incompleteGammaLog_add_two_pi_I_mul`, `Complex.incompleteGammaLog_log_eq`.
- Concrete witnesses: `Complex.incompleteGamma_one_one`, `Complex.incompleteGamma_zero_I`,
  `Complex.incompleteGamma_neg_one_one`, `Complex.incompleteGamma_two_one`,
  `Complex.lowerIncompleteGammaLog_add_two_pi_I_half_witness`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Complex

/-! ### Definition and Branch Evaluations -/

section Definition

/-- The complex upper incomplete Gamma function $\Gamma(a, z)$ with principal branch of $z^a$ and
$E_1(z)$ along $(-\infty, 0]$: equals $\Gamma(a)(1 - z^a \gamma^*(a, z))$ away from $z = 0$ and
$a \in -\mathbb{N}$, the finite exponential-integral continuation at $a = -n$, and the
clamped complete Gamma value at $z = 0$. -/
noncomputable def incompleteGamma (a z : ℂ) : ℂ :=
  @ite ℂ (z = 0) (Classical.propDecidable _)
    (@ite ℂ (0 < a.re) (Classical.propDecidable _) (Complex.Gamma a) 0)
    (@dite ℂ (∃ n : ℕ, a = -(n : ℂ)) (Classical.propDecidable _)
      (fun h ↦
        let n := Classical.choose h
        (-1 : ℂ) ^ n / (n.factorial : ℂ) *
          (Complex.expIntegralE1 z -
            Complex.exp (-z) *
              ∑ k ∈ Finset.range n, (-1 : ℂ) ^ k * (k.factorial : ℂ) / z ^ (k + 1)))
      (fun _ ↦ Complex.Gamma a * (1 - z ^ a * Complex.tricomiIncompleteGamma a z)))

/-- Definitional unfolding lemma for `Complex.incompleteGamma`. -/
theorem incompleteGamma_def (a z : ℂ) :
    incompleteGamma a z =
      @ite ℂ (z = 0) (Classical.propDecidable _)
        (@ite ℂ (0 < a.re) (Classical.propDecidable _) (Complex.Gamma a) 0)
        (@dite ℂ (∃ n : ℕ, a = -(n : ℂ)) (Classical.propDecidable _)
          (fun h ↦
            let n := Classical.choose h
            (-1 : ℂ) ^ n / (n.factorial : ℂ) *
              (Complex.expIntegralE1 z -
                Complex.exp (-z) *
                  ∑ k ∈ Finset.range n, (-1 : ℂ) ^ k * (k.factorial : ℂ) / z ^ (k + 1)))
          (fun _ ↦ Complex.Gamma a * (1 - z ^ a * Complex.tricomiIncompleteGamma a z))) := by
  rfl

end Definition

/-- At `z = 0` with `0 < a.re`, `incompleteGamma a 0 = Complex.Gamma a`. -/
@[simp, grind =]
theorem incompleteGamma_zero_right_of_re_pos {a : ℂ} (ha : 0 < a.re) :
    incompleteGamma a 0 = Complex.Gamma a := by
  rw [incompleteGamma_def,
    (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr (fun h ↦ absurd rfl h),
    (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr (fun h ↦ absurd ha h)]

/-- At `z = 0` with `a.re ≤ 0`, `incompleteGamma a 0 = 0`. -/
@[simp, grind =]
theorem incompleteGamma_zero_right_of_re_nonpos {a : ℂ} (ha : a.re ≤ 0) :
    incompleteGamma a 0 = 0 := by
  rw [incompleteGamma_def,
    (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr (fun h ↦ absurd rfl h),
    (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr
      (fun h ↦ absurd h (not_lt.mpr ha))]

/-- Away from `z = 0` and nonpositive integer orders,
$\Gamma(a, z) = \Gamma(a)\bigl(1 - z^a \gamma^*(a, z)\bigr)$. -/
theorem incompleteGamma_of_ne_neg_nat {a z : ℂ} (hz : z ≠ 0) (ha : ∀ n : ℕ, a ≠ -(n : ℂ)) :
    incompleteGamma a z = Complex.Gamma a * (1 - z ^ a * Complex.tricomiIncompleteGamma a z) := by
  rw [incompleteGamma_def,
    (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr (fun h ↦ absurd h hz),
    (@dite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr
      (fun ⟨n, hn⟩ ↦ absurd hn (ha n))]

/-- At a nonpositive integer order `a = -n` and `z ≠ 0`,
$$\Gamma(-n, z) = \frac{(-1)^n}{n!} \Bigl(E_1(z) - e^{-z}\sum_{k=0}^{n-1}
  \frac{(-1)^k k!}{z^{k+1}}\Bigr).$$ -/
theorem incompleteGamma_neg_nat (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    incompleteGamma (-(n : ℂ)) z =
      (-1 : ℂ) ^ n / (n.factorial : ℂ) *
        (Complex.expIntegralE1 z -
          Complex.exp (-z) *
            ∑ k ∈ Finset.range n, (-1 : ℂ) ^ k * (k.factorial : ℂ) / z ^ (k + 1)) := by
  have hex : ∃ m : ℕ, -(n : ℂ) = -(m : ℂ) := ⟨n, rfl⟩
  rw [incompleteGamma_def,
    (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr (fun h ↦ absurd h hz),
    dite_eq_left hex]
  have hm : Classical.choose hex = n :=
    Nat.cast_injective (neg_inj.mp (Classical.choose_spec hex).symm)
  rw [hm]

/-! ### Special Values and Functional Recurrence -/

/-- At order `a = 0` and `z ≠ 0`, `incompleteGamma 0 z = Complex.expIntegralE1 z`. -/
@[simp, grind =]
theorem incompleteGamma_zero_left {z : ℂ} (hz : z ≠ 0) :
    incompleteGamma 0 z = Complex.expIntegralE1 z := by
  simpa using incompleteGamma_neg_nat 0 hz

/-- At order `a = 1`, `incompleteGamma 1 z = Complex.exp (-z)` for every `z : ℂ`. -/
@[simp, grind =]
theorem incompleteGamma_one_left (z : ℂ) : incompleteGamma 1 z = Complex.exp (-z) := by
  by_cases hz : z = 0
  · subst hz
    rw [incompleteGamma_zero_right_of_re_pos (by simp), Complex.Gamma_one, neg_zero,
      Complex.exp_zero]
  · have ha : ∀ n : ℕ, (1 : ℂ) ≠ -(n : ℂ) := fun n hn ↦ by
      have hre := congr_arg Complex.re hn
      simp only [one_re, neg_re, natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [incompleteGamma_of_ne_neg_nat hz ha, Complex.Gamma_one, one_mul, Complex.cpow_one,
      Complex.tricomiIncompleteGamma_one_left hz]
    field_simp [hz]
    ring

/-- Global functional recurrence $\Gamma(a + 1, z) = a\,\Gamma(a, z) + z^a e^{-z}$ for every
`a : ℂ` and `z ≠ 0`. -/
theorem incompleteGamma_add_one (a : ℂ) {z : ℂ} (hz : z ≠ 0) :
    incompleteGamma (a + 1) z = a * incompleteGamma a z + z ^ a * Complex.exp (-z) := by
  by_cases ha : ∃ n : ℕ, a = -(n : ℂ)
  · rcases ha with ⟨n, rfl⟩
    cases n with
    | zero =>
      rw [Nat.cast_zero, neg_zero, zero_add, zero_mul, zero_add, incompleteGamma_one_left,
        Complex.cpow_zero, one_mul]
    | succ k =>
      have hsucc : -((k + 1 : ℕ) : ℂ) + 1 = -(k : ℂ) := by push_cast; ring
      rw [hsucc, incompleteGamma_neg_nat k hz, incompleteGamma_neg_nat (k + 1) hz]
      have hk_fac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hk1_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hpow_neg : z ^ (-((k + 1 : ℕ) : ℂ)) = (z ^ (k + 1))⁻¹ := by
        rw [Complex.cpow_neg, Complex.cpow_natCast]
      have hsign : (-1 : ℂ) ^ (k + 1) = -((-1 : ℂ) ^ k) := by rw [pow_succ']; ring
      have hfac : ((k + 1).factorial : ℂ) = ((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
        rw [← mul_pow, show (-1 : ℂ) * (-1 : ℂ) = 1 by ring, one_pow]
      rw [Finset.sum_range_succ, hpow_neg, hsign, hfac]
      set S : ℂ :=
        ∑ x ∈ Finset.range k, (-1 : ℂ) ^ x * (x.factorial : ℂ) / z ^ (x + 1)
      have hcoeff :
          (-((k + 1 : ℕ) : ℂ)) * (-((-1 : ℂ) ^ k) / (((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ))) =
            (-1 : ℂ) ^ k / (k.factorial : ℂ) := by
        field_simp [hk1_ne, hk_fac]
      rw [← mul_assoc (-((k + 1 : ℕ) : ℂ)), hcoeff]
      calc
        (-1 : ℂ) ^ k / (k.factorial : ℂ) * (Complex.expIntegralE1 z - Complex.exp (-z) * S)
          = (-1 : ℂ) ^ k / (k.factorial : ℂ) *
              (Complex.expIntegralE1 z -
                Complex.exp (-z) * (S + (-1 : ℂ) ^ k * (k.factorial : ℂ) / z ^ (k + 1))) +
              ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * ((k.factorial : ℂ) / (k.factorial : ℂ)) *
                ((z ^ (k + 1))⁻¹ * Complex.exp (-z)) := by
            ring
        _ = (-1 : ℂ) ^ k / (k.factorial : ℂ) *
              (Complex.expIntegralE1 z -
                Complex.exp (-z) * (S + (-1 : ℂ) ^ k * (k.factorial : ℂ) / z ^ (k + 1))) +
              (z ^ (k + 1))⁻¹ * Complex.exp (-z) := by
            rw [hsq, div_self hk_fac, one_mul, one_mul]
  · have ha' : ∀ n : ℕ, a ≠ -(n : ℂ) := fun n hn ↦ ha ⟨n, hn⟩
    have ha1 : ∀ m : ℕ, a + 1 ≠ -(m : ℂ) := fun m hm ↦
      ha' (m + 1) (by push_cast; linear_combination hm)
    have ha0 : a ≠ 0 := by simpa using ha' 0
    have hG1 : Complex.Gamma (a + 1) ≠ 0 := Complex.Gamma_ne_zero ha1
    rw [incompleteGamma_of_ne_neg_nat hz ha1, incompleteGamma_of_ne_neg_nat hz ha']
    have hT := Complex.tricomiIncompleteGamma_eq_mul_tricomiIncompleteGamma_add_one a z
    have hrec : z * Complex.tricomiIncompleteGamma (a + 1) z =
        Complex.tricomiIncompleteGamma a z - Complex.exp (-z) / Complex.Gamma (a + 1) := by
      linear_combination -hT
    calc
      Complex.Gamma (a + 1) * (1 - z ^ (a + 1) * Complex.tricomiIncompleteGamma (a + 1) z)
        = Complex.Gamma (a + 1) -
            Complex.Gamma (a + 1) * z ^ a * (z * Complex.tricomiIncompleteGamma (a + 1) z) := by
          rw [Complex.cpow_add a 1 hz, Complex.cpow_one]; ring
      _ = Complex.Gamma (a + 1) -
            Complex.Gamma (a + 1) * z ^ a *
              (Complex.tricomiIncompleteGamma a z -
                Complex.exp (-z) / Complex.Gamma (a + 1)) := by
          rw [hrec]
      _ = Complex.Gamma (a + 1) * (1 - z ^ a * Complex.tricomiIncompleteGamma a z) +
            z ^ a * Complex.exp (-z) := by
          field_simp [hG1]
          ring
      _ = a * (Complex.Gamma a * (1 - z ^ a * Complex.tricomiIncompleteGamma a z)) +
            z ^ a * Complex.exp (-z) := by
          rw [Complex.Gamma_add_one a ha0]; ring

/-- Erlang polynomial closed form for nonnegative integer order `n + 1` and all `z : ℂ`:
$$\Gamma(n + 1, z) = n!\, e^{-z} \sum_{k=0}^{n} \frac{z^k}{k!}.$$ -/
theorem incompleteGamma_nat_add_one (n : ℕ) (z : ℂ) :
    incompleteGamma (n + 1 : ℂ) z =
      (n.factorial : ℂ) * Complex.exp (-z) *
        ∑ k ∈ Finset.range (n + 1), z ^ k / (k.factorial : ℂ) := by
  by_cases hz : z = 0
  · subst hz
    have hre : 0 < ((n + 1 : ℂ)).re := by
      simp only [add_re, natCast_re, one_re]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [incompleteGamma_zero_right_of_re_pos hre, Complex.Gamma_nat_eq_factorial,
      neg_zero, Complex.exp_zero, mul_one, Finset.sum_range_succ']
    simp
  · induction n with
    | zero =>
      simp [incompleteGamma_one_left z]
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : ℂ) + 1 = (k + 1 : ℂ) + 1 by push_cast; rfl,
        incompleteGamma_add_one (k + 1 : ℂ) hz, ih]
      have hpow : z ^ (k + 1 : ℂ) = z ^ (k + 1) := by
        rw [show (k + 1 : ℂ) = ((k + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.cpow_natCast]
      have hfac : ((k + 1).factorial : ℂ) = (k + 1 : ℂ) * (k.factorial : ℂ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; rfl
      have hk1 : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hk_fac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [Finset.sum_range_succ (n := k + 1), hpow, hfac]
      field_simp [hk1, hk_fac]

/-! ### Compatibility with Real and Half-Real Incomplete Gamma Functions -/

private lemma incompleteGamma_eq_upperIncompleteGamma_of_re_pos {a : ℂ} (ha : 0 < a.re) {x : ℝ}
    (hx : 0 < x) :
    incompleteGamma a (x : ℂ) = PaperLib.IncompleteGamma.upperIncompleteGamma a x := by
  have ha_ne : ∀ n : ℕ, a ≠ -(n : ℂ) := fun n hn ↦ by
    have hre := congr_arg Complex.re hn
    simp only [neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hG : Complex.Gamma a ≠ 0 := Complex.Gamma_ne_zero ha_ne
  rw [incompleteGamma_of_ne_neg_nat hxC ha_ne,
    Complex.tricomiIncompleteGamma_eq_integral ha (x : ℂ),
    Complex.upperIncompleteGamma_eq_gamma_sub ha x,
    Complex.lowerIncompleteGamma_eq_partialGamma ha hx.le, Complex.partialGamma]
  have hmul : Complex.Gamma a *
      (1 - (x : ℂ) ^ a *
        ((Complex.Gamma a)⁻¹ *
          ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (a - 1) * Complex.exp (-((x : ℂ) * (t : ℂ))))) =
      Complex.Gamma a -
        (x : ℂ) ^ a *
          ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (a - 1) * Complex.exp (-((x : ℂ) * (t : ℂ))) := by
    field_simp [hG]
  rw [hmul]
  congr 1
  let g : ℝ → ℂ := fun u ↦ (u : ℂ) ^ (a - 1) * Complex.exp (-u)
  have hcov : ∫ t in (0 : ℝ)..1, g (x * t) =
      x⁻¹ • ∫ u in (0 : ℝ)..x, g u := by
    simpa [mul_zero, mul_one] using
      intervalIntegral.integral_comp_mul_left g hx.ne' (a := 0) (b := 1)
  have hcongr : (x : ℂ) ^ a *
      ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (a - 1) * Complex.exp (-((x : ℂ) * (t : ℂ))) =
      (x : ℂ) * ∫ t in (0 : ℝ)..1, g (x * t) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
    rw [uIoc_of_le zero_le_one] at ht
    have ht0 : 0 < t := ht.1
    dsimp only [g]
    have hpow1 : (x : ℂ) ^ a = (x : ℂ) * (x : ℂ) ^ (a - 1) := by
      conv_lhs =>
        rw [show a = 1 + (a - 1) by ring, Complex.cpow_add 1 (a - 1) hxC, Complex.cpow_one]
    have hpow2 : ((x * t : ℝ) : ℂ) ^ (a - 1) = (x : ℂ) ^ (a - 1) * (t : ℂ) ^ (a - 1) := by
      rw [ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx.le ht0.le]
    rw [hpow1, hpow2, ofReal_mul]
    ring
  rw [hcongr, hcov, Complex.real_smul]
  have hinv : (x : ℂ) * ((x⁻¹ : ℝ) : ℂ) = 1 := by
    rw [ofReal_inv, mul_inv_cancel₀ hxC]
  rw [← mul_assoc, hinv, one_mul]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u _ ↦ ?_)
  dsimp only [g]
  rw [mul_comm, ← Complex.ofReal_neg, ← Complex.ofReal_exp]

private lemma incompleteGamma_zero_left_eq_upperIncompleteGamma {x : ℝ} (hx : 0 < x) :
    incompleteGamma 0 (x : ℂ) = PaperLib.IncompleteGamma.upperIncompleteGamma 0 x := by
  have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  rw [incompleteGamma_zero_left hxC, Complex.expIntegralE1_ofReal_pos hx,
    Real.expIntegralE1_apply,
    PaperLib.IncompleteGamma.upperIncompleteGamma_eq_integral hx.le (Or.inr hx)]
  have hcomm := Complex.ofRealCLM.integral_comp_comm (Real.integrableOn_exp_neg_div_Ioi hx)
  change Complex.ofRealCLM (∫ t in Ioi x, Real.exp (-t) / t) = _
  rw [← hcomm]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  change ((Real.exp (-t) / t : ℝ) : ℂ) = (t : ℂ) ^ ((0 : ℂ) - 1) * Complex.exp (-t)
  rw [zero_sub, Complex.cpow_neg_one, ofReal_div, ofReal_exp, ofReal_neg, div_eq_mul_inv,
    mul_comm]

/-- Compatibility with `PaperLib.IncompleteGamma.upperIncompleteGamma` for every `a : ℂ` and
real `x > 0`. -/
theorem incompleteGamma_eq_upperIncompleteGamma (a : ℂ) {x : ℝ} (hx : 0 < x) :
    incompleteGamma a (x : ℂ) = PaperLib.IncompleteGamma.upperIncompleteGamma a x := by
  have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  by_cases ha : ∃ n : ℕ, a = -(n : ℂ)
  · rcases ha with ⟨n, rfl⟩
    induction n with
    | zero =>
      simpa using incompleteGamma_zero_left_eq_upperIncompleteGamma hx
    | succ k ih =>
      have hk1 : -((k + 1 : ℕ) : ℂ) ≠ 0 :=
        neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
      have hsucc : -((k + 1 : ℕ) : ℂ) + 1 = -(k : ℂ) := by push_cast; ring
      have h1 := incompleteGamma_add_one (-((k + 1 : ℕ) : ℂ)) hxC
      have h2 := Complex.upperIncompleteGamma_add_one_of_pos_right (-((k + 1 : ℕ) : ℂ)) hx
      rw [hsucc, ih] at h1
      rw [hsucc] at h2
      refine mul_left_cancel₀ hk1 ?_
      linear_combination h2 - h1
  · have ha' : ∀ n : ℕ, a ≠ -(n : ℂ) := fun n hn ↦ ha ⟨n, hn⟩
    clear ha
    obtain ⟨N, hN⟩ := exists_nat_gt (-a.re)
    induction N generalizing a with
    | zero =>
      refine incompleteGamma_eq_upperIncompleteGamma_of_re_pos ?_ hx
      simpa using hN
    | succ k ih =>
      have ha1 : ∀ n : ℕ, a + 1 ≠ -(n : ℂ) := fun n hn ↦
        ha' (n + 1) (by push_cast; linear_combination hn)
      have ha0 : a ≠ 0 := by simpa using ha' 0
      have hN' : -((a + 1).re) < k := by
        rw [add_re, one_re]
        push_cast at hN
        linarith
      have hih := ih (a + 1) ha1 hN'
      have h1 := incompleteGamma_add_one a hxC
      have h2 := Complex.upperIncompleteGamma_add_one_of_pos_right a hx
      rw [hih] at h1
      refine mul_left_cancel₀ ha0 ?_
      linear_combination h2 - h1

/-- Compatibility with `Real.upperIncompleteGamma` for all `s : ℝ` and `0 ≤ x`. -/
theorem incompleteGamma_ofReal_eq (s : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    incompleteGamma (s : ℂ) (x : ℂ) = (Real.upperIncompleteGamma s x : ℂ) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [ofReal_zero, Complex.ofReal_upperIncompleteGamma,
      PaperLib.IncompleteGamma.upperIncompleteGamma_def]
    split_ifs with h0 hs
    · exact absurd h0 (lt_irrefl 0)
    · exact incompleteGamma_zero_right_of_re_pos (by simpa using hs)
    · exact incompleteGamma_zero_right_of_re_nonpos (by simpa using not_lt.mp hs)
  · rw [incompleteGamma_eq_upperIncompleteGamma (s : ℂ) hx_pos,
      Complex.ofReal_upperIncompleteGamma]

/-! ### Holomorphicity in the Argument on the Slit Plane -/

/-- Complex derivative in the argument on `Complex.slitPlane`:
$\frac{\partial}{\partial z}\Gamma(a, z) = -z^{a-1} e^{-z}$ for every `a : ℂ` and
`z ∈ Complex.slitPlane`. -/
theorem hasDerivAt_incompleteGamma_right (a : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (incompleteGamma a) (-(z ^ (a - 1) * Complex.exp (-z))) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  by_cases ha : ∃ n : ℕ, a = -(n : ℂ)
  · rcases ha with ⟨n, rfl⟩
    induction n with
    | zero =>
      rw [Nat.cast_zero, neg_zero]
      have hev : incompleteGamma 0 =ᶠ[𝓝 z] Complex.expIntegralE1 := by
        filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
        exact incompleteGamma_zero_left (slitPlane_ne_zero hw)
      have hd := (Complex.hasDerivAt_expIntegralE1 hz).congr_of_eventuallyEq hev
      refine hd.congr_deriv ?_
      rw [zero_sub, Complex.cpow_neg_one]
      ring
    | succ k ih =>
      have hk1 : -((k + 1 : ℕ) : ℂ) ≠ 0 :=
        neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
      have hsucc : -((k + 1 : ℕ) : ℂ) + 1 = -(k : ℂ) := by push_cast; ring
      have hcpow : HasDerivAt (fun w : ℂ ↦ w ^ (-((k + 1 : ℕ) : ℂ)))
          (-((k + 1 : ℕ) : ℂ) * z ^ (-((k + 1 : ℕ) : ℂ) - 1)) z := by
        simpa using (hasDerivAt_id z).cpow_const hz
      have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w)) (-Complex.exp (-z)) z := by
        simpa using (hasDerivAt_neg z).cexp
      have hnum : HasDerivAt
          (fun w : ℂ ↦ incompleteGamma (-(k : ℂ)) w -
            w ^ (-((k + 1 : ℕ) : ℂ)) * Complex.exp (-w))
          (-(z ^ (-(k : ℂ) - 1) * Complex.exp (-z)) -
            (-((k + 1 : ℕ) : ℂ) * z ^ (-((k + 1 : ℕ) : ℂ) - 1) * Complex.exp (-z) +
              z ^ (-((k + 1 : ℕ) : ℂ)) * (-Complex.exp (-z)))) z :=
        ih.fun_sub (hcpow.fun_mul hexp)
      have hev : incompleteGamma (-((k + 1 : ℕ) : ℂ)) =ᶠ[𝓝 z]
          fun w : ℂ ↦
            (incompleteGamma (-(k : ℂ)) w - w ^ (-((k + 1 : ℕ) : ℂ)) * Complex.exp (-w)) /
              (-((k + 1 : ℕ) : ℂ)) := by
        filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
        have hw0 : w ≠ 0 := slitPlane_ne_zero hw
        have hrec := incompleteGamma_add_one (-((k + 1 : ℕ) : ℂ)) hw0
        rw [hsucc] at hrec
        rw [hrec]
        field_simp [hk1]
        ring
      have hd := (hnum.div_const (-((k + 1 : ℕ) : ℂ))).congr_of_eventuallyEq hev
      refine hd.congr_deriv ?_
      have hpow_eq : z ^ (-(k : ℂ) - 1) = z ^ (-((k + 1 : ℕ) : ℂ)) := by
        congr 1; push_cast; ring
      rw [hpow_eq]
      field_simp [hk1]
      ring
  · have ha' : ∀ n : ℕ, a ≠ -(n : ℂ) := fun n hn ↦ ha ⟨n, hn⟩
    have ha0 : a ≠ 0 := by simpa using ha' 0
    have ha1 : ∀ m : ℕ, a + 1 ≠ -(m : ℂ) := fun m hm ↦
      ha' (m + 1) (by push_cast; linear_combination hm)
    have hG1 : Complex.Gamma (a + 1) ≠ 0 := Complex.Gamma_ne_zero ha1
    have hcpow : HasDerivAt (fun w : ℂ ↦ w ^ a) (a * z ^ (a - 1)) z := by
      simpa using (hasDerivAt_id z).cpow_const hz
    have hT := Complex.hasDerivAt_tricomiIncompleteGamma a z
    have hprod : HasDerivAt
        (fun w : ℂ ↦ Complex.Gamma a * (1 - w ^ a * Complex.tricomiIncompleteGamma a w))
        (Complex.Gamma a *
          (0 - (a * z ^ (a - 1) * Complex.tricomiIncompleteGamma a z +
            z ^ a * (-a * Complex.tricomiIncompleteGamma (a + 1) z)))) z :=
      ((hasDerivAt_const z (1 : ℂ)).fun_sub (hcpow.fun_mul hT)).const_mul (Complex.Gamma a)
    have hev : incompleteGamma a =ᶠ[𝓝 z]
        fun w : ℂ ↦ Complex.Gamma a * (1 - w ^ a * Complex.tricomiIncompleteGamma a w) := by
      filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
      exact incompleteGamma_of_ne_neg_nat (slitPlane_ne_zero hw) ha'
    have hd := hprod.congr_of_eventuallyEq hev
    refine hd.congr_deriv ?_
    have hTrec := Complex.tricomiIncompleteGamma_eq_mul_tricomiIncompleteGamma_add_one a z
    have hpow : z ^ a = z ^ (a - 1) * z := by
      conv_lhs =>
        rw [show a = (a - 1) + 1 by ring, Complex.cpow_add (a - 1) 1 hz0, Complex.cpow_one]
    have hGa1 : Complex.Gamma a * a = Complex.Gamma (a + 1) := by
      rw [mul_comm, Complex.Gamma_add_one a ha0]
    calc
      Complex.Gamma a *
          (0 - (a * z ^ (a - 1) * Complex.tricomiIncompleteGamma a z +
            z ^ a * (-a * Complex.tricomiIncompleteGamma (a + 1) z)))
        = -(Complex.Gamma a * a) * z ^ (a - 1) *
            (Complex.tricomiIncompleteGamma a z -
              z * Complex.tricomiIncompleteGamma (a + 1) z) := by
          rw [hpow]; ring
      _ = -Complex.Gamma (a + 1) * z ^ (a - 1) *
            (Complex.exp (-z) / Complex.Gamma (a + 1)) := by
          rw [hGa1, hTrec, add_sub_cancel_left]
      _ = -(z ^ (a - 1) * Complex.exp (-z)) := by
          field_simp [hG1]

/-- For every `a : ℂ`, `incompleteGamma a` is holomorphic on `Complex.slitPlane`. -/
theorem differentiableOn_incompleteGamma_right (a : ℂ) :
    DifferentiableOn ℂ (incompleteGamma a) slitPlane :=
  fun _ hz ↦ (hasDerivAt_incompleteGamma_right a hz).differentiableAt.differentiableWithinAt

/-! ### Right-Half-Plane Laplace Integral Representation -/

end Complex

namespace PaperLib.IncompleteGamma

open Complex in
/-- Integrability of `t ↦ (t : ℂ) ^ (a - 1) * Complex.exp (-z * (t : ℂ))` on `Set.Ioi (1 : ℝ)`
for every `a : ℂ` and `0 < z.re`. -/
theorem integrableOn_cpow_mul_exp_neg_mul_Ioi_one (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (a - 1) * Complex.exp (-z * (t : ℂ))) (Ioi (1 : ℝ)) := by
  refine (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := a.re) hz zero_lt_one).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (continuousOn_of_forall_continuousAt fun t (ht : 1 < t) ↦
      (continuousAt_cpow_const (ofReal_mem_slitPlane.mpr (zero_lt_one.trans ht))).comp
        continuous_ofReal.continuousAt).mul ?_
    exact (continuous_exp.comp (continuous_const.mul continuous_ofReal)).continuousOn
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, sub_re, one_re, Complex.norm_exp,
      mul_re, neg_re, neg_im, ofReal_re, ofReal_im, mul_zero, sub_zero, neg_mul]

end PaperLib.IncompleteGamma

namespace Complex

private noncomputable def scaledLaplaceTail (a z : ℂ) : ℂ :=
  ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (a - 1) * Complex.exp (-z * (t : ℂ))

private lemma hasDerivAt_scaledLaplaceTail (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (scaledLaplaceTail a)
      (∫ t in Ioi (1 : ℝ), -((t : ℂ) ^ a * Complex.exp (-z * (t : ℂ)))) z := by
  let F : ℂ → ℝ → ℂ := fun w t ↦ (t : ℂ) ^ (a - 1) * Complex.exp (-w * (t : ℂ))
  let F' : ℂ → ℝ → ℂ := fun w t ↦ -((t : ℂ) ^ a * Complex.exp (-w * (t : ℂ)))
  let ε : ℝ := z.re / 2
  have hε : 0 < ε := half_pos hz
  have hmeas_F : ∀ w : ℂ,
      AEStronglyMeasurable (F w) (volume.restrict (Ioi (1 : ℝ))) := fun w ↦ by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (continuousOn_of_forall_continuousAt fun t (ht : 1 < t) ↦
      (continuousAt_cpow_const (ofReal_mem_slitPlane.mpr (zero_lt_one.trans ht))).comp
        continuous_ofReal.continuousAt).mul ?_
    exact (continuous_exp.comp (continuous_const.mul continuous_ofReal)).continuousOn
  have hmeas' : AEStronglyMeasurable (F' z) (volume.restrict (Ioi (1 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ((continuousOn_of_forall_continuousAt fun t (ht : 1 < t) ↦
      (continuousAt_cpow_const (ofReal_mem_slitPlane.mpr (zero_lt_one.trans ht))).comp
        continuous_ofReal.continuousAt).mul
      (continuous_exp.comp (continuous_const.mul continuous_ofReal)).continuousOn).neg
  have hbound : ∀ᵐ t ∂(volume.restrict (Ioi (1 : ℝ))),
      ∀ w ∈ Metric.ball z ε, ‖F' w t‖ ≤ t ^ ((a.re + 1) - 1) * Real.exp (-(ε * t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t) w hw
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hdist : ‖w - z‖ < ε := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
    have habs : |w.re - z.re| ≤ ‖w - z‖ := by
      simpa [sub_re] using Complex.abs_re_le_norm (w - z)
    have hw_re : ε ≤ w.re := by
      have h1 := (abs_le.mp (habs.trans hdist.le)).1
      dsimp only [ε] at h1 ⊢
      linarith
    dsimp only [F']
    rw [norm_neg, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_exp, mul_re,
      neg_re, neg_im, ofReal_re, ofReal_im, mul_zero, sub_zero, add_sub_cancel_right]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg ht0.le _)
    rw [neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_right hw_re ht0.le)
  have hdiff : ∀ᵐ t ∂(volume.restrict (Ioi (1 : ℝ))),
      ∀ w ∈ Metric.ball z ε, HasDerivAt (F · t) (F' w t) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t) w _
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
    have hlin : HasDerivAt (fun w : ℂ ↦ -w * (t : ℂ)) (-(t : ℂ)) w := by
      simpa using ((hasDerivAt_id w).neg).mul_const (t : ℂ)
    refine ((hlin.cexp).const_mul ((t : ℂ) ^ (a - 1))).congr_deriv ?_
    have hpow : (t : ℂ) ^ (a - 1) * (t : ℂ) = (t : ℂ) ^ a := by
      conv_rhs => rw [show a = (a - 1) + 1 by ring, Complex.cpow_add (a - 1) 1 ht0,
        Complex.cpow_one]
    dsimp only [F']
    rw [← hpow]
    ring
  have hdom_int :
      Integrable (fun t : ℝ ↦ t ^ ((a.re + 1) - 1) * Real.exp (-(ε * t)))
        (volume.restrict (Ioi (1 : ℝ))) :=
    Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := a.re + 1) hε zero_lt_one
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z hε)
    (Eventually.of_forall hmeas_F)
    (PaperLib.IncompleteGamma.integrableOn_cpow_mul_exp_neg_mul_Ioi_one a hz)
    hmeas' hbound hdom_int hdiff).2

private lemma incompleteGamma_ofReal_pos_eq_cpow_mul_scaledLaplaceTail (a : ℂ) {x : ℝ}
    (hx : 0 < x) :
    incompleteGamma a (x : ℂ) = (x : ℂ) ^ a * scaledLaplaceTail a (x : ℂ) := by
  have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  rw [incompleteGamma_eq_upperIncompleteGamma a hx,
    PaperLib.IncompleteGamma.upperIncompleteGamma_eq_integral hx.le (Or.inr hx)]
  let g : ℝ → ℂ := fun u ↦ (u : ℂ) ^ (a - 1) * Complex.exp (-u)
  have hcov : ∫ t in Ioi (1 : ℝ), g (x * t) = x⁻¹ • ∫ u in Ioi x, g u := by
    simpa [mul_one] using integral_comp_mul_left_Ioi g 1 hx
  have hcongr : (x : ℂ) ^ a * scaledLaplaceTail a (x : ℂ) =
      (x : ℂ) * ∫ t in Ioi (1 : ℝ), g (x * t) := by
    rw [scaledLaplaceTail, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
    have ht0 : 0 < t := zero_lt_one.trans ht
    dsimp only [g]
    have hpow1 : (x : ℂ) ^ a = (x : ℂ) * (x : ℂ) ^ (a - 1) := by
      conv_lhs => rw [show a = 1 + (a - 1) by ring, Complex.cpow_add 1 (a - 1) hxC,
        Complex.cpow_one]
    have hpow2 : ((x * t : ℝ) : ℂ) ^ (a - 1) = (x : ℂ) ^ (a - 1) * (t : ℂ) ^ (a - 1) := by
      rw [ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx.le ht0.le]
    rw [hpow1, hpow2, ofReal_mul, neg_mul]
    ring
  rw [hcongr, hcov, Complex.real_smul, ← mul_assoc, ofReal_inv, mul_inv_cancel₀ hxC, one_mul]

/-- Right-half-plane Laplace integral representation valid for every `a : ℂ` and `0 < z.re`:
$$\Gamma(a, z) = z^a \int_1^\infty t^{a-1} e^{-z t}\,dt.$$ -/
theorem incompleteGamma_eq_cpow_mul_integral (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    incompleteGamma a z =
      z ^ a * ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (a - 1) * Complex.exp (-z * (t : ℂ)) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hf_diff : DifferentiableOn ℂ (incompleteGamma a) U :=
    (differentiableOn_incompleteGamma_right a).mono fun w (hw : 0 < w.re) ↦
      mem_slitPlane_iff.mpr (Or.inl hw)
  have hg_diff : DifferentiableOn ℂ (fun w : ℂ ↦ w ^ a * scaledLaplaceTail a w) U := by
    intro w (hw : 0 < w.re)
    have hw_slit : w ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hw)
    have h1 : DifferentiableAt ℂ (fun y : ℂ ↦ y ^ a) w :=
      ((hasDerivAt_id w).cpow_const hw_slit).differentiableAt
    have h2 : DifferentiableAt ℂ (scaledLaplaceTail a) w :=
      (hasDerivAt_scaledLaplaceTail a hw).differentiableAt
    exact (h1.fun_mul h2).differentiableWithinAt
  have hf_an : AnalyticOnNhd ℂ (incompleteGamma a) U := hf_diff.analyticOnNhd hU_open
  have hg_an : AnalyticOnNhd ℂ (fun w : ℂ ↦ w ^ a * scaledLaplaceTail a w) U :=
    hg_diff.analyticOnNhd hU_open
  have h1_mem : (1 : ℂ) ∈ U := by simp [U]
  have hfreq :
      ∃ᶠ w in 𝓝[≠] (1 : ℂ), incompleteGamma a w = w ^ a * scaledLaplaceTail a w := by
    rw [frequently_nhdsWithin_iff, frequently_nhds_iff]
    intro V h1V hV_open
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open 1 h1V
    let r : ℝ := 1 + ε / 2
    have hr1 : 1 < r := by dsimp only [r]; linarith
    refine ⟨(r : ℂ), hball ?_, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm,
        show (r : ℂ) - 1 = (((r - 1 : ℝ) : ℂ)) by push_cast; rfl,
        norm_real, Real.norm_of_nonneg (by linarith)]
      dsimp only [r]
      linarith
    · exact incompleteGamma_ofReal_pos_eq_cpow_mul_scaledLaplaceTail a (zero_lt_one.trans hr1)
    · intro h
      have hre := congr_arg Complex.re h
      simp at hre
      linarith
  exact hf_an.eqOn_of_preconnected_of_frequently_eq hg_an hU_conn h1_mem hfreq hz

/-! ### Entirety in the Order Parameter -/

private lemma isOpen_ne_neg_nat : IsOpen {a : ℂ | ∀ n : ℕ, a ≠ -(n : ℂ)} := by
  rw [isOpen_iff_mem_nhds]
  intro a ha
  obtain ⟨N, hN⟩ := exists_nat_gt (-a.re)
  let V : Set ℂ := {w : ℂ | -(N : ℝ) < w.re} ∩ ⋂ n ∈ Finset.range N, {w : ℂ | w ≠ -(n : ℂ)}
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_biInter_finset fun n _ ↦ isOpen_ne)
  have haV : a ∈ V := by
    refine ⟨by simpa [neg_lt] using hN, ?_⟩
    simp only [mem_iInter, mem_ofPred_eq]
    intro n _
    exact ha n
  refine mem_nhds_iff.mpr ⟨V, ?_, hV_open, haV⟩
  intro w hw m hm
  rcases lt_or_ge m N with hm_lt | hm_ge
  · have hneq := mem_iInter.mp hw.2 m
    simp only [mem_iInter, Finset.mem_range, mem_ofPred_eq] at hneq
    exact hneq hm_lt hm
  · have hre : -(N : ℝ) < w.re := hw.1
    rw [hm, neg_re, natCast_re] at hre
    have hle : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm_ge
    linarith

private lemma differentiableAt_incompleteGamma_left_of_ne_neg_nat {a z : ℂ} (hz : z ≠ 0)
    (ha : ∀ n : ℕ, a ≠ -(n : ℂ)) :
    DifferentiableAt ℂ (fun w : ℂ ↦ incompleteGamma w z) a := by
  have hev : (fun w : ℂ ↦ incompleteGamma w z) =ᶠ[𝓝 a]
      fun w : ℂ ↦ Complex.Gamma w * (1 - z ^ w * Complex.tricomiIncompleteGamma w z) := by
    filter_upwards [isOpen_ne_neg_nat.mem_nhds ha] with w hw
    exact incompleteGamma_of_ne_neg_nat hz hw
  have hG : DifferentiableAt ℂ Complex.Gamma a := Complex.differentiableAt_Gamma a ha
  have hcpow : DifferentiableAt ℂ (fun w : ℂ ↦ z ^ w) a :=
    ((Complex.hasStrictDerivAt_const_cpow (Or.inl hz)).hasDerivAt).differentiableAt
  have hT : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.tricomiIncompleteGamma w z) a :=
    Complex.differentiable_tricomiIncompleteGamma_left z a
  exact (hG.fun_mul
    ((differentiableAt_const (1 : ℂ)).fun_sub (hcpow.fun_mul hT))).congr_of_eventuallyEq hev

private lemma tendsto_incompleteGamma_left_zero {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun a : ℂ ↦ incompleteGamma a z) (𝓝[≠] 0) (𝓝 (incompleteGamma 0 z)) := by
  rw [incompleteGamma_zero_left hz, Complex.expIntegralE1_eq_tsum]
  have hGamma_slope :
      Tendsto (fun a : ℂ ↦ (Complex.Gamma (a + 1) - 1) / a) (𝓝[≠] 0)
        (𝓝 (-(Real.eulerMascheroniConstant : ℂ))) := by
    have hd : HasDerivAt (fun a : ℂ ↦ Complex.Gamma (a + 1))
        (-(Real.eulerMascheroniConstant : ℂ)) 0 := by
      have hG1 :
          HasDerivAt Complex.Gamma (-(Real.eulerMascheroniConstant : ℂ)) ((0 : ℂ) + 1) := by
        simpa [zero_add] using Complex.hasDerivAt_Gamma_one
      have hcomp := (hG1.comp 0 ((hasDerivAt_id (0 : ℂ)).add_const 1)).congr_deriv (mul_one _)
      convert hcomp using 1; rfl
    have hsl := hasDerivAt_iff_tendsto_slope_zero.mp hd
    refine hsl.congr' (Eventually.of_forall fun a ↦ ?_)
    simp [zero_add, Complex.Gamma_one, smul_eq_mul, div_eq_inv_mul]
  have hcpow_slope :
      Tendsto (fun a : ℂ ↦ (z ^ a - 1) / a) (𝓝[≠] 0) (𝓝 (Complex.log z)) := by
    have hd : HasDerivAt (fun a : ℂ ↦ z ^ a) (Complex.log z) 0 := by
      have h0 := (Complex.hasStrictDerivAt_const_cpow (x := z) (y := 0) (Or.inl hz)).hasDerivAt
      simpa [Complex.cpow_zero] using h0
    have hsl := hasDerivAt_iff_tendsto_slope_zero.mp hd
    refine hsl.congr' (Eventually.of_forall fun a ↦ ?_)
    simp [zero_add, Complex.cpow_zero, smul_eq_mul, div_eq_inv_mul]
  have hcpow_tend : Tendsto (fun a : ℂ ↦ z ^ a) (𝓝[≠] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun a : ℂ ↦ z ^ a) 0 :=
      ((Complex.hasStrictDerivAt_const_cpow (x := z) (y := 0)
        (Or.inl hz)).hasDerivAt).continuousAt
    simpa [Complex.cpow_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  let F : ℕ → ℂ → ℂ := fun m a ↦
    (-z) ^ (m + 1) / (((m + 1).factorial : ℂ) * (a + ((m + 1 : ℕ) : ℂ)))
  have hF_cont : ∀ m : ℕ, ContinuousOn (F m) (Metric.ball (0 : ℂ) (1 / 2)) := by
    intro m
    refine ContinuousOn.div continuousOn_const ?_ fun a ha ↦ ?_
    · exact continuousOn_const.mul (continuousOn_id.add continuousOn_const)
    · have hfac : ((m + 1).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
      have ha_norm : ‖a‖ < 1 / 2 := by simpa using Metric.mem_ball.mp ha
      have hden_ne : a + ((m + 1 : ℕ) : ℂ) ≠ 0 := by
        intro heq
        have h1 : ((m + 1 : ℕ) : ℂ) = -a := by linear_combination heq
        have hnorm := congr_arg norm h1
        rw [norm_neg, Complex.norm_natCast] at hnorm
        have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        linarith only [ha_norm, hnorm, hm1]
      exact mul_ne_zero hfac hden_ne
  let u : ℕ → ℝ := fun m ↦ 2 * ‖z‖ ^ (m + 1) / ((m + 1).factorial : ℝ)
  have hu_sum : Summable u := by
    have hshift : Summable (fun m : ℕ ↦ ‖z‖ ^ (m + 1) / ((m + 1).factorial : ℝ)) :=
      (Real.summable_pow_div_factorial ‖z‖).comp_injective Nat.succ_injective
    simpa [u, mul_div_assoc] using hshift.mul_left 2
  have hF_bound : ∀ m a, a ∈ Metric.ball (0 : ℂ) (1 / 2) → ‖F m a‖ ≤ u m := by
    intro m a ha
    have ha_norm : ‖a‖ < 1 / 2 := by simpa using Metric.mem_ball.mp ha
    have hden : (1 / 2 : ℝ) ≤ ‖a + ((m + 1 : ℕ) : ℂ)‖ := by
      have h1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
      have htri : ‖((m + 1 : ℕ) : ℂ)‖ ≤ ‖a + ((m + 1 : ℕ) : ℂ)‖ + ‖a‖ := by
        calc
          ‖((m + 1 : ℕ) : ℂ)‖ = ‖(a + ((m + 1 : ℕ) : ℂ)) - a‖ := by ring_nf
          _ ≤ ‖a + ((m + 1 : ℕ) : ℂ)‖ + ‖a‖ := norm_sub_le _ _
      rw [Complex.norm_natCast] at htri
      linarith
    have hfac_pos : (0 : ℝ) < ((m + 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (m + 1))
    dsimp only [F, u]
    rw [norm_div, norm_pow, norm_neg, norm_mul, Complex.norm_natCast, div_eq_mul_inv,
      mul_comm 2 (‖z‖ ^ (m + 1)), mul_div_assoc, mul_inv_rev, mul_comm (‖a + _‖⁻¹)]
    calc
      ‖z‖ ^ (m + 1) * (((m + 1).factorial : ℝ)⁻¹ * ‖a + ((m + 1 : ℕ) : ℂ)‖⁻¹)
        ≤ ‖z‖ ^ (m + 1) * (((m + 1).factorial : ℝ)⁻¹ * 2) := by
          gcongr
          rw [inv_le_iff_one_le_mul₀ (by linarith)]
          linarith
      _ = ‖z‖ ^ (m + 1) * (2 / ((m + 1).factorial : ℝ)) := by ring
  have hg_cont : ContinuousOn (fun a : ℂ ↦ ∑' m : ℕ, F m a) (Metric.ball (0 : ℂ) (1 / 2)) :=
    continuousOn_tsum hF_cont hu_sum hF_bound
  have hg_tend :
      Tendsto (fun a : ℂ ↦ ∑' m : ℕ, F m a) (𝓝[≠] 0) (𝓝 (∑' m : ℕ, F m 0)) := by
    have hca : ContinuousAt (fun a : ℂ ↦ ∑' m : ℕ, F m a) 0 :=
      hg_cont.continuousAt (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
    exact hca.tendsto.mono_left nhdsWithin_le_nhds
  have hsum_lim :
      Tendsto
        (fun a : ℂ ↦ (Complex.Gamma (a + 1) - 1) / a - (z ^ a - 1) / a -
          z ^ a * ∑' m : ℕ, F m a)
        (𝓝[≠] 0)
        (𝓝 (-(Real.eulerMascheroniConstant : ℂ) - Complex.log z - 1 * ∑' m : ℕ, F m 0)) :=
    (hGamma_slope.sub hcpow_slope).sub (hcpow_tend.mul hg_tend)
  have hlim_eq :
      -(Real.eulerMascheroniConstant : ℂ) - Complex.log z - 1 * ∑' m : ℕ, F m 0 =
        -(Real.eulerMascheroniConstant : ℂ) - Complex.log z +
          ∑' n : ℕ, (-1 : ℂ) ^ n * z ^ (n + 1) /
            (((n + 1 : ℕ) : ℂ) * ((n + 1).factorial : ℂ)) := by
    rw [one_mul, sub_eq_add_neg, ← tsum_neg]
    congr 1
    refine tsum_congr fun n ↦ ?_
    dsimp only [F]
    rw [zero_add, neg_pow, pow_succ, show (-1 : ℂ) ^ n * (-1 : ℂ) = -((-1 : ℂ) ^ n) by ring]
    ring
  rw [← hlim_eq]
  refine hsum_lim.congr' ?_
  have hmem : (Metric.ball (0 : ℂ) (1 / 2) ∩ {0}ᶜ) ∈ 𝓝[≠] (0 : ℂ) :=
    inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)))
      self_mem_nhdsWithin
  filter_upwards [hmem] with a ha
  have ha0 : a ≠ 0 := by simpa using ha.2
  have ha_ball : ‖a‖ < 1 / 2 := by simpa using Metric.mem_ball.mp ha.1
  have ha_ne : ∀ n : ℕ, a ≠ -(n : ℂ) := by
    intro n hn
    cases n with
    | zero => exact ha0 (by simpa using hn)
    | succ k =>
      have hnorm := congr_arg norm hn
      rw [norm_neg, Complex.norm_natCast] at hnorm
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      linarith only [ha_ball, hnorm, hk1]
  have hG_ne : Complex.Gamma a ≠ 0 := Complex.Gamma_ne_zero ha_ne
  have hT := Complex.hasSum_tricomiIncompleteGamma_of_ne_neg_natCast ha_ne z
  have hT_mul := hT.mul_left (Complex.Gamma a)
  have hsum_full :
      HasSum (fun k : ℕ ↦ (-z) ^ k / ((k.factorial : ℂ) * (a + (k : ℂ))))
        (Complex.Gamma a * Complex.tricomiIncompleteGamma a z) := by
    refine hT_mul.congr_fun fun k ↦ ?_
    rw [← mul_assoc, mul_inv_cancel₀ hG_ne, one_mul]
  have hsplit := hsum_full.summable.tsum_eq_zero_add
  rw [hsum_full.tsum_eq] at hsplit
  have hterm0 : (-z) ^ 0 / (((0 : ℕ).factorial : ℂ) * (a + ((0 : ℕ) : ℂ))) = a⁻¹ := by
    simp
  rw [hterm0] at hsplit
  have htail_eq :
      (∑' k : ℕ, (-z) ^ (k + 1) / (((k + 1).factorial : ℂ) * (a + ((k + 1 : ℕ) : ℂ)))) =
        ∑' m : ℕ, F m a := rfl
  rw [htail_eq] at hsplit
  rw [incompleteGamma_of_ne_neg_nat hz ha_ne, mul_sub, mul_one,
    show Complex.Gamma a * (z ^ a * Complex.tricomiIncompleteGamma a z) =
      z ^ a * (Complex.Gamma a * Complex.tricomiIncompleteGamma a z) by ring,
    hsplit, Complex.Gamma_add_one a ha0]
  field_simp [ha0]
  ring

private lemma differentiableAt_incompleteGamma_left_neg_nat (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ (fun a : ℂ ↦ incompleteGamma a z) (-(n : ℂ)) := by
  induction n with
  | zero =>
    have hcont : ContinuousAt (fun a : ℂ ↦ incompleteGamma a z) 0 :=
      continuousWithinAt_compl_self.mp (tendsto_incompleteGamma_left_zero hz)
    have hdiff : DifferentiableOn ℂ (fun a : ℂ ↦ incompleteGamma a z)
        (Metric.ball (0 : ℂ) 1 \ {0}) := by
      intro a ha
      have ha0 : a ≠ 0 := by simpa using ha.2
      have ha_ball : ‖a‖ < 1 := by simpa using Metric.mem_ball.mp ha.1
      have ha_ne : ∀ m : ℕ, a ≠ -(m : ℂ) := fun m hm ↦ by
        cases m with
        | zero => exact ha0 (by simpa using hm)
        | succ k =>
          have hnorm := congr_arg norm hm
          rw [norm_neg, Complex.norm_natCast] at hnorm
          have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          linarith only [ha_ball, hnorm, hk1]
      exact (differentiableAt_incompleteGamma_left_of_ne_neg_nat hz ha_ne).differentiableWithinAt
    have hd_ball := (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)).mp ⟨hdiff, hcont⟩
    simpa using hd_ball.differentiableAt (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)
  | succ k ih =>
    have hk1 : -((k + 1 : ℕ) : ℂ) ≠ 0 :=
      neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
    have hsucc : -((k + 1 : ℕ) : ℂ) + 1 = -(k : ℂ) := by push_cast; ring
    have hev : (fun a : ℂ ↦ incompleteGamma a z) =ᶠ[𝓝 (-((k + 1 : ℕ) : ℂ))]
        fun a : ℂ ↦ (incompleteGamma (a + 1) z - z ^ a * Complex.exp (-z)) / a := by
      filter_upwards [isOpen_ne.mem_nhds hk1] with a (ha0 : a ≠ 0)
      have hrec := incompleteGamma_add_one a hz
      rw [hrec, add_sub_cancel_right, mul_div_cancel_left₀ _ ha0]
    have hshift : DifferentiableAt ℂ (fun a : ℂ ↦ incompleteGamma (a + 1) z)
        (-((k + 1 : ℕ) : ℂ)) := by
      have hid : DifferentiableAt ℂ (fun a : ℂ ↦ a + 1) (-((k + 1 : ℕ) : ℂ)) :=
        differentiableAt_id.add_const 1
      have hih : DifferentiableAt ℂ (fun a : ℂ ↦ incompleteGamma a z)
          (-((k + 1 : ℕ) : ℂ) + 1) := by
        simpa [hsucc] using ih
      exact hih.comp (-((k + 1 : ℕ) : ℂ)) hid
    have hcpow : DifferentiableAt ℂ (fun a : ℂ ↦ z ^ a * Complex.exp (-z))
        (-((k + 1 : ℕ) : ℂ)) :=
      (((Complex.hasStrictDerivAt_const_cpow
        (Or.inl hz)).hasDerivAt).differentiableAt).mul_const _
    exact ((hshift.fun_sub hcpow).fun_div differentiableAt_id hk1).congr_of_eventuallyEq hev

/-- For every fixed `z ≠ 0`, `a ↦ incompleteGamma a z` is entire on `ℂ`. -/
theorem differentiable_incompleteGamma_left {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ (fun a : ℂ ↦ incompleteGamma a z) := by
  intro a
  by_cases ha : ∃ n : ℕ, a = -(n : ℂ)
  · rcases ha with ⟨n, rfl⟩
    exact differentiableAt_incompleteGamma_left_neg_nat n hz
  · exact differentiableAt_incompleteGamma_left_of_ne_neg_nat hz (fun n hn ↦ ha ⟨n, hn⟩)

/-- For every fixed `z ≠ 0`, `a ↦ incompleteGamma a z` is complex analytic on all of `ℂ`. -/
theorem analyticOnNhd_incompleteGamma_left {z : ℂ} (hz : z ≠ 0) :
    AnalyticOnNhd ℂ (fun a : ℂ ↦ incompleteGamma a z) Set.univ :=
  (differentiable_incompleteGamma_left hz).differentiableOn.analyticOnNhd isOpen_univ

/-! ### Universal-Cover Monodromy on the Logarithmic Cover (DLMF 8.2.9--8.2.10) -/

/-- Universal-cover lower incomplete Gamma function on `ℂ` via $z = e^w$:
$\gamma_{\log}(a, w) = \Gamma(a)\, e^{a w}\, \gamma^*(a, e^w)$. -/
noncomputable def lowerIncompleteGammaLog (a w : ℂ) : ℂ :=
  Complex.Gamma a * Complex.exp (a * w) * Complex.tricomiIncompleteGamma a (Complex.exp w)

/-- Definitional unfolding lemma for `Complex.lowerIncompleteGammaLog`. -/
theorem lowerIncompleteGammaLog_def (a w : ℂ) :
    lowerIncompleteGammaLog a w =
      Complex.Gamma a * Complex.exp (a * w) *
        Complex.tricomiIncompleteGamma a (Complex.exp w) := by
  rfl

/-- Universal-cover upper incomplete Gamma function on `ℂ` via $z = e^w$:
$\Gamma_{\log}(a, w) = \Gamma(a)\bigl(1 - e^{a w}\, \gamma^*(a, e^w)\bigr)$. -/
noncomputable def incompleteGammaLog (a w : ℂ) : ℂ :=
  Complex.Gamma a * (1 - Complex.exp (a * w) * Complex.tricomiIncompleteGamma a (Complex.exp w))

/-- Definitional unfolding lemma for `Complex.incompleteGammaLog`. -/
theorem incompleteGammaLog_def (a w : ℂ) :
    incompleteGammaLog a w =
      Complex.Gamma a *
        (1 - Complex.exp (a * w) * Complex.tricomiIncompleteGamma a (Complex.exp w)) := by
  rfl

/-- Monodromy of `lowerIncompleteGammaLog` under sheet shifts $w \mapsto w + 2\pi i m$
($m \in \mathbb{Z}$, DLMF 8.2.9):
$\gamma_{\log}(a, w + 2\pi i m) = e^{2\pi i m a} \gamma_{\log}(a, w)$. -/
theorem lowerIncompleteGammaLog_add_two_pi_I_mul (a w : ℂ) (m : ℤ) :
    lowerIncompleteGammaLog a (w + 2 * Real.pi * I * (m : ℂ)) =
      Complex.exp (2 * Real.pi * I * (m : ℂ) * a) * lowerIncompleteGammaLog a w := by
  have hexp_per : Complex.exp (w + 2 * Real.pi * I * (m : ℂ)) = Complex.exp w := by
    rw [Complex.exp_add,
      show (2 : ℂ) * Real.pi * I * (m : ℂ) = (m : ℂ) * (2 * Real.pi * I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [lowerIncompleteGammaLog_def, lowerIncompleteGammaLog_def, hexp_per, mul_add,
    Complex.exp_add]
  have hcomm : Complex.exp (a * (2 * Real.pi * I * (m : ℂ))) =
      Complex.exp (2 * Real.pi * I * (m : ℂ) * a) := by
    congr 1; ring
  rw [hcomm]
  ring

/-- Monodromy of `incompleteGammaLog` under sheet shifts $w \mapsto w + 2\pi i m$
($m \in \mathbb{Z}$, DLMF 8.2.10):
$\Gamma_{\log}(a, w + 2\pi i m) = e^{2\pi i m a} \Gamma_{\log}(a, w) +
(1 - e^{2\pi i m a})\Gamma(a)$. -/
theorem incompleteGammaLog_add_two_pi_I_mul (a w : ℂ) (m : ℤ) :
    incompleteGammaLog a (w + 2 * Real.pi * I * (m : ℂ)) =
      Complex.exp (2 * Real.pi * I * (m : ℂ) * a) * incompleteGammaLog a w +
        (1 - Complex.exp (2 * Real.pi * I * (m : ℂ) * a)) * Complex.Gamma a := by
  have hrel : ∀ u : ℂ, incompleteGammaLog a u = Complex.Gamma a - lowerIncompleteGammaLog a u :=
    fun u ↦ by rw [incompleteGammaLog_def, lowerIncompleteGammaLog_def]; ring
  rw [hrel, hrel, lowerIncompleteGammaLog_add_two_pi_I_mul]
  ring

/-- Compatibility of `incompleteGammaLog` with `incompleteGamma` along the principal logarithm
`Complex.log z` for `z ≠ 0` and `a ∉ -ℕ`. -/
theorem incompleteGammaLog_log_eq {a z : ℂ} (hz : z ≠ 0) (ha : ∀ n : ℕ, a ≠ -(n : ℂ)) :
    incompleteGammaLog a (Complex.log z) = incompleteGamma a z := by
  rw [incompleteGammaLog_def, Complex.exp_log hz, mul_comm a (Complex.log z),
    ← Complex.cpow_def_of_ne_zero hz, incompleteGamma_of_ne_neg_nat hz ha]

/-! ### Concrete Evaluation and Monodromy Witnesses -/

/-- Concrete evaluation witness: `incompleteGamma 1 1 = Complex.exp (-1)`. -/
theorem incompleteGamma_one_one : incompleteGamma 1 1 = Complex.exp (-1) :=
  incompleteGamma_one_left 1

/-- Concrete non-real argument witness:
`incompleteGamma 0 Complex.I = Complex.expIntegralE1 Complex.I`. -/
theorem incompleteGamma_zero_I :
    incompleteGamma 0 Complex.I = Complex.expIntegralE1 Complex.I :=
  incompleteGamma_zero_left Complex.I_ne_zero

/-- Concrete negative-integer-order witness:
`incompleteGamma (-1) 1 = Complex.exp (-1) - Complex.expIntegralE1 1`. -/
theorem incompleteGamma_neg_one_one :
    incompleteGamma (-1) 1 = Complex.exp (-1) - Complex.expIntegralE1 1 := by
  simpa [Finset.sum_range_one] using incompleteGamma_neg_nat 1 (z := (1 : ℂ)) one_ne_zero

/-- Concrete Erlang evaluation witness: `incompleteGamma 2 1 = 2 * Complex.exp (-1)`. -/
theorem incompleteGamma_two_one : incompleteGamma 2 1 = 2 * Complex.exp (-1) := by
  have h := incompleteGamma_nat_add_one 1 (1 : ℂ)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  simpa [mul_comm] using h

/-- Concrete square-root monodromy witness at order `a = 1 / 2`: a single $2\pi i$ sheet shift
negates `lowerIncompleteGammaLog (1 / 2)`. -/
theorem lowerIncompleteGammaLog_add_two_pi_I_half_witness (w : ℂ) :
    lowerIncompleteGammaLog (1 / 2) (w + 2 * Real.pi * I) =
      -lowerIncompleteGammaLog (1 / 2) w := by
  have h := lowerIncompleteGammaLog_add_two_pi_I_mul (1 / 2) w 1
  have hexp : Complex.exp (2 * Real.pi * I * ((1 : ℤ) : ℂ) * (1 / 2 : ℂ)) = -1 := by
    have harg : (2 * Real.pi * I * ((1 : ℤ) : ℂ) * (1 / 2 : ℂ)) = Real.pi * I := by
      push_cast; ring
    rw [harg, Complex.exp_pi_mul_I]
  have hw1 : w + 2 * Real.pi * I * ((1 : ℤ) : ℂ) = w + 2 * Real.pi * I := by
    push_cast; ring
  rw [hw1, hexp, neg_one_mul] at h
  exact h

end Complex
