module

public import PaperLib.NumberTheory.Harmonic.Defs
public import PaperLib.NumberTheory.Bernoulli.Hyperharmonic.Basic
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

/-!
# Analytic Harmonic Function, Oriented Odd Harmonic Sums, and Complex Hyperharmonic Continuation

This module develops Euler's analytic harmonic function $H_z = \psi(z + 1) + \gamma$ on $\mathbb{C}$
and $\mathbb{R}$, Karr's oriented integer odd harmonic numbers $O_n$ ($n \in \mathbb{Z}$) together
with all seven half-integer shift identities for $H_{n \pm 1/2}$, and the entire complex-order
analytic continuation $H_{n,p}$ ($n \in \mathbb{Z}$, $p \in \mathbb{C}$) of the Conway–Guy
hyperharmonic numbers, including its pole-free rising-factorial derivative representation on all of
$\mathbb{C}$, Conway–Guy digamma representation on $\mathbb{C} \setminus \mathbb{Z}_{\le 0}$,
universal complex-order step recurrence, telescoping and weighted summation formulas, closed-form
evaluations at half-integer orders $p + 1/2$, and benchmark evaluations including negative integer
orders.

## Main definitions

* `PaperLib.Real.analyticHarmonic`, `PaperLib.Complex.analyticHarmonic`: Euler's analytic harmonic
  function $H_z = \psi(z + 1) + \gamma$ on $\mathbb{R}$ and $\mathbb{C}$.
* `PaperLib.Harmonic.oddHarmonicInt`: Karr's oriented integer odd harmonic numbers $O_n$ for
  $n \in \mathbb{Z}$.
* `PaperLib.Complex.hyperharmonic`: entire complex-order analytic continuation $H_{n,p}$ of the
  Conway–Guy hyperharmonic numbers.

## Main results

* `PaperLib.Complex.analyticHarmonic_def`, `PaperLib.Real.analyticHarmonic_def`,
  `PaperLib.Complex.analyticHarmonic_ofReal`, `PaperLib.Complex.analyticHarmonic_natCast`,
  `PaperLib.Real.analyticHarmonic_natCast`, `PaperLib.Complex.analyticHarmonic_zero`,
  `PaperLib.Real.analyticHarmonic_zero`,
  `PaperLib.Complex.analyticHarmonic_sub_analyticHarmonic_sub_one`,
  `PaperLib.Real.analyticHarmonic_sub_analyticHarmonic_sub_one`,
  `PaperLib.Complex.analyticHarmonic_add_one`, `PaperLib.Real.analyticHarmonic_add_one`,
  `PaperLib.Complex.analyticHarmonic_add_nat`, `PaperLib.Real.analyticHarmonic_add_nat`,
  `PaperLib.Complex.analyticHarmonic_neg_half`, `PaperLib.Real.analyticHarmonic_neg_half`,
  `PaperLib.Complex.analyticHarmonic_half`, `PaperLib.Real.analyticHarmonic_half`,
  `PaperLib.Complex.analyticHarmonic_neg_three_halves`,
  `PaperLib.Real.analyticHarmonic_neg_three_halves`: integer specializations, step/iterated
  recurrences, and exact evaluations at $-1/2$, $1/2$, and $-3/2$.
* `PaperLib.Harmonic.oddHarmonicInt_def`, `PaperLib.Harmonic.oddHarmonicInt_zero`,
  `PaperLib.Harmonic.oddHarmonicInt_one`, `PaperLib.Harmonic.oddHarmonicInt_natCast`,
  `PaperLib.Harmonic.oddHarmonicInt_add_one`, `PaperLib.Harmonic.oddHarmonicInt_neg`,
  `PaperLib.Harmonic.oddHarmonicInt_eq_oddHarmonic_natAbs`: universal step recurrence and even
  reflection for oriented odd harmonic numbers.
* `PaperLib.Real.analyticHarmonic_intCast_sub_half_sub_neg_half`,
  `PaperLib.Real.analyticHarmonic_intCast_sub_half_sub_half`,
  `PaperLib.Real.analyticHarmonic_intCast_add_half_sub_neg_half`,
  `PaperLib.Real.analyticHarmonic_intCast_add_half_sub_half`,
  `PaperLib.Real.analyticHarmonic_intCast_add_half_sub_sub_half`,
  `PaperLib.Real.analyticHarmonic_intCast_sub_half_sub_neg_three_halves`,
  `PaperLib.Real.analyticHarmonic_intCast_add_half_sub_neg_three_halves` (and matching
  `PaperLib.Complex.*` identities): all seven half-integer shift identities across
  $n \in \mathbb{Z}$.
* `PaperLib.Complex.hyperharmonic_def`, `PaperLib.Complex.hyperharmonic_of_nonpos`,
  `PaperLib.Complex.hyperharmonic_zero_left`, `PaperLib.Complex.hyperharmonic_neg_one_left`,
  `PaperLib.Complex.hyperharmonic_natCast_eq_sum_prod_erase`,
  `PaperLib.Complex.hyperharmonic_natCast_zero`, `PaperLib.Complex.hyperharmonic_one_left`,
  `PaperLib.Complex.hyperharmonic_natCast_eq_choose_mul_sub`,
  `PaperLib.Complex.hyperharmonic_natCast_natCast`: boundary specializations, Conway–Guy digamma
  representation on $\mathbb{C} \setminus \mathbb{Z}_{\le 0}$, and agreement with discrete
  Conway–Guy hyperharmonic numbers.
* `PaperLib.Complex.deriv_prod_range_add_natCast`,
  `PaperLib.Complex.hyperharmonic_natCast_eq_inv_factorial_mul_deriv_prod`,
  `PaperLib.Complex.differentiable_hyperharmonic`, `PaperLib.Complex.hyperharmonic_sub_pred`,
  `PaperLib.Complex.sum_Icc_hyperharmonic`, `PaperLib.Complex.sum_Icc_mul_hyperharmonic`: Leibniz
  derivative of the rising factorial, entire rising-factorial derivative formula, universal step
  recurrence, telescoping sum, and weighted sum on all of $\mathbb{C}$.
* `PaperLib.Complex.hyperharmonic_add_half`: closed-form half-integer evaluation $H_{r,p+1/2}$.
* `PaperLib.Complex.hyperharmonic_two_three_halves`, `PaperLib.Complex.hyperharmonic_two_neg_one`:
  half-integer and negative-integer benchmark evaluations.

## References

* J. H. Conway and R. K. Guy, *The Book of Numbers*, Springer, New York, 1996,
  `doi:10.1007/978-1-4612-4072-3`.
* G. E. Andrews, R. Askey, and R. Roy, *Special Functions*, Cambridge University Press, 1999,
  `doi:10.1017/cbo9781107325937`.
* I. Mező, *Analytic extension of hyperharmonic numbers*, Online Journal of Analytic Combinatorics
  (2009), `doi:10.61091/ojac-401`.
* A. Dil and I. Mező, *A symmetric algorithm for hyperharmonic and Fibonacci numbers*, Applied
  Mathematics and Computation (2008), `doi:10.1016/j.amc.2008.10.013`.
* M. Z. Spivey, *Combinatorial sums and finite differences*, Discrete Mathematics (2007),
  `doi:10.1016/j.disc.2007.03.052`.
* A. Dil and K. N. Boyadzhiev, *Euler sums of hyperharmonic numbers*, Journal of Number Theory
  (2014), `doi:10.1016/j.jnt.2014.07.018`.
-/

public section

open Finset

/-! ### Euler's analytic harmonic function on `ℂ` and `ℝ` -/

namespace PaperLib.Real

/-- Euler's analytic harmonic function $H_x = \psi(x + 1) + \gamma$ on $\mathbb{R}$. -/
noncomputable def analyticHarmonic (x : ℝ) : ℝ :=
  _root_.Real.digamma (x + 1) + _root_.Real.eulerMascheroniConstant

/-- Definitional unfolding of `PaperLib.Real.analyticHarmonic`. -/
theorem analyticHarmonic_def (x : ℝ) :
    analyticHarmonic x = _root_.Real.digamma (x + 1) + _root_.Real.eulerMascheroniConstant := by
  rfl

end PaperLib.Real

namespace PaperLib.Complex

open _root_.Complex

/-- Euler's analytic harmonic function $H_z = \psi(z + 1) + \gamma$ on $\mathbb{C}$. -/
noncomputable def analyticHarmonic (z : ℂ) : ℂ :=
  _root_.Complex.digamma (z + 1) + _root_.Real.eulerMascheroniConstant

/-- Definitional unfolding of `PaperLib.Complex.analyticHarmonic`. -/
theorem analyticHarmonic_def (z : ℂ) :
    analyticHarmonic z = _root_.Complex.digamma (z + 1) + _root_.Real.eulerMascheroniConstant := by
  rfl

/-- Compatibility of `PaperLib.Complex.analyticHarmonic` with `PaperLib.Real.analyticHarmonic`
along $\mathbb{R} \hookrightarrow \mathbb{C}$. -/
@[simp]
theorem analyticHarmonic_ofReal (x : ℝ) :
    analyticHarmonic (x : ℂ) = (PaperLib.Real.analyticHarmonic x : ℂ) := by
  rw [analyticHarmonic_def, PaperLib.Real.analyticHarmonic_def, ← ofReal_one, ← ofReal_add,
    digamma_ofReal, ofReal_add]

/-- Specialization of `PaperLib.Complex.analyticHarmonic` at natural numbers:
$H_n = \sum_{k=1}^n k^{-1}$. -/
@[simp, grind =]
theorem analyticHarmonic_natCast (n : ℕ) :
    analyticHarmonic (n : ℂ) = (harmonic n : ℂ) := by
  rw [analyticHarmonic_def, digamma_nat_add_one, sub_add_cancel]

/-- Zero evaluation $H_0 = 0$ on $\mathbb{C}$. -/
@[simp]
theorem analyticHarmonic_zero : analyticHarmonic 0 = 0 := by
  simpa using analyticHarmonic_natCast 0

/-- Step recurrence $H_z - H_{z-1} = z^{-1}$ for every
$z \in \mathbb{C} \setminus \mathbb{Z}_{\le 0}$. -/
theorem analyticHarmonic_sub_analyticHarmonic_sub_one {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    analyticHarmonic z - analyticHarmonic (z - 1) = z⁻¹ := by
  rw [analyticHarmonic_def, analyticHarmonic_def, sub_add_cancel, digamma_apply_add_one z hz]
  ring

/-- Forward step recurrence $H_{z+1} = H_z + (z + 1)^{-1}$ when
$z + 1 \notin \mathbb{Z}_{\le 0}$. -/
theorem analyticHarmonic_add_one {z : ℂ} (hz : ∀ m : ℕ, z + 1 ≠ -(m : ℂ)) :
    analyticHarmonic (z + 1) = analyticHarmonic z + (z + 1)⁻¹ := by
  have h := analyticHarmonic_sub_analyticHarmonic_sub_one hz
  rw [add_sub_cancel_right] at h
  linear_combination h

/-- Iterated shift identity $H_{z+n} = H_z + \sum_{k=0}^{n-1} (z + 1 + k)^{-1}$ when
$z + 1 \notin \mathbb{Z}_{\le 0}$. -/
theorem analyticHarmonic_add_nat {z : ℂ} (hz : ∀ m : ℕ, z + 1 ≠ -(m : ℂ)) (n : ℕ) :
    analyticHarmonic (z + n) = analyticHarmonic z + ∑ k ∈ Finset.range n, (z + 1 + k)⁻¹ := by
  rw [analyticHarmonic_def, analyticHarmonic_def,
    show z + (n : ℂ) + 1 = (z + 1) + (n : ℂ) by ring, digamma_apply_add_nat hz n]
  ring

/-- Exact evaluation $H_{-1/2} = -2 \log 2$ in $\mathbb{C}$. -/
theorem analyticHarmonic_neg_half : analyticHarmonic (-1 / 2) = -2 * _root_.Complex.log 2 := by
  rw [analyticHarmonic_def, show (-1 / 2 : ℂ) + 1 = 1 / 2 by ring, digamma_one_half]
  ring

private lemma half_ne_neg_nat : ∀ m : ℕ, (1 / 2 : ℂ) ≠ -(m : ℂ) := by
  intro m hm
  have hre := congrArg _root_.Complex.re hm
  simp at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma neg_half_ne_neg_nat : ∀ m : ℕ, (-1 / 2 : ℂ) ≠ -(m : ℂ) := by
  intro m hm
  have h2 : ((-1 : ℤ) : ℂ) = ((-2 * (m : ℤ) : ℤ) : ℂ) := by
    push_cast
    linear_combination (2 : ℂ) * hm
  have hint : (-1 : ℤ) = -2 * (m : ℤ) := Int.cast_injective h2
  omega

/-- Exact evaluation $H_{1/2} = 2 - 2 \log 2$ in $\mathbb{C}$. -/
theorem analyticHarmonic_half : analyticHarmonic (1 / 2) = 2 - 2 * _root_.Complex.log 2 := by
  have h := analyticHarmonic_sub_analyticHarmonic_sub_one half_ne_neg_nat
  rw [show (1 / 2 : ℂ) - 1 = -1 / 2 by ring, analyticHarmonic_neg_half] at h
  have hinv : ((1 / 2 : ℂ))⁻¹ = 2 := by norm_num
  rw [hinv] at h
  linear_combination h

/-- Exact evaluation $H_{-3/2} = 2 - 2 \log 2$ in $\mathbb{C}$. -/
theorem analyticHarmonic_neg_three_halves :
    analyticHarmonic (-3 / 2) = 2 - 2 * _root_.Complex.log 2 := by
  have h := analyticHarmonic_sub_analyticHarmonic_sub_one neg_half_ne_neg_nat
  rw [show (-1 / 2 : ℂ) - 1 = -3 / 2 by ring, analyticHarmonic_neg_half] at h
  have hinv : ((-1 / 2 : ℂ))⁻¹ = -2 := by norm_num
  rw [hinv] at h
  linear_combination -h

end PaperLib.Complex

namespace PaperLib.Real

/-- Specialization of `PaperLib.Real.analyticHarmonic` at natural numbers:
$H_n = \sum_{k=1}^n k^{-1}$. -/
@[simp, grind =]
theorem analyticHarmonic_natCast (n : ℕ) :
    analyticHarmonic (n : ℝ) = (harmonic n : ℝ) := by
  apply _root_.Complex.ofReal_injective
  rw [← PaperLib.Complex.analyticHarmonic_ofReal, _root_.Complex.ofReal_natCast,
    PaperLib.Complex.analyticHarmonic_natCast, _root_.Complex.ofReal_ratCast]

/-- Zero evaluation $H_0 = 0$ on $\mathbb{R}$. -/
@[simp]
theorem analyticHarmonic_zero : analyticHarmonic 0 = 0 := by
  simpa using analyticHarmonic_natCast 0

private lemma ofReal_ne_neg_nat_local {x : ℝ} (hx : ∀ m : ℕ, x ≠ -(m : ℝ)) :
    ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := by
  intro m hm
  exact hx m (by exact_mod_cast hm)

/-- Step recurrence $H_x - H_{x-1} = x^{-1}$ for every
$x \in \mathbb{R} \setminus \mathbb{Z}_{\le 0}$. -/
theorem analyticHarmonic_sub_analyticHarmonic_sub_one {x : ℝ} (hx : ∀ m : ℕ, x ≠ -(m : ℝ)) :
    analyticHarmonic x - analyticHarmonic (x - 1) = x⁻¹ := by
  apply _root_.Complex.ofReal_injective
  push_cast
  simpa [← PaperLib.Complex.analyticHarmonic_ofReal] using
    PaperLib.Complex.analyticHarmonic_sub_analyticHarmonic_sub_one (ofReal_ne_neg_nat_local hx)

/-- Forward step recurrence $H_{x+1} = H_x + (x + 1)^{-1}$ when
$x + 1 \notin \mathbb{Z}_{\le 0}$. -/
theorem analyticHarmonic_add_one {x : ℝ} (hx : ∀ m : ℕ, x + 1 ≠ -(m : ℝ)) :
    analyticHarmonic (x + 1) = analyticHarmonic x + (x + 1)⁻¹ := by
  have h := analyticHarmonic_sub_analyticHarmonic_sub_one hx
  rw [add_sub_cancel_right] at h
  linarith

/-- Iterated shift identity $H_{x+n} = H_x + \sum_{k=0}^{n-1} (x + 1 + k)^{-1}$ when
$x + 1 \notin \mathbb{Z}_{\le 0}$. -/
theorem analyticHarmonic_add_nat {x : ℝ} (hx : ∀ m : ℕ, x + 1 ≠ -(m : ℝ)) (n : ℕ) :
    analyticHarmonic (x + n) = analyticHarmonic x + ∑ k ∈ Finset.range n, (x + 1 + k)⁻¹ := by
  apply _root_.Complex.ofReal_injective
  push_cast
  have hcast : ∀ m : ℕ, (x : ℂ) + 1 ≠ -(m : ℂ) := by
    intro m hm
    exact hx m (by exact_mod_cast hm)
  simpa [← PaperLib.Complex.analyticHarmonic_ofReal] using
    PaperLib.Complex.analyticHarmonic_add_nat hcast n

/-- Exact evaluation $H_{-1/2} = -2 \log 2$ in $\mathbb{R}$. -/
theorem analyticHarmonic_neg_half : analyticHarmonic (-1 / 2) = -2 * _root_.Real.log 2 := by
  apply _root_.Complex.ofReal_injective
  rw [← PaperLib.Complex.analyticHarmonic_ofReal]
  push_cast
  rw [_root_.Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2), _root_.Complex.ofReal_ofNat]
  simpa using PaperLib.Complex.analyticHarmonic_neg_half

/-- Exact evaluation $H_{1/2} = 2 - 2 \log 2$ in $\mathbb{R}$. -/
theorem analyticHarmonic_half : analyticHarmonic (1 / 2) = 2 - 2 * _root_.Real.log 2 := by
  apply _root_.Complex.ofReal_injective
  rw [← PaperLib.Complex.analyticHarmonic_ofReal]
  push_cast
  rw [_root_.Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2), _root_.Complex.ofReal_ofNat]
  simpa using PaperLib.Complex.analyticHarmonic_half

/-- Exact evaluation $H_{-3/2} = 2 - 2 \log 2$ in $\mathbb{R}$. -/
theorem analyticHarmonic_neg_three_halves :
    analyticHarmonic (-3 / 2) = 2 - 2 * _root_.Real.log 2 := by
  apply _root_.Complex.ofReal_injective
  rw [← PaperLib.Complex.analyticHarmonic_ofReal]
  push_cast
  rw [_root_.Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2), _root_.Complex.ofReal_ofNat]
  simpa using PaperLib.Complex.analyticHarmonic_neg_three_halves

end PaperLib.Real

/-! ### Oriented integer odd harmonic numbers -/

namespace PaperLib.Harmonic

open _root_.Harmonic

/-- Oriented integer odd harmonic numbers $O_n \in \mathbb{R}$ for $n \in \mathbb{Z}$, defined via
Karr's oriented finite sum: $\sum_{k=1}^n (2k - 1)^{-1}$ for $n \ge 0$ and
$-\sum_{k=n+1}^0 (2k - 1)^{-1}$ for $n < 0$. -/
noncomputable def oddHarmonicInt (n : ℤ) : ℝ :=
  if 0 ≤ n then ∑ k ∈ Finset.Icc (1 : ℤ) n, (2 * (k : ℝ) - 1)⁻¹
  else -∑ k ∈ Finset.Icc (n + 1) 0, (2 * (k : ℝ) - 1)⁻¹

/-- Definitional unfolding of `PaperLib.Harmonic.oddHarmonicInt`. -/
theorem oddHarmonicInt_def (n : ℤ) :
    oddHarmonicInt n =
      if 0 ≤ n then ∑ k ∈ Finset.Icc (1 : ℤ) n, (2 * (k : ℝ) - 1)⁻¹
      else -∑ k ∈ Finset.Icc (n + 1) 0, (2 * (k : ℝ) - 1)⁻¹ := by
  rfl

/-- Zero evaluation $O_0 = 0$. -/
@[simp, grind =]
theorem oddHarmonicInt_zero : oddHarmonicInt 0 = 0 := by
  simp [oddHarmonicInt_def]

/-- Evaluation $O_1 = 1$. -/
@[simp, grind =]
theorem oddHarmonicInt_one : oddHarmonicInt 1 = 1 := by
  simp [oddHarmonicInt_def]
  norm_num

/-- Universal step recurrence $O_{n+1} = O_n + (2n + 1)^{-1}$ for every $n \in \mathbb{Z}$. -/
theorem oddHarmonicInt_add_one (n : ℤ) :
    oddHarmonicInt (n + 1) = oddHarmonicInt n + (2 * (n : ℝ) + 1)⁻¹ := by
  by_cases hn0 : 0 ≤ n
  · have hn1 : 0 ≤ n + 1 := by omega
    simp only [oddHarmonicInt_def, hn1, hn0, ↓reduceIte]
    have hIcc : Finset.Icc (1 : ℤ) (n + 1) = insert (n + 1) (Finset.Icc (1 : ℤ) n) := by
      ext k
      simp only [mem_Icc, mem_insert]
      omega
    rw [hIcc, sum_insert (by simp)]
    have htop : (2 * ((n + 1 : ℤ) : ℝ) - 1) = 2 * (n : ℝ) + 1 := by push_cast; ring
    rw [htop, add_comm]
  · by_cases hn_neg1 : n = -1
    · subst hn_neg1
      simp [oddHarmonicInt_def]
      norm_num
    · have hn_not : ¬ (0 ≤ n + 1) := by omega
      simp only [oddHarmonicInt_def, hn_not, hn0, ↓reduceIte]
      have hIcc : Finset.Icc (n + 1) (0 : ℤ) = insert (n + 1) (Finset.Icc (n + 1 + 1) (0 : ℤ)) := by
        ext k
        simp only [mem_Icc, mem_insert]
        omega
      rw [hIcc, sum_insert (by simp)]
      have hbot : (2 * ((n + 1 : ℤ) : ℝ) - 1) = 2 * (n : ℝ) + 1 := by push_cast; ring
      rw [hbot]
      ring

/-- Compatibility with `Harmonic.oddHarmonic` on nonnegative integers: $O_n = h_{n,1}$ for all
$n \in \mathbb{N}$. -/
@[simp, grind =]
theorem oddHarmonicInt_natCast (n : ℕ) : oddHarmonicInt (n : ℤ) = oddHarmonic n 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, oddHarmonicInt_add_one, ih, oddHarmonic_succ, Int.cast_natCast,
      _root_.Real.rpow_neg_one]

/-- Even reflection symmetry $O_{-n} = O_n$ for every $n \in \mathbb{Z}$. -/
@[simp, grind =]
theorem oddHarmonicInt_neg (n : ℤ) : oddHarmonicInt (-n) = oddHarmonicInt n := by
  have hnat : ∀ m : ℕ, oddHarmonicInt (-(m : ℤ)) = oddHarmonicInt (m : ℤ) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have hstep := oddHarmonicInt_add_one (-((k + 1 : ℕ) : ℤ))
      have harg : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by omega
      rw [harg, Int.cast_neg, Int.cast_natCast] at hstep
      have hden : (2 * -((k + 1 : ℕ) : ℝ) + 1)⁻¹ = -(2 * (k : ℝ) + 1)⁻¹ := by
        have h1 : 2 * -((k + 1 : ℕ) : ℝ) + 1 = -(2 * (k : ℝ) + 1) := by push_cast; ring
        rw [h1, inv_neg]
      rw [hden] at hstep
      have hstep_pos := oddHarmonicInt_add_one (k : ℤ)
      rw [Int.cast_natCast] at hstep_pos
      rw [Nat.cast_succ] at hstep ⊢
      linarith
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact hnat m
  · rw [neg_neg, (hnat m).symm]

/-- Absolute-value reduction $O_n = h_{\lvert n \rvert, 1}$ for every $n \in \mathbb{Z}$. -/
theorem oddHarmonicInt_eq_oddHarmonic_natAbs (n : ℤ) :
    oddHarmonicInt n = oddHarmonic n.natAbs 1 := by
  rcases Int.natAbs_eq n with h | h
  · conv_lhs => rw [h]
    exact oddHarmonicInt_natCast n.natAbs
  · conv_lhs => rw [h]
    rw [oddHarmonicInt_neg, oddHarmonicInt_natCast]

end PaperLib.Harmonic

/-! ### Seven half-integer shift identities for `analyticHarmonic` -/

namespace PaperLib.Real

private lemma intCast_add_half_ne_neg_nat (n : ℤ) :
    ∀ m : ℕ, (n : ℝ) + 1 / 2 ≠ -(m : ℝ) := by
  intro m hm
  have h2 : (2 : ℝ) * ((n : ℝ) + 1 / 2) = 2 * -(m : ℝ) := congrArg (2 * ·) hm
  have hint : 2 * n + 1 = -2 * (m : ℤ) := by
    have h2' : 2 * (n : ℝ) + 1 = -2 * (m : ℝ) := by linarith [h2]
    exact_mod_cast h2'
  omega

/-- Half-integer step identity (5) on $\mathbb{R}$:
$H_{n + 1/2} - H_{n - 1/2} = \frac{2}{2n + 1}$ for every $n \in \mathbb{Z}$. -/
theorem analyticHarmonic_intCast_add_half_sub_sub_half (n : ℤ) :
    analyticHarmonic ((n : ℝ) + 1 / 2) - analyticHarmonic ((n : ℝ) - 1 / 2) =
      2 / (2 * (n : ℝ) + 1) := by
  have h := analyticHarmonic_sub_analyticHarmonic_sub_one (intCast_add_half_ne_neg_nat n)
  rw [show (n : ℝ) + 1 / 2 - 1 = (n : ℝ) - 1 / 2 by ring] at h
  rw [h]
  have hne : 2 * (n : ℝ) + 1 ≠ 0 := by
    intro h0
    have hint : 2 * n + 1 = 0 := by exact_mod_cast h0
    omega
  field_simp [hne]

/-- Half-integer shift identity (1) on $\mathbb{R}$:
$H_{n - 1/2} - H_{-1/2} = 2 O_n$ for every $n \in \mathbb{Z}$. -/
theorem analyticHarmonic_intCast_sub_half_sub_neg_half (n : ℤ) :
    analyticHarmonic ((n : ℝ) - 1 / 2) - analyticHarmonic (-1 / 2) =
      2 * PaperLib.Harmonic.oddHarmonicInt n := by
  induction n using Int.induction_on with
  | zero =>
    rw [Int.cast_zero, show (0 : ℝ) - 1 / 2 = -1 / 2 by ring, sub_self,
      PaperLib.Harmonic.oddHarmonicInt_zero, mul_zero]
  | succ k ih =>
    set m : ℤ := (k : ℤ)
    have h5 := analyticHarmonic_intCast_add_half_sub_sub_half m
    have harg : ((m + 1 : ℤ) : ℝ) - 1 / 2 = (m : ℝ) + 1 / 2 := by push_cast; ring
    rw [harg, PaperLib.Harmonic.oddHarmonicInt_add_one]
    linarith [show 2 / (2 * (m : ℝ) + 1) = 2 * (2 * (m : ℝ) + 1)⁻¹ by ring]
  | pred k ih =>
    set m : ℤ := -(k : ℤ)
    have h5 := analyticHarmonic_intCast_add_half_sub_sub_half (m - 1)
    have harg1 : ((m - 1 : ℤ) : ℝ) + 1 / 2 = (m : ℝ) - 1 / 2 := by push_cast; ring
    rw [harg1] at h5
    have hodd := PaperLib.Harmonic.oddHarmonicInt_add_one (m - 1)
    rw [sub_add_cancel] at hodd
    have hinv : 2 / (2 * ((m - 1 : ℤ) : ℝ) + 1) = 2 * (2 * ((m - 1 : ℤ) : ℝ) + 1)⁻¹ := by ring
    linarith

/-- Half-integer shift identity (2) on $\mathbb{R}$:
$H_{n - 1/2} - H_{1/2} = 2(O_n - 1)$ for every $n \in \mathbb{Z}$. -/
theorem analyticHarmonic_intCast_sub_half_sub_half (n : ℤ) :
    analyticHarmonic ((n : ℝ) - 1 / 2) - analyticHarmonic (1 / 2) =
      2 * (PaperLib.Harmonic.oddHarmonicInt n - 1) := by
  have h1 := analyticHarmonic_intCast_sub_half_sub_neg_half n
  linarith [analyticHarmonic_neg_half, analyticHarmonic_half]

/-- Half-integer shift identity (3) on $\mathbb{R}$:
$H_{n + 1/2} - H_{-1/2} = 2 O_{n+1}$ for every $n \in \mathbb{Z}$. -/
theorem analyticHarmonic_intCast_add_half_sub_neg_half (n : ℤ) :
    analyticHarmonic ((n : ℝ) + 1 / 2) - analyticHarmonic (-1 / 2) =
      2 * PaperLib.Harmonic.oddHarmonicInt (n + 1) := by
  have h := analyticHarmonic_intCast_sub_half_sub_neg_half (n + 1)
  rwa [show ((n + 1 : ℤ) : ℝ) - 1 / 2 = (n : ℝ) + 1 / 2 by push_cast; ring] at h

/-- Half-integer shift identity (4) on $\mathbb{R}$:
$H_{n + 1/2} - H_{1/2} = 2(O_{n+1} - 1)$ for every $n \in \mathbb{Z}$. -/
theorem analyticHarmonic_intCast_add_half_sub_half (n : ℤ) :
    analyticHarmonic ((n : ℝ) + 1 / 2) - analyticHarmonic (1 / 2) =
      2 * (PaperLib.Harmonic.oddHarmonicInt (n + 1) - 1) := by
  have h := analyticHarmonic_intCast_sub_half_sub_half (n + 1)
  rwa [show ((n + 1 : ℤ) : ℝ) - 1 / 2 = (n : ℝ) + 1 / 2 by push_cast; ring] at h

/-- Half-integer shift identity (6) on $\mathbb{R}$:
$H_{n - 1/2} - H_{-3/2} = 2(O_n - 1)$ for every $n \in \mathbb{Z}$. -/
theorem analyticHarmonic_intCast_sub_half_sub_neg_three_halves (n : ℤ) :
    analyticHarmonic ((n : ℝ) - 1 / 2) - analyticHarmonic (-3 / 2) =
      2 * (PaperLib.Harmonic.oddHarmonicInt n - 1) := by
  have h1 := analyticHarmonic_intCast_sub_half_sub_neg_half n
  linarith [analyticHarmonic_neg_half, analyticHarmonic_neg_three_halves]

/-- Half-integer shift identity (7) on $\mathbb{R}$:
$H_{n + 1/2} - H_{-3/2} = 2(O_{n+1} - 1)$ for every $n \in \mathbb{Z}$. -/
theorem analyticHarmonic_intCast_add_half_sub_neg_three_halves (n : ℤ) :
    analyticHarmonic ((n : ℝ) + 1 / 2) - analyticHarmonic (-3 / 2) =
      2 * (PaperLib.Harmonic.oddHarmonicInt (n + 1) - 1) := by
  have h := analyticHarmonic_intCast_sub_half_sub_neg_three_halves (n + 1)
  rwa [show ((n + 1 : ℤ) : ℝ) - 1 / 2 = (n : ℝ) + 1 / 2 by push_cast; ring] at h

end PaperLib.Real

namespace PaperLib.Complex

open _root_.Complex

/-- Half-integer shift identity (1) on $\mathbb{C}$:
$H_{n - 1/2} - H_{-1/2} = 2 O_n$ for every $n \in \mathbb{Z}$. -/
theorem analyticHarmonic_intCast_sub_half_sub_neg_half (n : ℤ) :
    analyticHarmonic ((n : ℂ) - 1 / 2) - analyticHarmonic (-1 / 2) =
      2 * (PaperLib.Harmonic.oddHarmonicInt n : ℂ) := by
  have h := congrArg (_root_.Complex.ofReal)
    (PaperLib.Real.analyticHarmonic_intCast_sub_half_sub_neg_half n)
  push_cast [← analyticHarmonic_ofReal] at h
  simpa using h

/-- Half-integer shift identity (2) on $\mathbb{C}$:
$H_{n - 1/2} - H_{1/2} = 2(O_n - 1)$ for every $n \in \mathbb{Z}$. -/
theorem analyticHarmonic_intCast_sub_half_sub_half (n : ℤ) :
    analyticHarmonic ((n : ℂ) - 1 / 2) - analyticHarmonic (1 / 2) =
      2 * ((PaperLib.Harmonic.oddHarmonicInt n : ℂ) - 1) := by
  have h := congrArg (_root_.Complex.ofReal)
    (PaperLib.Real.analyticHarmonic_intCast_sub_half_sub_half n)
  push_cast [← analyticHarmonic_ofReal] at h
  simpa using h

/-- Half-integer shift identity (3) on $\mathbb{C}$:
$H_{n + 1/2} - H_{-1/2} = 2 O_{n+1}$ for every $n \in \mathbb{Z}$. -/
theorem analyticHarmonic_intCast_add_half_sub_neg_half (n : ℤ) :
    analyticHarmonic ((n : ℂ) + 1 / 2) - analyticHarmonic (-1 / 2) =
      2 * (PaperLib.Harmonic.oddHarmonicInt (n + 1) : ℂ) := by
  have h := congrArg (_root_.Complex.ofReal)
    (PaperLib.Real.analyticHarmonic_intCast_add_half_sub_neg_half n)
  push_cast [← analyticHarmonic_ofReal] at h
  simpa using h

/-- Half-integer shift identity (4) on $\mathbb{C}$:
$H_{n + 1/2} - H_{1/2} = 2(O_{n+1} - 1)$ for every $n \in \mathbb{Z}$. -/
theorem analyticHarmonic_intCast_add_half_sub_half (n : ℤ) :
    analyticHarmonic ((n : ℂ) + 1 / 2) - analyticHarmonic (1 / 2) =
      2 * ((PaperLib.Harmonic.oddHarmonicInt (n + 1) : ℂ) - 1) := by
  have h := congrArg (_root_.Complex.ofReal)
    (PaperLib.Real.analyticHarmonic_intCast_add_half_sub_half n)
  push_cast [← analyticHarmonic_ofReal] at h
  simpa using h

/-- Half-integer step identity (5) on $\mathbb{C}$:
$H_{n + 1/2} - H_{n - 1/2} = \frac{2}{2n + 1}$ for every $n \in \mathbb{Z}$. -/
theorem analyticHarmonic_intCast_add_half_sub_sub_half (n : ℤ) :
    analyticHarmonic ((n : ℂ) + 1 / 2) - analyticHarmonic ((n : ℂ) - 1 / 2) =
      2 / (2 * (n : ℂ) + 1) := by
  have h := congrArg (_root_.Complex.ofReal)
    (PaperLib.Real.analyticHarmonic_intCast_add_half_sub_sub_half n)
  push_cast [← analyticHarmonic_ofReal] at h
  simpa using h

/-- Half-integer shift identity (6) on $\mathbb{C}$:
$H_{n - 1/2} - H_{-3/2} = 2(O_n - 1)$ for every $n \in \mathbb{Z}$. -/
theorem analyticHarmonic_intCast_sub_half_sub_neg_three_halves (n : ℤ) :
    analyticHarmonic ((n : ℂ) - 1 / 2) - analyticHarmonic (-3 / 2) =
      2 * ((PaperLib.Harmonic.oddHarmonicInt n : ℂ) - 1) := by
  have h := congrArg (_root_.Complex.ofReal)
    (PaperLib.Real.analyticHarmonic_intCast_sub_half_sub_neg_three_halves n)
  push_cast [← analyticHarmonic_ofReal] at h
  simpa using h

/-- Half-integer shift identity (7) on $\mathbb{C}$:
$H_{n + 1/2} - H_{-3/2} = 2(O_{n+1} - 1)$ for every $n \in \mathbb{Z}$. -/
theorem analyticHarmonic_intCast_add_half_sub_neg_three_halves (n : ℤ) :
    analyticHarmonic ((n : ℂ) + 1 / 2) - analyticHarmonic (-3 / 2) =
      2 * ((PaperLib.Harmonic.oddHarmonicInt (n + 1) : ℂ) - 1) := by
  have h := congrArg (_root_.Complex.ofReal)
    (PaperLib.Real.analyticHarmonic_intCast_add_half_sub_neg_three_halves n)
  push_cast [← analyticHarmonic_ofReal] at h
  simpa using h

/-! ### Complex-order hyperharmonic continuation -/

/-- Entire complex-order analytic continuation $H_{n,p} \in \mathbb{C}$ of the Conway–Guy
hyperharmonic numbers to integer index $n \in \mathbb{Z}$ and complex order $p \in \mathbb{C}$:
$0$ for $n \le 0$, and the degree-$(n - 1)$ polynomial
$\frac{1}{n!} \sum_{j=0}^{n-1} \prod_{i \in \{0, \dots, n - 1\} \setminus \{j\}} (p + i)
= \frac{1}{n!} \frac{\mathrm{d}}{\mathrm{d}p} \prod_{i=0}^{n-1} (p + i)$ for $n \ge 1$.
For $p \in \mathbb{C} \setminus \mathbb{Z}_{\le 0}$ this agrees with
$\binom{n + p - 1}{n}(H_{n + p - 1} - H_{p - 1})$, and for $n \ge 1$ and $p = 0$ it equals
$n^{-1}$. -/
noncomputable def hyperharmonic (n : ℤ) (p : ℂ) : ℂ :=
  if n ≤ 0 then 0
  else (n.toNat.factorial : ℂ)⁻¹ *
    ∑ j ∈ Finset.range n.toNat, ∏ i ∈ (Finset.range n.toNat).erase j, (p + (i : ℂ))

/-- Definitional unfolding of `PaperLib.Complex.hyperharmonic`. -/
theorem hyperharmonic_def (n : ℤ) (p : ℂ) :
    hyperharmonic n p =
      if n ≤ 0 then 0
      else (n.toNat.factorial : ℂ)⁻¹ *
        ∑ j ∈ Finset.range n.toNat, ∏ i ∈ (Finset.range n.toNat).erase j, (p + (i : ℂ)) := by
  rfl

/-- Nonpositive-index vanishing: $H_{n,p} = 0$ whenever $n \le 0$. -/
theorem hyperharmonic_of_nonpos {n : ℤ} (hn : n ≤ 0) (p : ℂ) :
    hyperharmonic n p = 0 := by
  simp [hyperharmonic_def, hn]

/-- Zero-index vanishing $H_{0,p} = 0$ for every $p \in \mathbb{C}$. -/
@[simp]
theorem hyperharmonic_zero_left (p : ℂ) : hyperharmonic 0 p = 0 :=
  hyperharmonic_of_nonpos le_rfl p

/-- Evaluation $H_{-1,p} = 0$ for every $p \in \mathbb{C}$. -/
theorem hyperharmonic_neg_one_left (p : ℂ) : hyperharmonic (-1) p = 0 :=
  hyperharmonic_of_nonpos (by omega) p

/-- Pole-free sum-of-erased-products representation for all $k \in \mathbb{N}$ and all
$p \in \mathbb{C}$:
$H_{k,p} = \frac{1}{k!} \sum_{j=0}^{k-1}
\prod_{i \in \{0, \dots, k - 1\} \setminus \{j\}} (p + i)$. -/
theorem hyperharmonic_natCast_eq_sum_prod_erase (k : ℕ) (p : ℂ) :
    hyperharmonic (k : ℤ) p =
      (k.factorial : ℂ)⁻¹ *
        ∑ j ∈ Finset.range k, ∏ i ∈ (Finset.range k).erase j, (p + (i : ℂ)) := by
  cases k with
  | zero => simp
  | succ m => simp [hyperharmonic_def]

/-- Initial-order evaluation $H_{n,0} = n^{-1}$ for every integer $n \ge 1$. -/
theorem hyperharmonic_natCast_zero {n : ℕ} (hn : 1 ≤ n) :
    hyperharmonic (n : ℤ) 0 = (n : ℂ)⁻¹ := by
  rcases n with _ | m
  · omega
  · rw [hyperharmonic_natCast_eq_sum_prod_erase]
    have hsum : (∑ j ∈ Finset.range (m + 1),
        ∏ i ∈ (Finset.range (m + 1)).erase j, ((0 : ℂ) + (i : ℂ))) = (m.factorial : ℂ) := by
      rw [sum_eq_single 0]
      · have herase0 : (Finset.range (m + 1)).erase 0 =
            (Finset.range m).map ⟨Nat.succ, Nat.succ_injective⟩ := by
          ext i
          simp only [mem_erase, mem_range, mem_map, Function.Embedding.coeFn_mk]
          constructor
          · intro ⟨hne, hlt⟩
            rcases i with _ | r
            · contradiction
            · exact ⟨r, by omega, rfl⟩
          · rintro ⟨r, hr, rfl⟩
            omega
        rw [herase0, prod_map]
        have hprod_nat : ∀ r : ℕ, (∏ s ∈ Finset.range r, (s + 1)) = r.factorial := by
          intro r
          induction r with
          | zero => simp
          | succ q ihq => rw [prod_range_succ, ihq, Nat.factorial_succ, mul_comm]
        have hfact : (∏ r ∈ Finset.range m, ((0 : ℂ) + ((r + 1 : ℕ) : ℂ))) =
            ((∏ r ∈ Finset.range m, (r + 1) : ℕ) : ℂ) := by
          push_cast
          exact prod_congr rfl fun r _ ↦ by ring
        rw [Function.Embedding.coeFn_mk]
        simpa [hprod_nat] using hfact
      · intro j _ hj0
        refine prod_eq_zero (mem_erase.mpr ⟨hj0.symm, mem_range.mpr (Nat.succ_pos m)⟩) ?_
        simp
      · intro hnot
        exact absurd (mem_range.mpr (Nat.succ_pos m)) hnot
    rw [hsum, Nat.factorial_succ]
    have hm_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hfac_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    push_cast
    field_simp [hm_ne, hfac_ne]

/-- Index-$1$ evaluation $H_{1,p} = 1$ for every $p \in \mathbb{C}$. -/
@[simp]
theorem hyperharmonic_one_left (p : ℂ) : hyperharmonic 1 p = 1 := by
  simpa using hyperharmonic_natCast_eq_sum_prod_erase 1 p

/-! ### Rising-factorial derivative formula, Conway–Guy identity, and complex-order recurrences -/

private noncomputable def risingProd (k : ℕ) (p : ℂ) : ℂ :=
  ∏ i ∈ Finset.range k, (p + (i : ℂ))

private noncomputable def risingDerivSum (k : ℕ) (p : ℂ) : ℂ :=
  ∑ j ∈ Finset.range k, ∏ i ∈ (Finset.range k).erase j, (p + (i : ℂ))

private lemma risingProd_succ_right (k : ℕ) (p : ℂ) :
    risingProd (k + 1) p = risingProd k p * (p + (k : ℂ)) :=
  prod_range_succ _ k

private lemma risingProd_succ_left (k : ℕ) (p : ℂ) :
    risingProd (k + 1) p = p * risingProd k (p + 1) := by
  rw [risingProd, prod_range_succ', mul_comm]
  simp only [Nat.cast_zero, add_zero]
  congr 1
  refine prod_congr rfl fun i _ ↦ ?_
  push_cast
  ring

private lemma risingDerivSum_succ_right (k : ℕ) (p : ℂ) :
    risingDerivSum (k + 1) p = (p + (k : ℂ)) * risingDerivSum k p + risingProd k p := by
  rw [risingDerivSum, sum_range_succ]
  have htop : (Finset.range (k + 1)).erase k = Finset.range k := by
    ext i
    simp only [mem_erase, mem_range]
    omega
  rw [htop]
  have hbody : (∑ j ∈ Finset.range k, ∏ i ∈ (Finset.range (k + 1)).erase j, (p + (i : ℂ))) =
      (p + (k : ℂ)) * risingDerivSum k p := by
    rw [risingDerivSum, mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < k := mem_range.mp hj
    have herase : (Finset.range (k + 1)).erase j = insert k ((Finset.range k).erase j) := by
      ext i
      simp only [mem_erase, mem_range, mem_insert]
      omega
    have hk_not : k ∉ (Finset.range k).erase j := by simp
    rw [herase, prod_insert hk_not]
  rw [hbody, risingProd]

private lemma risingDerivSum_eq_mul_shift_add (m : ℕ) (p : ℂ) :
    risingDerivSum (m + 1) p = p * risingDerivSum m (p + 1) + risingProd m (p + 1) := by
  induction m with
  | zero => simp [risingDerivSum, risingProd]
  | succ k ih =>
    rw [risingDerivSum_succ_right (k + 1) p, ih, risingProd_succ_left k p,
      risingDerivSum_succ_right k (p + 1), risingProd_succ_right k (p + 1)]
    push_cast
    ring

private lemma risingDerivSum_shift_sub (m : ℕ) (p : ℂ) :
    risingDerivSum (m + 1) (p + 1) - ((m + 1 : ℕ) : ℂ) * risingDerivSum m (p + 1) =
      risingDerivSum (m + 1) p := by
  rw [risingDerivSum_succ_right m (p + 1), risingDerivSum_eq_mul_shift_add m p]
  push_cast
  ring

private lemma choose_add_sub_one_eq_inv_factorial_mul_risingProd (k : ℕ) (p : ℂ) :
    _root_.Ring.choose ((k : ℂ) + p - 1) k = (k.factorial : ℂ)⁻¹ * risingProd k p := by
  induction k with
  | zero => simp [risingProd]
  | succ m ih =>
    have harg : ((m + 1 : ℕ) : ℂ) + p - 1 = ((m : ℂ) + p - 1) + 1 := by push_cast; ring
    have hch := _root_.Ring.choose_smul_choose (((m : ℂ) + p - 1) + 1) (show 1 ≤ m + 1 by omega)
    rw [Nat.choose_one_right, nsmul_eq_mul, _root_.Ring.choose_one_right, Nat.cast_one,
      add_sub_cancel_right, Nat.add_sub_cancel] at hch
    have hm_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hstep : _root_.Ring.choose (((m : ℂ) + p - 1) + 1) (m + 1) =
        (((m : ℂ) + p - 1 + 1) / ((m + 1 : ℕ) : ℂ)) * _root_.Ring.choose ((m : ℂ) + p - 1) m := by
      rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hm_ne]
      linear_combination -hch
    rw [harg, hstep, ih, risingProd_succ_right, Nat.factorial_succ]
    have hfac_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    push_cast
    field_simp [hm_ne, hfac_ne]
    ring

private lemma hasDerivAt_risingProd (k : ℕ) (p : ℂ) :
    HasDerivAt (fun w : ℂ ↦ ∏ i ∈ Finset.range k, (w + (i : ℂ))) (risingDerivSum k p) p := by
  induction k with
  | zero => simpa [risingDerivSum] using hasDerivAt_const p (1 : ℂ)
  | succ m ih =>
    have hstep : HasDerivAt (fun w : ℂ ↦ w + (m : ℂ)) 1 p := (hasDerivAt_id p).add_const (m : ℂ)
    have hmul : HasDerivAt
        (fun w : ℂ ↦ (∏ i ∈ Finset.range m, (w + (i : ℂ))) * (w + (m : ℂ)))
        (risingDerivSum m p * (p + (m : ℂ)) + risingProd m p * 1) p := ih.mul hstep
    have hd : risingDerivSum (m + 1) p =
        risingDerivSum m p * (p + (m : ℂ)) + risingProd m p * 1 := by
      rw [risingDerivSum_succ_right]
      ring
    rw [hd]
    exact hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ prod_range_succ _ m)

/-- Conway–Guy digamma representation
$H_{n,p} = \binom{n + p - 1}{n}(H_{n + p - 1} - H_{p - 1})$ valid for all $n \in \mathbb{N}$
and all $p \in \mathbb{C} \setminus \mathbb{Z}_{\le 0}$. -/
theorem hyperharmonic_natCast_eq_choose_mul_sub (n : ℕ) {p : ℂ}
    (hp : ∀ m : ℕ, p ≠ -(m : ℂ)) :
    hyperharmonic (n : ℤ) p =
      _root_.Ring.choose ((n : ℂ) + p - 1) n *
        (analyticHarmonic ((n : ℂ) + p - 1) - analyticHarmonic (p - 1)) := by
  rw [hyperharmonic_natCast_eq_sum_prod_erase,
    choose_add_sub_one_eq_inv_factorial_mul_risingProd]
  have hshift : analyticHarmonic ((n : ℂ) + p - 1) - analyticHarmonic (p - 1) =
      ∑ j ∈ Finset.range n, (p + (j : ℂ))⁻¹ := by
    have hz : ∀ r : ℕ, (p - 1) + 1 ≠ -(r : ℂ) := by simpa using hp
    have h := analyticHarmonic_add_nat hz n
    rw [show p - 1 + (n : ℂ) = (n : ℂ) + p - 1 by ring,
      show p - 1 + 1 = p by ring] at h
    linear_combination h
  rw [hshift, mul_assoc]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hpj : p + (j : ℂ) ≠ 0 := fun h0 ↦ hp j (by linear_combination h0)
  rw [risingProd, ← mul_prod_erase (Finset.range n) (fun i : ℕ ↦ p + (i : ℂ)) hj,
    mul_comm (p + (j : ℂ)), mul_assoc, mul_inv_cancel₀ hpj, mul_one]

/-- Exact agreement between `PaperLib.Complex.hyperharmonic` and the discrete Conway–Guy
`PaperLib.Harmonic.hyperharmonic` at all natural indices and orders $n, p \in \mathbb{N}$. -/
@[simp, grind =]
theorem hyperharmonic_natCast_natCast (n p : ℕ) :
    hyperharmonic (n : ℤ) (p : ℂ) = (PaperLib.Harmonic.hyperharmonic p n : ℂ) := by
  cases n with
  | zero => simp
  | succ m =>
    cases p with
    | zero =>
      rw [Nat.cast_zero, hyperharmonic_natCast_zero (Nat.succ_pos m),
        PaperLib.Harmonic.hyperharmonic_zero_left_of_one_le (Nat.succ_pos m)]
      push_cast
      rfl
    | succ q =>
      have hq : ∀ r : ℕ, ((q + 1 : ℕ) : ℂ) ≠ -(r : ℂ) := by
        intro r hr
        have hre := congrArg _root_.Complex.re hr
        simp at hre
        linarith [Nat.cast_nonneg (α := ℝ) q, Nat.cast_nonneg (α := ℝ) r]
      rw [hyperharmonic_natCast_eq_choose_mul_sub (m + 1) hq,
        PaperLib.Harmonic.hyperharmonic_succ_left_eq_choose_mul_sub]
      have harg1 : ((m + 1 : ℕ) : ℂ) + ((q + 1 : ℕ) : ℂ) - 1 = ((m + 1 + q : ℕ) : ℂ) := by
        push_cast; ring
      have harg2 : ((q + 1 : ℕ) : ℂ) - 1 = (q : ℂ) := by push_cast; ring
      rw [harg1, harg2, _root_.Ring.choose_natCast, analyticHarmonic_natCast,
        analyticHarmonic_natCast]
      push_cast
      ring

/-- Leibniz product-rule evaluation for the complex rising factorial:
$\frac{\mathrm{d}}{\mathrm{d}p} \prod_{i=0}^{k-1} (p + i) =
\sum_{j=0}^{k-1} \prod_{i \in \{0, \dots, k - 1\} \setminus \{j\}} (p + i)$ for all
$k \in \mathbb{N}$ and $p \in \mathbb{C}$. -/
theorem deriv_prod_range_add_natCast (k : ℕ) (p : ℂ) :
    deriv (fun w : ℂ ↦ ∏ i ∈ Finset.range k, (w + (i : ℂ))) p =
      ∑ j ∈ Finset.range k, ∏ i ∈ (Finset.range k).erase j, (p + (i : ℂ)) :=
  (hasDerivAt_risingProd k p).deriv

/-- Pole-free rising-factorial derivative representation for all $k \in \mathbb{N}$ and all
$p \in \mathbb{C}$:
$H_{k,p} = \frac{1}{k!} \frac{\mathrm{d}}{\mathrm{d}p} \prod_{i=0}^{k-1} (p + i)$. -/
theorem hyperharmonic_natCast_eq_inv_factorial_mul_deriv_prod (k : ℕ) (p : ℂ) :
    hyperharmonic (k : ℤ) p =
      (k.factorial : ℂ)⁻¹ * deriv (fun w : ℂ ↦ ∏ i ∈ Finset.range k, (w + (i : ℂ))) p := by
  rw [hyperharmonic_natCast_eq_sum_prod_erase, deriv_prod_range_add_natCast]

/-- For every integer index $n \in \mathbb{Z}$, the map $p \mapsto H_{n,p}$ is entire
(complex-differentiable on all of $\mathbb{C}$). -/
theorem differentiable_hyperharmonic (n : ℤ) : Differentiable ℂ (hyperharmonic n) := by
  by_cases hn : n ≤ 0
  · have hfun : hyperharmonic n = fun _ ↦ (0 : ℂ) := funext fun p ↦ hyperharmonic_of_nonpos hn p
    rw [hfun]
    exact differentiable_const 0
  · have hfun : hyperharmonic n = fun p : ℂ ↦ (n.toNat.factorial : ℂ)⁻¹ *
        ∑ j ∈ Finset.range n.toNat, ∏ i ∈ (Finset.range n.toNat).erase j, (p + (i : ℂ)) :=
      funext fun p ↦ by simp [hyperharmonic_def, hn]
    rw [hfun]
    refine Differentiable.const_mul ?_ _
    refine Differentiable.fun_sum fun j _ ↦ ?_
    fun_prop

/-- Universal complex-order step recurrence $H_{n,p+1} - H_{n-1,p+1} = H_{n,p}$ for every integer
$n \in \mathbb{Z}$ and every complex order $p \in \mathbb{C}$. -/
theorem hyperharmonic_sub_pred (n : ℤ) (p : ℂ) :
    hyperharmonic n (p + 1) - hyperharmonic (n - 1) (p + 1) = hyperharmonic n p := by
  by_cases hn : n ≤ 0
  · rw [hyperharmonic_of_nonpos hn, hyperharmonic_of_nonpos (by omega),
      hyperharmonic_of_nonpos hn, sub_self]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = ((m + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
    have harg : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
    rw [harg, hyperharmonic_natCast_eq_sum_prod_erase (m + 1),
      hyperharmonic_natCast_eq_sum_prod_erase m,
      hyperharmonic_natCast_eq_sum_prod_erase (m + 1)]
    change (((m + 1).factorial : ℂ)⁻¹) * risingDerivSum (m + 1) (p + 1) -
        ((m.factorial : ℂ)⁻¹) * risingDerivSum m (p + 1) =
      (((m + 1).factorial : ℂ)⁻¹) * risingDerivSum (m + 1) p
    rw [← risingDerivSum_shift_sub m p, Nat.factorial_succ]
    have hm_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hfac_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    push_cast
    field_simp [hm_ne, hfac_ne]

/-- Telescoping summation $\sum_{k=1}^n H_{k,p} = H_{n,p+1}$ for all $n \in \mathbb{N}$ and all
$p \in \mathbb{C}$. -/
theorem sum_Icc_hyperharmonic (n : ℕ) (p : ℂ) :
    ∑ k ∈ Finset.Icc 1 n, hyperharmonic (k : ℤ) p = hyperharmonic (n : ℤ) (p + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos m), ih, ← hyperharmonic_sub_pred ((m + 1 : ℕ) : ℤ) p]
    have harg : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
    rw [harg]
    ring

/-- Weighted summation $\sum_{k=1}^n k H_{k,p} = n H_{n,p+1} - H_{n-1,p+2}$ for all
$n \in \mathbb{N}$ and all $p \in \mathbb{C}$. -/
theorem sum_Icc_mul_hyperharmonic (n : ℕ) (p : ℂ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℂ) * hyperharmonic (k : ℤ) p =
      (n : ℂ) * hyperharmonic (n : ℤ) (p + 1) - hyperharmonic ((n : ℤ) - 1) (p + 2) := by
  induction n with
  | zero =>
    simp [hyperharmonic_neg_one_left]
  | succ m ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos m), ih]
    have hstep1 := hyperharmonic_sub_pred ((m + 1 : ℕ) : ℤ) p
    have harg1 : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
    rw [harg1] at hstep1
    have hstep2 := hyperharmonic_sub_pred (m : ℤ) (p + 1)
    rw [show p + 1 + 1 = p + 2 by ring] at hstep2
    rw [harg1, ← hstep1]
    push_cast
    linear_combination hstep2

/-! ### Half-integer evaluation and benchmark sanity checks -/

/-- Closed-form evaluation of `PaperLib.Complex.hyperharmonic` at half-integer orders $p + 1 / 2$:
$H_{r,p+1/2} = \frac{1}{2^{2r - 1}} \binom{2p}{p}^{-1} \binom{2(r + p)}{r + p} \binom{r + p}{r}
(h_{r+p,1} - h_{p,1})$ for all $r, p \in \mathbb{N}$. -/
theorem hyperharmonic_add_half (r p : ℕ) :
    hyperharmonic (r : ℤ) ((p : ℂ) + 1 / 2) =
      (((1 / (2 : ℝ) ^ (2 * (r : ℤ) - 1)) * ((2 * p).choose p : ℝ)⁻¹ *
        ((2 * (r + p)).choose (r + p) : ℝ) * ((r + p).choose r : ℝ) *
        (_root_.Harmonic.oddHarmonic (r + p) 1 - _root_.Harmonic.oddHarmonic p 1) : ℝ) : ℂ) := by
  have hp_ne : ∀ m : ℕ, (p : ℂ) + 1 / 2 ≠ -(m : ℂ) := by
    intro m hm
    have hre := congrArg _root_.Complex.re hm
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) p, Nat.cast_nonneg (α := ℝ) m]
  rw [hyperharmonic_natCast_eq_choose_mul_sub r hp_ne]
  have hcast_choose :
      _root_.Ring.choose ((r : ℂ) + ((p : ℂ) + 1 / 2) - 1) r =
        (((1 / (4 : ℝ) ^ r) * ((2 * p).choose p : ℝ)⁻¹ *
          ((2 * (r + p)).choose (r + p) : ℝ) * ((r + p).choose r : ℝ) : ℝ) : ℂ) := by
    rw [show (r : ℂ) + ((p : ℂ) + 1 / 2) - 1 = (r : ℂ) + (p : ℂ) - 1 / 2 by ring,
      PaperLib.Ring.choose_add_sub_half_complex r p]
    push_cast
    rfl
  have hcast_harm :
      analyticHarmonic ((r : ℂ) + ((p : ℂ) + 1 / 2) - 1) -
        analyticHarmonic (((p : ℂ) + 1 / 2) - 1) =
      ((PaperLib.Real.analyticHarmonic ((((r + p : ℕ) : ℤ) : ℝ) - 1 / 2) -
        PaperLib.Real.analyticHarmonic (((p : ℤ) : ℝ) - 1 / 2) : ℝ) : ℂ) := by
    push_cast [← analyticHarmonic_ofReal]
    congr 1 <;> congr 1 <;> ring
  rw [hcast_choose, hcast_harm, ← ofReal_mul]
  congr 1
  have hdiff : PaperLib.Real.analyticHarmonic ((((r + p : ℕ) : ℤ) : ℝ) - 1 / 2) -
      PaperLib.Real.analyticHarmonic (((p : ℤ) : ℝ) - 1 / 2) =
      2 * (_root_.Harmonic.oddHarmonic (r + p) 1 - _root_.Harmonic.oddHarmonic p 1) := by
    have hs1 := PaperLib.Real.analyticHarmonic_intCast_sub_half_sub_neg_half ((r + p : ℕ) : ℤ)
    have hs2 := PaperLib.Real.analyticHarmonic_intCast_sub_half_sub_neg_half (p : ℤ)
    rw [PaperLib.Harmonic.oddHarmonicInt_natCast] at hs1 hs2
    linarith
  rw [hdiff]
  have hpow : (2 : ℝ) * (1 / (4 : ℝ) ^ r) = 1 / (2 : ℝ) ^ (2 * (r : ℤ) - 1) := by
    have h4 : (4 : ℝ) ^ r = (2 : ℝ) ^ (2 * (r : ℤ)) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← zpow_natCast]
      push_cast
      rfl
    have h2pos : (2 : ℝ) ≠ 0 := by norm_num
    rw [h4, zpow_sub₀ h2pos, zpow_one]
    field_simp [zpow_ne_zero (2 * (r : ℤ)) h2pos]
  linear_combination
    (((2 * p).choose p : ℝ)⁻¹ * ((2 * (r + p)).choose (r + p) : ℝ) * ((r + p).choose r : ℝ) *
      (_root_.Harmonic.oddHarmonic (r + p) 1 - _root_.Harmonic.oddHarmonic p 1)) * hpow

/-- Positive half-integer benchmark evaluation $H_{2, 3/2} = 2$. -/
theorem hyperharmonic_two_three_halves : hyperharmonic 2 (3 / 2) = 2 := by
  have h := hyperharmonic_natCast_eq_sum_prod_erase 2 (3 / 2)
  have he0 : (Finset.range 2).erase 0 = {1} := by decide
  have he1 : (Finset.range 2).erase 1 = {0} := by decide
  rw [Finset.sum_range_succ, Finset.sum_range_one, he0, he1] at h
  norm_num at h
  exact h

/-- Negative-integer evaluation $H_{2, -1} = -1 / 2$ of the entire polynomial continuation
(matching $H_{2, 0} - H_{1, 0} = 1 / 2 - 1 = -1 / 2$). -/
theorem hyperharmonic_two_neg_one : hyperharmonic 2 (-1) = -1 / 2 := by
  have h := hyperharmonic_natCast_eq_sum_prod_erase 2 (-1)
  have he0 : (Finset.range 2).erase 0 = {1} := by decide
  have he1 : (Finset.range 2).erase 1 = {0} := by decide
  rw [Finset.sum_range_succ, Finset.sum_range_one, he0, he1] at h
  norm_num at h
  rw [h]
  ring

end PaperLib.Complex
