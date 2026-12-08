module

public import PaperLib.NumberTheory.ArithmeticFunction.CohenRamanujan.Sums
public import PaperLib.NumberTheory.LSeries.Ramanujan

import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Generalized Power-Divisor Sums and Cohen–Ramanujan Dirichlet Series

This module defines the $s$-th power divisor Finset $\mathcal{D}_s(n) = \{d \ge 1 : d^s \mid n\}$
and the generalized power-divisor sum functions $\sigma_{k, s}(n)$, $\sigma_{x, s}^{\mathbb{R}}(n)$,
and $\sigma_{w, s}^{\mathbb{C}}(n)$, and establishes the modulus-variable Dirichlet series for
Cohen–Ramanujan sums (Cohen, 1949, 1955):
$$
  \sum_{r=1}^\infty \frac{c_r^s(n)}{r^{w s}} = \frac{\sigma_{1 - w, s}^{\mathbb{C}}(n)}{\zeta(w s)}
  \qquad (\mathrm{Re}(w s) > 1,\, s \ge 1,\, n \ge 1),
$$
together with its real-exponent specialization $\sigma_{-a, s}^{\mathbb{R}}(n) = \zeta((a + 1) s)
\sum_{r=1}^\infty c_r^s(n) / r^{(a + 1) s}$ for $(a + 1) s > 1$ (in particular $a > 0$) and the
divisor-sum bound $|c_r^s(n)| \le \sigma_{1, s}(n)$.

## Main declarations

- `PaperLib.Nat.powDivisors`: finite set $\mathcal{D}_s(n)$ of positive $s$-th power divisor roots
  of $n$.
- `PaperLib.ArithmeticFunction.powerSigma`, `PaperLib.ArithmeticFunction.realPowerSigma`,
  `PaperLib.ArithmeticFunction.complexPowerSigma`: natural, real, and complex generalized
  power-divisor sum functions $\sigma_{k, s}$, $\sigma_{x, s}^{\mathbb{R}}$, and
  $\sigma_{w, s}^{\mathbb{C}}$.
- `PaperLib.Complex.norm_cohenRamanujanSum_le_powerSigma`: divisor-sum bound
  $|c_r^s(n)| \le \sigma_{1, s}(n)$ for $s \ge 1$ and $n \ge 1$.
- `PaperLib.Complex.LSeriesSummable_cohenRamanujanSum_of_one_lt_re`,
  `PaperLib.Complex.LSeriesSummable_cohenRamanujanSum`,
  `PaperLib.Complex.LSeries_cohenRamanujanSum_of_one_lt_re`,
  `PaperLib.Complex.LSeries_cohenRamanujanSum`,
  `PaperLib.Complex.tsum_cohenRamanujanSum_div_rpow_of_one_lt`,
  `PaperLib.Complex.tsum_cohenRamanujanSum_div_rpow`: absolute convergence and closed-form
  evaluation of the modulus-variable Cohen–Ramanujan Dirichlet series.

## References

- E. Cohen, *An extension of Ramanujan's sum*, Duke Math. J. **16** (1949), 85–90,
  `doi:10.1215/s0012-7094-49-01607-5`.
- E. Cohen, *An extension of Ramanujan's sum. II. Additive properties*,
  Duke Math. J. **22** (1955), 543–550.
- E. Cohen, *Some totient functions*, Duke Math. J. **23** (1956), 515–522,
  `doi:10.1215/s0012-7094-56-02348-1`.
- E. Cohen, *An extension of Ramanujan's sum. III. Connections with totient functions*,
  Duke Math. J. **23** (1956), 623–630, `doi:10.1215/s0012-7094-56-02362-6`.
- P. J. McCarthy, *Introduction to Arithmetical Functions*, Springer, 1986,
  `doi:10.1007/978-1-4613-8620-9`.
-/

public section

namespace PaperLib

open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta ArithmeticFunction.sigma
  LSeries.notation

/-! ### Power-Divisor Sets -/

namespace Nat

/-- The finite set $\mathcal{D}_s(n) = \{d \in \{1, \dots, n\} : d^s \mid n\}$ of positive
$s$-th power divisor roots of $n$ (empty when $s = 0$ or $n = 0$). -/
def powDivisors (s n : ℕ) : Finset ℕ :=
  if s = 0 ∨ n = 0 then ∅ else (Finset.Icc 1 n).filter fun d ↦ d ^ s ∣ n

/-- Definitional equality for `Nat.powDivisors`. -/
theorem powDivisors_def (s n : ℕ) :
    powDivisors s n = if s = 0 ∨ n = 0 then ∅ else (Finset.Icc 1 n).filter fun d ↦ d ^ s ∣ n := by
  unfold powDivisors
  rfl

/-- At exponent $s = 0$, `Nat.powDivisors 0 n` is empty. -/
@[simp, grind =]
theorem powDivisors_zero_left (n : ℕ) : powDivisors 0 n = ∅ := by
  simp [powDivisors_def]

/-- At argument $n = 0$, `Nat.powDivisors s 0` is empty. -/
@[simp, grind =]
theorem powDivisors_zero_right (s : ℕ) : powDivisors s 0 = ∅ := by
  simp [powDivisors_def]

/-- Membership characterization for `Nat.powDivisors s n` when $s \ge 1$ and $n \ge 1$. -/
@[simp, grind =]
theorem mem_powDivisors_iff {s n d : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) :
    d ∈ powDivisors s n ↔ 1 ≤ d ∧ d ^ s ∣ n := by
  have hs0 : s ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  simp only [powDivisors_def, hs0, hn0, or_self, ↓reduceIte, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun ⟨⟨hd1, _⟩, hdvd⟩ ↦ ⟨hd1, hdvd⟩, fun ⟨hd1, hdvd⟩ ↦ ⟨⟨hd1, ?_⟩, hdvd⟩⟩
  exact (Nat.le_self_pow hs0 d).trans (Nat.le_of_dvd (by omega) hdvd)

/-- For $s \ge 1$ and $n \ge 1$, $1$ belongs to `Nat.powDivisors s n`. -/
theorem one_mem_powDivisors {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) : 1 ∈ powDivisors s n :=
  (mem_powDivisors_iff hs hn).mpr ⟨le_rfl, by simp⟩

/-- Every element of `Nat.powDivisors s n` is at least $1$. -/
theorem one_le_of_mem_powDivisors {s n d : ℕ} (hd : d ∈ powDivisors s n) : 1 ≤ d := by
  by_cases h : s = 0 ∨ n = 0
  · simp [powDivisors_def, h] at hd
  · rw [not_or] at h
    exact ((mem_powDivisors_iff (Nat.one_le_iff_ne_zero.mpr h.1)
      (Nat.one_le_iff_ne_zero.mpr h.2)).mp hd).1

/-- For $d \in \mathrm{powDivisors}\ s\ n$, $d^s$ divides $n$. -/
theorem pow_dvd_of_mem_powDivisors {s n d : ℕ} (hd : d ∈ powDivisors s n) : d ^ s ∣ n := by
  by_cases h : s = 0 ∨ n = 0
  · simp [powDivisors_def, h] at hd
  · rw [not_or] at h
    exact ((mem_powDivisors_iff (Nat.one_le_iff_ne_zero.mpr h.1)
      (Nat.one_le_iff_ne_zero.mpr h.2)).mp hd).2

/-- At $s = 1$, `Nat.powDivisors 1 n` equals `n.divisors`. -/
@[simp, grind =]
theorem powDivisors_one_left (n : ℕ) : powDivisors 1 n = n.divisors := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · ext d
    rw [mem_powDivisors_iff le_rfl (Nat.one_le_iff_ne_zero.mpr hn), pow_one, Nat.mem_divisors]
    exact ⟨fun ⟨_, hdvd⟩ ↦ ⟨hdvd, hn⟩, fun ⟨hdvd, _⟩ ↦ ⟨Nat.pos_of_mem_divisors
      (Nat.mem_divisors.mpr ⟨hdvd, hn⟩), hdvd⟩⟩

/-- For $s \ge 1$, `Nat.powDivisors s (n ^ s)` equals `n.divisors`. -/
@[simp, grind =]
theorem powDivisors_pow_self {s n : ℕ} (hs : 1 ≤ s) : powDivisors s (n ^ s) = n.divisors := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [zero_pow (by omega : s ≠ 0)]
  · have hns : 1 ≤ n ^ s := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero s hn)
    ext d
    rw [mem_powDivisors_iff hs hns, Nat.pow_dvd_pow_iff (by omega), Nat.mem_divisors]
    exact ⟨fun ⟨_, hdvd⟩ ↦ ⟨hdvd, hn⟩, fun ⟨hdvd, _⟩ ↦ ⟨Nat.pos_of_mem_divisors
      (Nat.mem_divisors.mpr ⟨hdvd, hn⟩), hdvd⟩⟩

/-- Monotonicity of `Nat.powDivisors s` under divisibility when $b \neq 0$. -/
theorem powDivisors_subset_of_dvd {s a b : ℕ} (hb : b ≠ 0) (hab : a ∣ b) :
    powDivisors s a ⊆ powDivisors s b := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  · intro d hd
    have ha : a ≠ 0 := ne_zero_of_dvd_ne_zero hb hab
    have ⟨hd1, hdvd⟩ := (mem_powDivisors_iff (Nat.one_le_iff_ne_zero.mpr hs0)
      (Nat.one_le_iff_ne_zero.mpr ha)).mp hd
    exact (mem_powDivisors_iff (Nat.one_le_iff_ne_zero.mpr hs0)
      (Nat.one_le_iff_ne_zero.mpr hb)).mpr ⟨hd1, hdvd.trans hab⟩

end Nat

/-! ### Generalized Power-Divisor Sum Functions -/

namespace ArithmeticFunction

open _root_.ArithmeticFunction

/-- Natural-valued generalized sum-of-power-divisors function
$\sigma_{k, s}(n) = \sum_{d \in \mathcal{D}_s(n)} (d^s)^k$. -/
def powerSigma (k s : ℕ) : ArithmeticFunction ℕ :=
  ⟨fun n ↦ ∑ d ∈ Nat.powDivisors s n, (d ^ s) ^ k, by simp⟩

/-- Definitional equality for `ArithmeticFunction.powerSigma`. -/
theorem powerSigma_def (k s : ℕ) :
    powerSigma k s = ⟨fun n ↦ ∑ d ∈ Nat.powDivisors s n, (d ^ s) ^ k, by simp⟩ := by
  unfold powerSigma
  rfl

/-- Pointwise evaluation of `ArithmeticFunction.powerSigma`. -/
@[simp, grind =]
theorem powerSigma_apply (k s n : ℕ) :
    powerSigma k s n = ∑ d ∈ Nat.powDivisors s n, (d ^ s) ^ k := by
  rw [powerSigma_def]
  rfl

/-- Real-valued generalized sum-of-power-divisors function
$\sigma_{x, s}^{\mathbb{R}}(n) = \sum_{d \in \mathcal{D}_s(n)} (d^s)^x$. -/
noncomputable def realPowerSigma (x : ℝ) (s : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ ∑ d ∈ Nat.powDivisors s n, ((d ^ s : ℕ) : ℝ) ^ x, by simp⟩

/-- Definitional equality for `ArithmeticFunction.realPowerSigma`. -/
theorem realPowerSigma_def (x : ℝ) (s : ℕ) :
    realPowerSigma x s = ⟨fun n ↦ ∑ d ∈ Nat.powDivisors s n, ((d ^ s : ℕ) : ℝ) ^ x, by simp⟩ := by
  unfold realPowerSigma
  rfl

/-- Pointwise evaluation of `ArithmeticFunction.realPowerSigma`. -/
@[simp, grind =]
theorem realPowerSigma_apply (x : ℝ) (s n : ℕ) :
    realPowerSigma x s n = ∑ d ∈ Nat.powDivisors s n, ((d ^ s : ℕ) : ℝ) ^ x := by
  rw [realPowerSigma_def]
  rfl

/-- Complex-valued generalized sum-of-power-divisors function
$\sigma_{w, s}^{\mathbb{C}}(n) = \sum_{d \in \mathcal{D}_s(n)} (d^s)^w$. -/
noncomputable def complexPowerSigma (w : ℂ) (s : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun n ↦ ∑ d ∈ Nat.powDivisors s n, ((d ^ s : ℕ) : ℂ) ^ w, by simp⟩

/-- Definitional equality for `ArithmeticFunction.complexPowerSigma`. -/
theorem complexPowerSigma_def (w : ℂ) (s : ℕ) :
    complexPowerSigma w s =
      ⟨fun n ↦ ∑ d ∈ Nat.powDivisors s n, ((d ^ s : ℕ) : ℂ) ^ w, by simp⟩ := by
  unfold complexPowerSigma
  rfl

/-- Pointwise evaluation of `ArithmeticFunction.complexPowerSigma`. -/
@[simp, grind =]
theorem complexPowerSigma_apply (w : ℂ) (s n : ℕ) :
    complexPowerSigma w s n = ∑ d ∈ Nat.powDivisors s n, ((d ^ s : ℕ) : ℂ) ^ w := by
  rw [complexPowerSigma_def]
  rfl

/-- At $s = 1$, `ArithmeticFunction.complexPowerSigma w 1` agrees with `complexSigma w`. -/
theorem complexPowerSigma_one_right (w : ℂ) (n : ℕ) :
    complexPowerSigma w 1 n = complexSigma w n := by
  simp [complexPowerSigma_apply, complexSigma_apply]

end ArithmeticFunction

/-! ### Divisor Bound and Modulus-Variable Dirichlet Series -/

namespace Complex

/-- Divisor-sum bound $|c_r^s(n)| \le \sigma_{1, s}(n)$ for $s \ge 1$ and $n \ge 1$. -/
theorem norm_cohenRamanujanSum_le_powerSigma {s r n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) :
    ‖cohenRamanujanSum s r (n : ℤ)‖ ≤ (ArithmeticFunction.powerSigma 1 s n : ℝ) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp only [cohenRamanujanSum_zero_right, norm_zero, Nat.cast_nonneg]
  · rw [cohenRamanujanSum_eq_int, Int.cohenRamanujanSum_def]
    simp only [show ¬(s = 0 ∨ r = 0) by omega, ↓reduceIte, Complex.norm_intCast,
      ArithmeticFunction.powerSigma_apply, Nat.cast_sum]
    have habs_int :
        |∑ d ∈ r.divisors.filter (fun d ↦ ((d ^ s : ℕ) : ℤ) ∣ (n : ℤ)),
            μ (r / d) * ((d ^ s : ℕ) : ℤ)| ≤
          ∑ d ∈ r.divisors.filter (fun d ↦ ((d ^ s : ℕ) : ℤ) ∣ (n : ℤ)), ((d ^ s : ℕ) : ℤ) := by
      calc |∑ d ∈ r.divisors.filter (fun d ↦ ((d ^ s : ℕ) : ℤ) ∣ (n : ℤ)),
              μ (r / d) * ((d ^ s : ℕ) : ℤ)|
          ≤ ∑ d ∈ r.divisors.filter (fun d ↦ ((d ^ s : ℕ) : ℤ) ∣ (n : ℤ)),
              |μ (r / d) * ((d ^ s : ℕ) : ℤ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ d ∈ r.divisors.filter (fun d ↦ ((d ^ s : ℕ) : ℤ) ∣ (n : ℤ)),
              ((d ^ s : ℕ) : ℤ) := by
            refine Finset.sum_le_sum fun d _ ↦ ?_
            have hds0 : (0 : ℤ) ≤ ((d ^ s : ℕ) : ℤ) := Nat.cast_nonneg _
            rw [abs_mul, abs_of_nonneg hds0]
            have hmu : |μ (r / d)| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
            nlinarith
    have hsub_int :
        (∑ d ∈ r.divisors.filter (fun d ↦ ((d ^ s : ℕ) : ℤ) ∣ (n : ℤ)), ((d ^ s : ℕ) : ℤ)) ≤
          ∑ d ∈ Nat.powDivisors s n, (((d ^ s) ^ 1 : ℕ) : ℤ) := by
      simp only [pow_one]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ Nat.cast_nonneg _
      intro d hd
      rw [Finset.mem_filter, Int.natCast_dvd_natCast] at hd
      exact (Nat.mem_powDivisors_iff hs hn).mpr ⟨Nat.pos_of_mem_divisors hd.1, hd.2⟩
    exact_mod_cast habs_int.trans hsub_int

private noncomputable def powDvdSeq (s n : ℕ) (d : ℕ) : ℂ :=
  if d ∈ Nat.powDivisors s n then ((d ^ s : ℕ) : ℂ) else 0

private lemma LSeriesSummable_powDvdSeq (s n : ℕ) (z : ℂ) :
    LSeriesSummable (powDvdSeq s n) z := by
  refine summable_of_ne_finset_zero (s := Nat.powDivisors s n) fun d hd ↦ ?_
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  · rw [LSeries.term_of_ne_zero hd0, powDvdSeq, ite_eq_right fun h ↦ absurd h hd, zero_div]

private lemma LSeries_powDvdSeq (s n : ℕ) (w : ℂ) :
    LSeries (powDvdSeq s n) (w * (s : ℂ)) = ArithmeticFunction.complexPowerSigma (1 - w) s n := by
  rw [LSeries, tsum_eq_sum (s := Nat.powDivisors s n) fun d hd ↦ by
    rcases eq_or_ne d 0 with rfl | hd0
    · simp
    · rw [LSeries.term_of_ne_zero hd0, powDvdSeq, ite_eq_right fun h ↦ absurd h hd, zero_div]]
  rw [ArithmeticFunction.complexPowerSigma_apply]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd1 : 1 ≤ d := Nat.one_le_of_mem_powDivisors hd
  have hds0 : ((d ^ s : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero s (by omega))
  rw [LSeries.term_of_ne_zero (by omega), powDvdSeq]
  simp only [hd, ↓reduceIte]
  have hd_nonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [div_eq_mul_inv, ← Complex.cpow_neg, Nat.cast_pow, ← Complex.cpow_natCast]
  have hpow_neg : (d : ℂ) ^ (-(w * (s : ℂ))) = ((d : ℂ) ^ (s : ℂ)) ^ (-w) := by
    rw [show -(w * (s : ℂ)) = (((s : ℝ) : ℂ)) * (-w) by simp [mul_comm],
      ← Complex.ofReal_natCast, Complex.cpow_mul_ofReal_nonneg hd_nonneg]
    simp
  rw [hpow_neg]
  have hds_eq : ((d : ℂ) ^ (s : ℂ)) = ((d ^ s : ℕ) : ℂ) := by
    rw [Complex.cpow_natCast, Nat.cast_pow]
  conv_lhs =>
    lhs
    rw [hds_eq, ← Complex.cpow_one ((d ^ s : ℕ) : ℂ)]
  rw [hds_eq, ← Complex.cpow_add _ _ hds0]
  congr 1

private lemma powDvdSeq_convolution_moebius {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) (r : ℕ) :
    (powDvdSeq s n ⍟ ↗μ) r = cohenRamanujanSum s r (n : ℤ) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · rw [congrFun (LSeries.convolution_def _ _) r,
      Nat.sum_divisorsAntidiagonal (f := fun d e ↦ powDvdSeq s n d * (μ e : ℂ)),
      cohenRamanujanSum_eq_int, Int.cohenRamanujanSum_def]
    simp only [show ¬(s = 0 ∨ r = 0) by omega, ↓reduceIte, Int.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hdr ↦ ?_
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hdr
    simp only [powDvdSeq, Int.natCast_dvd_natCast, Nat.mem_powDivisors_iff hs hn, hd1, true_and]
    split_ifs <;> simp [mul_comm]

/-- Absolute summability of the modulus-variable Cohen–Ramanujan Dirichlet series
$\sum_{r=1}^\infty c_r^s(n) / r^{w s}$ on the full half-plane $\mathrm{Re}(w s) > 1$ for
$s \ge 1$ and $n \ge 1$. -/
theorem LSeriesSummable_cohenRamanujanSum_of_one_lt_re {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n)
    {w : ℂ} (hre : 1 < (w * (s : ℂ)).re) :
    LSeriesSummable (fun r ↦ cohenRamanujanSum s r (n : ℤ)) (w * (s : ℂ)) := by
  have hconv := (LSeriesSummable_powDvdSeq s n (w * (s : ℂ))).convolution
    (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hre)
  exact (LSeriesSummable_congr (w * (s : ℂ))
    fun {_} _ ↦ powDvdSeq_convolution_moebius hs hn _).mp hconv

/-- Absolute summability of the modulus-variable Cohen–Ramanujan Dirichlet series
$\sum_{r=1}^\infty c_r^s(n) / r^{w s}$ for $s \ge 1$, $n \ge 1$, and $\mathrm{Re}(w) > 1$. -/
theorem LSeriesSummable_cohenRamanujanSum {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) {w : ℂ}
    (hw : 1 < w.re) :
    LSeriesSummable (fun r ↦ cohenRamanujanSum s r (n : ℤ)) (w * (s : ℂ)) := by
  refine LSeriesSummable_cohenRamanujanSum_of_one_lt_re hs hn ?_
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  nlinarith

/-- **Modulus-variable Cohen–Ramanujan Dirichlet series** on the full half-plane
$\mathrm{Re}(w s) > 1$: for $s \ge 1$ and $n \ge 1$,
$\sum_{r=1}^\infty c_r^s(n) / r^{w s} = \sigma_{1 - w, s}^{\mathbb{C}}(n) / \zeta(w s)$. -/
theorem LSeries_cohenRamanujanSum_of_one_lt_re {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) {w : ℂ}
    (hre : 1 < (w * (s : ℂ)).re) :
    LSeries (fun r ↦ cohenRamanujanSum s r (n : ℤ)) (w * (s : ℂ)) =
      ArithmeticFunction.complexPowerSigma (1 - w) s n / riemannZeta (w * (s : ℂ)) := by
  have heq : (fun r ↦ cohenRamanujanSum s r (n : ℤ)) = powDvdSeq s n ⍟ ↗μ :=
    funext fun r ↦ (powDvdSeq_convolution_moebius hs hn r).symm
  have hmoeb : LSeries ↗μ (w * (s : ℂ)) = (riemannZeta (w * (s : ℂ)))⁻¹ :=
    eq_inv_of_mul_eq_one_right (LSeries_one_eq_riemannZeta hre ▸
      LSeries_one_mul_Lseries_moebius hre)
  rw [heq, LSeries_convolution' (LSeriesSummable_powDvdSeq s n (w * (s : ℂ)))
      (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hre),
    LSeries_powDvdSeq, hmoeb, div_eq_mul_inv]

/-- **Modulus-variable Cohen–Ramanujan Dirichlet series**: for $s \ge 1$, $n \ge 1$, and
$\mathrm{Re}(w) > 1$,
$\sum_{r=1}^\infty c_r^s(n) / r^{w s} = \sigma_{1 - w, s}^{\mathbb{C}}(n) / \zeta(w s)$. -/
theorem LSeries_cohenRamanujanSum {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) {w : ℂ} (hw : 1 < w.re) :
    LSeries (fun r ↦ cohenRamanujanSum s r (n : ℤ)) (w * (s : ℂ)) =
      ArithmeticFunction.complexPowerSigma (1 - w) s n / riemannZeta (w * (s : ℂ)) := by
  refine LSeries_cohenRamanujanSum_of_one_lt_re hs hn ?_
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  nlinarith

/-- Infinite-series (`∑'` over `ℕ+`) evaluation for real exponent $a$ with $(a + 1) s > 1$:
$\sigma_{-a, s}^{\mathbb{R}}(n) =
\zeta((a + 1) s) \sum_{r : \mathbb{N}_+} c_r^s(n) / r^{(a + 1) s}$. -/
theorem tsum_cohenRamanujanSum_div_rpow_of_one_lt {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) {a : ℝ}
    (ha : 1 < (a + 1) * (s : ℝ)) :
    ((ArithmeticFunction.realPowerSigma (-a) s n : ℝ) : ℂ) =
      riemannZeta ((((a + 1) * (s : ℝ) : ℝ) : ℂ)) *
        ∑' r : ℕ+, cohenRamanujanSum s r (n : ℤ) /
          (((r : ℕ) : ℂ) ^ (((a + 1) * (s : ℝ) : ℝ) : ℂ)) := by
  let w : ℂ := ((a + 1 : ℝ) : ℂ)
  have hws : w * (s : ℂ) = (((a + 1) * (s : ℝ) : ℝ) : ℂ) := by
    simp [w]
  have hre : 1 < (w * (s : ℂ)).re := by
    simpa [hws] using ha
  have hzeta0 : riemannZeta (w * (s : ℂ)) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hre
  have hL := LSeries_cohenRamanujanSum_of_one_lt_re hs hn hre
  have hhas : HasSum (fun r : ℕ+ ↦
      cohenRamanujanSum s r (n : ℤ) / (((r : ℕ) : ℂ) ^ (w * (s : ℂ))))
      (LSeries (fun r ↦ cohenRamanujanSum s r (n : ℤ)) (w * (s : ℂ))) := by
    have hLsum := (LSeriesSummable_cohenRamanujanSum_of_one_lt_re hs hn hre).LSeriesHasSum
    have hinj : Function.Injective (fun r : ℕ+ ↦ (r : ℕ)) := PNat.coe_injective
    have hsupp : ∀ k ∉ Set.range (fun r : ℕ+ ↦ (r : ℕ)),
        LSeries.term (fun r ↦ cohenRamanujanSum s r (n : ℤ)) (w * (s : ℂ)) k = 0 := by
      intro k hk
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · exact absurd ⟨⟨k, Nat.pos_of_ne_zero hk0⟩, rfl⟩ hk
    exact ((hinj.hasSum_iff hsupp).mpr hLsum).congr_fun fun r ↦ by
      simp [Function.comp_apply]
  rw [← hws, hhas.tsum_eq, hL, mul_div_cancel₀ _ hzeta0]
  rw [ArithmeticFunction.realPowerSigma_apply, ArithmeticFunction.complexPowerSigma_apply,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd1 : 1 ≤ d := Nat.one_le_of_mem_powDivisors hd
  have hds_pos : (0 : ℝ) < (d ^ s : ℕ) := Nat.cast_pos.mpr (pow_pos (by omega) s)
  rw [Complex.ofReal_cpow hds_pos.le, Complex.ofReal_natCast]
  congr 1
  simp [w]

/-- Infinite-series (`∑'` over `ℕ+`) evaluation for real exponent $a > 0$:
$\sigma_{-a, s}^{\mathbb{R}}(n) =
\zeta((a + 1) s) \sum_{r : \mathbb{N}_+} c_r^s(n) / r^{(a + 1) s}$. -/
theorem tsum_cohenRamanujanSum_div_rpow {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) :
    ((ArithmeticFunction.realPowerSigma (-a) s n : ℝ) : ℂ) =
      riemannZeta ((((a + 1) * (s : ℝ) : ℝ) : ℂ)) *
        ∑' r : ℕ+, cohenRamanujanSum s r (n : ℤ) /
          (((r : ℕ) : ℂ) ^ (((a + 1) * (s : ℝ) : ℝ) : ℂ)) := by
  refine tsum_cohenRamanujanSum_div_rpow_of_one_lt hs hn ?_
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  nlinarith

/-! ### Concrete Evaluation Examples -/

/-- Concrete evaluation $\sigma_{1, 2}(12) = 1^2 + 2^2 = 5$. -/
theorem powerSigma_one_two_twelve : ArithmeticFunction.powerSigma 1 2 12 = 5 := by
  decide

end Complex

end PaperLib
