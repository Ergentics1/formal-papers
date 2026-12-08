module

public import PaperLib.Combinatorics.Enumerative.FubiniPolynomial
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Two-Variable Higher-Order Fubini and Degenerate Fubini Polynomials

Algebraic definitions, boundary specializations, ring-homomorphism naturality, formal exponential
generating functions, convergent real exponential generating functions, and $\lambda \to 0$ limits
for two-variable higher-order Fubini polynomials $F_n^{(\alpha)}(x, y)$ and two-variable
higher-order degenerate Fubini polynomials $F_{n,\lambda}^{(\alpha)}(x, y)$ introduced by Kim,
Jang, Kwon, and Kim (2018), *Proc. Jangjeon Math. Soc.* 21(1), 5--22.

## Main declarations

- `Combinatorics.twoVarDegFubiniPoly`, `Combinatorics.twoVarFubiniPoly`: two-variable higher-order
  degenerate Fubini polynomials $F_{n,\lambda}^{(\alpha)}(x, y)$ and classical counterparts
  $F_n^{(\alpha)}(x, y)$ over an arbitrary commutative ring $A$.
- `Combinatorics.twoVarDegFubiniPoly_zero_left`, `Combinatorics.twoVarDegFubiniPoly_zero_fst`,
  `Combinatorics.twoVarDegFubiniPoly_zero_snd`, `Combinatorics.twoVarDegFubiniPoly_one_zero_snd`,
  `Combinatorics.twoVarDegFubiniPoly_natCast_zero_snd`: degeneracies and specializations.
- `RingHom.map_twoVarDegFubiniPoly`, `RingHom.map_twoVarFubiniPoly`: naturality under commutative
  ring homomorphisms.
- `PowerSeries.ascPochhammerSeries`, `PowerSeries.twoVarDegFubiniPoly_egf`,
  `PowerSeries.invOneSubPow_subst_degExp_mul_degExp`, `PowerSeries.twoVarFubiniPoly_egf`:
  rising-Pochhammer formal power series and formal exponential generating functions over any
  commutative $\mathbb{Q}$-algebra $R$.
- `Real.hasSum_twoVarDegFubiniPoly`, `Real.tsum_twoVarDegFubiniPoly`,
  `Real.hasSum_twoVarFubiniPoly`, `Real.tsum_twoVarFubiniPoly`,
  `Real.tendsto_twoVarDegFubiniPoly_zero`: convergent real exponential generating functions and
  the $\lambda \to 0$ limit.
- `Combinatorics.exists_twoVarFubini_witness`: non-vacuity, separation, and real
  generating-function witness.
-/

public section

/-! ### 1. Two-variable higher-order Fubini polynomials and specializations -/

namespace Combinatorics

open Finset Polynomial

variable {A : Type*} [CommRing A]

/-- Two-variable degenerate Fubini polynomial of order $\alpha$:
$$F_{n,\lambda}^{(\alpha)}(x, y) = \sum_{m=0}^{n} \binom{n}{m}
\left(\sum_{k=0}^{m} \langle \alpha \rangle_k S_{2,\lambda}(m, k) x^k\right)
(y)_{n - m, \lambda}$$
over a commutative ring $A$, where $\langle \alpha \rangle_k = \prod_{j=0}^{k-1} (\alpha + j)$
is `(ascPochhammer A k).eval alpha`. -/
@[expose] noncomputable def twoVarDegFubiniPoly (lam alpha x y : A) (n : ℕ) : A :=
  ∑ m ∈ Finset.range (n + 1), (n.choose m : A) *
    (∑ k ∈ Finset.range (m + 1),
      (ascPochhammer A k).eval alpha * degenerateStirlingSecond lam m k * x ^ k) *
    degenerateDescFactorial lam y (n - m)

/-- Unfolding identity for `Combinatorics.twoVarDegFubiniPoly`. -/
theorem twoVarDegFubiniPoly_def (lam alpha x y : A) (n : ℕ) :
    twoVarDegFubiniPoly lam alpha x y n = ∑ m ∈ Finset.range (n + 1), (n.choose m : A) *
      (∑ k ∈ Finset.range (m + 1),
        (ascPochhammer A k).eval alpha * degenerateStirlingSecond lam m k * x ^ k) *
      degenerateDescFactorial lam y (n - m) := rfl

/-- Two-variable classical Fubini polynomial of order $\alpha$:
$$F_n^{(\alpha)}(x, y) = \sum_{m=0}^{n} \binom{n}{m}
\left(\sum_{k=0}^{m} \langle \alpha \rangle_k \genfrac{\{}{\}}{0pt}{}{m}{k} x^k\right)
y^{n - m}$$
over a commutative ring $A$. -/
@[expose] noncomputable def twoVarFubiniPoly (alpha x y : A) (n : ℕ) : A :=
  ∑ m ∈ Finset.range (n + 1), (n.choose m : A) *
    (∑ k ∈ Finset.range (m + 1),
      (ascPochhammer A k).eval alpha * (m.stirlingSecond k : A) * x ^ k) *
    y ^ (n - m)

/-- Unfolding identity for `Combinatorics.twoVarFubiniPoly`. -/
theorem twoVarFubiniPoly_def (alpha x y : A) (n : ℕ) :
    twoVarFubiniPoly alpha x y n = ∑ m ∈ Finset.range (n + 1), (n.choose m : A) *
      (∑ k ∈ Finset.range (m + 1),
        (ascPochhammer A k).eval alpha * (m.stirlingSecond k : A) * x ^ k) *
      y ^ (n - m) := rfl

/-- At $\lambda = 0$, $F_{n,0}^{(\alpha)}(x, y) = F_n^{(\alpha)}(x, y)$. -/
@[simp, grind =] theorem twoVarDegFubiniPoly_zero_left (alpha x y : A) (n : ℕ) :
    twoVarDegFubiniPoly (0 : A) alpha x y n = twoVarFubiniPoly alpha x y n := by
  simp [twoVarDegFubiniPoly_def, twoVarFubiniPoly_def]

/-- Degree-zero evaluation $F_{0,\lambda}^{(\alpha)}(x, y) = 1$. -/
@[simp, grind =] theorem twoVarDegFubiniPoly_zero (lam alpha x y : A) :
    twoVarDegFubiniPoly lam alpha x y 0 = 1 := by simp [twoVarDegFubiniPoly_def]

/-- Degree-zero evaluation $F_0^{(\alpha)}(x, y) = 1$. -/
@[simp, grind =] theorem twoVarFubiniPoly_zero (alpha x y : A) :
    twoVarFubiniPoly alpha x y 0 = 1 := by simp [twoVarFubiniPoly_def]

/-- Specialization at $x = 0$: $F_{n,\lambda}^{(\alpha)}(0, y) = (y)_{n,\lambda}$. -/
@[simp, grind =] theorem twoVarDegFubiniPoly_zero_fst (lam alpha y : A) (n : ℕ) :
    twoVarDegFubiniPoly lam alpha 0 y n = degenerateDescFactorial lam y n := by
  rw [twoVarDegFubiniPoly_def, Finset.sum_range_succ']
  have htail : ∑ m ∈ Finset.range n, (n.choose (m + 1) : A) *
      (∑ k ∈ Finset.range (m + 2),
        (ascPochhammer A k).eval alpha * degenerateStirlingSecond lam (m + 1) k * (0 : A) ^ k) *
      degenerateDescFactorial lam y (n - (m + 1)) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by rw [Finset.sum_range_succ']; simp
  rw [htail, zero_add]; simp

/-- Classical specialization at $x = 0$: $F_n^{(\alpha)}(0, y) = y^n$. -/
@[simp, grind =] theorem twoVarFubiniPoly_zero_fst (alpha y : A) (n : ℕ) :
    twoVarFubiniPoly alpha 0 y n = y ^ n := by
  have h := twoVarDegFubiniPoly_zero_fst (0 : A) alpha y n
  rwa [twoVarDegFubiniPoly_zero_left, degenerateDescFactorial_zero_left] at h

/-- Specialization at $y = 0$:
$F_{n,\lambda}^{(\alpha)}(x, 0) =
\sum_{k=0}^{n} \langle \alpha \rangle_k S_{2,\lambda}(n, k) x^k$. -/
@[grind =] theorem twoVarDegFubiniPoly_zero_snd (lam alpha x : A) (n : ℕ) :
    twoVarDegFubiniPoly lam alpha x 0 n = ∑ k ∈ Finset.range (n + 1),
      (ascPochhammer A k).eval alpha * degenerateStirlingSecond lam n k * x ^ k := by
  rw [twoVarDegFubiniPoly_def, Finset.sum_range_succ]
  have hfront : ∑ m ∈ Finset.range n, (n.choose m : A) *
      (∑ k ∈ Finset.range (m + 1),
        (ascPochhammer A k).eval alpha * degenerateStirlingSecond lam m k * x ^ k) *
      degenerateDescFactorial lam 0 (n - m) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmn : m < n := Finset.mem_range.mp hm
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - m ≠ 0)
    rw [hd, degenerateDescFactorial_zero_arg_succ, mul_zero]
  rw [hfront, zero_add]; simp

/-- Classical specialization at $y = 0$:
$F_n^{(\alpha)}(x, 0) =
\sum_{k=0}^{n} \langle \alpha \rangle_k \genfrac{\{}{\}}{0pt}{}{n}{k} x^k$. -/
@[grind =] theorem twoVarFubiniPoly_zero_snd (alpha x : A) (n : ℕ) :
    twoVarFubiniPoly alpha x 0 n = ∑ k ∈ Finset.range (n + 1),
      (ascPochhammer A k).eval alpha * (n.stirlingSecond k : A) * x ^ k := by
  have h := twoVarDegFubiniPoly_zero_snd (0 : A) alpha x n
  rw [twoVarDegFubiniPoly_zero_left] at h
  simpa only [degenerateStirlingSecond_zero_left] using h

/-- At $\alpha = 1, y = 0$, $F_{n,\lambda}^{(1)}(x, 0) = F_{n,\lambda}(x)$. -/
@[simp] theorem twoVarDegFubiniPoly_one_zero_snd (lam x : A) (n : ℕ) :
    twoVarDegFubiniPoly lam 1 x 0 n = degenerateFubiniPoly lam x n := by
  rw [twoVarDegFubiniPoly_zero_snd, degenerateFubiniPoly_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [ascPochhammer_eval_one]

/-- At $\alpha = 1, y = 0$, $F_n^{(1)}(x, 0) = F_n(x)$. -/
@[simp] theorem twoVarFubiniPoly_one_zero_snd (x : A) (n : ℕ) :
    twoVarFubiniPoly 1 x 0 n = fubiniPoly x n := by
  have h := twoVarDegFubiniPoly_one_zero_snd (0 : A) x n
  rwa [twoVarDegFubiniPoly_zero_left, degenerateFubiniPoly_zero_left] at h

/-- For natural-number order $r : \mathbb{N}$ and $y = 0$,
$F_{n,\lambda}^{(r)}(x, 0) = F_{n,\lambda}^{(r)}(x)$. -/
theorem twoVarDegFubiniPoly_natCast_zero_snd (r : ℕ) (lam x : A) (n : ℕ) :
    twoVarDegFubiniPoly lam (r : A) x 0 n = degenerateFubiniPolyOrder r lam x n := by
  rw [twoVarDegFubiniPoly_zero_snd, degenerateFubiniPolyOrder_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ascPochhammer_nat_eq_natCast_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast; rw [Nat.add_comm r k]; ring

end Combinatorics

/-! ### 2. Ring-homomorphism naturality -/

/-- Ring homomorphisms preserve `Combinatorics.twoVarDegFubiniPoly`. -/
theorem RingHom.map_twoVarDegFubiniPoly {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (lam alpha x y : A) (n : ℕ) :
    f (Combinatorics.twoVarDegFubiniPoly lam alpha x y n) =
      Combinatorics.twoVarDegFubiniPoly (f lam) (f alpha) (f x) (f y) n := by
  simp only [Combinatorics.twoVarDegFubiniPoly_def, map_sum, map_mul, map_pow, map_natCast,
    RingHom.map_degenerateStirlingSecond, RingHom.map_degenerateDescFactorial]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← ascPochhammer_map f k, Polynomial.eval_map_apply]

/-- Ring homomorphisms preserve `Combinatorics.twoVarFubiniPoly`. -/
theorem RingHom.map_twoVarFubiniPoly {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (alpha x y : A) (n : ℕ) :
    f (Combinatorics.twoVarFubiniPoly alpha x y n) =
      Combinatorics.twoVarFubiniPoly (f alpha) (f x) (f y) n := by
  have h := RingHom.map_twoVarDegFubiniPoly f 0 alpha x y n
  simpa only [map_zero, Combinatorics.twoVarDegFubiniPoly_zero_left] using h

/-! ### 3. Rising-Pochhammer power series and formal exponential generating functions -/

namespace PowerSeries

open Finset Polynomial
open scoped PowerSeries

/-- Rising-Pochhammer formal power series
$\sum_{k=0}^{\infty} \langle \alpha \rangle_k \frac{X^k}{k!} \in R\llbracket X \rrbracket$,
representing $(1 - X)^{-\alpha}$ over any commutative $\mathbb{Q}$-algebra $R$. -/
@[expose] noncomputable def ascPochhammerSeries (R : Type*) [CommRing R] [Algebra ℚ R]
    (alpha : R) : R⟦X⟧ :=
  PowerSeries.mk fun k ↦ algebraMap ℚ R (1 / (k.factorial : ℚ)) * (ascPochhammer R k).eval alpha

/-- Coefficient formula for `PowerSeries.ascPochhammerSeries`. -/
@[simp, grind =] theorem coeff_ascPochhammerSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (alpha : R) (k : ℕ) :
    PowerSeries.coeff k (ascPochhammerSeries R alpha) =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) * (ascPochhammer R k).eval alpha :=
  PowerSeries.coeff_mk _ _

/-- Constant coefficient of `PowerSeries.ascPochhammerSeries`. -/
@[simp] theorem constantCoeff_ascPochhammerSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (alpha : R) : PowerSeries.constantCoeff (ascPochhammerSeries R alpha) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_ascPochhammerSeries]; simp

/-- For natural-number order $r : \mathbb{N}$, `PowerSeries.ascPochhammerSeries R r` equals
`(PowerSeries.invOneSubPow R r).val`. -/
theorem ascPochhammerSeries_natCast {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℕ) :
    ascPochhammerSeries R (r : R) = (PowerSeries.invOneSubPow R r).val := by
  ext k
  rw [coeff_ascPochhammerSeries, ascPochhammer_nat_eq_natCast_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  rw [← mul_assoc, mul_comm (algebraMap ℚ R (1 / (k.factorial : ℚ))) (k.factorial : R),
    ← map_natCast (algebraMap ℚ R) k.factorial, ← map_mul,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one, one_mul]
  cases r with
  | zero =>
    rw [PowerSeries.invOneSubPow_zero, Units.val_one, PowerSeries.coeff_one]; cases k <;> simp
  | succ r =>
    rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
      show r + 1 + k - 1 = r + k by omega, Nat.choose_symm_add]

/-- Formal exponential generating series for two-variable higher-order degenerate Fubini
polynomials
$\bigl(1 - x(e_\lambda(X) - 1)\bigr)^{-\alpha} e_\lambda^y(X) =
\sum_{n=0}^{\infty} F_{n,\lambda}^{(\alpha)}(x, y) \frac{X^n}{n!}$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem twoVarDegFubiniPoly_egf {R : Type*} [CommRing R] [Algebra ℚ R] (lam alpha x y : R) :
    (ascPochhammerSeries R alpha).subst (PowerSeries.C x * (PowerSeries.degExp lam 1 - 1)) *
        PowerSeries.degExp lam y =
      PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) *
        Combinatorics.twoVarDegFubiniPoly lam alpha x y n := by
  let u : R⟦X⟧ := PowerSeries.C x * (PowerSeries.degExp lam 1 - 1)
  have hu : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [u])
  have hleft : (ascPochhammerSeries R alpha).subst u = PowerSeries.mk fun m ↦
      algebraMap ℚ R (1 / (m.factorial : ℚ)) *
        Combinatorics.twoVarDegFubiniPoly lam alpha x 0 m := by
    ext m
    rw [PowerSeries.coeff_subst' hu, PowerSeries.coeff_mk,
      Combinatorics.twoVarDegFubiniPoly_zero_snd]
    have hpow : ∀ k : ℕ, PowerSeries.coeff m (u ^ k) =
        x ^ k * ((k.factorial : R) * (algebraMap ℚ R (1 / (m.factorial : ℚ)) *
          degenerateStirlingSecond lam m k)) := fun k ↦ by
      rw [show u ^ k = PowerSeries.C (x ^ k) *
          (PowerSeries.C (k.factorial : R) * PowerSeries.degStirlingSecondPow R lam k) by
        simp [u, mul_pow, ← map_pow, PowerSeries.degExp_one_sub_one_pow,
          PowerSeries.smul_eq_C_mul],
        PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_degStirlingSecondPow]
    have hfin : (fun k : ℕ ↦ PowerSeries.coeff k (ascPochhammerSeries R alpha) •
        PowerSeries.coeff m (u ^ k)).support ⊆ (Finset.range (m + 1) : Set ℕ) := fun k hk ↦ by
      rw [Function.mem_support] at hk; rw [Finset.mem_coe, Finset.mem_range]; by_contra hmk
      exact hk (by simp [hpow k, degenerateStirlingSecond_eq_zero_of_lt lam (by omega : m < k)])
    rw [finsum_eq_sum_of_support_subset _ hfin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfac : algebraMap ℚ R (1 / (k.factorial : ℚ)) * (k.factorial : R) = 1 := by
      rw [← map_natCast (algebraMap ℚ R), ← map_mul,
        one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one]
    rw [smul_eq_mul, coeff_ascPochhammerSeries, hpow k]
    linear_combination ((ascPochhammer R k).eval alpha * x ^ k *
      (algebraMap ℚ R (1 / (m.factorial : ℚ)) * degenerateStirlingSecond lam m k)) * hfac
  rw [hleft]; ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_mk, Combinatorics.twoVarDegFubiniPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_degExp, Algebra.smul_def,
    Combinatorics.twoVarDegFubiniPoly_zero_snd]
  have hq : algebraMap ℚ R (1 / (m.factorial : ℚ)) *
        algebraMap ℚ R ((n - m).factorial : ℚ)⁻¹ =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * (n.choose m : R) := by
    have hch : (n.choose m : ℚ) * (m.factorial : ℚ) * ((n - m).factorial : ℚ) =
        (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmn
    rw [← map_natCast (algebraMap ℚ R) (n.choose m), ← map_mul, ← map_mul]
    congr 1; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - m)),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]; linarith
  calc algebraMap ℚ R (1 / (m.factorial : ℚ)) *
          (∑ k ∈ Finset.range (m + 1),
            (ascPochhammer R k).eval alpha * degenerateStirlingSecond lam m k * x ^ k) *
        (algebraMap ℚ R ((n - m).factorial : ℚ)⁻¹ * degenerateDescFactorial lam y (n - m))
      = (algebraMap ℚ R (1 / (m.factorial : ℚ)) *
          algebraMap ℚ R ((n - m).factorial : ℚ)⁻¹) *
          ((∑ k ∈ Finset.range (m + 1),
            (ascPochhammer R k).eval alpha * degenerateStirlingSecond lam m k * x ^ k) *
            degenerateDescFactorial lam y (n - m)) := by ring
    _ = _ := by rw [hq]; ring

/-- Natural-number order form of the formal generating series via `PowerSeries.invOneSubPow`:
`(invOneSubPow R r).val.subst (C x * (degExp lam 1 - 1)) * degExp lam y` is the formal EGF of
$F_{n,\lambda}^{(r)}(x, y)$. -/
theorem invOneSubPow_subst_degExp_mul_degExp {R : Type*} [CommRing R] [Algebra ℚ R]
    (r : ℕ) (lam x y : R) :
    (PowerSeries.invOneSubPow R r).val.subst (PowerSeries.C x * (PowerSeries.degExp lam 1 - 1)) *
        PowerSeries.degExp lam y =
      PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) *
        Combinatorics.twoVarDegFubiniPoly lam (r : R) x y n := by
  rw [← ascPochhammerSeries_natCast, twoVarDegFubiniPoly_egf]

/-- Classical formal exponential generating series for two-variable higher-order Fubini
polynomials:
$(1 - x(e^X - 1))^{-\alpha} e^{yX} = \sum_{n=0}^{\infty} F_n^{(\alpha)}(x, y) \frac{X^n}{n!}$. -/
theorem twoVarFubiniPoly_egf {R : Type*} [CommRing R] [Algebra ℚ R] (alpha x y : R) :
    (ascPochhammerSeries R alpha).subst (PowerSeries.C x * (PowerSeries.exp R - 1)) *
        PowerSeries.rescale y (PowerSeries.exp R) =
      PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) *
        Combinatorics.twoVarFubiniPoly alpha x y n := by
  simpa [PowerSeries.degExp_zero_left, PowerSeries.rescale_one] using
    twoVarDegFubiniPoly_egf (0 : R) alpha x y

end PowerSeries

/-! ### 4. Convergent real exponential generating functions and λ → 0 limit -/

namespace Real

open Finset
open scoped Topology

private lemma abs_degenerateDescFactorial_le (lam x : ℝ) (k : ℕ) :
    |degenerateDescFactorial lam x k| ≤ degenerateDescFactorial (-|lam|) |x| k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [degenerateDescFactorial_succ, degenerateDescFactorial_succ, abs_mul]
    refine mul_le_mul ih ?_ (abs_nonneg _) (Finset.prod_nonneg fun j _ ↦ ?_)
    · calc |x - (k : ℝ) * lam| ≤ |x| + |-(k : ℝ) * lam| := by
              simpa [sub_eq_add_neg] using abs_add_le x (-(k : ℝ) * lam)
          _ = |x| - (k : ℝ) * (-|lam|) := by
              rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]; ring
    · have : 0 ≤ (j : ℝ) * |lam| := by positivity
      linarith [abs_nonneg x]

private lemma degenerateStirlingSecond_nonneg_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) (n k : ℕ) :
    0 ≤ degenerateStirlingSecond lam n k := by
  refine Finset.sum_nonneg fun m _ ↦ mul_nonneg ?_ (Nat.cast_nonneg _)
  rw [degenerateStirlingFirst_def, Nat.signedStirlingFirst_def]; push_cast
  rw [mul_assoc, mul_comm (n.stirlingFirst m : ℝ), ← mul_assoc,
    show (-1 : ℝ) ^ (n - m) * lam ^ (n - m) = (-lam) ^ (n - m) by rw [← mul_pow]; congr 1; ring]
  exact mul_nonneg (pow_nonneg (neg_nonneg.mpr hlam) _) (Nat.cast_nonneg _)

private lemma abs_degenerateStirlingSecond_le (lam : ℝ) (n k : ℕ) :
    |degenerateStirlingSecond lam n k| ≤ degenerateStirlingSecond (-|lam|) n k := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [degenerateStirlingFirst_def, degenerateStirlingFirst_def, Nat.signedStirlingFirst_def]
  push_cast
  have hneg : ((-1 : ℝ) ^ (n - m) * (n.stirlingFirst m : ℝ)) * (-|lam|) ^ (n - m) =
      (n.stirlingFirst m : ℝ) * |lam| ^ (n - m) := by
    rw [neg_pow |lam|, mul_comm ((-1 : ℝ) ^ (n - m)) (|lam| ^ (n - m))]
    have hsq : (-1 : ℝ) ^ (n - m) * (-1 : ℝ) ^ (n - m) = 1 := by rw [← mul_pow]; simp
    linear_combination (n.stirlingFirst m : ℝ) * |lam| ^ (n - m) * hsq
  rw [hneg, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _), abs_pow]

private lemma hasSum_degStirlingSecond_div_factorial (lam : ℝ) (k : ℕ) {t : ℝ}
    (ht : |lam * t| < 1) :
    HasSum (fun n : ℕ ↦ degenerateStirlingSecond lam n k * (t ^ n / (n.factorial : ℝ)))
      ((Real.degenerateExp lam 1 t - 1) ^ k / (k.factorial : ℝ)) := by
  have hpos : 0 < 1 + lam * t := by linarith [(abs_lt.mp ht).1]
  have hdegpow : ∀ j : ℕ, (Real.degenerateExp lam 1 t) ^ j = Real.degenerateExp lam (j : ℝ) t :=
    fun j ↦ by induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, ih, ← Real.degenerateExp_add _ _ _ hpos, Nat.cast_succ]
  have hsum : HasSum (fun n : ℕ ↦ (k.factorial : ℝ) * (degenerateStirlingSecond lam n k *
        (t ^ n / (n.factorial : ℝ)))) ((Real.degenerateExp lam 1 t - 1) ^ k) := by
    rw [show (fun n : ℕ ↦ (k.factorial : ℝ) * (degenerateStirlingSecond lam n k *
          (t ^ n / (n.factorial : ℝ)))) = fun n ↦ ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) * (degenerateDescFactorial lam (j : ℝ) n *
          (t ^ n / (n.factorial : ℝ))) from funext fun n ↦ by
      simp_rw [← mul_assoc]; rw [← Finset.sum_mul,
        ← factorial_mul_degenerateStirlingSecond_eq_sum lam n k, mul_assoc],
      show (Real.degenerateExp lam 1 t - 1) ^ k = ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) * Real.degenerateExp lam (j : ℝ) t by
      rw [sub_eq_add_neg, add_pow]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hdegpow]; ring]
    exact hasSum_sum fun j _ ↦ (Real.hasSum_degenerateExp ht).mul_left _
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  simpa [mul_div_cancel_left₀ _ hk0] using hsum.div_const (k.factorial : ℝ)

private lemma abs_degExp_sub_one_le (lam t : ℝ) (ht : |lam * t| < 1) :
    |Real.degenerateExp lam 1 t - 1| ≤ Real.degenerateExp (-|lam|) 1 |t| - 1 := by
  have h1 := hasSum_degStirlingSecond_div_factorial lam 1 ht
  have h2 := hasSum_degStirlingSecond_div_factorial (-|lam|) 1 (t := |t|)
    (by simpa [abs_mul] using ht)
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h1 h2
  calc |Real.degenerateExp lam 1 t - 1|
      = ‖∑' n : ℕ, degenerateStirlingSecond lam n 1 * (t ^ n / (n.factorial : ℝ))‖ := by
          rw [h1.tsum_eq, Real.norm_eq_abs]
    _ ≤ ∑' n : ℕ, ‖degenerateStirlingSecond lam n 1 * (t ^ n / (n.factorial : ℝ))‖ :=
          norm_tsum_le_tsum_norm h1.summable.norm
    _ ≤ ∑' n : ℕ, degenerateStirlingSecond (-|lam|) n 1 * (|t| ^ n / (n.factorial : ℝ)) :=
          (h1.summable.norm).tsum_le_tsum (fun n ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
              abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
            exact mul_le_mul_of_nonneg_right (abs_degenerateStirlingSecond_le lam n 1)
              (by positivity)) h2.summable
    _ = Real.degenerateExp (-|lam|) 1 |t| - 1 := h2.tsum_eq

private lemma ascPochhammer_eval_nonneg (a : ℝ) (k : ℕ) : 0 ≤ (ascPochhammer ℝ k).eval |a| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast]
    exact mul_nonneg ih (add_nonneg (abs_nonneg a) (Nat.cast_nonneg _))

private lemma abs_ascPochhammer_eval_le (a : ℝ) (k : ℕ) :
    |(ascPochhammer ℝ k).eval a| ≤ (ascPochhammer ℝ k).eval |a| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast, abs_mul]
    refine mul_le_mul ih ?_ (abs_nonneg _) (ascPochhammer_eval_nonneg a k)
    calc |a + (k : ℝ)| ≤ |a| + |(k : ℝ)| := abs_add_le _ _
      _ = |a| + (k : ℝ) := by rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]

private lemma hasSum_ascPochhammer_mul_degExp_sub_one (lam a x t : ℝ)
    (hx : |x * (Real.degenerateExp lam 1 t - 1)| < 1) :
    HasSum (fun k : ℕ ↦ (ascPochhammer ℝ k).eval a * x ^ k *
        ((Real.degenerateExp lam 1 t - 1) ^ k / (k.factorial : ℝ)))
      ((1 - x * (Real.degenerateExp lam 1 t - 1)) ^ (-a)) := by
  have hch : ∀ k : ℕ, (k.factorial : ℝ) * Ring.choose (-a) k =
      (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval a := fun k ↦ by
    rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
    have hneg := ascPochhammer_eval_neg_eq_descPochhammer (R := ℝ) (-a) k
    simp only [neg_neg] at hneg
    rw [hneg, ← mul_assoc, ← pow_add, show k + k = 2 * k by omega, pow_mul]; norm_num
    clear hneg; induction k with
    | zero => simp
    | succ k ih =>
      rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
        Polynomial.eval_mul, ih, Polynomial.smeval_sub, Polynomial.smeval_X,
        Polynomial.smeval_natCast]; simp
  let u : ℝ := x * (Real.degenerateExp lam 1 t - 1)
  have hbin := Real.hasSum_choose_mul_pow (a := -a) (x := -u) (by simpa [u] using hx)
  rw [show (1 + -u : ℝ) = 1 - u by ring] at hbin
  refine hbin.congr_fun fun k ↦ ?_
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [mul_assoc, show x ^ k * ((Real.degenerateExp lam 1 t - 1) ^ k / (k.factorial : ℝ)) =
      u ^ k / (k.factorial : ℝ) by dsimp only [u]; rw [mul_pow]; ring,
    ← mul_div_assoc, mul_div_right_comm, neg_pow u k, div_mul_eq_mul_div, div_eq_iff hk0]
  have h1 : (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval a) =
      (ascPochhammer ℝ k).eval a := by
    rw [← mul_assoc, ← pow_add, show k + k = 2 * k by omega, pow_mul]; norm_num
  rw [← h1, ← hch]; ring

private lemma tsum_degStirling_row (c : ℕ → ℝ) (lam : ℝ) (n : ℕ) :
    ∑' k : ℕ, c k * degenerateStirlingSecond lam n k =
      ∑ k ∈ Finset.range (n + 1), c k * degenerateStirlingSecond lam n k :=
  tsum_eq_sum fun k hk ↦ by
    rw [degenerateStirlingSecond_eq_zero_of_lt lam (by simp only [Finset.mem_range] at hk; omega),
      mul_zero]

private lemma hasSum_twoVarDegFubiniPoly_zero_snd (lam alpha x : ℝ) {t : ℝ}
    (ht : |lam * t| < 1) (hx : |x| * (Real.degenerateExp (-|lam|) 1 |t| - 1) < 1) :
    HasSum (fun n : ℕ ↦
        Combinatorics.twoVarDegFubiniPoly lam alpha x 0 n * (t ^ n / (n.factorial : ℝ)))
      ((1 - x * (Real.degenerateExp lam 1 t - 1)) ^ (-alpha)) ∧
    Summable (fun n : ℕ ↦
        ‖Combinatorics.twoVarDegFubiniPoly lam alpha x 0 n * (t ^ n / (n.factorial : ℝ))‖) := by
  let mu : ℝ := -|lam|; let u : ℝ := x * (Real.degenerateExp lam 1 t - 1)
  let v : ℝ := |x| * (Real.degenerateExp mu 1 |t| - 1)
  have hmu : |mu * (|t|)| < 1 := by simpa [mu, abs_mul] using ht
  have hv_lt : |v| < 1 := by
    have h2 := hasSum_degStirlingSecond_div_factorial mu 1 (t := |t|) hmu
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h2
    have hge : 0 ≤ Real.degenerateExp mu 1 |t| - 1 := by
      rw [← h2.tsum_eq]; exact tsum_nonneg fun n ↦ mul_nonneg
        (degenerateStirlingSecond_nonneg_of_nonpos (neg_nonpos.mpr (abs_nonneg lam)) n 1)
        (by positivity)
    rwa [abs_of_nonneg (mul_nonneg (abs_nonneg x) hge)]
  have hu_lt : |u| < 1 := lt_of_le_of_lt (by
    rw [show |u| = |x| * |Real.degenerateExp lam 1 t - 1| from abs_mul _ _]
    exact mul_le_mul_of_nonneg_left (abs_degExp_sub_one_le lam t ht) (abs_nonneg x)) hx
  let f : ℕ × ℕ → ℝ := fun p ↦ (ascPochhammer ℝ p.1).eval alpha * x ^ p.1 *
    (degenerateStirlingSecond lam p.2 p.1 * (t ^ p.2 / (p.2.factorial : ℝ)))
  let g : ℕ × ℕ → ℝ := fun p ↦ (ascPochhammer ℝ p.1).eval |alpha| * |x| ^ p.1 *
    (degenerateStirlingSecond mu p.2 p.1 * (|t| ^ p.2 / (p.2.factorial : ℝ)))
  have hg_col : ∀ k : ℕ, HasSum (fun n ↦ g (k, n)) ((ascPochhammer ℝ k).eval |alpha| * |x| ^ k *
      ((Real.degenerateExp mu 1 |t| - 1) ^ k / (k.factorial : ℝ))) := fun k ↦
    (hasSum_degStirlingSecond_div_factorial mu k hmu).mul_left _
  have hg_outer : HasSum (fun k : ℕ ↦ ∑' n, g (k, n)) ((1 - v) ^ (-|alpha|)) :=
    (hasSum_ascPochhammer_mul_degExp_sub_one mu |alpha| |x| |t| hv_lt).congr_fun
      fun k ↦ (hg_col k).tsum_eq
  have hg_sum : Summable g := (summable_prod_of_nonneg fun p ↦
    mul_nonneg (mul_nonneg (ascPochhammer_eval_nonneg alpha p.1) (pow_nonneg (abs_nonneg x) _))
      (mul_nonneg (degenerateStirlingSecond_nonneg_of_nonpos
        (neg_nonpos.mpr (abs_nonneg lam)) _ _) (by positivity))).mpr
    ⟨fun k ↦ (hg_col k).summable, hg_outer.summable⟩
  have hf_bound : ∀ p : ℕ × ℕ, ‖f p‖ ≤ g p := fun p ↦ by
    dsimp only [f, g, mu]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_div, abs_pow,
      abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (abs_ascPochhammer_eval_le alpha p.1)
        (pow_nonneg (abs_nonneg x) _))
      (mul_le_mul_of_nonneg_right (abs_degenerateStirlingSecond_le lam p.2 p.1) (by positivity))
      (by positivity) (mul_nonneg (ascPochhammer_eval_nonneg alpha p.1)
        (pow_nonneg (abs_nonneg x) _))
  have hf_sum : Summable f := Summable.of_norm_bounded hg_sum hf_bound
  have hf_col : ∀ k : ℕ, HasSum (fun n ↦ f (k, n)) ((ascPochhammer ℝ k).eval alpha * x ^ k *
      ((Real.degenerateExp lam 1 t - 1) ^ k / (k.factorial : ℝ))) := fun k ↦
    (hasSum_degStirlingSecond_div_factorial lam k ht).mul_left _
  have hf_outer : HasSum (fun k : ℕ ↦ ∑' n, f (k, n)) ((1 - u) ^ (-alpha)) :=
    (hasSum_ascPochhammer_mul_degExp_sub_one lam alpha x t hu_lt).congr_fun
      fun k ↦ (hf_col k).tsum_eq
  have hrow : ∀ n : ℕ, ∑' k : ℕ, f (k, n) =
      Combinatorics.twoVarDegFubiniPoly lam alpha x 0 n * (t ^ n / (n.factorial : ℝ)) := fun n ↦ by
    have h1 : (fun k ↦ f (k, n)) = fun k ↦ ((ascPochhammer ℝ k).eval alpha * x ^ k *
        (t ^ n / (n.factorial : ℝ))) * degenerateStirlingSecond lam n k := funext fun k ↦ by
      dsimp only [f]; ring
    rw [h1, tsum_degStirling_row, Combinatorics.twoVarDegFubiniPoly_zero_snd, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hcomm := hf_sum.tsum_comm' (fun k ↦ (hf_col k).summable)
    (fun n ↦ hf_sum.prod_symm.prod_factor n)
  have hprod := hf_sum.prod_symm.prod.hasSum
  simp only [Prod.swap_prod_mk] at hprod; rw [hcomm, hf_outer.tsum_eq] at hprod
  refine ⟨hprod.congr_fun fun n ↦ (hrow n).symm,
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa [Prod.swap_prod_mk] using hg_sum.prod_symm.prod)⟩
  have hfg : (fun k ↦ g (k, n)) = fun k ↦ ((ascPochhammer ℝ k).eval |alpha| * |x| ^ k *
      (|t| ^ n / (n.factorial : ℝ))) * degenerateStirlingSecond mu n k := funext fun k ↦ by
    dsimp only [g]; ring
  rw [← hrow n, Real.norm_eq_abs, tsum_eq_sum (s := Finset.range (n + 1)), hfg,
    tsum_degStirling_row]
  · refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [← congrFun hfg k]; simpa [Real.norm_eq_abs] using hf_bound (k, n)
  · intro k hk; dsimp only [f]
    rw [degenerateStirlingSecond_eq_zero_of_lt lam (by simp only [Finset.mem_range] at hk; omega),
      zero_mul, mul_zero]

/-- Convergent real exponential generating function for two-variable higher-order degenerate Fubini
polynomials: whenever $|\lambda t| < 1$ and $|x| (e_{-|\lambda|}(|t|) - 1) < 1$,
$\sum_{n=0}^{\infty} F_{n,\lambda}^{(\alpha)}(x, y) \frac{t^n}{n!} =
\bigl(1 - x(e_\lambda(t) - 1)\bigr)^{-\alpha} e_\lambda^y(t)$. -/
theorem hasSum_twoVarDegFubiniPoly (lam alpha x y : ℝ) {t : ℝ} (ht : |lam * t| < 1)
    (hx : |x| * (Real.degenerateExp (-|lam|) 1 |t| - 1) < 1) :
    HasSum (fun n : ℕ ↦
        Combinatorics.twoVarDegFubiniPoly lam alpha x y n * (t ^ n / (n.factorial : ℝ)))
      ((1 - x * (Real.degenerateExp lam 1 t - 1)) ^ (-alpha) *
        Real.degenerateExp lam y t) := by
  let a : ℕ → ℝ := fun m ↦
    Combinatorics.twoVarDegFubiniPoly lam alpha x 0 m * (t ^ m / (m.factorial : ℝ))
  let b : ℕ → ℝ := fun j ↦ degenerateDescFactorial lam y j * (t ^ j / (j.factorial : ℝ))
  obtain ⟨ha_sum, ha_norm⟩ := hasSum_twoVarDegFubiniPoly_zero_snd lam alpha x ht hx
  have hb_sum : HasSum b (Real.degenerateExp lam y t) := Real.hasSum_degenerateExp ht
  have hb_norm : Summable fun j ↦ ‖b j‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      (Real.hasSum_degenerateExp (lam := -|lam|) (x := |y|) (t := |t|)
        (by simpa [abs_mul] using ht)).summable
    dsimp only [b]; rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    exact mul_le_mul_of_nonneg_right (abs_degenerateDescFactorial_le lam y j) (by positivity)
  have hhas : HasSum (fun n ↦ ∑ m ∈ Finset.range (n + 1), a m * b (n - m))
      ((1 - x * (Real.degenerateExp lam 1 t - 1)) ^ (-alpha) * Real.degenerateExp lam y t) := by
    rw [← ha_sum.tsum_eq, ← hb_sum.tsum_eq,
      tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha_norm hb_norm]
    exact (hasSum_sum_range_mul_of_summable_norm ha_norm hb_norm).summable.hasSum
  refine hhas.congr_fun fun n ↦ ?_
  symm; rw [Combinatorics.twoVarDegFubiniPoly_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  dsimp only [a, b]; rw [Combinatorics.twoVarDegFubiniPoly_zero_snd]
  have hch : (n.choose m : ℝ) * (m.factorial : ℝ) * ((n - m).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmn
  have hq : (1 : ℝ) / ((m.factorial : ℝ) * ((n - m).factorial : ℝ)) =
      (n.choose m : ℝ) / (n.factorial : ℝ) := by
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - m)),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]; linarith
  calc (∑ k ∈ Finset.range (m + 1),
          (ascPochhammer ℝ k).eval alpha * degenerateStirlingSecond lam m k * x ^ k) *
        (t ^ m / (m.factorial : ℝ)) *
        (degenerateDescFactorial lam y (n - m) * (t ^ (n - m) / ((n - m).factorial : ℝ)))
      = (∑ k ∈ Finset.range (m + 1),
          (ascPochhammer ℝ k).eval alpha * degenerateStirlingSecond lam m k * x ^ k) *
        degenerateDescFactorial lam y (n - m) *
        ((t ^ m * t ^ (n - m)) * (1 / ((m.factorial : ℝ) * ((n - m).factorial : ℝ)))) := by
        ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hmn, hq]; ring

/-- `tsum` form of `Real.hasSum_twoVarDegFubiniPoly`:
$\bigl(1 - x(e_\lambda(t) - 1)\bigr)^{-\alpha} e_\lambda^y(t) =
\sum_{n=0}^{\infty} F_{n,\lambda}^{(\alpha)}(x, y) \frac{t^n}{n!}$. -/
theorem tsum_twoVarDegFubiniPoly (lam alpha x y : ℝ) {t : ℝ} (ht : |lam * t| < 1)
    (hx : |x| * (Real.degenerateExp (-|lam|) 1 |t| - 1) < 1) :
    (1 - x * (Real.degenerateExp lam 1 t - 1)) ^ (-alpha) * Real.degenerateExp lam y t =
      ∑' n : ℕ, Combinatorics.twoVarDegFubiniPoly lam alpha x y n *
        (t ^ n / (n.factorial : ℝ)) :=
  (hasSum_twoVarDegFubiniPoly lam alpha x y ht hx).tsum_eq.symm

/-- Convergent real exponential generating function for two-variable classical Fubini polynomials:
whenever $|x| (e^{|t|} - 1) < 1$,
$\sum_{n=0}^{\infty} F_n^{(\alpha)}(x, y) \frac{t^n}{n!} =
\bigl(1 - x(e^t - 1)\bigr)^{-\alpha} e^{yt}$. -/
theorem hasSum_twoVarFubiniPoly (alpha x y : ℝ) {t : ℝ} (hx : |x| * (Real.exp |t| - 1) < 1) :
    HasSum (fun n : ℕ ↦
        Combinatorics.twoVarFubiniPoly alpha x y n * (t ^ n / (n.factorial : ℝ)))
      ((1 - x * (Real.exp t - 1)) ^ (-alpha) * Real.exp (y * t)) := by
  have h := hasSum_twoVarDegFubiniPoly (0 : ℝ) alpha x y (by norm_num : |(0 : ℝ) * t| < 1)
    (by simpa [Real.degenerateExp_zero_left] using hx)
  simpa [Real.degenerateExp_zero_left] using h

/-- `tsum` form of `Real.hasSum_twoVarFubiniPoly`. -/
theorem tsum_twoVarFubiniPoly (alpha x y : ℝ) {t : ℝ} (hx : |x| * (Real.exp |t| - 1) < 1) :
    (1 - x * (Real.exp t - 1)) ^ (-alpha) * Real.exp (y * t) =
      ∑' n : ℕ, Combinatorics.twoVarFubiniPoly alpha x y n * (t ^ n / (n.factorial : ℝ)) :=
  (hasSum_twoVarFubiniPoly alpha x y hx).tsum_eq.symm

/-- Limit $\lim_{\lambda \to 0} F_{n,\lambda}^{(\alpha)}(x, y) = F_n^{(\alpha)}(x, y)$. -/
theorem tendsto_twoVarDegFubiniPoly_zero (alpha x y : ℝ) (n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ Combinatorics.twoVarDegFubiniPoly lam alpha x y n) (𝓝 0)
      (𝓝 (Combinatorics.twoVarFubiniPoly alpha x y n)) := by
  have hc : Continuous (fun lam : ℝ ↦ Combinatorics.twoVarDegFubiniPoly lam alpha x y n) := by
    simp only [Combinatorics.twoVarDegFubiniPoly_def, degenerateStirlingSecond_def,
      degenerateStirlingFirst_def, degenerateDescFactorial_def]
    fun_prop
  simpa using hc.tendsto 0

end Real

/-! ### 5. Non-vacuity and separation witness -/

namespace Combinatorics

open Finset

/-- Non-vacuity, separation, and real generating-function witness on `ℚ` and `ℝ`. -/
theorem exists_twoVarFubini_witness :
    Nontrivial ℚ ∧ Nontrivial ℝ ∧
      twoVarDegFubiniPoly (2 : ℚ) 1 (-2) (-1) 1 = -3 ∧
      twoVarFubiniPoly (1 : ℚ) (-2) (-1) 1 = -3 ∧
      twoVarDegFubiniPoly (2 : ℚ) 1 0 (-1) 2 = 3 ∧
      twoVarDegFubiniPoly (2 : ℚ) 1 (-2) (-1) 1 ≠
        twoVarDegFubiniPoly (0 : ℚ) 1 (-2) (-1) 2 ∧
      HasSum (fun n : ℕ ↦
          twoVarDegFubiniPoly (0 : ℝ) 1 0 1 n * ((1 : ℝ) ^ n / (n.factorial : ℝ)))
        ((1 - (0 : ℝ) * (Real.degenerateExp 0 1 1 - 1)) ^ (-(1 : ℝ)) *
          Real.degenerateExp 0 1 1) := by
  have h1 : twoVarDegFubiniPoly (2 : ℚ) 1 (-2) (-1) 1 = -3 := by
    simp [twoVarDegFubiniPoly_def, Finset.sum_range_succ, degenerateStirlingSecond_def,
      degenerateStirlingFirst_def, Nat.signedStirlingFirst_def, Nat.stirlingFirst,
      Nat.stirlingSecond_self, degenerateDescFactorial_def]; norm_num
  have h2 : twoVarFubiniPoly (1 : ℚ) (-2) (-1) 1 = -3 := by
    rw [← twoVarDegFubiniPoly_zero_left]
    simp [twoVarDegFubiniPoly_def, Finset.sum_range_succ, degenerateStirlingSecond_def,
      degenerateStirlingFirst_def, Nat.signedStirlingFirst_def, Nat.stirlingFirst,
      Nat.stirlingSecond_self, degenerateDescFactorial_def]; norm_num
  have h3 : twoVarDegFubiniPoly (2 : ℚ) 1 0 (-1) 2 = 3 := by
    rw [twoVarDegFubiniPoly_zero_fst, degenerateDescFactorial_def, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_zero]; norm_num
  have h4 : twoVarDegFubiniPoly (0 : ℚ) 1 (-2) (-1) 2 = 11 := by
    simp [twoVarDegFubiniPoly_def, Finset.sum_range_succ, Nat.stirlingSecond,
      Nat.stirlingSecond_self]; norm_num
  refine ⟨inferInstance, inferInstance, h1, h2, h3, ?_, ?_⟩
  · rw [h1, h4]; norm_num
  · exact Real.hasSum_twoVarDegFubiniPoly (0 : ℝ) 1 0 1
      (by norm_num : |(0 : ℝ) * 1| < 1)
      (by norm_num : |(0 : ℝ)| * (Real.degenerateExp (-|(0 : ℝ)|) 1 |(1 : ℝ)| - 1) < 1)

end Combinatorics
