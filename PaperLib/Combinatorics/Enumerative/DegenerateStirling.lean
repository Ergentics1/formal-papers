module

public import PaperLib.Combinatorics.Enumerative.Stirling
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.PowerSeries.Log

import PaperLib.Combinatorics.Enumerative.StirlingGenerating

/-!
# Degenerate Falling Factorials, Degenerate Stirling Numbers, Daehee Numbers, and Central Factorials

Algebraic, formal power-series, and real-analytic infrastructure for degenerate falling factorials
$(x)_{n, \lambda}$, degenerate Stirling numbers of the first kind $S_{1, \lambda}(n, k)$, Daehee
numbers $d_n$, central factorial numbers of the second kind $T(m, r)$, formal degenerate exponential
and logarithm series, and the real degenerate exponential function $e_\lambda^x(t)$.

## Main declarations

- `degenerateDescFactorial`, `degenerateDescFactorial_add`, `pow_mul_degenerateDescFactorial`,
  `RingHom.map_degenerateDescFactorial`: degenerate falling factorials
  $(x)_{n, \lambda} = \prod_{k=0}^{n-1} (x - k\lambda)$, scaling, naturality, and Chu--Vandermonde.
- `degenerateDescPochhammer`, `eval_degenerateDescPochhammer`, `aeval_degenerateDescPochhammer`,
  `map_degenerateDescPochhammer`, `monic_degenerateDescPochhammer`,
  `natDegree_degenerateDescPochhammer`: degenerate falling Pochhammer polynomials in $A[X]$.
- `degenerateStirlingFirst`, `degenerateStirlingFirst_succ_succ`,
  `RingHom.map_degenerateStirlingFirst`, `degenerateDescPochhammer_eq_sum_degenerateStirlingFirst`,
  `coeff_degenerateDescPochhammer`, `degenerateDescFactorial_eq_sum_degenerateStirlingFirst`:
  degenerate Stirling numbers $S_{1, \lambda}(n, k) = s(n, k) \lambda^{n-k}$ and basis expansions.
- `daeheeNumber`, `daeheeNumber_div_factorial`, `PowerSeries.daehee`,
  `PowerSeries.X_mul_daehee_eq_log`, `Real.hasSum_daeheeNumber_div_factorial`,
  `Real.tsum_daeheeNumber_div_factorial`: Daehee numbers, formal EGF, and real expansion.
- `centralFactorialSecond`, `centralFactorialSecond_eq_zero_of_lt`,
  `centralFactorialSecond_eq_zero_of_odd_add`, `PowerSeries.centralFactorialSecondSeries`,
  `PowerSeries.exp_half_sub_exp_neg_half_pow`: central factorial numbers of the second kind
  $T(m, r)$ and $(e^{X/2} - e^{-X/2})^r = r! \sum_{m=0}^{\infty} T(m, r) X^m / m!$.
- `PowerSeries.degExp`, `PowerSeries.degExp_add`, `PowerSeries.degExp_mul_neg`,
  `PowerSeries.map_degExp`, `PowerSeries.degLog`, `PowerSeries.C_mul_degLog`,
  `PowerSeries.map_degLog`: formal degenerate exponential and logarithm power series.
- `Real.degenerateExp`, `Real.degenerateExp_add`, `Real.tendsto_degenerateExp_zero`,
  `Real.hasSum_degenerateExp`, `Real.tsum_degenerateExp`: real degenerate exponential function,
  addition law on $\{1 + \lambda t > 0\}$, classical limit $\lambda \to 0$, and Taylor series.
- `exists_degenerateStirling_witness`, `exists_degenerateExp_guard_witness`: non-vacuity and
  guard-sharpness witnesses on $\mathbb{Q}$, $\mathbb{Q}\llbracket X \rrbracket$, and $\mathbb{R}$.
-/

@[expose] public section

open Finset Polynomial
open scoped Topology PowerSeries

/-! ### Degenerate falling factorials and Pochhammer polynomials -/

section DegenerateFactorial

variable {A : Type*} [CommRing A]

/-- The degenerate falling factorial
$(x)_{n, \lambda} = \prod_{k=0}^{n-1} (x - k\lambda)$ in a commutative ring $A$. -/
def degenerateDescFactorial (lam x : A) (n : ℕ) : A :=
  ∏ k ∈ Finset.range n, (x - (k : A) * lam)

/-- Unfolding identity for `degenerateDescFactorial`. -/
theorem degenerateDescFactorial_def (lam x : A) (n : ℕ) :
    degenerateDescFactorial lam x n = ∏ k ∈ Finset.range n, (x - (k : A) * lam) := rfl

@[simp, grind =] theorem degenerateDescFactorial_zero (lam x : A) :
    degenerateDescFactorial lam x 0 = 1 := by simp [degenerateDescFactorial_def]

/-- Successor recurrence $(x)_{n + 1, \lambda} = (x)_{n, \lambda} (x - n\lambda)$. -/
theorem degenerateDescFactorial_succ (lam x : A) (n : ℕ) :
    degenerateDescFactorial lam x (n + 1) =
      degenerateDescFactorial lam x n * (x - (n : A) * lam) := by
  simp [degenerateDescFactorial_def, Finset.prod_range_succ]

@[simp, grind =] theorem degenerateDescFactorial_one (lam x : A) :
    degenerateDescFactorial lam x 1 = x := by simp [degenerateDescFactorial_succ]

/-- Degree-2 evaluation $(x)_{2, \lambda} = x(x - \lambda)$. -/
theorem degenerateDescFactorial_two (lam x : A) :
    degenerateDescFactorial lam x 2 = x * (x - lam) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, degenerateDescFactorial_succ]; simp

@[simp, grind =] theorem degenerateDescFactorial_zero_arg_succ (lam : A) (n : ℕ) :
    degenerateDescFactorial lam 0 (n + 1) = 0 := by
  rw [degenerateDescFactorial_def, Finset.prod_range_succ']; simp

@[simp, grind =] theorem degenerateDescFactorial_zero_left (x : A) (n : ℕ) :
    degenerateDescFactorial (0 : A) x n = x ^ n := by simp [degenerateDescFactorial_def]

@[simp, grind =] theorem degenerateDescFactorial_one_left (x : A) (n : ℕ) :
    degenerateDescFactorial (1 : A) x n = (descPochhammer A n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degenerateDescFactorial_succ, ih, descPochhammer_succ_right, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, mul_one]

/-- Homogeneity scaling $c^n (x)_{n, \lambda} = (cx)_{n, c\lambda}$ over any commutative ring. -/
theorem pow_mul_degenerateDescFactorial (c lam x : A) (n : ℕ) :
    c ^ n * degenerateDescFactorial lam x n = degenerateDescFactorial (c * lam) (c * x) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, degenerateDescFactorial_succ, degenerateDescFactorial_succ, ← ih]; ring

/-- Ring homomorphisms preserve degenerate falling factorials. -/
theorem RingHom.map_degenerateDescFactorial {B : Type*} [CommRing B] (f : A →+* B)
    (lam x : A) (n : ℕ) :
    f (degenerateDescFactorial lam x n) = degenerateDescFactorial (f lam) (f x) n := by
  simp [degenerateDescFactorial_def, map_prod]

/-- Chu--Vandermonde binomial addition identity
$(x + y)_{n, \lambda} = \sum_{k=0}^{n} \binom{n}{k} (x)_{k, \lambda} (y)_{n - k, \lambda}$
over any commutative ring $A$. -/
theorem degenerateDescFactorial_add (lam x y : A) (n : ℕ) :
    degenerateDescFactorial lam (x + y) n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : A) * degenerateDescFactorial lam x k *
          degenerateDescFactorial lam y (n - k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let fx := degenerateDescFactorial lam x
    let fy := degenerateDescFactorial lam y
    have hsplit : ∀ k ∈ Finset.range (n + 1),
        (n.choose k : A) * fx k * fy (n - k) * (x + y - (n : A) * lam) =
          (n.choose k : A) * fx (k + 1) * fy (n - k) +
            (n.choose k : A) * fx k * fy (n - k + 1) := fun k hk ↦ by
      have hcast : (n : A) = (k : A) + ((n - k : ℕ) : A) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      dsimp only [fx, fy]
      rw [degenerateDescFactorial_succ lam x k, degenerateDescFactorial_succ lam y (n - k), hcast]
      ring
    rw [degenerateDescFactorial_succ, ih, Finset.sum_mul]
    change ∑ k ∈ Finset.range (n + 1),
        (n.choose k : A) * fx k * fy (n - k) * (x + y - (n : A) * lam) =
      ∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : A) * fx k * fy (n + 1 - k)
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_range_succ _ n,
      Finset.sum_range_succ' _ n, Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ' _ n]
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, Nat.choose_zero_right,
      Nat.sub_zero, Nat.succ_sub_succ_eq_sub, fx, fy, degenerateDescFactorial_zero, mul_one]
    have hshift :
        ∑ k ∈ Finset.range n, (n.choose (k + 1) : A) * fx (k + 1) * fy (n - (k + 1) + 1) =
          ∑ k ∈ Finset.range n, (n.choose (k + 1) : A) * fx (k + 1) * fy (n - k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hlt : k < n := Finset.mem_range.mp hk
      rw [show n - (k + 1) + 1 = n - k by omega]
    have hmid :
        (∑ k ∈ Finset.range n, (n.choose k : A) * fx (k + 1) * fy (n - k)) +
          ∑ k ∈ Finset.range n, (n.choose (k + 1) : A) * fx (k + 1) * fy (n - k) =
          ∑ k ∈ Finset.range n, ((n + 1).choose (k + 1) : A) * fx (k + 1) * fy (n - k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [Nat.choose_succ_succ, Nat.cast_add]; ring
    dsimp only [fx, fy] at hshift hmid
    rw [hshift, ← hmid]; ring

end DegenerateFactorial

section DegeneratePochhammer

variable (A : Type*) [CommRing A]

/-- The degenerate falling Pochhammer polynomial
$(X)_{n, \lambda} = \prod_{k=0}^{n-1} (X - k\lambda) \in A[X]$ over a commutative ring $A$. -/
noncomputable def degenerateDescPochhammer (lam : A) (n : ℕ) : A[X] :=
  ∏ k ∈ Finset.range n, (X - C ((k : A) * lam))

/-- Unfolding identity for `degenerateDescPochhammer`. -/
theorem degenerateDescPochhammer_def (lam : A) (n : ℕ) :
    degenerateDescPochhammer A lam n = ∏ k ∈ Finset.range n, (X - C ((k : A) * lam)) := rfl

@[simp, grind =] theorem degenerateDescPochhammer_zero_left (n : ℕ) :
    degenerateDescPochhammer A 0 n = X ^ n := by simp [degenerateDescPochhammer_def]

@[simp, grind =] theorem degenerateDescPochhammer_one_left (n : ℕ) :
    degenerateDescPochhammer A 1 n = descPochhammer A n := by
  induction n with
  | zero => simp [degenerateDescPochhammer_def]
  | succ n ih =>
    rw [degenerateDescPochhammer_def, Finset.prod_range_succ, ← degenerateDescPochhammer_def, ih,
      descPochhammer_succ_right, mul_one, map_natCast]

variable {A}

@[simp, grind =] theorem degenerateDescPochhammer_zero (lam : A) :
    degenerateDescPochhammer A lam 0 = 1 := by simp [degenerateDescPochhammer_def]

/-- Successor recurrence $(X)_{n + 1, \lambda} = (X)_{n, \lambda} (X - n\lambda)$ in $A[X]$. -/
theorem degenerateDescPochhammer_succ (lam : A) (n : ℕ) :
    degenerateDescPochhammer A lam (n + 1) =
      degenerateDescPochhammer A lam n * (X - C ((n : A) * lam)) := by
  simp [degenerateDescPochhammer_def, Finset.prod_range_succ]

@[simp, grind =] theorem degenerateDescPochhammer_one (lam : A) :
    degenerateDescPochhammer A lam 1 = X := by simp [degenerateDescPochhammer_succ]

/-- Degree-2 evaluation $(X)_{2, \lambda} = X (X - \lambda)$ in $A[X]$. -/
theorem degenerateDescPochhammer_two (lam : A) :
    degenerateDescPochhammer A lam 2 = X * (X - C lam) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, degenerateDescPochhammer_succ]; simp

@[simp, grind =] theorem eval_degenerateDescPochhammer (lam x : A) (n : ℕ) :
    (degenerateDescPochhammer A lam n).eval x = degenerateDescFactorial lam x n := by
  simp [degenerateDescPochhammer_def, degenerateDescFactorial_def, Polynomial.eval_prod]

@[simp] theorem aeval_degenerateDescPochhammer {B : Type*} [CommRing B] [Algebra A B]
    (lam : A) (x : B) (n : ℕ) :
    aeval x (degenerateDescPochhammer A lam n) =
      degenerateDescFactorial (algebraMap A B lam) x n := by
  simp [degenerateDescPochhammer_def, degenerateDescFactorial_def, map_prod]

@[simp] theorem map_degenerateDescPochhammer {B : Type*} [CommRing B] (f : A →+* B)
    (lam : A) (n : ℕ) :
    (degenerateDescPochhammer A lam n).map f = degenerateDescPochhammer B (f lam) n := by
  simp [degenerateDescPochhammer_def, Polynomial.map_prod]

/-- Every degenerate falling Pochhammer polynomial $(X)_{n, \lambda} \in A[X]$ is monic. -/
theorem monic_degenerateDescPochhammer (lam : A) (n : ℕ) :
    (degenerateDescPochhammer A lam n).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _

@[simp] theorem natDegree_degenerateDescPochhammer [Nontrivial A] (lam : A) (n : ℕ) :
    (degenerateDescPochhammer A lam n).natDegree = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degenerateDescPochhammer_succ,
      (monic_degenerateDescPochhammer lam n).natDegree_mul (Polynomial.monic_X_sub_C _),
      ih, Polynomial.natDegree_X_sub_C]

end DegeneratePochhammer

/-! ### Degenerate Stirling numbers of the first kind -/

section DegenerateStirlingFirst

variable {A : Type*} [CommRing A]

/-- The degenerate Stirling number of the first kind
$S_{1, \lambda}(n, k) = s(n, k)\, \lambda^{n - k}$ in a commutative ring $A$, built directly on
`Nat.signedStirlingFirst`. -/
def degenerateStirlingFirst (lam : A) (n k : ℕ) : A :=
  (Nat.signedStirlingFirst n k : A) * lam ^ (n - k)

/-- Unfolding identity for `degenerateStirlingFirst`. -/
theorem degenerateStirlingFirst_def (lam : A) (n k : ℕ) :
    degenerateStirlingFirst lam n k = (Nat.signedStirlingFirst n k : A) * lam ^ (n - k) := rfl

/-- Base value $S_{1, \lambda}(0, 0) = 1$ (specializing `degenerateStirlingFirst_self`). -/
theorem degenerateStirlingFirst_zero_zero (lam : A) : degenerateStirlingFirst lam 0 0 = 1 := by
  simp [degenerateStirlingFirst_def]

@[simp, grind =] theorem degenerateStirlingFirst_zero_succ (lam : A) (k : ℕ) :
    degenerateStirlingFirst lam 0 (k + 1) = 0 := by simp [degenerateStirlingFirst_def]

@[simp, grind =] theorem degenerateStirlingFirst_succ_zero (lam : A) (n : ℕ) :
    degenerateStirlingFirst lam (n + 1) 0 = 0 := by simp [degenerateStirlingFirst_def]

@[simp, grind =] theorem degenerateStirlingFirst_self (lam : A) (n : ℕ) :
    degenerateStirlingFirst lam n n = 1 := by simp [degenerateStirlingFirst_def]

/-- Degenerate Stirling numbers of the first kind vanish above the main diagonal ($n < k$). -/
theorem degenerateStirlingFirst_eq_zero_of_lt (lam : A) {n k : ℕ} (h : n < k) :
    degenerateStirlingFirst lam n k = 0 := by
  simp [degenerateStirlingFirst_def, Nat.signedStirlingFirst_eq_zero_of_lt h]

@[simp, grind =] theorem degenerateStirlingFirst_zero_left (n k : ℕ) :
    degenerateStirlingFirst (0 : A) n k = if n = k then 1 else 0 := by
  rcases lt_trichotomy n k with hlt | rfl | hgt
  · simp [degenerateStirlingFirst_eq_zero_of_lt (0 : A) hlt, hlt.ne]
  · simp
  · simp [degenerateStirlingFirst_def, zero_pow (by omega : n - k ≠ 0), hgt.ne']

@[simp, grind =] theorem degenerateStirlingFirst_one_left (n k : ℕ) :
    degenerateStirlingFirst (1 : A) n k = (Nat.signedStirlingFirst n k : A) := by
  simp [degenerateStirlingFirst_def]

/-- Triangular recurrence
$S_{1, \lambda}(n + 1, k + 1) = S_{1, \lambda}(n, k) - n \lambda\, S_{1, \lambda}(n, k + 1)$
for degenerate Stirling numbers of the first kind over any commutative ring $A$. -/
theorem degenerateStirlingFirst_succ_succ (lam : A) (n k : ℕ) :
    degenerateStirlingFirst lam (n + 1) (k + 1) =
      degenerateStirlingFirst lam n k -
        (n : A) * lam * degenerateStirlingFirst lam n (k + 1) := by
  rcases lt_trichotomy n k with hlt | rfl | hgt
  · rw [degenerateStirlingFirst_eq_zero_of_lt lam (Nat.succ_lt_succ hlt),
      degenerateStirlingFirst_eq_zero_of_lt lam hlt,
      degenerateStirlingFirst_eq_zero_of_lt lam (Nat.lt_succ_of_lt hlt)]; ring
  · rw [degenerateStirlingFirst_self, degenerateStirlingFirst_self,
      degenerateStirlingFirst_eq_zero_of_lt lam n.lt_succ_self]; ring
  · simp only [degenerateStirlingFirst_def, Nat.succ_sub_succ_eq_sub,
      Nat.signedStirlingFirst_succ_succ, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    have hpow : lam ^ (n - k) = lam * lam ^ (n - (k + 1)) := by
      rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ']
    rw [sub_mul, mul_assoc (n : A) lam, ← mul_assoc lam,
      mul_comm lam (Nat.signedStirlingFirst _ _ : A), mul_assoc (Nat.signedStirlingFirst _ _ : A),
      ← hpow]; ring

/-- Ring homomorphisms preserve degenerate Stirling numbers of the first kind. -/
theorem RingHom.map_degenerateStirlingFirst {B : Type*} [CommRing B] (f : A →+* B)
    (lam : A) (n k : ℕ) :
    f (degenerateStirlingFirst lam n k) = degenerateStirlingFirst (f lam) n k := by
  simp [degenerateStirlingFirst_def]

/-- Monomial expansion $(X)_{n, \lambda} = \sum_{l=0}^{n} S_{1, \lambda}(n, l) X^l$
of the degenerate falling Pochhammer polynomial in $A[X]$ over any commutative ring $A$. -/
theorem degenerateDescPochhammer_eq_sum_degenerateStirlingFirst (lam : A) (n : ℕ) :
    degenerateDescPochhammer A lam n =
      ∑ l ∈ Finset.range (n + 1), C (degenerateStirlingFirst lam n l) * (X : A[X]) ^ l := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hshift :
        ∑ l ∈ Finset.range (n + 1),
            C ((n : A) * lam * degenerateStirlingFirst lam n l) * (X : A[X]) ^ l =
          ∑ l ∈ Finset.range (n + 1),
            C ((n : A) * lam * degenerateStirlingFirst lam n (l + 1)) * (X : A[X]) ^ (l + 1) := by
      have htop : C ((n : A) * lam * degenerateStirlingFirst lam n (n + 1)) *
          (X : A[X]) ^ (n + 1) = 0 := by
        simp [degenerateStirlingFirst_eq_zero_of_lt lam n.lt_succ_self]
      have hbot : (n : A) * lam * degenerateStirlingFirst lam n 0 = 0 := by cases n <;> simp
      rw [← add_zero (∑ l ∈ Finset.range (n + 1), _), ← htop,
        ← Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ']
      simp [hbot]
    rw [degenerateDescPochhammer_succ, ih, Finset.sum_mul]
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_assoc, ← pow_succ]
    have hmul :
        ∑ l ∈ Finset.range (n + 1),
            C (degenerateStirlingFirst lam n l) * ((X : A[X]) ^ l * C ((n : A) * lam)) =
          ∑ l ∈ Finset.range (n + 1),
            C ((n : A) * lam * degenerateStirlingFirst lam n l) * (X : A[X]) ^ l :=
      Finset.sum_congr rfl fun _ _ ↦ by simp only [map_mul]; ring
    rw [hmul, hshift, Finset.sum_range_succ' _ (n + 1)]
    simp only [degenerateStirlingFirst_succ_zero, map_zero, pow_zero, mul_one, add_zero,
      degenerateStirlingFirst_succ_succ, map_sub, sub_mul, Finset.sum_sub_distrib]

@[simp, grind =] theorem coeff_degenerateDescPochhammer (lam : A) (n k : ℕ) :
    (degenerateDescPochhammer A lam n).coeff k = degenerateStirlingFirst lam n k := by
  rw [degenerateDescPochhammer_eq_sum_degenerateStirlingFirst, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with hk
  · rfl
  · exact (degenerateStirlingFirst_eq_zero_of_lt lam (by omega)).symm

/-- Evaluation expansion $(x)_{n, \lambda} = \sum_{l=0}^{n} S_{1, \lambda}(n, l) x^l$
of the degenerate falling factorial over any commutative ring $A$. -/
theorem degenerateDescFactorial_eq_sum_degenerateStirlingFirst (lam x : A) (n : ℕ) :
    degenerateDescFactorial lam x n =
      ∑ l ∈ Finset.range (n + 1), degenerateStirlingFirst lam n l * x ^ l := by
  have h := congrArg (Polynomial.eval x)
    (degenerateDescPochhammer_eq_sum_degenerateStirlingFirst lam n)
  simpa [Polynomial.eval_finsetSum] using h

end DegenerateStirlingFirst

/-! ### Daehee numbers and generating series -/

/-- The $n$-th Daehee number $d_n = (-1)^n \frac{n!}{n + 1} \in \mathbb{Q}$. -/
def daeheeNumber (n : ℕ) : ℚ := (-1 : ℚ) ^ n * (n.factorial : ℚ) / (n + 1 : ℚ)

/-- Unfolding identity for `daeheeNumber`. -/
theorem daeheeNumber_def (n : ℕ) :
    daeheeNumber n = (-1 : ℚ) ^ n * (n.factorial : ℚ) / (n + 1 : ℚ) := rfl

@[simp, grind =] theorem daeheeNumber_zero : daeheeNumber 0 = 1 := by norm_num [daeheeNumber_def]

@[simp, grind =] theorem daeheeNumber_one : daeheeNumber 1 = -1 / 2 := by
  norm_num [daeheeNumber_def]

/-- Evaluation $d_2 = 2 / 3$. -/
theorem daeheeNumber_two : daeheeNumber 2 = 2 / 3 := by
  norm_num [daeheeNumber_def, Nat.factorial]

/-- Divided Daehee coefficient $d_n / n! = (-1)^n / (n + 1)$ for all $n \in \mathbb{N}$. -/
theorem daeheeNumber_div_factorial (n : ℕ) :
    daeheeNumber n / (n.factorial : ℚ) = (-1 : ℚ) ^ n / (n + 1 : ℚ) := by
  rw [daeheeNumber_def]
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

namespace PowerSeries

section DaeheeSeries

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The formal exponential generating series
$\sum_{n=0}^{\infty} \frac{d_n}{n!} X^n = \sum_{n=0}^{\infty} \frac{(-1)^n}{n + 1} X^n
\in R\llbracket X \rrbracket$ of the Daehee numbers over a commutative $\mathbb{Q}$-algebra $R$. -/
def daehee : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R (daeheeNumber n / (n.factorial : ℚ))

variable {R}

/-- Unfolding identity for `PowerSeries.daehee`. -/
theorem daehee_def :
    daehee R = PowerSeries.mk fun n ↦ algebraMap ℚ R (daeheeNumber n / (n.factorial : ℚ)) := rfl

@[simp, grind =] theorem coeff_daehee (n : ℕ) :
    coeff n (daehee R) = algebraMap ℚ R (daeheeNumber n / (n.factorial : ℚ)) := coeff_mk _ _

@[simp] theorem constantCoeff_daehee : constantCoeff (daehee R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_daehee]; simp

@[simp] theorem map_daehee {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) :
    map f (daehee R) = daehee S := by ext n; simp [RingHom.map_rat_algebraMap]

/-- Functional equation $X \cdot D(X) = \log(1 + X)$ in $R\llbracket X \rrbracket$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem X_mul_daehee_eq_log : (X : R⟦X⟧) * daehee R = PowerSeries.log R := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp only [coeff_succ_X_mul, coeff_daehee, daeheeNumber_div_factorial, coeff_log,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    congr 1
    have hpow : (-1 : ℚ) ^ (n + 1 + 1) = (-1 : ℚ) ^ n := by rw [add_assoc, pow_add]; norm_num
    rw [hpow]; push_cast; rfl

end DaeheeSeries

end PowerSeries

namespace Real

/-- Convergent real Daehee series
$\sum_{n=0}^{\infty} d_n \frac{t^n}{n!} = \frac{\log(1 + t)}{t}$ on $(-1, 1) \setminus \{0\}$. -/
theorem hasSum_daeheeNumber_div_factorial {t : ℝ} (ht : |t| < 1) (ht0 : t ≠ 0) :
    HasSum (fun n : ℕ ↦ (daeheeNumber n : ℝ) * (t ^ n / (n.factorial : ℝ)))
      (Real.log (1 + t) / t) := by
  have hshift :
      HasSum (fun n : ℕ ↦
          (Nat.signedStirlingFirst (n + 1) 1 : ℝ) * t ^ (n + 1) / ((n + 1).factorial : ℝ))
        (Real.log (1 + t)) := by
    simpa [Finset.sum_range_one] using
      (hasSum_nat_add_iff' 1).mpr (Real.hasSum_signedStirlingFirst_div_factorial 1 ht)
  refine (hshift.div_const t).congr_fun fun n ↦ ?_
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [Nat.signedStirlingFirst_one_right, Nat.factorial_succ, daeheeNumber_def]
  push_cast; field_simp [hn, hn1, ht0]; ring

/-- `tsum` form $\frac{\log(1 + t)}{t} = \sum_{n=0}^{\infty} d_n \frac{t^n}{n!}$ on
$(-1, 1) \setminus \{0\}$. -/
theorem tsum_daeheeNumber_div_factorial {t : ℝ} (ht : |t| < 1) (ht0 : t ≠ 0) :
    Real.log (1 + t) / t =
      ∑' n : ℕ, (daeheeNumber n : ℝ) * (t ^ n / (n.factorial : ℝ)) :=
  (hasSum_daeheeNumber_div_factorial ht ht0).tsum_eq.symm

end Real

/-! ### Central factorial numbers of the second kind -/

/-- The central factorial number of the second kind
$T(m, r) = \frac{1}{r!} \sum_{j=0}^{r} (-1)^{r - j} \binom{r}{j} \left(j - \frac{r}{2}\right)^m
\in \mathbb{Q}$. -/
def centralFactorialSecond (m r : ℕ) : ℚ :=
  (r.factorial : ℚ)⁻¹ *
    ∑ j ∈ Finset.range (r + 1),
      (-1 : ℚ) ^ (r - j) * (r.choose j : ℚ) * ((j : ℚ) - (r : ℚ) / 2) ^ m

/-- Unfolding identity for `centralFactorialSecond`. -/
theorem centralFactorialSecond_def (m r : ℕ) :
    centralFactorialSecond m r =
      (r.factorial : ℚ)⁻¹ *
        ∑ j ∈ Finset.range (r + 1),
          (-1 : ℚ) ^ (r - j) * (r.choose j : ℚ) * ((j : ℚ) - (r : ℚ) / 2) ^ m := rfl

/-- Base value $T(0, 0) = 1$. -/
theorem centralFactorialSecond_zero_zero : centralFactorialSecond 0 0 = 1 := by
  norm_num [centralFactorialSecond_def]

@[simp, grind =] theorem centralFactorialSecond_zero_right (m : ℕ) :
    centralFactorialSecond m 0 = if m = 0 then 1 else 0 := by
  cases m <;> norm_num [centralFactorialSecond_def]

/-- Small evaluation $T(2, 1) = 0$. -/
theorem centralFactorialSecond_two_one : centralFactorialSecond 2 1 = 0 := by
  norm_num [centralFactorialSecond_def, Finset.sum_range_succ]

/-- Small evaluation $T(3, 1) = 1 / 4$. -/
theorem centralFactorialSecond_three_one : centralFactorialSecond 3 1 = 1 / 4 := by
  norm_num [centralFactorialSecond_def, Finset.sum_range_succ]

/-- Small evaluation $T(4, 2) = 1$. -/
theorem centralFactorialSecond_four_two : centralFactorialSecond 4 2 = 1 := by
  norm_num [centralFactorialSecond_def, Finset.sum_range_succ, Nat.factorial]

/-- Parity vanishing: $T(m, r) = 0$ whenever $m + r$ is odd. -/
theorem centralFactorialSecond_eq_zero_of_odd_add {m r : ℕ} (h : Odd (m + r)) :
    centralFactorialSecond m r = 0 := by
  rw [centralFactorialSecond_def]
  set f : ℕ → ℚ := fun j ↦
    (-1 : ℚ) ^ (r - j) * (r.choose j : ℚ) * ((j : ℚ) - (r : ℚ) / 2) ^ m
  have hneg : ∑ j ∈ Finset.range (r + 1), f j = -(∑ j ∈ Finset.range (r + 1), f j) := by
    rw [← Finset.sum_neg_distrib]
    refine (Finset.sum_range_reflect f (r + 1)).symm.trans (Finset.sum_congr rfl fun j hj ↦ ?_)
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hbase : ((r - j : ℕ) : ℚ) - (r : ℚ) / 2 = -((j : ℚ) - (r : ℚ) / 2) := by
      rw [Nat.cast_sub hjr]; ring
    have h1 : (-1 : ℚ) ^ (r - j) * ((-1 : ℚ) ^ j * (-1 : ℚ) ^ m) = -1 := by
      rw [← mul_assoc, ← pow_add, ← pow_add, Nat.sub_add_cancel hjr, add_comm r m]
      exact h.neg_one_pow
    have hsq : (-1 : ℚ) ^ (r - j) * (-1 : ℚ) ^ (r - j) = 1 := by rw [← mul_pow]; simp
    have hsign : (-1 : ℚ) ^ j * (-1 : ℚ) ^ m = -((-1 : ℚ) ^ (r - j)) := by
      linear_combination (-((-1 : ℚ) ^ j * (-1 : ℚ) ^ m)) * hsq + (-1 : ℚ) ^ (r - j) * h1
    dsimp only [f]
    rw [show r + 1 - 1 - j = r - j by omega, Nat.sub_sub_self hjr, Nat.choose_symm hjr,
      hbase, neg_pow ((j : ℚ) - (r : ℚ) / 2) m]
    linear_combination (r.choose j : ℚ) * ((j : ℚ) - (r : ℚ) / 2) ^ m * hsign
  have hS : ∑ j ∈ Finset.range (r + 1), f j = 0 := by linarith
  rw [hS, mul_zero]

namespace PowerSeries

section CentralFactorialSeries

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The $r$-th formal exponential generating series
$\sum_{m=0}^{\infty} \frac{T(m, r)}{m!} X^m \in R\llbracket X \rrbracket$ of the central
factorial numbers of the second kind over a commutative $\mathbb{Q}$-algebra $R$. -/
def centralFactorialSecondSeries (r : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun m ↦ algebraMap ℚ R (centralFactorialSecond m r / (m.factorial : ℚ))

private lemma rescale_exp_pow (a : R) (k : ℕ) :
    rescale a (exp R) ^ k = rescale ((k : R) * a) (exp R) := by
  induction k with
  | zero => ext n; cases n <;> simp
  | succ k ih => rw [pow_succ, ih, exp_mul_exp_eq_exp_add]; push_cast; ring_nf

/-- Exponential generating identity
$(e^{X/2} - e^{-X/2})^r = r! \sum_{m=0}^{\infty} \frac{T(m, r)}{m!} X^m$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem exp_half_sub_exp_neg_half_pow (r : ℕ) :
    (rescale (algebraMap ℚ R (1 / 2)) (exp R) -
      rescale (algebraMap ℚ R (-1 / 2)) (exp R)) ^ r =
      (r.factorial : R) • centralFactorialSecondSeries R r := by
  have hsub :
      (rescale (algebraMap ℚ R (1 / 2)) (exp R) -
          rescale (algebraMap ℚ R (-1 / 2)) (exp R)) ^ r =
        ∑ j ∈ Finset.range (r + 1),
          algebraMap ℚ R ((-1 : ℚ) ^ (r - j) * (r.choose j : ℚ)) •
            rescale (algebraMap ℚ R ((j : ℚ) - (r : ℚ) / 2)) (exp R) := by
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcoeff :
        (j : R) * algebraMap ℚ R (1 / 2) + ((r - j : ℕ) : R) * algebraMap ℚ R (-1 / 2) =
          algebraMap ℚ R ((j : ℚ) - (r : ℚ) / 2) := by
      rw [← map_natCast (algebraMap ℚ R) j, ← map_natCast (algebraMap ℚ R) (r - j),
        ← map_mul, ← map_mul, ← map_add]; congr 1; rw [Nat.cast_sub hjr]; ring
    rw [neg_pow, rescale_exp_pow R, rescale_exp_pow R, smul_eq_C_mul]
    have hmul : rescale ((j : R) * algebraMap ℚ R (1 / 2)) (exp R) *
        rescale (((r - j : ℕ) : R) * algebraMap ℚ R (-1 / 2)) (exp R) =
        rescale (algebraMap ℚ R ((j : ℚ) - (r : ℚ) / 2)) (exp R) := by
      rw [exp_mul_exp_eq_exp_add, hcoeff]
    have hC : C (algebraMap ℚ R ((-1 : ℚ) ^ (r - j) * (r.choose j : ℚ))) =
        (-1 : R⟦X⟧) ^ (r - j) * (r.choose j : R⟦X⟧) := by
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
    rw [hC, ← hmul]; ring
  rw [hsub]
  ext m
  simp only [map_sum, coeff_smul, coeff_rescale, coeff_exp, centralFactorialSecondSeries, coeff_mk,
    smul_eq_mul, centralFactorialSecond_def]
  have hr : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hterm : ∀ j, algebraMap ℚ R ((-1 : ℚ) ^ (r - j) * (r.choose j : ℚ)) *
      (algebraMap ℚ R ((j : ℚ) - (r : ℚ) / 2) ^ m * algebraMap ℚ R (1 / (m.factorial : ℚ))) =
      algebraMap ℚ R ((-1 : ℚ) ^ (r - j) * (r.choose j : ℚ) * ((j : ℚ) - (r : ℚ) / 2) ^ m *
        (1 / (m.factorial : ℚ))) := fun j ↦ by simp only [map_mul, map_pow]; ring
  simp_rw [hterm]
  rw [← map_sum, ← Finset.sum_mul, ← map_natCast (algebraMap ℚ R) r.factorial, ← map_mul]
  congr 1
  rw [← mul_div_assoc (r.factorial : ℚ), mul_inv_cancel_left₀ hr, ← div_eq_mul_one_div]

variable {R}

/-- Unfolding identity for `PowerSeries.centralFactorialSecondSeries`. -/
theorem centralFactorialSecondSeries_def (r : ℕ) :
    centralFactorialSecondSeries R r =
      PowerSeries.mk fun m ↦ algebraMap ℚ R (centralFactorialSecond m r / (m.factorial : ℚ)) := rfl

@[simp, grind =] theorem coeff_centralFactorialSecondSeries (r m : ℕ) :
    coeff m (centralFactorialSecondSeries R r) =
      algebraMap ℚ R (centralFactorialSecond m r / (m.factorial : ℚ)) := coeff_mk _ _

@[simp] theorem map_centralFactorialSecondSeries {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (r : ℕ) :
    map f (centralFactorialSecondSeries R r) = centralFactorialSecondSeries S r := by
  ext m; simp [RingHom.map_rat_algebraMap]

@[simp] theorem centralFactorialSecondSeries_zero : centralFactorialSecondSeries R 0 = 1 := by
  ext m; cases m <;> simp

end CentralFactorialSeries

end PowerSeries

private lemma centralFactorialSecond_rat_coeff (r : ℕ) :
    ∃ u : ℚ⟦X⟧, PowerSeries.constantCoeff u = 1 ∧ ∀ m,
      (if r ≤ m then PowerSeries.coeff (m - r) (u ^ r) else 0) =
        (r.factorial : ℚ) * (centralFactorialSecond m r / (m.factorial : ℚ)) := by
  let u : ℚ⟦X⟧ := PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1)
    (PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) -
      PowerSeries.rescale (-1 / 2 : ℚ) (PowerSeries.exp ℚ))
  have hu0 : PowerSeries.constantCoeff u = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [u]; norm_num
  have hu : PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) -
      PowerSeries.rescale (-1 / 2 : ℚ) (PowerSeries.exp ℚ) = PowerSeries.X * u := by
    ext n
    cases n with
    | zero =>
      rw [map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
        PowerSeries.coeff_zero_X_mul]; simp
    | succ n => simp [u]
  refine ⟨u, hu0, fun m ↦ ?_⟩
  have hgen := PowerSeries.exp_half_sub_exp_neg_half_pow ℚ r
  simp only [eq_ratCast, Rat.cast_eq_id, id_eq] at hgen
  rw [hu, mul_pow] at hgen
  simpa [PowerSeries.coeff_X_pow_mul'] using congrArg (PowerSeries.coeff m) hgen

/-- Central factorial numbers of the second kind vanish above the diagonal ($m < r$). -/
theorem centralFactorialSecond_eq_zero_of_lt {m r : ℕ} (h : m < r) :
    centralFactorialSecond m r = 0 := by
  obtain ⟨u, _, hcoeff⟩ := centralFactorialSecond_rat_coeff r
  have hc := hcoeff m
  rw [ite_eq_right (not_le.mpr h)] at hc
  have hr : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hm : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  exact (div_eq_zero_iff.mp ((mul_eq_zero.mp hc.symm).resolve_left hr)).resolve_right hm

/-- Main-diagonal evaluation $T(r, r) = 1$ for all $r \in \mathbb{N}$. -/
@[simp, grind =] theorem centralFactorialSecond_self (r : ℕ) : centralFactorialSecond r r = 1 := by
  obtain ⟨u, hu0, hcoeff⟩ := centralFactorialSecond_rat_coeff r
  have hc := hcoeff r
  simp only [le_refl, ↓reduceIte, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    map_pow, hu0, one_pow] at hc
  have hr : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  rw [mul_div_cancel₀ _ hr] at hc
  exact hc.symm

@[simp] theorem PowerSeries.constantCoeff_centralFactorialSecondSeries {R : Type*} [CommRing R]
    [Algebra ℚ R] (r : ℕ) :
    PowerSeries.constantCoeff (PowerSeries.centralFactorialSecondSeries R r) =
      if r = 0 then 1 else 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_centralFactorialSecondSeries]
  cases r with
  | zero => simp
  | succ r => simp [centralFactorialSecond_eq_zero_of_lt (Nat.zero_lt_succ r)]

/-! ### Formal degenerate exponential and logarithm power series -/

namespace PowerSeries

section DegExpLog

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The formal degenerate exponential power series
$e_\lambda^x(X) = \sum_{k=0}^{\infty} \frac{(x)_{k, \lambda}}{k!} X^k \in R\llbracket X \rrbracket$
over a commutative $\mathbb{Q}$-algebra $R$. -/
def degExp (lam x : R) : R⟦X⟧ :=
  PowerSeries.mk fun k ↦ (k.factorial : ℚ)⁻¹ • degenerateDescFactorial lam x k

/-- Unfolding identity for `PowerSeries.degExp`. -/
theorem degExp_def (lam x : R) :
    degExp lam x = PowerSeries.mk fun k ↦ (k.factorial : ℚ)⁻¹ • degenerateDescFactorial lam x k :=
  rfl

@[simp, grind =] theorem coeff_degExp (lam x : R) (k : ℕ) :
    coeff k (degExp lam x) = (k.factorial : ℚ)⁻¹ • degenerateDescFactorial lam x k := coeff_mk _ _

@[simp] theorem constantCoeff_degExp (lam x : R) : constantCoeff (degExp lam x) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_degExp]; simp

@[simp] theorem degExp_zero_right (lam : R) : degExp lam 0 = 1 := by ext k; cases k <;> simp

@[simp] theorem degExp_zero_left (x : R) : degExp 0 x = rescale x (exp R) := by
  ext k; simp [Algebra.smul_def, one_div, mul_comm]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `degExp`. -/
@[simp] theorem map_degExp {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (lam x : R) :
    map f (degExp lam x) = degExp (f lam) (f x) := by
  ext k
  simp only [coeff_map, coeff_degExp, Algebra.smul_def, map_mul, RingHom.map_rat_algebraMap,
    RingHom.map_degenerateDescFactorial]

private lemma inv_factorial_mul_inv_factorial_eq {n k : ℕ} (hk : k ≤ n) :
    (k.factorial : ℚ)⁻¹ * ((n - k).factorial : ℚ)⁻¹ =
      (n.factorial : ℚ)⁻¹ * (n.choose k : ℚ) := by
  have hch : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
      (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hk0, hnk0, hn0]; linarith

/-- Formal addition law $e_\lambda^{x + y}(X) = e_\lambda^x(X)\, e_\lambda^y(X)$ over any
commutative $\mathbb{Q}$-algebra $R$. -/
theorem degExp_add (lam x y : R) : degExp lam (x + y) = degExp lam x * degExp lam y := by
  ext n
  rw [coeff_degExp, degenerateDescFactorial_add, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [coeff_degExp, Algebra.smul_def]
  have hq : algebraMap ℚ R (n.factorial : ℚ)⁻¹ * (n.choose k : R) =
      algebraMap ℚ R (k.factorial : ℚ)⁻¹ * algebraMap ℚ R ((n - k).factorial : ℚ)⁻¹ := by
    rw [← map_mul, ← map_natCast (algebraMap ℚ R) (n.choose k), ← map_mul,
      inv_factorial_mul_inv_factorial_eq hkn]
  linear_combination degenerateDescFactorial lam x k * degenerateDescFactorial lam y (n - k) * hq

/-- Formal inverse law $e_\lambda^x(X)\, e_\lambda^{-x}(X) = 1$. -/
theorem degExp_mul_neg (lam x : R) : degExp lam x * degExp lam (-x) = 1 := by
  rw [← degExp_add, add_neg_cancel, degExp_zero_right]

/-- The formal degenerate logarithm series
$L_\lambda(X) = X \cdot D_R(\lambda X)
= \sum_{n=0}^{\infty} \frac{(-\lambda)^n}{n + 1} X^{n + 1} \in R\llbracket X \rrbracket$,
representing $\frac{1}{\lambda} \log(1 + \lambda X)$ without requiring $\lambda$ to be a unit. -/
noncomputable def degLog (lam : R) : R⟦X⟧ :=
  PowerSeries.X * PowerSeries.rescale lam (PowerSeries.daehee R)

/-- Unfolding identity for `PowerSeries.degLog`. -/
theorem degLog_def (lam : R) :
    degLog lam = PowerSeries.X * PowerSeries.rescale lam (PowerSeries.daehee R) := rfl

@[simp, grind =] theorem coeff_degLog_zero (lam : R) : coeff 0 (degLog lam) = 0 := by
  simp [degLog_def]

@[simp, grind =] theorem coeff_degLog_succ (lam : R) (n : ℕ) :
    coeff (n + 1) (degLog lam) = (-lam) ^ n * algebraMap ℚ R (1 / (n + 1 : ℚ)) := by
  rw [degLog_def, coeff_succ_X_mul, coeff_rescale, coeff_daehee, daeheeNumber_div_factorial]
  have h1 : ((-1 : ℚ) ^ n / (n + 1 : ℚ)) = (-1 : ℚ) ^ n * (1 / (n + 1 : ℚ)) := by ring
  rw [h1, map_mul, map_pow, map_neg, map_one, ← mul_assoc, neg_eq_neg_one_mul lam, mul_pow,
    mul_comm (lam ^ n)]

@[simp] theorem constantCoeff_degLog (lam : R) : constantCoeff (degLog lam) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_degLog_zero]

@[simp] theorem degLog_zero : degLog (0 : R) = X := by
  ext n; rcases n with _ | (_ | n) <;> simp [coeff_X]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `degLog`. -/
@[simp] theorem map_degLog {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (lam : R) :
    map f (degLog lam) = degLog (f lam) := by ext n; cases n <;> simp [RingHom.map_rat_algebraMap]

/-- Identity $\lambda \cdot L_\lambda(X) = \log(1 + \lambda X)$ in
$R\llbracket X \rrbracket$ over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem C_mul_degLog (lam : R) : C lam * degLog lam = rescale lam (log R) := by
  rw [degLog_def, ← X_mul_daehee_eq_log, map_mul, rescale_X, ← mul_assoc]

end DegExpLog

end PowerSeries

/-! ### Real degenerate exponential function -/

namespace Real

/-- The real degenerate exponential function
$e_\lambda^x(t) = (1 + \lambda t)^{x / \lambda}$ for $\lambda \neq 0$, extended continuously at
$\lambda = 0$ by $e_0^x(t) = e^{xt}$. -/
noncomputable def degenerateExp (lam x t : ℝ) : ℝ :=
  if lam = 0 then Real.exp (x * t) else (1 + lam * t) ^ (x / lam)

/-- Unfolding identity for `Real.degenerateExp`. -/
theorem degenerateExp_def (lam x t : ℝ) :
    Real.degenerateExp lam x t =
      if lam = 0 then Real.exp (x * t) else (1 + lam * t) ^ (x / lam) := rfl

@[simp, grind =] theorem degenerateExp_zero_left (x t : ℝ) :
    Real.degenerateExp 0 x t = Real.exp (x * t) := by simp [degenerateExp_def]

/-- Evaluation formula $e_\lambda^x(t) = (1 + \lambda t)^{x / \lambda}$ for $\lambda \neq 0$. -/
theorem degenerateExp_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (x t : ℝ) :
    Real.degenerateExp lam x t = (1 + lam * t) ^ (x / lam) := by simp [degenerateExp_def, hlam]

@[simp, grind =] theorem degenerateExp_zero_right (lam t : ℝ) : Real.degenerateExp lam 0 t = 1 := by
  by_cases h : lam = 0 <;> simp [degenerateExp_def, h]

@[simp, grind =] theorem degenerateExp_zero_arg (lam x : ℝ) : Real.degenerateExp lam x 0 = 1 := by
  by_cases h : lam = 0 <;> simp [degenerateExp_def, h]

/-- Addition law $e_\lambda^{x + y}(t) = e_\lambda^x(t)\, e_\lambda^y(t)$ whenever
$1 + \lambda t > 0$. -/
theorem degenerateExp_add {lam : ℝ} (x y t : ℝ) (hpos : 0 < 1 + lam * t) :
    Real.degenerateExp lam (x + y) t =
      Real.degenerateExp lam x t * Real.degenerateExp lam y t := by
  by_cases h : lam = 0
  · subst h; simp [add_mul, Real.exp_add]
  · simp only [degenerateExp_of_ne_zero h, add_div]; exact Real.rpow_add hpos (x / lam) (y / lam)

/-- Classical limit $\lim_{\lambda \to 0} e_\lambda^x(t) = e^{xt}$ for all $x, t \in \mathbb{R}$. -/
theorem tendsto_degenerateExp_zero (x t : ℝ) :
    Filter.Tendsto (fun lam ↦ Real.degenerateExp lam x t) (𝓝 0) (𝓝 (Real.exp (x * t))) := by
  have hderiv : HasDerivAt (fun lam : ℝ ↦ Real.log (1 + lam * t)) t 0 := by
    have h1 : HasDerivAt (fun lam : ℝ ↦ 1 + lam * t) t 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const t).const_add 1
    simpa using h1.log (by norm_num : (1 : ℝ) + 0 * t ≠ 0)
  have hslope : Filter.Tendsto (fun lam : ℝ ↦ Real.log (1 + lam * t) / lam) (𝓝[≠] 0) (𝓝 t) :=
    hderiv.tendsto_slope_zero.congr fun lam ↦ by simp [div_eq_inv_mul]
  have hwithin :
      Filter.Tendsto (fun lam ↦ Real.degenerateExp lam x t) (𝓝[≠] 0) (𝓝 (Real.exp (x * t))) := by
    have hexp : Filter.Tendsto (fun lam ↦ Real.exp (x * (Real.log (1 + lam * t) / lam)))
        (𝓝[≠] 0) (𝓝 (Real.exp (x * t))) :=
      (Real.continuous_exp.tendsto (x * t)).comp (hslope.const_mul x)
    have hpos_ev : ∀ᶠ lam in 𝓝 (0 : ℝ), 0 < 1 + lam * t := by
      have hc : Continuous (fun lam : ℝ ↦ (1 : ℝ) + lam * t) := by fun_prop
      have ht1 : Filter.Tendsto (fun lam : ℝ ↦ (1 : ℝ) + lam * t) (𝓝 0) (𝓝 1) := by
        simpa using hc.tendsto 0
      exact ht1.eventually (Ioi_mem_nhds zero_lt_one)
    refine hexp.congr' ?_
    filter_upwards [nhdsWithin_le_nhds hpos_ev, self_mem_nhdsWithin] with lam hpos hne
    rw [degenerateExp_of_ne_zero hne, Real.rpow_def_of_pos hpos]; congr 1; ring
  rw [← nhdsNE_sup_pure (0 : ℝ)]
  refine hwithin.sup ?_
  simpa [Real.degenerateExp_zero_left] using
    tendsto_pure_nhds (fun lam : ℝ ↦ Real.degenerateExp lam x t) 0

/-- Convergent Taylor expansion
$\sum_{k=0}^{\infty} (x)_{k, \lambda} \frac{t^k}{k!} = e_\lambda^x(t)$ for all
$\lambda, x, t \in \mathbb{R}$ satisfying $|\lambda t| < 1$. -/
theorem hasSum_degenerateExp {lam x t : ℝ} (h : |lam * t| < 1) :
    HasSum (fun k : ℕ ↦ degenerateDescFactorial lam x k * (t ^ k / (k.factorial : ℝ)))
      (Real.degenerateExp lam x t) := by
  by_cases hlam : lam = 0
  · subst hlam
    simp only [degenerateDescFactorial_zero_left, degenerateExp_zero_left]
    have hexp := NormedSpace.expSeries_div_hasSum_exp (x * t)
    rw [← Real.exp_eq_exp_ℝ] at hexp
    exact hexp.congr_fun fun k ↦ by rw [mul_pow]; ring
  · rw [degenerateExp_of_ne_zero hlam]
    refine (Real.hasSum_choose_mul_pow (a := x / lam) h).congr_fun fun k ↦ ?_
    have hch : (k.factorial : ℝ) * Ring.choose (x / lam) k =
        (descPochhammer ℝ k).eval (x / lam) := by
      rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
      induction k with
      | zero => simp
      | succ k ih =>
        rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
          Polynomial.eval_mul, ih, Polynomial.smeval_sub, Polynomial.smeval_X,
          Polynomial.smeval_natCast]; simp
    have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hscale : lam ^ k * (descPochhammer ℝ k).eval (x / lam) =
        degenerateDescFactorial lam x k := by
      rw [← degenerateDescFactorial_one_left, pow_mul_degenerateDescFactorial, mul_one,
        mul_div_cancel₀ x hlam]
    rw [← hscale, ← hch, mul_pow]
    field_simp [hk0]

/-- `tsum` form $e_\lambda^x(t) = \sum_{k=0}^{\infty} (x)_{k, \lambda} \frac{t^k}{k!}$ for all
$\lambda, x, t \in \mathbb{R}$ satisfying $|\lambda t| < 1$. -/
theorem tsum_degenerateExp {lam x t : ℝ} (h : |lam * t| < 1) :
    Real.degenerateExp lam x t =
      ∑' k : ℕ, degenerateDescFactorial lam x k * (t ^ k / (k.factorial : ℝ)) :=
  (hasSum_degenerateExp h).tsum_eq.symm

end Real

/-! ### Non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness on `ℚ` and `ℚ⟦X⟧`: exhibits concrete nontrivial evaluations of
`degenerateDescFactorial`, `degenerateStirlingFirst`, `daeheeNumber`, and `centralFactorialSecond`,
along with strict separation between $\lambda = 2$ and $\lambda = 0$ on both numbers and formal
power series. -/
theorem exists_degenerateStirling_witness :
    Nontrivial ℚ ∧ Nontrivial ℚ⟦X⟧ ∧
      degenerateDescFactorial (2 : ℚ) 3 3 = -3 ∧
      degenerateDescFactorial (0 : ℚ) 3 3 = 27 ∧
      degenerateStirlingFirst (2 : ℚ) 3 2 = -6 ∧
      degenerateStirlingFirst (0 : ℚ) 3 2 = 0 ∧
      daeheeNumber 1 = -1 / 2 ∧ daeheeNumber 2 = 2 / 3 ∧
      centralFactorialSecond 3 1 = 1 / 4 ∧ centralFactorialSecond 2 1 = 0 ∧
      PowerSeries.degExp (2 : ℚ) 3 ≠ PowerSeries.degExp (0 : ℚ) 3 ∧
      PowerSeries.degLog (2 : ℚ) ≠ PowerSeries.degLog (0 : ℚ) := by
  have hfac2 : degenerateDescFactorial (2 : ℚ) 3 3 = -3 := by
    norm_num [degenerateDescFactorial_def, Finset.prod_range_succ]
  have hfac0 : degenerateDescFactorial (0 : ℚ) 3 3 = 27 := by norm_num
  have hst2 : degenerateStirlingFirst (2 : ℚ) 3 2 = -6 := by
    simp [degenerateStirlingFirst_def, Nat.signedStirlingFirst_def, Nat.stirlingFirst]; norm_num
  refine ⟨inferInstance, inferInstance, hfac2, hfac0, hst2, by simp, daeheeNumber_one,
    daeheeNumber_two, centralFactorialSecond_three_one, centralFactorialSecond_two_one,
    fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have h3 := congrArg (PowerSeries.coeff 3) heq
    rw [PowerSeries.coeff_degExp, PowerSeries.coeff_degExp, hfac2, hfac0] at h3
    norm_num at h3
  · have h2 := congrArg (PowerSeries.coeff 2) heq
    rw [PowerSeries.coeff_degLog_succ, PowerSeries.coeff_degLog_succ] at h2
    norm_num at h2

/-- Sharpness witness for the domain guards in `Real.degenerateExp_add` and
`Real.tsum_daeheeNumber_div_factorial`: dropping $0 < 1 + \lambda t$ at $(\lambda, x, y, t) =
(1, 1, -1, -1)$ breaks the addition law, and dropping $t \neq 0$ at $t = 0$ breaks the Daehee
`tsum` identity under totalized division by zero. -/
theorem exists_degenerateExp_guard_witness :
    Nontrivial ℝ ∧
      Real.degenerateExp 1 (1 + (-1)) (-1) ≠
        Real.degenerateExp 1 1 (-1) * Real.degenerateExp 1 (-1) (-1) ∧
      Real.log (1 + 0) / 0 ≠
        ∑' n : ℕ, (daeheeNumber n : ℝ) * ((0 : ℝ) ^ n / (n.factorial : ℝ)) := by
  refine ⟨inferInstance, by simp [Real.degenerateExp_def], ?_⟩
  have htsum : ∑' n : ℕ, (daeheeNumber n : ℝ) * ((0 : ℝ) ^ n / (n.factorial : ℝ)) = 1 := by
    rw [tsum_eq_single 0]
    · simp
    · intro n hn; simp [zero_pow hn]
  rw [htsum]; norm_num
