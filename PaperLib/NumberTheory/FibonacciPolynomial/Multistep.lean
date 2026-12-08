module

public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas
public import PaperLib.NumberTheory.Diophantine.KBonacci.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Multistep Fibonacci Sequences and Ordinary Generating Functions

This module defines the $m$-step Fibonacci numbers $F_n^{(m)}$ (`Nat.fibStep`) for all step
counts $m \ge 1$ and indices $n \in \mathbb{N}$, establishes their recurrence relations, small-step
specializations (`Nat.fibStep_one_left`, `Nat.fibStep_two_left`, `Nat.tetranacci`,
`Nat.pentanacci`), relates `Nat.fibStep` to the shifted $k$-bonacci sequence
`PaperLib.Nat.kBonacci` and `PaperLib.Nat.tribonacci` from
`PaperLib.NumberTheory.Diophantine.KBonacci.Basic`, and derives the
rational-denominator identities in the formal power series ring `PowerSeries R` (`R⟦X⟧`) for the
ordinary generating functions of the $m$-step Fibonacci, Jacobsthal, and Pell sequences
(`PowerSeries.fibStepGenSeries`, `PowerSeries.jacobsthalGenSeries`, `PowerSeries.pellGenSeries`).

## Main declarations

* `Nat.fibStep`: the $m$-step Fibonacci sequence $F_n^{(m)}$ with $F_0^{(m)} = 0$, $F_1^{(m)} = 1$
  for $m \ge 1$, and $F_n^{(m)} = \sum_{j=1}^m F_{n-j}^{(m)}$ for $n \ge 2$ (using truncated
  subtraction on $\mathbb{N}$, so $F_{n-j}^{(m)} = F_0^{(m)} = 0$ whenever $j \ge n$), together
  with `Nat.fibStep_zero_left`, `Nat.fibStep_zero_right`, `Nat.fibStep_one_right`,
  `Nat.fibStep_of_two_le`, `Nat.fibStep_add_two`, `Nat.fibStep_one_left`, and
  `Nat.fibStep_two_left`.
* `Nat.fibStep_succ_eq_kBonacci`, `Nat.fibStep_three_eq_tribonacci_succ`: shift identities
  linking `Nat.fibStep m` ($F_0^{(m)} = 0, F_1^{(m)} = 1$) to `PaperLib.Nat.kBonacci m` and
  `PaperLib.Nat.tribonacci` ($F_0^{(k)} = \cdots = F_{k-2}^{(k)} = 0, F_{k-1}^{(k)} = 1$).
* `Nat.tetranacci`, `Nat.pentanacci`: standard $4$-step and $5$-step Fibonacci sequences with
  explicit initial values and four- and five-term recurrences.
* `PowerSeries.fibStepGenSeries`, `PowerSeries.jacobsthalGenSeries`,
  `PowerSeries.pellGenSeries`: ordinary generating functions in `R⟦X⟧` over any semiring `R`,
  together with the fundamental polynomial-multiplier identities
  `PowerSeries.one_sub_sum_X_pow_mul_fibStepGenSeries`,
  `PowerSeries.one_sub_X_sub_two_X_sq_mul_jacobsthalGenSeries`, and
  `PowerSeries.one_sub_two_X_sub_X_sq_mul_pellGenSeries` over any commutative ring `R`.
-/

public section

namespace Nat

/-- Auxiliary strong-recursion definition of the $m$-step Fibonacci sequence for `1 ≤ m`. -/
private def fibStepAux (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    (Finset.Icc 1 (min m (n + 1))).attach.sum fun ⟨j, hj⟩ ↦
      have : n + 2 - j < n + 2 := by
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        omega
      fibStepAux m (n + 2 - j)

/-- The $m$-step Fibonacci number $F_n^{(m)}$, defined to be `0` when `m = 0` or `n = 0`, `1` when
`1 ≤ m` and `n = 1`, and `∑ j ∈ Finset.Icc 1 m, fibStep m (n - j)` for `1 ≤ m` and `2 ≤ n`. -/
def fibStep (m n : ℕ) : ℕ :=
  if m = 0 then 0 else fibStepAux m n

@[simp, grind =]
theorem fibStep_zero_left (n : ℕ) : fibStep 0 n = 0 := by
  simp [fibStep]

@[simp, grind =]
theorem fibStep_zero_right (m : ℕ) : fibStep m 0 = 0 := by
  simp [fibStep, fibStepAux]

@[simp, grind =]
theorem fibStep_one_right {m : ℕ} (hm : 1 ≤ m) : fibStep m 1 = 1 := by
  have hm0 : m ≠ 0 := by omega
  simp [fibStep, fibStepAux, hm0]

/-- Recurrence relation `fibStep m n = ∑ j ∈ Finset.Icc 1 m, fibStep m (n - j)` for `1 ≤ m` and
`2 ≤ n`. Since `fibStep m 0 = 0`, terms with `j ≥ n` contribute `0` under truncated subtraction
on `ℕ`. -/
theorem fibStep_of_two_le {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    fibStep m n = ∑ j ∈ Finset.Icc 1 m, fibStep m (n - j) := by
  have hm0 : m ≠ 0 := by omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 2 k]
  simp only [fibStep, hm0, ↓reduceIte, fibStepAux]
  rw [Finset.sum_attach (Finset.Icc 1 (min m (k + 1))) (fun j ↦ fibStepAux m (k + 2 - j))]
  refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hnot ↦ ?_)
  · simp only [Finset.mem_Icc, le_min_iff] at hj ⊢
    exact ⟨hj.1, hj.2.1⟩
  · simp only [Finset.mem_Icc, le_min_iff] at hj hnot
    have hzero : k + 2 - j = 0 := by omega
    rw [hzero]
    simp [fibStepAux]

/-- Shifted recurrence `fibStep m (n + 2) = ∑ j ∈ Finset.Icc 1 m, fibStep m (n + 2 - j)` for all
`1 ≤ m` and `n : ℕ`. -/
theorem fibStep_add_two {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    fibStep m (n + 2) = ∑ j ∈ Finset.Icc 1 m, fibStep m (n + 2 - j) :=
  fibStep_of_two_le hm (by omega)

/-- Piecewise defining equation for `Nat.fibStep`. -/
theorem fibStep_def (m n : ℕ) :
    fibStep m n =
      if m = 0 then 0
      else if n = 0 then 0
      else if n = 1 then 1
      else ∑ j ∈ Finset.Icc 1 m, fibStep m (n - j) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    rcases n with _ | _ | k
    · simp
    · simp [hm0, fibStep_one_right hm1]
    · simp [hm0, fibStep_add_two hm1 k]

/-- The $1$-step Fibonacci sequence satisfies `fibStep 1 n = if n = 0 then 0 else 1`. -/
theorem fibStep_one_left (n : ℕ) : fibStep 1 n = if n = 0 then 0 else 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simp
    · rw [fibStep_add_two (by omega)]
      simp only [Finset.Icc_self, Finset.sum_singleton, show k + 2 - 1 = k + 1 by omega,
        ih (k + 1) (by omega), Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]

/-- The $2$-step Fibonacci sequence coincides with `Nat.fib`. -/
@[simp, grind =]
theorem fibStep_two_left (n : ℕ) : fibStep 2 n = Nat.fib n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [fibStep_add_two (by omega), show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
      Finset.sum_pair (by omega), show k + 2 - 1 = k + 1 by omega,
      show k + 2 - 2 = k by omega, ih1, ih0, Nat.fib_add_two, add_comm]

/-- Shift bridge relating `Nat.fibStep m` ($F_0^{(m)} = 0, F_1^{(m)} = 1$) to
`PaperLib.Nat.kBonacci m` ($F_0^{(m)} = \cdots = F_{m-2}^{(m)} = 0, F_{m-1}^{(m)} = 1$) for
`2 ≤ m`. -/
theorem fibStep_succ_eq_kBonacci {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    fibStep m (n + 1) = PaperLib.Nat.kBonacci m (n + m - 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | k
    · rw [fibStep_one_right (by omega), zero_add, PaperLib.Nat.kBonacci_sub_one (by omega)]
    · rw [fibStep_add_two (by omega), show k + 1 + m - 1 = k + m by omega,
        PaperLib.Nat.kBonacci_add_eq_sum (by omega)]
      refine Finset.sum_bij (fun j _ ↦ k + m - j) (fun j hj ↦ ?_)
        (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun i hi ↦ ?_) (fun j hj ↦ ?_)
      · simp only [Finset.mem_Icc] at hj
        simp only [Finset.mem_Ico]
        omega
      · simp only [Finset.mem_Icc] at hj₁ hj₂
        omega
      · simp only [Finset.mem_Ico] at hi
        exact ⟨k + m - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · simp only [Finset.mem_Icc] at hj
        rcases le_or_gt j (k + 1) with hle | hgt
        · have hsub : k + 2 - j = (k + 1 - j) + 1 := by omega
          rw [hsub, ih (k + 1 - j) (by omega)]
          congr 1
          omega
        · have hzero1 : k + 2 - j = 0 := by omega
          rw [hzero1, fibStep_zero_right, PaperLib.Nat.kBonacci_eq_zero_of_lt (by omega)]

/-- Shift bridge relating `Nat.fibStep 3` (`0, 1, 1, 2, 4, ...`) to `PaperLib.Nat.tribonacci`
(`0, 0, 1, 1, 2, 4, ...`). -/
theorem fibStep_three_eq_tribonacci_succ (n : ℕ) :
    fibStep 3 n = PaperLib.Nat.tribonacci (n + 1) := by
  rcases n with _ | k
  · simp
  · rw [fibStep_succ_eq_kBonacci (by omega) k, PaperLib.Nat.tribonacci_def]
    congr 1

/-- The Tetranacci sequence $Q_n = F_n^{(4)}$ (`0, 1, 1, 2, 4, 8, 15, ...`). -/
def tetranacci (n : ℕ) : ℕ := fibStep 4 n

/-- Explicit unfolding equation for `Nat.tetranacci`. -/
theorem tetranacci_def (n : ℕ) : tetranacci n = fibStep 4 n := by
  simp [tetranacci]

@[simp, grind =] theorem tetranacci_zero : tetranacci 0 = 0 := fibStep_zero_right 4

@[simp, grind =] theorem tetranacci_one : tetranacci 1 = 1 := fibStep_one_right (by omega)

@[simp, grind =] theorem tetranacci_two : tetranacci 2 = 1 := by
  rw [tetranacci_def, fibStep_add_two (by omega) 0]
  simp [show Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) by decide]

@[simp, grind =] theorem tetranacci_three : tetranacci 3 = 2 := by
  rw [tetranacci_def, fibStep_of_two_le (by omega) (by omega)]
  have h2 : fibStep 4 2 = 1 := tetranacci_two
  simp [show Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) by decide, h2]

/-- Four-term recurrence `tetranacci (n + 4) = tetranacci (n + 3) + tetranacci (n + 2) +
tetranacci (n + 1) + tetranacci n`. -/
@[simp, grind =]
theorem tetranacci_add_four (n : ℕ) :
    tetranacci (n + 4) =
      tetranacci (n + 3) + tetranacci (n + 2) + tetranacci (n + 1) + tetranacci n := by
  rw [tetranacci_def, fibStep_of_two_le (by omega) (by omega),
    show Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) by decide]
  simp [tetranacci_def, show n + 4 - 1 = n + 3 by omega, show n + 4 - 2 = n + 2 by omega,
    show n + 4 - 3 = n + 1 by omega, show n + 4 - 4 = n by omega, add_assoc]

/-- The Pentanacci sequence $P_n = F_n^{(5)}$ (`0, 1, 1, 2, 4, 8, 16, 31, ...`). -/
def pentanacci (n : ℕ) : ℕ := fibStep 5 n

/-- Explicit unfolding equation for `Nat.pentanacci`. -/
theorem pentanacci_def (n : ℕ) : pentanacci n = fibStep 5 n := by
  simp [pentanacci]

@[simp, grind =] theorem pentanacci_zero : pentanacci 0 = 0 := fibStep_zero_right 5

@[simp, grind =] theorem pentanacci_one : pentanacci 1 = 1 := fibStep_one_right (by omega)

@[simp, grind =] theorem pentanacci_two : pentanacci 2 = 1 := by
  rw [pentanacci_def, fibStep_add_two (by omega) 0]
  simp [show Finset.Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) by decide]

@[simp, grind =] theorem pentanacci_three : pentanacci 3 = 2 := by
  rw [pentanacci_def, fibStep_of_two_le (by omega) (by omega)]
  have h2 : fibStep 5 2 = 1 := pentanacci_two
  simp [show Finset.Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) by decide, h2]

@[simp, grind =] theorem pentanacci_four : pentanacci 4 = 4 := by
  rw [pentanacci_def, fibStep_of_two_le (by omega) (by omega)]
  have h2 : fibStep 5 2 = 1 := pentanacci_two
  have h3 : fibStep 5 3 = 2 := pentanacci_three
  simp [show Finset.Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) by decide, h2, h3]

/-- Five-term recurrence `pentanacci (n + 5) = pentanacci (n + 4) + pentanacci (n + 3) +
pentanacci (n + 2) + pentanacci (n + 1) + pentanacci n`. -/
@[simp, grind =]
theorem pentanacci_add_five (n : ℕ) :
    pentanacci (n + 5) =
      pentanacci (n + 4) + pentanacci (n + 3) + pentanacci (n + 2) +
        pentanacci (n + 1) + pentanacci n := by
  rw [pentanacci_def, fibStep_of_two_le (by omega) (by omega),
    show Finset.Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) by decide]
  simp [pentanacci_def, show n + 5 - 1 = n + 4 by omega, show n + 5 - 2 = n + 3 by omega,
    show n + 5 - 3 = n + 2 by omega, show n + 5 - 4 = n + 1 by omega,
    show n + 5 - 5 = n by omega, add_assoc]

end Nat

namespace PowerSeries

/-- Ordinary generating function `∑_{n ≥ 0} F_n^{(m)} X^n` of the $m$-step Fibonacci sequence over a
semiring `R`. -/
noncomputable def fibStepGenSeries (R : Type*) [Semiring R] (m : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (Nat.fibStep m n : R)

/-- Unfolding equation for `PowerSeries.fibStepGenSeries`. -/
theorem fibStepGenSeries_def (R : Type*) [Semiring R] (m : ℕ) :
    fibStepGenSeries R m = PowerSeries.mk fun n ↦ (Nat.fibStep m n : R) := by
  simp [fibStepGenSeries]

@[simp, grind =]
theorem coeff_fibStepGenSeries (R : Type*) [Semiring R] (m n : ℕ) :
    coeff n (fibStepGenSeries R m) = (Nat.fibStep m n : R) := by
  simp [fibStepGenSeries]

@[simp, grind =]
theorem constantCoeff_fibStepGenSeries (R : Type*) [Semiring R] (m : ℕ) :
    constantCoeff (fibStepGenSeries R m) = 0 := by
  simp [← coeff_zero_eq_constantCoeff]

/-- Fundamental generating-function identity `(1 - ∑_{j=1}^m X^j) * F^{(m)}(X) = X` in `R⟦X⟧`
for every commutative ring `R` and step count `1 ≤ m`. -/
theorem one_sub_sum_X_pow_mul_fibStepGenSeries (R : Type*) [CommRing R] {m : ℕ} (hm : 1 ≤ m) :
    (1 - ∑ j ∈ Finset.Icc 1 m, (X : PowerSeries R) ^ j) * fibStepGenSeries R m = X := by
  ext n
  rw [sub_mul, one_mul, Finset.sum_mul, map_sub, map_sum]
  simp_rw [coeff_X_pow_mul', coeff_fibStepGenSeries]
  rcases n with _ | _ | k
  · simp
  · have hsum :
        ∑ j ∈ Finset.Icc 1 m,
          (if j ≤ 1 then (Nat.fibStep m (1 - j) : R) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      split_ifs with hle
      · have : j = 1 := by omega
        subst this
        simp
      · rfl
    rw [show 0 + 1 = 1 by omega, hsum, sub_zero, Nat.fibStep_one_right hm, Nat.cast_one,
      coeff_one_X]
  · have hsum :
        ∑ j ∈ Finset.Icc 1 m,
          (if j ≤ k + 2 then (Nat.fibStep m (k + 2 - j) : R) else 0) =
        ∑ j ∈ Finset.Icc 1 m, (Nat.fibStep m (k + 2 - j) : R) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hle
      · rfl
      · have hzero : k + 2 - j = 0 := by omega
        simp [hzero]
    rw [show k + 1 + 1 = k + 2 by omega, hsum, Nat.fibStep_add_two hm k, Nat.cast_sum,
      sub_self, coeff_X]
    simp

/-- Ordinary generating function `∑_{n ≥ 0} J_n X^n` of the Jacobsthal sequence over a semiring
`R`. -/
noncomputable def jacobsthalGenSeries (R : Type*) [Semiring R] : PowerSeries R :=
  PowerSeries.mk fun n ↦ (Nat.jacobsthalSeq n : R)

/-- Unfolding equation for `PowerSeries.jacobsthalGenSeries`. -/
theorem jacobsthalGenSeries_def (R : Type*) [Semiring R] :
    jacobsthalGenSeries R = PowerSeries.mk fun n ↦ (Nat.jacobsthalSeq n : R) := by
  simp [jacobsthalGenSeries]

@[simp, grind =]
theorem coeff_jacobsthalGenSeries (R : Type*) [Semiring R] (n : ℕ) :
    coeff n (jacobsthalGenSeries R) = (Nat.jacobsthalSeq n : R) := by
  simp [jacobsthalGenSeries]

@[simp, grind =]
theorem constantCoeff_jacobsthalGenSeries (R : Type*) [Semiring R] :
    constantCoeff (jacobsthalGenSeries R) = 0 := by
  simp [← coeff_zero_eq_constantCoeff]

/-- Generating-function identity `(1 - X - 2 X^2) * J(X) = X` in `R⟦X⟧` over any commutative
ring `R`. -/
theorem one_sub_X_sub_two_X_sq_mul_jacobsthalGenSeries (R : Type*) [CommRing R] :
    (1 - (X : PowerSeries R) - 2 * X ^ 2) * jacobsthalGenSeries R = X := by
  ext n
  rw [sub_mul, sub_mul, one_mul, two_mul, add_mul, map_sub, map_sub, map_add,
    show (X : PowerSeries R) * jacobsthalGenSeries R = X ^ 1 * jacobsthalGenSeries R by
      rw [pow_one],
    coeff_X_pow_mul' _ 1, coeff_X_pow_mul' _ 2, coeff_jacobsthalGenSeries]
  rcases n with _ | _ | k
  · simp
  · simp [coeff_one_X]
  · simp [Nat.jacobsthalSeq_add_two, coeff_X, show k + 1 + 1 = k + 2 by omega]
    ring

/-- Ordinary generating function `∑_{n ≥ 0} P_n X^n` of the Pell sequence over a semiring `R`. -/
noncomputable def pellGenSeries (R : Type*) [Semiring R] : PowerSeries R :=
  PowerSeries.mk fun n ↦ (Nat.pell n : R)

/-- Unfolding equation for `PowerSeries.pellGenSeries`. -/
theorem pellGenSeries_def (R : Type*) [Semiring R] :
    pellGenSeries R = PowerSeries.mk fun n ↦ (Nat.pell n : R) := by
  simp [pellGenSeries]

@[simp, grind =]
theorem coeff_pellGenSeries (R : Type*) [Semiring R] (n : ℕ) :
    coeff n (pellGenSeries R) = (Nat.pell n : R) := by
  simp [pellGenSeries]

@[simp, grind =]
theorem constantCoeff_pellGenSeries (R : Type*) [Semiring R] :
    constantCoeff (pellGenSeries R) = 0 := by
  simp [← coeff_zero_eq_constantCoeff]

/-- Generating-function identity `(1 - 2 X - X^2) * P(X) = X` in `R⟦X⟧` over any commutative
ring `R`. -/
theorem one_sub_two_X_sub_X_sq_mul_pellGenSeries (R : Type*) [CommRing R] :
    (1 - 2 * (X : PowerSeries R) - X ^ 2) * pellGenSeries R = X := by
  ext n
  rw [sub_mul, sub_mul, one_mul, two_mul, add_mul, map_sub, map_sub, map_add,
    show (X : PowerSeries R) * pellGenSeries R = X ^ 1 * pellGenSeries R by
      rw [pow_one],
    coeff_X_pow_mul' _ 1, coeff_X_pow_mul' _ 2, coeff_pellGenSeries]
  rcases n with _ | _ | k
  · simp
  · simp [coeff_one_X]
  · simp [Nat.pell_add_two, coeff_X, show k + 1 + 1 = k + 2 by omega]
    ring

end PowerSeries
