module

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import PaperLib.Data.Int.Lucas
public import PaperLib.Data.Nat.Zeckendorf
public import PaperLib.NumberTheory.FibonacciPolynomial.Basic
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Data.Int.Fib.Basic

/-!
# Lucas Polynomials, Two-Sided Integer Extensions, and Companion Sequences

This module develops the algebraic theory of the **Lucas polynomials** `Polynomial.lucasPoly R n`
over an arbitrary semiring `R`, extends both the Fibonacci and Lucas polynomials over a commutative
ring `R` to all integer indices (`Polynomial.fibonacciPolyZ`, `Polynomial.lucasPolyZ`), and derives
the two-sided recurrences, companion linear relations, and discriminant identities together with
their integer specializations to the bilateral Lucas (from `PaperLib.Data.Int.Lucas`), Pell,
Pell–Lucas, Jacobsthal, and Jacobsthal–Lucas sequences.

Over any semiring `R`, the Lucas polynomials are defined by $L_0(X) = 2$, $L_1(X) = X$, and
$L_{n+2}(X) = X L_{n+1}(X) + L_n(X)$, commute with semiring homomorphisms, specialize at $X = 1$ to
`Nat.lucas` and at $X = 2$ to `Nat.pellLucas`, and satisfy the companion linear relations
$L_{n+1}(X) = F_n(X) + F_{n+2}(X)$ and $(X^2 + 4) F_{n+1}(X) = L_n(X) + L_{n+2}(X)$. Over any
commutative ring `R`, evaluating $F_n(X)$ and $L_n(X)$ at $y \in R$ recovers the Lucas sequences
`LinearRecurrence.lucasU y (-1) n` and `LinearRecurrence.lucasV y (-1) n`, while extending to
$n \in \mathbb{Z}$ preserves the three-term recurrences and yields the global discriminant identity
$L_n(X)^2 - (X^2 + 4) F_n(X)^2 = 4(-1)^n$.

## Main declarations

* `Polynomial.lucasPoly`: recursive definition of the Lucas polynomials over a semiring `R`, with
  `Polynomial.lucasPoly_def`, `Polynomial.lucasPoly_zero`, `Polynomial.lucasPoly_one`,
  `Polynomial.lucasPoly_add_two`, `Polynomial.lucasPoly_two`, `Polynomial.lucasPoly_three`,
  `Polynomial.map_lucasPoly`, `Polynomial.eval_one_lucasPoly`, `Polynomial.lucasPoly_succ`,
  `Polynomial.X_sq_add_four_mul_fibonacciPoly_succ`, `Polynomial.eval_fibonacciPoly_eq_lucasU`, and
  `Polynomial.eval_lucasPoly_eq_lucasV`.
* `Polynomial.fibonacciPolyZ`, `Polynomial.lucasPolyZ`: two-sided integer-indexed Fibonacci and
  Lucas polynomials over a commutative ring `R`, with reflection laws
  `Polynomial.fibonacciPolyZ_neg_natCast`, `Polynomial.lucasPolyZ_neg_natCast`,
  `Polynomial.fibonacciPolyZ_neg`, `Polynomial.lucasPolyZ_neg`, two-sided recurrences
  `Polynomial.fibonacciPolyZ_add_two`, `Polynomial.fibonacciPolyZ_add_one`,
  `Polynomial.lucasPolyZ_add_two`, `Polynomial.lucasPolyZ_add_one`, base-change lemmas
  `Polynomial.map_fibonacciPolyZ`, `Polynomial.map_lucasPolyZ`, companion relations
  `Polynomial.lucasPolyZ_eq_add`, `Polynomial.X_sq_add_four_mul_fibonacciPolyZ`, and discriminant
  identity `Polynomial.lucasPolyZ_sq_sub_mul_fibonacciPolyZ_sq`.
* `Polynomial.eval_one_fibonacciPolyZ`, `Polynomial.eval_one_lucasPolyZ`,
  `Int.five_mul_fib_eq_lucas_add`, `Int.lucas_sq_eq`: evaluation of two-sided Fibonacci and Lucas
  polynomials at `1` in terms of `Int.fib` and `Int.lucas` (from `PaperLib.Data.Int.Lucas`) and
  the resulting integer companion and norm identities.
* `Nat.pell`, `Nat.pellLucas`, `Int.pell`, `Int.pellLucas`: natural-number and two-sided integer
  Pell and companion Pell–Lucas sequences, with polynomial specializations
  `Polynomial.eval_two_fibonacciPoly`, `Polynomial.eval_two_lucasPoly`,
  `Polynomial.eval_two_fibonacciPolyZ`, `Polynomial.eval_two_lucasPolyZ`, reflection and recurrence
  laws, and `Int.pellLucas_eq_pell_add`, `Int.eight_mul_pell_eq_pellLucas_add`, and
  `Int.pellLucas_sq_eq`.
* `Nat.jacobsthalSeq`, `Nat.jacobsthalLucas`: Jacobsthal and Jacobsthal–Lucas sequences, together
  with `Nat.cast_jacobsthalSeq_eq_lucasU`, `Nat.cast_jacobsthalLucas_eq_lucasV`,
  `Nat.three_mul_cast_jacobsthalSeq_eq`, and `Nat.cast_jacobsthalLucas_eq_add_pow`.
-/

public section

private lemma eq_of_linear_twoStep_int {A : Type*} [Ring A] (c : A) (u v : ℤ → A)
    (hu : ∀ n : ℤ, u (n + 2) = c * u (n + 1) + u n)
    (hv : ∀ n : ℤ, v (n + 2) = c * v (n + 1) + v n)
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (n : ℤ) : u n = v n := by
  suffices hd : ∀ m : ℤ, (u m - v m = 0) ∧ (u (m + 1) - v (m + 1) = 0) from
    sub_eq_zero.mp (hd n).1
  intro m
  induction m using Int.induction_on with
  | zero => simp [h0, h1]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have hsub : u (k + 1 + 1) - v (k + 1 + 1) =
        c * (u (k + 1) - v (k + 1)) + (u k - v k) := by
      rw [show (k : ℤ) + 1 + 1 = k + 2 by omega, hu k, hv k, mul_sub]; abel
    rw [hsub, ih.1, ih.2, mul_zero, add_zero]
  | pred k ih =>
    refine ⟨?_, by simpa only [sub_add_cancel] using ih.1⟩
    have hk := hu (-(k : ℤ) - 1)
    have hvk := hv (-(k : ℤ) - 1)
    rw [show -(k : ℤ) - 1 + 2 = -k + 1 by omega, show -(k : ℤ) - 1 + 1 = -k by omega] at hk hvk
    have hsub : u (-(k : ℤ) - 1) - v (-(k : ℤ) - 1) =
        (u (-(k : ℤ) + 1) - v (-(k : ℤ) + 1)) - c * (u (-k) - v (-k)) := by
      calc
        u (-(k : ℤ) - 1) - v (-(k : ℤ) - 1)
          = (c * u (-k) + u (-(k : ℤ) - 1)) - (c * v (-k) + v (-(k : ℤ) - 1)) -
              c * (u (-k) - v (-k)) := by rw [mul_sub]; abel
        _ = (u (-(k : ℤ) + 1) - v (-(k : ℤ) + 1)) - c * (u (-k) - v (-k)) := by rw [← hk, ← hvk]
    rw [hsub, ih.1, ih.2, mul_zero, sub_zero]

namespace Polynomial

/-! ### Lucas polynomials on `ℕ` -/

section Semiring

variable (R : Type*) [Semiring R]

/-- The sequence of Lucas polynomials `L_n(X) ∈ R[X]` over a semiring `R`, defined recursively by
`L_0(X) = 2`, `L_1(X) = X`, and `L_{n+2}(X) = X * L_{n+1}(X) + L_n(X)`. -/
@[expose] noncomputable def lucasPoly : ℕ → R[X]
  | 0 => 2 | 1 => X | n + 2 => X * lucasPoly (n + 1) + lucasPoly n

/-- Explicit recursive unfolding equation for `Polynomial.lucasPoly`. -/
theorem lucasPoly_def (n : ℕ) :
    lucasPoly R n = match n with
      | 0 => 2 | 1 => X | n + 2 => X * lucasPoly R (n + 1) + lucasPoly R n := by
  rcases n with _ | _ | _ <;> rfl

@[simp, grind =] theorem lucasPoly_zero : lucasPoly R 0 = 2 := rfl

@[simp, grind =] theorem lucasPoly_one : lucasPoly R 1 = X := rfl

/-- Three-term recurrence `L_{n+2}(X) = X * L_{n+1}(X) + L_n(X)` for Lucas polynomials. -/
@[simp, grind =]
theorem lucasPoly_add_two (n : ℕ) :
    lucasPoly R (n + 2) = X * lucasPoly R (n + 1) + lucasPoly R n := rfl

/-- The second Lucas polynomial is `X ^ 2 + 2`. -/
theorem lucasPoly_two : lucasPoly R 2 = X ^ 2 + 2 := by
  rw [show (2 : ℕ) = 0 + 2 from rfl, lucasPoly_add_two, lucasPoly_one, lucasPoly_zero, sq]

/-- The third Lucas polynomial is `X ^ 3 + 3 * X`. -/
theorem lucasPoly_three : lucasPoly R 3 = X ^ 3 + 3 * X := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, lucasPoly_add_two, lucasPoly_two, lucasPoly_one, mul_add,
    ← pow_succ', (commute_X (2 : R[X])).eq, add_assoc]
  congr 1
  calc
    2 * (X : R[X]) + X = 2 * X + 1 * X := by rw [one_mul]
    _ = (2 + 1) * X := (add_mul 2 1 X).symm
    _ = 3 * X := by norm_num

end Semiring

/-- Mapping coefficients along a semiring homomorphism preserves Lucas polynomials. -/
@[simp]
theorem map_lucasPoly {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : ℕ) :
    (lucasPoly R n).map f = lucasPoly S n := by
  induction n using Nat.twoStepInduction with
  | zero | one => simp
  | more n ih0 ih1 => simp [ih0, ih1]

section Semiring

variable (R : Type*) [Semiring R]

/-- Evaluating the `n`-th Lucas polynomial over a semiring `R` at `1` yields the `n`-th Lucas
number cast into `R`. -/
@[simp]
theorem eval_one_lucasPoly (n : ℕ) : (lucasPoly R n).eval 1 = (Nat.lucas n : R) := by
  induction n using Nat.twoStepInduction with
  | zero | one => simp
  | more n ih0 ih1 =>
    rw [lucasPoly_add_two, eval_add, (commute_X _).eq, eval_mul_X, ih1, ih0, mul_one,
      Nat.lucas_add_two, Nat.cast_add, add_comm]

/-- Companion identity `L_{n+1}(X) = F_n(X) + F_{n+2}(X)` over any semiring `R`. -/
theorem lucasPoly_succ (n : ℕ) :
    lucasPoly R (n + 1) = fibonacciPoly R n + fibonacciPoly R (n + 2) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [zero_add, lucasPoly_one, fibonacciPoly_zero, fibonacciPoly_two, zero_add]
  | one =>
    rw [show (1 + 1 : ℕ) = 2 from rfl, show (1 + 2 : ℕ) = 3 from rfl, lucasPoly_two,
      fibonacciPoly_one, fibonacciPoly_three, add_comm 1, add_assoc, one_add_one_eq_two]
  | more n ih0 ih1 =>
    rw [show n + 2 + 1 = (n + 1) + 2 from rfl, lucasPoly_add_two, ih1, ih0, mul_add,
      show n + 1 + 2 = (n + 2) + 1 from rfl, fibonacciPoly_add_two R (n + 2),
      fibonacciPoly_add_two R n]
    ac_rfl

/-- Companion identity `(X ^ 2 + 4) * F_{n+1}(X) = L_n(X) + L_{n+2}(X)` over any semiring `R`. -/
theorem X_sq_add_four_mul_fibonacciPoly_succ (n : ℕ) :
    (X ^ 2 + 4) * fibonacciPoly R (n + 1) = lucasPoly R n + lucasPoly R (n + 2) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [zero_add, fibonacciPoly_one, mul_one, lucasPoly_zero, lucasPoly_two, add_comm 2, add_assoc]
    norm_num
  | one =>
    rw [show (1 + 1 : ℕ) = 2 from rfl, show (1 + 2 : ℕ) = 3 from rfl, fibonacciPoly_two,
      lucasPoly_one, lucasPoly_three, add_mul, ← pow_succ]
    calc
      (X : R[X]) ^ 3 + 4 * X = X ^ 3 + (1 + 3) * X := by norm_num
      _ = X ^ 3 + (X + 3 * X) := by rw [add_mul, one_mul]
      _ = X + (X ^ 3 + 3 * X) := by ac_rfl
  | more n ih0 ih1 =>
    have hcomm : (X ^ 2 + 4 : R[X]) * (X * fibonacciPoly R (n + 2)) =
        X * ((X ^ 2 + 4) * fibonacciPoly R (n + 2)) := by
      rw [← mul_assoc, (commute_X (X ^ 2 + 4 : R[X])).symm.eq, mul_assoc]
    rw [show n + 2 + 1 = (n + 1) + 2 from rfl, fibonacciPoly_add_two, mul_add, hcomm, ih1, ih0,
      mul_add, show n + 1 + 2 = (n + 2) + 1 from rfl, lucasPoly_add_two R (n + 2),
      lucasPoly_add_two R n]
    ac_rfl

end Semiring

section EvalLucasSeq

variable {R : Type*} [CommRing R]

/-- Over a commutative ring `R`, evaluating `fibonacciPoly R n` at `y` yields the Lucas sequence
`LinearRecurrence.lucasU y (-1) n`. -/
theorem eval_fibonacciPoly_eq_lucasU (y : R) (n : ℕ) :
    (fibonacciPoly R n).eval y = LinearRecurrence.lucasU y (-1) n := by
  induction n using Nat.twoStepInduction with
  | zero | one => simp
  | more n ih0 ih1 =>
    rw [fibonacciPoly_add_two, LinearRecurrence.lucasU_add_two, eval_add, eval_mul, eval_X, ih0,
      ih1]
    ring

/-- Over a commutative ring `R`, evaluating `lucasPoly R n` at `y` yields the companion Lucas
sequence `LinearRecurrence.lucasV y (-1) n`. -/
theorem eval_lucasPoly_eq_lucasV (y : R) (n : ℕ) :
    (lucasPoly R n).eval y = LinearRecurrence.lucasV y (-1) n := by
  induction n using Nat.twoStepInduction with
  | zero | one => simp
  | more n ih0 ih1 =>
    rw [lucasPoly_add_two, LinearRecurrence.lucasV_add_two, eval_add, eval_mul, eval_X, ih0, ih1]
    ring

end EvalLucasSeq

/-! ### Two-sided integer-indexed Fibonacci and Lucas polynomials -/

section TwoSidedPoly

variable (R : Type*) [CommRing R]

/-- Two-sided integer-indexed Fibonacci polynomials `F_n(X) ∈ R[X]` over a commutative ring `R`,
extending `fibonacciPoly R` via `F_{-(n+1)}(X) = (-1)^n * F_{n+1}(X)`. -/
@[expose] noncomputable def fibonacciPolyZ : ℤ → R[X]
  | Int.ofNat n => fibonacciPoly R n | Int.negSucc n => (-1) ^ n * fibonacciPoly R (n + 1)

/-- Two-sided integer-indexed Lucas polynomials `L_n(X) ∈ R[X]` over a commutative ring `R`,
extending `lucasPoly R` via `L_{-(n+1)}(X) = (-1)^{n+1} * L_{n+1}(X)`. -/
@[expose] noncomputable def lucasPolyZ : ℤ → R[X]
  | Int.ofNat n => lucasPoly R n | Int.negSucc n => (-1) ^ (n + 1) * lucasPoly R (n + 1)

/-- Explicit case-split unfolding equation for `Polynomial.fibonacciPolyZ`. -/
theorem fibonacciPolyZ_def (n : ℤ) :
    fibonacciPolyZ R n = match n with
      | Int.ofNat m => fibonacciPoly R m
      | Int.negSucc m => (-1) ^ m * fibonacciPoly R (m + 1) := by cases n <;> rfl

/-- Explicit case-split unfolding equation for `Polynomial.lucasPolyZ`. -/
theorem lucasPolyZ_def (n : ℤ) :
    lucasPolyZ R n = match n with
      | Int.ofNat m => lucasPoly R m
      | Int.negSucc m => (-1) ^ (m + 1) * lucasPoly R (m + 1) := by cases n <;> rfl

@[simp, grind =] theorem fibonacciPolyZ_natCast (n : ℕ) : fibonacciPolyZ R n = fibonacciPoly R n :=
  rfl

@[simp, grind =] theorem lucasPolyZ_natCast (n : ℕ) : lucasPolyZ R n = lucasPoly R n := rfl

@[simp, grind =] theorem fibonacciPolyZ_zero : fibonacciPolyZ R 0 = 0 := rfl

@[simp, grind =] theorem fibonacciPolyZ_one : fibonacciPolyZ R 1 = 1 := rfl

@[simp, grind =] theorem lucasPolyZ_zero : lucasPolyZ R 0 = 2 := rfl

@[simp, grind =] theorem lucasPolyZ_one : lucasPolyZ R 1 = X := rfl

@[simp, grind =] theorem fibonacciPolyZ_neg_one : fibonacciPolyZ R (-1) = 1 := by
  change (-1 : R[X]) ^ 0 * fibonacciPoly R 1 = 1; simp

@[simp, grind =] theorem lucasPolyZ_neg_one : lucasPolyZ R (-1) = -X := by
  change (-1 : R[X]) ^ 1 * lucasPoly R 1 = -X; simp

/-- Reflection law `F_{-n}(X) = (-1)^{n+1} * F_n(X)` for `n : ℕ`. -/
theorem fibonacciPolyZ_neg_natCast (n : ℕ) :
    fibonacciPolyZ R (-n) = (-1) ^ (n + 1) * fibonacciPoly R n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [show -((m + 1 : ℕ) : ℤ) = Int.negSucc m from rfl, fibonacciPolyZ, pow_succ, pow_succ]; ring

/-- Reflection law `L_{-n}(X) = (-1)^n * L_n(X)` for `n : ℕ`. -/
theorem lucasPolyZ_neg_natCast (n : ℕ) :
    lucasPolyZ R (-n) = (-1) ^ n * lucasPoly R n := by
  cases n with | zero => simp | succ m => rfl

/-- Two-sided reflection law `F_{-n}(X) = -(-1)^n * F_n(X)` for all `n : ℤ`. -/
theorem fibonacciPolyZ_neg (n : ℤ) :
    fibonacciPolyZ R (-n) = -((n.negOnePow : ℤ) : R[X]) * fibonacciPolyZ R n := by
  rcases n with m | m
  · rw [Int.ofNat_eq_natCast, fibonacciPolyZ_neg_natCast, fibonacciPolyZ_natCast,
      Int.coe_negOnePow_natCast, Int.cast_pow, Int.cast_neg, Int.cast_one, pow_succ]; ring
  · have hneg : -Int.negSucc m = ((m + 1 : ℕ) : ℤ) := rfl
    have hcoe : ((Int.negSucc m).negOnePow : ℤ) = (-1 : ℤ) ^ (m + 1) :=
      Int.coe_negOnePow ℤ (Int.negSucc m)
    rw [hneg, fibonacciPolyZ_natCast, fibonacciPolyZ, hcoe, Int.cast_pow, Int.cast_neg,
      Int.cast_one, pow_succ, ← mul_assoc]
    have h1 : -((-1 : R[X]) ^ m * -1) * (-1) ^ m = (-1 : R[X]) ^ (2 * m) := by ring
    rw [h1, Even.neg_one_pow ⟨m, by ring⟩, one_mul]

/-- Two-sided reflection law `L_{-n}(X) = (-1)^n * L_n(X)` for all `n : ℤ`. -/
theorem lucasPolyZ_neg (n : ℤ) :
    lucasPolyZ R (-n) = ((n.negOnePow : ℤ) : R[X]) * lucasPolyZ R n := by
  rcases n with m | m
  · rw [Int.ofNat_eq_natCast, lucasPolyZ_neg_natCast, lucasPolyZ_natCast,
      Int.coe_negOnePow_natCast, Int.cast_pow, Int.cast_neg, Int.cast_one]
  · have hneg : -Int.negSucc m = ((m + 1 : ℕ) : ℤ) := rfl
    have hcoe : ((Int.negSucc m).negOnePow : ℤ) = (-1 : ℤ) ^ (m + 1) :=
      Int.coe_negOnePow ℤ (Int.negSucc m)
    rw [hneg, lucasPolyZ_natCast, lucasPolyZ, hcoe, Int.cast_pow, Int.cast_neg, Int.cast_one,
      ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨m + 1, by ring⟩, one_mul]

/-- Two-sided three-term recurrence `F_{n+2}(X) = X * F_{n+1}(X) + F_n(X)` for all `n : ℤ`. -/
theorem fibonacciPolyZ_add_two (n : ℤ) :
    fibonacciPolyZ R (n + 2) = X * fibonacciPolyZ R (n + 1) + fibonacciPolyZ R n := by
  rcases n with m | (_ | _ | k)
  · rw [Int.ofNat_eq_natCast, show (m : ℤ) + 2 = ((m + 2 : ℕ) : ℤ) by push_cast; rfl,
      show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; rfl, fibonacciPolyZ_natCast,
      fibonacciPolyZ_natCast, fibonacciPolyZ_natCast, fibonacciPoly_add_two]
  · simp
  · change fibonacciPolyZ R 0 = X * fibonacciPolyZ R (-1) + (-1 : R[X]) ^ 1 * fibonacciPoly R 2
    rw [fibonacciPolyZ_zero, fibonacciPolyZ_neg_one, fibonacciPoly_two]; ring
  · rw [show Int.negSucc (k + 2) + 2 = Int.negSucc k by omega,
      show Int.negSucc (k + 2) + 1 = Int.negSucc (k + 1) by omega,
      fibonacciPolyZ, fibonacciPolyZ, fibonacciPolyZ, fibonacciPoly_add_two R (k + 1),
      pow_succ (-1 : R[X]) (k + 1), pow_succ (-1 : R[X]) k]; ring

/-- Shifted two-sided recurrence `F_{n+1}(X) = X * F_n(X) + F_{n-1}(X)` for all `n : ℤ`. -/
theorem fibonacciPolyZ_add_one (n : ℤ) :
    fibonacciPolyZ R (n + 1) = X * fibonacciPolyZ R n + fibonacciPolyZ R (n - 1) := by
  simpa only [sub_add_cancel, show n - 1 + 2 = n + 1 by omega] using
    fibonacciPolyZ_add_two R (n - 1)

/-- Two-sided three-term recurrence `L_{n+2}(X) = X * L_{n+1}(X) + L_n(X)` for all `n : ℤ`. -/
theorem lucasPolyZ_add_two (n : ℤ) :
    lucasPolyZ R (n + 2) = X * lucasPolyZ R (n + 1) + lucasPolyZ R n := by
  rcases n with m | (_ | _ | k)
  · rw [Int.ofNat_eq_natCast, show (m : ℤ) + 2 = ((m + 2 : ℕ) : ℤ) by push_cast; rfl,
      show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; rfl, lucasPolyZ_natCast,
      lucasPolyZ_natCast, lucasPolyZ_natCast, lucasPoly_add_two]
  · change lucasPolyZ R 1 = X * lucasPolyZ R 0 + lucasPolyZ R (-1)
    rw [lucasPolyZ_one, lucasPolyZ_zero, lucasPolyZ_neg_one]; ring
  · change lucasPolyZ R 0 = X * lucasPolyZ R (-1) + (-1 : R[X]) ^ 2 * lucasPoly R 2
    rw [lucasPolyZ_zero, lucasPolyZ_neg_one, lucasPoly_two]; ring
  · rw [show Int.negSucc (k + 2) + 2 = Int.negSucc k by omega,
      show Int.negSucc (k + 2) + 1 = Int.negSucc (k + 1) by omega,
      lucasPolyZ, lucasPolyZ, lucasPolyZ, lucasPoly_add_two R (k + 1),
      pow_succ (-1 : R[X]) (k + 2), pow_succ (-1 : R[X]) (k + 1)]; ring

/-- Shifted two-sided recurrence `L_{n+1}(X) = X * L_n(X) + L_{n-1}(X)` for all `n : ℤ`. -/
theorem lucasPolyZ_add_one (n : ℤ) :
    lucasPolyZ R (n + 1) = X * lucasPolyZ R n + lucasPolyZ R (n - 1) := by
  simpa only [sub_add_cancel, show n - 1 + 2 = n + 1 by omega] using lucasPolyZ_add_two R (n - 1)

end TwoSidedPoly

/-- Mapping coefficients along a ring homomorphism preserves `fibonacciPolyZ`. -/
@[simp]
theorem map_fibonacciPolyZ {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℤ) :
    (fibonacciPolyZ R n).map f = fibonacciPolyZ S n := by
  cases n with | ofNat m => simp | negSucc m => simp [fibonacciPolyZ]

/-- Mapping coefficients along a ring homomorphism preserves `lucasPolyZ`. -/
@[simp]
theorem map_lucasPolyZ {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℤ) :
    (lucasPolyZ R n).map f = lucasPolyZ S n := by
  cases n with | ofNat m => simp | negSucc m => simp [lucasPolyZ]

section TwoSidedIdentities

variable (R : Type*) [CommRing R]

/-- Two-sided companion identity `L_n(X) = F_{n-1}(X) + F_{n+1}(X)` for all `n : ℤ`. -/
theorem lucasPolyZ_eq_add (n : ℤ) :
    lucasPolyZ R n = fibonacciPolyZ R (n - 1) + fibonacciPolyZ R (n + 1) := by
  refine eq_of_linear_twoStep_int (X : R[X]) (lucasPolyZ R)
    (fun m ↦ fibonacciPolyZ R (m - 1) + fibonacciPolyZ R (m + 1))
    (lucasPolyZ_add_two R) (fun m ↦ ?_) (by norm_num) ?_ n
  · calc
      fibonacciPolyZ R (m + 2 - 1) + fibonacciPolyZ R (m + 2 + 1)
        = fibonacciPolyZ R (m - 1 + 2) + fibonacciPolyZ R (m + 1 + 2) := by congr 2 <;> omega
      _ = (X * fibonacciPolyZ R (m - 1 + 1) + fibonacciPolyZ R (m - 1)) +
            (X * fibonacciPolyZ R (m + 1 + 1) + fibonacciPolyZ R (m + 1)) := by
            rw [fibonacciPolyZ_add_two, fibonacciPolyZ_add_two]
      _ = X * (fibonacciPolyZ R (m + 1 - 1) + fibonacciPolyZ R (m + 1 + 1)) +
            (fibonacciPolyZ R (m - 1) + fibonacciPolyZ R (m + 1)) := by
            rw [show m - 1 + 1 = m by omega, show m + 1 - 1 = m by omega]; ring
  · rw [sub_self, show (1 : ℤ) + 1 = ((2 : ℕ) : ℤ) by omega, lucasPolyZ_one, fibonacciPolyZ_zero,
      fibonacciPolyZ_natCast, fibonacciPoly_two, zero_add]

/-- Two-sided companion identity `(X^2 + 4) * F_n(X) = L_{n-1}(X) + L_{n+1}(X)` for all `n : ℤ`. -/
theorem X_sq_add_four_mul_fibonacciPolyZ (n : ℤ) :
    (X ^ 2 + 4) * fibonacciPolyZ R n = lucasPolyZ R (n - 1) + lucasPolyZ R (n + 1) := by
  refine eq_of_linear_twoStep_int (X : R[X])
    (fun m ↦ (X ^ 2 + 4) * fibonacciPolyZ R m)
    (fun m ↦ lucasPolyZ R (m - 1) + lucasPolyZ R (m + 1))
    (fun m ↦ by rw [fibonacciPolyZ_add_two]; ring) (fun m ↦ ?_) (by simp) ?_ n
  · calc
      lucasPolyZ R (m + 2 - 1) + lucasPolyZ R (m + 2 + 1)
        = lucasPolyZ R (m - 1 + 2) + lucasPolyZ R (m + 1 + 2) := by congr 2 <;> omega
      _ = (X * lucasPolyZ R (m - 1 + 1) + lucasPolyZ R (m - 1)) +
            (X * lucasPolyZ R (m + 1 + 1) + lucasPolyZ R (m + 1)) := by
            rw [lucasPolyZ_add_two, lucasPolyZ_add_two]
      _ = X * (lucasPolyZ R (m + 1 - 1) + lucasPolyZ R (m + 1 + 1)) +
            (lucasPolyZ R (m - 1) + lucasPolyZ R (m + 1)) := by
            rw [show m - 1 + 1 = m by omega, show m + 1 - 1 = m by omega]; ring
  · rw [sub_self, show (1 : ℤ) + 1 = ((2 : ℕ) : ℤ) by omega, fibonacciPolyZ_one, lucasPolyZ_zero,
      lucasPolyZ_natCast, lucasPoly_two]; ring

/-- **Two-sided discriminant identity for Fibonacci and Lucas polynomials.** Over any commutative
ring `R` and for every `n : ℤ`, `L_n(X)^2 - (X^2 + 4) * F_n(X)^2 = 4 * (-1)^n`. -/
theorem lucasPolyZ_sq_sub_mul_fibonacciPolyZ_sq (n : ℤ) :
    lucasPolyZ R n ^ 2 - (X ^ 2 + 4) * fibonacciPolyZ R n ^ 2 =
      4 * ((n.negOnePow : ℤ) : R[X]) := by
  have hstep : ∀ m : ℤ,
      lucasPolyZ R (m + 1) ^ 2 - (X ^ 2 + 4) * fibonacciPolyZ R (m + 1) ^ 2 =
        -(lucasPolyZ R m ^ 2 - (X ^ 2 + 4) * fibonacciPolyZ R m ^ 2) := by
    intro m
    have hLm : lucasPolyZ R m = 2 * fibonacciPolyZ R (m + 1) - X * fibonacciPolyZ R m := by
      have h1 := lucasPolyZ_eq_add R m
      have h2 := fibonacciPolyZ_add_one R m
      calc
        lucasPolyZ R m = fibonacciPolyZ R (m - 1) + fibonacciPolyZ R (m + 1) := h1
        _ = (X * fibonacciPolyZ R m + fibonacciPolyZ R (m - 1)) + fibonacciPolyZ R (m + 1) -
              X * fibonacciPolyZ R m := by ring
        _ = 2 * fibonacciPolyZ R (m + 1) - X * fibonacciPolyZ R m := by rw [← h2]; ring
    have hLm1 : lucasPolyZ R (m + 1) = X * fibonacciPolyZ R (m + 1) + 2 * fibonacciPolyZ R m := by
      have h1 := lucasPolyZ_eq_add R (m + 1)
      have h2 := fibonacciPolyZ_add_two R m
      rw [add_sub_cancel_right, show m + 1 + 1 = m + 2 by omega, h2] at h1
      rw [h1]; ring
    rw [hLm, hLm1]; ring
  induction n using Int.induction_on with
  | zero => norm_num
  | succ k ih => rw [hstep k, ih, Int.negOnePow_succ, Units.val_neg, Int.cast_neg]; ring
  | pred k ih =>
    have hpred := hstep (-(k : ℤ) - 1)
    rw [show -(k : ℤ) - 1 + 1 = -k by omega] at hpred
    have hflip :
        lucasPolyZ R (-(k : ℤ) - 1) ^ 2 - (X ^ 2 + 4) * fibonacciPolyZ R (-(k : ℤ) - 1) ^ 2 =
          -(lucasPolyZ R (-k) ^ 2 - (X ^ 2 + 4) * fibonacciPolyZ R (-k) ^ 2) := by
      rw [hpred, neg_neg]
    rw [hflip, ih, Int.negOnePow_sub, Int.negOnePow_one, mul_neg_one, Units.val_neg, Int.cast_neg]
    ring

end TwoSidedIdentities

end Polynomial

/-! ### Two-sided integer Lucas sequence -/

namespace Polynomial

/-- Evaluating `fibonacciPolyZ R n` at `1` yields `Int.fib n` cast into `R`. -/
@[simp]
theorem eval_one_fibonacciPolyZ (R : Type*) [CommRing R] (n : ℤ) :
    (fibonacciPolyZ R n).eval 1 = (Int.fib n : R) := by
  cases n with
  | ofNat m => simp
  | negSucc m =>
    rw [fibonacciPolyZ, Int.negSucc_eq, ← Nat.cast_add_one, Int.fib_neg_natCast,
      eval_mul, eval_pow, eval_neg, eval_one, eval_one_fibonacciPoly, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one, Int.cast_natCast, pow_succ, pow_succ]; ring

/-- Evaluating `lucasPolyZ R n` at `1` yields `Int.lucas n` cast into `R`. -/
@[simp]
theorem eval_one_lucasPolyZ (R : Type*) [CommRing R] (n : ℤ) :
    (lucasPolyZ R n).eval 1 = (Int.lucas n : R) := by
  cases n with
  | ofNat m => simp
  | negSucc m =>
    rw [lucasPolyZ, Int.negSucc_eq, ← Nat.cast_add_one, Int.lucas_neg_natCast,
      eval_mul, eval_pow, eval_neg, eval_one, eval_one_lucasPoly, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one, Int.cast_natCast]

end Polynomial

namespace Int

/-- Companion identity `5 * Int.fib n = Int.lucas (n - 1) + Int.lucas (n + 1)` for all `n : ℤ`. -/
theorem five_mul_fib_eq_lucas_add (n : ℤ) : 5 * fib n = lucas (n - 1) + lucas (n + 1) := by
  have h := congrArg (Polynomial.eval 1) (Polynomial.X_sq_add_four_mul_fibonacciPolyZ ℤ n)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_one_fibonacciPolyZ, Polynomial.eval_one_lucasPolyZ,
    Int.cast_id] at h; linarith

/-- Norm identity `Int.lucas n ^ 2 = 5 * Int.fib n ^ 2 + 4 * (-1)^n` for all `n : ℤ`. -/
theorem lucas_sq_eq (n : ℤ) : lucas n ^ 2 = 5 * fib n ^ 2 + 4 * (n.negOnePow : ℤ) := by
  have h := congrArg (Polynomial.eval 1) (Polynomial.lucasPolyZ_sq_sub_mul_fibonacciPolyZ_sq ℤ n)
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_intCast,
    Polynomial.eval_one_lucasPolyZ, Polynomial.eval_one_fibonacciPolyZ, Int.cast_id] at h; linarith

end Int

/-! ### Pell and Pell–Lucas sequences on `ℕ` and `ℤ` -/

namespace Nat

/-- The Pell sequence `(P_n)_{n ∈ ℕ}`, defined recursively by `pell 0 = 0`, `pell 1 = 1`, and
`pell (n + 2) = 2 * pell (n + 1) + pell n`. -/
@[expose] def pell : ℕ → ℕ
  | 0 => 0 | 1 => 1 | n + 2 => 2 * pell (n + 1) + pell n

/-- Explicit recursive unfolding equation for `Nat.pell`. -/
theorem pell_def (n : ℕ) :
    pell n = match n with | 0 => 0 | 1 => 1 | n + 2 => 2 * pell (n + 1) + pell n := by
  rcases n with _ | _ | _ <;> rfl

@[simp, grind =] theorem pell_zero : pell 0 = 0 := rfl

@[simp, grind =] theorem pell_one : pell 1 = 1 := rfl

@[simp, grind =] theorem pell_add_two (n : ℕ) : pell (n + 2) = 2 * pell (n + 1) + pell n := rfl

/-- Small value `pell 2 = 2`. -/
theorem pell_two : pell 2 = 2 := rfl

/-- Small value `pell 3 = 5`. -/
theorem pell_three : pell 3 = 5 := rfl

/-- The companion Pell–Lucas sequence `(Q_n)_{n ∈ ℕ}`, defined recursively by `pellLucas 0 = 2`,
`pellLucas 1 = 2`, and `pellLucas (n + 2) = 2 * pellLucas (n + 1) + pellLucas n`. -/
@[expose] def pellLucas : ℕ → ℕ
  | 0 => 2 | 1 => 2 | n + 2 => 2 * pellLucas (n + 1) + pellLucas n

/-- Explicit recursive unfolding equation for `Nat.pellLucas`. -/
theorem pellLucas_def (n : ℕ) :
    pellLucas n = match n with
      | 0 => 2 | 1 => 2 | n + 2 => 2 * pellLucas (n + 1) + pellLucas n := by
  rcases n with _ | _ | _ <;> rfl

@[simp, grind =] theorem pellLucas_zero : pellLucas 0 = 2 := rfl

@[simp, grind =] theorem pellLucas_one : pellLucas 1 = 2 := rfl

@[simp, grind =]
theorem pellLucas_add_two (n : ℕ) : pellLucas (n + 2) = 2 * pellLucas (n + 1) + pellLucas n := rfl

/-- Small value `pellLucas 2 = 6`. -/
theorem pellLucas_two : pellLucas 2 = 6 := rfl

/-- Small value `pellLucas 3 = 14`. -/
theorem pellLucas_three : pellLucas 3 = 14 := rfl

end Nat

namespace Int

/-- The two-sided Pell sequence `(P_n)_{n ∈ ℤ}`, extending `Nat.pell` via
`P_{-(n+1)} = (-1)^n * P_{n+1}` (equivalently `P_{-n} = (-1)^{n+1} * P_n`). -/
@[expose] def pell : ℤ → ℤ
  | Int.ofNat n => (Nat.pell n : ℤ) | Int.negSucc n => (-1) ^ n * (Nat.pell (n + 1) : ℤ)

/-- Explicit case-split unfolding equation for `Int.pell`. -/
theorem pell_def (n : ℤ) :
    pell n = match n with
      | Int.ofNat m => (Nat.pell m : ℤ)
      | Int.negSucc m => (-1) ^ m * (Nat.pell (m + 1) : ℤ) := by cases n <;> rfl

@[simp, grind =] theorem pell_natCast (n : ℕ) : pell n = (Nat.pell n : ℤ) := rfl

@[simp, grind =] theorem pell_zero : pell 0 = 0 := rfl

@[simp, grind =] theorem pell_one : pell 1 = 1 := rfl

@[simp, grind =] theorem pell_neg_one : pell (-1) = 1 := rfl

/-- Reflection law `Int.pell (-n) = (-1)^(n+1) * Nat.pell n` for `n : ℕ`. -/
theorem pell_neg_natCast (n : ℕ) : pell (-n) = (-1) ^ (n + 1) * (Nat.pell n : ℤ) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [show -((m + 1 : ℕ) : ℤ) = Int.negSucc m from rfl, pell, pow_succ, pow_succ]; ring

/-- Two-sided reflection law `Int.pell (-n) = -(-1)^n * Int.pell n` for all `n : ℤ`. -/
theorem pell_neg (n : ℤ) : pell (-n) = -(n.negOnePow : ℤ) * pell n := by
  rcases n with m | m
  · rw [Int.ofNat_eq_natCast, pell_neg_natCast, pell_natCast, coe_negOnePow_natCast, pow_succ]; ring
  · rw [show -Int.negSucc m = ((m + 1 : ℕ) : ℤ) from rfl, pell_natCast, pell,
      show ((Int.negSucc m).negOnePow : ℤ) = (-1 : ℤ) ^ (m + 1) from coe_negOnePow ℤ _,
      pow_succ, ← mul_assoc]
    have h1 : -((-1 : ℤ) ^ m * -1) * (-1) ^ m = (-1 : ℤ) ^ (2 * m) := by ring
    rw [h1, Even.neg_one_pow ⟨m, by ring⟩, one_mul]

/-- The two-sided companion Pell–Lucas sequence `(Q_n)_{n ∈ ℤ}`, extending `Nat.pellLucas` via
`Q_{-(n+1)} = (-1)^{n+1} * Q_{n+1}` (equivalently `Q_{-n} = (-1)^n * Q_n`). -/
@[expose] def pellLucas : ℤ → ℤ
  | Int.ofNat n => (Nat.pellLucas n : ℤ)
  | Int.negSucc n => (-1) ^ (n + 1) * (Nat.pellLucas (n + 1) : ℤ)

/-- Explicit case-split unfolding equation for `Int.pellLucas`. -/
theorem pellLucas_def (n : ℤ) :
    pellLucas n = match n with
      | Int.ofNat m => (Nat.pellLucas m : ℤ)
      | Int.negSucc m => (-1) ^ (m + 1) * (Nat.pellLucas (m + 1) : ℤ) := by cases n <;> rfl

@[simp, grind =] theorem pellLucas_natCast (n : ℕ) : pellLucas n = (Nat.pellLucas n : ℤ) := rfl

@[simp, grind =] theorem pellLucas_zero : pellLucas 0 = 2 := rfl

@[simp, grind =] theorem pellLucas_one : pellLucas 1 = 2 := rfl

@[simp, grind =] theorem pellLucas_neg_one : pellLucas (-1) = -2 := rfl

/-- Reflection law `Int.pellLucas (-n) = (-1)^n * Nat.pellLucas n` for `n : ℕ`. -/
theorem pellLucas_neg_natCast (n : ℕ) : pellLucas (-n) = (-1) ^ n * (Nat.pellLucas n : ℤ) := by
  cases n with | zero => simp | succ m => rfl

/-- Two-sided reflection law `Int.pellLucas (-n) = (-1)^n * Int.pellLucas n` for all `n : ℤ`. -/
theorem pellLucas_neg (n : ℤ) : pellLucas (-n) = (n.negOnePow : ℤ) * pellLucas n := by
  rcases n with m | m
  · rw [Int.ofNat_eq_natCast, pellLucas_neg_natCast, pellLucas_natCast, coe_negOnePow_natCast]
  · rw [show -Int.negSucc m = ((m + 1 : ℕ) : ℤ) from rfl, pellLucas_natCast, pellLucas,
      show ((Int.negSucc m).negOnePow : ℤ) = (-1 : ℤ) ^ (m + 1) from coe_negOnePow ℤ _,
      ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨m + 1, by ring⟩, one_mul]

end Int

namespace Polynomial

/-- Evaluating the `n`-th Fibonacci polynomial over a semiring `R` at `2` yields the `n`-th Pell
number cast into `R`. -/
@[simp]
theorem eval_two_fibonacciPoly (R : Type*) [Semiring R] (n : ℕ) :
    (fibonacciPoly R n).eval 2 = (Nat.pell n : R) := by
  induction n using Nat.twoStepInduction with
  | zero | one => simp
  | more n ih0 ih1 =>
    rw [fibonacciPoly_add_two, eval_add, (commute_X _).eq, eval_mul_X, ih1, ih0, mul_two,
      ← two_mul, Nat.pell_add_two, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

/-- Evaluating the `n`-th Lucas polynomial over a semiring `R` at `2` yields the `n`-th companion
Pell–Lucas number cast into `R`. -/
@[simp]
theorem eval_two_lucasPoly (R : Type*) [Semiring R] (n : ℕ) :
    (lucasPoly R n).eval 2 = (Nat.pellLucas n : R) := by
  induction n using Nat.twoStepInduction with
  | zero | one => simp
  | more n ih0 ih1 =>
    rw [lucasPoly_add_two, eval_add, (commute_X _).eq, eval_mul_X, ih1, ih0, mul_two, ← two_mul,
      Nat.pellLucas_add_two, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

/-- Evaluating `fibonacciPolyZ R n` at `2` yields `Int.pell n` cast into `R`. -/
@[simp]
theorem eval_two_fibonacciPolyZ (R : Type*) [CommRing R] (n : ℤ) :
    (fibonacciPolyZ R n).eval 2 = (Int.pell n : R) := by
  cases n with
  | ofNat m => simp
  | negSucc m =>
    rw [fibonacciPolyZ, Int.pell, eval_mul, eval_pow, eval_neg, eval_one,
      eval_two_fibonacciPoly, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast]

/-- Evaluating `lucasPolyZ R n` at `2` yields `Int.pellLucas n` cast into `R`. -/
@[simp]
theorem eval_two_lucasPolyZ (R : Type*) [CommRing R] (n : ℤ) :
    (lucasPolyZ R n).eval 2 = (Int.pellLucas n : R) := by
  cases n with
  | ofNat m => simp
  | negSucc m =>
    rw [lucasPolyZ, Int.pellLucas, eval_mul, eval_pow, eval_neg, eval_one,
      eval_two_lucasPoly, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast]

end Polynomial

namespace Int

/-- Two-sided recurrence `Int.pell (n + 2) = 2 * Int.pell (n + 1) + Int.pell n` for all `n : ℤ`. -/
theorem pell_add_two (n : ℤ) : pell (n + 2) = 2 * pell (n + 1) + pell n := by
  have h := congrArg (Polynomial.eval 2) (Polynomial.fibonacciPolyZ_add_two ℤ n)
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_two_fibonacciPolyZ, Int.cast_id] using h

/-- Shifted two-sided recurrence `Int.pell (n + 1) = 2 * Int.pell n + Int.pell (n - 1)` for all
`n : ℤ`. -/
theorem pell_add_one (n : ℤ) : pell (n + 1) = 2 * pell n + pell (n - 1) := by
  simpa only [sub_add_cancel, show n - 1 + 2 = n + 1 by omega] using pell_add_two (n - 1)

/-- Two-sided recurrence `Int.pellLucas (n + 2) = 2 * Int.pellLucas (n + 1) + Int.pellLucas n` for
all `n : ℤ`. -/
theorem pellLucas_add_two (n : ℤ) : pellLucas (n + 2) = 2 * pellLucas (n + 1) + pellLucas n := by
  have h := congrArg (Polynomial.eval 2) (Polynomial.lucasPolyZ_add_two ℤ n)
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_two_lucasPolyZ, Int.cast_id] using h

/-- Shifted two-sided recurrence
`Int.pellLucas (n + 1) = 2 * Int.pellLucas n + Int.pellLucas (n - 1)` for all `n : ℤ`. -/
theorem pellLucas_add_one (n : ℤ) : pellLucas (n + 1) = 2 * pellLucas n + pellLucas (n - 1) := by
  simpa only [sub_add_cancel, show n - 1 + 2 = n + 1 by omega] using pellLucas_add_two (n - 1)

/-- Companion identity `Int.pellLucas n = Int.pell (n - 1) + Int.pell (n + 1)` for all `n : ℤ`. -/
theorem pellLucas_eq_pell_add (n : ℤ) : pellLucas n = pell (n - 1) + pell (n + 1) := by
  have h := congrArg (Polynomial.eval 2) (Polynomial.lucasPolyZ_eq_add ℤ n)
  simpa only [Polynomial.eval_add, Polynomial.eval_two_lucasPolyZ,
    Polynomial.eval_two_fibonacciPolyZ, Int.cast_id] using h

/-- Companion identity `8 * Int.pell n = Int.pellLucas (n - 1) + Int.pellLucas (n + 1)` for all
`n : ℤ`. -/
theorem eight_mul_pell_eq_pellLucas_add (n : ℤ) :
    8 * pell n = pellLucas (n - 1) + pellLucas (n + 1) := by
  have h := congrArg (Polynomial.eval 2) (Polynomial.X_sq_add_four_mul_fibonacciPolyZ ℤ n)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_two_fibonacciPolyZ, Polynomial.eval_two_lucasPolyZ,
    Int.cast_id] at h
  linarith

/-- Norm identity `Int.pellLucas n ^ 2 = 8 * Int.pell n ^ 2 + 4 * (-1)^n` for all `n : ℤ`. -/
theorem pellLucas_sq_eq (n : ℤ) : pellLucas n ^ 2 = 8 * pell n ^ 2 + 4 * (n.negOnePow : ℤ) := by
  have h := congrArg (Polynomial.eval 2) (Polynomial.lucasPolyZ_sq_sub_mul_fibonacciPolyZ_sq ℤ n)
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_intCast,
    Polynomial.eval_two_lucasPolyZ, Polynomial.eval_two_fibonacciPolyZ, Int.cast_id] at h
  linarith

end Int

/-! ### Jacobsthal and Jacobsthal–Lucas sequences -/

namespace Nat

/-- The Jacobsthal sequence `(J_n)_{n ∈ ℕ}`, defined recursively by `jacobsthalSeq 0 = 0`,
`jacobsthalSeq 1 = 1`, and `jacobsthalSeq (n + 2) = jacobsthalSeq (n + 1) + 2 * jacobsthalSeq n`. -/
@[expose] def jacobsthalSeq : ℕ → ℕ
  | 0 => 0 | 1 => 1 | n + 2 => jacobsthalSeq (n + 1) + 2 * jacobsthalSeq n

/-- Explicit recursive unfolding equation for `Nat.jacobsthalSeq`. -/
theorem jacobsthalSeq_def (n : ℕ) :
    jacobsthalSeq n = match n with
      | 0 => 0 | 1 => 1 | n + 2 => jacobsthalSeq (n + 1) + 2 * jacobsthalSeq n := by
  rcases n with _ | _ | _ <;> rfl

@[simp, grind =] theorem jacobsthalSeq_zero : jacobsthalSeq 0 = 0 := rfl

@[simp, grind =] theorem jacobsthalSeq_one : jacobsthalSeq 1 = 1 := rfl

@[simp, grind =]
theorem jacobsthalSeq_add_two (n : ℕ) :
    jacobsthalSeq (n + 2) = jacobsthalSeq (n + 1) + 2 * jacobsthalSeq n := rfl

/-- Small value `jacobsthalSeq 2 = 1`. -/
theorem jacobsthalSeq_two : jacobsthalSeq 2 = 1 := rfl

/-- Small value `jacobsthalSeq 3 = 3`. -/
theorem jacobsthalSeq_three : jacobsthalSeq 3 = 3 := rfl

/-- The companion Jacobsthal–Lucas sequence `(j_n)_{n ∈ ℕ}`, defined recursively by
`jacobsthalLucas 0 = 2`, `jacobsthalLucas 1 = 1`, and
`jacobsthalLucas (n + 2) = jacobsthalLucas (n + 1) + 2 * jacobsthalLucas n`. -/
@[expose] def jacobsthalLucas : ℕ → ℕ
  | 0 => 2 | 1 => 1 | n + 2 => jacobsthalLucas (n + 1) + 2 * jacobsthalLucas n

/-- Explicit recursive unfolding equation for `Nat.jacobsthalLucas`. -/
theorem jacobsthalLucas_def (n : ℕ) :
    jacobsthalLucas n = match n with
      | 0 => 2 | 1 => 1 | n + 2 => jacobsthalLucas (n + 1) + 2 * jacobsthalLucas n := by
  rcases n with _ | _ | _ <;> rfl

@[simp, grind =] theorem jacobsthalLucas_zero : jacobsthalLucas 0 = 2 := rfl

@[simp, grind =] theorem jacobsthalLucas_one : jacobsthalLucas 1 = 1 := rfl

@[simp, grind =]
theorem jacobsthalLucas_add_two (n : ℕ) :
    jacobsthalLucas (n + 2) = jacobsthalLucas (n + 1) + 2 * jacobsthalLucas n := rfl

/-- Small value `jacobsthalLucas 2 = 5`. -/
theorem jacobsthalLucas_two : jacobsthalLucas 2 = 5 := rfl

/-- Small value `jacobsthalLucas 3 = 7`. -/
theorem jacobsthalLucas_three : jacobsthalLucas 3 = 7 := rfl

/-- Over any commutative ring `R`, the cast of `Nat.jacobsthalSeq n` coincides with the Lucas
sequence `LinearRecurrence.lucasU 1 (-2) n`. -/
theorem cast_jacobsthalSeq_eq_lucasU (R : Type*) [CommRing R] (n : ℕ) :
    (jacobsthalSeq n : R) = LinearRecurrence.lucasU 1 (-2) n := by
  induction n using Nat.twoStepInduction with
  | zero | one => simp
  | more n ih0 ih1 =>
    rw [jacobsthalSeq_add_two, LinearRecurrence.lucasU_add_two, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, ih0, ih1]; ring

/-- Over any commutative ring `R`, the cast of `Nat.jacobsthalLucas n` coincides with the companion
Lucas sequence `LinearRecurrence.lucasV 1 (-2) n`. -/
theorem cast_jacobsthalLucas_eq_lucasV (R : Type*) [CommRing R] (n : ℕ) :
    (jacobsthalLucas n : R) = LinearRecurrence.lucasV 1 (-2) n := by
  induction n using Nat.twoStepInduction with
  | zero | one => simp
  | more n ih0 ih1 =>
    rw [jacobsthalLucas_add_two, LinearRecurrence.lucasV_add_two, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, ih0, ih1]; ring

/-- Closed-form power identity `3 * J_n = 2 ^ n - (-1) ^ n` over any commutative ring `R`. -/
theorem three_mul_cast_jacobsthalSeq_eq (R : Type*) [CommRing R] (n : ℕ) :
    3 * (jacobsthalSeq n : R) = 2 ^ n - (-1) ^ n := by
  have h := LinearRecurrence.sub_mul_lucasU_eq_sub_pow (2 : R) (-1 : R) n
  rw [show (2 : R) - (-1) = 3 by ring, show (2 : R) + (-1) = 1 by ring,
    show (2 : R) * (-1) = -2 by ring] at h
  rw [cast_jacobsthalSeq_eq_lucasU, h]

/-- Closed-form power identity `j_n = 2 ^ n + (-1) ^ n` over any commutative ring `R`. -/
theorem cast_jacobsthalLucas_eq_add_pow (R : Type*) [CommRing R] (n : ℕ) :
    (jacobsthalLucas n : R) = 2 ^ n + (-1) ^ n := by
  have h := LinearRecurrence.lucasV_eq_add_pow (2 : R) (-1 : R) n
  rw [show (2 : R) + (-1) = 1 by ring, show (2 : R) * (-1) = -2 by ring] at h
  rw [cast_jacobsthalLucas_eq_lucasV, h]

end Nat

/-! ### Benchmark evaluations and sanity checks on `ℤ` -/

example : ([Int.lucas (-4), Int.lucas (-3), Int.lucas (-2), Int.lucas (-1), Int.lucas 0,
    Int.lucas 1, Int.lucas 2, Int.lucas 3, Int.lucas 4] : List ℤ) =
    [7, -4, 3, -1, 2, 1, 3, 4, 7] := by
  have h2 : Int.lucas 2 = 3 := Int.lucas_two
  have h3 : Int.lucas 3 = 4 := by simpa [h2] using Int.lucas_add_two 1
  have h4 : Int.lucas 4 = 7 := by simpa [h2, h3] using Int.lucas_add_two 2
  have hm2 : Int.lucas (-2) = 3 := Int.lucas_neg_two
  have hm3 : Int.lucas (-3) = -4 := by
    rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) from rfl, Int.lucas_neg_natCast, ← Int.lucas_natCast,
      show ((3 : ℕ) : ℤ) = 3 from rfl, h3]
    norm_num
  have hm4 : Int.lucas (-4) = 7 := by
    rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) from rfl, Int.lucas_neg_natCast, ← Int.lucas_natCast,
      show ((4 : ℕ) : ℤ) = 4 from rfl, h4]
    norm_num
  simp [h2, h3, h4, hm2, hm3, hm4]

example : ([Int.pell (-4), Int.pell (-3), Int.pell (-2), Int.pell (-1), Int.pell 0,
    Int.pell 1, Int.pell 2, Int.pell 3, Int.pell 4] : List ℤ) =
    [-12, 5, -2, 1, 0, 1, 2, 5, 12] := by decide

example : ([Int.pellLucas (-4), Int.pellLucas (-3), Int.pellLucas (-2), Int.pellLucas (-1),
    Int.pellLucas 0, Int.pellLucas 1, Int.pellLucas 2, Int.pellLucas 3, Int.pellLucas 4] : List ℤ) =
    [34, -14, 6, -2, 2, 2, 6, 14, 34] := by decide

example : ([Nat.jacobsthalSeq 0, Nat.jacobsthalSeq 1, Nat.jacobsthalSeq 2, Nat.jacobsthalSeq 3,
    Nat.jacobsthalSeq 4, Nat.jacobsthalSeq 5] : List ℕ) = [0, 1, 1, 3, 5, 11] := by decide

example : ([Nat.jacobsthalLucas 0, Nat.jacobsthalLucas 1, Nat.jacobsthalLucas 2,
    Nat.jacobsthalLucas 3, Nat.jacobsthalLucas 4, Nat.jacobsthalLucas 5] : List ℕ) =
    [2, 1, 5, 7, 17, 31] := by decide

example : (Polynomial.lucasPolyZ ℤ (-3)).eval 2 = -14 ∧
    (Polynomial.fibonacciPolyZ ℤ (-4)).eval 2 = -12 := by
  simp only [Polynomial.eval_two_lucasPolyZ, Polynomial.eval_two_fibonacciPolyZ, Int.cast_id]
  decide
