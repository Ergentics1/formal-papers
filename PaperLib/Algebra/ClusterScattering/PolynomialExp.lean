module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Truncated Polynomial `exp`, `log`, and Descending Binomials

This file provides self-contained truncated formal exponential and logarithm
identities over `ℚ` using `Polynomial ℚ` and `Polynomial.derivative`:
1. Rational descending binomials `descBinom q r` with Pascal, absorption,
   Chu–Vandermonde, and symmetry identities.
2. Degree-`L` truncated `expPoly L` and `logPoly L` with `expPoly ∘ logPoly ≡ 1 + X`,
   `logPoly ∘ (expPoly - 1) ≡ X`, and `expPoly ∘ (q • logPoly) ≡ ∑ descBinom q r X^r`
   modulo `X^(L + 1)`.
3. Nilpotent commuting algebra identities `aeval_expPoly_add` and `aeval_logPoly_mul`
   valid in any `ℚ`-algebra without `PowerSeries` or BCH.

## Main declarations

- `PaperLib.Algebra.ClusterScattering.expPoly`, `TauCeti.logPoly`, `TauCeti.logPolyDivX`,
  `TauCeti.polyModEq`, `TauCeti.descBinom`
- `TauCeti.descBinom_add_one`, `TauCeti.mul_descBinom_sub_one`, `TauCeti.descBinom_natCast`,
  `TauCeti.descBinom_eq_zero_of_gt`, `TauCeti.descBinom_symm`, `TauCeti.descBinom_add`
- `TauCeti.logPoly_eq_X_mul_logPolyDivX`, `TauCeti.coeff_expPoly`, `TauCeti.coeff_logPoly`
- `TauCeti.polyModEq_refl`, `TauCeti.polyModEq_symm`, `TauCeti.polyModEq_trans`,
  `TauCeti.polyModEq_of_le`, `TauCeti.polyModEq_add`, `TauCeti.polyModEq_sub`,
  `TauCeti.polyModEq_mul`, `TauCeti.polyModEq_pow`, `TauCeti.polyModEq_comp`,
  `TauCeti.polyModEq_of_deriv`, `TauCeti.exists_ne_polyModEq`, `TauCeti.exists_not_polyModEq`
- `TauCeti.expPoly_comp_logPoly`, `TauCeti.logPoly_comp_expPoly_sub_one`,
  `TauCeti.expPoly_smul_logPoly`
- `TauCeti.aeval_eq_of_polyModEq`, `TauCeti.aeval_conj`, `TauCeti.aeval_expPoly_add`,
  `TauCeti.aeval_logPoly_mul`
-/

@[expose] public section

namespace PaperLib.Algebra.ClusterScattering

/-- Degree-`L` truncated exponential polynomial `∑_{r=0}^L X^r / r!` over `ℚ`. -/
noncomputable def expPoly (L : ℕ) : Polynomial ℚ :=
  ∑ r ∈ Finset.range (L + 1), Polynomial.C ((r.factorial : ℚ)⁻¹) * Polynomial.X ^ r

/-- Definitional expansion of `expPoly`. -/
theorem expPoly_def (L : ℕ) :
    expPoly L =
      ∑ r ∈ Finset.range (L + 1), Polynomial.C ((r.factorial : ℚ)⁻¹) * Polynomial.X ^ r := rfl

end PaperLib.Algebra.ClusterScattering

namespace TauCeti

open PaperLib.Algebra.ClusterScattering

section PolyExpLog

/-- Degree-`L` truncated logarithm polynomial `∑_{r=1}^L (-1)^(r-1) X^r / r` over `ℚ`. -/
noncomputable def logPoly (L : ℕ) : Polynomial ℚ :=
  ∑ r ∈ Finset.Ico 1 (L + 1), Polynomial.C (((-1 : ℚ) ^ (r - 1)) / (r : ℚ)) * Polynomial.X ^ r

/-- Definitional expansion of `logPoly`. -/
theorem logPoly_def (L : ℕ) :
    logPoly L =
      ∑ r ∈ Finset.Ico 1 (L + 1),
        Polynomial.C (((-1 : ℚ) ^ (r - 1)) / (r : ℚ)) * Polynomial.X ^ r := rfl

/-- Quotient `logPoly L / X = ∑_{r=1}^L (-1)^(r-1) X^(r-1) / r`. -/
noncomputable def logPolyDivX (L : ℕ) : Polynomial ℚ :=
  ∑ r ∈ Finset.Ico 1 (L + 1),
    Polynomial.C (((-1 : ℚ) ^ (r - 1)) / (r : ℚ)) * Polynomial.X ^ (r - 1)

/-- Congruence of polynomials modulo `X^(L + 1)`. -/
def polyModEq (L : ℕ) (p q : Polynomial ℚ) : Prop :=
  ∀ r ≤ L, p.coeff r = q.coeff r

/-- Rational descending binomial coefficient `q (q - 1) ⋯ (q - r + 1) / r!`. -/
def descBinom (q : ℤ) : ℕ → ℚ
  | 0 => 1
  | r + 1 => descBinom q r * ((q - r : ℤ) : ℚ) / (r + 1 : ℚ)

/-- Base case `descBinom q 0 = 1`. -/
@[simp] theorem descBinom_zero (q : ℤ) : descBinom q 0 = 1 := rfl

/-- One-step recurrence for `descBinom q (r + 1)`. -/
theorem descBinom_succ (q : ℤ) (r : ℕ) :
    descBinom q (r + 1) = descBinom q r * ((q - r : ℤ) : ℚ) / (r + 1 : ℚ) := rfl

/-- Cleared-denominator step `(r + 1) * descBinom q (r + 1) = descBinom q r * (q - r)`. -/
theorem descBinom_succ_mul (q : ℤ) (r : ℕ) :
    ((r + 1 : ℕ) : ℚ) * descBinom q (r + 1) = descBinom q r * ((q - r : ℤ) : ℚ) := by
  rw [descBinom_succ]
  have hr : ((r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast at hr ⊢
  field_simp

/-- Evaluation `descBinom q 1 = q`. -/
theorem descBinom_one (q : ℤ) : descBinom q 1 = (q : ℚ) := by
  simp [descBinom_succ]

/-- Pascal recurrence `descBinom (q + 1) (r + 1) = descBinom q (r + 1) + descBinom q r`. -/
theorem descBinom_add_one (q : ℤ) (r : ℕ) :
    descBinom (q + 1) (r + 1) = descBinom q (r + 1) + descBinom q r := by
  induction r with
  | zero =>
    simp [descBinom_succ]
  | succ r ih =>
    have hr : ((r + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    have h1 := descBinom_succ_mul (q + 1) (r + 1)
    have h2 := descBinom_succ_mul q (r + 1)
    have h3 := descBinom_succ_mul q r
    rw [ih] at h1
    apply mul_left_cancel₀ hr
    push_cast at h1 h2 h3 ⊢
    calc
      ((r : ℚ) + 2) * descBinom (q + 1) (r + 2)
          = (descBinom q (r + 1) + descBinom q r) * ((q : ℚ) + 1 - ((r : ℚ) + 1)) := by
            linarith
      _ = descBinom q (r + 1) * ((q : ℚ) - ((r : ℚ) + 1)) +
            descBinom q r * ((q : ℚ) - (r : ℚ)) + descBinom q (r + 1) := by ring
      _ = ((r : ℚ) + 2) * descBinom q (r + 2) + ((r : ℚ) + 1) * descBinom q (r + 1) +
            descBinom q (r + 1) := by linarith
      _ = ((r : ℚ) + 2) * (descBinom q (r + 2) + descBinom q (r + 1)) := by ring

/-- Absorption identity `q * descBinom (q - 1) r = (r + 1) * descBinom q (r + 1)`. -/
theorem mul_descBinom_sub_one (q : ℤ) (r : ℕ) :
    (q : ℚ) * descBinom (q - 1) r = ((r + 1 : ℕ) : ℚ) * descBinom q (r + 1) := by
  induction r with
  | zero => simp [descBinom_succ]
  | succ r ih =>
    have hr : ((r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have h1 := descBinom_succ_mul (q - 1) r
    have h2 := descBinom_succ_mul q (r + 1)
    apply mul_left_cancel₀ hr
    push_cast at ih h1 h2 ⊢
    calc
      ((r : ℚ) + 1) * ((q : ℚ) * descBinom (q - 1) (r + 1))
          = (q : ℚ) * (((r : ℚ) + 1) * descBinom (q - 1) (r + 1)) := by ring
      _ = (q : ℚ) * (descBinom (q - 1) r * ((q : ℚ) - 1 - (r : ℚ))) := by rw [h1]
      _ = ((q : ℚ) * descBinom (q - 1) r) * ((q : ℚ) - ((r : ℚ) + 1)) := by ring
      _ = (((r : ℚ) + 1) * descBinom q (r + 1)) * ((q : ℚ) - ((r : ℚ) + 1)) := by rw [ih]
      _ = ((r : ℚ) + 1) * (descBinom q (r + 1) * ((q : ℚ) - ((r : ℚ) + 1))) := by ring
      _ = ((r : ℚ) + 1) * (((r : ℚ) + 1 + 1) * descBinom q (r + 2)) := by rw [← h2]

/-- On nonnegative integers `N : ℕ`, `descBinom N r` agrees with `N.choose r`. -/
theorem descBinom_natCast (N r : ℕ) : descBinom (N : ℤ) r = (N.choose r : ℚ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hr : ((r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hr
    rw [descBinom_succ_mul, ih]
    by_cases hle : r ≤ N
    · have hchoose := Nat.choose_succ_right_eq N r
      have hcast : ((N.choose (r + 1) * (r + 1) : ℕ) : ℚ) =
          ((N.choose r * (N - r) : ℕ) : ℚ) := by exact_mod_cast hchoose
      push_cast [Nat.cast_sub hle] at hcast ⊢
      linarith
    · have hlt : N < r := Nat.lt_of_not_ge hle
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hlt)]
      simp

/-- Vanishing of `descBinom N r` when `N < r`. -/
theorem descBinom_eq_zero_of_gt {N r : ℕ} (h : N < r) : descBinom (N : ℤ) r = 0 := by
  rw [descBinom_natCast, Nat.choose_eq_zero_of_lt h, Nat.cast_zero]

/-- Symmetry `descBinom N (N - r) = descBinom N r` for `r ≤ N`. -/
theorem descBinom_symm {N r : ℕ} (h : r ≤ N) :
    descBinom (N : ℤ) (N - r) = descBinom (N : ℤ) r := by
  rw [descBinom_natCast, descBinom_natCast, Nat.choose_symm h]

/-- Chu–Vandermonde identity for rational descending binomial coefficients. -/
theorem descBinom_add (q₁ q₂ : ℤ) (n : ℕ) :
    descBinom (q₁ + q₂) n =
      ∑ r ∈ Finset.range (n + 1), descBinom q₁ r * descBinom q₂ (n - r) := by
  induction n with
  | zero => simp
  | succ m ihm =>
    have hm0 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hm0
    rw [descBinom_succ_mul, ihm, Finset.mul_sum, Finset.sum_mul]
    have hstep : ∀ k ∈ Finset.range (m + 1),
        descBinom q₁ k * descBinom q₂ (m - k) * (((q₁ + q₂ : ℤ) - m : ℤ) : ℚ) =
          ((k + 1 : ℕ) : ℚ) * descBinom q₁ (k + 1) * descBinom q₂ (m - k) +
            descBinom q₁ k * (((m - k + 1 : ℕ) : ℚ) * descBinom q₂ (m - k + 1)) := by
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [descBinom_succ_mul q₁ k, descBinom_succ_mul q₂ (m - k)]
      have hcast : (((q₁ + q₂ : ℤ) - m : ℤ) : ℚ) =
          ((q₁ - k : ℤ) : ℚ) + ((q₂ - (m - k : ℕ) : ℤ) : ℚ) := by
        push_cast [Nat.cast_sub hkm]; ring
      rw [hcast]; ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    have hsum1 : ∑ k ∈ Finset.range (m + 1),
        ((k + 1 : ℕ) : ℚ) * descBinom q₁ (k + 1) * descBinom q₂ (m - k) =
        ∑ j ∈ Finset.range (m + 2), (j : ℚ) * descBinom q₁ j * descBinom q₂ (m + 1 - j) := by
      symm
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.succ_sub_succ]
    have hsum2 : ∑ k ∈ Finset.range (m + 1),
        descBinom q₁ k * (((m - k + 1 : ℕ) : ℚ) * descBinom q₂ (m - k + 1)) =
        ∑ j ∈ Finset.range (m + 2),
          ((m + 1 - j : ℕ) : ℚ) * descBinom q₁ j * descBinom q₂ (m + 1 - j) := by
      symm
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : m + 1 - k = m - k + 1 := by omega
      rw [hsub]; ring
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hadd : (j : ℚ) + ((m + 1 - j : ℕ) : ℚ) = ((m + 1 : ℕ) : ℚ) := by
      exact_mod_cast Nat.add_sub_of_le hjm
    calc
      (j : ℚ) * descBinom q₁ j * descBinom q₂ (m + 1 - j) +
          ((m + 1 - j : ℕ) : ℚ) * descBinom q₁ j * descBinom q₂ (m + 1 - j)
          = ((j : ℚ) + ((m + 1 - j : ℕ) : ℚ)) *
              (descBinom q₁ j * descBinom q₂ (m + 1 - j)) := by ring
      _ = ((m + 1 : ℕ) : ℚ) * (descBinom q₁ j * descBinom q₂ (m + 1 - j)) := by rw [hadd]

private theorem coeff_finset_sum {α : Type*} (s : Finset α) (f : α → Polynomial ℚ) (r : ℕ) :
    (∑ x ∈ s, f x).coeff r = ∑ x ∈ s, (f x).coeff r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

/-- Factorization `logPoly L = X * logPolyDivX L`. -/
theorem logPoly_eq_X_mul_logPolyDivX (L : ℕ) :
    logPoly L = Polynomial.X * logPolyDivX L := by
  simp only [logPoly, logPolyDivX, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
  set c : Polynomial ℚ := Polynomial.C (((-1 : ℚ) ^ (r - 1)) / (r : ℚ))
  calc
    c * Polynomial.X ^ r = c * (Polynomial.X * Polynomial.X ^ (r - 1)) := by
      rw [← pow_succ', Nat.sub_add_cancel hr1]
    _ = Polynomial.X * (c * Polynomial.X ^ (r - 1)) := by ring

/-- Coefficient formula for `expPoly L`: `1 / r!` for `r ≤ L`, and `0` otherwise. -/
theorem coeff_expPoly (L r : ℕ) :
    (expPoly L).coeff r = if r ≤ L then (r.factorial : ℚ)⁻¹ else 0 := by
  rw [expPoly, coeff_finset_sum]
  by_cases hr : r ≤ L
  · simp only [hr, ↓reduceIte]
    rw [Finset.sum_eq_single r]
    · simp
    · intro b _ hbr
      rw [Polynomial.coeff_C_mul_X_pow]
      simp [Ne.symm hbr]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) h
  · simp only [hr, ↓reduceIte]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hbr : b ≠ r := by
      have := Finset.mem_range.mp hb
      omega
    rw [Polynomial.coeff_C_mul_X_pow]
    simp [Ne.symm hbr]

/-- Coefficient formula for `logPoly L`: `(-1)^(r - 1) / r` for `1 ≤ r ≤ L`, and `0` otherwise. -/
theorem coeff_logPoly (L r : ℕ) :
    (logPoly L).coeff r = if 1 ≤ r ∧ r ≤ L then ((-1 : ℚ) ^ (r - 1)) / (r : ℚ) else 0 := by
  rw [logPoly, coeff_finset_sum]
  by_cases hr : 1 ≤ r ∧ r ≤ L
  · simp only [hr, and_self, ↓reduceIte]
    rw [Finset.sum_eq_single r]
    · simp
    · intro b _ hbr
      rw [Polynomial.coeff_C_mul_X_pow]
      simp [Ne.symm hbr]
    · intro h; exact absurd (Finset.mem_Ico.mpr ⟨hr.1, Nat.lt_succ_of_le hr.2⟩) h
  · simp only [hr, ↓reduceIte]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hbr : b ≠ r := by
      have := Finset.mem_Ico.mp hb
      omega
    rw [Polynomial.coeff_C_mul_X_pow]
    simp [Ne.symm hbr]

/-- Constant term of `expPoly L` is `1`. -/
@[simp] theorem coeff_expPoly_zero (L : ℕ) : (expPoly L).coeff 0 = 1 := by
  simp [coeff_expPoly]

/-- Constant term of `logPoly L` is `0`. -/
@[simp] theorem coeff_logPoly_zero (L : ℕ) : (logPoly L).coeff 0 = 0 := by
  simp [coeff_logPoly]

/-- Reflexivity of polynomial congruence modulo `X^(L + 1)`. -/
theorem polyModEq_refl (L : ℕ) (p : Polynomial ℚ) : polyModEq L p p :=
  fun _ _ ↦ rfl

/-- Symmetry of polynomial congruence modulo `X^(L + 1)`. -/
theorem polyModEq_symm {L : ℕ} {p q : Polynomial ℚ} (h : polyModEq L p q) :
    polyModEq L q p :=
  fun r hr ↦ (h r hr).symm

/-- Transitivity of polynomial congruence modulo `X^(L + 1)`. -/
theorem polyModEq_trans {L : ℕ} {p q s : Polynomial ℚ}
    (h1 : polyModEq L p q) (h2 : polyModEq L q s) : polyModEq L p s :=
  fun r hr ↦ (h1 r hr).trans (h2 r hr)

/-- Monotonicity of `polyModEq`: congruence mod `X^(L₂ + 1)` implies congruence mod `X^(L₁ + 1)`
for `L₁ ≤ L₂`. -/
theorem polyModEq_of_le {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) {p q : Polynomial ℚ}
    (h : polyModEq L₂ p q) : polyModEq L₁ p q :=
  fun r hr ↦ h r (le_trans hr hL)

/-- Compatibility of `polyModEq L` with polynomial addition. -/
theorem polyModEq_add {L : ℕ} {p₁ q₁ p₂ q₂ : Polynomial ℚ}
    (h1 : polyModEq L p₁ q₁) (h2 : polyModEq L p₂ q₂) :
    polyModEq L (p₁ + p₂) (q₁ + q₂) := by
  intro r hr
  simp only [Polynomial.coeff_add, h1 r hr, h2 r hr]

/-- Compatibility of `polyModEq L` with polynomial subtraction. -/
theorem polyModEq_sub {L : ℕ} {p₁ q₁ p₂ q₂ : Polynomial ℚ}
    (h1 : polyModEq L p₁ q₁) (h2 : polyModEq L p₂ q₂) :
    polyModEq L (p₁ - p₂) (q₁ - q₂) := by
  intro r hr
  simp only [Polynomial.coeff_sub, h1 r hr, h2 r hr]

/-- Compatibility of `polyModEq L` with polynomial multiplication. -/
theorem polyModEq_mul {L : ℕ} {p₁ q₁ p₂ q₂ : Polynomial ℚ}
    (h1 : polyModEq L p₁ q₁) (h2 : polyModEq L p₂ q₂) :
    polyModEq L (p₁ * p₂) (q₁ * q₂) := by
  intro r hr
  simp only [Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx' := Finset.mem_antidiagonal.mp hx
  rw [h1 x.1 (by omega), h2 x.2 (by omega)]

/-- Compatibility of `polyModEq L` with natural powers. -/
theorem polyModEq_pow {L : ℕ} {p q : Polynomial ℚ} (h : polyModEq L p q) (k : ℕ) :
    polyModEq L (p ^ k) (q ^ k) := by
  induction k with
  | zero => exact polyModEq_refl L 1
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact polyModEq_mul ih h

/-- Nontrivial positive witness for `polyModEq L`: `0` and `X^(L + 1)` are distinct polynomials
over `ℚ` that are congruent modulo `X^(L + 1)`. -/
theorem exists_ne_polyModEq (L : ℕ) :
    ∃ p q : Polynomial ℚ, p ≠ q ∧ polyModEq L p q := by
  refine ⟨0, Polynomial.X ^ (L + 1), ?_, ?_⟩
  · intro h
    have hcoeff := congrArg (fun f : Polynomial ℚ ↦ f.coeff (L + 1)) h
    simp at hcoeff
  · intro r hr
    rw [Polynomial.coeff_zero, Polynomial.coeff_X_pow]
    have hne : r ≠ L + 1 := by omega
    simp [hne]

/-- Nontrivial negative witness for `polyModEq L`: `0` and `1` are not congruent modulo
`X^(L + 1)`. -/
theorem exists_not_polyModEq (L : ℕ) :
    ∃ p q : Polynomial ℚ, ¬ polyModEq L p q := by
  refine ⟨0, 1, fun h ↦ ?_⟩
  have h0 := h 0 (Nat.zero_le L)
  simp at h0

/-- If `p` has zero constant term, then `(p ^ k).coeff r = 0` for all `r < k`. -/
theorem coeff_pow_eq_zero_of_coeff_zero {p : Polynomial ℚ} (hp : p.coeff 0 = 0) :
    ∀ k r, r < k → (p ^ k).coeff r = 0 := by
  intro k
  induction k with
  | zero => intro r hr; omega
  | succ k ih =>
    intro r hr
    rw [pow_succ, Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx' := Finset.mem_antidiagonal.mp hx
    by_cases h2 : x.2 = 0
    · rw [h2, hp, mul_zero]
    · rw [ih x.1 (by omega), zero_mul]

/-- Compatibility of `polyModEq L` with polynomial composition when the inner polynomial has zero
constant term. -/
theorem polyModEq_comp {L : ℕ} {p₁ q₁ p₂ q₂ : Polynomial ℚ}
    (h1 : polyModEq L p₁ q₁) (h2 : polyModEq L p₂ q₂) (hp₂ : p₂.coeff 0 = 0) :
    polyModEq L (p₁.comp p₂) (q₁.comp q₂) := by
  have hq₂ : q₂.coeff 0 = 0 := by rw [← h2 0 (Nat.zero_le L), hp₂]
  intro r hr
  rw [Polynomial.comp_eq_sum_left, Polynomial.comp_eq_sum_left,
    Polynomial.sum_def, Polynomial.sum_def, coeff_finset_sum, coeff_finset_sum]
  simp only [Polynomial.coeff_C_mul]
  have htrim : ∀ (f g : Polynomial ℚ), g.coeff 0 = 0 →
      (∑ i ∈ f.support, f.coeff i * (g ^ i).coeff r) =
        ∑ i ∈ Finset.range (L + 1), f.coeff i * (g ^ i).coeff r := by
    intro f g hg
    have h1' : (∑ i ∈ f.support, f.coeff i * (g ^ i).coeff r) =
        ∑ i ∈ f.support ∩ Finset.range (L + 1), f.coeff i * (g ^ i).coeff r := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun i hi hni ↦ ?_
      have hgt : L < i := by
        by_contra hle
        exact hni (Finset.mem_inter.mpr ⟨hi, Finset.mem_range.mpr (by omega)⟩)
      rw [coeff_pow_eq_zero_of_coeff_zero hg i r (by omega), mul_zero]
    rw [h1']
    refine Finset.sum_subset Finset.inter_subset_right fun i hi hni ↦ ?_
    have hnot : i ∉ f.support := fun h ↦ hni (Finset.mem_inter.mpr ⟨h, hi⟩)
    rw [Polynomial.notMem_support_iff.mp hnot, zero_mul]
  rw [htrim p₁ p₂ hp₂, htrim q₁ q₂ hq₂]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiL : i ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [h1 i hiL, polyModEq_pow h2 i r hr]

/-- Differential uniqueness criterion for `polyModEq L` over `ℚ`: equal constant terms and
derivatives agreeing in degrees `< L` imply congruence modulo `X^(L + 1)`. -/
theorem polyModEq_of_deriv {L : ℕ} {p q : Polynomial ℚ}
    (h0 : p.coeff 0 = q.coeff 0)
    (hd : ∀ r < L, p.derivative.coeff r = q.derivative.coeff r) :
    polyModEq L p q := by
  intro r hr
  cases r with
  | zero => exact h0
  | succ r =>
    have h := hd r (Nat.lt_of_succ_le hr)
    simp only [Polynomial.coeff_derivative] at h
    have hr0 : ((r : ℚ) + 1) ≠ 0 := by positivity
    exact mul_right_cancel₀ hr0 h

/-- Formal differential equation `(expPoly L)' ≡ expPoly L` in degrees `< L`. -/
theorem derivative_expPoly_modEq (L : ℕ) :
    ∀ r < L, (expPoly L).derivative.coeff r = (expPoly L).coeff r := by
  intro r hr
  have h1 : r + 1 ≤ L := Nat.succ_le_of_lt hr
  have h2 : r ≤ L := Nat.le_of_lt hr
  rw [Polynomial.coeff_derivative, coeff_expPoly, coeff_expPoly]
  simp only [h1, h2, ↓reduceIte, Nat.factorial_succ]
  push_cast
  have hr0 : ((r : ℚ) + 1) ≠ 0 := by positivity
  have hf0 : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  field_simp

/-- Formal differential equation `(1 + X) * (logPoly L)' ≡ 1` in degrees `< L`. -/
theorem derivative_logPoly_modEq (L : ℕ) :
    ∀ r < L, ((1 + Polynomial.X) * (logPoly L).derivative).coeff r =
      (1 : Polynomial ℚ).coeff r := by
  intro r hr
  have hd : ∀ k < L, (logPoly L).derivative.coeff k = (-1 : ℚ) ^ k := by
    intro k hk
    have h1 : 1 ≤ k + 1 ∧ k + 1 ≤ L := ⟨Nat.succ_le_succ (Nat.zero_le k), Nat.succ_le_of_lt hk⟩
    rw [Polynomial.coeff_derivative, coeff_logPoly]
    simp only [h1, and_self, ↓reduceIte]
    have hk0 : ((k : ℚ) + 1) ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
  rw [add_mul, one_mul, Polynomial.coeff_add]
  cases r with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero, hd 0 hr]
    simp
  | succ r =>
    rw [Polynomial.coeff_X_mul, hd (r + 1) hr, hd r (Nat.lt_of_succ_lt hr), Polynomial.coeff_one,
      pow_succ]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    ring

/-- Formal inversion identity `expPoly L ∘ logPoly L ≡ 1 + X` modulo `X^(L + 1)`. -/
theorem expPoly_comp_logPoly (L : ℕ) :
    polyModEq L ((expPoly L).comp (logPoly L)) (1 + Polynomial.X) := by
  set P := (expPoly L).comp (logPoly L)
  have hP0 : P.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
      ← Polynomial.coeff_zero_eq_eval_zero, coeff_logPoly_zero,
      ← Polynomial.coeff_zero_eq_eval_zero, coeff_expPoly_zero]
  have hode : ∀ r < L, ((1 + Polynomial.X) * P.derivative).coeff r = P.coeff r := by
    intro r hr
    cases L with
    | zero => omega
    | succ M =>
      have hrM : r ≤ M := Nat.lt_succ_iff.mp hr
      have hderiv : P.derivative =
          (logPoly (M + 1)).derivative * ((expPoly (M + 1)).derivative.comp (logPoly (M + 1))) :=
        Polynomial.derivative_comp _ _
      have h1 : polyModEq M ((expPoly (M + 1)).derivative.comp (logPoly (M + 1))) P :=
        polyModEq_comp (fun k hk ↦ derivative_expPoly_modEq (M + 1) k (Nat.lt_succ_of_le hk))
          (polyModEq_refl M _) (coeff_logPoly_zero (M + 1))
      have h2 : polyModEq M ((1 + Polynomial.X) * (logPoly (M + 1)).derivative) 1 :=
        fun k hk ↦ derivative_logPoly_modEq (M + 1) k (Nat.lt_succ_of_le hk)
      have h3 : polyModEq M ((1 + Polynomial.X) * P.derivative) (1 * P) := by
        rw [hderiv, ← mul_assoc]
        exact polyModEq_mul h2 h1
      simpa using h3 r hrM
  intro r hr
  induction r with
  | zero => simpa using hP0
  | succ r ih =>
    have h := hode r (Nat.lt_of_succ_le hr)
    rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_derivative] at h
    cases r with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero] at h
      simp only [Nat.cast_zero, zero_add, mul_one, add_zero] at h
      rw [h, hP0, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
      norm_num
    | succ r =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative] at h
      have hprev := ih (Nat.le_of_succ_le hr)
      cases r with
      | zero =>
        rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X] at hprev ⊢
        norm_num at hprev h ⊢
        exact h
      | succ r =>
        rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X] at hprev ⊢
        have hne1 : r + 1 + 1 ≠ 0 := by omega
        have hne2 : 1 ≠ r + 1 + 1 := by omega
        have hne3 : r + 1 + 1 + 1 ≠ 0 := by omega
        have hne4 : 1 ≠ r + 1 + 1 + 1 := by omega
        simp only [hne1, hne2, hne3, hne4, ↓reduceIte, add_zero] at hprev ⊢
        rw [hprev] at h
        have hmul : P.coeff (r + 1 + 1 + 1) * (((r + 1 + 1 : ℕ) : ℚ) + 1) = 0 := by
          push_cast at h ⊢; linarith
        exact (mul_eq_zero.mp hmul).resolve_right (by positivity)

/-- Formal inversion identity `logPoly L ∘ (expPoly L - 1) ≡ X` modulo `X^(L + 1)`. -/
theorem logPoly_comp_expPoly_sub_one (L : ℕ) :
    polyModEq L ((logPoly L).comp (expPoly L - 1)) Polynomial.X := by
  set E := expPoly L
  set Q := (logPoly L).comp (E - 1)
  have hE10 : (E - 1).coeff 0 = 0 := by simp [E]
  have hQ0 : Q.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
      ← Polynomial.coeff_zero_eq_eval_zero, hE10,
      ← Polynomial.coeff_zero_eq_eval_zero, coeff_logPoly_zero]
  refine polyModEq_of_deriv (by simpa using hQ0) fun r hr ↦ ?_
  cases L with
  | zero => omega
  | succ M =>
    have hrM : r ≤ M := Nat.lt_succ_iff.mp hr
    have hE_eq : 1 + (E - 1) = E := by ring
    have h1 : polyModEq M (E * ((logPoly (M + 1)).derivative.comp (E - 1))) 1 := by
      have hcomp := polyModEq_comp
        (fun k hk ↦ derivative_logPoly_modEq (M + 1) k (Nat.lt_succ_of_le hk))
        (polyModEq_refl M (E - 1)) hE10
      simpa [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp,
        hE_eq] using hcomp
    have h2 : polyModEq M E.derivative E :=
      fun k hk ↦ derivative_expPoly_modEq (M + 1) k (Nat.lt_succ_of_le hk)
    have hderiv : Q.derivative = E.derivative * ((logPoly (M + 1)).derivative.comp (E - 1)) := by
      simpa [Q] using Polynomial.derivative_comp (p := logPoly (M + 1)) (q := E - 1)
    have hprod : polyModEq M (E * (Q.derivative - 1)) 0 := by
      have h3 : polyModEq M (E * Q.derivative) E := by
        rw [hderiv]
        have hassoc : E * (E.derivative * ((logPoly (M + 1)).derivative.comp (E - 1))) =
            (E * ((logPoly (M + 1)).derivative.comp (E - 1))) * E.derivative := by ring
        rw [hassoc]
        simpa using polyModEq_mul h1 h2
      intro k hk
      rw [mul_sub, mul_one, Polynomial.coeff_sub, h3 k hk, sub_self, Polynomial.coeff_zero]
    have hzero : ∀ k ≤ M, (Q.derivative - 1).coeff k = 0 := by
      intro k hk
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        have hpk := hprod k hk
        rw [Polynomial.coeff_mul, Polynomial.coeff_zero] at hpk
        have hsplit : ∑ x ∈ Finset.antidiagonal k, E.coeff x.1 * (Q.derivative - 1).coeff x.2 =
            E.coeff 0 * (Q.derivative - 1).coeff k := by
          rw [Finset.sum_eq_single (0, k)]
          · intro x hx hne
            have hx' := Finset.mem_antidiagonal.mp hx
            have hlt : x.2 < k := by
              rcases x with ⟨a, b⟩
              simp only [ne_eq, Prod.mk.injEq, not_and] at hne
              dsimp at hx' ⊢
              omega
            rw [ih x.2 hlt (by omega), mul_zero]
          · intro h; exact absurd (Finset.mem_antidiagonal.mpr (zero_add k)) h
        rw [hsplit, coeff_expPoly_zero, one_mul] at hpk
        exact hpk
    have hsub := hzero r hrM
    rw [Polynomial.coeff_sub, sub_eq_zero] at hsub
    rw [Polynomial.derivative_X]
    exact hsub

/-- Formal binomial expansion: for every `r ≤ L`, the `r`-th coefficient of
`expPoly L ∘ (q * logPoly L)` equals `descBinom q r`. -/
theorem expPoly_smul_logPoly (L : ℕ) (q : ℤ) :
    ∀ r ≤ L, ((expPoly L).comp (Polynomial.C (q : ℚ) * logPoly L)).coeff r = descBinom q r := by
  set P := (expPoly L).comp (Polynomial.C (q : ℚ) * logPoly L)
  have hClog0 : (Polynomial.C (q : ℚ) * logPoly L).coeff 0 = 0 := by
    simp
  have hP0 : P.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
      ← Polynomial.coeff_zero_eq_eval_zero, hClog0,
      ← Polynomial.coeff_zero_eq_eval_zero, coeff_expPoly_zero]
  have hode : ∀ r < L, ((1 + Polynomial.X) * P.derivative).coeff r = (q : ℚ) * P.coeff r := by
    intro r hr
    cases L with
    | zero => omega
    | succ M =>
      have hrM : r ≤ M := Nat.lt_succ_iff.mp hr
      have hderiv : P.derivative =
          (Polynomial.C (q : ℚ) * (logPoly (M + 1)).derivative) *
            ((expPoly (M + 1)).derivative.comp (Polynomial.C (q : ℚ) * logPoly (M + 1))) := by
        rw [Polynomial.derivative_comp, Polynomial.derivative_C_mul]
      have h1 : polyModEq M
          ((expPoly (M + 1)).derivative.comp (Polynomial.C (q : ℚ) * logPoly (M + 1))) P :=
        polyModEq_comp (fun k hk ↦ derivative_expPoly_modEq (M + 1) k (Nat.lt_succ_of_le hk))
          (polyModEq_refl M _) hClog0
      have h2 : polyModEq M ((1 + Polynomial.X) * (logPoly (M + 1)).derivative) 1 :=
        fun k hk ↦ derivative_logPoly_modEq (M + 1) k (Nat.lt_succ_of_le hk)
      have h3 : polyModEq M ((1 + Polynomial.X) * P.derivative) (Polynomial.C (q : ℚ) * P) := by
        rw [hderiv]
        have hassoc : (1 + Polynomial.X) *
            ((Polynomial.C (q : ℚ) * (logPoly (M + 1)).derivative) *
              ((expPoly (M + 1)).derivative.comp (Polynomial.C (q : ℚ) * logPoly (M + 1)))) =
            Polynomial.C (q : ℚ) *
              (((1 + Polynomial.X) * (logPoly (M + 1)).derivative) *
                ((expPoly (M + 1)).derivative.comp
                  (Polynomial.C (q : ℚ) * logPoly (M + 1)))) := by ring
        rw [hassoc]
        have hmul := polyModEq_mul (polyModEq_refl M (Polynomial.C (q : ℚ)))
          (polyModEq_mul h2 h1)
        simpa using hmul
      simpa [Polynomial.coeff_C_mul] using h3 r hrM
  intro r hr
  induction r with
  | zero => simpa using hP0
  | succ r ih =>
    have h := hode r (Nat.lt_of_succ_le hr)
    rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_derivative] at h
    have hr0 : ((r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hr0
    rw [descBinom_succ_mul, ← ih (Nat.le_of_succ_le hr)]
    cases r with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero] at h
      simp only [Nat.cast_zero, zero_add, mul_one, add_zero] at h ⊢
      push_cast
      linarith
    | succ r =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative] at h
      push_cast at h ⊢
      linarith

/-- Polynomial evaluation at `x` commutes with any element `y` commuting with `x`. -/
theorem commute_aeval_left {A : Type*} [Ring A] [Algebra ℚ A] {x y : A}
    (h : Commute x y) (p : Polynomial ℚ) : Commute (Polynomial.aeval x p) y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]; exact hp.add_left hq
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    exact (Algebra.commute_algebraMap_left c y).mul_left (h.pow_left n)

/-- An element `x` commuting with `y` commutes with any polynomial evaluation at `y`. -/
theorem commute_aeval_right {A : Type*} [Ring A] [Algebra ℚ A] {x y : A}
    (h : Commute x y) (p : Polynomial ℚ) : Commute x (Polynomial.aeval y p) :=
  (commute_aeval_left h.symm p).symm

/-- Two polynomials congruent mod `X^(L + 1)` evaluate equally at any nilpotent `x^(L + 1) = 0`. -/
theorem aeval_eq_of_polyModEq {A : Type*} [Ring A] [Algebra ℚ A] {L : ℕ} {x : A}
    (hx : x ^ (L + 1) = 0) {p q : Polynomial ℚ} (h : polyModEq L p q) :
    Polynomial.aeval x p = Polynomial.aeval x q := by
  have hxpow : ∀ k, L < k → x ^ k = 0 := by
    intro k hk
    have : k = (L + 1) + (k - (L + 1)) := by omega
    rw [this, pow_add, hx, zero_mul]
  have heval : ∀ f : Polynomial ℚ,
      Polynomial.aeval x f = ∑ i ∈ Finset.range (L + 1), f.coeff i • x ^ i := by
    intro f
    rw [Polynomial.aeval_eq_sum_range]
    have hsplit : ∀ N, L + 1 ≤ N →
        (∑ i ∈ Finset.range N, f.coeff i • x ^ i) =
          ∑ i ∈ Finset.range (L + 1), f.coeff i • x ^ i := by
      intro N hN
      symm
      refine Finset.sum_subset (Finset.range_mono hN) fun i _ hni ↦ ?_
      have hgt : L < i := by
        have := Finset.mem_range.not.mp hni
        omega
      rw [hxpow i hgt, smul_zero]
    by_cases hle : L + 1 ≤ f.natDegree + 1
    · exact hsplit (f.natDegree + 1) hle
    · refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hni ↦ ?_
      have hgt : f.natDegree < i := by
        have := Finset.mem_range.not.mp hni
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_smul]
  rw [heval p, heval q]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

/-- Conjugation by an invertible element commutes with polynomial evaluation. -/
theorem aeval_conj {A : Type*} [Ring A] [Algebra ℚ A] {g gInv : A}
    (h1 : g * gInv = 1) (h2 : gInv * g = 1) (x : A) (p : Polynomial ℚ) :
    Polynomial.aeval (g * x * gInv) p = g * Polynomial.aeval x p * gInv := by
  have hpow : ∀ n : ℕ, (g * x * gInv) ^ n = g * x ^ n * gInv := by
    intro n
    induction n with
    | zero => simp [h1]
    | succ n ih =>
      rw [pow_succ, pow_succ, ih]
      calc
        g * x ^ n * gInv * (g * x * gInv) = g * x ^ n * (gInv * g) * x * gInv := by
          simp only [mul_assoc]
        _ = g * (x ^ n * x) * gInv := by rw [h2, mul_one]; simp only [mul_assoc]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, mul_add, add_mul]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, hpow n,
      ← Algebra.smul_def, ← Algebra.smul_def, mul_smul_comm, smul_mul_assoc]

/-- Truncated exponential turns sums of jointly nilpotent commuting elements into products. -/
theorem aeval_expPoly_add {A : Type*} [Ring A] [Algebra ℚ A] {L : ℕ} {x y : A}
    (hcomm : Commute x y) (hnil : ∀ a b, L < a + b → x ^ a * y ^ b = 0) :
    Polynomial.aeval (x + y) (expPoly L) =
      Polynomial.aeval x (expPoly L) * Polynomial.aeval y (expPoly L) := by
  have heval : ∀ z : A, Polynomial.aeval z (expPoly L) =
      ∑ r ∈ Finset.range (L + 1), ((r.factorial : ℚ)⁻¹) • z ^ r := by
    intro z
    simp [expPoly, map_sum, Algebra.smul_def]
  rw [heval (x + y), heval x, heval y, Finset.sum_mul_sum, ← Finset.sum_product']
  have hLHS : ∑ r ∈ Finset.range (L + 1), ((r.factorial : ℚ)⁻¹) • (x + y) ^ r =
      ∑ r ∈ Finset.range (L + 1), ∑ a ∈ Finset.range (r + 1),
        (((a.factorial : ℚ)⁻¹ * ((r - a).factorial : ℚ)⁻¹)) • (x ^ a * y ^ (r - a)) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hcomm.add_pow, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have har : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hcoeff : ((r.factorial : ℚ)⁻¹) * (r.choose a : ℚ) =
        (a.factorial : ℚ)⁻¹ * ((r - a).factorial : ℚ)⁻¹ := by
      have hch := Nat.choose_mul_factorial_mul_factorial har
      have hcast : ((r.choose a : ℚ) * (a.factorial : ℚ) * ((r - a).factorial : ℚ)) =
          (r.factorial : ℚ) := by exact_mod_cast hch
      have hf1 : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      have hf2 : (a.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
      have hf3 : ((r - a).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - a))
      field_simp
      linarith
    rw [← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, hcoeff]
  rw [hLHS]
  have hRHS : ∑ p ∈ Finset.range (L + 1) ×ˢ Finset.range (L + 1),
        ((p.1.factorial : ℚ)⁻¹ • x ^ p.1) * ((p.2.factorial : ℚ)⁻¹ • y ^ p.2) =
      ∑ p ∈ (Finset.range (L + 1) ×ˢ Finset.range (L + 1)).filter (fun p ↦ p.1 + p.2 ≤ L),
        ((p.1.factorial : ℚ)⁻¹ * (p.2.factorial : ℚ)⁻¹) • (x ^ p.1 * y ^ p.2) := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun p : ℕ × ℕ ↦ p.1 + p.2 ≤ L)]
    have hzero : ∑ p ∈ (Finset.range (L + 1) ×ˢ Finset.range (L + 1)).filter
        (fun p ↦ ¬ p.1 + p.2 ≤ L),
        ((p.1.factorial : ℚ)⁻¹ • x ^ p.1) * ((p.2.factorial : ℚ)⁻¹ • y ^ p.2) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hgt : L < p.1 + p.2 := Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2
      rw [smul_mul_smul_comm, hnil p.1 p.2 hgt, smul_zero]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun p _ ↦ smul_mul_smul_comm _ _ _ _
  rw [hRHS, Finset.sum_sigma']
  refine Finset.sum_bij (fun s _ ↦ (s.2, s.1 - s.2)) ?_ ?_ ?_ ?_
  · intro ⟨r, a⟩ hs
    simp only [Finset.mem_sigma, Finset.mem_range] at hs
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  · intro ⟨r₁, a₁⟩ hs₁ ⟨r₂, a₂⟩ hs₂ heq
    simp only [Finset.mem_sigma, Finset.mem_range] at hs₁ hs₂
    simp only [Prod.mk.injEq] at heq
    have hr : r₁ = r₂ := by omega
    subst hr
    exact congrArg (Sigma.mk r₁) heq.1
  · intro ⟨a, b⟩ hab
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
    refine ⟨⟨a + b, a⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · simp
  · intro ⟨r, a⟩ _
    rfl

/-- Truncated logarithm turns products `(1 + x)(1 + y)` of jointly nilpotent commuting
elements into sums. -/
theorem aeval_logPoly_mul {A : Type*} [Ring A] [Algebra ℚ A] {L : ℕ} {x y : A}
    (hcomm : Commute x y) (hnil : ∀ a b, L < a + b → x ^ a * y ^ b = 0) :
    Polynomial.aeval (x + y + x * y) (logPoly L) =
      Polynomial.aeval x (logPoly L) + Polynomial.aeval y (logPoly L) := by
  set u := Polynomial.aeval x (logPoly L)
  set v := Polynomial.aeval y (logPoly L)
  set qx := Polynomial.aeval x (logPolyDivX L)
  set qy := Polynomial.aeval y (logPolyDivX L)
  have hu : u = x * qx := by
    simp only [u, qx, logPoly_eq_X_mul_logPolyDivX, map_mul, Polynomial.aeval_X]
  have hv : v = y * qy := by
    simp only [v, qy, logPoly_eq_X_mul_logPolyDivX, map_mul, Polynomial.aeval_X]
  have hxnil : x ^ (L + 1) = 0 := by simpa using hnil (L + 1) 0 (by omega)
  have hynil : y ^ (L + 1) = 0 := by simpa using hnil 0 (L + 1) (by omega)
  have hcxqx : Commute x qx := commute_aeval_right (Commute.refl x) _
  have hcyqy : Commute y qy := commute_aeval_right (Commute.refl y) _
  have hcyqx : Commute y qx := commute_aeval_right hcomm.symm _
  have hcomm_uv : Commute u v :=
    commute_aeval_left (commute_aeval_right hcomm _) _
  have hnil_uv : ∀ a b, L < a + b → u ^ a * v ^ b = 0 := by
    intro a b hab
    rw [hu, hv, hcxqx.mul_pow, hcyqy.mul_pow]
    have hswap : Commute (qx ^ a) (y ^ b) := (hcyqx.symm.pow_left a).pow_right b
    calc
      x ^ a * qx ^ a * (y ^ b * qy ^ b)
          = x ^ a * (qx ^ a * y ^ b) * qy ^ b := by simp only [mul_assoc]
      _ = x ^ a * (y ^ b * qx ^ a) * qy ^ b := by rw [hswap.eq]
      _ = (x ^ a * y ^ b) * (qx ^ a * qy ^ b) := by simp only [mul_assoc]
      _ = 0 := by rw [hnil a b hab, zero_mul]
  have huv_nil : (u + v) ^ (L + 1) = 0 := by
    rw [hcomm_uv.add_pow]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have haL : a ≤ L + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [hnil_uv a (L + 1 - a) (by omega), zero_mul]
  have hexp_u : Polynomial.aeval u (expPoly L) = 1 + x := by
    rw [← Polynomial.aeval_comp, aeval_eq_of_polyModEq hxnil (expPoly_comp_logPoly L)]
    simp
  have hexp_v : Polynomial.aeval v (expPoly L) = 1 + y := by
    rw [← Polynomial.aeval_comp, aeval_eq_of_polyModEq hynil (expPoly_comp_logPoly L)]
    simp
  have hexp_uv : Polynomial.aeval (u + v) (expPoly L - 1) = x + y + x * y := by
    rw [map_sub, map_one, aeval_expPoly_add hcomm_uv hnil_uv, hexp_u, hexp_v]
    calc
      (1 + x) * (1 + y) - 1 = (1 + y + (x + x * y)) - 1 := by
        rw [add_mul, one_mul, mul_add, mul_one]
      _ = x + y + x * y := by abel
  rw [← hexp_uv, ← Polynomial.aeval_comp,
    aeval_eq_of_polyModEq huv_nil (logPoly_comp_expPoly_sub_one L), Polynomial.aeval_X]

end PolyExpLog

end TauCeti
