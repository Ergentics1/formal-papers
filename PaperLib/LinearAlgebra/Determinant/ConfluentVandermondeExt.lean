/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.Approximation.HermiteInterpolation
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import TauCeti.RingTheory.Polynomial.HasseWronskian

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Hasse-Wronskian Scaling, Monomial Wronskians, and Confluent Vandermonde Determinants

Over arbitrary commutative rings `R`, this module establishes exact closed-form identities for
Hasse-Wronskians of scaled and monomial polynomial families and proves the confluent Vandermonde
determinant formula for arbitrary complete monic polynomial families:

* **Hasse-Wronskian gauge scaling** (`Polynomial.hasseWronskian_mul_scalar`):
  multiplying every entry of an `L`-tuple `f : Fin L → R[X]` by a common polynomial `g : R[X]`
  scales its Hasse-Wronskian by `g ^ L`:
  `hasseWronskian (fun k ↦ g * f k) = g ^ L * hasseWronskian f`.
* **Monomial Hasse-Wronskian and integer Vandermonde quotient**
  (`Polynomial.monomialWronskianCoeff`, `Polynomial.hasseWronskian_monomial`,
  `Polynomial.monomialWronskianCoeff_cast_eq_prod`,
  `Polynomial.monomialWronskianCoeff_pos_of_strictMono`,
  `Polynomial.monomialWronskianCoeff_rev_sub`):
  for any exponent tuple `t : Fin L → ℕ`, defining
  `monomialWronskianCoeff t : ℤ := (Matrix.of fun l k : Fin L ↦ (Nat.choose (t k) l.1 : ℤ)).det`
  gives the exact integral formula
  `hasseWronskian (fun k ↦ X ^ t k) = C (monomialWronskianCoeff t : R) * X ^ (∑ k, t k - L*(L-1)/2)`
  over every commutative ring `R`, satisfies
  `(monomialWronskianCoeff t : K) = ∏ j < k, ((t k - t j) / (k - j))` over every field `K` of
  characteristic zero, is strictly positive when `StrictMono t`, and is invariant under index
  reversal `k ↦ N - 1 - t (Fin.rev k)` whenever `∀ k, t k < N`.
* **Hasse confluent Vandermonde determinants** (`Polynomial.IsCompleteMonicFamily`,
  `Matrix.hasseConfluentVandermonde`, `Matrix.det_hasseConfluentVandermonde_of_natDegree_le`,
  `Matrix.det_hasseConfluentVandermonde_eq_of_isCompleteMonicFamily`,
  `Matrix.det_hasseConfluentVandermonde`, `PaperLib.NumericalAnalysis.det_confluentVandermonde`):
  for every complete monic family `p : Fin (M * L) → R[X]` (`(p n).Monic ∧ (p n).natDegree = n`)
  and every node vector `x : Fin M → R`,
  `(hasseConfluentVandermonde p x).det = ∏ j : Fin M, ∏ k ∈ Finset.Ioi j, (x k - x j) ^ (L ^ 2)`.
  Scaling by column factorials bridges directly to
  `PaperLib.NumericalAnalysis.confluentVandermonde`:
  `(PaperLib.NumericalAnalysis.confluentVandermonde L x).det =`
  `(∏ l : Fin L, (l.1.factorial : R)) ^ M * ∏ j < k, (x k - x j) ^ L²`.
* **Concrete non-vacuity and sharpness witnesses**: explicit evaluations for `t = ![1, 3, 5]`,
  `L = 2, M = 2`, `L = 3, M = 2`, and a non-monic sharpness witness showing that scaling leading
  coefficients scales the confluent Vandermonde determinant by their product.

## Main declarations

* `Polynomial.hasseWronskian_mul_scalar`
* `Polynomial.monomialWronskianCoeff`, `Polynomial.monomialWronskianCoeff_def`,
  `Polynomial.monomialWronskianCoeff_fin_zero`, `Polynomial.monomialWronskianCoeff_fin_one`,
  `Polynomial.monomialWronskianCoeff_id`,
  `Polynomial.prod_factorial_mul_monomialWronskianCoeff`,
  `Polynomial.prod_sub_mul_monomialWronskianCoeff`,
  `Polynomial.monomialWronskianCoeff_cast_eq_prod`,
  `Polynomial.monomialWronskianCoeff_pos_of_strictMono`,
  `Polynomial.prod_sub_dvd_prod_sub_of_strictMono`,
  `Polynomial.choose_two_le_sum_of_strictMono`,
  `Polynomial.hasseWronskian_monomial`,
  `Polynomial.strictMono_rev_sub`, `Polynomial.monomialWronskianCoeff_rev_sub`
* `Polynomial.hasseDeriv_X_sub_C_pow`, `Polynomial.eval_hasseDeriv_X_sub_C_pow_self`,
  `Polynomial.IsCompleteMonicFamily`, `Polynomial.isCompleteMonicFamily_def`,
  `Polynomial.isCompleteMonicFamily_iff`, `Polynomial.isCompleteMonicFamily_X_pow`
* `Matrix.hasseConfluentVandermonde`, `Matrix.hasseConfluentVandermonde_def`,
  `Matrix.hasseConfluentVandermonde_apply`, `Matrix.hasseConfluentVandermonde_finProdFinEquiv`,
  `Matrix.hasseConfluentVandermonde_eq_coeff_mul_X_pow`,
  `Matrix.det_hasseConfluentVandermonde_of_natDegree_le`,
  `Matrix.det_hasseConfluentVandermonde_eq_of_isCompleteMonicFamily`,
  `Matrix.det_hasseConfluentVandermonde`, `PaperLib.NumericalAnalysis.det_confluentVandermonde`
* `Polynomial.monomialWronskianCoeff_witness_one_three_five`,
  `Polynomial.hasseWronskian_monomial_witness_one_three_five`,
  `Matrix.det_hasseConfluentVandermonde_witness_two_two`,
  `Matrix.det_confluentVandermonde_witness_three_two`,
  `Matrix.det_hasseConfluentVandermonde_nonmonic_sharpness`

## References

* A. C. Aitken, *Determinants and Matrices*, 9th ed., Oliver and Boyd, 1956.
* C. Krattenthaler, *Advanced determinant calculus*, Sém. Lothar. Combin. 42 (1999), B42q.
-/

public section

open scoped Polynomial Matrix

/-! ### 1. Hasse-Wronskian Gauge Scaling -/

namespace Polynomial

section WronskianScaling

variable {R : Type*} [CommRing R]

private theorem sum_antidiagonal_eq_sum_fin_le {M : Type*} [AddCommMonoid M] {L : ℕ}
    (i : Fin L) (F : ℕ → ℕ → M) :
    ∑ ab ∈ Finset.antidiagonal i.1, F ab.1 ab.2 =
      ∑ j : Fin L, if j ≤ i then F (i.1 - j.1) j.1 else 0 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ F a b)]
  symm
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij (fun j : Fin L ↦ i.1 - j.1) ?_ ?_ ?_ ?_
  · intro j hj
    have hle : j ≤ i := (Finset.mem_filter.mp hj).2
    exact Finset.mem_range.mpr (by omega)
  · intro j₁ hj₁ j₂ hj₂ h
    have h1 : j₁.1 ≤ i.1 := (Finset.mem_filter.mp hj₁).2
    have h2 : j₂.1 ≤ i.1 := (Finset.mem_filter.mp hj₂).2
    dsimp only at h
    exact Fin.ext (by omega)
  · intro a ha
    have halt : a < i.1 + 1 := Finset.mem_range.mp ha
    refine ⟨⟨i.1 - a, by have := i.isLt; omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      change i.1 - a ≤ i.1
      omega
    · dsimp only
      omega
  · intro j hj
    have hle : j.1 ≤ i.1 := (Finset.mem_filter.mp hj).2
    have hsub : i.1 - (i.1 - j.1) = j.1 := Nat.sub_sub_self hle
    rw [hsub]

/-- **Hasse-Wronskian gauge-scaling identity.** Multiplying every polynomial in an `L`-tuple
`f : Fin L → R[X]` by a common scalar polynomial `g : R[X]` multiplies its Hasse-Wronskian by
`g ^ L`. -/
theorem hasseWronskian_mul_scalar {L : ℕ} (g : R[X]) (f : Fin L → R[X]) :
    hasseWronskian (fun k ↦ g * f k) = g ^ L * hasseWronskian f := by
  rw [hasseWronskian_def, hasseWronskian_def]
  let T : Matrix (Fin L) (Fin L) R[X] :=
    Matrix.of fun i j ↦ if j ≤ i then hasseDeriv (i.1 - j.1) g else 0
  let W : Matrix (Fin L) (Fin L) R[X] := Matrix.of fun j k ↦ hasseDeriv j.1 (f k)
  have hmul : Matrix.of (fun i k : Fin L ↦ hasseDeriv i.1 (g * f k)) = T * W := by
    ext1 i k
    have hanti := sum_antidiagonal_eq_sum_fin_le (M := R[X]) i
      (fun a b ↦ hasseDeriv a g * hasseDeriv b (f k))
    rw [Matrix.of_apply, hasseDeriv_mul, hanti, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [T, W, Matrix.of_apply]
    split_ifs <;> simp
  have htri : T.IsLowerTriangular := by
    intro i j hij
    have hnot : ¬ j ≤ i := not_le.mpr hij
    simp [T, hnot]
  have hdetT : T.det = g ^ L := by
    rw [Matrix.det_of_isLowerTriangular T htri]
    simp [T]
  rw [hmul, Matrix.det_mul, hdetT]

end WronskianScaling

/-! ### 2. Monomial Hasse-Wronskian and Exact Integer Vandermonde Quotients -/

section MonomialWronskian

/-- The exact integer coefficient `det [choose (t k) l]_{l, k < L}` arising as the leading
coefficient of the Hasse-Wronskian of the monomial family `k ↦ X ^ (t k)`. -/
def monomialWronskianCoeff {L : ℕ} (t : Fin L → ℕ) : ℤ :=
  (Matrix.of fun l k : Fin L ↦ (Nat.choose (t k) l.1 : ℤ)).det

/-- Definitional unfolding of `Polynomial.monomialWronskianCoeff`. -/
theorem monomialWronskianCoeff_def {L : ℕ} (t : Fin L → ℕ) :
    monomialWronskianCoeff t = (Matrix.of fun l k : Fin L ↦ (Nat.choose (t k) l.1 : ℤ)).det := by
  rw [monomialWronskianCoeff]

/-- For `L = 0`, `Polynomial.monomialWronskianCoeff` equals `1`. -/
@[simp, grind =]
theorem monomialWronskianCoeff_fin_zero (t : Fin 0 → ℕ) : monomialWronskianCoeff t = 1 := by
  rw [monomialWronskianCoeff_def, Matrix.det_fin_zero]

/-- For `L = 1`, `Polynomial.monomialWronskianCoeff` equals `1`. -/
@[simp, grind =]
theorem monomialWronskianCoeff_fin_one (t : Fin 1 → ℕ) : monomialWronskianCoeff t = 1 := by
  rw [monomialWronskianCoeff_def, Matrix.det_fin_one]
  simp

/-- For the consecutive exponent tuple `k ↦ k`, `Polynomial.monomialWronskianCoeff` equals `1`. -/
@[simp, grind =]
theorem monomialWronskianCoeff_id (L : ℕ) :
    monomialWronskianCoeff (fun k : Fin L ↦ (k : ℕ)) = 1 := by
  rw [monomialWronskianCoeff_def]
  have htri : (Matrix.of fun l k : Fin L ↦ (Nat.choose k.1 l.1 : ℤ)).IsUpperTriangular := by
    intro l k hkl
    have hlt : (k : ℕ) < (l : ℕ) := hkl
    rw [Matrix.of_apply, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
  rw [Matrix.det_of_isUpperTriangular htri]
  simp

/-- **Factorial-cleared Vandermonde product identity for `Polynomial.monomialWronskianCoeff`.**
Multiplying `monomialWronskianCoeff t` by `∏ l < L, l!` yields the integer Vandermonde product
`∏ j < k, (t k - t j)`. -/
theorem prod_factorial_mul_monomialWronskianCoeff {L : ℕ} (t : Fin L → ℕ) :
    (∏ l : Fin L, (l.1.factorial : ℤ)) * monomialWronskianCoeff t =
      ∏ j : Fin L, ∏ k ∈ Finset.Ioi j, ((t k : ℤ) - (t j : ℤ)) := by
  rw [monomialWronskianCoeff_def, ← Matrix.det_transpose]
  have htr : (Matrix.of (fun l k : Fin L ↦ (Nat.choose (t k) l.1 : ℤ)))ᵀ =
      Matrix.of fun k l : Fin L ↦ (Nat.choose (t k) l.1 : ℤ) := rfl
  rw [htr, ← Matrix.det_mul_row]
  have hmat : Matrix.of (fun k l : Fin L ↦
        (l.1.factorial : ℤ) * (Matrix.of fun k l : Fin L ↦ (Nat.choose (t k) l.1 : ℤ)) k l) =
      Matrix.of (fun k l : Fin L ↦ (descPochhammer ℤ l.1).eval (t k : ℤ)) := by
    ext k l
    simp only [Matrix.of_apply, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  rw [hmat, ← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde (fun k : Fin L ↦ (t k : ℤ))
      (fun l : Fin L ↦ descPochhammer ℤ l.1) (fun l ↦ descPochhammer_natDegree ℤ l.1)
      (fun l ↦ monic_descPochhammer ℤ l.1), Matrix.det_vandermonde]

/-- **Difference-product form of `Polynomial.monomialWronskianCoeff` over `ℤ`.** -/
theorem prod_sub_mul_monomialWronskianCoeff {L : ℕ} (t : Fin L → ℕ) :
    (∏ j : Fin L, ∏ k ∈ Finset.Ioi j, ((k.1 : ℤ) - (j.1 : ℤ))) * monomialWronskianCoeff t =
      ∏ j : Fin L, ∏ k ∈ Finset.Ioi j, ((t k : ℤ) - (t j : ℤ)) := by
  have hid := prod_factorial_mul_monomialWronskianCoeff (fun k : Fin L ↦ (k : ℕ))
  rw [monomialWronskianCoeff_id, mul_one] at hid
  rw [← hid, prod_factorial_mul_monomialWronskianCoeff]

/-- **Rational/characteristic-zero Vandermonde-quotient formula.** Over any field `K` of
characteristic zero (in particular `ℚ`), `monomialWronskianCoeff t` equals
`∏ j : Fin L, ∏ k ∈ Finset.Ioi j, ((t k : K) - (t j : K)) / ((k : K) - (j : K))`. -/
theorem monomialWronskianCoeff_cast_eq_prod {K : Type*} [Field K] [CharZero K] {L : ℕ}
    (t : Fin L → ℕ) :
    (monomialWronskianCoeff t : K) =
      ∏ j : Fin L, ∏ k ∈ Finset.Ioi j, ((t k : K) - (t j : K)) / ((k.1 : K) - (j.1 : K)) := by
  have hcast :
      (∏ j : Fin L, ∏ k ∈ Finset.Ioi j, ((k.1 : K) - (j.1 : K))) * (monomialWronskianCoeff t : K) =
        ∏ j : Fin L, ∏ k ∈ Finset.Ioi j, ((t k : K) - (t j : K)) := by
    exact_mod_cast prod_sub_mul_monomialWronskianCoeff t
  have hden_ne : (∏ j : Fin L, ∏ k ∈ Finset.Ioi j, ((k.1 : K) - (j.1 : K))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_
    have hlt : j < k := Finset.mem_Ioi.mp hk
    have hlt' : (j : ℕ) < (k : ℕ) := Fin.lt_def.mp hlt
    exact sub_ne_zero.mpr (by exact_mod_cast hlt'.ne')
  simp_rw [Finset.prod_div_distrib]
  exact eq_div_of_mul_eq hden_ne (by rw [mul_comm]; exact hcast)

/-- **Strict positivity for strictly increasing exponent tuples.** If `StrictMono t`, then
`0 < Polynomial.monomialWronskianCoeff t`. -/
theorem monomialWronskianCoeff_pos_of_strictMono {L : ℕ} {t : Fin L → ℕ} (ht : StrictMono t) :
    0 < monomialWronskianCoeff t := by
  have hfac : (0 : ℤ) < ∏ l : Fin L, (l.1.factorial : ℤ) :=
    Finset.prod_pos fun l _ ↦ by exact_mod_cast Nat.factorial_pos l.1
  have hprod : (0 : ℤ) < ∏ j : Fin L, ∏ k ∈ Finset.Ioi j, ((t k : ℤ) - (t j : ℤ)) :=
    Finset.prod_pos fun j _ ↦ Finset.prod_pos fun k hk ↦ by
      have hlt : t j < t k := ht (Finset.mem_Ioi.mp hk)
      omega
  rw [← prod_factorial_mul_monomialWronskianCoeff t] at hprod
  exact pos_of_mul_pos_right hprod hfac.le

/-- **Natural-number Vandermonde divisibility.** For any strictly increasing exponent tuple
`t : Fin L → ℕ`, `∏ j < k, (k - j)` divides `∏ j < k, (t k - t j)` in `ℕ`, with exact quotient
`(monomialWronskianCoeff t).toNat`. -/
theorem prod_sub_dvd_prod_sub_of_strictMono {L : ℕ} {t : Fin L → ℕ} (ht : StrictMono t) :
    (∏ j : Fin L, ∏ k ∈ Finset.Ioi j, (k.1 - j.1)) * (monomialWronskianCoeff t).toNat =
      ∏ j : Fin L, ∏ k ∈ Finset.Ioi j, (t k - t j) := by
  have hpos : 0 ≤ monomialWronskianCoeff t := (monomialWronskianCoeff_pos_of_strictMono ht).le
  zify
  rw [Int.toNat_of_nonneg hpos]
  have hl : (∏ j : Fin L, ∏ k ∈ Finset.Ioi j, ((k.1 - j.1 : ℕ) : ℤ)) =
      ∏ j : Fin L, ∏ k ∈ Finset.Ioi j, ((k.1 : ℤ) - (j.1 : ℤ)) :=
    Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun k hk ↦
      Nat.cast_sub (Finset.mem_Ioi.mp hk).le
  have hr : (∏ j : Fin L, ∏ k ∈ Finset.Ioi j, ((t k - t j : ℕ) : ℤ)) =
      ∏ j : Fin L, ∏ k ∈ Finset.Ioi j, ((t k : ℤ) - (t j : ℤ)) :=
    Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun k hk ↦
      Nat.cast_sub (ht (Finset.mem_Ioi.mp hk)).le
  rw [hl, hr]
  exact prod_sub_mul_monomialWronskianCoeff t

/-- For any strictly increasing `t : Fin L → ℕ`, the sum of exponents satisfies
`L * (L - 1) / 2 ≤ ∑ k : Fin L, t k` (guarding natural subtraction in the monomial Wronskian). -/
theorem choose_two_le_sum_of_strictMono {L : ℕ} {t : Fin L → ℕ} (ht : StrictMono t) :
    L * (L - 1) / 2 ≤ ∑ k : Fin L, t k := by
  have hle : ∀ (m : ℕ) (hm : m < L), m ≤ t ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have hm' : m < L := Nat.lt_of_succ_lt hm
      have hlt : t ⟨m, hm'⟩ < t ⟨m + 1, hm⟩ := ht (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
      have := ih hm'
      omega
  have hsum : ∑ k : Fin L, (k : ℕ) = L * (L - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) L, Finset.sum_range_id]
  rw [← hsum]
  exact Finset.sum_le_sum fun k _ ↦ hle k.1 k.isLt

/-- **Monomial Hasse-Wronskian formula.** Over every commutative ring `R` and for every exponent
tuple `t : Fin L → ℕ`,
`hasseWronskian (fun k ↦ X ^ t k) = C (monomialWronskianCoeff t : R) * X ^ (∑ k, t k - L*(L-1)/2)`.
-/
theorem hasseWronskian_monomial {R : Type*} [CommRing R] {L : ℕ} (t : Fin L → ℕ) :
    hasseWronskian (fun k : Fin L ↦ (X : R[X]) ^ t k) =
      C (monomialWronskianCoeff t : R) * X ^ (∑ k : Fin L, t k - L * (L - 1) / 2) := by
  rw [hasseWronskian_def, Matrix.det_apply]
  have hentry (l k : Fin L) :
      hasseDeriv l.1 ((X : R[X]) ^ t k) =
        C (Nat.choose (t k) l.1 : R) * X ^ (t k - l.1) := by
    rw [← monomial_one_right_eq_X_pow, hasseDeriv_monomial, mul_one, C_mul_X_pow_eq_monomial]
  have hterm (σ : Equiv.Perm (Fin L)) :
      ∏ k : Fin L, hasseDeriv (σ k).1 ((X : R[X]) ^ t k) =
        C (∏ k : Fin L, (Nat.choose (t k) (σ k).1 : R)) *
          X ^ (∑ k : Fin L, t k - L * (L - 1) / 2) := by
    by_cases hle : ∀ k : Fin L, (σ k).1 ≤ t k
    · have hsum_sub : ∑ k : Fin L, (t k - (σ k).1) = ∑ k : Fin L, t k - L * (L - 1) / 2 := by
        have hσ : ∑ k : Fin L, (σ k).1 = L * (L - 1) / 2 := by
          rw [Equiv.sum_comp σ (fun l : Fin L ↦ (l : ℕ)),
            Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) L, Finset.sum_range_id]
        have hadd : (∑ k : Fin L, (t k - (σ k).1)) + ∑ k : Fin L, (σ k).1 = ∑ k : Fin L, t k := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ Nat.sub_add_cancel (hle k)
        omega
      simp_rw [hentry, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, hsum_sub]
    · push Not at hle
      obtain ⟨k₀, hk₀⟩ := hle
      have h0 : (Nat.choose (t k₀) (σ k₀).1 : R) = 0 := by
        rw [Nat.choose_eq_zero_of_lt hk₀, Nat.cast_zero]
      have hlhs : ∏ k : Fin L, hasseDeriv (σ k).1 ((X : R[X]) ^ t k) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k₀) (by rw [hentry, h0, map_zero, zero_mul])
      have hrhs : ∏ k : Fin L, (Nat.choose (t k) (σ k).1 : R) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k₀) h0
      rw [hlhs, hrhs, map_zero, zero_mul]
  simp_rw [Matrix.of_apply, hterm, Units.smul_def, zsmul_eq_mul, ← mul_assoc, ← Finset.sum_mul]
  congr 1
  have hcast_det :
      (monomialWronskianCoeff t : R) =
        (Matrix.of fun l k : Fin L ↦ (Nat.choose (t k) l.1 : R)).det := by
    change Int.castRingHom R (monomialWronskianCoeff t) = _
    rw [monomialWronskianCoeff_def, RingHom.map_det]
    congr 1
    ext l k
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply,
      eq_intCast, Int.cast_natCast]
  rw [hcast_det, Matrix.det_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul, map_mul, map_intCast]
  simp_rw [Matrix.of_apply]

/-- Index reversal `k ↦ N - 1 - t (Fin.rev k)` preserves strict monotonicity when `∀ k, t k < N`. -/
theorem strictMono_rev_sub {L N : ℕ} {t : Fin L → ℕ} (ht : StrictMono t)
    (hN : ∀ k : Fin L, t k < N) :
    StrictMono (fun k : Fin L ↦ N - 1 - t (Fin.rev k)) := by
  intro a b hab
  have hrev : Fin.rev b < Fin.rev a := Fin.rev_lt_rev.mpr hab
  have hlt : t (Fin.rev b) < t (Fin.rev a) := ht hrev
  have hbd : t (Fin.rev a) < N := hN (Fin.rev a)
  dsimp only
  omega

/-- **Index-reversal symmetry of `Polynomial.monomialWronskianCoeff`.** Whenever `∀ k, t k < N`,
reversing and complementing the exponents via `k ↦ N - 1 - t (Fin.rev k)` leaves
`monomialWronskianCoeff` unchanged. -/
theorem monomialWronskianCoeff_rev_sub {L N : ℕ} {t : Fin L → ℕ} (hN : ∀ k : Fin L, t k < N) :
    monomialWronskianCoeff (fun k : Fin L ↦ N - 1 - t (Fin.rev k)) = monomialWronskianCoeff t := by
  have hfac_ne : (∏ l : Fin L, (l.1.factorial : ℤ)) ≠ 0 :=
    (Finset.prod_pos fun l _ ↦ by exact_mod_cast Nat.factorial_pos l.1).ne'
  apply mul_left_cancel₀ hfac_ne
  rw [prod_factorial_mul_monomialWronskianCoeff, prod_factorial_mul_monomialWronskianCoeff]
  have hcast (k : Fin L) :
      ((N - 1 - t (Fin.rev k) : ℕ) : ℤ) = (N : ℤ) - 1 - (t (Fin.rev k) : ℤ) := by
    have hk : t (Fin.rev k) < N := hN (Fin.rev k)
    omega
  have hpair (f : Fin L → ℤ) :
      (∏ j : Fin L, ∏ k ∈ Finset.Ioi j, (f k - f j)) =
        ∏ p ∈ Finset.univ.filter (fun p : Fin L × Fin L ↦ p.1 < p.2), (f p.2 - f p.1) := by
    rw [Finset.prod_sigma']
    refine Finset.prod_nbij (fun s ↦ (s.1, s.2)) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hs
      simp [hs]
    · intro s₁ _ s₂ _ h
      cases s₁; cases s₂
      cases h
      rfl
    · intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      exact ⟨⟨p.1, p.2⟩, by simp [hlt], rfl⟩
    · intro s _
      rfl
  rw [hpair, hpair]
  refine Finset.prod_nbij (fun p : Fin L × Fin L ↦ (Fin.rev p.2, Fin.rev p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    simp [Fin.rev_lt_rev.mpr hlt]
  · intro p₁ _ p₂ _ h
    have h1 : Fin.rev p₁.2 = Fin.rev p₂.2 := congrArg Prod.fst h
    have h2 : Fin.rev p₁.1 = Fin.rev p₂.1 := congrArg Prod.snd h
    exact Prod.ext (Fin.rev_injective h2) (Fin.rev_injective h1)
  · intro q hq
    have hlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
    refine ⟨(Fin.rev q.2, Fin.rev q.1), ?_, by simp⟩
    simp [Fin.rev_lt_rev.mpr hlt]
  · intro p _
    rw [hcast p.2, hcast p.1]
    ring

end MonomialWronskian

/-! ### 3. Hasse Derivatives of Shifted Powers and Complete Monic Families -/

section CompleteMonic

/-- Exact Hasse derivative of a shifted monomial `(X - C a) ^ n` over any commutative ring `R`. -/
theorem hasseDeriv_X_sub_C_pow {R : Type*} [CommRing R] (a : R) (n l : ℕ) :
    hasseDeriv l ((X - C a) ^ n) = C (Nat.choose n l : R) * (X - C a) ^ (n - l) := by
  induction n generalizing l with
  | zero =>
    cases l with
    | zero => simp
    | succ l => simp [hasseDeriv_apply_one (l + 1) (Nat.succ_pos l)]
  | succ n ih =>
    rw [pow_succ', hasseDeriv_mul]
    have hlin0 : hasseDeriv 0 (X - C a) = X - C a := hasseDeriv_zero' _
    have hlin1 : hasseDeriv 1 (X - C a) = 1 := by
      rw [hasseDeriv_one', derivative_sub, derivative_X, derivative_C, sub_zero]
    have hlin2 : ∀ k ≥ 2, hasseDeriv k (X - C a) = 0 := fun k hk ↦
      hasseDeriv_eq_zero_of_lt_natDegree _ _
        (lt_of_le_of_lt (natDegree_X_sub_C_le a) (by omega))
    cases l with
    | zero =>
      simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hlin0, ih 0,
        Nat.choose_zero_right, Nat.cast_one, map_one, one_mul, Nat.sub_zero, pow_succ']
    | succ l =>
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
      simp only [hlin0, Nat.sub_zero, ih (l + 1)]
      rw [Finset.sum_range_succ']
      have hrest :
          ∑ k ∈ Finset.range l,
            hasseDeriv (k + 1 + 1) (X - C a) * hasseDeriv (l + 1 - (k + 1 + 1)) ((X - C a) ^ n) =
            0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [hlin2 (k + 1 + 1) (by omega), zero_mul]
      rw [hrest, zero_add, Nat.add_sub_cancel, hlin1, one_mul, ih l]
      by_cases hln : l + 1 ≤ n
      · have hpow : (X - C a) * (X - C a) ^ (n - (l + 1)) = (X - C a) ^ (n - l) := by
          rw [← pow_succ', show n - (l + 1) + 1 = n - l by omega]
        rw [Nat.add_sub_add_right, Nat.choose_succ_succ n l, Nat.cast_add, map_add]
        calc C (Nat.choose n l : R) * (X - C a) ^ (n - l) +
              (X - C a) * (C (Nat.choose n (l + 1) : R) * (X - C a) ^ (n - (l + 1)))
            = C (Nat.choose n l : R) * (X - C a) ^ (n - l) +
                C (Nat.choose n (l + 1) : R) * ((X - C a) * (X - C a) ^ (n - (l + 1))) := by ring
          _ = (C (Nat.choose n l : R) + C (Nat.choose n (l + 1) : R)) * (X - C a) ^ (n - l) := by
              rw [hpow]; ring
      · have hzero1 : Nat.choose n (l + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hzero1, Nat.cast_zero, map_zero, zero_mul, mul_zero, add_zero]
        by_cases heq : n = l
        · subst heq
          simp
        · have hlt : n < l := by omega
          rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (Nat.succ_lt_succ hlt)]
          simp

/-- Evaluating the `l`-th Hasse derivative of `(X - C a) ^ n` at `a` gives the Kronecker delta
`if l = n then 1 else 0`. -/
theorem eval_hasseDeriv_X_sub_C_pow_self {R : Type*} [CommRing R] (a : R) (n l : ℕ) :
    (hasseDeriv l ((X - C a) ^ n)).eval a = if l = n then 1 else 0 := by
  rw [hasseDeriv_X_sub_C_pow, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_C, sub_self]
  rcases lt_trichotomy l n with hlt | rfl | hgt
  · have hpos : n - l ≠ 0 := by omega
    rw [zero_pow hpos, mul_zero, ite_eq_right hlt.ne]
  · simp
  · rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_mul, ite_eq_right hgt.ne']

/-- A polynomial family `p : Fin N → R[X]` is a *complete monic family* if each `p n` is monic
of exact `natDegree` equal to `n`. -/
def IsCompleteMonicFamily {R : Type*} [Semiring R] {N : ℕ} (p : Fin N → R[X]) : Prop :=
  ∀ n : Fin N, (p n).Monic ∧ (p n).natDegree = n.1

/-- Definitional unfolding of `Polynomial.IsCompleteMonicFamily`. -/
theorem isCompleteMonicFamily_def {R : Type*} [Semiring R] {N : ℕ} (p : Fin N → R[X]) :
    IsCompleteMonicFamily p = ∀ n : Fin N, (p n).Monic ∧ (p n).natDegree = n.1 := by
  rw [IsCompleteMonicFamily]

/-- Characterization of `Polynomial.IsCompleteMonicFamily`. -/
@[simp, grind =]
theorem isCompleteMonicFamily_iff {R : Type*} [Semiring R] {N : ℕ} (p : Fin N → R[X]) :
    IsCompleteMonicFamily p ↔ ∀ n : Fin N, (p n).Monic ∧ (p n).natDegree = n.1 := by
  rw [isCompleteMonicFamily_def]

/-- Over any nontrivial semiring `R`, the standard monomial basis `n ↦ X ^ n` is a complete monic
family. -/
theorem isCompleteMonicFamily_X_pow {R : Type*} [Semiring R] [Nontrivial R] (N : ℕ) :
    IsCompleteMonicFamily (fun n : Fin N ↦ (X : R[X]) ^ n.1) :=
  fun n ↦ ⟨monic_X_pow n.1, natDegree_X_pow n.1⟩

end CompleteMonic

end Polynomial

/-! ### 4. Hasse Confluent Vandermonde Matrices and Exact Determinant Formulas -/

namespace Matrix

section HasseConfluentDef

variable {R : Type*} [Semiring R]

/-- The `(M * L) × (M * L)` Hasse confluent Vandermonde matrix associated to a polynomial family
`p : Fin (M * L) → R[X]` and nodes `x : Fin M → R`: its `(n, q)` entry, where
`q = finProdFinEquiv (m, l)` (`m : Fin M`, `l : Fin L`), is
`(Polynomial.hasseDeriv l.1 (p n)).eval (x m)`. -/
noncomputable def hasseConfluentVandermonde {L M : ℕ} (p : Fin (M * L) → R[X]) (x : Fin M → R) :
    Matrix (Fin (M * L)) (Fin (M * L)) R :=
  Matrix.of fun n q ↦
    let ml : Fin M × Fin L := finProdFinEquiv.symm q
    (Polynomial.hasseDeriv ml.2.1 (p n)).eval (x ml.1)

/-- Definitional unfolding of `Matrix.hasseConfluentVandermonde`. -/
theorem hasseConfluentVandermonde_def {L M : ℕ} (p : Fin (M * L) → R[X]) (x : Fin M → R) :
    hasseConfluentVandermonde p x =
      Matrix.of fun n q ↦
        let ml : Fin M × Fin L := finProdFinEquiv.symm q
        (Polynomial.hasseDeriv ml.2.1 (p n)).eval (x ml.1) := by
  rw [hasseConfluentVandermonde]

/-- Entry evaluation of `Matrix.hasseConfluentVandermonde`. -/
@[simp, grind =]
theorem hasseConfluentVandermonde_apply {L M : ℕ} (p : Fin (M * L) → R[X]) (x : Fin M → R)
    (n q : Fin (M * L)) :
    hasseConfluentVandermonde p x n q =
      (Polynomial.hasseDeriv (finProdFinEquiv.symm q).2.1 (p n)).eval
        (x (finProdFinEquiv.symm q).1) := by
  rw [hasseConfluentVandermonde_def]
  rfl

/-- Entry of `Matrix.hasseConfluentVandermonde` at column `finProdFinEquiv (m, l)`. -/
@[grind =]
theorem hasseConfluentVandermonde_finProdFinEquiv {L M : ℕ} (p : Fin (M * L) → R[X])
    (x : Fin M → R) (n : Fin (M * L)) (m : Fin M) (l : Fin L) :
    hasseConfluentVandermonde p x n (finProdFinEquiv (m, l)) =
      (Polynomial.hasseDeriv l.1 (p n)).eval (x m) := by
  simp [hasseConfluentVandermonde_apply]

end HasseConfluentDef

section HasseConfluentDet

variable {R : Type*} [CommRing R]

private theorem poly_eq_sum_fin_of_natDegree_le {N : ℕ} {P : R[X]} {n : Fin N}
    (hdeg : P.natDegree ≤ n.1) :
    P = ∑ k : Fin N, Polynomial.C (P.coeff k.1) * Polynomial.X ^ k.1 := by
  by_cases hP : P = 0
  · subst hP; simp
  · rw [Fin.sum_univ_eq_sum_range (fun k ↦ Polynomial.C (P.coeff k) * Polynomial.X ^ k) N]
    simpa only [Polynomial.C_mul_X_pow_eq_monomial] using
      Polynomial.as_sum_range' P N (lt_of_le_of_lt hdeg n.isLt)

/-- Factoring `Matrix.hasseConfluentVandermonde p x` through the lower-triangular coefficient matrix
`Matrix.of fun n k ↦ (p n).coeff k.1` whenever `∀ n, (p n).natDegree ≤ n`. -/
theorem hasseConfluentVandermonde_eq_coeff_mul_X_pow {L M : ℕ} {p : Fin (M * L) → R[X]}
    (hdeg : ∀ n : Fin (M * L), (p n).natDegree ≤ n.1) (x : Fin M → R) :
    hasseConfluentVandermonde p x =
      (Matrix.of fun n k : Fin (M * L) ↦ (p n).coeff k.1) *
        hasseConfluentVandermonde (fun k : Fin (M * L) ↦ (Polynomial.X : R[X]) ^ k.1) x := by
  ext n q
  rw [hasseConfluentVandermonde_apply, Matrix.mul_apply]
  conv_lhs => rw [poly_eq_sum_fin_of_natDegree_le (hdeg n)]
  rw [map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.of_apply, hasseConfluentVandermonde_apply, ← Polynomial.smul_eq_C_mul, map_smul,
    Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C]

/-- **Degree-bounded polynomial family determinant scaling.** If `∀ n, (p n).natDegree ≤ n`, then
`(hasseConfluentVandermonde p x).det` equals `∏ n, (p n).coeff n` times the determinant for the
standard monomial family `k ↦ X ^ k`. -/
theorem det_hasseConfluentVandermonde_of_natDegree_le {L M : ℕ} {p : Fin (M * L) → R[X]}
    (hdeg : ∀ n : Fin (M * L), (p n).natDegree ≤ n.1) (x : Fin M → R) :
    (hasseConfluentVandermonde p x).det =
      (∏ n : Fin (M * L), (p n).coeff n.1) *
        (hasseConfluentVandermonde (fun k : Fin (M * L) ↦ (Polynomial.X : R[X]) ^ k.1) x).det := by
  rw [hasseConfluentVandermonde_eq_coeff_mul_X_pow hdeg x, det_mul]
  let C : Matrix (Fin (M * L)) (Fin (M * L)) R := Matrix.of fun n k ↦ (p n).coeff k.1
  have htri : C.IsLowerTriangular := by
    intro n k hnk
    have hlt : n.1 < k.1 := hnk
    change (p n).coeff k.1 = 0
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg n) hlt)
  change C.det * _ = _
  rw [det_of_isLowerTriangular C htri]
  rfl

/-- **Basis invariance for complete monic families.** Any two complete monic polynomial families
`p, q : Fin (M * L) → R[X]` produce the exact same Hasse confluent Vandermonde determinant. -/
theorem det_hasseConfluentVandermonde_eq_of_isCompleteMonicFamily {L M : ℕ}
    {p q : Fin (M * L) → R[X]} (hp : Polynomial.IsCompleteMonicFamily p)
    (hq : Polynomial.IsCompleteMonicFamily q) (x : Fin M → R) :
    (hasseConfluentVandermonde p x).det = (hasseConfluentVandermonde q x).det := by
  have hcoeff (f : Fin (M * L) → R[X]) (hf : Polynomial.IsCompleteMonicFamily f) :
      ∏ n : Fin (M * L), (f n).coeff n.1 = 1 := by
    refine Finset.prod_eq_one fun n _ ↦ ?_
    obtain ⟨hmon, hdeg⟩ := hf n
    rw [← hdeg]
    exact hmon.leadingCoeff
  rw [det_hasseConfluentVandermonde_of_natDegree_le (fun n ↦ (hp n).2.le) x,
    det_hasseConfluentVandermonde_of_natDegree_le (fun n ↦ (hq n).2.le) x,
    hcoeff p hp, hcoeff q hq]

private theorem det_hasseConfluentVandermonde_X_pow {L M : ℕ} (x : Fin M → R) :
    (hasseConfluentVandermonde (fun n : Fin (M * L) ↦ (Polynomial.X : R[X]) ^ n.1) x).det =
      ∏ j : Fin M, ∏ k ∈ Finset.Ioi j, (x k - x j) ^ (L ^ 2) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  induction M with
  | zero =>
    have : IsEmpty (Fin (0 * L)) := by rw [Nat.zero_mul]; infer_instance
    rw [Matrix.det_isEmpty]
    simp
  | succ M ih =>
    have hsplit : L + M * L = (M + 1) * L := by ring
    let e : Fin L ⊕ Fin (M * L) ≃ Fin ((M + 1) * L) := finSumFinEquiv.trans (finCongr hsplit)
    let x₀ : R := x 0
    let q : Fin ((M + 1) * L) → R[X] := fun n ↦
      match e.symm n with
      | .inl a => (Polynomial.X - Polynomial.C x₀) ^ a.1
      | .inr r => (Polynomial.X - Polynomial.C x₀) ^ L * (Polynomial.X : R[X]) ^ r.1
    have hq_monic : Polynomial.IsCompleteMonicFamily q := by
      intro n
      rcases h : e.symm n with a | r
      · have hn_val : (n : ℕ) = (a : ℕ) := by
          have := congrArg Fin.val (Equiv.apply_symm_apply e n)
          rw [h] at this
          simpa [e] using this.symm
        simp only [q, h, hn_val]
        refine ⟨(Polynomial.monic_X_sub_C x₀).pow a.1, ?_⟩
        rw [(Polynomial.monic_X_sub_C x₀).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      · have hn_val : (n : ℕ) = L + (r : ℕ) := by
          have := congrArg Fin.val (Equiv.apply_symm_apply e n)
          rw [h] at this
          simpa [e] using this.symm
        simp only [q, h, hn_val]
        have hm1 : ((Polynomial.X - Polynomial.C x₀) ^ L).Monic :=
          (Polynomial.monic_X_sub_C x₀).pow L
        have hm2 : ((Polynomial.X : R[X]) ^ r.1).Monic := Polynomial.monic_X_pow r.1
        refine ⟨hm1.mul hm2, ?_⟩
        rw [hm1.natDegree_mul hm2, (Polynomial.monic_X_sub_C x₀).natDegree_pow,
          Polynomial.natDegree_X_sub_C, mul_one, Polynomial.natDegree_X_pow]
    rw [det_hasseConfluentVandermonde_eq_of_isCompleteMonicFamily
      (Polynomial.isCompleteMonicFamily_X_pow ((M + 1) * L)) hq_monic x]
    let A : Matrix (Fin ((M + 1) * L)) (Fin ((M + 1) * L)) R := hasseConfluentVandermonde q x
    let B : Matrix (Fin (M * L)) (Fin (M * L)) R :=
      hasseConfluentVandermonde (fun r : Fin (M * L) ↦ (Polynomial.X : R[X]) ^ r.1) (Fin.tail x)
    let T : Matrix (Fin (M * L)) (Fin (M * L)) R :=
      Matrix.of fun p₁ p₂ ↦
        let ml₁ := finProdFinEquiv.symm p₁
        let ml₂ := finProdFinEquiv.symm p₂
        if ml₁.1 = ml₂.1 ∧ ml₁.2 ≤ ml₂.2 then
          (Polynomial.hasseDeriv (ml₂.2.1 - ml₁.2.1)
            ((Polynomial.X - Polynomial.C x₀) ^ L)).eval (x ml₂.1.succ)
        else 0
    have hval_fp (k : ℕ) (m : Fin k) (l : Fin L) :
        ((finProdFinEquiv (m, l) : Fin (k * L)) : ℕ) = l.1 + L * m.1 := by
      simp [finProdFinEquiv]
    have hval_symm (p : Fin (M * L)) :
        (p : ℕ) = (finProdFinEquiv.symm p).2.1 + L * (finProdFinEquiv.symm p).1.1 := by
      have h := congrArg Fin.val (finProdFinEquiv.apply_symm_apply p)
      rw [hval_fp] at h
      exact h.symm
    have he_inl (l : Fin L) : e (.inl l) = finProdFinEquiv (0, l) := by
      apply Fin.ext
      rw [hval_fp]
      simp [e]
    have he_inr (p : Fin (M * L)) :
        e (.inr p) =
          finProdFinEquiv ((finProdFinEquiv.symm p).1.succ, (finProdFinEquiv.symm p).2) := by
      apply Fin.ext
      rw [hval_fp]
      have hp_val := hval_symm p
      simp only [e, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
        Fin.val_natAdd, Fin.val_succ, hp_val]
      ring
    have hA_blocks : A.submatrix e e =
        fromBlocks 1 (A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)) 0 (B * T) := by
      ext u v
      rcases u with a | r <;> rcases v with l | p
      · have hqa : q (e (.inl a)) = (Polynomial.X - Polynomial.C x₀) ^ a.1 := by
          simp [q]
        simp only [A, submatrix_apply, fromBlocks_apply₁₁, Matrix.one_apply]
        rw [he_inl l, hasseConfluentVandermonde_finProdFinEquiv, hqa]
        change (Polynomial.hasseDeriv l.1 ((Polynomial.X - Polynomial.C x₀) ^ a.1)).eval x₀ = _
        rw [Polynomial.eval_hasseDeriv_X_sub_C_pow_self]
        by_cases hal : a = l
        · subst hal; simp
        · simp [hal, Fin.val_ne_of_ne (Ne.symm hal)]
      · rfl
      · have hqr : q (e (.inr r)) =
            (Polynomial.X - Polynomial.C x₀) ^ L * (Polynomial.X : R[X]) ^ r.1 := by
          simp [q]
        simp only [A, submatrix_apply, fromBlocks_apply₂₁, Matrix.zero_apply]
        rw [he_inl l, hasseConfluentVandermonde_finProdFinEquiv, hqr,
          Polynomial.hasseDeriv_mul, Polynomial.eval_finsetSum]
        refine Finset.sum_eq_zero fun ab hab ↦ ?_
        have hab_lt : ab.1 < L := lt_of_le_of_lt
          (Nat.le_of_add_right_le (Finset.mem_antidiagonal.mp hab).le) l.isLt
        rw [Polynomial.eval_mul]
        change (Polynomial.hasseDeriv ab.1 ((Polynomial.X - Polynomial.C x₀) ^ L)).eval x₀ * _ = 0
        rw [Polynomial.eval_hasseDeriv_X_sub_C_pow_self, ite_eq_right hab_lt.ne, zero_mul]
      · have hqr : q (e (.inr r)) =
            (Polynomial.X - Polynomial.C x₀) ^ L * (Polynomial.X : R[X]) ^ r.1 := by
          simp [q]
        simp only [A, submatrix_apply, fromBlocks_apply₂₂]
        rw [he_inr p, hasseConfluentVandermonde_finProdFinEquiv, hqr]
        set ml := finProdFinEquiv.symm p with hml
        rw [Polynomial.hasseDeriv_mul, Polynomial.eval_finsetSum]
        have hanti := Polynomial.sum_antidiagonal_eq_sum_fin_le (M := R) ml.2
          (fun a b ↦ ((Polynomial.hasseDeriv a ((Polynomial.X - Polynomial.C x₀) ^ L)) *
            (Polynomial.hasseDeriv b ((Polynomial.X : R[X]) ^ r.1))).eval (x ml.1.succ))
        rw [hanti, Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single ml.1]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [B, T, Matrix.of_apply, Equiv.symm_apply_apply, ← hml,
            hasseConfluentVandermonde_finProdFinEquiv, Fin.tail, true_and]
          split_ifs with hle
          · rw [Polynomial.eval_mul, mul_comm]
          · rw [mul_zero]
        · intro m' _ hm'
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp only [T, Matrix.of_apply, Equiv.symm_apply_apply, ← hml, hm', false_and, ↓reduceIte,
            mul_zero]
        · simp
    have hT_tri : T.IsUpperTriangular := by
      intro p₁ p₂ hlt
      have hlt_val : (p₂ : ℕ) < (p₁ : ℕ) := hlt
      have h1 := hval_symm p₁
      have h2 := hval_symm p₂
      simp only [T, Matrix.of_apply]
      have hnot : ¬ ((finProdFinEquiv.symm p₁).1 = (finProdFinEquiv.symm p₂).1 ∧
          (finProdFinEquiv.symm p₁).2 ≤ (finProdFinEquiv.symm p₂).2) := by
        rintro ⟨heq, hle⟩
        have hle' : (finProdFinEquiv.symm p₁).2.1 ≤ (finProdFinEquiv.symm p₂).2.1 := hle
        rw [heq] at h1
        omega
      exact ite_eq_right hnot
    have hT_det : T.det = ∏ m : Fin M, (x m.succ - x₀) ^ (L ^ 2) := by
      rw [det_of_isUpperTriangular hT_tri, ← Equiv.prod_comp finProdFinEquiv,
        Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      have hdiag (l : Fin L) : T (finProdFinEquiv (m, l)) (finProdFinEquiv (m, l)) =
          (x m.succ - x₀) ^ L := by
        simp only [T, Matrix.of_apply, Equiv.symm_apply_apply, le_refl, and_self, ↓reduceIte,
          Nat.sub_self, Polynomial.hasseDeriv_zero', Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C]
      simp_rw [hdiag, Finset.prod_const, Finset.card_fin, ← pow_mul, sq]
    have hA_det : A.det = B.det * T.det := by
      rw [← det_submatrix_equiv_self e A, hA_blocks, det_fromBlocks_zero₂₁, det_one, one_mul,
        det_mul]
    rw [show (hasseConfluentVandermonde q x).det = A.det from rfl, hA_det, hT_det, ih (Fin.tail x),
      mul_comm, Fin.prod_univ_succ]
    congr 1
    · rw [Fin.Ioi_zero_eq_map, Finset.prod_map]
      rfl
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Fin.prod_Ioi_succ]
      rfl

/-- **Hasse confluent Vandermonde determinant formula.** Over every commutative ring `R`, for any
complete monic polynomial family `p : Fin (M * L) → R[X]` and any node vector `x : Fin M → R`,
`(hasseConfluentVandermonde p x).det = ∏ j : Fin M, ∏ k ∈ Finset.Ioi j, (x k - x j) ^ (L ^ 2)`. -/
theorem det_hasseConfluentVandermonde {L M : ℕ} {p : Fin (M * L) → R[X]}
    (hp : Polynomial.IsCompleteMonicFamily p) (x : Fin M → R) :
    (hasseConfluentVandermonde p x).det =
      ∏ j : Fin M, ∏ k ∈ Finset.Ioi j, (x k - x j) ^ (L ^ 2) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  rw [det_hasseConfluentVandermonde_eq_of_isCompleteMonicFamily hp
    (Polynomial.isCompleteMonicFamily_X_pow (M * L)) x]
  exact det_hasseConfluentVandermonde_X_pow x

/-- **Closed-form determinant of `PaperLib.NumericalAnalysis.confluentVandermonde`.** Over every
commutative ring `R`, for any jet order `L : ℕ` and node vector `x : Fin M → R`,
`(PaperLib.NumericalAnalysis.confluentVandermonde L x).det =`
`(∏ l : Fin L, (l.1.factorial : R)) ^ M * ∏ j < k, (x k - x j) ^ L²`. -/
theorem _root_.PaperLib.NumericalAnalysis.det_confluentVandermonde {M : ℕ} (L : ℕ)
    (x : Fin M → R) :
    (PaperLib.NumericalAnalysis.confluentVandermonde L x).det =
      (∏ l : Fin L, (l.1.factorial : R)) ^ M *
        ∏ j : Fin M, ∏ k ∈ Finset.Ioi j, (x k - x j) ^ (L ^ 2) := by
  have hmat :
      PaperLib.NumericalAnalysis.confluentVandermonde L x =
        Matrix.of fun n q : Fin (M * L) ↦
          (((finProdFinEquiv.symm q).2.1.factorial : R) *
            hasseConfluentVandermonde
              (fun k : Fin (M * L) ↦ (Polynomial.X : R[X]) ^ k.1) x n q) := by
    ext n q
    rw [Matrix.of_apply, PaperLib.NumericalAnalysis.confluentVandermonde_apply,
      jetVandermonde_apply, hasseConfluentVandermonde_apply, Polynomial.iterDeriv_def]
    have hfac := congrFun (Polynomial.factorial_smul_hasseDeriv (R := R)
      (finProdFinEquiv.symm q).2.1) ((Polynomial.X : R[X]) ^ n.1)
    rw [← hfac, LinearMap.smul_apply, nsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_natCast]
  rw [hmat, det_mul_row, det_hasseConfluentVandermonde_X_pow]
  congr 1
  rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
  simp only [Equiv.symm_apply_apply, Finset.prod_const, Finset.card_fin]

end HasseConfluentDet

end Matrix

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

namespace Polynomial

/-- Concrete evaluation of `Polynomial.monomialWronskianCoeff` at `t = ![1, 3, 5]`, yielding `8`. -/
theorem monomialWronskianCoeff_witness_one_three_five :
    monomialWronskianCoeff (![1, 3, 5] : Fin 3 → ℕ) = 8 := by
  have h := prod_factorial_mul_monomialWronskianCoeff (![1, 3, 5] : Fin 3 → ℕ)
  have hl : (∏ l : Fin 3, (l.1.factorial : ℤ)) = 2 := by decide
  have hr : (∏ j : Fin 3, ∏ k ∈ Finset.Ioi j, (((![1, 3, 5] : Fin 3 → ℕ) k : ℤ) -
      ((![1, 3, 5] : Fin 3 → ℕ) j : ℤ))) = 16 := by decide
  rw [hl, hr] at h
  omega

/-- Concrete monomial Hasse-Wronskian witness at `t = ![1, 3, 5]` over `ℤ`:
`hasseWronskian ![X, X ^ 3, X ^ 5] = C 8 * X ^ 6`. -/
theorem hasseWronskian_monomial_witness_one_three_five :
    hasseWronskian (fun k : Fin 3 ↦ (X : ℤ[X]) ^ (![1, 3, 5] : Fin 3 → ℕ) k) =
      C 8 * X ^ 6 := by
  rw [hasseWronskian_monomial, monomialWronskianCoeff_witness_one_three_five]
  have hexp : (∑ k : Fin 3, (![1, 3, 5] : Fin 3 → ℕ) k) - 3 * (3 - 1) / 2 = 6 := by decide
  rw [hexp, Int.cast_ofNat]

end Polynomial

namespace Matrix

/-- Concrete `L = 2, M = 2` Hasse confluent Vandermonde witness at `x = ![1, 3]` over `ℤ`:
the determinant equals `(3 - 1) ^ 4 = 16`. -/
theorem det_hasseConfluentVandermonde_witness_two_two :
    (hasseConfluentVandermonde (L := 2) (M := 2)
      (fun n : Fin (2 * 2) ↦ (Polynomial.X : ℤ[X]) ^ n.1) ![1, 3]).det = 16 := by
  rw [det_hasseConfluentVandermonde (Polynomial.isCompleteMonicFamily_X_pow (2 * 2))]
  decide

/-- Concrete `L = 3, M = 2` classical confluent Vandermonde witness at `x = ![0, 2]` over `ℤ`:
the determinant equals `(0! * 1! * 2!) ^ 2 * (2 - 0) ^ 9 = 4 * 512 = 2048`. -/
theorem det_confluentVandermonde_witness_three_two :
    (PaperLib.NumericalAnalysis.confluentVandermonde (n := 2) 3 (![0, 2] : Fin 2 → ℤ)).det =
      2048 := by
  rw [PaperLib.NumericalAnalysis.det_confluentVandermonde]
  decide

/-- **Monicity sharpness witness**: replacing a complete monic family by a non-monic family
`p n = C (c n) * X ^ n` (`c = ![1, 2, 3, 1]`) scales the `L = 2, M = 2` Hasse confluent
Vandermonde determinant by `∏ n, c n = 6`, giving `96 ≠ 16`. -/
theorem det_hasseConfluentVandermonde_nonmonic_sharpness :
    let c : Fin (2 * 2) → ℤ := ![1, 2, 3, 1]
    let p : Fin (2 * 2) → ℤ[X] := fun n ↦ Polynomial.C (c n) * Polynomial.X ^ n.1
    (hasseConfluentVandermonde (L := 2) (M := 2) p ![1, 3]).det = 96 ∧
      (hasseConfluentVandermonde (L := 2) (M := 2) p ![1, 3]).det ≠
        ∏ j : Fin 2, ∏ k ∈ Finset.Ioi j, ((![1, 3] : Fin 2 → ℤ) k - (![1, 3] : Fin 2 → ℤ) j) ^
          (2 ^ 2) := by
  intro c p
  have hdeg : ∀ n : Fin (2 * 2), (p n).natDegree ≤ n.1 := fun n ↦
    Polynomial.natDegree_C_mul_X_pow_le (c n) n.1
  have hdet : (hasseConfluentVandermonde (L := 2) (M := 2) p ![1, 3]).det = 96 := by
    rw [det_hasseConfluentVandermonde_of_natDegree_le hdeg,
      det_hasseConfluentVandermonde_witness_two_two]
    have hprod : (∏ n : Fin (2 * 2), (p n).coeff n.1) = 6 := by
      have hc : ∀ n : Fin (2 * 2), (p n).coeff n.1 = c n := fun n ↦ by
        simp [p]
      simp_rw [hc]
      decide
    rw [hprod]
    norm_num
  have hmonic_val :
      (∏ j : Fin 2, ∏ k ∈ Finset.Ioi j,
        ((![1, 3] : Fin 2 → ℤ) k - (![1, 3] : Fin 2 → ℤ) j) ^ (2 ^ 2)) = 16 := by
    decide
  rw [hdet, hmonic_val]
  exact ⟨rfl, by norm_num⟩

end Matrix

end Witnesses
