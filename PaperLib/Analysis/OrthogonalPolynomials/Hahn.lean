module

public import PaperLib.Analysis.SpecialFunctions.Racah

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer

/-!
# Discrete Hahn Orthogonal Polynomials

Algebraic and discrete orthogonal polynomial theory of the discrete Hahn polynomials
`Polynomial.hahnPoly ξ η N n` in `K[X]` over a field `K` (and characteristic-zero fields for
factorial, Rodrigues, orthogonality, and Christoffel theory):
$$H_n(X; \xi, \eta, N) = \sum_{k=0}^{n} \frac{(-n)_k (n + \xi + \eta + 1)_k}
  {k!\, (-N)_k (\xi + 1)_k}\, (-X)_k,$$
built on `Hypergeometric.terminatingGeneralized`, `Hypergeometric.generalized`, and
`(ascPochhammer K k).eval`.

## Main declarations

* `Polynomial.hahnPoly`, `Polynomial.hahnPoly_def`, `Polynomial.hahnPoly_zero`,
  `Polynomial.hahnPoly_one`, `Polynomial.eval_hahnPoly`, `Polynomial.eval_zero_hahnPoly`,
  `Polynomial.hahnPoly_ne_zero`, `Polynomial.eval_hahnPoly_eq_terminatingGeneralized`,
  `Polynomial.eval_hahnPoly_eq_generalized`, `Polynomial.map_hahnPoly`.
* `Polynomial.hahnPoly_degree_le`, `Polynomial.hahnPoly_natDegree_le`,
  `Polynomial.coeff_hahnPoly_self`, `Polynomial.hahnPoly_degree`,
  `Polynomial.hahnPoly_degree_eq_iff`, `Polynomial.hahnPoly_degree_lt_of_pochhammer_eq_zero`,
  `Polynomial.hahnPoly_degree_of_add_eq_neg_natCast`, `Polynomial.hahnPoly_natDegree`,
  `Polynomial.hahnPoly_leadingCoeff`, `Polynomial.hahnMonicFactor`,
  `Polynomial.hahnMonicFactor_def`, `Polynomial.hahnMonicFactor_zero`,
  `Polynomial.hahnMonicFactor_ne_zero`, `Polynomial.monic_hahnMonicFactor_mul_hahnPoly`.
* `Polynomial.hahnWeight`, `Polynomial.hahnWeight_def`, `Polynomial.hahnWeight_eq_zero_of_lt`,
  `Polynomial.hahnWeight_zero_right`, `Polynomial.hahnWeight_self`, `Polynomial.sum_hahnWeight`,
  `Polynomial.hahnNormSq`, `Polynomial.hahnNormSq_def`, `Polynomial.hahnNormSq_eq_kls`,
  `Polynomial.hahnNormSq_ne_zero`, `Polynomial.hahnWeight_mul_hahnPoly_bwdDiff_cleared`,
  `Polynomial.hahnWeight_mul_hahnPoly_bwdDiff`,
  `Polynomial.sum_hahnWeight_mul_hahnPoly_mul_eval_eq_iter`.
* `Polynomial.sum_hahnWeight_mul_hahnPoly_mul_eval_eq_zero`,
  `Polynomial.sum_hahnWeight_mul_hahnPoly_mul_eq_zero`,
  `Polynomial.sum_hahnWeight_mul_hahnPoly_sq`.
* `Polynomial.eval_neg_hahnPoly_sub_one`, `Polynomial.hahnPoly_christoffel`,
  `Polynomial.hahnPoly_christoffel_eval_ratio`, `Polynomial.hahnPoly_christoffelDarboux`.
* `Polynomial.hahnPoly_witness_ortho_rat`, `Polynomial.not_hahnPoly_degree_witness_rat`.
-/

@[expose] public section

open Finset
open scoped Nat

namespace Polynomial

/-! ### Private Helpers -/

private lemma ascPochhammer_eval_neg_natCast_eq {R : Type*} [CommRing R] (n k : ℕ) :
    (ascPochhammer R k).eval (-(n : R)) = (-1 : R) ^ k * (k ! : R) * (n.choose k : R) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc]

private lemma ascPochhammer_eval_neg_natCast_ne_zero_of_le {K : Type*} [Field K] [CharZero K]
    {k N : ℕ} (hk : k ≤ N) : (ascPochhammer K k).eval (-(N : K)) ≠ 0 := by
  rw [ascPochhammer_eval_neg_natCast_eq]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (Nat.cast_ne_zero.mpr k.factorial_ne_zero)) (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne')

private lemma map_ascPochhammer_eval' {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (k : ℕ) (a : R) : f ((ascPochhammer R k).eval a) = (ascPochhammer S k).eval (f a) := by
  rw [← eval_map_apply, ascPochhammer_map]

private lemma ascPochhammer_comp_neg_X_natDegree {K : Type*} [Field K] (k : ℕ) :
    ((ascPochhammer K k).comp (-X)).natDegree = k := by
  rw [natDegree_comp, ascPochhammer_natDegree, natDegree_neg, natDegree_X, mul_one]

private lemma ascPochhammer_comp_neg_X_leadingCoeff {K : Type*} [Field K] (k : ℕ) :
    ((ascPochhammer K k).comp (-X)).leadingCoeff = (-1 : K) ^ k := by
  have hdeg : (-X : K[X]).natDegree ≠ 0 := by rw [natDegree_neg, natDegree_X]; exact Nat.one_ne_zero
  rw [leadingCoeff_comp hdeg, (monic_ascPochhammer K k).leadingCoeff, one_mul, leadingCoeff_neg,
    leadingCoeff_X, ascPochhammer_natDegree]

private lemma ascPochhammer_comp_neg_X_degree {K : Type*} [Field K] (k : ℕ) :
    ((ascPochhammer K k).comp (-X)).degree = k := by
  have hne : (ascPochhammer K k).comp (-X) ≠ 0 := fun h0 ↦ by
    have hlc := ascPochhammer_comp_neg_X_leadingCoeff (K := K) k
    rw [h0, leadingCoeff_zero] at hlc; exact pow_ne_zero k (by norm_num) hlc.symm
  rw [degree_eq_natDegree hne, ascPochhammer_comp_neg_X_natDegree]

private lemma degree_sum_C_mul_ascPochhammer_comp_neg_X_le {K : Type*} [Field K] (c : ℕ → K)
    (m : ℕ) : (∑ k ∈ range (m + 1), C (c k) * (ascPochhammer K k).comp (-X)).degree ≤ m :=
  (degree_sum_le (range (m + 1)) _).trans (Finset.sup_le fun k hk ↦ (degree_mul_le _ _).trans (by
    rw [ascPochhammer_comp_neg_X_degree]; exact (add_le_add degree_C_le le_rfl).trans
      (by simpa using WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (mem_range.mp hk)))))

private lemma coeff_sum_C_mul_ascPochhammer_comp_neg_X {K : Type*} [Field K] (c : ℕ → K) (m : ℕ) :
    (∑ k ∈ range (m + 1), C (c k) * (ascPochhammer K k).comp (-X)).coeff m =
      c m * (-1 : K) ^ m := by
  rw [finsetSum_coeff, sum_eq_single m]
  · have hlc := ascPochhammer_comp_neg_X_leadingCoeff (K := K) m
    rw [leadingCoeff, ascPochhammer_comp_neg_X_natDegree] at hlc; rw [coeff_C_mul, hlc]
  · intro k hk hkm; rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by
      rw [ascPochhammer_comp_neg_X_natDegree]
      exact lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hk)) hkm), mul_zero]
  · simp

private lemma neg_one_pow_sq {R : Type*} [CommRing R] (k : ℕ) : ((-1 : R) ^ k) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

private noncomputable def fwdDiff {R : Type*} [CommRing R] (P : R[X]) : R[X] := P.comp (X + 1) - P

private lemma fwdDiff_fun {R : Type*} [CommRing R] :
    (fwdDiff : R[X] → R[X]) = fun P ↦ P.comp (X + 1) - P := rfl

private lemma eval_fwdDiff {R : Type*} [CommRing R] (P : R[X]) (x : R) :
    (fwdDiff P).eval x = P.eval (x + 1) - P.eval x := by simp [fwdDiff]

private lemma fwdDiff_sum {R ι : Type*} [CommRing R] (s : Finset ι) (P : ι → R[X]) :
    fwdDiff (∑ i ∈ s, P i) = ∑ i ∈ s, fwdDiff (P i) := by
  simp only [fwdDiff, sum_comp, sum_sub_distrib]

private lemma fwdDiff_C_mul {R : Type*} [CommRing R] (c : R) (P : R[X]) :
    fwdDiff (C c * P) = C c * fwdDiff P := by simp only [fwdDiff, mul_comp, C_comp]; ring

private lemma fwdDiff_C {R : Type*} [CommRing R] (c : R) : fwdDiff (C c) = 0 := by simp [fwdDiff]

private lemma fwdDiff_X_pow_succ {R : Type*} [CommRing R] (n : ℕ) :
    fwdDiff (X ^ (n + 1) : R[X]) = ∑ j ∈ range (n + 1), C (((n + 1).choose j : ℕ) : R) * X ^ j := by
  rw [fwdDiff, pow_comp, X_comp, add_pow]; simp only [one_pow, C_eq_natCast]
  rw [sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one, mul_one, add_sub_cancel_right]
  exact sum_congr rfl fun j _ ↦ by ring

private lemma degree_fwdDiff_X_pow_succ_le {R : Type*} [CommRing R] (n : ℕ) :
    (fwdDiff (X ^ (n + 1) : R[X])).degree ≤ n := by
  rw [fwdDiff_X_pow_succ]; refine (degree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
  exact (degree_mul_le _ _).trans ((add_le_add degree_C_le (degree_X_pow_le j)).trans
    (by simpa using WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (mem_range.mp hj))))

private lemma coeff_fwdDiff_X_pow_succ {R : Type*} [CommRing R] (n : ℕ) :
    (fwdDiff (X ^ (n + 1) : R[X])).coeff n = (n + 1 : R) := by
  rw [fwdDiff_X_pow_succ, finsetSum_coeff, sum_eq_single n]
  · rw [coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one, Nat.choose_succ_self_right]
    push_cast; rfl
  · intro j _ hjn; rw [coeff_C_mul, coeff_X_pow, ite_eq_right hjn.symm, mul_zero]
  · simp

private lemma fwdDiff_degree_le_and_coeff {R : Type*} [CommRing R] {m : ℕ} {P : R[X]}
    (hP : P.degree ≤ (m + 1 : ℕ)) :
    (fwdDiff P).degree ≤ m ∧ (fwdDiff P).coeff m = (m + 1 : R) * P.coeff (m + 1) := by
  have hnd : P.natDegree < m + 2 := by
    by_cases hP0 : P = 0
    · simp [hP0]
    · rw [degree_eq_natDegree hP0] at hP; exact Nat.lt_succ_of_le (WithBot.coe_le_coe.mp hP)
  have hsum : P = ∑ k ∈ range (m + 2), C (P.coeff k) * X ^ k := by
    conv_lhs => rw [P.as_sum_range' (m + 2) hnd]
    exact sum_congr rfl fun k _ ↦ C_mul_X_pow_eq_monomial.symm
  have hfwd : fwdDiff P =
      ∑ k ∈ range (m + 1), (if k = 0 then 0 else C (P.coeff k) * fwdDiff (X ^ k)) +
        C (P.coeff (m + 1)) * fwdDiff (X ^ (m + 1)) := by
    conv_lhs => rw [hsum, fwdDiff_sum, sum_range_succ]
    congr 1
    · refine sum_congr rfl fun k _ ↦ ?_
      cases k <;> simp [fwdDiff_C, fwdDiff_C_mul]
    · rw [fwdDiff_C_mul]
  have hdeg_tail : (∑ k ∈ range (m + 1),
      (if k = 0 then 0 else C (P.coeff k) * fwdDiff (X ^ k))).degree < (m : WithBot ℕ) := by
    refine (degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr fun k hk ↦ ?_)
    cases k with
    | zero => simp [WithBot.bot_lt_coe]
    | succ j =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      exact (degree_mul_le _ _).trans_lt
        (((add_le_add degree_C_le (degree_fwdDiff_X_pow_succ_le j)).trans_eq (zero_add _)).trans_lt
          (WithBot.coe_lt_coe.mpr (Nat.lt_of_succ_lt_succ (mem_range.mp hk))))
  have hdeg_top : (C (P.coeff (m + 1)) * fwdDiff (X ^ (m + 1))).degree ≤ (m : WithBot ℕ) :=
    (degree_mul_le _ _).trans ((add_le_add degree_C_le (degree_fwdDiff_X_pow_succ_le m)).trans
      (by simp))
  rw [hfwd]
  refine ⟨(degree_add_le _ _).trans (max_le hdeg_tail.le hdeg_top), ?_⟩
  rw [coeff_add, coeff_eq_zero_of_degree_lt hdeg_tail, zero_add, coeff_C_mul,
    coeff_fwdDiff_X_pow_succ m]; ring

private lemma iterate_fwdDiff_eq_zero_of_degree_lt {R : Type*} [CommRing R] :
    ∀ (n : ℕ) (P : R[X]), P.degree < n → fwdDiff^[n] P = 0
  | 0, P, hP => by
    have : P = 0 := by
      by_contra hne; rw [degree_eq_natDegree hne] at hP
      exact Nat.not_lt_zero _ (WithBot.coe_lt_coe.mp hP)
    simp [this]
  | n + 1, P, hP => by
    have hle : P.degree ≤ (n : WithBot ℕ) := by
      cases hd : P.degree with
      | bot => exact bot_le
      | coe d =>
        rw [hd] at hP; exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hP))
    rw [Function.iterate_succ_apply]
    cases n with
    | zero => rw [eq_C_of_degree_le_zero hle, fwdDiff_C]; simp
    | succ m =>
      exact iterate_fwdDiff_eq_zero_of_degree_lt (m + 1) (fwdDiff P)
        ((fwdDiff_degree_le_and_coeff hle).1.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m)))

private lemma iterate_fwdDiff_of_degree_le {R : Type*} [CommRing R] :
    ∀ (n : ℕ) (P : R[X]), P.degree ≤ n → fwdDiff^[n] P = C ((n ! : R) * P.coeff n)
  | 0, P, hP => by simpa using eq_C_of_degree_le_zero hP
  | n + 1, P, hP => by
    have hstep := fwdDiff_degree_le_and_coeff hP
    rw [Function.iterate_succ_apply, iterate_fwdDiff_of_degree_le n (fwdDiff P) hstep.1, hstep.2,
      Nat.factorial_succ, Nat.cast_mul]; congr 1; push_cast; ring

private lemma sum_bwdDiff_mul_eq_neg_sum_mul_fwdDiff {R : Type*} [CommRing R] (M : ℕ)
    (f g : ℕ → R) (hfM : f M = 0) :
    ∑ x ∈ range (M + 1), (f x - (if x = 0 then 0 else f (x - 1))) * g x =
      -∑ x ∈ range M, f x * (g (x + 1) - g x) := by
  simp_rw [sub_mul, sum_sub_distrib]
  have h1 : ∑ x ∈ range (M + 1), f x * g x = ∑ x ∈ range M, f x * g x := by
    rw [sum_range_succ, hfM, zero_mul, add_zero]
  have h2 : ∑ x ∈ range (M + 1), (if x = 0 then 0 else f (x - 1)) * g x =
      ∑ x ∈ range M, f x * g (x + 1) := by
    rw [sum_range_succ' (fun x ↦ (if x = 0 then 0 else f (x - 1)) * g x) M]
    simp only [↓reduceIte, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel]
  rw [h1, h2, ← sum_neg_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun x _ ↦ by ring

private lemma exists_sum_C_mul_of_degree_le {K : Type*} [Field K] {P : ℕ → K[X]} {m : ℕ}
    (hdeg : ∀ k ≤ m, (P k).degree = (k : WithBot ℕ)) :
    ∀ {q : K[X]}, q.degree ≤ (m : WithBot ℕ) →
      ∃ c : ℕ → K, q = ∑ k ∈ range (m + 1), C (c k) * P k := by
  induction m with
  | zero =>
    intro q hq; have hP0 := hdeg 0 le_rfl
    have hP0_ne : P 0 ≠ 0 := degree_ne_bot.mp (by rw [hP0]; exact WithBot.coe_ne_bot)
    have hP0_eq : P 0 = C ((P 0).coeff 0) := eq_C_of_degree_le_zero (le_of_eq hP0)
    have hq_eq : q = C (q.coeff 0) := eq_C_of_degree_le_zero hq
    have hP0c : (P 0).coeff 0 ≠ 0 := fun hc ↦ hP0_ne (by rw [hP0_eq, hc, map_zero])
    refine ⟨fun _ ↦ q.coeff 0 / (P 0).coeff 0, ?_⟩
    rw [range_one, sum_singleton]; conv_rhs => rhs; rw [hP0_eq]
    rw [← map_mul, div_mul_cancel₀ _ hP0c, ← hq_eq]
  | succ m ih =>
    intro q hq; have hPm := hdeg (m + 1) le_rfl
    have hPm_ne : P (m + 1) ≠ 0 := degree_ne_bot.mp (by rw [hPm]; exact WithBot.coe_ne_bot)
    let α : K := q.coeff (m + 1) / (P (m + 1)).leadingCoeff
    let r : K[X] := q - C α * P (m + 1)
    have hCα_deg : (C α * P (m + 1)).degree ≤ ((m + 1 : ℕ) : WithBot ℕ) := by
      by_cases hα : α = 0 <;> [simp [hα]; rw [degree_C_mul hα, hPm]]
    have hr_le : r.degree ≤ (m + 1 : ℕ) := (degree_sub_le _ _).trans (max_le hq hCα_deg)
    have hr_coeff : r.coeff (m + 1) = 0 := by
      have hPmc : (P (m + 1)).coeff (m + 1) = (P (m + 1)).leadingCoeff := by
        rw [leadingCoeff, natDegree_eq_of_degree_eq_some hPm]
      rw [show r = q - C α * P (m + 1) from rfl, coeff_sub, coeff_C_mul, hPmc,
        div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hPm_ne), sub_self]
    have hr_lt : r.degree ≤ (m : WithBot ℕ) := by
      rcases lt_or_eq_of_le hr_le with hlt | heq
      · cases hr : r.degree with
        | bot => exact bot_le
        | coe _ =>
          exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp (hr ▸ hlt)))
      · have hlc : r.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (degree_ne_bot.mp (by simp [heq]))
        rw [leadingCoeff, natDegree_eq_of_degree_eq_some heq] at hlc; exact absurd hr_coeff hlc
    obtain ⟨c, hc⟩ := ih (fun k hk ↦ hdeg k (Nat.le_succ_of_le hk)) hr_lt
    refine ⟨fun k ↦ if k = m + 1 then α else c k, ?_⟩
    rw [sum_range_succ]; simp only [ite_true]
    rw [sum_congr rfl fun k hk ↦ by rw [ite_eq_right (ne_of_lt (mem_range.mp hk))], ← hc]; ring

private noncomputable def hahnCoeff {K : Type*} [Field K] (ξ η : K) (N n k : ℕ) : K :=
  ((ascPochhammer K k).eval (-(n : K)) * (ascPochhammer K k).eval ((n : K) + ξ + η + 1)) /
    ((k ! : K) * (ascPochhammer K k).eval (-(N : K)) * (ascPochhammer K k).eval (ξ + 1))

/-! ### Section 1: Definition, Low Degrees, Evaluation, Hypergeometric Forms, and Base Change -/

section Definition

variable {K : Type*} [Field K]

/-- The `n`-th discrete Hahn polynomial $H_n(X; \xi, \eta, N) \in K[X]$ over a field `K` with
parameters `ξ η : K` and grid size `N : ℕ`. -/
noncomputable def hahnPoly (ξ η : K) (N n : ℕ) : K[X] :=
  ∑ k ∈ range (n + 1),
    C (((ascPochhammer K k).eval (-(n : K)) *
        (ascPochhammer K k).eval ((n : K) + ξ + η + 1)) /
      ((k ! : K) * (ascPochhammer K k).eval (-(N : K)) *
        (ascPochhammer K k).eval (ξ + 1))) *
      (ascPochhammer K k).comp (-X)

/-- Definitional expansion of `Polynomial.hahnPoly`. -/
theorem hahnPoly_def (ξ η : K) (N n : ℕ) :
    hahnPoly ξ η N n =
      ∑ k ∈ range (n + 1),
        C (((ascPochhammer K k).eval (-(n : K)) *
            (ascPochhammer K k).eval ((n : K) + ξ + η + 1)) /
          ((k ! : K) * (ascPochhammer K k).eval (-(N : K)) *
            (ascPochhammer K k).eval (ξ + 1))) *
          (ascPochhammer K k).comp (-X) := rfl

private lemma hahnPoly_eq_sum_hahnCoeff (ξ η : K) (N n : ℕ) :
    hahnPoly ξ η N n =
      ∑ k ∈ range (n + 1), C (hahnCoeff ξ η N n k) * (ascPochhammer K k).comp (-X) := rfl

/-- The degree-`0` discrete Hahn polynomial is `1`. -/
@[simp, grind =]
theorem hahnPoly_zero (ξ η : K) (N : ℕ) : hahnPoly ξ η N 0 = 1 := by
  rw [hahnPoly_def, range_one, sum_singleton]; simp

/-- Closed-form linear expansion of the degree-`1` discrete Hahn polynomial:
`H_1(X; ξ, η, N) = 1 - C ((ξ + η + 2) / (N * (ξ + 1))) * X`. -/
theorem hahnPoly_one (ξ η : K) (N : ℕ) :
    hahnPoly ξ η N 1 = 1 - C ((ξ + η + 2) / ((N : K) * (ξ + 1))) * X := by
  rw [hahnPoly_def, sum_range_succ, sum_range_one]
  simp only [ascPochhammer_zero, ascPochhammer_one, eval_one, eval_X, one_comp, X_comp,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one, one_mul, div_one, map_one]
  have hden : (-(N : K)) * (ξ + 1) = -((N : K) * (ξ + 1)) := by ring
  rw [hden]
  calc 1 + C ((-1 : K) * (1 + ξ + η + 1) / -((N : K) * (ξ + 1))) * (-X)
      = 1 + C ((-(ξ + η + 2)) / -((N : K) * (ξ + 1))) * (-X) := by congr 2; apply congrArg C; ring
    _ = 1 + C ((ξ + η + 2) / ((N : K) * (ξ + 1))) * (-X) := by rw [neg_div_neg_eq]
    _ = 1 - C ((ξ + η + 2) / ((N : K) * (ξ + 1))) * X := by ring

/-- Pointwise evaluation formula for `Polynomial.hahnPoly`. -/
theorem eval_hahnPoly (ξ η : K) (N n : ℕ) (x : K) :
    (hahnPoly ξ η N n).eval x =
      ∑ k ∈ range (n + 1),
        ((ascPochhammer K k).eval (-(n : K)) *
          (ascPochhammer K k).eval ((n : K) + ξ + η + 1)) /
          ((k ! : K) * (ascPochhammer K k).eval (-(N : K)) *
            (ascPochhammer K k).eval (ξ + 1)) *
          (ascPochhammer K k).eval (-x) := by
  rw [hahnPoly_def, ← coe_evalRingHom, map_sum]; refine sum_congr rfl fun k _ ↦ ?_
  rw [coe_evalRingHom, eval_mul, eval_C, eval_comp, eval_neg, eval_X]

private lemma eval_hahnPoly_eq_sum_hahnCoeff (ξ η : K) (N n : ℕ) (x : K) :
    (hahnPoly ξ η N n).eval x =
      ∑ k ∈ range (n + 1), hahnCoeff ξ η N n k * (ascPochhammer K k).eval (-x) :=
  eval_hahnPoly ξ η N n x

/-- Origin normalization: `(hahnPoly ξ η N n).eval 0 = 1`. -/
@[simp, grind =]
theorem eval_zero_hahnPoly (ξ η : K) (N n : ℕ) : (hahnPoly ξ η N n).eval 0 = 1 := by
  rw [eval_hahnPoly, neg_zero, sum_eq_single 0]
  · simp
  · intro k _ hk; rw [ascPochhammer_ne_zero_eval_zero K hk, mul_zero]
  · simp

/-- Every discrete Hahn polynomial is nonzero in `K[X]`. -/
theorem hahnPoly_ne_zero (ξ η : K) (N n : ℕ) : hahnPoly ξ η N n ≠ 0 := fun h0 ↦ by
  have h := eval_zero_hahnPoly ξ η N n
  rw [h0, eval_zero] at h
  exact zero_ne_one h

/-- Terminating `₃F₂(1)` hypergeometric evaluation of `Polynomial.hahnPoly` over any field `K`:
`H_n(x; ξ, η, N) = ₃F₂(-n, n + ξ + η + 1, -x; ξ + 1, -N; 1)`. -/
theorem eval_hahnPoly_eq_terminatingGeneralized (ξ η : K) (N n : ℕ) (x : K) :
    (hahnPoly ξ η N n).eval x =
      Hypergeometric.terminatingGeneralized n ![-(n : K), (n : K) + ξ + η + 1, -x]
        ![ξ + 1, -(N : K)] 1 := by
  rw [eval_hahnPoly, Hypergeometric.terminatingGeneralized_def]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one]
  rw [div_mul_eq_mul_div]; congr 1; ring

/-- Full `Hypergeometric.generalized` `₃F₂(1)` evaluation of `Polynomial.hahnPoly` over any
topological field `K`. -/
theorem eval_hahnPoly_eq_generalized [TopologicalSpace K] (ξ η : K) (N n : ℕ) (x : K) :
    (hahnPoly ξ η N n).eval x =
      Hypergeometric.generalized ![-(n : K), (n : K) + ξ + η + 1, -x] ![ξ + 1, -(N : K)] 1 := by
  rw [eval_hahnPoly_eq_terminatingGeneralized,
    Hypergeometric.terminatingGeneralized_eq_generalized (i₀ := 0) (ha := rfl)]

end Definition

/-- Functoriality of `Polynomial.hahnPoly` under field homomorphisms. -/
@[simp]
theorem map_hahnPoly {K L : Type*} [Field K] [Field L] (f : K →+* L) (ξ η : K) (N n : ℕ) :
    (hahnPoly ξ η N n).map f = hahnPoly (f ξ) (f η) N n := by
  rw [hahnPoly_def, hahnPoly_def, Polynomial.map_sum]; refine sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_comp, ascPochhammer_map,
    Polynomial.map_neg, map_X]; congr 1; apply congrArg C; simp [map_div₀, map_ascPochhammer_eval']

/-! ### Section 2: Degree Bounds, Exact Degree, Leading Coefficient, and Monic Factor -/

section Degree

variable {K : Type*} [Field K]

/-- The degree of `hahnPoly ξ η N n` is at most `n`. -/
theorem hahnPoly_degree_le (ξ η : K) (N n : ℕ) : (hahnPoly ξ η N n).degree ≤ n :=
  degree_sum_C_mul_ascPochhammer_comp_neg_X_le _ n

/-- The `natDegree` of `hahnPoly ξ η N n` is at most `n`. -/
theorem hahnPoly_natDegree_le (ξ η : K) (N n : ℕ) : (hahnPoly ξ η N n).natDegree ≤ n :=
  natDegree_le_iff_degree_le.mpr (hahnPoly_degree_le ξ η N n)

/-- The `X ^ n`-coefficient of `hahnPoly ξ η N n` over a characteristic-zero field `K` equals
`(n + ξ + η + 1)_n / ((-N)_n * (ξ + 1)_n)`. -/
theorem coeff_hahnPoly_self [CharZero K] (ξ η : K) (N n : ℕ) :
    (hahnPoly ξ η N n).coeff n =
      (ascPochhammer K n).eval ((n : K) + ξ + η + 1) /
        ((ascPochhammer K n).eval (-(N : K)) * (ascPochhammer K n).eval (ξ + 1)) := by
  rw [hahnPoly_eq_sum_hahnCoeff, coeff_sum_C_mul_ascPochhammer_comp_neg_X]
  have hneg : (ascPochhammer K n).eval (-(n : K)) = (-1 : K) ^ n * (n ! : K) := by
    rw [ascPochhammer_eval_neg_natCast_eq, Nat.choose_self, Nat.cast_one, mul_one]
  have hnf : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  dsimp only [hahnCoeff]; rw [hneg]
  by_cases hden : (ascPochhammer K n).eval (-(N : K)) * (ascPochhammer K n).eval (ξ + 1) = 0
  · rw [mul_assoc ((n ! : K)), hden, mul_zero, div_zero, zero_mul, div_zero]
  · field_simp [hnf, hden]; rw [neg_one_pow_sq]; ring

/-- Over a characteristic-zero field, when `n ≤ N`, `(ξ + 1)_n ≠ 0`, and `(n + ξ + η + 1)_n ≠ 0`,
`hahnPoly ξ η N n` has exact degree `n`. -/
theorem hahnPoly_degree [CharZero K] (ξ η : K) {N n : ℕ} (hn : n ≤ N)
    (hξ : (ascPochhammer K n).eval (ξ + 1) ≠ 0)
    (hξη : (ascPochhammer K n).eval ((n : K) + ξ + η + 1) ≠ 0) :
    (hahnPoly ξ η N n).degree = n := by
  refine le_antisymm (hahnPoly_degree_le ξ η N n) (le_degree_of_ne_zero ?_)
  rw [coeff_hahnPoly_self]
  exact div_ne_zero hξη (mul_ne_zero (ascPochhammer_eval_neg_natCast_ne_zero_of_le hn) hξ)

/-- Over a characteristic-zero field, in the pole-free regime `n ≤ N` and `(ξ + 1)_n ≠ 0`,
`hahnPoly ξ η N n` has exact degree `n` if and only if `(n + ξ + η + 1)_n ≠ 0`. -/
theorem hahnPoly_degree_eq_iff [CharZero K] (ξ η : K) {N n : ℕ} (hn : n ≤ N)
    (hξ : (ascPochhammer K n).eval (ξ + 1) ≠ 0) :
    (hahnPoly ξ η N n).degree = n ↔ (ascPochhammer K n).eval ((n : K) + ξ + η + 1) ≠ 0 := by
  refine ⟨fun hdeg h0 ↦ ?_, hahnPoly_degree ξ η hn hξ⟩
  have hlc := leadingCoeff_ne_zero.mpr (hahnPoly_ne_zero ξ η N n)
  rw [leadingCoeff, natDegree_eq_of_degree_eq_some hdeg, coeff_hahnPoly_self, h0, zero_div] at hlc
  exact hlc rfl

/-- Sharpness of the numerator nonvanishing hypothesis: over a characteristic-zero field, when
`n ≤ N`, `(ξ + 1)_n ≠ 0`, and `(n + ξ + η + 1)_n = 0`, `(hahnPoly ξ η N n).degree < n`. -/
theorem hahnPoly_degree_lt_of_pochhammer_eq_zero [CharZero K] (ξ η : K) {N n : ℕ} (hn : n ≤ N)
    (hξ : (ascPochhammer K n).eval (ξ + 1) ≠ 0)
    (hξη : (ascPochhammer K n).eval ((n : K) + ξ + η + 1) = 0) :
    (hahnPoly ξ η N n).degree < n :=
  lt_of_le_of_ne (hahnPoly_degree_le ξ η N n)
    (mt (hahnPoly_degree_eq_iff ξ η hn hξ).mp (not_not.mpr hξη))

/-- Exact degree drop at a pole-free numerator zero: over a characteristic-zero field, when
`m ≤ n ≤ N`, `(ξ + 1)_n ≠ 0`, and `n + ξ + η + 1 = -m`, `(hahnPoly ξ η N n).degree = m`. -/
theorem hahnPoly_degree_of_add_eq_neg_natCast [CharZero K] (ξ η : K) {N n m : ℕ}
    (hmn : m ≤ n) (hn : n ≤ N) (hξ : (ascPochhammer K n).eval (ξ + 1) ≠ 0)
    (hξη : (n : K) + ξ + η + 1 = -(m : K)) : (hahnPoly ξ η N n).degree = m := by
  have htrunc : hahnPoly ξ η N n =
      ∑ k ∈ range (m + 1), C (hahnCoeff ξ η N n k) * (ascPochhammer K k).comp (-X) := by
    rw [hahnPoly_eq_sum_hahnCoeff]
    refine (sum_subset (range_mono (Nat.succ_le_succ hmn)) fun k _ hk ↦ ?_).symm
    simp [hahnCoeff, hξη, ascPochhammer_eval_neg_natCast_of_lt
      (by rw [mem_range, Nat.lt_succ_iff, not_le] at hk; exact hk)]
  refine le_antisymm (htrunc ▸ degree_sum_C_mul_ascPochhammer_comp_neg_X_le _ m)
    (le_degree_of_ne_zero ?_)
  rw [htrunc, coeff_sum_C_mul_ascPochhammer_comp_neg_X]
  dsimp only [hahnCoeff]; rw [hξη]
  exact mul_ne_zero (div_ne_zero
    (mul_ne_zero (ascPochhammer_eval_neg_natCast_ne_zero_of_le hmn)
      (ascPochhammer_eval_neg_natCast_ne_zero_of_le le_rfl))
    (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr m.factorial_ne_zero)
      (ascPochhammer_eval_neg_natCast_ne_zero_of_le (hmn.trans hn)))
      (Hypergeometric.ascPochhammer_eval_ne_zero_of_le hmn hξ)))
    (pow_ne_zero m (by norm_num))

/-- Over a characteristic-zero field, when `n ≤ N`, `(ξ + 1)_n ≠ 0`, and `(n + ξ + η + 1)_n ≠ 0`,
`hahnPoly ξ η N n` has exact `natDegree` equal to `n`. -/
theorem hahnPoly_natDegree [CharZero K] (ξ η : K) {N n : ℕ} (hn : n ≤ N)
    (hξ : (ascPochhammer K n).eval (ξ + 1) ≠ 0)
    (hξη : (ascPochhammer K n).eval ((n : K) + ξ + η + 1) ≠ 0) :
    (hahnPoly ξ η N n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (hahnPoly_degree ξ η hn hξ hξη)

/-- Leading coefficient of `hahnPoly ξ η N n` when `n ≤ N`, `(ξ + 1)_n ≠ 0`, and
`(n + ξ + η + 1)_n ≠ 0`. -/
theorem hahnPoly_leadingCoeff [CharZero K] (ξ η : K) {N n : ℕ} (hn : n ≤ N)
    (hξ : (ascPochhammer K n).eval (ξ + 1) ≠ 0)
    (hξη : (ascPochhammer K n).eval ((n : K) + ξ + η + 1) ≠ 0) :
    (hahnPoly ξ η N n).leadingCoeff =
      (ascPochhammer K n).eval ((n : K) + ξ + η + 1) /
        ((ascPochhammer K n).eval (-(N : K)) * (ascPochhammer K n).eval (ξ + 1)) := by
  rw [leadingCoeff, hahnPoly_natDegree ξ η hn hξ hξη, coeff_hahnPoly_self]

/-- The monic rescaling factor `κ_n(ξ, η, N) = (-N)_n (ξ + 1)_n / (n + ξ + η + 1)_n` such that
`C (hahnMonicFactor ξ η N n) * hahnPoly ξ η N n` is monic. -/
noncomputable def hahnMonicFactor (ξ η : K) (N n : ℕ) : K :=
  ((ascPochhammer K n).eval (-(N : K)) * (ascPochhammer K n).eval (ξ + 1)) /
    (ascPochhammer K n).eval ((n : K) + ξ + η + 1)

/-- Definitional expansion of `Polynomial.hahnMonicFactor`. -/
theorem hahnMonicFactor_def (ξ η : K) (N n : ℕ) :
    hahnMonicFactor ξ η N n =
      ((ascPochhammer K n).eval (-(N : K)) * (ascPochhammer K n).eval (ξ + 1)) /
        (ascPochhammer K n).eval ((n : K) + ξ + η + 1) := rfl

/-- Initial value `hahnMonicFactor ξ η N 0 = 1`. -/
@[simp, grind =]
theorem hahnMonicFactor_zero (ξ η : K) (N : ℕ) : hahnMonicFactor ξ η N 0 = 1 := by
  simp [hahnMonicFactor_def]

/-- Nonvanishing of `hahnMonicFactor ξ η N n` under `n ≤ N`, `(ξ + 1)_n ≠ 0`, and
`(n + ξ + η + 1)_n ≠ 0`. -/
theorem hahnMonicFactor_ne_zero [CharZero K] (ξ η : K) {N n : ℕ} (hn : n ≤ N)
    (hξ : (ascPochhammer K n).eval (ξ + 1) ≠ 0)
    (hξη : (ascPochhammer K n).eval ((n : K) + ξ + η + 1) ≠ 0) :
    hahnMonicFactor ξ η N n ≠ 0 := by
  rw [hahnMonicFactor_def]
  exact div_ne_zero (mul_ne_zero (ascPochhammer_eval_neg_natCast_ne_zero_of_le hn) hξ) hξη

/-- Monicity of `C (hahnMonicFactor ξ η N n) * hahnPoly ξ η N n` when `n ≤ N`, `(ξ + 1)_n ≠ 0`,
and `(n + ξ + η + 1)_n ≠ 0`. -/
theorem monic_hahnMonicFactor_mul_hahnPoly [CharZero K] (ξ η : K) {N n : ℕ} (hn : n ≤ N)
    (hξ : (ascPochhammer K n).eval (ξ + 1) ≠ 0)
    (hξη : (ascPochhammer K n).eval ((n : K) + ξ + η + 1) ≠ 0) :
    (C (hahnMonicFactor ξ η N n) * hahnPoly ξ η N n).Monic := by
  rw [Monic, leadingCoeff_mul, leadingCoeff_C, hahnPoly_leadingCoeff ξ η hn hξ hξη,
    hahnMonicFactor_def]
  have hN := ascPochhammer_eval_neg_natCast_ne_zero_of_le (K := K) hn; field_simp [hξη, hN, hξ]

end Degree

/-! ### Section 3: Discrete Hahn Weight, Normalization Constant, and Rodrigues Identities -/

section WeightAndRodrigues

variable {K : Type*} [Field K]

/-- Discrete Hahn orthogonality weight on `{0, ..., N}`:
`w_x^{(H)}(ξ, η, N) = ((ξ + 1)_x / x!) * ((η + 1)_{N - x} / (N - x)!)` for `x ≤ N`, and `0` for
`N < x`. -/
noncomputable def hahnWeight (ξ η : K) (N x : ℕ) : K :=
  if x ≤ N then
    ((ascPochhammer K x).eval (ξ + 1) / (x ! : K)) *
      ((ascPochhammer K (N - x)).eval (η + 1) / ((N - x) ! : K))
  else 0

/-- Definitional expansion of `Polynomial.hahnWeight`. -/
theorem hahnWeight_def (ξ η : K) (N x : ℕ) :
    hahnWeight ξ η N x =
      if x ≤ N then
        ((ascPochhammer K x).eval (ξ + 1) / (x ! : K)) *
          ((ascPochhammer K (N - x)).eval (η + 1) / ((N - x) ! : K))
      else 0 := rfl

/-- Vanishing of `hahnWeight ξ η N x` outside `{0, ..., N}`. -/
@[simp, grind =]
theorem hahnWeight_eq_zero_of_lt (ξ η : K) {N x : ℕ} (hx : N < x) :
    hahnWeight ξ η N x = 0 := by
  rw [hahnWeight_def, ite_eq_right (not_le_of_gt hx)]

/-- Left endpoint weight `w_0^{(H)}(ξ, η, N) = (η + 1)_N / N!`. -/
theorem hahnWeight_zero_right (ξ η : K) (N : ℕ) :
    hahnWeight ξ η N 0 = (ascPochhammer K N).eval (η + 1) / (N ! : K) := by
  simp [hahnWeight_def]

/-- Right endpoint weight `w_N^{(H)}(ξ, η, N) = (ξ + 1)_N / N!`. -/
theorem hahnWeight_self (ξ η : K) (N : ℕ) :
    hahnWeight ξ η N N = (ascPochhammer K N).eval (ξ + 1) / (N ! : K) := by
  simp [hahnWeight_def]

/-- Total mass of the discrete Hahn weight via Chu–Vandermonde:
`∑ x ∈ range (N + 1), hahnWeight ξ η N x = (ξ + η + 2)_N / N!`. -/
theorem sum_hahnWeight [CharZero K] (ξ η : K) (N : ℕ) :
    ∑ x ∈ range (N + 1), hahnWeight ξ η N x =
      (ascPochhammer K N).eval (ξ + η + 2) / (N ! : K) := by
  have hNf : (N ! : K) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
  rw [eq_div_iff hNf, sum_mul, show ξ + η + 2 = (ξ + 1) + (η + 1) by ring,
    ascPochhammer_eval_add_eq_sum]; refine sum_congr rfl fun x hx ↦ ?_
  have hxN : x ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hx)
  have hxf : (x ! : K) ≠ 0 := Nat.cast_ne_zero.mpr x.factorial_ne_zero
  have hnxf : ((N - x)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (N - x).factorial_ne_zero
  have hch : (N.choose x : K) * (x ! : K) * ((N - x)! : K) = (N ! : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hxN
  rw [hahnWeight_def, ite_eq_left hxN]; field_simp [hxf, hnxf]
  linear_combination (ascPochhammer K x).eval (ξ + 1) * (ascPochhammer K (N - x)).eval (η + 1) *
    hch.symm

/-- Squared `ℓ²`-norm constant `h_n^{(H)}(ξ, η, N)` for `Polynomial.hahnPoly` in pole-free form
valid even when `2n + ξ + η + 1 = 0`. -/
noncomputable def hahnNormSq (ξ η : K) (N n : ℕ) : K :=
  ((-1 : K) ^ n * (ascPochhammer K n).eval (η + 1) * (n ! : K) *
      (ascPochhammer K n).eval ((n : K) + ξ + η + 1) *
      (ascPochhammer K (N - n)).eval (2 * (n : K) + ξ + η + 2)) /
    ((ascPochhammer K n).eval (ξ + 1) * (ascPochhammer K n).eval (-(N : K)) * (N ! : K))

/-- Definitional expansion of `Polynomial.hahnNormSq`. -/
theorem hahnNormSq_def (ξ η : K) (N n : ℕ) :
    hahnNormSq ξ η N n =
      ((-1 : K) ^ n * (ascPochhammer K n).eval (η + 1) * (n ! : K) *
          (ascPochhammer K n).eval ((n : K) + ξ + η + 1) *
          (ascPochhammer K (N - n)).eval (2 * (n : K) + ξ + η + 2)) /
        ((ascPochhammer K n).eval (ξ + 1) * (ascPochhammer K n).eval (-(N : K)) * (N ! : K)) :=
  rfl

/-- Agreement of `hahnNormSq ξ η N n` with the Koekoek–Lesky–Swarttouw `(N + 1)`-Pochhammer
formula whenever `n ≤ N` and `2n + ξ + η + 1 ≠ 0`. -/
theorem hahnNormSq_eq_kls (ξ η : K) {N n : ℕ} (hn : n ≤ N)
    (h2n : 2 * (n : K) + ξ + η + 1 ≠ 0) :
    hahnNormSq ξ η N n =
      ((-1 : K) ^ n * (ascPochhammer K (N + 1)).eval ((n : K) + ξ + η + 1) *
          (ascPochhammer K n).eval (η + 1) * (n ! : K)) /
        ((2 * (n : K) + ξ + η + 1) * (ascPochhammer K n).eval (ξ + 1) *
          (ascPochhammer K n).eval (-(N : K)) * (N ! : K)) := by
  have hsplit : (ascPochhammer K (N + 1)).eval ((n : K) + ξ + η + 1) =
      (ascPochhammer K n).eval ((n : K) + ξ + η + 1) *
        ((2 * (n : K) + ξ + η + 1) *
          (ascPochhammer K (N - n)).eval (2 * (n : K) + ξ + η + 2)) := by
    have h1 := Hypergeometric.ascPochhammer_eval_add n (1 + (N - n)) ((n : K) + ξ + η + 1)
    have h2 := Hypergeometric.ascPochhammer_eval_succ_left (N - n) (2 * (n : K) + ξ + η + 1)
    rw [show n + (1 + (N - n)) = N + 1 by omega] at h1
    rw [show ((n : K) + ξ + η + 1) + (n : K) = 2 * (n : K) + ξ + η + 1 by ring] at h1
    rw [show 2 * (n : K) + ξ + η + 1 + 1 = 2 * (n : K) + ξ + η + 2 by ring,
      Nat.add_comm (N - n) 1] at h2; rw [h1, h2]
  rw [hahnNormSq_def, hsplit]
  by_cases hden : (ascPochhammer K n).eval (ξ + 1) * (ascPochhammer K n).eval (-(N : K)) *
      (N ! : K) = 0
  · simp [hden, mul_assoc]
  · have hden' : (2 * (n : K) + ξ + η + 1) * (ascPochhammer K n).eval (ξ + 1) *
        (ascPochhammer K n).eval (-(N : K)) * (N ! : K) ≠ 0 := by
      have hξ := left_ne_zero_of_mul (left_ne_zero_of_mul hden)
      have hN := right_ne_zero_of_mul (left_ne_zero_of_mul hden)
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2n hξ) hN) (right_ne_zero_of_mul hden)
    rw [div_eq_div_iff hden hden']; ring

/-- Nonvanishing criterion for `hahnNormSq ξ η N n`. -/
theorem hahnNormSq_ne_zero [CharZero K] (ξ η : K) {N n : ℕ} (hn : n ≤ N)
    (hξ : (ascPochhammer K n).eval (ξ + 1) ≠ 0) (hη : (ascPochhammer K n).eval (η + 1) ≠ 0)
    (h1 : (ascPochhammer K n).eval ((n : K) + ξ + η + 1) ≠ 0)
    (h2 : (ascPochhammer K (N - n)).eval (2 * (n : K) + ξ + η + 2) ≠ 0) :
    hahnNormSq ξ η N n ≠ 0 := by
  rw [hahnNormSq_def]
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hη)
      (Nat.cast_ne_zero.mpr n.factorial_ne_zero)) h1) h2)
    (mul_ne_zero (mul_ne_zero hξ (ascPochhammer_eval_neg_natCast_ne_zero_of_le hn))
      (Nat.cast_ne_zero.mpr N.factorial_ne_zero))

private lemma hahnWeight_shift_curr [CharZero K] (ξ η : K) {N x : ℕ} (hN : 1 ≤ N) (hx : x ≤ N) :
    (ξ + 1) * (1 + η) * hahnWeight (ξ + 1) (η + 1) (N - 1) x =
      (ξ + 1 + (x : K)) * ((N : K) - (x : K)) * hahnWeight ξ η N x := by
  rcases eq_or_lt_of_le hx with hEq | hxlt
  · rw [hEq, hahnWeight_eq_zero_of_lt _ _ (by omega : N - 1 < N), mul_zero, sub_self, mul_zero,
      zero_mul]
  · have hxle : x ≤ N - 1 := Nat.le_pred_of_lt hxlt
    have hxf : (x ! : K) ≠ 0 := Nat.cast_ne_zero.mpr x.factorial_ne_zero
    have hnxf : ((N - x)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (N - x).factorial_ne_zero
    have hn1xf : ((N - 1 - x)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (N - 1 - x).factorial_ne_zero
    have hfacN : ((N - x)! : K) = ((N : K) - (x : K)) * ((N - 1 - x)! : K) := by
      rw [show N - x = (N - 1 - x) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
        show ((N - 1 - x + 1 : ℕ) : K) = (N : K) - (x : K) by
          rw [show N - 1 - x + 1 = N - x by omega, Nat.cast_sub hx]]
    have hpx : (ξ + 1) * (ascPochhammer K x).eval ((ξ + 1) + 1) =
        (ascPochhammer K x).eval (ξ + 1) * (ξ + 1 + (x : K)) := by
      rw [← Hypergeometric.ascPochhammer_eval_succ_left x (ξ + 1), ascPochhammer_succ_eval]
    have hpy : (1 + η) * (ascPochhammer K (N - 1 - x)).eval ((η + 1) + 1) =
        (ascPochhammer K (N - x)).eval (η + 1) := by
      rw [show N - x = (N - 1 - x) + 1 by omega,
        Hypergeometric.ascPochhammer_eval_succ_left (N - 1 - x) (η + 1), add_comm 1 η]
    rw [hahnWeight_def, ite_eq_left hxle, hahnWeight_def, ite_eq_left hx]
    field_simp [hxf, hn1xf, hnxf]
    rw [show (ξ + 1) * (1 + η) * (ascPochhammer K x).eval (ξ + 1 + 1) *
        (ascPochhammer K (N - 1 - x)).eval (η + 1 + 1) * ((N - x)! : K) =
      ((ξ + 1) * (ascPochhammer K x).eval ((ξ + 1) + 1)) *
        ((1 + η) * (ascPochhammer K (N - 1 - x)).eval ((η + 1) + 1)) * ((N - x)! : K) by ring,
      hpx, hpy, hfacN]; ring

private lemma hahnWeight_shift_prev [CharZero K] (ξ η : K) {N x : ℕ} (hN : 1 ≤ N) (hx : x ≤ N) :
    (ξ + 1) * (1 + η) * (if x = 0 then 0 else hahnWeight (ξ + 1) (η + 1) (N - 1) (x - 1)) =
      (x : K) * (η + 1 + (N : K) - (x : K)) * hahnWeight ξ η N x := by
  cases x with
  | zero => simp
  | succ y =>
    have hyN : y ≤ N - 1 := by omega
    have hyf : (y ! : K) ≠ 0 := Nat.cast_ne_zero.mpr y.factorial_ne_zero
    have hy1f : ((y + 1)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (y + 1).factorial_ne_zero
    have hnxf : ((N - (y + 1))! : K) ≠ 0 := Nat.cast_ne_zero.mpr (N - (y + 1)).factorial_ne_zero
    have hfacx : ((y + 1)! : K) = ((y + 1 : ℕ) : K) * (y ! : K) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hpx : (ξ + 1) * (ascPochhammer K y).eval ((ξ + 1) + 1) =
        (ascPochhammer K (y + 1)).eval (ξ + 1) :=
      (Hypergeometric.ascPochhammer_eval_succ_left y (ξ + 1)).symm
    have hpy : (1 + η) * (ascPochhammer K (N - 1 - y)).eval ((η + 1) + 1) =
        (ascPochhammer K (N - (y + 1))).eval (η + 1) *
          (η + 1 + (N : K) - ((y + 1 : ℕ) : K)) := by
      rw [show N - (y + 1) = N - 1 - y by omega, add_comm 1 η,
        ← Hypergeometric.ascPochhammer_eval_succ_left (N - 1 - y) (η + 1),
        ascPochhammer_succ_eval, Nat.cast_sub hyN, Nat.cast_sub hN]
      congr 1; push_cast; ring
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [hahnWeight_def, ite_eq_left hyN, hahnWeight_def, ite_eq_left hx,
      show N - 1 - y = N - (y + 1) by omega]
    field_simp [hyf, hy1f, hnxf]
    rw [show N - 1 - y = N - (y + 1) by omega] at hpy
    rw [show (ξ + 1) * (1 + η) * (ascPochhammer K y).eval (ξ + 1 + 1) *
        (ascPochhammer K (N - (y + 1))).eval (η + 1 + 1) * ((y + 1)! : K) =
      ((ξ + 1) * (ascPochhammer K y).eval ((ξ + 1) + 1)) *
        ((1 + η) * (ascPochhammer K (N - (y + 1))).eval ((η + 1) + 1)) * ((y + 1)! : K) by ring,
      hpx, hpy, hfacx]; ring

private lemma rodrigues_coeff_part1 [CharZero K] (ξ η : K) {N k j : ℕ} (hk : k < N) (hjk : j ≤ k)
    (hξ : (ascPochhammer K (k + 1)).eval (ξ + 1) ≠ 0) :
    hahnCoeff (ξ + 1) (η + 1) (N - 1) k j * ((N : K) - (j : K)) * (ξ + 1 + (j : K)) =
      (N : K) * (ξ + 1) * (((ascPochhammer K j).eval (-(k : K)) *
          (ascPochhammer K j).eval ((k : K) + ξ + η + 3)) /
        ((j ! : K) * (ascPochhammer K j).eval (-(N : K)) * (ascPochhammer K j).eval (ξ + 1))) := by
  have hN1 : 1 ≤ N := by omega
  have hξ2 : (ascPochhammer K k).eval (ξ + 2) ≠ 0 := by
    have h := right_ne_zero_of_mul (Hypergeometric.ascPochhammer_eval_succ_left k (ξ + 1) ▸ hξ)
    rwa [show ξ + 1 + 1 = ξ + 2 by ring] at h
  have hN1k : (ascPochhammer K k).eval (-((N - 1 : ℕ) : K)) ≠ 0 :=
    ascPochhammer_eval_neg_natCast_ne_zero_of_le (Nat.le_pred_of_lt hk)
  have hjf : (j ! : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hNj : (ascPochhammer K j).eval (-(N : K)) ≠ 0 :=
    ascPochhammer_eval_neg_natCast_ne_zero_of_le (le_trans hjk hk.le)
  have hN1j := Hypergeometric.ascPochhammer_eval_ne_zero_of_le hjk hN1k
  have hξj := Hypergeometric.ascPochhammer_eval_ne_zero_of_le (Nat.le_succ_of_le hjk) hξ
  have hξ2j : (ascPochhammer K j).eval ((ξ + 1) + 1) ≠ 0 := by
    simpa only [show ξ + 2 = (ξ + 1) + 1 by ring] using
      Hypergeometric.ascPochhammer_eval_ne_zero_of_le hjk hξ2
  have hrelN : (ascPochhammer K j).eval (-(N : K)) * ((N : K) - (j : K)) =
      (N : K) * (ascPochhammer K j).eval (-((N - 1 : ℕ) : K)) := by
    have h := (Hypergeometric.ascPochhammer_eval_succ_left j (-(N : K))).symm.trans
      (ascPochhammer_succ_eval j (-(N : K)))
    rw [show -(N : K) + 1 = -((N - 1 : ℕ) : K) by rw [Nat.cast_sub hN1]; push_cast; ring] at h
    rw [show (N : K) - (j : K) = -(-(N : K) + (j : K)) by ring, mul_neg, ← h]; ring
  have hrelξ : (ascPochhammer K j).eval (ξ + 1) * (ξ + 1 + (j : K)) =
      (ξ + 1) * (ascPochhammer K j).eval ((ξ + 1) + 1) := by
    rw [← Hypergeometric.ascPochhammer_eval_succ_left, ascPochhammer_succ_eval]
  dsimp only [hahnCoeff]
  rw [show (k : K) + (ξ + 1) + (η + 1) + 1 = (k : K) + ξ + η + 3 by ring]
  field_simp [hjf, hN1j, hNj, hξj, hξ2j]
  linear_combination (ascPochhammer K j).eval (-(k : K)) *
      (ascPochhammer K j).eval ((k : K) + ξ + η + 3) * (ξ + 1 + (j : K)) *
      (ascPochhammer K j).eval (ξ + 1) * hrelN +
    (ascPochhammer K j).eval (-(k : K)) * (ascPochhammer K j).eval ((k : K) + ξ + η + 3) *
      (N : K) * (ascPochhammer K j).eval (-((N - 1 : ℕ) : K)) * hrelξ

private lemma rodrigues_coeff_part2 [CharZero K] (ξ η : K) {N k j : ℕ} (hk : k < N) (hjk : j ≤ k)
    (hξ : (ascPochhammer K (k + 1)).eval (ξ + 1) ≠ 0) :
    hahnCoeff (ξ + 1) (η + 1) (N - 1) k j * (ξ + η + 2 + (j : K)) =
      (N : K) * (ξ + 1) *
        ((-((j + 1 : ℕ) : K) * (ascPochhammer K j).eval (-(k : K)) *
            (ascPochhammer K j).eval ((k : K) + ξ + η + 3) * (ξ + η + 1 + ((j + 1 : ℕ) : K))) /
          (((j + 1)! : K) * (ascPochhammer K (j + 1)).eval (-(N : K)) *
            (ascPochhammer K (j + 1)).eval (ξ + 1))) := by
  have hN1 : 1 ≤ N := by omega
  have hξ2 : (ascPochhammer K k).eval (ξ + 2) ≠ 0 := by
    have h := right_ne_zero_of_mul (Hypergeometric.ascPochhammer_eval_succ_left k (ξ + 1) ▸ hξ)
    rwa [show ξ + 1 + 1 = ξ + 2 by ring] at h
  have hNk1 : (ascPochhammer K (k + 1)).eval (-(N : K)) ≠ 0 :=
    ascPochhammer_eval_neg_natCast_ne_zero_of_le (Nat.succ_le_of_lt hk)
  have hN1k : (ascPochhammer K k).eval (-((N - 1 : ℕ) : K)) ≠ 0 :=
    ascPochhammer_eval_neg_natCast_ne_zero_of_le (Nat.le_pred_of_lt hk)
  have hjf : (j ! : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hj1f : ((j + 1)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (j + 1).factorial_ne_zero
  have hNj1 := Hypergeometric.ascPochhammer_eval_ne_zero_of_le (Nat.succ_le_succ hjk) hNk1
  have hN1j := Hypergeometric.ascPochhammer_eval_ne_zero_of_le hjk hN1k
  have hξj1 := Hypergeometric.ascPochhammer_eval_ne_zero_of_le (Nat.succ_le_succ hjk) hξ
  have hξ2j : (ascPochhammer K j).eval ((ξ + 1) + 1) ≠ 0 := by
    simpa only [show ξ + 2 = (ξ + 1) + 1 by ring] using
      Hypergeometric.ascPochhammer_eval_ne_zero_of_le hjk hξ2
  have hrelN : (ascPochhammer K (j + 1)).eval (-(N : K)) =
      -(N : K) * (ascPochhammer K j).eval (-((N - 1 : ℕ) : K)) := by
    rw [Hypergeometric.ascPochhammer_eval_succ_left,
      show -(N : K) + 1 = -((N - 1 : ℕ) : K) by rw [Nat.cast_sub hN1]; push_cast; ring]
  have hrelξ : (ascPochhammer K (j + 1)).eval (ξ + 1) =
      (ξ + 1) * (ascPochhammer K j).eval ((ξ + 1) + 1) :=
    Hypergeometric.ascPochhammer_eval_succ_left j (ξ + 1)
  have hfacj : ((j + 1)! : K) = ((j + 1 : ℕ) : K) * (j ! : K) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  dsimp only [hahnCoeff]
  rw [show (k : K) + (ξ + 1) + (η + 1) + 1 = (k : K) + ξ + η + 3 by ring,
    show ξ + η + 1 + ((j + 1 : ℕ) : K) = ξ + η + 2 + (j : K) by push_cast; ring]
  field_simp [hjf, hj1f, hNj1, hN1j, hξj1, hξ2j]; rw [hrelN, hrelξ, hfacj]; ring

private lemma rodrigues_poly_step [CharZero K] (ξ η : K) {N k : ℕ} (hk : k < N)
    (hξ : (ascPochhammer K (k + 1)).eval (ξ + 1) ≠ 0) (t : K) :
    (ξ + 1 + t) * ((N : K) - t) * (hahnPoly (ξ + 1) (η + 1) (N - 1) k).eval t -
        t * (η + 1 + (N : K) - t) * (hahnPoly (ξ + 1) (η + 1) (N - 1) k).eval (t - 1) =
      (N : K) * (ξ + 1) * (hahnPoly ξ η N (k + 1)).eval t := by
  have hNk1 : (ascPochhammer K (k + 1)).eval (-(N : K)) ≠ 0 :=
    ascPochhammer_eval_neg_natCast_ne_zero_of_le (Nat.succ_le_of_lt hk)
  rw [eval_hahnPoly_eq_sum_hahnCoeff, eval_hahnPoly_eq_sum_hahnCoeff, mul_sum, mul_sum,
    ← sum_sub_distrib]
  have hterm : ∀ j ∈ range (k + 1),
      (ξ + 1 + t) * ((N : K) - t) * (hahnCoeff (ξ + 1) (η + 1) (N - 1) k j *
          (ascPochhammer K j).eval (-t)) -
          t * (η + 1 + (N : K) - t) * (hahnCoeff (ξ + 1) (η + 1) (N - 1) k j *
            (ascPochhammer K j).eval (-(t - 1))) =
        hahnCoeff (ξ + 1) (η + 1) (N - 1) k j * ((N : K) - (j : K)) * (ξ + 1 + (j : K)) *
            (ascPochhammer K j).eval (-t) +
          hahnCoeff (ξ + 1) (η + 1) (N - 1) k j * (ξ + η + 2 + (j : K)) *
            (ascPochhammer K (j + 1)).eval (-t) := fun j _ ↦ by
    have hshift : t * (ascPochhammer K j).eval (-(t - 1)) =
        -(ascPochhammer K (j + 1)).eval (-t) := by
      rw [Hypergeometric.ascPochhammer_eval_succ_left, show -(t - 1) = -t + 1 by ring]; ring
    have hsucc : (ascPochhammer K (j + 1)).eval (-t) =
        (ascPochhammer K j).eval (-t) * (-t + (j : K)) := ascPochhammer_succ_eval j (-t)
    calc _ = hahnCoeff (ξ + 1) (η + 1) (N - 1) k j * ((ξ + 1 + t) * ((N : K) - t) *
            (ascPochhammer K j).eval (-t) -
            (η + 1 + (N : K) - t) * (t * (ascPochhammer K j).eval (-(t - 1)))) := by ring
      _ = hahnCoeff (ξ + 1) (η + 1) (N - 1) k j * (((ξ + 1 + t) * ((N : K) - t) +
            (η + 1 + (N : K) - t) * (-t + (j : K))) * (ascPochhammer K j).eval (-t)) := by
            rw [hshift, hsucc]; ring
      _ = hahnCoeff (ξ + 1) (η + 1) (N - 1) k j * ((((N : K) - (j : K)) * (ξ + 1 + (j : K)) +
            (ξ + η + 2 + (j : K)) * (-t + (j : K))) * (ascPochhammer K j).eval (-t)) := by
            congr 2; ring
      _ = _ := by rw [hsucc]; ring
  rw [sum_congr rfl hterm, sum_add_distrib]
  have hpart1 : ∑ j ∈ range (k + 1),
        hahnCoeff (ξ + 1) (η + 1) (N - 1) k j * ((N : K) - (j : K)) * (ξ + 1 + (j : K)) *
          (ascPochhammer K j).eval (-t) =
      ∑ m ∈ range (k + 2), (N : K) * (ξ + 1) * (((ascPochhammer K m).eval (-(k : K)) *
            (ascPochhammer K m).eval ((k : K) + ξ + η + 3)) /
          ((m ! : K) * (ascPochhammer K m).eval (-(N : K)) * (ascPochhammer K m).eval (ξ + 1))) *
          (ascPochhammer K m).eval (-t) := by
    rw [sum_range_succ _ (k + 1), ascPochhammer_eval_neg_natCast_of_lt (Nat.lt_succ_self k),
      zero_mul, zero_div, mul_zero, zero_mul, add_zero]
    exact sum_congr rfl fun j hj ↦ by
      rw [rodrigues_coeff_part1 ξ η hk (Nat.lt_succ_iff.mp (mem_range.mp hj)) hξ]
  have hpart2 : ∑ j ∈ range (k + 1),
        hahnCoeff (ξ + 1) (η + 1) (N - 1) k j * (ξ + η + 2 + (j : K)) *
          (ascPochhammer K (j + 1)).eval (-t) =
      ∑ m ∈ range (k + 2), (if m = 0 then 0 else
        (N : K) * (ξ + 1) * ((-(m : K) * (ascPochhammer K (m - 1)).eval (-(k : K)) *
            (ascPochhammer K (m - 1)).eval ((k : K) + ξ + η + 3) * (ξ + η + 1 + (m : K))) /
          ((m ! : K) * (ascPochhammer K m).eval (-(N : K)) * (ascPochhammer K m).eval (ξ + 1))) *
          (ascPochhammer K m).eval (-t)) := by
    symm; rw [sum_range_succ' _ (k + 1)]
    simp only [↓reduceIte, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel]
    exact sum_congr rfl fun j hj ↦ by
      rw [rodrigues_coeff_part2 ξ η hk (Nat.lt_succ_iff.mp (mem_range.mp hj)) hξ]
  rw [hpart1, hpart2, ← sum_add_distrib, eval_hahnPoly, mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  have hmk1 : m ≤ k + 1 := Nat.lt_succ_iff.mp (mem_range.mp hm)
  cases m with
  | zero => simp
  | succ j =>
    have hj1f : ((j + 1)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (j + 1).factorial_ne_zero
    have hNj1 := Hypergeometric.ascPochhammer_eval_ne_zero_of_le hmk1 hNk1
    have hξj1 := Hypergeometric.ascPochhammer_eval_ne_zero_of_le hmk1 hξ
    have hk_succ := ascPochhammer_succ_eval j (-(k : K))
    have hk1_succ : (ascPochhammer K (j + 1)).eval (-((k + 1 : ℕ) : K)) =
        -((k + 1 : ℕ) : K) * (ascPochhammer K j).eval (-(k : K)) := by
      rw [Hypergeometric.ascPochhammer_eval_succ_left]; congr 2; push_cast; ring
    have hmid_succ := ascPochhammer_succ_eval j ((k : K) + ξ + η + 3)
    have hmid1_succ : (ascPochhammer K (j + 1)).eval (((k + 1 : ℕ) : K) + ξ + η + 1) =
        ((k : K) + ξ + η + 2) * (ascPochhammer K j).eval ((k : K) + ξ + η + 3) := by
      rw [Hypergeometric.ascPochhammer_eval_succ_left,
        show ((k + 1 : ℕ) : K) + ξ + η + 1 = (k : K) + ξ + η + 2 by push_cast; ring,
        show (k : K) + ξ + η + 2 + 1 = (k : K) + ξ + η + 3 by ring]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [hk_succ, hk1_succ, hmid_succ, hmid1_succ]; field_simp [hj1f, hNj1, hξj1]; push_cast; ring

/-- Cleared-denominator one-step backward-difference Rodrigues identity for discrete Hahn
polynomials: for `k < N`, `(ξ + 1)_{k + 1} ≠ 0`, and any `x : ℕ`,
`(1 + η) * ∇_x (w_x(ξ + 1, η + 1, N - 1) * H_k(x; ξ + 1, η + 1, N - 1))` equals
`N * w_x(ξ, η, N) * H_{k + 1}(x; ξ, η, N)`. -/
theorem hahnWeight_mul_hahnPoly_bwdDiff_cleared [CharZero K] (ξ η : K) {N k : ℕ} (hk : k < N)
    (hξ : (ascPochhammer K (k + 1)).eval (ξ + 1) ≠ 0) (x : ℕ) :
    (1 + η) * (hahnWeight (ξ + 1) (η + 1) (N - 1) x *
        (hahnPoly (ξ + 1) (η + 1) (N - 1) k).eval (x : K) -
        if x = 0 then 0 else hahnWeight (ξ + 1) (η + 1) (N - 1) (x - 1) *
          (hahnPoly (ξ + 1) (η + 1) (N - 1) k).eval ((x - 1 : ℕ) : K)) =
      (N : K) * hahnWeight ξ η N x * (hahnPoly ξ η N (k + 1)).eval (x : K) := by
  have hN1 : 1 ≤ N := by omega
  by_cases hx : x ≤ N
  · have hξ1 : ξ + 1 ≠ 0 :=
      left_ne_zero_of_mul (Hypergeometric.ascPochhammer_eval_succ_left k (ξ + 1) ▸ hξ)
    have hcurr := hahnWeight_shift_curr ξ η hN1 hx
    have hprev := hahnWeight_shift_prev ξ η hN1 hx
    have hpoly := rodrigues_poly_step ξ η hk hξ (x : K)
    apply mul_left_cancel₀ hξ1
    have hif_poly : (if x = 0 then (0 : K) else (x : K) * (η + 1 + (N : K) - (x : K)) *
          (hahnPoly (ξ + 1) (η + 1) (N - 1) k).eval ((x - 1 : ℕ) : K)) =
        (x : K) * (η + 1 + (N : K) - (x : K)) *
          (hahnPoly (ξ + 1) (η + 1) (N - 1) k).eval ((x : K) - 1) := by
      cases x with
      | zero => simp
      | succ y =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        push_cast; rw [add_sub_cancel_right]
    calc (ξ + 1) * ((1 + η) * (hahnWeight (ξ + 1) (η + 1) (N - 1) x *
              (hahnPoly (ξ + 1) (η + 1) (N - 1) k).eval (x : K) -
              if x = 0 then 0 else hahnWeight (ξ + 1) (η + 1) (N - 1) (x - 1) *
                (hahnPoly (ξ + 1) (η + 1) (N - 1) k).eval ((x - 1 : ℕ) : K)))
        = ((ξ + 1) * (1 + η) * hahnWeight (ξ + 1) (η + 1) (N - 1) x) *
              (hahnPoly (ξ + 1) (η + 1) (N - 1) k).eval (x : K) -
            ((ξ + 1) * (1 + η) *
              (if x = 0 then 0 else hahnWeight (ξ + 1) (η + 1) (N - 1) (x - 1))) *
              (if x = 0 then 0 else
                (hahnPoly (ξ + 1) (η + 1) (N - 1) k).eval ((x - 1 : ℕ) : K)) := by
            cases x with
            | zero => simp; ring
            | succ y => simp; ring
      _ = hahnWeight ξ η N x * ((ξ + 1 + (x : K)) * ((N : K) - (x : K)) *
              (hahnPoly (ξ + 1) (η + 1) (N - 1) k).eval (x : K) -
            if x = 0 then 0 else (x : K) * (η + 1 + (N : K) - (x : K)) *
              (hahnPoly (ξ + 1) (η + 1) (N - 1) k).eval ((x - 1 : ℕ) : K)) := by
            rw [hcurr, hprev]
            cases x with
            | zero => simp; ring
            | succ y => simp; ring
      _ = (ξ + 1) * ((N : K) * hahnWeight ξ η N x * (hahnPoly ξ η N (k + 1)).eval (x : K)) := by
            rw [hif_poly, hpoly]; ring
  · have hlt : N < x := Nat.lt_of_not_ge hx
    rw [hahnWeight_eq_zero_of_lt _ _ hlt, hahnWeight_eq_zero_of_lt _ _ (by omega : N - 1 < x)]
    cases x with
    | zero => omega
    | succ y =>
      rw [ite_eq_right (Nat.succ_ne_zero y), Nat.add_sub_cancel,
        hahnWeight_eq_zero_of_lt _ _ (by omega : N - 1 < y)]; simp

/-- One-step backward-difference Rodrigues identity for discrete Hahn polynomials: for `k < N`,
`1 + η ≠ 0`, `(ξ + 1)_{k + 1} ≠ 0`, and any `x : ℕ`,
`∇_x (w_x(ξ + 1, η + 1, N - 1) * H_k(x; ξ + 1, η + 1, N - 1))` equals
`(N / (1 + η)) * w_x(ξ, η, N) * H_{k + 1}(x; ξ, η, N)`. -/
theorem hahnWeight_mul_hahnPoly_bwdDiff [CharZero K] (ξ η : K) {N k : ℕ} (hk : k < N)
    (hη : 1 + η ≠ 0) (hξ : (ascPochhammer K (k + 1)).eval (ξ + 1) ≠ 0) (x : ℕ) :
    hahnWeight (ξ + 1) (η + 1) (N - 1) x * (hahnPoly (ξ + 1) (η + 1) (N - 1) k).eval (x : K) -
        (if x = 0 then 0 else hahnWeight (ξ + 1) (η + 1) (N - 1) (x - 1) *
          (hahnPoly (ξ + 1) (η + 1) (N - 1) k).eval ((x - 1 : ℕ) : K)) =
      ((N : K) / (1 + η)) * hahnWeight ξ η N x * (hahnPoly ξ η N (k + 1)).eval (x : K) := by
  have hc := hahnWeight_mul_hahnPoly_bwdDiff_cleared ξ η hk hξ x
  apply mul_left_cancel₀ hη; rw [hc]; field_simp [hη]

private lemma sum_hahnWeight_mul_hahnPoly_mul_eval_eq_iter_fwdDiff [CharZero K] :
    ∀ (n N : ℕ) (ξ η : K), n ≤ N → (ascPochhammer K n).eval (ξ + 1) ≠ 0 → ∀ (Q : K[X]),
      ∑ x ∈ range (N + 1), hahnWeight ξ η N x * (hahnPoly ξ η N n).eval (x : K) * Q.eval (x : K) =
        ((ascPochhammer K n).eval (η + 1) / (ascPochhammer K n).eval (-(N : K))) *
          ∑ x ∈ range (N - n + 1),
            hahnWeight (ξ + n) (η + n) (N - n) x * (fwdDiff^[n] Q).eval (x : K)
  | 0, N, ξ, η, _, _, Q => by simp
  | k + 1, N, ξ, η, hkN, hξ, Q => by
    have hN1 : 1 ≤ N := Nat.le_trans (Nat.succ_pos k) hkN
    have hNne : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN1)
    have hξ_step : (ascPochhammer K k).eval ((ξ + 1) + 1) ≠ 0 :=
      right_ne_zero_of_mul (Hypergeometric.ascPochhammer_eval_succ_left k (ξ + 1) ▸ hξ)
    have hkN1 : k ≤ N - 1 := Nat.le_pred_of_lt hkN
    let f : ℕ → K := fun x ↦
      hahnWeight (ξ + 1) (η + 1) (N - 1) x * (hahnPoly (ξ + 1) (η + 1) (N - 1) k).eval (x : K)
    have hfN : f N = 0 := by
      dsimp only [f]; rw [hahnWeight_eq_zero_of_lt _ _ (by omega : N - 1 < N), zero_mul]
    have hstep : ∀ x ∈ range (N + 1),
        hahnWeight ξ η N x * (hahnPoly ξ η N (k + 1)).eval (x : K) * Q.eval (x : K) =
          ((1 + η) / (N : K)) * ((f x - (if x = 0 then 0 else f (x - 1))) * Q.eval (x : K)) := by
      intro x _; have hrodr := hahnWeight_mul_hahnPoly_bwdDiff_cleared ξ η hkN hξ x
      dsimp only [f]; field_simp [hNne]; linear_combination Q.eval (x : K) * hrodr.symm
    rw [sum_congr rfl hstep, ← mul_sum,
      sum_bwdDiff_mul_eq_neg_sum_mul_fwdDiff N f (fun x ↦ Q.eval (x : K)) hfN]
    have hdiff : ∑ x ∈ range N, f x * (Q.eval ((x + 1 : ℕ) : K) - Q.eval (x : K)) =
        ∑ x ∈ range ((N - 1) + 1), hahnWeight (ξ + 1) (η + 1) (N - 1) x *
          (hahnPoly (ξ + 1) (η + 1) (N - 1) k).eval (x : K) * (fwdDiff Q).eval (x : K) := by
      rw [Nat.sub_add_cancel hN1]
      exact sum_congr rfl fun x _ ↦ by rw [eval_fwdDiff, Nat.cast_add, Nat.cast_one, mul_assoc]
    rw [hdiff, sum_hahnWeight_mul_hahnPoly_mul_eval_eq_iter_fwdDiff k (N - 1) (ξ + 1) (η + 1)
      hkN1 hξ_step (fwdDiff Q)]
    have hN1k := ascPochhammer_eval_neg_natCast_ne_zero_of_le (K := K) hkN1
    have hrelN : (ascPochhammer K (k + 1)).eval (-(N : K)) =
        -(N : K) * (ascPochhammer K k).eval (-((N - 1 : ℕ) : K)) := by
      rw [Hypergeometric.ascPochhammer_eval_succ_left,
        show -(N : K) + 1 = -((N - 1 : ℕ) : K) by rw [Nat.cast_sub hN1]; push_cast; ring]
    have hrelη : (ascPochhammer K (k + 1)).eval (η + 1) =
        (1 + η) * (ascPochhammer K k).eval ((η + 1) + 1) := by
      rw [Hypergeometric.ascPochhammer_eval_succ_left, add_comm 1 η]
    rw [← Function.iterate_succ_apply fwdDiff k Q, show N - 1 - k = N - (k + 1) by omega,
      show ξ + 1 + (k : K) = ξ + ((k + 1 : ℕ) : K) by push_cast; ring,
      show η + 1 + (k : K) = η + ((k + 1 : ℕ) : K) by push_cast; ring,
      mul_neg, ← neg_mul, ← mul_assoc]
    congr 1; rw [hrelη, hrelN]; field_simp [hNne, hN1k]

/-- **Iterated `n`-fold Rodrigues / summation-by-parts theorem** for discrete Hahn polynomials:
for `n ≤ N`, `(ξ + 1)_n ≠ 0`, and any polynomial `Q : K[X]`,
`∑ x ∈ range (N + 1), w_x(ξ, η, N) * H_n(x; ξ, η, N) * Q(x)` equals
`((η + 1)_n / (-N)_n) * ∑ x ∈ range (N - n + 1), w_x(ξ + n, η + n, N - n) * (Δ^n Q)(x)`,
where `Δ(P) = P(X + 1) - P(X)`. -/
theorem sum_hahnWeight_mul_hahnPoly_mul_eval_eq_iter [CharZero K] (ξ η : K) {N n : ℕ}
    (hn : n ≤ N) (hξ : (ascPochhammer K n).eval (ξ + 1) ≠ 0) (Q : K[X]) :
    ∑ x ∈ range (N + 1), hahnWeight ξ η N x * (hahnPoly ξ η N n).eval (x : K) * Q.eval (x : K) =
      ((ascPochhammer K n).eval (η + 1) / (ascPochhammer K n).eval (-(N : K))) *
        ∑ x ∈ range (N - n + 1), hahnWeight (ξ + n) (η + n) (N - n) x *
          ((fun p : K[X] ↦ p.comp (X + 1) - p)^[n] Q).eval (x : K) := by
  rw [← fwdDiff_fun]; exact sum_hahnWeight_mul_hahnPoly_mul_eval_eq_iter_fwdDiff n N ξ η hn hξ Q

end WeightAndRodrigues

/-! ### Section 4: Discrete Orthogonality and Normalization -/

section Orthogonality

variable {K : Type*} [Field K] [CharZero K]

/-- **Discrete polynomial orthogonality**: for `n ≤ N` and `(ξ + 1)_n ≠ 0`, `hahnPoly ξ η N n` is
orthogonal on `{0, ..., N}` against `hahnWeight ξ η N` to every polynomial `Q : K[X]` with
`Q.degree < n`. -/
theorem sum_hahnWeight_mul_hahnPoly_mul_eval_eq_zero (ξ η : K) {N n : ℕ} (hn : n ≤ N)
    (hξ : (ascPochhammer K n).eval (ξ + 1) ≠ 0) {Q : K[X]} (hQ : Q.degree < n) :
    ∑ x ∈ range (N + 1), hahnWeight ξ η N x * (hahnPoly ξ η N n).eval (x : K) * Q.eval (x : K) =
      0 := by
  rw [sum_hahnWeight_mul_hahnPoly_mul_eval_eq_iter ξ η hn hξ Q, ← fwdDiff_fun,
    iterate_fwdDiff_eq_zero_of_degree_lt n Q hQ]; simp

/-- **Pairwise discrete orthogonality** of distinct Hahn polynomials: for `n ≤ N`, `m ≤ N`,
`n ≠ m`, `(ξ + 1)_n ≠ 0`, and `(ξ + 1)_m ≠ 0`,
`∑ x ∈ range (N + 1), hahnWeight ξ η N x * H_n(x) * H_m(x) = 0`. -/
theorem sum_hahnWeight_mul_hahnPoly_mul_eq_zero (ξ η : K) {N n m : ℕ} (hn : n ≤ N) (hm : m ≤ N)
    (hnm : n ≠ m) (hξn : (ascPochhammer K n).eval (ξ + 1) ≠ 0)
    (hξm : (ascPochhammer K m).eval (ξ + 1) ≠ 0) :
    ∑ x ∈ range (N + 1), hahnWeight ξ η N x * (hahnPoly ξ η N n).eval (x : K) *
        (hahnPoly ξ η N m).eval (x : K) = 0 := by
  rcases lt_or_gt_of_ne hnm with hlt | hgt
  · have hdeg : (hahnPoly ξ η N n).degree < m :=
      (hahnPoly_degree_le ξ η N n).trans_lt (WithBot.coe_lt_coe.mpr hlt)
    rw [← sum_hahnWeight_mul_hahnPoly_mul_eval_eq_zero ξ η hm hξm hdeg]
    exact sum_congr rfl fun x _ ↦ by ring
  · have hdeg : (hahnPoly ξ η N m).degree < n :=
      (hahnPoly_degree_le ξ η N m).trans_lt (WithBot.coe_lt_coe.mpr hgt)
    exact sum_hahnWeight_mul_hahnPoly_mul_eval_eq_zero ξ η hn hξn hdeg

/-- **Discrete `ℓ²`-norm squared**: for `n ≤ N` and `(ξ + 1)_n ≠ 0`,
`∑ x ∈ range (N + 1), hahnWeight ξ η N x * (H_n(x; ξ, η, N)) ^ 2 = hahnNormSq ξ η N n`. -/
theorem sum_hahnWeight_mul_hahnPoly_sq (ξ η : K) {N n : ℕ} (hn : n ≤ N)
    (hξ : (ascPochhammer K n).eval (ξ + 1) ≠ 0) :
    ∑ x ∈ range (N + 1), hahnWeight ξ η N x * ((hahnPoly ξ η N n).eval (x : K)) ^ 2 =
      hahnNormSq ξ η N n := by
  simp_rw [sq, ← mul_assoc]
  rw [sum_hahnWeight_mul_hahnPoly_mul_eval_eq_iter ξ η hn hξ (hahnPoly ξ η N n), ← fwdDiff_fun,
    iterate_fwdDiff_of_degree_le n _ (hahnPoly_degree_le ξ η N n), coeff_hahnPoly_self]
  simp_rw [eval_C, ← sum_mul]; rw [sum_hahnWeight (ξ + n) (η + n) (N - n), hahnNormSq_def]
  have hNf : (N ! : K) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
  have hnxf : ((N - n)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (N - n).factorial_ne_zero
  have hNn := ascPochhammer_eval_neg_natCast_ne_zero_of_le (K := K) hn
  have hdesc : (ascPochhammer K n).eval (-(N : K)) * ((N - n)! : K) =
      (-1 : K) ^ n * (N ! : K) := by
    rw [ascPochhammer_eval_neg_natCast_eq, mul_assoc, mul_assoc]; congr 1; rw [← mul_assoc]
    exact_mod_cast (by rw [mul_comm (n !), Nat.choose_mul_factorial_mul_factorial hn])
  rw [show ξ + (n : K) + (η + (n : K)) + 2 = 2 * (n : K) + ξ + η + 2 by ring]
  field_simp [hξ, hNn, hNf, hnxf]
  have hpow : (-1 : K) ^ n * ((-1 : K) ^ n * (N ! : K)) = (N ! : K) := by
    rw [← mul_assoc, ← mul_pow]; norm_num
  rw [← hpow, ← hdesc]; ring

end Orthogonality

/-! ### Section 5: Christoffel Transform and Christoffel–Darboux Expansion in `K[X]` -/

section Christoffel

variable {K : Type*} [Field K] [CharZero K]

/-- Closed-form boundary evaluation at `-ξ`: for `m ≤ N` and `(ξ)_m ≠ 0`,
`H_m(-ξ; ξ - 1, η, N) = (-1)^m (N + ξ + η + 1)_m / (-N)_m`. -/
theorem eval_neg_hahnPoly_sub_one (ξ η : K) {N m : ℕ} (hm : m ≤ N)
    (hξ : (ascPochhammer K m).eval ξ ≠ 0) :
    (hahnPoly (ξ - 1) η N m).eval (-ξ) =
      (-1 : K) ^ m * (ascPochhammer K m).eval ((N : K) + ξ + η + 1) /
        (ascPochhammer K m).eval (-(N : K)) := by
  have hNm : (ascPochhammer K m).eval (-(N : K)) ≠ 0 :=
    ascPochhammer_eval_neg_natCast_ne_zero_of_le hm
  rw [eval_hahnPoly, eq_div_iff hNm, sum_mul]
  have hchu := sum_choose_neg_one_pow_ascPochhammer (-(N : K) - (m : K) - ξ - η) (-(N : K)) m
  have harg1 : -(N : K) - (-(N : K) - (m : K) - ξ - η) = (m : K) + (ξ - 1) + η + 1 := by ring
  have harg2 : (ascPochhammer K m).eval (-(N : K) - (m : K) - ξ - η) =
      (-1 : K) ^ m * (ascPochhammer K m).eval ((N : K) + ξ + η + 1) := by
    rw [show -(N : K) - (m : K) - ξ - η = 1 - ((N : K) + ξ + η + 1) - (m : K) by ring,
      Hypergeometric.ascPochhammer_eval_one_sub_sub_nat]
  rw [harg1, harg2] at hchu; rw [← hchu]; refine sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hkf : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hNk := Hypergeometric.ascPochhammer_eval_ne_zero_of_le hkm hNm
  have hξk := Hypergeometric.ascPochhammer_eval_ne_zero_of_le hkm hξ
  have hneg_m : (ascPochhammer K k).eval (-(m : K)) =
      (-1 : K) ^ k * (m.choose k : K) * (k ! : K) := by
    rw [ascPochhammer_eval_neg_natCast_eq]; ring
  have hsplitN : (ascPochhammer K m).eval (-(N : K)) =
      (ascPochhammer K k).eval (-(N : K)) *
        (ascPochhammer K (m - k)).eval (-(N : K) + (k : K)) := by
    rw [← Hypergeometric.ascPochhammer_eval_add, Nat.add_sub_of_le hkm]
  rw [neg_neg, sub_add_cancel, hneg_m, hsplitN]; field_simp [hkf, hNk, hξk]

private lemma christoffel_coeff_top (ξ η : K) {N k : ℕ} (hk : k < N)
    (hξ : (ascPochhammer K (k + 1)).eval ξ ≠ 0) :
    (2 * (k : K) + ξ + η + 1) * (-hahnCoeff ξ η N k k) =
      ξ * (-((N : K) - (k : K)) * hahnCoeff (ξ - 1) η N (k + 1) (k + 1)) := by
  have hξ1 : (ascPochhammer K k).eval (ξ + 1) ≠ 0 :=
    right_ne_zero_of_mul (Hypergeometric.ascPochhammer_eval_succ_left k ξ ▸ hξ)
  have hNk1 := ascPochhammer_eval_neg_natCast_ne_zero_of_le (K := K) (Nat.succ_le_of_lt hk)
  have hNk := Hypergeometric.ascPochhammer_eval_ne_zero_of_le (Nat.le_succ k) hNk1
  have hkf : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hk1f : ((k + 1)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero
  have hrelξ : (ascPochhammer K (k + 1)).eval ((ξ - 1) + 1) =
      ξ * (ascPochhammer K k).eval (ξ + 1) := by
    rw [sub_add_cancel, Hypergeometric.ascPochhammer_eval_succ_left]
  have hrelN : (ascPochhammer K (k + 1)).eval (-(N : K)) =
      (ascPochhammer K k).eval (-(N : K)) * (-((N : K) - (k : K))) := by
    rw [ascPochhammer_succ_eval]; congr 1; ring
  have hneg_k : (ascPochhammer K k).eval (-(k : K)) = (-1 : K) ^ k * (k ! : K) := by
    rw [ascPochhammer_eval_neg_natCast_eq, Nat.choose_self, Nat.cast_one, mul_one]
  have hneg_k1 : (ascPochhammer K (k + 1)).eval (-((k + 1 : ℕ) : K)) =
      (-1 : K) ^ (k + 1) * ((k + 1)! : K) := by
    rw [ascPochhammer_eval_neg_natCast_eq, Nat.choose_self, Nat.cast_one, mul_one]
  have hmid_k1 : (ascPochhammer K (k + 1)).eval (((k + 1 : ℕ) : K) + (ξ - 1) + η + 1) =
      (ascPochhammer K k).eval ((k : K) + ξ + η + 1) * (2 * (k : K) + ξ + η + 1) := by
    rw [show ((k + 1 : ℕ) : K) + (ξ - 1) + η + 1 = (k : K) + ξ + η + 1 by push_cast; ring,
      ascPochhammer_succ_eval]; congr 1; ring
  have hfac : ((k + 1)! : K) = ((k + 1 : ℕ) : K) * (k ! : K) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  dsimp only [hahnCoeff]
  rw [hneg_k, hneg_k1, hmid_k1, hrelN, hrelξ, mul_neg, neg_mul, mul_neg]; congr 1
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero hkf hNk) hξ1)
      (mul_ne_zero (mul_ne_zero hk1f (hrelN ▸ hNk1))
        (hrelξ ▸ (show (ascPochhammer K (k + 1)).eval ((ξ - 1) + 1) ≠ 0 by rwa [sub_add_cancel]))),
    hfac, pow_succ]; ring

private lemma christoffel_coeff_mid (ξ η : K) {N n k : ℕ} (hn : n < N) (hk : k < n)
    (hξ : (ascPochhammer K (n + 1)).eval ξ ≠ 0) :
    (2 * (n : K) + ξ + η + 1) * (hahnCoeff ξ η N n (k + 1) * (ξ + (k + 1 : ℕ)) -
        hahnCoeff ξ η N n k) =
      ξ * (-((N : K) - (n : K)) * hahnCoeff (ξ - 1) η N (n + 1) (k + 1) +
        ((N : K) + (n : K) + ξ + η + 1) * hahnCoeff (ξ - 1) η N n (k + 1)) := by
  have hξ1 : (ascPochhammer K n).eval (ξ + 1) ≠ 0 :=
    right_ne_zero_of_mul (Hypergeometric.ascPochhammer_eval_succ_left n ξ ▸ hξ)
  have hNn1 := ascPochhammer_eval_neg_natCast_ne_zero_of_le (K := K) (Nat.succ_le_of_lt hn)
  have hkf : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hk1f : ((k + 1)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero
  have hNk1 := Hypergeometric.ascPochhammer_eval_ne_zero_of_le (by omega : k + 1 ≤ n + 1) hNn1
  have hNk := Hypergeometric.ascPochhammer_eval_ne_zero_of_le (Nat.le_succ k) hNk1
  have hξk1 := Hypergeometric.ascPochhammer_eval_ne_zero_of_le (by omega : k + 1 ≤ n + 1) hξ
  have hξk := Hypergeometric.ascPochhammer_eval_ne_zero_of_le hk.le hξ1
  have hξ1k1 := Hypergeometric.ascPochhammer_eval_ne_zero_of_le hk hξ1
  have hrelξ := Hypergeometric.ascPochhammer_eval_succ_left k ξ
  have hrelN := ascPochhammer_succ_eval k (-(N : K))
  have hrelξ1 := ascPochhammer_succ_eval k (ξ + 1)
  have hfac : ((k + 1)! : K) = ((k + 1 : ℕ) : K) * (k ! : K) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hneg_n := ascPochhammer_succ_eval k (-(n : K))
  have hneg_n1 : (ascPochhammer K (k + 1)).eval (-((n + 1 : ℕ) : K)) =
      -((n + 1 : ℕ) : K) * (ascPochhammer K k).eval (-(n : K)) := by
    rw [Hypergeometric.ascPochhammer_eval_succ_left]; congr 2; push_cast; ring
  have hmid_n := ascPochhammer_succ_eval k ((n : K) + ξ + η + 1)
  have hmid_n1 : (ascPochhammer K (k + 1)).eval (((n + 1 : ℕ) : K) + (ξ - 1) + η + 1) =
      (ascPochhammer K k).eval ((n : K) + ξ + η + 1) * ((n : K) + ξ + η + 1 + (k : K)) := by
    rw [show ((n + 1 : ℕ) : K) + (ξ - 1) + η + 1 = (n : K) + ξ + η + 1 by push_cast; ring,
      ascPochhammer_succ_eval]
  have hmid_sub : (ascPochhammer K (k + 1)).eval ((n : K) + (ξ - 1) + η + 1) =
      ((n : K) + ξ + η) * (ascPochhammer K k).eval ((n : K) + ξ + η + 1) := by
    rw [show (n : K) + (ξ - 1) + η + 1 = (n : K) + ξ + η by ring,
      Hypergeometric.ascPochhammer_eval_succ_left]
  have hNnk : -(N : K) + (k : K) ≠ 0 := right_ne_zero_of_mul (hrelN ▸ hNk1)
  have hξ0 : ξ ≠ 0 := left_ne_zero_of_mul (hrelξ ▸ hξk1)
  have hξk1' : ξ + 1 + (k : K) ≠ 0 := right_ne_zero_of_mul (hrelξ1 ▸ hξ1k1)
  dsimp only [hahnCoeff]
  rw [sub_add_cancel, hneg_n, hneg_n1, hmid_n, hmid_n1, hmid_sub, hrelN, hrelξ, hrelξ1, hfac]
  field_simp [hkf, hk1f, hNk, hNnk, hξ0, hξk, hξk1']; push_cast; ring

private lemma hahnPoly_christoffel_cleared (ξ η : K) {N n : ℕ} (hn : n < N)
    (hξ : (ascPochhammer K (n + 1)).eval ξ ≠ 0) :
    C (2 * (n : K) + ξ + η + 1) * ((X + C ξ) * hahnPoly ξ η N n) =
      C ξ * (-C ((N : K) - (n : K)) * hahnPoly (ξ - 1) η N (n + 1) +
        C ((N : K) + (n : K) + ξ + η + 1) * hahnPoly (ξ - 1) η N n) := by
  let P : ℕ → K[X] := fun k ↦ (ascPochhammer K k).comp (-X)
  have hbasis_mul : ∀ k : ℕ, (X + C ξ) * P k = C (ξ + (k : K)) * P k - P (k + 1) := fun k ↦ by
    have hsucc : P (k + 1) = P k * (-X + C (k : K)) := by
      dsimp only [P]
      rw [ascPochhammer_succ_right, mul_comp, add_comp, X_comp, natCast_comp, C_eq_natCast]
    rw [hsucc, map_add]; ring
  have hLHS : C (2 * (n : K) + ξ + η + 1) * ((X + C ξ) * hahnPoly ξ η N n) =
      ∑ m ∈ range (n + 2),
        C ((2 * (n : K) + ξ + η + 1) * (hahnCoeff ξ η N n m * (ξ + (m : K)) -
          if m = 0 then 0 else hahnCoeff ξ η N n (m - 1))) * P m := by
    rw [hahnPoly_eq_sum_hahnCoeff, mul_sum]
    have hm : ∀ k ∈ range (n + 1), (X + C ξ) * (C (hahnCoeff ξ η N n k) * P k) =
          C (hahnCoeff ξ η N n k * (ξ + (k : K))) * P k - C (hahnCoeff ξ η N n k) * P (k + 1) :=
      fun k _ ↦ by rw [mul_left_comm, hbasis_mul k, mul_sub, ← mul_assoc, ← map_mul]
    rw [sum_congr rfl hm, sum_sub_distrib, mul_sub, mul_sum, mul_sum]
    have h1 : ∑ k ∈ range (n + 1),
          C (2 * (n : K) + ξ + η + 1) * (C (hahnCoeff ξ η N n k * (ξ + (k : K))) * P k) =
        ∑ m ∈ range (n + 2),
          C (2 * (n : K) + ξ + η + 1) * C (hahnCoeff ξ η N n m * (ξ + (m : K))) * P m := by
      rw [sum_range_succ _ (n + 1)]
      have hz : hahnCoeff ξ η N n (n + 1) = 0 := by
        simp [hahnCoeff, ascPochhammer_eval_neg_natCast_of_lt (Nat.lt_succ_self n)]
      simp only [hz, zero_mul, map_zero, mul_zero, add_zero]
      exact sum_congr rfl fun k _ ↦ by ring
    have h2 : ∑ k ∈ range (n + 1),
          C (2 * (n : K) + ξ + η + 1) * (C (hahnCoeff ξ η N n k) * P (k + 1)) =
        ∑ m ∈ range (n + 2), C (2 * (n : K) + ξ + η + 1) *
          (if m = 0 then 0 else C (hahnCoeff ξ η N n (m - 1))) * P m := by
      symm; rw [sum_range_succ' _ (n + 1)]
      simp only [↓reduceIte, mul_zero, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, Nat.add_sub_cancel]
      exact sum_congr rfl fun k _ ↦ by ring
    rw [h1, h2, ← sum_sub_distrib]; refine sum_congr rfl fun m _ ↦ ?_
    cases m with
    | zero => simp [map_mul]
    | succ j =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        ← sub_mul, ← map_mul, ← map_sub]
      congr 2; ring
  have hRHS : C ξ * (-C ((N : K) - (n : K)) * hahnPoly (ξ - 1) η N (n + 1) +
        C ((N : K) + (n : K) + ξ + η + 1) * hahnPoly (ξ - 1) η N n) =
      ∑ m ∈ range (n + 2),
        C (ξ * (-((N : K) - (n : K)) * hahnCoeff (ξ - 1) η N (n + 1) m +
          ((N : K) + (n : K) + ξ + η + 1) * hahnCoeff (ξ - 1) η N n m)) * P m := by
    rw [hahnPoly_eq_sum_hahnCoeff, hahnPoly_eq_sum_hahnCoeff, mul_sum, mul_sum]
    have hRn : ∑ k ∈ range (n + 1),
          C ((N : K) + (n : K) + ξ + η + 1) * (C (hahnCoeff (ξ - 1) η N n k) * P k) =
        ∑ m ∈ range (n + 2),
          C ((N : K) + (n : K) + ξ + η + 1) * C (hahnCoeff (ξ - 1) η N n m) * P m := by
      rw [sum_range_succ _ (n + 1)]
      have hz : hahnCoeff (ξ - 1) η N n (n + 1) = 0 := by
        simp [hahnCoeff, ascPochhammer_eval_neg_natCast_of_lt (Nat.lt_succ_self n)]
      simp only [hz, map_zero, mul_zero, zero_mul, add_zero]
      exact sum_congr rfl fun k _ ↦ by ring
    rw [hRn, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_; simp only [map_add, map_mul, map_neg]; ring
  rw [hLHS, hRHS]; refine sum_congr rfl fun m hm ↦ ?_
  have hmn1 : m ≤ n + 1 := Nat.lt_succ_iff.mp (mem_range.mp hm); congr 2
  cases m with
  | zero => simp [hahnCoeff]; ring
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ hmn1) with rfl | hklt
    · have hz : hahnCoeff ξ η N k (k + 1) = 0 := by
        simp [hahnCoeff, ascPochhammer_eval_neg_natCast_of_lt (Nat.lt_succ_self k)]
      have hz' : hahnCoeff (ξ - 1) η N k (k + 1) = 0 := by
        simp [hahnCoeff, ascPochhammer_eval_neg_natCast_of_lt (Nat.lt_succ_self k)]
      rw [hz, hz', zero_mul, zero_sub, mul_zero, add_zero]; exact christoffel_coeff_top ξ η hn hξ
    · exact christoffel_coeff_mid ξ η hn hklt hξ

/-- **Christoffel transform** for discrete Hahn polynomials in `K[X]`:
for `n < N`, `(ξ)_{n + 1} ≠ 0`, and `(n + ξ + η + 1)_{n + 1} ≠ 0`,
`(X + ξ) H_n(X; ξ, η, N)` equals
`(κ_{n + 1}(ξ - 1, η, N) / κ_n(ξ, η, N)) * (H_{n + 1}(X; ξ - 1, η, N) - W_n H_n(X; ξ - 1, η, N))`,
where `W_n = (N + n + ξ + η + 1) / (N - n)`. -/
theorem hahnPoly_christoffel (ξ η : K) {N n : ℕ} (hn : n < N)
    (hξ : (ascPochhammer K (n + 1)).eval ξ ≠ 0)
    (hκ : (ascPochhammer K (n + 1)).eval ((n : K) + ξ + η + 1) ≠ 0) :
    (X + C ξ) * hahnPoly ξ η N n =
      C (hahnMonicFactor (ξ - 1) η N (n + 1) / hahnMonicFactor ξ η N n) *
        (hahnPoly (ξ - 1) η N (n + 1) -
          C (((N : K) + (n : K) + ξ + η + 1) / ((N : K) - (n : K))) *
            hahnPoly (ξ - 1) η N n) := by
  have h2n : 2 * (n : K) + ξ + η + 1 ≠ 0 := by
    have h := right_ne_zero_of_mul (ascPochhammer_succ_eval n ((n : K) + ξ + η + 1) ▸ hκ)
    rwa [show (n : K) + ξ + η + 1 + (n : K) = 2 * (n : K) + ξ + η + 1 by ring] at h
  have hκn := left_ne_zero_of_mul (ascPochhammer_succ_eval n ((n : K) + ξ + η + 1) ▸ hκ)
  have hξ1 : (ascPochhammer K n).eval (ξ + 1) ≠ 0 :=
    right_ne_zero_of_mul (Hypergeometric.ascPochhammer_eval_succ_left n ξ ▸ hξ)
  have hNn := ascPochhammer_eval_neg_natCast_ne_zero_of_le (K := K) hn.le
  have hNsub : (N : K) - (n : K) ≠ 0 := fun h0 ↦
    hn.ne (Nat.cast_injective (sub_eq_zero.mp h0).symm)
  have hκ_ratio : hahnMonicFactor (ξ - 1) η N (n + 1) / hahnMonicFactor ξ η N n =
      -((N : K) - (n : K)) * ξ / (2 * (n : K) + ξ + η + 1) := by
    have h1 : (ascPochhammer K (n + 1)).eval (-(N : K)) =
        (ascPochhammer K n).eval (-(N : K)) * (-((N : K) - (n : K))) := by
      rw [ascPochhammer_succ_eval]; congr 1; ring
    have h2 : (ascPochhammer K (n + 1)).eval ((ξ - 1) + 1) =
        ξ * (ascPochhammer K n).eval (ξ + 1) := by
      rw [sub_add_cancel, Hypergeometric.ascPochhammer_eval_succ_left]
    have h3 : (ascPochhammer K (n + 1)).eval (((n + 1 : ℕ) : K) + (ξ - 1) + η + 1) =
        (ascPochhammer K n).eval ((n : K) + ξ + η + 1) * (2 * (n : K) + ξ + η + 1) := by
      rw [show ((n + 1 : ℕ) : K) + (ξ - 1) + η + 1 = (n : K) + ξ + η + 1 by push_cast; ring,
        ascPochhammer_succ_eval]
      congr 1; ring
    rw [hahnMonicFactor_def, hahnMonicFactor_def, h1, h2, h3]; field_simp [hNn, hξ1, hκn, h2n]
  have hcleared := hahnPoly_christoffel_cleared ξ η hn hξ
  have hmul_inv : C (2 * (n : K) + ξ + η + 1)⁻¹ * C (2 * (n : K) + ξ + η + 1) = (1 : K[X]) := by
    rw [← map_mul, inv_mul_cancel₀ h2n, map_one]
  calc (X + C ξ) * hahnPoly ξ η N n
      = C (2 * (n : K) + ξ + η + 1)⁻¹ *
          (C (2 * (n : K) + ξ + η + 1) * ((X + C ξ) * hahnPoly ξ η N n)) := by
          rw [← mul_assoc, hmul_inv, one_mul]
    _ = C (2 * (n : K) + ξ + η + 1)⁻¹ *
          (C ξ * (-C ((N : K) - (n : K)) * hahnPoly (ξ - 1) η N (n + 1) +
            C ((N : K) + (n : K) + ξ + η + 1) * hahnPoly (ξ - 1) η N n)) := by rw [hcleared]
    _ = _ := by
          rw [hκ_ratio, mul_add, mul_sub, mul_add]
          have hA : C (2 * (n : K) + ξ + η + 1)⁻¹ * (C ξ *
                (-C ((N : K) - (n : K)) * hahnPoly (ξ - 1) η N (n + 1))) =
              C (-((N : K) - (n : K)) * ξ / (2 * (n : K) + ξ + η + 1)) *
                hahnPoly (ξ - 1) η N (n + 1) := by
            rw [← mul_assoc, ← mul_assoc, ← map_neg, ← map_mul, ← map_mul]
            congr 1; apply congrArg C; ring
          have hB : C (2 * (n : K) + ξ + η + 1)⁻¹ * (C ξ *
                (C ((N : K) + (n : K) + ξ + η + 1) * hahnPoly (ξ - 1) η N n)) =
              -(C (-((N : K) - (n : K)) * ξ / (2 * (n : K) + ξ + η + 1)) *
                (C (((N : K) + (n : K) + ξ + η + 1) / ((N : K) - (n : K))) *
                  hahnPoly (ξ - 1) η N n)) := by
            rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul,
              ← neg_mul, ← map_neg]
            congr 1; apply congrArg C; field_simp [h2n, hNsub]
          rw [hA, hB]; ring

/-- Whenever `(N + ξ + η + 1)_n ≠ 0`, the Christoffel shift ratio `W_n` equals the boundary
evaluation quotient `H_{n + 1}(-ξ; ξ - 1, η, N) / H_n(-ξ; ξ - 1, η, N)`. -/
theorem hahnPoly_christoffel_eval_ratio (ξ η : K) {N n : ℕ} (hn : n < N)
    (hξ : (ascPochhammer K (n + 1)).eval ξ ≠ 0)
    (hNξη : (ascPochhammer K n).eval ((N : K) + ξ + η + 1) ≠ 0) :
    ((N : K) + (n : K) + ξ + η + 1) / ((N : K) - (n : K)) =
      (hahnPoly (ξ - 1) η N (n + 1)).eval (-ξ) / (hahnPoly (ξ - 1) η N n).eval (-ξ) := by
  have hξn := Hypergeometric.ascPochhammer_eval_ne_zero_of_le (Nat.le_succ n) hξ
  rw [eval_neg_hahnPoly_sub_one ξ η (Nat.succ_le_of_lt hn) hξ,
    eval_neg_hahnPoly_sub_one ξ η hn.le hξn]
  have hNn := ascPochhammer_eval_neg_natCast_ne_zero_of_le (K := K) hn.le
  have hNsub : (N : K) - (n : K) ≠ 0 := fun h0 ↦
    hn.ne (Nat.cast_injective (sub_eq_zero.mp h0).symm)
  have hNneg : -((N : K) - (n : K)) ≠ 0 := neg_ne_zero.mpr hNsub
  have h1 : (ascPochhammer K (n + 1)).eval ((N : K) + ξ + η + 1) =
      (ascPochhammer K n).eval ((N : K) + ξ + η + 1) * ((N : K) + (n : K) + ξ + η + 1) := by
    rw [ascPochhammer_succ_eval]; congr 1; ring
  have h2 : (ascPochhammer K (n + 1)).eval (-(N : K)) =
      (ascPochhammer K n).eval (-(N : K)) * (-((N : K) - (n : K))) := by
    rw [ascPochhammer_succ_eval]; congr 1; ring
  rw [h1, h2, pow_succ]; field_simp [hNn, hNneg, hNξη]

private lemma hahnWeight_mul_xi_eq (ξ η : K) (N x : ℕ) :
    ξ * hahnWeight ξ η N x = ((x : K) + ξ) * hahnWeight (ξ - 1) η N x := by
  by_cases hx : x ≤ N
  · have hxf : (x ! : K) ≠ 0 := Nat.cast_ne_zero.mpr x.factorial_ne_zero
    have hnxf : ((N - x)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (N - x).factorial_ne_zero
    have hpx : ξ * (ascPochhammer K x).eval (ξ + 1) =
        (ascPochhammer K x).eval ξ * ((x : K) + ξ) := by
      rw [← Hypergeometric.ascPochhammer_eval_succ_left, ascPochhammer_succ_eval]; congr 1; ring
    rw [hahnWeight_def, ite_eq_left hx, hahnWeight_def, ite_eq_left hx, sub_add_cancel]
    field_simp [hxf, hnxf]; rw [hpx]; ring
  · have hlt : N < x := Nat.lt_of_not_ge hx
    rw [hahnWeight_eq_zero_of_lt _ _ hlt, hahnWeight_eq_zero_of_lt _ _ hlt, mul_zero, mul_zero]

/-- **Christoffel–Darboux expansion** for `H_n(X; ξ, η, N)` in `K[X]` over the shifted orthogonal
basis `{H_k(X; ξ - 1, η, N)}_{k = 0}^n`. -/
theorem hahnPoly_christoffelDarboux (ξ η : K) {N n : ℕ} (hn : n ≤ N)
    (hξ : (ascPochhammer K (n + 1)).eval ξ ≠ 0)
    (hκ : (ascPochhammer K n).eval ((n : K) + ξ + η + 1) ≠ 0)
    (hnorm : ∀ k ≤ n, hahnNormSq (ξ - 1) η N k ≠ 0)
    (hHn : (hahnPoly (ξ - 1) η N n).eval (-ξ) ≠ 0) :
    hahnPoly ξ η N n =
      C (hahnMonicFactor (ξ - 1) η N n * hahnNormSq (ξ - 1) η N n /
          (hahnMonicFactor ξ η N n * (hahnPoly (ξ - 1) η N n).eval (-ξ))) *
        ∑ k ∈ range (n + 1),
          C ((hahnPoly (ξ - 1) η N k).eval (-ξ) / hahnNormSq (ξ - 1) η N k) *
            hahnPoly (ξ - 1) η N k := by
  have hξn : (ascPochhammer K n).eval ξ ≠ 0 :=
    Hypergeometric.ascPochhammer_eval_ne_zero_of_le (Nat.le_succ n) hξ
  have hξ1 : (ascPochhammer K n).eval (ξ + 1) ≠ 0 :=
    right_ne_zero_of_mul (Hypergeometric.ascPochhammer_eval_succ_left n ξ ▸ hξ)
  have hdeg_sub : ∀ k ≤ n, (hahnPoly (ξ - 1) η N k).degree = (k : WithBot ℕ) := fun k hk ↦ by
    have hξk : (ascPochhammer K k).eval ((ξ - 1) + 1) ≠ 0 := by
      rw [sub_add_cancel]; exact Hypergeometric.ascPochhammer_eval_ne_zero_of_le hk hξn
    have hmidk : (ascPochhammer K k).eval ((k : K) + (ξ - 1) + η + 1) ≠ 0 := fun h0 ↦
      hnorm k hk (by rw [hahnNormSq_def, h0, mul_zero, zero_mul, zero_div])
    exact hahnPoly_degree (ξ - 1) η (le_trans hk hn) hξk hmidk
  obtain ⟨c, hc⟩ := exists_sum_C_mul_of_degree_le hdeg_sub (hahnPoly_degree_le ξ η N n)
  have hκ_sub : (ascPochhammer K n).eval ((n : K) + ξ + η) ≠ 0 := fun h0 ↦ hnorm n le_rfl (by
    rw [hahnNormSq_def, show (n : K) + (ξ - 1) + η + 1 = (n : K) + ξ + η by ring, h0, mul_zero,
      zero_mul, zero_div])
  have hκ_ne : hahnMonicFactor ξ η N n ≠ 0 := hahnMonicFactor_ne_zero ξ η hn hξ1 hκ
  have hcn : c n = hahnMonicFactor (ξ - 1) η N n / hahnMonicFactor ξ η N n := by
    have hcoeff := congrArg (fun p : K[X] ↦ p.coeff n) hc
    rw [finsetSum_coeff, sum_eq_single n] at hcoeff
    · rw [coeff_C_mul, coeff_hahnPoly_self, coeff_hahnPoly_self, sub_add_cancel,
        show (n : K) + (ξ - 1) + η + 1 = (n : K) + ξ + η by ring] at hcoeff
      have hNn := ascPochhammer_eval_neg_natCast_ne_zero_of_le (K := K) hn
      rw [hahnMonicFactor_def, hahnMonicFactor_def, sub_add_cancel,
        show (n : K) + (ξ - 1) + η + 1 = (n : K) + ξ + η by ring]
      rw [← mul_div_assoc] at hcoeff
      have hprod := (div_eq_div_iff (mul_ne_zero hNn hξ1) (mul_ne_zero hNn hξn)).mp hcoeff
      rw [eq_div_iff (div_ne_zero (mul_ne_zero hNn hξ1) hκ), ← mul_div_assoc,
        div_eq_div_iff hκ hκ_sub]; linear_combination -hprod
    · intro k hk hkn
      have hlt : k < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hk)) hkn
      rw [coeff_C_mul, coeff_eq_zero_of_degree_lt (by rw [hdeg_sub k hlt.le]; exact_mod_cast hlt),
        mul_zero]
    · simp
  let S : K := ∑ x ∈ range (N + 1), hahnWeight (ξ - 1) η N x * (hahnPoly ξ η N n).eval (x : K)
  have hck : ∀ k ≤ n, c k * hahnNormSq (ξ - 1) η N k = (hahnPoly (ξ - 1) η N k).eval (-ξ) * S := by
    intro k hk
    have hξk : (ascPochhammer K k).eval ((ξ - 1) + 1) ≠ 0 := by
      rw [sub_add_cancel]; exact Hypergeometric.ascPochhammer_eval_ne_zero_of_le hk hξn
    obtain ⟨Q, hQ⟩ := (X_sub_C_dvd_sub_C_eval : X - C (-ξ) ∣
      hahnPoly (ξ - 1) η N k - C ((hahnPoly (ξ - 1) η N k).eval (-ξ)))
    have hQeq : hahnPoly (ξ - 1) η N k =
        C ((hahnPoly (ξ - 1) η N k).eval (-ξ)) + (X + C ξ) * Q := by
      rw [show X + C ξ = X - C (-ξ) by simp, ← hQ]; ring
    have hQdeg : Q.degree < (n : WithBot ℕ) := by
      by_cases hQ0 : Q = 0
      · simp [hQ0]
      · have hmul_deg : ((X - C (-ξ)) * Q).degree ≤ (k : WithBot ℕ) := by
          rw [← hQ]; exact (degree_sub_le _ _).trans (max_le (hahnPoly_degree_le _ _ _ _)
            (degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le k))))
        rw [degree_mul, degree_X_sub_C, degree_eq_natDegree hQ0] at hmul_deg
        have hlt : 1 + Q.natDegree ≤ k := WithBot.coe_le_coe.mp hmul_deg
        have hqn : Q.natDegree < n :=
          Nat.lt_of_lt_of_le (Nat.lt_of_succ_le (by rw [add_comm] at hlt; exact hlt)) hk
        rw [degree_eq_natDegree hQ0]; exact WithBot.coe_lt_coe.mpr hqn
    have hpair_LHS : ∑ x ∈ range (N + 1), hahnWeight (ξ - 1) η N x *
          (hahnPoly ξ η N n).eval (x : K) * (hahnPoly (ξ - 1) η N k).eval (x : K) =
        (hahnPoly (ξ - 1) η N k).eval (-ξ) * S := by
      have hterm : ∀ x ∈ range (N + 1), hahnWeight (ξ - 1) η N x *
            (hahnPoly ξ η N n).eval (x : K) * (hahnPoly (ξ - 1) η N k).eval (x : K) =
          (hahnPoly (ξ - 1) η N k).eval (-ξ) * (hahnWeight (ξ - 1) η N x *
              (hahnPoly ξ η N n).eval (x : K)) +
            ξ * (hahnWeight ξ η N x * (hahnPoly ξ η N n).eval (x : K) * Q.eval (x : K)) := by
        intro x _
        have hev : (hahnPoly (ξ - 1) η N k).eval (x : K) =
            (hahnPoly (ξ - 1) η N k).eval (-ξ) + ((x : K) + ξ) * Q.eval (x : K) := by
          conv_lhs => rw [hQeq, eval_add, eval_C, eval_mul, eval_add, eval_X, eval_C]
        rw [hev]; linear_combination (hahnPoly ξ η N n).eval (x : K) * Q.eval (x : K) *
          (hahnWeight_mul_xi_eq ξ η N x).symm
      rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, ← mul_sum,
        sum_hahnWeight_mul_hahnPoly_mul_eval_eq_zero ξ η hn hξ1 hQdeg, mul_zero, add_zero]
    have hpair_RHS : ∑ x ∈ range (N + 1), hahnWeight (ξ - 1) η N x *
          (hahnPoly ξ η N n).eval (x : K) * (hahnPoly (ξ - 1) η N k).eval (x : K) =
        c k * hahnNormSq (ξ - 1) η N k := by
      have hsub : ∀ x : ℕ, (hahnPoly ξ η N n).eval (x : K) =
          ∑ j ∈ range (n + 1), c j * (hahnPoly (ξ - 1) η N j).eval (x : K) := fun x ↦ by
        conv_lhs => rw [hc, eval_finsetSum]
        exact sum_congr rfl fun j _ ↦ by rw [eval_mul, eval_C]
      simp_rw [hsub, mul_sum, sum_mul]; rw [sum_comm, sum_eq_single k]
      · simp_rw [← mul_assoc]
        have hpull : ∑ x ∈ range (N + 1), hahnWeight (ξ - 1) η N x * c k *
              (hahnPoly (ξ - 1) η N k).eval (x : K) * (hahnPoly (ξ - 1) η N k).eval (x : K) =
            c k * ∑ x ∈ range (N + 1), hahnWeight (ξ - 1) η N x *
              ((hahnPoly (ξ - 1) η N k).eval (x : K)) ^ 2 := by
          rw [mul_sum]; exact sum_congr rfl fun x _ ↦ by rw [sq]; ring
        rw [hpull, sum_hahnWeight_mul_hahnPoly_sq (ξ - 1) η (le_trans hk hn) hξk]
      · intro j hj hjk
        have hjN : j ≤ N := le_trans (Nat.lt_succ_iff.mp (mem_range.mp hj)) hn
        have hξj : (ascPochhammer K j).eval ((ξ - 1) + 1) ≠ 0 := by
          rw [sub_add_cancel]
          exact Hypergeometric.ascPochhammer_eval_ne_zero_of_le
            (Nat.lt_succ_iff.mp (mem_range.mp hj)) hξn
        have hpull : ∑ x ∈ range (N + 1), hahnWeight (ξ - 1) η N x *
              (c j * (hahnPoly (ξ - 1) η N j).eval (x : K)) *
                (hahnPoly (ξ - 1) η N k).eval (x : K) =
            c j * ∑ x ∈ range (N + 1), hahnWeight (ξ - 1) η N x *
              (hahnPoly (ξ - 1) η N j).eval (x : K) * (hahnPoly (ξ - 1) η N k).eval (x : K) := by
          rw [mul_sum]; exact sum_congr rfl fun x _ ↦ by ring
        rw [hpull, sum_hahnWeight_mul_hahnPoly_mul_eq_zero (ξ - 1) η hjN (le_trans hk hn) hjk hξj
          hξk, mul_zero]
      · exact fun hnot ↦ absurd (mem_range.mpr (Nat.lt_succ_of_le hk)) hnot
    exact hpair_RHS.symm.trans hpair_LHS
  have hS : S = c n * hahnNormSq (ξ - 1) η N n / (hahnPoly (ξ - 1) η N n).eval (-ξ) :=
    (eq_div_iff hHn).mpr (by rw [mul_comm]; exact (hck n le_rfl).symm)
  rw [hc, mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hck_eq : c k = (hahnMonicFactor (ξ - 1) η N n * hahnNormSq (ξ - 1) η N n /
      (hahnMonicFactor ξ η N n * (hahnPoly (ξ - 1) η N n).eval (-ξ))) *
      ((hahnPoly (ξ - 1) η N k).eval (-ξ) / hahnNormSq (ξ - 1) η N k) := by
    have hnormk := hnorm k hkn; have h1 := hck k hkn
    rw [hS, hcn, ← eq_div_iff hnormk] at h1; rw [h1]; ring
  rw [hck_eq, ← mul_assoc, ← map_mul]

end Christoffel

/-! ### Section 6: Concrete Non-Vacuity and Sharpness Witnesses over `ℚ` -/

section Witnesses

private lemma hahnPoly_witness_xi2_ne_zero : (ascPochhammer ℚ 2).eval ((1 / 2 : ℚ) + 1) ≠ 0 := by
  rw [ascPochhammer_succ_eval, ascPochhammer_one, eval_X]; norm_num

/-- Concrete non-vacuity witness over `ℚ` (`N = 2`, `ξ = 1 / 2`, `η = 1 / 3`):
exact degree-`1` and degree-`2` formulas, discrete orthogonality `⟨H_1, H_2⟩ = 0`, and exact
squared norm `‖H_2‖² = 9338 / 1215 = hahnNormSq (1 / 2) (1 / 3) 2 2`. -/
theorem hahnPoly_witness_ortho_rat :
    hahnPoly (1 / 2 : ℚ) (1 / 3) 2 1 = 1 - C (17 / 18) * X ∧
      (hahnPoly (1 / 2 : ℚ) (1 / 3) 2 2).natDegree = 2 ∧
      ∑ x ∈ range 3, hahnWeight (1 / 2 : ℚ) (1 / 3) 2 x *
          (hahnPoly (1 / 2 : ℚ) (1 / 3) 2 1).eval (x : ℚ) *
          (hahnPoly (1 / 2 : ℚ) (1 / 3) 2 2).eval (x : ℚ) = 0 ∧
      ∑ x ∈ range 3, hahnWeight (1 / 2 : ℚ) (1 / 3) 2 x *
          ((hahnPoly (1 / 2 : ℚ) (1 / 3) 2 2).eval (x : ℚ)) ^ 2 = 9338 / 1215 := by
  have hξη2 : (ascPochhammer ℚ 2).eval ((2 : ℚ) + 1 / 2 + 1 / 3 + 1) ≠ 0 := by
    rw [ascPochhammer_succ_eval, ascPochhammer_one, eval_X]; norm_num
  refine ⟨by rw [hahnPoly_one]; norm_num, hahnPoly_natDegree (1 / 2 : ℚ) (1 / 3) (le_refl 2)
    hahnPoly_witness_xi2_ne_zero hξη2, sum_hahnWeight_mul_hahnPoly_mul_eq_zero (1 / 2 : ℚ) (1 / 3)
    (by omega) (le_refl 2) (by omega) (by simp; norm_num) hahnPoly_witness_xi2_ne_zero, ?_⟩
  rw [sum_hahnWeight_mul_hahnPoly_sq (1 / 2 : ℚ) (1 / 3) (le_refl 2) hahnPoly_witness_xi2_ne_zero,
    hahnNormSq_def]
  simp only [ascPochhammer_succ_eval, ascPochhammer_one, eval_X]; norm_num

/-- Concrete pole-free degree-drop sharpness witnesses over `ℚ` (`n ≤ N = 2`, `(ξ + 1)_n ≠ 0`):
at `n = 1, η = -5 / 2`, `H_1 = 1` (`degree ≠ 1`); at `n = 2, η = -9 / 2`, `H_2 = 1 + (2 / 3) X`
(`degree = 1 ≠ 2`). -/
theorem not_hahnPoly_degree_witness_rat :
    hahnPoly (1 / 2 : ℚ) (-5 / 2) 2 1 = 1 ∧ (hahnPoly (1 / 2 : ℚ) (-5 / 2) 2 1).degree ≠ 1 ∧
      hahnPoly (1 / 2 : ℚ) (-9 / 2) 2 2 = 1 + C (2 / 3 : ℚ) * X ∧
      (hahnPoly (1 / 2 : ℚ) (-9 / 2) 2 2).degree = 1 ∧
      (hahnPoly (1 / 2 : ℚ) (-9 / 2) 2 2).degree ≠ 2 := by
  have hdeg2 := hahnPoly_degree_of_add_eq_neg_natCast (1 / 2 : ℚ) (-9 / 2) (N := 2) (n := 2)
    (m := 1) (by omega) (by omega) hahnPoly_witness_xi2_ne_zero (by norm_num)
  refine ⟨by rw [hahnPoly_one]; norm_num, (hahnPoly_degree_lt_of_pochhammer_eq_zero (1 / 2 : ℚ)
    (-5 / 2) (by omega) (by simp; norm_num) (by simp; norm_num)).ne, ?_, hdeg2,
    by rw [hdeg2]; decide⟩
  rw [hahnPoly_def, sum_range_succ, sum_range_succ, sum_range_one]
  simp only [ascPochhammer_succ_right, ascPochhammer_zero, eval_mul, eval_add, eval_one, eval_X,
    eval_natCast, mul_comp, add_comp, one_comp, X_comp, natCast_comp, Nat.factorial_zero,
    Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat]; norm_num

end Witnesses

end Polynomial
