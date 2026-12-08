module

public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Normalized Spherical Gegenbauer Polynomials, Addition Formula, and Projected Kernels

Develops Musin's normalized spherical Gegenbauer polynomials $P_\ell^{(D)} \in K[X]$, their
homogeneous recurrences $K_\ell^{(D)}(z, \eta, \eta')$, the spherical harmonic addition formula
on unit spheres in dimension $D \ge 2$, Schoenberg positive semidefiniteness, and Musin's
projected Gegenbauer kernels $K_{\ell, W}(x, y)$ with Gram-inverse projection formulas, low-degree
sum-of-squares identities, general positivity, and sharpness witnesses.

## Main declarations

* `Polynomial.sphericalGegenbauerPoly` (`_def`, `_zero`, `_one`, `_add_two`, `_two`,
  `map_sphericalGegenbauerPoly`, `eval_one_sphericalGegenbauerPoly`,
  `natDegree_sphericalGegenbauerPoly_le`, `natDegree_sphericalGegenbauerPoly`,
  `sphericalGegenbauerPoly_comp_neg_X`, `sphericalGegenbauerPoly_eval_neg`,
  `sphericalGegenbauerPoly_eq_sum`, `sphericalGegenbauerPoly_two_dim_eq_chebyshevT`,
  `sphericalGegenbauerPoly_eq_C_mul_gegenbauerPoly`, `sphericalGegenbauerPoly_ode`,
  `sphericalGegenbauerPoly_three_two`, `sphericalGegenbauerPoly_two_two`).
* `Polynomial.homogSphericalGegenbauer` (`_def`, `_zero`, `_one`, `_add_two`, `_two`, `_symm`,
  `map_homogSphericalGegenbauer`, `homogSphericalGegenbauer_diag`,
  `homogSphericalGegenbauer_mul_sq`, `homogSphericalGegenbauer_eq_zero_of_zero_mul`,
  `homogSphericalGegenbauer_eq_mul_eval`, `homogSphericalGegenbauer_eq_sqrt_pow_mul_eval`,
  `homogSphericalGegenbauer_eq_sum`).
* `InnerProductSpace.zonalHarmonic_apply_eq_finrank_mul_sphericalGegenbauerPoly`,
  `InnerProductSpace.sum_sphericalGegenbauerPoly_nonneg`,
  `InnerProductSpace.projectedGegenbauerKernel` (`_def`, `_zero`, `_one`, `_two`, `_symm`,
  `_eq_zero_of_starProjection_eq_zero_left`, `_eq_zero_of_starProjection_eq_zero_right`,
  `_eq_norm_pow_mul_eval`), `InnerProductSpace.gram_posDef_of_linearIndependent`,
  `InnerProductSpace.isUnit_gram_of_linearIndependent`,
  `InnerProductSpace.inner_starProjection_orthogonal_eq_sub_dotProduct_inv`,
  `InnerProductSpace.norm_sq_starProjection_orthogonal_eq_sub_dotProduct_inv`,
  `InnerProductSpace.sum_projectedGegenbauerKernel_zero`,
  `InnerProductSpace.sum_projectedGegenbauerKernel_one`,
  `InnerProductSpace.sum_projectedGegenbauerKernel_two`,
  `InnerProductSpace.sum_projectedGegenbauerKernel_nonneg`,
  `InnerProductSpace.posSemidef_projectedGegenbauerKernel`,
  `InnerProductSpace.exists_neg_sum_sphericalGegenbauerPoly_off_sphere`,
  `InnerProductSpace.harmonicSubmodule_fin_one_eq_bot`,
  `InnerProductSpace.exists_neg_sum_homogSphericalGegenbauer_of_lt_finrank`.
-/

@[expose] public section

noncomputable section

open Finset

namespace Polynomial

section SphericalGegenbauer

/-- The normalized spherical Gegenbauer polynomial $P_\ell^{(D)}(X) \in K[X]$ in ambient
dimension `D` over a characteristic-zero field `K`, defined by Musin's normalized three-term
recurrence so that $P_\ell^{(D)}(1) = 1$ for all $D \ge 2$. -/
def sphericalGegenbauerPoly (K : Type*) [Field K] [CharZero K] (D : ℕ) : ℕ → K[X]
  | 0 => 1
  | 1 => X
  | k + 2 =>
      C ((2 * (k : K) + (D : K)) / ((k : K) + (D : K) - 1)) * X *
        sphericalGegenbauerPoly K D (k + 1) -
      C (((k : K) + 1) / ((k : K) + (D : K) - 1)) * sphericalGegenbauerPoly K D k

variable (K : Type*) [Field K] [CharZero K]

private lemma denom_ne_zero {D : ℕ} (hD : 2 ≤ D) (k : ℕ) : ((k : K) + (D : K) - 1) ≠ 0 := by
  rw [show (k : K) + (D : K) - 1 = ((k + D - 1 : ℕ) : K) by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]]
  exact Nat.cast_ne_zero.mpr (by omega)

/-- Definitional case split of `Polynomial.sphericalGegenbauerPoly`. -/
theorem sphericalGegenbauerPoly_def (D l : ℕ) :
    sphericalGegenbauerPoly K D l =
      match l with
      | 0 => 1
      | 1 => X
      | k + 2 =>
          C ((2 * (k : K) + (D : K)) / ((k : K) + (D : K) - 1)) * X *
            sphericalGegenbauerPoly K D (k + 1) -
          C (((k : K) + 1) / ((k : K) + (D : K) - 1)) * sphericalGegenbauerPoly K D k := by
  rcases l with _ | _ | k <;> rfl

@[simp, grind =]
theorem sphericalGegenbauerPoly_zero (D : ℕ) : sphericalGegenbauerPoly K D 0 = 1 := rfl

@[simp, grind =]
theorem sphericalGegenbauerPoly_one (D : ℕ) : sphericalGegenbauerPoly K D 1 = X := rfl

/-- Three-term recurrence defining `sphericalGegenbauerPoly K D (k + 2)`. -/
theorem sphericalGegenbauerPoly_add_two (D k : ℕ) :
    sphericalGegenbauerPoly K D (k + 2) =
      C ((2 * (k : K) + (D : K)) / ((k : K) + (D : K) - 1)) * X *
        sphericalGegenbauerPoly K D (k + 1) -
      C (((k : K) + 1) / ((k : K) + (D : K) - 1)) * sphericalGegenbauerPoly K D k := rfl

/-- Explicit degree-two formula `P_2^{(D)}(X) = (D * X^2 - 1) * (D - 1)⁻¹`. -/
theorem sphericalGegenbauerPoly_two (D : ℕ) :
    sphericalGegenbauerPoly K D 2 = (C (D : K) * X ^ 2 - 1) * C (((D : K) - 1)⁻¹) := by
  rw [sphericalGegenbauerPoly_add_two, sphericalGegenbauerPoly_one, sphericalGegenbauerPoly_zero]
  simp only [Nat.cast_zero, mul_zero, zero_add, mul_one, div_eq_mul_inv, map_mul, one_mul]; ring

/-- Functoriality of `sphericalGegenbauerPoly` under ring homomorphisms. -/
@[simp]
theorem map_sphericalGegenbauerPoly {L : Type*} [Field L] [CharZero L]
    (f : K →+* L) (D l : ℕ) :
    (sphericalGegenbauerPoly K D l).map f = sphericalGegenbauerPoly L D l := by
  induction l using Nat.strongRecOn with | ind l ih =>
  match l with
  | 0 | 1 => simp
  | k + 2 =>
    rw [sphericalGegenbauerPoly_add_two, sphericalGegenbauerPoly_add_two]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      ih (k + 1) (by omega), ih k (by omega), map_div₀, map_sub, map_add, map_mul, map_natCast,
      map_ofNat, map_one]

/-- Normalization at `1`: `(sphericalGegenbauerPoly K D l).eval 1 = 1` for `2 ≤ D`. -/
@[simp, grind =]
theorem eval_one_sphericalGegenbauerPoly {D : ℕ} (hD : 2 ≤ D) (l : ℕ) :
    (sphericalGegenbauerPoly K D l).eval 1 = 1 := by
  induction l using Nat.strongRecOn with | ind l ih =>
  match l with
  | 0 | 1 => simp
  | k + 2 =>
    rw [sphericalGegenbauerPoly_add_two, eval_sub, eval_mul, eval_mul, eval_C, eval_X, eval_mul,
      eval_C, ih (k + 1) (by omega), ih k (by omega)]
    field_simp [denom_ne_zero K hD k]; ring

/-- Degree upper bound `(sphericalGegenbauerPoly K D l).natDegree ≤ l`. -/
theorem natDegree_sphericalGegenbauerPoly_le (D l : ℕ) :
    (sphericalGegenbauerPoly K D l).natDegree ≤ l := by
  induction l using Nat.strongRecOn with | ind l ih =>
  match l with
  | 0 | 1 => simp
  | k + 2 =>
    rw [sphericalGegenbauerPoly_add_two]
    refine (natDegree_sub_le _ _).trans (max_le ?_ (natDegree_mul_le.trans
      ((add_le_add (natDegree_C _).le (ih k (by omega))).trans (by omega))))
    have h1 : (C ((2 * (k : K) + (D : K)) / ((k : K) + (D : K) - 1)) * X).natDegree ≤ 1 :=
      natDegree_mul_le.trans (by simp)
    exact natDegree_mul_le.trans ((add_le_add h1 (ih (k + 1) (by omega))).trans (by omega))

/-- Exact degree `(sphericalGegenbauerPoly K D l).natDegree = l` for `2 ≤ D`. -/
theorem natDegree_sphericalGegenbauerPoly {D : ℕ} (hD : 2 ≤ D) (l : ℕ) :
    (sphericalGegenbauerPoly K D l).natDegree = l := by
  suffices h : (sphericalGegenbauerPoly K D l).coeff l ≠ 0 from
    le_antisymm (natDegree_sphericalGegenbauerPoly_le K D l) (le_natDegree_of_ne_zero h)
  induction l using Nat.strongRecOn with | ind l ih =>
  match l with
  | 0 | 1 => simp
  | k + 2 =>
    rw [sphericalGegenbauerPoly_add_two, coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_sphericalGegenbauerPoly_le K D k) (by omega)), mul_zero,
      sub_zero, mul_assoc, coeff_C_mul, coeff_X_mul]
    have hnum : (2 * (k : K) + (D : K)) ≠ 0 := by
      rw [show 2 * (k : K) + (D : K) = ((2 * k + D : ℕ) : K) by push_cast; ring]
      exact Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero (div_ne_zero hnum (denom_ne_zero K hD k)) (ih (k + 1) (by omega))

/-- Parity symmetry `P_l^{(D)}(-X) = (-1)^l • P_l^{(D)}(X)` in `K[X]`. -/
theorem sphericalGegenbauerPoly_comp_neg_X (D l : ℕ) :
    (sphericalGegenbauerPoly K D l).comp (-X) = (-1 : K) ^ l • sphericalGegenbauerPoly K D l := by
  induction l using Nat.strongRecOn with | ind l ih =>
  match l with
  | 0 | 1 => simp
  | k + 2 =>
    rw [sphericalGegenbauerPoly_add_two, sub_comp, mul_comp, mul_comp, mul_comp, C_comp, C_comp,
      X_comp, ih (k + 1) (by omega), ih k (by omega)]
    simp only [smul_eq_C_mul, pow_succ, map_mul, map_neg, map_one]; ring

/-- Pointwise parity symmetry `P_l^{(D)}(-t) = (-1)^l * P_l^{(D)}(t)`. -/
theorem sphericalGegenbauerPoly_eval_neg (D l : ℕ) (t : K) :
    (sphericalGegenbauerPoly K D l).eval (-t) =
      (-1 : K) ^ l * (sphericalGegenbauerPoly K D l).eval t := by
  simpa [eval_comp, smul_eq_mul] using congrArg (eval t) (sphericalGegenbauerPoly_comp_neg_X K D l)

omit [CharZero K] in
private lemma coeff_comp_neg_X (p : K[X]) (m : ℕ) :
    (p.comp (-X)).coeff m = (-1 : K) ^ m * p.coeff m := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, hp, hq, mul_add]
  | monomial n a =>
    rw [monomial_comp, show (-X : K[X]) ^ n = C ((-1 : K) ^ n) * X ^ n by
      rw [show (-X : K[X]) = C (-1 : K) * X by simp, mul_pow, ← map_pow], ← mul_assoc, ← map_mul,
      C_mul_X_pow_eq_monomial, coeff_monomial_apply, coeff_monomial_apply]
    split_ifs with h <;> [subst h; skip] <;> ring

/-- Even/odd parity coefficient expansion
`P_l^{(D)}(X) = ∑ j ∈ range (l / 2 + 1), C (coeff (l - 2 * j)) * X ^ (l - 2 * j)`. -/
theorem sphericalGegenbauerPoly_eq_sum (D l : ℕ) :
    sphericalGegenbauerPoly K D l =
      ∑ j ∈ range (l / 2 + 1),
        C ((sphericalGegenbauerPoly K D l).coeff (l - 2 * j)) * X ^ (l - 2 * j) := by
  set P := sphericalGegenbauerPoly K D l
  have hodd : ∀ m : ℕ, m % 2 ≠ l % 2 → P.coeff m = 0 := fun m hm ↦ by
    have hcomp := congrArg (fun p : K[X] ↦ p.coeff m) (sphericalGegenbauerPoly_comp_neg_X K D l)
    rw [coeff_comp_neg_X, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at hcomp
    have hsign : (-1 : K) ^ m = -((-1 : K) ^ l) := by
      rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩ <;>
        rcases Nat.even_or_odd l with ⟨s, hs⟩ | ⟨s, hs⟩ <;> (try omega) <;>
        (rw [hr, hs]; simp [pow_add, pow_mul, ← mul_pow])
    rw [hsign] at hcomp
    have h2 : (2 : K) * ((-1 : K) ^ l * P.coeff m) = 0 := by linear_combination -hcomp
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (by norm_num))).resolve_left
      (pow_ne_zero l (by norm_num))
  conv_lhs => rw [as_sum_range' P (l + 1)
    (Nat.lt_succ_of_le (natDegree_sphericalGegenbauerPoly_le K D l))]
  rw [← Finset.sum_filter_add_sum_filter_not (range (l + 1)) (fun m ↦ m % 2 = l % 2),
    Finset.sum_eq_zero (s := (range (l + 1)).filter (fun m ↦ ¬ m % 2 = l % 2))
      fun m hm ↦ by rw [hodd m (Finset.mem_filter.mp hm).2, monomial_zero_right], add_zero]
  refine Finset.sum_bij (fun m _ ↦ (l - m) / 2)
    (fun m hm ↦ Finset.mem_range.mpr
      (by have := Finset.mem_range.mp (Finset.mem_filter.mp hm).1; omega))
    (fun m₁ hm₁ m₂ hm₂ h ↦ by
      have h1 := Finset.mem_filter.mp hm₁; have h2 := Finset.mem_filter.mp hm₂
      have := Finset.mem_range.mp h1.1; have := Finset.mem_range.mp h2.1; omega)
    (fun j hj ↦ ⟨l - 2 * j, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
       by have := Finset.mem_range.mp hj; omega⟩, by have := Finset.mem_range.mp hj; omega⟩)
    (fun m hm ↦ by
      have h1 := Finset.mem_filter.mp hm; have := Finset.mem_range.mp h1.1
      rw [show l - 2 * ((l - m) / 2) = m by omega, C_mul_X_pow_eq_monomial])

/-- Two-dimensional bridge: `sphericalGegenbauerPoly K 2 l = Polynomial.Chebyshev.T K l`. -/
theorem sphericalGegenbauerPoly_two_dim_eq_chebyshevT (l : ℕ) :
    sphericalGegenbauerPoly K 2 l = Polynomial.Chebyshev.T K l := by
  induction l using Nat.strongRecOn with | ind l ih =>
  match l with
  | 0 | 1 => simp
  | k + 2 =>
    rw [sphericalGegenbauerPoly_add_two, ih (k + 1) (by omega), ih k (by omega)]
    have hne : ((k : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    simp only [Nat.cast_ofNat]
    rw [show (k : K) + 2 - 1 = (k : K) + 1 by ring,
      show 2 * (k : K) + 2 = 2 * ((k : K) + 1) by ring,
      mul_div_cancel_right₀ _ hne, div_self hne, map_ofNat, map_one, one_mul]
    simp [Nat.cast_add, Nat.cast_one]

/-- Bridge to classical Gegenbauer polynomials `gegenbauerPoly` for `3 ≤ D`:
`P_l^{(D)} = C (C_l^{(D - 2) / 2}(1))⁻¹ * C_l^{(D - 2) / 2}`. -/
theorem sphericalGegenbauerPoly_eq_C_mul_gegenbauerPoly {D : ℕ} (hD : 3 ≤ D) (l : ℕ) :
    sphericalGegenbauerPoly K D l =
      C ((gegenbauerPoly K (((D : K) - 2) / 2) l).eval 1)⁻¹ *
        gegenbauerPoly K (((D : K) - 2) / 2) l := by
  set lam : K := ((D : K) - 2) / 2
  have h2lam : 2 * lam = (D : K) - 2 := by dsimp only [lam]; ring
  have hval (n : ℕ) : (gegenbauerPoly K lam n).eval 1 = (((n + D - 3).choose n : ℕ) : K) := by
    rw [eval_one_gegenbauerPoly, h2lam, show (n : K) + ((D : K) - 2) - 1 = ((n + D - 3 : ℕ) : K) by
      rw [Nat.cast_sub (by omega), Nat.cast_add]; push_cast; ring, Ring.choose_natCast]
  have hval_ne (n : ℕ) : (gegenbauerPoly K lam n).eval 1 ≠ 0 := by
    rw [hval]; exact Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  induction l using Nat.strongRecOn with | ind l ih =>
  match l with
  | 0 => simp
  | 1 =>
    rw [sphericalGegenbauerPoly_one, gegenbauerPoly_one, eval_mul, eval_C, eval_X, mul_one,
      ← mul_assoc, ← map_mul, h2lam, inv_mul_cancel₀ (show ((D : K) - 2) ≠ 0 by
        rw [show (D : K) - 2 = ((D - 2 : ℕ) : K) by rw [Nat.cast_sub (by omega)]; norm_num]
        exact Nat.cast_ne_zero.mpr (by omega)), map_one, one_mul]
  | k + 2 =>
    rw [sphericalGegenbauerPoly_add_two, ih (k + 1) (by omega), ih k (by omega)]
    set c₀ := (gegenbauerPoly K lam k).eval 1; set c₁ := (gegenbauerPoly K lam (k + 1)).eval 1
    set c₂ := (gegenbauerPoly K lam (k + 2)).eval 1
    have hc0 : c₀ ≠ 0 := hval_ne k; have hc1 : c₁ ≠ 0 := hval_ne (k + 1)
    have hc2 : c₂ ≠ 0 := hval_ne (k + 2)
    have hden := denom_ne_zero K (D := D) (by omega) k
    have hnat_ratio (n : ℕ) : ((n : K) + (D : K) - 2) * (gegenbauerPoly K lam n).eval 1 =
        ((n : K) + 1) * (gegenbauerPoly K lam (n + 1)).eval 1 := by
      rw [hval, hval]
      have hch := Nat.add_one_mul_choose_eq (n + D - 3) n
      rw [show n + D - 3 + 1 = n + D - 2 by omega] at hch
      rw [show n + 1 + D - 3 = n + D - 2 by omega]
      have hcast := congrArg (fun m : ℕ ↦ (m : K)) hch
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_ofNat] at hcast
      linear_combination hcast
    have hratio1 : ((k : K) + 2) * c₂ = ((k : K) + (D : K) - 1) * c₁ := by
      have h := hnat_ratio (k + 1)
      simp only [Nat.cast_add, Nat.cast_one] at h; linear_combination -h
    have hrec := gegenbauerPoly_recurrence K lam k
    rw [smul_eq_C_mul, show 2 * ((k : K) + 1 + lam) = 2 * (k : K) + (D : K) by
        linear_combination h2lam,
      show (k : K) + 2 * lam = (k : K) + (D : K) - 2 by linear_combination h2lam] at hrec
    apply mul_left_cancel₀ (show (C (((k : K) + (D : K) - 1) * c₁) : K[X]) ≠ 0 by
      rw [Ne, C_eq_zero]; exact mul_ne_zero hden hc1)
    have hr1 : C (((k : K) + (D : K) - 1) * c₁) * C c₂⁻¹ = C ((k : K) + 2) := by
      rw [← map_mul]; congr 1; field_simp [hc2]; linear_combination -hratio1
    have hr2 : C (((k : K) + (D : K) - 1) * c₁) *
        C ((2 * (k : K) + (D : K)) / ((k : K) + (D : K) - 1)) * C c₁⁻¹ =
        C (2 * (k : K) + (D : K)) := by
      rw [← map_mul, ← map_mul]; congr 1; field_simp [hden, hc1]
    have hr3 : C (((k : K) + (D : K) - 1) * c₁) *
        C (((k : K) + 1) / ((k : K) + (D : K) - 1)) * C c₀⁻¹ =
        C ((k : K) + (D : K) - 2) := by
      rw [← map_mul, ← map_mul]; congr 1; field_simp [hden, hc0]
      linear_combination -(hnat_ratio k)
    calc _ = (C (((k : K) + (D : K) - 1) * c₁) *
            C ((2 * (k : K) + (D : K)) / ((k : K) + (D : K) - 1)) * C c₁⁻¹) * X *
            gegenbauerPoly K lam (k + 1) - (C (((k : K) + (D : K) - 1) * c₁) *
            C (((k : K) + 1) / ((k : K) + (D : K) - 1)) * C c₀⁻¹) *
            gegenbauerPoly K lam k := by ring
      _ = C ((k : K) + 2) * gegenbauerPoly K lam (k + 2) := by rw [hr2, hr3, ← hrec]
      _ = _ := by rw [← mul_assoc, hr1]

/-- **Spherical Gegenbauer second-order differential equation** for `2 ≤ D`:
`(1 - X^2) * P'' - C (D - 1) * X * P' + C (l * (l + D - 2)) * P = 0`. -/
theorem sphericalGegenbauerPoly_ode {D : ℕ} (hD : 2 ≤ D) (l : ℕ) :
    (1 - X ^ 2) * (sphericalGegenbauerPoly K D l).derivative.derivative -
      C ((D : K) - 1) * X * (sphericalGegenbauerPoly K D l).derivative +
      C ((l : K) * ((l : K) + (D : K) - 2)) * sphericalGegenbauerPoly K D l = 0 := by
  by_cases hD2 : D = 2
  · subst hD2; rw [sphericalGegenbauerPoly_two_dim_eq_chebyshevT]
    have hT := Polynomial.Chebyshev.one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T
      (R := K) (l : ℤ)
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, Int.cast_natCast] at hT
    simp only [Nat.cast_ofNat, show (2 : K) - 1 = 1 by ring, show (l : K) + 2 - 2 = (l : K) by ring,
      map_one, one_mul, map_mul, map_natCast]; linear_combination hT
  · rw [sphericalGegenbauerPoly_eq_C_mul_gegenbauerPoly K (by omega : 3 ≤ D) l]
    set lam : K := ((D : K) - 2) / 2
    have hode := gegenbauerPoly_ode K lam l
    rw [show 2 * lam + 1 = (D : K) - 1 by dsimp only [lam]; ring,
      show 2 * lam = (D : K) - 2 by dsimp only [lam]; ring, ← add_sub_assoc] at hode
    simp only [derivative_C_mul]
    linear_combination C ((gegenbauerPoly K lam l).eval 1)⁻¹ * hode

/-- Concrete evaluation witness: `P_2^{(3)}(X) = (3/2) X^2 - 1/2`. -/
theorem sphericalGegenbauerPoly_three_two :
    sphericalGegenbauerPoly K 3 2 = C ((3 : K) / 2) * X ^ 2 - C (1 / 2 : K) := by
  rw [sphericalGegenbauerPoly_two]; norm_num [sub_mul]; rw [← map_mul]; norm_num

/-- Concrete evaluation witness: `P_2^{(2)}(X) = 2 X^2 - 1`. -/
theorem sphericalGegenbauerPoly_two_two :
    sphericalGegenbauerPoly K 2 2 = C 2 * X ^ 2 - 1 := by
  rw [sphericalGegenbauerPoly_two]; norm_num

end SphericalGegenbauer

section HomogSphericalGegenbauer

/-- Homogeneous spherical Gegenbauer kernel $K_\ell^{(D)}(z, \eta, \eta')$ in ambient dimension
`D ≥ 2` over a characteristic-zero field `K`, extending
$(\sqrt{\eta\eta'})^\ell P_\ell^{(D)}(z / \sqrt{\eta\eta'})$ polynomially across $\eta\eta' = 0$.
(Totalized for `D < 2` via field division; the recurrence denominator `k + D - 1` vanishes at
`D = 1, k = 0` and `D = 0, k = 1`.) -/
def homogSphericalGegenbauer (K : Type*) [Field K] [CharZero K] (D : ℕ) :
    ℕ → K → K → K → K
  | 0, _, _, _ => 1
  | 1, z, _, _ => z
  | k + 2, z, η, η' =>
      ((2 * (k : K) + (D : K)) * z * homogSphericalGegenbauer K D (k + 1) z η η' -
        ((k : K) + 1) * (η * η') * homogSphericalGegenbauer K D k z η η') /
      ((k : K) + (D : K) - 1)

variable (K : Type*) [Field K] [CharZero K]

/-- Definitional case split of `Polynomial.homogSphericalGegenbauer`. -/
theorem homogSphericalGegenbauer_def (D l : ℕ) (z η η' : K) :
    homogSphericalGegenbauer K D l z η η' =
      match l with
      | 0 => 1
      | 1 => z
      | k + 2 =>
          ((2 * (k : K) + (D : K)) * z * homogSphericalGegenbauer K D (k + 1) z η η' -
            ((k : K) + 1) * (η * η') * homogSphericalGegenbauer K D k z η η') /
          ((k : K) + (D : K) - 1) := by
  rcases l with _ | _ | k <;> rfl

@[simp, grind =]
theorem homogSphericalGegenbauer_zero (D : ℕ) (z η η' : K) :
    homogSphericalGegenbauer K D 0 z η η' = 1 := rfl

@[simp, grind =]
theorem homogSphericalGegenbauer_one (D : ℕ) (z η η' : K) :
    homogSphericalGegenbauer K D 1 z η η' = z := rfl

/-- Three-term recurrence defining `homogSphericalGegenbauer K D (k + 2)`. -/
theorem homogSphericalGegenbauer_add_two (D k : ℕ) (z η η' : K) :
    homogSphericalGegenbauer K D (k + 2) z η η' =
      ((2 * (k : K) + (D : K)) * z * homogSphericalGegenbauer K D (k + 1) z η η' -
        ((k : K) + 1) * (η * η') * homogSphericalGegenbauer K D k z η η') /
      ((k : K) + (D : K) - 1) := rfl

/-- Explicit degree-two homogeneous kernel `((D : K) * z^2 - η * η') / ((D : K) - 1)`. -/
theorem homogSphericalGegenbauer_two (D : ℕ) (z η η' : K) :
    homogSphericalGegenbauer K D 2 z η η' = ((D : K) * z ^ 2 - η * η') / ((D : K) - 1) := by
  rw [homogSphericalGegenbauer_add_two, homogSphericalGegenbauer_one, homogSphericalGegenbauer_zero]
  simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, mul_one]; ring

/-- Symmetry of `homogSphericalGegenbauer` in `(η, η')`. -/
theorem homogSphericalGegenbauer_symm (D l : ℕ) (z η η' : K) :
    homogSphericalGegenbauer K D l z η η' = homogSphericalGegenbauer K D l z η' η := by
  induction l using Nat.strongRecOn with | ind l ih =>
  match l with
  | 0 | 1 => rfl
  | k + 2 =>
    rw [homogSphericalGegenbauer_add_two, homogSphericalGegenbauer_add_two,
      ih (k + 1) (by omega), ih k (by omega), mul_comm η η']

/-- Functoriality of `homogSphericalGegenbauer` under ring homomorphisms. -/
@[simp]
theorem map_homogSphericalGegenbauer {L : Type*} [Field L] [CharZero L]
    (f : K →+* L) (D l : ℕ) (z η η' : K) :
    f (homogSphericalGegenbauer K D l z η η') =
      homogSphericalGegenbauer L D l (f z) (f η) (f η') := by
  induction l using Nat.strongRecOn with | ind l ih =>
  match l with
  | 0 | 1 => simp
  | k + 2 =>
    rw [homogSphericalGegenbauer_add_two, homogSphericalGegenbauer_add_two]
    simp only [map_div₀, map_sub, map_add, map_mul, map_natCast, map_ofNat, map_one,
      ih (k + 1) (by omega), ih k (by omega)]

/-- Diagonal evaluation `K_l^{(D)}(η, η, η) = η ^ l` for `2 ≤ D` and all `l : ℕ`, `η : K`. -/
theorem homogSphericalGegenbauer_diag {D : ℕ} (hD : 2 ≤ D) (l : ℕ) (η : K) :
    homogSphericalGegenbauer K D l η η η = η ^ l := by
  induction l using Nat.strongRecOn with | ind l ih =>
  match l with
  | 0 | 1 => simp
  | k + 2 =>
    rw [homogSphericalGegenbauer_add_two, ih (k + 1) (by omega), ih k (by omega)]
    field_simp [denom_ne_zero K hD k]; ring

/-- Rank-one (collinear) evaluation `K_l^{(D)}(α * β, α ^ 2, β ^ 2) = (α * β) ^ l` for every
`2 ≤ D`, independent of `D`. -/
theorem homogSphericalGegenbauer_mul_sq {D : ℕ} (hD : 2 ≤ D) (l : ℕ) (α β : K) :
    homogSphericalGegenbauer K D l (α * β) (α ^ 2) (β ^ 2) = (α * β) ^ l := by
  induction l using Nat.strongRecOn with | ind l ih =>
  match l with
  | 0 | 1 => simp
  | k + 2 =>
    rw [homogSphericalGegenbauer_add_two, ih (k + 1) (by omega), ih k (by omega)]
    field_simp [denom_ne_zero K hD k]; ring

/-- Vanishing at positive degree when `z = 0` and (`η = 0` or `η' = 0`). -/
theorem homogSphericalGegenbauer_eq_zero_of_zero_mul (D k : ℕ) {η η' : K}
    (hη : η = 0 ∨ η' = 0) :
    homogSphericalGegenbauer K D (k + 1) 0 η η' = 0 := by
  have hmul : η * η' = 0 := hη.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
  rcases k with _ | m
  · simp
  · rw [homogSphericalGegenbauer_add_two, hmul]; simp

/-- Scaling bridge to `sphericalGegenbauerPoly`: whenever `r ≠ 0` and `r ^ 2 = η * η'`,
`K_l^{(D)}(z, η, η') = r ^ l * P_l^{(D)}(z / r)`. -/
theorem homogSphericalGegenbauer_eq_mul_eval (D l : ℕ) {z η η' r : K}
    (hr : r ≠ 0) (hr2 : r ^ 2 = η * η') :
    homogSphericalGegenbauer K D l z η η' =
      r ^ l * (sphericalGegenbauerPoly K D l).eval (z / r) := by
  induction l using Nat.strongRecOn with | ind l ih =>
  match l with
  | 0 => simp
  | 1 => simp [mul_div_cancel₀ z hr]
  | k + 2 =>
    rw [homogSphericalGegenbauer_add_two, sphericalGegenbauerPoly_add_two,
      ih (k + 1) (by omega), ih k (by omega), ← hr2]
    simp only [eval_sub, eval_mul, eval_C, eval_X, sub_div, mul_sub]
    have hdiv : r ^ (k + 2) * (z / r) = z * r ^ (k + 1) := by rw [pow_succ]; field_simp [hr]
    set B : K := (sphericalGegenbauerPoly K D (k + 1)).eval (z / r)
    congr 1
    · rw [show (2 * (k : K) + (D : K)) * z * (r ^ (k + 1) * B) / ((k : K) + (D : K) - 1) =
          ((2 * (k : K) + (D : K)) / ((k : K) + (D : K) - 1)) * (z * r ^ (k + 1)) * B by ring,
        ← hdiv]; ring
    · ring

/-- Real square-root bridge: for `0 < η` and `0 < η'`,
`K_l^{(D)}(z, η, η') = (√η * √η') ^ l * P_l^{(D)}(z / (√η * √η'))`. -/
theorem homogSphericalGegenbauer_eq_sqrt_pow_mul_eval (D l : ℕ) (z : ℝ) {η η' : ℝ}
    (hη : 0 < η) (hη' : 0 < η') :
    homogSphericalGegenbauer ℝ D l z η η' =
      (Real.sqrt η * Real.sqrt η') ^ l *
        (sphericalGegenbauerPoly ℝ D l).eval (z / (Real.sqrt η * Real.sqrt η')) :=
  homogSphericalGegenbauer_eq_mul_eval ℝ D l
    (mul_pos (Real.sqrt_pos.mpr hη) (Real.sqrt_pos.mpr hη')).ne'
    (by rw [mul_pow, Real.sq_sqrt hη.le, Real.sq_sqrt hη'.le])

/-- Explicit monomial expansion of `homogSphericalGegenbauer`:
`K_l^{(D)}(z, η, η') = ∑ j ∈ range (l / 2 + 1), coeff (l - 2 * j) * z ^ (l - 2 * j) * (η * η') ^ j`.
-/
theorem homogSphericalGegenbauer_eq_sum (D l : ℕ) (z η η' : K) :
    homogSphericalGegenbauer K D l z η η' =
      ∑ j ∈ range (l / 2 + 1),
        (sphericalGegenbauerPoly K D l).coeff (l - 2 * j) * z ^ (l - 2 * j) * (η * η') ^ j := by
  induction l using Nat.strongRecOn with | ind l ih =>
  match l with
  | 0 | 1 => simp
  | k + 2 =>
    set a : K := (2 * (k : K) + (D : K)) / ((k : K) + (D : K) - 1)
    set b : K := ((k : K) + 1) / ((k : K) + (D : K) - 1)
    rw [show homogSphericalGegenbauer K D (k + 2) z η η' =
        a * z * homogSphericalGegenbauer K D (k + 1) z η η' -
        b * (η * η') * homogSphericalGegenbauer K D k z η η' by
          rw [homogSphericalGegenbauer_add_two]; dsimp only [a, b]; ring,
      ih (k + 1) (by omega), ih k (by omega)]
    have h1 : a * z * ∑ j ∈ range ((k + 1) / 2 + 1),
          (sphericalGegenbauerPoly K D (k + 1)).coeff (k + 1 - 2 * j) *
            z ^ (k + 1 - 2 * j) * (η * η') ^ j =
        ∑ j ∈ range ((k + 2) / 2 + 1),
          (C a * X * sphericalGegenbauerPoly K D (k + 1)).coeff (k + 2 - 2 * j) *
            z ^ (k + 2 - 2 * j) * (η * η') ^ j := by
      rw [Finset.mul_sum]
      have hstep (j : ℕ) (hj : 2 * j ≤ k + 1) :
          a * z * ((sphericalGegenbauerPoly K D (k + 1)).coeff (k + 1 - 2 * j) *
            z ^ (k + 1 - 2 * j) * (η * η') ^ j) =
          (C a * X * sphericalGegenbauerPoly K D (k + 1)).coeff (k + 2 - 2 * j) *
            z ^ (k + 2 - 2 * j) * (η * η') ^ j := by
        rw [show k + 2 - 2 * j = (k + 1 - 2 * j) + 1 by omega, mul_assoc (C a) X,
          coeff_C_mul, coeff_X_mul, pow_succ]; ring
      rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · have h0 : (C a * X * sphericalGegenbauerPoly K D (k + 1)).coeff 0 = 0 := by
          rw [mul_assoc, coeff_C_mul, coeff_X_mul_zero, mul_zero]
        rw [show (k + 1) / 2 + 1 = m + 1 by omega, show (k + 2) / 2 + 1 = (m + 1) + 1 by omega]
        symm; rw [Finset.sum_range_succ, show k + 2 - 2 * (m + 1) = 0 by omega, h0,
          zero_mul, zero_mul, add_zero]
        exact Finset.sum_congr rfl fun j hj ↦
          (hstep j (by have := Finset.mem_range.mp hj; omega)).symm
      · rw [show (k + 1) / 2 + 1 = m + 2 by omega, show (k + 2) / 2 + 1 = m + 2 by omega]
        exact Finset.sum_congr rfl fun j hj ↦ hstep j (by have := Finset.mem_range.mp hj; omega)
    have h2 : b * (η * η') * ∑ j ∈ range (k / 2 + 1),
          (sphericalGegenbauerPoly K D k).coeff (k - 2 * j) * z ^ (k - 2 * j) * (η * η') ^ j =
        ∑ j ∈ range ((k + 2) / 2 + 1),
          (C b * sphericalGegenbauerPoly K D k).coeff (k + 2 - 2 * j) *
            z ^ (k + 2 - 2 * j) * (η * η') ^ j := by
      rw [show (k + 2) / 2 + 1 = (k / 2 + 1) + 1 by omega, Finset.mul_sum]
      symm; rw [Finset.sum_range_succ',
        show (C b * sphericalGegenbauerPoly K D k).coeff (k + 2 - 2 * 0) = 0 by
          rw [coeff_C_mul, Nat.mul_zero, Nat.sub_zero, coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (natDegree_sphericalGegenbauerPoly_le K D k) (by omega)), mul_zero],
        zero_mul, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [show k + 2 - 2 * (j + 1) = k - 2 * j by omega, coeff_C_mul, pow_succ]; ring
    rw [h1, h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [sphericalGegenbauerPoly_add_two, coeff_sub]; dsimp only [a, b]; ring

end HomogSphericalGegenbauer

end Polynomial

namespace InnerProductSpace

open Metric MvPolynomial Polynomial MeasureTheory TauCeti TauCeti.Probability
open scoped RealInnerProductSpace Matrix

section SphericalAddition

private def homogPoly {D : ℕ} (l : ℕ) (ξ : sphere (0 : EuclideanSpace ℝ (Fin D)) 1) :
    MvPolynomial (Fin D) ℝ :=
  ∑ j ∈ range (l / 2 + 1),
    MvPolynomial.C ((sphericalGegenbauerPoly ℝ D l).coeff (l - 2 * j)) *
      (∑ i : Fin D, MvPolynomial.C (ξ.1 i) * MvPolynomial.X i) ^ (l - 2 * j) *
      MvPolynomial.normSq (Fin D) ℝ ^ j

private lemma laplacian_linearForm_pow_mul_normSq_pow {D : ℕ}
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin D)) 1) (a b : ℕ) :
    MvPolynomial.laplacian ((∑ j : Fin D, MvPolynomial.C (ξ.1 j) * MvPolynomial.X j) ^ a *
        MvPolynomial.normSq (Fin D) ℝ ^ b) =
      (a * (a - 1)) • ((∑ j : Fin D, MvPolynomial.C (ξ.1 j) * MvPolynomial.X j) ^ (a - 2) *
        MvPolynomial.normSq (Fin D) ℝ ^ b) +
      (2 * b * (2 * a + D + 2 * (b - 1))) •
        ((∑ j : Fin D, MvPolynomial.C (ξ.1 j) * MvPolynomial.X j) ^ a *
          MvPolynomial.normSq (Fin D) ℝ ^ (b - 1)) := by
  classical
  set L : MvPolynomial (Fin D) ℝ := ∑ j : Fin D, MvPolynomial.C (ξ.1 j) * MvPolynomial.X j
  set R : MvPolynomial (Fin D) ℝ := MvPolynomial.normSq (Fin D) ℝ
  have hlap1 : MvPolynomial.laplacian (1 : MvPolynomial (Fin D) ℝ) = 0 := by
    simpa using MvPolynomial.laplacian_C (σ := Fin D) (1 : ℝ)
  have hlapL : MvPolynomial.laplacian L = 0 :=
    (MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ by
      simpa using (MvPolynomial.isHomogeneous_C (Fin D) (ξ.1 i)).mul
        (MvPolynomial.isHomogeneous_X ℝ i)).laplacian_eq_zero_of_le_one le_rfl
  have hpL (i : Fin D) : MvPolynomial.pderiv i L = MvPolynomial.C (ξ.1 i) := by
    rw [map_sum, Finset.sum_eq_single i (fun j _ hji ↦ by simp [MvPolynomial.pderiv_X, hji.symm])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)]; simp
  have hpLpow (n : ℕ) (i : Fin D) :
      MvPolynomial.pderiv i (L ^ n) =
        (n : MvPolynomial (Fin D) ℝ) * L ^ (n - 1) * MvPolynomial.C (ξ.1 i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, MvPolynomial.pderiv_mul, ih, hpL, Nat.add_sub_cancel]
      rcases n with _ | n <;> simp [pow_succ]; ring
  have hlapLpow (n : ℕ) : MvPolynomial.laplacian (L ^ n) = (n * (n - 1)) • L ^ (n - 2) := by
    have hsum_sq : ∑ i : Fin D, MvPolynomial.C (ξ.1 i) * MvPolynomial.C (ξ.1 i) =
        (1 : MvPolynomial (Fin D) ℝ) := by
      have hnorm : ∑ i : Fin D, ξ.1 i * ξ.1 i = 1 := by
        have h := real_inner_self_eq_norm_sq ξ.1
        rw [norm_eq_of_mem_sphere ξ, one_pow, PiLp.inner_apply] at h
        simpa [RCLike.inner_apply, sq] using h
      rw [show (∑ i : Fin D, MvPolynomial.C (ξ.1 i) * MvPolynomial.C (ξ.1 i)) =
          MvPolynomial.C (∑ i : Fin D, ξ.1 i * ξ.1 i) by simp [map_sum, map_mul], hnorm, map_one]
    induction n with
    | zero => simp [hlap1]
    | succ n ih =>
      rcases n with _ | m
      · simp [hlapL]
      · rw [pow_succ, MvPolynomial.laplacian_mul, ih, hlapL, mul_zero, add_zero]
        simp_rw [hpLpow, hpL, mul_assoc, ← Finset.mul_sum, hsum_sq, mul_one, Nat.add_sub_cancel]
        rcases m with _ | m'
        · simp only [pow_zero, mul_one, nsmul_eq_mul, Nat.cast_one, zero_add]; ring
        · simp only [nsmul_eq_mul, pow_succ]; push_cast; ring
  have hpRpow (n : ℕ) (i : Fin D) :
      MvPolynomial.pderiv i (R ^ n) =
        (2 * n : MvPolynomial (Fin D) ℝ) * R ^ (n - 1) * MvPolynomial.X i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, MvPolynomial.pderiv_mul, ih, MvPolynomial.pderiv_normSq, Nat.add_sub_cancel]
      rcases n with _ | n <;> simp [pow_succ]; ring
  rw [MvPolynomial.laplacian_mul, hlapLpow a]
  rcases b with _ | b'
  · simp [hlap1]
  · have hlapR : MvPolynomial.laplacian (R ^ (b' + 1)) =
        (2 * (b' + 1) * (D + 2 * b')) • (R ^ b') := by
      simpa [R, Fintype.card_fin] using MvPolynomial.laplacian_normSq_pow_mul (σ := Fin D)
        (R := ℝ) (h := 1) (l := 0) (MvPolynomial.isHomogeneous_one _ _) hlap1 b'
    have hcross :
        ∑ i : Fin D, MvPolynomial.pderiv i (L ^ a) * MvPolynomial.pderiv i (R ^ (b' + 1)) =
        (2 * a * (b' + 1)) • (L ^ a * R ^ b') := by
      simp_rw [hpLpow, hpRpow, Nat.add_sub_cancel]
      rcases a with _ | a'
      · simp
      · rw [Nat.add_sub_cancel, show ∑ i : Fin D,
            (((a' + 1 : ℕ) : MvPolynomial (Fin D) ℝ) * L ^ a' * MvPolynomial.C (ξ.1 i)) *
              (2 * ((b' + 1 : ℕ) : MvPolynomial (Fin D) ℝ) * R ^ b' * MvPolynomial.X i) =
            (2 * ((a' + 1 : ℕ) : MvPolynomial (Fin D) ℝ) *
              ((b' + 1 : ℕ) : MvPolynomial (Fin D) ℝ)) * (L ^ a' * R ^ b') * L by
            dsimp only [L]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring]
        simp only [nsmul_eq_mul, pow_succ]; push_cast; ring
    rw [hcross, hlapR, Nat.add_sub_cancel]; simp only [nsmul_eq_mul]; push_cast; ring

private lemma homogPoly_mem_harmonic {D : ℕ} (hD : 2 ≤ D) (l : ℕ)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin D)) 1) :
    homogPoly l ξ ∈ MvPolynomial.harmonicSubmodule (Fin D) ℝ l := by
  unfold homogPoly
  set P := sphericalGegenbauerPoly ℝ D l
  set L : MvPolynomial (Fin D) ℝ := ∑ i : Fin D, MvPolynomial.C (ξ.1 i) * MvPolynomial.X i
  set R : MvPolynomial (Fin D) ℝ := MvPolynomial.normSq (Fin D) ℝ
  have hL_hom : L.IsHomogeneous 1 := MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ by
    simpa using (MvPolynomial.isHomogeneous_C (Fin D) (ξ.1 i)).mul
      (MvPolynomial.isHomogeneous_X ℝ i)
  refine MvPolynomial.mem_harmonicSubmodule_iff.mpr ⟨MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj ↦
    by have hj1 : 2 * j ≤ l := by have := Finset.mem_range.mp hj; omega
       have h1 := ((MvPolynomial.isHomogeneous_C (Fin D) (P.coeff (l - 2 * j))).mul
         (hL_hom.pow (l - 2 * j))).mul ((MvPolynomial.isHomogeneous_normSq (Fin D) ℝ).pow j)
       have hdeg : 0 + 1 * (l - 2 * j) + 2 * j = l := by omega
       rwa [hdeg] at h1, ?_⟩
  rw [map_sum]
  have hterm (j : ℕ) : MvPolynomial.laplacian (MvPolynomial.C (P.coeff (l - 2 * j)) *
        L ^ (l - 2 * j) * R ^ j) =
      MvPolynomial.C (P.coeff (l - 2 * j)) *
        (((l - 2 * j) * (l - 2 * j - 1)) • (L ^ (l - 2 * j - 2) * R ^ j)) +
      MvPolynomial.C (P.coeff (l - 2 * j)) *
        ((2 * j * (2 * (l - 2 * j) + D + 2 * (j - 1))) • (L ^ (l - 2 * j) * R ^ (j - 1))) := by
    rw [mul_assoc, ← MvPolynomial.smul_eq_C_mul, LinearMap.map_smul, MvPolynomial.smul_eq_C_mul,
      laplacian_linearForm_pow_mul_normSq_pow ξ (l - 2 * j) j, mul_add]
  simp_rw [hterm]
  have hlast : (l - 2 * (l / 2)) * (l - 2 * (l / 2) - 1) = 0 := by
    rcases Nat.even_or_odd l with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · rw [show r + r - 2 * ((r + r) / 2) = 0 by omega]
    · rw [show 2 * r + 1 - 2 * ((2 * r + 1) / 2) = 1 by omega]
  rw [Finset.sum_add_distrib,
    Finset.sum_range_succ (fun j ↦ MvPolynomial.C (P.coeff (l - 2 * j)) *
      (((l - 2 * j) * (l - 2 * j - 1)) • (L ^ (l - 2 * j - 2) * R ^ j))),
    Finset.sum_range_succ' (fun j ↦ MvPolynomial.C (P.coeff (l - 2 * j)) *
      ((2 * j * (2 * (l - 2 * j) + D + 2 * (j - 1))) • (L ^ (l - 2 * j) * R ^ (j - 1)))),
    hlast]
  simp only [zero_mul, zero_smul, mul_zero, add_zero]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk1 : k < l / 2 := Finset.mem_range.mp hk
  set m : ℕ := l - 2 * (k + 1)
  have hode_m := congrArg (fun q : ℝ[X] ↦ q.coeff m) (sphericalGegenbauerPoly_ode ℝ hD l)
  simp only [Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul, sub_mul, one_mul, mul_assoc] at hode_m
  have hc_d2 : P.derivative.derivative.coeff m =
      ((m : ℝ) + 2) * ((m : ℝ) + 1) * P.coeff (m + 2) := by
    rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative]; push_cast; ring
  have hc_x2d2 : ((Polynomial.X : ℝ[X]) ^ 2 * P.derivative.derivative).coeff m =
      (m : ℝ) * ((m : ℝ) - 1) * P.coeff m := by
    rcases m with _ | _ | m'
    · simp
    · simp [Polynomial.coeff_X_pow_mul']
    · rw [Polynomial.coeff_X_pow_mul']
      simp only [show 2 ≤ m' + 1 + 1 by omega, ↓reduceIte,
        show m' + 1 + 1 - 2 = m' by omega, Polynomial.coeff_derivative]; push_cast; ring
  have hc_xd1 : ((Polynomial.X : ℝ[X]) * P.derivative).coeff m = (m : ℝ) * P.coeff m := by
    rcases m with _ | m'
    · simp
    · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]; push_cast; ring
  rw [hc_d2, hc_x2d2, hc_xd1,
    show (l : ℝ) = (m : ℝ) + 2 * (k : ℝ) + 2 by exact_mod_cast (by omega : l = m + 2 * k + 2)]
    at hode_m
  rw [show l - 2 * k = m + 2 by omega, show m + 2 - 2 = m by omega,
    show m + 2 - 1 = m + 1 by omega, Nat.add_sub_cancel,
    show MvPolynomial.C (P.coeff (m + 2)) * (((m + 2) * (m + 1)) • (L ^ m * R ^ k)) +
        MvPolynomial.C (P.coeff m) * ((2 * (k + 1) * (2 * m + D + 2 * k)) • (L ^ m * R ^ k)) =
      MvPolynomial.C (P.coeff (m + 2) * (((m + 2) * (m + 1) : ℕ) : ℝ) +
        P.coeff m * ((2 * (k + 1) * (2 * m + D + 2 * k) : ℕ) : ℝ)) * (L ^ m * R ^ k) by
      simp only [nsmul_eq_mul, map_add, map_mul, map_natCast]; ring,
    show P.coeff (m + 2) * (((m + 2) * (m + 1) : ℕ) : ℝ) +
      P.coeff m * ((2 * (k + 1) * (2 * m + D + 2 * k) : ℕ) : ℝ) = 0 by
      push_cast; linear_combination hode_m, map_zero, zero_mul]

private lemma sphereEval_homogPoly {D : ℕ} (k : ℕ)
    (ξ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1) :
    sphereEval (homogPoly k ξ) u = (sphericalGegenbauerPoly ℝ D k).eval ⟪u.1, ξ.1⟫ := by
  have hL : MvPolynomial.eval u.1 (∑ i : Fin D, MvPolynomial.C (ξ.1 i) * MvPolynomial.X i) =
      ⟪u.1, ξ.1⟫ := by simp [PiLp.inner_apply, mul_comm]
  have hR : MvPolynomial.eval u.1 (MvPolynomial.normSq (Fin D) ℝ) = 1 := by
    rw [← sphereEval_apply, sphereEval_normSq]; rfl
  rw [homogPoly, sphereEval_apply]
  simp only [map_sum, map_mul, map_pow, MvPolynomial.eval_C, hL, hR, one_pow, mul_one]
  conv_rhs => rw [sphericalGegenbauerPoly_eq_sum ℝ D k, ← Polynomial.coe_evalRingHom, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

private lemma zonalHarmonic_eq_of_inner_eq {D : ℕ} (l : ℕ)
    (ξ u v : sphere (0 : EuclideanSpace ℝ (Fin D)) 1) (huv : ⟪u.1, ξ.1⟫ = ⟪v.1, ξ.1⟫) :
    (zonalHarmonic l ξ : C(sphere (0 : EuclideanSpace ℝ (Fin D)) 1, ℝ)) u =
      (zonalHarmonic l ξ : C(sphere (0 : EuclideanSpace ℝ (Fin D)) 1, ℝ)) v := by
  set t : ℝ := ⟪u.1, ξ.1⟫
  set u' : EuclideanSpace ℝ (Fin D) := u.1 - t • ξ.1
  set v' : EuclideanSpace ℝ (Fin D) := v.1 - t • ξ.1
  have horth (x : sphere (0 : EuclideanSpace ℝ (Fin D)) 1) (hx : ⟪x.1, ξ.1⟫ = t) :
      ⟪x.1 - t • ξ.1, ξ.1⟫ = 0 := by
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere ξ, one_pow, mul_one, hx, sub_self]
  have hnorm_eq : ‖u'‖ = ‖v'‖ := by
    have hsq (x : sphere (0 : EuclideanSpace ℝ (Fin D)) 1) (hx : ⟪x.1, ξ.1⟫ = t) :
        ‖x.1 - t • ξ.1‖ ^ 2 = 1 - t ^ 2 := by
      rw [norm_sub_sq_real, norm_eq_of_mem_sphere x, one_pow, inner_smul_right, hx, norm_smul,
        Real.norm_eq_abs, norm_eq_of_mem_sphere ξ, mul_one, sq_abs]; ring
    nlinarith [norm_nonneg u', norm_nonneg v', hsq u rfl, hsq v huv.symm]
  let U := (ℝ ∙ (u' - v'))ᗮ.reflection
  have hUξ : U ξ.1 = ξ.1 := Submodule.reflection_mem_subspace_eq_self <|
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (by rw [inner_sub_left, horth u rfl, horth v huv.symm, sub_zero])
  have hUu : U u.1 = v.1 := by
    rw [show u.1 = t • ξ.1 + u' by dsimp only [u']; abel, map_add, map_smul, hUξ,
      Submodule.reflection_sub hnorm_eq]; dsimp only [v']; abel
  have hinv := zonalHarmonic_map_linearIsometryEquiv l U ξ u
  rw [show U.unitSphereEquiv ξ = ξ from Subtype.ext (by simpa using hUξ),
    show U.unitSphereEquiv u = v from Subtype.ext (by simpa using hUu)] at hinv
  exact hinv.symm

private lemma exists_poly_zonalHarmonic {D : ℕ} (hD : 2 ≤ D) (l : ℕ)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin D)) 1) :
    ∃ Q : ℝ[X], Q.natDegree ≤ l ∧ ∀ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
      (zonalHarmonic l ξ : C(sphere (0 : EuclideanSpace ℝ (Fin D)) 1, ℝ)) u =
        Q.eval ⟪(u : EuclideanSpace ℝ (Fin D)), (ξ : EuclideanSpace ℝ (Fin D))⟫ := by
  have he_ex : ∃ e : EuclideanSpace ℝ (Fin D), ‖e‖ = 1 ∧ ⟪e, ξ.1⟫ = 0 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ξ.1)
    rw [finrank_euclideanSpace_fin,
      finrank_span_singleton (norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere ξ]; norm_num))]
      at hsum
    obtain ⟨⟨v, hv⟩, hvnz⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
      (show 0 < Module.finrank ℝ (ℝ ∙ ξ.1)ᗮ by omega)
    refine ⟨‖v‖⁻¹ • v,
      by rw [norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr fun h ↦ hvnz (Subtype.ext h))], ?_⟩
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm,
      (Submodule.mem_orthogonal _ v).mp hv ξ.1 (Submodule.mem_span_singleton_self _), mul_zero]
  obtain ⟨e, he_norm, he_orth⟩ := he_ex
  obtain ⟨p, hp, hpeq⟩ := mem_sphericalHarmonicSubmodule_iff.mp (zonalHarmonic l ξ).2
  have hphom : p.IsHomogeneous l := (mem_harmonicSubmodule_iff.mp hp).1
  let Φ : MvPolynomial (Fin D) ℝ →ₐ[ℝ] (ℝ[X])[X] := MvPolynomial.aeval fun i : Fin D ↦
    Polynomial.C (Polynomial.C (ξ.1 i) * Polynomial.X) +
      Polynomial.C (Polynomial.C (e i)) * Polynomial.X
  set F : (ℝ[X])[X] := Φ p
  let hasBideg (q : (ℝ[X])[X]) (d : ℕ) : Prop :=
    ∀ k : ℕ, (d < k → q.coeff k = 0) ∧ (q.coeff k).natDegree ≤ d - k
  have hbd_add {q₁ q₂ : (ℝ[X])[X]} {d : ℕ} (h1 : hasBideg q₁ d) (h2 : hasBideg q₂ d) :
      hasBideg (q₁ + q₂) d := fun k ↦
    ⟨fun hk ↦ by rw [Polynomial.coeff_add, (h1 k).1 hk, (h2 k).1 hk, add_zero],
      by rw [Polynomial.coeff_add]
         exact (Polynomial.natDegree_add_le _ _).trans (max_le (h1 k).2 (h2 k).2)⟩
  have hbd_mul {q₁ q₂ : (ℝ[X])[X]} {d₁ d₂ : ℕ} (h1 : hasBideg q₁ d₁) (h2 : hasBideg q₂ d₂) :
      hasBideg (q₁ * q₂) (d₁ + d₂) := fun k ↦ by
    rw [Polynomial.coeff_mul]
    refine ⟨fun hk ↦ Finset.sum_eq_zero fun x hx ↦ ?_,
      (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun x hx ↦ ?_)⟩
    · have := Finset.mem_antidiagonal.mp hx
      by_cases hx1 : d₁ < x.1
      · rw [(h1 x.1).1 hx1, zero_mul]
      · rw [(h2 x.2).1 (by omega), mul_zero]
    · dsimp only [Function.comp_apply]; have := Finset.mem_antidiagonal.mp hx
      by_cases hx1 : d₁ < x.1
      · rw [(h1 x.1).1 hx1, zero_mul]; simp
      · by_cases hx2 : d₂ < x.2
        · rw [(h2 x.2).1 hx2, mul_zero]; simp
        · exact Polynomial.natDegree_mul_le.trans (by
            have := (h1 x.1).2; have := (h2 x.2).2; omega)
  have hbd_C (a : ℝ) : hasBideg (Polynomial.C (Polynomial.C a)) 0 := fun k ↦ by
    rcases k with _ | k <;> [exact ⟨by omega, by simp⟩; exact ⟨fun _ ↦ by simp, by simp⟩]
  have hbd_X (i : Fin D) : hasBideg (Φ (MvPolynomial.X i)) 1 := fun k ↦ by
    rw [show Φ (MvPolynomial.X i) = Polynomial.C (Polynomial.C (ξ.1 i) * Polynomial.X) +
        Polynomial.C (Polynomial.C (e i)) * Polynomial.X by simp [Φ]]
    rcases k with _ | _ | k
    · exact ⟨by omega, by
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul_X,
          Nat.zero_ne_one, ↓reduceIte, add_zero, Nat.sub_zero]
        exact Polynomial.natDegree_mul_le.trans (by simp)⟩
    · exact ⟨by omega, by simp⟩
    · exact ⟨fun _ ↦ by simp, by simp⟩
  have hF_bd : hasBideg F l := by
    rw [show F = ∑ s ∈ p.support, Φ (MvPolynomial.monomial s (p.coeff s)) by
      dsimp only [F]; conv_lhs => rw [p.as_sum]; rw [map_sum]]
    refine Finset.sum_induction _ (fun q ↦ hasBideg q l) (fun _ _ ↦ hbd_add)
      (fun _ ↦ ⟨fun _ ↦ by simp, by simp⟩) fun s hs ↦ ?_
    have hsl : s.sum (fun _ n ↦ n) = l := by
      simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using
        hphom (MvPolynomial.mem_support_iff.mp hs)
    have hpow {q : (ℝ[X])[X]} {d : ℕ} (hq : hasBideg q d) (n : ℕ) : hasBideg (q ^ n) (n * d) := by
      induction n with
      | zero => simpa using hbd_C 1
      | succ n ih => rw [pow_succ, Nat.succ_mul]; exact hbd_mul ih hq
    have hprod : ∀ u : Finset (Fin D),
        hasBideg (∏ i ∈ u, Φ (MvPolynomial.X i) ^ s i) (∑ i ∈ u, s i) := fun u ↦ by
      classical
      induction u using Finset.induction_on with
      | empty => simpa using hbd_C 1
      | insert a u ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        simpa [mul_one] using hbd_mul (hpow (hbd_X a) (s a)) ih
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, map_finsuppProd]
    have hC : algebraMap ℝ (ℝ[X])[X] (p.coeff s) = Polynomial.C (Polynomial.C (p.coeff s)) := rfl
    have hsum : ∑ i ∈ s.support, s i = l := hsl
    have hprod_l : hasBideg (s.prod fun a b ↦ Φ (MvPolynomial.X a ^ b)) l := by
      simpa [Finsupp.prod, map_pow, hsum] using hprod s.support
    rw [hC]; simpa [zero_add] using hbd_mul (hbd_C (p.coeff s)) hprod_l
  have hψ_eval (t s : ℝ) :
      Polynomial.eval₂ (Polynomial.evalRingHom t) s F = MvPolynomial.eval (t • ξ.1 + s • e) p := by
    let ψ : (ℝ[X])[X] →+* ℝ := Polynomial.eval₂RingHom (Polynomial.evalRingHom t) s
    change (ψ.comp Φ.toRingHom) p = (MvPolynomial.eval (t • ξ.1 + s • e)) p
    congr 1; refine MvPolynomial.ringHom_ext (fun a ↦ ?_) (fun i ↦ ?_)
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.eval_C,
        ψ, Φ, MvPolynomial.aeval_C]
      change Polynomial.eval₂ (Polynomial.evalRingHom t) s (Polynomial.C (Polynomial.C a)) = a; simp
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
        MvPolynomial.eval_X, ψ, Φ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add,
        Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.coe_evalRingHom,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]; ring
  let Q : ℝ[X] := ∑ j ∈ range (l / 2 + 1), F.coeff (2 * j) * ((1 : ℝ[X]) - Polynomial.X ^ 2) ^ j
  refine ⟨Q, (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_), fun u ↦ ?_⟩
  · have hj1 : 2 * j ≤ l := by have := Finset.mem_range.mp hj; omega
    have hdeg2 : ((1 : ℝ[X]) - Polynomial.X ^ 2).natDegree ≤ 2 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    exact Polynomial.natDegree_mul_le.trans
      ((add_le_add (hF_bd (2 * j)).2 (Polynomial.natDegree_pow_le.trans
        (Nat.mul_le_mul_left j hdeg2))).trans (by omega))
  · set t : ℝ := ⟪u.1, ξ.1⟫
    have ht_le : t ^ 2 ≤ 1 := by
      have habs : |t| ≤ 1 := by
        simpa [t, norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere ξ] using
          abs_real_inner_le_norm u.1 ξ.1
      nlinarith [sq_abs t, abs_nonneg t]
    set s : ℝ := Real.sqrt (1 - t ^ 2)
    have hs2 : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by linarith)
    have hpm (ε : ℝ) (hε : ε ^ 2 = 1) :
        (zonalHarmonic l ξ : C(_, ℝ)) u = MvPolynomial.eval (t • ξ.1 + (ε * s) • e) p := by
      have hsq : ‖t • ξ.1 + (ε * s) • e‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
          real_inner_comm, he_orth, mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul,
          Real.norm_eq_abs, Real.norm_eq_abs, norm_eq_of_mem_sphere ξ, he_norm, mul_one, mul_one,
          sq_abs, sq_abs, mul_pow, hε, one_mul, hs2]; ring
      let v : sphere (0 : EuclideanSpace ℝ (Fin D)) 1 :=
        ⟨t • ξ.1 + (ε * s) • e, mem_sphere_zero_iff_norm.mpr
          (by nlinarith [norm_nonneg (t • ξ.1 + (ε * s) • e)])⟩
      rw [zonalHarmonic_eq_of_inner_eq l ξ u v
        (by simp [t, v, inner_add_left, inner_smul_left, he_orth, norm_eq_of_mem_sphere ξ]),
        ← hpeq, sphereEval_apply]
    have heval_sum (r : ℝ) : Polynomial.eval₂ (Polynomial.evalRingHom t) r F =
        ∑ k ∈ range (l + 1), (F.coeff k).eval t * r ^ k :=
      Polynomial.eval₂_eq_sum_range' (Polynomial.evalRingHom t) (Nat.lt_succ_of_le
        (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ (hF_bd k).1 hk)) r
    have havg : (Polynomial.eval₂ (Polynomial.evalRingHom t) s F +
          Polynomial.eval₂ (Polynomial.evalRingHom t) (-s) F) / 2 = Q.eval t := by
      rw [heval_sum s, heval_sum (-s), ← Finset.sum_add_distrib, Finset.sum_div,
        ← Finset.sum_filter_add_sum_filter_not (range (l + 1)) (fun k ↦ k % 2 = 0),
        Finset.sum_eq_zero (s := (range (l + 1)).filter (fun k ↦ ¬ k % 2 = 0)) fun k hk ↦ by
          rw [(Nat.odd_iff.mpr (by have := (Finset.mem_filter.mp hk).2; omega)).neg_pow]; ring,
        add_zero, show Q.eval t =
            ∑ j ∈ range (l / 2 + 1), (F.coeff (2 * j)).eval t * (1 - t ^ 2) ^ j by
          dsimp only [Q]; rw [← Polynomial.coe_evalRingHom, map_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by simp]
      refine Finset.sum_bij (fun k _ ↦ k / 2)
        (fun k hk ↦ Finset.mem_range.mpr
          (by have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1; omega))
        (fun k₁ hk₁ k₂ hk₂ h ↦ by
          have := (Finset.mem_filter.mp hk₁).2; have := (Finset.mem_filter.mp hk₂).2; omega)
        (fun j hj ↦ ⟨2 * j, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), by omega⟩, by omega⟩)
        (fun k hk ↦ by
          have hke : k % 2 = 0 := (Finset.mem_filter.mp hk).2
          have hk2 : 2 * (k / 2) = k := by omega
          rw [(Nat.even_iff.mpr hke).neg_pow, hk2, ← hs2, ← pow_mul, hk2]; ring)
    have hu1 := hpm 1 (by norm_num); have hu2 := hpm (-1) (by norm_num)
    simp only [one_mul, neg_one_mul] at hu1 hu2
    rw [← havg, hψ_eval t s, hψ_eval t (-s), ← hu1, ← hu2]; ring

private lemma poly_eq_sum_sphericalGegenbauerPoly {D : ℕ} (hD : 2 ≤ D) (l : ℕ) :
    ∀ Q : ℝ[X], Q.natDegree ≤ l →
      ∃ c : ℕ → ℝ, Q = ∑ k ∈ range (l + 1), Polynomial.C (c k) * sphericalGegenbauerPoly ℝ D k := by
  induction l with
  | zero => intro Q hQ; exact ⟨fun _ ↦ Q.coeff 0,
      by simpa using Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQ)⟩
  | succ m ih =>
    intro Q hQ
    have hlead : (sphericalGegenbauerPoly ℝ D (m + 1)).coeff (m + 1) ≠ 0 := by
      have hne : sphericalGegenbauerPoly ℝ D (m + 1) ≠ 0 := fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) <|
        by simpa [eval_one_sphericalGegenbauerPoly ℝ hD] using congrArg (Polynomial.eval (1 : ℝ)) h
      have hlc := Polynomial.leadingCoeff_ne_zero.mpr hne
      rwa [Polynomial.leadingCoeff, natDegree_sphericalGegenbauerPoly ℝ hD (m + 1)] at hlc
    set α : ℝ := Q.coeff (m + 1) / (sphericalGegenbauerPoly ℝ D (m + 1)).coeff (m + 1)
    set R : ℝ[X] := Q - Polynomial.C α * sphericalGegenbauerPoly ℝ D (m + 1)
    obtain ⟨c, hc⟩ := ih R (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      by_cases hkm : k = m + 1
      · subst hkm; dsimp only [α]; rw [div_mul_cancel₀ _ hlead, sub_self]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ (by omega)),
          Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (natDegree_sphericalGegenbauerPoly_le ℝ D (m + 1)) (by omega)),
          mul_zero, sub_zero])
    refine ⟨fun k ↦ if k = m + 1 then α else c k, ?_⟩
    rw [Finset.sum_range_succ]; simp only [↓reduceIte]
    rw [show ∑ k ∈ range (m + 1), Polynomial.C (if k = m + 1 then α else c k) *
          sphericalGegenbauerPoly ℝ D k = R by
      rw [hc]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [show k ≠ m + 1 by have := Finset.mem_range.mp hk; omega]]; dsimp only [R]; ring

/-- **Spherical Addition Formula**: for every ambient dimension `2 ≤ D`, degree `l : ℕ`, and unit
vectors `ξ, η` on the unit sphere of `EuclideanSpace ℝ (Fin D)`, the zonal reproducing harmonic
satisfies `Z_l(η, ξ) = dim H_l(ℝ^D) * P_l^{(D)}(⟪η, ξ⟫)`. -/
theorem zonalHarmonic_apply_eq_finrank_mul_sphericalGegenbauerPoly {D : ℕ} (hD : 2 ≤ D) (l : ℕ)
    (ξ η : sphere (0 : EuclideanSpace ℝ (Fin D)) 1) :
    (zonalHarmonic l ξ : C(sphere (0 : EuclideanSpace ℝ (Fin D)) 1, ℝ)) η =
      (Module.finrank ℝ (harmonicSubmodule (Fin D) ℝ l) : ℝ) *
        (sphericalGegenbauerPoly ℝ D l).eval
          ⟪(η : EuclideanSpace ℝ (Fin D)), (ξ : EuclideanSpace ℝ (Fin D))⟫ := by
  have : Nonempty (Fin D) := ⟨⟨0, by omega⟩⟩
  obtain ⟨Q, hQdeg, hQeval⟩ := exists_poly_zonalHarmonic hD l ξ
  obtain ⟨c, hQsum⟩ := poly_eq_sum_sphericalGegenbauerPoly hD l Q hQdeg
  let f (k : ℕ) : C(sphere (0 : EuclideanSpace ℝ (Fin D)) 1, ℝ) := sphereEval (homogPoly k ξ)
  have hf_mem (k : ℕ) : f k ∈ sphericalHarmonicSubmodule (Fin D) k :=
    sphereEval_mem_sphericalHarmonicSubmodule (homogPoly_mem_harmonic hD k ξ)
  have hf_eval (k : ℕ) (u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1) :
      f k u = (sphericalGegenbauerPoly ℝ D k).eval ⟪u.1, ξ.1⟫ := sphereEval_homogPoly k ξ u
  let diff : C(sphere (0 : EuclideanSpace ℝ (Fin D)) 1, ℝ) :=
    (zonalHarmonic l ξ : C(_, ℝ)) - c l • f l
  have hdiff_mem : diff ∈ sphericalHarmonicSubmodule (Fin D) l :=
    Submodule.sub_mem _ (zonalHarmonic l ξ).2 (Submodule.smul_mem _ (c l) (hf_mem l))
  have hdiff_eq : diff = ∑ k ∈ range l, c k • f k := by
    ext u
    simp only [diff, ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.sum_apply,
      smul_eq_mul, hQeval u, hf_eval]
    rw [hQsum, Finset.sum_range_succ, ← Polynomial.coe_evalRingHom, map_add, map_sum]; simp
  let toLpMap := ContinuousMap.toLp (E := ℝ) 2
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin D))) ℝ
  have hinner_zero : ⟪toLpMap diff, toLpMap diff⟫ = 0 := by
    rw [show ⟪toLpMap diff, toLpMap diff⟫ =
      ⟪toLpMap diff, toLpMap (∑ k ∈ range l, c k • f k)⟫ by rw [hdiff_eq], map_sum, inner_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [toLpMap.map_smul, inner_smul_right]
    have h0 : ⟪toLpMap diff, toLpMap (f k)⟫ = 0 :=
      orthogonalFamily_sphericalHarmonicLpSubmodule (σ := Fin D)
        (show l ≠ k by have := Finset.mem_range.mp hk; omega)
        ⟨toLpMap diff, mem_sphericalHarmonicLpSubmodule_iff.mpr ⟨diff, hdiff_mem, rfl⟩⟩
        ⟨toLpMap (f k), mem_sphericalHarmonicLpSubmodule_iff.mpr ⟨f k, hf_mem k, rfl⟩⟩
    rw [h0, mul_zero]
  have hsub : sphericalHarmonicEquivLp l ⟨diff, hdiff_mem⟩ = sphericalHarmonicEquivLp l 0 := by
    rw [LinearEquiv.map_zero]; ext1; exact inner_self_eq_zero.mp hinner_zero
  have hzeq : (zonalHarmonic l ξ : C(_, ℝ)) = c l • f l :=
    sub_eq_zero.mp (congrArg Subtype.val ((sphericalHarmonicEquivLp l).injective hsub))
  have hcl : c l = (Module.finrank ℝ (harmonicSubmodule (Fin D) ℝ l) : ℝ) := by
    have h := congrArg (fun g : C(_, ℝ) ↦ g ξ) hzeq
    rw [zonalHarmonic_apply_self l ξ, ContinuousMap.smul_apply, smul_eq_mul, hf_eval,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere ξ, one_pow,
      eval_one_sphericalGegenbauerPoly ℝ hD l, mul_one] at h
    exact h.symm
  simpa [hcl, hf_eval] using congrArg (fun g : C(_, ℝ) ↦ g η) hzeq

private lemma finrank_harmonicSubmodule_pos {D : ℕ} (hD : 2 ≤ D) (l : ℕ) :
    0 < Module.finrank ℝ (harmonicSubmodule (Fin D) ℝ l) := by
  let ξ : sphere (0 : EuclideanSpace ℝ (Fin D)) 1 :=
    ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
  refine Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨homogPoly l ξ, homogPoly_mem_harmonic hD l ξ⟩, fun h ↦ ?_⟩
  have hev := congrArg (fun p : MvPolynomial (Fin D) ℝ ↦ sphereEval p ξ) (congrArg Subtype.val h)
  rw [sphereEval_homogPoly l ξ ξ, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere ξ, one_pow,
    eval_one_sphericalGegenbauerPoly ℝ hD l, Submodule.coe_zero, map_zero,
    ContinuousMap.zero_apply] at hev
  exact one_ne_zero hev

/-- **Schoenberg Positivity Theorem**: on any finite-dimensional real inner product space `E` of
dimension `D = finrank ℝ E ≥ 2`, for every degree `l : ℕ`, finite family of unit vectors `u`
(`‖u i‖ = 1` for `i ∈ s`), and real weights `a`, the Gegenbauer quadratic form is nonnegative:
`0 ≤ ∑ i ∈ s, ∑ j ∈ s, a i * a j * P_l^{(D)}(⟪u i, u j⟫)`. -/
theorem sum_sphericalGegenbauerPoly_nonneg {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hD : 2 ≤ Module.finrank ℝ E) (l : ℕ) (s : Finset ι) (a : ι → ℝ) (u : ι → E)
    (hu : ∀ i ∈ s, ‖u i‖ = 1) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, a i * a j *
      (sphericalGegenbauerPoly ℝ (Module.finrank ℝ E) l).eval ⟪u i, u j⟫ := by
  classical
  set D : ℕ := Module.finrank ℝ E
  let Φ : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D) := (stdOrthonormalBasis ℝ E).repr
  let us : ι → sphere (0 : EuclideanSpace ℝ (Fin D)) 1 := fun i ↦
    if hi : i ∈ s then ⟨Φ (u i), by simp [hu i hi]⟩
    else ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
  set m : ℝ := (Module.finrank ℝ (harmonicSubmodule (Fin D) ℝ l) : ℝ)
  let b := stdOrthonormalBasis ℝ (sphericalHarmonicLpSubmodule (Fin D) l)
  let Y (k) : C(sphere (0 : EuclideanSpace ℝ (Fin D)) 1, ℝ) :=
    (sphericalHarmonicEquivLp l).symm (b k)
  refine nonneg_of_mul_nonneg_right ?_
    (Nat.cast_pos.mpr (finrank_harmonicSubmodule_pos hD l) : 0 < m)
  have hstep : m * (∑ i ∈ s, ∑ j ∈ s, a i * a j *
        (sphericalGegenbauerPoly ℝ D l).eval ⟪u i, u j⟫) =
      ∑ i ∈ s, ∑ j ∈ s, a i * a j * ∑ k, Y k (us i) * Y k (us j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [show ⟪u i, u j⟫ = ⟪(us i).1, (us j).1⟫ by simp [us, hi, hj],
      ← zonalHarmonic_apply_eq_sum_orthonormalBasis l b (us j) (us i),
      zonalHarmonic_apply_eq_finrank_mul_sphericalGegenbauerPoly hD l (us j) (us i)]
    dsimp only [m]; ring
  rw [show m * (∑ i ∈ s, ∑ j ∈ s, a i * a j * (sphericalGegenbauerPoly ℝ D l).eval ⟪u i, u j⟫) =
      ∑ k, (∑ i ∈ s, a i * Y k (us i)) ^ 2 by
    rw [hstep]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := s) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

end SphericalAddition

section GramProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Gram matrix `G_{ij} = ⟪w i, w j⟫` of a linearly independent family `w : Fin m → E` is
positive definite. -/
theorem gram_posDef_of_linearIndependent {m : ℕ} {w : Fin m → E}
    (hw : LinearIndependent ℝ w) :
    (Matrix.of fun i j : Fin m ↦ ⟪w i, w j⟫).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [real_inner_comm], fun c hc ↦ ?_⟩
  have hne : ∑ i : Fin m, c i • w i ≠ 0 := fun h0 ↦
    hc (funext (Fintype.linearIndependent_iff.mp hw c h0))
  have hquad : star c ⬝ᵥ ((Matrix.of fun i j : Fin m ↦ ⟪w i, w j⟫) *ᵥ c) =
      ‖∑ i : Fin m, c i • w i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
      inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad]; exact sq_pos_of_pos (norm_pos_iff.mpr hne)

/-- The Gram matrix of a linearly independent family `w : Fin m → E` is invertible (`IsUnit`). -/
theorem isUnit_gram_of_linearIndependent {m : ℕ} {w : Fin m → E}
    (hw : LinearIndependent ℝ w) :
    IsUnit (Matrix.of fun i j : Fin m ↦ ⟪w i, w j⟫) :=
  (gram_posDef_of_linearIndependent hw).isUnit

end GramProjection

section ProjectedGegenbauerKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Musin's projected Gegenbauer kernel** $K_{\ell, W}(x, y)$ relative to a subspace
`W : Submodule ℝ E`, defined via `Polynomial.homogSphericalGegenbauer` on the orthogonal
projections `Wᗮ.starProjection x` and `Wᗮ.starProjection y` in residual dimension
`D = Module.finrank ℝ Wᗮ` (mathematically well-defined for `2 ≤ Module.finrank ℝ Wᗮ`). -/
def projectedGegenbauerKernel (W : Submodule ℝ E) (l : ℕ) (x y : E) : ℝ :=
  homogSphericalGegenbauer ℝ (Module.finrank ℝ Wᗮ) l
    ⟪Wᗮ.starProjection x, Wᗮ.starProjection y⟫
    (‖Wᗮ.starProjection x‖ ^ 2) (‖Wᗮ.starProjection y‖ ^ 2)

/-- Definitional formula for `InnerProductSpace.projectedGegenbauerKernel`. -/
theorem projectedGegenbauerKernel_def (W : Submodule ℝ E) (l : ℕ) (x y : E) :
    projectedGegenbauerKernel W l x y =
      homogSphericalGegenbauer ℝ (Module.finrank ℝ Wᗮ) l
        ⟪Wᗮ.starProjection x, Wᗮ.starProjection y⟫
        (‖Wᗮ.starProjection x‖ ^ 2) (‖Wᗮ.starProjection y‖ ^ 2) := rfl

@[simp, grind =]
theorem projectedGegenbauerKernel_zero (W : Submodule ℝ E) (x y : E) :
    projectedGegenbauerKernel W 0 x y = 1 := rfl

@[simp, grind =]
theorem projectedGegenbauerKernel_one (W : Submodule ℝ E) (x y : E) :
    projectedGegenbauerKernel W 1 x y = ⟪Wᗮ.starProjection x, Wᗮ.starProjection y⟫ := rfl

/-- Explicit degree-two formula for `projectedGegenbauerKernel`. -/
theorem projectedGegenbauerKernel_two (W : Submodule ℝ E) (x y : E) :
    projectedGegenbauerKernel W 2 x y =
      ((Module.finrank ℝ Wᗮ : ℝ) * ⟪Wᗮ.starProjection x, Wᗮ.starProjection y⟫ ^ 2 -
        ‖Wᗮ.starProjection x‖ ^ 2 * ‖Wᗮ.starProjection y‖ ^ 2) /
      ((Module.finrank ℝ Wᗮ : ℝ) - 1) :=
  homogSphericalGegenbauer_two ℝ (Module.finrank ℝ Wᗮ) _ _ _

/-- Symmetry of `projectedGegenbauerKernel` in `(x, y)`. -/
theorem projectedGegenbauerKernel_symm (W : Submodule ℝ E) (l : ℕ) (x y : E) :
    projectedGegenbauerKernel W l x y = projectedGegenbauerKernel W l y x := by
  rw [projectedGegenbauerKernel_def, projectedGegenbauerKernel_def, real_inner_comm,
    homogSphericalGegenbauer_symm]

/-- Positive-degree vanishing when the left orthogonal projection is zero. -/
theorem projectedGegenbauerKernel_eq_zero_of_starProjection_eq_zero_left
    (W : Submodule ℝ E) (k : ℕ) {x : E} (hx : Wᗮ.starProjection x = 0) (y : E) :
    projectedGegenbauerKernel W (k + 1) x y = 0 := by
  rw [projectedGegenbauerKernel_def, hx, inner_zero_left, norm_zero, zero_pow two_ne_zero]
  exact homogSphericalGegenbauer_eq_zero_of_zero_mul ℝ (Module.finrank ℝ Wᗮ) k (Or.inl rfl)

/-- Positive-degree vanishing when the right orthogonal projection is zero. -/
theorem projectedGegenbauerKernel_eq_zero_of_starProjection_eq_zero_right
    (W : Submodule ℝ E) (k : ℕ) (x : E) {y : E} (hy : Wᗮ.starProjection y = 0) :
    projectedGegenbauerKernel W (k + 1) x y = 0 := by
  rw [projectedGegenbauerKernel_symm]
  exact projectedGegenbauerKernel_eq_zero_of_starProjection_eq_zero_left W k hy x

/-- Spherical form of `projectedGegenbauerKernel` when both orthogonal components are nonzero:
`K_{l, W}(x, y) = (‖q x‖ * ‖q y‖)^l * P_l^{(D)}(⟪q x / ‖q x‖, q y / ‖q y‖⟫)`. -/
theorem projectedGegenbauerKernel_eq_norm_pow_mul_eval (W : Submodule ℝ E) (l : ℕ)
    {x y : E} (hx : Wᗮ.starProjection x ≠ 0) (hy : Wᗮ.starProjection y ≠ 0) :
    projectedGegenbauerKernel W l x y =
      (‖Wᗮ.starProjection x‖ * ‖Wᗮ.starProjection y‖) ^ l *
        (sphericalGegenbauerPoly ℝ (Module.finrank ℝ Wᗮ) l).eval
          ⟪‖Wᗮ.starProjection x‖⁻¹ • Wᗮ.starProjection x,
            ‖Wᗮ.starProjection y‖⁻¹ • Wᗮ.starProjection y⟫ := by
  have hnx : ‖Wᗮ.starProjection x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hny : ‖Wᗮ.starProjection y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  rw [projectedGegenbauerKernel_def,
    homogSphericalGegenbauer_eq_mul_eval ℝ (Module.finrank ℝ Wᗮ) l
      (mul_ne_zero hnx hny) (by ring)]
  congr 2; rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]; field_simp [hnx, hny]

/-- **Gram-inverse orthogonal projection inner product formula**: for linearly independent
`w : Fin m → E` spanning `W`,
`⟪Wᗮ.starProjection x, Wᗮ.starProjection y⟫ = ⟪x, y⟫ - (b x) ⬝ᵥ (G⁻¹ *ᵥ b y)`. -/
theorem inner_starProjection_orthogonal_eq_sub_dotProduct_inv {m : ℕ} {w : Fin m → E}
    (hw : LinearIndependent ℝ w) (x y : E) :
    ⟪(Submodule.span ℝ (Set.range w))ᗮ.starProjection x,
        (Submodule.span ℝ (Set.range w))ᗮ.starProjection y⟫ =
      ⟪x, y⟫ - (fun i : Fin m ↦ ⟪x, w i⟫) ⬝ᵥ
        ((Matrix.of fun i j : Fin m ↦ ⟪w i, w j⟫)⁻¹ *ᵥ (fun i : Fin m ↦ ⟪y, w i⟫)) := by
  set W : Submodule ℝ E := Submodule.span ℝ (Set.range w)
  set G : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ ⟪w i, w j⟫
  set by_ : Fin m → ℝ := fun i ↦ ⟪y, w i⟫
  set c : Fin m → ℝ := G⁻¹ *ᵥ by_
  set v : E := ∑ j : Fin m, c j • w j
  have hGc : G *ᵥ c = by_ := by
    dsimp only [c]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G
      ((Matrix.isUnit_iff_isUnit_det G).mp (isUnit_gram_of_linearIndependent hw)),
      Matrix.one_mulVec]
  have hvW : v ∈ W := Submodule.sum_mem W fun j _ ↦
    Submodule.smul_mem W (c j) (Submodule.subset_span (Set.mem_range_self j))
  have hyv_orth : y - v ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal]; intro u hu
    refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by
      rw [inner_add_left, ha, hb, add_zero]) (fun r a _ ha ↦ by
      rw [inner_smul_left, RCLike.conj_to_real, ha, mul_zero]) hu
    rintro _ ⟨i, rfl⟩
    rw [inner_sub_right, inner_sum,
      show ∑ j : Fin m, ⟪w i, c j • w j⟫ = (G *ᵥ c) i by
        simp only [inner_smul_right, Matrix.mulVec, dotProduct, G, Matrix.of_apply]
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _,
      hGc, show by_ i = ⟪w i, y⟫ from real_inner_comm (w i) y, sub_self]
  have hWoy : Wᗮ.starProjection y = y - v := by
    have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := W) y
    rw [Submodule.eq_starProjection_of_mem_orthogonal hvW hyv_orth] at hsum
    exact eq_sub_of_add_eq' hsum
  have hWox : Wᗮ.starProjection x = x - W.starProjection x :=
    eq_sub_of_add_eq' (Submodule.starProjection_add_starProjection_orthogonal (K := W) x)
  rw [hWox, hWoy, inner_sub_left,
    (Submodule.mem_orthogonal W (y - v)).mp hyv_orth _ (W.starProjection_apply_mem x),
    sub_zero, inner_sub_right]
  congr 1; simp only [v, inner_sum, inner_smul_right, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- **Gram-inverse orthogonal projection squared-norm formula**:
`‖Wᗮ.starProjection x‖ ^ 2 = ‖x‖ ^ 2 - (b x) ⬝ᵥ (G⁻¹ *ᵥ b x)`. -/
theorem norm_sq_starProjection_orthogonal_eq_sub_dotProduct_inv {m : ℕ} {w : Fin m → E}
    (hw : LinearIndependent ℝ w) (x : E) :
    ‖(Submodule.span ℝ (Set.range w))ᗮ.starProjection x‖ ^ 2 =
      ‖x‖ ^ 2 - (fun i : Fin m ↦ ⟪x, w i⟫) ⬝ᵥ
        ((Matrix.of fun i j : Fin m ↦ ⟪w i, w j⟫)⁻¹ *ᵥ (fun i : Fin m ↦ ⟪x, w i⟫)) := by
  simpa [real_inner_self_eq_norm_sq] using
    inner_starProjection_orthogonal_eq_sub_dotProduct_inv hw x x

/-- Direct sum-of-squares identity for `projectedGegenbauerKernel` at degree `0`. -/
theorem sum_projectedGegenbauerKernel_zero {ι : Type*} (W : Submodule ℝ E) (s : Finset ι)
    (a : ι → ℝ) (p : ι → E) :
    ∑ x ∈ s, ∑ y ∈ s, a x * a y * projectedGegenbauerKernel W 0 (p x) (p y) =
      (∑ x ∈ s, a x) ^ 2 := by
  simp only [projectedGegenbauerKernel_zero, mul_one, sq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum s (fun y ↦ a y) (a x)).symm

/-- Direct sum-of-squares identity for `projectedGegenbauerKernel` at degree `1`. -/
theorem sum_projectedGegenbauerKernel_one {ι : Type*} (W : Submodule ℝ E) (s : Finset ι)
    (a : ι → ℝ) (p : ι → E) :
    ∑ x ∈ s, ∑ y ∈ s, a x * a y * projectedGegenbauerKernel W 1 (p x) (p y) =
      ‖∑ x ∈ s, a x • Wᗮ.starProjection (p x)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [inner_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by
    rw [projectedGegenbauerKernel_one, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring

private lemma sum_traceFree_sq {ι : Type*} {D : ℕ} (hD : 2 ≤ D) (s : Finset ι)
    (a : ι → ℝ) (u : ι → Fin D → ℝ) :
    ∑ x ∈ s, ∑ y ∈ s, a x * a y *
        (((D : ℝ) * (∑ i : Fin D, u x i * u y i) ^ 2 -
          (∑ i : Fin D, u x i ^ 2) * (∑ i : Fin D, u y i ^ 2)) / ((D : ℝ) - 1)) =
      ((D : ℝ) / ((D : ℝ) - 1)) * ∑ i : Fin D, ∑ j : Fin D,
        (∑ x ∈ s, a x * (u x i * u x j - if i = j then (∑ k : Fin D, u x k ^ 2) / (D : ℝ)
          else 0)) ^ 2 := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDm1 : (D : ℝ) - 1 ≠ 0 := by
    have hD2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    linarith
  let M (x : ι) (i j : Fin D) : ℝ :=
    u x i * u x j - if i = j then (∑ k : Fin D, u x k ^ 2) / (D : ℝ) else 0
  have hM (x y : ι) : ∑ i : Fin D, ∑ j : Fin D, M x i j * M y i j =
      (∑ i : Fin D, u x i * u y i) ^ 2 -
        (∑ i : Fin D, u x i ^ 2) * (∑ i : Fin D, u y i ^ 2) / (D : ℝ) := by
    set cx : ℝ := (∑ k : Fin D, u x k ^ 2) / (D : ℝ)
    set cy : ℝ := (∑ k : Fin D, u y k ^ 2) / (D : ℝ)
    have hexp (i j : Fin D) : M x i j * M y i j =
        (u x i * u y i) * (u x j * u y j) - (if i = j then u x i ^ 2 * cy else 0) -
        (if i = j then cx * u y i ^ 2 else 0) + (if i = j then cx * cy else 0) := by
      dsimp only [M, cx, cy]; split_ifs with h <;> [subst h; skip] <;> ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, ← Finset.sum_mul, ← sq,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [cx, cy]; field_simp [hD_pos.ne']; ring
  have hswap : ∑ i : Fin D, ∑ j : Fin D, (∑ x ∈ s, a x * M x i j) ^ 2 =
      ∑ x ∈ s, ∑ y ∈ s, a x * a y * ∑ i : Fin D, ∑ j : Fin D, M x i j * M y i j := by
    have hsq (i j : Fin D) : (∑ x ∈ s, a x * M x i j) ^ 2 =
        ∑ x ∈ s, ∑ y ∈ s, a x * a y * (M x i j * M y i j) := by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
    simp_rw [hsq]
    trans ∑ i : Fin D, ∑ x ∈ s, ∑ y ∈ s, ∑ j : Fin D, a x * a y * (M x i j * M y i j)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  change _ = ((D : ℝ) / ((D : ℝ) - 1)) * ∑ i : Fin D, ∑ j : Fin D, (∑ x ∈ s, a x * M x i j) ^ 2
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [hM x y]; field_simp [hD_pos.ne', hDm1]

/-- Direct trace-free Frobenius sum-of-squares identity for `projectedGegenbauerKernel` at degree
`2` in any orthonormal basis `e` of `Wᗮ` with `2 ≤ Module.finrank ℝ Wᗮ`. -/
theorem sum_projectedGegenbauerKernel_two {ι : Type*} (W : Submodule ℝ E)
    (hD : 2 ≤ Module.finrank ℝ Wᗮ)
    (e : OrthonormalBasis (Fin (Module.finrank ℝ Wᗮ)) ℝ Wᗮ)
    (s : Finset ι) (a : ι → ℝ) (p : ι → E) :
    ∑ x ∈ s, ∑ y ∈ s, a x * a y * projectedGegenbauerKernel W 2 (p x) (p y) =
      ((Module.finrank ℝ Wᗮ : ℝ) / ((Module.finrank ℝ Wᗮ : ℝ) - 1)) *
        ∑ i : Fin (Module.finrank ℝ Wᗮ), ∑ j : Fin (Module.finrank ℝ Wᗮ),
          (∑ x ∈ s, a x *
            (⟪Wᗮ.starProjection (p x), (e i : E)⟫ * ⟪Wᗮ.starProjection (p x), (e j : E)⟫ -
              if i = j then ‖Wᗮ.starProjection (p x)‖ ^ 2 / (Module.finrank ℝ Wᗮ : ℝ)
              else 0)) ^ 2 := by
  let u (x : ι) (i : Fin (Module.finrank ℝ Wᗮ)) : ℝ := ⟪Wᗮ.starProjection (p x), (e i : E)⟫
  have hparseval (x y : ι) :
      ∑ i, u x i * u y i = ⟪Wᗮ.starProjection (p x), Wᗮ.starProjection (p y)⟫ := by
    have h := e.sum_inner_mul_inner (Wᗮ.orthogonalProjectionOnto (p x))
      (Wᗮ.orthogonalProjectionOnto (p y))
    have h1 (i : Fin (Module.finrank ℝ Wᗮ)) :
        ⟪Wᗮ.orthogonalProjectionOnto (p x), e i⟫ * ⟪e i, Wᗮ.orthogonalProjectionOnto (p y)⟫ =
        u x i * u y i := by
      rw [real_inner_comm (Wᗮ.orthogonalProjectionOnto (p y)) (e i)]; rfl
    simp_rw [h1] at h; exact h
  have hnorm (x : ι) : ∑ i, u x i ^ 2 = ‖Wᗮ.starProjection (p x)‖ ^ 2 := by
    rw [show ∑ i, u x i ^ 2 = ∑ i, u x i * u x i by simp_rw [sq], hparseval x x,
      real_inner_self_eq_norm_sq]
  simpa only [u, hparseval, hnorm, projectedGegenbauerKernel_two] using
    sum_traceFree_sq hD s a u

/-- **Musin's General Positivity Theorem**: for every subspace `W : Submodule ℝ E` with
`2 ≤ Module.finrank ℝ Wᗮ`, every degree `l : ℕ`, finite index set `s`, real weights `a`, and
vectors `p`, the projected Gegenbauer quadratic form is nonnegative:
`0 ≤ ∑ x ∈ s, ∑ y ∈ s, a x * a y * projectedGegenbauerKernel W l (p x) (p y)`. -/
theorem sum_projectedGegenbauerKernel_nonneg {ι : Type*} (W : Submodule ℝ E)
    (hD : 2 ≤ Module.finrank ℝ Wᗮ) (l : ℕ) (s : Finset ι) (a : ι → ℝ) (p : ι → E) :
    0 ≤ ∑ x ∈ s, ∑ y ∈ s, a x * a y * projectedGegenbauerKernel W l (p x) (p y) := by
  classical
  rcases l with _ | k
  · rw [sum_projectedGegenbauerKernel_zero]; exact sq_nonneg _
  · set s₀ : Finset ι := s.filter (fun x ↦ Wᗮ.starProjection (p x) ≠ 0)
    have hred : ∑ x ∈ s, ∑ y ∈ s, a x * a y * projectedGegenbauerKernel W (k + 1) (p x) (p y) =
        ∑ x ∈ s₀, ∑ y ∈ s₀, a x * a y * projectedGegenbauerKernel W (k + 1) (p x) (p y) := by
      have h1 (x : ι) (_ : x ∈ s) :
          ∑ y ∈ s, a x * a y * projectedGegenbauerKernel W (k + 1) (p x) (p y) =
          ∑ y ∈ s₀, a x * a y * projectedGegenbauerKernel W (k + 1) (p x) (p y) := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun y _ ↦ ?_
        split_ifs with hy
        · rfl
        · push Not at hy
          rw [projectedGegenbauerKernel_eq_zero_of_starProjection_eq_zero_right W k (p x) hy,
            mul_zero]
      rw [Finset.sum_congr rfl h1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs with hx
      · rfl
      · push Not at hx
        exact Finset.sum_eq_zero fun y _ ↦ by
          rw [projectedGegenbauerKernel_eq_zero_of_starProjection_eq_zero_left W k hx (p y),
            mul_zero]
    let a' : ι → ℝ := fun x ↦ a x * ‖Wᗮ.starProjection (p x)‖ ^ (k + 1)
    let u : ι → Wᗮ := fun x ↦
      ⟨‖Wᗮ.starProjection (p x)‖⁻¹ • Wᗮ.starProjection (p x),
        Submodule.smul_mem Wᗮ _ (Wᗮ.starProjection_apply_mem (p x))⟩
    have hu : ∀ x ∈ s₀, ‖u x‖ = 1 := fun x hx ↦ by
      have hne : Wᗮ.starProjection (p x) ≠ 0 := (Finset.mem_filter.mp hx).2
      change ‖‖Wᗮ.starProjection (p x)‖⁻¹ • Wᗮ.starProjection (p x)‖ = 1
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
    have heq : ∑ x ∈ s₀, ∑ y ∈ s₀, a x * a y * projectedGegenbauerKernel W (k + 1) (p x) (p y) =
        ∑ x ∈ s₀, ∑ y ∈ s₀, a' x * a' y *
          (sphericalGegenbauerPoly ℝ (Module.finrank ℝ Wᗮ) (k + 1)).eval ⟪u x, u y⟫ :=
      Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ by
        rw [projectedGegenbauerKernel_eq_norm_pow_mul_eval W (k + 1)
          (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2, mul_pow]
        change a x * a y * _ = a' x * a' y *
          (sphericalGegenbauerPoly ℝ (Module.finrank ℝ Wᗮ) (k + 1)).eval
            ⟪‖Wᗮ.starProjection (p x)‖⁻¹ • Wᗮ.starProjection (p x),
              ‖Wᗮ.starProjection (p y)‖⁻¹ • Wᗮ.starProjection (p y)⟫
        dsimp only [a']; ring
    rw [hred, heq]
    exact sum_sphericalGegenbauerPoly_nonneg (E := Wᗮ) hD (k + 1) s₀ a' u hu

/-- Matrix form of Musin's Positivity Theorem: the projected Gegenbauer kernel matrix
`(K_{l, W}(p i, p j))_{i, j}` is positive semidefinite whenever `2 ≤ Module.finrank ℝ Wᗮ`. -/
theorem posSemidef_projectedGegenbauerKernel {ι : Type*} [Finite ι] (W : Submodule ℝ E)
    (hD : 2 ≤ Module.finrank ℝ Wᗮ) (l : ℕ) (p : ι → E) :
    (Matrix.of fun i j : ι ↦ projectedGegenbauerKernel W l (p i) (p j)).PosSemidef := by
  have := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [projectedGegenbauerKernel_symm], fun a ↦ ?_⟩
  rw [show star a ⬝ᵥ ((Matrix.of fun i j : ι ↦ projectedGegenbauerKernel W l (p i) (p j)) *ᵥ a) =
      ∑ i : ι, ∑ j : ι, a i * a j * projectedGegenbauerKernel W l (p i) (p j) by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring]
  exact sum_projectedGegenbauerKernel_nonneg W hD l Finset.univ a p

/-- Sharpness witness: Schoenberg positivity fails off the unit sphere
(`u 0 = (1/2) • e_0` in `ℝ^3` gives `P_2^{(3)}(1/4) = -13/32 < 0`). -/
theorem exists_neg_sum_sphericalGegenbauerPoly_off_sphere :
    ∃ (u : Fin 1 → EuclideanSpace ℝ (Fin 3)) (a : Fin 1 → ℝ),
      u 0 ≠ 0 ∧
      ∑ i : Fin 1, ∑ j : Fin 1, a i * a j *
        (sphericalGegenbauerPoly ℝ 3 2).eval ⟪u i, u j⟫ < 0 := by
  let u : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ (1 / 2 : ℝ) • EuclideanSpace.single 0 1
  refine ⟨u, fun _ ↦ 1, fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h; norm_num [u] at h0, ?_⟩
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul,
    sphericalGegenbauerPoly_three_two, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, u, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, EuclideanSpace.inner_single_left]
  norm_num

/-- Sharpness of `2 ≤ D` for spherical harmonics: in dimension `1`, there are no nonzero
homogeneous harmonic polynomials of degree `l ≥ 2` (`H_l(ℝ^1) = ⊥`), in contrast to `2 ≤ D`
where `0 < finrank ℝ (H_l(ℝ^D))` for every `l`. -/
theorem harmonicSubmodule_fin_one_eq_bot {l : ℕ} (hl : 2 ≤ l) :
    harmonicSubmodule (Fin 1) ℝ l = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro p hp
  obtain ⟨hphom, hΔ⟩ := mem_harmonicSubmodule_iff.mp hp
  ext d
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_cases hd : d 0 = l
  · set d' : Fin 1 →₀ ℕ := Finsupp.single 0 (l - 2)
    set d'' : Fin 1 →₀ ℕ := d' + Finsupp.single 0 1
    have hd_eq : d'' + Finsupp.single 0 1 = d := Finsupp.ext fun i ↦ by
      rw [Fin.eq_zero i]
      simp [d'', d', hd]; omega
    have hlap0 : (MvPolynomial.laplacian p).coeff d' = 0 := by rw [hΔ]; simp
    rw [MvPolynomial.laplacian_apply, Fin.sum_univ_one] at hlap0
    have hc1 : (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 p)).coeff d' =
        ((l - 1 : ℕ) : ℝ) * (l : ℝ) * p.coeff d := by
      rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv]
      change p.coeff (d'' + Finsupp.single 0 1) * ((d'' 0 : ℝ) + 1) * ((d' 0 : ℝ) + 1) = _
      rw [hd_eq]
      have h1 : (d' 0 : ℝ) + 1 = ((l - 1 : ℕ) : ℝ) := by
        simp only [d', Finsupp.single_eq_same]
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      have h2 : (d'' 0 : ℝ) + 1 = (l : ℝ) := by
        simp only [d'', d', Finsupp.add_apply, Finsupp.single_eq_same]
        rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
      rw [h1, h2]; ring
    rw [hc1] at hlap0
    have hne : ((l - 1 : ℕ) : ℝ) * (l : ℝ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
    exact (mul_eq_zero.mp hlap0).resolve_left hne
  · by_contra hne
    have hdeg : d.sum (fun _ n ↦ n) = l := by
      simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using hphom hne
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_one] at hdeg
    exact hd hdeg

/-- Sharpness of the residual dimension `D = Module.finrank ℝ Wᗮ` in Musin positivity:
for every `2 ≤ D'` strictly below `Module.finrank ℝ Wᗮ`, evaluating the lower-dimensional
degree-`2` homogeneous kernel `K_2^{(D')}` (whose denominator `D' - 1 ≥ 1` is nonzero) on
orthogonal projections onto `Wᗮ` fails to be positive semidefinite. -/
theorem exists_neg_sum_homogSphericalGegenbauer_of_lt_finrank
    (W : Submodule ℝ E) {D' : ℕ} (hD' : 2 ≤ D') (hlt : D' < Module.finrank ℝ Wᗮ) :
    ∃ (p : Fin (D' + 1) → E) (a : Fin (D' + 1) → ℝ),
      ∑ i : Fin (D' + 1), ∑ j : Fin (D' + 1), a i * a j *
        homogSphericalGegenbauer ℝ D' 2
          ⟪Wᗮ.starProjection (p i), Wᗮ.starProjection (p j)⟫
          (‖Wᗮ.starProjection (p i)‖ ^ 2) (‖Wᗮ.starProjection (p j)‖ ^ 2) < 0 := by
  let e := stdOrthonormalBasis ℝ Wᗮ
  let p : Fin (D' + 1) → E := fun i ↦ (e ⟨i.1, by omega⟩ : E)
  refine ⟨p, fun _ ↦ 1, ?_⟩
  have hproj (i : Fin (D' + 1)) : Wᗮ.starProjection (p i) = p i :=
    Submodule.starProjection_eq_self_iff.mpr (e ⟨i.1, by omega⟩).2
  have hnorm (i : Fin (D' + 1)) : ‖p i‖ = 1 := e.orthonormal.1 ⟨i.1, by omega⟩
  have hinner (i j : Fin (D' + 1)) : ⟪p i, p j⟫ = if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst hij; simp [hnorm]
    · simp only [hij, ↓reduceIte]
      exact e.orthonormal.2 (fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h)))
  have hterm (i j : Fin (D' + 1)) :
      (1 : ℝ) * 1 * homogSphericalGegenbauer ℝ D' 2
        ⟪Wᗮ.starProjection (p i), Wᗮ.starProjection (p j)⟫
        (‖Wᗮ.starProjection (p i)‖ ^ 2) (‖Wᗮ.starProjection (p j)‖ ^ 2) =
      ((D' : ℝ) * (if i = j then (1 : ℝ) else 0) - 1) / ((D' : ℝ) - 1) := by
    rw [one_mul, one_mul, hproj i, hproj j, homogSphericalGegenbauer_two, hinner i j,
      hnorm i, hnorm j]
    split_ifs <;> ring
  simp_rw [hterm, ← Finset.sum_div]
  have hnum : ∑ i : Fin (D' + 1), ∑ j : Fin (D' + 1),
        ((D' : ℝ) * (if i = j then (1 : ℝ) else 0) - 1) = -((D' : ℝ) + 1) := by
    simp only [Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring
  rw [hnum]
  have hD'_pos : (0 : ℝ) < (D' : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (D' : ℝ) := by exact_mod_cast hD'
    linarith
  have hneg : -((D' : ℝ) + 1) < 0 := neg_lt_zero.mpr (by positivity)
  exact div_neg_of_neg_of_pos hneg hD'_pos

end ProjectedGegenbauerKernel

end InnerProductSpace
