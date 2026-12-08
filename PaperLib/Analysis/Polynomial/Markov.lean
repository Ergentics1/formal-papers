module

public import CslibFrontier.Foundations.Analysis.MarkovBrothersInequality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.LinearAlgebra.Lagrange

/-!
# Szegő–Bernstein, A. A. Markov, Exterior Chebyshev Bounds, and Chebyshev–Remez Amplification

Derivative enclosures, Chebyshev endpoint formulas, exterior Lagrange majorants, and subinterval
amplification for real algebraic polynomials (`Polynomial.szego_bernstein_Icc`,
`Polynomial.abs_eval_iterate_derivative_le_exterior`,
`Polynomial.sSup_abs_eval_derivative_le_sq_mul_sSup`,
`Polynomial.sSup_abs_eval_derivative_eq_sq_mul_iff`,
`Polynomial.abs_eval_le_T_subinterval_of_mem_Icc`).

## Main declarations

- `szego_bernstein_Icc`, `sqrt_one_sub_sq_mul_abs_eval_derivative_le`, `szego_bernstein_interval`,
  `sqrt_mul_abs_eval_derivative_le_interval`
- `eval_one_iterate_derivative_T`, `abs_eval_iterate_derivative_le_exterior`
- `abs_eval_derivative_le_T_collar`, `sSup_abs_eval_derivative_le_sq_mul_sSup`,
  `sSup_abs_eval_derivative_eq_sq_mul_iff`, `abs_eval_le_T_subinterval_of_mem_Icc`
-/

public section

namespace Polynomial

open Chebyshev (T U node sumNodes)
open Real (pi cos sin arccos cosh arcosh)

section Helpers
private lemma degree_le_of_coeff_eq_zero {R : Type*} [Semiring R] {p : R[X]} {n : ℕ}
    (hdeg : ∀ k > n, p.coeff k = 0) : p.degree ≤ n :=
  (degree_le_iff_coeff_zero p n).mpr fun k hk ↦ hdeg k (WithBot.coe_lt_coe.mp hk)

private lemma coeff_eq_zero_of_degree_le_nat {R : Type*} [Semiring R] {p : R[X]} {n : ℕ}
    (hdeg : p.degree ≤ n) : ∀ k > n, p.coeff k = 0 :=
  fun k hk ↦ (degree_le_iff_coeff_zero p n).mp hdeg k (WithBot.coe_lt_coe.mpr hk)

private lemma eq_zero_of_forall_Icc_eval_eq_zero {p : ℝ[X]} {n : ℕ} (hdeg : p.degree ≤ n)
    (hz : ∀ x ∈ Set.Icc (-1 : ℝ) 1, p.eval x = 0) : p = 0 := by
  refine eq_zero_of_degree_lt_of_eval_index_eq_zero (Finset.range (n + 1))
    (Chebyshev.strictAntiOn_node n).injOn ?_ fun i _ ↦ hz _ Chebyshev.node_mem_Icc
  rw [Finset.card_range]; exact lt_of_le_of_lt hdeg (WithBot.coe_lt_coe.mpr n.lt_succ_self)

private lemma iterate_derivative_comp_neg_X (p : ℝ[X]) (k : ℕ) :
    derivative^[k] (p.comp (-X)) = C ((-1 : ℝ) ^ k) * (derivative^[k] p).comp (-X) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    have h1 : (p.comp (-X)).derivative = -(p.derivative.comp (-X)) := by
      rw [derivative_comp, derivative_neg, derivative_X]; ring
    rw [Function.iterate_succ_apply, h1, iterate_derivative_neg, ih p.derivative,
      Function.iterate_succ_apply, pow_succ', C_mul, C_neg, C_1]; ring

private lemma eval_iterate_derivative_comp_neg_X (p : ℝ[X]) (k : ℕ) (x : ℝ) :
    (derivative^[k] (p.comp (-X))).eval x = (-1 : ℝ) ^ k * (derivative^[k] p).eval (-x) := by
  rw [iterate_derivative_comp_neg_X, eval_mul, eval_C, eval_comp, eval_neg, eval_X]

private lemma chebyshev_T_comp_neg_X (n : ℕ) : (T ℝ n).comp (-X) = C ((-1 : ℝ) ^ n) * T ℝ n :=
  Polynomial.funext fun y ↦ by simp [eval_comp, Chebyshev.T_eval_neg]

private lemma degree_comp_neg_X_le {q : ℝ[X]} {n : ℕ} (hq : q.degree ≤ n) :
    (q.comp (-X)).degree ≤ n := by
  by_cases hq0 : q = 0; · simp [hq0]
  rw [degree_eq_natDegree hq0] at hq
  exact degree_le_natDegree.trans ((WithBot.coe_le_coe.mpr (by simp [natDegree_comp])).trans hq)

private lemma abs_eval_comp_neg_X_le {p : ℝ[X]} {M : ℝ}
    (hbnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |p.eval u| ≤ M) :
    ∀ u ∈ Set.Icc (-1 : ℝ) 1, |(p.comp (-X)).eval u| ≤ M := fun u hu ↦ by
  simpa [eval_comp] using hbnd (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩

private lemma degree_C_inv_mul_le {p : ℝ[X]} {n : ℕ} (M : ℝ) (hdeg : p.degree ≤ n) :
    (C M⁻¹ * p).degree ≤ n := (degree_mul_le _ _).trans (by grw [degree_C_le, zero_add, hdeg])

private lemma abs_eval_C_inv_mul_le_one {p : ℝ[X]} {M : ℝ} (hM : 0 < M)
    (hbnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |p.eval u| ≤ M) :
    ∀ u ∈ Set.Icc (-1 : ℝ) 1, |(C M⁻¹ * p).eval u| ≤ 1 := fun u hu ↦ by
  simp only [eval_mul, eval_C, abs_mul, abs_of_pos (inv_pos.mpr hM)]
  exact inv_mul_le_one_of_le₀ (hbnd u hu) hM.le

private lemma exists_eq_C_add_C_mul_X {p : ℝ[X]} (hdeg : ∀ k > 1, p.coeff k = 0) :
    ∃ a b : ℝ, p = C a + C b * X := ⟨p.coeff 0, p.coeff 1, by
  ext (_ | _ | k); · simp
  · simp
  · simp [hdeg (k + 2) (by omega)]⟩

private lemma affine_degree_one_bound {p : ℝ[X]} {M : ℝ}
    (hdeg : ∀ k > 1, p.coeff k = 0) (hbnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |p.eval u| ≤ M) (x : ℝ) :
    |p.derivative.eval x| ≤ M := by
  obtain ⟨a, b, rfl⟩ := exists_eq_C_add_C_mul_X hdeg
  have h1 := hbnd 1 (by norm_num); have hm1 := hbnd (-1) (by norm_num)
  simp only [eval_add, eval_C, eval_mul, eval_X, mul_one, mul_neg, derivative_add,
    derivative_C, derivative_mul, derivative_X, zero_add, zero_mul] at h1 hm1 ⊢
  rw [show b = ((a + b) - (a + -b)) / 2 by ring, abs_div, show |(2 : ℝ)| = 2 by norm_num]
  linarith [abs_sub (a + b) (a + -b)]

private noncomputable def affineRescale (a b : ℝ) (p : ℝ[X]) : ℝ[X] :=
  p.comp (C ((a + b) / 2) + C ((b - a) / 2) * X)

private lemma coeff_affineRescale_eq_zero {a b : ℝ} {p : ℝ[X]} {n : ℕ}
    (hdeg : ∀ k > n, p.coeff k = 0) : ∀ k > n, (affineRescale a b p).coeff k = 0 := by
  refine coeff_eq_zero_of_degree_le_nat (degree_le_of_natDegree_le ?_)
  have hlin : (C ((a + b) / 2) + C ((b - a) / 2) * X).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
  have hp_nd : p.natDegree ≤ n := natDegree_le_iff_coeff_eq_zero.mpr hdeg
  exact natDegree_comp.trans_le (by nlinarith)

private lemma eval_affineRescale (a b : ℝ) (p : ℝ[X]) (u : ℝ) :
    (affineRescale a b p).eval u = p.eval ((a + b) / 2 + (b - a) / 2 * u) := by
  simp [affineRescale, eval_comp]

private lemma derivative_eval_affineRescale (a b : ℝ) (p : ℝ[X]) (u : ℝ) :
    (affineRescale a b p).derivative.eval u =
      (b - a) / 2 * p.derivative.eval ((a + b) / 2 + (b - a) / 2 * u) := by
  simp only [affineRescale, derivative_comp, derivative_add, derivative_C, derivative_mul,
    derivative_X, zero_add, mul_one, zero_mul, eval_mul, eval_comp, eval_add, eval_C, eval_X]

private lemma abs_eval_affineRescale_le {a b M : ℝ} {p : ℝ[X]} (hab : a < b)
    (hbnd : ∀ s ∈ Set.Icc a b, |p.eval s| ≤ M) :
    ∀ u ∈ Set.Icc (-1 : ℝ) 1, |(affineRescale a b p).eval u| ≤ M := fun u hu ↦ by
  rw [eval_affineRescale]; exact hbnd _ ⟨by nlinarith [hu.1, hab], by nlinarith [hu.2, hab]⟩

private lemma affine_inv_mem_Icc {a b t : ℝ} (hab : a < b) (ht : t ∈ Set.Icc a b) :
    (2 * t - (a + b)) / (b - a) ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨(le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith [ht.1]),
    (div_le_iff₀ (sub_pos.mpr hab)).mpr (by linarith [ht.2])⟩

private lemma one_le_abs_affine_inv {c d t : ℝ} (hcd : c < d) (ht : t ∉ Set.Ioo c d) :
    1 ≤ |(2 * t - (c + d)) / (d - c)| := by
  have hdc : 0 < d - c := sub_pos.mpr hcd; rcases le_or_gt t c with htc | hct
  · exact le_abs.mpr (Or.inr (le_neg.mpr ((div_le_iff₀ hdc).mpr (by linarith))))
  · have hdt : d ≤ t := by by_contra! htd; exact ht ⟨hct, htd⟩
    exact le_abs.mpr (Or.inl ((le_div_iff₀ hdc).mpr (by linarith)))

private lemma affine_eval_inv {a b : ℝ} (hab : a < b) (t : ℝ) :
    (a + b) / 2 + (b - a) / 2 * ((2 * t - (a + b)) / (b - a)) = t := by
  have : b - a ≠ 0 := (sub_pos.mpr hab).ne'; field_simp; ring

end Helpers

section SzegoBernstein
open Complex (exp I)
private lemma eval_div_derivative_prod_X_sub_C (s : Multiset ℂ) {z : ℂ} (hz : ∀ α ∈ s, z ≠ α) :
    ((s.map fun α ↦ X - C α).prod).derivative.eval z /
        ((s.map fun α ↦ X - C α).prod).eval z = (s.map fun α ↦ (z - α)⁻¹).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons α s ih =>
    have hzα : z - α ≠ 0 := sub_ne_zero.mpr (hz α (Multiset.mem_cons_self α s))
    have hzs : ∀ β ∈ s, z ≠ β := fun β hβ ↦ hz β (Multiset.mem_cons_of_mem hβ)
    have hPz : ((s.map fun β ↦ X - C β).prod).eval z ≠ 0 := by
      rw [Polynomial.eval_multiset_prod, Multiset.map_map]; refine Multiset.prod_ne_zero ?_
      simp only [Multiset.mem_map, Function.comp_apply, eval_sub, eval_X, eval_C]
      rintro ⟨β, hβ, h0⟩; exact hzs β hβ (sub_eq_zero.mp h0)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      eval_add, eval_mul, eval_mul, eval_sub, eval_X, eval_C, ← ih hzs]; field_simp

private lemma re_div_sub_le_half {z α : ℂ} (hz : ‖z‖ = 1) (hα : 1 < ‖α‖) :
    (z / (z - α)).re ≤ 1 / 2 := by
  have hns : 0 < Complex.normSq (z - α) :=
    Complex.normSq_pos.mpr fun h ↦ by rw [sub_eq_zero.mp h] at hz; linarith
  have hid : (2 * (z / (z - α)).re - 1) * Complex.normSq (z - α) = ‖z‖ ^ 2 - ‖α‖ ^ 2 := by
    rw [Complex.div_re, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    have hne := hns.ne'; field_simp [hne]; simp only [Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im]; ring
  rw [hz] at hid; nlinarith [norm_nonneg α]

private lemma re_multiset_sum (s : Multiset ℂ) : s.sum.re = (s.map Complex.re).sum :=
  Multiset.induction_on s (by simp) fun a t ih ↦ by simp [ih]

private lemma mul_multiset_sum (c : ℂ) (s : Multiset ℂ) : c * s.sum = (s.map (c * ·)).sum :=
  Multiset.induction_on s (by simp) fun a t ih ↦ by simp [mul_add, ih]

private lemma eval_map_ofReal (q : ℝ[X]) (y : ℝ) :
    (q.map (algebraMap ℝ ℂ)).eval (y : ℂ) = ((q.eval y : ℝ) : ℂ) :=
  q.induction_on (by simp) (fun r s hr hs ↦ by simp [hr, hs]) fun m a _ ↦ by simp

private lemma norm_le_norm_two_mul_sub_of_re_le {w : ℂ} {m : ℝ} (hm : 0 ≤ m) (hre : w.re ≤ m) :
    ‖w‖ ≤ ‖(2 * m : ℂ) - w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq]
  have : Complex.normSq ((2 * m : ℂ) - w) - Complex.normSq w = 4 * m * (m - w.re) := by
    simp [Complex.normSq_apply]; ring
  nlinarith

private lemma unitCircle_log_deriv_bound {Q : ℂ[X]} {d : ℕ} (hd : Q.natDegree ≤ 2 * d)
    {M : ℝ} (hM : 0 < M) (hQ : ∀ w : ℂ, ‖w‖ = 1 → ‖Q.eval w‖ ≤ M)
    {z β : ℂ} (hz : ‖z‖ = 1) (hβ : 1 < ‖β‖) : ‖z * Q.derivative.eval z‖ ≤
      ‖((2 * d : ℂ) * Q.eval z - z * Q.derivative.eval z) - (2 * d * M : ℝ) * β‖ := by
  let G : ℂ[X] := Q - C (β * (M : ℂ))
  have hG_ne : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, G.eval w ≠ 0 := fun w hw h0 ↦ by
    have h1 : Q.eval w = β * (M : ℂ) := sub_eq_zero.mp (by simpa [G] using h0)
    have h2 : ‖Q.eval w‖ = ‖β‖ * M := by
      rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM.le]
    rw [← closure_ball (0 : ℂ) one_ne_zero] at hw
    have h3 := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      Q.differentiable.diffContOnCl (fun ζ hζ ↦ hQ ζ (by
        rwa [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hζ)) hw
    nlinarith
  have hGz : G.eval z ≠ 0 := hG_ne z (by simp [hz]); have hG0 : G ≠ 0 := fun h ↦ hGz (by simp [h])
  have hG_deg : G.natDegree ≤ 2 * d :=
    (natDegree_sub_le _ _).trans (max_le hd ((natDegree_C _).trans_le (Nat.zero_le _)))
  have hroots_gt : ∀ α ∈ G.roots, 1 < ‖α‖ := fun α hα ↦ by
    by_contra! hle; exact hG_ne α (by simpa using hle) ((mem_roots hG0).mp hα)
  have hlog : z * G.derivative.eval z / G.eval z = (G.roots.map fun α ↦ z / (z - α)).sum := by
    let P : ℂ[X] := (G.roots.map fun α ↦ X - C α).prod
    have hz_ne : ∀ α ∈ G.roots, z ≠ α := fun α hα heq ↦ lt_irrefl _ (heq ▸ hz ▸ hroots_gt α hα)
    have hGP : G = C G.leadingCoeff * P := (IsAlgClosed.splits G).eq_prod_roots
    have hG_div : G.derivative.eval z / G.eval z = P.derivative.eval z / P.eval z := by
      rw [hGP, derivative_C_mul, eval_mul, eval_mul, eval_C]
      exact mul_div_mul_left _ _ (leadingCoeff_ne_zero.mpr hG0)
    rw [mul_div_assoc, hG_div, eval_div_derivative_prod_X_sub_C G.roots hz_ne, mul_multiset_sum,
      Multiset.map_map]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun α _ ↦ by dsimp; ring)
  have hre : (z * G.derivative.eval z / G.eval z).re ≤ (d : ℝ) := by
    rw [hlog, re_multiset_sum, Multiset.map_map]
    refine (Multiset.sum_map_le_sum_map _ (fun _ ↦ (1 / 2 : ℝ)) fun α hα ↦
      re_div_sub_le_half hz (hroots_gt α hα)).trans ?_
    have hcard : (G.roots.card : ℝ) ≤ (2 * d : ℕ) := by exact_mod_cast G.card_roots'.trans hG_deg
    simp only [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
    push_cast at hcard; linarith
  have hmul := mul_le_mul_of_nonneg_right
    (norm_le_norm_two_mul_sub_of_re_le (Nat.cast_nonneg d) hre) (norm_nonneg (G.eval z))
  have hG_deriv : G.derivative = Q.derivative := by simp [G]
  have hrhs : ‖(2 * (d : ℝ) : ℂ) - z * G.derivative.eval z / G.eval z‖ * ‖G.eval z‖ =
      ‖((2 * d : ℂ) * Q.eval z - z * Q.derivative.eval z) - (2 * d * M : ℝ) * β‖ := by
    rw [← norm_mul]; congr 1; rw [sub_mul, div_mul_cancel₀ _ hGz, hG_deriv]
    simp only [G, eval_sub, eval_C]; push_cast; ring
  rwa [← norm_mul, div_mul_cancel₀ _ hGz, hrhs, hG_deriv] at hmul

private noncomputable def unitCircleLift (n : ℕ) (p : ℝ[X]) : ℂ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (p.coeff k : ℂ) * X ^ (n - k) * (C (2⁻¹ : ℂ) * (X ^ 2 + 1)) ^ k

private lemma unitCircleLift_props {p : ℝ[X]} {n : ℕ} (hdeg : ∀ k > n, p.coeff k = 0) :
    (unitCircleLift n p).natDegree ≤ 2 * n ∧ ∀ w : ℂ, (unitCircleLift n p).eval (exp (w * I)) =
      exp ((n : ℂ) * w * I) * (p.map (algebraMap ℝ ℂ)).eval (Complex.cos w) := by
  refine ⟨(natDegree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_), fun w ↦ ?_⟩
  · have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 : (C (p.coeff k : ℂ) * X ^ (n - k)).natDegree ≤ n - k :=
      natDegree_mul_le.trans (by simp)
    have h2 : (C (2⁻¹ : ℂ) * (X ^ 2 + 1)).natDegree ≤ 2 :=
      natDegree_mul_le.trans (by linarith [natDegree_C (2⁻¹ : ℂ),
        (natDegree_add_le (X ^ 2 : ℂ[X]) 1).trans (by simp : max _ _ ≤ 2)])
    have h3 := natDegree_pow_le.trans (Nat.mul_le_mul_left k h2)
    exact natDegree_mul_le.trans (by omega)
  · set ζ := exp (w * I)
    have hcos_ζ : (2⁻¹ : ℂ) * (ζ ^ 2 + 1) = ζ * Complex.cos w := by
      have hζ_inv : exp (-(w * I)) * ζ = 1 := by
        rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      rw [Complex.cos, ← hζ_inv]; simp only [ζ, neg_mul]; ring
    have hle : (p.map (algebraMap ℝ ℂ)).natDegree ≤ n := by
      simpa using natDegree_le_iff_coeff_eq_zero.mpr hdeg
    have hp_sum : (p.map (algebraMap ℝ ℂ)).eval (Complex.cos w) =
        ∑ k ∈ Finset.range (n + 1), (p.coeff k : ℂ) * (Complex.cos w) ^ k := by
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le hle)]; simp
    rw [hp_sum, show exp ((n : ℂ) * w * I) = ζ ^ n by
      rw [← Complex.exp_nat_mul]; ring_nf, Finset.mul_sum]
    simp only [unitCircleLift, eval_finsetSum, eval_mul, eval_pow, eval_C, eval_add, eval_X,
      eval_one, hcos_ζ]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [mul_pow]; have hpow : ζ ^ (n - k) * ζ ^ k = ζ ^ n := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    linear_combination (p.coeff k : ℂ) * (Complex.cos w) ^ k * hpow

/-- **Quadratic Szegő–Bernstein inequality on $[-1, 1]$**: if $p$ has degree at most $n$ and
$|p| \le M$ on $[-1, 1]$, then $(1 - x^2)\,(p'(x))^2 + n^2\,(p(x))^2 \le n^2 M^2$ on $[-1, 1]$. -/
theorem szego_bernstein_Icc {p : ℝ[X]} {n : ℕ} (hdeg : ∀ k > n, p.coeff k = 0)
    {M : ℝ} (hbnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |p.eval u| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (1 - x ^ 2) * (p.derivative.eval x) ^ 2 + (n : ℝ) ^ 2 * (p.eval x) ^ 2 ≤
      (n : ℝ) ^ 2 * M ^ 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hbnd 0 (by norm_num))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero
      (natDegree_le_iff_coeff_eq_zero.mpr hdeg)), derivative_C, eval_zero]; simp
  rcases eq_or_lt_of_le hM0 with rfl | hM
  · simp [eq_zero_of_forall_Icc_eval_eq_zero (degree_le_of_coeff_eq_zero hdeg)
      fun u hu ↦ abs_nonpos_iff.mp (hbnd u hu)]
  set θ := arccos x; have hcos : cos θ = x := Real.cos_arccos hx.1 hx.2
  have hsin_sq : sin θ ^ 2 = 1 - x ^ 2 := (by rw [← hcos]; linarith [Real.sin_sq_add_cos_sq θ])
  let pc : ℂ[X] := p.map (algebraMap ℝ ℂ); let Q : ℂ[X] := unitCircleLift n p
  obtain ⟨hQ_deg, hQ_exp⟩ := unitCircleLift_props hdeg
  have hQ_circle : ∀ w : ℂ, ‖w‖ = 1 → ‖Q.eval w‖ ≤ M := fun w hw ↦ by
    have hw_exp : exp ((w.arg : ℂ) * I) = w := by
      simpa [hw] using Complex.norm_mul_exp_arg_mul_I w
    rw [← hw_exp, hQ_exp, ← Complex.ofReal_cos, eval_map_ofReal, norm_mul,
      show (n : ℂ) * (w.arg : ℂ) * I = ((n * w.arg : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hbnd _ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  set z := exp ((θ : ℂ) * I); have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hderiv_eq : z * Q.derivative.eval z =
      exp ((n : ℂ) * (θ : ℂ) * I) *
        (((n : ℝ) * p.eval x : ℝ) + ((sin θ * p.derivative.eval x : ℝ) : ℂ) * I) := by
    have hd1 : HasDerivAt (fun w : ℂ ↦ Q.eval (exp (w * I)))
        (Q.derivative.eval z * (z * I)) (θ : ℂ) := by
      have hlin0 : HasDerivAt (fun w : ℂ ↦ w * I) I (θ : ℂ) := by
        simpa using (hasDerivAt_id (θ : ℂ)).mul_const I
      exact (Q.hasDerivAt z).comp (θ : ℂ) ((Complex.hasDerivAt_exp _).comp (θ : ℂ) hlin0)
    have hlin : HasDerivAt (fun w : ℂ ↦ (n : ℂ) * w * I) ((n : ℂ) * I) (θ : ℂ) := by
      simpa [mul_assoc] using ((hasDerivAt_id (θ : ℂ)).const_mul (n : ℂ)).mul_const I
    have hd2 : HasDerivAt (fun w : ℂ ↦ exp ((n : ℂ) * w * I) *
      pc.eval (Complex.cos w)) (exp ((n : ℂ) * (θ : ℂ) * I) *
      ((n : ℂ) * I) * pc.eval (Complex.cos (θ : ℂ)) + exp ((n : ℂ) * (θ : ℂ) * I) *
      (pc.derivative.eval (Complex.cos (θ : ℂ)) * (-Complex.sin (θ : ℂ)))) (θ : ℂ) :=
      ((Complex.hasDerivAt_exp _).comp (θ : ℂ) hlin).mul
      ((pc.hasDerivAt (Complex.cos (θ : ℂ))).comp (θ : ℂ) (Complex.hasDerivAt_cos (θ : ℂ)))
    have heq := hd1.unique (by rwa [← _root_.funext hQ_exp] at hd2)
    rw [← Complex.ofReal_cos, hcos, eval_map_ofReal, show pc.derivative.eval (x : ℂ) =
      ((p.derivative.eval x : ℝ) : ℂ) by dsimp only [pc]; rw [derivative_map, eval_map_ofReal],
      ← Complex.ofReal_sin] at heq
    rw [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_mul]
    linear_combination -heq * I - (exp ((n : ℂ) * (θ : ℂ) * I) * (n : ℂ) *
      ((p.eval x : ℝ) : ℂ) - z * Q.derivative.eval z) * Complex.I_sq
  let A := ‖z * Q.derivative.eval z‖; let V := (2 * n : ℂ) * Q.eval z - z * Q.derivative.eval z
  have hV_eq : V = exp ((n : ℂ) * (θ : ℂ) * I) *
      (((n : ℝ) * p.eval x : ℝ) - ((sin θ * p.derivative.eval x : ℝ) : ℂ) * I) := by
    dsimp [V]; rw [show Q.eval z = _ by rw [show z = _ from rfl, hQ_exp, ← Complex.ofReal_cos,
      hcos, eval_map_ofReal], hderiv_eq]; push_cast; ring
  have hexp_norm : ‖exp ((n : ℂ) * (θ : ℂ) * I)‖ = 1 := by
    rw [show (n : ℂ) * (θ : ℂ) * I = ((n * θ : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hA_sq : A ^ 2 = (1 - x ^ 2) * (p.derivative.eval x) ^ 2 + (n : ℝ) ^ 2 * (p.eval x) ^ 2 := by
    dsimp [A]; rw [hderiv_eq, norm_mul, hexp_norm, one_mul, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_add_mul_I, ← hsin_sq]; ring
  have hV_norm : ‖V‖ = A := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [hV_eq, norm_mul, hexp_norm, one_mul, ← Complex.normSq_eq_norm_sq,
      show (((n : ℝ) * p.eval x : ℝ) : ℂ) - ((sin θ * p.derivative.eval x : ℝ) : ℂ) * I =
      (((n : ℝ) * p.eval x : ℝ) : ℂ) +
      ((-(sin θ * p.derivative.eval x) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.normSq_add_mul_I, hA_sq, ← hsin_sq]; ring
  have hA_le : A ≤ (n : ℝ) * M := by
    by_contra! hgt
    have hnM_pos : 0 < (n : ℝ) * M := by positivity
    have hA_pos : 0 < A := hnM_pos.trans hgt; let ω : ℂ := V / (A : ℂ)
    have hω : ‖ω‖ = 1 := by simp [ω, hV_norm, Real.norm_of_nonneg hA_pos.le, div_self hA_pos.ne']
    set r := (A + (n : ℝ) * M) / (2 * (n : ℝ) * M)
    have hr1 : 1 < r := (one_lt_div (by positivity)).mpr (by linarith)
    have hβ : 1 < ‖(r : ℂ) * ω‖ := by
      rw [norm_mul, hω, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; exact hr1
    have hb : A ≤ ‖V - (2 * n * M : ℝ) * ((r : ℂ) * ω)‖ :=
      unitCircle_log_deriv_bound hQ_deg hM hQ_circle hz hβ
    have hV_sub : V - (2 * n * M : ℝ) * ((r : ℂ) * ω) = ((-(n : ℝ) * M : ℝ) : ℂ) * ω := by
      have h2r : 2 * (n : ℝ) * M * r = A + (n : ℝ) * M := by simp only [r]; field_simp
      rw [show V = (A : ℂ) * ω by simp only [ω]; rw [mul_comm,
        div_mul_cancel₀ V (Complex.ofReal_ne_zero.mpr hA_pos.ne')]]
      calc (A : ℂ) * ω - (2 * n * M : ℝ) * ((r : ℂ) * ω)
          = ((A - 2 * (n : ℝ) * M * r : ℝ) : ℂ) * ω := by push_cast; ring
        _ = ((-(n : ℝ) * M : ℝ) : ℂ) * ω := by rw [h2r]; push_cast; ring
    rw [hV_sub, norm_mul, hω, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith)] at hb; linarith
  rw [← hA_sq, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hA_le 2

/-- **Weighted algebraic Bernstein inequality on $[-1, 1]$**: if $p$ has degree at most $n$ and
$|p| \le M$ on $[-1, 1]$, then $\sqrt{1 - x^2}\,|p'(x)| \le n M$ on $[-1, 1]$. -/
theorem sqrt_one_sub_sq_mul_abs_eval_derivative_le {p : ℝ[X]} {n : ℕ}
    (hdeg : ∀ k > n, p.coeff k = 0) {M : ℝ} (hbnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |p.eval u| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : √(1 - x ^ 2) * |p.derivative.eval x| ≤ (n : ℝ) * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hbnd 0 (by norm_num))
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by nlinarith [hx.1, hx.2]), sq_abs, mul_pow]
  linarith [szego_bernstein_Icc hdeg hbnd hx, sq_nonneg ((n : ℝ) * p.eval x)]

/-- Interior division form of Bernstein's inequality: if $p$ has degree at most $n$ and
$|p| \le M$ on $[-1, 1]$, then $|p'(x)| \le n M / \sqrt{1 - x^2}$ for $x \in (-1, 1)$. -/
theorem abs_eval_derivative_le_div_sqrt_one_sub_sq {p : ℝ[X]} {n : ℕ}
    (hdeg : ∀ k > n, p.coeff k = 0) {M : ℝ} (hbnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |p.eval u| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : |p.derivative.eval x| ≤ (n : ℝ) * M / √(1 - x ^ 2) := by
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])), mul_comm]
  exact sqrt_one_sub_sq_mul_abs_eval_derivative_le hdeg hbnd ⟨hx.1.le, hx.2.le⟩

/-- `Polynomial.degree ≤ n` form of `Polynomial.szego_bernstein_Icc` ($|p| \le M$ on $[-1, 1]$). -/
theorem szego_bernstein_Icc_of_degree_le {p : ℝ[X]} {n : ℕ} (hdeg : p.degree ≤ n)
    {M : ℝ} (hbnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |p.eval u| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (1 - x ^ 2) * (p.derivative.eval x) ^ 2 + (n : ℝ) ^ 2 * (p.eval x) ^ 2 ≤
      (n : ℝ) ^ 2 * M ^ 2 :=
  szego_bernstein_Icc (coeff_eq_zero_of_degree_le_nat hdeg) hbnd hx

/-- `Polynomial.degree ≤ n` form of `sqrt_one_sub_sq_mul_abs_eval_derivative_le` ($|p| \le M$). -/
theorem sqrt_one_sub_sq_mul_abs_eval_derivative_le_of_degree_le {p : ℝ[X]} {n : ℕ}
    (hdeg : p.degree ≤ n) {M : ℝ} (hbnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |p.eval u| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : √(1 - x ^ 2) * |p.derivative.eval x| ≤ (n : ℝ) * M :=
  sqrt_one_sub_sq_mul_abs_eval_derivative_le (coeff_eq_zero_of_degree_le_nat hdeg) hbnd hx

/-- **Quadratic Szegő–Bernstein inequality on $[a, b]$ ($a < b$)**: for $\deg p \le n$ and
$|p| \le M$ on $[a, b]$, $(t - a)(b - t)\,(p'(t))^2 + n^2\,(p(t))^2 \le n^2 M^2$ on $[a, b]$. -/
theorem szego_bernstein_interval {p : ℝ[X]} {n : ℕ} (hdeg : ∀ k > n, p.coeff k = 0)
    {a b M : ℝ} (hab : a < b) (hbnd : ∀ s ∈ Set.Icc a b, |p.eval s| ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    (t - a) * (b - t) * (p.derivative.eval t) ^ 2 + (n : ℝ) ^ 2 * (p.eval t) ^ 2 ≤
      (n : ℝ) ^ 2 * M ^ 2 := by
  have hba : (b - a) ≠ 0 := (sub_pos.mpr hab).ne'; set x := (2 * t - (a + b)) / (b - a)
  have hsb := szego_bernstein_Icc (coeff_affineRescale_eq_zero hdeg)
    (abs_eval_affineRescale_le hab hbnd) (affine_inv_mem_Icc hab ht)
  rw [eval_affineRescale, derivative_eval_affineRescale, affine_eval_inv hab t] at hsb
  rwa [show (1 - x ^ 2) * ((b - a) / 2 * p.derivative.eval t) ^ 2 =
    (t - a) * (b - t) * (p.derivative.eval t) ^ 2 by simp only [x]; field_simp; ring] at hsb

/-- **Weighted algebraic Bernstein inequality on $[a, b]$ ($a < b$)**: if $p$ has degree at most $n$
and $|p| \le M$ on $[a, b]$, then $\sqrt{(t - a)(b - t)}\,|p'(t)| \le n M$ on $[a, b]$. -/
theorem sqrt_mul_abs_eval_derivative_le_interval {p : ℝ[X]} {n : ℕ}
    (hdeg : ∀ k > n, p.coeff k = 0) {a b M : ℝ} (hab : a < b)
    (hbnd : ∀ s ∈ Set.Icc a b, |p.eval s| ≤ M) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    √((t - a) * (b - t)) * |p.derivative.eval t| ≤ (n : ℝ) * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hbnd a ⟨le_rfl, hab.le⟩)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)), sq_abs,
    mul_pow]
  linarith [szego_bernstein_interval hdeg hab hbnd ht, sq_nonneg ((n : ℝ) * p.eval t)]

end SzegoBernstein

section ChebyshevExterior
/-- Closed-form $k$-th derivative of $T_n$ at $1$:
$T_n^{(k)}(1) = \prod_{j=0}^{k-1} \frac{n^2 - j^2}{2 j + 1}$. -/
theorem eval_one_iterate_derivative_T (n k : ℕ) : (derivative^[k] (T ℝ n)).eval 1 =
      ∏ j ∈ Finset.range k, (((n : ℝ) ^ 2 - (j : ℝ) ^ 2) / (2 * (j : ℝ) + 1)) := by
  rw [Finset.prod_div_distrib]
  simpa using Chebyshev.iterate_derivative_T_eval_one_eq_div (𝔽 := ℝ) n k

/-- Closed-form $k$-th derivative of $T_n$ at $-1$:
$T_n^{(k)}(-1) = (-1)^{n + k} \prod_{j=0}^{k-1} \frac{n^2 - j^2}{2 j + 1}$. -/
theorem eval_neg_one_iterate_derivative_T (n k : ℕ) : (derivative^[k] (T ℝ n)).eval (-1) =
      (-1 : ℝ) ^ (n + k) *
        ∏ j ∈ Finset.range k, (((n : ℝ) ^ 2 - (j : ℝ) ^ 2) / (2 * (j : ℝ) + 1)) := by
  have heval := congrArg (fun q : ℝ[X] ↦ (derivative^[k] q).eval 1) (chebyshev_T_comp_neg_X n)
  rw [eval_iterate_derivative_comp_neg_X, iterate_derivative_C_mul, eval_mul, eval_C] at heval
  have hmul := congrArg ((-1 : ℝ) ^ k * ·) heval
  rw [← mul_assoc, ← mul_pow, show (-1 : ℝ) * -1 = 1 by norm_num, one_pow, one_mul,
    ← mul_assoc, ← pow_add, add_comm k n, eval_one_iterate_derivative_T] at hmul
  exact hmul

/-- First derivative of $T_n$ at $1$: $T_n'(1) = n^2$. -/
@[grind =] theorem eval_one_derivative_T (n : ℕ) :
    (T ℝ n).derivative.eval 1 = (n : ℝ) ^ 2 := by
  simpa using Chebyshev.derivative_T_eval_one (R := ℝ) n

/-- First derivative of $T_n$ at $-1$: $T_n'(-1) = (-1)^{n + 1} n^2$. -/
@[simp, grind =] theorem eval_neg_one_derivative_T (n : ℕ) :
    (T ℝ n).derivative.eval (-1) = (-1 : ℝ) ^ (n + 1) * (n : ℝ) ^ 2 := by
  simpa using eval_neg_one_iterate_derivative_T n 1

/-- Uniform norm of $T_n^{(k)}$ on $[-1, 1]$ equals $T_n^{(k)}(1)$. -/
theorem sSup_abs_iterate_derivative_T_Icc (n k : ℕ) :
    sSup ((fun x : ℝ ↦ |(derivative^[k] (T ℝ n)).eval x|) '' Set.Icc (-1) 1) =
      (derivative^[k] (T ℝ n)).eval 1 := by
  have h1_nn : 0 ≤ (derivative^[k] (T ℝ n)).eval 1 :=
    (abs_nonneg _).trans (Chebyshev.abs_iterate_derivative_T_real_le n k (x := 1) (by norm_num))
  have hub : ∀ y ∈ (fun x : ℝ ↦ |(derivative^[k] (T ℝ n)).eval x|) '' Set.Icc (-1) 1,
      y ≤ (derivative^[k] (T ℝ n)).eval 1 := by
    rintro _ ⟨x, hx, rfl⟩; exact Chebyshev.abs_iterate_derivative_T_real_le n k (abs_le.mpr hx)
  exact le_antisymm (csSup_le (Set.Nonempty.image _ ⟨1, by norm_num⟩) hub)
    (le_csSup ⟨_, hub⟩ ⟨1, by norm_num, abs_of_nonneg h1_nn⟩)

/-- **Two-sided exterior Chebyshev derivative bound**: if `p.degree ≤ n` and $|p| \le M$ on
$[-1, 1]$, then $|p^{(k)}(x)| \le |T_n^{(k)}(x)|\,M$ for all $k$ and $1 \le |x|$. -/
theorem abs_eval_iterate_derivative_le_exterior {p : ℝ[X]} {n : ℕ} (hdeg : p.degree ≤ n)
    {M : ℝ} (hbnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |p.eval u| ≤ M) (k : ℕ) {x : ℝ} (hx : 1 ≤ |x|) :
    |(derivative^[k] p).eval x| ≤ |(derivative^[k] (T ℝ n)).eval x| * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hbnd 0 (by norm_num))
  rcases eq_or_lt_of_le hM0 with rfl | hM
  · simp [eq_zero_of_forall_Icc_eval_eq_zero hdeg fun u hu ↦ abs_nonpos_iff.mp (hbnd u hu)]
  have hright : ∀ {q : ℝ[X]} {y : ℝ}, q.degree ≤ n →
      (∀ u ∈ Set.Icc (-1 : ℝ) 1, |q.eval u| ≤ 1) → 1 ≤ y →
      |(derivative^[k] q).eval y| ≤ |(derivative^[k] (T ℝ n)).eval y| := by
    intro q y hq_deg hq_bnd hy
    have h1 := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := k) hy hq_deg hq_bnd
    have h2 := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := k) hy
      (degree_neg q ▸ hq_deg) (fun u hu ↦ by rw [eval_neg, abs_neg]; exact hq_bnd u hu)
    rw [iterate_derivative_neg, eval_neg] at h2
    exact (abs_le.mpr ⟨by linarith, h1⟩).trans (le_abs_self _)
  let q : ℝ[X] := C M⁻¹ * p
  have hq_deg := degree_C_inv_mul_le M hdeg; have hq_bnd := abs_eval_C_inv_mul_le_one hM hbnd
  have hq_ext : |(derivative^[k] q).eval x| ≤ |(derivative^[k] (T ℝ n)).eval x| := by
    rcases le_abs'.mp hx with hx_neg | hx_pos
    · have hb := hright (degree_comp_neg_X_le hq_deg) (abs_eval_comp_neg_X_le hq_bnd)
        (by linarith : 1 ≤ -x)
      have hr_eval : |(derivative^[k] (q.comp (-X))).eval (-x)| = |(derivative^[k] q).eval x| := by
        rw [eval_iterate_derivative_comp_neg_X, neg_neg, abs_mul, abs_neg_one_pow, one_mul]
      have he := congrArg (fun s : ℝ[X] ↦ |(derivative^[k] s).eval x|) (chebyshev_T_comp_neg_X n)
      rw [eval_iterate_derivative_comp_neg_X, iterate_derivative_C_mul, eval_mul, eval_C,
        abs_mul, abs_mul, abs_neg_one_pow, abs_neg_one_pow, one_mul, one_mul] at he
      rwa [hr_eval, he] at hb
    · exact hright hq_deg hq_bnd hx_pos
  have hmul := mul_le_mul_of_nonneg_right hq_ext hM.le
  have hlhs : |(derivative^[k] q).eval x| * M = |(derivative^[k] p).eval x| := by
    simp only [q, iterate_derivative_C_mul, eval_mul, eval_C, abs_mul, abs_of_pos (inv_pos.mpr hM)]
    field_simp
  rwa [hlhs] at hmul

/-- Coefficient-bound form of `Polynomial.abs_eval_iterate_derivative_le_exterior` for $p$ of
degree at most $n$ with $|p| \le M$ on $[-1, 1]$ and $1 \le |x|$. -/
theorem abs_eval_iterate_derivative_le_exterior_of_coeff_eq_zero {p : ℝ[X]} {n : ℕ}
    (hdeg : ∀ j > n, p.coeff j = 0) {M : ℝ} (hbnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |p.eval u| ≤ M)
    (k : ℕ) {x : ℝ} (hx : 1 ≤ |x|) :
    |(derivative^[k] p).eval x| ≤ |(derivative^[k] (T ℝ n)).eval x| * M :=
  abs_eval_iterate_derivative_le_exterior (degree_le_of_coeff_eq_zero hdeg) hbnd k hx

/-- Right-endpoint bound $|p^{(k)}(1)| \le T_n^{(k)}(1)\,M$ (`p.degree ≤ n`, $|p| \le M$). -/
theorem abs_eval_iterate_derivative_one_le {p : ℝ[X]} {n : ℕ} (hdeg : p.degree ≤ n)
    {M : ℝ} (hbnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |p.eval u| ≤ M) (k : ℕ) :
    |(derivative^[k] p).eval 1| ≤ (derivative^[k] (T ℝ n)).eval 1 * M := by
  have h1 := (abs_nonneg _).trans
    (Chebyshev.abs_iterate_derivative_T_real_le n k (x := 1) (by norm_num))
  simpa [abs_of_nonneg h1] using
    abs_eval_iterate_derivative_le_exterior hdeg hbnd k (x := 1) (by norm_num)

/-- Left-endpoint bound $|p^{(k)}(-1)| \le T_n^{(k)}(1)\,M$ (`p.degree ≤ n`, $|p| \le M$). -/
theorem abs_eval_iterate_derivative_neg_one_le {p : ℝ[X]} {n : ℕ} (hdeg : p.degree ≤ n)
    {M : ℝ} (hbnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |p.eval u| ≤ M) (k : ℕ) :
    |(derivative^[k] p).eval (-1)| ≤ (derivative^[k] (T ℝ n)).eval 1 * M := by
  have h1 := (abs_nonneg _).trans
    (Chebyshev.abs_iterate_derivative_T_real_le n k (x := 1) (by norm_num))
  have hneg : |(derivative^[k] (T ℝ n)).eval (-1)| = (derivative^[k] (T ℝ n)).eval 1 := by
    rw [eval_neg_one_iterate_derivative_T, ← eval_one_iterate_derivative_T, abs_mul,
      abs_neg_one_pow, one_mul, abs_of_nonneg h1]
  simpa [hneg] using abs_eval_iterate_derivative_le_exterior hdeg hbnd k (x := -1) (by norm_num)

end ChebyshevExterior

section MarkovRemez
private lemma collar_T_estimates {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ico (cos (pi / (2 * n))) 1) : 0 ≤ (T ℝ n).eval x ∧ 0 < (T ℝ n).derivative.eval x ∧
      0 < x * (T ℝ n).derivative.eval x - (n : ℝ) ^ 2 * (T ℝ n).eval x ∧
      0 < (derivative^[2] (T ℝ n)).eval x := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hα_pos : 0 < pi / (2 * (n : ℝ)) := by positivity
  have hα_le : pi / (2 * (n : ℝ)) ≤ pi / 4 := div_le_div_of_nonneg_left Real.pi_pos.le
    (by norm_num) (by exact_mod_cast (show 4 ≤ 2 * n by omega))
  set θ := arccos x
  have hcos : cos θ = x := Real.cos_arccos ((Real.neg_one_le_cos _).trans hx.1) hx.2.le
  have hθ_pos : 0 < θ := lt_of_le_of_ne (Real.arccos_nonneg x) fun h0 ↦
    hx.2.ne (by rw [← hcos, ← h0, Real.cos_zero])
  have hθ_le_α : θ ≤ pi / (2 * (n : ℝ)) := by
    by_contra! hlt
    linarith [hx.1, hcos, Real.strictAntiOn_cos ⟨hα_pos.le, by linarith [Real.pi_pos]⟩
      ⟨Real.arccos_nonneg x, Real.arccos_le_pi x⟩ hlt]
  have hsin_pos : 0 < sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have hnθ_le : (n : ℝ) * θ ≤ pi / 2 :=
    (mul_le_mul_of_nonneg_left hθ_le_α hn_pos.le).trans_eq (by field_simp)
  have hnθ_pos : 0 < (n : ℝ) * θ := mul_pos hn_pos hθ_pos
  have hsin_nθ_pos : 0 < sin ((n : ℝ) * θ) :=
    Real.sin_pos_of_pos_of_lt_pi hnθ_pos (by linarith [Real.pi_pos])
  have hT_eval : (T ℝ n).eval x = cos ((n : ℝ) * θ) := by rw [← hcos]; simp [Chebyshev.T_real_cos]
  have hT_deriv_sin : (T ℝ n).derivative.eval x * sin θ = (n : ℝ) * sin ((n : ℝ) * θ) := by
    rw [Chebyshev.T_derivative_eq_U, eval_mul, Int.cast_natCast, eval_natCast, mul_assoc, ← hcos,
      Chebyshev.U_real_cos]; congr 2; push_cast; ring
  let g : ℝ → ℝ := fun φ ↦ cos φ * sin ((n : ℝ) * φ) - (n : ℝ) * (cos ((n : ℝ) * φ) * sin φ)
  have hg_deriv : ∀ φ : ℝ,
      HasDerivAt g (((n : ℝ) ^ 2 - 1) * sin ((n : ℝ) * φ) * sin φ) φ := fun φ ↦ by
    have hn_lin : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * t) (n : ℝ) φ := by
      simpa using (hasDerivAt_id φ).const_mul (n : ℝ)
    have hsub : HasDerivAt g (-sin φ * sin ((n : ℝ) * φ) + cos φ * (cos ((n : ℝ) * φ) * (n : ℝ)) -
      (n : ℝ) * (-sin ((n : ℝ) * φ) * (n : ℝ) * sin φ + cos ((n : ℝ) * φ) * cos φ)) φ :=
      ((Real.hasDerivAt_cos φ).mul ((Real.hasDerivAt_sin _).comp φ hn_lin)).sub
      ((((Real.hasDerivAt_cos _).comp φ hn_lin).mul (Real.hasDerivAt_sin φ)).const_mul (n : ℝ))
    convert hsub using 1; ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hθ_pos
    (fun φ _ ↦ (hg_deriv φ).continuousAt.continuousWithinAt) fun φ _ ↦ hg_deriv φ
  have hg_pos : 0 < g θ := by
    have hc_sin : 0 < sin c := Real.sin_pos_of_pos_of_lt_pi hc.1 (by linarith [hc.2, Real.pi_pos])
    have hnc_lt : (n : ℝ) * c < pi / 2 := (mul_lt_mul_of_pos_left hc.2 hn_pos).trans_le hnθ_le
    have hnc_sin := Real.sin_pos_of_pos_of_lt_pi (mul_pos hn_pos hc.1) (by linarith [Real.pi_pos])
    have hn2_sub : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have hpos_rhs : 0 < ((n : ℝ) ^ 2 - 1) * sin ((n : ℝ) * c) * sin c := by positivity
    rw [show g 0 = 0 by simp [g], sub_zero, sub_zero, eq_div_iff hθ_pos.ne'] at hslope; nlinarith
  have hode_sin : (x * (T ℝ n).derivative.eval x - (n : ℝ) ^ 2 * (T ℝ n).eval x) * sin θ =
      (n : ℝ) * g θ := by rw [sub_mul, mul_assoc x, hT_deriv_sin, hT_eval, ← hcos]; simp [g]; ring
  have hode_pos : 0 < x * (T ℝ n).derivative.eval x - (n : ℝ) ^ 2 * (T ℝ n).eval x :=
    pos_of_mul_pos_left (by rw [hode_sin]; positivity) hsin_pos.le
  have hT2_eq : (1 - x ^ 2) * (derivative^[2] (T ℝ n)).eval x =
      x * (T ℝ n).derivative.eval x - (n : ℝ) ^ 2 * (T ℝ n).eval x := by
    simpa using Chebyshev.one_sub_X_sq_mul_iterate_derivative_T_eval (R := ℝ) n 0 x
  have h1x2 : 0 < 1 - x ^ 2 := by rw [← hcos]; nlinarith [Real.sin_sq_add_cos_sq θ]
  exact ⟨hT_eval ▸ Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hnθ_le⟩,
    pos_of_mul_pos_left (by rw [hT_deriv_sin]; positivity) hsin_pos.le, hode_pos,
    pos_of_mul_pos_right (by linarith) h1x2.le⟩

private lemma collar_eval_derivative_T_lt_sq {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ico (cos (pi / (2 * n))) 1) : (T ℝ n).derivative.eval x < (n : ℝ) ^ 2 := by
  let q := (T ℝ n).derivative
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ q.eval t)
    (fun t : ℝ ↦ q.derivative.eval t) hx.2 q.continuous.continuousOn fun t _ ↦ q.hasDerivAt t
  have hq'_pos : 0 < q.derivative.eval c := by
    simpa [q, Function.iterate_succ, Function.iterate_one] using
      (collar_T_estimates hn ⟨hx.1.trans hc.1.le, hc.2⟩).2.2.2
  have hsub_pos : 0 < 1 - x := sub_pos.mpr hx.2; rw [eq_div_iff hsub_pos.ne'] at hslope
  nlinarith [eval_one_derivative_T n, mul_pos hq'_pos hsub_pos]

private lemma sq_sub_one_mul_derivative_T_eq_prod {n : ℕ} (hn : 1 ≤ n) :
    (X ^ 2 - 1) * (T ℝ n).derivative =
      C ((n : ℝ) * 2 ^ (n - 1)) * ∏ j ∈ Finset.range (n + 1), (X - C (node n j)) := by
  let s := Finset.range (n + 1); let Φ : ℝ[X] := (X ^ 2 - 1) * (T ℝ n).derivative
  let W : ℝ[X] := C ((n : ℝ) * 2 ^ (n - 1)) * ∏ j ∈ s, (X - C (node n j))
  have hU_eq : (T ℝ n).derivative = C (n : ℝ) * U ℝ (n - 1 : ℕ) := by
    rw [Chebyshev.T_derivative_eq_U, show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega]; simp
  have hmonic_X2 : (X ^ 2 - 1 : ℝ[X]).Monic := by simpa using monic_X_pow_sub_C (1 : ℝ) two_ne_zero
  have hdeg_Φ : Φ.degree = ((n + 1 : ℕ) : WithBot ℕ) := by
    dsimp [Φ]; rw [hU_eq, degree_mul, show (X ^ 2 - 1 : ℝ[X]).degree = 2 by
      simpa using degree_X_pow_sub_C (by norm_num : 0 < 2) (1 : ℝ), degree_mul,
      degree_C (Nat.cast_ne_zero.mpr (by omega)), zero_add, Chebyshev.degree_U_natCast]
    exact_mod_cast (show 2 + (n - 1) = n + 1 by omega)
  have hlc_Φ : Φ.leadingCoeff = (n : ℝ) * 2 ^ (n - 1) := by
    dsimp [Φ]; rw [hU_eq, leadingCoeff_mul, hmonic_X2.leadingCoeff, one_mul, leadingCoeff_mul,
      leadingCoeff_C, Chebyshev.leadingCoeff_U_natCast]
  have hdeg_W : W.degree = ((n + 1 : ℕ) : WithBot ℕ) := by
    dsimp [W]; rw [degree_mul, degree_C (by positivity), zero_add,
      degree_prod_of_monic s (fun j ↦ X - C (node n j)) fun j _ ↦ monic_X_sub_C _]; simp [s]
  have hlc_W : W.leadingCoeff = (n : ℝ) * 2 ^ (n - 1) := by
    dsimp [W]; rw [leadingCoeff_mul, leadingCoeff_C,
      (monic_prod_of_monic s _ fun j _ ↦ monic_X_sub_C _).leadingCoeff, mul_one]
  refine eq_of_degree_le_of_eval_index_eq s (Chebyshev.strictAntiOn_node n).injOn
    (by rw [hdeg_Φ]; simp [s]) (hdeg_Φ.trans hdeg_W.symm) (hlc_Φ.trans hlc_W.symm) fun i hi ↦ ?_
  rw [show W.eval (node n i) = 0 by simp only [W, eval_mul, eval_C, eval_prod]; rw [
    Finset.prod_eq_zero hi (by simp), mul_zero], eval_mul, eval_sub, eval_pow, eval_X, eval_one]
  rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos; · rw [Chebyshev.node_eq_one]; ring
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) with rfl | hi_lt
  · rw [Chebyshev.node_eq_neg_one (by omega)]; ring
  · have hloc := (Chebyshev.isLocalExtr_T_real hi_pos hi_lt).deriv_eq_zero
    rw [Polynomial.deriv] at hloc
    change (T ℝ n).derivative.eval (node n i) = 0 at hloc; rw [hloc, mul_zero]

private lemma collar_lagrange_basis_deriv_pos {n i : ℕ} (hn : 2 ≤ n) (hi : i ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ico (cos (pi / (2 * n))) 1) : 0 < (-1 : ℝ) ^ i *
      (Lagrange.basis (Finset.range (n + 1)) (node n) i).derivative.eval x := by
  let s := Finset.range (n + 1); let v := node n
  have his : i ∈ s := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
  let L := Lagrange.basis s v i; let d := ∏ j ∈ s.erase i, (v i - v j)
  have hd_sign : 0 < (-1 : ℝ) ^ i * d := Chebyshev.zero_lt_prod_node_sub_node hi
  have hL_prod : C d * (X - C (v i)) * L = ∏ j ∈ s, (X - C (v j)) := by
    rw [mul_comm (C d), mul_assoc, ← Finset.mul_prod_erase s (fun j ↦ X - C (v j)) his]; congr 1
    change C (∏ j ∈ s.erase i, (v i - v j)) * Lagrange.basis s v i = _
    rw [Lagrange.basis, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hij : v i - v j ≠ 0 := sub_ne_zero.mpr <|
      (Chebyshev.strictAntiOn_node n).injOn.ne his (Finset.erase_subset i s hj)
      (Finset.ne_of_mem_erase hj).symm
    rw [Lagrange.basisDivisor, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hij, C_1, one_mul]
  let Φ : ℝ[X] := (X ^ 2 - 1) * (T ℝ n).derivative; let c : ℝ := (n : ℝ) * 2 ^ (n - 1) * d
  have hΦ_eq : C c * ((X - C (v i)) * L) = Φ := by
    dsimp [c, Φ]; rw [sq_sub_one_mul_derivative_T_eq_prod (by omega), ← hL_prod, C_mul]; ring
  have hΦ_deriv : Φ.derivative = X * (T ℝ n).derivative + C ((n : ℝ) ^ 2) * T ℝ n := by
    have hode := Chebyshev.one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T (R := ℝ) n
    rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply] at hode
    dsimp [Φ]; rw [derivative_mul, show (X ^ 2 - 1 : ℝ[X]).derivative = 2 * X by
      rw [derivative_sub, derivative_X_pow, derivative_one, sub_zero, C_eq_natCast]; norm_num]
    simp only [Int.cast_natCast, map_pow, map_natCast] at hode ⊢; linear_combination -hode
  have heval_eq : c * ((x - v i) * L.eval x) = (x ^ 2 - 1) * (T ℝ n).derivative.eval x := by
    simpa [Φ] using congrArg (eval x) hΦ_eq
  have hderiv_eval : c * (L.eval x + (x - v i) * L.derivative.eval x) =
      x * (T ℝ n).derivative.eval x + (n : ℝ) ^ 2 * (T ℝ n).eval x := by
    have h := congrArg (fun q : ℝ[X] ↦ q.derivative.eval x) hΦ_eq; rw [hΦ_deriv] at h
    simpa only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      eval_mul, eval_C, eval_add, eval_sub, eval_X, zero_mul, zero_add] using h
  have hkey : c * (x - v i) ^ 2 * L.derivative.eval x =
      (1 - x * v i) * (T ℝ n).derivative.eval x + (n : ℝ) ^ 2 * (x - v i) * (T ℝ n).eval x := by
    linear_combination (x - v i) * hderiv_eval - heval_eq
  obtain ⟨hT_nn, hT'_pos, hode_pos, _⟩ := collar_T_estimates hn hx
  have hrhs_pos : 0 < (1 - x * v i) * (T ℝ n).derivative.eval x +
      (n : ℝ) ^ 2 * (x - v i) * (T ℝ n).eval x := by
    rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
    · rw [show v 0 = 1 from Chebyshev.node_eq_one]
      nlinarith [mul_pos (sub_pos.mpr hx.2) hT'_pos, sub_pos.mpr hx.2]
    · have hpi := Real.pi_pos; have hn_pos : (0 : ℝ) < n := by positivity
      have ha1 : pi / (2 * (n : ℝ)) ∈ Set.Icc 0 pi :=
        ⟨by positivity, div_le_self hpi.le (by exact_mod_cast (show 1 ≤ 2 * n by omega))⟩
      have ha2 : ((1 : ℕ) : ℝ) * pi / (n : ℝ) ∈ Set.Icc 0 pi := by
        rw [Nat.cast_one, one_mul]
        exact ⟨by positivity, div_le_self hpi.le (by exact_mod_cast (show 1 ≤ n by omega))⟩
      have hv1_lt : v 1 < cos (pi / (2 * (n : ℝ))) := Real.strictAntiOn_cos ha1 ha2
        (by rw [Nat.cast_one, one_mul]; exact div_lt_div_of_pos_left hpi hn_pos (by linarith))
      have hvi_le_v1 : v i ≤ v 1 := (Chebyshev.strictAntiOn_node n).antitoneOn
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) (Finset.mem_coe.mpr his) hi_pos
      have hxvi_pos : 0 < x - v i := sub_pos.mpr (hvi_le_v1.trans_lt (hv1_lt.trans_le hx.1))
      have hx_pos : 0 < x := (Real.cos_pos_of_mem_Ioo ⟨by linarith [ha1.1], div_lt_div_of_pos_left
        hpi zero_lt_two (by exact_mod_cast (show 2 < 2 * n by omega))⟩).trans_le hx.1
      have h1_xvi : 0 < 1 - x * v i := by
        linarith [hx.2, mul_le_mul_of_nonneg_left (Chebyshev.node_mem_Icc.2 : v i ≤ 1) hx_pos.le]
      linarith [mul_pos h1_xvi hT'_pos, show 0 ≤ (n : ℝ) ^ 2 * (x - v i) * (T ℝ n).eval x by
        positivity]
  have hprod_eq : ((n : ℝ) * 2 ^ (n - 1) * ((-1 : ℝ) ^ i * d) * (x - v i) ^ 2) *
      ((-1 : ℝ) ^ i * L.derivative.eval x) = c * (x - v i) ^ 2 * L.derivative.eval x := by
    have hsq : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := (by rw [← mul_pow]; norm_num); dsimp [c]
    linear_combination (n : ℝ) * 2 ^ (n - 1) * d * (x - v i) ^ 2 * L.derivative.eval x * hsq
  have hfac_nn : 0 ≤ (n : ℝ) * 2 ^ (n - 1) * ((-1 : ℝ) ^ i * d) * (x - v i) ^ 2 := (by positivity)
  exact pos_of_mul_pos_right (by linarith) hfac_nn

private lemma sumNodes_basis_deriv_eq {n : ℕ} {r : ℝ[X]} (hr : r.degree ≤ n) (x : ℝ) : sumNodes n
      (fun i ↦ (Lagrange.basis (Finset.range (n + 1)) (node n) i).derivative.eval x) r =
      r.derivative.eval x := by
  have hr_lt : r.degree < (Finset.range (n + 1)).card := by
    rw [Finset.card_range]; exact lt_of_le_of_lt hr (WithBot.coe_lt_coe.mpr n.lt_succ_self)
  conv_rhs => rw [Lagrange.eq_interpolate (Chebyshev.strictAntiOn_node n).injOn hr_lt,
    Lagrange.interpolate_apply]
  rw [derivative_sum, eval_finsetSum, Chebyshev.sumNodes, ← Nat.range_succ_eq_Iic]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [derivative_C_mul, eval_mul, eval_C]

/-- **Right-collar Chebyshev derivative majorant**: if $1 \le n$, $p$ has degree at most $n$, and
$|p| \le M$ on $[-1, 1]$, then $|p'(x)| \le T_n'(x)\,M$ on $[\cos(\pi / (2 n)), 1]$. -/
theorem abs_eval_derivative_le_T_collar {p : ℝ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hdeg : ∀ j > n, p.coeff j = 0) {M : ℝ} (hbnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |p.eval u| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc (cos (pi / (2 * n))) 1) :
    |p.derivative.eval x| ≤ (T ℝ n).derivative.eval x * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hbnd 0 (by norm_num))
  rcases eq_or_lt_of_le hM0 with rfl | hM
  · simp [eq_zero_of_forall_Icc_eval_eq_zero (degree_le_of_coeff_eq_zero hdeg)
      fun u hu ↦ abs_nonpos_iff.mp (hbnd u hu)]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simpa using affine_degree_one_bound hdeg hbnd x
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
  · simpa [Function.iterate_one] using
      abs_eval_iterate_derivative_one_le (degree_le_of_coeff_eq_zero hdeg) hbnd 1
  let q : ℝ[X] := C M⁻¹ * p; have hq_deg := degree_C_inv_mul_le M (degree_le_of_coeff_eq_zero hdeg)
  have hq_bnd := abs_eval_C_inv_mul_le_one hM hbnd; have hc_nn : ∀ i ≤ n, 0 ≤ (-1 : ℝ) ^ i *
    (Lagrange.basis (Finset.range (n + 1)) (node n) i).derivative.eval x :=
    fun i hi ↦ (collar_lagrange_basis_deriv_pos hn2 hi ⟨hx.1, hx_lt⟩).le
  have hT_deg : (T ℝ n).degree ≤ n := (Chebyshev.degree_T ℝ n).le
  have h1 := Chebyshev.sumNodes_le_sumNodes_T hc_nn hq_bnd
  have h2 := Chebyshev.sumNodes_le_sumNodes_T hc_nn (P := -q) fun u hu ↦ by
    rw [eval_neg, abs_neg]; exact hq_bnd u hu
  rw [sumNodes_basis_deriv_eq hq_deg x, sumNodes_basis_deriv_eq hT_deg x] at h1
  rw [sumNodes_basis_deriv_eq (degree_neg q ▸ hq_deg) x, sumNodes_basis_deriv_eq hT_deg x,
    derivative_neg, eval_neg] at h2
  have hmul := mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, h1⟩) hM.le
  have hlhs : |q.derivative.eval x| * M = |p.derivative.eval x| := by
    simp only [q, derivative_C_mul, eval_mul, eval_C, abs_mul, abs_of_pos (inv_pos.mpr hM)]
    field_simp
  rwa [hlhs] at hmul

/-- **Strict interior Markov inequality on $(-1, 1)$**: if $2 \le n$, $p$ has degree at most $n$,
$0 < M$, and $|p| \le M$ on $[-1, 1]$, then $|p'(x)| < n^2 M$ for $x \in (-1, 1)$. -/
theorem abs_eval_derivative_lt_sq_mul_of_mem_Ioo {p : ℝ[X]} {n : ℕ} (hn : 2 ≤ n)
    (hdeg : ∀ j > n, p.coeff j = 0) {M : ℝ} (hM : 0 < M)
    (hbnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |p.eval u| ≤ M) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    |p.derivative.eval x| < (n : ℝ) ^ 2 * M := by
  have hn_pos : (0 : ℝ) < n := (by positivity); set α := pi / (2 * (n : ℝ))
  by_cases hmid : |x| ≤ cos α
  · have hα_lt : α < pi / 2 :=
      div_lt_div_of_pos_left Real.pi_pos zero_lt_two (by exact_mod_cast (show 2 < 2 * n by omega))
    have hsin_gt : 1 / (n : ℝ) < sin α := by
      simpa [α, show 2 / pi * (pi / (2 * (n : ℝ))) = 1 / (n : ℝ) by field_simp] using
        Real.mul_lt_sin (by positivity : 0 < α) hα_lt
    have hsin_pos : 0 < sin α := (by positivity : (0 : ℝ) < 1 / n).trans hsin_gt
    have hx_sq : x ^ 2 ≤ cos α ^ 2 := sq_abs x ▸ pow_le_pow_left₀ (abs_nonneg x) hmid 2
    have hsqrt_gt : 1 / (n : ℝ) < √(1 - x ^ 2) :=
      hsin_gt.trans_le ((Real.sqrt_sq hsin_pos.le).symm.trans_le
      (Real.sqrt_le_sqrt (by linarith [Real.sin_sq_add_cos_sq α])))
    have hbern := sqrt_one_sub_sq_mul_abs_eval_derivative_le hdeg hbnd ⟨hx.1.le, hx.2.le⟩
    rcases eq_or_lt_of_le (abs_nonneg (p.derivative.eval x)) with hd0 | hd_pos
    · rw [← hd0]; positivity
    · have hmul := mul_lt_mul_of_pos_left
        ((mul_lt_mul_of_pos_right hsqrt_gt hd_pos).trans_le hbern) hn_pos
      rw [show (n : ℝ) * (1 / (n : ℝ) * |p.derivative.eval x|) = |p.derivative.eval x| by
        field_simp] at hmul
      linarith
  · push Not at hmid
    rcases lt_abs.mp hmid with hx_right | hx_left
    · exact (abs_eval_derivative_le_T_collar (by omega) hdeg hbnd ⟨hx_right.le, hx.2.le⟩).trans_lt
        (mul_lt_mul_of_pos_right (collar_eval_derivative_T_lt_sq hn ⟨hx_right.le, hx.2⟩) hM)
    · have hnx : -x ∈ Set.Ico (cos α) 1 := ⟨by linarith, by linarith [hx.1]⟩
      have hcol := abs_eval_derivative_le_T_collar (by omega)
        (coeff_eq_zero_of_degree_le_nat (degree_comp_neg_X_le (degree_le_of_coeff_eq_zero hdeg)))
        (abs_eval_comp_neg_X_le hbnd) ⟨hnx.1, hnx.2.le⟩
      have hr : |(p.comp (-X)).derivative.eval (-x)| = |p.derivative.eval x| := by
        simpa using congrArg abs (eval_iterate_derivative_comp_neg_X p 1 (-x))
      exact (hr ▸ hcol).trans_lt
        (mul_lt_mul_of_pos_right (collar_eval_derivative_T_lt_sq hn hnx) hM)

/-- Uniform-norm form of A. A. Markov's inequality for $p$ of degree at most $n$:
$\|p'\|_{[-1, 1]} \le n^2 \|p\|_{[-1, 1]}$. -/
theorem sSup_abs_eval_derivative_le_sq_mul_sSup {p : ℝ[X]} {n : ℕ} (hdeg : ∀ j > n, p.coeff j = 0) :
    sSup ((fun x : ℝ ↦ |p.derivative.eval x|) '' Set.Icc (-1) 1) ≤
      (n : ℝ) ^ 2 * sSup ((fun x : ℝ ↦ |p.eval x|) '' Set.Icc (-1) 1) := by
  refine csSup_le (Set.Nonempty.image _ ⟨0, by norm_num⟩) fun _ ⟨x, hx, heq⟩ ↦ heq ▸
    abs_eval_derivative_le_sq_mul (natDegree_le_iff_coeff_eq_zero.mpr hdeg)
      (fun u hu ↦ le_csSup (isCompact_Icc.image p.continuous.abs).bddAbove ⟨u, hu, rfl⟩) hx

private lemma eq_or_eq_neg_T_of_abs_deriv_one {s : ℝ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hs_deg : s.degree ≤ n) (hs_bnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |s.eval u| ≤ 1)
    (hs1 : |s.derivative.eval 1| = (n : ℝ) ^ 2) : s = T ℝ n ∨ s = -T ℝ n := by
  rcases abs_cases (s.derivative.eval 1) with ⟨heq, _⟩ | ⟨heq, _⟩
  · rw [heq, ← eval_one_derivative_T] at hs1
    exact Or.inl ((Chebyshev.eval_iterate_derivative_eq_iff_of_bounded zero_lt_one hn le_rfl
      hs_deg hs_bnd).mp hs1)
  · have hns : (-s).derivative.eval 1 = (T ℝ n).derivative.eval 1 := by
      rw [derivative_neg, eval_neg, eval_one_derivative_T]; linarith
    have hns_eq := (Chebyshev.eval_iterate_derivative_eq_iff_of_bounded zero_lt_one hn le_rfl
      (degree_neg s ▸ hs_deg) (fun u hu ↦ by rw [eval_neg, abs_neg]; exact hs_bnd u hu)).mp hns
    exact Or.inr (by linear_combination -hns_eq)

/-- **Equality in A. A. Markov's inequality**: for $1 \le n$, $\deg p \le n$, $0 < M$, and
$|p| \le M$ on $[-1, 1]$, $\|p'\|_{[-1, 1]} = n^2 M \iff p = M T_n \vee p = -M T_n$. -/
theorem sSup_abs_eval_derivative_eq_sq_mul_iff {p : ℝ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hdeg : ∀ j > n, p.coeff j = 0) {M : ℝ} (hM : 0 < M)
    (hbnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |p.eval u| ≤ M) :
    sSup ((fun x : ℝ ↦ |p.derivative.eval x|) '' Set.Icc (-1) 1) = (n : ℝ) ^ 2 * M ↔
      p = C M * T ℝ n ∨ p = -C M * T ℝ n := by
  have hndeg : p.natDegree ≤ n := natDegree_le_iff_coeff_eq_zero.mpr hdeg
  constructor
  · intro hsup
    obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (⟨0, by norm_num⟩ :
      (Set.Icc (-1 : ℝ) 1).Nonempty) p.derivative.continuous.abs.continuousOn
    have hx₀_eq : |p.derivative.eval x₀| = (n : ℝ) ^ 2 * M := le_antisymm
      (abs_eval_derivative_le_sq_mul hndeg hbnd hx₀)
      (hsup ▸ csSup_le (Set.Nonempty.image _ ⟨0, by norm_num⟩) fun _ ⟨_, hy, he⟩ ↦ he ▸ hmax hy)
    let q : ℝ[X] := C M⁻¹ * p; have hq_bnd := abs_eval_C_inv_mul_le_one hM hbnd
    have hq_deg := degree_C_inv_mul_le M (degree_le_of_coeff_eq_zero hdeg)
    have hscale (y : ℝ) (hy : |p.derivative.eval y| = (n : ℝ) ^ 2 * M) :
        |q.derivative.eval y| = (n : ℝ) ^ 2 := by
      simp only [q, derivative_C_mul, eval_mul, eval_C, abs_mul, abs_of_pos (inv_pos.mpr hM), hy]
      field_simp
    have hq_end : |q.derivative.eval 1| = (n : ℝ) ^ 2 ∨ |q.derivative.eval (-1)| = (n : ℝ) ^ 2 := by
      rcases eq_or_lt_of_le hn with rfl | hn2
      · obtain ⟨a, b, hp_ab⟩ := exists_eq_C_add_C_mul_X hdeg
        exact Or.inl ((congrArg abs (by simp [q, hp_ab])).trans (hscale x₀ hx₀_eq))
      · rcases eq_or_lt_of_le hx₀.1 with rfl | hx_gt; · exact Or.inr (hscale (-1) hx₀_eq)
        rcases eq_or_lt_of_le hx₀.2 with rfl | hx_lt; · exact Or.inl (hscale 1 hx₀_eq)
        exact ((abs_eval_derivative_lt_sq_mul_of_mem_Ioo hn2 hdeg hM hbnd ⟨hx_gt, hx_lt⟩).ne
          hx₀_eq).elim
    have hq_pm : q = T ℝ n ∨ q = -T ℝ n := by
      rcases hq_end with hq1 | hqm1; · exact eq_or_eq_neg_T_of_abs_deriv_one hn hq_deg hq_bnd hq1
      let r := q.comp (-X); have hrinv : r.comp (-X) = q := by simp [r, comp_assoc]
      have hr1 : |r.derivative.eval 1| = (n : ℝ) ^ 2 :=
        (by simpa using congrArg abs (eval_iterate_derivative_comp_neg_X q 1 1) :
          |r.derivative.eval 1| = |q.derivative.eval (-1)|).trans hqm1
      rcases eq_or_eq_neg_T_of_abs_deriv_one hn (degree_comp_neg_X_le hq_deg)
        (abs_eval_comp_neg_X_le hq_bnd) hr1 with hr_pos | hr_neg
      · have hc := congrArg (·.comp (-X)) hr_pos; rw [hrinv, chebyshev_T_comp_neg_X] at hc
        rcases neg_one_pow_eq_or ℝ n with hp1 | hp1 <;> simp [hp1] at hc <;> simp [hc]
      · have hc := congrArg (·.comp (-X)) hr_neg; rw [hrinv, neg_comp, chebyshev_T_comp_neg_X] at hc
        rcases neg_one_pow_eq_or ℝ n with hp1 | hp1 <;> simp [hp1] at hc <;> simp [hc]
    have hp_from_q : p = C M * q := by simp [q, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hM.ne']
    exact hq_pm.imp (fun h ↦ by rw [hp_from_q, h]) fun h ↦ by rw [hp_from_q, h]; ring
  · intro hp_or
    refine le_antisymm (csSup_le (Set.Nonempty.image _ ⟨0, by norm_num⟩)
      fun _ ⟨x, hx, he⟩ ↦ he ▸ abs_eval_derivative_le_sq_mul hndeg hbnd hx) ?_
    refine le_csSup (isCompact_Icc.image p.derivative.continuous.abs).bddAbove ⟨1, by norm_num, ?_⟩
    rcases hp_or with rfl | rfl <;>
      simp [eval_one_derivative_T, abs_mul, abs_of_pos hM, mul_comm M]

/-- **Iterated Markov derivative inequality**: for $\deg p \le n$ and $|p| \le M$ on $[-1, 1]$,
$|p^{(k)}(x)| \le \bigl(\prod_{j=0}^{k-1} (n - j)^2\bigr)\,M$ on $[-1, 1]$. -/
theorem abs_eval_iterate_derivative_le_prod_sq_mul {p : ℝ[X]} {n : ℕ}
    (hdeg : ∀ m > n, p.coeff m = 0) {M : ℝ} (hbnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |p.eval u| ≤ M)
    (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(derivative^[k] p).eval x| ≤ (∏ j ∈ Finset.range k, ((n : ℝ) - (j : ℝ)) ^ 2) * M := by
  induction k generalizing p n M with
  | zero => simpa using hbnd x hx
  | succ k ih =>
    rcases n with _ | m
    · rw [Function.iterate_succ_apply, eq_C_of_natDegree_eq_zero
        (Nat.eq_zero_of_le_zero (natDegree_le_iff_coeff_eq_zero.mpr hdeg)), derivative_C,
        iterate_derivative_zero, eval_zero, abs_zero, Finset.prod_eq_zero
        (Finset.mem_range_succ_iff.mpr (Nat.zero_le k)) (by norm_num), zero_mul]
    · have hdeg' : ∀ l > m, p.derivative.coeff l = 0 := fun l hl ↦ by
        rw [coeff_derivative, hdeg (l + 1) (by omega), zero_mul]
      rw [Function.iterate_succ_apply]
      refine (ih hdeg' fun u hu ↦
        abs_eval_derivative_le_sq_mul (natDegree_le_iff_coeff_eq_zero.mpr hdeg) hbnd hu).trans_eq ?_
      rw [Finset.prod_range_succ', ← mul_assoc]; exact congrArg (· * M) (congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun j _ ↦ by push_cast; ring) (by simp))

/-- **Affine A. A. Markov inequality on $[a, b]$ ($a < b$)**: if $p$ has degree at most $n$ and
$|p| \le M$ on $[a, b]$, then $|p'(t)| \le \frac{2 n^2}{b - a}\,M$ on $[a, b]$. -/
theorem abs_eval_derivative_le_two_mul_sq_div_sub_mul {p : ℝ[X]} {n : ℕ}
    (hdeg : ∀ j > n, p.coeff j = 0) {a b M : ℝ} (hab : a < b)
    (hbnd : ∀ s ∈ Set.Icc a b, |p.eval s| ≤ M) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    |p.derivative.eval t| ≤ 2 * (n : ℝ) ^ 2 / (b - a) * M := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hmk := abs_eval_derivative_le_sq_mul
    (natDegree_le_iff_coeff_eq_zero.mpr (coeff_affineRescale_eq_zero hdeg))
    (abs_eval_affineRescale_le hab hbnd) (affine_inv_mem_Icc hab ht)
  rw [derivative_eval_affineRescale, affine_eval_inv hab t, abs_mul, abs_of_pos (half_pos hba)]
    at hmk
  rw [div_mul_eq_mul_div, le_div_iff₀ hba]; linarith

private lemma eval_T_mono_Ici_one (n : ℕ) {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    (T ℝ n).eval u ≤ (T ℝ n).eval v := by
  have hv : 1 ≤ v := hu.trans huv
  rw [← Real.cosh_arcosh hu, ← Real.cosh_arcosh hv, Chebyshev.T_real_cosh, Chebyshev.T_real_cosh,
    Real.cosh_le_cosh, abs_of_nonneg (by positivity [Real.arcosh_nonneg hu]),
    abs_of_nonneg (by positivity [Real.arcosh_nonneg hv])]
  exact mul_le_mul_of_nonneg_left
    ((Real.arcosh_le_arcosh (zero_lt_one.trans_le hu) (zero_lt_one.trans_le hv)).mpr huv)
    (Nat.cast_nonneg' n)

private lemma abs_eval_T_eq_eval_abs_of_one_le (n : ℕ) {u : ℝ} (hu : 1 ≤ |u|) :
    |(T ℝ n).eval u| = (T ℝ n).eval |u| := by
  rcases le_or_gt 0 u with hu0 | hu_neg
  · rw [abs_of_nonneg hu0] at hu ⊢
    exact abs_of_nonneg (zero_le_one.trans (Chebyshev.one_le_eval_T_real n hu))
  · have hneg : (T ℝ n).eval u = (-1 : ℝ) ^ n * (T ℝ n).eval (-u) := by
      simpa [eval_comp] using congrArg (eval (-u)) (chebyshev_T_comp_neg_X n)
    rw [hneg, abs_mul, abs_neg_one_pow, one_mul, abs_of_neg hu_neg, abs_of_nonneg
      (zero_le_one.trans (Chebyshev.one_le_eval_T_real n (by rwa [abs_of_neg hu_neg] at hu)))]

/-- **Pointwise Chebyshev–Remez exterior bound**: if $p$ has degree at most $n$, $c < d$, and
$|p| \le M$ on $[c, d]$, then $|p(t)| \le |T_n((2 t - (c + d)) / (d - c))|\,M$ outside $(c, d)$. -/
theorem abs_eval_le_abs_T_of_notMem_Ioo {p : ℝ[X]} {n : ℕ} (hdeg : ∀ j > n, p.coeff j = 0)
    {c d M : ℝ} (hcd : c < d) (hbnd : ∀ s ∈ Set.Icc c d, |p.eval s| ≤ M)
    {t : ℝ} (ht : t ∉ Set.Ioo c d) :
    |p.eval t| ≤ |(T ℝ n).eval ((2 * t - (c + d)) / (d - c))| * M := by
  have hext := abs_eval_iterate_derivative_le_exterior_of_coeff_eq_zero
    (coeff_affineRescale_eq_zero hdeg) (abs_eval_affineRescale_le hcd hbnd) 0
    (one_le_abs_affine_inv hcd ht)
  simpa [eval_affineRescale, affine_eval_inv hcd t] using hext

/-- **Chebyshev–Remez subinterval amplification (pointwise)**: for $\deg p \le n$,
$a \le c < d \le b$, and $|p| \le M$ on $[c, d]$, $|p(t)| \le T_n(2(b - a)/(d - c) - 1)\,M$. -/
theorem abs_eval_le_T_subinterval_of_mem_Icc {p : ℝ[X]} {n : ℕ} (hdeg : ∀ j > n, p.coeff j = 0)
    {a b c d M : ℝ} (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (hbnd : ∀ s ∈ Set.Icc c d, |p.eval s| ≤ M) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    |p.eval t| ≤ (T ℝ n).eval (2 * (b - a) / (d - c) - 1) * M := by
  have hdc : 0 < d - c := sub_pos.mpr hcd
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hbnd c ⟨le_rfl, hcd.le⟩)
  set R := 2 * (b - a) / (d - c) - 1
  have hR1 : 1 ≤ R := by linarith [(le_div_iff₀ hdc).mpr (by linarith : 2 * (d - c) ≤ 2 * (b - a))]
  by_cases h_in : t ∈ Set.Ioo c d
  · exact (hbnd t ⟨h_in.1.le, h_in.2.le⟩).trans ((one_mul M).symm.trans_le
      (mul_le_mul_of_nonneg_right (Chebyshev.one_le_eval_T_real n hR1) hM0))
  · set u := (2 * t - (c + d)) / (d - c); have hu1 := one_le_abs_affine_inv hcd h_in
    have huR : |u| ≤ R := by
      rw [abs_div, abs_of_pos hdc,
        show R = (2 * (b - a) - (d - c)) / (d - c) by dsimp [R]; field_simp]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩) hdc.le
    refine (abs_eval_le_abs_T_of_notMem_Ioo hdeg hcd hbnd h_in).trans ?_
    rw [abs_eval_T_eq_eval_abs_of_one_le n hu1]
    exact mul_le_mul_of_nonneg_right (eval_T_mono_Ici_one n hu1 huR) hM0

/-- **Chebyshev–Remez subinterval amplification (supremum)**: for $\deg p \le n$,
$a \le c < d \le b$, and $|p| \le M$ on $[c, d]$, $\|p\|_{[a, b]} \le T_n(2(b-a)/(d-c) - 1)\,M$. -/
theorem sSup_abs_eval_Icc_le_T_mul_sSup_subinterval {p : ℝ[X]} {n : ℕ}
    (hdeg : ∀ j > n, p.coeff j = 0) {a b c d M : ℝ}
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) (hbnd : ∀ s ∈ Set.Icc c d, |p.eval s| ≤ M) :
    sSup ((fun t : ℝ ↦ |p.eval t|) '' Set.Icc a b) ≤
      (T ℝ n).eval (2 * (b - a) / (d - c) - 1) * M := by
  refine csSup_le (Set.Nonempty.image _ ⟨c, hac, hcd.le.trans hdb⟩) ?_
  rintro _ ⟨t, ht, rfl⟩; exact abs_eval_le_T_subinterval_of_mem_Icc hdeg hac hcd hdb hbnd ht

end MarkovRemez

section Witnesses
/-- Concrete attainment witness at degree $2$: $\|(T_2)'\|_{[-1, 1]} = 4$. -/
theorem sSup_abs_eval_derivative_T_two_eq_four :
    sSup ((fun x : ℝ ↦ |(T ℝ 2).derivative.eval x|) '' Set.Icc (-1) 1) = 4 := by
  have h := (sSup_abs_iterate_derivative_T_Icc 2 1).trans (eval_one_derivative_T 2)
  norm_num [Function.iterate_one] at h; exact h

/-- Concrete strict-inequality witness at degree $2$: $\|(X^2)'\|_{[-1, 1]} = 2 < 4$. -/
theorem sSup_abs_eval_derivative_X_sq_lt_four :
    sSup ((fun x : ℝ ↦ |(X ^ 2 : ℝ[X]).derivative.eval x|) '' Set.Icc (-1) 1) < 4 := by
  have hd : ∀ x : ℝ, (X ^ 2 : ℝ[X]).derivative.eval x = 2 * x := fun x ↦ by
    rw [derivative_X_pow]; push_cast; simp
  have hle : sSup ((fun x : ℝ ↦ |(X ^ 2 : ℝ[X]).derivative.eval x|) '' Set.Icc (-1) 1) ≤ 2 := by
    refine csSup_le (Set.Nonempty.image _ ⟨0, by norm_num⟩) ?_
    rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [hd, abs_mul, abs_of_pos zero_lt_two]
    linarith [abs_le.mpr hx]
  linarith

end Witnesses

end Polynomial
