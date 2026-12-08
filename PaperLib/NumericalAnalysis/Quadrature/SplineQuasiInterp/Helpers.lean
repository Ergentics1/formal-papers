/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import PaperLib.NumericalAnalysis.Approximation.BSpline
public import PaperLib.NumericalAnalysis.Approximation.BSplineCalculus
public import PaperLib.NumericalAnalysis.Approximation.BSplineRiesz.Marsden
public import PaperLib.NumericalAnalysis.Approximation.SplineProduct.Closure
public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

/-!
# Auxiliary Lemmas for Spline Quasi-Interpolation and Superconvergent Quadrature

Internal supporting lemmas for `PaperLib.NumericalAnalysis.Quadrature.SplineQuasiInterp`:
* iterated polynomial derivative identities (affine rescaling, reflection, linear-factor products,
  and uniform standard Lagrange basis derivative bounds);
* affine and reflection invariances for Cox--de Boor B-splines and de Boor--Fix dual functionals;
* two-sided Taylor remainder and affine chain-rule bounds on compact intervals;
* abstract unit-interval even-degree superconvergence error bound via local Taylor expansion and
  interior reflection cancellation.
-/

@[expose] public section

open Polynomial
open MeasureTheory

namespace Quadrature.SplineQuasiInterpHelpers

/-- Iterated polynomial derivative commutes with real scalar multiplication. -/
lemma iterate_derivative_smul_real (m : ℕ) (c : ℝ) (Q : ℝ[X]) :
    derivative^[m] (c • Q) = c • derivative^[m] Q := by
  induction m with
  | zero => rfl
  | succ m ih => simp [Function.iterate_succ_apply', ih]

/-- Iterated polynomial derivative of a reflected polynomial `P(1 - X)`. -/
lemma iterate_derivative_comp_one_sub_X (j : ℕ) (P : ℝ[X]) :
    derivative^[j] (P.comp (1 - X)) = (-1 : ℝ) ^ j • (derivative^[j] P).comp (1 - X) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, derivative_smul, derivative_comp,
      show derivative (1 - X : ℝ[X]) = -1 by simp, neg_one_mul, smul_neg,
      Function.iterate_succ_apply', pow_succ, mul_neg_one, neg_smul]

/-- Iterated polynomial derivative of an affine pullback `Q(d + c X)`. -/
lemma iterate_derivative_comp_affine (ν : ℕ) (d c : ℝ) (Q : ℝ[X]) :
    derivative^[ν] (Q.comp (C d + C c * X)) =
      C (c ^ ν) * (derivative^[ν] Q).comp (C d + C c * X) := by
  induction ν with
  | zero => simp
  | succ ν ih =>
    rw [Function.iterate_succ_apply', ih, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_comp, derivative_add, derivative_C, derivative_mul, derivative_C, derivative_X,
      zero_add, zero_mul, zero_add, mul_one, Function.iterate_succ_apply', pow_succ, map_mul]
    ring

/-- Affine scaling identity for the Marsden polynomial `BSpline.marsdenPoly`. -/
lemma marsdenPoly_affine (k : ℕ → ℝ) (p m : ℕ) (d c : ℝ) :
    (BSpline.marsdenPoly (fun j ↦ d + c * k j) p m).comp (C d + C c * X) =
      C (c ^ p) * BSpline.marsdenPoly k p m := by
  refine Polynomial.funext fun y ↦ ?_
  simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X, BSpline.marsdenPoly_eval]
  have hprod : ∏ r ∈ Finset.Icc 1 p, ((d + c * k (m + r)) - (d + c * y)) =
      ∏ r ∈ Finset.Icc 1 p, (c * (k (m + r) - y)) :=
    Finset.prod_congr rfl fun _ _ ↦ by ring
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
    show p + 1 - 1 = p by omega]

/-- Affine invariance of the de Boor--Fix dual functional `BSpline.deBoorFixDual`. -/
lemma deBoorFixDual_affine (k : ℕ → ℝ) (p m : ℕ) {d c : ℝ} (hc : c ≠ 0) (τ : ℝ) (P : ℝ[X]) :
    BSpline.deBoorFixDual (fun j ↦ d + c * k j) p m (d + c * τ) P =
      BSpline.deBoorFixDual k p m τ (P.comp (C d + C c * X)) := by
  rw [BSpline.deBoorFixDual_def, BSpline.deBoorFixDual_def]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  have hν_le : ν ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hν)
  have hpsi := congrArg (fun Q : ℝ[X] ↦ (derivative^[p - ν] Q).eval τ)
    (marsdenPoly_affine k p m d c)
  rw [iterate_derivative_comp_affine] at hpsi
  conv at hpsi => rhs; rw [← smul_eq_C_mul, iterate_derivative_smul_real]
  simp only [eval_mul, eval_C, eval_comp, eval_add, eval_X, eval_smul, smul_eq_mul] at hpsi
  have hpsi_val :
      (derivative^[p - ν] (BSpline.marsdenPoly (fun j ↦ d + c * k j) p m)).eval (d + c * τ) =
        c ^ ν * (derivative^[p - ν] (BSpline.marsdenPoly k p m)).eval τ := by
    have hpow : c ^ p = c ^ (p - ν) * c ^ ν := by rw [← pow_add, Nat.sub_add_cancel hν_le]
    have hne : c ^ (p - ν) ≠ 0 := pow_ne_zero _ hc
    exact mul_left_cancel₀ hne (by rw [hpsi, hpow]; ring)
  simp only [hpsi_val, iterate_derivative_comp_affine, eval_mul, eval_C, eval_comp, eval_add,
    eval_X]
  ring

/-- Independence of the evaluation center `τ` for `BSpline.deBoorFixDual` on polynomials of degree
at most `p`. -/
lemma deBoorFixDual_eq_of_natDegree_le (k : ℕ → ℝ) (p i : ℕ) (τ₁ τ₂ : ℝ) {P : ℝ[X]}
    (hP : P.natDegree ≤ p) :
    BSpline.deBoorFixDual k p i τ₁ P = BSpline.deBoorFixDual k p i τ₂ P := by
  let Ψ := BSpline.marsdenPoly k p i
  have hΨ : Ψ.natDegree ≤ p := by
    dsimp only [Ψ]; rw [BSpline.marsdenPoly_def]
    exact (Polynomial.natDegree_prod_le _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ 1) fun r _ ↦
        (Polynomial.natDegree_sub_le _ _).trans (by simp)).trans_eq (by simp))
  let c (ν : ℕ) : ℝ := (-1 : ℝ) ^ (p - ν) / (p.factorial : ℝ)
  let Φ : ℝ[X] := ∑ ν ∈ Finset.range (p + 1),
    c ν • (derivative^[p - ν] Ψ * derivative^[ν] P)
  have heval : ∀ τ : ℝ, BSpline.deBoorFixDual k p i τ P = Φ.eval τ := fun τ ↦ by
    simp only [BSpline.deBoorFixDual_def, Φ, c, Ψ, eval_finsetSum, eval_smul, eval_mul,
      smul_eq_mul, mul_assoc]
  rw [heval τ₁, heval τ₂]
  have hd : derivative Φ = 0 := by
    simp only [Φ, derivative_sum, derivative_smul, derivative_mul]
    simp_rw [smul_add, Finset.sum_add_distrib]
    have hleft0 : derivative (derivative^[p - 0] Ψ) = 0 := by
      simpa [Function.iterate_succ_apply'] using
        Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_of_le hΨ)
    have hright0 : derivative (derivative^[p] P) = 0 := by
      simpa [Function.iterate_succ_apply'] using
        Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_of_le hP)
    have hA : (∑ ν ∈ Finset.range (p + 1),
          c ν • (derivative (derivative^[p - ν] Ψ) * derivative^[ν] P)) =
        ∑ ν ∈ Finset.range p, c (ν + 1) • (derivative^[p - ν] Ψ * derivative^[ν + 1] P) := by
      rw [Finset.sum_range_succ', hleft0, zero_mul, smul_zero, add_zero]
      refine Finset.sum_congr rfl fun ν hν ↦ ?_
      have := Finset.mem_range.mp hν
      rw [← Function.iterate_succ_apply' derivative (p - (ν + 1)) Ψ,
        show (p - (ν + 1)).succ = p - ν by omega]
    have hB : (∑ ν ∈ Finset.range (p + 1),
          c ν • (derivative^[p - ν] Ψ * derivative (derivative^[ν] P))) =
        ∑ ν ∈ Finset.range p, c ν • (derivative^[p - ν] Ψ * derivative^[ν + 1] P) := by
      rw [Finset.sum_range_succ, hright0, mul_zero, smul_zero, add_zero]
      exact Finset.sum_congr rfl fun ν _ ↦ by rw [← Function.iterate_succ_apply' derivative ν P]
    rw [hA, hB, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun ν hν ↦ ?_
    have := Finset.mem_range.mp hν
    have hc : c (ν + 1) + c ν = 0 := by
      dsimp [c]; rw [show p - ν = (p - (ν + 1)) + 1 by omega, pow_succ]; ring
    rw [← add_smul, hc, zero_smul]
  rw [Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.derivative_eq_zero.mp hd)]; simp

/-- Positive affine invariance of the Cox--de Boor B-spline basis `BSpline.basis`. -/
lemma bspline_basis_affine {k : ℕ → ℝ} {a h : ℝ} (hh : 0 < h) (p i : ℕ) (u : ℝ) :
    BSpline.basis (fun j ↦ a + k j * h) p i (a + u * h) = BSpline.basis k p i u := by
  have hne : h ≠ 0 := hh.ne'
  induction p generalizing i with
  | zero =>
    rw [BSpline.basis_zero_apply, BSpline.basis_zero_apply]
    have h1 : a + k i * h ≤ a + u * h ↔ k i ≤ u :=
      ⟨fun hle ↦ by nlinarith, fun hle ↦ by nlinarith⟩
    have h2 : a + u * h < a + k (i + 1) * h ↔ u < k (i + 1) :=
      ⟨fun hlt ↦ by nlinarith, fun hlt ↦ by nlinarith⟩
    simp [h1, h2]
  | succ p ih =>
    rw [BSpline.basis_succ_apply, BSpline.basis_succ_apply, ih i, ih (i + 1)]
    congr 1
    · by_cases hc : k (i + p + 1) = k i
      · simp [hc]
      · have hc' : a + k (i + p + 1) * h ≠ a + k i * h := fun heq ↦ hc (by nlinarith)
        simp only [hc, hc', ↓reduceIte]
        rw [show a + u * h - (a + k i * h) = (u - k i) * h by ring,
          show a + k (i + p + 1) * h - (a + k i * h) = (k (i + p + 1) - k i) * h by ring,
          mul_div_mul_right _ _ hne]
    · by_cases hc : k (i + p + 2) = k (i + 1)
      · simp [hc]
      · have hc' : a + k (i + p + 2) * h ≠ a + k (i + 1) * h := fun heq ↦ hc (by nlinarith)
        simp only [hc, hc', ↓reduceIte]
        rw [show a + k (i + p + 2) * h - (a + u * h) = (k (i + p + 2) - u) * h by ring,
          show a + k (i + p + 2) * h - (a + k (i + 1) * h) = (k (i + p + 2) - k (i + 1)) * h by
            ring,
          mul_div_mul_right _ _ hne]

/-- Reflection symmetry of Cox--de Boor B-spline basis functions away from knots. -/
lemma bspline_basis_reflect {k : ℕ → ℝ} {c x : ℝ} :
    ∀ (d i j : ℕ),
      (∀ q ≤ d + 1, k (j + q) = c - k (i + d + 1 - q)) →
      (∀ q ≤ d + 1, x ≠ k (i + q)) →
      BSpline.basis k d j (c - x) = BSpline.basis k d i x
  | 0, i, j, hk, hx => by
    rw [BSpline.basis_zero_apply, BSpline.basis_zero_apply]
    have h0 : k j = c - k (i + 1) := by simpa using hk 0 (by omega)
    have h1 : k (j + 1) = c - k i := by simpa using hk 1 (by omega)
    have hx0 : x ≠ k i := by simpa using hx 0 (by omega)
    have hx1 : x ≠ k (i + 1) := by simpa using hx 1 (by omega)
    have hiff : (k j ≤ c - x ∧ c - x < k (j + 1)) ↔ (k i ≤ x ∧ x < k (i + 1)) := by
      rw [h0, h1]
      constructor <;> rintro ⟨ha, hb⟩ <;> constructor
      · linarith
      · exact lt_of_le_of_ne (by linarith) hx1
      · linarith
      · exact lt_of_le_of_ne (by linarith) (fun h ↦ hx0 (by linarith))
    simp [hiff]
  | d + 1, i, j, hk, hx => by
    rw [BSpline.basis_succ_apply, BSpline.basis_succ_apply]
    have hih1 : BSpline.basis k d j (c - x) = BSpline.basis k d (i + 1) x :=
      bspline_basis_reflect d (i + 1) j
        (fun q hq ↦ by
          have hk' := hk q (by omega)
          rw [show i + 1 + d + 1 - q = i + (d + 1) + 1 - q by omega]
          exact hk')
        (fun q hq ↦ by
          have hx' := hx (q + 1) (by omega)
          rw [show i + 1 + q = i + (q + 1) by omega]
          exact hx')
    have hih2 : BSpline.basis k d (j + 1) (c - x) = BSpline.basis k d i x :=
      bspline_basis_reflect d i (j + 1)
        (fun q hq ↦ by
          have hk' := hk (q + 1) (by omega)
          rw [show j + 1 + q = j + (q + 1) by omega,
            show i + d + 1 - q = i + (d + 1) + 1 - (q + 1) by omega]
          exact hk')
        (fun q hq ↦ hx q (by omega))
    rw [hih1, hih2, add_comm]
    have hk0 : k j = c - k (i + d + 2) := by
      simpa [show i + (d + 1) + 1 - 0 = i + d + 2 by omega] using hk 0 (by omega)
    have hk1 : k (j + 1) = c - k (i + d + 1) := by
      simpa [show i + (d + 1) + 1 - 1 = i + d + 1 by omega] using hk 1 (by omega)
    have hkd1 : k (j + d + 1) = c - k (i + 1) := by
      simpa [show j + (d + 1) = j + d + 1 by omega,
        show i + (d + 1) + 1 - (d + 1) = i + 1 by omega] using hk (d + 1) (by omega)
    have hkd2 : k (j + d + 2) = c - k i := by
      simpa [show j + (d + 2) = j + d + 2 by omega,
        show i + (d + 1) + 1 - (d + 2) = i by omega] using hk (d + 2) (by omega)
    congr 1
    · have heq : k (j + d + 2) = k (j + 1) ↔ k (i + d + 1) = k i := by
        rw [hkd2, hk1]; constructor <;> intro h <;> linarith
      by_cases hc : k (i + d + 1) = k i
      · simp [heq.mpr hc, hc]
      · simp only [mt heq.mp hc, hc, ↓reduceIte]
        rw [hkd2, hk1]
        have h1 : (c - k i) - (c - x) = x - k i := by ring
        have h2 : (c - k i) - (c - k (i + d + 1)) = k (i + d + 1) - k i := by ring
        rw [h1, h2]
    · have heq : k (j + d + 1) = k j ↔ k (i + d + 2) = k (i + 1) := by
        rw [hkd1, hk0]; constructor <;> intro h <;> linarith
      by_cases hc : k (i + d + 2) = k (i + 1)
      · simp [heq.mpr hc, hc]
      · simp only [mt heq.mp hc, hc, ↓reduceIte]
        rw [hkd1, hk0]
        have h1 : (c - x) - (c - k (i + d + 2)) = k (i + d + 2) - x := by ring
        have h2 : (c - k (i + 1)) - (c - k (i + d + 2)) = k (i + d + 2) - k (i + 1) := by ring
        rw [h1, h2]

private lemma iterate_derivative_X_pow_eval_zero (r ν : ℕ) :
    (derivative^[ν] (X ^ r : ℝ[X])).eval 0 = if ν = r then (r.factorial : ℝ) else 0 := by
  have hpol : derivative^[ν] (X ^ r : ℝ[X]) = C (r.descFactorial ν : ℝ) * X ^ (r - ν) := by
    induction ν with
    | zero => simp
    | succ ν ih =>
      rw [Function.iterate_succ_apply', ih, derivative_C_mul, derivative_X_pow]
      rcases le_or_gt r ν with hle | hgt
      · simp [Nat.sub_eq_zero_of_le hle]
      · rw [Nat.descFactorial_succ, show r - ν - 1 = r - (ν + 1) by omega]
        push_cast; simp only [C_mul]; ring
  rw [hpol, eval_mul, eval_C, eval_pow, eval_X]
  rcases lt_trichotomy ν r with hlt | rfl | hgt
  · simp [show r - ν ≠ 0 by omega, show ν ≠ r by omega]
  · simp [Nat.descFactorial_self]
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hgt, show ν ≠ r by omega]

private lemma iterate_derivative_C_sub_X_pow_eval_zero (x : ℝ) (m p : ℕ) :
    (derivative^[m] ((C x - X) ^ p)).eval 0 =
      (-1 : ℝ) ^ m * (p.descFactorial m : ℝ) * x ^ (p - m) := by
  have hpol : derivative^[m] ((C x - X) ^ p) =
      C ((-1 : ℝ) ^ m * (p.descFactorial m : ℝ)) * (C x - X) ^ (p - m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, derivative_C_mul, derivative_pow]
      simp only [derivative_sub, derivative_C, derivative_X, zero_sub]
      rcases le_or_gt p m with hle | hgt
      · simp [Nat.sub_eq_zero_of_le hle]
      · rw [Nat.descFactorial_succ, show p - m - 1 = p - (m + 1) by omega, pow_succ]
        push_cast; simp only [C_mul, C_neg, C_1]; ring
  rw [hpol, eval_mul, eval_C, eval_pow, eval_sub, eval_C, eval_X, sub_zero]

/-- Degree-`p` polynomial reproduction by the de Boor--Fix dual expansion on a clamped knot
sequence. -/
lemma sum_deBoorFixDual_zero_mul_clampedBasis {k : ℕ → ℝ} (hk : Monotone k) {p N : ℕ}
    (hpn : p ≤ N) (hk_lt : k p < k (N + 1)) (hclamp : ∀ r ∈ Finset.Icc 1 p, k (N + r) = k (N + 1))
    {x : ℝ} (hx : x ∈ Set.Icc (k p) (k (N + 1))) {P : ℝ[X]} (hP : P.natDegree ≤ p) :
    ∑ i ∈ Finset.range (N + 1),
      BSpline.deBoorFixDual k p i 0 P * BSpline.clampedBasis k p N i x = P.eval x := by
  have hmars : ∑ i ∈ Finset.range (N + 1),
      BSpline.clampedBasis k p N i x • BSpline.marsdenPoly k p i = (C x - X) ^ p := by
    refine Polynomial.funext fun y ↦ ?_
    simp only [eval_finsetSum, eval_smul, smul_eq_mul, eval_pow, eval_sub, eval_C, eval_X]
    simpa [mul_comm] using BSpline.sum_marsdenPoly_mul_clampedBasis hk hpn hk_lt hclamp hx y
  have hmonom : ∀ r ≤ p, ∑ i ∈ Finset.range (N + 1),
      BSpline.deBoorFixDual k p i 0 (X ^ r) * BSpline.clampedBasis k p N i x = x ^ r := by
    intro r hr
    have hdual : ∀ i, BSpline.deBoorFixDual k p i 0 (X ^ r) =
        ((-1 : ℝ) ^ (p - r) * (r.factorial : ℝ) / (p.factorial : ℝ)) *
          (derivative^[p - r] (BSpline.marsdenPoly k p i)).eval 0 := fun i ↦ by
      rw [BSpline.deBoorFixDual_def, Finset.sum_eq_single r
        (fun ν _ hν ↦ by simp [iterate_derivative_X_pow_eval_zero, hν])
        (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) hnot)]
      simp only [iterate_derivative_X_pow_eval_zero, ↓reduceIte]; ring
    have hder_sum : ∀ (m : ℕ) (S : Finset ℕ) (f : ℕ → ℝ[X]),
        derivative^[m] (∑ i ∈ S, f i) = ∑ i ∈ S, derivative^[m] (f i) := fun m S f ↦ by
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        have hadd : ∀ (q : ℕ) (A B : ℝ[X]),
            derivative^[q] (A + B) = derivative^[q] A + derivative^[q] B := fun q A B ↦ by
          induction q with | zero => rfl | succ q ihq => simp [Function.iterate_succ_apply', ihq]
        rw [Finset.sum_insert ha, hadd, ih, Finset.sum_insert ha]
    have hd := congrArg (fun Q : ℝ[X] ↦ (derivative^[p - r] Q).eval 0) hmars
    rw [hder_sum, iterate_derivative_C_sub_X_pow_eval_zero, Nat.sub_sub_self hr,
      eval_finsetSum] at hd
    simp only [iterate_derivative_smul_real, eval_smul, smul_eq_mul] at hd
    simp_rw [hdual]
    rw [show ∑ i ∈ Finset.range (N + 1),
          ((-1 : ℝ) ^ (p - r) * (r.factorial : ℝ) / (p.factorial : ℝ)) *
            (derivative^[p - r] (BSpline.marsdenPoly k p i)).eval 0 *
            BSpline.clampedBasis k p N i x =
        ((-1 : ℝ) ^ (p - r) * (r.factorial : ℝ) / (p.factorial : ℝ)) *
          ∑ i ∈ Finset.range (N + 1), BSpline.clampedBasis k p N i x *
            (derivative^[p - r] (BSpline.marsdenPoly k p i)).eval 0 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hd]
    have hfac : (r.factorial : ℝ) * (p.descFactorial (p - r) : ℝ) = (p.factorial : ℝ) := by
      have h := Nat.factorial_mul_descFactorial (show p - r ≤ p by omega)
      rw [Nat.sub_sub_self hr] at h; exact_mod_cast h
    have hsign : (-1 : ℝ) ^ (p - r) * (-1 : ℝ) ^ (p - r) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hp_ne : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
    calc ((-1 : ℝ) ^ (p - r) * (r.factorial : ℝ) / (p.factorial : ℝ)) *
          ((-1 : ℝ) ^ (p - r) * (p.descFactorial (p - r) : ℝ) * x ^ r)
        = ((-1 : ℝ) ^ (p - r) * (-1 : ℝ) ^ (p - r)) *
            ((r.factorial : ℝ) * (p.descFactorial (p - r) : ℝ)) / (p.factorial : ℝ) * x ^ r := by
              ring
      _ = x ^ r := by rw [hsign, one_mul, hfac, div_self hp_ne, one_mul]
  have hdecomp : P = ∑ r ∈ Finset.range (p + 1), P.coeff r • X ^ r := by
    conv_lhs => rw [Polynomial.as_sum_range' P (p + 1) (Nat.lt_succ_of_le hP)]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [← Polynomial.C_mul_X_pow_eq_monomial, smul_eq_C_mul]
  conv_lhs => arg 2; ext i; rw [hdecomp, BSpline.deBoorFixDual_sum]
  simp_rw [BSpline.deBoorFixDual_smul, Finset.sum_mul]; rw [Finset.sum_comm]
  conv_rhs => rw [hdecomp, eval_finsetSum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  simp only [eval_smul, eval_pow, eval_X, smul_eq_mul]
  rw [← hmonom r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma iterate_derivative_linear_mul (k : ℕ) (a ε : ℝ) (P : ℝ[X]) :
    derivative^[k] ((C a + C ε * X) * P) =
      (C a + C ε * X) * derivative^[k] P +
        if k = 0 then 0 else C ((k : ℝ) * ε) * derivative^[k - 1] P := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_add, derivative_mul, derivative_add,
      derivative_C, derivative_mul, derivative_C, derivative_X, zero_add, zero_mul, zero_add,
      mul_one, ← Function.iterate_succ_apply' derivative k P]
    cases k with
    | zero => simp [Nat.cast_one, add_comm]
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, derivative_mul, derivative_C,
        zero_mul, zero_add, ← Function.iterate_succ_apply' derivative k P, Nat.cast_add,
        Nat.cast_one, Nat.succ_eq_add_one]
      rw [show ((k : ℝ) + 1 + 1) * ε = ((k : ℝ) + 1) * ε + ε by ring, map_add]
      ring

private lemma natDegree_prod_linear_le {ι : Type*} (S : Finset ι) (c : ι → ℝ) (ε : ℝ) :
    (∏ i ∈ S, (C (c i) + C ε * X)).natDegree ≤ S.card := by
  have h1 : ∀ i : ι, (C (c i) + C ε * X).natDegree ≤ 1 := fun i ↦
    (Polynomial.natDegree_add_le (C (c i)) (C ε * X)).trans
      (max_le (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 1)
        ((Polynomial.natDegree_C_mul_le ε X).trans Polynomial.natDegree_X_le))
  exact (Polynomial.natDegree_prod_le S (fun i ↦ C (c i) + C ε * X)).trans
    ((Finset.sum_le_sum fun i _ ↦ h1 i).trans_eq (by simp))

/-- Pointwise bound on iterated derivatives of a product of linear factors `∏ (c_i + ε X)` with
`|ε| = 1`. -/
lemma abs_eval_iterate_derivative_prod_linear_le {ι : Type*}
    (S : Finset ι) (c : ι → ℝ) {ε M x : ℝ} (hε : |ε| = 1) (hM : 0 ≤ M)
    (hbound : ∀ i ∈ S, |c i + ε * x| ≤ M) :
    ∀ k ≤ S.card,
      |(derivative^[k] (∏ i ∈ S, (C (c i) + C ε * X))).eval x| ≤
        (S.card.descFactorial k : ℝ) * M ^ (S.card - k) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro k hk
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0; simp
  | insert a S ha ih =>
    intro k hk
    rw [Finset.prod_insert ha, iterate_derivative_linear_mul]
    have ha_b : |c a + ε * x| ≤ M := hbound a (Finset.mem_insert_self a S)
    have hS_b : ∀ i ∈ S, |c i + ε * x| ≤ M := fun i hi ↦
      hbound i (Finset.mem_insert_of_mem hi)
    have hcard : (insert a S).card = S.card + 1 := Finset.card_insert_of_notMem ha
    rw [hcard] at hk ⊢
    cases k with
    | zero =>
      simp only [Function.iterate_zero, id_eq, ↓reduceIte, add_zero, eval_mul, eval_add, eval_C,
        eval_X, abs_mul, Nat.descFactorial_zero, Nat.cast_one, one_mul, Nat.sub_zero, pow_succ']
      exact mul_le_mul ha_b (by simpa using ih hS_b 0 (Nat.zero_le _)) (abs_nonneg _) hM
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, eval_add, eval_mul, eval_C,
        eval_X]
      have hkS : k ≤ S.card := by omega
      have hterm2 : |((k + 1 : ℕ) : ℝ) * ε *
            (derivative^[k] (∏ i ∈ S, (C (c i) + C ε * X))).eval x| ≤
          ((k + 1 : ℕ) : ℝ) * (S.card.descFactorial k : ℝ) * M ^ (S.card - k) := by
        rw [abs_mul, abs_mul, Nat.abs_cast, hε, mul_one, mul_assoc]
        exact mul_le_mul_of_nonneg_left (ih hS_b k hkS) (Nat.cast_nonneg _)
      rcases eq_or_lt_of_le hkS with rfl | hlt
      · have hzero : derivative^[S.card + 1] (∏ i ∈ S, (C (c i) + C ε * X)) = 0 :=
          Polynomial.iterate_derivative_eq_zero
            (Nat.lt_succ_of_le (natDegree_prod_linear_le S c ε))
        rw [hzero, eval_zero, mul_zero, zero_add]
        refine hterm2.trans_eq ?_
        rw [Nat.sub_self, Nat.sub_self, pow_zero, mul_one, Nat.succ_descFactorial_succ,
          Nat.descFactorial_self]
        push_cast; ring
      · have hk1 : k + 1 ≤ S.card := hlt
        have hterm1 : |(c a + ε * x) *
              (derivative^[k + 1] (∏ i ∈ S, (C (c i) + C ε * X))).eval x| ≤
            (S.card.descFactorial (k + 1) : ℝ) * M ^ (S.card - k) := by
          rw [abs_mul]
          calc |c a + ε * x| *
                |(derivative^[k + 1] (∏ i ∈ S, (C (c i) + C ε * X))).eval x|
              ≤ M * ((S.card.descFactorial (k + 1) : ℝ) * M ^ (S.card - (k + 1))) :=
                mul_le_mul ha_b (ih hS_b (k + 1) hk1) (abs_nonneg _) hM
            _ = (S.card.descFactorial (k + 1) : ℝ) * M ^ (S.card - k) := by
                rw [show S.card - k = S.card - (k + 1) + 1 by omega, pow_succ']; ring
        have hcomb : ((S.card + 1).descFactorial (k + 1) : ℝ) =
            (S.card.descFactorial (k + 1) : ℝ) +
              ((k + 1 : ℕ) : ℝ) * (S.card.descFactorial k : ℝ) := by
          have hnat : (S.card + 1).descFactorial (k + 1) =
              S.card.descFactorial (k + 1) + (k + 1) * S.card.descFactorial k := by
            rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ]
            have := Nat.sub_add_cancel hkS
            nlinarith
          exact_mod_cast hnat
        calc |(c a + ε * x) * (derivative^[k + 1] (∏ i ∈ S, (C (c i) + C ε * X))).eval x +
              (((k + 1 : ℕ) : ℝ) * ε) * (derivative^[k] (∏ i ∈ S, (C (c i) + C ε * X))).eval x|
            ≤ |(c a + ε * x) * (derivative^[k + 1] (∏ i ∈ S, (C (c i) + C ε * X))).eval x| +
              |(((k + 1 : ℕ) : ℝ) * ε) *
                (derivative^[k] (∏ i ∈ S, (C (c i) + C ε * X))).eval x| := abs_add_le _ _
          _ ≤ (S.card.descFactorial (k + 1) : ℝ) * M ^ (S.card - k) +
              ((k + 1 : ℕ) : ℝ) * (S.card.descFactorial k : ℝ) * M ^ (S.card - k) :=
                add_le_add hterm1 hterm2
          _ = ((S.card + 1).descFactorial (k + 1) : ℝ) * M ^ (S.card + 1 - (k + 1)) := by
                rw [Nat.add_sub_add_right, hcomb]; ring

/-- Uniform bound on iterated derivatives of the standard integer-grid Lagrange basis polynomials
on `{0, 1, ..., p}`. -/
lemma abs_eval_iterate_derivative_stdLagrangeBasis_le (p : ℕ) (j : Fin (p + 1))
    {v M : ℝ} (hM : 0 ≤ M) (hv : ∀ i : Fin (p + 1), |v - (i.val : ℝ)| ≤ M)
    {ν : ℕ} (hν : ν ≤ p) :
    |(derivative^[ν]
        (Lagrange.basis Finset.univ (fun i : Fin (p + 1) ↦ (i.val : ℝ)) j)).eval v| ≤
      (p.descFactorial ν : ℝ) * M ^ (p - ν) := by
  let S : Finset (Fin (p + 1)) := Finset.univ.erase j
  let d : ℝ := ∏ i ∈ S, ((j.val : ℝ) - (i.val : ℝ))⁻¹
  have hbasis : Lagrange.basis Finset.univ (fun i : Fin (p + 1) ↦ (i.val : ℝ)) j =
      d • ∏ i ∈ S, (C (-(i.val : ℝ)) + C (1 : ℝ) * X) := by
    unfold Lagrange.basis Lagrange.basisDivisor
    rw [smul_eq_C_mul, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [map_neg, sub_eq_add_neg, add_comm]
  have hd_le : |d| ≤ 1 := by
    dsimp [d]; rw [Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i hi ↦ ?_
    have hne : i ≠ j := (Finset.mem_erase.mp hi).1
    have hval_ne : i.val ≠ j.val := fun h ↦ hne (Fin.ext h)
    have hge1 : (1 : ℝ) ≤ |(j.val : ℝ) - (i.val : ℝ)| := by
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hlt))]
        have : i.val + 1 ≤ j.val := hlt
        have : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast this
        linarith
      · rw [abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr hgt))]
        have : j.val + 1 ≤ i.val := hgt
        have : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast this
        linarith
    rw [abs_inv]
    exact inv_le_one_of_one_le₀ hge1
  have hcard : S.card = p := by
    simp [S, Finset.card_erase_of_mem (Finset.mem_univ j)]
  have hprod_le := abs_eval_iterate_derivative_prod_linear_le S (fun i ↦ -(i.val : ℝ))
    (ε := 1) (M := M) (x := v) (by norm_num) hM
    (fun i _ ↦ by simpa [sub_eq_add_neg, add_comm] using hv i) ν (by omega)
  rw [hcard] at hprod_le
  rw [hbasis, iterate_derivative_smul_real, eval_smul, smul_eq_mul, abs_mul]
  calc |d| * |(derivative^[ν] (∏ i ∈ S, (C (-(i.val : ℝ)) + C 1 * X))).eval v|
      ≤ 1 * ((p.descFactorial ν : ℝ) * M ^ (p - ν)) :=
        mul_le_mul hd_le hprod_le (abs_nonneg _) zero_le_one
    _ = (p.descFactorial ν : ℝ) * M ^ (p - ν) := one_mul _

/-- Restriction invariance of `iteratedDerivWithin` under subsets of `UniqueDiffOn` sets. -/
lemma iteratedDerivWithin_subset_eq {k : ℕ} {f : ℝ → ℝ} {s t : Set ℝ} (hst : s ⊆ t)
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) (hf : ContDiffOn ℝ k f t) {x : ℝ}
    (hx : x ∈ s) :
    iteratedDerivWithin k f s x = iteratedDerivWithin k f t x := by
  simp only [iteratedDerivWithin]
  rw [iteratedFDerivWithin_subset hst hs ht hf hx]

/-- Two-sided Lagrange Taylor remainder bound on `Set.Icc a b` for an arbitrary center
`x₀ ∈ Set.Icc a b`. -/
lemma abs_sub_taylorWithinEval_le {d : ℕ} {a b B : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ (d + 1) g (Set.Icc a b))
    (hB : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin (d + 1) g (Set.Icc a b) t‖ ≤ B)
    {x₀ s : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) (hs : s ∈ Set.Icc a b) :
    |g s - taylorWithinEval g d (Set.Icc a b) x₀ s| ≤
      B * |s - x₀| ^ (d + 1) / ((d + 1).factorial : ℝ) := by
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB a (Set.left_mem_Icc.mpr hab.le))
  rcases eq_or_ne x₀ s with rfl | hne
  · simp only [taylorWithinEval_self, sub_self, abs_zero]
    positivity
  · have hsub : Set.uIcc x₀ s ⊆ Set.Icc a b := Set.uIcc_subset_Icc hx₀ hs
    have hu : UniqueDiffOn ℝ (Set.uIcc x₀ s) := uniqueDiffOn_uIcc hne
    have hab_u : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
    have hg_u : ContDiffOn ℝ (d + 1) g (Set.uIcc x₀ s) := hg.mono hsub
    have hdiff : DifferentiableOn ℝ (iteratedDerivWithin d g (Set.uIcc x₀ s)) (Set.uIoo x₀ s) :=
      (hg_u.differentiableOn_iteratedDerivWithin (by norm_cast; omega) hu).mono
        Set.Ioo_subset_Icc_self
    obtain ⟨c, hc_mem, hc_eq⟩ := taylor_mean_remainder_lagrange hne hg_u.of_succ hdiff
    have htaylor_eq : taylorWithinEval g d (Set.Icc a b) x₀ s =
        taylorWithinEval g d (Set.uIcc x₀ s) x₀ s := by
      rw [taylor_within_apply, taylor_within_apply]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ d + 1 := by have := Finset.mem_range.mp hk; omega
      have hderiv_eq := iteratedDerivWithin_subset_eq hsub hu hab_u
        (hg.of_le (by exact_mod_cast hk_le)) Set.left_mem_uIcc
      rw [hderiv_eq]
    have hc_uIcc : c ∈ Set.uIcc x₀ s := Set.Ioo_subset_Icc_self hc_mem
    have hc_Icc : c ∈ Set.Icc a b := hsub hc_uIcc
    have hc_deriv : iteratedDerivWithin (d + 1) g (Set.uIcc x₀ s) c =
        iteratedDerivWithin (d + 1) g (Set.Icc a b) c :=
      iteratedDerivWithin_subset_eq hsub hu hab_u hg hc_uIcc
    rw [htaylor_eq, hc_eq, hc_deriv, abs_div, abs_mul, abs_pow, Nat.abs_cast]
    have hcB : |iteratedDerivWithin (d + 1) g (Set.Icc a b) c| ≤ B := by
      rw [← Real.norm_eq_abs]; exact hB c hc_Icc
    gcongr

/-- Iterated within-interval derivative chain rule for the positive affine map
`u ↦ a + u * (b - a)` from `[0, 1]` onto `[a, b]`. -/
lemma iteratedDerivWithin_comp_affine_Icc {a b : ℝ} (hab : a < b) :
    ∀ (k : ℕ) {g : ℝ → ℝ}, ContDiffOn ℝ k g (Set.Icc a b) →
      ∀ u ∈ Set.Icc (0 : ℝ) 1,
        iteratedDerivWithin k (fun t ↦ g (a + t * (b - a))) (Set.Icc 0 1) u =
          (b - a) ^ k * iteratedDerivWithin k g (Set.Icc a b) (a + u * (b - a))
  | 0, g, _, u, _ => by simp
  | k + 1, g, hg, u, hu => by
    have hmaps : Set.MapsTo (fun t : ℝ ↦ a + t * (b - a)) (Set.Icc 0 1) (Set.Icc a b) :=
      fun t ht ↦ ⟨by nlinarith [ht.1, sub_pos.mpr hab], by nlinarith [ht.2, sub_pos.mpr hab]⟩
    have hEq : Set.EqOn (iteratedDerivWithin k (fun t ↦ g (a + t * (b - a))) (Set.Icc 0 1))
        (fun t ↦ (b - a) ^ k * iteratedDerivWithin k g (Set.Icc a b) (a + t * (b - a)))
        (Set.Icc 0 1) :=
      fun t ht ↦ iteratedDerivWithin_comp_affine_Icc hab k hg.of_succ t ht
    have hdiff_g : DifferentiableWithinAt ℝ (iteratedDerivWithin k g (Set.Icc a b))
        (Set.Icc a b) (a + u * (b - a)) :=
      hg.differentiableOn_iteratedDerivWithin (by norm_cast; omega) (uniqueDiffOn_Icc hab) _
        (hmaps hu)
    have hhas_g : HasDerivWithinAt (iteratedDerivWithin k g (Set.Icc a b))
        (iteratedDerivWithin (k + 1) g (Set.Icc a b) (a + u * (b - a)))
        (Set.Icc a b) (a + u * (b - a)) := by
      rw [iteratedDerivWithin_succ]; exact hdiff_g.hasDerivWithinAt
    have hhas_aff : HasDerivWithinAt (fun t : ℝ ↦ a + t * (b - a)) (b - a) (Set.Icc 0 1) u := by
      simpa using ((hasDerivWithinAt_id u (Set.Icc 0 1)).mul_const (b - a)).const_add a
    have hcomp : HasDerivWithinAt
        (fun t ↦ (b - a) ^ k * iteratedDerivWithin k g (Set.Icc a b) (a + t * (b - a)))
        ((b - a) ^ k * (iteratedDerivWithin (k + 1) g (Set.Icc a b) (a + u * (b - a)) * (b - a)))
        (Set.Icc 0 1) u :=
      (hhas_g.comp u hhas_aff hmaps).const_mul ((b - a) ^ k)
    rw [iteratedDerivWithin_succ, derivWithin_congr hEq (hEq hu),
      hcomp.derivWithin (uniqueDiffOn_Icc zero_lt_one u hu)]
    ring

/-- Local distance bound `|t_r - x| ≤ (3p + 3) * (b - a) / n` on a uniform clamped knot vector
whenever `B_m(x) ≠ 0` and `|r - m| ≤ 2p + 2`. -/
lemma abs_uniformNode_sub_le_of_clampedBasis_ne_zero {n p : ℕ} (hn : 1 ≤ n)
    {a b : ℝ} (hab : a < b) {Ξ : BSpline.KnotVector}
    (hΞ : Ξ.IsClampedGrid) (hdeg : Ξ.degree = p) (hnum : Ξ.numBasis = n + p)
    (hfirst : Ξ.firstKnot = a) (hlast : Ξ.lastKnot = b)
    (hk : ∀ j, Ξ.expandedKnot j = a + ((min n (j - p) : ℕ) : ℝ) / (n : ℝ) * (b - a))
    {x : ℝ} (hx : x ∈ Set.Icc a b) {m : Fin (n + p)} {r : Fin (n + 1)}
    (hb : BSpline.clampedBasisFun Ξ m.val x ≠ 0)
    (hband : |(r.val : ℤ) - (m.val : ℤ)| ≤ 2 * (p : ℤ) + 2) :
    |(a + (r.val : ℝ) / (n : ℝ) * (b - a)) - x| ≤
      ((3 * p + 3 : ℕ) : ℝ) * ((b - a) / (n : ℝ)) := by
  have hk_mono : Monotone Ξ.expandedKnot := Ξ.expandedKnot_monotone hΞ.isAdmissible
  have hba : 0 < b - a := sub_pos.mpr hab
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh_pos : 0 < (b - a) / (n : ℝ) := div_pos hba hn_pos
  have hx_supp : Ξ.expandedKnot m.val ≤ x ∧ x ≤ Ξ.expandedKnot (m.val + p + 1) := by
    rw [BSpline.clampedBasisFun_apply, hnum, hdeg] at hb
    have hk1 : Ξ.expandedKnot ((n + p - 1) + 1) = b := by
      rw [hΞ.expandedKnot_eq_lastKnot_of_ge (by rw [hnum]; omega), hlast]
    rcases eq_or_lt_of_le hx.2 with hx_eq | hlt
    · have hk0 : Ξ.expandedKnot p = a := by
        rw [hΞ.expandedKnot_eq_firstKnot_of_le (by rw [hdeg]), hfirst]
      rw [hx_eq, ← hk1, BSpline.clampedBasis_right (by rw [hk0, hk1]; exact hab)] at hb
      have hm_eq : m.val = n + p - 1 := by
        by_contra hne
        exact hb (ite_eq_right_iff.mpr fun h ↦ absurd h hne)
      rw [hx_eq]
      exact ⟨by
        rw [hk]
        have hle : ((min n (m.val - p) : ℕ) : ℝ) / (n : ℝ) ≤ 1 :=
          (div_le_one hn_pos).mpr (by exact_mod_cast Nat.min_le_left n _)
        nlinarith,
        by
        rw [hk, show m.val + p + 1 - p = m.val + 1 by omega,
          show min n (m.val + 1) = n by omega, div_self hn_pos.ne', one_mul]
        linarith⟩
    · rw [BSpline.clampedBasis_eq_basis_of_lt _ _ _ _ (by rwa [hk1])] at hb
      have hmem := BSpline.mem_Ico_of_basis_ne_zero hk_mono hb
      exact ⟨hmem.1, hmem.2.le⟩
  have hm_lt := m.isLt
  have hloR : ((m.val : ℝ) - (p : ℝ)) ≤ ((min n (m.val - p) : ℕ) : ℝ) := by
    by_cases hmp : p ≤ m.val
    · have hnat : m.val - p ≤ min n (m.val - p) := by omega
      have hcast : ((m.val - p : ℕ) : ℝ) ≤ ((min n (m.val - p) : ℕ) : ℝ) := by exact_mod_cast hnat
      rwa [Nat.cast_sub hmp] at hcast
    · have hcast : (m.val : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : m.val ≤ p)
      linarith [Nat.cast_nonneg (α := ℝ) (min n (m.val - p))]
  have hhiR : ((min n (m.val + 1) : ℕ) : ℝ) ≤ (m.val : ℝ) + 1 := by
    have hnat : min n (m.val + 1) ≤ m.val + 1 := Nat.min_le_right _ _
    exact_mod_cast hnat
  have hx_lo : a + ((m.val : ℝ) - (p : ℝ)) * ((b - a) / (n : ℝ)) ≤ x := by
    have h := hx_supp.1
    rw [hk] at h
    have hmul : ((m.val : ℝ) - (p : ℝ)) * ((b - a) / (n : ℝ)) ≤
        ((min n (m.val - p) : ℕ) : ℝ) * ((b - a) / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hloR hh_pos.le
    linarith [show ((min n (m.val - p) : ℕ) : ℝ) / (n : ℝ) * (b - a) =
      ((min n (m.val - p) : ℕ) : ℝ) * ((b - a) / (n : ℝ)) by ring]
  have hx_hi : x ≤ a + ((m.val : ℝ) + 1) * ((b - a) / (n : ℝ)) := by
    have h := hx_supp.2
    rw [hk, show m.val + p + 1 - p = m.val + 1 by omega] at h
    have hmul : ((min n (m.val + 1) : ℕ) : ℝ) * ((b - a) / (n : ℝ)) ≤
        ((m.val : ℝ) + 1) * ((b - a) / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hhiR hh_pos.le
    linarith [show ((min n (m.val + 1) : ℕ) : ℝ) / (n : ℝ) * (b - a) =
      ((min n (m.val + 1) : ℕ) : ℝ) * ((b - a) / (n : ℝ)) by ring]
  have htr : a + (r.val : ℝ) / (n : ℝ) * (b - a) = a + (r.val : ℝ) * ((b - a) / (n : ℝ)) := by ring
  have hbandR : -(2 * (p : ℝ) + 2) ≤ (r.val : ℝ) - (m.val : ℝ) ∧
      (r.val : ℝ) - (m.val : ℝ) ≤ 2 * (p : ℝ) + 2 := by
    rw [abs_le] at hband
    exact ⟨by exact_mod_cast hband.1, by exact_mod_cast hband.2⟩
  rw [htr, abs_le]
  constructor
  · have h1 : -((3 * p + 3 : ℕ) : ℝ) ≤ (r.val : ℝ) - ((m.val : ℝ) + 1) := by
      push_cast; linarith [hbandR.1]
    have h2 : -((3 * p + 3 : ℕ) : ℝ) * ((b - a) / (n : ℝ)) ≤
        ((r.val : ℝ) - ((m.val : ℝ) + 1)) * ((b - a) / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right h1 hh_pos.le
    linarith
  · have h1 : (r.val : ℝ) - ((m.val : ℝ) - (p : ℝ)) ≤ ((3 * p + 3 : ℕ) : ℝ) := by
      push_cast; linarith [hbandR.2]
    have h2 : ((r.val : ℝ) - ((m.val : ℝ) - (p : ℝ))) * ((b - a) / (n : ℝ)) ≤
        ((3 * p + 3 : ℕ) : ℝ) * ((b - a) / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right h1 hh_pos.le
    linarith

/-- Clamped unit-interval spline quasi-interpolant for an arbitrary nodal-to-B-spline matrix `A`
on uniform nodes `r / n`. -/
noncomputable def unitClampedQI {n p : ℕ} (Ξ₀ : BSpline.KnotVector)
    (A : Matrix (Fin (n + 1)) (Fin (n + p)) ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ m : Fin (n + p),
    (∑ r : Fin (n + 1), g ((r.val : ℝ) / (n : ℝ)) * A r m) *
      BSpline.clampedBasisFun Ξ₀ m.val x

private lemma intervalIntegrable_unitClampedQI {n p : ℕ}
    {Ξ₀ : BSpline.KnotVector} (hΞ₀ : Ξ₀.IsClampedGrid) (hdeg : Ξ₀.degree = p)
    (hnum : Ξ₀.numBasis = n + p) (hlast : Ξ₀.lastKnot = 1)
    (A : Matrix (Fin (n + 1)) (Fin (n + p)) ℝ) (g : ℝ → ℝ) :
    IntervalIntegrable (unitClampedQI Ξ₀ A g) volume 0 1 := by
  have hk_mono : Monotone Ξ₀.expandedKnot := Ξ₀.expandedKnot_monotone hΞ₀.isAdmissible
  have hfun : unitClampedQI Ξ₀ A g = ∑ m : Fin (n + p), fun x ↦
      (∑ r : Fin (n + 1), g ((r.val : ℝ) / (n : ℝ)) * A r m) *
        BSpline.clampedBasisFun Ξ₀ m.val x := by
    ext x; simp [unitClampedQI]
  rw [hfun]
  refine IntervalIntegrable.sum (Finset.univ : Finset (Fin (n + p))) fun m _ ↦ ?_
  refine IntervalIntegrable.const_mul ?_ _
  have hint := BSpline.intervalIntegrable_basis hk_mono p m.val 0 1
  refine hint.congr_ae ?_
  have hk1 : Ξ₀.expandedKnot ((n + p - 1) + 1) = 1 := by
    rw [hΞ₀.expandedKnot_eq_lastKnot_of_ge (by rw [hnum]; omega), hlast]
  have hae : ∀ᵐ x ∂volume, x ≠ (1 : ℝ) := by
    rw [ae_iff]; simp
  filter_upwards [ae_restrict_of_ae hae] with x hx
  rw [BSpline.clampedBasisFun_apply, hnum, hdeg, BSpline.clampedBasis_def, hk1]
  simp [hx]

private lemma integral_sub_unitClampedQI_interior_odd_pow_eq_zero {n p : ℕ} (hp : Even p)
    (hn : 1 ≤ n) {Ξ₀ : BSpline.KnotVector}
    (hΞ₀ : Ξ₀.IsClampedGrid) (hdeg : Ξ₀.degree = p) (hnum : Ξ₀.numBasis = n + p)
    (hlast : Ξ₀.lastKnot = 1)
    (hk : ∀ j, Ξ₀.expandedKnot j = ((min n (j - p) : ℕ) : ℝ) / (n : ℝ))
    {A : Matrix (Fin (n + 1)) (Fin (n + p)) ℝ}
    (hA_refl : ∀ {e : Fin n}, 2 * p ≤ e.val → e.val + 2 * p < n →
      ∀ {m m' : Fin (n + p)}, e.val ≤ m.val → m.val ≤ e.val + p → m.val + m'.val = 2 * e.val + p →
      ∀ {r r' : Fin (n + 1)}, r.val + r'.val = 2 * e.val + 1 → A r' m' = A r m)
    (hA_zero : ∀ {e : Fin n}, 2 * p ≤ e.val → e.val + 2 * p < n →
      ∀ {k : Fin (n + p)}, e.val ≤ k.val → k.val ≤ e.val + p →
      ∀ {r : Fin (n + 1)}, ¬ (r.val ≤ 2 * e.val + 1 ∧ 2 * e.val + 1 - r.val ≤ n) → A r k = 0)
    {e : Fin n} (he_lo : 2 * p ≤ e.val) (he_hi : e.val + 2 * p < n) :
    let a_e : ℝ := (e.val : ℝ) / (n : ℝ)
    let b_e : ℝ := ((e.val + 1 : ℕ) : ℝ) / (n : ℝ)
    let x_e : ℝ := (a_e + b_e) / 2
    let q_e : ℝ → ℝ := fun t ↦ (t - x_e) ^ (p + 1)
    ∫ x in a_e..b_e, (q_e x - unitClampedQI Ξ₀ A q_e x) = 0 := by
  intro a_e b_e x_e q_e
  have hne : n ≠ 0 := by omega
  have hneR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hab_e : a_e ≤ b_e := by
    dsimp only [a_e, b_e]; gcongr; exact_mod_cast Nat.le_succ e.val
  have h2xe : 2 * x_e = ((2 * e.val + 1 : ℕ) : ℝ) / (n : ℝ) := by
    dsimp only [x_e, a_e, b_e]; push_cast; ring
  have hodd : Odd (p + 1) := hp.add_one
  have hq_odd : ∀ t : ℝ, q_e (2 * x_e - t) = - q_e t := fun t ↦ by
    dsimp only [q_e]; rw [show 2 * x_e - t - x_e = -(t - x_e) by ring, hodd.neg_pow]
  have hint_q : ∫ x in a_e..b_e, q_e x = 0 := by
    have hcomp := intervalIntegral.integral_comp_sub_left q_e (2 * x_e) (a := a_e) (b := b_e)
    rw [show 2 * x_e - b_e = a_e by dsimp [x_e]; ring,
      show 2 * x_e - a_e = b_e by dsimp [x_e]; ring] at hcomp
    set I := ∫ x in a_e..b_e, q_e x
    have hrev : I = -I := by
      calc I = ∫ x in a_e..b_e, q_e (2 * x_e - x) := hcomp.symm
        _ = ∫ x in a_e..b_e, -q_e x := by simp_rw [hq_odd]
        _ = -I := intervalIntegral.integral_neg
    linarith
  have hqi_odd : ∀ x ∈ Set.Ioo a_e b_e,
      unitClampedQI Ξ₀ A q_e (2 * x_e - x) = - unitClampedQI Ξ₀ A q_e x := by
    intro x hx
    have hk_mono : Monotone Ξ₀.expandedKnot := Ξ₀.expandedKnot_monotone hΞ₀.isAdmissible
    have hx' : 2 * x_e - x ∈ Set.Ioo a_e b_e := by
      dsimp only [x_e] at *; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hbe_le1 : b_e ≤ 1 := by
      dsimp only [b_e]; rw [div_le_one hn_pos]; exact_mod_cast e.isLt
    have hlt1 : ∀ y ∈ Set.Ioo a_e b_e, y < Ξ₀.expandedKnot ((n + p - 1) + 1) := fun y hy ↦ by
      have hk1 : Ξ₀.expandedKnot ((n + p - 1) + 1) = 1 := by
        rw [hΞ₀.expandedKnot_eq_lastKnot_of_ge (by rw [hnum]; omega), hlast]
      rw [hk1]; exact lt_of_lt_of_le hy.2 hbe_le1
    let emb : Fin (p + 1) ↪ Fin (n + p) :=
      ⟨fun j ↦ ⟨e.val + j.val, by omega⟩, fun j₁ j₂ h ↦
        Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    have hrestrict : ∀ y ∈ Set.Ioo a_e b_e,
        unitClampedQI Ξ₀ A q_e y =
          ∑ j : Fin (p + 1),
            (∑ r : Fin (n + 1), q_e ((r.val : ℝ) / (n : ℝ)) * A r (emb j)) *
              BSpline.basis Ξ₀.expandedKnot p (e.val + j.val) y := fun y hy ↦ by
      unfold unitClampedQI
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [BSpline.clampedBasisFun_apply, hnum, hdeg,
          BSpline.clampedBasis_eq_basis_of_lt _ _ _ _ (hlt1 y hy)]
        rfl
      · intro m _ hm
        have hbasis0 : BSpline.clampedBasisFun Ξ₀ m.val y = 0 := by
          rw [BSpline.clampedBasisFun_apply, hnum, hdeg,
            BSpline.clampedBasis_eq_basis_of_lt _ _ _ _ (hlt1 y hy)]
          by_contra hne0
          have hmem := BSpline.mem_Ico_of_basis_ne_zero hk_mono hne0
          have hlo : Ξ₀.expandedKnot m.val < b_e := lt_of_le_of_lt hmem.1 hy.2
          have hhi : a_e < Ξ₀.expandedKnot (m.val + p + 1) := lt_trans hy.1 hmem.2
          rw [hk] at hlo hhi
          dsimp only [a_e, b_e] at hlo hhi
          have hlo_nat : min n (m.val - p) < e.val + 1 := by
            have h1 : ((min n (m.val - p) : ℕ) : ℝ) < ((e.val + 1 : ℕ) : ℝ) := by
              nlinarith [div_mul_cancel₀ ((min n (m.val - p) : ℕ) : ℝ) hneR,
                div_mul_cancel₀ ((e.val + 1 : ℕ) : ℝ) hneR]
            exact_mod_cast h1
          have hhi_nat : e.val < min n (m.val + 1) := by
            have h1 : (e.val : ℝ) < ((min n (m.val + 1) : ℕ) : ℝ) := by
              have hm1 : m.val + p + 1 - p = m.val + 1 := by omega
              rw [hm1] at hhi
              nlinarith [div_mul_cancel₀ (e.val : ℝ) hneR,
                div_mul_cancel₀ ((min n (m.val + 1) : ℕ) : ℝ) hneR]
            exact_mod_cast h1
          have he_lt := e.isLt
          have hrange : e.val ≤ m.val ∧ m.val ≤ e.val + p := by omega
          exact hm (Finset.mem_map.mpr ⟨⟨m.val - e.val, by omega⟩, Finset.mem_univ _,
            Fin.ext (by change e.val + (m.val - e.val) = m.val; omega)⟩)
        rw [hbasis0, mul_zero]
    rw [hrestrict (2 * x_e - x) hx', hrestrict x hx, ← Equiv.sum_comp Fin.revPerm,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let m : Fin (n + p) := emb j
    let m' : Fin (n + p) := emb (Fin.rev j)
    have hm_lo : e.val ≤ m.val := by change e.val ≤ e.val + j.val; omega
    have hm_hi : m.val ≤ e.val + p := by change e.val + j.val ≤ e.val + p; have := j.isLt; omega
    have hmm : m.val + m'.val = 2 * e.val + p := by
      change (e.val + j.val) + (e.val + (Fin.rev j).val) = 2 * e.val + p
      rw [Fin.val_rev]; have := j.isLt; omega
    have hbasis_ref : BSpline.basis Ξ₀.expandedKnot p m'.val (2 * x_e - x) =
        BSpline.basis Ξ₀.expandedKnot p m.val x := by
      refine bspline_basis_reflect p m.val m'.val ?_ ?_
      · intro q hq
        rw [h2xe, hk, hk]
        have h1 : min n (m'.val + q - p) = m'.val + q - p := by omega
        have h2 : min n (m.val + p + 1 - q - p) = m.val + p + 1 - q - p := by omega
        rw [h1, h2]
        have hnat : (m'.val + q - p) + (m.val + p + 1 - q - p) = 2 * e.val + 1 := by omega
        have hcast : ((m'.val + q - p : ℕ) : ℝ) + ((m.val + p + 1 - q - p : ℕ) : ℝ) =
            ((2 * e.val + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        field_simp [hneR]; linarith
      · intro q hq heq
        rw [hk] at heq
        let K : ℕ := min n (m.val + q - p)
        have hx_eq : x = (K : ℝ) / (n : ℝ) := by simpa [K] using heq
        rcases le_or_gt K e.val with hle | hgt
        · have : x ≤ a_e := by rw [hx_eq]; dsimp [a_e]; gcongr
          linarith [hx.1]
        · have : b_e ≤ x := by rw [hx_eq]; dsimp [b_e]; gcongr; exact_mod_cast hgt
          linarith [hx.2]
    have hcoeff_ref :
        (∑ r : Fin (n + 1), q_e ((r.val : ℝ) / (n : ℝ)) * A r m') =
          - (∑ r : Fin (n + 1), q_e ((r.val : ℝ) / (n : ℝ)) * A r m) := by
      let S : Finset (Fin (n + 1)) :=
        Finset.univ.filter fun r : Fin (n + 1) ↦ r.val ≤ 2 * e.val + 1 ∧ 2 * e.val + 1 - r.val ≤ n
      have hzero_out : ∀ (k : Fin (n + p)), e.val ≤ k.val → k.val ≤ e.val + p →
          ∀ r : Fin (n + 1), r ∉ S → A r k = 0 := by
        intro k hk_lo hk_hi r hr
        rw [Finset.mem_filter] at hr
        exact hA_zero he_lo he_hi hk_lo hk_hi fun h ↦ hr ⟨Finset.mem_univ r, h⟩
      rw [← Finset.sum_subset (Finset.filter_subset _ Finset.univ) (fun r _ hr ↦ by
            rw [hzero_out m' (by omega) (by omega) r hr, mul_zero]),
          ← Finset.sum_subset (Finset.filter_subset _ Finset.univ) (fun r _ hr ↦ by
            rw [hzero_out m hm_lo hm_hi r hr, mul_zero]),
          ← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun r hr ↦ ⟨2 * e.val + 1 - r.val, by
            have := (Finset.mem_filter.mp hr).2; omega⟩)
        (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have := (Finset.mem_filter.mp hr).2; have := r.isLt; dsimp only; omega⟩)
        (fun r₁ hr₁ r₂ hr₂ h ↦ Fin.ext (by
            have h1 := (Finset.mem_filter.mp hr₁).2
            have h2 := (Finset.mem_filter.mp hr₂).2
            have hv := congrArg Fin.val h; dsimp at hv; omega))
        (fun r hr ↦ ⟨⟨2 * e.val + 1 - r.val, by
            have := (Finset.mem_filter.mp hr).2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have := (Finset.mem_filter.mp hr).2; have := r.isLt; dsimp only; omega⟩,
          Fin.ext (by have := (Finset.mem_filter.mp hr).2; dsimp; omega)⟩)
        (fun r hr ↦ by
          have hrS := (Finset.mem_filter.mp hr).2
          let r' : Fin (n + 1) := ⟨2 * e.val + 1 - r.val, by omega⟩
          have hrr : r'.val + r.val = 2 * e.val + 1 := by dsimp [r']; omega
          have hA := hA_refl he_lo he_hi hm_lo hm_hi hmm hrr
          have hbp : (r.val : ℝ) / (n : ℝ) = 2 * x_e - (r'.val : ℝ) / (n : ℝ) := by
            rw [h2xe]
            have hcast : (r'.val : ℝ) + (r.val : ℝ) = ((2 * e.val + 1 : ℕ) : ℝ) := by
              exact_mod_cast hrr
            field_simp [hneR]; linarith
          change q_e ((r.val : ℝ) / (n : ℝ)) * A r m' =
            -(q_e ((r'.val : ℝ) / (n : ℝ)) * A r' m)
          rw [hbp, hq_odd, hA]; ring)
    change (∑ r : Fin (n + 1), q_e ((r.val : ℝ) / (n : ℝ)) * A r m') *
        BSpline.basis Ξ₀.expandedKnot p m'.val (2 * x_e - x) =
      -((∑ r : Fin (n + 1), q_e ((r.val : ℝ) / (n : ℝ)) * A r m) *
        BSpline.basis Ξ₀.expandedKnot p m.val x)
    rw [hcoeff_ref, hbasis_ref]; ring
  have hint_qi : ∫ x in a_e..b_e, unitClampedQI Ξ₀ A q_e x = 0 := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (unitClampedQI Ξ₀ A q_e) (2 * x_e) (a := a_e) (b := b_e)
    rw [show 2 * x_e - b_e = a_e by dsimp [x_e]; ring,
      show 2 * x_e - a_e = b_e by dsimp [x_e]; ring] at hcomp
    set J := ∫ x in a_e..b_e, unitClampedQI Ξ₀ A q_e x
    have hcongr : ∫ x in a_e..b_e, unitClampedQI Ξ₀ A q_e (2 * x_e - x) =
        ∫ x in a_e..b_e, (- unitClampedQI Ξ₀ A q_e x) := by
      simp only [intervalIntegral.integral_of_le hab_e,
        MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc.symm]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hqi_odd
    have hrev : J = -J := by
      calc J = ∫ x in a_e..b_e, unitClampedQI Ξ₀ A q_e (2 * x_e - x) := hcomp.symm
        _ = ∫ x in a_e..b_e, (- unitClampedQI Ξ₀ A q_e x) := hcongr
        _ = -J := intervalIntegral.integral_neg
    linarith
  have hint_q_int : IntervalIntegrable q_e volume a_e b_e :=
    (by dsimp [q_e]; fun_prop : Continuous q_e).intervalIntegrable _ _
  have hint_qi_int : IntervalIntegrable (unitClampedQI Ξ₀ A q_e) volume a_e b_e := by
    have hsub : Set.uIcc a_e b_e ⊆ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le hab_e, Set.uIcc_of_le zero_le_one]
      refine Set.Icc_subset_Icc (div_nonneg (Nat.cast_nonneg _) hn_pos.le) ?_
      dsimp only [b_e]; rw [div_le_one hn_pos]; exact_mod_cast e.isLt
    exact (intervalIntegrable_unitClampedQI hΞ₀ hdeg hnum hlast A q_e).mono_set hsub
  rw [intervalIntegral.integral_sub hint_q_int hint_qi_int, hint_q, hint_qi, sub_self]

/-- Abstract mesh-independent $O(n^{-(p+2)})$ superconvergent quadrature error bound on `[0, 1]`
for an even-degree clamped B-spline quasi-interpolation matrix with uniform column-sum bound,
uniform bandwidth, degree-`p` reproduction, degree-`(p+1)` quadrature exactness, and interior
reflection symmetry. -/
lemma abs_integral_sub_unitClampedQI_le_of_even {n p : ℕ} (hp : Even p)
    (hn : 1 ≤ n) {Ξ₀ : BSpline.KnotVector}
    (hΞ₀ : Ξ₀.IsClampedGrid) (hdeg : Ξ₀.degree = p) (hnum : Ξ₀.numBasis = n + p)
    (hfirst : Ξ₀.firstKnot = 0) (hlast : Ξ₀.lastKnot = 1)
    (hk : ∀ j, Ξ₀.expandedKnot j = ((min n (j - p) : ℕ) : ℝ) / (n : ℝ))
    {A : Matrix (Fin (n + 1)) (Fin (n + p)) ℝ}
    (hA_col : ∀ m : Fin (n + p),
      ∑ r : Fin (n + 1), |A r m| ≤ ((p + 1 : ℕ) : ℝ) * ((3 * p + 2 : ℕ) : ℝ) ^ p)
    (hA_band : ∀ r : Fin (n + 1), ∀ m : Fin (n + p),
      A r m ≠ 0 → |(r.val : ℤ) - (m.val : ℤ)| ≤ 2 * (p : ℤ) + 2)
    (hA_repro : ∀ {P : ℝ[X]}, P.natDegree ≤ p → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      unitClampedQI Ξ₀ A (fun t ↦ P.eval t) x = P.eval x)
    (hA_exact : ∀ {P : ℝ[X]}, P.natDegree ≤ p + 1 →
      (∫ x in (0 : ℝ)..1, unitClampedQI Ξ₀ A (fun t ↦ P.eval t) x) =
        ∫ x in (0 : ℝ)..1, P.eval x)
    (hA_refl : ∀ {e : Fin n}, 2 * p ≤ e.val → e.val + 2 * p < n →
      ∀ {m m' : Fin (n + p)}, e.val ≤ m.val → m.val ≤ e.val + p → m.val + m'.val = 2 * e.val + p →
      ∀ {r r' : Fin (n + 1)}, r.val + r'.val = 2 * e.val + 1 → A r' m' = A r m)
    (hA_zero : ∀ {e : Fin n}, 2 * p ≤ e.val → e.val + 2 * p < n →
      ∀ {k : Fin (n + p)}, e.val ≤ k.val → k.val ≤ e.val + p →
      ∀ {r : Fin (n + 1)}, ¬ (r.val ≤ 2 * e.val + 1 ∧ 2 * e.val + 1 - r.val ≤ n) → A r k = 0)
    {B : ℝ} {g : ℝ → ℝ} (hg : ContDiffOn ℝ (p + 2) g (Set.Icc 0 1))
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedDerivWithin (p + 2) g (Set.Icc 0 1) t‖ ≤ B) :
    |(∫ x in (0 : ℝ)..1, g x) - (∫ x in (0 : ℝ)..1, unitClampedQI Ξ₀ A g x)| ≤
      ((1 + ((p + 1 : ℕ) : ℝ) * ((3 * p + 2 : ℕ) : ℝ) ^ p) *
        ((3 * p + 4 : ℕ) : ℝ) ^ (p + 1) *
        (((3 * p + 4 : ℕ) : ℝ) + ((4 * p * (p + 2) : ℕ) : ℝ)) / ((p + 2).factorial : ℝ)) *
      (1 / (n : ℝ)) ^ (p + 2) * B := by
  have hne : n ≠ 0 := by omega
  have hneR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Set.left_mem_Icc.mpr zero_le_one))
  let c₀ : ℝ := iteratedDerivWithin (p + 1) g (Set.Icc 0 1) 0
  let P₀ : ℝ[X] := C (c₀ / ((p + 1).factorial : ℝ)) * X ^ (p + 1)
  have hP₀_deg : P₀.natDegree ≤ p + 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  let f : ℝ → ℝ := fun t ↦ g t - P₀.eval t
  have hP₀_eval : ∀ t : ℝ, P₀.eval t = (c₀ / ((p + 1).factorial : ℝ)) * t ^ (p + 1) := fun t ↦ by
    simp [P₀]
  have hf_cont : ContDiffOn ℝ (p + 2) f (Set.Icc 0 1) := by
    have hP_cont : ContDiff ℝ (p + 2) (fun t : ℝ ↦ P₀.eval t) := by
      simp_rw [hP₀_eval]; fun_prop
    exact hg.sub hP_cont.contDiffOn
  have hP₀_deriv : ∀ (k : ℕ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      iteratedDerivWithin k (fun s : ℝ ↦ P₀.eval s) (Set.Icc 0 1) t =
        (c₀ / ((p + 1).factorial : ℝ)) * (((p + 1).descFactorial k : ℝ) * t ^ (p + 1 - k)) := by
    intro k t ht
    simp_rw [hP₀_eval]
    rw [iteratedDerivWithin_const_mul_field (c₀ / ((p + 1).factorial : ℝ))
        (fun s : ℝ ↦ s ^ (p + 1)),
      iteratedDerivWithin_pow ht (uniqueDiffOn_Icc zero_lt_one) (p + 1) k]
  have hf_deriv2 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin (p + 2) f (Set.Icc 0 1) t =
        iteratedDerivWithin (p + 2) g (Set.Icc 0 1) t := fun t ht ↦ by
    have hP_cont : ContDiff ℝ (p + 2) (fun s : ℝ ↦ P₀.eval s) := by
      simp_rw [hP₀_eval]; fun_prop
    have hsub := iteratedDerivWithin_sub ht (uniqueDiffOn_Icc zero_lt_one) (hg t ht)
      (hP_cont.contDiffOn t ht)
    change iteratedDerivWithin (p + 2) (g - fun s ↦ P₀.eval s) (Set.Icc 0 1) t = _
    rw [hsub, hP₀_deriv (p + 2) t ht, Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_self _)]
    simp
  have hf_B : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedDerivWithin (p + 2) f (Set.Icc 0 1) t‖ ≤ B :=
    fun t ht ↦ by rw [hf_deriv2 t ht]; exact hB t ht
  have hf_deriv1_zero : iteratedDerivWithin (p + 1) f (Set.Icc 0 1) 0 = 0 := by
    have hP_cont : ContDiff ℝ (p + 1) (fun s : ℝ ↦ P₀.eval s) := by
      simp_rw [hP₀_eval]; fun_prop
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
    have hsub := iteratedDerivWithin_sub h0 (uniqueDiffOn_Icc zero_lt_one)
      (hg.of_succ 0 h0) (hP_cont.contDiffOn 0 h0)
    change iteratedDerivWithin (p + 1) (g - fun s ↦ P₀.eval s) (Set.Icc 0 1) 0 = 0
    rw [hsub, hP₀_deriv (p + 1) 0 h0, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
    exact sub_self c₀
  have hf_deriv1_le : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin (p + 1) f (Set.Icc 0 1) t| ≤ B := fun t ht ↦ by
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := iteratedDerivWithin (p + 1) f (Set.Icc 0 1))
      (f' := iteratedDerivWithin (p + 2) f (Set.Icc 0 1))
      (s := Set.Icc 0 1) (C := B)
      (fun y hy ↦ by
        have hsucc : iteratedDerivWithin (p + 2) f (Set.Icc 0 1) y =
            derivWithin (iteratedDerivWithin (p + 1) f (Set.Icc 0 1)) (Set.Icc 0 1) y :=
          congrFun (iteratedDerivWithin_succ (n := p + 1) (f := f) (s := Set.Icc 0 1)) y
        rw [hsucc]
        exact (hf_cont.differentiableOn_iteratedDerivWithin (m := p + 1) (by norm_cast; omega)
          (uniqueDiffOn_Icc zero_lt_one) y hy).hasDerivWithinAt)
      hf_B (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) ht
    rw [hf_deriv1_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ht.1] at hmv
    exact hmv.trans (by nlinarith [ht.2])
  have hqi_sub : ∀ u₁ u₂ : ℝ → ℝ, ∀ x : ℝ,
      unitClampedQI Ξ₀ A (fun t ↦ u₁ t - u₂ t) x =
        unitClampedQI Ξ₀ A u₁ x - unitClampedQI Ξ₀ A u₂ x := fun u₁ u₂ x ↦ by
    simp only [unitClampedQI, sub_mul, Finset.sum_sub_distrib]
  have hqi_add : ∀ u₁ u₂ : ℝ → ℝ, ∀ x : ℝ,
      unitClampedQI Ξ₀ A (fun t ↦ u₁ t + u₂ t) x =
        unitClampedQI Ξ₀ A u₁ x + unitClampedQI Ξ₀ A u₂ x := fun u₁ u₂ x ↦ by
    simp only [unitClampedQI, add_mul, Finset.sum_add_distrib]
  have hqi_const_mul : ∀ (c : ℝ) (u : ℝ → ℝ) (x : ℝ),
      unitClampedQI Ξ₀ A (fun t ↦ c * u t) x = c * unitClampedQI Ξ₀ A u x := fun c u x ↦ by
    simp only [unitClampedQI]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← mul_assoc, Finset.mul_sum]
    exact congrArg (· * _) (Finset.sum_congr rfl fun r _ ↦ by ring)
  have herr_eq : (∫ x in (0 : ℝ)..1, g x) - (∫ x in (0 : ℝ)..1, unitClampedQI Ξ₀ A g x) =
      ∫ x in (0 : ℝ)..1, (f x - unitClampedQI Ξ₀ A f x) := by
    have hP_cont : Continuous fun t : ℝ ↦ P₀.eval t := by simp_rw [hP₀_eval]; fun_prop
    have hint_g : IntervalIntegrable g volume 0 1 :=
      hg.continuousOn.intervalIntegrable_of_Icc zero_le_one
    have hint_P : IntervalIntegrable (fun t : ℝ ↦ P₀.eval t) volume 0 1 :=
      hP_cont.intervalIntegrable _ _
    have hint_f : IntervalIntegrable f volume 0 1 := hint_g.sub hint_P
    have hint_qi_g := intervalIntegrable_unitClampedQI hΞ₀ hdeg hnum hlast A g
    have hint_qi_P :=
      intervalIntegrable_unitClampedQI hΞ₀ hdeg hnum hlast A (fun t ↦ P₀.eval t)
    have hint_qi_f := intervalIntegrable_unitClampedQI hΞ₀ hdeg hnum hlast A f
    have hquad_sub : (∫ x in (0 : ℝ)..1, unitClampedQI Ξ₀ A f x) =
        (∫ x in (0 : ℝ)..1, unitClampedQI Ξ₀ A g x) -
          (∫ x in (0 : ℝ)..1, unitClampedQI Ξ₀ A (fun t ↦ P₀.eval t) x) := by
      have hfn : unitClampedQI Ξ₀ A f =
          fun x ↦ unitClampedQI Ξ₀ A g x - unitClampedQI Ξ₀ A (fun t ↦ P₀.eval t) x := by
        ext x; exact hqi_sub g (fun t ↦ P₀.eval t) x
      rw [hfn, intervalIntegral.integral_sub hint_qi_g hint_qi_P]
    rw [intervalIntegral.integral_sub hint_f hint_qi_f, hquad_sub, hA_exact hP₀_deg]
    dsimp only [f]
    rw [intervalIntegral.integral_sub hint_g hint_P]; ring
  rw [herr_eq]
  have hint_err : IntervalIntegrable (fun x ↦ f x - unitClampedQI Ξ₀ A f x) volume 0 1 :=
    (hf_cont.continuousOn.intervalIntegrable_of_Icc zero_le_one).sub
      (intervalIntegrable_unitClampedQI hΞ₀ hdeg hnum hlast A f)
  have hsplit_int : ∫ x in (0 : ℝ)..1, (f x - unitClampedQI Ξ₀ A f x) =
      ∑ e : Fin n, ∫ x in ((e.val : ℝ) / (n : ℝ))..(((e.val + 1 : ℕ) : ℝ) / (n : ℝ)),
        (f x - unitClampedQI Ξ₀ A f x) := by
    let pts : ℕ → ℝ := fun k ↦ (k : ℝ) / (n : ℝ)
    have hpts0 : pts 0 = 0 := by simp [pts]
    have hptsn : pts n = 1 := by simp [pts, div_self hneR]
    have hsum := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun x ↦ f x - unitClampedQI Ξ₀ A f x) (a := pts) (n := n) fun k hk ↦ by
      refine hint_err.mono_set ?_
      have hle : pts k ≤ pts (k + 1) := by dsimp [pts]; gcongr; exact_mod_cast Nat.le_succ k
      rw [Set.uIcc_of_le hle, Set.uIcc_of_le zero_le_one]
      refine Set.Icc_subset_Icc (div_nonneg (Nat.cast_nonneg _) hn_pos.le) ?_
      dsimp only [pts]; rw [div_le_one hn_pos]; exact_mod_cast hk
    rw [hpts0, hptsn] at hsum
    rw [← hsum, ← Fin.sum_univ_eq_sum_range
      (fun k ↦ ∫ x in pts k..pts (k + 1), (f x - unitClampedQI Ξ₀ A f x))]
  rw [hsplit_int]
  let Λ : ℝ := 1 + ((p + 1 : ℕ) : ℝ) * ((3 * p + 2 : ℕ) : ℝ) ^ p
  let C_rem : ℝ := Λ * ((3 * p + 4 : ℕ) : ℝ) ^ (p + 2) / ((p + 2).factorial : ℝ)
  let C_bdy : ℝ := Λ * ((3 * p + 4 : ℕ) : ℝ) ^ (p + 1) / ((p + 1).factorial : ℝ)
  have hC_bdy_nonneg : 0 ≤ C_bdy := by dsimp [C_bdy, Λ]; positivity
  have hk_mono : Monotone Ξ₀.expandedKnot := Ξ₀.expandedKnot_monotone hΞ₀.isAdmissible
  have hsum_basis : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ∑ m : Fin (n + p), BSpline.clampedBasisFun Ξ₀ m.val x = 1 := fun x hx ↦ by
    simp_rw [BSpline.clampedBasisFun_apply, hnum, hdeg]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ BSpline.clampedBasis Ξ₀.expandedKnot p (n + p - 1) i x)
      (n + p), show n + p = (n + p - 1) + 1 by omega]
    have hk0 : Ξ₀.expandedKnot p = 0 := by
      rw [hΞ₀.expandedKnot_eq_firstKnot_of_le (by rw [hdeg]), hfirst]
    have hk1 : Ξ₀.expandedKnot ((n + p - 1) + 1) = 1 := by
      rw [hΞ₀.expandedKnot_eq_lastKnot_of_ge (by rw [hnum]; omega), hlast]
    exact BSpline.sum_clampedBasis_eq_one hk_mono (by omega) (by rw [hk0, hk1]; exact zero_lt_one)
      (by rwa [hk0, hk1])
  have hlocal_op : ∀ {e : Fin n} {u : ℝ → ℝ} {M : ℝ}, 0 ≤ M →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        |t - (((e.val : ℝ) / (n : ℝ) + ((e.val + 1 : ℕ) : ℝ) / (n : ℝ)) / 2)| ≤
          ((3 * p + 4 : ℕ) : ℝ) / (n : ℝ) → |u t| ≤ M) →
      ∀ x ∈ Set.Icc ((e.val : ℝ) / (n : ℝ)) (((e.val + 1 : ℕ) : ℝ) / (n : ℝ)),
        |u x - unitClampedQI Ξ₀ A u x| ≤ Λ * M := by
    intro e u M hM hu x hx
    let a_e : ℝ := (e.val : ℝ) / (n : ℝ)
    let b_e : ℝ := ((e.val + 1 : ℕ) : ℝ) / (n : ℝ)
    let x_e : ℝ := (a_e + b_e) / 2
    have hx_01 : x ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hn_pos.le) hx.1,
        hx.2.trans ((div_le_one hn_pos).mpr (by exact_mod_cast e.isLt))⟩
    have hx_xe : |x - x_e| ≤ 1 / (n : ℝ) := by
      rw [abs_le]; dsimp only [x_e, a_e, b_e]
      have hba : b_e - a_e = 1 / (n : ℝ) := by
        dsimp only [a_e, b_e]; push_cast; ring
      constructor <;> linarith [hx.1, hx.2, hba]
    have hux : |u x| ≤ M := hu x hx_01 (hx_xe.trans (by
      gcongr; exact_mod_cast (by omega : 1 ≤ 3 * p + 4)))
    have hqi : |unitClampedQI Ξ₀ A u x| ≤
        (((p + 1 : ℕ) : ℝ) * ((3 * p + 2 : ℕ) : ℝ) ^ p) * M := by
      unfold unitClampedQI
      calc |∑ m : Fin (n + p), (∑ r : Fin (n + 1), u ((r.val : ℝ) / (n : ℝ)) * A r m) *
              BSpline.clampedBasisFun Ξ₀ m.val x|
          ≤ ∑ m : Fin (n + p), |(∑ r : Fin (n + 1), u ((r.val : ℝ) / (n : ℝ)) * A r m) *
              BSpline.clampedBasisFun Ξ₀ m.val x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m : Fin (n + p),
              ((((p + 1 : ℕ) : ℝ) * ((3 * p + 2 : ℕ) : ℝ) ^ p) * M) *
                BSpline.clampedBasisFun Ξ₀ m.val x := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            have hb_nonneg : 0 ≤ BSpline.clampedBasisFun Ξ₀ m.val x :=
              BSpline.clampedBasis_nonneg hk_mono _ _ _ _
            rw [abs_mul, abs_of_nonneg hb_nonneg]
            by_cases hb0 : BSpline.clampedBasisFun Ξ₀ m.val x = 0
            · rw [hb0, mul_zero, mul_zero]
            · refine mul_le_mul_of_nonneg_right ?_ hb_nonneg
              calc |∑ r : Fin (n + 1), u ((r.val : ℝ) / (n : ℝ)) * A r m|
                  ≤ ∑ r : Fin (n + 1), |u ((r.val : ℝ) / (n : ℝ)) * A r m| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ r : Fin (n + 1), M * |A r m| := by
                    refine Finset.sum_le_sum fun r _ ↦ ?_
                    rw [abs_mul]
                    by_cases hA0 : A r m = 0
                    · simp [hA0]
                    · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                      have hr01 : ((r.val : ℝ) / (n : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
                        ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le,
                          (div_le_one hn_pos).mpr (by exact_mod_cast Nat.lt_succ_iff.mp r.isLt)⟩
                      refine hu _ hr01 ?_
                      have htr_x := abs_uniformNode_sub_le_of_clampedBasis_ne_zero hn zero_lt_one
                        hΞ₀ hdeg hnum hfirst hlast
                        (fun j ↦ by simp [hk j]) hx_01 hb0 (hA_band r m hA0)
                      simp only [zero_add, sub_zero, mul_one] at htr_x
                      calc |(r.val : ℝ) / (n : ℝ) - x_e|
                          ≤ |(r.val : ℝ) / (n : ℝ) - x| + |x - x_e| :=
                            abs_sub_le _ x _
                        _ ≤ ((3 * p + 3 : ℕ) : ℝ) * (1 / (n : ℝ)) + 1 / (n : ℝ) :=
                            add_le_add htr_x hx_xe
                        _ = ((3 * p + 4 : ℕ) : ℝ) / (n : ℝ) := by push_cast; ring
                _ = (∑ r : Fin (n + 1), |A r m|) * M := by
                    rw [← Finset.mul_sum, mul_comm]
                _ ≤ (((p + 1 : ℕ) : ℝ) * ((3 * p + 2 : ℕ) : ℝ) ^ p) * M :=
                    mul_le_mul_of_nonneg_right (hA_col m) hM
        _ = (((p + 1 : ℕ) : ℝ) * ((3 * p + 2 : ℕ) : ℝ) ^ p) * M := by
            rw [← Finset.mul_sum, hsum_basis x hx_01, mul_one]
    calc |u x - unitClampedQI Ξ₀ A u x|
        ≤ |u x| + |unitClampedQI Ξ₀ A u x| := abs_sub _ _
      _ ≤ M + (((p + 1 : ℕ) : ℝ) * ((3 * p + 2 : ℕ) : ℝ) ^ p) * M := add_le_add hux hqi
      _ = Λ * M := by dsimp [Λ]; ring
  have hinterv : ∀ e : Fin n,
      |∫ x in ((e.val : ℝ) / (n : ℝ))..(((e.val + 1 : ℕ) : ℝ) / (n : ℝ)),
          (f x - unitClampedQI Ξ₀ A f x)| ≤
        (1 / (n : ℝ)) * C_rem * (1 / (n : ℝ)) ^ (p + 2) * B +
          if 2 * p ≤ e.val ∧ e.val + 2 * p < n then 0
          else C_bdy * (1 / (n : ℝ)) ^ (p + 2) * B := by
    intro e
    let a_e : ℝ := (e.val : ℝ) / (n : ℝ)
    let b_e : ℝ := ((e.val + 1 : ℕ) : ℝ) / (n : ℝ)
    let x_e : ℝ := (a_e + b_e) / 2
    have hab_e : a_e ≤ b_e := by dsimp only [a_e, b_e]; gcongr; exact_mod_cast Nat.le_succ e.val
    have hba_e : b_e - a_e = 1 / (n : ℝ) := by dsimp only [a_e, b_e]; push_cast; ring
    have hsub_e : Set.Icc a_e b_e ⊆ Set.Icc (0 : ℝ) 1 :=
      Set.Icc_subset_Icc (div_nonneg (Nat.cast_nonneg _) hn_pos.le)
        ((div_le_one hn_pos).mpr (by exact_mod_cast e.isLt))
    have hxe_01 : x_e ∈ Set.Icc (0 : ℝ) 1 :=
      hsub_e ⟨by dsimp [x_e]; linarith, by dsimp [x_e]; linarith⟩
    let T_p : ℝ[X] := ∑ k ∈ Finset.range (p + 1),
      C ((k.factorial : ℝ)⁻¹ * iteratedDerivWithin k f (Set.Icc 0 1) x_e) * (X - C x_e) ^ k
    have hT_deg : T_p.natDegree ≤ p := (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le
      fun k hk ↦ (Polynomial.natDegree_C_mul_le _ _).trans (by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    let d_e : ℝ := iteratedDerivWithin (p + 1) f (Set.Icc 0 1) x_e / ((p + 1).factorial : ℝ)
    let q_e : ℝ → ℝ := fun t ↦ (t - x_e) ^ (p + 1)
    let R_e : ℝ → ℝ := fun t ↦ f t - T_p.eval t - d_e * q_e t
    have hR_taylor : ∀ t : ℝ, R_e t = f t - taylorWithinEval f (p + 1) (Set.Icc 0 1) x_e t := by
      intro t
      dsimp only [R_e, T_p, d_e, q_e]
      rw [taylor_within_apply, eval_finsetSum, Finset.sum_range_succ (n := p + 1)]
      have hsum_eq : ∑ k ∈ Finset.range (p + 1),
            (C ((k.factorial : ℝ)⁻¹ * iteratedDerivWithin k f (Set.Icc 0 1) x_e) *
              (X - C x_e) ^ k).eval t =
          ∑ k ∈ Finset.range (p + 1),
            (((k.factorial : ℝ)⁻¹ * (t - x_e) ^ k) •
              iteratedDerivWithin k f (Set.Icc 0 1) x_e) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, smul_eq_mul]; ring
      rw [hsum_eq, smul_eq_mul]; ring
    have hpt_decomp : ∀ x ∈ Set.Icc a_e b_e,
        f x - unitClampedQI Ξ₀ A f x =
          d_e * (q_e x - unitClampedQI Ξ₀ A q_e x) +
            (R_e x - unitClampedQI Ξ₀ A R_e x) := fun x hx ↦ by
      have hf_eq : f = fun t ↦ T_p.eval t + (d_e * q_e t + R_e t) := by ext t; dsimp [R_e]; ring
      have hS_f : unitClampedQI Ξ₀ A f x =
          T_p.eval x + (d_e * unitClampedQI Ξ₀ A q_e x + unitClampedQI Ξ₀ A R_e x) := by
        conv_lhs => rw [hf_eq]
        rw [hqi_add, hqi_add, hqi_const_mul, hA_repro hT_deg x (hsub_e hx)]
      rw [hS_f]; dsimp [R_e]; ring
    have hcont_q : Continuous q_e := by dsimp [q_e]; fun_prop
    have hcont_T : Continuous fun t : ℝ ↦ T_p.eval t :=
      Polynomial.induction_on' T_p (fun p₁ p₂ hp₁ hp₂ ↦ by simp only [eval_add]; fun_prop)
        fun k a ↦ by simp only [eval_monomial]; fun_prop
    have hsub_uIcc : Set.uIcc a_e b_e ⊆ Set.uIcc (0 : ℝ) 1 := by
      rwa [Set.uIcc_of_le hab_e, Set.uIcc_of_le zero_le_one]
    have hint_q_e : IntervalIntegrable (fun x ↦ q_e x - unitClampedQI Ξ₀ A q_e x)
        volume a_e b_e :=
      (hcont_q.intervalIntegrable _ _).sub
        ((intervalIntegrable_unitClampedQI hΞ₀ hdeg hnum hlast A q_e).mono_set hsub_uIcc)
    have hint_R_e : IntervalIntegrable (fun x ↦ R_e x - unitClampedQI Ξ₀ A R_e x)
        volume a_e b_e := by
      have hR_cont : ContinuousOn R_e (Set.Icc a_e b_e) :=
        ((hf_cont.continuousOn.mono hsub_e).sub hcont_T.continuousOn).sub
          (hcont_q.const_mul d_e).continuousOn
      exact (hR_cont.intervalIntegrable_of_Icc hab_e).sub
        ((intervalIntegrable_unitClampedQI hΞ₀ hdeg hnum hlast A R_e).mono_set hsub_uIcc)
    have hint_split : ∫ x in a_e..b_e, (f x - unitClampedQI Ξ₀ A f x) =
        d_e * (∫ x in a_e..b_e, (q_e x - unitClampedQI Ξ₀ A q_e x)) +
          ∫ x in a_e..b_e, (R_e x - unitClampedQI Ξ₀ A R_e x) := by
      have hcg : ∫ x in a_e..b_e, (f x - unitClampedQI Ξ₀ A f x) =
          ∫ x in a_e..b_e,
            (d_e * (q_e x - unitClampedQI Ξ₀ A q_e x) + (R_e x - unitClampedQI Ξ₀ A R_e x)) :=
        intervalIntegral.integral_congr fun x hx ↦
          hpt_decomp x (by rwa [Set.uIcc_of_le hab_e] at hx)
      rw [hcg, intervalIntegral.integral_add (hint_q_e.const_mul d_e) hint_R_e,
        intervalIntegral.integral_const_mul]
    have hrem_int : |∫ x in a_e..b_e, (R_e x - unitClampedQI Ξ₀ A R_e x)| ≤
        (1 / (n : ℝ)) * C_rem * (1 / (n : ℝ)) ^ (p + 2) * B := by
      set M_R : ℝ := B * (((3 * p + 4 : ℕ) : ℝ) / (n : ℝ)) ^ (p + 2) / ((p + 2).factorial : ℝ)
      have hM_R_nonneg : 0 ≤ M_R := by dsimp [M_R]; positivity
      have hpt_R : ∀ x ∈ Set.uIoc a_e b_e,
          ‖R_e x - unitClampedQI Ξ₀ A R_e x‖ ≤ Λ * M_R := fun x hx ↦ by
        rw [Set.uIoc_of_le hab_e] at hx; rw [Real.norm_eq_abs]
        refine hlocal_op hM_R_nonneg (fun t ht hdist ↦ ?_) x (Set.Ioc_subset_Icc_self hx)
        rw [hR_taylor]
        refine (abs_sub_taylorWithinEval_le zero_lt_one hf_cont hf_B hxe_01 ht).trans ?_
        dsimp [M_R]; gcongr
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt_R).trans_eq ?_
      rw [hba_e, abs_of_pos (div_pos one_pos hn_pos)]
      dsimp only [C_rem, M_R]
      rw [div_pow, show (1 / (n : ℝ)) ^ (p + 2) = 1 / (n : ℝ) ^ (p + 2) by rw [div_pow, one_pow]]
      ring
    have hq_int : |d_e * (∫ x in a_e..b_e, (q_e x - unitClampedQI Ξ₀ A q_e x))| ≤
        if 2 * p ≤ e.val ∧ e.val + 2 * p < n then 0
        else C_bdy * (1 / (n : ℝ)) ^ (p + 2) * B := by
      split_ifs with hint
      · have h0 := integral_sub_unitClampedQI_interior_odd_pow_eq_zero hp hn hΞ₀ hdeg hnum
          hlast hk hA_refl hA_zero hint.1 hint.2
        dsimp only at h0
        rw [h0, mul_zero, abs_zero]
      · set M_q : ℝ := (((3 * p + 4 : ℕ) : ℝ) / (n : ℝ)) ^ (p + 1)
        have hM_q_nonneg : 0 ≤ M_q := by dsimp [M_q]; positivity
        have hpt_q : ∀ x ∈ Set.uIoc a_e b_e,
            ‖q_e x - unitClampedQI Ξ₀ A q_e x‖ ≤ Λ * M_q := fun x hx ↦ by
          rw [Set.uIoc_of_le hab_e] at hx; rw [Real.norm_eq_abs]
          refine hlocal_op hM_q_nonneg (fun t _ hdist ↦ ?_) x (Set.Ioc_subset_Icc_self hx)
          dsimp only [q_e, M_q]; rw [abs_pow]; gcongr
        have hint_q_le : |∫ x in a_e..b_e, (q_e x - unitClampedQI Ξ₀ A q_e x)| ≤
            Λ * M_q * (1 / (n : ℝ)) := by
          rw [← Real.norm_eq_abs]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt_q).trans_eq ?_
          rw [hba_e, abs_of_pos (div_pos one_pos hn_pos)]
        have hd_le : |d_e| ≤ B / ((p + 1).factorial : ℝ) := by
          dsimp only [d_e]
          rw [abs_div, Nat.abs_cast]
          gcongr; exact hf_deriv1_le x_e hxe_01
        rw [abs_mul]
        calc |d_e| * |∫ x in a_e..b_e, (q_e x - unitClampedQI Ξ₀ A q_e x)|
            ≤ (B / ((p + 1).factorial : ℝ)) * (Λ * M_q * (1 / (n : ℝ))) :=
              mul_le_mul hd_le hint_q_le (abs_nonneg _) (by positivity)
          _ = C_bdy * (1 / (n : ℝ)) ^ (p + 2) * B := by
              dsimp only [C_bdy, M_q]
              rw [div_pow, show (1 / (n : ℝ)) ^ (p + 2) = 1 / (n : ℝ) ^ (p + 2) by
                rw [div_pow, one_pow], pow_succ]
              ring
    rw [hint_split]
    calc |d_e * (∫ x in a_e..b_e, (q_e x - unitClampedQI Ξ₀ A q_e x)) +
            ∫ x in a_e..b_e, (R_e x - unitClampedQI Ξ₀ A R_e x)|
        ≤ |d_e * (∫ x in a_e..b_e, (q_e x - unitClampedQI Ξ₀ A q_e x))| +
            |∫ x in a_e..b_e, (R_e x - unitClampedQI Ξ₀ A R_e x)| := abs_add_le _ _
      _ ≤ (if 2 * p ≤ e.val ∧ e.val + 2 * p < n then 0
            else C_bdy * (1 / (n : ℝ)) ^ (p + 2) * B) +
            (1 / (n : ℝ)) * C_rem * (1 / (n : ℝ)) ^ (p + 2) * B :=
          add_le_add hq_int hrem_int
      _ = (1 / (n : ℝ)) * C_rem * (1 / (n : ℝ)) ^ (p + 2) * B +
            if 2 * p ≤ e.val ∧ e.val + 2 * p < n then 0
            else C_bdy * (1 / (n : ℝ)) ^ (p + 2) * B := add_comm _ _
  have hbdy_card :
      (Finset.univ.filter fun e : Fin n ↦ ¬ (2 * p ≤ e.val ∧ e.val + 2 * p < n)).card ≤
        4 * p := by
    let S₁ : Finset ℕ := Finset.range (2 * p)
    let S₂ : Finset ℕ := Finset.Ico (n - 2 * p) n
    have hsub : (Finset.univ.filter fun e : Fin n ↦ ¬ (2 * p ≤ e.val ∧ e.val + 2 * p < n)).image
        Fin.val ⊆ S₁ ∪ S₂ := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨e, he, rfl⟩
      have hnot := (Finset.mem_filter.mp he).2
      have hlt := e.isLt
      rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    calc (Finset.univ.filter fun e : Fin n ↦ ¬ (2 * p ≤ e.val ∧ e.val + 2 * p < n)).card
        = ((Finset.univ.filter fun e : Fin n ↦ ¬ (2 * p ≤ e.val ∧ e.val + 2 * p < n)).image
            Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
      _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
      _ ≤ 2 * p + 2 * p := by
          rw [Finset.card_range, Nat.card_Ico]; omega
      _ = 4 * p := by omega
  calc |∑ e : Fin n, ∫ x in ((e.val : ℝ) / (n : ℝ))..(((e.val + 1 : ℕ) : ℝ) / (n : ℝ)),
          (f x - unitClampedQI Ξ₀ A f x)|
      ≤ ∑ e : Fin n, |∫ x in ((e.val : ℝ) / (n : ℝ))..(((e.val + 1 : ℕ) : ℝ) / (n : ℝ)),
          (f x - unitClampedQI Ξ₀ A f x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e : Fin n, ((1 / (n : ℝ)) * C_rem * (1 / (n : ℝ)) ^ (p + 2) * B +
          if 2 * p ≤ e.val ∧ e.val + 2 * p < n then 0
          else C_bdy * (1 / (n : ℝ)) ^ (p + 2) * B) :=
        Finset.sum_le_sum fun e _ ↦ hinterv e
    _ = C_rem * (1 / (n : ℝ)) ^ (p + 2) * B +
          ((Finset.univ.filter fun e : Fin n ↦
            ¬ (2 * p ≤ e.val ∧ e.val + 2 * p < n)).card : ℝ) *
          (C_bdy * (1 / (n : ℝ)) ^ (p + 2) * B) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
          nsmul_eq_mul]
        congr 1; field_simp [hneR]
    _ ≤ C_rem * (1 / (n : ℝ)) ^ (p + 2) * B +
          ((4 * p : ℕ) : ℝ) * (C_bdy * (1 / (n : ℝ)) ^ (p + 2) * B) := by
        gcongr
    _ = ((1 + ((p + 1 : ℕ) : ℝ) * ((3 * p + 2 : ℕ) : ℝ) ^ p) *
          ((3 * p + 4 : ℕ) : ℝ) ^ (p + 1) *
          (((3 * p + 4 : ℕ) : ℝ) + ((4 * p * (p + 2) : ℕ) : ℝ)) / ((p + 2).factorial : ℝ)) *
        (1 / (n : ℝ)) ^ (p + 2) * B := by
        dsimp only [C_rem, C_bdy, Λ]
        rw [pow_succ ((3 * p + 4 : ℕ) : ℝ) (p + 1), Nat.factorial_succ (p + 1), Nat.cast_mul]
        have hp2_ne : ((p + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        have hp1f_ne : ((p + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hp2_ne, hp1f_ne]
        push_cast; ring

end Quadrature.SplineQuasiInterpHelpers
