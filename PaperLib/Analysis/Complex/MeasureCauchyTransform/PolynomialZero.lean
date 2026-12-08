/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.MeasureCauchyTransform.Basic
public import Mathlib.Analysis.Complex.Polynomial.GaussLucas

import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Zero-Counting Measures of Complex Polynomials and the Discrete Hopf Identity

This module develops the zero-counting measure `χ(P)` of a complex polynomial `P : ℂ[X]`, its
logarithmic derivative Cauchy-transform identity `C^{χ(P)}(z) = P'(z) / P(z)`, the normalized
iterated derivatives `Q_{n, k}` with their Gauss–Lucas convex-hull root enclosure, the normalized
empirical zero-counting measures `σ_{n, k} = n⁻¹ • χ(Q_{n, k})`, and the discrete Hopf difference
identity satisfied by their Cauchy transforms `v_{n, k}(z) = C^{σ_{n, k}}(z)` off the convex hull
of the roots of `P`.

## Main declarations

* `PaperLib.MeasureCauchyTransform.zeroCountingMeasure`: the zero-counting measure
  `(P.roots.map Measure.dirac).sum` of `P : ℂ[X]`, together with algebraic, total-mass, support,
  and real-root pushforward lemmas.
* `Polynomial.complexCauchyTransform_zeroCountingMeasure`: logarithmic derivative identity
  `MeasureTheory.complexCauchyTransform (zeroCountingMeasure P) z = P.derivative.eval z / P.eval z`
  for `P.eval z ≠ 0` (and `complexCauchyTransform_zeroCountingMeasure_of_notMem_rootSet` for
  `P ≠ 0` and `z ∉ P.rootSet ℂ`).
* `Polynomial.normalizedIteratedDeriv`: normalized `k`-th iterated derivative
  `((P.natDegree - k)! / P.natDegree!) • derivative^[k] P`, with degree, monicity, recurrence, and
  Gauss–Lucas root-enclosure properties.
* `Polynomial.empiricalIteratedDerivMeasure`: normalized zero-counting measure
  `(P.natDegree : ℝ≥0∞)⁻¹ • zeroCountingMeasure (P.normalizedIteratedDeriv k)`, with total mass,
  support enclosure, and Cauchy transform formulas.
* `Polynomial.complexCauchyTransform_empiricalIteratedDerivMeasure_succ_sub_of_eval_ne_zero`,
  `Polynomial.complexCauchyTransform_empiricalIteratedDerivMeasure_succ_sub`: the discrete Hopf
  identity `v_{n, k + 1}(z) - v_{n, k}(z) = n⁻¹ * (deriv v_{n, k}(z) / v_{n, k}(z))`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Polynomial Set
open scoped ENNReal NNReal Polynomial Topology

namespace PaperLib.MeasureCauchyTransform

/-! ### Zero-counting measure of a complex polynomial -/

/-- The zero-counting measure `χ(P) = ∑_{P(w) = 0} δ_w` of a complex polynomial `P : ℂ[X]`,
summing unit Dirac masses over `P.roots` with algebraic multiplicity. -/
def zeroCountingMeasure (P : ℂ[X]) : Measure ℂ :=
  (P.roots.map Measure.dirac).sum

/-- Definitional unfolding of `PaperLib.MeasureCauchyTransform.zeroCountingMeasure`. -/
theorem zeroCountingMeasure_def (P : ℂ[X]) :
    zeroCountingMeasure P = (P.roots.map Measure.dirac).sum :=
  rfl

/-- Scaling `P` by a nonzero scalar `c : ℂ` leaves `zeroCountingMeasure` unchanged. -/
@[simp, grind =]
theorem zeroCountingMeasure_smul {c : ℂ} (hc : c ≠ 0) (P : ℂ[X]) :
    zeroCountingMeasure (c • P) = zeroCountingMeasure P := by
  rw [zeroCountingMeasure_def, zeroCountingMeasure_def, roots_smul_of_ne_zero P hc]

/-- Bochner integration against `zeroCountingMeasure P` sums over `P.roots` with multiplicity. -/
theorem integral_zeroCountingMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (P : ℂ[X]) (f : ℂ → E) :
    ∫ z, f z ∂zeroCountingMeasure P = (P.roots.map f).sum := by
  rw [zeroCountingMeasure_def, Multiset.integral_sum_map_dirac]

end PaperLib.MeasureCauchyTransform

open PaperLib.MeasureCauchyTransform

namespace Polynomial

/-- The zero-counting measure of `0 : ℂ[X]` is `0`. -/
@[simp, grind =]
theorem zeroCountingMeasure_zero :
    zeroCountingMeasure (0 : ℂ[X]) = 0 := by
  simp [zeroCountingMeasure_def]

/-- The zero-counting measure of any constant polynomial `C a` is `0`. -/
@[simp, grind =]
theorem zeroCountingMeasure_C (a : ℂ) :
    zeroCountingMeasure (C a) = 0 := by
  simp [zeroCountingMeasure_def]

/-- The zero-counting measure of `1 : ℂ[X]` is `0`. -/
@[simp, grind =]
theorem zeroCountingMeasure_one :
    zeroCountingMeasure (1 : ℂ[X]) = 0 := by
  simpa using zeroCountingMeasure_C 1

/-- The zero-counting measure of `X : ℂ[X]` is `Measure.dirac 0`. -/
@[simp, grind =]
theorem zeroCountingMeasure_X :
    zeroCountingMeasure (X : ℂ[X]) = Measure.dirac 0 := by
  simp [zeroCountingMeasure_def]

/-- The zero-counting measure of `X - C a` is `Measure.dirac a`. -/
@[simp, grind =]
theorem zeroCountingMeasure_X_sub_C (a : ℂ) :
    zeroCountingMeasure (X - C a) = Measure.dirac a := by
  simp [zeroCountingMeasure_def]

/-- The zero-counting measure of `X + C a` is `Measure.dirac (-a)`. -/
@[simp, grind =]
theorem zeroCountingMeasure_X_add_C (a : ℂ) :
    zeroCountingMeasure (X + C a) = Measure.dirac (-a) := by
  rw [← sub_neg_eq_add, ← C_neg, zeroCountingMeasure_X_sub_C]

/-- Multiplicativity of `zeroCountingMeasure` into measure addition for nonzero polynomials. -/
theorem zeroCountingMeasure_mul {P Q : ℂ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    zeroCountingMeasure (P * Q) = zeroCountingMeasure P + zeroCountingMeasure Q := by
  rw [zeroCountingMeasure_def, zeroCountingMeasure_def, zeroCountingMeasure_def,
    roots_mul (mul_ne_zero hP hQ), Multiset.map_add, Multiset.sum_add]

/-- Multiplying on the left by a nonzero constant polynomial `C c` leaves `zeroCountingMeasure`
unchanged. -/
theorem zeroCountingMeasure_C_mul {c : ℂ} (hc : c ≠ 0) (P : ℂ[X]) :
    zeroCountingMeasure (C c * P) = zeroCountingMeasure P := by
  rw [← smul_eq_C_mul, zeroCountingMeasure_smul hc]

/-- Power rule `zeroCountingMeasure (P ^ m) = m • zeroCountingMeasure P`. -/
@[simp, grind =]
theorem zeroCountingMeasure_pow (P : ℂ[X]) (m : ℕ) :
    zeroCountingMeasure (P ^ m) = m • zeroCountingMeasure P := by
  rw [zeroCountingMeasure_def, zeroCountingMeasure_def, roots_pow, Multiset.map_nsmul,
    Multiset.sum_nsmul]

/-- Every polynomial's zero-counting measure is a finite Borel measure on `ℂ`. -/
instance instIsFiniteMeasureZeroCountingMeasure (P : ℂ[X]) :
    IsFiniteMeasure (zeroCountingMeasure P) := by
  rw [zeroCountingMeasure_def]
  infer_instance

/-- Total `ℝ≥0∞`-mass `zeroCountingMeasure P Set.univ = P.natDegree` for every `P : ℂ[X]`. -/
@[simp, grind =]
theorem zeroCountingMeasure_univ (P : ℂ[X]) :
    zeroCountingMeasure P Set.univ = (P.natDegree : ℝ≥0∞) := by
  rw [zeroCountingMeasure_def, Multiset.measure_univ_sum_map_dirac,
    IsAlgClosed.card_roots_eq_natDegree]

/-- Total real mass `(zeroCountingMeasure P).real Set.univ = P.natDegree` for every `P : ℂ[X]`. -/
@[simp, grind =]
theorem zeroCountingMeasure_real_univ (P : ℂ[X]) :
    (zeroCountingMeasure P).real Set.univ = (P.natDegree : ℝ) := by
  rw [zeroCountingMeasure_def, Multiset.measureReal_univ_sum_map_dirac,
    IsAlgClosed.card_roots_eq_natDegree]

/-- Characterization of `zeroCountingMeasure P = 0` by `P.natDegree = 0`. -/
@[simp, grind =]
theorem zeroCountingMeasure_eq_zero_iff (P : ℂ[X]) :
    zeroCountingMeasure P = 0 ↔ P.natDegree = 0 := by
  rw [← Measure.measure_univ_eq_zero, zeroCountingMeasure_univ, Nat.cast_eq_zero]

private lemma support_sum_map_dirac (s : Multiset ℂ) :
    (s.map Measure.dirac).sum.support = {z : ℂ | z ∈ s} := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Measure.support_add, Measure.support_dirac,
      closure_singleton, ih]
    ext z
    simp

/-- The topological support of `zeroCountingMeasure P` is equal to `{z : ℂ | z ∈ P.roots}`. -/
theorem support_zeroCountingMeasure_eq_coe_roots (P : ℂ[X]) :
    (zeroCountingMeasure P).support = {z : ℂ | z ∈ P.roots} := by
  rw [zeroCountingMeasure_def, support_sum_map_dirac]

/-- For every `P : ℂ[X]`, the support of `zeroCountingMeasure P` is contained in `P.rootSet ℂ`. -/
theorem support_zeroCountingMeasure_subset_rootSet (P : ℂ[X]) :
    (zeroCountingMeasure P).support ⊆ P.rootSet ℂ := by
  by_cases hP : P = 0
  · subst hP; simp
  · intro z hz
    rw [support_zeroCountingMeasure_eq_coe_roots, Set.mem_ofPred_eq, mem_roots hP] at hz
    rwa [mem_rootSet_of_ne hP, coe_aeval_eq_eval]

/-- For every nonzero `P : ℂ[X]`, `(zeroCountingMeasure P).support = P.rootSet ℂ`. -/
theorem support_zeroCountingMeasure_eq_rootSet {P : ℂ[X]} (hP : P ≠ 0) :
    (zeroCountingMeasure P).support = P.rootSet ℂ := by
  ext z
  rw [support_zeroCountingMeasure_eq_coe_roots, Set.mem_ofPred_eq, mem_roots hP, IsRoot.def,
    mem_rootSet_of_ne hP, coe_aeval_eq_eval]

/-- If every root of `P` has zero imaginary part, pushing `(P.roots.map Complex.re).sum` of Dirac
measures on `ℝ` forward along `Complex.ofReal` recovers `zeroCountingMeasure P`. -/
theorem zeroCountingMeasure_map_ofReal_eq_self_of_subset_real {P : ℂ[X]}
    (hreal : ∀ z ∈ P.rootSet ℂ, z.im = 0) :
    (((P.roots.map Complex.re).map Measure.dirac).sum).map Complex.ofReal =
      zeroCountingMeasure P := by
  by_cases hP : P = 0
  · subst hP; simp
  have hroots : ∀ z ∈ P.roots, z.im = 0 := fun z hz ↦
    hreal z ((support_zeroCountingMeasure_eq_rootSet hP) ▸
      (support_zeroCountingMeasure_eq_coe_roots P).symm ▸ hz)
  rw [zeroCountingMeasure_def, Multiset.map_map]
  have hmap : P.roots.map (Measure.dirac ∘ Complex.re) =
      P.roots.map (fun z : ℂ ↦ Measure.dirac z.re) := rfl
  rw [hmap]
  have hind : ∀ s : Multiset ℂ, (∀ z ∈ s, z.im = 0) →
      ((s.map fun z : ℂ ↦ Measure.dirac z.re).sum).map Complex.ofReal =
        (s.map Measure.dirac).sum := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have ha : Complex.ofReal a.re = a := by
        apply Complex.ext <;> simp [hs a (Multiset.mem_cons_self a s)]
      rw [Multiset.map_cons, Multiset.sum_cons,
        Measure.map_add _ _ Complex.measurable_ofReal,
        Measure.map_dirac' Complex.measurable_ofReal, ha,
        ih (fun z hz ↦ hs z (Multiset.mem_cons_of_mem hz)),
        Multiset.map_cons, Multiset.sum_cons]
  exact hind P.roots hroots

/-- If every root of `P` has zero imaginary part, `(((zeroCountingMeasure P).map Complex.re).map
Complex.ofReal)` equals `zeroCountingMeasure P`. -/
theorem zeroCountingMeasure_map_re_map_ofReal_eq_self_of_subset_real {P : ℂ[X]}
    (hreal : ∀ z ∈ P.rootSet ℂ, z.im = 0) :
    ((zeroCountingMeasure P).map Complex.re).map Complex.ofReal = zeroCountingMeasure P := by
  suffices h : (zeroCountingMeasure P).map Complex.re =
      ((P.roots.map Complex.re).map Measure.dirac).sum by
    rw [h, zeroCountingMeasure_map_ofReal_eq_self_of_subset_real hreal]
  rw [zeroCountingMeasure_def, Multiset.map_map]
  induction P.roots using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons,
      Measure.map_add _ _ Complex.continuous_re.measurable,
      Measure.map_dirac' Complex.continuous_re.measurable, ih,
      Multiset.map_cons, Multiset.sum_cons]
    rfl

/-! ### Logarithmic derivative Cauchy-transform identity -/

/-- **Logarithmic derivative identity.**
For any polynomial `P : ℂ[X]` and any `z : ℂ` with `P.eval z ≠ 0`, the Cauchy transform of
`zeroCountingMeasure P` at `z` equals the logarithmic derivative `P'(z) / P(z)`. -/
theorem complexCauchyTransform_zeroCountingMeasure {P : ℂ[X]} {z : ℂ} (hz : P.eval z ≠ 0) :
    MeasureTheory.complexCauchyTransform (zeroCountingMeasure P) z =
      P.derivative.eval z / P.eval z := by
  rw [MeasureTheory.complexCauchyTransform_eq_integral, integral_zeroCountingMeasure,
    (IsAlgClosed.splits P).eval_derivative_div_eval_of_ne_zero hz]
  simp only [one_div]

/-- **Logarithmic derivative identity** for a nonzero polynomial `P : ℂ[X]` at any point
`z ∉ P.rootSet ℂ`. -/
theorem complexCauchyTransform_zeroCountingMeasure_of_notMem_rootSet {P : ℂ[X]} (hP : P ≠ 0)
    {z : ℂ} (hz : z ∉ P.rootSet ℂ) :
    MeasureTheory.complexCauchyTransform (zeroCountingMeasure P) z =
      P.derivative.eval z / P.eval z := by
  refine complexCauchyTransform_zeroCountingMeasure ?_
  rwa [mem_rootSet_of_ne hP, coe_aeval_eq_eval] at hz

/-! ### Normalized iterated derivatives and Gauss–Lucas root enclosure -/

/-- The normalized `k`-th iterated derivative
`Q_{n, k} = ((n - k)! / n!) • (derivative^[k] P)` of a polynomial `P : ℂ[X]` of degree
`n = P.natDegree`. When `P` is monic and `k ≤ P.natDegree`, `P.normalizedIteratedDeriv k` is
monic of degree `P.natDegree - k`. -/
def normalizedIteratedDeriv (P : ℂ[X]) (k : ℕ) : ℂ[X] :=
  (((P.natDegree - k).factorial : ℂ) / (P.natDegree.factorial : ℂ)) •
    (Polynomial.derivative^[k] P)

/-- Definitional unfolding of `Polynomial.normalizedIteratedDeriv`. -/
theorem normalizedIteratedDeriv_def (P : ℂ[X]) (k : ℕ) :
    P.normalizedIteratedDeriv k =
      (((P.natDegree - k).factorial : ℂ) / (P.natDegree.factorial : ℂ)) •
        (Polynomial.derivative^[k] P) :=
  rfl

/-- At `k = 0`, `P.normalizedIteratedDeriv 0 = P`. -/
@[simp, grind =]
theorem normalizedIteratedDeriv_zero (P : ℂ[X]) :
    P.normalizedIteratedDeriv 0 = P := by
  have hne : (P.natDegree.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 P.natDegree.factorial_ne_zero
  simp [normalizedIteratedDeriv_def, div_self hne]

/-- Pointwise evaluation of `P.normalizedIteratedDeriv k` in terms of `iteratedDeriv k` of
`w ↦ P.eval w`. -/
theorem eval_normalizedIteratedDeriv (P : ℂ[X]) (k : ℕ) (z : ℂ) :
    (P.normalizedIteratedDeriv k).eval z =
      (((P.natDegree - k).factorial : ℂ) / (P.natDegree.factorial : ℂ)) *
        iteratedDeriv k (fun w ↦ P.eval w) z := by
  rw [normalizedIteratedDeriv_def, eval_smul, smul_eq_mul, Polynomial.iteratedDeriv]

/-- For the zero polynomial, `(0 : ℂ[X]).normalizedIteratedDeriv k = 0`. -/
@[simp, grind =]
theorem normalizedIteratedDeriv_zero_left (k : ℕ) :
    (0 : ℂ[X]).normalizedIteratedDeriv k = 0 := by
  simp [normalizedIteratedDeriv_def]

/-- Above `P.natDegree`, `P.normalizedIteratedDeriv k = 0`. -/
theorem normalizedIteratedDeriv_eq_zero_of_lt {P : ℂ[X]} {k : ℕ} (hk : P.natDegree < k) :
    P.normalizedIteratedDeriv k = 0 := by
  rw [normalizedIteratedDeriv_def, iterate_derivative_eq_zero hk, smul_zero]

private lemma factorial_div_ne_zero (n k : ℕ) :
    (((n - k).factorial : ℂ) / (n.factorial : ℂ)) ≠ 0 :=
  div_ne_zero (Nat.cast_ne_zero.2 (n - k).factorial_ne_zero)
    (Nat.cast_ne_zero.2 n.factorial_ne_zero)

private lemma coeff_normalizedIteratedDeriv_sub (P : ℂ[X]) {k : ℕ} (hk : k ≤ P.natDegree) :
    (P.normalizedIteratedDeriv k).coeff (P.natDegree - k) = P.leadingCoeff := by
  rw [normalizedIteratedDeriv_def, AddMonoidAlgebra.coeff_smul_apply, coeff_iterate_derivative,
    Nat.sub_add_cancel hk, nsmul_eq_mul, smul_eq_mul, ← leadingCoeff]
  have hdesc : P.natDegree.descFactorial k * (P.natDegree - k).factorial =
      P.natDegree.factorial := by
    rw [mul_comm, Nat.factorial_mul_descFactorial hk]
  have hfac_ne : (P.natDegree.factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 P.natDegree.factorial_ne_zero
  have hdesc_cast : ((P.natDegree.descFactorial k : ℂ) * ((P.natDegree - k).factorial : ℂ)) =
      (P.natDegree.factorial : ℂ) := by exact_mod_cast hdesc
  calc (((P.natDegree - k).factorial : ℂ) / (P.natDegree.factorial : ℂ)) *
        ((P.natDegree.descFactorial k : ℂ) * P.leadingCoeff)
      = (((P.natDegree.descFactorial k : ℂ) * ((P.natDegree - k).factorial : ℂ)) /
          (P.natDegree.factorial : ℂ)) * P.leadingCoeff := by ring
    _ = ((P.natDegree.factorial : ℂ) / (P.natDegree.factorial : ℂ)) * P.leadingCoeff := by
        rw [hdesc_cast]
    _ = P.leadingCoeff := by rw [div_self hfac_ne, one_mul]

/-- For `P ≠ 0` and `k ≤ P.natDegree`, `P.normalizedIteratedDeriv k ≠ 0`. -/
theorem normalizedIteratedDeriv_ne_zero {P : ℂ[X]} (hP : P ≠ 0) {k : ℕ} (hk : k ≤ P.natDegree) :
    P.normalizedIteratedDeriv k ≠ 0 := by
  intro hzero
  have hcoeff := coeff_normalizedIteratedDeriv_sub P hk
  rw [hzero, coeff_zero] at hcoeff
  exact leadingCoeff_ne_zero.2 hP hcoeff.symm

/-- For `P ≠ 0` and `k ≤ P.natDegree`, `(P.normalizedIteratedDeriv k).natDegree =
P.natDegree - k`. -/
theorem natDegree_normalizedIteratedDeriv {P : ℂ[X]} (hP : P ≠ 0) {k : ℕ}
    (hk : k ≤ P.natDegree) :
    (P.normalizedIteratedDeriv k).natDegree = P.natDegree - k := by
  apply le_antisymm
  · rw [normalizedIteratedDeriv_def]
    exact natDegree_smul_le _ _ |>.trans (natDegree_iterate_derivative P k)
  · refine le_natDegree_of_ne_zero ?_
    rw [coeff_normalizedIteratedDeriv_sub P hk]
    exact leadingCoeff_ne_zero.2 hP

/-- Leading coefficient preservation: for `k ≤ P.natDegree`,
`(P.normalizedIteratedDeriv k).leadingCoeff = P.leadingCoeff`. -/
theorem leadingCoeff_normalizedIteratedDeriv {P : ℂ[X]} {k : ℕ} (hk : k ≤ P.natDegree) :
    (P.normalizedIteratedDeriv k).leadingCoeff = P.leadingCoeff := by
  by_cases hP : P = 0
  · subst hP; simp
  · rw [leadingCoeff, natDegree_normalizedIteratedDeriv hP hk,
      coeff_normalizedIteratedDeriv_sub P hk]

/-- When `P` is monic and `k ≤ P.natDegree`, `P.normalizedIteratedDeriv k` is monic. -/
theorem monic_normalizedIteratedDeriv {P : ℂ[X]} (hP : P.Monic) {k : ℕ} (hk : k ≤ P.natDegree) :
    (P.normalizedIteratedDeriv k).Monic := by
  rw [Monic, leadingCoeff_normalizedIteratedDeriv hk]
  exact hP.leadingCoeff

/-- At `k = P.natDegree`, `P.normalizedIteratedDeriv P.natDegree = C P.leadingCoeff`. -/
theorem normalizedIteratedDeriv_self (P : ℂ[X]) :
    P.normalizedIteratedDeriv P.natDegree = C P.leadingCoeff := by
  by_cases hP : P = 0
  · subst hP; simp
  · have hdeg0 : (P.normalizedIteratedDeriv P.natDegree).natDegree = 0 := by
      simpa using natDegree_normalizedIteratedDeriv hP le_rfl
    rw [eq_C_of_natDegree_eq_zero hdeg0]
    congr 1
    simpa using coeff_normalizedIteratedDeriv_sub P le_rfl

/-- Step recurrence `derivative (P.normalizedIteratedDeriv k) = (n - k) • P.normalizedIteratedDeriv
(k + 1)` valid for all `P : ℂ[X]` and `k : ℕ`. -/
theorem derivative_normalizedIteratedDeriv (P : ℂ[X]) (k : ℕ) :
    (P.normalizedIteratedDeriv k).derivative =
      ((P.natDegree - k : ℕ) : ℂ) • P.normalizedIteratedDeriv (k + 1) := by
  by_cases hk : k < P.natDegree
  · rw [normalizedIteratedDeriv_def, normalizedIteratedDeriv_def, derivative_smul,
      ← Function.iterate_succ_apply' Polynomial.derivative k P, smul_smul]
    congr 1
    have hsub : P.natDegree - k = (P.natDegree - (k + 1)) + 1 := by omega
    have hfac : ((P.natDegree - k).factorial : ℂ) =
        ((P.natDegree - k : ℕ) : ℂ) * ((P.natDegree - (k + 1)).factorial : ℂ) := by
      conv_lhs => rw [hsub, Nat.factorial_succ, ← hsub]
      push_cast; rfl
    rw [hfac, mul_div_assoc]
  · have hle : P.natDegree ≤ k := le_of_not_gt hk
    have hsub0 : P.natDegree - k = 0 := Nat.sub_eq_zero_of_le hle
    rw [hsub0, Nat.cast_zero, zero_smul]
    rcases hle.eq_or_lt with rfl | hlt
    · rw [normalizedIteratedDeriv_self, derivative_C]
    · rw [normalizedIteratedDeriv_eq_zero_of_lt hlt, derivative_zero]

/-- Recurrence `P.normalizedIteratedDeriv (k + 1) = ((n - k) : ℂ)⁻¹ • (P.normalizedIteratedDeriv
k).derivative` for `k < P.natDegree`. -/
theorem normalizedIteratedDeriv_succ {P : ℂ[X]} {k : ℕ} (hk : k < P.natDegree) :
    P.normalizedIteratedDeriv (k + 1) =
      ((P.natDegree - k : ℕ) : ℂ)⁻¹ • (P.normalizedIteratedDeriv k).derivative := by
  have hne : ((P.natDegree - k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [derivative_normalizedIteratedDeriv, inv_smul_smul₀ hne]

private lemma rootSet_iterate_derivative_subset_convexHull (P : ℂ[X]) :
    ∀ k : ℕ, (Polynomial.derivative^[k] P).rootSet ℂ ⊆ convexHull ℝ (P.rootSet ℂ)
  | 0 => subset_convexHull ℝ (P.rootSet ℂ)
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    set Q := Polynomial.derivative^[k] P
    by_cases hQ : 0 < Q.degree
    · exact (Q.rootSet_derivative_subset_convexHull_rootSet hQ).trans
        (convexHull_min (rootSet_iterate_derivative_subset_convexHull P k)
          (convex_convexHull ℝ (P.rootSet ℂ)))
    · have hQ_nat : Q.natDegree = 0 :=
        Nat.eq_zero_of_not_pos fun hpos ↦ hQ (natDegree_pos_iff_degree_pos.1 hpos)
      rw [derivative_of_natDegree_zero hQ_nat, rootSet_zero]
      exact empty_subset _

/-- **Gauss–Lucas root enclosure for normalized iterated derivatives.**
For every `P : ℂ[X]` and `k : ℕ`, all complex roots of `P.normalizedIteratedDeriv k` lie in
`convexHull ℝ (P.rootSet ℂ)`. -/
theorem rootSet_normalizedIteratedDeriv_subset_convexHull (P : ℂ[X]) (k : ℕ) :
    (P.normalizedIteratedDeriv k).rootSet ℂ ⊆ convexHull ℝ (P.rootSet ℂ) := by
  have hne : (((P.natDegree - k).factorial : ℂ) / (P.natDegree.factorial : ℂ)) ≠ 0 :=
    factorial_div_ne_zero P.natDegree k
  have hrootSet :
      (P.normalizedIteratedDeriv k).rootSet ℂ = (Polynomial.derivative^[k] P).rootSet ℂ := by
    by_cases hderiv : Polynomial.derivative^[k] P = 0
    · simp [normalizedIteratedDeriv_def, hderiv]
    · have hnorm_ne : P.normalizedIteratedDeriv k ≠ 0 := by
        rw [normalizedIteratedDeriv_def]
        exact smul_ne_zero hne hderiv
      ext z
      rw [← support_zeroCountingMeasure_eq_rootSet hnorm_ne,
        ← support_zeroCountingMeasure_eq_rootSet hderiv,
        normalizedIteratedDeriv_def, zeroCountingMeasure_smul hne]
  rw [hrootSet]
  exact rootSet_iterate_derivative_subset_convexHull P k

/-- For `P ≠ 0`, `k ≤ P.natDegree`, and `z ∉ convexHull ℝ (P.rootSet ℂ)`,
`(P.normalizedIteratedDeriv k).eval z ≠ 0`. -/
theorem eval_normalizedIteratedDeriv_ne_zero_of_notMem_convexHull {P : ℂ[X]} (hP : P ≠ 0)
    {k : ℕ} (hk : k ≤ P.natDegree) {z : ℂ} (hz : z ∉ convexHull ℝ (P.rootSet ℂ)) :
    (P.normalizedIteratedDeriv k).eval z ≠ 0 := by
  intro heval
  have hmem : z ∈ (P.normalizedIteratedDeriv k).rootSet ℂ := by
    rw [mem_rootSet_of_ne (normalizedIteratedDeriv_ne_zero hP hk), coe_aeval_eq_eval]
    exact heval
  exact hz (rootSet_normalizedIteratedDeriv_subset_convexHull P k hmem)

/-! ### Empirical zero-counting measures of iterated derivatives -/

/-- The normalized zero-counting measure
`σ_{n, k} = (P.natDegree : ℝ≥0∞)⁻¹ • zeroCountingMeasure (P.normalizedIteratedDeriv k)`
associated with the `k`-th iterated derivative of `P : ℂ[X]`. -/
def empiricalIteratedDerivMeasure (P : ℂ[X]) (k : ℕ) : Measure ℂ :=
  (P.natDegree : ℝ≥0∞)⁻¹ • zeroCountingMeasure (P.normalizedIteratedDeriv k)

/-- Definitional unfolding of `Polynomial.empiricalIteratedDerivMeasure`. -/
theorem empiricalIteratedDerivMeasure_def (P : ℂ[X]) (k : ℕ) :
    P.empiricalIteratedDerivMeasure k =
      (P.natDegree : ℝ≥0∞)⁻¹ • zeroCountingMeasure (P.normalizedIteratedDeriv k) :=
  rfl

/-- Every `empiricalIteratedDerivMeasure` is a finite Borel measure on `ℂ`. -/
instance instIsFiniteMeasureEmpiricalIteratedDerivMeasure (P : ℂ[X]) (k : ℕ) :
    IsFiniteMeasure (P.empiricalIteratedDerivMeasure k) := by
  by_cases hn : P.natDegree = 0
  · have hzero : zeroCountingMeasure (P.normalizedIteratedDeriv k) = 0 := by
      have hdeg : (P.normalizedIteratedDeriv k).natDegree = 0 := by
        refine Nat.eq_zero_of_le_zero ?_
        rw [normalizedIteratedDeriv_def]
        exact (natDegree_smul_le _ _).trans
          ((natDegree_iterate_derivative P k).trans (by simp [hn]))
      exact (zeroCountingMeasure_eq_zero_iff _).2 hdeg
    rw [empiricalIteratedDerivMeasure_def, hzero, smul_zero]
    infer_instance
  · rw [empiricalIteratedDerivMeasure_def]
    exact Measure.smul_finite _ (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 hn))

/-- At `k = 0`, `P.empiricalIteratedDerivMeasure 0 = (P.natDegree : ℝ≥0∞)⁻¹ •
zeroCountingMeasure P`. -/
@[simp, grind =]
theorem empiricalIteratedDerivMeasure_zero (P : ℂ[X]) :
    P.empiricalIteratedDerivMeasure 0 = (P.natDegree : ℝ≥0∞)⁻¹ • zeroCountingMeasure P := by
  simp [empiricalIteratedDerivMeasure_def]

/-- Total real mass `(P.empiricalIteratedDerivMeasure k).real Set.univ = (n - k) / n` when
`0 < P.natDegree` and `k ≤ P.natDegree`. -/
theorem empiricalIteratedDerivMeasure_univ {P : ℂ[X]} (hdeg : 0 < P.natDegree)
    {k : ℕ} (hk : k ≤ P.natDegree) :
    (P.empiricalIteratedDerivMeasure k).real Set.univ =
      ((P.natDegree - k : ℕ) : ℝ) / (P.natDegree : ℝ) := by
  have hP : P ≠ 0 := fun h ↦ by simp [h] at hdeg
  rw [empiricalIteratedDerivMeasure_def, measureReal_ennreal_smul_apply,
    zeroCountingMeasure_real_univ, natDegree_normalizedIteratedDeriv hP hk,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_mul_eq_div]

/-- Extended total mass `P.empiricalIteratedDerivMeasure k Set.univ = (n - k) / n` in `ℝ≥0∞` when
`0 < P.natDegree` and `k ≤ P.natDegree`. -/
theorem empiricalIteratedDerivMeasure_univ_ennreal {P : ℂ[X]} (hdeg : 0 < P.natDegree)
    {k : ℕ} (hk : k ≤ P.natDegree) :
    P.empiricalIteratedDerivMeasure k Set.univ =
      ((P.natDegree - k : ℕ) : ℝ≥0∞) / (P.natDegree : ℝ≥0∞) := by
  have hP : P ≠ 0 := fun h ↦ by simp [h] at hdeg
  rw [empiricalIteratedDerivMeasure_def, smul_apply, zeroCountingMeasure_univ,
    natDegree_normalizedIteratedDeriv hP hk, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- At `k = 0`, `P.empiricalIteratedDerivMeasure 0` is a probability measure whenever
`0 < P.natDegree`. -/
theorem isProbabilityMeasure_empiricalIteratedDerivMeasure_zero {P : ℂ[X]}
    (hdeg : 0 < P.natDegree) :
    IsProbabilityMeasure (P.empiricalIteratedDerivMeasure 0) := by
  refine ⟨?_⟩
  rw [empiricalIteratedDerivMeasure_zero, smul_apply, zeroCountingMeasure_univ,
    smul_eq_mul, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hdeg.ne') (ENNReal.natCast_ne_top _)]

/-- Above or at `k = P.natDegree`, `P.empiricalIteratedDerivMeasure k = 0`. -/
theorem empiricalIteratedDerivMeasure_eq_zero_of_le {P : ℂ[X]} {k : ℕ} (hk : P.natDegree ≤ k) :
    P.empiricalIteratedDerivMeasure k = 0 := by
  rw [empiricalIteratedDerivMeasure_def]
  have hdeg : (P.normalizedIteratedDeriv k).natDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ?_
    rw [normalizedIteratedDeriv_def]
    exact (natDegree_smul_le _ _).trans ((natDegree_iterate_derivative P k).trans (by omega))
  rw [(zeroCountingMeasure_eq_zero_iff _).2 hdeg, smul_zero]

/-- For `k < P.natDegree`, `P.empiricalIteratedDerivMeasure k ≠ 0`. -/
theorem empiricalIteratedDerivMeasure_ne_zero {P : ℂ[X]} {k : ℕ} (hk : k < P.natDegree) :
    P.empiricalIteratedDerivMeasure k ≠ 0 := by
  have hdeg : 0 < P.natDegree := (Nat.zero_le k).trans_lt hk
  intro hzero
  have hmass := empiricalIteratedDerivMeasure_univ hdeg hk.le
  rw [hzero, measureReal_zero_apply] at hmass
  have hpos : 0 < ((P.natDegree - k : ℕ) : ℝ) / (P.natDegree : ℝ) :=
    div_pos (Nat.cast_pos.2 (by omega)) (Nat.cast_pos.2 hdeg)
  linarith

private lemma support_smul_subset (c : ℝ≥0∞) (μ : Measure ℂ) :
    (c • μ).support ⊆ μ.support := by
  intro z hz
  by_contra hz'
  obtain ⟨U, hU, hμU⟩ := Measure.notMem_support_iff_exists.1 hz'
  exact Measure.notMem_support_iff_exists.2
    ⟨U, hU, by rw [smul_apply, hμU, smul_zero]⟩ hz

/-- Support enclosure `(P.empiricalIteratedDerivMeasure k).support ⊆ convexHull ℝ (P.rootSet ℂ)`. -/
theorem support_empiricalIteratedDerivMeasure_subset_convexHull (P : ℂ[X]) (k : ℕ) :
    (P.empiricalIteratedDerivMeasure k).support ⊆ convexHull ℝ (P.rootSet ℂ) := by
  rw [empiricalIteratedDerivMeasure_def]
  exact (support_smul_subset _ _).trans <|
    (support_zeroCountingMeasure_subset_rootSet _).trans
      (rootSet_normalizedIteratedDeriv_subset_convexHull P k)

/-- Cauchy transform of `P.empiricalIteratedDerivMeasure k` at any point where
`(P.normalizedIteratedDeriv k).eval z ≠ 0` and `0 < P.natDegree`. -/
theorem complexCauchyTransform_empiricalIteratedDerivMeasure_of_eval_ne_zero {P : ℂ[X]}
    (hdeg : 0 < P.natDegree) {k : ℕ} {z : ℂ}
    (hz : (P.normalizedIteratedDeriv k).eval z ≠ 0) :
    MeasureTheory.complexCauchyTransform (P.empiricalIteratedDerivMeasure k) z =
      (P.normalizedIteratedDeriv k).derivative.eval z /
        ((P.natDegree : ℂ) * (P.normalizedIteratedDeriv k).eval z) := by
  have hsmul : P.empiricalIteratedDerivMeasure k =
      ((P.natDegree : ℝ≥0)⁻¹) • zeroCountingMeasure (P.normalizedIteratedDeriv k) := by
    rw [empiricalIteratedDerivMeasure_def, ENNReal.smul_def,
      ENNReal.coe_inv (Nat.cast_ne_zero.2 hdeg.ne'), ENNReal.coe_natCast]
  rw [hsmul, MeasureTheory.complexCauchyTransform_smul_nnreal, NNReal.coe_inv, NNReal.coe_natCast,
    Complex.ofReal_inv, Complex.ofReal_natCast, complexCauchyTransform_zeroCountingMeasure hz,
    inv_mul_eq_div, div_div, mul_comm]

/-- Cauchy transform of `P.empiricalIteratedDerivMeasure k` outside `convexHull ℝ (P.rootSet ℂ)`
for `k < P.natDegree`. -/
theorem complexCauchyTransform_empiricalIteratedDerivMeasure {P : ℂ[X]}
    {k : ℕ} (hk : k < P.natDegree) {z : ℂ} (hz : z ∉ convexHull ℝ (P.rootSet ℂ)) :
    MeasureTheory.complexCauchyTransform (P.empiricalIteratedDerivMeasure k) z =
      (P.normalizedIteratedDeriv k).derivative.eval z /
        ((P.natDegree : ℂ) * (P.normalizedIteratedDeriv k).eval z) := by
  have hdeg : 0 < P.natDegree := (Nat.zero_le k).trans_lt hk
  have hP : P ≠ 0 := fun h ↦ by simp [h] at hdeg
  exact complexCauchyTransform_empiricalIteratedDerivMeasure_of_eval_ne_zero hdeg
    (eval_normalizedIteratedDeriv_ne_zero_of_notMem_convexHull hP hk.le hz)

/-- Nonvanishing of `complexCauchyTransform (P.empiricalIteratedDerivMeasure k) z` outside
`convexHull ℝ (P.rootSet ℂ)` whenever `k < P.natDegree`. -/
theorem complexCauchyTransform_empiricalIteratedDerivMeasure_ne_zero {P : ℂ[X]}
    {k : ℕ} (hk : k < P.natDegree) {z : ℂ} (hz : z ∉ convexHull ℝ (P.rootSet ℂ)) :
    MeasureTheory.complexCauchyTransform (P.empiricalIteratedDerivMeasure k) z ≠ 0 :=
  MeasureTheory.complexCauchyTransform_ne_zero_of_convex
    (empiricalIteratedDerivMeasure_ne_zero hk)
    ((P.rootSet_finite ℂ).isCompact_convexHull ℝ) (convex_convexHull ℝ (P.rootSet ℂ))
    (support_empiricalIteratedDerivMeasure_subset_convexHull P k) hz

/-! ### Discrete Hopf difference identity -/

/-- **Discrete Hopf identity** at any point `z : ℂ` where both `Q_{n, k}(z) ≠ 0` and
`Q_{n, k}'(z) ≠ 0` (covering `0 ≤ k < P.natDegree`, including `k + 1 = P.natDegree` where
`v_{n, n} = 0`). -/
theorem complexCauchyTransform_empiricalIteratedDerivMeasure_succ_sub_of_eval_ne_zero
    {P : ℂ[X]} {k : ℕ} (hk : k < P.natDegree) {z : ℂ}
    (hQ : (P.normalizedIteratedDeriv k).eval z ≠ 0)
    (hQ' : (P.normalizedIteratedDeriv k).derivative.eval z ≠ 0) :
    MeasureTheory.complexCauchyTransform (P.empiricalIteratedDerivMeasure (k + 1)) z -
        MeasureTheory.complexCauchyTransform (P.empiricalIteratedDerivMeasure k) z =
      (P.natDegree : ℂ)⁻¹ *
        (deriv (MeasureTheory.complexCauchyTransform (P.empiricalIteratedDerivMeasure k)) z /
          MeasureTheory.complexCauchyTransform (P.empiricalIteratedDerivMeasure k) z) := by
  have hdeg : 0 < P.natDegree := (Nat.zero_le k).trans_lt hk
  have hn_ne : (P.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hdeg.ne'
  have hnk_ne : ((P.natDegree - k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set Q := P.normalizedIteratedDeriv k
  have hQ1_eval : (P.normalizedIteratedDeriv (k + 1)).eval z ≠ 0 := by
    rw [normalizedIteratedDeriv_succ hk, eval_smul, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hnk_ne) hQ'
  have hv_k : MeasureTheory.complexCauchyTransform (P.empiricalIteratedDerivMeasure k) z =
      Q.derivative.eval z / ((P.natDegree : ℂ) * Q.eval z) :=
    complexCauchyTransform_empiricalIteratedDerivMeasure_of_eval_ne_zero hdeg hQ
  have hv_succ :
      MeasureTheory.complexCauchyTransform (P.empiricalIteratedDerivMeasure (k + 1)) z =
        Q.derivative.derivative.eval z / ((P.natDegree : ℂ) * Q.derivative.eval z) := by
    rw [complexCauchyTransform_empiricalIteratedDerivMeasure_of_eval_ne_zero hdeg hQ1_eval,
      normalizedIteratedDeriv_succ hk, derivative_smul, eval_smul, eval_smul, smul_eq_mul,
      smul_eq_mul]
    have hinv_ne : ((P.natDegree - k : ℕ) : ℂ)⁻¹ ≠ 0 := inv_ne_zero hnk_ne
    calc (((P.natDegree - k : ℕ) : ℂ)⁻¹ * Q.derivative.derivative.eval z) /
          ((P.natDegree : ℂ) * (((P.natDegree - k : ℕ) : ℂ)⁻¹ * Q.derivative.eval z))
        = (((P.natDegree - k : ℕ) : ℂ)⁻¹ * Q.derivative.derivative.eval z) /
            (((P.natDegree - k : ℕ) : ℂ)⁻¹ * ((P.natDegree : ℂ) * Q.derivative.eval z)) := by
              ring_nf
      _ = Q.derivative.derivative.eval z / ((P.natDegree : ℂ) * Q.derivative.eval z) :=
          mul_div_mul_left _ _ hinv_ne
  have hev : MeasureTheory.complexCauchyTransform (P.empiricalIteratedDerivMeasure k) =ᶠ[𝓝 z]
      fun w : ℂ ↦ (P.natDegree : ℂ)⁻¹ * (Q.derivative.eval w / Q.eval w) := by
    filter_upwards [Q.continuous.continuousAt.eventually_ne hQ] with w hw
    rw [complexCauchyTransform_empiricalIteratedDerivMeasure_of_eval_ne_zero hdeg hw,
      inv_mul_eq_div, div_div, mul_comm]
  have hderiv_v :
      deriv (MeasureTheory.complexCauchyTransform (P.empiricalIteratedDerivMeasure k)) z =
        (P.natDegree : ℂ)⁻¹ *
          ((Q.eval z * Q.derivative.derivative.eval z - Q.derivative.eval z ^ 2) /
            Q.eval z ^ 2) := by
    rw [hev.deriv_eq]
    have hd := ((Q.derivative.hasDerivAt z).div (Q.hasDerivAt z) hQ).const_mul
      ((P.natDegree : ℂ)⁻¹)
    convert hd.deriv using 2
    ring
  rw [hv_succ, hv_k, hderiv_v]
  field_simp [hn_ne, hQ, hQ']

/-- **Discrete Hopf identity** outside `convexHull ℝ (P.rootSet ℂ)`:
for any `P : ℂ[X]`, `k < P.natDegree`, and `z ∉ convexHull ℝ (P.rootSet ℂ)`,
`v_{n, k + 1}(z) - v_{n, k}(z) = n⁻¹ * (deriv v_{n, k}(z) / v_{n, k}(z))`. -/
theorem complexCauchyTransform_empiricalIteratedDerivMeasure_succ_sub {P : ℂ[X]}
    {k : ℕ} (hk : k < P.natDegree) {z : ℂ} (hz : z ∉ convexHull ℝ (P.rootSet ℂ)) :
    MeasureTheory.complexCauchyTransform (P.empiricalIteratedDerivMeasure (k + 1)) z -
        MeasureTheory.complexCauchyTransform (P.empiricalIteratedDerivMeasure k) z =
      (P.natDegree : ℂ)⁻¹ *
        (deriv (MeasureTheory.complexCauchyTransform (P.empiricalIteratedDerivMeasure k)) z /
          MeasureTheory.complexCauchyTransform (P.empiricalIteratedDerivMeasure k) z) := by
  have hdeg : 0 < P.natDegree := (Nat.zero_le k).trans_lt hk
  have hP : P ≠ 0 := fun h ↦ by simp [h] at hdeg
  have hQ : (P.normalizedIteratedDeriv k).eval z ≠ 0 :=
    eval_normalizedIteratedDeriv_ne_zero_of_notMem_convexHull hP hk.le hz
  have hQ' : (P.normalizedIteratedDeriv k).derivative.eval z ≠ 0 := by
    intro hzero
    have hv0 : MeasureTheory.complexCauchyTransform (P.empiricalIteratedDerivMeasure k) z = 0 := by
      rw [complexCauchyTransform_empiricalIteratedDerivMeasure hk hz, hzero, zero_div]
    exact complexCauchyTransform_empiricalIteratedDerivMeasure_ne_zero hk hz hv0
  exact complexCauchyTransform_empiricalIteratedDerivMeasure_succ_sub_of_eval_ne_zero hk hQ hQ'

/-! ### Concrete `[Nontrivial]` witnesses -/

/-- Positive witness on `X ^ 2 - 1 : ℂ[X]`: its zero-counting measure equals
`Measure.dirac 1 + Measure.dirac (-1)`. -/
theorem zeroCountingMeasure_X_sq_sub_one :
    zeroCountingMeasure ((X : ℂ[X]) ^ 2 - 1) = Measure.dirac 1 + Measure.dirac (-1) := by
  have hfac : ((X : ℂ[X]) ^ 2 - 1) = (X - C 1) * (X + C 1) := by simp [C_1]; ring
  rw [hfac, zeroCountingMeasure_mul (X_sub_C_ne_zero 1) (X_add_C_ne_zero 1),
    zeroCountingMeasure_X_sub_C, zeroCountingMeasure_X_add_C]

/-- Normalized first derivative witness: `normalizedIteratedDeriv (X ^ 2 - 1) 1 = X`. -/
theorem normalizedIteratedDeriv_X_sq_sub_one_one :
    ((X : ℂ[X]) ^ 2 - 1).normalizedIteratedDeriv 1 = X := by
  have hdeg : ((X : ℂ[X]) ^ 2 - 1).natDegree = 2 := by compute_degree!
  rw [normalizedIteratedDeriv_def, hdeg]
  simp only [Function.iterate_one, map_sub, derivative_X_pow, derivative_one, sub_zero]
  have hnum : (((2 - 1).factorial : ℂ) / (2).factorial) = (2 : ℂ)⁻¹ := by
    norm_num [Nat.factorial]
  rw [hnum, smul_eq_C_mul, ← mul_assoc, ← C_mul]
  norm_num

/-- Active discrete Hopf check on `P = X ^ 2 - 1` at `k = 0`, `z = 2 ∉ [-1, 1]`: both sides equal
`-5 / 12` and are nonzero. -/
theorem discreteHopf_witness_X_sq_sub_one_at_two :
    MeasureTheory.complexCauchyTransform
        (((X : ℂ[X]) ^ 2 - 1).empiricalIteratedDerivMeasure 1) 2 -
        MeasureTheory.complexCauchyTransform
          (((X : ℂ[X]) ^ 2 - 1).empiricalIteratedDerivMeasure 0) 2 =
      (((X : ℂ[X]) ^ 2 - 1).natDegree : ℂ)⁻¹ *
        (deriv (MeasureTheory.complexCauchyTransform
          (((X : ℂ[X]) ^ 2 - 1).empiricalIteratedDerivMeasure 0)) 2 /
          MeasureTheory.complexCauchyTransform
            (((X : ℂ[X]) ^ 2 - 1).empiricalIteratedDerivMeasure 0) 2) ∧
      MeasureTheory.complexCauchyTransform
        (((X : ℂ[X]) ^ 2 - 1).empiricalIteratedDerivMeasure 1) 2 -
        MeasureTheory.complexCauchyTransform
          (((X : ℂ[X]) ^ 2 - 1).empiricalIteratedDerivMeasure 0) 2 = -5 / 12 := by
  set P : ℂ[X] := X ^ 2 - 1
  have hdeg : P.natDegree = 2 := by dsimp [P]; compute_degree!
  have hk : 0 < P.natDegree := by omega
  have hQ : (P.normalizedIteratedDeriv 0).eval (2 : ℂ) ≠ 0 := by
    rw [normalizedIteratedDeriv_zero]
    simp only [P, eval_sub, eval_pow, eval_X, eval_one]
    norm_num
  have hQ' : (P.normalizedIteratedDeriv 0).derivative.eval (2 : ℂ) ≠ 0 := by
    rw [normalizedIteratedDeriv_zero]
    simp only [P, map_sub, derivative_X_pow, derivative_one, sub_zero, eval_mul, eval_C,
      eval_pow, eval_X]
    norm_num
  refine ⟨complexCauchyTransform_empiricalIteratedDerivMeasure_succ_sub_of_eval_ne_zero hk hQ hQ',
    ?_⟩
  have hv0 :
      MeasureTheory.complexCauchyTransform (P.empiricalIteratedDerivMeasure 0) 2 = 2 / 3 := by
    rw [complexCauchyTransform_empiricalIteratedDerivMeasure_of_eval_ne_zero hk hQ,
      normalizedIteratedDeriv_zero, hdeg]
    simp only [P, map_sub, derivative_X_pow, derivative_one, sub_zero, eval_sub, eval_mul, eval_C,
      eval_pow, eval_X, eval_one]
    norm_num
  have hv1 :
      MeasureTheory.complexCauchyTransform (P.empiricalIteratedDerivMeasure 1) 2 = 1 / 4 := by
    have hQ1 : (P.normalizedIteratedDeriv 1).eval (2 : ℂ) ≠ 0 := by
      rw [normalizedIteratedDeriv_X_sq_sub_one_one]; simp
    rw [complexCauchyTransform_empiricalIteratedDerivMeasure_of_eval_ne_zero hk hQ1,
      normalizedIteratedDeriv_X_sq_sub_one_one, hdeg]
    simp only [derivative_X, eval_one, eval_X]
    norm_num
  rw [hv1, hv0]
  norm_num

/-- Negative / constant witness: `zeroCountingMeasure (C 1) = 0`, contrasting with positive-degree
polynomials where `zeroCountingMeasure P ≠ 0`. -/
theorem exists_polynomial_zeroCountingMeasure_ne_zero_and_eq_zero :
    (∃ P : ℂ[X], P ≠ 0 ∧ zeroCountingMeasure P ≠ 0) ∧
      (∃ Q : ℂ[X], Q ≠ 0 ∧ zeroCountingMeasure Q = 0) := by
  refine ⟨⟨X ^ 2 - 1, ?_, ?_⟩, ⟨C 1, C_ne_zero.2 one_ne_zero, zeroCountingMeasure_C 1⟩⟩
  · intro h
    have hev := congrArg (eval 2) h
    norm_num at hev
  · rw [ne_eq, zeroCountingMeasure_eq_zero_iff]
    have hdeg : ((X : ℂ[X]) ^ 2 - 1).natDegree = 2 := by compute_degree!
    omega

end Polynomial
