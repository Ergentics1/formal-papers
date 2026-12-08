/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.RatFunc.Derivative
public import PaperLib.RingTheory.Derivation.Ideal
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

import PaperLib.FieldTheory.DifferentialGalois.AutonomousDerivation
import PaperLib.FieldTheory.DifferentialGalois.RationalDifferential
import Mathlib.FieldTheory.RatFunc.Luroth
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import TauCeti.FieldTheory.FunctionField.Basic
import TauCeti.FieldTheory.RatFunc.Mobius
import TauCeti.FieldTheory.RatFunc.NumDenom

/-!
# Rosenlicht's Autonomous Constant Criterion

This module establishes Rosenlicht's one-variable autonomous constant criterion over an
algebraically closed constant field `C` of characteristic zero, together with characteristic-zero
obstruction and characteristic-two sharpness theorems:

1. **Rosenlicht's one-variable autonomous constant criterion**
   (`Derivation.exists_inv_eq_deriv_or_logDeriv_of_mem_constantSubfield`): if
   `(M, D_M) ⊆ (E, D_E)` are differential fields extending `(C, 0)`, `f : RatFunc C` (`f ≠ 0`),
   and `x : E` is transcendental over `M` with `D_E x = f(x)`, then the existence of a
   `D_E`-constant `w ∈ M⟮x⟯ \ M` forces either `f⁻¹ = RatFunc.deriv u` for some `u : RatFunc C`, or
   `f⁻¹ = (RatFunc.C c / u) * RatFunc.deriv u` for some `c : C` (`c ≠ 0`) and `u : RatFunc C`
   (`u ≠ 0`).
2. **Obstruction and characteristic-sharpness theorems**
   (`Derivation.not_inv_eq_deriv_or_logDeriv_X_div_X_add_one`,
   `Derivation.mem_bot_of_deriv_X_div_X_add_one_const`,
   `Derivation.charTwo_counterexample_inv_eq_deriv_or_logDeriv`): `f = X / (X + 1)`
   violates both branches of Rosenlicht's disjunction in characteristic zero (so `x' = x / (x + 1)`
   admits no new constants in `M⟮x⟯`), whereas over `AlgebraicClosure (ZMod 2)` the autonomous
   equation `x' = x⁻¹` admits the nonconstant invariant `x²` while `f⁻¹ = X` violates both
   branches.

## Main results

* `Derivation.exists_inv_eq_deriv_or_logDeriv_of_mem_constantSubfield`: Rosenlicht's
  exact or logarithmic-derivative criterion for autonomous rational differential equations in
  characteristic zero.
* `Derivation.not_inv_eq_deriv_or_logDeriv_X_div_X_add_one`: obstruction showing
  `X / (X + 1)` lies in neither branch of Rosenlicht's disjunction in characteristic zero.
* `Derivation.mem_bot_of_deriv_X_div_X_add_one_const`: non-existence of new constants
  for `x' = x / (x + 1)` in characteristic zero.
* `Derivation.charTwo_counterexample_inv_eq_deriv_or_logDeriv`: characteristic-two
  counterexample showing the `[CharZero C]` hypothesis is sharp.

## References

* M. Rosenlicht, *Pacific J. Math.* **52** (1974), 529–537, Proposition.
* [M. Rosenlicht, *Integration in finite terms*][Rosenlicht_1972] (1972), Amer. Math. Monthly
  **79**, 963–972, doi:10.2307/2318066, Zbl 0249.12106.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Graduate Texts in Mathematics,
  Springer New York, NY, Ch. V–VI, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

differential algebra, autonomous differential equation, Rosenlicht criterion, rational functions,
constant subfield
-/

public section

open scoped IntermediateField Polynomial nonZeroDivisors

noncomputable section

namespace Derivation

section ExactAndLogDescent

private lemma prod_erase_eval_self_ne_zero {K : Type*} [Field K] [DecidableEq K] (S : Finset K)
    (γ : K) : (∏ δ ∈ S.erase γ, (Polynomial.X - Polynomial.C δ)).eval γ ≠ 0 := by
  rw [Polynomial.eval_prod]
  exact Finset.prod_ne_zero_iff.mpr fun δ hδ ↦ by
    simpa [sub_eq_zero] using (Finset.ne_of_mem_erase hδ).symm

private lemma finset_sum_mul_prod_erase_eval {K : Type*} [Field K] [DecidableEq K] (S : Finset K)
    (A : K → K[X]) {γ : K} (hγ : γ ∈ S) :
    (∑ δ ∈ S, A δ * ∏ η ∈ S.erase δ, (Polynomial.X - Polynomial.C η)).eval γ =
      (A γ).eval γ * (∏ η ∈ S.erase γ, (Polynomial.X - Polynomial.C η)).eval γ := by
  rw [Polynomial.eval_finsetSum, Finset.sum_eq_single γ]
  · rw [Polynomial.eval_mul]
  · intro δ _ hδγ
    rw [Polynomial.eval_mul, Polynomial.eval_prod,
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hδγ.symm, hγ⟩) (by simp), mul_zero]
  · intro hn; exact (hn hγ).elim

private lemma sum_div_X_sub_C_mul_prod {K : Type*} [Field K] [DecidableEq K] (S : Finset K)
    (A : K → RatFunc K) :
    (∑ δ ∈ S, A δ / (RatFunc.X - RatFunc.C δ)) *
        algebraMap K[X] (RatFunc K) (∏ δ ∈ S, (Polynomial.X - Polynomial.C δ)) =
      ∑ δ ∈ S, A δ * algebraMap K[X] (RatFunc K)
        (∏ η ∈ S.erase δ, (Polynomial.X - Polynomial.C η)) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun δ hδ ↦ ?_
  rw [← Finset.mul_prod_erase S _ hδ, map_mul, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  field_simp [RatFunc.X_sub_C_ne_zero δ]

private lemma emultiplicity_deriv_cross_eq_sub_one_poly {K : Type*} [Field K] [CharZero K]
    {g p q : K[X]} (hg : Irreducible g) (hq_ne : q ≠ 0) (hdvd : g ∣ q) (hcop : IsCoprime p q) :
    emultiplicity g (p.derivative * q - p * q.derivative) = (multiplicity g q - 1 : ℕ) := by
  have hg_prime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hg
  have hfin := FiniteMultiplicity.of_prime_left hg_prime hq_ne
  have hk_pos : 0 < multiplicity g q := multiplicity_pos_of_dvd hdvd hfin
  set k : ℕ := multiplicity g q
  obtain ⟨r, hq_eq, hgr⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  change q = g ^ k * r at hq_eq
  have hgp : ¬ g ∣ p := fun hgp ↦ hg.not_isUnit (hcop.isUnit_of_dvd' hgp hdvd)
  have hg_deg : g.natDegree ≠ 0 := fun h0 ↦ hg.not_isUnit <|
    Polynomial.isUnit_iff_degree_eq_zero.mpr <| by
      rw [Polynomial.degree_eq_natDegree hg.ne_zero, h0, Nat.cast_zero]
  have hgg' : ¬ g ∣ g.derivative := Polynomial.not_dvd_of_natDegree_lt
    (Polynomial.derivative_ne_zero.mpr hg_deg) (Polynomial.natDegree_derivative_lt hg_deg)
  have hgk : ¬ g ∣ (k : K[X]) := fun h ↦ hg.not_isUnit <| isUnit_of_dvd_unit h <| by
    rw [← Polynomial.C_eq_natCast]
    exact (Nat.cast_ne_zero.mpr hk_pos.ne' : (k : K) ≠ 0).isUnit.map Polynomial.C
  have hfactor : p.derivative * q - p * q.derivative =
      g ^ (k - 1) * (g * (p.derivative * r - p * r.derivative) -
        p * (k : K[X]) * g.derivative * r) := by
    have hq_deriv : q.derivative =
        (k : K[X]) * g ^ (k - 1) * g.derivative * r + g ^ k * r.derivative := by
      rw [hq_eq, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.C_eq_natCast]
    have hgk_pow : g ^ k = g ^ (k - 1) * g := by
      conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ]
    rw [hq_deriv, hq_eq, hgk_pow]
    ring
  set M_rem := g * (p.derivative * r - p * r.derivative) - p * (k : K[X]) * g.derivative * r
  have hgM : ¬ g ∣ M_rem := fun hM ↦ by
    have hterm : g ∣ p * (k : K[X]) * g.derivative * r := by
      rw [show p * (k : K[X]) * g.derivative * r =
          g * (p.derivative * r - p * r.derivative) - M_rem by dsimp [M_rem]; ring]
      exact dvd_sub (dvd_mul_right _ _) hM
    simp only [hg_prime.dvd_mul] at hterm
    rcases hterm with ((hp | hk) | hg') | hr <;>
      first | exact hgp hp | exact hgk hk | exact hgg' hg' | exact hgr hr
  refine emultiplicity_eq_of_dvd_of_not_dvd ⟨M_rem, hfactor⟩ fun ⟨t, ht⟩ ↦ ?_
  rw [hfactor, pow_succ, mul_assoc] at ht
  exact hgM ⟨t, (mul_left_cancel₀ (pow_ne_zero (k - 1) hg.ne_zero) ht.symm).symm⟩

private lemma denom_dvd_denom_deriv {K : Type*} [Field K] [CharZero K] (c₁ : RatFunc K) :
    c₁.denom ∣ (RatFunc.deriv c₁).denom := by
  by_cases hd0 : RatFunc.deriv c₁ = 0
  · obtain ⟨c₀, rfl⟩ := RatFunc.eq_C_of_deriv_eq_zero hd0; simp
  · let d := RatFunc.deriv c₁
    refine (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le c₁.denom_ne_zero).mpr
      fun g hgp ↦ ?_
    have hg_irr : Irreducible g := hgp.irreducible
    by_cases hgdvd : g ∣ c₁.denom
    · have hfc := FiniteMultiplicity.of_prime_left hgp c₁.denom_ne_zero
      have hfd := FiniteMultiplicity.of_prime_left hgp d.denom_ne_zero
      have hfn := FiniteMultiplicity.of_prime_left hgp (RatFunc.num_ne_zero hd0)
      have hk_pos : 1 ≤ multiplicity g c₁.denom := multiplicity_pos_of_dvd hgdvd hfc
      have hcross : d.num * c₁.denom ^ 2 =
          (c₁.num.derivative * c₁.denom - c₁.num * c₁.denom.derivative) * d.denom := by
        have heq := d.num_div_denom.trans (RatFunc.deriv_def c₁)
        rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero d.denom_ne_zero)
          (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 c₁.denom_ne_zero)), ← map_mul, ← map_mul]
          at heq
        exact (RatFunc.algebraMap_injective K) heq
      have hmult := congrArg (emultiplicity g) hcross
      rw [emultiplicity_mul hgp, emultiplicity_pow hgp, emultiplicity_mul hgp,
        emultiplicity_deriv_cross_eq_sub_one_poly hg_irr c₁.denom_ne_zero hgdvd
          c₁.isCoprime_num_denom,
        hfc.emultiplicity_eq_multiplicity, hfd.emultiplicity_eq_multiplicity,
        hfn.emultiplicity_eq_multiplicity] at hmult
      norm_cast at hmult
      rw [hfc.emultiplicity_eq_multiplicity, hfd.emultiplicity_eq_multiplicity]
      norm_cast; omega
    · rw [emultiplicity_eq_zero.mpr hgdvd]; exact bot_le

private lemma exists_deriv_of_mapFieldHom_eq_deriv {C M : Type*} [Field C]
    [Field M] [CharZero M] [Algebra C M] {h : RatFunc C} {c₁ : RatFunc M}
    (heq : RatFunc.mapFieldHom (algebraMap C M) h = RatFunc.deriv c₁) :
    ∃ u : RatFunc C, h = RatFunc.deriv u := by
  classical
  -- Step 1: Compare denominators over `M` to express `c₁ = P_bar / Q.map (algebraMap C M)`.
  have hdvd : c₁.denom ∣ h.denom.map (algebraMap C M) := by
    rw [← RatFunc.denom_mapFieldHom, heq]; exact denom_dvd_denom_deriv c₁
  obtain ⟨S_bar, hQ_eq⟩ := hdvd
  let Q := h.denom; let Q_bar := Q.map (algebraMap C M); let P_bar := c₁.num * S_bar
  have hQ0 := h.denom_ne_zero
  have hQ_bar0 : Q_bar ≠ 0 := Polynomial.map_ne_zero hQ0
  have hc₁_eq : c₁ = algebraMap M[X] (RatFunc M) P_bar / algebraMap M[X] (RatFunc M) Q_bar := by
    conv_lhs => rw [← c₁.num_div_denom]
    rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero c₁.denom_ne_zero)
      (RatFunc.algebraMap_ne_zero hQ_bar0), ← map_mul, ← map_mul, show Q_bar = _ from hQ_eq]
    congr 1; dsimp [P_bar]; ring
  -- Step 2: Clear denominators in `(h_bar.num / Q_bar) = deriv (P_bar / Q_bar)` over `M[X]`.
  have hpoly_M : (h.num * Q).map (algebraMap C M) =
      P_bar.derivative * Q_bar - P_bar * Q_bar.derivative := by
    have h1 : algebraMap M[X] (RatFunc M) (h.num.map (algebraMap C M)) /
        algebraMap M[X] (RatFunc M) Q_bar =
        algebraMap M[X] (RatFunc M) (P_bar.derivative * Q_bar - P_bar * Q_bar.derivative) /
          algebraMap M[X] (RatFunc M) (Q_bar ^ 2) := by
      rw [← RatFunc.mapFieldHom_algebraMap, ← RatFunc.mapFieldHom_algebraMap, ← map_div₀,
        h.num_div_denom, heq, hc₁_eq, RatFunc.deriv_div]
    rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero hQ_bar0)
      (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 hQ_bar0)), ← map_mul, ← map_mul] at h1
    apply mul_right_cancel₀ hQ_bar0
    calc (h.num * Q).map (algebraMap C M) * Q_bar
        = h.num.map (algebraMap C M) * Q_bar ^ 2 := by rw [Polynomial.map_mul]; ring
      _ = (P_bar.derivative * Q_bar - P_bar * Q_bar.derivative) * Q_bar :=
        (RatFunc.algebraMap_injective M) h1
  -- Step 3: Retract `P_bar` along a `C`-linear left inverse `π : M →ₗ[C] C` to obtain `P / Q`.
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap C M)
    (LinearMap.ker_eq_bot.mpr (algebraMap C M).injective)
  let P : C[X] := ∑ n ∈ P_bar.support, Polynomial.monomial n (π (P_bar.coeff n))
  have hP_coeff : ∀ n, P.coeff n = π (P_bar.coeff n) := fun n ↦ by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply, Finset.sum_ite_eq']
    split_ifs with hn
    · rfl
    · rw [Polynomial.notMem_support_iff.mp hn, map_zero]
  have hP_deriv_coeff : ∀ n, P.derivative.coeff n = π (P_bar.derivative.coeff n) := fun n ↦ by
    rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative, hP_coeff (n + 1),
      show P_bar.coeff (n + 1) * ((n : M) + 1) = ((n : C) + 1) • P_bar.coeff (n + 1) by
        rw [Algebra.smul_def, mul_comm]; congr 1; push_cast; rfl,
      π.map_smul, smul_eq_mul, mul_comm]
  have hmul_π : ∀ (A_bar : M[X]) (A B : C[X]), (∀ k, A.coeff k = π (A_bar.coeff k)) →
      ∀ n, π ((A_bar * B.map (algebraMap C M)).coeff n) = (A * B).coeff n := fun A_bar A B hA n ↦ by
    rw [Polynomial.coeff_mul, Polynomial.coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun ij _ ↦ by
      rw [Polynomial.coeff_map, mul_comm (A_bar.coeff ij.1), ← Algebra.smul_def, π.map_smul,
        smul_eq_mul, mul_comm, hA ij.1]
  have hpoly_C : h.num * Q = P.derivative * Q - P * Q.derivative := by
    ext n
    have hn := congrArg (fun p : M[X] ↦ π (p.coeff n)) hpoly_M
    rw [Polynomial.coeff_map, ← Algebra.linearMap_apply C M, ← LinearMap.comp_apply,
      hπ, LinearMap.id_apply, Polynomial.coeff_sub, map_sub,
      hmul_π _ _ _ hP_deriv_coeff n, Polynomial.derivative_map, hmul_π _ _ _ hP_coeff n] at hn
    simpa [Polynomial.coeff_sub] using hn
  refine ⟨algebraMap C[X] (RatFunc C) P / algebraMap C[X] (RatFunc C) Q, ?_⟩
  rw [RatFunc.deriv_div]; conv_lhs => rw [← h.num_div_denom]
  rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero hQ0)
    (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 hQ0)), ← map_mul, ← map_mul, ← hpoly_C]
  congr 1; ring

private lemma exists_logDeriv_of_mapFieldHom_eq_mul_logDeriv
    {C M : Type*} [Field C] [CharZero C] [IsAlgClosed C]
    [Field M] [CharZero M] [IsAlgClosed M] [Algebra C M]
    {h : RatFunc C} (hh0 : h ≠ 0) {μ₀ : M} (hμ₀ : μ₀ ≠ 0) {c₁ : RatFunc M} (hc₁ : c₁ ≠ 0)
    (heq : RatFunc.mapFieldHom (algebraMap C M) h = RatFunc.C μ₀ * (RatFunc.deriv c₁ / c₁)) :
    ∃ (c : C) (u : RatFunc C), c ≠ 0 ∧ u ≠ 0 ∧ h = RatFunc.C c / u * RatFunc.deriv u := by
  classical
  -- Step 1: Factor `c₁` over `M` and compute `RatFunc.deriv c₁ / c₁` in partial fractions.
  obtain ⟨lc, S, k, hlc, hk_ne, hc₁_fac⟩ := RatFunc.exists_linear_factorization hc₁
  have hlc_rf : (RatFunc.C lc : RatFunc M) ≠ 0 := (map_ne_zero RatFunc.C).mpr hlc
  have hderiv_c₁ : RatFunc.deriv c₁ / c₁ =
      ∑ γ ∈ S, RatFunc.C (k γ : M) / (RatFunc.X - RatFunc.C γ) := by
    rw [← ratFuncXDeriv_eq_deriv c₁, hc₁_fac, logDeriv_mul (ratFuncXDeriv M) hlc_rf
      (Finset.prod_ne_zero_iff.mpr fun γ _ ↦ zpow_ne_zero _ (RatFunc.X_sub_C_ne_zero γ)),
      ratFuncXDeriv_eq_deriv (RatFunc.C lc), RatFunc.deriv_C, zero_div, zero_add,
      logDeriv_prod (ratFuncXDeriv M) S _ (fun γ _ ↦ zpow_ne_zero _ (RatFunc.X_sub_C_ne_zero γ))]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [logDeriv_zpow (ratFuncXDeriv M) (RatFunc.X_sub_C_ne_zero γ) (k γ),
      ratFuncXDeriv_eq_deriv, RatFunc.deriv_sub, RatFunc.deriv_X, RatFunc.deriv_C, sub_zero,
      ← RatFunc.algebraMap_eq_C, ← _root_.map_intCast (algebraMap M (RatFunc M)),
      RatFunc.algebraMap_eq_C, mul_one_div]
  -- Step 2: Clear denominators against `h_bar = μ₀ * c₁' / c₁` to force every pole into `C`.
  let h_bar := RatFunc.mapFieldHom (algebraMap C M) h
  have hh_bar0 : h_bar ≠ 0 := (map_ne_zero (RatFunc.mapFieldHom (algebraMap C M))).mpr hh0
  have hh_sum : h_bar = ∑ γ ∈ S, RatFunc.C (μ₀ * (k γ : M)) / (RatFunc.X - RatFunc.C γ) := by
    change RatFunc.mapFieldHom (algebraMap C M) h = _; rw [heq, hderiv_c₁, Finset.mul_sum]
    exact Finset.sum_congr rfl fun γ _ ↦ by rw [← mul_div_assoc, ← map_mul RatFunc.C]
  have hS_ne : S.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at hh_sum
    exact hh_bar0 hh_sum
  let P_S : M[X] := ∏ γ ∈ S, (Polynomial.X - Polynomial.C γ)
  let P_erase (γ : M) : M[X] := ∏ δ ∈ S.erase γ, (Polynomial.X - Polynomial.C δ)
  let G_poly : M[X] := ∑ γ ∈ S, Polynomial.C (μ₀ * (k γ : M)) * P_erase γ
  have hpoly_rel : h_bar.num * P_S = h_bar.denom * G_poly := by
    apply RatFunc.algebraMap_injective M
    have hsum_rf := sum_div_X_sub_C_mul_prod S (fun γ ↦ RatFunc.C (μ₀ * (k γ : M)))
    have hsum_eq : h_bar * algebraMap M[X] (RatFunc M) P_S =
        algebraMap M[X] (RatFunc M) G_poly := by
      rw [hh_sum]
      refine hsum_rf.trans ?_
      simp only [G_poly, map_sum, map_mul, RatFunc.algebraMap_C]
      rfl
    have hnum : algebraMap M[X] (RatFunc M) h_bar.num =
        h_bar * algebraMap M[X] (RatFunc M) h_bar.denom := by
      conv_rhs => arg 1; rw [← h_bar.num_div_denom]
      exact (div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero h_bar.denom_ne_zero)).symm
    rw [map_mul, map_mul, hnum, mul_assoc, ← hsum_eq]; ring
  have hG_eval : ∀ γ ∈ S, G_poly.eval γ = μ₀ * (k γ : M) * (P_erase γ).eval γ := fun γ hγ ↦ by
    simpa only [Polynomial.eval_C] using
      finset_sum_mul_prod_erase_eval S (fun δ ↦ Polynomial.C (μ₀ * (k δ : M))) hγ
  have hden_eval0 : ∀ γ ∈ S, h_bar.denom.eval γ = 0 := fun γ hγ ↦ by
    have hev := congrArg (Polynomial.eval γ) hpoly_rel
    have hP0 : P_S.eval γ = 0 := by dsimp [P_S]; rw [← Finset.mul_prod_erase S _ hγ]; simp
    rw [Polynomial.eval_mul, hP0, mul_zero, Polynomial.eval_mul, hG_eval γ hγ] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_right (mul_ne_zero
      (mul_ne_zero hμ₀ (Int.cast_ne_zero.mpr (hk_ne γ hγ))) (prod_erase_eval_self_ne_zero S γ))
  have hγ_in_C : ∀ γ ∈ S, ∃ r : C, algebraMap C M r = γ := fun γ hγ ↦
    (IsAlgClosed.splits h.denom).mem_range_of_isRoot h.denom_ne_zero (by
      rw [Polynomial.IsRoot, ← RatFunc.denom_mapFieldHom]
      exact hden_eval0 γ hγ)
  choose r_of hr_of using hγ_in_C
  -- Step 3: Compare residues at one pole `γ₁ ∈ S` to descend `μ₀` to `c : C`.
  obtain ⟨γ₁, hγ₁⟩ := hS_ne
  let r₁ := r_of γ₁ hγ₁; have hr₁_eq : algebraMap C M r₁ = γ₁ := hr_of γ₁ hγ₁
  have hden_r₁ : h.denom.eval r₁ = 0 := (algebraMap C M).injective <| by
    rw [map_zero, ← Polynomial.eval_map_apply, ← RatFunc.denom_mapFieldHom, hr₁_eq]
    exact hden_eval0 γ₁ hγ₁
  obtain ⟨Q₁, hQ₁⟩ := Polynomial.dvd_iff_isRoot.mpr hden_r₁
  have hcancel : h_bar.num * P_erase γ₁ = Q₁.map (algebraMap C M) * G_poly := by
    apply mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero γ₁)
    have h1 : (Polynomial.X - Polynomial.C γ₁) * (h_bar.num * P_erase γ₁) = h_bar.num * P_S := by
      dsimp [P_S, P_erase]; rw [← Finset.mul_prod_erase S _ hγ₁]; ring
    have h2 : (Polynomial.X - Polynomial.C γ₁) * (Q₁.map (algebraMap C M) * G_poly) =
        h_bar.denom * G_poly := by
      rw [RatFunc.denom_mapFieldHom, hQ₁, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C, hr₁_eq]; ring
    exact h1.trans (hpoly_rel.trans h2.symm)
  have hcancel_ev := congrArg (Polynomial.eval γ₁) hcancel
  rw [Polynomial.eval_mul, Polynomial.eval_mul, hG_eval γ₁ hγ₁, RatFunc.num_mapFieldHom, ← hr₁_eq,
    Polynomial.eval_map_apply, Polynomial.eval_map_apply, hr₁_eq] at hcancel_ev
  have hrel_M : algebraMap C M (h.num.eval r₁) =
      algebraMap C M (Q₁.eval r₁) * (μ₀ * (k γ₁ : M)) :=
    mul_right_cancel₀ (prod_erase_eval_self_ne_zero S γ₁) (by linear_combination hcancel_ev)
  have hnum_r₁_ne : h.num.eval r₁ ≠ 0 := fun h0 ↦ Polynomial.not_isUnit_X_sub_C r₁
    (h.isCoprime_num_denom.isUnit_of_dvd' (Polynomial.dvd_iff_isRoot.mpr h0) ⟨Q₁, hQ₁⟩)
  have hQ₁_r₁_ne : Q₁.eval r₁ ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero, zero_mul] at hrel_M
    exact hnum_r₁_ne ((algebraMap C M).injective (hrel_M.trans (map_zero _).symm))
  let c : C := h.num.eval r₁ / (Q₁.eval r₁ * (k γ₁ : C))
  have hc_map : algebraMap C M c = μ₀ := by
    have hden' : algebraMap C M (Q₁.eval r₁) * (k γ₁ : M) ≠ 0 :=
      mul_ne_zero ((map_ne_zero _).mpr hQ₁_r₁_ne) (Int.cast_ne_zero.mpr (hk_ne γ₁ hγ₁))
    dsimp [c]; rw [map_div₀, map_mul, _root_.map_intCast (algebraMap C M)]
    exact (div_eq_iff hden').mpr (by linear_combination hrel_M)
  -- Step 4: Lift the linear factors of `c₁` to `u : RatFunc C` and verify `h = (C c / u) * u'`.
  let u : RatFunc C := ∏ γ ∈ S.attach, (RatFunc.X - RatFunc.C (r_of γ.1 γ.2)) ^ (k γ.1)
  have hu_ne : u ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun γ _ ↦ zpow_ne_zero _ (RatFunc.X_sub_C_ne_zero _)
  have hu_map : RatFunc.mapFieldHom (algebraMap C M) u =
      ∏ γ ∈ S, (RatFunc.X - RatFunc.C γ) ^ (k γ) := by
    rw [map_prod, ← Finset.prod_attach S]
    exact Finset.prod_congr rfl fun γ _ ↦ by
      rw [map_zpow₀, map_sub, RatFunc.mapFieldHom_X, RatFunc.mapFieldHom_C, hr_of γ.1 γ.2]
  refine ⟨c, u, fun h0 ↦ hμ₀ (by rw [← hc_map, h0, map_zero]), hu_ne,
    (RatFunc.mapFieldHom (algebraMap C M)).injective ?_⟩
  rw [map_mul, map_div₀, RatFunc.mapFieldHom_C, hc_map, ← RatFunc.deriv_mapFieldHom, heq,
    show c₁ = RatFunc.C lc * RatFunc.mapFieldHom (algebraMap C M) u by rw [hu_map, hc₁_fac],
    RatFunc.deriv_mul, RatFunc.deriv_C, zero_mul, zero_add]
  field_simp [hlc_rf, (map_ne_zero (RatFunc.mapFieldHom (algebraMap C M))).mpr hu_ne]

private lemma mobius_quad_reduction {C M : Type*} [Field C] [Field M] [CharZero M]
    [IsAlgClosed M] [Algebra C M] (D_bar : Derivation C M M)
    {f_bar c : RatFunc M} (hc_tr : Transcendental M c)
    (hDtot_c : autonRatFuncDeriv D_bar f_bar c = 0)
    {b₀ b₁ b₂ : D_bar.constantSubfield} (hb_ne : b₀ ≠ 0 ∨ b₁ ≠ 0 ∨ b₂ ≠ 0)
    (hDcoeff_c : primRatFuncDerivation D_bar 0 c =
      RatFunc.C (b₂ : M) * c ^ 2 + RatFunc.C (b₁ : M) * c + RatFunc.C (b₀ : M)) :
    (∃ c₁ : RatFunc M, f_bar⁻¹ = RatFunc.deriv c₁) ∨
      (∃ (μ₀ : M) (c₁ : RatFunc M), μ₀ ≠ 0 ∧ c₁ ≠ 0 ∧
        f_bar⁻¹ = RatFunc.C μ₀ * (RatFunc.deriv c₁ / c₁)) := by
  let C_bar := D_bar.constantSubfield
  have : IsAlgClosed C_bar := isAlgClosed_constantSubfield D_bar
  have hc_sub_ne : ∀ r : M, c - RatFunc.C r ≠ 0 := fun r h0 ↦ hc_tr
    ⟨Polynomial.X - Polynomial.C r, Polynomial.X_sub_C_ne_zero r, by
      rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero.mp h0,
        RatFunc.algebraMap_eq_C, sub_self]⟩
  have hexact_of_c₁ : ∀ c₁ : RatFunc M, autonRatFuncDeriv D_bar f_bar c₁ = 0 →
      primRatFuncDerivation D_bar 0 c₁ = -1 → f_bar⁻¹ = RatFunc.deriv c₁ := fun c₁ h1 h2 ↦ by
    rw [autonRatFuncDeriv_apply, h2] at h1
    exact inv_eq_of_mul_eq_one_right (by linear_combination h1)
  have hlog_of_c₁ : ∀ (s : M) (c₁ : RatFunc M), s ≠ 0 → c₁ ≠ 0 →
      autonRatFuncDeriv D_bar f_bar c₁ = 0 → primRatFuncDerivation D_bar 0 c₁ = RatFunc.C s * c₁ →
      f_bar⁻¹ = RatFunc.C (-s⁻¹) * (RatFunc.deriv c₁ / c₁) := fun s c₁ hs hc₁ h1 h2 ↦ by
    rw [autonRatFuncDeriv_apply, h2] at h1
    have h3 : f_bar * RatFunc.deriv c₁ = -RatFunc.C s * c₁ := by linear_combination h1
    refine inv_eq_of_mul_eq_one_right ?_
    calc f_bar * (RatFunc.C (-s⁻¹) * (RatFunc.deriv c₁ / c₁))
        = RatFunc.C (-s⁻¹) * (f_bar * RatFunc.deriv c₁) / c₁ := by ring
      _ = RatFunc.C (-s⁻¹ * -s) * (c₁ / c₁) := by
        rw [h3, ← mul_div_assoc, ← mul_assoc, ← map_neg, ← map_mul]
      _ = 1 := by rw [neg_mul_neg, inv_mul_cancel₀ hs, map_one, one_mul, div_self hc₁]
  by_cases hb₂ : b₂ = 0
  · by_cases hb₁ : b₁ = 0
    · -- Case 1: `b₂ = 0, b₁ = 0`, so scaling `c` gives `primRatFuncDerivation D_bar 0 c₁ = -1`.
      have hb₀ : b₀ ≠ 0 := by rcases hb_ne with h | h | h; exacts [h, (h hb₁).elim, (h hb₂).elim]
      have hb₀M : (b₀ : M) ≠ 0 := Subtype.coe_ne_coe.mpr hb₀
      let c₁ := RatFunc.C (-(b₀ : M)⁻¹) * c
      have hconst : D_bar (-(b₀ : M)⁻¹) = 0 :=
        mem_constantSubfield_iff.mp (C_bar.neg_mem (C_bar.inv_mem b₀.2))
      left; refine ⟨c₁, hexact_of_c₁ c₁ ?_ ?_⟩
      · rw [leibniz, autonRatFuncDeriv_C, hconst, map_zero, smul_zero, add_zero, hDtot_c,
          smul_zero]
      · rw [leibniz, primRatFuncDerivation_C, hconst, map_zero, smul_zero, add_zero,
          hDcoeff_c, hb₂, hb₁, smul_eq_mul]
        simp only [Subfield.coe_zero, map_zero, zero_mul, zero_add]
        rw [← map_mul, neg_mul, inv_mul_cancel₀ hb₀M, map_neg, map_one]
    · -- Case 2: `b₂ = 0, b₁ ≠ 0`, so shifting `c` to `c + b₀ / b₁` gives a log-derivative law.
      have hb₁M : (b₁ : M) ≠ 0 := Subtype.coe_ne_coe.mpr hb₁
      let r₀ : C_bar := b₀ / b₁; let c₁ := c + RatFunc.C (r₀ : M)
      have hc₁_ne : c₁ ≠ 0 := by
        rw [show c₁ = c - RatFunc.C (-(r₀ : M)) by simp [c₁]]; exact hc_sub_ne (-(r₀ : M))
      right; refine ⟨-(b₁ : M)⁻¹, c₁, neg_ne_zero.mpr (inv_ne_zero hb₁M), hc₁_ne,
        hlog_of_c₁ (b₁ : M) c₁ hb₁M hc₁_ne ?_ ?_⟩
      · rw [map_add, hDtot_c, autonRatFuncDeriv_C, mem_constantSubfield_iff.mp r₀.2, map_zero,
          add_zero]
      · rw [map_add, hDcoeff_c, hb₂, primRatFuncDerivation_C, mem_constantSubfield_iff.mp r₀.2,
          map_zero, add_zero]
        simp only [c₁, r₀, Subfield.coe_zero, map_zero, zero_mul, zero_add, Subfield.coe_div]
        rw [mul_add, ← map_mul, mul_div_cancel₀ _ hb₁M]
  · -- Case 3: `b₂ ≠ 0`; factor `b₂ X² + b₁ X + b₀` over `C_bar` into roots `r₁, r₂`.
    have hb₂M : (b₂ : M) ≠ 0 := Subtype.coe_ne_coe.mpr hb₂
    let Q_p := Polynomial.C b₂ * Polynomial.X ^ 2 + Polynomial.C b₁ * Polynomial.X + Polynomial.C b₀
    have hQ_deg : Q_p.degree ≠ 0 := fun hd0 ↦ hb₂ <| (by simp [Q_p] : Q_p.coeff 2 = b₂) ▸
      Polynomial.coeff_eq_zero_of_degree_lt (hd0.trans_lt (by norm_num : (0 : WithBot ℕ) < 2))
    obtain ⟨r₁, hr₁⟩ := IsAlgClosed.exists_root Q_p hQ_deg
    have hr₁_eq : b₂ * r₁ ^ 2 + b₁ * r₁ + b₀ = 0 := by simpa [Q_p, Polynomial.IsRoot] using hr₁
    let r₂ : C_bar := -b₁ / b₂ - r₁
    have hb₁_v : b₁ = -b₂ * (r₁ + r₂) := by dsimp [r₂]; field_simp [hb₂]; ring
    have hb₀_v : b₀ = b₂ * r₁ * r₂ := by
      have h1 : b₂ * r₁ ^ 2 + (-b₂ * (r₁ + r₂)) * r₁ + b₀ = 0 := hb₁_v ▸ hr₁_eq
      linear_combination h1
    have hfac : RatFunc.C (b₂ : M) * c ^ 2 + RatFunc.C (b₁ : M) * c + RatFunc.C (b₀ : M) =
        RatFunc.C (b₂ : M) * (c - RatFunc.C (r₁ : M)) * (c - RatFunc.C (r₂ : M)) := by
      have h1M : (b₁ : M) = -(b₂ : M) * ((r₁ : M) + (r₂ : M)) := by
        exact_mod_cast congrArg Subtype.val hb₁_v
      have h0M : (b₀ : M) = (b₂ : M) * (r₁ : M) * (r₂ : M) := by
        exact_mod_cast congrArg Subtype.val hb₀_v
      rw [h1M, h0M, map_mul, map_neg, map_add, map_mul, map_mul]; ring
    by_cases hr₁₂ : r₁ = r₂
    · -- Case 3a: Repeated root `r₁ = r₂`, giving `c₁ = (b₂ * (c - r₁))⁻¹` in the exact branch.
      let w_lin := RatFunc.C (b₂ : M) * (c - RatFunc.C (r₁ : M))
      have hw_ne := mul_ne_zero ((map_ne_zero RatFunc.C).mpr hb₂M) (hc_sub_ne (r₁ : M))
      left; refine ⟨w_lin⁻¹, hexact_of_c₁ w_lin⁻¹ ?_ ?_⟩
      · rw [leibniz_inv, leibniz, map_sub, hDtot_c, autonRatFuncDeriv_C,
          mem_constantSubfield_iff.mp r₁.2, autonRatFuncDeriv_C,
          mem_constantSubfield_iff.mp b₂.2]; simp
      · have hDw : primRatFuncDerivation D_bar 0 w_lin = w_lin ^ 2 := by
          rw [leibniz, map_sub, primRatFuncDerivation_C,
            mem_constantSubfield_iff.mp r₁.2, primRatFuncDerivation_C,
            mem_constantSubfield_iff.mp b₂.2, map_zero, sub_zero, smul_zero, add_zero,
            smul_eq_mul, hDcoeff_c, hfac, ← hr₁₂]
          dsimp [w_lin]; ring
        rw [leibniz_inv, hDw, smul_eq_mul, inv_pow, neg_mul,
          inv_mul_cancel₀ (pow_ne_zero 2 hw_ne)]
    · -- Case 3b: Distinct roots `r₁ ≠ r₂`, giving `c₁ = (c - r₁) / (c - r₂)` in the log branch.
      let s := b₂ * (r₁ - r₂)
      have hs_ne : (s : M) ≠ 0 := Subtype.coe_ne_coe.mpr (mul_ne_zero hb₂ (sub_ne_zero.mpr hr₁₂))
      let u₁ := c - RatFunc.C (r₁ : M); let u₂ := c - RatFunc.C (r₂ : M)
      have hu₁_ne := hc_sub_ne (r₁ : M); have hu₂_ne := hc_sub_ne (r₂ : M)
      let c₁ := u₁ / u₂; have hc₁_ne := div_ne_zero hu₁_ne hu₂_ne
      right; refine ⟨-(s : M)⁻¹, c₁, neg_ne_zero.mpr (inv_ne_zero hs_ne), hc₁_ne,
        hlog_of_c₁ (s : M) c₁ hs_ne hc₁_ne ?_ ?_⟩
      · rw [leibniz_div, map_sub, map_sub, hDtot_c, autonRatFuncDeriv_C,
          mem_constantSubfield_iff.mp r₁.2, autonRatFuncDeriv_C,
          mem_constantSubfield_iff.mp r₂.2]; simp
      · rw [leibniz_div, map_sub, map_sub, primRatFuncDerivation_C,
          mem_constantSubfield_iff.mp r₁.2, primRatFuncDerivation_C,
          mem_constantSubfield_iff.mp r₂.2, map_zero]
        simp only [sub_zero, smul_eq_mul, hDcoeff_c, hfac]
        have hdiff : RatFunc.C (b₂ : M) * (u₂ - u₁) = RatFunc.C (s : M) := by
          rw [show u₂ - u₁ = RatFunc.C ((r₁ : M) - (r₂ : M)) by dsimp [u₁, u₂]; rw [map_sub]; ring,
            ← map_mul]; rfl
        have hu₂_sub : u₂ * (RatFunc.C (b₂ : M) * u₁ * u₂) - u₁ * (RatFunc.C (b₂ : M) * u₁ * u₂) =
            (RatFunc.C (b₂ : M) * (u₂ - u₁)) * (u₁ * u₂) := by ring
        rw [hu₂_sub, hdiff]; dsimp [c₁]; field_simp [hu₂_ne]

end ExactAndLogDescent

section RosenlichtConstantCriterion

private lemma exists_constSubfield_algEquiv_ratFunc_of_exists_const_ne_C
    {C M : Type*} [Field C] [Field M] [CharZero M] [IsAlgClosed M] [Algebra C M]
    (D_bar : Derivation C M M) (f_bar : RatFunc M) {w_bar : RatFunc M}
    (hw_const : autonRatFuncDeriv D_bar f_bar w_bar = 0)
    (hw_not_C : ∀ m' : M, w_bar ≠ RatFunc.C m') :
    let D_tot := autonRatFuncDeriv D_bar f_bar
    let _ := constantSubfieldAlgebra (autonRatFuncDeriv_extends D_bar f_bar)
    Nonempty (D_tot.constantSubfield ≃ₐ[D_bar.constantSubfield]
      RatFunc D_bar.constantSubfield) := by
  let D_tot := autonRatFuncDeriv D_bar f_bar
  let K_const := D_tot.constantSubfield
  let E₀ : IntermediateField M (RatFunc M) :=
    IntermediateField.adjoin M (K_const : Set (RatFunc M))
  have hw_bar_E₀ : w_bar ∈ E₀ :=
    IntermediateField.subset_adjoin M _ (mem_constantSubfield_iff.mpr hw_const)
  have hE₀_ne_bot : E₀ ≠ ⊥ := fun hbot ↦ by
    obtain ⟨m', hm'⟩ := IntermediateField.mem_bot.mp (hbot ▸ hw_bar_E₀)
    exact hw_not_C m' (hm'.symm.trans (DFunLike.congr_fun RatFunc.algebraMap_eq_C m'))
  let e_luroth : E₀ ≃ₐ[M] RatFunc M := (RatFunc.Luroth.algEquiv hE₀_ne_bot).symm
  have hE₀_diff : E₀.IsDifferentialIntermediateField D_tot :=
    isDifferentialIntermediateField_adjoin (autonRatFuncDeriv_extends D_bar f_bar) _ fun u hu ↦ by
      rw [mem_constantSubfield_iff.mp hu]; exact E₀.zero_mem
  let D_E₀ : Derivation C E₀ E₀ := hE₀_diff.restrictDerivation
  have hME₀ : ∀ a : M, D_E₀ (algebraMap M E₀ a) = algebraMap M E₀ (D_bar a) :=
    fun a ↦ Subtype.ext (autonRatFuncDeriv_extends D_bar f_bar a)
  have hadj_E₀ : IntermediateField.adjoin M (D_E₀.constantSubfield : Set E₀) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨z, hz⟩ -
    induction hz using IntermediateField.adjoin_induction with
    | mem u hu =>
      have huE : u ∈ E₀ := IntermediateField.subset_adjoin M (K_const : Set (RatFunc M)) hu
      have hu0 : (⟨u, huE⟩ : E₀) ∈ (D_E₀.constantSubfield : Set E₀) :=
        mem_constantSubfield_iff.mpr (Subtype.ext (mem_constantSubfield_iff.mp hu))
      exact IntermediateField.subset_adjoin M (D_E₀.constantSubfield : Set E₀) hu0
    | algebraMap a => exact (IntermediateField.adjoin M _).algebraMap_mem a
    | add _ _ _ _ hu hv => exact (IntermediateField.adjoin M _).add_mem hu hv
    | inv _ _ hu => exact (IntermediateField.adjoin M _).inv_mem hu
    | mul _ _ _ _ hu hv => exact (IntermediateField.adjoin M _).mul_mem hu hv
  let C_bar := D_bar.constantSubfield
  let _ : Algebra C_bar D_E₀.constantSubfield := constantSubfieldAlgebra hME₀
  let _ : Algebra C_bar K_const := constantSubfieldAlgebra (autonRatFuncDeriv_extends D_bar f_bar)
  obtain ⟨e_DE₀⟩ := constantSubfield_algEquiv_ratFunc_of_adjoin_eq_top hME₀ hadj_E₀ e_luroth
  let toDE : K_const → D_E₀.constantSubfield := fun u ↦
    ⟨⟨u.1, IntermediateField.subset_adjoin M _ u.2⟩,
      mem_constantSubfield_iff.mpr (Subtype.ext (mem_constantSubfield_iff.mp u.2))⟩
  refine ⟨
    { toFun := fun u ↦ e_DE₀ (toDE u)
      invFun := fun v ↦ ⟨(e_DE₀.symm v).1.1, mem_constantSubfield_iff.mpr
        (congrArg Subtype.val (mem_constantSubfield_iff.mp (e_DE₀.symm v).2))⟩
      left_inv := fun u ↦ Subtype.ext <| congrArg
        (fun z : D_E₀.constantSubfield ↦ (z.1 : RatFunc M)) (e_DE₀.symm_apply_apply (toDE u))
      right_inv := fun v ↦ e_DE₀.apply_symm_apply v
      map_mul' := fun a b ↦
        (congrArg e_DE₀ (Subtype.ext (Subtype.ext rfl) :
          toDE (a * b) = toDE a * toDE b)).trans (e_DE₀.map_mul (toDE a) (toDE b))
      map_add' := fun a b ↦
        (congrArg e_DE₀ (Subtype.ext (Subtype.ext rfl) :
          toDE (a + b) = toDE a + toDE b)).trans (e_DE₀.map_add (toDE a) (toDE b))
      commutes' := fun c ↦
        (congrArg e_DE₀ (Subtype.ext (Subtype.ext rfl) :
          toDE (algebraMap C_bar K_const c) =
            algebraMap C_bar D_E₀.constantSubfield c)).trans (e_DE₀.commutes c) }⟩

private lemma autonRatFuncDeriv_deriv_eq_of_const_generator
    {C M : Type*} [Field C] [Field M] [CharZero M] [Algebra C M]
    (D_bar : Derivation C M M) (f_bar : RatFunc M) {c : RatFunc M}
    (hc_tr : Transcendental M c) (hDtot_c : autonRatFuncDeriv D_bar f_bar c = 0)
    (Δ : Derivation M (RatFunc M) (RatFunc M)) (hΔ_c : Δ c = 1) :
    autonRatFuncDeriv D_bar f_bar (Δ RatFunc.X) = Δ RatFunc.X * RatFunc.deriv f_bar := by
  let D_tot := autonRatFuncDeriv D_bar f_bar
  let B_comm : Derivation C (RatFunc M) (RatFunc M) := ⁅D_tot, Δ.restrictScalars C⁆
  have hB_Mc : ∀ z : M⟮c⟯, B_comm (algebraMap M⟮c⟯ (RatFunc M) z) = 0 := fun ⟨z, hz⟩ ↦ by
    rw [IntermediateField.algebraMap_apply, ← mem_constantSubfield_iff]
    induction hz using IntermediateField.adjoin_induction with
    | mem u hu =>
      rw [mem_constantSubfield_iff]
      change D_tot (Δ u) - Δ (D_tot u) = 0
      rw [Set.mem_singleton_iff.mp hu, hΔ_c, hDtot_c, D_tot.map_one_eq_zero, map_zero, sub_self]
    | algebraMap a =>
      rw [mem_constantSubfield_iff]
      change D_tot (Δ (algebraMap M (RatFunc M) a)) -
        Δ (D_tot (algebraMap M (RatFunc M) a)) = 0
      rw [Δ.map_algebraMap, map_zero, autonRatFuncDeriv_extends, Δ.map_algebraMap, sub_self]
    | add _ _ _ _ hu hv => exact B_comm.constantSubfield.add_mem hu hv
    | inv _ _ hu => exact B_comm.constantSubfield.inv_mem hu
    | mul _ _ _ _ hu hv => exact B_comm.constantSubfield.mul_mem hu hv
  have : FiniteDimensional M⟮c⟯ (RatFunc M) :=
    (TauCeti.IsFunctionField.ratFunc M).finiteDimensional_adjoin hc_tr
  have : Algebra.IsAlgebraic M⟮c⟯ (RatFunc M) := Algebra.IsAlgebraic.of_finite _ _
  have : CharZero M⟮c⟯ := charZero_of_injective_algebraMap (algebraMap M M⟮c⟯).injective
  have h0 : D_tot (Δ RatFunc.X) - Δ (D_tot RatFunc.X) = 0 :=
    DFunLike.congr_fun (derivation_eq_zero_of_isAlgebraic B_comm hB_Mc) RatFunc.X
  rw [sub_eq_zero.mp h0, autonRatFuncDeriv_X, apply_eq_mul_deriv_of_derivation Δ f_bar]

private lemma coe_symm_eq_evalTranscendentalHom_mapFieldHom
    {C M : Type*} [Field C] [Field M] [Algebra C M]
    (D_bar : Derivation C M M) (f_bar : RatFunc M) :
    let _ := constantSubfieldAlgebra (autonRatFuncDeriv_extends D_bar f_bar)
    ∀ (e_K : (autonRatFuncDeriv D_bar f_bar).constantSubfield ≃ₐ[D_bar.constantSubfield]
        RatFunc D_bar.constantSubfield)
      (hc_tr : Transcendental M ((e_K.symm RatFunc.X :
        (autonRatFuncDeriv D_bar f_bar).constantSubfield) : RatFunc M))
      (G : RatFunc D_bar.constantSubfield),
      ((e_K.symm G : (autonRatFuncDeriv D_bar f_bar).constantSubfield) : RatFunc M) =
        evalTranscendentalHom hc_tr (RatFunc.mapFieldHom D_bar.constantSubfield.subtype G) := by
  intro _ e_K hc_tr G
  let C_bar := D_bar.constantSubfield
  let φ_c : RatFunc C_bar →+* RatFunc M :=
    (evalTranscendentalHom hc_tr).toRingHom.comp (RatFunc.mapFieldHom C_bar.subtype)
  have hpoly : ∀ p : C_bar[X],
      (e_K.symm (algebraMap C_bar[X] (RatFunc C_bar) p) : RatFunc M) =
        φ_c (algebraMap C_bar[X] (RatFunc C_bar) p) := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add a b ha hb => simp [map_add, ha, hb]
    | monomial n a =>
      have he_a : (e_K.symm (RatFunc.C a) : RatFunc M) = φ_c (RatFunc.C a) := by
        change (e_K.symm (algebraMap C_bar (RatFunc C_bar) a) : RatFunc M) =
          (evalTranscendentalHom hc_tr) (RatFunc.mapFieldHom C_bar.subtype (RatFunc.C a))
        rw [e_K.symm.commutes, RatFunc.mapFieldHom_C, ← RatFunc.algebraMap_eq_C,
          (evalTranscendentalHom hc_tr).commutes]; rfl
      have he_X : (e_K.symm RatFunc.X : RatFunc M) = φ_c RatFunc.X := by
        dsimp [φ_c]; rw [RatFunc.mapFieldHom_X]; simp [evalTranscendentalHom_def]
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X, map_mul, map_pow, Subfield.coe_mul, SubmonoidClass.coe_pow,
        he_a, he_X, map_mul, map_pow]
  conv_lhs => rw [← G.num_div_denom]
  conv_rhs => rw [← G.num_div_denom]
  rw [map_div₀, Subfield.coe_div, hpoly, hpoly, map_div₀, map_div₀]; rfl

/-- **Rosenlicht's one-variable autonomous constant criterion** (Rosenlicht 1974, *Pacific J. Math.*
52, 529–537, Proposition): over an algebraically closed field `C` of characteristic zero, let
`(M, D_M) ⊆ (E, D_E)` be differential fields extending `(C, 0)`, let `f : RatFunc C` (`f ≠ 0`),
and let `x : E` be transcendental over `M` with `D_E x = f(x)`. If `M⟮x⟯` contains a `D_E`-constant
`w ∉ M`, then either `f⁻¹ = RatFunc.deriv u` for some `u : RatFunc C` or
`f⁻¹ = (RatFunc.C c / u) * RatFunc.deriv u` for some `c : C` (`c ≠ 0`) and `u : RatFunc C`
(`u ≠ 0`). -/
theorem exists_inv_eq_deriv_or_logDeriv_of_mem_constantSubfield
    {k C M E : Type*} [CommSemiring k] [Field C] [CharZero C] [IsAlgClosed C]
    [Field M] [Field E] [Algebra k M] [Algebra k E]
    [Algebra C M] [Algebra C E] [Algebra M E] [IsScalarTower C M E]
    {D_M : Derivation k M M} {D_E : Derivation k E E}
    (hCM : ∀ a : C, D_M (algebraMap C M a) = 0)
    (hME : ∀ a : M, D_E (algebraMap M E a) = algebraMap M E (D_M a))
    {f : RatFunc C} (hf0 : f ≠ 0) {x : E} (hx : Transcendental M x)
    (hDx : D_E x = Polynomial.aeval x f.num / Polynomial.aeval x f.denom)
    {w : E} (hw_mem : w ∈ M⟮x⟯) (hw_not_bot : w ∉ (⊥ : IntermediateField M E))
    (hw_const : D_E w = 0) :
    (∃ u : RatFunc C, f⁻¹ = RatFunc.deriv u) ∨
      (∃ (c : C) (u : RatFunc C), c ≠ 0 ∧ u ≠ 0 ∧
        f⁻¹ = RatFunc.C c / u * RatFunc.deriv u) := by
  classical
  -- Step 1: Identify `M⟮x⟯ ≃ₐ[M] RatFunc M` and base-change to `M_bar = AlgebraicClosure M`.
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap C M).injective
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap C E).injective
  have hCE : ∀ a : C, D_E (algebraMap C E a) = 0 := fun a ↦ by
    rw [IsScalarTower.algebraMap_apply C M E, hME, hCM, map_zero]
  let D_MC : Derivation C M M := toConstDerivation D_M hCM
  let D_EC : Derivation C E E := toConstDerivation D_E hCE
  have hME_C : ∀ a : M, D_EC (algebraMap M E a) = algebraMap M E (D_MC a) := hME
  let r_M : RatFunc M := (RatFunc.algEquivOfTranscendental x hx).symm ⟨w, hw_mem⟩
  have hev_rM : evalTranscendentalHom hx r_M = w := by simp [evalTranscendentalHom_def, r_M]
  let f_M : RatFunc M := RatFunc.mapFieldHom (algebraMap C M) f
  have hDr_M : autonRatFuncDeriv D_MC f_M r_M = 0 := (evalTranscendentalHom hx).injective <| by
    rw [map_zero]
    change evalTranscendentalHom hx (autonRatFuncDeriv D_MC f_M r_M) = 0
    rw [← apply_evalTranscendentalHom hME_C hx f_M
      ((hDx.trans (evalTranscendentalHom_mapFieldHom hx f).symm) : D_EC x = _), hev_rM]
    exact hw_const
  let M_bar := AlgebraicClosure M
  have : CharZero M_bar := charZero_of_injective_algebraMap (algebraMap M M_bar).injective
  let D_bar : Derivation C M_bar M_bar := D_MC.extendOfIsAlgebraic M_bar
  let C_bar := D_bar.constantSubfield
  have : IsAlgClosed C_bar := isAlgClosed_constantSubfield D_bar
  let f_bar : RatFunc M_bar := RatFunc.mapFieldHom (algebraMap C M_bar) f
  have hf_bar_eq : f_bar = RatFunc.mapFieldHom (algebraMap M M_bar) f_M := by
    dsimp [f_bar, f_M]; rw [RatFunc.mapFieldHom_comp]; congr 1
  have hf_bar0 : f_bar ≠ 0 := (map_ne_zero (RatFunc.mapFieldHom (algebraMap C M_bar))).mpr hf0
  let w_bar : RatFunc M_bar := RatFunc.mapFieldHom (algebraMap M M_bar) r_M
  let D_tot : Derivation C (RatFunc M_bar) (RatFunc M_bar) := autonRatFuncDeriv D_bar f_bar
  have hDw_bar : D_tot w_bar = 0 := by
    dsimp [D_tot, w_bar]
    rw [hf_bar_eq, autonRatFuncDeriv_mapFieldHom (algebraMap M M_bar)
      (extendOfIsAlgebraic_algebraMap D_MC) f_M r_M, hDr_M, map_zero]
  have hw_bar_not_C : ∀ m' : M_bar, w_bar ≠ RatFunc.C m' := fun m' hm' ↦ by
    obtain ⟨m, hr_M_eq, -⟩ := RatFunc.eq_C_of_mapFieldHom_eq_C (algebraMap M M_bar) hm'
    exact hw_not_bot <| IntermediateField.mem_bot.mpr ⟨m, by
      rw [← hev_rM, hr_M_eq, ← RatFunc.algebraMap_eq_C, (evalTranscendentalHom hx).commutes]⟩
  -- Step 2: Rationalize `K_const ≃ₐ[C_bar] RatFunc C_bar` and pick a transcendental generator `c`.
  let K_const := D_tot.constantSubfield
  let _ : Algebra C_bar K_const := constantSubfieldAlgebra (autonRatFuncDeriv_extends D_bar f_bar)
  obtain ⟨e_K⟩ := exists_constSubfield_algEquiv_ratFunc_of_exists_const_ne_C D_bar f_bar
    hDw_bar hw_bar_not_C
  let c₀ : K_const := e_K.symm RatFunc.X
  let c : RatFunc M_bar := (c₀ : RatFunc M_bar)
  have hDtot_c : D_tot c = 0 := mem_constantSubfield_iff.mp c₀.2
  have hc_not_C : ¬ ∃ m : M_bar, c = RatFunc.C m := by
    rintro ⟨m, hm⟩
    have hm_const : m ∈ C_bar := mem_constantSubfield_iff.mpr <| RatFunc.C_injective <| by
      rw [← autonRatFuncDeriv_C D_bar f_bar m, ← hm, hDtot_c, map_zero]
    have hX := congrArg e_K (Subtype.ext hm : c₀ = algebraMap C_bar K_const ⟨m, hm_const⟩)
    rw [AlgEquiv.apply_symm_apply, e_K.commutes, RatFunc.algebraMap_eq_C] at hX
    exact RatFunc.transcendental_X (K := C_bar)
      (hX ▸ isAlgebraic_algebraMap (⟨m, hm_const⟩ : C_bar))
  have hc_tr : Transcendental M_bar c := RatFunc.transcendental_of_ne_C c hc_not_C
  -- Step 3: Extend `∂/∂c` to `Δ` on `RatFunc M_bar` and commute with `D_tot`.
  let e_Mc : RatFunc M_bar ≃ₐ[M_bar] M_bar⟮c⟯ := RatFunc.algEquivOfTranscendental c hc_tr
  let Δ₀ : Derivation M_bar M_bar⟮c⟯ M_bar⟮c⟯ :=
    PaperLib.DifferentialGalois.conjAlgEquiv e_Mc (ratFuncXDeriv M_bar)
  have : FiniteDimensional M_bar⟮c⟯ (RatFunc M_bar) :=
    (TauCeti.IsFunctionField.ratFunc M_bar).finiteDimensional_adjoin hc_tr
  have : Algebra.IsAlgebraic M_bar⟮c⟯ (RatFunc M_bar) := Algebra.IsAlgebraic.of_finite _ _
  let Δ : Derivation M_bar (RatFunc M_bar) (RatFunc M_bar) :=
    Δ₀.extendOfIsAlgebraic (RatFunc M_bar)
  have hΔ_c : Δ c = 1 := by
    have hgen : e_Mc.symm (IntermediateField.AdjoinSimple.gen M_bar c) = RatFunc.X :=
      e_Mc.injective (by simp [e_Mc])
    change Δ (algebraMap M_bar⟮c⟯ (RatFunc M_bar) (IntermediateField.AdjoinSimple.gen M_bar c)) = 1
    rw [extendOfIsAlgebraic_algebraMap]; simp [Δ₀, hgen, ratFuncXDeriv_eq_deriv]
  have hΔ_mul_dc : Δ RatFunc.X * RatFunc.deriv c = 1 :=
    (apply_eq_mul_deriv_of_derivation Δ c).symm.trans hΔ_c
  have hΔX_ne : Δ RatFunc.X ≠ 0 := left_ne_zero_of_mul_eq_one hΔ_mul_dc
  have hcomm_X : D_tot (Δ RatFunc.X) = Δ RatFunc.X * RatFunc.deriv f_bar :=
    autonRatFuncDeriv_deriv_eq_of_const_generator D_bar f_bar hc_tr hDtot_c Δ hΔ_c
  have hDtot_fbar : D_tot f_bar = f_bar * RatFunc.deriv f_bar :=
    (autonRatFuncDeriv_of_const_coeffs (algebraMap C M_bar) D_bar D_bar.map_algebraMap
      f_bar f).trans (by rw [RatFunc.deriv_mapFieldHom])
  let η : RatFunc M_bar := Δ RatFunc.X / f_bar
  have hDtot_η : D_tot η = 0 := by
    dsimp [η]; rw [leibniz_div, hcomm_X, hDtot_fbar, smul_eq_mul, smul_eq_mul]; ring
  let H : RatFunc C_bar := e_K ⟨η, mem_constantSubfield_iff.mpr hDtot_η⟩
  have hH_ne : H ≠ 0 := (map_ne_zero e_K).mpr (Subtype.coe_ne_coe.mp (div_ne_zero hΔX_ne hf_bar0))
  let R : RatFunc C_bar := -H⁻¹
  let φ_c : RatFunc C_bar →+* RatFunc M_bar :=
    (evalTranscendentalHom hc_tr).toRingHom.comp (RatFunc.mapFieldHom C_bar.subtype)
  have hφ_c_eq : ∀ G : RatFunc C_bar, (e_K.symm G : RatFunc M_bar) = φ_c G :=
    coe_symm_eq_evalTranscendentalHom_mapFieldHom D_bar f_bar e_K hc_tr
  have hφ_R : φ_c R = primRatFuncDerivation D_bar 0 c := by
    have h1 : φ_c R = -η⁻¹ := by simp [R, ← hφ_c_eq H, H]
    have h2 : η⁻¹ = f_bar * RatFunc.deriv c := by
      dsimp [η]; rw [inv_div]; apply mul_left_cancel₀ hΔX_ne
      rw [← mul_div_assoc, mul_comm (Δ RatFunc.X) f_bar, mul_div_cancel_right₀ _ hΔX_ne,
        mul_left_comm, hΔ_mul_dc, mul_one]
    have h3 : primRatFuncDerivation D_bar 0 c + f_bar * RatFunc.deriv c = 0 := by
      simpa [D_tot, autonRatFuncDeriv_apply] using hDtot_c
    rw [h1, h2]; linear_combination -h3
  -- Step 4: Rationalize `D_coeff`-constants in `M_bar⟮c⟯` and deduce a Riccati law for `R`.
  let D_coeff : Derivation C (RatFunc M_bar) (RatFunc M_bar) := primRatFuncDerivation D_bar 0
  have hMc_diff : M_bar⟮c⟯.IsDifferentialIntermediateField D_coeff :=
    isDifferentialIntermediateField_adjoin (primRatFuncDerivation_extends D_bar 0) _ fun u hu ↦ by
      rcases Set.mem_singleton_iff.mp hu with rfl
      change primRatFuncDerivation D_bar 0 c ∈ M_bar⟮c⟯; rw [← hφ_R]
      exact ((RatFunc.algEquivOfTranscendental c hc_tr) (RatFunc.mapFieldHom C_bar.subtype R)).2
  let D_Mc : Derivation C M_bar⟮c⟯ M_bar⟮c⟯ := hMc_diff.restrictDerivation
  have hMbar_Mc : ∀ a : M_bar,
      D_Mc (algebraMap M_bar M_bar⟮c⟯ a) = algebraMap M_bar M_bar⟮c⟯ (D_bar a) :=
    fun a ↦ Subtype.ext (primRatFuncDerivation_extends D_bar 0 a)
  have : IsScalarTower C M_bar M_bar⟮c⟯ := IsScalarTower.of_algebraMap_eq' rfl
  have hadj_Mc : IntermediateField.adjoin M_bar (D_Mc.constantSubfield : Set M_bar⟮c⟯) = ⊤ :=
    adjoin_constantSubfield_eq_top_of_le_adjoin_constants hMbar_Mc (fun _ ↦ rfl)
      (C := ({RatFunc.X} : Set (RatFunc M_bar)))
      (fun z hz ↦ by rcases Set.mem_singleton_iff.mp hz with rfl; simp [D_coeff])
      (fun _ ↦ by rw [RatFunc.adjoin_X]; exact IntermediateField.mem_top)
  let _ : Algebra C_bar D_Mc.constantSubfield := constantSubfieldAlgebra hMbar_Mc
  obtain ⟨e_Mc_const⟩ :=
    constantSubfield_algEquiv_ratFunc_of_adjoin_eq_top hMbar_Mc hadj_Mc e_Mc.symm
  let s₀ : D_Mc.constantSubfield := e_Mc_const.symm RatFunc.X
  let s : M_bar⟮c⟯ := (s₀ : M_bar⟮c⟯)
  have hs₀_top : C_bar⟮s₀⟯ = ⊤ := by
    have hmap : (C_bar⟮(RatFunc.X : RatFunc C_bar)⟯).map e_Mc_const.symm.toAlgHom = C_bar⟮s₀⟯ := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
    rw [← hmap, RatFunc.adjoin_X, eq_top_iff]; exact fun z _ ↦ ⟨e_Mc_const z, by simp⟩
  have hs_top_Mc : M_bar⟮s⟯ = ⊤ := by
    rw [eq_top_iff, ← hadj_Mc, IntermediateField.adjoin_le_iff]; intro z hz
    have hmem : ∀ w₀ : D_Mc.constantSubfield, (w₀ : M_bar⟮c⟯) ∈ M_bar⟮s⟯ := fun w₀ ↦ by
      have hw₀ : w₀ ∈ C_bar⟮s₀⟯ := hs₀_top ▸ IntermediateField.mem_top
      induction hw₀ using IntermediateField.adjoin_induction with
      | mem u hu =>
        rcases Set.mem_singleton_iff.mp hu with rfl
        exact IntermediateField.mem_adjoin_simple_self _ s
      | algebraMap a => exact M_bar⟮s⟯.algebraMap_mem a.1
      | add _ _ _ _ hu hv => exact M_bar⟮s⟯.add_mem hu hv
      | inv _ _ hu => exact M_bar⟮s⟯.inv_mem hu
      | mul _ _ _ _ hu hv => exact M_bar⟮s⟯.mul_mem hu hv
    exact hmem ⟨z, hz⟩
  have hs_rat_top : M_bar⟮e_Mc.symm s⟯ = ⊤ := by
    have hmap : (M_bar⟮s⟯).map e_Mc.symm.toAlgHom = M_bar⟮e_Mc.symm s⟯ := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
    rw [← hmap, hs_top_Mc, eq_top_iff]; exact fun z _ ↦ ⟨e_Mc z, by simp⟩
  obtain ⟨α_m, β_m, γ_m, δ_m, hdet_m, hmob_eq⟩ :=
    RatFunc.exists_mobiusOf_eq_of_adjoin_eq_top hs_rat_top
  have hmob_den_ne : algebraMap M_bar (RatFunc M_bar) γ_m * c +
      algebraMap M_bar (RatFunc M_bar) δ_m ≠ 0 := by
    have hmap : evalTranscendentalHom hc_tr (RatFunc.C γ_m * RatFunc.X + RatFunc.C δ_m) =
        algebraMap M_bar (RatFunc M_bar) γ_m * c + algebraMap M_bar (RatFunc M_bar) δ_m := by
      simp [evalTranscendentalHom_def, ← RatFunc.algebraMap_eq_C,
        RatFunc.algEquivOfTranscendental_X]
    exact hmap ▸
      (map_ne_zero (evalTranscendentalHom hc_tr)).mpr (RatFunc.mobiusOf_den_ne_zero hdet_m)
  have hs_coe : (s : RatFunc M_bar) =
      (algebraMap M_bar (RatFunc M_bar) α_m * c + algebraMap M_bar (RatFunc M_bar) β_m) /
        (algebraMap M_bar (RatFunc M_bar) γ_m * c + algebraMap M_bar (RatFunc M_bar) δ_m) := by
    have h1 : (s : RatFunc M_bar) = evalTranscendentalHom hc_tr (e_Mc.symm s) := by
      simp [evalTranscendentalHom_def, e_Mc]
    rw [h1, ← hmob_eq, RatFunc.mobiusOf_def]
    simp [evalTranscendentalHom_def, ← RatFunc.algebraMap_eq_C, RatFunc.algEquivOfTranscendental_X]
  obtain ⟨a₀', a₁', a₂', hricc⟩ :=
    eq_riccati_of_mobius_const (primRatFuncDerivation_extends D_bar 0)
      hdet_m hmob_den_ne (hs_coe ▸ congrArg Subtype.val (mem_constantSubfield_iff.mp s₀.2))
  have hφ_R_aeval : Polynomial.aeval c R.num / Polynomial.aeval c R.denom =
      primRatFuncDerivation D_bar 0 c :=
    (evalTranscendentalHom_mapFieldHom (C := C_bar) (M := M_bar)
      (E := RatFunc M_bar) hc_tr R).symm.trans hφ_R
  obtain ⟨b₀, b₁, b₂, ha₀, ha₁, ha₂, hR_quad⟩ :=
    ratFunc_eq_quadratic_of_aeval_eq_quadratic (K := C_bar) hc_tr R (hφ_R_aeval.trans hricc)
  have hb_ne : b₀ ≠ 0 ∨ b₁ ≠ 0 ∨ b₂ ≠ 0 := by
    by_contra! hall
    rcases hall with ⟨rfl, rfl, rfl⟩
    have hR0 : R = 0 := by
      rw [hR_quad, map_zero, zero_mul, zero_mul, zero_add, add_zero]
    exact neg_ne_zero.mpr (inv_ne_zero hH_ne) hR0
  -- Step 5: Split `R` by roots over `C_bar`, then descend `f⁻¹` from `M_bar(X)` back to `C(X)`.
  have hDcoeff_quad : primRatFuncDerivation D_bar 0 c =
      RatFunc.C (b₂ : M_bar) * c ^ 2 + RatFunc.C (b₁ : M_bar) * c + RatFunc.C (b₀ : M_bar) := by
    rw [hricc, ha₀, ha₁, ha₂]; rfl
  rcases mobius_quad_reduction D_bar hc_tr hDtot_c hb_ne hDcoeff_quad with
    ⟨c₁, hc₁_ex⟩ | ⟨μ₀, c₁, hμ₀, hc₁_ne, hc₁_log⟩
  · left; exact exists_deriv_of_mapFieldHom_eq_deriv ((map_inv₀ _ f).trans hc₁_ex)
  · right; exact exists_logDeriv_of_mapFieldHom_eq_mul_logDeriv (inv_ne_zero hf0) hμ₀ hc₁_ne
      ((map_inv₀ _ f).trans hc₁_log)

end RosenlichtConstantCriterion

section Witnesses

private lemma ratFunc_logDeriv_natDegree_lt {K : Type*} [Field K] (u : RatFunc K) (c : K)
    (hu0 : u ≠ 0) (P₀ Q₀ : K[X]) (hP₀ : P₀ ≠ 0) (hQ₀ : Q₀ ≠ 0)
    (heq : algebraMap K[X] (RatFunc K) P₀ / algebraMap K[X] (RatFunc K) Q₀ =
      RatFunc.C c / u * RatFunc.deriv u) : P₀.natDegree < Q₀.natDegree := by
  have hun : u.num ≠ 0 := RatFunc.num_ne_zero hu0
  have hud : u.denom ≠ 0 := u.denom_ne_zero
  have hdu : RatFunc.C c / u * RatFunc.deriv u =
      algebraMap K[X] (RatFunc K)
        (Polynomial.C c * (u.num.derivative * u.denom - u.num * u.denom.derivative)) /
        algebraMap K[X] (RatFunc K) (u.num * u.denom) := by
    rw [RatFunc.deriv_def]
    conv_lhs => arg 1; arg 2; rw [← u.num_div_denom]
    rw [map_mul, map_mul, map_pow, RatFunc.algebraMap_C]
    field_simp [RatFunc.algebraMap_ne_zero hun, RatFunc.algebraMap_ne_zero hud]
  have hcross : P₀ * (u.num * u.denom) =
      Q₀ * (Polynomial.C c * (u.num.derivative * u.denom - u.num * u.denom.derivative)) := by
    have h1 := heq.trans hdu
    rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero hQ₀)
      (RatFunc.algebraMap_ne_zero (mul_ne_zero hun hud)), ← map_mul, ← map_mul] at h1
    exact ((RatFunc.algebraMap_injective K) h1).trans (mul_comm _ Q₀)
  have hrhs0 : Polynomial.C c * (u.num.derivative * u.denom - u.num * u.denom.derivative) ≠ 0 :=
    fun h0 ↦ by rw [h0, mul_zero] at hcross; exact mul_ne_zero hP₀ (mul_ne_zero hun hud) hcross
  have hdeg_eq := congrArg Polynomial.natDegree hcross
  rw [Polynomial.natDegree_mul hP₀ (mul_ne_zero hun hud), Polynomial.natDegree_mul hQ₀ hrhs0,
    Polynomial.natDegree_mul hun hud] at hdeg_eq
  have hsub_ne : u.num.derivative * u.denom - u.num * u.denom.derivative ≠ 0 :=
    right_ne_zero_of_mul hrhs0
  have hpos_ud : 0 < u.num.natDegree + u.denom.natDegree := by
    by_contra h0
    have h0' : u.num.natDegree = 0 ∧ u.denom.natDegree = 0 := ⟨by omega, by omega⟩
    obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.mp h0'.1
    obtain ⟨b, hb⟩ := Polynomial.natDegree_eq_zero.mp h0'.2
    exact hsub_ne (by simp [← ha, ← hb])
  have h1 : (Polynomial.C c *
      (u.num.derivative * u.denom - u.num * u.denom.derivative)).natDegree ≤
      (u.num.derivative * u.denom - u.num * u.denom.derivative).natDegree :=
    Polynomial.natDegree_C_mul_le c _
  have h3 : (u.num.derivative * u.denom).natDegree ≤ u.num.natDegree + u.denom.natDegree - 1 := by
    by_cases hn0 : u.num.derivative = 0
    · simp [hn0]
    · rw [Polynomial.natDegree_mul hn0 hud]
      have hlt := Polynomial.natDegree_derivative_lt fun h0 ↦
        hn0 (Polynomial.derivative_of_natDegree_zero h0)
      omega
  have h4 : (u.num * u.denom.derivative).natDegree ≤ u.num.natDegree + u.denom.natDegree - 1 := by
    by_cases hd0 : u.denom.derivative = 0
    · simp [hd0]
    · rw [Polynomial.natDegree_mul hun hd0]
      have hlt := Polynomial.natDegree_derivative_lt fun h0 ↦
        hd0 (Polynomial.derivative_of_natDegree_zero h0)
      omega
  have hdeg_diff := h1.trans ((Polynomial.natDegree_sub_le _ _).trans (max_le h3 h4))
  omega

/-- **Obstruction witness**: over any field `C` of characteristic zero, the rational function
`f = X / (X + 1) : RatFunc C` violates both branches of Rosenlicht's disjunction, since
`f⁻¹ = (X + 1) / X` has a simple pole at `X = 0` (ruling out `RatFunc.deriv u`) and satisfies
`deg(num) ≥ deg(denom)` (ruling out `RatFunc.C c * (RatFunc.deriv u / u)`). -/
theorem not_inv_eq_deriv_or_logDeriv_X_div_X_add_one
    (C : Type*) [Field C] [CharZero C] :
    let f : RatFunc C := RatFunc.X / (RatFunc.X + 1)
    ¬ ((∃ u : RatFunc C, f⁻¹ = RatFunc.deriv u) ∨
        (∃ (c : C) (u : RatFunc C), c ≠ 0 ∧ u ≠ 0 ∧
          f⁻¹ = RatFunc.C c / u * RatFunc.deriv u)) := by
  intro f h
  have hf_inv : f⁻¹ = (RatFunc.X + 1) / RatFunc.X := by dsimp [f]; rw [inv_div]
  have hX_num : (RatFunc.X + 1 : RatFunc C) / RatFunc.X =
      algebraMap C[X] (RatFunc C) (Polynomial.X + 1) /
        algebraMap C[X] (RatFunc C) Polynomial.X := by
    rw [map_add, map_one, RatFunc.algebraMap_X]
  have hden_eq : ((RatFunc.X + 1 : RatFunc C) / RatFunc.X).denom = Polynomial.X := by
    rw [hX_num]
    exact ((RatFunc.num_eq_and_denom_eq_iff_eq_div ⟨1, -1, by ring⟩
      Polynomial.monic_X).mpr rfl).2
  rcases h with ⟨u, hu⟩ | ⟨c, u, _, hu0, hcu⟩
  · -- Branch 1: `(X + 1) / X = deriv u` fails by `X`-adic multiplicity and evaluation at `0`.
    rw [hf_inv] at hu
    have hX_irr : Irreducible (Polynomial.X : C[X]) := Polynomial.irreducible_X
    have hX_prime : Prime (Polynomial.X : C[X]) :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp hX_irr
    have hcross : (Polynomial.X + 1) * u.denom ^ 2 =
        (u.num.derivative * u.denom - u.num * u.denom.derivative) * Polynomial.X := by
      have h1 : (RatFunc.X + 1 : RatFunc C) / RatFunc.X = RatFunc.deriv u := hu
      rw [hX_num, RatFunc.deriv_def,
        div_eq_div_iff (RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero)
          (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 u.denom_ne_zero)),
        ← map_mul, ← map_mul] at h1
      exact (RatFunc.algebraMap_injective C) h1
    have hdvd : u.denom ∣ Polynomial.X := by rw [← hden_eq, hu]; exact denom_dvd_denom_deriv u
    have hX_not_dvd : ¬ Polynomial.X ∣ u.denom := fun hXdvd ↦ by
      have hfin := FiniteMultiplicity.of_prime_left hX_prime u.denom_ne_zero
      have hmult := congrArg (emultiplicity (Polynomial.X : C[X])) hcross
      have hfinX := FiniteMultiplicity.of_prime_left hX_prime Polynomial.X_ne_zero
      have hnot1 : ¬ Polynomial.X ∣ (Polynomial.X + 1 : C[X]) := fun ⟨q, hq⟩ ↦ by
        have h1 := congrArg (Polynomial.eval 0) hq; norm_num at h1
      rw [emultiplicity_mul hX_prime, emultiplicity_pow hX_prime, emultiplicity_mul hX_prime,
        emultiplicity_eq_zero.mpr hnot1, zero_add,
        emultiplicity_deriv_cross_eq_sub_one_poly hX_irr u.denom_ne_zero hXdvd
          u.isCoprime_num_denom,
        hfin.emultiplicity_eq_multiplicity, hfinX.emultiplicity_self] at hmult
      have hpos : 1 ≤ multiplicity (Polynomial.X : C[X]) u.denom :=
        multiplicity_pos_of_dvd hXdvd hfin
      have hmult_nat : 2 * multiplicity (Polynomial.X : C[X]) u.denom =
          (multiplicity (Polynomial.X : C[X]) u.denom - 1) + 1 := by
        norm_cast at hmult
      omega
    have hu_den1 : u.denom = 1 := by
      rcases hdvd with ⟨q, hq⟩
      have hq0 : q ≠ 0 := right_ne_zero_of_mul (hq ▸ Polynomial.X_ne_zero)
      have hdeg := congrArg Polynomial.natDegree hq
      rw [Polynomial.natDegree_X, Polynomial.natDegree_mul u.denom_ne_zero hq0] at hdeg
      rcases Nat.eq_zero_or_pos u.denom.natDegree with h0 | _
      · exact (RatFunc.monic_denom u).natDegree_eq_zero.mp h0
      · exfalso
        obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.mp (by omega : q.natDegree = 0)
        have ha0 : a ≠ 0 := fun e ↦ hq0 (by rw [← ha, e, map_zero])
        obtain ⟨u_q, hu_q⟩ := (show IsUnit q by rw [← ha]; exact ha0.isUnit.map Polynomial.C)
        exact hX_not_dvd ⟨(u_q⁻¹ : C[X]ˣ), by rw [hq, ← hu_q, mul_assoc, Units.mul_inv, mul_one]⟩
    rw [hu_den1] at hcross
    have h0 := congrArg (Polynomial.eval 0) hcross; norm_num at h0
  · -- Branch 2: `(X + 1) / X = (C c / u) * deriv u` violates the strict degree drop.
    rw [hf_inv, hX_num] at hcu
    have hlt := ratFunc_logDeriv_natDegree_lt u c hu0 (Polynomial.X + 1) Polynomial.X
      (Polynomial.X_add_C_ne_zero 1) Polynomial.X_ne_zero hcu
    simp at hlt

/-- **Non-existence of new constants for `x' = x / (x + 1)`**: for any differential field extension
`(M, D_M) ⊆ (E, D_E)` over an algebraically closed field `C` of characteristic zero and any
`M`-transcendental `x : E` with `D_E x = x / (x + 1)`, every `D_E`-constant in `M⟮x⟯` already lies
in `M`. -/
theorem mem_bot_of_deriv_X_div_X_add_one_const
    {k C M E : Type*} [CommSemiring k] [Field C] [CharZero C] [IsAlgClosed C]
    [Field M] [Field E] [Algebra k M] [Algebra k E]
    [Algebra C M] [Algebra C E] [Algebra M E] [IsScalarTower C M E]
    {D_M : Derivation k M M} {D_E : Derivation k E E}
    (hCM : ∀ a : C, D_M (algebraMap C M a) = 0)
    (hME : ∀ a : M, D_E (algebraMap M E a) = algebraMap M E (D_M a))
    {x : E} (hx : Transcendental M x) (hDx : D_E x = x / (x + 1))
    {w : E} (hw_mem : w ∈ M⟮x⟯) (hw_const : D_E w = 0) :
    w ∈ (⊥ : IntermediateField M E) := by
  by_contra hnot
  let f : RatFunc C := RatFunc.X / (RatFunc.X + 1)
  have hf_eq : f = algebraMap C[X] (RatFunc C) Polynomial.X /
      algebraMap C[X] (RatFunc C) (Polynomial.X + 1) := by
    dsimp [f]; rw [← RatFunc.algebraMap_X, ← map_one (algebraMap C[X] (RatFunc C)), ← map_add]
  have hf0 : f ≠ 0 := by
    rw [hf_eq]
    exact div_ne_zero (RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero)
      (RatFunc.algebraMap_ne_zero (Polynomial.X_add_C_ne_zero 1))
  obtain ⟨hf_num, hf_den⟩ := (RatFunc.num_eq_and_denom_eq_iff_eq_div (z := f)
    ⟨-1, 1, by ring⟩ (by simpa using Polynomial.monic_X_add_C (1 : C))).mpr hf_eq
  exact not_inv_eq_deriv_or_logDeriv_X_div_X_add_one C
    (exists_inv_eq_deriv_or_logDeriv_of_mem_constantSubfield hCM hME hf0 hx
      (by rw [hf_num, hf_den]; simp [hDx]) hw_mem hnot hw_const)

private lemma even_natDegree_of_derivative_eq_zero_charTwo {C : Type*} [Field C] [CharP C 2]
    {R : C[X]} (hR0 : R ≠ 0) (hRd0 : R.derivative = 0) : Even R.natDegree := by
  by_cases h0 : R.natDegree = 0
  · rw [h0]; exact Even.zero
  · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hc : R.derivative.coeff d = 0 := by rw [hRd0, Polynomial.coeff_zero]
    rw [Polynomial.coeff_derivative] at hc
    have hlc_ne : R.coeff (d + 1) ≠ 0 := by
      change R.coeff d.succ ≠ 0; rw [← hd]; exact Polynomial.leadingCoeff_ne_zero.mpr hR0
    have hnat0 : ((d + 1 : ℕ) : C) = 0 := by
      rw [Nat.cast_add, Nat.cast_one]; exact (mul_eq_zero.mp hc).resolve_left hlc_ne
    obtain ⟨k, hk⟩ := (CharP.cast_eq_zero_iff C 2 _).mp hnat0
    exact ⟨k, by omega⟩

private lemma even_natDegree_derivative_charTwo {C : Type*} [Field C] [CharP C 2]
    {P : C[X]} (hPd0 : P.derivative ≠ 0) : Even P.derivative.natDegree := by
  by_contra hodd
  have hc : P.derivative.coeff P.derivative.natDegree ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hPd0
  rw [Polynomial.coeff_derivative] at hc
  have h2dvd : 2 ∣ P.derivative.natDegree + 1 := by rw [Nat.even_iff] at hodd; omega
  have hcast0 : ((P.derivative.natDegree : C) + 1) = 0 := by
    exact_mod_cast (CharP.cast_eq_zero_iff C 2 _).mpr h2dvd
  exact hc (mul_eq_zero.mpr (Or.inr hcast0))

/-- **Characteristic-zero sharpness witness**: over `C = AlgebraicClosure (ZMod 2)` (algebraically
closed of characteristic `2`), the autonomous equation `x' = x⁻¹` (`f = RatFunc.X⁻¹`) on
`E = RatFunc C` (`x = RatFunc.X`) admits the nonconstant invariant `w = x ^ 2 ∈ C⟮x⟯ \ C` with
`w' = 0`, whereas `f⁻¹ = X` lies in neither branch of Rosenlicht's disjunction. -/
theorem charTwo_counterexample_inv_eq_deriv_or_logDeriv :
    let C := AlgebraicClosure (ZMod 2)
    let D_tot : Derivation C (RatFunc C) (RatFunc C) :=
      (RatFunc.X⁻¹ : RatFunc C) •
        ((Polynomial.derivative' : Derivation C C[X] C[X]).localization C[X]⁰ (RatFunc C))
    let w : RatFunc C := RatFunc.X ^ 2
    IsAlgClosed C ∧
      D_tot RatFunc.X = (Polynomial.aeval RatFunc.X (RatFunc.X⁻¹ : RatFunc C).num) /
        (Polynomial.aeval RatFunc.X (RatFunc.X⁻¹ : RatFunc C).denom) ∧
      w ∈ C⟮RatFunc.X⟯ ∧ w ∉ (⊥ : IntermediateField C (RatFunc C)) ∧ D_tot w = 0 ∧
      ¬ ((∃ u : RatFunc C, (RatFunc.X⁻¹ : RatFunc C)⁻¹ = RatFunc.deriv u) ∨
          (∃ (c : C) (u : RatFunc C), c ≠ 0 ∧ u ≠ 0 ∧
            (RatFunc.X⁻¹ : RatFunc C)⁻¹ = RatFunc.C c / u * RatFunc.deriv u)) := by
  dsimp only
  let C := AlgebraicClosure (ZMod 2)
  have hC_alg : IsAlgClosed C := inferInstance
  have : CharP C 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) C).injective 2
  have : CharP (RatFunc C) 2 :=
    charP_of_injective_algebraMap (by rw [RatFunc.algebraMap_eq_C]; exact RatFunc.C_injective) 2
  refine ⟨hC_alg, ?_, ?_, ?_, ?_, ?_⟩
  · -- Step 1: Verify `D_tot X = X⁻¹ = num(X) / denom(X)`.
    have hX : (ratFuncXDeriv C) RatFunc.X = 1 := by rw [ratFuncXDeriv_eq_deriv, RatFunc.deriv_X]
    change ((RatFunc.X⁻¹ : RatFunc C) • ratFuncXDeriv C) RatFunc.X = _
    rw [smul_apply, hX, smul_eq_mul, mul_one]
    have hinv : (RatFunc.X⁻¹ : RatFunc C) =
        algebraMap C[X] (RatFunc C) 1 / algebraMap C[X] (RatFunc C) Polynomial.X := by
      rw [map_one, RatFunc.algebraMap_X, one_div]
    obtain ⟨hnum, hden⟩ := (RatFunc.num_eq_and_denom_eq_iff_eq_div
      (z := (RatFunc.X⁻¹ : RatFunc C)) isCoprime_one_left Polynomial.monic_X).mpr hinv
    rw [hnum, hden, map_one, Polynomial.aeval_X, one_div]
  · -- Step 2: `X ^ 2 ∈ C⟮X⟯`.
    exact pow_mem (IntermediateField.mem_adjoin_simple_self _ _) 2
  · -- Step 3: `X ^ 2 ∉ C`.
    intro hbot
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hbot
    have h1 : (RatFunc.X : RatFunc C) ^ 2 = RatFunc.C c := by
      simpa [RatFunc.algebraMap_eq_C] using hc.symm
    have hdeg := congrArg (fun r : RatFunc C ↦ r.num.natDegree) h1
    have hX2 : ((RatFunc.X : RatFunc C) ^ 2).num = Polynomial.X ^ 2 := by
      rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.num_algebraMap]
    rw [hX2, RatFunc.num_C, Polynomial.natDegree_X_pow, Polynomial.natDegree_C] at hdeg
    norm_num at hdeg
  · -- Step 4: `D_tot (X ^ 2) = 0` in characteristic `2`.
    change ((RatFunc.X⁻¹ : RatFunc C) • ratFuncXDeriv C) (RatFunc.X ^ 2) = 0
    rw [smul_apply, ratFuncXDeriv_eq_deriv, RatFunc.deriv_pow, RatFunc.deriv_X, pow_one, mul_one,
      smul_eq_mul]
    have h2 : (2 : RatFunc C) = 0 := by exact_mod_cast CharP.cast_eq_zero _ 2
    simp [h2]
  · -- Step 5: Rule out `X = deriv u` (parity clash) and `X = (C c / u) * deriv u` (degree drop).
    intro h
    rw [inv_inv] at h
    rcases h with ⟨u, hu⟩ | ⟨c, u, _, hu0, hcu⟩
    · have hcross : Polynomial.X * u.denom ^ 2 =
          u.num.derivative * u.denom - u.num * u.denom.derivative := by
        have h1 : algebraMap C[X] (RatFunc C) Polynomial.X / algebraMap C[X] (RatFunc C) 1 =
            algebraMap C[X] (RatFunc C)
              (u.num.derivative * u.denom - u.num * u.denom.derivative) /
            algebraMap C[X] (RatFunc C) (u.denom ^ 2) := by
          rw [RatFunc.algebraMap_X, map_one, div_one, hu, RatFunc.deriv_def]
        rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero one_ne_zero)
          (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 u.denom_ne_zero)),
          ← map_mul, ← map_mul, mul_one] at h1
        exact (RatFunc.algebraMap_injective C) h1
      have hdvd_den : u.denom ∣ u.denom.derivative :=
        u.isCoprime_num_denom.symm.dvd_of_dvd_mul_left <| by
          rw [show u.num * u.denom.derivative =
              u.num.derivative * u.denom - Polynomial.X * u.denom ^ 2 by
            linear_combination hcross]
          exact dvd_sub (dvd_mul_left _ _) ⟨Polynomial.X * u.denom, by ring⟩
      have hden_deriv0 : u.denom.derivative = 0 := by
        by_contra hne
        have hlt := Polynomial.natDegree_derivative_lt fun h0 ↦
          hne (Polynomial.derivative_of_natDegree_zero h0)
        have hle := Polynomial.natDegree_le_of_dvd hdvd_den hne
        omega
      have hX_den_eq : Polynomial.X * u.denom = u.num.derivative := by
        rw [hden_deriv0, mul_zero, sub_zero, pow_two, ← mul_assoc] at hcross
        exact mul_right_cancel₀ u.denom_ne_zero hcross
      have h1 := even_natDegree_of_derivative_eq_zero_charTwo u.denom_ne_zero hden_deriv0
      have hXd_ne : u.num.derivative ≠ 0 := by
        rw [← hX_den_eq]; exact mul_ne_zero Polynomial.X_ne_zero u.denom_ne_zero
      have h2 := even_natDegree_derivative_charTwo hXd_ne
      have hdeg := congrArg Polynomial.natDegree hX_den_eq
      rw [Polynomial.natDegree_X_mul u.denom_ne_zero] at hdeg
      rw [← hdeg] at h2
      rcases h1 with ⟨a, ha⟩; rcases h2 with ⟨b, hb⟩; omega
    · have hX_eq : (RatFunc.X : RatFunc C) =
          algebraMap C[X] (RatFunc C) Polynomial.X / algebraMap C[X] (RatFunc C) 1 := by
        rw [RatFunc.algebraMap_X, map_one, div_one]
      have hlt := ratFunc_logDeriv_natDegree_lt u c hu0 Polynomial.X 1
        Polynomial.X_ne_zero one_ne_zero (hX_eq.symm.trans hcu)
      simp at hlt

end Witnesses

end Derivation

end
