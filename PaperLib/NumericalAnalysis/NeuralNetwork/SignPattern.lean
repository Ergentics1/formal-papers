/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic

import PaperLib.NumberTheory.DiophantineApproximation.HilbertBezout
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.Connected.PathConnected
import TauCeti.Analysis.Calculus.Sard.OutermostStratum

/-!
# Effective Real Bézout Bound and Polynomial Sign-Pattern Theorems

This module establishes (under standard Lean axioms) effective algebraic-geometric bounds for real
multivariate
polynomials:

1. **Effective Real Bézout Theorem for nonsingular zeros**
   (`MvPolynomial.card_nonsingular_zeros_le`):
   a square system `g : Fin N → MvPolynomial (Fin N) ℝ` of total degree at most `D` has at most
   `(D + 1) ^ N` nonsingular real zeros.
2. **Milnor–Thom / Warren sign-pattern theorem** (`MvPolynomial.card_signPatterns_le_mul_pow`,
   `MvPolynomial.card_signPatterns_le_five_mul_pow`):
   for `P : Fin m → MvPolynomial (Fin k) ℝ` of total degree at most `d`, the number of strict
   threshold sign patterns `fun i ↦ decide (0 < eval θ (P i))` is at most `(2 * m * d + 3) ^ k`
   for all `m, k, d : ℕ`, and at most `(5 * m * d) ^ k` whenever `1 ≤ m` and `1 ≤ d`
   (recovering the exponential-in-`k` polynomial growth rate of Warren (1968) and Milnor (1964) /
   Thom (1965) used in Bartlett–Harvey–Liaw–Mehrabian (2019)).

## Main declarations

- `MvPolynomial.signPatterns`, `MvPolynomial.signPatterns_def`, `MvPolynomial.mem_signPatterns_iff`,
  `MvPolynomial.card_signPatterns_le_two_pow`, `MvPolynomial.signPatterns_nonempty`:
  realized strict sign patterns of a tuple of real multivariate polynomials.
- `MvPolynomial.card_nonsingular_zeros_le`: Effective Real Bézout upper bound `(D + 1) ^ N` for
  nonsingular zeros of a square real polynomial system.
- `MvPolynomial.card_signPatterns_le_mul_pow`, `MvPolynomial.card_signPatterns_le_five_mul_pow`:
  polynomial-in-`m * d` upper bounds `(2 * m * d + 3) ^ k` and `(5 * m * d) ^ k` on the number of
  realized strict sign patterns of `m` polynomials of degree `≤ d` in `k` real variables.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped BigOperators ContDiff LinearAlgebra.Projectivization

attribute [local instance] MvPolynomial.gradedAlgebra

namespace MvPolynomial

/-! ### Public Definitions and Basic API -/

section PublicDefs

/-- The finite set of strict sign patterns `γ : Fin m → Bool` realized as
`fun i ↦ decide (0 < MvPolynomial.eval θ (P i))` by some parameter vector `θ : Fin k → ℝ`. -/
def signPatterns {m k : ℕ} (P : Fin m → MvPolynomial (Fin k) ℝ) : Finset (Fin m → Bool) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun γ : Fin m → Bool ↦
    ∃ θ : Fin k → ℝ, ∀ i : Fin m, decide (0 < MvPolynomial.eval θ (P i)) = γ i

/-- Definitional expansion of `MvPolynomial.signPatterns`. -/
lemma signPatterns_def {m k : ℕ} (P : Fin m → MvPolynomial (Fin k) ℝ) :
    let _ := Classical.propDecidable
    signPatterns P = Finset.univ.filter fun γ : Fin m → Bool ↦
      ∃ θ : Fin k → ℝ, ∀ i : Fin m, decide (0 < MvPolynomial.eval θ (P i)) = γ i := rfl

@[simp, grind =]
theorem mem_signPatterns_iff {m k : ℕ} {P : Fin m → MvPolynomial (Fin k) ℝ}
    {γ : Fin m → Bool} :
    γ ∈ signPatterns P ↔
      ∃ θ : Fin k → ℝ, ∀ i : Fin m, decide (0 < MvPolynomial.eval θ (P i)) = γ i := by
  let _ := Classical.propDecidable
  rw [signPatterns_def]; simp

/-- Every tuple of `m` real polynomials realizes at least one sign pattern (e.g. at `θ = 0`). -/
theorem signPatterns_nonempty {m k : ℕ} (P : Fin m → MvPolynomial (Fin k) ℝ) :
    (signPatterns P).Nonempty :=
  ⟨fun i ↦ decide (0 < MvPolynomial.eval (0 : Fin k → ℝ) (P i)),
    mem_signPatterns_iff.mpr ⟨0, fun _ ↦ rfl⟩⟩

/-- Trivial exponential upper bound `(signPatterns P).card ≤ 2 ^ m`. -/
theorem card_signPatterns_le_two_pow {m k : ℕ} (P : Fin m → MvPolynomial (Fin k) ℝ) :
    (signPatterns P).card ≤ 2 ^ m :=
  (Finset.card_le_univ (signPatterns P)).trans_eq (by simp)

end PublicDefs

/-! ### Part 1: Smoothness, Fréchet Derivatives, and Degree Bounds -/

section SmoothEval

private lemma contDiff_eval_real {k : ℕ} (p : MvPolynomial (Fin k) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞ω) (fun x : Fin k → ℝ ↦ MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞ω) fun _ : Fin k → ℝ ↦ a)
  | add p q hp hq => simpa [map_add] using hp.add hq
  | mul_X p i hp =>
    simpa [map_mul, MvPolynomial.eval_X] using
      hp.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) i).contDiff

private lemma contDiff_evalVec_real {m k : ℕ} (P : Fin m → MvPolynomial (Fin k) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞ω) (fun x : Fin k → ℝ ↦ fun i : Fin m ↦ MvPolynomial.eval x (P i)) :=
  contDiff_pi.mpr fun i ↦ contDiff_eval_real (P i)

private lemma hasFDerivAt_eval_real {k : ℕ} (p : MvPolynomial (Fin k) ℝ) (x : Fin k → ℝ) :
    HasFDerivAt (fun y : Fin k → ℝ ↦ MvPolynomial.eval y p)
      (∑ j : Fin k, (MvPolynomial.eval x (MvPolynomial.pderiv j p)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) j) x := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [MvPolynomial.pderiv_C] using hasFDerivAt_const a x
  | add p q hp hq =>
    have hsum : (∑ j : Fin k, (MvPolynomial.eval x (MvPolynomial.pderiv j (p + q))) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) j) =
        (∑ j : Fin k, (MvPolynomial.eval x (MvPolynomial.pderiv j p)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) j) +
        (∑ j : Fin k, (MvPolynomial.eval x (MvPolynomial.pderiv j q)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) j) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [map_add, add_smul]
    rw [hsum]; simpa only [map_add] using hp.fun_add hq
  | mul_X p i hp =>
    have hmul := hp.fun_mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) i).hasFDerivAt (x := x))
    rw [show (fun y : Fin k → ℝ ↦ MvPolynomial.eval y p *
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) i) y) =
        (fun y : Fin k → ℝ ↦ MvPolynomial.eval y (p * X i)) from funext fun _ ↦ by simp] at hmul
    convert hmul using 1; ext v
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, FunLike.coe_add, Pi.add_apply,
      MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.pderiv_X,
      Pi.single_apply, apply_ite (MvPolynomial.eval x), map_one, map_zero]
    have hsplit : ∑ j : Fin k, (MvPolynomial.eval x (MvPolynomial.pderiv j p) * x i +
        MvPolynomial.eval x p * if i = j then (1 : ℝ) else 0) * v j =
        (∑ j : Fin k, MvPolynomial.eval x (MvPolynomial.pderiv j p) * x i * v j) +
        (∑ j : Fin k, MvPolynomial.eval x p * (if i = j then (1 : ℝ) else 0) * v j) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsing : ∑ j : Fin k, MvPolynomial.eval x p * (if i = j then (1 : ℝ) else 0) * v j =
        MvPolynomial.eval x p * v i := by
      rw [Finset.sum_eq_single i (fun _ _ hji ↦ by simp [hji.symm])
        (fun h ↦ absurd (Finset.mem_univ i) h)]; simp
    rw [hsplit, hsing, Finset.mul_sum, add_comm]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma toLinearMap_fderiv_evalVec {m k : ℕ} (P : Fin m → MvPolynomial (Fin k) ℝ)
    (x : Fin k → ℝ) :
    (fderiv ℝ (fun y : Fin k → ℝ ↦ fun i : Fin m ↦ MvPolynomial.eval y (P i)) x).toLinearMap =
      Matrix.toLin' (TauCeti.jacobiMatrixAt P x) := by
  ext v i; rw [(hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_eval_real (P i) x).fderiv]
  simp [Matrix.mulVec, dotProduct]

private lemma bijective_fderiv_evalVec_iff_det_ne_zero {N : ℕ}
    (g : Fin N → MvPolynomial (Fin N) ℝ) (x : Fin N → ℝ) :
    Function.Bijective
      (fderiv ℝ (fun y : Fin N → ℝ ↦ fun i : Fin N ↦ MvPolynomial.eval y (g i)) x) ↔
      (TauCeti.jacobiMatrixAt g x).det ≠ 0 := by
  change Function.Bijective
    (fderiv ℝ (fun y : Fin N → ℝ ↦ fun i : Fin N ↦ MvPolynomial.eval y (g i)) x).toLinearMap ↔ _
  rw [toLinearMap_fderiv_evalVec g x, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  refine ⟨fun hbij ↦ Matrix.mulVec_surjective_iff_isUnit.mp fun w ↦ ?_, fun hu ↦ ⟨fun u v huv ↦ ?_,
    fun w ↦ ?_⟩⟩
  · obtain ⟨v, hv⟩ := hbij.2 w; exact ⟨v, by simpa [Matrix.toLin'_apply] using hv⟩
  · obtain ⟨B, hB⟩ := hu.exists_left_inv
    have hmul : (B * TauCeti.jacobiMatrixAt g x).mulVec (u - v) = 0 := by
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_sub,
        sub_eq_zero.mpr (by simpa [Matrix.toLin'_apply] using huv), Matrix.mulVec_zero]
    exact sub_eq_zero.mp (by simpa [hB] using hmul)
  · obtain ⟨B, hB⟩ := hu.exists_right_inv
    exact ⟨B.mulVec w, by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hB]⟩

private lemma totalDegree_pderiv_le {σ R : Type*} [CommRing R] (i : σ) (p : MvPolynomial σ R) :
    (MvPolynomial.pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  classical
  refine Finset.sup_le fun s hs ↦ ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hs
  have hne : p.coeff (s + Finsupp.single i 1) ≠ 0 := fun h0 ↦ hs (by simp [h0])
  have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
  have hsum : (s + Finsupp.single i 1).sum (fun _ e ↦ e) = s.sum (fun _ e ↦ e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
  omega

end SmoothEval

/-! ### Part 2: Effective Real Bézout Theorem for Nonsingular Zeros -/

section EffectiveRealBezout

private def homogenizePoly {N : ℕ} (E : ℕ) (p : MvPolynomial (Fin N) ℝ) :
    MvPolynomial (Fin (N + 1)) ℝ :=
  ∑ d ∈ p.support, C (p.coeff d) * X 0 ^ (E - d.sum (fun _ e ↦ e)) * ∏ i : Fin N, X i.succ ^ (d i)

private lemma isHomogeneous_homogenizePoly {N E : ℕ} {p : MvPolynomial (Fin N) ℝ}
    (hp : p.totalDegree ≤ E) : (homogenizePoly E p).IsHomogeneous E := by
  refine IsHomogeneous.sum _ _ _ fun d hd ↦ ?_
  have hd_le : d.sum (fun _ e ↦ e) ≤ E := (MvPolynomial.le_totalDegree hd).trans hp
  have hprod : (∏ i : Fin N, (X i.succ : MvPolynomial (Fin (N + 1)) ℝ) ^ (d i)).IsHomogeneous
      (d.sum (fun _ e ↦ e)) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    exact IsHomogeneous.prod _ _ _ fun i _ ↦ isHomogeneous_X_pow i.succ (d i)
  have h1 : (C (p.coeff d) * (X 0 : MvPolynomial (Fin (N + 1)) ℝ) ^
      (E - d.sum (fun _ e ↦ e))).IsHomogeneous (E - d.sum (fun _ e ↦ e)) := by
    simpa using (isHomogeneous_C (Fin (N + 1)) (p.coeff d)).mul
      (isHomogeneous_X_pow (0 : Fin (N + 1)) (E - d.sum (fun _ e ↦ e)))
  simpa [Nat.sub_add_cancel hd_le] using h1.mul hprod

private lemma eval_cons_one_homogenizePoly {N E : ℕ} (p : MvPolynomial (Fin N) ℝ)
    (x : Fin N → ℝ) :
    MvPolynomial.eval (Fin.cons (1 : ℝ) x) (homogenizePoly E p) = MvPolynomial.eval x p := by
  rw [homogenizePoly, map_sum, MvPolynomial.eval_eq']
  exact Finset.sum_congr rfl fun d _ ↦ by
    simp [map_mul, map_pow, map_prod, Fin.cons_zero, Fin.cons_succ]

private lemma homogenizePoly_mem_span_X_zero {N E : ℕ} {p : MvPolynomial (Fin N) ℝ}
    (hp : p.totalDegree < E) :
    homogenizePoly E p ∈
      Ideal.span ({X (0 : Fin (N + 1))} : Set (MvPolynomial (Fin (N + 1)) ℝ)) := by
  refine Ideal.sum_mem _ fun d hd ↦ ?_
  have hpos : 1 ≤ E - d.sum (fun _ e ↦ e) := by
    have := lt_of_le_of_lt (MvPolynomial.le_totalDegree hd) hp; omega
  have hpow : (X (0 : Fin (N + 1)) : MvPolynomial (Fin (N + 1)) ℝ) ^ (E - d.sum (fun _ e ↦ e)) =
      X 0 ^ (E - d.sum (fun _ e ↦ e) - 1) * X 0 := by rw [← pow_succ, Nat.sub_add_cancel hpos]
  rw [hpow, show C (p.coeff d) * (X 0 ^ (E - d.sum (fun _ e ↦ e) - 1) * X 0) *
      ∏ i : Fin N, X i.succ ^ (d i) = (C (p.coeff d) * X 0 ^ (E - d.sum (fun _ e ↦ e) - 1) *
        ∏ i : Fin N, X i.succ ^ (d i)) * X 0 by ring]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))

private lemma homogeneous_prime_le_ker_eval_zero_real {M : ℕ}
    {P : Ideal (MvPolynomial (Fin M) ℝ)}
    (hPHom : P.IsHomogeneous (homogeneousSubmodule (Fin M) ℝ)) (hPPrime : P.IsPrime) :
    P ≤ RingHom.ker (MvPolynomial.eval (0 : Fin M → ℝ)) := by
  intro f hf; rw [RingHom.mem_ker, eval_zero, constantCoeff_eq]
  have h0 := homogeneousComponent_mem_of_mem hPHom hf 0; rw [homogeneousComponent_zero] at h0
  by_contra hne; exact hPPrime.ne_top (Ideal.eq_top_of_isUnit_mem P h0 ((IsUnit.mk0 _ hne).map C))

private lemma eq_of_mem_idealZeroLocus_of_hilbertDim_zero {M deg : ℕ}
    {P : Ideal (MvPolynomial (Fin M) ℝ)}
    (hPHom : P.IsHomogeneous (homogeneousSubmodule (Fin M) ℝ))
    (hPPrime : P.IsPrime) (hPRel : ∃ i : Fin M, X i ∉ P) (hPDim : HasHilbertDimDeg P 0 deg)
    {p q : ℙ ℝ (Fin M → ℝ)}
    (hp : p ∈ Projectivization.idealZeroLocus P) (hq : q ∈ Projectivization.idealZeroLocus P) :
    p = q := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin M, p.rep j₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact p.rep_ne_zero (funext hall)
  let φ : MvPolynomial (Fin M) ℝ →ₐ[ℝ] Polynomial ℝ :=
    MvPolynomial.aeval fun j : Fin M ↦ Polynomial.C (p.rep j) * Polynomial.X
  let 𝔭 : Ideal (MvPolynomial (Fin M) ℝ) := RingHom.ker φ.toRingHom
  have h𝔭_prime : 𝔭.IsPrime := RingHom.ker_isPrime φ.toRingHom
  have hφ_hom : ∀ (d : ℕ) (F : MvPolynomial (Fin M) ℝ), F.IsHomogeneous d →
      φ F = Polynomial.C (MvPolynomial.eval p.rep F) * Polynomial.X ^ d := fun d F hF ↦ by
    rw [F.as_sum, map_sum, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_deg : ∑ x : Fin M, s x = d := by
      have hw := hF (MvPolynomial.mem_support_iff.mp hs)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hw; simpa using hw
    rw [MvPolynomial.monomial_eq, map_mul, map_mul, MvPolynomial.aeval_C, MvPolynomial.eval_C,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      map_prod, map_prod]
    simp only [map_pow, MvPolynomial.aeval_X, MvPolynomial.eval_X, φ, mul_pow,
      Finset.prod_mul_distrib, Polynomial.algebraMap_eq]
    rw [Finset.prod_pow_eq_pow_sum, hs_deg, map_mul, map_prod]; simp only [map_pow]; ring
  have hP_le_𝔭 : P ≤ 𝔭 := fun F hF ↦ by
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      ← DirectSum.sum_support_decompose (homogeneousSubmodule (Fin M) ℝ) F, map_sum]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    rw [hφ_hom d _ ((mem_homogeneousSubmodule d _).mp
      (Subtype.prop (DirectSum.decompose (homogeneousSubmodule (Fin M) ℝ) F d))),
      (Projectivization.mem_idealZeroLocus_iff_eval_rep hPHom p).mp hp _ (hPHom d hF),
      map_zero, zero_mul]
  let 𝔪 : Ideal (MvPolynomial (Fin M) ℝ) := RingHom.ker (MvPolynomial.eval (0 : Fin M → ℝ))
  have h𝔪_prime : 𝔪.IsPrime := RingHom.ker_isPrime _
  have hev0 : ∀ F, Polynomial.eval 0 (φ F) = MvPolynomial.eval (0 : Fin M → ℝ) F := fun F ↦ by
    induction F using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add a b ha hb => simp [map_add, ha, hb]
    | mul_X a i _ => simp [map_mul, φ]
  have h𝔭_le_𝔪 : 𝔭 ≤ 𝔪 := fun F hF ↦ by
    rw [RingHom.mem_ker, ← hev0 F, show φ F = 0 from hF, Polynomial.eval_zero]
  have h𝔭_lt_𝔪 : 𝔭 < 𝔪 := lt_of_le_of_ne h𝔭_le_𝔪 fun heq ↦ by
    have hX_in : (X j₀ : MvPolynomial (Fin M) ℝ) ∈ 𝔭 := heq ▸ (by simp [𝔪])
    have hc := congrArg (fun r : Polynomial ℝ ↦ r.coeff 1) (show φ (X j₀) = 0 from hX_in)
    simp [φ, hj₀] at hc
  have hP_eq_𝔭 : P = 𝔭 := le_antisymm hP_le_𝔭 <| by
    by_contra hnot
    have hP_lt_𝔭 : P < 𝔭 := lt_of_le_of_ne hP_le_𝔭 fun h ↦ hnot (h ▸ le_rfl)
    let mk := Ideal.Quotient.mk P
    have hcomap (Q : Ideal (MvPolynomial (Fin M) ℝ)) (hPQ : P ≤ Q) : (Q.map mk).comap mk = Q := by
      rw [Ideal.comap_map_of_surjective mk Ideal.Quotient.mk_surjective]
      exact (congrArg (Q ⊔ ·) (Ideal.mk_ker (I := P))).trans (sup_eq_left.mpr hPQ)
    have hmap_prime (Q : Ideal (MvPolynomial (Fin M) ℝ)) (hQ : Q.IsPrime) (hPQ : P ≤ Q) :
        (Q.map mk).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
    have h01 : (⊥ : Ideal (MvPolynomial (Fin M) ℝ ⧸ P)) < 𝔭.map mk :=
      lt_of_le_of_ne bot_le fun h ↦ hP_lt_𝔭.ne <|
        Ideal.mk_ker.symm.trans ((congrArg (Ideal.comap mk) h).trans (hcomap 𝔭 hP_le_𝔭))
    have h12 : 𝔭.map mk < 𝔪.map mk :=
      lt_of_le_of_ne (Ideal.map_mono h𝔭_le_𝔪) fun h ↦ h𝔭_lt_𝔪.ne <| by
        have := congrArg (Ideal.comap mk) h
        rwa [hcomap 𝔭 hP_le_𝔭, hcomap 𝔪 (hP_le_𝔭.trans h𝔭_le_𝔪)] at this
    have : IsDomain (MvPolynomial (Fin M) ℝ ⧸ P) := Ideal.Quotient.isDomain P
    let s : LTSeries (PrimeSpectrum (MvPolynomial (Fin M) ℝ ⧸ P)) :=
      { length := 2, step := fun i ↦ by fin_cases i <;> assumption
        toFun := ![⟨⊥, Ideal.isPrime_bot⟩, ⟨𝔭.map mk, hmap_prime 𝔭 h𝔭_prime hP_le_𝔭⟩,
          ⟨𝔪.map mk, hmap_prime 𝔪 h𝔪_prime (hP_le_𝔭.trans h𝔭_le_𝔪)⟩] }
    have hge : ((2 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin M) ℝ ⧸ P) :=
      le_iSup (fun t : LTSeries (PrimeSpectrum (MvPolynomial (Fin M) ℝ ⧸ P)) ↦
        (t.length : WithBot ℕ∞)) s
    rw [ringKrullDim_quotient_eq_hilbertDim_add_one hPHom hPPrime hPRel hPDim] at hge
    have h21 : 2 ≤ 0 + 1 := by exact_mod_cast hge
    omega
  have hprop : ∀ k : Fin M, p.rep j₀ * q.rep k = p.rep k * q.rep j₀ := fun k ↦ by
    let L : MvPolynomial (Fin M) ℝ := C (p.rep j₀) * X k - C (p.rep k) * X j₀
    have hL_in : L ∈ P := by
      rw [hP_eq_𝔭, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      simp only [L, map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Polynomial.algebraMap_eq, φ]; ring
    simpa [L, sub_eq_zero] using
      (Projectivization.mem_idealZeroLocus_iff_eval_rep hPHom q).mp hq L hL_in
  have hqj0 : q.rep j₀ ≠ 0 := fun h0 ↦ q.rep_ne_zero <| funext fun k ↦ by
    have hk := hprop k; rw [h0, mul_zero] at hk; exact (mul_eq_zero.mp hk).resolve_left hj₀
  rw [← p.mk_rep, ← q.mk_rep, Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 (p.rep j₀ / q.rep j₀) (div_ne_zero hj₀ hqj0), funext fun k ↦ ?_⟩
  change (p.rep j₀ / q.rep j₀) * q.rep k = p.rep k
  rw [div_mul_eq_mul_div, hprop k, mul_div_cancel_right₀ _ hqj0]

private lemma not_exists_relevant_prime_dim_ge_one {N D : ℕ}
    {g : Fin N → MvPolynomial (Fin N) ℝ} (hg : ∀ i, (g i).totalDegree ≤ D) {η : ℝ} (hη : η ≠ 0) :
    let Gtilde : Fin N → MvPolynomial (Fin (N + 1)) ℝ :=
      fun i ↦ homogenizePoly (D + 1) (g i) + C η * X i.succ ^ (D + 1)
    ∀ (Q : Ideal (MvPolynomial (Fin (N + 1)) ℝ)) (m deg : ℕ),
      Q.IsHomogeneous (homogeneousSubmodule (Fin (N + 1)) ℝ) → Q.IsPrime →
      (∃ j : Fin (N + 1), X j ∉ Q) → HasHilbertDimDeg Q m deg → 1 ≤ m →
      (∀ i : Fin N, Gtilde i ∈ Q) → False := by
  intro Gtilde Q m deg hQHom hQPrime hQRel hQDim hm hGmem
  have hcontrad : ∀ (P : Ideal (MvPolynomial (Fin (N + 1)) ℝ)), P.IsPrime →
      (∃ j : Fin (N + 1), X j ∉ P) → X (0 : Fin (N + 1)) ∈ P →
      (∀ i : Fin N, Gtilde i ∈ P) → False := fun P hPPrime ⟨j, hj⟩ hX0 hPG ↦ by
    refine Fin.cases (motive := fun j ↦ X j ∉ P → False) (fun h ↦ h hX0) (fun i hi ↦ ?_) j hj
    have hhom_in : homogenizePoly (D + 1) (g i) ∈ P :=
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hX0))
        (homogenizePoly_mem_span_X_zero (Nat.lt_succ_of_le (hg i)))
    have hpow_in : (X i.succ : MvPolynomial (Fin (N + 1)) ℝ) ^ (D + 1) ∈ P := by
      have := Ideal.mul_mem_left P (C η⁻¹) (by simpa [Gtilde] using P.sub_mem (hPG i) hhom_in)
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hη, map_one, one_mul] at this
    exact hi (hPPrime.mem_of_pow_mem (D + 1) hpow_in)
  by_cases hX0 : X (0 : Fin (N + 1)) ∈ Q
  · exact hcontrad Q hQPrime hQRel hX0 hGmem
  · obtain ⟨Pset, _, _, hmem_Pset, hPinfo, -, -⟩ := exists_minimalPrimes_bezout_decomp
      hQHom hQPrime hQRel hQDim hm (isHomogeneous_X ℝ (0 : Fin (N + 1))) hX0
    let 𝔪 : Ideal (MvPolynomial (Fin (N + 1)) ℝ) :=
      RingHom.ker (MvPolynomial.eval (0 : Fin (N + 1) → ℝ))
    have : 𝔪.IsPrime := RingHom.ker_isPrime _
    have hX0_mem : (X (0 : Fin (N + 1)) : MvPolynomial (Fin (N + 1)) ℝ) ∈ 𝔪 := by simp [𝔪]
    obtain ⟨P, hPmin, -⟩ := Ideal.exists_minimalPrimes_le (sup_le
      (homogeneous_prime_le_ker_eval_zero_real hQHom hQPrime)
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hX0_mem)))
    obtain ⟨_, hPPrime, hPRel, hQP, hX0P, -⟩ := hPinfo P (hmem_Pset P hPmin)
    exact hcontrad P hPPrime hPRel hX0P (fun i ↦ hQP (hGmem i))

private lemma gtilde_notMem_of_hilbertDim {N D : ℕ}
    {g : Fin N → MvPolynomial (Fin N) ℝ} (hg : ∀ i, (g i).totalDegree ≤ D) {η : ℝ} (hη : η ≠ 0) :
    let Gtilde : Fin N → MvPolynomial (Fin (N + 1)) ℝ :=
      fun i ↦ homogenizePoly (D + 1) (g i) + C η * X i.succ ^ (D + 1)
    ∀ (l : ℕ) (hl : l < N) (P : Ideal (MvPolynomial (Fin (N + 1)) ℝ)) (m deg : ℕ),
      P.IsHomogeneous (homogeneousSubmodule (Fin (N + 1)) ℝ) → P.IsPrime →
      (∃ j : Fin (N + 1), X j ∉ P) → HasHilbertDimDeg P m deg →
      (∀ i : Fin N, i.val < l → Gtilde i ∈ P) → N ≤ m + l → Gtilde ⟨l, hl⟩ ∉ P := by
  intro Gtilde
  have hGhom : ∀ i : Fin N, (Gtilde i).IsHomogeneous (D + 1) := fun i ↦
    (isHomogeneous_homogenizePoly ((hg i).trans (Nat.le_succ D))).add
      (by simpa using (isHomogeneous_C (Fin (N + 1)) η).mul (isHomogeneous_X_pow i.succ (D + 1)))
  have hG_mem_𝔪 : ∀ i : Fin N, Gtilde i ∈ RingHom.ker (MvPolynomial.eval (0 : Fin (N + 1) → ℝ)) :=
    fun i ↦ by
      rw [RingHom.mem_ker]
      simpa [zero_pow (Nat.succ_ne_zero D)] using (hGhom i).eval_smul (0 : ℝ) (0 : Fin (N + 1) → ℝ)
  have hslice : ∀ (rem r : ℕ), r + rem = N →
      ∀ (Q : Ideal (MvPolynomial (Fin (N + 1)) ℝ)) (m deg : ℕ),
        Q.IsHomogeneous (homogeneousSubmodule (Fin (N + 1)) ℝ) → Q.IsPrime →
        (∃ j : Fin (N + 1), X j ∉ Q) → HasHilbertDimDeg Q m deg →
        (∀ i : Fin N, i.val < r → Gtilde i ∈ Q) → N + 1 ≤ m + r → False := by
    intro rem; induction rem with
    | zero =>
      intro r hr Q m deg hQHom hQPrime hQRel hQDim hQmem hmr
      exact not_exists_relevant_prime_dim_ge_one hg hη Q m deg hQHom hQPrime hQRel hQDim
        (by omega) (fun i ↦ hQmem i (by omega))
    | succ rem ih =>
      intro r hr Q m deg hQHom hQPrime hQRel hQDim hQmem hmr
      have hrN : r < N := by omega
      by_cases hGr : Gtilde ⟨r, hrN⟩ ∈ Q
      · refine ih (r + 1) (by omega) Q m deg hQHom hQPrime hQRel hQDim (fun i hi ↦ ?_) (by omega)
        exact (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (hQmem i) fun heq ↦
          (Fin.ext heq : i = ⟨r, hrN⟩) ▸ hGr
      · obtain ⟨Pset, degOf, _, hmem_Pset, hPinfo, -, -⟩ := exists_minimalPrimes_bezout_decomp
          hQHom hQPrime hQRel hQDim (by omega) (hGhom ⟨r, hrN⟩) hGr
        have : (RingHom.ker (MvPolynomial.eval (0 : Fin (N + 1) → ℝ))).IsPrime :=
          RingHom.ker_isPrime _
        obtain ⟨Q', hQ'min, -⟩ := Ideal.exists_minimalPrimes_le (sup_le
          (homogeneous_prime_le_ker_eval_zero_real hQHom hQPrime)
          (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hG_mem_𝔪 ⟨r, hrN⟩))))
        obtain ⟨hQ'Hom, hQ'Prime, hQ'Rel, hQQ', hGrQ', hQ'Dim⟩ := hPinfo Q' (hmem_Pset Q' hQ'min)
        refine ih (r + 1) (by omega) Q' (m - 1) (degOf Q') hQ'Hom hQ'Prime hQ'Rel hQ'Dim
          (fun i hi ↦ ?_) (by omega)
        exact (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (fun hlt ↦ hQQ' (hQmem i hlt)) fun heq ↦
          (Fin.ext heq : i = ⟨r, hrN⟩) ▸ hGrQ'
  intro l hl P m deg hPHom hPPrime hPRel hPDim hPmem hml hGl
  refine hslice (N - (l + 1)) (l + 1) (by omega) P m deg hPHom hPPrime hPRel hPDim
    (fun i hi ↦ ?_) (by omega)
  exact (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (hPmem i) fun heq ↦ (Fin.ext heq : i = ⟨l, hl⟩) ▸ hGl

private lemma bezout_proj_card_le {N D : ℕ}
    {g : Fin N → MvPolynomial (Fin N) ℝ} (hg : ∀ i, (g i).totalDegree ≤ D)
    {η : ℝ} (hη : η ≠ 0) (Z : Finset (ℙ ℝ (Fin (N + 1) → ℝ)))
    (hZ : ∀ p ∈ Z, ∀ i : Fin N,
      MvPolynomial.eval p.rep (homogenizePoly (D + 1) (g i) + C η * X i.succ ^ (D + 1)) = 0) :
    Z.card ≤ (D + 1) ^ N := by
  classical
  let Gtilde : Fin N → MvPolynomial (Fin (N + 1)) ℝ :=
    fun i ↦ homogenizePoly (D + 1) (g i) + C η * X i.succ ^ (D + 1)
  have hGhom : ∀ i : Fin N, (Gtilde i).IsHomogeneous (D + 1) := fun i ↦
    (isHomogeneous_homogenizePoly ((hg i).trans (Nat.le_succ D))).add
      (by simpa using (isHomogeneous_C (Fin (N + 1)) η).mul (isHomogeneous_X_pow i.succ (D + 1)))
  have hind : ∀ l ≤ N, ∃ (Pset : Finset (Ideal (MvPolynomial (Fin (N + 1)) ℝ)))
      (degOf : Ideal (MvPolynomial (Fin (N + 1)) ℝ) → ℕ),
      (∀ P ∈ Pset, P.IsHomogeneous (homogeneousSubmodule (Fin (N + 1)) ℝ) ∧ P.IsPrime ∧
        (∃ j : Fin (N + 1), X j ∉ P) ∧ (∀ i : Fin N, i.val < l → Gtilde i ∈ P) ∧
        HasHilbertDimDeg P (N - l) (degOf P)) ∧
      (∑ P ∈ Pset, degOf P) ≤ (D + 1) ^ l ∧
      ∀ p : ℙ ℝ (Fin (N + 1) → ℝ),
        (∀ i : Fin N, i.val < l → MvPolynomial.eval p.rep (Gtilde i) = 0) →
        ∃ P ∈ Pset, p ∈ Projectivization.idealZeroLocus P := by
    intro l; induction l with
    | zero =>
      intro _; refine ⟨{⊥}, fun _ ↦ 1, fun P hP ↦ ?_, by simp,
        fun p _ ↦ ⟨⊥, Finset.mem_singleton_self _, by simp⟩⟩
      rw [Finset.mem_singleton.mp hP]
      exact ⟨fun d x hmem ↦ by rw [Ideal.mem_bot.mp hmem]; simp, Ideal.isPrime_bot,
        ⟨0, by simp [MvPolynomial.X_ne_zero]⟩, fun i hi ↦ absurd hi (Nat.not_lt_zero _),
        by simpa using hasHilbertDimDeg_bot_fin ℝ (M := N + 1) (Nat.succ_pos N)⟩
    | succ l ih =>
      intro hl; obtain ⟨Pset, degOf, hPinfo, hsum, hcover⟩ := ih (Nat.le_of_succ_le hl)
      have hdecomp : ∀ P ∈ Pset, ∃ (Qset : Finset (Ideal (MvPolynomial (Fin (N + 1)) ℝ)))
          (dQ : Ideal (MvPolynomial (Fin (N + 1)) ℝ) → ℕ),
          (∀ Q ∈ Qset, Q.IsHomogeneous (homogeneousSubmodule (Fin (N + 1)) ℝ) ∧ Q.IsPrime ∧
            (∃ j : Fin (N + 1), X j ∉ Q) ∧ P ≤ Q ∧ Gtilde ⟨l, hl⟩ ∈ Q ∧
            HasHilbertDimDeg Q (N - (l + 1)) (dQ Q)) ∧
          (∑ Q ∈ Qset, dQ Q) ≤ degOf P * (D + 1) ∧
          ∀ p : ℙ ℝ (Fin (N + 1) → ℝ), p ∈ Projectivization.idealZeroLocus P →
            MvPolynomial.eval p.rep (Gtilde ⟨l, hl⟩) = 0 →
            ∃ Q ∈ Qset, p ∈ Projectivization.idealZeroLocus Q := fun P hP ↦ by
        obtain ⟨hPHom, hPPrime, hPRel, hPmem, hPDim⟩ := hPinfo P hP
        obtain ⟨Qset, dQ, _, _, hQinfo, hQsum, hQcov⟩ := exists_minimalPrimes_bezout_decomp
          hPHom hPPrime hPRel hPDim (by omega) (hGhom ⟨l, hl⟩)
          (gtilde_notMem_of_hilbertDim hg hη l hl P (N - l) (degOf P) hPHom hPPrime hPRel hPDim
            hPmem (by omega))
        refine ⟨Qset, dQ, fun Q hQ ↦ ?_, hQsum, hQcov⟩
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hQinfo Q hQ
        exact ⟨h1, h2, h3, h4, h5, by rwa [Nat.sub_sub] at h6⟩
      choose QsetOf dQOf hQinfoOf hQsumOf hQcovOf using hdecomp
      let Pset1 := Pset.attach.biUnion fun P ↦ QsetOf P.1 P.2
      let degOf1 : Ideal (MvPolynomial (Fin (N + 1)) ℝ) → ℕ := fun Q ↦
        if h : ∃ d, HasHilbertDimDeg Q (N - (l + 1)) d then h.choose else 0
      have hQinfo1 : ∀ Q ∈ Pset1,
          Q.IsHomogeneous (homogeneousSubmodule (Fin (N + 1)) ℝ) ∧ Q.IsPrime ∧
          (∃ j : Fin (N + 1), X j ∉ Q) ∧ (∀ i : Fin N, i.val < l + 1 → Gtilde i ∈ Q) ∧
          HasHilbertDimDeg Q (N - (l + 1)) (degOf1 Q) := fun Q hQ ↦ by
        obtain ⟨⟨P, hP⟩, -, hQP⟩ := Finset.mem_biUnion.mp hQ
        obtain ⟨h1, h2, h3, hPQ, hGlQ, hQDim⟩ := hQinfoOf P hP Q hQP
        have hex : ∃ d, HasHilbertDimDeg Q (N - (l + 1)) d := ⟨_, hQDim⟩
        refine ⟨h1, h2, h3, fun i hi ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim
          (fun hlt ↦ hPQ ((hPinfo P hP).2.2.2.1 i hlt))
          (fun heq ↦ (Fin.ext heq : i = ⟨l, hl⟩) ▸ hGlQ),
          by simp only [degOf1, hex, ↓reduceDIte]; exact hex.choose_spec⟩
      have hbiUnion_le : (∑ Q ∈ Pset1, degOf1 Q) ≤
          ∑ P ∈ Pset.attach, ∑ Q ∈ QsetOf P.1 P.2, degOf1 Q := by
        change (∑ Q ∈ Pset.attach.biUnion (fun P ↦ QsetOf P.1 P.2), degOf1 Q) ≤ _
        induction Pset.attach using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          have hu := Finset.sum_union_inter (s₁ := QsetOf a.1 a.2)
            (s₂ := s.biUnion fun P ↦ QsetOf P.1 P.2) (f := degOf1); omega
      have hsum1 : (∑ Q ∈ Pset1, degOf1 Q) ≤ (D + 1) ^ (l + 1) := calc
        ∑ Q ∈ Pset1, degOf1 Q
          ≤ ∑ P ∈ Pset.attach, ∑ Q ∈ QsetOf P.1 P.2, degOf1 Q := hbiUnion_le
        _ = ∑ P ∈ Pset.attach, ∑ Q ∈ QsetOf P.1 P.2, dQOf P.1 P.2 Q :=
            Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun Q hQ ↦
              (hQinfo1 Q (Finset.mem_biUnion.mpr ⟨P, Finset.mem_attach _ _, hQ⟩)).2.2.2.2.deg_eq
                (hQinfoOf P.1 P.2 Q hQ).2.2.2.2.2
        _ ≤ ∑ P ∈ Pset.attach, degOf P.1 * (D + 1) := Finset.sum_le_sum fun P _ ↦ hQsumOf P.1 P.2
        _ = (∑ P ∈ Pset, degOf P) * (D + 1) :=
            (Finset.sum_attach Pset (fun P ↦ degOf P * (D + 1))).trans (Finset.sum_mul _ _ _).symm
        _ ≤ (D + 1) ^ (l + 1) := (Nat.mul_le_mul_right _ hsum).trans_eq (pow_succ _ _).symm
      refine ⟨Pset1, degOf1, hQinfo1, hsum1, fun p hp ↦ ?_⟩
      obtain ⟨P, hP, hpP⟩ := hcover p fun i hi ↦ hp i (Nat.lt_succ_of_lt hi)
      obtain ⟨Q, hQ, hpQ⟩ := hQcovOf P hP p hpP (hp ⟨l, hl⟩ (Nat.lt_succ_self l))
      exact ⟨Q, Finset.mem_biUnion.mpr ⟨⟨P, hP⟩, Finset.mem_attach _ _, hQ⟩, hpQ⟩
  obtain ⟨Pset, degOf, hPinfo, hsum, hcover⟩ := hind N le_rfl
  choose pick hpickP hpickZ using fun p (hp : p ∈ Z) ↦ hcover p fun i _ ↦ hZ p hp i
  have hcard_le : Z.attach.card ≤ Pset.card := Finset.card_le_card_of_injOn
    (fun p ↦ pick p.1 p.2) (fun p _ ↦ Finset.mem_coe.mpr (hpickP p.1 p.2))
    fun p₁ _ p₂ _ heq ↦ Subtype.ext <| by
      dsimp only at heq; obtain ⟨hHom, hPrime, hRel, -, hDim⟩ := hPinfo _ (hpickP p₁.1 p₁.2)
      rw [Nat.sub_self] at hDim
      exact eq_of_mem_idealZeroLocus_of_hilbertDim_zero hHom hPrime hRel hDim
        (hpickZ p₁.1 p₁.2) (heq ▸ hpickZ p₂.1 p₂.2)
  rw [Finset.card_attach] at hcard_le
  exact hcard_le.trans <| (by simp : Pset.card = ∑ _P ∈ Pset, 1).trans_le <|
    (Finset.sum_le_sum fun P hP ↦ (hPinfo P hP).2.2.2.2.one_le_deg).trans hsum

private lemma exists_local_perturbed_zero {N D : ℕ}
    (g : Fin N → MvPolynomial (Fin N) ℝ) {p : Fin N → ℝ}
    (hp0 : ∀ i : Fin N, MvPolynomial.eval p (g i) = 0)
    (hdet : (TauCeti.jacobiMatrixAt g p).det ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∃ δ > (0 : ℝ), ∀ η : ℝ, |η| < δ → ∃ q : Fin N → ℝ, dist q p < r ∧
      ∀ i : Fin N, MvPolynomial.eval q (g i) + η * (q i) ^ (D + 1) = 0 := by
  let f : (Fin N → ℝ) → (Fin N → ℝ) := fun x i ↦ MvPolynomial.eval x (g i)
  let h : (Fin N → ℝ) → (Fin N → ℝ) := fun x i ↦ (x i) ^ (D + 1)
  let F : ℝ × (Fin N → ℝ) → ℝ × (Fin N → ℝ) := fun z ↦ (z.1, f z.2 + z.1 • h z.2)
  have hh_smooth : ContDiff ℝ (⊤ : ℕ∞ω) h := contDiff_pi.mpr fun i ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).contDiff).pow (D + 1)
  have hF_smooth : ContDiff ℝ (⊤ : ℕ∞ω) F := contDiff_fst.prodMk
    (((contDiff_evalVec_real g).comp contDiff_snd).add
      (contDiff_fst.smul (hh_smooth.comp contDiff_snd)))
  let A : (Fin N → ℝ) ≃L[ℝ] (Fin N → ℝ) := (LinearEquiv.ofBijective (fderiv ℝ f p).toLinearMap
    ((bijective_fderiv_evalVec_iff_det_ne_zero g p).mpr hdet)).toContinuousLinearEquiv
  let L : (ℝ × (Fin N → ℝ)) ≃L[ℝ] (ℝ × (Fin N → ℝ)) :=
    { toFun := fun v ↦ (v.1, A v.2 + v.1 • h p), invFun := fun w ↦ (w.1, A.symm (w.2 - w.1 • h p))
      left_inv := fun v ↦ by ext <;> simp
      right_inv := fun w ↦ by ext <;> simp
      map_add' := fun u v ↦ by ext <;> simp [add_smul]; abel
      map_smul' := fun c v ↦ by ext <;> simp [mul_smul]
      continuous_toFun := continuous_fst.prodMk
        ((A.continuous.comp continuous_snd).add (continuous_fst.smul continuous_const))
      continuous_invFun := continuous_fst.prodMk
        (A.symm.continuous.comp (continuous_snd.sub (continuous_fst.smul continuous_const))) }
  have hF_fderiv : HasFDerivAt F (L : ℝ × (Fin N → ℝ) →L[ℝ] ℝ × (Fin N → ℝ)) (0, p) := by
    have hf' : HasFDerivAt (fun z : ℝ × (Fin N → ℝ) ↦ f z.2)
        ((fderiv ℝ f p).comp (ContinuousLinearMap.snd ℝ ℝ (Fin N → ℝ))) (0, p) := by
      simpa [Function.comp_def] using
        ((contDiff_evalVec_real g).differentiable (by simp) p).hasFDerivAt.comp (0, p)
          (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), p)))
    have hh' : HasFDerivAt (fun z : ℝ × (Fin N → ℝ) ↦ h z.2)
        ((fderiv ℝ h p).comp (ContinuousLinearMap.snd ℝ ℝ (Fin N → ℝ))) (0, p) := by
      simpa [Function.comp_def] using
        (hh_smooth.differentiable (by simp) p).hasFDerivAt.comp (0, p)
          (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), p)))
    have hcomb := (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), p))).prodMk
      (hf'.fun_add ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), p))).fun_smul hh'))
    have hLeq : (L : ℝ × (Fin N → ℝ) →L[ℝ] ℝ × (Fin N → ℝ)) =
        (ContinuousLinearMap.fst ℝ ℝ (Fin N → ℝ)).prod
          ((fderiv ℝ f p).comp (ContinuousLinearMap.snd ℝ ℝ (Fin N → ℝ)) +
            ((0 : ℝ) • ((fderiv ℝ h p).comp (ContinuousLinearMap.snd ℝ ℝ (Fin N → ℝ))) +
              (ContinuousLinearMap.fst ℝ ℝ (Fin N → ℝ)).smulRight (h p))) :=
      ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ by simp [L, A])
    rwa [hLeq]
  have hF_strict : HasStrictFDerivAt F (L : ℝ × (Fin N → ℝ) →L[ℝ] ℝ × (Fin N → ℝ)) (0, p) := by
    have hsf := (hF_smooth.contDiffAt (x := (0, p))).hasStrictFDerivAt_fderiv (by simp)
    rwa [hF_fderiv.fderiv] at hsf
  have hF0 : F (0, p) = (0, 0) := Prod.ext rfl (funext fun i ↦ by simp [F, f, hp0])
  have hnear : ∀ᶠ y in 𝓝 ((0 : ℝ), (0 : Fin N → ℝ)),
      F (hF_strict.localInverse F L (0, p) y) = y ∧
        dist (hF_strict.localInverse F L (0, p) y).2 p < r :=
    (hF0 ▸ hF_strict.eventually_right_inverse).and ((hF0 ▸ hF_strict.localInverse_tendsto)
      (continuous_snd.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds p hr)))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨δ, hδ, fun η hη ↦ ?_⟩
  obtain ⟨hinv, hdist⟩ := hball (show ((η : ℝ), (0 : Fin N → ℝ)) ∈ Metric.ball (0, 0) δ by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, dist_self]; exact max_lt hη hδ)
  refine ⟨(hF_strict.localInverse F L (0, p) (η, 0)).2, hdist, fun i ↦ ?_⟩
  have hfst : (hF_strict.localInverse F L (0, p) (η, 0)).1 = η := congrArg Prod.fst hinv
  have hsnd := congrFun (congrArg Prod.snd hinv) i
  simp only [F, f, h, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hsnd
  rwa [hfst] at hsnd

private def toProjAffine {N : ℕ} (x : Fin N → ℝ) : ℙ ℝ (Fin (N + 1) → ℝ) :=
  Projectivization.mk ℝ (Fin.cons (1 : ℝ) x) fun h0 ↦ by simpa using congrFun h0 0

private lemma toProjAffine_injective {N : ℕ} :
    Function.Injective (@toProjAffine N) := fun _ _ h ↦ by
  obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff ℝ _ _ _ _).mp h
  have hu0 : (u : ℝ) = 1 := by simpa [Units.smul_def] using congrFun hu 0
  exact funext fun i ↦ by simpa [Units.smul_def, hu0] using (congrFun hu i.succ).symm

private lemma eval_rep_toProjAffine_eq_zero {N E : ℕ} {P : MvPolynomial (Fin (N + 1)) ℝ}
    (hP : P.IsHomogeneous E) {x : Fin N → ℝ} (hx : MvPolynomial.eval (Fin.cons (1 : ℝ) x) P = 0) :
    MvPolynomial.eval (toProjAffine x).rep P = 0 := by
  obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff ℝ _ _ _ _).mp (toProjAffine x).mk_rep
  rw [← hu, Units.smul_def, hP.eval_smul, hx, mul_zero]

/-- **Effective Real Bézout Theorem for Nonsingular Zeros**: a square polynomial system
`g : Fin N → MvPolynomial (Fin N) ℝ` with `∀ i, (g i).totalDegree ≤ D` has at most
`(D + 1) ^ N` nonsingular real zeros. -/
theorem card_nonsingular_zeros_le {N D : ℕ}
    (g : Fin N → MvPolynomial (Fin N) ℝ) (hg : ∀ i, (g i).totalDegree ≤ D)
    (S : Finset (Fin N → ℝ))
    (hS : ∀ p ∈ S, (∀ i : Fin N, MvPolynomial.eval p (g i) = 0) ∧
      (TauCeti.jacobiMatrixAt g p).det ≠ 0) :
    S.card ≤ (D + 1) ^ N := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  obtain ⟨r₀, hr₀_pos, hr₀_le⟩ :
      ∃ r₀ > (0 : ℝ), ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ ≠ p₂ → 2 * r₀ ≤ dist p₁ p₂ := by
    by_cases hne : S.offDiag.Nonempty
    · let dists : Finset ℝ := S.offDiag.image fun uv ↦ dist uv.1 uv.2
      refine ⟨dists.min' (hne.image _) / 2, half_pos ?_, fun p₁ hp₁ p₂ hp₂ hne' ↦ ?_⟩
      · obtain ⟨uv, huv, heq⟩ := Finset.mem_image.mp (Finset.min'_mem dists (hne.image _))
        exact heq ▸ dist_pos.mpr (Finset.mem_offDiag.mp huv).2.2
      · linarith [Finset.min'_le dists (dist p₁ p₂)
          (Finset.mem_image.mpr ⟨(p₁, p₂), Finset.mem_offDiag.mpr ⟨hp₁, hp₂, hne'⟩, rfl⟩)]
    · exact ⟨1, one_pos, fun p₁ hp₁ p₂ hp₂ hne' ↦
        absurd ⟨(p₁, p₂), Finset.mem_offDiag.mpr ⟨hp₁, hp₂, hne'⟩⟩ hne⟩
  choose δOf hδ_pos hδ_spec using fun p (hp : p ∈ S) ↦
    exists_local_perturbed_zero (D := D) g (hS p hp).1 (hS p hp).2 hr₀_pos
  let δs : Finset ℝ := S.attach.image fun p ↦ δOf p.1 p.2
  have hδs_ne : δs.Nonempty := hSne.attach.image _
  set η : ℝ := δs.min' hδs_ne / 2 with hη_def
  have hη_pos : 0 < η := half_pos <| by
    obtain ⟨p, -, heq⟩ := Finset.mem_image.mp (Finset.min'_mem δs hδs_ne)
    exact heq ▸ hδ_pos p.1 p.2
  choose qOf hq_dist hq_zero using fun p (hp : p ∈ S) ↦ hδ_spec p hp η <| by
    have := Finset.min'_le δs (δOf p hp)
      (Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩)
    rw [abs_of_pos hη_pos, hη_def]; linarith [hδ_pos p hp]
  let Z : Finset (ℙ ℝ (Fin (N + 1) → ℝ)) := S.attach.image fun p ↦ toProjAffine (qOf p.1 p.2)
  have hcard_eq : Z.card = S.card := by
    rw [← Finset.card_attach (s := S)]
    refine Finset.card_image_of_injOn fun p₁ _ p₂ _ heq ↦ Subtype.ext ?_
    by_contra hne
    have h1 := hq_dist p₁.1 p₁.2; rw [toProjAffine_injective heq] at h1
    linarith [hq_dist p₂.1 p₂.2, dist_triangle_left p₁.1 p₂.1 (qOf p₂.1 p₂.2),
      hr₀_le p₁.1 p₁.2 p₂.1 p₂.2 hne]
  rw [← hcard_eq]
  refine bezout_proj_card_le hg hη_pos.ne' Z fun z hz i ↦ ?_
  obtain ⟨⟨p, hp⟩, -, rfl⟩ := Finset.mem_image.mp hz
  have hGhom : (homogenizePoly (D + 1) (g i) + C η * X i.succ ^ (D + 1)).IsHomogeneous (D + 1) :=
    (isHomogeneous_homogenizePoly ((hg i).trans (Nat.le_succ D))).add
      (by simpa using (isHomogeneous_C (Fin (N + 1)) η).mul (isHomogeneous_X_pow i.succ (D + 1)))
  refine eval_rep_toProjAffine_eq_zero hGhom ?_
  rw [map_add, eval_cons_one_homogenizePoly]
  simpa [map_mul, map_pow, Fin.cons_succ] using hq_zero p hp i

end EffectiveRealBezout

/-! ### Part 3: Polynomial Sign-Pattern Bounds (Milnor–Thom / Warren) -/

section SignPatternBound

private lemma totalDegree_prod_le {σ ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℝ) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private lemma totalDegree_finset_sum_le {σ ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℝ)
    {D : ℕ} (h : ∀ i ∈ s, (f i).totalDegree ≤ D) : (∑ i ∈ s, f i).totalDegree ≤ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]; exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

/-- **Milnor–Thom / Warren Polynomial Sign-Pattern Bound**: for any `P : Fin m → MvPolynomial
(Fin k) ℝ` with `∀ i, (P i).totalDegree ≤ d`, the number of strict threshold sign patterns
`fun i ↦ decide (0 < eval θ (P i))` over `θ : Fin k → ℝ` is at most `(2 * m * d + 3) ^ k`. -/
theorem card_signPatterns_le_mul_pow {m k d : ℕ}
    (P : Fin m → MvPolynomial (Fin k) ℝ) (hP : ∀ i : Fin m, (P i).totalDegree ≤ d) :
    (signPatterns P).card ≤ (2 * m * d + 3) ^ k := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hsub : (signPatterns P).card ≤ 1 := Finset.card_le_one.mpr fun γ₁ hγ₁ γ₂ hγ₂ ↦ by
      obtain ⟨θ₁, hθ₁⟩ := mem_signPatterns_iff.mp hγ₁
      obtain ⟨θ₂, hθ₂⟩ := mem_signPatterns_iff.mp hγ₂
      rw [Subsingleton.elim θ₁ θ₂] at hθ₁; exact funext fun i ↦ (hθ₁ i).symm.trans (hθ₂ i)
    simpa using hsub
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact (card_signPatterns_le_two_pow P).trans (by simpa using Nat.one_le_pow k 3 (by omega))
  choose θOf hθOf using fun γ (hγ : γ ∈ signPatterns P) ↦ mem_signPatterns_iff.mp hγ
  obtain ⟨ε, hε_pos, hε_sep⟩ : ∃ ε > (0 : ℝ), ∀ γ (hγ : γ ∈ signPatterns P) (i : Fin m),
      MvPolynomial.eval (θOf γ hγ) (P i) ≠ ε ∧
        (0 < MvPolynomial.eval (θOf γ hγ) (P i) ↔ ε < MvPolynomial.eval (θOf γ hγ) (P i)) := by
    let posSet : Finset ℝ := ((signPatterns P).attach.product Finset.univ).biUnion fun p ↦
      if 0 < MvPolynomial.eval (θOf p.1.1 p.1.2) (P p.2) then
        {MvPolynomial.eval (θOf p.1.1 p.1.2) (P p.2)} else ∅
    by_cases hne : posSet.Nonempty
    · have hmin_pos : 0 < posSet.min' hne := by
        obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp (Finset.min'_mem posSet hne)
        split_ifs at hp with hpos
        exacts [(Finset.mem_singleton.mp hp).symm ▸ hpos, by simp at hp]
      refine ⟨posSet.min' hne / 2, half_pos hmin_pos, fun γ hγ i ↦ ?_⟩
      by_cases hpos : 0 < MvPolynomial.eval (θOf γ hγ) (P i)
      · have hle := Finset.min'_le posSet (MvPolynomial.eval (θOf γ hγ) (P i))
          (Finset.mem_biUnion.mpr ⟨(⟨γ, hγ⟩, i),
            Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩, by simp [hpos]⟩)
        exact ⟨by linarith, ⟨fun _ ↦ by linarith, fun _ ↦ hpos⟩⟩
      · exact ⟨by linarith, ⟨fun h ↦ absurd h hpos, fun h ↦ by linarith⟩⟩
    · refine ⟨1, one_pos, fun γ hγ i ↦ ?_⟩
      have hn : ¬ 0 < MvPolynomial.eval (θOf γ hγ) (P i) := fun hpos ↦ hne
        ⟨MvPolynomial.eval (θOf γ hγ) (P i), Finset.mem_biUnion.mpr ⟨(⟨γ, hγ⟩, i),
          Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩, by simp [hpos]⟩⟩
      exact ⟨by linarith, ⟨fun h ↦ absurd h hn, fun h ↦ by linarith⟩⟩
  let distSq : (Fin k → ℝ) → ℝ := fun x ↦ ∑ l : Fin k, (x l) ^ 2
  let radii : Finset ℝ := (signPatterns P).attach.image fun γ ↦ distSq (θOf γ.1 γ.2)
  have hradii_ne : radii.Nonempty := (signPatterns_nonempty P).attach.image _
  let Rsq : ℝ := radii.max' hradii_ne + 1
  have hRsq_gt : ∀ γ (hγ : γ ∈ signPatterns P), distSq (θOf γ hγ) < Rsq := fun γ hγ ↦ by
    linarith [Finset.le_max' radii (distSq (θOf γ hγ))
      (Finset.mem_image.mpr ⟨⟨γ, hγ⟩, Finset.mem_attach _ _, rfl⟩)]
  have hRsq_pos : 0 < Rsq := by
    obtain ⟨γ, hγ⟩ := signPatterns_nonempty P
    linarith [hRsq_gt γ hγ, Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) ↦ sq_nonneg (θOf γ hγ l)]
  let Q : MvPolynomial (Fin k) ℝ := (∏ i : Fin m, (P i - C ε)) ^ 2 * (C Rsq - ∑ l : Fin k, X l ^ 2)
  have hQ_deg : Q.totalDegree ≤ 2 * m * d + 2 := by
    have hprod : (∏ i : Fin m, (P i - C ε)).totalDegree ≤ m * d :=
      (totalDegree_prod_le Finset.univ _).trans <| (Finset.sum_le_sum fun i _ ↦
        (MvPolynomial.totalDegree_sub _ _).trans (max_le (hP i) (by simp))).trans_eq (by simp)
    have hsq : ((∏ i : Fin m, (P i - C ε)) ^ 2).totalDegree ≤ 2 * m * d := by
      rw [sq]; exact (MvPolynomial.totalDegree_mul _ _).trans
        ((Nat.add_le_add hprod hprod).trans_eq (by ring))
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hsq <|
      (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp)
        (totalDegree_finset_sum_le Finset.univ _ fun _ _ ↦ by simp)))
  have hQ_pos : ∀ γ (hγ : γ ∈ signPatterns P), 0 < MvPolynomial.eval (θOf γ hγ) Q := fun γ hγ ↦ by
    have hprod_ne : ∏ i : Fin m, (MvPolynomial.eval (θOf γ hγ) (P i) - ε) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (hε_sep γ hγ i).1
    simpa [Q, distSq, map_mul, map_pow, map_prod, map_sub, map_sum] using
      mul_pos (sq_pos_of_ne_zero hprod_ne) (sub_pos.mpr (hRsq_gt γ hγ))
  let U : Set (Fin k → ℝ) := {x | 0 < MvPolynomial.eval x Q}
  have hU_open : IsOpen U := isOpen_lt continuous_const (contDiff_eval_real Q).continuous
  have hU_sub : ∀ x ∈ U, distSq x < Rsq := fun x hx ↦ by
    by_contra! hle
    have hev : MvPolynomial.eval x Q =
        (∏ i : Fin m, (MvPolynomial.eval x (P i) - ε)) ^ 2 * (Rsq - distSq x) := by
      simp [Q, distSq, map_mul, map_pow, map_prod, map_sub, map_sum]
    exact not_lt_of_ge (hev ▸ mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hle)) hx
  have hU_zero : ∀ x ∈ frontier U, MvPolynomial.eval x Q = 0 := fun x hx ↦
    le_antisymm (by by_contra! hpos; exact hx.2 (hU_open.interior_eq.symm ▸ hpos))
      ((isClosed_le continuous_const (contDiff_eval_real Q).continuous).closure_subset_iff.mpr
        (fun _ hy ↦ le_of_lt hy) hx.1)
  have hU_ne_zero : ∀ x ∈ U, ∀ i : Fin m, MvPolynomial.eval x (P i) ≠ ε := fun x hx i heq ↦ by
    have hprod0 := Finset.prod_eq_zero (f := fun j ↦ MvPolynomial.eval x (P j) - ε)
      (Finset.mem_univ i) (sub_eq_zero.mpr heq)
    exact ne_of_gt (show 0 < MvPolynomial.eval x Q from hx)
      (by simp [Q, map_mul, map_pow, map_prod, map_sub, hprod0])
  let qvals : Finset ℝ := (signPatterns P).attach.image fun γ ↦ MvPolynomial.eval (θOf γ.1 γ.2) Q
  have hqvals_ne : qvals.Nonempty := (signPatterns_nonempty P).attach.image _
  set qmin : ℝ := qvals.min' hqvals_ne with hqmin_def
  have hqmin_pos : 0 < qmin := by
    obtain ⟨γ, -, heq⟩ := Finset.mem_image.mp (Finset.min'_mem qvals hqvals_ne)
    rw [hqmin_def, ← heq]; exact hQ_pos γ.1 γ.2
  have hqmin_le : ∀ γ (hγ : γ ∈ signPatterns P), qmin ≤ MvPolynomial.eval (θOf γ hγ) Q :=
    fun γ hγ ↦ Finset.min'_le qvals _ (Finset.mem_image.mpr ⟨⟨γ, hγ⟩, Finset.mem_attach _ _, rfl⟩)
  let δ : ℝ := qmin / (2 * (k : ℝ) * Real.sqrt Rsq + 1)
  have hδ_pos : 0 < δ := div_pos hqmin_pos (by positivity)
  let negGradQ : (Fin k → ℝ) → (Fin k → ℝ) := fun x l ↦
    MvPolynomial.eval x (-MvPolynomial.pderiv l Q)
  obtain ⟨v, hv_reg, hv_ball⟩ := Metric.mem_closure_iff.mp
    ((contDiff_evalVec_real (fun l ↦ -MvPolynomial.pderiv l Q)).dense_compl_image_criticalPoints
      (by simp) (0 : Fin k → ℝ)) δ hδ_pos
  rw [dist_zero_left] at hv_ball
  let g : Fin k → MvPolynomial (Fin k) ℝ := fun l ↦ -MvPolynomial.pderiv l Q - C (v l)
  have hg_deg : ∀ l : Fin k, (g l).totalDegree ≤ 2 * m * d + 2 := fun l ↦ by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
    rw [MvPolynomial.totalDegree_neg]
    exact (totalDegree_pderiv_le l Q).trans ((Nat.sub_le _ _).trans hQ_deg)
  let C_of : (γ : Fin m → Bool) → γ ∈ signPatterns P → Set (Fin k → ℝ) :=
    fun γ hγ ↦ connectedComponentIn U (θOf γ hγ)
  have hmax_ex : ∀ γ (hγ : γ ∈ signPatterns P), ∃ p ∈ C_of γ hγ,
      (∀ l : Fin k, MvPolynomial.eval p (g l) = 0) ∧
        (TauCeti.jacobiMatrixAt g p).det ≠ 0 := fun γ hγ ↦ by
    have hθU : θOf γ hγ ∈ U := hQ_pos γ hγ
    have hC_sub : C_of γ hγ ⊆ U := connectedComponentIn_subset U (θOf γ hγ)
    have hC_open : IsOpen (C_of γ hγ) := hU_open.connectedComponentIn
    let K : Set (Fin k → ℝ) := closure (C_of γ hγ)
    have hK_norm : ∀ x ∈ K, ‖x‖ ≤ Real.sqrt Rsq :=
      (isClosed_le continuous_norm continuous_const).closure_subset_iff.mpr fun x hx ↦
        (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg Rsq)).mpr fun l ↦
          Real.abs_le_sqrt ((Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j))
            (Finset.mem_univ l)).trans (hU_sub x (hC_sub hx)).le)
    have hK_comp : IsCompact K := Metric.isCompact_of_isClosed_isBounded isClosed_closure
      ((Metric.isBounded_iff_subset_closedBall 0).mpr
        ⟨Real.sqrt Rsq, fun x hx ↦ by simpa [dist_zero_right] using hK_norm x hx⟩)
    have hθK : θOf γ hγ ∈ K := subset_closure (mem_connectedComponentIn hθU)
    let Llin : (Fin k → ℝ) →L[ℝ] ℝ :=
      ∑ l : Fin k, (v l) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) l
    let Φ : (Fin k → ℝ) → ℝ := fun x ↦ MvPolynomial.eval x Q + Llin x
    obtain ⟨p, hpK, hp_max⟩ := hK_comp.exists_isMaxOn ⟨θOf γ hγ, hθK⟩
      ((contDiff_eval_real Q).continuous.fun_add Llin.continuous).continuousOn
    have hpC : p ∈ C_of γ hγ := by
      by_contra hp_not
      have hp_fr : p ∈ frontier U := ⟨closure_mono hC_sub hpK, fun hp_int ↦ hp_not <| by
        obtain ⟨y, hy_comp, hyC⟩ := mem_closure_iff.mp hpK _ hU_open.connectedComponentIn
          (mem_connectedComponentIn (interior_subset hp_int))
        change p ∈ connectedComponentIn U (θOf γ hγ)
        exact ((connectedComponentIn_eq hy_comp).trans (connectedComponentIn_eq hyC).symm) ▸
          mem_connectedComponentIn (interior_subset hp_int)⟩
      have hQp0 : MvPolynomial.eval p Q = 0 := hU_zero p hp_fr
      have hdiff_le : Llin (p - θOf γ hγ) < qmin := by
        have hterm : ∀ l : Fin k, v l * (p l - θOf γ hγ l) ≤ δ * (2 * Real.sqrt Rsq) := fun l ↦ by
          have hv_l : |v l| ≤ δ := (norm_le_pi_norm v l).trans hv_ball.le
          have hp_l : |p l| ≤ Real.sqrt Rsq := (norm_le_pi_norm p l).trans (hK_norm p hpK)
          have hθ_l : |θOf γ hγ l| ≤ Real.sqrt Rsq := (norm_le_pi_norm _ l).trans (hK_norm _ hθK)
          exact (le_abs_self _).trans ((abs_mul _ _).trans_le
            (mul_le_mul hv_l ((abs_sub _ _).trans (by linarith)) (abs_nonneg _) hδ_pos.le))
        rw [show Llin (p - θOf γ hγ) = ∑ l : Fin k, v l * (p l - θOf γ hγ l) by simp [Llin]]
        exact (Finset.sum_le_sum fun l _ ↦ hterm l).trans_lt <|
          (by simp [δ]; ring : ∑ _l : Fin k, δ * (2 * Real.sqrt Rsq) =
            qmin * (2 * (k : ℝ) * Real.sqrt Rsq) / (2 * (k : ℝ) * Real.sqrt Rsq + 1)).trans_lt <|
          (div_lt_iff₀ (by positivity)).mpr (by linarith)
      have hΦ_le : Φ (θOf γ hγ) ≤ Φ p := hp_max hθK
      have hΦ_sub : Φ p - Φ (θOf γ hγ) =
          MvPolynomial.eval p Q - MvPolynomial.eval (θOf γ hγ) Q + Llin (p - θOf γ hγ) := by
        simp only [Φ, map_sub]; ring
      linarith [hqmin_le γ hγ]
    have hzero_fd : fderiv ℝ Φ p = 0 := (hp_max.isLocalMax
      (Filter.mem_of_superset (hC_open.mem_nhds hpC) subset_closure)).fderiv_eq_zero
    rw [((hasFDerivAt_eval_real Q p).fun_add (Llin.hasFDerivAt (x := p))).fderiv] at hzero_fd
    have hg0 : ∀ l : Fin k, MvPolynomial.eval p (g l) = 0 := fun l ↦ by
      have hl := ContinuousLinearMap.ext_iff.mp hzero_fd (Pi.single l 1)
      simp only [Llin, FunLike.coe_add, Pi.add_apply, FunLike.coe_sum, Finset.sum_apply,
        FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        zero_apply, Pi.single_apply, mul_boole] at hl
      rw [Finset.sum_ite_eq', Finset.sum_ite_eq'] at hl
      simp only [Finset.mem_univ, ↓reduceIte] at hl
      simp only [g, map_sub, map_neg, MvPolynomial.eval_C]; linarith
    have hnegGrad_p : negGradQ p = v := funext fun l ↦
      sub_eq_zero.mp (by simpa [g, negGradQ] using hg0 l)
    have hsurj : Function.Surjective (fderiv ℝ negGradQ p) := fun w ↦ by
      by_contra! hnsurj
      exact hv_reg ⟨p, fun hs ↦ by obtain ⟨u, hu⟩ := hs w; exact hnsurj u hu, hnegGrad_p⟩
    have hfg_eq : fderiv ℝ (fun y : Fin k → ℝ ↦ fun l : Fin k ↦ MvPolynomial.eval y (g l)) p =
        fderiv ℝ negGradQ p := by
      rw [show (fun y : Fin k → ℝ ↦ fun l : Fin k ↦ MvPolynomial.eval y (g l)) =
        fun y ↦ negGradQ y - v from funext fun _ ↦ funext fun _ ↦ by simp [g, negGradQ]]
      exact fderiv_sub_const v
    have hbij : Function.Bijective
        (fderiv ℝ (fun y : Fin k → ℝ ↦ fun l : Fin k ↦ MvPolynomial.eval y (g l)) p) := by
      rw [hfg_eq]; exact ⟨LinearMap.injective_iff_surjective.mpr
        (show Function.Surjective (fderiv ℝ negGradQ p).toLinearMap from hsurj), hsurj⟩
    exact ⟨p, hpC, hg0, (bijective_fderiv_evalVec_iff_det_ne_zero g p).mp hbij⟩
  choose pOf hpC hg0 hdet using hmax_ex
  let S : Finset (Fin k → ℝ) := (signPatterns P).attach.image fun γ ↦ pOf γ.1 γ.2
  have hS_card : S.card = (signPatterns P).card := by
    rw [← Finset.card_attach (s := signPatterns P)]
    refine Finset.card_image_of_injOn fun γ₁ _ γ₂ _ (heq : pOf γ₁.1 γ₁.2 = pOf γ₂.1 γ₂.2) ↦
      Subtype.ext ?_
    have hsame_comp : C_of γ₁.1 γ₁.2 = C_of γ₂.1 γ₂.2 :=
      (connectedComponentIn_eq (hpC γ₁.1 γ₁.2)).trans
        (connectedComponentIn_eq (heq.symm ▸ hpC γ₂.1 γ₂.2 : pOf γ₁.1 γ₁.2 ∈ C_of γ₂.1 γ₂.2)).symm
    funext i; rw [← hθOf γ₁.1 γ₁.2 i, ← hθOf γ₂.1 γ₂.2 i]
    suffices (0 < MvPolynomial.eval (θOf γ₁.1 γ₁.2) (P i)) ↔
        (0 < MvPolynomial.eval (θOf γ₂.1 γ₂.2) (P i)) by simp [this]
    rw [(hε_sep γ₁.1 γ₁.2 i).2, (hε_sep γ₂.1 γ₂.2 i).2]
    have hθ₁_mem : θOf γ₁.1 γ₁.2 ∈ C_of γ₁.1 γ₁.2 := mem_connectedComponentIn (hQ_pos γ₁.1 γ₁.2)
    have hθ₂_mem : θOf γ₂.1 γ₂.2 ∈ C_of γ₁.1 γ₁.2 :=
      hsame_comp ▸ mem_connectedComponentIn (hQ_pos γ₂.1 γ₂.2)
    have himg : IsPreconnected ((fun x ↦ MvPolynomial.eval x (P i)) '' C_of γ₁.1 γ₁.2) :=
      isPreconnected_connectedComponentIn.image _ (contDiff_eval_real (P i)).continuous.continuousOn
    constructor <;> intro hgt <;> by_contra! hle
    · obtain ⟨z, hzC, hzε⟩ := himg.ordConnected.out ⟨_, hθ₂_mem, rfl⟩ ⟨_, hθ₁_mem, rfl⟩
        ⟨(lt_of_le_of_ne hle (hε_sep γ₂.1 γ₂.2 i).1).le, hgt.le⟩
      exact hU_ne_zero z (connectedComponentIn_subset U _ hzC) i hzε
    · obtain ⟨z, hzC, hzε⟩ := himg.ordConnected.out ⟨_, hθ₁_mem, rfl⟩ ⟨_, hθ₂_mem, rfl⟩
        ⟨(lt_of_le_of_ne hle (hε_sep γ₁.1 γ₁.2 i).1).le, hgt.le⟩
      exact hU_ne_zero z (connectedComponentIn_subset U _ hzC) i hzε
  rw [← hS_card]
  simpa [Nat.add_assoc] using card_nonsingular_zeros_le g hg_deg S fun x hx ↦ by
    obtain ⟨γ, -, rfl⟩ := Finset.mem_image.mp hx; exact ⟨hg0 γ.1 γ.2, hdet γ.1 γ.2⟩

/-- Multiplicative form of `MvPolynomial.card_signPatterns_le_mul_pow`: when `1 ≤ m` and `1 ≤ d`,
`(signPatterns P).card ≤ (5 * m * d) ^ k`. -/
theorem card_signPatterns_le_five_mul_pow {m k d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (P : Fin m → MvPolynomial (Fin k) ℝ) (hP : ∀ i : Fin m, (P i).totalDegree ≤ d) :
    (signPatterns P).card ≤ (5 * m * d) ^ k :=
  (card_signPatterns_le_mul_pow P hP).trans (Nat.pow_le_pow_left (by nlinarith) k)

/-- Nontrivial witness: two coordinate hyperplanes `X 0` and `X 1` in `Fin 2 → ℝ` realize all
`4 = 2 ^ 2` strict sign patterns. -/
theorem card_signPatterns_coord_two :
    (signPatterns (fun i : Fin 2 ↦ (X i : MvPolynomial (Fin 2) ℝ))).card = 4 := by
  have hfull : signPatterns (fun i : Fin 2 ↦ (X i : MvPolynomial (Fin 2) ℝ)) = Finset.univ := by
    ext γ; simp only [mem_signPatterns_iff, Finset.mem_univ, iff_true]
    exact ⟨fun i ↦ if γ i then 1 else -1, fun i ↦ by cases h : γ i <;> simp [h]⟩
  rw [hfull]; simp

/-- Nontrivial sharpness witness for `card_nonsingular_zeros_le`: `(X 0 ^ 2 - 1, X 1 ^ 2 - 1)` in
`Fin 2 → ℝ` has `4` distinct nonsingular real zeros `(±1, ±1)`. -/
theorem exists_four_nonsingular_zeros_quadric :
    ∃ (g : Fin 2 → MvPolynomial (Fin 2) ℝ) (S : Finset (Fin 2 → ℝ)),
      (∀ i, (g i).totalDegree ≤ 2) ∧ S.card = 4 ∧
      ∀ p ∈ S, (∀ i, MvPolynomial.eval p (g i) = 0) ∧ (TauCeti.jacobiMatrixAt g p).det ≠ 0 := by
  classical
  let g : Fin 2 → MvPolynomial (Fin 2) ℝ := fun i ↦ X i ^ 2 - 1
  let v : Fin 2 × Fin 2 → (Fin 2 → ℝ) := fun ab i ↦
    if i = 0 then (if ab.1 = 0 then 1 else -1) else (if ab.2 = 0 then 1 else -1)
  have hinj : Function.Injective v := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hab ↦ by
    have h0 : (if a₁ = 0 then (1 : ℝ) else -1) = if a₂ = 0 then 1 else -1 :=
      by simpa [v] using congrFun hab 0
    have h1 : (if b₁ = 0 then (1 : ℝ) else -1) = if b₂ = 0 then 1 else -1 :=
      by simpa [v] using congrFun hab 1
    exact Prod.ext (by fin_cases a₁ <;> fin_cases a₂ <;> first | rfl | norm_num at h0)
      (by fin_cases b₁ <;> fin_cases b₂ <;> first | rfl | norm_num at h1)
  refine ⟨g, Finset.univ.image v, fun _ ↦ (MvPolynomial.totalDegree_sub _ _).trans
    (max_le (by simp) (by simp)), by simp [Finset.card_image_of_injective _ hinj], fun p hp ↦ ?_⟩
  obtain ⟨⟨a, b⟩, -, rfl⟩ := Finset.mem_image.mp hp
  fin_cases a <;> fin_cases b <;> refine ⟨fun i ↦ by fin_cases i <;> norm_num [v, g], ?_⟩ <;>
    · rw [Matrix.det_fin_two]; norm_num [TauCeti.jacobiMatrixAt_apply, g, v, MvPolynomial.pderiv_X]

end SignPatternBound

end MvPolynomial

end
