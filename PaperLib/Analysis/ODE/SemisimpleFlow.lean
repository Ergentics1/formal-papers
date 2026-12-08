/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Projection
import TauCeti.Analysis.ODE.DysonSeries

/-!
# Semisimple Zero-Eigenspace Projections and Linear Exponential Convergence

This module develops the spectral, dynamical, and algebraic theory of finite-dimensional real
linear ODEs `x'(t) = A *ᵥ x(t)` whose zero eigenspace is semisimple and admits an explicit
invariant projection `P : Matrix ι ι ℝ`:

1. **Projection and shifted operator algebra**: for matrices `A P : Matrix ι ι ℝ` satisfying
   `IsIdempotentElem P`, `A * P = 0`, and `P * A = 0`, we establish commutativity
   (`Matrix.commute_of_mul_zero`), the shifted absorption laws (`Matrix.sub_mul_proj_eq_neg`,
   `Matrix.proj_mul_sub_eq_neg`), the power splitting formula `Matrix.pow_sub_eq_add_of_mul_zero`,
   and the complementary range/kernel decomposition `Matrix.isCompl_range_ker_of_isIdempotentElem`.
2. **Hurwitz stability of the shifted matrix `A - P`**: whenever `P` is an idempotent annihilating
   `A` on both sides and fixing `ker A` (`∀ v, A *ᵥ v = 0 → P *ᵥ v = v`) while all nonzero complex
   eigenvalues of `A` lie in the open left half-plane, the shifted matrix `A - P` is Hurwitz
   stable (`Matrix.isHurwitzStable_sub_of_idempotent`).
3. **Invariant projection and trajectory exponential convergence**: for `P * A = 0`, `t ↦ P *ᵥ x t`
   is conserved along both global (`Matrix.mulVec_eq_const_of_mul_eq_zero`) and half-line
   (`Matrix.mulVec_eq_const_of_mul_eq_zero_of_nonneg`) solutions, so `x t - P *ᵥ x 0` satisfies
   the Hurwitz-stable ODE driven by `A - P` (`Matrix.hasDerivAt_sub_proj_of_idempotent`), yielding
   uniform exponential decay (`Matrix.exists_exp_decay_sub_proj`) and asymptotic convergence to
   `P *ᵥ x 0` (`Matrix.tendsto_mulVec_proj_of_idempotent`).
4. **Matrix exponential splitting and convergence**: differentiating `NormedSpace.exp (t • A) *ᵥ v`
   (`PaperLib.Analysis.ODE.hasDerivAt_exp_smul_mulVec`), splitting
   `NormedSpace.exp (t • A) = P + NormedSpace.exp (t • (A - P)) - Real.exp (-t) • P`
   (`Matrix.exp_smul_eq_proj_add`), uniform exponential convergence on vectors and entries
   (`Matrix.exists_exp_decay_exp_smul_sub_proj`), and entrywise matrix convergence
   `Tendsto (fun t ↦ NormedSpace.exp (t • A)) atTop (𝓝 P)`
   (`Matrix.tendsto_exp_smul_eq_proj`).
5. **Direct-sum characteristic polynomial and root multiplicities**: splitting `ι → ℝ` as
   `LinearMap.range P.mulVecLin ⊕ LinearMap.ker P.mulVecLin` factors `A.charpoly` as
   `X ^ r * q` with `q` monic of degree `card ι - r` and `q.eval 0 ≠ 0`
   (`Matrix.charpoly_eq_X_pow_mul_of_idempotent`) and `(A - P).charpoly` as
   `(X + 1) ^ r * q` (`Matrix.charpoly_sub_eq_add_one_pow_mul_of_idempotent`), equating
   `A.charpoly.rootMultiplicity 0` and `(A.charpoly.map (algebraMap ℝ ℂ)).roots.count 0` with `r`
   (`Matrix.rootMultiplicity_zero_charpoly_of_idempotent`,
   `Matrix.count_zero_roots_charpoly_of_idempotent`), and counting nonzero and signed-real-part
   complex eigenvalues (`Matrix.card_nonzero_roots_charpoly_of_idempotent`,
   `Matrix.card_neg_re_roots_charpoly_of_idempotent`,
   `Matrix.card_pos_re_roots_charpoly_of_idempotent`).
6. **Non-diagonal `3 × 3` witness and `2 × 2` sharpness witnesses**: an explicit non-diagonal
   `3 × 3` matrix `Matrix.semisimpleWitnessMatrix` with non-diagonal projection
   `Matrix.semisimpleWitnessProj`, rank-1 zero eigenspace, and complex eigenvalues `-1 ± i`,
   alongside the nilpotent Jordan block `Matrix.nilpotentJordanTwo` failing semisimplicity at `0`
   and `Matrix.unstableDiagTwo` failing the left-half-plane nonzero-eigenvalue hypothesis.

## Main declarations

* `Matrix.commute_of_mul_zero`, `Matrix.sub_mul_proj_eq_neg`, `Matrix.proj_mul_sub_eq_neg`,
  `Matrix.pow_sub_eq_add_of_mul_zero`, `Matrix.isCompl_range_ker_of_isIdempotentElem`.
* `Matrix.charpoly_eq_X_pow_mul_of_idempotent`,
  `Matrix.charpoly_sub_eq_add_one_pow_mul_of_idempotent`,
  `Matrix.rootMultiplicity_zero_charpoly_of_idempotent`,
  `Matrix.count_zero_roots_charpoly_of_idempotent`,
  `Matrix.card_nonzero_roots_charpoly_of_idempotent`,
  `Matrix.card_neg_re_roots_charpoly_of_idempotent`,
  `Matrix.card_pos_re_roots_charpoly_of_idempotent`.
* `Matrix.isHurwitzStable_sub_of_idempotent`.
* `Matrix.mulVec_eq_const_of_mul_eq_zero`, `Matrix.mulVec_eq_const_of_mul_eq_zero_of_nonneg`,
  `Matrix.hasDerivAt_sub_proj_of_idempotent`, `Matrix.exists_exp_decay_sub_proj`,
  `Matrix.tendsto_mulVec_proj_of_idempotent`.
* `PaperLib.Analysis.ODE.hasDerivAt_exp_smul_mulVec`, `Matrix.exp_smul_eq_proj_add`,
  `Matrix.exists_exp_decay_exp_smul_sub_proj`, `Matrix.tendsto_exp_smul_eq_proj`.
* `Matrix.semisimpleWitnessMatrix`, `Matrix.semisimpleWitnessMatrix_def`,
  `Matrix.semisimpleWitnessMatrix_apply`, `Matrix.semisimpleWitnessProj`,
  `Matrix.semisimpleWitnessProj_def`, `Matrix.semisimpleWitnessProj_apply`,
  `Matrix.nilpotentJordanTwo`, `Matrix.nilpotentJordanTwo_def`, `Matrix.nilpotentJordanTwo_apply`,
  `Matrix.unstableDiagTwo`, `Matrix.unstableDiagTwo_def`, `Matrix.unstableDiagTwo_apply`,
  `Matrix.unstableDiagTwoProj`, `Matrix.unstableDiagTwoProj_def`,
  `Matrix.unstableDiagTwoProj_apply`, `Matrix.semisimpleWitness_properties`,
  `Matrix.nilpotentJordanTwo_not_exists_semisimpleProj`,
  `Matrix.unstableDiagTwo_not_isHurwitzStable_sub`.
-/

public section

open Filter Polynomial
open scoped Matrix Topology

namespace Matrix

/-! ### Projection and Shifted Operator Algebra -/

section Algebra

variable {ι : Type*} [Fintype ι]

/-- Two square matrices whose products in both orders vanish commute. -/
theorem commute_of_mul_zero {A P : Matrix ι ι ℝ} (hAP : A * P = 0) (hPA : P * A = 0) :
    Commute A P :=
  hAP.trans hPA.symm

/-- Right-multiplying `A - P` by an idempotent `P` satisfying `A * P = 0` gives `-P`. -/
theorem sub_mul_proj_eq_neg {A P : Matrix ι ι ℝ} (hP : IsIdempotentElem P) (hAP : A * P = 0) :
    (A - P) * P = -P := by
  rw [Matrix.sub_mul, hAP, hP.eq, zero_sub]

/-- Left-multiplying `A - P` by an idempotent `P` satisfying `P * A = 0` gives `-P`. -/
theorem proj_mul_sub_eq_neg {A P : Matrix ι ι ℝ} (hP : IsIdempotentElem P) (hPA : P * A = 0) :
    P * (A - P) = -P := by
  rw [Matrix.mul_sub, hPA, hP.eq, zero_sub]

private lemma pow_mul_eq_zero_of_mul_zero [DecidableEq ι] {A P : Matrix ι ι ℝ}
    (hAP : A * P = 0) {n : ℕ} (hn : 1 ≤ n) : A ^ n * P = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [pow_succ, Matrix.mul_assoc, hAP, Matrix.mul_zero]

/-- **Power splitting for shifted idempotent operators.** If `P` is idempotent and annihilates `A`
on both sides (`A * P = 0` and `P * A = 0`), then for every `n ≥ 1`,
`(A - P) ^ n = A ^ n + (-1 : ℝ) ^ n • P`. -/
theorem pow_sub_eq_add_of_mul_zero [DecidableEq ι] {A P : Matrix ι ι ℝ}
    (hP : IsIdempotentElem P) (hAP : A * P = 0) (hPA : P * A = 0)
    {n : ℕ} (hn : 1 ≤ n) :
    (A - P) ^ n = A ^ n + (-1 : ℝ) ^ n • P := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero =>
    simp [sub_eq_add_neg]
  | succ k ih =>
    have ih' := ih (Nat.le_add_left 1 k)
    have hpowP : A ^ (k + 1) * P = 0 := pow_mul_eq_zero_of_mul_zero hAP (Nat.le_add_left 1 k)
    rw [Nat.add_assoc, pow_succ, ih', Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub,
      smul_mul_assoc, smul_mul_assoc, hpowP, hPA, hP.eq,
      ← pow_succ, pow_succ (-1 : ℝ) (k + 1), mul_neg_one]
    simp [sub_eq_add_neg, neg_smul]

/-- An idempotent matrix `P` splits `ι → ℝ` into complementary range and kernel subspaces of
`P.mulVecLin`. -/
theorem isCompl_range_ker_of_isIdempotentElem {P : Matrix ι ι ℝ} (hP : IsIdempotentElem P) :
    IsCompl (LinearMap.range P.mulVecLin) (LinearMap.ker P.mulVecLin) := by
  have hp : IsIdempotentElem P.mulVecLin := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, hP.eq]
  exact LinearMap.IsIdempotentElem.isCompl hp

end Algebra

/-! ### Direct-Sum Characteristic Polynomial and Zero-Eigenvalue Multiplicity -/

section CharacteristicPolynomial

private lemma prodEquivOfIsCompl_conj_mulVecLin {ι : Type*} [Fintype ι] {A P : Matrix ι ι ℝ}
    (hP : IsIdempotentElem P) (hAP : A * P = 0)
    (hV_inv : ∀ v ∈ LinearMap.ker P.mulVecLin, A.mulVecLin v ∈ LinearMap.ker P.mulVecLin)
    (c : ℝ) :
    ((LinearMap.range P.mulVecLin).prodEquivOfIsCompl (LinearMap.ker P.mulVecLin)
        (isCompl_range_ker_of_isIdempotentElem hP)).conj
      ((c • (1 : Module.End ℝ (LinearMap.range P.mulVecLin))).prodMap
        (A.mulVecLin.restrict hV_inv)) =
      (A + c • P).mulVecLin := by
  let U := LinearMap.range P.mulVecLin
  let V := LinearMap.ker P.mulVecLin
  let e := U.prodEquivOfIsCompl V (isCompl_range_ker_of_isIdempotentElem hP)
  have hU_zero : ∀ u ∈ U, A.mulVecLin u = 0 := by
    rintro _ ⟨y, rfl⟩
    change A *ᵥ (P *ᵥ y) = 0
    rw [Matrix.mulVec_mulVec, hAP, Matrix.zero_mulVec]
  have hU_fix : ∀ u ∈ U, P.mulVecLin u = u := by
    rintro _ ⟨y, rfl⟩
    change P *ᵥ (P *ᵥ y) = P *ᵥ y
    rw [Matrix.mulVec_mulVec, hP.eq]
  have hV_zero : ∀ v ∈ V, P.mulVecLin v = 0 := fun v hv ↦ LinearMap.mem_ker.1 hv
  have hlin : (A + c • P).mulVecLin = A.mulVecLin + c • P.mulVecLin := by
    ext y i
    simp
  rw [LinearEquiv.conj_apply]
  apply LinearMap.ext
  intro x
  obtain ⟨⟨u, v⟩, rfl⟩ := e.surjective x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  change e (((c • (1 : Module.End ℝ U)).prodMap
    (A.mulVecLin.restrict hV_inv)) (e.symm (e (u, v)))) = (A + c • P).mulVecLin (e (u, v))
  rw [LinearEquiv.symm_apply_apply, LinearMap.prodMap_apply]
  have hc : (c • (1 : Module.End ℝ U)) u = c • u := by
    rw [LinearMap.smul_apply, one_apply_eq_self]
  have he_uv : e (u, v) = (u : ι → ℝ) + (v : ι → ℝ) := rfl
  have he_rhs :
      e (c • u, A.mulVecLin.restrict hV_inv v) = c • (u : ι → ℝ) + A.mulVecLin (v : ι → ℝ) :=
    rfl
  rw [hc, he_rhs, he_uv, hlin, map_add, LinearMap.add_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, hU_zero u u.2, zero_add, hU_fix u u.2,
    hV_zero v v.2, smul_zero, add_zero, add_comm]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Simultaneous direct-sum characteristic polynomial factorization.**
If `P` is an idempotent annihilating `A` on both sides (`A * P = 0` and `P * A = 0`) and fixing
`ker A` (`∀ v, A *ᵥ v = 0 → P *ᵥ v = v`), then with
`r = Module.finrank ℝ (LinearMap.range P.mulVecLin)`, there exists a monic polynomial `q : ℝ[X]` of
degree `Fintype.card ι - r` with `q.eval 0 ≠ 0` such that `A.charpoly = X ^ r * q` and
`(A - P).charpoly = (X + 1) ^ r * q`. -/
private lemma exists_charpoly_direct_sum_factor {A P : Matrix ι ι ℝ}
    (hP : IsIdempotentElem P) (hAP : A * P = 0) (hPA : P * A = 0)
    (hker : ∀ v : ι → ℝ, A *ᵥ v = 0 → P *ᵥ v = v) :
    ∃ q : ℝ[X], q.Monic ∧
      q.natDegree = Fintype.card ι - Module.finrank ℝ (LinearMap.range P.mulVecLin) ∧
      q.eval 0 ≠ 0 ∧
      A.charpoly = X ^ Module.finrank ℝ (LinearMap.range P.mulVecLin) * q ∧
      (A - P).charpoly = (X + 1) ^ Module.finrank ℝ (LinearMap.range P.mulVecLin) * q := by
  let U : Submodule ℝ (ι → ℝ) := LinearMap.range P.mulVecLin
  let V : Submodule ℝ (ι → ℝ) := LinearMap.ker P.mulVecLin
  have hcompl : IsCompl U V := isCompl_range_ker_of_isIdempotentElem hP
  let e : (U × V) ≃ₗ[ℝ] (ι → ℝ) := U.prodEquivOfIsCompl V hcompl
  have hV_inv : ∀ v ∈ V, A.mulVecLin v ∈ V := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    change P *ᵥ (A *ᵥ v) = 0
    rw [Matrix.mulVec_mulVec, hPA, Matrix.zero_mulVec]
  let fV : V →ₗ[ℝ] V := A.mulVecLin.restrict hV_inv
  have hconj0 : e.conj ((0 : Module.End ℝ U).prodMap fV) = A.mulVecLin := by
    have h := prodEquivOfIsCompl_conj_mulVecLin hP hAP hV_inv 0
    simpa [e, fV] using h
  have hconj1 : e.conj (((0 : Module.End ℝ U) - (1 : ℝ) • 1).prodMap fV) = (A - P).mulVecLin := by
    have h := prodEquivOfIsCompl_conj_mulVecLin hP hAP hV_inv (-1)
    simpa [e, fV, sub_eq_add_neg, neg_smul] using h
  refine ⟨fV.charpoly, LinearMap.charpoly_monic fV, ?_, ?_, ?_, ?_⟩
  · have hsum : Module.finrank ℝ U + Module.finrank ℝ V = Fintype.card ι := by
      rw [Submodule.finrank_add_eq_of_isCompl hcompl, Module.finrank_pi]
    rw [LinearMap.charpoly_natDegree]
    change Module.finrank ℝ V = Fintype.card ι - Module.finrank ℝ U
    omega
  · rw [LinearMap.eval_charpoly, map_zero, zero_sub]
    have hfV_inj : Function.Injective fV := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      have hAv : A *ᵥ (v : ι → ℝ) = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 hv)
      have hPv_fix : P *ᵥ (v : ι → ℝ) = v := hker v hAv
      have hPv_zero : P *ᵥ (v : ι → ℝ) = 0 := LinearMap.mem_ker.1 v.2
      exact Subtype.ext (hPv_fix.symm.trans hPv_zero)
    have hneg_inj : Function.Injective (-fV) := neg_injective.comp hfV_inj
    exact mt LinearMap.det_eq_zero_iff_ker_ne_bot.1
      (not_not.2 (LinearMap.ker_eq_bot.2 hneg_inj))
  · rw [← Matrix.charpoly_mulVecLin, ← hconj0, LinearEquiv.charpoly_conj,
      LinearMap.charpoly_prodMap, LinearMap.charpoly_zero]
  · rw [← Matrix.charpoly_mulVecLin, ← hconj1, LinearEquiv.charpoly_conj,
      LinearMap.charpoly_prodMap, LinearMap.charpoly_sub_smul, LinearMap.charpoly_zero,
      Polynomial.pow_comp, Polynomial.X_comp, map_one]

/-- **Direct-sum factorization of the characteristic polynomial.**
If `P` is an idempotent annihilating `A` on both sides (`A * P = 0` and `P * A = 0`) and fixing
`ker A` (`∀ v, A *ᵥ v = 0 → P *ᵥ v = v`), then with
`r = Module.finrank ℝ (LinearMap.range P.mulVecLin)`, there exists a monic polynomial `q : ℝ[X]`
of degree `Fintype.card ι - r` with `q.eval 0 ≠ 0` and `A.charpoly = X ^ r * q`. -/
theorem charpoly_eq_X_pow_mul_of_idempotent {A P : Matrix ι ι ℝ}
    (hP : IsIdempotentElem P) (hAP : A * P = 0) (hPA : P * A = 0)
    (hker : ∀ v : ι → ℝ, A *ᵥ v = 0 → P *ᵥ v = v) :
    ∃ q : ℝ[X], q.Monic ∧
      q.natDegree = Fintype.card ι - Module.finrank ℝ (LinearMap.range P.mulVecLin) ∧
      q.eval 0 ≠ 0 ∧
      A.charpoly = X ^ Module.finrank ℝ (LinearMap.range P.mulVecLin) * q := by
  obtain ⟨q, hm, hdeg, hq0, hA, _⟩ := exists_charpoly_direct_sum_factor hP hAP hPA hker
  exact ⟨q, hm, hdeg, hq0, hA⟩

/-- **Characteristic polynomial of the shifted matrix `A - P`.**
Under the hypotheses of `Matrix.charpoly_eq_X_pow_mul_of_idempotent`, the characteristic
polynomial `(A - P).charpoly` factors as `(X + 1) ^ r * q` for the same nonzero-constant factor
`q` as in `A.charpoly = X ^ r * q`. -/
theorem charpoly_sub_eq_add_one_pow_mul_of_idempotent {A P : Matrix ι ι ℝ}
    (hP : IsIdempotentElem P) (hAP : A * P = 0) (hPA : P * A = 0)
    (hker : ∀ v : ι → ℝ, A *ᵥ v = 0 → P *ᵥ v = v) :
    ∃ q : ℝ[X], q.Monic ∧
      q.natDegree = Fintype.card ι - Module.finrank ℝ (LinearMap.range P.mulVecLin) ∧
      q.eval 0 ≠ 0 ∧
      A.charpoly = X ^ Module.finrank ℝ (LinearMap.range P.mulVecLin) * q ∧
      (A - P).charpoly = (X + 1) ^ Module.finrank ℝ (LinearMap.range P.mulVecLin) * q :=
  exists_charpoly_direct_sum_factor hP hAP hPA hker

/-- **Multiplicity of `0` in `A.charpoly`.** Under the hypotheses of
`Matrix.charpoly_eq_X_pow_mul_of_idempotent`, the algebraic multiplicity of `0` as a root of
`A.charpoly` equals `Module.finrank ℝ (LinearMap.range P.mulVecLin)`. -/
theorem rootMultiplicity_zero_charpoly_of_idempotent {A P : Matrix ι ι ℝ}
    (hP : IsIdempotentElem P) (hAP : A * P = 0) (hPA : P * A = 0)
    (hker : ∀ v : ι → ℝ, A *ᵥ v = 0 → P *ᵥ v = v) :
    A.charpoly.rootMultiplicity 0 = Module.finrank ℝ (LinearMap.range P.mulVecLin) := by
  obtain ⟨q, hq_monic, _, hq0, hfac⟩ :=
    charpoly_eq_X_pow_mul_of_idempotent hP hAP hPA hker
  have hX0 : (X : ℝ[X]) = X - C 0 := by simp
  rw [hfac, hX0, mul_comm, Polynomial.rootMultiplicity_mul_X_sub_C_pow hq_monic.ne_zero,
    Polynomial.rootMultiplicity_eq_zero (by simpa [Polynomial.IsRoot] using hq0), zero_add]

/-- **Multiplicity of `0` in the complexified characteristic polynomial.** Under the hypotheses of
`Matrix.charpoly_eq_X_pow_mul_of_idempotent`,
`(A.charpoly.map (algebraMap ℝ ℂ)).roots.count 0 = Module.finrank ℝ (LinearMap.range P.mulVecLin)`.
-/
theorem count_zero_roots_charpoly_of_idempotent {A P : Matrix ι ι ℝ}
    (hP : IsIdempotentElem P) (hAP : A * P = 0) (hPA : P * A = 0)
    (hker : ∀ v : ι → ℝ, A *ᵥ v = 0 → P *ᵥ v = v) :
    (A.charpoly.map (algebraMap ℝ ℂ)).roots.count 0 =
      Module.finrank ℝ (LinearMap.range P.mulVecLin) := by
  obtain ⟨q, hq_monic, _, hq0, hfac⟩ :=
    charpoly_eq_X_pow_mul_of_idempotent hP hAP hPA hker
  let qℂ : ℂ[X] := q.map (algebraMap ℝ ℂ)
  have hqℂ_ne : qℂ ≠ 0 := (hq_monic.map (algebraMap ℝ ℂ)).ne_zero
  have hqℂ0 : qℂ.eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    have hc : qℂ.coeff 0 = algebraMap ℝ ℂ (q.coeff 0) := Polynomial.coeff_map _ _
    rw [hc, Polynomial.coeff_zero_eq_eval_zero]
    exact mt (fun h ↦ (RingHom.injective (algebraMap ℝ ℂ)) (by simpa using h)) hq0
  have hfacℂ : A.charpoly.map (algebraMap ℝ ℂ) =
      qℂ * (X - C (0 : ℂ)) ^ Module.finrank ℝ (LinearMap.range P.mulVecLin) := by
    rw [hfac, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, mul_comm]
    simp [qℂ]
  rw [Polynomial.count_roots, hfacℂ,
    Polynomial.rootMultiplicity_mul_X_sub_C_pow hqℂ_ne,
    Polynomial.rootMultiplicity_eq_zero (by simpa [Polynomial.IsRoot] using hqℂ0), zero_add]

/-- **Count of nonzero complex eigenvalues.** Under the hypotheses of
`Matrix.charpoly_eq_X_pow_mul_of_idempotent`, the complex roots of `A.charpoly` counted with
multiplicity satisfy
`((A.charpoly.map (algebraMap ℝ ℂ)).roots.filter (· ≠ 0)).card = Fintype.card ι - r`, where
`r = Module.finrank ℝ (LinearMap.range P.mulVecLin)`. -/
theorem card_nonzero_roots_charpoly_of_idempotent {A P : Matrix ι ι ℝ}
    (hP : IsIdempotentElem P) (hAP : A * P = 0) (hPA : P * A = 0)
    (hker : ∀ v : ι → ℝ, A *ᵥ v = 0 → P *ᵥ v = v) :
    ((A.charpoly.map (algebraMap ℝ ℂ)).roots.filter (· ≠ 0)).card =
      Fintype.card ι - Module.finrank ℝ (LinearMap.range P.mulVecLin) := by
  let χℂ : ℂ[X] := A.charpoly.map (algebraMap ℝ ℂ)
  have hsplits : χℂ.Splits := IsAlgClosed.splits χℂ
  have hcard : χℂ.roots.card = Fintype.card ι := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hsplits,
      (A.charpoly_monic).natDegree_map, Matrix.charpoly_natDegree_eq_dim]
  have hcount0 : χℂ.roots.count 0 = Module.finrank ℝ (LinearMap.range P.mulVecLin) :=
    count_zero_roots_charpoly_of_idempotent hP hAP hPA hker
  have hsplit_card :
      χℂ.roots.card =
        (χℂ.roots.filter (· = (0 : ℂ))).card + (χℂ.roots.filter (· ≠ (0 : ℂ))).card := by
    rw [← Multiset.countP_eq_card_filter, ← Multiset.countP_eq_card_filter]
    exact Multiset.card_eq_countP_add_countP (p := (· = (0 : ℂ))) χℂ.roots
  have hcount_filter : (χℂ.roots.filter (· = (0 : ℂ))).card = χℂ.roots.count 0 := by
    rw [Multiset.count_eq_card_filter_eq]
    refine congrArg Multiset.card (Multiset.filter_congr fun z _ ↦ ?_)
    exact eq_comm
  dsimp only [χℂ] at hcard hcount0 hsplit_card hcount_filter
  omega

private lemma card_roots_filter_of_iff {A P : Matrix ι ι ℝ}
    (hP : IsIdempotentElem P) (hAP : A * P = 0) (hPA : P * A = 0)
    (hker : ∀ v : ι → ℝ, A *ᵥ v = 0 → P *ᵥ v = v)
    (Q : ℂ → Prop) [DecidablePred Q]
    (hQ : ∀ z : ℂ, aeval z A.charpoly = 0 → (Q z ↔ z ≠ 0)) :
    ((A.charpoly.map (algebraMap ℝ ℂ)).roots.filter Q).card =
      Fintype.card ι - Module.finrank ℝ (LinearMap.range P.mulVecLin) := by
  have hfilter :
      (A.charpoly.map (algebraMap ℝ ℂ)).roots.filter Q =
        (A.charpoly.map (algebraMap ℝ ℂ)).roots.filter (· ≠ 0) := by
    refine Multiset.filter_congr fun z hz ↦ ?_
    have hz_root : aeval z A.charpoly = 0 := by
      rw [← Polynomial.eval_map_algebraMap]
      exact (Polynomial.mem_roots
        ((A.charpoly_monic.map (algebraMap ℝ ℂ)).ne_zero)).1 hz
    exact hQ z hz_root
  rw [hfilter]
  exact card_nonzero_roots_charpoly_of_idempotent hP hAP hPA hker

/-- **Count of eigenvalues with strictly negative real part.** When every nonzero complex root of
`A.charpoly` has `z.re < 0`, the number of complex roots of `A.charpoly` with `z.re < 0`
(counted with multiplicity) equals
`Fintype.card ι - Module.finrank ℝ (LinearMap.range P.mulVecLin)`. -/
theorem card_neg_re_roots_charpoly_of_idempotent {A P : Matrix ι ι ℝ}
    (hP : IsIdempotentElem P) (hAP : A * P = 0) (hPA : P * A = 0)
    (hker : ∀ v : ι → ℝ, A *ᵥ v = 0 → P *ᵥ v = v)
    (hspec : ∀ z : ℂ, aeval z A.charpoly = 0 → z ≠ 0 → z.re < 0) :
    ((A.charpoly.map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ z.re < 0).card =
      Fintype.card ι - Module.finrank ℝ (LinearMap.range P.mulVecLin) :=
  card_roots_filter_of_iff hP hAP hPA hker (fun z : ℂ ↦ z.re < 0) fun z hz ↦
    ⟨fun hre hz0 ↦ by simp [hz0] at hre, hspec z hz⟩

/-- **Count of eigenvalues with strictly positive real part.** When every nonzero complex root of
`A.charpoly` has `0 < z.re`, the number of complex roots of `A.charpoly` with `0 < z.re`
(counted with multiplicity) equals
`Fintype.card ι - Module.finrank ℝ (LinearMap.range P.mulVecLin)`. -/
theorem card_pos_re_roots_charpoly_of_idempotent {A P : Matrix ι ι ℝ}
    (hP : IsIdempotentElem P) (hAP : A * P = 0) (hPA : P * A = 0)
    (hker : ∀ v : ι → ℝ, A *ᵥ v = 0 → P *ᵥ v = v)
    (hspec : ∀ z : ℂ, aeval z A.charpoly = 0 → z ≠ 0 → 0 < z.re) :
    ((A.charpoly.map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ 0 < z.re).card =
      Fintype.card ι - Module.finrank ℝ (LinearMap.range P.mulVecLin) :=
  card_roots_filter_of_iff hP hAP hPA hker (fun z : ℂ ↦ 0 < z.re) fun z hz ↦
    ⟨fun hre hz0 ↦ by simp [hz0] at hre, hspec z hz⟩

end CharacteristicPolynomial

/-! ### Hurwitz Stability of `A - P` and Trajectory Convergence -/

section HurwitzAndTrajectories

variable {ι : Type*} [Fintype ι]

/-- **Hurwitz stability of the shifted matrix `A - P`.** Suppose `P` is an idempotent matrix
annihilating `A` on both sides (`A * P = 0`, `P * A = 0`), fixing `ker A`
(`∀ v, A *ᵥ v = 0 → P *ᵥ v = v`), and every nonzero complex eigenvalue of `A` has strictly negative
real part. Then `A - P` is Hurwitz stable. -/
theorem isHurwitzStable_sub_of_idempotent [DecidableEq ι] {A P : Matrix ι ι ℝ}
    (hP : IsIdempotentElem P) (hAP : A * P = 0) (hPA : P * A = 0)
    (hker : ∀ v : ι → ℝ, A *ᵥ v = 0 → P *ᵥ v = v)
    (hspec : ∀ z : ℂ, aeval z A.charpoly = 0 → z ≠ 0 → z.re < 0) :
    IsHurwitzStable (A - P) := by
  obtain ⟨q, _, _, hq0, hA, hsub⟩ :=
    charpoly_sub_eq_add_one_pow_mul_of_idempotent hP hAP hPA hker
  rw [isHurwitzStable_iff]
  intro z hz
  rw [hsub, map_mul, map_pow, map_add, aeval_X, map_one, mul_eq_zero] at hz
  rcases hz with hz1 | hzq
  · have hz_eq : z = -1 := eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero hz1)
    simp [hz_eq]
  · have hzA : aeval z A.charpoly = 0 := by
      rw [hA, map_mul, hzq, mul_zero]
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0] at hzq
      have hq_eq : aeval (0 : ℂ) q = algebraMap ℝ ℂ (q.eval 0) := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero]
      rw [hq_eq] at hzq
      exact hq0 (RingHom.injective (algebraMap ℝ ℂ) (by simpa using hzq))
    exact hspec z hzA hz0

private lemma hasDerivAt_mulVec_of_hasDerivAt (P : Matrix ι ι ℝ) {x : ℝ → ι → ℝ} {x' : ι → ℝ}
    {t : ℝ} (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ P *ᵥ x s) (P *ᵥ x') t :=
  (LinearMap.toContinuousLinearMap P.mulVecLin).hasFDerivAt.comp_hasDerivAt t hx

/-- **Conservation of the left-annihilated projection along global trajectories.**
If `P * A = 0` and `x'(t) = A *ᵥ x(t)` for all `t : ℝ`, then `P *ᵥ x t = P *ᵥ x 0` for all
`t : ℝ`. -/
theorem mulVec_eq_const_of_mul_eq_zero {A P : Matrix ι ι ℝ} (hPA : P * A = 0)
    {x : ℝ → ι → ℝ} (hx : ∀ t : ℝ, HasDerivAt x (A *ᵥ x t) t) (t : ℝ) :
    P *ᵥ x t = P *ᵥ x 0 := by
  have hy : ∀ s : ℝ, HasDerivAt (fun τ ↦ P *ᵥ x τ) 0 s := fun s ↦ by
    refine (hasDerivAt_mulVec_of_hasDerivAt P (hx s)).congr_deriv ?_
    rw [Matrix.mulVec_mulVec, hPA, Matrix.zero_mulVec]
  exact is_const_of_deriv_eq_zero (fun s ↦ (hy s).differentiableAt)
    (fun s ↦ (hy s).deriv) t 0

/-- **Half-line conservation of the left-annihilated projection.**
If `P * A = 0` and `x'(t) = A *ᵥ x(t)` for all `t ≥ 0`, then `P *ᵥ x t = P *ᵥ x 0` for all
`t ≥ 0`. -/
theorem mulVec_eq_const_of_mul_eq_zero_of_nonneg {A P : Matrix ι ι ℝ} (hPA : P * A = 0)
    {x : ℝ → ι → ℝ} (hx : ∀ t : ℝ, 0 ≤ t → HasDerivAt x (A *ᵥ x t) t)
    {t : ℝ} (ht : 0 ≤ t) :
    P *ᵥ x t = P *ᵥ x 0 := by
  have hy : ∀ s : ℝ, 0 ≤ s → HasDerivAt (fun τ ↦ P *ᵥ x τ) 0 s := fun s hs ↦ by
    refine (hasDerivAt_mulVec_of_hasDerivAt P (hx s hs)).congr_deriv ?_
    rw [Matrix.mulVec_mulVec, hPA, Matrix.zero_mulVec]
  exact constant_of_has_deriv_right_zero
    (fun s hs ↦ (hy s hs.1).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hy s hs.1).hasDerivWithinAt)
    t (Set.right_mem_Icc.2 ht)

/-- **Shifted-operator error ODE.** If `IsIdempotentElem P`, `A * P = 0`, `P * A = 0`, and
`x'(t) = A *ᵥ x(t)` everywhere on `ℝ`, then `e(t) := x(t) - P *ᵥ x(0)` satisfies
`e'(t) = (A - P) *ᵥ e(t)` everywhere on `ℝ`. -/
theorem hasDerivAt_sub_proj_of_idempotent {A P : Matrix ι ι ℝ}
    (hP : IsIdempotentElem P) (hAP : A * P = 0) (hPA : P * A = 0)
    {x : ℝ → ι → ℝ} (hx : ∀ t : ℝ, HasDerivAt x (A *ᵥ x t) t) (t : ℝ) :
    HasDerivAt (fun s ↦ x s - P *ᵥ x 0) ((A - P) *ᵥ (x t - P *ᵥ x 0)) t := by
  refine ((hx t).sub_const (P *ᵥ x 0)).congr_deriv ?_
  rw [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, hAP, hP.eq, Matrix.zero_mulVec, sub_zero,
    mulVec_eq_const_of_mul_eq_zero hPA hx t, sub_self, sub_zero]

/-- **Uniform exponential decay toward the projected equilibrium.** Under the hypotheses of
`Matrix.isHurwitzStable_sub_of_idempotent`, there exist uniform `K > 0` and `α > 0` such that
every global solution `x` of `x'(t) = A *ᵥ x(t)` satisfies
`‖x t - P *ᵥ x 0‖ ≤ K * Real.exp (-α * t) * ‖x 0 - P *ᵥ x 0‖` for all `t ≥ 0`. -/
theorem exists_exp_decay_sub_proj [DecidableEq ι] {A P : Matrix ι ι ℝ}
    (hP : IsIdempotentElem P) (hAP : A * P = 0) (hPA : P * A = 0)
    (hker : ∀ v : ι → ℝ, A *ᵥ v = 0 → P *ᵥ v = v)
    (hspec : ∀ z : ℂ, aeval z A.charpoly = 0 → z ≠ 0 → z.re < 0) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ x : ℝ → ι → ℝ, (∀ s : ℝ, HasDerivAt x (A *ᵥ x s) s) →
      ∀ t : ℝ, 0 ≤ t → ‖x t - P *ᵥ x 0‖ ≤ K * Real.exp (-α * t) * ‖x 0 - P *ᵥ x 0‖ := by
  obtain ⟨K, α, hK, hα, hdecay⟩ :=
    (isHurwitzStable_sub_of_idempotent hP hAP hPA hker hspec).exists_exp_decay
  exact ⟨K, α, hK, hα, fun x hx t ht ↦
    hdecay t ht (fun s ↦ x s - P *ᵥ x 0) (hasDerivAt_sub_proj_of_idempotent hP hAP hPA hx)⟩

/-- **Asymptotic convergence to the projected equilibrium.** Under the hypotheses of
`Matrix.isHurwitzStable_sub_of_idempotent`, every global solution `x` of `x'(t) = A *ᵥ x(t)`
converges to `P *ᵥ x 0` as `t → +∞`. -/
theorem tendsto_mulVec_proj_of_idempotent [DecidableEq ι] {A P : Matrix ι ι ℝ}
    (hP : IsIdempotentElem P) (hAP : A * P = 0) (hPA : P * A = 0)
    (hker : ∀ v : ι → ℝ, A *ᵥ v = 0 → P *ᵥ v = v)
    (hspec : ∀ z : ℂ, aeval z A.charpoly = 0 → z ≠ 0 → z.re < 0)
    {x : ℝ → ι → ℝ} (hx : ∀ t : ℝ, HasDerivAt x (A *ᵥ x t) t) :
    Tendsto x atTop (𝓝 (P *ᵥ x 0)) := by
  have hsub :=
    (isHurwitzStable_sub_of_idempotent hP hAP hPA hker hspec).tendsto_atTop_zero
      (hasDerivAt_sub_proj_of_idempotent hP hAP hPA hx)
  exact tendsto_sub_nhds_zero_iff.1 hsub

end HurwitzAndTrajectories

/-! ### Matrix Exponential Splitting and Convergence -/

section MatrixExponential

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def clmToMatrixAlgHom : ((ι → ℝ) →L[ℝ] (ι → ℝ)) →ₐ[ℝ] Matrix ι ι ℝ where
  toFun T := LinearMap.toMatrixAlgEquiv' (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
  map_one' := LinearMap.toMatrixAlgEquiv'_id
  map_mul' S T := LinearMap.toMatrixAlgEquiv'_comp
    (S : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
  map_zero' := by simp
  map_add' S T := by simp
  commutes' r := by
    ext i j
    rw [LinearMap.toMatrixAlgEquiv'_apply]
    change (r • (1 : (ι → ℝ) →L[ℝ] (ι → ℝ))) (Pi.single j 1) i =
      algebraMap ℝ (Matrix ι ι ℝ) r i j
    rw [smul_apply, one_apply_eq_self, Pi.smul_apply, smul_eq_mul,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h : i = j <;> simp [h]

private lemma continuous_clmToMatrixAlgHom :
    Continuous (clmToMatrixAlgHom (ι := ι)) := by
  refine continuous_matrix fun i j ↦ ?_
  have hcoord : (fun T : (ι → ℝ) →L[ℝ] (ι → ℝ) ↦ clmToMatrixAlgHom T i j) =
      fun T ↦ T (Pi.single j 1) i := by
    funext T
    exact LinearMap.toMatrixAlgEquiv'_apply (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) i j
  rw [hcoord]
  exact (continuous_apply i).comp
    ((ContinuousLinearMap.apply ℝ (ι → ℝ) (Pi.single j 1)).continuous)

private lemma clmToMatrixAlgHom_mulVecLin (M : Matrix ι ι ℝ) :
    clmToMatrixAlgHom (LinearMap.toContinuousLinearMap M.mulVecLin) = M := by
  ext i j
  change (LinearMap.toContinuousLinearMap M.mulVecLin) (Pi.single j 1) i = M i j
  rw [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec_single,
    MulOpposite.op_one, one_smul, Matrix.col_apply]

private lemma clmToMatrixAlgHom_mulVec (T : (ι → ℝ) →L[ℝ] (ι → ℝ)) (v : ι → ℝ) :
    (clmToMatrixAlgHom T) *ᵥ v = T v :=
  congrArg (fun f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) ↦ f v)
    (Matrix.toLinAlgEquiv'_toMatrixAlgEquiv' (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)))

private lemma exp_matrix_eq_clmToMatrixAlgHom (M : Matrix ι ι ℝ) :
    NormedSpace.exp M =
      clmToMatrixAlgHom (NormedSpace.exp (LinearMap.toContinuousLinearMap M.mulVecLin)) := by
  let L := LinearMap.toContinuousLinearMap M.mulVecLin
  have hsumL := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) L
  have hsumM :
      HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • M ^ k) (clmToMatrixAlgHom (NormedSpace.exp L)) := by
    have hmap := hsumL.map clmToMatrixAlgHom.toAddMonoidHom continuous_clmToMatrixAlgHom
    refine hmap.congr_fun fun k ↦ ?_
    dsimp [Function.comp_def]
    rw [map_smul, map_pow, clmToMatrixAlgHom_mulVecLin]
  rw [NormedSpace.exp_eq_tsum ℝ]
  exact hsumM.tsum_eq

private lemma exp_smul_mulVec_eq_clm (M : Matrix ι ι ℝ) (t : ℝ) (v : ι → ℝ) :
    NormedSpace.exp (t • M) *ᵥ v =
      NormedSpace.exp (t • LinearMap.toContinuousLinearMap M.mulVecLin) v := by
  have hsmul : t • LinearMap.toContinuousLinearMap M.mulVecLin =
      LinearMap.toContinuousLinearMap (t • M).mulVecLin := by
    ext x i
    simp
  rw [hsmul, exp_matrix_eq_clmToMatrixAlgHom (t • M), clmToMatrixAlgHom_mulVec]

/-- Differentiating the matrix exponential action `t ↦ NormedSpace.exp (t • A) *ᵥ v` gives
`A *ᵥ (NormedSpace.exp (t • A) *ᵥ v)`. -/
theorem _root_.PaperLib.Analysis.ODE.hasDerivAt_exp_smul_mulVec
    (A : Matrix ι ι ℝ) (v : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) *ᵥ v)
      (A *ᵥ (NormedSpace.exp (t • A) *ᵥ v)) t := by
  let L := LinearMap.toContinuousLinearMap A.mulVecLin
  have heq : (fun s : ℝ ↦ NormedSpace.exp (s • A) *ᵥ v) =
      fun s : ℝ ↦ NormedSpace.exp (s • L) v :=
    funext fun s ↦ exp_smul_mulVec_eq_clm A s v
  rw [heq, exp_smul_mulVec_eq_clm]
  simpa [L] using
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) L t).clm_apply (hasDerivAt_const t v)

/-- **Exact exponential splitting for semisimple zero-eigenspace projections.**
If `IsIdempotentElem P`, `A * P = 0`, and `P * A = 0`, then for every `t : ℝ`,
`NormedSpace.exp (t • A) = P + NormedSpace.exp (t • (A - P)) - Real.exp (-t) • P`. -/
theorem exp_smul_eq_proj_add {A P : Matrix ι ι ℝ}
    (hP : IsIdempotentElem P) (hAP : A * P = 0) (hPA : P * A = 0) (t : ℝ) :
    NormedSpace.exp (t • A) = P + NormedSpace.exp (t • (A - P)) - Real.exp (-t) • P := by
  let LA : (ι → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap A.mulVecLin
  let LP : (ι → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap P.mulVecLin
  have hLP : LP * LP = LP := by
    ext v i
    have h := congrFun (congrArg Matrix.mulVec hP.eq) v
    simpa [LP, Matrix.mulVec_mulVec] using congrFun h i
  have hLAP : LA * LP = 0 := by
    ext v i
    have h := congrFun (congrArg Matrix.mulVec hAP) v
    simpa [LA, LP, Matrix.mulVec_mulVec] using congrFun h i
  have hLPA : LP * LA = 0 := by
    ext v i
    have h := congrFun (congrArg Matrix.mulVec hPA) v
    simpa [LA, LP, Matrix.mulVec_mulVec] using congrFun h i
  let E : ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ) := fun s ↦ NormedSpace.exp (s • (LA - LP))
  have hE : ∀ s : ℝ, HasDerivAt E ((LA - LP) * E s) s :=
    fun s ↦ hasDerivAt_exp_smul_const' (𝕂 := ℝ) (LA - LP) s
  have hLPE : ∀ s : ℝ, LP * E s = Real.exp (-s) • LP := by
    let g : ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ) := fun s ↦ LP * E s - Real.exp (-s) • LP
    have hg : ∀ s : ℝ, HasDerivAt g ((-1 : (ι → ℝ) →L[ℝ] (ι → ℝ)) * g s) s := by
      intro s
      have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (Real.exp (-s) * -1) s :=
        (hasDerivAt_neg s).exp
      have h1 : HasDerivAt (fun τ ↦ LP * E τ) (LP * ((LA - LP) * E s)) s :=
        ((hasDerivAt_const s LP).mul (hE s)).congr_deriv (by simp)
      have h2 : HasDerivAt (fun τ ↦ Real.exp (-τ) • LP) ((Real.exp (-s) * -1) • LP) s :=
        hexp.smul_const LP
      refine (h1.sub h2).congr_deriv ?_
      rw [← mul_assoc, mul_sub, hLPA, hLP, zero_sub]
      simp only [g, neg_mul, one_mul, mul_neg_one, neg_smul]
      abel
    intro s
    have hsol := TauCeti.eq_dysonSeriesLeft_mul continuous_const hg s
    have hg0 : g 0 = 0 := by simp [g, E]
    rw [hg0, mul_zero] at hsol
    exact sub_eq_zero.1 hsol
  let F : ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ) := fun s ↦ LP + E s - Real.exp (-s) • LP
  have hF : ∀ s : ℝ, HasDerivAt F (LA * F s) s := by
    intro s
    have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (Real.exp (-s) * -1) s :=
      (hasDerivAt_neg s).exp
    have h1 : HasDerivAt (fun τ ↦ LP + E τ) (0 + (LA - LP) * E s) s :=
      (hasDerivAt_const s LP).add (hE s)
    have h2 : HasDerivAt (fun τ ↦ Real.exp (-τ) • LP) ((Real.exp (-s) * -1) • LP) s :=
      hexp.smul_const LP
    refine (h1.sub h2).congr_deriv ?_
    simp only [F, zero_add]
    rw [mul_sub, mul_add, hLAP, mul_smul_comm, hLAP, smul_zero, zero_add, sub_zero,
      sub_mul, hLPE s, mul_neg_one, neg_smul]
    abel
  have hF_eq := TauCeti.eq_dysonSeriesLeft_mul continuous_const hF t
  rw [TauCeti.dysonSeriesLeft_const] at hF_eq
  have hF0 : F 0 = 1 := by simp [F, E]
  rw [hF0, mul_one] at hF_eq
  have hmap : clmToMatrixAlgHom (F t) = clmToMatrixAlgHom (NormedSpace.exp (t • LA)) :=
    congrArg clmToMatrixAlgHom hF_eq
  have hLA_eq : NormedSpace.exp (t • A) = clmToMatrixAlgHom (NormedSpace.exp (t • LA)) := by
    simpa [LA, map_smul] using exp_matrix_eq_clmToMatrixAlgHom (t • A)
  have hsub_eq : NormedSpace.exp (t • (A - P)) = clmToMatrixAlgHom (E t) := by
    have h1 := exp_matrix_eq_clmToMatrixAlgHom (t • (A - P))
    have hsmul : LinearMap.toContinuousLinearMap (t • (A - P)).mulVecLin = t • (LA - LP) := by
      ext v i
      simp [LA, LP]
    rwa [hsmul] at h1
  rw [hLA_eq, ← hmap]
  dsimp only [F]
  rw [map_sub, map_add, map_smul, ← hsub_eq]
  simp only [LP, clmToMatrixAlgHom_mulVecLin]

/-- **Exponential convergence of the matrix exponential toward the projection.**
Under the hypotheses of `Matrix.isHurwitzStable_sub_of_idempotent`, there exist `K > 0` and
`α > 0` such that for every `t ≥ 0`:
1. `‖NormedSpace.exp (t • A) *ᵥ v - P *ᵥ v‖ ≤ K * Real.exp (-α * t) * ‖v - P *ᵥ v‖` for all
   `v : ι → ℝ`;
2. `|NormedSpace.exp (t • A) i j - P i j| ≤ K * Real.exp (-α * t)` for all `i j : ι`. -/
theorem exists_exp_decay_exp_smul_sub_proj {A P : Matrix ι ι ℝ}
    (hP : IsIdempotentElem P) (hAP : A * P = 0) (hPA : P * A = 0)
    (hker : ∀ v : ι → ℝ, A *ᵥ v = 0 → P *ᵥ v = v)
    (hspec : ∀ z : ℂ, aeval z A.charpoly = 0 → z ≠ 0 → z.re < 0) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      (∀ t : ℝ, 0 ≤ t → ∀ v : ι → ℝ,
        ‖NormedSpace.exp (t • A) *ᵥ v - P *ᵥ v‖ ≤ K * Real.exp (-α * t) * ‖v - P *ᵥ v‖) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ i j : ι,
        |NormedSpace.exp (t • A) i j - P i j| ≤ K * Real.exp (-α * t)) := by
  obtain ⟨K₁, α, hK₁, hα, hdecay⟩ := exists_exp_decay_sub_proj hP hAP hPA hker hspec
  let C : ℝ := 1 + ‖LinearMap.toContinuousLinearMap P.mulVecLin‖
  have hC : 1 ≤ C := by simp [C, norm_nonneg]
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  refine ⟨K₁ * C, α, mul_pos hK₁ hC_pos, hα, ?_, ?_⟩
  · intro t ht v
    have hx := hdecay (fun s ↦ NormedSpace.exp (s • A) *ᵥ v)
      (PaperLib.Analysis.ODE.hasDerivAt_exp_smul_mulVec A v) t ht
    simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec] at hx
    have hKle : K₁ * Real.exp (-α * t) * ‖v - P *ᵥ v‖ ≤
        (K₁ * C) * Real.exp (-α * t) * ‖v - P *ᵥ v‖ := by
      have hK1_le : K₁ ≤ K₁ * C := le_mul_of_one_le_right hK₁.le hC
      gcongr
    exact hx.trans hKle
  · intro t ht i j
    let ej : ι → ℝ := Pi.single j 1
    have hx := hdecay (fun s ↦ NormedSpace.exp (s • A) *ᵥ ej)
      (PaperLib.Analysis.ODE.hasDerivAt_exp_smul_mulVec A ej) t ht
    simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec] at hx
    have hcomp : |NormedSpace.exp (t • A) i j - P i j| ≤
        ‖NormedSpace.exp (t • A) *ᵥ ej - P *ᵥ ej‖ := by
      have h1 : (NormedSpace.exp (t • A) *ᵥ ej - P *ᵥ ej) i =
          NormedSpace.exp (t • A) i j - P i j := by
        simp [ej, Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply]
      rw [← h1]
      exact norm_le_pi_norm (NormedSpace.exp (t • A) *ᵥ ej - P *ᵥ ej) i
    have hej_norm : ‖ej‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro k
      by_cases hk : k = j
      · subst hk; simp [ej]
      · simp [ej, hk]
    have hP_bound : ‖ej - P *ᵥ ej‖ ≤ C := by
      calc
        ‖ej - P *ᵥ ej‖ ≤ ‖ej‖ + ‖P *ᵥ ej‖ := norm_sub_le _ _
        _ ≤ 1 + ‖LinearMap.toContinuousLinearMap P.mulVecLin‖ * ‖ej‖ := by
          gcongr
          exact ContinuousLinearMap.le_opNorm (LinearMap.toContinuousLinearMap P.mulVecLin) ej
        _ ≤ 1 + ‖LinearMap.toContinuousLinearMap P.mulVecLin‖ * 1 := by
          gcongr
        _ = C := by simp [C]
    calc
      |NormedSpace.exp (t • A) i j - P i j| ≤
          ‖NormedSpace.exp (t • A) *ᵥ ej - P *ᵥ ej‖ := hcomp
      _ ≤ K₁ * Real.exp (-α * t) * ‖ej - P *ᵥ ej‖ := hx
      _ ≤ K₁ * Real.exp (-α * t) * C := by gcongr
      _ = K₁ * C * Real.exp (-α * t) := by ring

/-- **Matrix exponential convergence to the zero-eigenspace projection.**
Under the hypotheses of `Matrix.isHurwitzStable_sub_of_idempotent`,
`NormedSpace.exp (t • A) → P` in `Matrix ι ι ℝ` as `t → +∞`. -/
theorem tendsto_exp_smul_eq_proj {A P : Matrix ι ι ℝ}
    (hP : IsIdempotentElem P) (hAP : A * P = 0) (hPA : P * A = 0)
    (hker : ∀ v : ι → ℝ, A *ᵥ v = 0 → P *ᵥ v = v)
    (hspec : ∀ z : ℂ, aeval z A.charpoly = 0 → z ≠ 0 → z.re < 0) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • A)) atTop (𝓝 P) := by
  obtain ⟨K, α, _, hα, _, hentry⟩ :=
    exists_exp_decay_exp_smul_sub_proj hP hAP hPA hker hspec
  have hcont : Continuous (Matrix.of : (ι → ι → ℝ) → Matrix ι ι ℝ) :=
    continuous_matrix fun i j ↦ continuous_apply_apply i j
  have hpi : Tendsto (fun (t : ℝ) (i j : ι) ↦ NormedSpace.exp (t • A) i j) atTop
      (𝓝 fun i j ↦ P i j) := by
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_pi_nhds]
    intro j
    refine tendsto_sub_nhds_zero_iff.1 ?_
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ K * Real.exp (-α * t)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      simpa [Real.norm_eq_abs] using hentry t ht i j
    · have harg : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hα)
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp harg
      simpa [mul_zero] using hexp.const_mul K
  exact (hcont.tendsto (fun i j ↦ P i j)).comp hpi

end MatrixExponential

/-! ### Positive `Fin 3` Witness and `Fin 2` Sharpness Witnesses -/

section Witnesses

/-- Non-diagonal `3 × 3` matrix `[[0, 0, 0], [1, -1, 1], [1, -1, -1]]` with rank-1 semisimple
zero eigenspace spanned by `(1, 1, 0)` and complex conjugate eigenvalues `-1 ± i`. -/
def semisimpleWitnessMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then 0
    else if i = 1 then (if j = 0 then 1 else if j = 1 then -1 else 1)
    else (if j = 0 then 1 else -1)

/-- Definitional unfolding of `Matrix.semisimpleWitnessMatrix`. -/
theorem semisimpleWitnessMatrix_def :
    semisimpleWitnessMatrix = Matrix.of fun i j : Fin 3 ↦
      if i = 0 then (0 : ℝ)
      else if i = 1 then (if j = 0 then 1 else if j = 1 then -1 else 1)
      else (if j = 0 then 1 else -1) := by rfl

/-- Entrywise evaluation of `Matrix.semisimpleWitnessMatrix`. -/
@[simp, grind =]
theorem semisimpleWitnessMatrix_apply (i j : Fin 3) :
    semisimpleWitnessMatrix i j =
      if i = 0 then (0 : ℝ)
      else if i = 1 then (if j = 0 then 1 else if j = 1 then -1 else 1)
      else (if j = 0 then 1 else -1) := by rfl

/-- Non-diagonal rank-1 idempotent projection `[[1, 0, 0], [1, 0, 0], [0, 0, 0]]` onto the zero
eigenspace of `Matrix.semisimpleWitnessMatrix`. -/
def semisimpleWitnessProj : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if (i = 0 ∨ i = 1) ∧ j = 0 then 1 else 0

/-- Definitional unfolding of `Matrix.semisimpleWitnessProj`. -/
theorem semisimpleWitnessProj_def :
    semisimpleWitnessProj =
      Matrix.of fun i j : Fin 3 ↦ if (i = 0 ∨ i = 1) ∧ j = 0 then (1 : ℝ) else 0 := by rfl

/-- Entrywise evaluation of `Matrix.semisimpleWitnessProj`. -/
@[simp, grind =]
theorem semisimpleWitnessProj_apply (i j : Fin 3) :
    semisimpleWitnessProj i j = if (i = 0 ∨ i = 1) ∧ j = 0 then (1 : ℝ) else 0 := by rfl

/-- Nilpotent `2 × 2` Jordan block `[[0, 1], [0, 0]]` whose zero eigenvalue is non-semisimple. -/
def nilpotentJordanTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

/-- Definitional unfolding of `Matrix.nilpotentJordanTwo`. -/
theorem nilpotentJordanTwo_def :
    nilpotentJordanTwo =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0 := by rfl

/-- Entrywise evaluation of `Matrix.nilpotentJordanTwo`. -/
@[simp, grind =]
theorem nilpotentJordanTwo_apply (i j : Fin 2) :
    nilpotentJordanTwo i j = if i = 0 ∧ j = 1 then (1 : ℝ) else 0 := by rfl

/-- Diagonal `2 × 2` matrix `diagonal ![0, 1]` having a semisimple zero eigenvalue and an unstable
positive eigenvalue `1`. -/
def unstableDiagTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![0, 1]

/-- Definitional unfolding of `Matrix.unstableDiagTwo`. -/
theorem unstableDiagTwo_def :
    unstableDiagTwo = Matrix.diagonal (![0, 1] : Fin 2 → ℝ) := by rfl

/-- Entrywise evaluation of `Matrix.unstableDiagTwo`. -/
@[simp, grind =]
theorem unstableDiagTwo_apply (i j : Fin 2) :
    unstableDiagTwo i j = Matrix.diagonal (![0, 1] : Fin 2 → ℝ) i j := by rfl

/-- Zero-eigenspace projection `diagonal ![1, 0]` associated with `Matrix.unstableDiagTwo`. -/
def unstableDiagTwoProj : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, 0]

/-- Definitional unfolding of `Matrix.unstableDiagTwoProj`. -/
theorem unstableDiagTwoProj_def :
    unstableDiagTwoProj = Matrix.diagonal (![1, 0] : Fin 2 → ℝ) := by rfl

/-- Entrywise evaluation of `Matrix.unstableDiagTwoProj`. -/
@[simp, grind =]
theorem unstableDiagTwoProj_apply (i j : Fin 2) :
    unstableDiagTwoProj i j = Matrix.diagonal (![1, 0] : Fin 2 → ℝ) i j := by rfl

private lemma semisimpleWitnessMatrix_charpoly :
    semisimpleWitnessMatrix.charpoly = X * (X ^ 2 + 2 * X + 2) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  have h00 : semisimpleWitnessMatrix.charmatrix 0 0 = X := by simp [Matrix.charmatrix_apply_eq]
  have h11 : semisimpleWitnessMatrix.charmatrix 1 1 = X + 1 := by
    simp [Matrix.charmatrix_apply_eq, sub_neg_eq_add]
  have h22 : semisimpleWitnessMatrix.charmatrix 2 2 = X + 1 := by
    simp [Matrix.charmatrix_apply_eq, sub_neg_eq_add]
  have h01 : semisimpleWitnessMatrix.charmatrix 0 1 = 0 := by
    rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)]; simp
  have h02 : semisimpleWitnessMatrix.charmatrix 0 2 = 0 := by
    rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)]; simp
  have h12 : semisimpleWitnessMatrix.charmatrix 1 2 = -1 := by
    rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)]; simp
  have h21 : semisimpleWitnessMatrix.charmatrix 2 1 = 1 := by
    rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)]; simp
  rw [h00, h11, h22, h01, h02, h12, h21]
  ring

private lemma semisimpleWitnessProj_finrank :
    Module.finrank ℝ (LinearMap.range semisimpleWitnessProj.mulVecLin) = 1 := by
  let b : Fin 3 → ℝ := ![1, 1, 0]
  have hrange : LinearMap.range semisimpleWitnessProj.mulVecLin = Submodule.span ℝ {b} := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      refine Submodule.mem_span_singleton.2 ⟨v 0, ?_⟩
      ext i
      fin_cases i <;> simp [b, Matrix.mulVec, dotProduct]
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨Pi.single 0 1, ?_⟩
      ext i
      fin_cases i <;> simp [b, Matrix.mulVec, dotProduct]
  rw [hrange, finrank_span_singleton]
  intro hb
  have h0 := congrFun hb 0
  simp [b] at h0

/-- **Non-diagonal `3 × 3` positive witness.** `Matrix.semisimpleWitnessMatrix` and
`Matrix.semisimpleWitnessProj` satisfy all hypotheses of the semisimple flow convergence theory,
have complex eigenvalues `-1 ± i`, obey `IsHurwitzStable (A - P)`, have
`A.charpoly.rootMultiplicity 0 = 1`, and satisfy `NormedSpace.exp (t • A) → P` as `t → +∞`. -/
theorem semisimpleWitness_properties :
    IsIdempotentElem semisimpleWitnessProj ∧
      semisimpleWitnessMatrix * semisimpleWitnessProj = 0 ∧
      semisimpleWitnessProj * semisimpleWitnessMatrix = 0 ∧
      (∀ v : Fin 3 → ℝ, semisimpleWitnessMatrix *ᵥ v = 0 → semisimpleWitnessProj *ᵥ v = v) ∧
      aeval (-1 + Complex.I) semisimpleWitnessMatrix.charpoly = 0 ∧
      aeval (-1 - Complex.I) semisimpleWitnessMatrix.charpoly = 0 ∧
      IsHurwitzStable (semisimpleWitnessMatrix - semisimpleWitnessProj) ∧
      semisimpleWitnessMatrix.charpoly.rootMultiplicity 0 = 1 ∧
      Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • semisimpleWitnessMatrix))
        atTop (𝓝 semisimpleWitnessProj) := by
  have hP : IsIdempotentElem semisimpleWitnessProj := by
    rw [IsIdempotentElem]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  have hAP : semisimpleWitnessMatrix * semisimpleWitnessProj = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  have hPA : semisimpleWitnessProj * semisimpleWitnessMatrix = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  have hker : ∀ v : Fin 3 → ℝ,
      semisimpleWitnessMatrix *ᵥ v = 0 → semisimpleWitnessProj *ᵥ v = v := by
    intro v hv
    have h1 := congrFun hv 1
    have h2 := congrFun hv 2
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h1 h2
    norm_num [semisimpleWitnessMatrix_apply] at h1 h2
    ext i
    fin_cases i
    · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      norm_num [semisimpleWitnessProj_apply]
    · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      norm_num [semisimpleWitnessProj_apply]
      linarith
    · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      norm_num [semisimpleWitnessProj_apply]
      linarith
  have hspec : ∀ z : ℂ, aeval z semisimpleWitnessMatrix.charpoly = 0 → z ≠ 0 → z.re < 0 := by
    intro z hz hz0
    simp only [semisimpleWitnessMatrix_charpoly, map_mul, map_add, map_pow, aeval_X, map_ofNat,
      mul_eq_zero] at hz
    have hq : z ^ 2 + 2 * z + 2 = 0 := hz.resolve_left hz0
    have hre : z.re * z.re - z.im * z.im + 2 * z.re + 2 = 0 := by
      simpa [sq, Complex.mul_re] using congrArg Complex.re hq
    have him : 2 * (z.re + 1) * z.im = 0 := by
      have him0 := congrArg Complex.im hq
      simp only [Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.zero_im, sq] at him0
      linarith
    have him_ne : z.im ≠ 0 := by
      intro him0
      rw [him0] at hre
      nlinarith
    have hre_eq : z.re + 1 = 0 :=
      (mul_eq_zero.1 ((mul_eq_zero.1 him).resolve_right him_ne)).resolve_left two_ne_zero
    linarith
  have heig1 : aeval (-1 + Complex.I) semisimpleWitnessMatrix.charpoly = 0 := by
    rw [semisimpleWitnessMatrix_charpoly, map_mul]
    have hq : aeval (-1 + Complex.I) ((X : ℝ[X]) ^ 2 + 2 * X + 2) = 0 := by
      simp only [map_add, map_mul, map_pow, aeval_X, map_ofNat]
      linear_combination (Complex.I_sq)
    rw [hq, mul_zero]
  have heig2 : aeval (-1 - Complex.I) semisimpleWitnessMatrix.charpoly = 0 := by
    rw [semisimpleWitnessMatrix_charpoly, map_mul]
    have hq : aeval (-1 - Complex.I) ((X : ℝ[X]) ^ 2 + 2 * X + 2) = 0 := by
      simp only [map_add, map_mul, map_pow, aeval_X, map_ofNat]
      linear_combination (Complex.I_sq)
    rw [hq, mul_zero]
  have hH := isHurwitzStable_sub_of_idempotent hP hAP hPA hker hspec
  have hmult : semisimpleWitnessMatrix.charpoly.rootMultiplicity 0 = 1 := by
    rw [rootMultiplicity_zero_charpoly_of_idempotent hP hAP hPA hker,
      semisimpleWitnessProj_finrank]
  have htend := tendsto_exp_smul_eq_proj hP hAP hPA hker hspec
  exact ⟨hP, hAP, hPA, hker, heig1, heig2, hH, hmult, htend⟩

/-- **Sharpness witness: non-semisimple nilpotent Jordan block.**
The matrix `[[0, 1], [0, 0]]` has `0` as a root of multiplicity `2` in its characteristic
polynomial, yet admits no matrix `P` annihilating it on the left while fixing `ker A`. -/
theorem nilpotentJordanTwo_not_exists_semisimpleProj :
    nilpotentJordanTwo.charpoly.rootMultiplicity 0 = 2 ∧
      ¬∃ P : Matrix (Fin 2) (Fin 2) ℝ,
        IsIdempotentElem P ∧ nilpotentJordanTwo * P = 0 ∧ P * nilpotentJordanTwo = 0 ∧
        (∀ v : Fin 2 → ℝ, nilpotentJordanTwo *ᵥ v = 0 → P *ᵥ v = v) := by
  have hchar : nilpotentJordanTwo.charpoly = X ^ 2 := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    have h00 : nilpotentJordanTwo.charmatrix 0 0 = X := by
      simp [Matrix.charmatrix_apply_eq]
    have h11 : nilpotentJordanTwo.charmatrix 1 1 = X := by
      simp [Matrix.charmatrix_apply_eq]
    have h01 : nilpotentJordanTwo.charmatrix 0 1 = -1 := by
      rw [Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1)]
      simp
    have h10 : nilpotentJordanTwo.charmatrix 1 0 = 0 := by
      rw [Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0)]
      simp
    rw [h00, h11, h01, h10]
    ring
  have hmult : nilpotentJordanTwo.charpoly.rootMultiplicity 0 = 2 := by
    rw [hchar]
    have h := Polynomial.rootMultiplicity_X_sub_C_pow (a := (0 : ℝ)) (n := 2)
    rw [map_zero, sub_zero] at h
    exact h
  refine ⟨hmult, ?_⟩
  rintro ⟨P, _, _, hPA, hker⟩
  let e₀ : Fin 2 → ℝ := ![1, 0]
  let e₁ : Fin 2 → ℝ := ![0, 1]
  have he0_ker : nilpotentJordanTwo *ᵥ e₀ = 0 := by
    ext i
    fin_cases i <;> simp [e₀, Matrix.mulVec, dotProduct]
  have he1_img : nilpotentJordanTwo *ᵥ e₁ = e₀ := by
    ext i
    fin_cases i <;> simp [e₀, e₁, Matrix.mulVec, dotProduct]
  have hPe0 : P *ᵥ e₀ = e₀ := hker e₀ he0_ker
  have h0 : P *ᵥ e₀ = 0 := by
    calc
      P *ᵥ e₀ = P *ᵥ (nilpotentJordanTwo *ᵥ e₁) := by rw [he1_img]
      _ = (P * nilpotentJordanTwo) *ᵥ e₁ := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hPA, Matrix.zero_mulVec]
  have hcontra := congrFun (hPe0.symm.trans h0) 0
  simp [e₀] at hcontra

/-- **Sharpness witness: failure of the left-half-plane nonzero spectral bound.**
The matrix `diagonal ![0, 1]` and projection `diagonal ![1, 0]` satisfy all projection and kernel
hypotheses (`hP`, `hAP`, `hPA`, `hker`), yet fail the nonzero-eigenvalue hypothesis `z.re < 0`,
and `diagonal ![0, 1] - diagonal ![1, 0]` is not Hurwitz stable. -/
theorem unstableDiagTwo_not_isHurwitzStable_sub :
    IsIdempotentElem unstableDiagTwoProj ∧
      unstableDiagTwo * unstableDiagTwoProj = 0 ∧
      unstableDiagTwoProj * unstableDiagTwo = 0 ∧
      (∀ v : Fin 2 → ℝ, unstableDiagTwo *ᵥ v = 0 → unstableDiagTwoProj *ᵥ v = v) ∧
      ¬(∀ z : ℂ, aeval z unstableDiagTwo.charpoly = 0 → z ≠ 0 → z.re < 0) ∧
      ¬IsHurwitzStable (unstableDiagTwo - unstableDiagTwoProj) := by
  have hP : IsIdempotentElem unstableDiagTwoProj := by
    rw [IsIdempotentElem]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hAP : unstableDiagTwo * unstableDiagTwoProj = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hPA : unstableDiagTwoProj * unstableDiagTwo = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hker : ∀ v : Fin 2 → ℝ, unstableDiagTwo *ᵥ v = 0 → unstableDiagTwoProj *ᵥ v = v := by
    intro v hv
    have hv1 : v 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 1
    ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hv1.symm
  have hnot_spec : ¬(∀ z : ℂ, aeval z unstableDiagTwo.charpoly = 0 → z ≠ 0 → z.re < 0) := by
    intro hspec
    have h1 : aeval (1 : ℂ) unstableDiagTwo.charpoly = 0 := by
      rw [unstableDiagTwo_def, Matrix.charpoly_diagonal]
      simp [Fin.prod_univ_two]
    have hre := hspec 1 h1 one_ne_zero
    norm_num at hre
  have hnot_hurwitz : ¬IsHurwitzStable (unstableDiagTwo - unstableDiagTwoProj) := by
    intro hH
    have hchar1 : aeval (1 : ℂ) (unstableDiagTwo - unstableDiagTwoProj).charpoly = 0 := by
      have hsub : unstableDiagTwo - unstableDiagTwoProj = Matrix.diagonal ![-1, 1] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      rw [hsub, Matrix.charpoly_diagonal]
      simp [Fin.prod_univ_two]
    have hre := isHurwitzStable_iff.1 hH 1 hchar1
    norm_num at hre
  exact ⟨hP, hAP, hPA, hker, hnot_spec, hnot_hurwitz⟩

end Witnesses

end Matrix
