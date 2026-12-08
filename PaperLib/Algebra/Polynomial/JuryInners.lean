/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.List.SignVariations
public import PaperLib.FieldTheory.RealClosure.HermiteTraceForm
public import PaperLib.LinearAlgebra.Matrix.PrincipalMinorPower
public import PaperLib.NumberTheory.AlgebraicIntegers.PowerSum

import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.Polynomial.Quotient
import PaperLib.RingTheory.AdjoinRoot.Localization
import TauCeti.Data.List.SignVariations
import TauCeti.LinearAlgebra.Matrix.LDU
import TauCeti.LinearAlgebra.Trace.Exact
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.NormTrace.BaseChange

/-!
# Jury Inner Matrices, Hermite Trace Forms, and Real-Root Counting

This module develops Jury's inner matrix and inner determinants for univariate polynomials,
establishes the Toeplitz–Hermite determinant identity relating `PaperLib.Polynomial.juryInnerDet`
to leading principal minors of `PaperLib.Polynomial.hermiteMatrix p 1`, proves Jacobi's signature
formula from symmetric `LDLᵀ` factorization, and deduces Jury's real-root counting theorem via sign
variations of the Jury inner determinants. All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Polynomial.juryInnerMatrix`, `PaperLib.Polynomial.juryInnerSubmatrix`,
  `PaperLib.Polynomial.juryInnerDet`: the `(2 * m - 1) × (2 * m - 1)` Jury inner matrix, its
  centered `(2 * k + 1) × (2 * k + 1)` inner submatrices, and its inner determinants `Δ_{2k+1}`.
* `PaperLib.Polynomial.juryAltDetList`, `PaperLib.Polynomial.juryDetList`: the alternating and
  unalternated Jury inner determinant sign sequences of length `m + 1`.

## Main results

* `PaperLib.Polynomial.trace_adjoinRoot_X_pow_eq_newtonPowerSum`,
  `PaperLib.Polynomial.hermiteMatrix_one_apply_eq_newtonPowerSum`: trace of `X ^ t` in
  `AdjoinRoot p` and entries of `PaperLib.Polynomial.hermiteMatrix p 1` expressed as formal
  Girard–Newton power sums of the monic normalization `p * C (p.coeff m)⁻¹`.
* `PaperLib.Polynomial.juryInnerMatrix_apply`, `PaperLib.Polynomial.juryInnerMatrix_apply_of_lt`,
  `PaperLib.Polynomial.juryInnerMatrix_apply_of_ge`, `PaperLib.Polynomial.juryInnerSubmatrix_apply`,
  `PaperLib.Polynomial.juryInnerDet_of_lt`, `PaperLib.Polynomial.juryInnerDet_of_not_lt`,
  `PaperLib.Polynomial.juryInnerDet_zero`, `PaperLib.Polynomial.juryInnerDet_pred_self`,
  `PaperLib.Polynomial.juryInnerMatrix_map`, `PaperLib.Polynomial.juryInnerSubmatrix_map`,
  `PaperLib.Polynomial.juryInnerDet_map`: entrywise, specialization, and ring-homomorphism API for
  Jury inner matrices and determinants.
* `PaperLib.Polynomial.juryInnerDet_eq_coeff_pow_mul_leadingPrincipalMinor`: Toeplitz–Hermite
  determinant bridge
  `juryInnerDet p m k = p.coeff m ^ (2 * k + 1) * (hermiteMatrix p 1).leadingPrincipalMinor _`.
* `PaperLib.Matrix.signature_eq_sum_sign_leadingPrincipalMinor`: Jacobi's signature formula for a
  symmetric matrix with nonvanishing leading principal minors.
* `PaperLib.List.signVariations_altConsOfFn_sub_signVariations_consOfFn`: sign-variation difference
  identity for alternating and unalternated nonzero sequences.
* `PaperLib.Polynomial.card_roots_toFinset_eq_sub_signVariations_juryInnerDet`,
  `PaperLib.Polynomial.card_roots_toFinset_eq_sub_signVariations_juryInnerDet_of_isRealClosed`:
  Jury's real-root counting theorem in any real closure `R / K` and over any ordered real closed
  field.

## References

* E. I. Jury, *The theory and applications of the inners*, Proceedings of the IEEE (1975),
  `doi:10.1109/proc.1975.9880`.
* E. Jury and S. Ahn, *A computational algorithm for inners*, IEEE Transactions on Automatic Control
  (1972), `doi:10.1109/tac.1972.1100041`.
* S. Basu, R. Pollack, and M.-F. Roy, *Algorithms in Real Algebraic Geometry*, Springer (2003),
  `doi:10.1007/978-3-662-05355-3`.
* M. Marden, *Geometry of Polynomials*, American Mathematical Society (1949),
  `doi:10.1090/surv/003`.
* Q. I. Rahman and G. Schmeisser, *Analytic Theory of Polynomials*, Oxford University Press (2002),
  `doi:10.1093/oso/9780198534938.001.0001`.

## Tags

Jury inner matrix, Hermite trace form, Jacobi signature formula, real-root counting, sign variations
-/

public section

open scoped BigOperators

namespace PaperLib.Polynomial

open _root_.Polynomial

/-! ### 1. Trace-to-NewtonPowerSum bridge on `AdjoinRoot` -/

section TracePowerSum

private lemma trace_adjoinRoot_X_pow_eq_sum_roots {L : Type*} [Field L] {q : L[X]}
    (hmon : q.Monic) (hsp : q.Splits) (t : ℕ) :
    Algebra.trace L (AdjoinRoot q) (AdjoinRoot.mk q (X ^ t)) = (q.roots.map (· ^ t)).sum := by
  induction hn : q.natDegree generalizing q with
  | zero =>
    have hq1 : q = 1 := eq_one_of_monic_natDegree_zero hmon hn
    subst hq1
    simp [AdjoinRoot.mk_eq_zero.mpr (one_dvd _)]
  | succ k ih =>
    have hcard : q.roots.card = k + 1 := (splits_iff_card_roots.mp hsp).trans hn
    have hne : q.roots ≠ 0 := Multiset.card_pos.mp (by omega)
    obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hne
    obtain ⟨q', hq⟩ := dvd_iff_isRoot.mpr (isRoot_of_mem_roots hr)
    have hlin : X - C r ≠ 0 := X_sub_C_ne_zero r
    have hq'mon : q'.Monic := (monic_X_sub_C r).of_mul_monic_left (hq ▸ hmon)
    have hq'0 : q' ≠ 0 := hq'mon.ne_zero
    have hq'sp : q'.Splits := hsp.of_dvd hmon.ne_zero ⟨X - C r, by rw [hq, mul_comm]⟩
    have hq'deg : q'.natDegree = k := by
      have hd := congrArg natDegree hq
      rw [natDegree_mul hlin hq'0, natDegree_X_sub_C] at hd
      omega
    have hroots : q.roots = r ::ₘ q'.roots := by
      rw [hq, roots_mul (mul_ne_zero hlin hq'0), roots_X_sub_C, Multiset.singleton_add]
    have : Module.Finite L (AdjoinRoot ((X - C r) * q')) :=
      (AdjoinRoot.powerBasis (mul_ne_zero hlin hq'0)).finite
    let i : AdjoinRoot q' →ₗ[L] AdjoinRoot ((X - C r) * q') :=
      Submodule.mapQ ((Ideal.span {q'} : Ideal L[X]).restrictScalars L)
        ((Ideal.span {(X - C r) * q'} : Ideal L[X]).restrictScalars L)
        (LinearMap.mulLeft L (X - C r)) fun x hx ↦ by
          rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton] at hx
          rw [Submodule.mem_comap, Submodule.restrictScalars_mem, Ideal.mem_span_singleton]
          obtain ⟨u, rfl⟩ := hx
          exact ⟨u, by rw [LinearMap.mulLeft_apply, mul_assoc]⟩
    let π : AdjoinRoot ((X - C r) * q') →ₗ[L] AdjoinRoot (X - C r) :=
      (AdjoinRoot.algHomOfDvd L ((X - C r) * q') (X - C r) (dvd_mul_right _ _)).toLinearMap
    have hi_mk (g : L[X]) :
        i (AdjoinRoot.mk q' g) = AdjoinRoot.mk ((X - C r) * q') ((X - C r) * g) := rfl
    have hπ_mk (g : L[X]) :
        π (AdjoinRoot.mk ((X - C r) * q') g) = AdjoinRoot.mk (X - C r) g :=
      AdjoinRoot.algHomOfDvd_mk (R := L) (f := (X - C r) * q') (g := X - C r)
        (dvd_mul_right _ _) g
    have hi_inj : Function.Injective i := (injective_iff_map_eq_zero i).mpr fun x hx ↦ by
      obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
      rwa [hi_mk, AdjoinRoot.mk_eq_zero, mul_dvd_mul_iff_left hlin, ← AdjoinRoot.mk_eq_zero] at hx
    have hπ_surj : Function.Surjective π := fun y ↦
      let ⟨g, hg⟩ := AdjoinRoot.mk_surjective y
      ⟨AdjoinRoot.mk _ g, (hπ_mk g).trans hg⟩
    have hex : Function.Exact i π := fun x ↦ by
      obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
      rw [hπ_mk, AdjoinRoot.mk_eq_zero]
      refine ⟨fun ⟨u, hu⟩ ↦ ⟨AdjoinRoot.mk q' u, by rw [hi_mk, ← hu]⟩, fun ⟨y, hy⟩ ↦ ?_⟩
      obtain ⟨u, rfl⟩ := AdjoinRoot.mk_surjective y
      rw [hi_mk, AdjoinRoot.mk_eq_mk] at hy
      obtain ⟨v, hv⟩ := hy
      exact ⟨u - q' * v, by linear_combination -hv⟩
    have hstep :
        Algebra.trace L (AdjoinRoot ((X - C r) * q'))
            (AdjoinRoot.mk ((X - C r) * q') (X ^ t)) =
          Algebra.trace L (AdjoinRoot q') (AdjoinRoot.mk q' (X ^ t)) +
            Algebra.trace L (AdjoinRoot (X - C r)) (AdjoinRoot.mk (X - C r) (X ^ t)) := by
      rw [Algebra.trace_apply, Algebra.trace_apply, Algebra.trace_apply]
      refine LinearMap.trace_eq_add_of_exact hi_inj hπ_surj hex ?_ ?_
      · ext x
        obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
        simp only [LinearMap.comp_apply, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', hi_mk,
          ← map_mul]
        congr 1
        ring
      · ext x
        obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
        simp only [LinearMap.comp_apply, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', hπ_mk,
          ← map_mul]
    have hlin_tr :
        Algebra.trace L (AdjoinRoot (X - C r)) (AdjoinRoot.mk (X - C r) (X ^ t)) = r ^ t := by
      let e : AdjoinRoot (X - C r) ≃ₐ[L] L := quotientSpanXSubCAlgEquiv r
      have he : e (AdjoinRoot.mk (X - C r) (X ^ t)) = (X ^ t).eval r :=
        quotientSpanXSubCAlgEquiv_mk r (X ^ t)
      rw [← Algebra.trace_eq_of_algEquiv e (x := AdjoinRoot.mk (X - C r) (X ^ t)), he, eval_pow,
        eval_X, Algebra.trace_self_apply]
    conv_lhs => rw [hq]
    rw [hstep, hlin_tr, ih hq'mon hq'sp hq'deg, hroots, Multiset.map_cons,
      Multiset.sum_cons, add_comm]

private lemma monic_norm_props {K : Type*} [Field K] {p : K[X]} {m : ℕ}
    (hm : 0 < m) (hdeg : p.natDegree = m) :
    p ≠ 0 ∧ p.coeff m ≠ 0 ∧ (p * C (p.coeff m)⁻¹).Monic ∧
      (p * C (p.coeff m)⁻¹).natDegree = m := by
  have hp0 : p ≠ 0 := ne_zero_of_natDegree_gt (hdeg ▸ hm)
  have hlc : p.coeff m ≠ 0 := by
    simpa only [leadingCoeff, hdeg] using leadingCoeff_ne_zero.mpr hp0
  have hb_monic : (p * C (p.coeff m)⁻¹).Monic := by
    simpa only [leadingCoeff, hdeg] using monic_mul_leadingCoeff_inv hp0
  have hb_deg : (p * C (p.coeff m)⁻¹).natDegree = m := by
    rw [natDegree_mul_C (inv_ne_zero hlc), hdeg]
  exact ⟨hp0, hlc, hb_monic, hb_deg⟩

/-- Over a field `K`, for `p : K[X]` of positive degree `m = p.natDegree`, the algebra trace of
`AdjoinRoot.mk p (X ^ t)` equals the formal Girard–Newton power sum `b.newtonPowerSum m t` of
the monic normalization `b := p * C (p.coeff m)⁻¹`. -/
theorem trace_adjoinRoot_X_pow_eq_newtonPowerSum {K : Type*} [Field K] {p : K[X]} {m : ℕ}
    (hm : 0 < m) (hdeg : p.natDegree = m) (t : ℕ) :
    Algebra.trace K (AdjoinRoot p) (AdjoinRoot.mk p (X ^ t)) =
      (p * C (p.coeff m)⁻¹).newtonPowerSum m t := by
  let b : K[X] := p * C (p.coeff m)⁻¹
  obtain ⟨_, hlc, hb_monic, hb_deg⟩ := monic_norm_props hm hdeg
  obtain ⟨u, hu⟩ := isUnit_C.mpr (inv_ne_zero hlc).isUnit
  have hassoc : Associated p b := ⟨u, by rw [hu]⟩
  let eA : AdjoinRoot p ≃ₐ[K] AdjoinRoot b := AdjoinRoot.algEquivOfAssociated K p b hassoc
  have heA_mk : eA (AdjoinRoot.mk p (X ^ t)) = AdjoinRoot.mk b (X ^ t) :=
    AdjoinRoot.algHomOfDvd_mk hassoc.symm.dvd (X ^ t)
  let L := b.SplittingField
  have : Module.Free K (AdjoinRoot b) :=
    .of_basis (AdjoinRoot.powerBasisAux hb_monic.ne_zero)
  have : Module.Finite K (AdjoinRoot b) := (AdjoinRoot.powerBasis hb_monic.ne_zero).finite
  apply (algebraMap K L).injective
  have htrA : Algebra.trace K (AdjoinRoot p) (AdjoinRoot.mk p (X ^ t)) =
      Algebra.trace K (AdjoinRoot b) (AdjoinRoot.mk b (X ^ t)) := by
    rw [← Algebra.trace_eq_of_algEquiv eA (x := AdjoinRoot.mk p (X ^ t)), heA_mk]
  let eT := AdjoinRoot.algebraTensorAlgEquiv L b
  rw [htrA, ← TauCeti.Algebra.trace_baseChange_tmul (A := L),
    ← Algebra.trace_eq_of_algEquiv eT (x := (1 : L) ⊗ₜ[K] AdjoinRoot.mk b (X ^ t)),
    AdjoinRoot.algebraTensorAlgEquiv_one_tmul_mk, Polynomial.map_pow, map_X,
    trace_adjoinRoot_X_pow_eq_sum_roots (hb_monic.map _) (SplittingField.splits b) t,
    ← newtonPowerSum_eq_sum_roots (SplittingField.splits b) (hb_monic.map _)
      (by rw [hb_monic.natDegree_map, hb_deg]) t,
    newtonPowerSum_map]

/-- Each `(i, j)` entry of `PaperLib.Polynomial.hermiteMatrix p 1` agrees with
`b.newtonPowerSum m (i + j)` for the monic normalization `b := p * C (p.coeff m)⁻¹`
(`0 < m = p.natDegree`). -/
theorem hermiteMatrix_one_apply_eq_newtonPowerSum {K : Type*} [Field K] {p : K[X]} {m : ℕ}
    (hm : 0 < m) (hdeg : p.natDegree = m) (i j : Fin p.natDegree) :
    hermiteMatrix p 1 i j = (p * C (p.coeff m)⁻¹).newtonPowerSum m (i.val + j.val) := by
  rw [hermiteMatrix_apply, one_mul, trace_adjoinRoot_X_pow_eq_newtonPowerSum hm hdeg]

end TracePowerSum

/-! ### 2. Jury inner matrix, submatrices, and inner determinants -/

section JuryDefinitions

section Semiring

variable {R : Type*} [Semiring R]

/-- The `(2 * m - 1) × (2 * m - 1)` **Jury inner matrix** of a polynomial `p : R[X]` at formal
degree `m`. Its upper `m - 1` rows shift `(p.coeff m, p.coeff (m - 1), ..., p.coeff 0)` and its
lower `m` rows shift `(m * p.coeff m, (m - 1) * p.coeff (m - 1), ..., p.coeff 1)` leftward. -/
@[expose]
def juryInnerMatrix (p : R[X]) (m : ℕ) : Matrix (Fin (2 * m - 1)) (Fin (2 * m - 1)) R :=
  Matrix.of fun r c ↦
    if r.val < m - 1 then
      if r.val ≤ c.val ∧ c.val - r.val ≤ m then p.coeff (m - (c.val - r.val)) else 0
    else
      let s := r.val - (m - 1)
      if m - 1 - s ≤ c.val ∧ c.val - (m - 1 - s) < m then
        ((m - (c.val - (m - 1 - s)) : ℕ) : R) * p.coeff (m - (c.val - (m - 1 - s)))
      else 0

/-- Entry evaluation formula for `PaperLib.Polynomial.juryInnerMatrix`. -/
@[grind =]
theorem juryInnerMatrix_apply (p : R[X]) (m : ℕ) (r c : Fin (2 * m - 1)) :
    juryInnerMatrix p m r c =
      if r.val < m - 1 then
        if r.val ≤ c.val ∧ c.val - r.val ≤ m then p.coeff (m - (c.val - r.val)) else 0
      else
        let s := r.val - (m - 1)
        if m - 1 - s ≤ c.val ∧ c.val - (m - 1 - s) < m then
          ((m - (c.val - (m - 1 - s)) : ℕ) : R) * p.coeff (m - (c.val - (m - 1 - s)))
        else 0 := rfl

/-- Entry formula on the upper `m - 1` rows of `PaperLib.Polynomial.juryInnerMatrix`. -/
theorem juryInnerMatrix_apply_of_lt (p : R[X]) {m : ℕ} {r c : Fin (2 * m - 1)}
    (hr : r.val < m - 1) :
    juryInnerMatrix p m r c =
      if r.val ≤ c.val ∧ c.val - r.val ≤ m then p.coeff (m - (c.val - r.val)) else 0 := by
  rw [juryInnerMatrix_apply, ite_eq_left hr]

/-- Entry formula on the lower `m` rows of `PaperLib.Polynomial.juryInnerMatrix`. -/
theorem juryInnerMatrix_apply_of_ge (p : R[X]) {m : ℕ} {r c : Fin (2 * m - 1)}
    (hr : m - 1 ≤ r.val) :
    juryInnerMatrix p m r c =
      let s := r.val - (m - 1)
      if m - 1 - s ≤ c.val ∧ c.val - (m - 1 - s) < m then
        ((m - (c.val - (m - 1 - s)) : ℕ) : R) * p.coeff (m - (c.val - (m - 1 - s)))
      else 0 := by
  rw [juryInnerMatrix_apply, ite_eq_right hr.not_gt]

/-- Mapping coefficients along a semiring homomorphism commutes with
`PaperLib.Polynomial.juryInnerMatrix`. -/
theorem juryInnerMatrix_map {S : Type*} [Semiring S] (φ : R →+* S) (p : R[X]) (m : ℕ) :
    juryInnerMatrix (p.map φ) m = (juryInnerMatrix p m).map φ := by
  ext r c
  simp only [Matrix.map_apply, juryInnerMatrix_apply]
  split_ifs <;> simp only [coeff_map, map_mul, map_natCast, map_zero]

/-- The centered `(2 * k + 1) × (2 * k + 1)` inner submatrix of
`PaperLib.Polynomial.juryInnerMatrix p m` for `k < m`, obtained by taking rows and columns
`m - 1 - k` through `m - 1 + k`. -/
@[expose]
def juryInnerSubmatrix (p : R[X]) (m k : ℕ) (hk : k < m) :
    Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) R :=
  (juryInnerMatrix p m).submatrix
    (fun i ↦ ⟨m - 1 - k + i.val, by omega⟩) (fun j ↦ ⟨m - 1 - k + j.val, by omega⟩)

/-- Entry evaluation formula for `PaperLib.Polynomial.juryInnerSubmatrix`. -/
@[grind =]
theorem juryInnerSubmatrix_apply (p : R[X]) (m k : ℕ) (hk : k < m) (i j : Fin (2 * k + 1)) :
    juryInnerSubmatrix p m k hk i j =
      juryInnerMatrix p m ⟨m - 1 - k + i.val, by omega⟩ ⟨m - 1 - k + j.val, by omega⟩ := rfl

/-- Mapping coefficients along a semiring homomorphism commutes with
`PaperLib.Polynomial.juryInnerSubmatrix`. -/
theorem juryInnerSubmatrix_map {S : Type*} [Semiring S] (φ : R →+* S) (p : R[X])
    (m k : ℕ) (hk : k < m) :
    juryInnerSubmatrix (p.map φ) m k hk = (juryInnerSubmatrix p m k hk).map φ := by
  ext i j
  simp only [Matrix.map_apply, juryInnerSubmatrix_apply, juryInnerMatrix_map]

end Semiring

section CommRing

variable {R : Type*} [CommRing R]

/-- The `k`-th **Jury inner determinant** `Δ_{2k+1}` of `p : R[X]` at formal degree `m`
(for `k < m`), totalized to `0` when `m ≤ k`. -/
@[expose]
def juryInnerDet (p : R[X]) (m k : ℕ) : R :=
  if hk : k < m then (juryInnerSubmatrix p m k hk).det else 0

/-- Evaluation of `PaperLib.Polynomial.juryInnerDet` when `k < m`. -/
theorem juryInnerDet_of_lt (p : R[X]) {m k : ℕ} (hk : k < m) :
    juryInnerDet p m k = (juryInnerSubmatrix p m k hk).det := dite_eq_left hk

/-- Vanishing of `PaperLib.Polynomial.juryInnerDet` outside `k < m`. -/
theorem juryInnerDet_of_not_lt (p : R[X]) {m k : ℕ} (hk : ¬ k < m) :
    juryInnerDet p m k = 0 := dite_eq_right hk

/-- For `0 < m`, the `0`-th Jury inner determinant equals `m * p.coeff m`. -/
theorem juryInnerDet_zero (p : R[X]) {m : ℕ} (hm : 0 < m) :
    juryInnerDet p m 0 = (m : R) * p.coeff m := by
  rw [juryInnerDet_of_lt p hm, Matrix.det_fin_one, juryInnerSubmatrix_apply,
    juryInnerMatrix_apply_of_ge p (by simp)]
  simp [hm]

/-- For `0 < m`, the top Jury inner determinant `juryInnerDet p m (m - 1)` equals the determinant
of the full Jury inner matrix `juryInnerMatrix p m`. -/
theorem juryInnerDet_pred_self (p : R[X]) {m : ℕ} (hm : 0 < m) :
    juryInnerDet p m (m - 1) = (juryInnerMatrix p m).det := by
  have hlt : m - 1 < m := Nat.sub_lt hm Nat.one_pos
  rw [juryInnerDet_of_lt p hlt]
  let e : Fin (2 * (m - 1) + 1) ≃ Fin (2 * m - 1) := finCongr (by omega)
  rw [← Matrix.det_submatrix_equiv_self e (juryInnerMatrix p m)]
  congr 1
  ext i j
  rw [Matrix.submatrix_apply, juryInnerSubmatrix_apply]
  congr 1 <;> ext <;> simp [e]

/-- Mapping coefficients along a ring homomorphism commutes with
`PaperLib.Polynomial.juryInnerDet`. -/
theorem juryInnerDet_map {S : Type*} [CommRing S] (φ : R →+* S) (p : R[X]) (m k : ℕ) :
    juryInnerDet (p.map φ) m k = φ (juryInnerDet p m k) := by
  by_cases hk : k < m
  · rw [juryInnerDet_of_lt _ hk, juryInnerDet_of_lt _ hk, juryInnerSubmatrix_map,
      ← RingHom.mapMatrix_apply, RingHom.map_det]
  · rw [juryInnerDet_of_not_lt _ hk, juryInnerDet_of_not_lt _ hk, map_zero]

end CommRing

end JuryDefinitions

/-! ### 3. Toeplitz–Hermite determinant bridge -/

section ToeplitzHermite

section Field

variable {K : Type*} [Field K]

private noncomputable def juryBeta (b : K[X]) (m j : ℕ) : K :=
  if j ≤ m then b.coeff (m - j) else 0

private lemma juryBeta_zero {b : K[X]} {m : ℕ} (hmon : b.Monic) (hdeg : b.natDegree = m) :
    juryBeta b m 0 = 1 := by
  simp only [juryBeta, Nat.zero_le, ↓reduceIte, Nat.sub_zero, ← hdeg]; exact hmon.leadingCoeff

private noncomputable def juryInvSeq (b : K[X]) (m : ℕ) : ℕ → K
  | 0 => 1
  | n + 1 => -∑ j ∈ (Finset.Icc 1 (n + 1)).attach, juryBeta b m j.1 * juryInvSeq b m (n + 1 - j.1)
termination_by n => n
decreasing_by have := Finset.mem_Icc.mp j.2; omega

private lemma juryInvSeq_zero (b : K[X]) (m : ℕ) : juryInvSeq b m 0 = 1 := by rw [juryInvSeq]

private lemma juryInvSeq_succ (b : K[X]) (m n : ℕ) :
    juryInvSeq b m (n + 1) =
      -∑ j ∈ Finset.Icc 1 (n + 1), juryBeta b m j * juryInvSeq b m (n + 1 - j) := by
  rw [juryInvSeq]; congr 1
  exact Finset.sum_attach (Finset.Icc 1 (n + 1)) fun j ↦ juryBeta b m j * juryInvSeq b m (n + 1 - j)

private lemma sum_range_eq_sum_Icc {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ j ∈ Finset.range n, f (j + 1) = ∑ j ∈ Finset.Icc 1 n, f j := by
  rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [add_comm]

private lemma sum_filter_range_sub {M : Type*} [AddCommMonoid M] {N a b : ℕ}
    (ha : a ≤ b) (hb : b < N) (f : ℕ → M) :
    (∑ c : Fin N, if a ≤ c.val ∧ c.val ≤ b then f (c.val - a) else 0) =
      ∑ j ∈ Finset.range (b - a + 1), f j := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun c _ ↦ c.val - a) ?_ ?_ ?_ ?_
  · intro c hc; rw [Finset.mem_filter] at hc; rw [Finset.mem_range]; omega
  · intro c₁ hc₁ c₂ hc₂ h; rw [Finset.mem_filter] at hc₁ hc₂; ext; omega
  · intro j hj; rw [Finset.mem_range] at hj
    exact ⟨⟨a + j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
      by dsimp only; omega⟩
  · intro _ _; rfl

private lemma sum_juryBeta_mul_juryInvSeq {b : K[X]} {m : ℕ} (hmon : b.Monic)
    (hdeg : b.natDegree = m) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), juryBeta b m j * juryInvSeq b m (n - j) =
      if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [juryBeta_zero hmon hdeg, juryInvSeq_zero]
  | succ k =>
    rw [ite_eq_right (Nat.succ_ne_zero k), Finset.sum_range_succ', Nat.sub_zero,
      juryBeta_zero hmon hdeg, one_mul, juryInvSeq_succ,
      sum_range_eq_sum_Icc (k + 1) fun j ↦ juryBeta b m j * juryInvSeq b m (k + 1 - j),
      add_neg_cancel]

private lemma sum_juryBeta_conv_unique {b : K[X]} {m : ℕ} (hmon : b.Monic)
    (hdeg : b.natDegree = m) {X Y : ℕ → K}
    (hXY : ∀ N, ∑ r ∈ Finset.range (N + 1), juryBeta b m r * X (N - r) =
      ∑ r ∈ Finset.range (N + 1), juryBeta b m r * Y (N - r)) (n : ℕ) :
    X n = Y n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hN := hXY n
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Nat.sub_zero, juryBeta_zero hmon hdeg,
      one_mul, one_mul] at hN
    have htail : (∑ r ∈ Finset.range n, juryBeta b m (r + 1) * X (n - (r + 1))) =
        ∑ r ∈ Finset.range n, juryBeta b m (r + 1) * Y (n - (r + 1)) :=
      Finset.sum_congr rfl fun r hr ↦ by
        rw [ih (n - (r + 1)) (by rw [Finset.mem_range] at hr; omega)]
    rw [htail] at hN; exact add_left_cancel hN

private lemma sum_juryBeta_mul_weighted_conv {b : K[X]} {m : ℕ} (hmon : b.Monic)
    (hdeg : b.natDegree = m) (N : ℕ) :
    ∑ r ∈ Finset.range (N + 1),
        juryBeta b m r * (∑ j ∈ Finset.range (N - r + 1),
          (if j ≤ m then ((m - j : ℕ) : K) else 0) * juryBeta b m j *
            juryInvSeq b m (N - r - j)) =
      (if N ≤ m then ((m - N : ℕ) : K) else 0) * juryBeta b m N := by
  let w : ℕ → K := fun j ↦ if j ≤ m then ((m - j : ℕ) : K) else 0
  have h1 :
      (∑ r ∈ Finset.range (N + 1), juryBeta b m r *
          ∑ j ∈ Finset.range (N - r + 1), w j * juryBeta b m j * juryInvSeq b m (N - r - j)) =
        ∑ r ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
          if j ≤ N - r then w j * juryBeta b m j * (juryBeta b m r * juryInvSeq b m (N - j - r))
          else 0 := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr; rw [Finset.mul_sum, ← Finset.sum_filter]
    have hflt : (Finset.range (N + 1)).filter (fun j ↦ j ≤ N - r) = Finset.range (N - r + 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hflt]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj; rw [show N - r - j = N - j - r by omega]; ring
  rw [h1, Finset.sum_comm]
  have h2 :
      (∑ j ∈ Finset.range (N + 1), ∑ r ∈ Finset.range (N + 1),
          if j ≤ N - r then w j * juryBeta b m j * (juryBeta b m r * juryInvSeq b m (N - j - r))
          else 0) =
        ∑ j ∈ Finset.range (N + 1), w j * juryBeta b m j *
          ∑ r ∈ Finset.range (N - j + 1), juryBeta b m r * juryInvSeq b m (N - j - r) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj; rw [Finset.mul_sum, ← Finset.sum_filter]
    have hflt : (Finset.range (N + 1)).filter (fun r ↦ j ≤ N - r) = Finset.range (N - j + 1) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hflt]
  rw [h2]
  simp_rw [sum_juryBeta_mul_juryInvSeq hmon hdeg]
  rw [Finset.sum_eq_single N]
  · simp [w]
  · intro j hj _; rw [Finset.mem_range] at hj; simp [show N - j ≠ 0 by omega]
  · simp

private lemma sum_juryBeta_mul_newtonPowerSum {b : K[X]} {m : ℕ} (hmon : b.Monic)
    (hdeg : b.natDegree = m) (N : ℕ) :
    ∑ r ∈ Finset.range (N + 1), juryBeta b m r * b.newtonPowerSum m (N - r) =
      (if N ≤ m then ((m - N : ℕ) : K) else 0) * juryBeta b m N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN0
  · simp [juryBeta_zero hmon hdeg]
  · rcases le_or_gt N m with hNm | hmN
    · rw [ite_eq_left hNm, Finset.sum_range_succ', Nat.sub_zero, juryBeta_zero hmon hdeg, one_mul,
        newtonPowerSum_of_le b m hN0 hNm,
        sum_range_eq_sum_Icc N fun r ↦ juryBeta b m r * b.newtonPowerSum m (N - r),
        ← Finset.insert_right_Ico hN0, Finset.sum_insert Finset.right_notMem_Ico, add_comm]
      have htail : (∑ r ∈ Finset.Ico 1 N, juryBeta b m r * b.newtonPowerSum m (N - r)) =
          ∑ r ∈ Finset.Ico 1 N, b.coeff (m - r) * b.newtonPowerSum m (N - r) :=
        Finset.sum_congr rfl fun r hr ↦ by
          rw [Finset.mem_Ico] at hr; simp [juryBeta, show r ≤ m by omega]
      rw [htail, Nat.sub_self, newtonPowerSum_zero]
      simp only [juryBeta, hNm, ↓reduceIte, Nat.cast_sub hNm]; ring
    · rw [ite_eq_right (not_le_of_gt hmN), zero_mul, Finset.sum_range_succ', Nat.sub_zero,
        juryBeta_zero hmon hdeg, one_mul, newtonPowerSum_of_gt b m hmN,
        sum_range_eq_sum_Icc N fun r ↦ juryBeta b m r * b.newtonPowerSum m (N - r)]
      have hsub : (∑ r ∈ Finset.Icc 1 m, b.coeff (m - r) * b.newtonPowerSum m (N - r)) =
          ∑ r ∈ Finset.Icc 1 N, juryBeta b m r * b.newtonPowerSum m (N - r) := by
        have h1 : (∑ r ∈ Finset.Icc 1 m, juryBeta b m r * b.newtonPowerSum m (N - r)) =
            ∑ r ∈ Finset.Icc 1 N, juryBeta b m r * b.newtonPowerSum m (N - r) := by
          refine Finset.sum_subset (fun r hr ↦ ?_) fun r hr hnot ↦ ?_
          · rw [Finset.mem_Icc] at hr ⊢; omega
          · rw [Finset.mem_Icc] at hr; rw [Finset.mem_Icc, not_and] at hnot
            simp [juryBeta, not_le_of_gt (Nat.lt_of_not_ge (hnot hr.1))]
        rw [← h1]
        exact Finset.sum_congr rfl fun r hr ↦ by rw [Finset.mem_Icc] at hr; simp [juryBeta, hr.2]
      rw [← hsub, add_neg_cancel]

private lemma sum_weighted_juryBeta_mul_juryInvSeq {b : K[X]} {m : ℕ} (hmon : b.Monic)
    (hdeg : b.natDegree = m) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        (if j ≤ m then ((m - j : ℕ) : K) else 0) * juryBeta b m j * juryInvSeq b m (n - j) =
      b.newtonPowerSum m n :=
  sum_juryBeta_conv_unique hmon hdeg
    (X := fun k ↦ ∑ j ∈ Finset.range (k + 1),
      (if j ≤ m then ((m - j : ℕ) : K) else 0) * juryBeta b m j * juryInvSeq b m (k - j))
    (Y := b.newtonPowerSum m)
    (fun N ↦ (sum_juryBeta_mul_weighted_conv hmon hdeg N).trans
      (sum_juryBeta_mul_newtonPowerSum hmon hdeg N).symm) n

private noncomputable def juryUpperMatrix (b : K[X]) (m d : ℕ) : Matrix (Fin d) (Fin d) K :=
  Matrix.of fun r c ↦ if r ≤ c then juryInvSeq b m (c.val - r.val) else 0

private lemma juryUpperMatrix_det {b : K[X]} {m d : ℕ} : (juryUpperMatrix b m d).det = 1 := by
  have htri : (juryUpperMatrix b m d).IsUpperTriangular := fun i j hij ↦ by
    rw [juryUpperMatrix, Matrix.of_apply, ite_eq_right (show ¬ i ≤ j from hij.not_ge)]
  rw [Matrix.det_of_isUpperTriangular htri]
  exact Finset.prod_eq_one fun i _ ↦ by simp [juryUpperMatrix, juryInvSeq_zero]

private lemma juryInnerSubmatrix_mul_top_row {p : K[X]} {m k : ℕ} (hm : 0 < m)
    (hdeg : p.natDegree = m) (hk : k < m) {i d : Fin (2 * k + 1)} (hi : i.val < k) :
    (juryInnerSubmatrix p m k hk * juryUpperMatrix (p * C (p.coeff m)⁻¹) m (2 * k + 1)) i d =
      if i = d then p.coeff m else 0 := by
  let b := p * C (p.coeff m)⁻¹
  obtain ⟨_, hlc, hb_monic, hb_deg⟩ := monic_norm_props hm hdeg
  rw [Matrix.mul_apply]
  have hterm (c : Fin (2 * k + 1)) :
      juryInnerSubmatrix p m k hk i c * juryUpperMatrix b m (2 * k + 1) c d =
        if i.val ≤ c.val ∧ c.val ≤ d.val then
          p.coeff m * (juryBeta b m (c.val - i.val) * juryInvSeq b m (d.val - c.val))
        else 0 := by
    rw [juryInnerSubmatrix_apply,
      juryInnerMatrix_apply_of_lt p (by omega : m - 1 - k + i.val < m - 1)]
    by_cases hle : i.val ≤ c.val ∧ c.val ≤ d.val
    · rw [ite_eq_left hle]
      have hc : (c : Fin (2 * k + 1)) ≤ d := Fin.le_def.mpr hle.2
      simp only [juryUpperMatrix, Matrix.of_apply, ite_eq_left hc]
      have hrow : m - 1 - k + i.val ≤ m - 1 - k + c.val := by omega
      rw [show (m - 1 - k + c.val) - (m - 1 - k + i.val) = c.val - i.val by omega]
      by_cases hcm : c.val - i.val ≤ m
      · rw [ite_eq_left ⟨hrow, hcm⟩]
        have hcoeff : p.coeff (m - (c.val - i.val)) = p.coeff m * juryBeta b m (c.val - i.val) := by
          simp only [juryBeta, ite_eq_left hcm, b, coeff_mul_C]
          rw [mul_left_comm, mul_inv_cancel₀ hlc, mul_one]
        rw [hcoeff, mul_assoc]
      · rw [ite_eq_right (not_and.mpr fun _ ↦ hcm), zero_mul, juryBeta, ite_eq_right hcm,
          zero_mul, mul_zero]
    · rw [ite_eq_right hle]
      by_cases hic : i.val ≤ c.val
      · have hdc : ¬ c ≤ d := fun h ↦ hle ⟨hic, Fin.le_def.mp h⟩
        rw [juryUpperMatrix, Matrix.of_apply, ite_eq_right hdc, mul_zero]
      · have hrow : ¬ m - 1 - k + i.val ≤ m - 1 - k + c.val := by omega
        rw [ite_eq_right (not_and.mpr fun h ↦ absurd h hrow), zero_mul]
  rw [Finset.sum_congr rfl fun c _ ↦ hterm c]
  by_cases hid : i.val ≤ d.val
  · have hsum := sum_filter_range_sub hid d.isLt
      fun j ↦ p.coeff m * (juryBeta b m j * juryInvSeq b m (d.val - i.val - j))
    have hcongr :
        (∑ c : Fin (2 * k + 1), if i.val ≤ c.val ∧ c.val ≤ d.val then
            p.coeff m * (juryBeta b m (c.val - i.val) * juryInvSeq b m (d.val - c.val)) else 0) =
          ∑ c : Fin (2 * k + 1), if i.val ≤ c.val ∧ c.val ≤ d.val then
            p.coeff m * (juryBeta b m (c.val - i.val) *
              juryInvSeq b m (d.val - i.val - (c.val - i.val))) else 0 :=
      Finset.sum_congr rfl fun c _ ↦ by
        by_cases h : i.val ≤ c.val ∧ c.val ≤ d.val
        · rw [ite_eq_left h, ite_eq_left h, show d.val - i.val - (c.val - i.val) = d.val - c.val by
            omega]
        · rw [ite_eq_right h, ite_eq_right h]
    rw [hcongr, hsum, ← Finset.mul_sum, sum_juryBeta_mul_juryInvSeq hb_monic hb_deg]
    by_cases heq : i = d
    · subst heq; simp
    · simp [heq, show d.val - i.val ≠ 0 from fun h0 ↦ heq (Fin.ext (by omega))]
  · have hzero : ∀ c : Fin (2 * k + 1), ¬ (i.val ≤ c.val ∧ c.val ≤ d.val) := fun c h ↦
      hid (h.1.trans h.2)
    simp only [hzero, ↓reduceIte, Finset.sum_const_zero, show i ≠ d from fun h ↦ hid (by simp [h])]

private lemma juryInnerSubmatrix_mul_bot_block {p : K[X]} {m k : ℕ} (hm : 0 < m)
    (hdeg : p.natDegree = m) (hk : k < m) (t v : Fin (k + 1)) :
    (juryInnerSubmatrix p m k hk * juryUpperMatrix (p * C (p.coeff m)⁻¹) m (2 * k + 1))
        ⟨k + t.val, by omega⟩ ⟨k + v.val, by omega⟩ =
      p.coeff m * hermiteMatrix p 1 ⟨t.val, by omega⟩ ⟨v.val, by omega⟩ := by
  let b := p * C (p.coeff m)⁻¹
  obtain ⟨_, hlc, hb_monic, hb_deg⟩ := monic_norm_props hm hdeg
  rw [Matrix.mul_apply]
  have hterm (c : Fin (2 * k + 1)) :
      juryInnerSubmatrix p m k hk ⟨k + t.val, by omega⟩ c *
          juryUpperMatrix b m (2 * k + 1) c ⟨k + v.val, by omega⟩ =
        if k - t.val ≤ c.val ∧ c.val ≤ k + v.val then
          p.coeff m * ((if c.val - (k - t.val) ≤ m then
              ((m - (c.val - (k - t.val)) : ℕ) : K) else 0) *
            juryBeta b m (c.val - (k - t.val)) * juryInvSeq b m (k + v.val - c.val))
        else 0 := by
    rw [juryInnerSubmatrix_apply, juryInnerMatrix_apply_of_ge p (by simp only; omega)]
    dsimp only; rw [show m - 1 - k + (k + t.val) - (m - 1) = t.val by omega]
    by_cases hle : k - t.val ≤ c.val ∧ c.val ≤ k + v.val
    · rw [ite_eq_left hle]
      have hcd : c ≤ (⟨k + v.val, by omega⟩ : Fin (2 * k + 1)) := Fin.le_def.mpr hle.2
      simp only [juryUpperMatrix, Matrix.of_apply, ite_eq_left hcd]
      have hsc : m - 1 - t.val ≤ m - 1 - k + c.val := by omega
      rw [show (m - 1 - k + c.val) - (m - 1 - t.val) = c.val - (k - t.val) by omega]
      by_cases hcm : c.val - (k - t.val) < m
      · have hcm_le : c.val - (k - t.val) ≤ m := hcm.le
        rw [ite_eq_left ⟨hsc, hcm⟩]; simp only [juryBeta, b, coeff_mul_C, ite_eq_left hcm_le]
        rw [show p.coeff (m - (c.val - (k - t.val))) * (p.coeff m)⁻¹ =
            (p.coeff m)⁻¹ * p.coeff (m - (c.val - (k - t.val))) from mul_comm _ _]
        have hmul :
            ((m - (c.val - (k - t.val)) : ℕ) : K) * p.coeff (m - (c.val - (k - t.val))) =
              p.coeff m * (((m - (c.val - (k - t.val)) : ℕ) : K) *
                ((p.coeff m)⁻¹ * p.coeff (m - (c.val - (k - t.val))))) := by
          rw [mul_left_comm (p.coeff m) _ _, ← mul_assoc (p.coeff m), mul_inv_cancel₀ hlc, one_mul]
        rw [hmul, mul_assoc, mul_assoc]
      · rw [ite_eq_right (not_and.mpr fun _ ↦ hcm), zero_mul]
        rcases eq_or_lt_of_le (not_lt.mp hcm) with h_eq | h_gt
        · simp [h_eq]
        · simp [juryBeta, not_le_of_gt h_gt]
    · rw [ite_eq_right hle]
      by_cases hkc : k - t.val ≤ c.val
      · have hcd : ¬ c ≤ (⟨k + v.val, by omega⟩ : Fin (2 * k + 1)) := fun h ↦
          hle ⟨hkc, Fin.le_def.mp h⟩
        rw [juryUpperMatrix, Matrix.of_apply, ite_eq_right hcd, mul_zero]
      · have hsc : ¬ m - 1 - t.val ≤ m - 1 - k + c.val := by omega
        rw [ite_eq_right (not_and.mpr fun h ↦ absurd h hsc), zero_mul]
  rw [Finset.sum_congr rfl fun c _ ↦ hterm c]
  have hsum := sum_filter_range_sub (N := 2 * k + 1) (by omega : k - t.val ≤ k + v.val)
    (by omega : k + v.val < 2 * k + 1) fun j ↦
      p.coeff m * ((if j ≤ m then ((m - j : ℕ) : K) else 0) * juryBeta b m j *
        juryInvSeq b m (t.val + v.val - j))
  have hcongr :
      (∑ c : Fin (2 * k + 1), if k - t.val ≤ c.val ∧ c.val ≤ k + v.val then
          p.coeff m * ((if c.val - (k - t.val) ≤ m then
              ((m - (c.val - (k - t.val)) : ℕ) : K) else 0) *
            juryBeta b m (c.val - (k - t.val)) * juryInvSeq b m (k + v.val - c.val)) else 0) =
        ∑ c : Fin (2 * k + 1), if k - t.val ≤ c.val ∧ c.val ≤ k + v.val then
          p.coeff m * ((if c.val - (k - t.val) ≤ m then
              ((m - (c.val - (k - t.val)) : ℕ) : K) else 0) *
            juryBeta b m (c.val - (k - t.val)) *
            juryInvSeq b m (t.val + v.val - (c.val - (k - t.val)))) else 0 :=
    Finset.sum_congr rfl fun c _ ↦ by
      by_cases h : k - t.val ≤ c.val ∧ c.val ≤ k + v.val
      · rw [ite_eq_left h, ite_eq_left h,
          show t.val + v.val - (c.val - (k - t.val)) = k + v.val - c.val by omega]
      · rw [ite_eq_right h, ite_eq_right h]
  rw [hcongr, hsum, show (k + v.val) - (k - t.val) = t.val + v.val by omega, ← Finset.mul_sum,
    sum_weighted_juryBeta_mul_juryInvSeq hb_monic hb_deg,
    ← hermiteMatrix_one_apply_eq_newtonPowerSum hm hdeg ⟨t.val, by omega⟩ ⟨v.val, by omega⟩]

/-- **Toeplitz–Hermite determinant bridge**: for `p : K[X]` of positive degree `m = p.natDegree`
and `k < m`, the `k`-th Jury inner determinant equals `p.coeff m ^ (2 * k + 1)` times the
`(k + 1) × (k + 1)` leading principal minor of `PaperLib.Polynomial.hermiteMatrix p 1`. -/
theorem juryInnerDet_eq_coeff_pow_mul_leadingPrincipalMinor {p : K[X]} {m k : ℕ}
    (hm : 0 < m) (hdeg : p.natDegree = m) (hk : k < m) :
    juryInnerDet p m k =
      p.coeff m ^ (2 * k + 1) *
        (hermiteMatrix p 1).leadingPrincipalMinor (by omega : k + 1 ≤ p.natDegree) := by
  let b := p * C (p.coeff m)⁻¹
  let Q := juryUpperMatrix b m (2 * k + 1)
  let e : Fin k ⊕ Fin (k + 1) ≃ Fin (2 * k + 1) :=
    finSumFinEquiv.trans (finCongr (by omega : k + (k + 1) = 2 * k + 1))
  let M : Matrix (Fin k ⊕ Fin (k + 1)) (Fin k ⊕ Fin (k + 1)) K :=
    (juryInnerSubmatrix p m k hk * Q).submatrix e e
  -- Step 1: Identify the block lower-triangular structure of `(juryInnerSubmatrix p m k hk) * Q`.
  have hM : M = Matrix.fromBlocks (p.coeff m • (1 : Matrix (Fin k) (Fin k) K)) 0 M.toBlocks₂₁
      (p.coeff m • (hermiteMatrix p 1).leadingPrincipalSubmatrix
        (by omega : k + 1 ≤ p.natDegree)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp only [M, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      have hi_lt : (e (Sum.inl i)).val < k := by simp [e]
      have htop := juryInnerSubmatrix_mul_top_row hm hdeg hk (d := e (Sum.inl j)) hi_lt
      simpa only [Q, b, e.apply_eq_iff_eq, Sum.inl.injEq] using htop
    · simp only [M, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      have hi_lt : (e (Sum.inl i)).val < k := by simp [e]
      have htop := juryInnerSubmatrix_mul_top_row hm hdeg hk (d := e (Sum.inr j)) hi_lt
      have hne : e (Sum.inl i) ≠ e (Sum.inr j) := by simp
      simpa only [Q, b, hne, ↓reduceIte] using htop
    · rfl
    · simp only [M, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply,
        smul_eq_mul, Matrix.leadingPrincipalSubmatrix_apply]
      have he1 : e (Sum.inr i) = ⟨k + i.val, by omega⟩ := Fin.ext rfl
      have he2 : e (Sum.inr j) = ⟨k + j.val, by omega⟩ := Fin.ext rfl
      rw [he1, he2]; exact juryInnerSubmatrix_mul_bot_block hm hdeg hk i j
  -- Step 2: Take determinants using `det Q = 1` and the block lower-triangular determinant law.
  rw [juryInnerDet_of_lt p hk, ← mul_one (juryInnerSubmatrix p m k hk).det,
    ← juryUpperMatrix_det (b := b) (m := m) (d := 2 * k + 1), ← Matrix.det_mul,
    ← Matrix.det_submatrix_equiv_self e (juryInnerSubmatrix p m k hk * Q)]
  change M.det = _
  rw [hM, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Fintype.card_fin, Matrix.det_one,
    mul_one, Matrix.det_smul, Fintype.card_fin, ← Matrix.leadingPrincipalMinor_def,
    ← mul_assoc, ← pow_add, show k + (k + 1) = 2 * k + 1 by omega]

end Field

end ToeplitzHermite

end PaperLib.Polynomial

/-! ### 4. Jacobi signature formula from symmetric `LDLᵀ` factorization -/

namespace PaperLib.Matrix

open _root_.Matrix

section JacobiSignature

open OrderDual

private lemma blockTriangular_both_eq_diagonal {m R : Type*} [LinearOrder m]
    [Zero R] {D : Matrix m m R} (hU : D.BlockTriangular id) (hL : D.BlockTriangular (toDual ∘ id)) :
    D = diagonal fun i ↦ D i i := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [diagonal_apply_ne _ hij.ne]; exact hL (toDual_lt_toDual.mpr hij)
  · rw [diagonal_apply_eq]
  · rw [diagonal_apply_ne _ hij.ne']; exact hU hij

private lemma det_toSquareBlockProp_lt_eq_leadingPrincipalMinor {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin m) R) (i : Fin m) :
    (A.toSquareBlockProp fun j ↦ j < i).det = A.leadingPrincipalMinor i.isLt.le := by
  let e : Fin i.val ≃ {j : Fin m // j < i} :=
    ⟨fun j ↦ ⟨Fin.castLE i.isLt.le j, Fin.lt_def.mpr j.isLt⟩,
      fun j ↦ ⟨j.1.val, Fin.lt_def.mp j.2⟩, fun _ ↦ by ext; rfl, fun _ ↦ by ext; rfl⟩
  rw [← det_submatrix_equiv_self e (A.toSquareBlockProp fun j ↦ j < i), leadingPrincipalMinor_def]
  congr 1

private lemma det_toSquareBlockProp_le_eq_leadingPrincipalMinor {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin m) R) (i : Fin m) :
    (A.toSquareBlockProp fun j ↦ j ≤ i).det =
      A.leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt) := by
  let e : Fin (i.val + 1) ≃ {j : Fin m // j ≤ i} :=
    ⟨fun j ↦ ⟨Fin.castLE (Nat.succ_le_of_lt i.isLt) j,
        Fin.le_def.mpr (Nat.lt_succ_iff.mp j.isLt)⟩,
      fun j ↦ ⟨j.1.val, Nat.lt_succ_of_le (Fin.le_def.mp j.2)⟩,
      fun _ ↦ by ext; rfl, fun _ ↦ by ext; rfl⟩
  rw [← det_submatrix_equiv_self e (A.toSquareBlockProp fun j ↦ j ≤ i), leadingPrincipalMinor_def]
  congr 1

/-- **Jacobi signature formula**: for a symmetric matrix `H : Matrix (Fin m) (Fin m) K` over a
strictly ordered field whose leading principal minors `Δ₁, ..., Δ_m` are all nonzero, the
signature of `H` equals `∑ k, SignType.sign (Δ_{k+1} / Δ_k)` (with `Δ_0 = 1`). -/
theorem signature_eq_sum_sign_leadingPrincipalMinor {m : ℕ} {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {H : Matrix (Fin m) (Fin m) K} (hH : H.IsSymm)
    (hne : ∀ k : Fin m, H.leadingPrincipalMinor (Nat.succ_le_of_lt k.isLt) ≠ 0) :
    H.signature =
      ∑ k : Fin m, (SignType.sign (H.leadingPrincipalMinor (Nat.succ_le_of_lt k.isLt) /
        (if 0 < k.val then H.leadingPrincipalMinor k.isLt.le else 1)) : ℤ) := by
  -- Step 1: Verify unitness of strict-prefix minors and extract a block `L D U` factorization.
  have hlt_unit : ∀ i : Fin m, IsUnit (H.toSquareBlockProp fun j ↦ (id j : Fin m) < id i).det := by
    intro i; change IsUnit (H.toSquareBlockProp fun j ↦ j < i).det
    rw [det_toSquareBlockProp_lt_eq_leadingPrincipalMinor]
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · have h0 : H.leadingPrincipalMinor i.isLt.le = 1 := by
        simp [hi0]
      rw [h0]; exact isUnit_one
    · rw [show H.leadingPrincipalMinor i.isLt.le =
          H.leadingPrincipalMinor (Nat.succ_le_of_lt (by omega : i.val - 1 < m)) by congr 1; omega,
        isUnit_iff_ne_zero]
      exact hne ⟨i.val - 1, by omega⟩
  obtain ⟨L, D, U, hL, hD, hD', hU, hH_eq⟩ := exists_blockLDU H hlt_unit
  have hD_diag : D = diagonal fun k ↦ D k k := blockTriangular_both_eq_diagonal hD hD'
  -- Step 2: Express leading principal minors as products of diagonal entries of `D`.
  have hminor_eq (k : Fin m) :
      H.leadingPrincipalMinor (Nat.succ_le_of_lt k.isLt) =
        ∏ j : Fin (k.val + 1), D (Fin.castLE (Nat.succ_le_of_lt k.isLt) j)
          (Fin.castLE (Nat.succ_le_of_lt k.isLt) j) := by
    rw [← det_toSquareBlockProp_le_eq_leadingPrincipalMinor, hH_eq,
      det_toSquareBlockProp_blockLDU hL hU (b := id) (p := fun j ↦ j ≤ k)
        (fun _ _ h₁ h₂ ↦ h₁.trans h₂),
      det_toSquareBlockProp_le_eq_leadingPrincipalMinor]
    conv_lhs => rw [hD_diag]
    exact leadingPrincipalMinor_diagonal (fun j ↦ D j j) (Nat.succ_le_of_lt k.isLt)
  have hD_ne (k : Fin m) : D k k ≠ 0 := by
    have hprod := hminor_eq k ▸ hne k; rw [Fin.prod_univ_castSucc] at hprod
    exact right_ne_zero_of_mul hprod
  have hDdet : IsUnit D.det := by
    rw [hD_diag, det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ hD_ne k
  -- Step 3: Deduce `U = Lᵀ` from symmetry and uniqueness of `L D U` decomposition.
  have hU_eq : U = Lᵀ := by
    have hsymm_eq : L * D * U = Uᵀ * D * Lᵀ := by
      calc L * D * U = H := hH_eq.symm
        _ = Hᵀ := hH.symm
        _ = (L * D * U)ᵀ := by rw [hH_eq]
        _ = Uᵀ * Dᵀ * Lᵀ := by rw [transpose_mul, transpose_mul, Matrix.mul_assoc]
        _ = Uᵀ * D * Lᵀ := by rw [hD_diag, diagonal_transpose]
    exact (eq_of_blockLDU_eq hL hD hD' hU (blockUnitriangular_transpose_iff.mpr hU) hD hD'
      (blockUnitriangular_transpose_iff.mp (by simpa only [transpose_transpose] using hL))
      hDdet hsymm_eq).2.2
  -- Step 4: Match the congruence signature of `D` with the minor-ratio signs.
  have hsig : H.signature = ∑ k : Fin m, (SignType.sign (D k k) : ℤ) := by
    rw [hH_eq, hU_eq, signature_congr hL.isUnit_det, hD_diag, signature_diagonal]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases lt_trichotomy (D k k) 0 with hk | hk | hk
    · simp [hk, hk.not_gt, sign_neg hk]
    · simp [hk]
    · simp [hk, sign_pos hk]
  rw [hsig]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsplit : H.leadingPrincipalMinor (Nat.succ_le_of_lt k.isLt) =
      (if 0 < k.val then H.leadingPrincipalMinor k.isLt.le else 1) * D k k := by
    rw [hminor_eq k, Fin.prod_univ_castSucc]; congr 1
    rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
    · simp [hk0]
    · rw [ite_eq_left hkpos]
      have hk1 : k.val - 1 < m := by omega
      have hminor_prev := hminor_eq ⟨k.val - 1, hk1⟩
      have hminor_rw : H.leadingPrincipalMinor k.isLt.le =
          H.leadingPrincipalMinor (Nat.succ_le_of_lt hk1) := by congr 1; omega
      have hcast :
          (∏ j : Fin (k.val - 1 + 1),
              D (Fin.castLE (Nat.succ_le_of_lt hk1) j) (Fin.castLE (Nat.succ_le_of_lt hk1) j)) =
            ∏ j : Fin k.val, D (Fin.castLE (Nat.succ_le_of_lt k.isLt) j.castSucc)
              (Fin.castLE (Nat.succ_le_of_lt k.isLt) j.castSucc) :=
        Finset.prod_bij (fun j _ ↦ Fin.cast (by omega) j) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ ↦ ⟨Fin.cast (by omega) j, Finset.mem_univ _, by ext; rfl⟩) fun _ _ ↦ rfl
      rw [hminor_rw, hminor_prev, hcast]
  have hprev_ne : (if 0 < k.val then H.leadingPrincipalMinor k.isLt.le else 1) ≠ 0 := by
    split_ifs with hk
    · rw [show H.leadingPrincipalMinor k.isLt.le =
          H.leadingPrincipalMinor (Nat.succ_le_of_lt (by omega : k.val - 1 < m)) by congr 1; omega]
      exact hne ⟨k.val - 1, by omega⟩
    · exact one_ne_zero
  rw [hsplit, mul_div_cancel_left₀ _ hprev_ne]

end JacobiSignature

end PaperLib.Matrix

/-! ### 5. Sign variations and Jury's real-root counting theorem -/

namespace PaperLib.List

private def finPrev {K : Type*} [One K] {n : ℕ} (d : Fin n → K) (k : Fin n) : K :=
  if hk : 0 < k.val then d ⟨k.val - 1, by omega⟩ else 1

private lemma lastSign_cons_ofFn {K : Type*} [Zero K] [LinearOrder K]
    {n : ℕ} {a : K} {f : Fin n → K} (hf : ∀ k, f k ≠ 0) :
    List.lastSign (a :: List.ofFn f) =
      SignType.sign (if hn : 0 < n then f ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ else a) := by
  cases n with
  | zero => simp [List.lastSign_singleton]
  | succ m =>
    rw [List.ofFn_succ', List.concat_eq_append, ← List.cons_append, List.lastSign_append,
      List.lastSign_singleton]
    have hne : SignType.sign (f (Fin.last m)) ≠ 0 := by
      simpa [sign_eq_zero_iff] using hf (Fin.last m)
    rw [ite_eq_right hne]
    simp [Fin.last]

/-- Sign-variation identity for alternating and unalternated nonzero sequences: for any nonzero
`d : Fin n → K` over a strictly ordered field `K`, the sign-variation difference between
`1 :: [(-1)¹ d₀, (-1)² d₁, ...]` and `1 :: [d₀, d₁, ...]` equals `∑ k, sign (d k / prev d k)`. -/
theorem signVariations_altConsOfFn_sub_signVariations_consOfFn {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ} (d : Fin n → K) (hd : ∀ k, d k ≠ 0) :
    ((1 :: List.ofFn (fun k : Fin n ↦ (-1 : K) ^ (k.val + 1) * d k)).signVariations : ℤ) -
      ((1 :: List.ofFn d).signVariations : ℤ) =
        ∑ k : Fin n, (SignType.sign (d k /
          (if hk : 0 < k.val then d ⟨k.val - 1, by omega⟩ else 1)) : ℤ) := by
  change _ = ∑ k : Fin n, (SignType.sign (d k / finPrev d k) : ℤ)
  induction n with
  | zero => simp
  | succ m ih =>
    -- Step 1: Split off the last term `Fin.last m` from both the alternating and raw lists.
    let d' : Fin m → K := fun k ↦ d k.castSucc
    have hd' : ∀ k, d' k ≠ 0 := fun k ↦ hd k.castSucc
    have hprev_cast (k : Fin m) : finPrev d k.castSucc = finPrev d' k := by
      simp only [finPrev, Fin.val_castSucc]
      split_ifs <;> rfl
    have hih := ih d' hd'
    have halt_eq :
        (1 :: List.ofFn (fun k : Fin (m + 1) ↦ (-1 : K) ^ (k.val + 1) * d k)) =
          (1 :: List.ofFn (fun k : Fin m ↦ (-1 : K) ^ (k.val + 1) * d' k)) ++
            [(-1 : K) ^ (m + 1) * d (Fin.last m)] := by
      rw [List.ofFn_succ', List.concat_eq_append, ← List.cons_append]
      rfl
    have hdet_eq :
        (1 :: List.ofFn d) = (1 :: List.ofFn d') ++ [d (Fin.last m)] := by
      rw [List.ofFn_succ', List.concat_eq_append, ← List.cons_append]
    -- Step 2: Evaluate the boundary signs at the join between prefix `d'` and `Fin.last m`.
    have hprev_last : finPrev d (Fin.last m) =
        if hm : 0 < m then d' ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ else 1 := by
      cases m with
      | zero => simp [finPrev]
      | succ r => simp [finPrev, d']
    have hneg_one_ne : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have halt_last :
        List.lastSign (1 :: List.ofFn (fun k : Fin m ↦ (-1 : K) ^ (k.val + 1) * d' k)) =
          SignType.sign ((-1 : K) ^ m * finPrev d (Fin.last m)) := by
      rw [lastSign_cons_ofFn fun k ↦ mul_ne_zero (pow_ne_zero _ hneg_one_ne) (hd' k)]
      cases m with
      | zero => simp [finPrev]
      | succ r =>
        simp only [Nat.succ_pos, ↓reduceDIte, finPrev, Fin.val_last, Nat.add_sub_cancel, d']
        rfl
    have hdet_last :
        List.lastSign (1 :: List.ofFn d') = SignType.sign (finPrev d (Fin.last m)) := by
      rw [lastSign_cons_ofFn hd', hprev_last]
    rw [halt_eq, hdet_eq, List.signVariations_append, List.signVariations_append,
      List.signVariations_singleton, List.signVariations_singleton, add_zero, add_zero,
      List.firstSign_singleton, List.firstSign_singleton, halt_last, hdet_last,
      Fin.sum_univ_castSucc]
    simp_rw [hprev_cast]
    -- Step 3: Match the boundary variation difference with `sign (d (last m) / finPrev d (last m))`
    have hdiff :
        (if SignType.sign ((-1 : K) ^ m * finPrev d (Fin.last m)) *
              SignType.sign ((-1 : K) ^ (m + 1) * d (Fin.last m)) = -1 then (1 : ℤ) else 0) -
          (if SignType.sign (finPrev d (Fin.last m)) *
              SignType.sign (d (Fin.last m)) = -1 then (1 : ℤ) else 0) =
          (SignType.sign (d (Fin.last m) / finPrev d (Fin.last m)) : ℤ) := by
      set p := finPrev d (Fin.last m)
      set q := d (Fin.last m)
      have hp0 : p ≠ 0 := by
        rw [hprev_last]
        split_ifs
        · exact hd' _
        · exact one_ne_zero
      have hq0 : q ≠ 0 := hd (Fin.last m)
      have hprod_sign :
          SignType.sign ((-1 : K) ^ m * p) * SignType.sign ((-1 : K) ^ (m + 1) * q) =
            -(SignType.sign p * SignType.sign q) := by
        rw [← sign_mul, ← sign_mul, ← Left.sign_neg]
        congr 1
        calc ((-1 : K) ^ m * p) * ((-1 : K) ^ (m + 1) * q)
            = ((-1 : K) ^ m * (-1 : K) ^ m * (-1)) * (p * q) := by rw [pow_succ]; ring
          _ = -(p * q) := by
            rw [← pow_add, ← two_mul, Even.neg_one_pow ⟨m, two_mul m⟩]; ring
      rw [hprod_sign]
      rcases lt_trichotomy p 0 with hp | hp | hp
      · rcases lt_trichotomy q 0 with hq | hq | hq
        · have hdpos : 0 < q / p := div_pos_of_neg_of_neg hq hp
          simp [sign_neg hp, sign_neg hq, sign_pos hdpos]
        · exact absurd hq hq0
        · have hdneg : q / p < 0 := div_neg_of_pos_of_neg hq hp
          simp [sign_neg hp, sign_pos hq, sign_neg hdneg]
      · exact absurd hp hp0
      · rcases lt_trichotomy q 0 with hq | hq | hq
        · have hdneg : q / p < 0 := div_neg_of_neg_of_pos hq hp
          simp [sign_pos hp, sign_neg hq, sign_neg hdneg]
        · exact absurd hq hq0
        · have hdpos : 0 < q / p := div_pos hq hp
          simp [sign_pos hp, sign_pos hq, sign_pos hdpos]
    push_cast
    linarith

end PaperLib.List

namespace PaperLib.Polynomial

open _root_.Polynomial

section JuryLists

variable {R : Type*} [CommRing R]

/-- The alternating Jury inner determinant sequence `[1, -Δ₁, Δ₃, ..., (-1)ᵐ Δ_{2m-1}]`. -/
@[expose]
def juryAltDetList (p : R[X]) (m : ℕ) : List R :=
  1 :: List.ofFn (fun k : Fin m ↦ (-1 : R) ^ (k.val + 1) * juryInnerDet p m k.val)

/-- Definitional unfolding of `PaperLib.Polynomial.juryAltDetList`. -/
theorem juryAltDetList_def (p : R[X]) (m : ℕ) :
    juryAltDetList p m =
      1 :: List.ofFn (fun k : Fin m ↦ (-1 : R) ^ (k.val + 1) * juryInnerDet p m k.val) := rfl

/-- Length of `PaperLib.Polynomial.juryAltDetList p m`. -/
@[simp]
theorem length_juryAltDetList (p : R[X]) (m : ℕ) : (juryAltDetList p m).length = m + 1 := by
  simp [juryAltDetList_def]

/-- At formal degree `0`, `PaperLib.Polynomial.juryAltDetList` reduces to `[1]`. -/
@[simp]
theorem juryAltDetList_zero (p : R[X]) : juryAltDetList p 0 = [1] := by
  simp [juryAltDetList_def]

/-- Mapping coefficients along a ring homomorphism commutes with
`PaperLib.Polynomial.juryAltDetList`. -/
theorem juryAltDetList_map {S : Type*} [CommRing S] (φ : R →+* S) (p : R[X]) (m : ℕ) :
    juryAltDetList (p.map φ) m = (juryAltDetList p m).map φ := by
  simp only [juryAltDetList_def, List.map_cons, map_one, List.map_ofFn, Function.comp_def,
    map_mul, map_pow, map_neg, juryInnerDet_map]

/-- The unalternated Jury inner determinant sequence `[1, Δ₁, Δ₃, ..., Δ_{2m-1}]`. -/
@[expose]
def juryDetList (p : R[X]) (m : ℕ) : List R :=
  1 :: List.ofFn (fun k : Fin m ↦ juryInnerDet p m k.val)

/-- Definitional unfolding of `PaperLib.Polynomial.juryDetList`. -/
theorem juryDetList_def (p : R[X]) (m : ℕ) :
    juryDetList p m = 1 :: List.ofFn (fun k : Fin m ↦ juryInnerDet p m k.val) := rfl

/-- Length of `PaperLib.Polynomial.juryDetList p m`. -/
@[simp]
theorem length_juryDetList (p : R[X]) (m : ℕ) : (juryDetList p m).length = m + 1 := by
  simp [juryDetList_def]

/-- At formal degree `0`, `PaperLib.Polynomial.juryDetList` reduces to `[1]`. -/
@[simp]
theorem juryDetList_zero (p : R[X]) : juryDetList p 0 = [1] := by
  simp [juryDetList_def]

/-- Mapping coefficients along a ring homomorphism commutes with
`PaperLib.Polynomial.juryDetList`. -/
theorem juryDetList_map {S : Type*} [CommRing S] (φ : R →+* S) (p : R[X]) (m : ℕ) :
    juryDetList (p.map φ) m = (juryDetList p m).map φ := by
  simp only [juryDetList_def, List.map_cons, map_one, List.map_ofFn, Function.comp_def,
    juryInnerDet_map]

end JuryLists

section JuryRootCount

/-- **Jury's real-root counting theorem** over a real closure `R` of a strictly ordered field `K`:
for `p : K[X]` of positive degree `m = p.natDegree` with `0 < p.coeff m` and all Jury inner
determinants `juryInnerDet p m k` (`k < m`) nonzero, the number of distinct roots of
`p.map (algebraMap K R)` in `R` equals
`(juryAltDetList p m).signVariations - (juryDetList p m).signVariations`. -/
theorem card_roots_toFinset_eq_sub_signVariations_juryInnerDet {K R : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [Algebra K R] [IsRealClosure K R] {p : K[X]} {m : ℕ} (hm : 0 < m) (hdeg : p.natDegree = m)
    (hlc : 0 < p.coeff m) (hne : ∀ k, k < m → juryInnerDet p m k ≠ 0) :
    ((p.map (algebraMap K R)).roots.toFinset.card : ℤ) =
      ((juryAltDetList p m).signVariations : ℤ) - (juryDetList p m).signVariations := by
  subst hdeg
  have hp0 : p ≠ 0 := ne_zero_of_natDegree_gt hm
  -- Step 1: Apply Jacobi's signature formula to the symmetric matrix `hermiteMatrix p 1`.
  have hsymm : (hermiteMatrix p 1).IsSymm := by
    ext i j
    simp [hermiteMatrix_apply, add_comm]
  have hne_minor : ∀ k : Fin p.natDegree,
      (hermiteMatrix p 1).leadingPrincipalMinor (Nat.succ_le_of_lt k.isLt) ≠ 0 := by
    intro k
    have hk := hne k.val k.isLt
    rw [juryInnerDet_eq_coeff_pow_mul_leadingPrincipalMinor hm rfl k.isLt] at hk
    exact right_ne_zero_of_mul hk
  have hjac := PaperLib.Matrix.signature_eq_sum_sign_leadingPrincipalMinor hsymm hne_minor
  -- Step 2: Bridge the signature of `hermiteMatrix p 1` to distinct real roots and sign variations.
  have hsh := signature_hermiteMatrix_eq_tarskiQuery (R := R) hp0 1
  rw [_root_.Polynomial.map_one, tarskiQuery_one_right] at hsh
  let d : Fin p.natDegree → K := fun k ↦ juryInnerDet p p.natDegree k.val
  have hd_ne : ∀ k : Fin p.natDegree, d k ≠ 0 := fun k ↦ hne k.val k.isLt
  have hvar := PaperLib.List.signVariations_altConsOfFn_sub_signVariations_consOfFn d hd_ne
  rw [← juryAltDetList_def, ← juryDetList_def] at hvar
  rw [← hsh, hjac, hvar]
  -- Step 3: Compare each minor ratio with the corresponding Jury determinant ratio via `0 < coeff`.
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [d]
  rw [juryInnerDet_eq_coeff_pow_mul_leadingPrincipalMinor hm rfl k.isLt]
  rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
  · rw [ite_eq_right (by omega : ¬ 0 < k.val), dite_eq_right (by omega : ¬ 0 < k.val),
      div_one, div_one, show 2 * k.val + 1 = 1 by omega, pow_one,
      sign_mul, sign_pos hlc, one_mul]
  · rw [ite_eq_left hkpos, dite_eq_left hkpos,
      juryInnerDet_eq_coeff_pow_mul_leadingPrincipalMinor hm rfl
        (by omega : k.val - 1 < p.natDegree)]
    have hpow : 2 * k.val + 1 = 2 * (k.val - 1) + 1 + 2 := by omega
    have hminor_rw :
        (hermiteMatrix p 1).leadingPrincipalMinor
            (Nat.succ_le_of_lt (show k.val - 1 < p.natDegree by omega)) =
          (hermiteMatrix p 1).leadingPrincipalMinor k.isLt.le := by
      congr 1
      omega
    have hdiv :
        (p.coeff p.natDegree ^ (2 * k.val + 1) *
            (hermiteMatrix p 1).leadingPrincipalMinor (Nat.succ_le_of_lt k.isLt)) /
          (p.coeff p.natDegree ^ (2 * (k.val - 1) + 1) *
            (hermiteMatrix p 1).leadingPrincipalMinor
              (Nat.succ_le_of_lt (show k.val - 1 < p.natDegree by omega))) =
          p.coeff p.natDegree ^ 2 *
            ((hermiteMatrix p 1).leadingPrincipalMinor (Nat.succ_le_of_lt k.isLt) /
              (hermiteMatrix p 1).leadingPrincipalMinor k.isLt.le) := by
      rw [hpow, pow_add, hminor_rw]
      have hc0 : p.coeff p.natDegree ^ (2 * (k.val - 1) + 1) ≠ 0 := pow_ne_zero _ hlc.ne'
      field_simp
    rw [hdiv, sign_mul, sign_pos (sq_pos_of_pos hlc), one_mul]

/-- **Jury's real-root counting theorem** directly over any ordered real closed field `K` (such as
`ℝ`): for `p : K[X]` of positive degree `m = p.natDegree` with `0 < p.coeff m` and all Jury inner
determinants `juryInnerDet p m k` (`k < m`) nonzero, `(p.roots.toFinset.card : ℤ)` equals
`(juryAltDetList p m).signVariations - (juryDetList p m).signVariations`. -/
theorem card_roots_toFinset_eq_sub_signVariations_juryInnerDet_of_isRealClosed {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] {p : K[X]} {m : ℕ} (hm : 0 < m)
    (hdeg : p.natDegree = m) (hlc : 0 < p.coeff m)
    (hne : ∀ k, k < m → juryInnerDet p m k ≠ 0) :
    (p.roots.toFinset.card : ℤ) =
      ((juryAltDetList p m).signVariations : ℤ) - (juryDetList p m).signVariations := by
  simpa only [Algebra.algebraMap_self, _root_.Polynomial.map_id] using
    card_roots_toFinset_eq_sub_signVariations_juryInnerDet (R := K) hm hdeg hlc hne

end JuryRootCount

/-! ### 6. Concrete evaluations and leading-coefficient sharpness -/

section Evaluations

private lemma jury_pure_quad_eval (a c : ℝ) :
    let p : ℝ[X] := C a * X ^ 2 + C c
    p.coeff 2 = a ∧ juryInnerDet p 2 0 = 2 * a ∧ juryInnerDet p 2 1 = -4 * a ^ 2 * c := by
  intro p
  have hc0 : p.coeff 0 = c := by simp [p]
  have hc1 : p.coeff 1 = 0 := by simp [p]
  have hc2 : p.coeff 2 = a := by simp [p]
  refine ⟨hc2, ?_, ?_⟩
  · rw [juryInnerDet_zero p (by decide)]
    norm_num [hc2]
  · rw [juryInnerDet_of_lt _ (by decide : 1 < 2), Matrix.det_fin_three]
    simp only [juryInnerSubmatrix_apply, juryInnerMatrix_apply]
    norm_num [hc0, hc1, hc2]
    ring

private lemma juryQuad_signVariations (p : ℝ[X]) (d0 d1 : ℤ)
    (hd0 : juryInnerDet p 2 0 = d0) (hd1 : juryInnerDet p 2 1 = d1) :
    (juryAltDetList p 2).signVariations = ([1, -d0, d1] : List ℤ).signVariations ∧
      (juryDetList p 2).signVariations = ([1, d0, d1] : List ℤ).signVariations := by
  have hcast (a b c : ℤ) :
      ([(a : ℝ), (b : ℝ), (c : ℝ)]).signVariations = ([a, b, c] : List ℤ).signVariations := by
    rw [show ([(a : ℝ), (b : ℝ), (c : ℝ)] : List ℝ) = ([a, b, c] : List ℤ).map Int.cast by simp]
    exact List.signVariations_map (fun n ↦ sign_intCast n) _
  refine ⟨?_, ?_⟩
  · rw [juryAltDetList_def, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    simp only [Fin.val_zero, zero_add, pow_one, Fin.val_succ, hd0, hd1]
    norm_num
    rw [show ([(1 : ℝ), -(d0 : ℝ), (d1 : ℝ)] : List ℝ) =
      [((1 : ℤ) : ℝ), ((-d0 : ℤ) : ℝ), ((d1 : ℤ) : ℝ)] by simp]
    exact hcast 1 (-d0) d1
  · rw [juryDetList_def, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    simp only [Fin.val_zero, Fin.val_succ, hd0, hd1]
    rw [show ([(1 : ℝ), (d0 : ℝ), (d1 : ℝ)] : List ℝ) =
      [((1 : ℤ) : ℝ), (d0 : ℝ), (d1 : ℝ)] by simp]
    exact hcast 1 d0 d1

private lemma monic_pure_quad_jury_eval_spec (c d1 : ℤ) (hc : (c : ℝ) ≠ 0)
    (hd1_eq : (-4 : ℝ) * (1 : ℝ) ^ 2 * (c : ℝ) = (d1 : ℝ)) :
    let p : ℝ[X] := X ^ 2 + C (c : ℝ)
    p.natDegree = 2 ∧ 0 < p.coeff 2 ∧ juryInnerDet p 2 0 = 2 ∧ juryInnerDet p 2 1 = d1 ∧
      (p.roots.toFinset.card : ℤ) =
        (([1, -2, d1] : List ℤ).signVariations : ℤ) - ([1, 2, d1] : List ℤ).signVariations ∧
      ((juryAltDetList p 2).signVariations : ℤ) - (juryDetList p 2).signVariations =
        (([1, -2, d1] : List ℤ).signVariations : ℤ) - ([1, 2, d1] : List ℤ).signVariations := by
  intro p
  have hp_eq : p = C (1 : ℝ) * X ^ 2 + C (c : ℝ) := by simp [p]
  have hdeg : p.natDegree = 2 := by dsimp [p]; compute_degree!
  obtain ⟨hlc, hd0, hd1⟩ := jury_pure_quad_eval 1 c
  rw [← hp_eq] at hlc hd0 hd1
  norm_num at hd0
  rw [hd1_eq] at hd1
  obtain ⟨halt, hdet⟩ := juryQuad_signVariations p 2 d1 (by norm_num [hd0]) hd1
  have hne : ∀ k, k < 2 → juryInnerDet p 2 k ≠ 0 := fun k hk ↦ by
    interval_cases k
    · norm_num [hd0]
    · rw [hd1, ← hd1_eq]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (by norm_num)) hc
  have hcount := card_roots_toFinset_eq_sub_signVariations_juryInnerDet_of_isRealClosed
    (by decide : 0 < 2) hdeg (by rw [hlc]; exact zero_lt_one) hne
  rw [halt, hdet] at hcount
  exact ⟨hdeg, by rw [hlc]; exact zero_lt_one, hd0, hd1, hcount, by rw [halt, hdet]⟩

-- Concrete positive evaluation on `ℝ[X]`: `X ^ 2 - 1` has `2 = 2 - 0` distinct real roots.
example :
    let p : ℝ[X] := X ^ 2 - 1
    p.natDegree = 2 ∧ 0 < p.coeff 2 ∧ juryInnerDet p 2 0 = 2 ∧ juryInnerDet p 2 1 = 4 ∧
      (p.roots.toFinset.card : ℤ) = 2 ∧
      ((juryAltDetList p 2).signVariations : ℤ) - (juryDetList p 2).signVariations = 2 := by
  obtain ⟨hdeg, hlc, hd0, hd1, hcount, hdiff⟩ :=
    monic_pure_quad_jury_eval_spec (-1) 4 (by norm_num) (by norm_num)
  have hp : (X ^ 2 - 1 : ℝ[X]) = X ^ 2 + C ((-1 : ℤ) : ℝ) := by simp [sub_eq_add_neg]
  have h1 : ([1, -2, 4] : List ℤ).signVariations = 2 := by decide
  have h2 : ([1, 2, 4] : List ℤ).signVariations = 0 := by decide
  rw [← hp] at hdeg hlc hd0 hd1 hcount hdiff
  rw [h1, h2] at hcount hdiff
  exact ⟨hdeg, hlc, hd0, hd1, by norm_num at hcount ⊢; exact hcount,
    by norm_num at hdiff ⊢; exact hdiff⟩

-- Concrete positive evaluation on `ℝ[X]`: `X ^ 2 + 1` has `0 = 1 - 1` real roots.
example :
    let p : ℝ[X] := X ^ 2 + 1
    p.natDegree = 2 ∧ 0 < p.coeff 2 ∧ juryInnerDet p 2 0 = 2 ∧ juryInnerDet p 2 1 = -4 ∧
      (p.roots.toFinset.card : ℤ) = 0 ∧
      ((juryAltDetList p 2).signVariations : ℤ) - (juryDetList p 2).signVariations = 0 := by
  obtain ⟨hdeg, hlc, hd0, hd1, hcount, hdiff⟩ :=
    monic_pure_quad_jury_eval_spec 1 (-4) (by norm_num) (by norm_num)
  have hp : (X ^ 2 + 1 : ℝ[X]) = X ^ 2 + C ((1 : ℤ) : ℝ) := by simp
  have h1 : ([1, -2, -4] : List ℤ).signVariations = 1 := by decide
  have h2 : ([1, 2, -4] : List ℤ).signVariations = 1 := by decide
  rw [← hp] at hdeg hlc hd0 hd1 hcount hdiff
  rw [h1, h2] at hcount hdiff
  exact ⟨hdeg, hlc, hd0, by norm_num at hd1 ⊢; exact hd1,
    by norm_num at hcount ⊢; exact hcount, by norm_num at hdiff ⊢; exact hdiff⟩

-- Sharpness evaluation for `0 < p.coeff m`: `-X ^ 2 + 1` has `coeff 2 < 0` and `0 ≠ 2`.
example :
    let p : ℝ[X] := -X ^ 2 + 1
    p.natDegree = 2 ∧ p.coeff 2 < 0 ∧ juryInnerDet p 2 0 = -2 ∧ juryInnerDet p 2 1 = -4 ∧
      (p.roots.toFinset.card : ℤ) = 2 ∧
      ((juryAltDetList p 2).signVariations : ℤ) - (juryDetList p 2).signVariations = 0 := by
  intro p
  have hp_eq : p = C (-1 : ℝ) * X ^ 2 + C 1 := by simp [p]
  have hdeg : p.natDegree = 2 := by dsimp [p]; compute_degree!
  obtain ⟨hlc, hd0, hd1⟩ := jury_pure_quad_eval (-1) 1
  rw [← hp_eq] at hlc hd0 hd1
  norm_num at hd0 hd1
  obtain ⟨halt, hdet⟩ := juryQuad_signVariations p (-2) (-4) (by norm_num [hd0]) (by norm_num [hd1])
  have halt1 : (juryAltDetList p 2).signVariations = 1 := halt.trans (by decide)
  have hdet1 : (juryDetList p 2).signVariations = 1 := hdet.trans (by decide)
  have hroots : p.roots.toFinset.card = 2 := by
    have hfac : p = -(X - C (1 : ℝ)) * (X - C (-1 : ℝ)) := by
      dsimp [p]; rw [C_neg, C_1]; ring
    rw [hfac, show -(X - C (1 : ℝ)) = -(X - C 1) from rfl,
      roots_mul (mul_ne_zero (neg_ne_zero.mpr (X_sub_C_ne_zero 1)) (X_sub_C_ne_zero (-1))),
      roots_neg, roots_X_sub_C, roots_X_sub_C, Multiset.toFinset_add, Multiset.toFinset_singleton,
      Multiset.toFinset_singleton, Finset.card_union_of_disjoint
        (Finset.disjoint_singleton.mpr (by norm_num))]
    simp
  refine ⟨hdeg, by rw [hlc]; norm_num, hd0, hd1, by rw [hroots]; norm_num,
    by rw [halt1, hdet1]; norm_num⟩

end Evaluations

end PaperLib.Polynomial

end
