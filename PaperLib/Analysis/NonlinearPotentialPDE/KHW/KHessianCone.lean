/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Classical
public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Measure
public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Subharmonic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.Analysis.Calculus.FDeriv.Adjugate
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.FDeriv.Matrix

/-!
# Newton Tensors, Elementary Symmetric Polynomials, and the Gårding Cone $\Gamma_k$

Algebraic and geometric foundations for the $k$-Hessian operator $S_k(A)$ on real symmetric
$N \times N$ matrices:

1. **Generating polynomial & Newton tensors**: $\det(I + s A) = \sum_{j=0}^N S_j(A) s^j$,
   recursive Newton tensors $T_m(A)$ satisfying $\sum_{m=0}^{N-1} s^m T_m(A) = \mathrm{adj}(I+sA)$,
   eigenvalue action, trace/Euler identities, and Fréchet differentiability
   $D S_k(A)[B] = \mathrm{tr}(T_{k-1}(A) B)$.
2. **Real-rooted polynomials & Newton–Maclaurin inequalities**: Rolle preservation of splitting,
   exact identity $(h')^2 - h h'' = c^2 \sum u_i^2$, Newton's and Maclaurin's inequalities,
   positive definiteness of $T_m(A)$ ($m < k$) on the open Gårding cone $\Gamma_k$, and positive
   semidefiniteness on $\overline{\Gamma}_k$.

## Main declarations

* `TauCeti.PDE.elemSymmMatrixR`, `TauCeti.PDE.det_one_add_smul_eq`,
  `TauCeti.PDE.kw_elemSymm_smul`, `TauCeti.PDE.kw_elemSymm_add_smul_one`,
  `TauCeti.PDE.elemSymmMatrix_eq_esymm_eigenvalues`.
* `TauCeti.PDE.kwNewtonTensor`, `TauCeti.PDE.sum_smul_newtonTensor_eq_adjugate`,
  `TauCeti.PDE.kwNewtonTensor_isHermitian`, `TauCeti.PDE.kw_trace_newtonTensor`,
  `TauCeti.PDE.trace_newtonTensor_mul`, `TauCeti.PDE.hasFDerivAt_elemSymmMatrix`.
* `TauCeti.PDE.esymmVec_newton_ineq`, `TauCeti.PDE.esymmVec_maclaurin`,
  `TauCeti.PDE.IsStrictKAdmKW`, `TauCeti.PDE.newtonTensor_posDef_of_isStrictKAdmissible`,
  `TauCeti.PDE.newtonTensor_posSemidef_of_isKAdmissible`.

## Source correspondence

* D. A. Labutin (2002), Duke Math. J. 111, 1–49; N. C. Phuc & I. E. Verbitsky (2008),
  Ann. of Math. 168, 859–914.
-/

public section

noncomputable section

open Filter Matrix Polynomial Set
open scoped Matrix Matrix.Norms.Operator Topology

namespace TauCeti.PDE

/-! ### 1. Generic Elementary Symmetric Polynomials and Generating Identity -/

section GeneratingPolynomial

variable {N : ℕ}

/-- $k$-th elementary symmetric polynomial $S_k(A)$ of an $N \times N$ matrix $A$ over an
arbitrary commutative ring $R$. -/
def elemSymmMatrixR {R : Type*} [CommRing R] (k : ℕ) (A : Matrix (Fin N) (Fin N) R) : R :=
  if k ≤ N then (-1 : R) ^ k * A.charpoly.coeff (N - k) else 0

theorem elemSymmMatrixR_def {R : Type*} [CommRing R] (k : ℕ) (A : Matrix (Fin N) (Fin N) R) :
    elemSymmMatrixR k A = if k ≤ N then (-1 : R) ^ k * A.charpoly.coeff (N - k) else 0 := (rfl)

@[simp, grind =]
theorem elemSymmMatrixR_real (k : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    elemSymmMatrixR k A = elemSymmMatrix k A := by
  rw [elemSymmMatrixR_def, elemSymmMatrix_def]

theorem elemSymmMatrixR_of_le {R : Type*} [CommRing R] {k : ℕ} (hk : k ≤ N)
    (A : Matrix (Fin N) (Fin N) R) :
    elemSymmMatrixR k A = (-1 : R) ^ k * A.charpoly.coeff (N - k) := by
  simp [elemSymmMatrixR, hk]

theorem elemSymmMatrixR_of_gt {R : Type*} [CommRing R] {k : ℕ} (hk : N < k)
    (A : Matrix (Fin N) (Fin N) R) :
    elemSymmMatrixR k A = 0 := by
  simp [elemSymmMatrixR, Nat.not_le.mpr hk]

@[simp]
theorem elemSymmMatrixR_zero {R : Type*} [CommRing R] (A : Matrix (Fin N) (Fin N) R) :
    elemSymmMatrixR 0 A = 1 := by
  nontriviality R
  rw [elemSymmMatrixR_of_le (Nat.zero_le N)]
  have hdeg : A.charpoly.natDegree = N := by simp [Matrix.charpoly_natDegree_eq_dim]
  have hlead : A.charpoly.coeff N = 1 :=
    (congrArg A.charpoly.coeff hdeg.symm).trans A.charpoly_monic.leadingCoeff
  simp [hlead]

theorem map_elemSymmMatrixR {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k : ℕ)
    (A : Matrix (Fin N) (Fin N) R) :
    f (elemSymmMatrixR k A) = elemSymmMatrixR k (A.map f) := by
  rw [elemSymmMatrixR_def, elemSymmMatrixR_def]
  split_ifs
  · rw [map_mul, map_pow, map_neg, map_one, ← Polynomial.coeff_map,
      ← Matrix.charpoly_map (f := f)]
  · simp

private lemma coeff_comp_C_mul_X {R : Type*} [CommRing R] (p : R[X]) (c : R) (k : ℕ) :
    (p.comp (C c * X)).coeff k = c ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.add_comp, hp, hq, mul_add]
  | monomial n a =>
    rw [Polynomial.monomial_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
    by_cases h : k = n
    · subst h; simp [mul_comm]
    · simp [h]

private lemma coeff_charpoly_neg {R : Type*} [CommRing R] (A : Matrix (Fin N) (Fin N) R) (j : ℕ) :
    (-A).charpoly.coeff j = (-1 : R) ^ (N - j) * A.charpoly.coeff j := by
  nontriviality R
  by_cases hj : j ≤ N
  · have hcp : (-A).charpoly = C ((-1 : R) ^ N) * A.charpoly.comp (C (-1 : R) * X) := by
      have h1 : (-A).charpoly = ((-1 : R[X]) • (Matrix.scalar (Fin N) (-X) - A.map C)).det := by
        rw [Matrix.charpoly, Matrix.charmatrix]
        congr 1
        ext i l
        by_cases hil : i = l
        · subst hil; simp [Matrix.scalar_apply, sub_eq_add_neg, add_comm]
        · simp [hil, Matrix.scalar_apply]
      rw [h1, Matrix.det_smul, Fintype.card_fin]
      have hcomp : (Matrix.scalar (Fin N) (-X) - A.map C).det =
          A.charpoly.comp (C (-1 : R) * X) := by
        let φ : R[X] →+* R[X] := Polynomial.compRingHom (C (-1 : R) * X)
        have hmap : φ.mapMatrix (Matrix.scalar (Fin N) X - A.map C) =
            Matrix.scalar (Fin N) (-X) - A.map C := by
          ext i l
          by_cases hil : i = l
          · subst hil
            simp [φ, RingHom.mapMatrix_apply, Matrix.scalar_apply]
          · simp [hil, φ, RingHom.mapMatrix_apply, Matrix.scalar_apply]
        have hdet := RingHom.map_det φ (Matrix.scalar (Fin N) X - A.map C)
        rw [hmap] at hdet
        simpa [φ, Matrix.charpoly, Matrix.charmatrix] using hdet.symm
      rw [hcomp, map_pow, map_neg, map_one]
    rw [hcp, Polynomial.coeff_C_mul, coeff_comp_C_mul_X, ← mul_assoc, ← pow_add]
    have hpar : N + j = N - j + 2 * j := by omega
    rw [hpar, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  · have hgt : N < j := Nat.lt_of_not_ge hj
    have hdeg1 : (-A).charpoly.natDegree < j := by
      simpa [Matrix.charpoly_natDegree_eq_dim] using hgt
    have hdeg2 : A.charpoly.natDegree < j := by
      simpa [Matrix.charpoly_natDegree_eq_dim] using hgt
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg1,
      Polynomial.coeff_eq_zero_of_natDegree_lt hdeg2, mul_zero]

/-- Generating polynomial identity: $\det(I + X A) = \sum_{j=0}^N S_j(A) X^j$ in $R[X]$. -/
theorem det_one_add_X_smul_eq {R : Type*} [CommRing R] (A : Matrix (Fin N) (Fin N) R) :
    (1 + (X : R[X]) • A.map C).det =
      ∑ j ∈ Finset.range (N + 1), C (elemSymmMatrixR j A) * X ^ j := by
  nontriviality R
  have hrev : (1 + (X : R[X]) • A.map C).det = (-A).charpoly.reverse := by
    rw [Matrix.reverse_charpoly, Matrix.charpolyRev]
    congr 1
    ext i j
    simp [sub_eq_add_neg]
  rw [hrev]
  ext k
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k ≤ N
  · have hmem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    rw [Finset.sum_eq_single k (fun b _ hb ↦ by simp [hb.symm]) (fun h ↦ absurd hmem h)]
    simp only [↓reduceIte]
    rw [Polynomial.coeff_reverse, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
      Polynomial.revAt_le hk, coeff_charpoly_neg, Nat.sub_sub_self hk, elemSymmMatrixR_of_le hk]
  · have hnot : k ∉ Finset.range (N + 1) := by simp [hk]
    rw [Finset.sum_eq_zero fun b hb ↦ by simp [show k ≠ b from fun h ↦ hnot (h ▸ hb)]]
    have hdeg : (-A).charpoly.reverse.natDegree < k :=
      (Polynomial.reverse_natDegree_le _).trans_lt (by
        rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega)
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hdeg

/-- Scalar generating identity: $\det(I + s A) = \sum_{j=0}^N S_j(A) s^j$ for all $s \in R$. -/
theorem det_one_add_smul_eq {R : Type*} [CommRing R] (A : Matrix (Fin N) (Fin N) R) (s : R) :
    (1 + s • A).det = ∑ j ∈ Finset.range (N + 1), elemSymmMatrixR j A * s ^ j := by
  have h := congrArg (Polynomial.eval s) (det_one_add_X_smul_eq A)
  rw [Polynomial.eval_finsetSum] at h
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at h
  have hlhs : Polynomial.eval s (1 + (X : R[X]) • A.map C).det = (1 + s • A).det := by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij, RingHom.mapMatrix_apply] <;> ring
  exact hlhs.symm.trans h

theorem elemSymmMatrixR_eq_coeff_det {R : Type*} [CommRing R] (k : ℕ)
    (A : Matrix (Fin N) (Fin N) R) :
    elemSymmMatrixR k A = (1 + (X : R[X]) • A.map C).det.coeff k := by
  rw [det_one_add_X_smul_eq, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k ≤ N
  · have hmem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    rw [Finset.sum_eq_single k (fun b _ hb ↦ by simp [hb.symm]) (fun h ↦ absurd hmem h)]
    simp
  · have hnot : k ∉ Finset.range (N + 1) := by simp [hk]
    rw [Finset.sum_eq_zero fun b hb ↦ by simp [show k ≠ b from fun h ↦ hnot (h ▸ hb)],
      elemSymmMatrixR_of_gt (Nat.lt_of_not_ge hk)]

theorem elemSymmMatrixR_smul {R : Type*} [CommRing R] (k : ℕ) (c : R)
    (A : Matrix (Fin N) (Fin N) R) :
    elemSymmMatrixR k (c • A) = c ^ k * elemSymmMatrixR k A := by
  rw [elemSymmMatrixR_eq_coeff_det, elemSymmMatrixR_eq_coeff_det]
  let φ : R[X] →+* R[X] := Polynomial.compRingHom (C c * X)
  have hmap : φ.mapMatrix (1 + (X : R[X]) • A.map C) = 1 + (X : R[X]) • (c • A).map C := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp [φ, RingHom.mapMatrix_apply, Polynomial.add_comp, Polynomial.mul_comp]
      ring
    · simp [hij, φ, RingHom.mapMatrix_apply, Polynomial.mul_comp]
      ring
  have hdet : ((1 + (X : R[X]) • A.map C).det).comp (C c * X) =
      (1 + (X : R[X]) • (c • A).map C).det := by
    have h1 := RingHom.map_det φ (1 + (X : R[X]) • A.map C)
    rw [hmap] at h1
    simpa [φ] using h1
  rw [← hdet, coeff_comp_C_mul_X]

theorem kw_elemSymm_smul (k : ℕ) (c : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    elemSymmMatrix k (c • A) = c ^ k * elemSymmMatrix k A := by
  simpa using elemSymmMatrixR_smul k c A

theorem elemSymmMatrixR_transpose {R : Type*} [CommRing R] (k : ℕ)
    (A : Matrix (Fin N) (Fin N) R) :
    elemSymmMatrixR k Aᵀ = elemSymmMatrixR k A := by
  rw [elemSymmMatrixR_eq_coeff_det, elemSymmMatrixR_eq_coeff_det]
  have ht : (1 + (X : R[X]) • Aᵀ.map C) = (1 + (X : R[X]) • A.map C)ᵀ := by
    ext i j; simp [Matrix.one_apply, eq_comm]
  rw [ht, Matrix.det_transpose]

theorem kw_elemSymm_transpose (k : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    elemSymmMatrix k Aᵀ = elemSymmMatrix k A := by
  simpa using elemSymmMatrixR_transpose k A

/-- Binomial shift identity:
$S_k(A + t I) = \sum_{m=0}^k \binom{N - m}{k - m} t^{k - m} S_m(A)$ for $k \le N$. -/
theorem elemSymmMatrixR_add_smul_one {R : Type*} [CommRing R] {k : ℕ} (hk : k ≤ N)
    (A : Matrix (Fin N) (Fin N) R) (t : R) :
    elemSymmMatrixR k (A + t • 1) =
      ∑ m ∈ Finset.range (k + 1), (Nat.choose (N - m) (k - m) : R) * t ^ (k - m) *
        elemSymmMatrixR m A := by
  nontriviality R
  have hcp : (A + t • 1).charpoly = A.charpoly.comp (X - C t) := by
    let φ : R[X] →+* R[X] := Polynomial.compRingHom (X - C t)
    have hmap : φ.mapMatrix (Matrix.scalar (Fin N) X - A.map C) =
        Matrix.scalar (Fin N) X - (A + t • 1).map C := by
      refine Matrix.ext fun i j ↦ ?_
      by_cases hij : i = j
      · subst hij
        simp [φ, RingHom.mapMatrix_apply, Matrix.scalar_apply, Polynomial.sub_comp]
        ring
      · simp [hij, φ, RingHom.mapMatrix_apply, Matrix.scalar_apply]
    have hdet := RingHom.map_det φ (Matrix.scalar (Fin N) X - A.map C)
    rw [hmap] at hdet
    simpa [φ, Matrix.charpoly, Matrix.charmatrix] using hdet.symm
  rw [elemSymmMatrixR_of_le hk, hcp]
  have hdeg : A.charpoly.natDegree < N + 1 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; exact Nat.lt_succ_self N
  have hexp : A.charpoly.comp (X - C t) =
      ∑ j ∈ Finset.range (N + 1), C (A.charpoly.coeff j) * (X - C t) ^ j := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' A.charpoly hdeg]
    simp [Polynomial.sum_comp, Polynomial.pow_comp]
  rw [hexp, Polynomial.finsetSum_coeff]
  have hcoeff : ∀ j ∈ Finset.range (N + 1),
      (C (A.charpoly.coeff j) * (X - C t) ^ j).coeff (N - k) =
        if N - k ≤ j then
          A.charpoly.coeff j * ((Nat.choose j (N - k) : R) * (-t) ^ (j - (N - k)))
        else 0 := fun j _ ↦ by
    rw [Polynomial.coeff_C_mul, sub_eq_add_neg, ← map_neg, add_pow, Polynomial.finsetSum_coeff]
    have hterm : ∀ b ∈ Finset.range (j + 1),
        (X ^ b * C (-t) ^ (j - b) * (j.choose b : R[X])).coeff (N - k) =
          if N - k = b then (j.choose b : R) * (-t) ^ (j - b) else 0 := fun b _ ↦ by
      rw [← map_pow, ← map_natCast C, mul_comm (X ^ b), mul_right_comm (C _) (X ^ b),
        ← map_mul, Polynomial.coeff_C_mul_X_pow, mul_comm]
    rw [Finset.sum_congr rfl hterm]
    split_ifs with hle
    · have hmem : N - k ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
      rw [Finset.sum_eq_single (N - k)
        (fun b _ hb ↦ by simp [hb.symm]) (fun h ↦ absurd hmem h)]
      simp
    · rw [Finset.sum_eq_zero fun b hb ↦ by
        have hlt : b < N - k := by
          have := Finset.mem_range.mp hb; omega
        simp [hlt.ne']]
      ring
  rw [Finset.sum_congr rfl hcoeff, Finset.mul_sum]
  refine Finset.sum_bij_ne_zero (fun j _ _ ↦ N - j) ?_ ?_ ?_ ?_
  · intro j hj hne
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hnk : N - k ≤ j := by
      by_contra h; exact hne (by simp [h])
    exact Finset.mem_range.mpr (by omega)
  · intro j₁ hj₁ _ j₂ hj₂ _ heq
    have h1 : j₁ ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
    have h2 : j₂ ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂)
    omega
  · intro m hm hne
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    refine ⟨N - m, Finset.mem_range.mpr (by omega), ?_, by omega⟩
    intro h0
    apply hne
    have hnk : N - k ≤ N - m := by omega
    simp only [hnk, ↓reduceIte] at h0
    rw [elemSymmMatrixR_of_le (by omega : m ≤ N)]
    have hch : Nat.choose (N - m) (k - m) = Nat.choose (N - m) (N - k) := by
      rw [← Nat.choose_symm (by omega : N - k ≤ N - m)]; congr 1; omega
    rw [hch]
    have hsub : N - m - (N - k) = k - m := by omega
    rw [hsub, neg_eq_neg_one_mul t, mul_pow] at h0
    have hsign : (-1 : R) ^ k * (-1 : R) ^ (k - m) = (-1 : R) ^ m := by
      rw [← pow_add]
      have hpar : k + (k - m) = m + 2 * (k - m) := by omega
      rw [hpar, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    calc (Nat.choose (N - m) (N - k) : R) * t ^ (k - m) * ((-1 : R) ^ m * A.charpoly.coeff (N - m))
        = (-1 : R) ^ k * (A.charpoly.coeff (N - m) *
            ((Nat.choose (N - m) (N - k) : R) * ((-1 : R) ^ (k - m) * t ^ (k - m)))) := by
          rw [← hsign]; ring
      _ = 0 := by simpa using h0
  · intro j hj hne
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hnk : N - k ≤ j := by
      by_contra h; exact hne (by simp [h])
    simp only [hnk, ↓reduceIte]
    rw [elemSymmMatrixR_of_le (by omega : N - j ≤ N), Nat.sub_sub_self hjN]
    have hch : Nat.choose j (k - (N - j)) = Nat.choose j (N - k) := by
      rw [← Nat.choose_symm hnk]; congr 1; omega
    have hsub : j - (N - k) = k - (N - j) := by omega
    rw [hch, hsub, neg_eq_neg_one_mul t, mul_pow]
    have hsign : (-1 : R) ^ k * (-1 : R) ^ (k - (N - j)) = (-1 : R) ^ (N - j) := by
      rw [← pow_add]
      have hpar : k + (k - (N - j)) = (N - j) + 2 * (k - (N - j)) := by omega
      rw [hpar, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    rw [← hsign]; ring

theorem kw_elemSymm_add_smul_one {k : ℕ} (hk : k ≤ N) (A : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    elemSymmMatrix k (A + t • 1) =
      ∑ m ∈ Finset.range (k + 1), (Nat.choose (N - m) (k - m) : ℝ) * t ^ (k - m) *
        elemSymmMatrix m A := by
  simpa using elemSymmMatrixR_add_smul_one hk A t

/-- Eigenvalue expansion of $S_k(A)$ for any real symmetric matrix $A$. -/
theorem elemSymmMatrix_eq_esymm_eigenvalues {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (k : ℕ) :
    elemSymmMatrix k A = (Finset.univ.powersetCard k).sum fun t ↦ t.prod hA.eigenvalues := by
  set s : Multiset ℝ := Finset.univ.val.map hA.eigenvalues
  have hcard : Multiset.card s = N := by simp [s]
  rw [← Finset.esymm_map_val]
  by_cases hkN : k ≤ N
  · rw [elemSymmMatrix_of_le hkN]
    have hpoly : A.charpoly = (s.map fun t : ℝ ↦ X - C t).prod := by
      rw [hA.charpoly_eq]; simp [s, Finset.prod_eq_multiset_prod, Function.comp_def]
    rw [hpoly, Multiset.prod_X_sub_C_coeff s (by omega), hcard, Nat.sub_sub_self hkN, ← mul_assoc,
      ← mul_pow]
    simp [s]
  · rw [elemSymmMatrix_of_gt (Nat.lt_of_not_ge hkN),
      Multiset.esymm_of_card_lt (by omega : Multiset.card s < k)]

end GeneratingPolynomial

/-! ### 2. Newton Tensors $T_m(A)$ and Differential Calculus of $S_k$ -/

section NewtonTensor

variable {N : ℕ}

/-- Recursive Newton tensor $T_m(A)$: $T_0(A) = I$, $T_{m+1}(A) = S_{m+1}(A) I - T_m(A) A$. -/
def kwNewtonTensor : ℕ → Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ
  | 0, _ => 1
  | m + 1, A => elemSymmMatrix (m + 1) A • 1 - kwNewtonTensor m A * A

@[simp, grind =]
theorem kwNewtonTensor_zero (A : Matrix (Fin N) (Fin N) ℝ) : kwNewtonTensor 0 A = 1 := (rfl)

@[simp, grind =]
theorem kwNewtonTensor_succ (m : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    kwNewtonTensor (m + 1) A = elemSymmMatrix (m + 1) A • 1 - kwNewtonTensor m A * A := (rfl)

theorem kwNewtonTensor_mul_comm (m : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    kwNewtonTensor m A * A = A * kwNewtonTensor m A := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [kwNewtonTensor_succ, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]

theorem kwNewtonTensor_isHermitian (m : ℕ) {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) :
    (kwNewtonTensor m A).IsHermitian := by
  induction m with
  | zero => exact Matrix.isHermitian_one
  | succ m ih =>
    rw [kwNewtonTensor_succ, Matrix.IsHermitian, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, hA, ih, kwNewtonTensor_mul_comm]

theorem kwNewtonTensor_eq_sum (m : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    kwNewtonTensor m A =
      ∑ j ∈ Finset.range (m + 1), ((-1 : ℝ) ^ (m - j) * elemSymmMatrix j A) • A ^ (m - j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [kwNewtonTensor_succ, ih, Finset.sum_mul, Finset.sum_range_succ _ (m + 1), Nat.sub_self,
      pow_zero, one_mul, pow_zero, sub_eq_add_neg, add_comm]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : m + 1 - j = (m - j) + 1 := by omega
    rw [hsub, pow_succ, pow_succ, Matrix.smul_mul, ← neg_smul]
    congr 1
    ring

theorem kwNewtonTensor_of_ge {m : ℕ} (hm : N ≤ m) (A : Matrix (Fin N) (Fin N) ℝ) :
    kwNewtonTensor m A = 0 := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [kwNewtonTensor_eq_sum]
    have hch := Matrix.aeval_self_charpoly A
    have hpoly : A.charpoly =
        ∑ j ∈ Finset.range (N + 1), C (A.charpoly.coeff j) * X ^ j :=
      Polynomial.as_sum_range_C_mul_X_pow' A.charpoly (by
        rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; exact Nat.lt_succ_self N)
    rw [hpoly, map_sum] at hch
    have hsum : ∑ j ∈ Finset.range (N + 1),
        ((-1 : ℝ) ^ (N - j) * elemSymmMatrix j A) • A ^ (N - j) =
        (-1 : ℝ) ^ N • ∑ i ∈ Finset.range (N + 1), (A.charpoly.coeff i) • A ^ i := by
      rw [Finset.smul_sum]
      refine Finset.sum_bij (fun j _ ↦ N - j)
        (fun j hj ↦ Finset.mem_range.mpr (by
          have := Finset.mem_range.mp hj; omega))
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          have := Finset.mem_range.mp hj₁
          have := Finset.mem_range.mp hj₂; omega)
        (fun i hi ↦ ⟨N - i, Finset.mem_range.mpr (by
          have := Finset.mem_range.mp hi; omega), by
          have := Finset.mem_range.mp hi; omega⟩)
        (fun j hj ↦ ?_)
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [elemSymmMatrix_of_le hjN, smul_smul]
      congr 1
      have hpow : (-1 : ℝ) ^ (N - j) * (-1 : ℝ) ^ j = (-1 : ℝ) ^ N := by
        rw [← pow_add, Nat.sub_add_cancel hjN]
      calc (-1 : ℝ) ^ (N - j) * ((-1 : ℝ) ^ j * A.charpoly.coeff (N - j))
          = ((-1 : ℝ) ^ (N - j) * (-1 : ℝ) ^ j) * A.charpoly.coeff (N - j) := by ring
        _ = (-1 : ℝ) ^ N * A.charpoly.coeff (N - j) := by rw [hpow]
    rw [hsum]
    have haeval : ∑ i ∈ Finset.range (N + 1), (A.charpoly.coeff i) • A ^ i = 0 := by
      simpa [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one] using hch
    rw [haeval, smul_zero]
  | succ m hm ih =>
    rw [kwNewtonTensor_succ, elemSymmMatrix_of_gt (by omega), zero_smul, ih, Matrix.zero_mul,
      sub_self]

theorem sum_smul_newtonTensor_mul_one_add_smul (A : Matrix (Fin N) (Fin N) ℝ) (s : ℝ) :
    (∑ m ∈ Finset.range N, s ^ m • kwNewtonTensor m A) * (1 + s • A) =
      (1 + s • A).det • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  rw [det_one_add_smul_eq, Finset.sum_smul]
  simp_rw [elemSymmMatrixR_real]
  rw [mul_add, Matrix.mul_one, Matrix.mul_smul, Finset.sum_mul, Finset.smul_sum]
  simp_rw [Matrix.smul_mul, smul_smul]
  cases N with
  | zero => exact Subsingleton.elim _ _
  | succ n =>
    rw [Finset.sum_range_succ' _ n, Finset.sum_range_succ _ n]
    have hsplit : ∑ k ∈ Finset.range n,
        s ^ (k + 1) • kwNewtonTensor (k + 1) A +
        ∑ k ∈ Finset.range n, (s * s ^ k) • (kwNewtonTensor k A * A) =
        ∑ k ∈ Finset.range n, (elemSymmMatrix (k + 1) A * s ^ (k + 1)) • (1 : Matrix _ _ ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [kwNewtonTensor_succ, smul_sub, smul_smul, pow_succ', mul_comm (elemSymmMatrix (k + 1) A)]
      abel
    have htop : (s * s ^ n) • (kwNewtonTensor n A * A) =
        (elemSymmMatrix (n + 1) A * s ^ (n + 1)) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
      have h0 : kwNewtonTensor (n + 1) A = 0 := kwNewtonTensor_of_ge le_rfl A
      rw [kwNewtonTensor_succ, sub_eq_zero] at h0
      rw [← h0, smul_smul, ← pow_succ', mul_comm (elemSymmMatrix (n + 1) A)]
    rw [Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ _ n]
    simp only [pow_zero, one_smul, kwNewtonTensor_zero, elemSymmMatrix_zero, mul_one]
    calc (∑ k ∈ Finset.range n, s ^ (k + 1) • kwNewtonTensor (k + 1) A + 1) +
          (∑ k ∈ Finset.range n, (s * s ^ k) • (kwNewtonTensor k A * A) +
            (s * s ^ n) • (kwNewtonTensor n A * A))
        = (∑ k ∈ Finset.range n, s ^ (k + 1) • kwNewtonTensor (k + 1) A +
            ∑ k ∈ Finset.range n, (s * s ^ k) • (kwNewtonTensor k A * A)) +
            (s * s ^ n) • (kwNewtonTensor n A * A) + 1 := by abel
      _ = ∑ k ∈ Finset.range n, (elemSymmMatrix (k + 1) A * s ^ (k + 1)) • 1 +
            (elemSymmMatrix (n + 1) A * s ^ (n + 1)) • 1 + 1 := by rw [hsplit, htop]

/-- Generating identity for Newton tensors:
$\sum_{m=0}^{N-1} s^m T_m(A) = \mathrm{adj}(I + s A)$ for all $s \in \mathbb{R}$. -/
theorem sum_smul_newtonTensor_eq_adjugate (A : Matrix (Fin N) (Fin N) ℝ) (s : ℝ) :
    ∑ m ∈ Finset.range N, s ^ m • kwNewtonTensor m A = (1 + s • A).adjugate := by
  have hcont_l : Continuous fun t : ℝ ↦ ∑ m ∈ Finset.range N, t ^ m • kwNewtonTensor m A :=
    continuous_finsetSum _ fun m _ ↦ (continuous_pow m).smul continuous_const
  have hcont_r : Continuous fun t : ℝ ↦ (1 + t • A).adjugate := by
    have hmat : Continuous fun t : ℝ ↦ (1 + t • A) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact Continuous.matrix_adjugate hmat
  have hpoly_ne : (1 + (X : ℝ[X]) • A.map C).det ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval 0) h0
    have h1 : Polynomial.eval 0 (1 + (X : ℝ[X]) • A.map C).det = (1 + (0 : ℝ) • A).det := by
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
      congr 1; ext i j
      by_cases hij : i = j <;> simp [hij, RingHom.mapMatrix_apply]
    rw [h1, zero_smul, add_zero, Matrix.det_one, Polynomial.eval_zero] at hev
    exact one_ne_zero hev
  have heq_on : ∀ t : ℝ, (1 + t • A).det ≠ 0 →
      ∑ m ∈ Finset.range N, t ^ m • kwNewtonTensor m A = (1 + t • A).adjugate := fun t hdet ↦ by
    have hinv : IsUnit (1 + t • A).det := isUnit_iff_ne_zero.mpr hdet
    have h1 := sum_smul_newtonTensor_mul_one_add_smul A t
    have h2 : (1 + t • A).adjugate * (1 + t • A) = (1 + t • A).det • 1 := Matrix.adjugate_mul _
    have hmul : (∑ m ∈ Finset.range N, t ^ m • kwNewtonTensor m A) * (1 + t • A) *
        (1 + t • A)⁻¹ = (1 + t • A).adjugate * (1 + t • A) * (1 + t • A)⁻¹ := by
      rw [h1, h2]
    rwa [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hinv,
      Matrix.mul_one, Matrix.mul_one] at hmul
  have hdense : Dense {t : ℝ | (1 + t • A).det ≠ 0} := by
    rw [Metric.dense_iff]
    intro x r hr
    set p : ℝ[X] := (1 + (X : ℝ[X]) • A.map C).det
    have hinf : (Metric.ball x r).Infinite := by
      have hsub : Set.Ioo (x - r) (x + r) ⊆ Metric.ball x r := fun y hy ↦ by
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [hy.1, hy.2]
      exact (Set.Ioo_infinite (by linarith)).mono hsub
    obtain ⟨y, hy_ball, hy_notroot⟩ := (hinf.sdiff p.roots.toFinset.finite_toSet).nonempty
    refine ⟨y, hy_ball, fun hdet0 ↦ hy_notroot ?_⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot]
    have hev : p.eval y = (1 + y • A).det := by
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
      congr 1; ext i j
      by_cases hij : i = j <;> simp [hij, RingHom.mapMatrix_apply] <;> ring
    rw [hev, hdet0]
  have hcl : IsClosed {t : ℝ |
      ∑ m ∈ Finset.range N, t ^ m • kwNewtonTensor m A = (1 + t • A).adjugate} :=
    isClosed_eq hcont_l hcont_r
  have hsub : closure {t : ℝ | (1 + t • A).det ≠ 0} ⊆
      {t : ℝ | ∑ m ∈ Finset.range N, t ^ m • kwNewtonTensor m A = (1 + t • A).adjugate} :=
    hcl.closure_subset_iff.mpr heq_on
  exact hsub (hdense s)

private lemma esymm_univ_succ_erase (i : Fin N) (f : Fin N → ℝ) (m : ℕ) :
    (Finset.univ.powersetCard (m + 1)).sum (fun t ↦ t.prod f) =
      ((Finset.univ.erase i).powersetCard (m + 1)).sum (fun t ↦ t.prod f) +
        f i * ((Finset.univ.erase i).powersetCard m).sum (fun t ↦ t.prod f) := by
  have hiu : insert i (Finset.univ.erase i) = Finset.univ := Finset.insert_erase (Finset.mem_univ i)
  have hnot : i ∉ Finset.univ.erase i := Finset.notMem_erase i _
  have hdisj : Disjoint ((Finset.univ.erase i).powersetCard (m + 1))
      (((Finset.univ.erase i).powersetCard m).image (insert i)) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    rw [Finset.mem_powersetCard] at ht1
    rcases Finset.mem_image.mp ht2 with ⟨u, _, rfl⟩
    exact hnot (ht1.1 (Finset.mem_insert_self i u))
  conv_lhs => rw [← hiu, Finset.powersetCard_succ_insert hnot]
  rw [Finset.sum_union hdisj]
  congr 1
  rw [Finset.sum_image, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hti : i ∉ t := fun hi ↦ hnot ((Finset.mem_powersetCard.mp ht).1 hi)
    exact Finset.prod_insert hti
  · intro t₁ ht₁ t₂ ht₂ heq
    have h1 : i ∉ t₁ := fun hi ↦ hnot ((Finset.mem_powersetCard.mp ht₁).1 hi)
    have h2 : i ∉ t₂ := fun hi ↦ hnot ((Finset.mem_powersetCard.mp ht₂).1 hi)
    have := congrArg (fun s ↦ s.erase i) heq
    simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this

/-- Eigenvector action of $T_m(A)$: for a real symmetric matrix $A$, the $i$-th eigenvector of $A$
is an eigenvector of $T_m(A)$ with eigenvalue $S_m(\lambda^{(i)})$ (the $m$-th elementary symmetric
polynomial of the remaining $N - 1$ eigenvalues). -/
theorem newtonTensor_mulVec_eigenvector {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    (m : ℕ) (i : Fin N) :
    kwNewtonTensor m A *ᵥ ⇑(hA.eigenvectorBasis i) =
      (((Finset.univ.erase i).powersetCard m).sum fun t ↦ t.prod hA.eigenvalues) •
        ⇑(hA.eigenvectorBasis i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [kwNewtonTensor_succ, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec, hA.mulVec_eigenvectorBasis i, Matrix.mulVec_smul, ih, smul_smul,
      ← sub_smul, elemSymmMatrix_eq_esymm_eigenvalues hA (m + 1),
      esymm_univ_succ_erase i hA.eigenvalues m, add_sub_cancel_right]

private lemma exists_vandermonde_left_inv (N : ℕ) :
    ∃ W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ,
      W * Matrix.vandermonde (fun i : Fin (N + 1) ↦ (i : ℝ)) = 1 := by
  set V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    Matrix.vandermonde (fun i : Fin (N + 1) ↦ (i : ℝ))
  have hV : IsUnit V.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
    intro i j hij
    exact Fin.ext (Nat.cast_injective hij)
  exact ⟨V⁻¹, Matrix.nonsing_inv_mul V hV⟩

private lemma elemSymmMatrix_eq_sum_det_one_add {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hW : W * Matrix.vandermonde (fun i : Fin (N + 1) ↦ (i : ℝ)) = 1)
    {k : ℕ} (hk : k ≤ N) (A : Matrix (Fin N) (Fin N) ℝ) :
    elemSymmMatrix k A =
      ∑ i : Fin (N + 1), W ⟨k, Nat.lt_succ_of_le hk⟩ i * (1 + (i : ℝ) • A).det := by
  let V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    Matrix.vandermonde (fun i : Fin (N + 1) ↦ (i : ℝ))
  let v : Fin (N + 1) → ℝ := fun j ↦ elemSymmMatrix j A
  have hVv : V *ᵥ v = fun i : Fin (N + 1) ↦ (1 + (i : ℝ) • A).det := by
    funext i
    rw [Matrix.mulVec, dotProduct, det_one_add_smul_eq, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [V, v, Matrix.vandermonde_apply, mul_comm]
  have hmul : (W * V) *ᵥ v = v := by rw [hW, Matrix.one_mulVec]
  have hval := congrFun hmul ⟨k, Nat.lt_succ_of_le hk⟩
  rw [← Matrix.mulVec_mulVec, hVv] at hval
  simpa [v, Matrix.mulVec, dotProduct] using hval.symm

/-- Smoothness of $A \mapsto S_k(A)$ on real $N \times N$ matrices. -/
theorem contDiff_elemSymmMatrix {r : WithTop ℕ∞} (k : ℕ) :
    ContDiff ℝ r (elemSymmMatrix (N := N) k) := by
  by_cases hk : k ≤ N
  · obtain ⟨W, hW⟩ := exists_vandermonde_left_inv N
    have hfun : elemSymmMatrix (N := N) k =
        fun A ↦ ∑ i : Fin (N + 1), W ⟨k, Nat.lt_succ_of_le hk⟩ i * (1 + (i : ℝ) • A).det :=
      funext fun A ↦ elemSymmMatrix_eq_sum_det_one_add hW hk A
    rw [hfun]
    refine ContDiff.sum fun i _ ↦ contDiff_const.mul ?_
    exact (Matrix.contDiff_det (𝕜 := ℝ) (n := Fin N)).comp
      (contDiff_const.add (contDiff_id.const_smul (i : ℝ)))
  · have hfun : elemSymmMatrix (N := N) k = fun _ ↦ 0 :=
      funext fun A ↦ elemSymmMatrix_of_gt (Nat.lt_of_not_ge hk) A
    rw [hfun]
    exact contDiff_const

/-- Smoothness of the Newton tensor map $A \mapsto T_m(A)$ on real $N \times N$ matrices. -/
theorem contDiff_newtonTensor {r : WithTop ℕ∞} (m : ℕ) :
    ContDiff ℝ r (kwNewtonTensor (N := N) m) := by
  induction m with
  | zero =>
    have h0 : kwNewtonTensor (N := N) 0 = fun _ ↦ 1 := funext fun _ ↦ kwNewtonTensor_zero _
    rw [h0]
    exact contDiff_const
  | succ m ih =>
    have hs : kwNewtonTensor (N := N) (m + 1) =
        fun A ↦ elemSymmMatrix (m + 1) A • (1 : Matrix (Fin N) (Fin N) ℝ) -
          kwNewtonTensor m A * A :=
      funext fun A ↦ kwNewtonTensor_succ m A
    rw [hs]
    exact ((contDiff_elemSymmMatrix (m + 1)).smul contDiff_const).sub (ih.mul contDiff_id)

/-- Continuous linear map $B \mapsto \mathrm{tr}(M B)$ on real $N \times N$ matrices. -/
def traceMulLeftCLM (M : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ →L[ℝ] ℝ :=
  ⟨{ toFun := fun B ↦ (M * B).trace
     map_add' := fun B₁ B₂ ↦ by rw [mul_add, Matrix.trace_add]
     map_smul' := fun c B ↦ by simp [Matrix.trace_smul] },
    (continuous_const.mul continuous_id).matrix_trace⟩

@[simp]
theorem traceMulLeftCLM_apply (M B : Matrix (Fin N) (Fin N) ℝ) :
    traceMulLeftCLM M B = (M * B).trace := (rfl)

/-- Fréchet derivative of $S_{m+1}$ at any matrix $A$:
$D S_{m+1}(A)[B] = \mathrm{tr}(T_m(A)\,B)$. -/
theorem hasFDerivAt_elemSymmMatrix (m : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    HasFDerivAt (elemSymmMatrix (m + 1)) (traceMulLeftCLM (kwNewtonTensor m A)) A := by
  by_cases hm : m + 1 ≤ N
  · obtain ⟨W, hW⟩ := exists_vandermonde_left_inv N
    let V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
      Matrix.vandermonde (fun i : Fin (N + 1) ↦ (i : ℝ))
    have hfun : elemSymmMatrix (N := N) (m + 1) =
        fun X ↦ ∑ i : Fin (N + 1), W ⟨m + 1, Nat.lt_succ_of_le hm⟩ i * (1 + (i : ℝ) • X).det :=
      funext fun X ↦ elemSymmMatrix_eq_sum_det_one_add hW hm X
    have hdet_deriv : ∀ i : Fin (N + 1),
        HasFDerivAt (fun X : Matrix (Fin N) (Fin N) ℝ ↦ (1 + (i : ℝ) • X).det)
          ((i : ℝ) • traceMulLeftCLM (1 + (i : ℝ) • A).adjugate) A := fun i ↦ by
      have haff : HasFDerivAt
          (fun X : Matrix (Fin N) (Fin N) ℝ ↦ (1 : Matrix (Fin N) (Fin N) ℝ) + (i : ℝ) • X)
          ((i : ℝ) • ContinuousLinearMap.id ℝ (Matrix (Fin N) (Fin N) ℝ)) A :=
        ((hasFDerivAt_id A).const_smul (i : ℝ)).const_add (1 : Matrix (Fin N) (Fin N) ℝ)
      have hcomp := (Matrix.differentiable_det (1 + (i : ℝ) • A)).hasFDerivAt.comp A haff
      refine hcomp.congr_fderiv ?_
      ext B
      change fderiv ℝ Matrix.det (1 + (i : ℝ) • A) ((i : ℝ) • B) =
        (i : ℝ) * ((1 + (i : ℝ) • A).adjugate * B).trace
      rw [Matrix.fderiv_det_apply_adjugate, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have hsum : HasFDerivAt (elemSymmMatrix (m + 1))
        (∑ i : Fin (N + 1), W ⟨m + 1, Nat.lt_succ_of_le hm⟩ i •
          ((i : ℝ) • traceMulLeftCLM (1 + (i : ℝ) • A).adjugate)) A := by
      rw [hfun]
      exact HasFDerivAt.fun_sum fun i _ ↦
        (hdet_deriv i).const_mul (W ⟨m + 1, Nat.lt_succ_of_le hm⟩ i)
    refine hsum.congr_fderiv ?_
    ext B
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, traceMulLeftCLM_apply]
    let g : Fin (N + 1) → ℝ := fun j ↦
      if h : (j : ℕ) = 0 then 0 else (kwNewtonTensor ((j : ℕ) - 1) A * B).trace
    have hterm : ∀ i : Fin (N + 1),
        (i : ℝ) * ((1 + (i : ℝ) • A).adjugate * B).trace =
          ∑ j : Fin (N + 1), V i j * g j := fun i ↦ by
      rw [← sum_smul_newtonTensor_eq_adjugate A (i : ℝ), Finset.sum_mul, Matrix.trace_sum,
        Finset.mul_sum, Fin.sum_univ_succ]
      simp only [Fin.val_zero, ↓reduceDIte, mul_zero, zero_add, g]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [V, Matrix.vandermonde_apply, Matrix.trace_smul, pow_succ', mul_assoc]
    calc ∑ i : Fin (N + 1),
            W ⟨m + 1, Nat.lt_succ_of_le hm⟩ i *
              ((i : ℝ) * ((1 + (i : ℝ) • A).adjugate * B).trace)
        = ∑ i : Fin (N + 1), W ⟨m + 1, Nat.lt_succ_of_le hm⟩ i *
            ∑ j : Fin (N + 1), V i j * g j := by
          refine Finset.sum_congr rfl fun i _ ↦ by rw [hterm i]
      _ = ∑ j : Fin (N + 1), (∑ i : Fin (N + 1), W ⟨m + 1, Nat.lt_succ_of_le hm⟩ i * V i j) *
            g j := by
          simp_rw [Finset.mul_sum, ← mul_assoc]
          rw [Finset.sum_comm]
          simp_rw [← Finset.sum_mul]
      _ = ∑ j : Fin (N + 1), (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
            ⟨m + 1, Nat.lt_succ_of_le hm⟩ j * g j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hij : (W * V) ⟨m + 1, Nat.lt_succ_of_le hm⟩ j =
              (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⟨m + 1, Nat.lt_succ_of_le hm⟩ j := by
            rw [hW]
          simpa [Matrix.mul_apply] using congrArg (· * g j) hij
      _ = g ⟨m + 1, Nat.lt_succ_of_le hm⟩ := by
          simp [Matrix.one_apply]
      _ = (kwNewtonTensor m A * B).trace := by
          simp [g]
  · have hge : N ≤ m := by omega
    have hfun : elemSymmMatrix (N := N) (m + 1) = fun _ ↦ 0 :=
      funext fun X ↦ elemSymmMatrix_of_gt (by omega) X
    have hT : traceMulLeftCLM (kwNewtonTensor m A) = 0 := by
      ext B
      simp [kwNewtonTensor_of_ge hge A]
    rw [hfun, hT]
    exact hasFDerivAt_const 0 A

/-- Directional derivative of $S_{m+1}$ along the affine line $t \mapsto A + t B$:
$\frac{d}{dt} S_{m+1}(A + t B) = \mathrm{tr}(T_m(A + t B)\,B)$. -/
theorem kw_hasDerivAt_elemSymm_add (m : ℕ) (A B : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ elemSymmMatrix (m + 1) (A + s • B))
      ((kwNewtonTensor m (A + t • B) * B).trace) t := by
  have hline := ((hasDerivAt_id t).smul_const B).const_add A
  rw [one_smul] at hline
  exact (hasFDerivAt_elemSymmMatrix m (A + t • B)).comp_hasDerivAt t hline

/-- Euler's homogeneous identity for Newton tensors:
$\mathrm{tr}(T_m(A)\,A) = (m + 1) S_{m+1}(A)$ for every matrix $A$. -/
theorem trace_newtonTensor_mul (m : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    (kwNewtonTensor m A * A).trace = ((m + 1 : ℕ) : ℝ) * elemSymmMatrix (m + 1) A := by
  have hline := (hasDerivAt_id (1 : ℝ)).smul_const A
  rw [one_smul] at hline
  have h1 : HasDerivAt (fun s : ℝ ↦ elemSymmMatrix (m + 1) (s • A))
      ((kwNewtonTensor m A * A).trace) (1 : ℝ) :=
    (hasFDerivAt_elemSymmMatrix m A).comp_hasDerivAt_of_eq (1 : ℝ) hline (one_smul ℝ A).symm
  have h2 : HasDerivAt (fun s : ℝ ↦ elemSymmMatrix (m + 1) (s • A))
      (((m + 1 : ℕ) : ℝ) * elemSymmMatrix (m + 1) A) (1 : ℝ) := by
    have hfun : (fun s : ℝ ↦ elemSymmMatrix (m + 1) (s • A)) =
        fun s ↦ s ^ (m + 1) * elemSymmMatrix (m + 1) A :=
      funext fun s ↦ kw_elemSymm_smul (m + 1) s A
    rw [hfun]
    simpa using (hasDerivAt_pow (m + 1) (1 : ℝ)).mul_const (elemSymmMatrix (m + 1) A)
  exact h1.unique h2

/-- Trace of the $m$-th Newton tensor: $\mathrm{tr}(T_m(A)) = (N - m) S_m(A)$. -/
theorem kw_trace_newtonTensor (m : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    (kwNewtonTensor m A).trace = ((N - m : ℕ) : ℝ) * elemSymmMatrix m A := by
  by_cases hm : m ≤ N
  · cases m with
    | zero => simp [Matrix.trace_one]
    | succ m =>
      rw [kwNewtonTensor_succ, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
        Fintype.card_fin, trace_newtonTensor_mul]
      have hcast : ((N - (m + 1) : ℕ) : ℝ) = (N : ℝ) - ((m + 1 : ℕ) : ℝ) :=
        Nat.cast_sub hm
      rw [hcast]
      ring
  · have hge : N ≤ m := by omega
    rw [kwNewtonTensor_of_ge hge A, Matrix.trace_zero, Nat.sub_eq_zero_of_le hge, Nat.cast_zero,
      zero_mul]

end NewtonTensor

/-! ### 3. Real-Rooted Polynomials, Newton–Maclaurin Inequalities, and Positivity of $T_{k-1}$ -/

section RealRootedAndNewton

/-- By Rolle's theorem, the formal derivative of a real polynomial that splits over $\mathbb{R}$
also splits over $\mathbb{R}$. -/
theorem splits_derivative_of_splits {p : ℝ[X]} (hp : p.Splits) : p.derivative.Splits := by
  by_cases hdeg : p.natDegree ≤ 1
  · exact Polynomial.Splits.of_natDegree_le_one (p.natDegree_derivative_le.trans (by omega))
  · have hgt : 1 < p.natDegree := Nat.lt_of_not_ge hdeg
    have hp0 : p ≠ 0 := fun h ↦ by simp [h] at hgt
    have hlead : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
    have hnd : p.derivative.natDegree = p.natDegree - 1 := by
      refine le_antisymm p.natDegree_derivative_le (Polynomial.le_natDegree_of_ne_zero ?_)
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (by omega)]
      have hcast : ((p.natDegree - 1 : ℕ) : ℝ) + 1 ≠ 0 := by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
        exact Nat.cast_ne_zero.mpr (by omega)
      exact mul_ne_zero hlead hcast
    have hcard_le : p.derivative.roots.card ≤ p.derivative.natDegree := Polynomial.card_roots' _
    have hrolle : p.roots.card ≤ p.derivative.roots.card + 1 :=
      Polynomial.card_roots_le_derivative p
    have hpcard : p.roots.card = p.natDegree := hp.natDegree_eq_card_roots.symm
    exact Polynomial.splits_iff_card_roots.mpr (by omega)

/-- Iterated formal derivatives preserve real-rootedness. -/
theorem splits_iterate_derivative_of_splits {p : ℝ[X]} (hp : p.Splits) (r : ℕ) :
    (Polynomial.derivative^[r] p).Splits := by
  induction r with
  | zero => exact hp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact splits_derivative_of_splits ih

private lemma eval_derivative_sq_sub_mul_second_derivative {q : ℕ} (c : ℝ) (r : Fin q → ℝ) (x : ℝ) :
    let h : ℝ[X] := C c * ∏ i : Fin q, (X - C (r i))
    (h.derivative.eval x) ^ 2 - h.eval x * h.derivative.derivative.eval x =
      c ^ 2 * ∑ i : Fin q, (∏ j ∈ Finset.univ.erase i, (x - r j)) ^ 2 := by
  intro h
  set p : Fin q → ℝ := fun i ↦ ∏ j ∈ Finset.univ.erase i, (x - r j)
  have hh : h.eval x = c * ∏ i : Fin q, (x - r i) := by
    simp [h, Polynomial.eval_prod]
  have hd1 : h.derivative = C c * ∑ i : Fin q, ∏ j ∈ Finset.univ.erase i, (X - C (r j)) := by
    simp [h, Polynomial.derivative_prod_finset]
  have hh1 : h.derivative.eval x = c * ∑ i : Fin q, p i := by
    rw [hd1, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by simp [p, Polynomial.eval_prod]
  have hd2 : h.derivative.derivative =
      C c * ∑ i : Fin q, ∑ k ∈ Finset.univ.erase i,
        ∏ j ∈ (Finset.univ.erase i).erase k, (X - C (r j)) := by
    rw [hd1, Polynomial.derivative_C_mul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Polynomial.derivative_prod_finset]
  have hh2 : h.derivative.derivative.eval x =
      c * ∑ i : Fin q, ∑ k ∈ Finset.univ.erase i,
        ∏ j ∈ (Finset.univ.erase i).erase k, (x - r j) := by
    rw [hd2, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ by simp [Polynomial.eval_prod]
  have hprod : ∀ i : Fin q, ∀ k ∈ Finset.univ.erase i,
      p i * p k = (∏ j : Fin q, (x - r j)) *
        ∏ j ∈ (Finset.univ.erase i).erase k, (x - r j) := fun i k hk ↦ by
    have h1 : p i = (x - r k) * ∏ j ∈ (Finset.univ.erase i).erase k, (x - r j) :=
      (Finset.mul_prod_erase (Finset.univ.erase i) (fun j ↦ x - r j) hk).symm
    have h2 : ∏ j : Fin q, (x - r j) = (x - r k) * p k :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ x - r j) (Finset.mem_univ k)).symm
    rw [h1, h2]
    ring
  have hsq : (∑ i : Fin q, p i) ^ 2 =
      (∑ i : Fin q, p i ^ 2) + (∏ j : Fin q, (x - r j)) *
        ∑ i : Fin q, ∑ k ∈ Finset.univ.erase i,
          ∏ j ∈ (Finset.univ.erase i).erase k, (x - r j) := by
    rw [sq, Finset.sum_mul]
    have hsplit : ∀ i : Fin q, p i * ∑ k : Fin q, p k =
        p i ^ 2 + ∑ k ∈ Finset.univ.erase i, p i * p k := fun i ↦ by
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
    rw [Finset.sum_congr rfl fun i _ ↦ hsplit i, Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ hprod i k hk
  rw [hh, hh1, hh2, mul_pow, hsq]
  ring

private lemma splits_eq_prod_fin {h : ℝ[X]} (hs : h.Splits) :
    ∃ r : Fin h.natDegree → ℝ, h = C h.leadingCoeff * ∏ i : Fin h.natDegree, (X - C (r i)) := by
  have hcard : h.roots.toList.length = h.natDegree := by
    rw [Multiset.length_toList, ← hs.natDegree_eq_card_roots]
  refine ⟨fun i ↦ h.roots.toList.get (Fin.cast hcard.symm i), ?_⟩
  conv_lhs => rw [hs.eq_prod_roots]
  congr 1
  conv_lhs => rw [← Multiset.coe_toList h.roots, Multiset.map_coe, Multiset.prod_coe]
  have hlist : (h.roots.toList.map fun a ↦ X - C a).prod =
      ∏ i : Fin h.roots.toList.length, (X - C (h.roots.toList.get i)) := by
    rw [← List.prod_ofFn]
    congr 1
    refine List.ext_get (by simp) fun n hn1 hn2 ↦ ?_
    simp
  rw [hlist]
  exact Finset.prod_equiv (finCongr hcard) (fun _ ↦ by simp) fun i _ ↦ by
    simp [finCongr_apply]

private lemma real_rooted_newton_core {h : ℝ[X]} (hs : h.Splits) (x : ℝ) :
    (h.natDegree : ℝ) * h.eval x * h.derivative.derivative.eval x ≤
      ((h.natDegree : ℝ) - 1) * (h.derivative.eval x) ^ 2 := by
  obtain ⟨r, hh_eq⟩ := splits_eq_prod_fin hs
  have hid := eval_derivative_sq_sub_mul_second_derivative h.leadingCoeff r x
  dsimp only at hid
  rw [← hh_eq] at hid
  set p : Fin h.natDegree → ℝ := fun i ↦ ∏ j ∈ Finset.univ.erase i, (x - r j)
  have hh1 : h.derivative.eval x = h.leadingCoeff * ∑ i : Fin h.natDegree, p i := by
    have hd1 : h.derivative = C h.leadingCoeff *
        ∑ i : Fin h.natDegree, ∏ j ∈ Finset.univ.erase i, (X - C (r j)) := by
      conv_lhs => rw [hh_eq]
      simp [Polynomial.derivative_prod_finset]
    rw [hd1, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by simp [p, Polynomial.eval_prod]
  have hcs : (∑ i : Fin h.natDegree, p i) ^ 2 ≤
      (h.natDegree : ℝ) * ∑ i : Fin h.natDegree, p i ^ 2 := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin h.natDegree))) (f := p))
  have hmul : (h.derivative.eval x) ^ 2 ≤
      (h.natDegree : ℝ) *
        ((h.derivative.eval x) ^ 2 - h.eval x * h.derivative.derivative.eval x) := by
    rw [hid, hh1, mul_pow]
    calc h.leadingCoeff ^ 2 * (∑ i : Fin h.natDegree, p i) ^ 2
        ≤ h.leadingCoeff ^ 2 * ((h.natDegree : ℝ) * ∑ i : Fin h.natDegree, p i ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (h.natDegree : ℝ) * (h.leadingCoeff ^ 2 * ∑ i : Fin h.natDegree, p i ^ 2) := by ring
  linarith

private lemma real_rooted_zero_of_deriv_eq_zero {h : ℝ[X]} (hs : h.Splits) (hq : 1 ≤ h.natDegree)
    {x : ℝ} (h1 : h.derivative.eval x = 0) (h2 : h.derivative.derivative.eval x = 0) :
    h.eval x = 0 := by
  have hh0 : h ≠ 0 := fun h0 ↦ by simp [h0] at hq
  obtain ⟨r, hh_eq⟩ := splits_eq_prod_fin hs
  have hid := eval_derivative_sq_sub_mul_second_derivative h.leadingCoeff r x
  dsimp only at hid
  rw [← hh_eq, h1, h2] at hid
  have hsum0 : ∑ i : Fin h.natDegree, (∏ j ∈ Finset.univ.erase i, (x - r j)) ^ 2 = 0 := by
    have hlead0 : h.leadingCoeff ^ 2 ≠ 0 := pow_ne_zero 2 (Polynomial.leadingCoeff_ne_zero.mpr hh0)
    have hprod0 : h.leadingCoeff ^ 2 *
        ∑ i : Fin h.natDegree, (∏ j ∈ Finset.univ.erase i, (x - r j)) ^ 2 = 0 := by linarith
    exact (mul_eq_zero.mp hprod0).resolve_left hlead0
  have hall0 : ∀ i : Fin h.natDegree, (∏ j ∈ Finset.univ.erase i, (x - r j)) ^ 2 = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
  have hp0 : ∏ j ∈ Finset.univ.erase (⟨0, hq⟩ : Fin h.natDegree), (x - r j) = 0 :=
    sq_eq_zero_iff.mp (hall0 ⟨0, hq⟩)
  conv_lhs => rw [hh_eq]
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  have hmul : ∏ j : Fin h.natDegree, (x - r j) =
      (x - r ⟨0, hq⟩) * ∏ j ∈ Finset.univ.erase (⟨0, hq⟩ : Fin h.natDegree), (x - r j) :=
    (Finset.mul_prod_erase Finset.univ (fun j ↦ x - r j) (Finset.mem_univ _)).symm
  simp [Polynomial.eval_sub, hmul, hp0]

/-- Elementary symmetric polynomial $S_k(v)$ of a vector $v : \mathrm{Fin}\,N \to \mathbb{R}$. -/
def esymmVec {N : ℕ} (k : ℕ) (v : Fin N → ℝ) : ℝ :=
  (Finset.univ.powersetCard k).sum fun t ↦ t.prod v

@[simp]
theorem esymmVec_zero {N : ℕ} (v : Fin N → ℝ) : esymmVec 0 v = 1 := by
  simp [esymmVec]

theorem esymmVec_of_gt {N k : ℕ} (hk : N < k) (v : Fin N → ℝ) : esymmVec k v = 0 := by
  rw [esymmVec, Finset.powersetCard_eq_empty.mpr (by simp [hk]), Finset.sum_empty]

theorem elemSymmMatrix_eq_esymmVec_eigenvalues {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (k : ℕ) :
    elemSymmMatrix k A = esymmVec k hA.eigenvalues :=
  elemSymmMatrix_eq_esymm_eigenvalues hA k

private lemma prod_X_add_C_coeff {N : ℕ} (v : Fin N → ℝ) {j : ℕ} (hj : j ≤ N) :
    (∏ i : Fin N, (X + C (v i))).coeff (N - j) = esymmVec j v := by
  set s : Multiset ℝ := Finset.univ.val.map fun i ↦ -v i
  have hcard : Multiset.card s = N := by simp [s]
  have hpoly : ∏ i : Fin N, (X + C (v i)) = (s.map fun a ↦ X - C a).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun i _ ↦ ?_
    simp [sub_neg_eq_add]
  rw [hpoly, Multiset.prod_X_sub_C_coeff s (by omega), hcard, Nat.sub_sub_self hj]
  have hes : s.esymm j = (-1 : ℝ) ^ j * esymmVec j v := by
    rw [Finset.esymm_map_val, esymmVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.prod_neg, (Finset.mem_powersetCard.mp ht).2]
  rw [hes, ← mul_assoc, ← mul_pow]
  simp

private lemma eval_iterate_derivative_zero_eq (p : ℝ[X]) (r : ℕ) :
    (Polynomial.derivative^[r] p).eval 0 = (r.factorial : ℝ) * p.coeff r := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self, nsmul_eq_mul]

private lemma iterate_derivative_prod_X_add_C_props {N j : ℕ} (hj1 : 1 ≤ j) (hjN : j < N)
    (v : Fin N → ℝ) :
    let P : ℝ[X] := ∏ i : Fin N, (X + C (v i))
    let r : ℕ := N - j - 1
    let h : ℝ[X] := Polynomial.derivative^[r] P
    h.Splits ∧ h.natDegree = j + 1 ∧
      h.eval 0 = (r.factorial : ℝ) * esymmVec (j + 1) v ∧
      h.derivative.eval 0 = ((r + 1).factorial : ℝ) * esymmVec j v ∧
      h.derivative.derivative.eval 0 = ((r + 2).factorial : ℝ) * esymmVec (j - 1) v := by
  intro P r h
  have hP_splits : P.Splits := by
    refine Polynomial.Splits.prod fun i _ ↦ ?_
    have : X + C (v i) = X - C (-v i) := by simp [sub_neg_eq_add]
    rw [this]
    exact Polynomial.Splits.X_sub_C _
  have hP_monic : P.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ ↦
    Polynomial.monic_X_add_C (v i)
  have hP_deg : P.natDegree = N := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_add_C (v i)]
    simp
  have hh_splits : h.Splits := splits_iterate_derivative_of_splits hP_splits r
  have hh_deg : h.natDegree = j + 1 := by
    have hle : h.natDegree ≤ j + 1 := by
      have h1 : ∀ m : ℕ, (Polynomial.derivative^[m] P).natDegree ≤ P.natDegree - m := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Function.iterate_succ_apply']
          exact (Polynomial.natDegree_derivative_le _).trans (by omega)
      have hrle := h1 r
      change h.natDegree ≤ P.natDegree - r at hrle
      omega
    refine le_antisymm hle (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [Polynomial.coeff_iterate_derivative]
    have hadd : j + 1 + r = N := by omega
    rw [hadd, ← hP_deg, Polynomial.coeff_natDegree, hP_monic.leadingCoeff, nsmul_eq_mul, mul_one]
    exact Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne'
  have he0 : h.eval 0 = (r.factorial : ℝ) * esymmVec (j + 1) v := by
    rw [eval_iterate_derivative_zero_eq]
    have hsub : r = N - (j + 1) := by omega
    rw [hsub, prod_X_add_C_coeff v (by omega)]
  have he1 : h.derivative.eval 0 = ((r + 1).factorial : ℝ) * esymmVec j v := by
    have : h.derivative = Polynomial.derivative^[r + 1] P :=
      (Function.iterate_succ_apply' Polynomial.derivative r P).symm
    rw [this, eval_iterate_derivative_zero_eq]
    have hsub : r + 1 = N - j := by omega
    rw [hsub, prod_X_add_C_coeff v (by omega)]
  have he2 : h.derivative.derivative.eval 0 = ((r + 2).factorial : ℝ) * esymmVec (j - 1) v := by
    have : h.derivative.derivative = Polynomial.derivative^[r + 2] P := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [this, eval_iterate_derivative_zero_eq]
    have hsub : r + 2 = N - (j - 1) := by omega
    rw [hsub, prod_X_add_C_coeff v (by omega)]
  exact ⟨hh_splits, hh_deg, he0, he1, he2⟩

/-- **Sharp Newton's inequality** for elementary symmetric polynomials of any real vector:
$j (N - j) S_j(v)^2 \ge (j + 1)(N - j + 1) S_{j-1}(v) S_{j+1}(v)$ for $1 \le j < N$. -/
theorem esymmVec_newton_ineq {N j : ℕ} (hj1 : 1 ≤ j) (hjN : j < N) (v : Fin N → ℝ) :
    ((j + 1 : ℕ) : ℝ) * ((N - j + 1 : ℕ) : ℝ) * esymmVec (j - 1) v * esymmVec (j + 1) v ≤
      (j : ℝ) * ((N - j : ℕ) : ℝ) * esymmVec j v ^ 2 := by
  obtain ⟨hs, hdeg, he0, he1, he2⟩ := iterate_derivative_prod_X_add_C_props hj1 hjN v
  set r : ℕ := N - j - 1
  have hcore := real_rooted_newton_core hs 0
  rw [hdeg, he0, he1, he2] at hcore
  have hr1 : r + 1 = N - j := by omega
  have hr2 : r + 2 = N - j + 1 := by omega
  have hfac1 : ((r + 1).factorial : ℝ) = ((N - j : ℕ) : ℝ) * (r.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, hr1]
  have hfac2 : ((r + 2).factorial : ℝ) =
      ((N - j + 1 : ℕ) : ℝ) * ((N - j : ℕ) : ℝ) * (r.factorial : ℝ) := by
    rw [show r + 2 = (r + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul, hfac1, hr2]
    ring
  have hpos : 0 < ((N - j : ℕ) : ℝ) * (r.factorial : ℝ) ^ 2 := by
    have h1 : (0 : ℝ) < ((N - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
    positivity
  have hkey : (((N - j : ℕ) : ℝ) * (r.factorial : ℝ) ^ 2) *
      (((j + 1 : ℕ) : ℝ) * ((N - j + 1 : ℕ) : ℝ) * esymmVec (j - 1) v * esymmVec (j + 1) v) ≤
      (((N - j : ℕ) : ℝ) * (r.factorial : ℝ) ^ 2) *
        ((j : ℝ) * ((N - j : ℕ) : ℝ) * esymmVec j v ^ 2) := by
    have hcast : ((j + 1 : ℕ) : ℝ) - 1 = (j : ℝ) := by push_cast; ring
    rw [hcast, hfac1, hfac2] at hcore
    linarith
  exact le_of_mul_le_mul_left hkey hpos

/-- Impossible-gap lemma for elementary symmetric polynomials: if $S_{j-1}(v) = S_j(v) = 0$
for some $1 \le j < N$, then $S_{j+1}(v) = 0$. -/
theorem esymmVec_eq_zero_of_prev_eq_zero {N j : ℕ} (hj1 : 1 ≤ j) (hjN : j < N) (v : Fin N → ℝ)
    (h0 : esymmVec (j - 1) v = 0) (h1 : esymmVec j v = 0) :
    esymmVec (j + 1) v = 0 := by
  obtain ⟨hs, hdeg, he0, he1, he2⟩ := iterate_derivative_prod_X_add_C_props hj1 hjN v
  set r : ℕ := N - j - 1
  have hz := real_rooted_zero_of_deriv_eq_zero hs (by omega) (by rw [he1, h1, mul_zero])
    (by rw [he2, h0, mul_zero])
  rw [he0] at hz
  exact (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))

/-- Normalized Newton inequality: with $e_j = S_j(v) / \binom{N}{j}$, we have
$e_{j-1} e_{j+1} \le e_j^2$ for all $1 \le j < N$. -/
theorem esymmVec_div_choose_newton {N j : ℕ} (hj1 : 1 ≤ j) (hjN : j < N) (v : Fin N → ℝ) :
    (esymmVec (j - 1) v / (Nat.choose N (j - 1) : ℝ)) *
        (esymmVec (j + 1) v / (Nat.choose N (j + 1) : ℝ)) ≤
      (esymmVec j v / (Nat.choose N j : ℝ)) ^ 2 := by
  have hc0 : (0 : ℝ) < (Nat.choose N (j - 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hc1 : (0 : ℝ) < (Nat.choose N j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hc2 : (0 : ℝ) < (Nat.choose N (j + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hrel1 : ((N - j + 1 : ℕ) : ℝ) * (Nat.choose N (j - 1) : ℝ) =
      (j : ℝ) * (Nat.choose N j : ℝ) := by
    have hnat : (N - (j - 1)) * Nat.choose N (j - 1) = j * Nat.choose N j := by
      have h := Nat.choose_succ_right_eq N (j - 1)
      rw [Nat.sub_add_cancel hj1] at h
      linarith
    have hsub : N - (j - 1) = N - j + 1 := by omega
    rw [hsub] at hnat
    exact_mod_cast hnat
  have hrel2 : ((N - j : ℕ) : ℝ) * (Nat.choose N j : ℝ) =
      ((j + 1 : ℕ) : ℝ) * (Nat.choose N (j + 1) : ℝ) := by
    have hnat : (N - j) * Nat.choose N j = (j + 1) * Nat.choose N (j + 1) := by
      have h := Nat.choose_succ_right_eq N j
      linarith
    exact_mod_cast hnat
  have hnewt := esymmVec_newton_ineq hj1 hjN v
  rw [div_mul_div_comm, div_pow, div_le_div_iff₀ (mul_pos hc0 hc2) (sq_pos_of_pos hc1)]
  have hpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) * ((N - j + 1 : ℕ) : ℝ) := by positivity
  refine le_of_mul_le_mul_left ?_ hpos
  calc ((j + 1 : ℕ) : ℝ) * ((N - j + 1 : ℕ) : ℝ) *
          (esymmVec (j - 1) v * esymmVec (j + 1) v * (Nat.choose N j : ℝ) ^ 2)
      = (((j + 1 : ℕ) : ℝ) * ((N - j + 1 : ℕ) : ℝ) * esymmVec (j - 1) v * esymmVec (j + 1) v) *
          (Nat.choose N j : ℝ) ^ 2 := by ring
    _ ≤ ((j : ℝ) * ((N - j : ℕ) : ℝ) * esymmVec j v ^ 2) * (Nat.choose N j : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hnewt (sq_nonneg _)
    _ = ((j : ℝ) * (Nat.choose N j : ℝ)) * (((N - j : ℕ) : ℝ) * (Nat.choose N j : ℝ)) *
          esymmVec j v ^ 2 := by ring
    _ = (((N - j + 1 : ℕ) : ℝ) * (Nat.choose N (j - 1) : ℝ)) *
          (((j + 1 : ℕ) : ℝ) * (Nat.choose N (j + 1) : ℝ)) * esymmVec j v ^ 2 := by
          rw [← hrel1, hrel2]
    _ = ((j + 1 : ℕ) : ℝ) * ((N - j + 1 : ℕ) : ℝ) *
          (esymmVec j v ^ 2 * ((Nat.choose N (j - 1) : ℝ) * (Nat.choose N (j + 1) : ℝ))) := by
          ring

/-- **Maclaurin's inequality**: if $S_m(v) \ge 0$ for all $1 \le m \le k$ ($k \le N$), then
$(S_{j+1}(v) / \binom{N}{j+1})^j \le (S_j(v) / \binom{N}{j})^{j+1}$ for all $j < k$. -/
theorem esymmVec_maclaurin {N k : ℕ} (hkN : k ≤ N) {v : Fin N → ℝ}
    (hv : ∀ m : ℕ, 1 ≤ m → m ≤ k → 0 ≤ esymmVec m v) {j : ℕ} (hjk : j < k) :
    (esymmVec (j + 1) v / (Nat.choose N (j + 1) : ℝ)) ^ j ≤
      (esymmVec j v / (Nat.choose N j : ℝ)) ^ (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj1 : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
    have hjN : j + 1 < N := by omega
    set e0 : ℝ := esymmVec j v / (Nat.choose N j : ℝ)
    set e1 : ℝ := esymmVec (j + 1) v / (Nat.choose N (j + 1) : ℝ)
    set e2 : ℝ := esymmVec (j + 2) v / (Nat.choose N (j + 2) : ℝ)
    have he0 : 0 ≤ e0 := by
      by_cases hj0 : j = 0
      · subst hj0; simp [e0]
      · exact div_nonneg (hv j (by omega) (by omega)) (Nat.cast_nonneg _)
    have he1 : 0 ≤ e1 := div_nonneg (hv (j + 1) hj1 (by omega)) (Nat.cast_nonneg _)
    have he2 : 0 ≤ e2 := div_nonneg (hv (j + 2) (by omega) (by omega)) (Nat.cast_nonneg _)
    have hnewt : e0 * e2 ≤ e1 ^ 2 := esymmVec_div_choose_newton hj1 hjN v
    have hih : e1 ^ j ≤ e0 ^ (j + 1) := ih (by omega)
    rcases eq_or_lt_of_le he1 with h10 | h1pos
    · have hS1 : esymmVec (j + 1) v = 0 := by
        have hc : (Nat.choose N (j + 1) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
        exact (div_eq_zero_iff.mp h10.symm).resolve_right hc
      have hS2 : esymmVec (j + 2) v = 0 := by
        by_contra hne
        have hpos2 : 0 < e2 := div_pos (lt_of_le_of_ne (hv (j + 2) (by omega) (by omega))
          (Ne.symm hne)) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
        have he0_le : e0 * e2 ≤ 0 := by rw [← h10] at hnewt; simpa using hnewt
        have he0_0 : e0 = 0 := le_antisymm (nonpos_of_mul_nonpos_left he0_le hpos2) he0
        have hS0 : esymmVec j v = 0 := by
          have hc : (Nat.choose N j : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
          exact (div_eq_zero_iff.mp he0_0).resolve_right hc
        exact hne (esymmVec_eq_zero_of_prev_eq_zero hj1 hjN v hS0 hS1)
      have he2_0 : e2 = 0 := by simp [e2, hS2]
      rw [he2_0, zero_pow (Nat.succ_ne_zero j)]
      exact pow_nonneg he1 _
    · have hpow : e1 ^ j * e2 ^ (j + 1) ≤ e1 ^ j * e1 ^ (j + 2) := by
        calc e1 ^ j * e2 ^ (j + 1)
            ≤ e0 ^ (j + 1) * e2 ^ (j + 1) :=
              mul_le_mul_of_nonneg_right hih (pow_nonneg he2 _)
          _ = (e0 * e2) ^ (j + 1) := (mul_pow e0 e2 (j + 1)).symm
          _ ≤ (e1 ^ 2) ^ (j + 1) := pow_le_pow_left₀ (mul_nonneg he0 he2) hnewt (j + 1)
          _ = e1 ^ j * e1 ^ (j + 2) := by rw [← pow_mul, ← pow_add]; congr 1; omega
      exact le_of_mul_le_mul_left hpow (pow_pos h1pos j)

/-- Open Gårding $k$-admissibility cone $\Gamma_k$: symmetric matrices $A$ with
$S_j(A) > 0$ for all $1 \le j \le k$. -/
def IsStrictKAdmKW {N : ℕ} (k : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  A.IsHermitian ∧ ∀ j : ℕ, 1 ≤ j → j ≤ k → 0 < elemSymmMatrix j A

@[simp, grind =]
theorem isStrictKAdmKW_iff {N : ℕ} (k : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    IsStrictKAdmKW k A ↔
      A.IsHermitian ∧ ∀ j : ℕ, 1 ≤ j → j ≤ k → 0 < elemSymmMatrix j A := Iff.rfl

theorem IsStrictKAdmKW.isKAdmissibleMatrix {N k : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsStrictKAdmKW k A) : IsKAdmissibleMatrix k A :=
  (isKAdmissibleMatrix_iff k A).mpr ⟨hA.1, fun j hj1 hjk ↦ (hA.2 j hj1 hjk).le⟩

theorem isStrictKAdmissibleMatrix_add_smul_one {N k : ℕ} (hkN : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsKAdmissibleMatrix k A) {t : ℝ} (ht : 0 < t) :
    IsStrictKAdmKW k (A + t • 1) := by
  rcases (isKAdmissibleMatrix_iff k A).mp hA with ⟨hHerm, hS⟩
  have hHerm' : (A + t • (1 : Matrix (Fin N) (Fin N) ℝ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial,
      Matrix.conjTranspose_one, hHerm]
  refine ⟨hHerm', fun j hj1 hjk ↦ ?_⟩
  rw [kw_elemSymm_add_smul_one (by omega : j ≤ N) A t]
  have hnonneg : ∀ m ∈ Finset.range (j + 1),
      0 ≤ (Nat.choose (N - m) (j - m) : ℝ) * t ^ (j - m) * elemSymmMatrix m A := fun m hm ↦ by
    have hmj : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hSm : 0 ≤ elemSymmMatrix m A := by
      by_cases hm0 : m = 0
      · subst hm0; simp
      · exact hS m (by omega) (by omega)
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht.le _)) hSm
  have h0pos : 0 < (Nat.choose (N - 0) (j - 0) : ℝ) * t ^ (j - 0) * elemSymmMatrix 0 A := by
    simp only [Nat.sub_zero, elemSymmMatrix_zero, mul_one]
    exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (pow_pos ht j)
  exact lt_of_lt_of_le h0pos
    (Finset.single_le_sum hnonneg (Finset.mem_range.mpr (Nat.succ_pos j)))

private lemma esymmVec_add_const {N : ℕ} {k : ℕ} (hk : k ≤ N) (v : Fin N → ℝ) (t : ℝ) :
    esymmVec k (fun i ↦ v i + t) =
      ∑ m ∈ Finset.range (k + 1), (Nat.choose (N - m) (k - m) : ℝ) * t ^ (k - m) *
        esymmVec m v := by
  have hshift : Matrix.diagonal v + t • (1 : Matrix (Fin N) (Fin N) ℝ) =
      Matrix.diagonal (fun i ↦ v i + t) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hdiag_esymm : ∀ (w : Fin N → ℝ) (m : ℕ),
      elemSymmMatrix m (Matrix.diagonal w) = esymmVec m w := fun w m ↦ by
    rw [elemSymmMatrix_eq_esymmVec_eigenvalues (Matrix.isHermitian_diagonal_of_self_adjoint w rfl)]
    have hcp1 : (Matrix.diagonal w).charpoly = ∏ i : Fin N, (X - C (w i)) :=
      Matrix.charpoly_diagonal w
    have hcp2 : (Matrix.diagonal w).charpoly =
        ∏ i : Fin N, (X - C ((Matrix.isHermitian_diagonal_of_self_adjoint w rfl).eigenvalues i)) :=
      (Matrix.isHermitian_diagonal_of_self_adjoint w rfl).charpoly_eq
    by_cases hm : m ≤ N
    · have h1 : ∀ u : Fin N → ℝ, (∏ i : Fin N, (X - C (u i))).coeff (N - m) =
          (-1 : ℝ) ^ m * esymmVec m u := fun u ↦ by
        set s : Multiset ℝ := Finset.univ.val.map u
        have hcard : Multiset.card s = N := by simp [s]
        have hp : ∏ i : Fin N, (X - C (u i)) = (s.map fun a ↦ X - C a).prod := by
          rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
        rw [hp, Multiset.prod_X_sub_C_coeff s (by omega), hcard, Nat.sub_sub_self hm,
          Finset.esymm_map_val]
        rfl
      have hcoef := congrArg (fun p : ℝ[X] ↦ p.coeff (N - m)) (hcp1.symm.trans hcp2)
      rw [h1 w, h1] at hcoef
      have hsign : (-1 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
      exact (mul_left_cancel₀ hsign hcoef).symm
    · rw [esymmVec_of_gt (Nat.lt_of_not_ge hm), esymmVec_of_gt (Nat.lt_of_not_ge hm)]
  have h := kw_elemSymm_add_smul_one hk (Matrix.diagonal v) t
  rw [hshift, hdiag_esymm] at h
  rw [h]
  refine Finset.sum_congr rfl fun m _ ↦ by rw [hdiag_esymm]

private lemma esymmErase_eq_esymmVec_succAbove {n : ℕ} (i : Fin (n + 1)) (v : Fin (n + 1) → ℝ)
    (m : ℕ) :
    ((Finset.univ.erase i).powersetCard m).sum (fun t ↦ t.prod v) =
      esymmVec m (v ∘ i.succAbove) := by
  have himg : (Finset.univ : Finset (Fin n)).map i.succAboveEmb = Finset.univ.erase i := by
    ext j
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.succAboveEmb_apply,
      Finset.mem_erase, and_true]
    exact Fin.exists_succAbove_eq_iff
  rw [esymmVec, ← himg, Finset.powersetCard_map, Finset.sum_map]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp [Finset.prod_map]

/-- Strict positivity of the deleted elementary symmetric polynomials $S_m(v^{(i)})$ ($m < k$)
for every strictly $k$-admissible vector $v \in \Gamma_k$. -/
theorem esymm_erase_pos_of_strict_admissible {N k : ℕ} (hkN : k ≤ N)
    {v : Fin N → ℝ} (hv : ∀ j : ℕ, 1 ≤ j → j ≤ k → 0 < esymmVec j v) (i : Fin N)
    {m : ℕ} (hm : m < k) :
    0 < ((Finset.univ.erase i).powersetCard m).sum fun t ↦ t.prod v := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [esymmErase_eq_esymmVec_succAbove]
    let f : ℕ → ℝ → ℝ := fun r t ↦ esymmVec r (fun a : Fin n ↦ v (i.succAbove a) + t)
    have hf_cont : ∀ r : ℕ, Continuous (f r) := fun r ↦ by
      refine continuous_finsetSum _ fun s _ ↦ continuous_finsetProd _ fun a _ ↦ ?_
      exact continuous_const.add continuous_id
    have hshift_pos : ∀ t : ℝ, 0 ≤ t → ∀ j : ℕ, 1 ≤ j → j ≤ k →
        0 < esymmVec j (fun a : Fin (n + 1) ↦ v a + t) := fun t ht j hj1 hjk ↦ by
      rw [esymmVec_add_const (by omega : j ≤ n + 1) v t]
      have hnonneg : ∀ r ∈ Finset.range (j + 1),
          0 ≤ (Nat.choose (n + 1 - r) (j - r) : ℝ) * t ^ (j - r) * esymmVec r v := fun r hr ↦ by
        have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hSr : 0 ≤ esymmVec r v := by
          by_cases hr0 : r = 0
          · subst hr0; simp
          · exact (hv r (by omega) (by omega)).le
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht _)) hSr
      have hjpos : 0 < (Nat.choose (n + 1 - j) (j - j) : ℝ) * t ^ (j - j) * esymmVec j v := by
        simpa using hv j hj1 hjk
      exact lt_of_lt_of_le hjpos
        (Finset.single_le_sum hnonneg (Finset.mem_range.mpr (Nat.lt_succ_self j)))
    set T : ℝ := 1 + ∑ a : Fin (n + 1), |v a|
    have hlarge : ∀ t : ℝ, T ≤ t → ∀ r : ℕ, r < k → 0 < f r t := fun t ht r hr ↦ by
      have hpos_entry : ∀ a : Fin n, 0 < v (i.succAbove a) + t := fun a ↦ by
        have hle : |v (i.succAbove a)| ≤ ∑ b : Fin (n + 1), |v b| :=
          Finset.single_le_sum (f := fun b : Fin (n + 1) ↦ |v b|)
            (fun b _ ↦ abs_nonneg _) (Finset.mem_univ (i.succAbove a))
        linarith [neg_abs_le (v (i.succAbove a))]
      have hnonemp : ((Finset.univ : Finset (Fin n)).powersetCard r).Nonempty := by
        rw [Finset.powersetCard_nonempty]
        simp only [Finset.card_univ, Fintype.card_fin]
        omega
      exact Finset.sum_pos (fun s _ ↦ Finset.prod_pos fun a _ ↦ hpos_entry a) hnonemp
    by_contra hnot
    push Not at hnot
    let E : Set ℝ := {t : ℝ | 0 ≤ t ∧ ∃ r < k, f r t ≤ 0}
    have h0E : (0 : ℝ) ∈ E := by
      refine ⟨le_rfl, m, hm, ?_⟩
      change esymmVec m (fun a : Fin n ↦ v (i.succAbove a) + 0) ≤ 0
      simpa [Function.comp_def] using hnot
    have hE_bdd : BddAbove E := ⟨T, fun t ht ↦ by
      by_contra hgt
      push Not at hgt
      rcases ht.2 with ⟨r, hr, hfr⟩
      exact not_lt_of_ge hfr (hlarge t hgt.le r hr)⟩
    set t₀ : ℝ := sSup E
    have ht₀_nonneg : 0 ≤ t₀ := le_csSup hE_bdd h0E
    have hE_closed : IsClosed E := by
      have hEq : E = Set.Ici (0 : ℝ) ∩ ⋃ r ∈ (Finset.range k : Set ℕ), {t : ℝ | f r t ≤ 0} := by
        ext t
        simp [E]
      rw [hEq]
      refine isClosed_Ici.inter
        ((Finset.finite_toSet (Finset.range k)).isClosed_biUnion fun r _ ↦ ?_)
      exact isClosed_le (hf_cont r) continuous_const
    have ht₀_mem : t₀ ∈ E := hE_closed.csSup_mem ⟨0, h0E⟩ hE_bdd
    have hall_nonneg : ∀ r < k, 0 ≤ f r t₀ := fun r hr ↦ by
      by_contra hlt
      push Not at hlt
      have hev : ∀ᶠ t in 𝓝 t₀, f r t < 0 := (hf_cont r).continuousAt.eventually (Iio_mem_nhds hlt)
      rcases Metric.mem_nhds_iff.mp hev with ⟨δ, hδ, hball⟩
      have hmem : t₀ + δ / 2 ∈ E := ⟨by linarith, r, hr, (hball (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
        linarith)).le⟩
      linarith [le_csSup hE_bdd hmem]
    rcases ht₀_mem.2 with ⟨r₀, hr₀, hfr₀_le⟩
    have hfr₀ : f r₀ t₀ = 0 := le_antisymm hfr₀_le (hall_nonneg r₀ hr₀)
    have hr₀_pos : 1 ≤ r₀ := by
      by_contra h0
      have hr0 : r₀ = 0 := by omega
      subst hr0
      simp [f] at hfr₀
    let w : Fin (n + 1) → ℝ := fun a ↦ v a + t₀
    have hw_pos : 0 < esymmVec (r₀ + 1) w := hshift_pos t₀ ht₀_nonneg (r₀ + 1) (by omega) (by omega)
    have herase : esymmVec (r₀ + 1) w = f (r₀ + 1) t₀ + w i * f r₀ t₀ := by
      rw [esymmVec, esymm_univ_succ_erase i w r₀, esymmErase_eq_esymmVec_succAbove,
        esymmErase_eq_esymmVec_succAbove]
      rfl
    have hnext_pos : 0 < f (r₀ + 1) t₀ := by
      rw [herase, hfr₀, mul_zero, add_zero] at hw_pos
      exact hw_pos
    by_cases hrn : r₀ < n
    · have hnewt := esymmVec_newton_ineq hr₀_pos hrn (fun a : Fin n ↦ v (i.succAbove a) + t₀)
      change ((r₀ + 1 : ℕ) : ℝ) * ((n - r₀ + 1 : ℕ) : ℝ) * f (r₀ - 1) t₀ * f (r₀ + 1) t₀ ≤
        (r₀ : ℝ) * ((n - r₀ : ℕ) : ℝ) * f r₀ t₀ ^ 2 at hnewt
      rw [hfr₀, sq, mul_zero, mul_zero] at hnewt
      have hcoef_pos : (0 : ℝ) < ((r₀ + 1 : ℕ) : ℝ) * ((n - r₀ + 1 : ℕ) : ℝ) := by positivity
      have hprev_le : f (r₀ - 1) t₀ ≤ 0 := by
        have hmul : (((r₀ + 1 : ℕ) : ℝ) * ((n - r₀ + 1 : ℕ) : ℝ) * f (r₀ + 1) t₀) *
            f (r₀ - 1) t₀ ≤ 0 := by linarith
        exact nonpos_of_mul_nonpos_right hmul (mul_pos hcoef_pos hnext_pos)
      have hprev_ge : 0 ≤ f (r₀ - 1) t₀ := hall_nonneg (r₀ - 1) (by omega)
      have hprev0 : f (r₀ - 1) t₀ = 0 := le_antisymm hprev_le hprev_ge
      have hnext0 : f (r₀ + 1) t₀ = 0 :=
        esymmVec_eq_zero_of_prev_eq_zero hr₀_pos hrn (fun a : Fin n ↦ v (i.succAbove a) + t₀)
          hprev0 hfr₀
      linarith
    · have hgt : n < r₀ + 1 := by omega
      have hnext0 : f (r₀ + 1) t₀ = 0 := esymmVec_of_gt hgt _
      linarith

/-- **Strict ellipticity of $T_m(A)$ on the open Gårding cone $\Gamma_k$**:
for $A \in \Gamma_k$ ($1 \le k \le N$) and $m < k$, $T_m(A)$ is strictly positive definite. -/
theorem newtonTensor_posDef_of_isStrictKAdmissible {N k : ℕ} (hkN : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsStrictKAdmKW k A) {m : ℕ} (hm : m < k) :
    ∀ ξ : Fin N → ℝ, ξ ≠ 0 → 0 < ξ ⬝ᵥ (kwNewtonTensor m A *ᵥ ξ) := by
  have hv : ∀ j : ℕ, 1 ≤ j → j ≤ k → 0 < esymmVec j hA.1.eigenvalues := fun j hj1 hjk ↦ by
    rw [← elemSymmMatrix_eq_esymmVec_eigenvalues hA.1 j]
    exact hA.2 j hj1 hjk
  have heig_pos : ∀ i : Fin N,
      0 < ((Finset.univ.erase i).powersetCard m).sum fun t ↦ t.prod hA.1.eigenvalues := fun i ↦
    esymm_erase_pos_of_strict_admissible hkN hv i hm
  let b := hA.1.eigenvectorBasis
  intro ξ hξ
  let x : EuclideanSpace ℝ (Fin N) := (WithLp.equiv 2 (Fin N → ℝ)).symm ξ
  have hx0 : x ≠ 0 := fun h ↦ hξ (by simpa [x] using congrArg (WithLp.equiv 2 (Fin N → ℝ)) h)
  let c : Fin N → ℝ := fun i ↦ inner ℝ (b i) x
  have hrepr : x = ∑ i : Fin N, c i • b i := (b.sum_repr' x).symm
  have hξeq : ξ = ∑ i : Fin N, c i • ⇑(b i) := by
    have h := congrArg (WithLp.equiv 2 (Fin N → ℝ)) hrepr
    simpa [x] using h
  have hmul : kwNewtonTensor m A *ᵥ ξ =
      ∑ i : Fin N, (c i *
        (((Finset.univ.erase i).powersetCard m).sum fun t ↦ t.prod hA.1.eigenvalues)) •
          ⇑(b i) := by
    rw [hξeq, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec_smul, newtonTensor_mulVec_eigenvector hA.1 m i, smul_smul]
  have hquad : ξ ⬝ᵥ (kwNewtonTensor m A *ᵥ ξ) =
      ∑ i : Fin N, (c i) ^ 2 *
        (((Finset.univ.erase i).powersetCard m).sum fun t ↦ t.prod hA.1.eigenvalues) := by
    rw [hmul, hξeq, sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dotProduct_sum]
    rw [Finset.sum_eq_single i]
    · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have horth : (⇑(b i) : Fin N → ℝ) ⬝ᵥ ⇑(b i) = 1 := by
        have h1 : inner ℝ (b i) (b i) = 1 := by
          rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
        exact h1
      rw [horth, mul_one]; ring
    · intro j _ hji
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have horth : (⇑(b i) : Fin N → ℝ) ⬝ᵥ ⇑(b j) = 0 := by
        have h0 : inner ℝ (b j) (b i) = 0 := b.orthonormal.2 hji
        simpa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using h0
      rw [horth, mul_zero, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hquad]
  have hex : ∃ i : Fin N, c i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hx0
    rw [hrepr]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hall i, zero_smul]
  rcases hex with ⟨i₀, hi₀⟩
  have hterm_pos : 0 < (c i₀) ^ 2 *
      (((Finset.univ.erase i₀).powersetCard m).sum fun t ↦ t.prod hA.1.eigenvalues) :=
    mul_pos (sq_pos_of_ne_zero hi₀) (heig_pos i₀)
  exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum
    (fun i _ ↦ mul_nonneg (sq_nonneg _) (heig_pos i).le) (Finset.mem_univ i₀))

/-- **Positive semidefiniteness of $T_m(A)$ on the closed Gårding cone $\overline{\Gamma}_k$**:
for $A \in \overline{\Gamma}_k$ ($1 \le k \le N$) and $m < k$, $T_m(A) \succeq 0$. -/
theorem newtonTensor_posSemidef_of_isKAdmissible {N k : ℕ} (hkN : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsKAdmissibleMatrix k A) {m : ℕ} (hm : m < k) :
    ∀ ξ : Fin N → ℝ, 0 ≤ ξ ⬝ᵥ (kwNewtonTensor m A *ᵥ ξ) := by
  intro ξ
  by_cases hξ : ξ = 0
  · subst hξ; simp
  have hline : Continuous fun t : ℝ ↦ A + t • (1 : Matrix (Fin N) (Fin N) ℝ) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hT : Continuous fun t : ℝ ↦ kwNewtonTensor m (A + t • (1 : Matrix (Fin N) (Fin N) ℝ)) :=
    (contDiff_newtonTensor (r := (0 : WithTop ℕ∞)) m).continuous.comp hline
  have hcont : Continuous fun t : ℝ ↦ ξ ⬝ᵥ (kwNewtonTensor m (A + t • 1) *ᵥ ξ) := by
    simp only [dotProduct, Matrix.mulVec]
    refine continuous_finsetSum _ fun i _ ↦ continuous_const.mul ?_
    refine continuous_finsetSum _ fun j _ ↦ ?_
    exact (((continuous_apply j).comp ((continuous_apply i).comp hT)).mul continuous_const)
  have hpos : ∀ t : ℝ, 0 < t → 0 ≤ ξ ⬝ᵥ (kwNewtonTensor m (A + t • 1) *ᵥ ξ) := fun t ht ↦
    (newtonTensor_posDef_of_isStrictKAdmissible hkN
      (isStrictKAdmissibleMatrix_add_smul_one hkN hA ht) hm ξ hξ).le
  have htend : Filter.Tendsto (fun t : ℝ ↦ ξ ⬝ᵥ (kwNewtonTensor m (A + t • 1) *ᵥ ξ))
      (𝓝[>] (0 : ℝ)) (𝓝 (ξ ⬝ᵥ (kwNewtonTensor m A *ᵥ ξ))) := by
    have h0 := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa [zero_smul, add_zero] using h0
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun t ht ↦ hpos t ht)

end RealRootedAndNewton

end TauCeti.PDE
