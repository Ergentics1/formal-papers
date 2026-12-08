module

public import PaperLib.Combinatorics.SymmetricFunction.Omega
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

import PaperLib.Combinatorics.SymmetricFunction.SkewJacobiTrudi
import PaperLib.Combinatorics.SymmetricFunction.StablePieri
import Mathlib.Algebra.Ring.NegOnePow
import TauCeti.Combinatorics.Young.BoxShuffle
import TauCeti.Combinatorics.Young.Corner
import TauCeti.LinearAlgebra.Matrix.Determinant.ComplementaryMinor
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.DualJacobiTrudi

/-!
# Koike–Terada Universal Classical Characters and Toeplitz Folding Duality

Over any commutative ring `R`, this module introduces the integer-indexed complete homogeneous and
elementary symmetric function generators `hsymmZ` and `esymmZ` in `TauCeti.SymmetricFunction R`
(vanishing in negative degrees and equal to `1` in degree `0`), establishes the stable straight and
skew Jacobi–Trudi and dual Jacobi–Trudi formulas in `TauCeti.SymmetricFunction R`, and constructs
Koike and Terada's universal orthogonal, symplectic, and odd-orthogonal characters
`univOrthogonal` ($\mathrm{o}_\lambda$), `univSymplectic` ($\mathrm{sp}_\lambda$),
`univOddOrthogonal` ($\mathrm{so}_\lambda$), and `univOddOrthogonalMinus` ($\mathrm{so}^-_\lambda$).

Using unitriangular Toeplitz folding and Jacobi's complementary-minor theorem along
`YoungDiagram.boxShufflePerm`, we prove row-bound stabilization for all `n ≥ lam.colLen 0`, the
dual elementary-symmetric determinantal formulas for all `m ≥ lam.rowLen 0`, duality under the
fundamental involution `omega` and the graded sign automorphism `degreeSignAlgEquiv`, top-degree
agreement with the Schur function `stableSchur R (shapePartition lam)`, non-vanishing over every
nontrivial commutative ring, and distinctness of $\mathrm{so}^-_\lambda$ from
$\pm \mathrm{so}_\lambda$ whenever $\lambda \ne \bot$ and $(2 : R) \ne 0$.

## Main declarations

- `TauCeti.SymmetricFunction.hsymmZ`, `TauCeti.SymmetricFunction.esymmZ`,
  `TauCeti.SymmetricFunction.of_stableSchur_shapePartition_eq_det_hsymmZ`,
  `TauCeti.SymmetricFunction.of_stableSchur_shapePartition_eq_det_esymmZ`,
  `TauCeti.SymmetricFunction.of_stableSkewSchur_eq_det_hsymmZ`,
  `TauCeti.SymmetricFunction.of_stableSkewSchur_eq_det_esymmZ`
- `TauCeti.SymmetricFunction.univOrthogonalMatrix`,
  `TauCeti.SymmetricFunction.univSymplecticMatrix`,
  `TauCeti.SymmetricFunction.univOddOrthogonalMatrix`,
  `TauCeti.SymmetricFunction.univOddOrthogonalMinusMatrix`,
  `TauCeti.SymmetricFunction.univOrthogonal`, `TauCeti.SymmetricFunction.univSymplectic`,
  `TauCeti.SymmetricFunction.univOddOrthogonal`, `TauCeti.SymmetricFunction.univOddOrthogonalMinus`
- `TauCeti.SymmetricFunction.univOrthogonal_eq_det`,
  `TauCeti.SymmetricFunction.univSymplectic_eq_det`,
  `TauCeti.SymmetricFunction.univOddOrthogonal_eq_det`,
  `TauCeti.SymmetricFunction.univOddOrthogonalMinus_eq_det`,
  `TauCeti.SymmetricFunction.two_mul_univSymplectic_eq_det`,
  `TauCeti.SymmetricFunction.univSymplectic_eq_det_esymmZ`,
  `TauCeti.SymmetricFunction.univOrthogonal_eq_det_esymmZ`,
  `TauCeti.SymmetricFunction.two_mul_univOrthogonal_eq_det_esymmZ`,
  `TauCeti.SymmetricFunction.univOddOrthogonal_eq_det_esymmZ`,
  `TauCeti.SymmetricFunction.univOddOrthogonalMinus_eq_det_esymmZ`
- `TauCeti.SymmetricFunction.omega_univOrthogonal`,
  `TauCeti.SymmetricFunction.omega_univSymplectic`,
  `TauCeti.SymmetricFunction.omega_univOddOrthogonal`,
  `TauCeti.SymmetricFunction.omega_univOddOrthogonalMinus`,
  `TauCeti.SymmetricFunction.univOddOrthogonalMinus_eq_degreeSignAlgEquiv`,
  `TauCeti.SymmetricFunction.univOrthogonal_apply_card`,
  `TauCeti.SymmetricFunction.univSymplectic_apply_card`,
  `TauCeti.SymmetricFunction.univOddOrthogonal_apply_card`,
  `TauCeti.SymmetricFunction.univOddOrthogonalMinus_apply_card`,
  `TauCeti.SymmetricFunction.univOrthogonal_ne_zero`,
  `TauCeti.SymmetricFunction.univSymplectic_ne_zero`,
  `TauCeti.SymmetricFunction.univOddOrthogonal_ne_zero`,
  `TauCeti.SymmetricFunction.univOddOrthogonalMinus_ne_zero`,
  `TauCeti.SymmetricFunction.univOddOrthogonalMinus_ne_univOddOrthogonal`,
  `TauCeti.SymmetricFunction.univOddOrthogonalMinus_ne_neg_univOddOrthogonal`
-/

public section

namespace YoungDiagram

/-- Scoped decidable equality on `YoungDiagram` via equality of finite cell sets. -/
scoped instance instUniversalCharacterDecidableEqYoungDiagram : DecidableEq YoungDiagram :=
  fun μ ν ↦ decidable_of_iff (μ.cells = ν.cells)
    ⟨fun h ↦ by cases μ; cases ν; congr, congrArg YoungDiagram.cells⟩

/-- Scoped decidable containment `μ ≤ ν` on `YoungDiagram` via inclusion of finite cell sets. -/
scoped instance instUniversalCharacterDecidableLEYoungDiagram : DecidableLE YoungDiagram :=
  fun μ ν ↦ decidable_of_iff (μ.cells ⊆ ν.cells) YoungDiagram.cells_subset_iff

end YoungDiagram

namespace TauCeti.SymmetricFunction

open TauCeti DirectSum Finset Matrix
open scoped YoungDiagram
open YoungDiagram (ofPartition card_ofPartition)

/-! ### 1. Integer-indexed generators `hsymmZ` and `esymmZ` and stable Jacobi–Trudi formulas -/

section IntegerGenerators
variable (R : Type*) [CommRing R]

/-- **Integer-indexed complete homogeneous symmetric function** $h_m \in \Lambda_R$: equal to the
degree-$m$ generator $h_m$ for $m \ge 0$ (with $h_0 = 1$) and $0$ for $m < 0$. -/
noncomputable def hsymmZ (m : ℤ) : SymmetricFunction R :=
  if 0 ≤ m then DirectSum.of _ m.toNat (stableHsymm R m.toNat) else 0

/-- Definitional expansion of `hsymmZ`. -/
theorem hsymmZ_def (m : ℤ) :
    hsymmZ R m = if 0 ≤ m then DirectSum.of _ m.toNat (stableHsymm R m.toNat) else 0 := (rfl)

/-- **Integer-indexed elementary symmetric function** $e_m \in \Lambda_R$: equal to the
degree-$m$ generator $e_m$ for $m \ge 0$ (with $e_0 = 1$) and $0$ for $m < 0$. -/
noncomputable def esymmZ (m : ℤ) : SymmetricFunction R :=
  if 0 ≤ m then DirectSum.of _ m.toNat (stableEsymm R m.toNat) else 0

/-- Definitional expansion of `esymmZ`. -/
theorem esymmZ_def (m : ℤ) :
    esymmZ R m = if 0 ≤ m then DirectSum.of _ m.toNat (stableEsymm R m.toNat) else 0 := (rfl)

variable {R}

/-- For $0 \le m$, `hsymmZ R m` is the homogeneous generator of degree `m.toNat`. -/
theorem hsymmZ_of_nonneg {m : ℤ} (hm : 0 ≤ m) :
    hsymmZ R m = DirectSum.of _ m.toNat (stableHsymm R m.toNat) := by
  rw [hsymmZ_def, ite_eq_left hm]

@[simp, grind =] theorem hsymmZ_zero : hsymmZ R 0 = 1 := by
  rw [hsymmZ_def, ite_eq_left le_rfl, Int.toNat_zero, stableHsymm_zero, of_stableSymmetricOne]

@[simp, grind =] theorem hsymmZ_of_neg {m : ℤ} (hm : m < 0) : hsymmZ R m = 0 := by
  rw [hsymmZ_def, ite_eq_right (not_le.mpr hm)]

@[simp, grind =] theorem hsymmZ_natCast (n : ℕ) :
    hsymmZ R (n : ℤ) = DirectSum.of _ n (stableHsymm R n) := by
  rw [hsymmZ_def, ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast]

/-- Specializing `hsymmZ R m` to $d$ variables yields `hsymmInt (Fin d) R m`. -/
@[simp, grind =] theorem specialization_hsymmZ (d : ℕ) (m : ℤ) :
    specialization R d (hsymmZ R m) = TauCeti.hsymmInt (Fin d) R m := by
  by_cases hm : 0 ≤ m
  · rw [hsymmZ_of_nonneg hm, specialization_of, coe_stableSymmetricProj_stableHsymm,
      TauCeti.hsymmInt_of_nonneg hm]
  · rw [hsymmZ_of_neg (not_le.mp hm), map_zero, TauCeti.hsymmInt_of_neg (not_le.mp hm)]

/-- For $0 \le m$, `esymmZ R m` is the homogeneous generator of degree `m.toNat`. -/
theorem esymmZ_of_nonneg {m : ℤ} (hm : 0 ≤ m) :
    esymmZ R m = DirectSum.of _ m.toNat (stableEsymm R m.toNat) := by
  rw [esymmZ_def, ite_eq_left hm]

@[simp, grind =] theorem esymmZ_zero : esymmZ R 0 = 1 := by
  rw [esymmZ_def, ite_eq_left le_rfl, Int.toNat_zero, stableEsymm_zero, of_stableSymmetricOne]

@[simp, grind =] theorem esymmZ_of_neg {m : ℤ} (hm : m < 0) : esymmZ R m = 0 := by
  rw [esymmZ_def, ite_eq_right (not_le.mpr hm)]

@[simp, grind =] theorem esymmZ_natCast (n : ℕ) :
    esymmZ R (n : ℤ) = DirectSum.of _ n (stableEsymm R n) := by
  rw [esymmZ_def, ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast]

/-- Specializing `esymmZ R m` to $d$ variables yields `esymmInt (Fin d) R m`. -/
@[simp, grind =] theorem specialization_esymmZ (d : ℕ) (m : ℤ) :
    specialization R d (esymmZ R m) = TauCeti.esymmInt (Fin d) R m := by
  by_cases hm : 0 ≤ m
  · rw [esymmZ_of_nonneg hm, specialization_of, coe_stableSymmetricProj_stableEsymm,
      TauCeti.esymmInt_of_nonneg hm]
  · rw [esymmZ_of_neg (not_le.mp hm), map_zero, TauCeti.esymmInt_of_neg (not_le.mp hm)]

/-- The fundamental involution $\omega$ sends $h_m$ to $e_m$ for every $m \in \mathbb{Z}$. -/
@[simp, grind =] theorem omega_hsymmZ (m : ℤ) : omega R (hsymmZ R m) = esymmZ R m := by
  by_cases hm : 0 ≤ m
  · rw [hsymmZ_of_nonneg hm, esymmZ_of_nonneg hm, omega_of_stableHsymm]
  · rw [hsymmZ_of_neg (not_le.mp hm), esymmZ_of_neg (not_le.mp hm), map_zero]

/-- The fundamental involution $\omega$ sends $e_m$ to $h_m$ for every $m \in \mathbb{Z}$. -/
@[simp, grind =] theorem omega_esymmZ (m : ℤ) : omega R (esymmZ R m) = hsymmZ R m := by
  rw [← omega_hsymmZ, omega_omega]

/-- The graded sign automorphism scales `hsymmZ R m` by $(-1)^{|m|}$. -/
@[simp, grind =] theorem degreeSignAlgEquiv_hsymmZ (m : ℤ) :
    degreeSignAlgEquiv R (hsymmZ R m) = (-1 : SymmetricFunction R) ^ m.natAbs * hsymmZ R m := by
  by_cases hm : 0 ≤ m
  · rw [hsymmZ_of_nonneg hm, degreeSignAlgEquiv_of, show m.toNat = m.natAbs by omega,
      Algebra.smul_def, map_pow, map_neg, map_one]
  · rw [hsymmZ_of_neg (not_le.mp hm), map_zero, mul_zero]

/-- The graded sign automorphism scales `esymmZ R m` by $(-1)^{|m|}$. -/
@[simp, grind =] theorem degreeSignAlgEquiv_esymmZ (m : ℤ) :
    degreeSignAlgEquiv R (esymmZ R m) = (-1 : SymmetricFunction R) ^ m.natAbs * esymmZ R m := by
  by_cases hm : 0 ≤ m
  · rw [esymmZ_of_nonneg hm, degreeSignAlgEquiv_of, show m.toNat = m.natAbs by omega,
      Algebra.smul_def, map_pow, map_neg, map_one]
  · rw [esymmZ_of_neg (not_le.mp hm), map_zero, mul_zero]

/-- **Stable Jacobi–Trudi formula** in $\Lambda_R$ for a Young diagram $\lambda$: for every
$r \ge \ell(\lambda)$, $s_\lambda = \det_{0 \le i, j < r}(h_{\lambda_i - i + j})$. -/
theorem of_stableSchur_shapePartition_eq_det_hsymmZ (lam : YoungDiagram) {r : ℕ}
    (hr : lam.colLen 0 ≤ r) :
    (DirectSum.of _ lam.card (stableSchur R (shapePartition lam)) : SymmetricFunction R) =
      (Matrix.of fun i j : Fin r ↦ hsymmZ R ((lam.rowLen i : ℤ) - i + j)).det :=
  ext_specialization fun d ↦ by
    rw [specialization_of, coe_stableSymmetricProj_stableSchur, schurPoly_fin_shapePartition,
      diagramSchurPoly_eq_det_hsymmInt d lam hr, AlgHom.map_det]
    congr 1; ext i j : 1
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, specialization_hsymmZ]

/-- **Stable Jacobi–Trudi formula** in $\Lambda_R$ for a partition $\lambda \vdash n$. -/
theorem of_stableSchur_eq_det_hsymmZ {n : ℕ} (lam : n.Partition) {r : ℕ}
    (hr : lam.parts.card ≤ r) :
    (DirectSum.of _ n (stableSchur R lam) : SymmetricFunction R) =
      (Matrix.of fun i j : Fin r ↦ hsymmZ R (((ofPartition lam).rowLen i : ℤ) - i + j)).det :=
  ext_specialization fun d ↦ by
    rw [specialization_of, coe_stableSymmetricProj_stableSchur, schurPoly_eq_det_hsymmInt lam hr,
      AlgHom.map_det]
    congr 1; ext i j : 1
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, specialization_hsymmZ]

/-- **Stable dual Jacobi–Trudi formula** in $\Lambda_R$ for a Young diagram $\lambda$: for every
$r \ge \lambda_0$, $s_\lambda = \det_{0 \le i, j < r}(e_{\lambda'_i - i + j})$. -/
theorem of_stableSchur_shapePartition_eq_det_esymmZ (lam : YoungDiagram) {r : ℕ}
    (hr : lam.rowLen 0 ≤ r) :
    (DirectSum.of _ lam.card (stableSchur R (shapePartition lam)) : SymmetricFunction R) =
      (Matrix.of fun i j : Fin r ↦ esymmZ R ((lam.colLen i : ℤ) - i + j)).det :=
  ext_specialization fun d ↦ by
    rw [specialization_of, coe_stableSymmetricProj_stableSchur, schurPoly_fin_shapePartition,
      diagramSchurPoly_eq_det_esymmInt d lam hr, AlgHom.map_det]
    congr 1; ext i j : 1
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, specialization_esymmZ]

/-- **Stable dual Jacobi–Trudi formula** in $\Lambda_R$ for a partition $\lambda \vdash n$. -/
theorem of_stableSchur_eq_det_esymmZ {n : ℕ} (lam : n.Partition) {r : ℕ}
    (hr : (ofPartition lam).rowLen 0 ≤ r) :
    (DirectSum.of _ n (stableSchur R lam) : SymmetricFunction R) =
      (Matrix.of fun i j : Fin r ↦ esymmZ R (((ofPartition lam).colLen i : ℤ) - i + j)).det :=
  ext_specialization fun d ↦ by
    rw [specialization_of, coe_stableSymmetricProj_stableSchur, lam.schurPoly_eq_det_esymmInt hr,
      AlgHom.map_det]
    congr 1; ext i j : 1
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, specialization_esymmZ]

/-- **Stable skew Jacobi–Trudi formula** in $\Lambda_R$: for any Young diagrams `inner` and `outer`
and any $r$ with `inner.colLen 0 ≤ r` and `outer.colLen 0 ≤ r`,
$s_{\mathrm{outer}/\mathrm{inner}} =
\det_{0 \le i, j < r}(h_{\mathrm{outer}_i - i - (\mathrm{inner}_j - j)})$. -/
theorem of_stableSkewSchur_eq_det_hsymmZ (inner outer : YoungDiagram) {r : ℕ}
    (hinner : inner.colLen 0 ≤ r) (houter : outer.colLen 0 ≤ r) :
    (DirectSum.of _ (outer.card - inner.card) (stableSkewSchur R inner outer) :
        SymmetricFunction R) =
      (Matrix.of fun i j : Fin r ↦
        hsymmZ R ((outer.rowLen i : ℤ) - i - ((inner.rowLen j : ℤ) - j))).det :=
  ext_specialization fun d ↦ by
    rw [specialization_of_stableSkewSchur, skewSchurPoly_eq_det_hsymmInt d R inner outer hinner
      houter, AlgHom.map_det]
    congr 1; ext i j : 1
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, specialization_hsymmZ]

/-- **Stable skew Jacobi–Trudi formula** in $\Lambda_R$ for `inner ≤ outer`. -/
theorem of_stableSkewSchur_eq_det_hsymmZ_of_le {inner outer : YoungDiagram} (hle : inner ≤ outer)
    {r : ℕ} (houter : outer.colLen 0 ≤ r) :
    (DirectSum.of _ (outer.card - inner.card) (stableSkewSchur R inner outer) :
        SymmetricFunction R) =
      (Matrix.of fun i j : Fin r ↦
        hsymmZ R ((outer.rowLen i : ℤ) - i - ((inner.rowLen j : ℤ) - j))).det :=
  of_stableSkewSchur_eq_det_hsymmZ inner outer
    ((YoungDiagram.colLen_le_of_le hle 0).trans houter) houter

/-- **Stable dual skew Jacobi–Trudi formula** in $\Lambda_R$: for any Young diagrams `inner` and
`outer` and any $r$ with `inner.rowLen 0 ≤ r` and `outer.rowLen 0 ≤ r`,
$s_{\mathrm{outer}/\mathrm{inner}} =
\det_{0 \le i, j < r}(e_{\mathrm{outer}'_i - i - (\mathrm{inner}'_j - j)})$. -/
theorem of_stableSkewSchur_eq_det_esymmZ (inner outer : YoungDiagram) {r : ℕ}
    (hinner : inner.rowLen 0 ≤ r) (houter : outer.rowLen 0 ≤ r) :
    (DirectSum.of _ (outer.card - inner.card) (stableSkewSchur R inner outer) :
        SymmetricFunction R) =
      (Matrix.of fun i j : Fin r ↦
        esymmZ R ((outer.colLen i : ℤ) - i - ((inner.colLen j : ℤ) - j))).det := by
  have hω := congrArg (omega R) (of_stableSkewSchur_eq_det_hsymmZ (R := R) inner.transpose
    outer.transpose (by simpa using hinner) (by simpa using houter))
  rw [omega_of_stableSkewSchur, YoungDiagram.transpose_transpose,
    YoungDiagram.transpose_transpose, ← AlgEquiv.coe_toAlgHom, AlgHom.map_det] at hω
  refine hω.trans ?_
  congr 1; ext i j : 1
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, AlgEquiv.coe_toAlgHom,
    omega_hsymmZ, YoungDiagram.rowLen_transpose]

/-- **Stable dual skew Jacobi–Trudi formula** in $\Lambda_R$ for nested Young diagrams
`inner ≤ outer`. -/
theorem of_stableSkewSchur_eq_det_esymmZ_of_le {inner outer : YoungDiagram} (hle : inner ≤ outer)
    {r : ℕ} (houter : outer.rowLen 0 ≤ r) :
    (DirectSum.of _ (outer.card - inner.card) (stableSkewSchur R inner outer) :
        SymmetricFunction R) =
      (Matrix.of fun i j : Fin r ↦
        esymmZ R ((outer.colLen i : ℤ) - i - ((inner.colLen j : ℤ) - j))).det :=
  of_stableSkewSchur_eq_det_esymmZ inner outer
    ((YoungDiagram.rowLen_le_of_le hle 0).trans houter) houter
end IntegerGenerators

/-! ### 2. Universal classical character matrices and canonical characters -/

section Definitions
variable (R : Type*) [CommRing R]

/-- The $n \times n$ **Koike–Terada orthogonal Jacobi–Trudi matrix** with $(i, j)$ entry
$h_{\lambda_i - i + j} - h_{\lambda_i - i - j - 2}$. -/
noncomputable def univOrthogonalMatrix (lam : YoungDiagram) (n : ℕ) :
    Matrix (Fin n) (Fin n) (SymmetricFunction R) :=
  Matrix.of fun i j ↦
    hsymmZ R ((lam.rowLen i : ℤ) - i + j) - hsymmZ R ((lam.rowLen i : ℤ) - i - j - 2)

/-- Definitional expansion of `univOrthogonalMatrix`. -/
theorem univOrthogonalMatrix_def (lam : YoungDiagram) (n : ℕ) :
    univOrthogonalMatrix R lam n =
      Matrix.of fun i j : Fin n ↦
        hsymmZ R ((lam.rowLen i : ℤ) - i + j) - hsymmZ R ((lam.rowLen i : ℤ) - i - j - 2) := (rfl)

/-- The $n \times n$ **Koike–Terada symplectic Jacobi–Trudi matrix** with $(i, 0)$ entry
$h_{\lambda_i - i}$ and $(i, j)$ entry $h_{\lambda_i - i + j} + h_{\lambda_i - i - j}$ for
$j \ge 1$. -/
noncomputable def univSymplecticMatrix (lam : YoungDiagram) (n : ℕ) :
    Matrix (Fin n) (Fin n) (SymmetricFunction R) :=
  Matrix.of fun i j ↦
    if (j : ℕ) = 0 then hsymmZ R ((lam.rowLen i : ℤ) - i)
    else hsymmZ R ((lam.rowLen i : ℤ) - i + j) + hsymmZ R ((lam.rowLen i : ℤ) - i - j)

/-- Definitional expansion of `univSymplecticMatrix`. -/
theorem univSymplecticMatrix_def (lam : YoungDiagram) (n : ℕ) :
    univSymplecticMatrix R lam n =
      Matrix.of fun i j : Fin n ↦
        if (j : ℕ) = 0 then hsymmZ R ((lam.rowLen i : ℤ) - i)
        else hsymmZ R ((lam.rowLen i : ℤ) - i + j) + hsymmZ R ((lam.rowLen i : ℤ) - i - j) := (rfl)

/-- The $n \times n$ **Koike–Terada odd-orthogonal Jacobi–Trudi matrix** with $(i, j)$ entry
$h_{\lambda_i - i + j} + h_{\lambda_i - i - j - 1}$. -/
noncomputable def univOddOrthogonalMatrix (lam : YoungDiagram) (n : ℕ) :
    Matrix (Fin n) (Fin n) (SymmetricFunction R) :=
  Matrix.of fun i j ↦
    hsymmZ R ((lam.rowLen i : ℤ) - i + j) + hsymmZ R ((lam.rowLen i : ℤ) - i - j - 1)

/-- Definitional expansion of `univOddOrthogonalMatrix`. -/
theorem univOddOrthogonalMatrix_def (lam : YoungDiagram) (n : ℕ) :
    univOddOrthogonalMatrix R lam n =
      Matrix.of fun i j : Fin n ↦
        hsymmZ R ((lam.rowLen i : ℤ) - i + j) + hsymmZ R ((lam.rowLen i : ℤ) - i - j - 1) := (rfl)

/-- The $n \times n$ **signed Koike–Terada odd-orthogonal Jacobi–Trudi matrix** with $(i, j)$ entry
$h_{\lambda_i - i + j} - h_{\lambda_i - i - j - 1}$. -/
noncomputable def univOddOrthogonalMinusMatrix (lam : YoungDiagram) (n : ℕ) :
    Matrix (Fin n) (Fin n) (SymmetricFunction R) :=
  Matrix.of fun i j ↦
    hsymmZ R ((lam.rowLen i : ℤ) - i + j) - hsymmZ R ((lam.rowLen i : ℤ) - i - j - 1)

/-- Definitional expansion of `univOddOrthogonalMinusMatrix`. -/
theorem univOddOrthogonalMinusMatrix_def (lam : YoungDiagram) (n : ℕ) :
    univOddOrthogonalMinusMatrix R lam n =
      Matrix.of fun i j : Fin n ↦
        hsymmZ R ((lam.rowLen i : ℤ) - i + j) - hsymmZ R ((lam.rowLen i : ℤ) - i - j - 1) := (rfl)

/-- **Universal orthogonal character** $\mathrm{o}_\lambda \in \Lambda_R$ attached to $\lambda$. -/
noncomputable def univOrthogonal (lam : YoungDiagram) : SymmetricFunction R :=
  (univOrthogonalMatrix R lam (lam.colLen 0)).det

/-- Definitional expansion of `univOrthogonal`. -/
theorem univOrthogonal_def (lam : YoungDiagram) :
    univOrthogonal R lam = (univOrthogonalMatrix R lam (lam.colLen 0)).det := (rfl)

/-- **Universal symplectic character** $\mathrm{sp}_\lambda \in \Lambda_R$ attached to $\lambda$. -/
noncomputable def univSymplectic (lam : YoungDiagram) : SymmetricFunction R :=
  (univSymplecticMatrix R lam (lam.colLen 0)).det

/-- Definitional expansion of `univSymplectic`. -/
theorem univSymplectic_def (lam : YoungDiagram) :
    univSymplectic R lam = (univSymplecticMatrix R lam (lam.colLen 0)).det := (rfl)

/-- **Universal odd-orthogonal character** $\mathrm{so}_\lambda \in \Lambda_R$ attached to
$\lambda$. -/
noncomputable def univOddOrthogonal (lam : YoungDiagram) : SymmetricFunction R :=
  (univOddOrthogonalMatrix R lam (lam.colLen 0)).det

/-- Definitional expansion of `univOddOrthogonal`. -/
theorem univOddOrthogonal_def (lam : YoungDiagram) :
    univOddOrthogonal R lam = (univOddOrthogonalMatrix R lam (lam.colLen 0)).det := (rfl)

/-- **Signed universal odd-orthogonal character** $\mathrm{so}^-_\lambda \in \Lambda_R$ attached to
$\lambda$. -/
noncomputable def univOddOrthogonalMinus (lam : YoungDiagram) : SymmetricFunction R :=
  (univOddOrthogonalMinusMatrix R lam (lam.colLen 0)).det

/-- Definitional expansion of `univOddOrthogonalMinus`. -/
theorem univOddOrthogonalMinus_def (lam : YoungDiagram) :
    univOddOrthogonalMinus R lam = (univOddOrthogonalMinusMatrix R lam (lam.colLen 0)).det := (rfl)

variable {R}

@[simp, grind =] theorem univOrthogonalMatrix_apply (lam : YoungDiagram) (n : ℕ) (i j : Fin n) :
    univOrthogonalMatrix R lam n i j =
      hsymmZ R ((lam.rowLen i : ℤ) - i + j) - hsymmZ R ((lam.rowLen i : ℤ) - i - j - 2) := (rfl)

@[simp, grind =] theorem univSymplecticMatrix_apply (lam : YoungDiagram) (n : ℕ) (i j : Fin n) :
    univSymplecticMatrix R lam n i j =
      if (j : ℕ) = 0 then hsymmZ R ((lam.rowLen i : ℤ) - i)
      else hsymmZ R ((lam.rowLen i : ℤ) - i + j) + hsymmZ R ((lam.rowLen i : ℤ) - i - j) := (rfl)

@[simp, grind =] theorem univOddOrthogonalMatrix_apply (lam : YoungDiagram) (n : ℕ) (i j : Fin n) :
    univOddOrthogonalMatrix R lam n i j =
      hsymmZ R ((lam.rowLen i : ℤ) - i + j) + hsymmZ R ((lam.rowLen i : ℤ) - i - j - 1) := (rfl)

@[simp, grind =]
theorem univOddOrthogonalMinusMatrix_apply (lam : YoungDiagram) (n : ℕ) (i j : Fin n) :
    univOddOrthogonalMinusMatrix R lam n i j =
      hsymmZ R ((lam.rowLen i : ℤ) - i + j) - hsymmZ R ((lam.rowLen i : ℤ) - i - j - 1) := (rfl)

@[simp, grind =] theorem univOrthogonal_bot : univOrthogonal R ⊥ = 1 := by
  rw [univOrthogonal_def, YoungDiagram.colLen_bot]; exact Matrix.det_isEmpty

@[simp, grind =] theorem univSymplectic_bot : univSymplectic R ⊥ = 1 := by
  rw [univSymplectic_def, YoungDiagram.colLen_bot]; exact Matrix.det_isEmpty

@[simp, grind =] theorem univOddOrthogonal_bot : univOddOrthogonal R ⊥ = 1 := by
  rw [univOddOrthogonal_def, YoungDiagram.colLen_bot]; exact Matrix.det_isEmpty

@[simp, grind =] theorem univOddOrthogonalMinus_bot : univOddOrthogonalMinus R ⊥ = 1 := by
  rw [univOddOrthogonalMinus_def, YoungDiagram.colLen_bot]; exact Matrix.det_isEmpty
end Definitions

/-! ### 3. Row-bound stabilization and factor-of-2 symplectic identity -/

section Stabilization
variable {R : Type*} [CommRing R]

private lemma det_succ_of_last_row {A : Type*} [CommRing A] {r : ℕ}
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) A) (N : Matrix (Fin r) (Fin r) A)
    (hsub : ∀ i j : Fin r, M i.castSucc j.castSucc = N i j)
    (hzero : ∀ j : Fin r, M (Fin.last r) j.castSucc = 0)
    (hlast : M (Fin.last r) (Fin.last r) = 1) : M.det = N.det := by
  rw [Matrix.det_succ_row M (Fin.last r), Fin.sum_univ_castSucc,
    Finset.sum_eq_zero fun j _ ↦ by rw [hzero j, mul_zero, zero_mul],
    zero_add, Fin.succAbove_last, Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul,
    hlast, one_mul]
  exact congrArg Matrix.det (Matrix.ext hsub)

private lemma det_shiftedShape_eq_of_le {A : Type*} [CommRing A] (g : ℤ → A) (hg0 : g 0 = 1)
    (hgneg : ∀ m < 0, g m = 0) {c : ℕ} (hc : 1 ≤ c) (s : A) (μ : YoungDiagram) {n : ℕ}
    (hn : μ.colLen 0 ≤ n) :
    (Matrix.of fun i j : Fin n ↦
        g ((μ.rowLen i : ℤ) - i + j) + s * g ((μ.rowLen i : ℤ) - i - j - c)).det =
      (Matrix.of fun i j : Fin (μ.colLen 0) ↦
        g ((μ.rowLen i : ℤ) - i + j) + s * g ((μ.rowLen i : ℤ) - i - j - c)).det := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ r hr ih =>
    have hrow : μ.rowLen r = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le hr
    refine (det_succ_of_last_row _ _ (fun _ _ ↦ rfl) (fun j ↦ ?_) ?_).trans ih
    · simp only [Matrix.of_apply, Fin.val_last, Fin.val_castSucc, hrow]
      have := j.isLt; rw [hgneg _ (by omega), hgneg _ (by omega), mul_zero, add_zero]
    · simp only [Matrix.of_apply, Fin.val_last, hrow]
      rw [show ((0 : ℕ) : ℤ) - (r : ℤ) + (r : ℤ) = 0 by ring, hg0, hgneg _ (by omega),
        mul_zero, add_zero]

private lemma det_symplecticShape_eq_of_le {A : Type*} [CommRing A] (g : ℤ → A) (hg0 : g 0 = 1)
    (hgneg : ∀ m < 0, g m = 0) (μ : YoungDiagram) {n : ℕ} (hn : μ.colLen 0 ≤ n) :
    (Matrix.of fun i j : Fin n ↦
        if (j : ℕ) = 0 then g ((μ.rowLen i : ℤ) - i)
        else g ((μ.rowLen i : ℤ) - i + j) + g ((μ.rowLen i : ℤ) - i - j)).det =
      (Matrix.of fun i j : Fin (μ.colLen 0) ↦
        if (j : ℕ) = 0 then g ((μ.rowLen i : ℤ) - i)
        else g ((μ.rowLen i : ℤ) - i + j) + g ((μ.rowLen i : ℤ) - i - j)).det := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ r hr ih =>
    have hrow : μ.rowLen r = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le hr
    refine (det_succ_of_last_row _ _ (fun _ _ ↦ rfl) (fun j ↦ ?_) ?_).trans ih
    · simp only [Matrix.of_apply, Fin.val_last, Fin.val_castSucc, hrow]
      have := j.isLt
      split_ifs
      · exact hgneg _ (by omega)
      · rw [hgneg _ (by omega), hgneg _ (by omega), add_zero]
    · simp only [Matrix.of_apply, Fin.val_last, hrow]
      split_ifs with hr0
      · subst hr0; simpa using hg0
      · rw [show ((0 : ℕ) : ℤ) - (r : ℤ) + (r : ℤ) = 0 by ring, hg0, hgneg _ (by omega), add_zero]

/-- **Row-bound stabilization for `univOrthogonal`**: for every $n \ge \ell(\lambda)$,
$\det(\mathrm{univOrthogonalMatrix}\; R\; \lambda\; n) = \mathrm{o}_\lambda$. -/
theorem univOrthogonal_eq_det (lam : YoungDiagram) {n : ℕ} (hn : lam.colLen 0 ≤ n) :
    (univOrthogonalMatrix R lam n).det = univOrthogonal R lam := by
  rw [univOrthogonal_def, univOrthogonalMatrix_def, univOrthogonalMatrix_def]
  simpa only [Nat.cast_ofNat, neg_one_mul, ← sub_eq_add_neg] using
    det_shiftedShape_eq_of_le (hsymmZ R) hsymmZ_zero (fun _ ↦ hsymmZ_of_neg) (c := 2)
      (by omega) (-1) lam hn

/-- **Row-bound stabilization for `univSymplectic`**: for every $n \ge \ell(\lambda)$,
$\det(\mathrm{univSymplecticMatrix}\; R\; \lambda\; n) = \mathrm{sp}_\lambda$. -/
theorem univSymplectic_eq_det (lam : YoungDiagram) {n : ℕ} (hn : lam.colLen 0 ≤ n) :
    (univSymplecticMatrix R lam n).det = univSymplectic R lam :=
  det_symplecticShape_eq_of_le (hsymmZ R) hsymmZ_zero (fun _ ↦ hsymmZ_of_neg) lam hn

/-- **Row-bound stabilization for `univOddOrthogonal`**: for every $n \ge \ell(\lambda)$,
$\det(\mathrm{univOddOrthogonalMatrix}\; R\; \lambda\; n) = \mathrm{so}_\lambda$. -/
theorem univOddOrthogonal_eq_det (lam : YoungDiagram) {n : ℕ} (hn : lam.colLen 0 ≤ n) :
    (univOddOrthogonalMatrix R lam n).det = univOddOrthogonal R lam := by
  rw [univOddOrthogonal_def, univOddOrthogonalMatrix_def, univOddOrthogonalMatrix_def]
  simpa only [Nat.cast_one, one_mul] using
    det_shiftedShape_eq_of_le (hsymmZ R) hsymmZ_zero (fun _ ↦ hsymmZ_of_neg) le_rfl 1 lam hn

/-- **Row-bound stabilization for `univOddOrthogonalMinus`**: for every $n \ge \ell(\lambda)$,
$\det(\mathrm{univOddOrthogonalMinusMatrix}\; R\; \lambda\; n) = \mathrm{so}^-_\lambda$. -/
theorem univOddOrthogonalMinus_eq_det (lam : YoungDiagram) {n : ℕ} (hn : lam.colLen 0 ≤ n) :
    (univOddOrthogonalMinusMatrix R lam n).det = univOddOrthogonalMinus R lam := by
  rw [univOddOrthogonalMinus_def, univOddOrthogonalMinusMatrix_def,
    univOddOrthogonalMinusMatrix_def]
  simpa only [Nat.cast_one, neg_one_mul, ← sub_eq_add_neg] using
    det_shiftedShape_eq_of_le (hsymmZ R) hsymmZ_zero (fun _ ↦ hsymmZ_of_neg) le_rfl (-1) lam hn

/-- For every $n \ge \max(\ell(\lambda), 1)$,
$2\,\mathrm{sp}_\lambda = \det_{0 \le i, j < n}(h_{\lambda_i - i + j} + h_{\lambda_i - i - j})$. -/
theorem two_mul_univSymplectic_eq_det (lam : YoungDiagram) {n : ℕ}
    (hn : max (lam.colLen 0) 1 ≤ n) :
    2 * univSymplectic R lam =
      (Matrix.of fun i j : Fin n ↦
        hsymmZ R ((lam.rowLen i : ℤ) - i + j) + hsymmZ R ((lam.rowLen i : ℤ) - i - j)).det := by
  have hcol : lam.colLen 0 ≤ n := (le_max_left _ _).trans hn
  let j₀ : Fin n := ⟨0, (le_max_right _ _).trans hn⟩
  rw [← univSymplectic_eq_det lam hcol]
  have hmat :
      (Matrix.of fun i j : Fin n ↦
        hsymmZ R ((lam.rowLen i : ℤ) - i + j) + hsymmZ R ((lam.rowLen i : ℤ) - i - j)) =
      (univSymplecticMatrix R lam n).updateCol j₀
        ((2 : SymmetricFunction R) • fun i ↦ univSymplecticMatrix R lam n i j₀) := by
    ext i j : 1; by_cases hj : j = j₀
    · subst hj
      simp only [Matrix.of_apply, Matrix.updateCol_self, Pi.smul_apply, smul_eq_mul,
        univSymplecticMatrix_apply, j₀, ↓reduceIte, Nat.cast_zero, add_zero, sub_zero, two_mul]
    · have hj0 : (j : ℕ) ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
      simp only [Matrix.of_apply, Matrix.updateCol_ne hj, univSymplecticMatrix_apply, hj0,
        ↓reduceIte]
  rw [hmat, Matrix.det_updateCol_smul, show (univSymplecticMatrix R lam n).updateCol j₀
      (fun i ↦ univSymplecticMatrix R lam n i j₀) = univSymplecticMatrix R lam n from
      Matrix.ext fun i j ↦ by by_cases hj : j = j₀ <;> simp [hj]]
end Stabilization

/-! ### 4. Unitriangular Toeplitz folding, dual $e$-determinants, and $\omega$-duality -/

section ToeplitzFoldingAndDuality
variable {R : Type*} [CommRing R]

variable (R) in
private noncomputable def hToeplitz (K : ℕ) : Matrix (Fin K) (Fin K) (SymmetricFunction R) :=
  Matrix.of fun a b ↦ hsymmZ R ((b : ℤ) - a)

variable (R) in
private noncomputable def eToeplitz (K : ℕ) : Matrix (Fin K) (Fin K) (SymmetricFunction R) :=
  Matrix.of fun a b ↦ (-1 : SymmetricFunction R) ^ ((b : ℤ) - a).toNat * esymmZ R ((b : ℤ) - a)

private lemma hToeplitz_mul_eToeplitz (K : ℕ) : hToeplitz R K * eToeplitz R K = 1 := by
  ext a b : 1; refine ext_specialization fun d ↦ ?_
  have h1 := congrArg (fun M ↦ M a b) (hsymmToeplitz_mul_esymmToeplitz (Fin d) R K)
  rw [Matrix.mul_apply, map_sum]; rw [Matrix.mul_apply] at h1
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans (h1.trans ?_)
  · simp only [hToeplitz, eToeplitz, Matrix.of_apply, map_mul, map_pow, map_neg, map_one,
      specialization_hsymmZ, specialization_esymmZ, hsymmToeplitz_apply, esymmToeplitz_apply]
  · simp only [Matrix.one_apply]; split_ifs <;> simp

private lemma det_hToeplitz (K : ℕ) : (hToeplitz R K).det = 1 :=
  ext_specialization fun d ↦ by
    rw [map_one, AlgHom.map_det, ← det_hsymmToeplitz (Fin d) R K]; congr 1; ext a b : 1
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, hToeplitz, Matrix.of_apply,
      specialization_hsymmZ, hsymmToeplitz_apply]

private lemma eToeplitz_apply_eq_negOnePow (K : ℕ) (a b : Fin K) :
    eToeplitz R K a b =
      (((a : ℕ) : ℤ).negOnePow : SymmetricFunction R) *
        ((((b : ℕ) : ℤ).negOnePow : SymmetricFunction R) * esymmZ R ((b : ℤ) - a)) := by
  simp only [eToeplitz, Matrix.of_apply]
  rcases le_or_gt (a : ℕ) (b : ℕ) with hab | hab
  · rw [show ((b : ℤ) - a).toNat = ((b : ℤ) - a).natAbs by omega, ← Int.coe_negOnePow,
      Int.negOnePow_sub, Units.val_mul, Int.cast_mul,
      mul_comm (((b : ℕ) : ℤ).negOnePow : SymmetricFunction R), mul_assoc]
  · rw [esymmZ_of_neg (by omega : (b : ℤ) - a < 0), mul_zero, mul_zero, mul_zero]

private noncomputable def foldMatrix {M n : ℕ} (U : Matrix (Fin M) (Fin n) (SymmetricFunction R)) :
    Matrix (Fin (M + n)) (Fin (M + n)) (SymmetricFunction R) :=
  (Matrix.fromBlocks 1 U 0 1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

private lemma foldMatrix_mul_neg {M n : ℕ} (U : Matrix (Fin M) (Fin n) (SymmetricFunction R)) :
    foldMatrix U * foldMatrix (-U) = 1 := by
  rw [foldMatrix, foldMatrix, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, neg_add_cancel, neg_zero, zero_add]
  rw [Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

private lemma det_foldMatrix {M n : ℕ} (U : Matrix (Fin M) (Fin n) (SymmetricFunction R)) :
    (foldMatrix U).det = 1 := by
  rw [foldMatrix, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
    Matrix.det_one, mul_one]

private lemma hToeplitz_mul_foldMatrix_inr {M n : ℕ}
    (U : Matrix (Fin M) (Fin n) (SymmetricFunction R)) (r : Fin (M + n)) (j : Fin n) :
    (hToeplitz R (M + n) * foldMatrix U) r (finSumFinEquiv (Sum.inr j)) =
      hsymmZ R (((M + (j : ℕ) : ℕ) : ℤ) - r) + ∑ p : Fin M, hsymmZ R ((p : ℤ) - r) * U p j := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  have h1 : ∑ p : Fin M, hToeplitz R (M + n) r (finSumFinEquiv (Sum.inl p)) *
      foldMatrix U (finSumFinEquiv (Sum.inl p)) (finSumFinEquiv (Sum.inr j)) =
      ∑ p : Fin M, hsymmZ R ((p : ℤ) - r) * U p j :=
    Finset.sum_congr rfl fun p _ ↦ by simp [hToeplitz, foldMatrix]
  have h2 : ∑ k : Fin n, hToeplitz R (M + n) r (finSumFinEquiv (Sum.inr k)) *
      foldMatrix U (finSumFinEquiv (Sum.inr k)) (finSumFinEquiv (Sum.inr j)) =
      hsymmZ R (((M + (j : ℕ) : ℕ) : ℤ) - r) := by
    rw [Finset.sum_eq_single j]
    · simp [hToeplitz, foldMatrix]
    · intro k _ hkj
      have hv : foldMatrix U (finSumFinEquiv (Sum.inr k)) (finSumFinEquiv (Sum.inr j)) = 0 := by
        simp [foldMatrix, Matrix.one_apply_ne hkj]
      rw [hv, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  rw [h1, h2, add_comm]

private lemma foldMatrix_neg_mul_eToeplitz_inl {M n : ℕ}
    (U : Matrix (Fin M) (Fin n) (SymmetricFunction R)) (p : Fin M) (s : Fin (M + n)) :
    (foldMatrix (-U) * eToeplitz R (M + n)) (finSumFinEquiv (Sum.inl p)) s =
      eToeplitz R (M + n) (finSumFinEquiv (Sum.inl p)) s -
        ∑ k : Fin n, U p k * eToeplitz R (M + n) (finSumFinEquiv (Sum.inr k)) s := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  have h1 : ∑ q : Fin M, foldMatrix (-U) (finSumFinEquiv (Sum.inl p)) (finSumFinEquiv (Sum.inl q)) *
      eToeplitz R (M + n) (finSumFinEquiv (Sum.inl q)) s =
      eToeplitz R (M + n) (finSumFinEquiv (Sum.inl p)) s := by
    rw [Finset.sum_eq_single p]
    · have hv : foldMatrix (-U) (finSumFinEquiv (Sum.inl p)) (finSumFinEquiv (Sum.inl p)) = 1 :=
        by simp [foldMatrix]
      rw [hv, one_mul]
    · intro q _ hqp
      have hv : foldMatrix (-U) (finSumFinEquiv (Sum.inl p)) (finSumFinEquiv (Sum.inl q)) = 0 :=
        by simp [foldMatrix, Matrix.one_apply_ne (Ne.symm hqp)]
      rw [hv, zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ p) hnot
  have h2 : ∑ k : Fin n, foldMatrix (-U) (finSumFinEquiv (Sum.inl p)) (finSumFinEquiv (Sum.inr k)) *
      eToeplitz R (M + n) (finSumFinEquiv (Sum.inr k)) s =
      -∑ k : Fin n, U p k * eToeplitz R (M + n) (finSumFinEquiv (Sum.inr k)) s := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by simp [foldMatrix]
  rw [h1, h2, sub_eq_add_neg]

private lemma boxShuffle_transpose_inr_val (lam : YoungDiagram) {M : ℕ} (hM : lam.rowLen 0 ≤ M)
    (i : Fin (lam.colLen 0)) :
    ((lam.transpose.boxShufflePerm (m := M) (n := lam.colLen 0) (by simpa using hM) (by simp)
        (finSumFinEquiv (Sum.inr i)) : Fin (M + lam.colLen 0)) : ℕ) =
      M + (i : ℕ) - lam.rowLen i := by
  simp only [finSumFinEquiv_apply_right, YoungDiagram.boxShufflePerm_apply_val, Fin.val_natAdd,
    YoungDiagram.boxShuffle_def, show ¬(M + (i : ℕ) < M) by omega, ↓reduceIte,
    Nat.add_sub_cancel_left, YoungDiagram.colLen_transpose]

private lemma boxShuffle_transpose_inl_revPerm_val (lam : YoungDiagram) {M : ℕ}
    (hM : lam.rowLen 0 ≤ M) (i : Fin M) :
    ((lam.transpose.boxShufflePerm (m := M) (n := lam.colLen 0) (by simpa using hM) (by simp)
        (finSumFinEquiv (Sum.inl (Fin.revPerm i))) : Fin (M + lam.colLen 0)) : ℕ) =
      lam.colLen i + (Fin.revPerm i : ℕ) := by
  have hi := i.isLt
  have hlt : M - ((i : ℕ) + 1) < M := by omega
  simp only [finSumFinEquiv_apply_left, YoungDiagram.boxShufflePerm_apply_val, Fin.val_castAdd,
    YoungDiagram.boxShuffle_def, Fin.revPerm_apply, Fin.val_rev, hlt, ↓reduceIte,
    YoungDiagram.rowLen_transpose]
  congr 2; omega

private lemma det_folded_toeplitz (lam : YoungDiagram) {M : ℕ} (hM : lam.rowLen 0 ≤ M)
    (U : Matrix (Fin M) (Fin (lam.colLen 0)) (SymmetricFunction R))
    (P : Matrix (Fin (lam.colLen 0)) (Fin (lam.colLen 0)) (SymmetricFunction R))
    (Q : Matrix (Fin M) (Fin M) (SymmetricFunction R))
    (hP : ∀ i j : Fin (lam.colLen 0),
      (hToeplitz R (M + lam.colLen 0) * foldMatrix U)
        (lam.transpose.boxShufflePerm (by simpa using hM) (by simp)
          (finSumFinEquiv (Sum.inr i)))
        (finSumFinEquiv (Sum.inr j)) = P i j)
    (hQ : ∀ i j : Fin M,
      (foldMatrix (-U) * eToeplitz R (M + lam.colLen 0))
        (finSumFinEquiv (Sum.inl (Fin.revPerm j)))
        (lam.transpose.boxShufflePerm (by simpa using hM) (by simp)
          (finSumFinEquiv (Sum.inl (Fin.revPerm i)))) =
      (((Fin.revPerm j : ℕ) : ℤ).negOnePow : SymmetricFunction R) *
        ((((lam.transpose.boxShufflePerm (by simpa using hM) (by simp)
          (finSumFinEquiv (Sum.inl (Fin.revPerm i))) : Fin (M + lam.colLen 0)) : ℕ) : ℤ).negOnePow :
            SymmetricFunction R) * Q i j) :
    P.det = Q.det := by
  let n := lam.colLen 0
  set τ := lam.transpose.boxShufflePerm (m := M) (n := n) (by simpa using hM) (by simp [n])
  let A := hToeplitz R (M + n) * foldMatrix U
  let B := foldMatrix (-U) * eToeplitz R (M + n)
  have hAB : A * B = 1 := by
    calc A * B = hToeplitz R (M + n) * (foldMatrix U * foldMatrix (-U)) * eToeplitz R (M + n) := by
          simp only [A, B, mul_assoc]
      _ = 1 := by rw [foldMatrix_mul_neg, mul_one, hToeplitz_mul_eToeplitz]
  have hAdet : A.det = 1 := by rw [Matrix.det_mul, det_hToeplitz, det_foldMatrix, mul_one]
  have hjac := Matrix.det_submatrix_comp_inr_eq_sign_mul_det_submatrix_comp_inl_of_det_eq_one
    A B hAB hAdet finSumFinEquiv 1 τ
  have hsubA : A.submatrix (⇑τ ∘ ⇑finSumFinEquiv ∘ Sum.inr)
      (⇑(1 : Equiv.Perm (Fin (M + n))) ∘ ⇑finSumFinEquiv ∘ Sum.inr) = P := Matrix.ext hP
  rw [hsubA, Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one,
    Function.id_comp] at hjac
  have hBrev : (B.submatrix (⇑finSumFinEquiv ∘ Sum.inl) (⇑τ ∘ ⇑finSumFinEquiv ∘ Sum.inl)).det =
      (((B.submatrix (⇑finSumFinEquiv ∘ Sum.inl) (⇑τ ∘ ⇑finSumFinEquiv ∘ Sum.inl)).submatrix
        Fin.revPerm Fin.revPerm).transpose).det := by
    rw [Matrix.det_transpose, Matrix.det_submatrix_equiv_self]
  let C : Matrix (Fin M) (Fin M) (SymmetricFunction R) := Matrix.of fun i j ↦
    (((Fin.revPerm j : ℕ) : ℤ).negOnePow : SymmetricFunction R) * Q i j
  have hBmat :
      ((B.submatrix (⇑finSumFinEquiv ∘ Sum.inl) (⇑τ ∘ ⇑finSumFinEquiv ∘ Sum.inl)).submatrix
        Fin.revPerm Fin.revPerm).transpose =
      Matrix.of fun i j : Fin M ↦
        ((((τ (finSumFinEquiv (Sum.inl (Fin.revPerm i))) : Fin (M + n)) : ℕ) : ℤ).negOnePow :
          SymmetricFunction R) * C i j := by
    ext i j : 1
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Function.comp_apply,
      Matrix.of_apply, B, C]
    rw [hQ i j]; ring
  have hCdet : C.det =
      (∏ j : Fin M, (((Fin.revPerm j : ℕ) : ℤ).negOnePow : SymmetricFunction R)) * Q.det :=
    Matrix.det_mul_row (fun j : Fin M ↦ (((Fin.revPerm j : ℕ) : ℤ).negOnePow : SymmetricFunction R))
      (Matrix.of fun i j ↦ Q i j)
  have hsigns :
      (∏ i : Fin M,
        ((((τ (finSumFinEquiv (Sum.inl (Fin.revPerm i))) : Fin (M + n)) : ℕ) : ℤ).negOnePow :
          SymmetricFunction R)) *
      (∏ j : Fin M, (((Fin.revPerm j : ℕ) : ℤ).negOnePow : SymmetricFunction R)) =
      (-1 : SymmetricFunction R) ^ lam.card := by
    rw [← Finset.prod_mul_distrib]
    have hprod :
        ∏ i : Fin M,
          (((((τ (finSumFinEquiv (Sum.inl (Fin.revPerm i))) : Fin (M + n)) : ℕ) : ℤ).negOnePow :
              SymmetricFunction R) *
            (((Fin.revPerm i : ℕ) : ℤ).negOnePow : SymmetricFunction R)) =
        ∏ i : Fin M, (-1 : SymmetricFunction R) ^ lam.colLen i :=
      Finset.prod_congr rfl fun i _ ↦ by
        rw [boxShuffle_transpose_inl_revPerm_val lam hM i, Nat.cast_add, Int.negOnePow_add,
          Units.val_mul, Int.cast_mul, mul_assoc, ← Int.cast_mul, ← Units.val_mul,
          Int.units_mul_self, Units.val_one, Int.cast_one, mul_one, Int.coe_negOnePow,
          Int.natAbs_natCast]
    have hsum : ∑ i : Fin M, lam.colLen i = lam.card := by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ lam.colLen i), ← lam.card_transpose,
        YoungDiagram.card_eq_sum_range_rowLen lam.transpose (by simpa using hM)]
      simp only [YoungDiagram.rowLen_transpose]
    rw [hprod, Finset.prod_pow_eq_pow_sum, hsum]
  have hτsign : ((Equiv.Perm.sign τ : ℤ) : SymmetricFunction R) = (-1) ^ lam.card := by
    rw [YoungDiagram.sign_boxShufflePerm, lam.card_transpose]; push_cast; rfl
  rw [hjac, hτsign, hBrev, hBmat,
    Matrix.det_mul_column (fun i : Fin M ↦
      ((((τ (finSumFinEquiv (Sum.inl (Fin.revPerm i))) : Fin (M + n)) : ℕ) : ℤ).negOnePow :
        SymmetricFunction R)) C,
    hCdet, ← mul_assoc _ _ Q.det, hsigns, ← mul_assoc, ← pow_add, ← two_mul, pow_mul,
    neg_one_sq, one_pow, one_mul]

private lemma det_folded_shift (lam : YoungDiagram) (δ : ℕ) (hδ : δ ≤ 1) {M : ℕ}
    (hM0 : lam.rowLen 0 ≤ M) (hnM : lam.colLen 0 + 1 ≤ M) :
    (Matrix.of fun i j : Fin (lam.colLen 0) ↦
      if (j : ℕ) < δ then hsymmZ R ((lam.rowLen i : ℤ) - i + j)
      else hsymmZ R ((lam.rowLen i : ℤ) - i + j) +
        hsymmZ R ((lam.rowLen i : ℤ) - i - j - (1 - (δ : ℤ)))).det =
    (Matrix.of fun i j : Fin M ↦
      esymmZ R ((lam.colLen i : ℤ) - i + j) +
        (-1 : SymmetricFunction R) ^ δ * esymmZ R ((lam.colLen i : ℤ) - i - j - (1 + δ))).det := by
  let n := lam.colLen 0
  let U : Matrix (Fin M) (Fin n) (SymmetricFunction R) :=
    Matrix.of fun p k ↦ if δ ≤ (k : ℕ) ∧ (p : ℕ) = M - ((k : ℕ) + 1 - δ) then 1 else 0
  refine det_folded_toeplitz lam hM0 U _ _ (fun i j ↦ ?_) (fun i j ↦ ?_)
  · rw [hToeplitz_mul_foldMatrix_inr, Matrix.of_apply, boxShuffle_transpose_inr_val lam hM0 i]
    have hrow_le : lam.rowLen i ≤ M := (lam.rowLen_anti 0 (i : ℕ) (Nat.zero_le _)).trans hM0
    by_cases hj : (j : ℕ) < δ
    · simp only [hj, ↓reduceIte]
      have hsum : ∑ p : Fin M,
          hsymmZ R ((p : ℤ) - ((M + (i : ℕ) - lam.rowLen i : ℕ) : ℤ)) * U p j = 0 :=
        Finset.sum_eq_zero fun p _ ↦ by
          rw [show U p j = 0 from ite_eq_right fun h ↦ not_le.mpr hj h.1, mul_zero]
      rw [hsum, add_zero]; congr 1; omega
    · simp only [hj, ↓reduceIte]
      have hjLt := j.isLt
      let p₀ : Fin M := ⟨M - ((j : ℕ) + 1 - δ), by omega⟩
      have hsum : ∑ p : Fin M,
          hsymmZ R ((p : ℤ) - ((M + (i : ℕ) - lam.rowLen i : ℕ) : ℤ)) * U p j =
          hsymmZ R ((p₀ : ℤ) - ((M + (i : ℕ) - lam.rowLen i : ℕ) : ℤ)) := by
        rw [Finset.sum_eq_single p₀]
        · rw [show U p₀ j = 1 from ite_eq_left ⟨not_lt.mp hj, rfl⟩, mul_one]
        · intro p _ hp
          rw [show U p j = 0 from ite_eq_right fun h ↦ hp (Fin.ext h.2), mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ p₀) hnot
      rw [hsum]; congr 1
      · congr 1; omega
      · congr 1; dsimp only [p₀]; omega
  · rw [foldMatrix_neg_mul_eToeplitz_inl]
    set s := lam.transpose.boxShufflePerm (m := M) (n := n) (by simpa using hM0) (by simp [n])
      (finSumFinEquiv (Sum.inl (Fin.revPerm i)))
    have hs_val : (s : ℕ) = lam.colLen i + (M - ((i : ℕ) + 1)) := by
      rw [boxShuffle_transpose_inl_revPerm_val lam hM0 i, Fin.revPerm_apply, Fin.val_rev]
    have hiM := i.isLt
    have hjM := j.isLt
    have hrevj : (Fin.revPerm j : ℕ) = M - ((j : ℕ) + 1) := by rw [Fin.revPerm_apply, Fin.val_rev]
    rw [eToeplitz_apply_eq_negOnePow]
    simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, Matrix.of_apply]
    have hidx1 : ((s : ℕ) : ℤ) - ((Fin.revPerm j : ℕ) : ℤ) = (lam.colLen i : ℤ) - i + j := by
      rw [hs_val, hrevj]; omega
    rw [hidx1]
    by_cases hjn : (j : ℕ) + δ < n
    · let k₀ : Fin n := ⟨(j : ℕ) + δ, hjn⟩
      have hsum : ∑ k : Fin n, U (Fin.revPerm j) k *
          eToeplitz R (M + n) (finSumFinEquiv (Sum.inr k)) s =
          eToeplitz R (M + n) (finSumFinEquiv (Sum.inr k₀)) s := by
        rw [Finset.sum_eq_single k₀]
        · rw [show U (Fin.revPerm j) k₀ = 1 from
            ite_eq_left ⟨by dsimp [k₀]; omega, by dsimp [k₀]; rw [hrevj]; omega⟩, one_mul]
        · intro k _ hk
          have hkLt := k.isLt
          have hne : ¬(δ ≤ (k : ℕ) ∧ (Fin.revPerm j : ℕ) = M - ((k : ℕ) + 1 - δ)) := by
            rw [hrevj]; rintro ⟨_, heq⟩; exact hk (Fin.ext (by dsimp [k₀]; omega))
          rw [show U (Fin.revPerm j) k = 0 from ite_eq_right hne, zero_mul]
        · intro hnot; exact absurd (Finset.mem_univ k₀) hnot
      rw [hsum, eToeplitz_apply_eq_negOnePow]
      simp only [finSumFinEquiv_apply_right, Fin.val_natAdd, k₀]
      have hidx2 : ((s : ℕ) : ℤ) - ((M + ((j : ℕ) + δ) : ℕ) : ℤ) =
          (lam.colLen i : ℤ) - i - j - (1 + δ) := by rw [hs_val]; push_cast; omega
      have hsign2 :
          (((M + ((j : ℕ) + δ) : ℕ) : ℤ).negOnePow : SymmetricFunction R) =
            -((-1 : SymmetricFunction R) ^ δ *
              (((Fin.revPerm j : ℕ) : ℤ).negOnePow : SymmetricFunction R)) := by
        have hdiff : ((M + ((j : ℕ) + δ) : ℕ) : ℤ) =
            ((Fin.revPerm j : ℕ) : ℤ) + (2 * (j : ℤ) + 1) + δ := by rw [hrevj]; omega
        rw [hdiff, Int.negOnePow_add, Int.negOnePow_add, Int.negOnePow_two_mul_add_one,
          Units.val_mul, Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_mul,
          Int.cast_neg, Int.cast_one, Int.coe_negOnePow (SymmetricFunction R) (δ : ℤ),
          Int.natAbs_natCast]
        ring
      rw [hidx2, hsign2]; ring
    · have hsum : ∑ k : Fin n, U (Fin.revPerm j) k *
          eToeplitz R (M + n) (finSumFinEquiv (Sum.inr k)) s = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hkLt := k.isLt
        have hne : ¬(δ ≤ (k : ℕ) ∧ (Fin.revPerm j : ℕ) = M - ((k : ℕ) + 1 - δ)) := by
          rw [hrevj]; omega
        rw [show U (Fin.revPerm j) k = 0 from ite_eq_right hne, zero_mul]
      have hcol_le : lam.colLen i ≤ n := lam.colLen_anti 0 (i : ℕ) (Nat.zero_le _)
      have hneg : (lam.colLen i : ℤ) - i - j - (1 + (δ : ℤ)) < 0 := by
        have : n ≤ (j : ℕ) + δ := not_lt.mp hjn
        omega
      rw [hsum, sub_zero, esymmZ_of_neg hneg, mul_zero, add_zero, mul_assoc]

/-- **Dual $e$-determinant formula for `univOddOrthogonal`**: for every $m \ge \lambda_0$,
$\mathrm{so}_\lambda = \det_{0 \le i, j < m}(e_{\lambda'_i - i + j} +
e_{\lambda'_i - i - j - 1})$. -/
theorem univOddOrthogonal_eq_det_esymmZ (lam : YoungDiagram) {m : ℕ} (hm : lam.rowLen 0 ≤ m) :
    univOddOrthogonal R lam =
      (Matrix.of fun i j : Fin m ↦
        esymmZ R ((lam.colLen i : ℤ) - i + j) +
          esymmZ R ((lam.colLen i : ℤ) - i - j - 1)).det := by
  let M := max (lam.rowLen 0) (lam.colLen 0 + 1)
  have hM : lam.transpose.colLen 0 ≤ M := by
    rw [YoungDiagram.colLen_transpose]; exact le_max_left _ _
  have hfold := det_folded_shift (R := R) lam 0 (Nat.zero_le 1) (M := M) (le_max_left _ _)
    (le_max_right _ _)
  simp only [Nat.not_lt_zero, ↓reduceIte, Nat.cast_zero, sub_zero, pow_zero, one_mul, add_zero,
    ← univOddOrthogonalMatrix_def, ← univOddOrthogonal_def] at hfold
  have hs1 := det_shiftedShape_eq_of_le (esymmZ R) esymmZ_zero (fun _ ↦ esymmZ_of_neg) le_rfl 1
    lam.transpose hM
  have hs2 := det_shiftedShape_eq_of_le (esymmZ R) esymmZ_zero (fun _ ↦ esymmZ_of_neg) le_rfl 1
    lam.transpose (by simpa using hm : lam.transpose.colLen 0 ≤ m)
  simp only [Nat.cast_one, one_mul, YoungDiagram.rowLen_transpose] at hs1 hs2
  exact hfold.trans (hs1.trans hs2.symm)

/-- **Dual $e$-determinant formula for `univSymplectic`**: for every $m \ge \lambda_0$,
$\mathrm{sp}_\lambda = \det_{0 \le i, j < m}(e_{\lambda'_i - i + j} -
e_{\lambda'_i - i - j - 2})$. -/
theorem univSymplectic_eq_det_esymmZ (lam : YoungDiagram) {m : ℕ} (hm : lam.rowLen 0 ≤ m) :
    univSymplectic R lam =
      (Matrix.of fun i j : Fin m ↦
        esymmZ R ((lam.colLen i : ℤ) - i + j) -
          esymmZ R ((lam.colLen i : ℤ) - i - j - 2)).det := by
  let M := max (lam.rowLen 0) (lam.colLen 0 + 1)
  have hM : lam.transpose.colLen 0 ≤ M := by
    rw [YoungDiagram.colLen_transpose]; exact le_max_left _ _
  have hfold := det_folded_shift (R := R) lam 1 le_rfl (M := M) (le_max_left _ _) (le_max_right _ _)
  simp only [Nat.cast_one, sub_self, sub_zero, pow_one, neg_one_mul, ← sub_eq_add_neg,
    show (1 : ℤ) + 1 = 2 by rfl] at hfold
  have hLHS :
      (Matrix.of fun i j : Fin (lam.colLen 0) ↦
        if (j : ℕ) < 1 then hsymmZ R ((lam.rowLen i : ℤ) - i + j)
        else hsymmZ R ((lam.rowLen i : ℤ) - i + j) + hsymmZ R ((lam.rowLen i : ℤ) - i - j)) =
      univSymplecticMatrix R lam (lam.colLen 0) := by
    ext i j : 1
    simp only [Matrix.of_apply, univSymplecticMatrix_apply, Nat.lt_one_iff]
    split_ifs with hj0 <;> simp [hj0]
  rw [hLHS, ← univSymplectic_def] at hfold
  have hs1 := det_shiftedShape_eq_of_le (esymmZ R) esymmZ_zero (fun _ ↦ esymmZ_of_neg) (c := 2)
    (by omega) (-1) lam.transpose hM
  have hs2 := det_shiftedShape_eq_of_le (esymmZ R) esymmZ_zero (fun _ ↦ esymmZ_of_neg) (c := 2)
    (by omega) (-1) lam.transpose (by simpa using hm : lam.transpose.colLen 0 ≤ m)
  simp only [Nat.cast_ofNat, neg_one_mul, ← sub_eq_add_neg,
    YoungDiagram.rowLen_transpose] at hs1 hs2
  exact hfold.trans (hs1.trans hs2.symm)

/-- **$\omega$-duality between orthogonal and symplectic characters**:
$\omega(\mathrm{o}_\lambda) = \mathrm{sp}_{\lambda'}$. -/
@[simp, grind =] theorem omega_univOrthogonal (lam : YoungDiagram) :
    omega R (univOrthogonal R lam) = univSymplectic R lam.transpose := by
  rw [univOrthogonal_def, ← AlgEquiv.coe_toAlgHom, AlgHom.map_det,
    univSymplectic_eq_det_esymmZ lam.transpose (by simp : lam.transpose.rowLen 0 ≤ lam.colLen 0)]
  congr 1; ext i j : 1
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, univOrthogonalMatrix_apply,
    AlgEquiv.coe_toAlgHom, map_sub, omega_hsymmZ, Matrix.of_apply, YoungDiagram.colLen_transpose]

/-- **$\omega$-duality between symplectic and orthogonal characters**:
$\omega(\mathrm{sp}_\lambda) = \mathrm{o}_{\lambda'}$. -/
@[simp, grind =] theorem omega_univSymplectic (lam : YoungDiagram) :
    omega R (univSymplectic R lam) = univOrthogonal R lam.transpose := by
  conv_lhs => rw [← lam.transpose_transpose, ← omega_univOrthogonal, omega_omega]

/-- **$\omega$-duality for `univOddOrthogonal`**: $\omega(\mathrm{so}_\lambda) =
\mathrm{so}_{\lambda'}$. -/
@[simp, grind =] theorem omega_univOddOrthogonal (lam : YoungDiagram) :
    omega R (univOddOrthogonal R lam) = univOddOrthogonal R lam.transpose := by
  rw [univOddOrthogonal_def, ← AlgEquiv.coe_toAlgHom, AlgHom.map_det,
    univOddOrthogonal_eq_det_esymmZ lam.transpose (by simp : lam.transpose.rowLen 0 ≤ lam.colLen 0)]
  congr 1; ext i j : 1
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, univOddOrthogonalMatrix_apply,
    AlgEquiv.coe_toAlgHom, map_add, omega_hsymmZ, Matrix.of_apply, YoungDiagram.colLen_transpose]

/-- **Dual $e$-determinant formula for `univOrthogonal`** for $m \ge \lambda_0$. -/
theorem univOrthogonal_eq_det_esymmZ (lam : YoungDiagram) {m : ℕ} (hm : lam.rowLen 0 ≤ m) :
    univOrthogonal R lam =
      (Matrix.of fun i j : Fin m ↦
        if (j : ℕ) = 0 then esymmZ R ((lam.colLen i : ℤ) - i)
        else esymmZ R ((lam.colLen i : ℤ) - i + j) +
          esymmZ R ((lam.colLen i : ℤ) - i - j)).det := by
  have h := congrArg (omega R) (univSymplectic_eq_det (R := R) lam.transpose (by simpa using hm))
  rw [omega_univSymplectic, lam.transpose_transpose, ← AlgEquiv.coe_toAlgHom, AlgHom.map_det] at h
  refine h.symm.trans ?_; congr 1; ext i j : 1
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, univSymplecticMatrix_apply,
    AlgEquiv.coe_toAlgHom, Matrix.of_apply, YoungDiagram.rowLen_transpose]
  split_ifs <;> simp

/-- For every $m \ge \max(\lambda_0, 1)$,
$2\,\mathrm{o}_\lambda = \det_{0 \le i, j < m}(e_{\lambda'_i - i + j} + e_{\lambda'_i - i - j})$. -/
theorem two_mul_univOrthogonal_eq_det_esymmZ (lam : YoungDiagram) {m : ℕ}
    (hm : max (lam.rowLen 0) 1 ≤ m) :
    2 * univOrthogonal R lam =
      (Matrix.of fun i j : Fin m ↦
        esymmZ R ((lam.colLen i : ℤ) - i + j) + esymmZ R ((lam.colLen i : ℤ) - i - j)).det := by
  have h := congrArg (omega R)
    (two_mul_univSymplectic_eq_det (R := R) lam.transpose (by simpa using hm))
  rw [map_mul, map_ofNat, omega_univSymplectic, lam.transpose_transpose, ← AlgEquiv.coe_toAlgHom,
    AlgHom.map_det] at h
  refine h.trans ?_; congr 1; ext i j : 1
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, AlgEquiv.coe_toAlgHom,
    map_add, omega_hsymmZ, YoungDiagram.rowLen_transpose]

private lemma det_negOnePow_oddOrthogonalShape {A : Type*} [CommRing A] (g : ℤ → A)
    (μ : YoungDiagram) {m : ℕ} (hm : μ.colLen 0 ≤ m) :
    (Matrix.of fun i j : Fin m ↦
      (-1 : A) ^ ((μ.rowLen i : ℤ) - i + j).natAbs * g ((μ.rowLen i : ℤ) - i + j) +
        (-1 : A) ^ ((μ.rowLen i : ℤ) - i - j - 1).natAbs *
          g ((μ.rowLen i : ℤ) - i - j - 1)).det =
      (-1 : A) ^ μ.card *
        (Matrix.of fun i j : Fin m ↦
          g ((μ.rowLen i : ℤ) - i + j) - g ((μ.rowLen i : ℤ) - i - j - 1)).det := by
  let D : Matrix (Fin m) (Fin m) A := Matrix.of fun i j ↦
    g ((μ.rowLen i : ℤ) - i + j) - g ((μ.rowLen i : ℤ) - i - j - 1)
  let C : Matrix (Fin m) (Fin m) A := Matrix.of fun i j ↦ ((((j : ℕ) : ℤ).negOnePow : A)) * D i j
  have hmat :
      (Matrix.of fun i j : Fin m ↦
        (-1 : A) ^ ((μ.rowLen i : ℤ) - i + j).natAbs * g ((μ.rowLen i : ℤ) - i + j) +
          (-1 : A) ^ ((μ.rowLen i : ℤ) - i - j - 1).natAbs *
            g ((μ.rowLen i : ℤ) - i - j - 1)) =
      Matrix.of fun i j : Fin m ↦ (((μ.rowLen i : ℤ) - i).negOnePow : A) * C i j := by
    ext i j : 1; simp only [Matrix.of_apply, C, D, ← Int.coe_negOnePow]
    have h1 : (((μ.rowLen i : ℤ) - i + j).negOnePow : A) =
        (((μ.rowLen i : ℤ) - i).negOnePow : A) * ((((j : ℕ) : ℤ).negOnePow : A)) := by
      rw [Int.negOnePow_add, Units.val_mul, Int.cast_mul]
    have h2 : (((μ.rowLen i : ℤ) - i - j - 1).negOnePow : A) =
        -((((μ.rowLen i : ℤ) - i).negOnePow : A) * ((((j : ℕ) : ℤ).negOnePow : A))) := by
      rw [Int.negOnePow_sub, Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, Units.val_mul,
        Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_mul, Int.cast_neg, Int.cast_one,
        mul_neg_one]
    rw [h1, h2]; ring
  rw [hmat, Matrix.det_mul_column (fun i : Fin m ↦ (((μ.rowLen i : ℤ) - i).negOnePow : A)) C,
    show C.det = (∏ j : Fin m, ((((j : ℕ) : ℤ).negOnePow : A))) * D.det from
      Matrix.det_mul_row (fun j : Fin m ↦ ((((j : ℕ) : ℤ).negOnePow : A))) D,
    ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  have hprod :
      ∏ i : Fin m, ((((μ.rowLen i : ℤ) - i).negOnePow : A) * ((((i : ℕ) : ℤ).negOnePow : A))) =
      ∏ i : Fin m, (-1 : A) ^ μ.rowLen i := Finset.prod_congr rfl fun i _ ↦ by
    rw [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add, sub_add_cancel, Int.coe_negOnePow,
      Int.natAbs_natCast]
  rw [hprod, Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun i ↦ μ.rowLen i),
    ← YoungDiagram.card_eq_sum_range_rowLen μ hm]

/-- **Action of `degreeSignAlgEquiv` on `univOddOrthogonal`**:
$\epsilon(\mathrm{so}_\lambda) = (-1)^{|\lambda|} \mathrm{so}^-_\lambda$. -/
theorem degreeSignAlgEquiv_univOddOrthogonal (lam : YoungDiagram) :
    degreeSignAlgEquiv R (univOddOrthogonal R lam) =
      (-1 : SymmetricFunction R) ^ lam.card * univOddOrthogonalMinus R lam := by
  rw [univOddOrthogonal_def, univOddOrthogonalMinus_def, univOddOrthogonalMinusMatrix_def,
    ← AlgEquiv.coe_toAlgHom, AlgHom.map_det,
    ← det_negOnePow_oddOrthogonalShape (hsymmZ R) lam le_rfl]
  congr 1; ext i j : 1
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, univOddOrthogonalMatrix_apply,
    AlgEquiv.coe_toAlgHom, map_add, degreeSignAlgEquiv_hsymmZ, Matrix.of_apply]

/-- **Signed odd-orthogonal character via `degreeSignAlgEquiv`**:
$\mathrm{so}^-_\lambda = (-1)^{|\lambda|}\,\epsilon(\mathrm{so}_\lambda)$. -/
theorem univOddOrthogonalMinus_eq_degreeSignAlgEquiv (lam : YoungDiagram) :
    univOddOrthogonalMinus R lam =
      (-1 : SymmetricFunction R) ^ lam.card * degreeSignAlgEquiv R (univOddOrthogonal R lam) := by
  rw [degreeSignAlgEquiv_univOddOrthogonal, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
    one_pow, one_mul]

/-- **Action of `degreeSignAlgEquiv` on `univOddOrthogonalMinus`**:
$\epsilon(\mathrm{so}^-_\lambda) = (-1)^{|\lambda|} \mathrm{so}_\lambda$. -/
theorem degreeSignAlgEquiv_univOddOrthogonalMinus (lam : YoungDiagram) :
    degreeSignAlgEquiv R (univOddOrthogonalMinus R lam) =
      (-1 : SymmetricFunction R) ^ lam.card * univOddOrthogonal R lam := by
  rw [univOddOrthogonalMinus_eq_degreeSignAlgEquiv, map_mul, map_pow, map_neg, map_one,
    degreeSignAlgEquiv_apply_degreeSignAlgEquiv]

/-- **$\omega$-duality for `univOddOrthogonalMinus`**:
$\omega(\mathrm{so}^-_\lambda) = \mathrm{so}^-_{\lambda'}$. -/
@[simp, grind =] theorem omega_univOddOrthogonalMinus (lam : YoungDiagram) :
    omega R (univOddOrthogonalMinus R lam) = univOddOrthogonalMinus R lam.transpose := by
  rw [univOddOrthogonalMinus_eq_degreeSignAlgEquiv, map_mul, map_pow, map_neg, map_one,
    ← degreeSignAlgEquiv_omega, omega_univOddOrthogonal, ← lam.card_transpose,
    ← univOddOrthogonalMinus_eq_degreeSignAlgEquiv]

/-- **Dual $e$-determinant formula for `univOddOrthogonalMinus`** for $m \ge \lambda_0$. -/
theorem univOddOrthogonalMinus_eq_det_esymmZ (lam : YoungDiagram) {m : ℕ} (hm : lam.rowLen 0 ≤ m) :
    univOddOrthogonalMinus R lam =
      (Matrix.of fun i j : Fin m ↦
        esymmZ R ((lam.colLen i : ℤ) - i + j) -
          esymmZ R ((lam.colLen i : ℤ) - i - j - 1)).det := by
  rw [univOddOrthogonalMinus_eq_degreeSignAlgEquiv, univOddOrthogonal_eq_det_esymmZ lam hm,
    ← AlgEquiv.coe_toAlgHom, AlgHom.map_det]
  have hmap :
      (degreeSignAlgEquiv R).toAlgHom.mapMatrix
        (Matrix.of fun i j : Fin m ↦
          esymmZ R ((lam.colLen i : ℤ) - i + j) + esymmZ R ((lam.colLen i : ℤ) - i - j - 1)) =
      Matrix.of fun i j : Fin m ↦
        (-1 : SymmetricFunction R) ^ ((lam.transpose.rowLen i : ℤ) - i + j).natAbs *
            esymmZ R ((lam.transpose.rowLen i : ℤ) - i + j) +
          (-1 : SymmetricFunction R) ^ ((lam.transpose.rowLen i : ℤ) - i - j - 1).natAbs *
            esymmZ R ((lam.transpose.rowLen i : ℤ) - i - j - 1) := by
    ext i j : 1
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, AlgEquiv.coe_toAlgHom,
      map_add, degreeSignAlgEquiv_esymmZ, YoungDiagram.rowLen_transpose]
  rw [hmap, det_negOnePow_oddOrthogonalShape (esymmZ R) lam.transpose (by simpa using hm),
    lam.card_transpose, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  congr 1; ext i j : 1; simp only [Matrix.of_apply, YoungDiagram.rowLen_transpose]
end ToeplitzFoldingAndDuality

/-! ### 5. Top-degree Schur component, non-vanishing, and signed odd-orthogonal separation -/

section TopDegreeAndNonVanishing
variable {R : Type*} [CommRing R]

private lemma eq_sum_range_of_supported_le {A : ℕ} {x : SymmetricFunction R}
    (hx : ∀ k, A < k → x k = 0) :
    x = ∑ i ∈ Finset.range (A + 1), DirectSum.of _ i (x i) := by
  refine DirectSum.ext fun k ↦ ?_
  rw [DirectSum.sum_apply]
  rcases le_or_gt k A with hk | hk
  · rw [Finset.sum_eq_single k (fun i _ hik ↦ DirectSum.of_eq_of_ne _ _ _ hik.symm)
      (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot), DirectSum.of_eq_same]
  · rw [hx k hk]
    exact (Finset.sum_eq_zero fun i hi ↦
      DirectSum.of_eq_of_ne _ _ _ (by rw [Finset.mem_range] at hi; omega)).symm

private def AgreeWithin (r D : ℕ) (x y : SymmetricFunction R) : Prop :=
  (∀ k, D < k → x k = 0) ∧ (∀ k, D < k → y k = 0) ∧ (∀ k, D ≤ k + r → x k = y k)

private lemma agreeWithin_zero (r D : ℕ) : AgreeWithin (R := R) r D 0 0 :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

private lemma agreeWithin_one (r : ℕ) : AgreeWithin (R := R) r 0 1 1 :=
  let h : ∀ k, 0 < k → (1 : SymmetricFunction R) k = 0 := fun k hk ↦ by
    rw [← of_stableSymmetricOne, DirectSum.of_eq_of_ne _ _ _ hk.ne']
  ⟨h, h, fun _ _ ↦ rfl⟩

private lemma agreeWithin_add {r D : ℕ} {x₁ y₁ x₂ y₂ : SymmetricFunction R}
    (h₁ : AgreeWithin r D x₁ y₁) (h₂ : AgreeWithin r D x₂ y₂) :
    AgreeWithin r D (x₁ + x₂) (y₁ + y₂) :=
  ⟨fun k hk ↦ by rw [DirectSum.add_apply, h₁.1 k hk, h₂.1 k hk, add_zero],
    fun k hk ↦ by rw [DirectSum.add_apply, h₁.2.1 k hk, h₂.2.1 k hk, add_zero],
    fun k hk ↦ by rw [DirectSum.add_apply, DirectSum.add_apply, h₁.2.2 k hk, h₂.2.2 k hk]⟩

private lemma agreeWithin_zsmul {r D : ℕ} (c : ℤ) {x y : SymmetricFunction R}
    (h : AgreeWithin r D x y) : AgreeWithin r D (c • x) (c • y) :=
  ⟨fun k hk ↦ by rw [DirectSum.smul_apply, h.1 k hk, smul_zero],
    fun k hk ↦ by rw [DirectSum.smul_apply, h.2.1 k hk, smul_zero],
    fun k hk ↦ by rw [DirectSum.smul_apply, DirectSum.smul_apply, h.2.2 k hk]⟩

private lemma mul_apply_sum_range {A B : ℕ} {x y : SymmetricFunction R}
    (hx : ∀ k, A < k → x k = 0) (hy : ∀ k, B < k → y k = 0) (k : ℕ) :
    (x * y) k = ∑ i ∈ Finset.range (A + 1), ∑ j ∈ Finset.range (B + 1),
      (DirectSum.of (fun n ↦ stableSymmetricSubmodule R n) (i + j)
        (stableSymmetricMul R i j (x i) (y j)) : SymmetricFunction R) k := by
  conv_lhs => rw [eq_sum_range_of_supported_le hx, eq_sum_range_of_supported_le hy, Finset.sum_mul]
  simp only [Finset.mul_sum, DirectSum.of_mul_of, gMul_mul_stableSymmetricSubmodule,
    DirectSum.sum_apply]

private lemma agreeWithin_mul {r A B : ℕ} {x x' y y' : SymmetricFunction R}
    (hx : AgreeWithin r A x x') (hy : AgreeWithin r B y y') :
    AgreeWithin r (A + B) (x * y) (x' * y') := by
  have hvan : ∀ {u v : SymmetricFunction R},
      (∀ k, A < k → u k = 0) → (∀ k, B < k → v k = 0) → ∀ k, A + B < k → (u * v) k = 0 := by
    intro u v hu hv k hk; rw [mul_apply_sum_range hu hv k]
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hi hj; exact DirectSum.of_eq_of_ne _ _ _ (by omega)
  refine ⟨hvan hx.1 hy.1, hvan hx.2.1 hy.2.1, fun k hk ↦ ?_⟩
  rcases lt_or_ge (A + B) k with hgt | hle
  · rw [hvan hx.1 hy.1 k hgt, hvan hx.2.1 hy.2.1 k hgt]
  · rw [mul_apply_sum_range hx.1 hy.1 k, mul_apply_sum_range hx.2.1 hy.2.1 k]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hi hj
    by_cases hij : i + j = k
    · rw [hx.2.2 i (by omega), hy.2.2 j (by omega)]
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hij), DirectSum.of_eq_of_ne _ _ _ (Ne.symm hij)]

private lemma agreeWithin_finset_prod {ι : Type*} (s : Finset ι) (r : ℕ) (d : ι → ℕ)
    (f g : ι → SymmetricFunction R) (h : ∀ i ∈ s, AgreeWithin r (d i) (f i) (g i)) :
    AgreeWithin r (∑ i ∈ s, d i) (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using agreeWithin_one (R := R) r
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact agreeWithin_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma agreeWithin_finset_sum {ι : Type*} (s : Finset ι) (r D : ℕ)
    (f g : ι → SymmetricFunction R) (h : ∀ i ∈ s, AgreeWithin r D (f i) (g i)) :
    AgreeWithin r D (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using agreeWithin_zero (R := R) r D
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact agreeWithin_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma hsymmZ_apply_eq_zero_of_ne {m : ℤ} {k : ℕ} (h : (k : ℤ) ≠ m) :
    (hsymmZ R m) k = 0 := by
  by_cases hm : 0 ≤ m
  · rw [hsymmZ_of_nonneg hm]; exact DirectSum.of_eq_of_ne _ _ _ (by omega)
  · rw [hsymmZ_of_neg (not_le.mp hm), DirectSum.zero_apply]

private lemma agreeWithin_hsymmZ_add_smul {r : ℕ} {a b : ℤ} (ha : 0 ≤ a)
    (hab : b + (r : ℤ) < a) (c : ℤ) :
    AgreeWithin r a.toNat (hsymmZ R a + c • hsymmZ R b) (hsymmZ R a) := by
  have ha' : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha
  have h1 : ∀ k, a.toNat < k → (hsymmZ R a + c • hsymmZ R b) k = 0 := fun k hk ↦ by
    rw [DirectSum.add_apply, DirectSum.smul_apply,
      hsymmZ_apply_eq_zero_of_ne (m := a) (by omega),
      hsymmZ_apply_eq_zero_of_ne (m := b) (by omega), smul_zero, add_zero]
  have h2 : ∀ k, a.toNat < k → (hsymmZ R a) k = 0 := fun k hk ↦
    hsymmZ_apply_eq_zero_of_ne (m := a) (by omega)
  refine ⟨h1, h2, fun k hk ↦ ?_⟩
  rw [DirectSum.add_apply, DirectSum.smul_apply,
    hsymmZ_apply_eq_zero_of_ne (m := b) (by omega), smul_zero, add_zero]

private lemma agreeWithin_det_of_hsymmZ {n r D : ℕ}
    (M : Matrix (Fin n) (Fin n) (SymmetricFunction R)) (idx : Fin n → Fin n → ℤ)
    (hneg : ∀ i j, idx i j < 0 → M i j = 0)
    (hpos : ∀ i j, 0 ≤ idx i j → AgreeWithin r (idx i j).toNat (M i j) (hsymmZ R (idx i j)))
    (hsum : ∀ σ : Equiv.Perm (Fin n), (∀ i, 0 ≤ idx (σ i) i) → ∑ i : Fin n, idx (σ i) i = D) :
    AgreeWithin r D M.det (Matrix.of fun i j ↦ hsymmZ R (idx i j)).det := by
  rw [Matrix.det_apply, Matrix.det_apply]
  refine agreeWithin_finset_sum Finset.univ r D _ _ fun σ _ ↦ agreeWithin_zsmul _ ?_
  by_cases hall : ∀ i : Fin n, 0 ≤ idx (σ i) i
  · have hD : ∑ i : Fin n, (idx (σ i) i).toNat = D := Nat.cast_injective (R := ℤ) <| by
      rw [Nat.cast_sum, Finset.sum_congr rfl fun i _ ↦ Int.toNat_of_nonneg (hall i), hsum σ hall]
    rw [← hD]
    exact agreeWithin_finset_prod Finset.univ r (fun i ↦ (idx (σ i) i).toNat)
      (fun i ↦ M (σ i) i) (fun i ↦ (Matrix.of fun a b ↦ hsymmZ R (idx a b)) (σ i) i)
      fun i _ ↦ by simpa only [Matrix.of_apply] using hpos (σ i) i (hall i)
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hp1 : (∏ i : Fin n, M (σ i) i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (hneg (σ i₀) i₀ hi₀)
    have hp2 : (∏ i : Fin n, (Matrix.of fun a b ↦ hsymmZ R (idx a b)) (σ i) i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hsymmZ_of_neg hi₀])
    rw [hp1, hp2]; exact agreeWithin_zero r D

private lemma sum_perm_straightIdx (lam : YoungDiagram) (σ : Equiv.Perm (Fin (lam.colLen 0))) :
    ∑ i : Fin (lam.colLen 0), ((lam.rowLen (σ i) : ℤ) - (σ i : ℕ) + (i : ℕ)) = lam.card := by
  rw [Finset.sum_add_distrib,
    Equiv.sum_comp σ (fun k : Fin (lam.colLen 0) ↦ (lam.rowLen k : ℤ) - (k : ℕ)),
    Finset.sum_sub_distrib, sub_add_cancel, ← Nat.cast_sum,
    Fin.sum_univ_eq_sum_range (fun i ↦ lam.rowLen i),
    ← YoungDiagram.card_eq_sum_range_rowLen lam le_rfl]

private lemma agreeWithin_zero_shiftedShape (lam : YoungDiagram) {d : ℕ} (hd : 1 ≤ d) (c : ℤ) :
    AgreeWithin 0 lam.card
      (Matrix.of fun i j : Fin (lam.colLen 0) ↦
        hsymmZ R ((lam.rowLen i : ℤ) - i + j) +
          c • hsymmZ R ((lam.rowLen i : ℤ) - i - j - d)).det
      (DirectSum.of _ lam.card (stableSchur R (shapePartition lam))) := by
  rw [of_stableSchur_shapePartition_eq_det_hsymmZ lam le_rfl]
  refine agreeWithin_det_of_hsymmZ _ _ (fun i j hneg ↦ ?_) (fun i j hpos ↦ ?_)
    fun σ _ ↦ sum_perm_straightIdx lam σ
  · rw [Matrix.of_apply, hsymmZ_of_neg hneg, hsymmZ_of_neg (by omega), smul_zero, add_zero]
  · exact agreeWithin_hsymmZ_add_smul hpos (by omega) c

private lemma agreeWithin_zero_univOrthogonal (lam : YoungDiagram) :
    AgreeWithin 0 lam.card (univOrthogonal R lam)
      (DirectSum.of _ lam.card (stableSchur R (shapePartition lam))) := by
  simpa only [univOrthogonal_def, univOrthogonalMatrix_def, Nat.cast_ofNat, neg_one_zsmul,
    ← sub_eq_add_neg] using agreeWithin_zero_shiftedShape (R := R) lam (d := 2) (by omega) (-1)

private lemma agreeWithin_zero_univSymplectic (lam : YoungDiagram) :
    AgreeWithin 0 lam.card (univSymplectic R lam)
      (DirectSum.of _ lam.card (stableSchur R (shapePartition lam))) := by
  rw [univSymplectic_def, of_stableSchur_shapePartition_eq_det_hsymmZ lam le_rfl]
  refine agreeWithin_det_of_hsymmZ _ _ (fun i j hneg ↦ ?_) (fun i j hpos ↦ ?_)
    fun σ _ ↦ sum_perm_straightIdx lam σ
  · rw [univSymplecticMatrix_apply]
    split_ifs with hj0
    · exact hsymmZ_of_neg (by omega)
    · rw [hsymmZ_of_neg hneg, hsymmZ_of_neg (by omega), add_zero]
  · rw [univSymplecticMatrix_apply]
    split_ifs with hj0
    · rw [show hsymmZ R ((lam.rowLen i : ℤ) - i) =
          hsymmZ R ((lam.rowLen i : ℤ) - i + j) + (0 : ℤ) • hsymmZ R (-1) by simp [hj0]]
      exact agreeWithin_hsymmZ_add_smul hpos (by omega) 0
    · simpa using agreeWithin_hsymmZ_add_smul (R := R) (r := 0) hpos
        (b := (lam.rowLen i : ℤ) - i - j) (by omega) 1

private lemma agreeWithin_zero_univOddOrthogonal (lam : YoungDiagram) :
    AgreeWithin 0 lam.card (univOddOrthogonal R lam)
      (DirectSum.of _ lam.card (stableSchur R (shapePartition lam))) := by
  simpa only [univOddOrthogonal_def, univOddOrthogonalMatrix_def, Nat.cast_one, one_zsmul] using
    agreeWithin_zero_shiftedShape (R := R) lam le_rfl 1

private lemma agreeWithin_zero_univOddOrthogonalMinus (lam : YoungDiagram) :
    AgreeWithin 0 lam.card (univOddOrthogonalMinus R lam)
      (DirectSum.of _ lam.card (stableSchur R (shapePartition lam))) := by
  simpa only [univOddOrthogonalMinus_def, univOddOrthogonalMinusMatrix_def, Nat.cast_one,
    neg_one_zsmul, ← sub_eq_add_neg] using agreeWithin_zero_shiftedShape (R := R) lam le_rfl (-1)

/-- The top-degree ($|\lambda|$) homogeneous component of `univOrthogonal R lam` is $s_\lambda$. -/
@[simp, grind =] theorem univOrthogonal_apply_card (lam : YoungDiagram) :
    univOrthogonal R lam lam.card = stableSchur R (shapePartition lam) := by
  rw [(agreeWithin_zero_univOrthogonal (R := R) lam).2.2 lam.card le_rfl, DirectSum.of_eq_same]

/-- The top-degree ($|\lambda|$) homogeneous component of `univSymplectic R lam` is $s_\lambda$. -/
@[simp, grind =] theorem univSymplectic_apply_card (lam : YoungDiagram) :
    univSymplectic R lam lam.card = stableSchur R (shapePartition lam) := by
  rw [(agreeWithin_zero_univSymplectic (R := R) lam).2.2 lam.card le_rfl, DirectSum.of_eq_same]

/-- The top-degree ($|\lambda|$) homogeneous component of `univOddOrthogonal R lam` is
$s_\lambda$. -/
@[simp, grind =] theorem univOddOrthogonal_apply_card (lam : YoungDiagram) :
    univOddOrthogonal R lam lam.card = stableSchur R (shapePartition lam) := by
  rw [(agreeWithin_zero_univOddOrthogonal (R := R) lam).2.2 lam.card le_rfl, DirectSum.of_eq_same]

/-- The top-degree ($|\lambda|$) homogeneous component of `univOddOrthogonalMinus R lam` is
$s_\lambda$. -/
@[simp, grind =] theorem univOddOrthogonalMinus_apply_card (lam : YoungDiagram) :
    univOddOrthogonalMinus R lam lam.card = stableSchur R (shapePartition lam) := by
  rw [(agreeWithin_zero_univOddOrthogonalMinus (R := R) lam).2.2 lam.card le_rfl,
    DirectSum.of_eq_same]

/-- Every homogeneous component of `univOrthogonal R lam` in degree $d > |\lambda|$ vanishes. -/
theorem univOrthogonal_apply_eq_zero_of_gt (lam : YoungDiagram) {d : ℕ} (hd : lam.card < d) :
    univOrthogonal R lam d = 0 := (agreeWithin_zero_univOrthogonal lam).1 d hd

/-- Every homogeneous component of `univSymplectic R lam` in degree $d > |\lambda|$ vanishes. -/
theorem univSymplectic_apply_eq_zero_of_gt (lam : YoungDiagram) {d : ℕ} (hd : lam.card < d) :
    univSymplectic R lam d = 0 := (agreeWithin_zero_univSymplectic lam).1 d hd

/-- Every homogeneous component of `univOddOrthogonal R lam` in degree $d > |\lambda|$ vanishes. -/
theorem univOddOrthogonal_apply_eq_zero_of_gt (lam : YoungDiagram) {d : ℕ} (hd : lam.card < d) :
    univOddOrthogonal R lam d = 0 := (agreeWithin_zero_univOddOrthogonal lam).1 d hd

/-- Every homogeneous component of `univOddOrthogonalMinus R lam` in degree $d > |\lambda|$
vanishes. -/
theorem univOddOrthogonalMinus_apply_eq_zero_of_gt (lam : YoungDiagram) {d : ℕ}
    (hd : lam.card < d) :
    univOddOrthogonalMinus R lam d = 0 := (agreeWithin_zero_univOddOrthogonalMinus lam).1 d hd

private lemma ne_zero_of_apply_card_eq_stableSchur [Nontrivial R] {x : SymmetricFunction R}
    {lam : YoungDiagram} (hx : x lam.card = stableSchur R (shapePartition lam)) : x ≠ 0 := by
  intro h0
  have hc := congrArg (fun y : SymmetricFunction R ↦
    (stableSchurBasis R lam.card).repr (y lam.card) (shapePartition lam)) h0
  simp [hx, ← stableSchurBasis_apply] at hc

/-- Over any nontrivial commutative ring $R$, $\mathrm{o}_\lambda \ne 0$ for every $\lambda$. -/
theorem univOrthogonal_ne_zero [Nontrivial R] (lam : YoungDiagram) : univOrthogonal R lam ≠ 0 :=
  ne_zero_of_apply_card_eq_stableSchur (univOrthogonal_apply_card lam)

/-- Over any nontrivial commutative ring $R$, $\mathrm{sp}_\lambda \ne 0$ for every $\lambda$. -/
theorem univSymplectic_ne_zero [Nontrivial R] (lam : YoungDiagram) : univSymplectic R lam ≠ 0 :=
  ne_zero_of_apply_card_eq_stableSchur (univSymplectic_apply_card lam)

/-- Over any nontrivial commutative ring $R$, $\mathrm{so}_\lambda \ne 0$ for every $\lambda$. -/
theorem univOddOrthogonal_ne_zero [Nontrivial R] (lam : YoungDiagram) :
    univOddOrthogonal R lam ≠ 0 :=
  ne_zero_of_apply_card_eq_stableSchur (univOddOrthogonal_apply_card lam)

/-- Over any nontrivial commutative ring $R$, $\mathrm{so}^-_\lambda \ne 0$ for every $\lambda$. -/
theorem univOddOrthogonalMinus_ne_zero [Nontrivial R] (lam : YoungDiagram) :
    univOddOrthogonalMinus R lam ≠ 0 :=
  ne_zero_of_apply_card_eq_stableSchur (univOddOrthogonalMinus_apply_card lam)

/-- When $(2 : R) \ne 0$, $\mathrm{so}^-_\lambda \ne -\mathrm{so}_\lambda$ for every $\lambda$. -/
theorem univOddOrthogonalMinus_ne_neg_univOddOrthogonal (lam : YoungDiagram) (h2 : (2 : R) ≠ 0) :
    univOddOrthogonalMinus R lam ≠ -univOddOrthogonal R lam := by
  intro heq
  have hadd : (univOddOrthogonalMinus R lam + univOddOrthogonal R lam) lam.card = 0 := by
    rw [heq, neg_add_cancel, DirectSum.zero_apply]
  have hc := congrArg (fun v ↦ (stableSchurBasis R lam.card).repr v (shapePartition lam)) hadd
  simp only [DirectSum.add_apply, map_add, map_zero, univOddOrthogonalMinus_apply_card,
    univOddOrthogonal_apply_card, ← stableSchurBasis_apply, Module.Basis.repr_self,
    Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.zero_apply] at hc
  exact h2 (by linear_combination hc)

private lemma univOddOrthogonal_apply_of_succ_eq_card {lam : YoungDiagram} {k : ℕ}
    (hk : k + 1 = lam.card) :
    univOddOrthogonal R lam k =
      (DirectSum.of _ (lam.card - (ofPartition (Nat.Partition.ones 1)).card)
        (stableSkewSchur R (ofPartition (Nat.Partition.ones 1)) lam) :
          SymmetricFunction R) k := by
  have hcard_pos : 0 < lam.card := by omega
  have hn_pos : 0 < lam.colLen 0 := Nat.pos_of_ne_zero fun hn0 ↦ hcard_pos.ne' <| by
    rw [YoungDiagram.card_eq_sum_range_rowLen lam (Nat.le_zero.mpr hn0), Finset.range_zero,
      Finset.sum_empty]
  let n := lam.colLen 0
  let j₀ : Fin n := ⟨0, hn_pos⟩
  let M := univOddOrthogonalMatrix R lam n
  let M_lead := M.updateCol j₀ fun i : Fin n ↦ hsymmZ R ((lam.rowLen i : ℤ) - i)
  let M_sub := M.updateCol j₀ fun i : Fin n ↦ hsymmZ R ((lam.rowLen i : ℤ) - i - 1)
  have hsplit : M.det = M_lead.det + M_sub.det := by
    have hM : M = M.updateCol j₀
        ((fun i : Fin n ↦ hsymmZ R ((lam.rowLen i : ℤ) - i)) +
          fun i : Fin n ↦ hsymmZ R ((lam.rowLen i : ℤ) - i - 1)) := by
      ext i j : 1; by_cases hj : j = j₀ <;> [subst hj; skip] <;> simp [M, j₀, *]
    conv_lhs => rw [hM]
    exact Matrix.det_updateCol_add M j₀ _ _
  have hlead_zero : M_lead.det k = 0 := by
    have hag : AgreeWithin 1 lam.card M_lead.det
        (DirectSum.of _ lam.card (stableSchur R (shapePartition lam))) := by
      rw [of_stableSchur_shapePartition_eq_det_hsymmZ lam le_rfl]
      refine agreeWithin_det_of_hsymmZ _ _ (fun i j hneg ↦ ?_) (fun i j hpos ↦ ?_)
        fun σ _ ↦ sum_perm_straightIdx lam σ
      · by_cases hj : j = j₀
        · subst hj; simp only [M_lead, Matrix.updateCol_self]
          exact hsymmZ_of_neg (by simp [j₀] at hneg; omega)
        · simp only [M_lead, Matrix.updateCol_ne hj, M, univOddOrthogonalMatrix_apply]
          rw [hsymmZ_of_neg hneg, hsymmZ_of_neg (by omega), add_zero]
      · by_cases hj : j = j₀
        · subst hj; simp only [M_lead, Matrix.updateCol_self, j₀, Nat.cast_zero, add_zero] at hpos ⊢
          simpa using agreeWithin_hsymmZ_add_smul (R := R) (r := 1) hpos (b := -2) (by omega) 0
        · have hj1 : 1 ≤ (j : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ hj (Fin.ext h0)
          simp only [M_lead, Matrix.updateCol_ne hj, M, univOddOrthogonalMatrix_apply]
          simpa using agreeWithin_hsymmZ_add_smul (R := R) (r := 1) hpos
            (b := (lam.rowLen i : ℤ) - i - j - 1) (by omega) 1
    rw [hag.2.2 k (by omega), DirectSum.of_eq_of_ne _ _ _ (by omega)]
  let box1 := ofPartition (Nat.Partition.ones 1)
  have hbox1_col : box1.colLen 0 = 1 := by
    rw [YoungDiagram.colLen_zero_ofPartition, Nat.Partition.ones_parts]; simp
  have hbox1_row0 : box1.rowLen 0 = 1 := by rw [YoungDiagram.rowLen_ofPartition]; simp
  have hbox1_row_pos : ∀ p : ℕ, 1 ≤ p → box1.rowLen p = 0 := fun p hp ↦
    YoungDiagram.rowLen_eq_zero_of_colLen_le (hbox1_col.symm ▸ hp)
  have hsub_eq : M_sub.det k =
      (DirectSum.of _ (lam.card - box1.card) (stableSkewSchur R box1 lam) :
        SymmetricFunction R) k := by
    have hag : AgreeWithin 0 k M_sub.det
        (DirectSum.of _ (lam.card - box1.card) (stableSkewSchur R box1 lam)) := by
      rw [of_stableSkewSchur_eq_det_hsymmZ box1 lam (hbox1_col.symm ▸ hn_pos) le_rfl]
      refine agreeWithin_det_of_hsymmZ _ _ (fun i j hneg ↦ ?_) (fun i j hpos ↦ ?_) fun σ _ ↦ ?_
      · by_cases hj : j = j₀
        · subst hj
          simp only [M_sub, Matrix.updateCol_self, j₀, hbox1_row0, Nat.cast_one, Nat.cast_zero,
            sub_zero] at hneg ⊢
          exact hsymmZ_of_neg hneg
        · have hj1 : 1 ≤ (j : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ hj (Fin.ext h0)
          simp only [M_sub, Matrix.updateCol_ne hj, M, univOddOrthogonalMatrix_apply,
            hbox1_row_pos j hj1, Nat.cast_zero, zero_sub, sub_neg_eq_add] at hneg ⊢
          rw [hsymmZ_of_neg hneg, hsymmZ_of_neg (by omega), add_zero]
      · by_cases hj : j = j₀
        · subst hj
          simp only [M_sub, Matrix.updateCol_self, j₀, hbox1_row0, Nat.cast_one, Nat.cast_zero,
            sub_zero] at hpos ⊢
          simpa using agreeWithin_hsymmZ_add_smul (R := R) (r := 0) hpos (b := -1) (by omega) 0
        · have hj1 : 1 ≤ (j : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ hj (Fin.ext h0)
          simp only [M_sub, Matrix.updateCol_ne hj, M, univOddOrthogonalMatrix_apply,
            hbox1_row_pos j hj1, Nat.cast_zero, zero_sub, sub_neg_eq_add] at hpos ⊢
          simpa using agreeWithin_hsymmZ_add_smul (R := R) (r := 0) hpos
            (b := (lam.rowLen i : ℤ) - i - j - 1) (by omega) 1
      · have hbox_sum : ∑ i : Fin n, (box1.rowLen i : ℤ) = 1 := by
          rw [Finset.sum_eq_single j₀]
          · simp [j₀, hbox1_row0]
          · intro j _ hj
            simp [hbox1_row_pos j (Nat.pos_of_ne_zero fun h0 ↦ hj (Fin.ext h0))]
          · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
        have hrew : ∑ i : Fin n,
            ((lam.rowLen (σ i) : ℤ) - (σ i : ℕ) - ((box1.rowLen i : ℤ) - (i : ℕ))) =
            (∑ i : Fin n, ((lam.rowLen (σ i) : ℤ) - (σ i : ℕ) + (i : ℕ))) -
              ∑ i : Fin n, (box1.rowLen i : ℤ) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hrew, sum_perm_straightIdx, hbox_sum]; omega
    exact hag.2.2 k le_rfl
  rw [univOddOrthogonal_def, show univOddOrthogonalMatrix R lam (lam.colLen 0) = M from rfl,
    hsplit, DirectSum.add_apply, hlead_zero, zero_add, hsub_eq]

private lemma hallInner_of_stableSchur_of_eq_deg {a b : ℕ} (hab : b = a) (μ : a.Partition)
    (κ : b.Partition) :
    hallInner R (DirectSum.of _ a (stableSchur R μ)) (DirectSum.of _ b (stableSchur R κ)) =
      if κ = hab.symm ▸ μ then 1 else 0 := by
  subst hab
  rw [hallInner_of_of, stableHallInner_stableSchur_left,
    ← stableSchurBasis_apply, Module.Basis.repr_self, Finsupp.single_apply, eq_comm]

private lemma ofPartition_cast_eq {a b : ℕ} (hab : b = a) (μ : a.Partition) :
    ofPartition (hab.symm ▸ μ) = ofPartition μ := by subst hab; rfl

/-- When $\lambda \ne \bot$ and $(2 : R) \ne 0$,
$\mathrm{so}^-_\lambda \ne \mathrm{so}_\lambda$. -/
theorem univOddOrthogonalMinus_ne_univOddOrthogonal {lam : YoungDiagram} (hlam : lam ≠ ⊥)
    (h2 : (2 : R) ≠ 0) :
    univOddOrthogonalMinus R lam ≠ univOddOrthogonal R lam := by
  have hcard_pos : 0 < lam.card := Nat.pos_of_ne_zero fun h0 ↦
    hlam (YoungDiagram.ext (Finset.card_eq_zero.mp h0))
  obtain ⟨c, hc⟩ := YoungDiagram.exists_isCorner hcard_pos
  let ν := lam.erase c
  have hν_succ : ν.card + 1 = lam.card := hc.card_erase
  have hvert : lam.IsVerticalStrip ν := YoungDiagram.isVerticalStrip_iff.mpr fun i ↦ by
    rw [hc.rowLen_erase]; split_ifs with hci
    · subst hci; have := YoungDiagram.mem_iff_lt_rowLen.mp hc.mem; omega
    · exact ⟨le_rfl, Nat.le_succ _⟩
  let box1 := ofPartition (Nat.Partition.ones 1)
  have hbox1_le : box1 ≤ lam := fun d hd ↦ by
    have h00 : (0, 0) ∈ lam := lam.up_left_mem (Nat.zero_le _) (Nat.zero_le _) hc.mem
    have hd1 : d.1 < box1.colLen 0 :=
      YoungDiagram.mem_iff_lt_colLen.mp (box1.up_left_mem le_rfl (Nat.zero_le _) hd)
    rw [YoungDiagram.colLen_zero_ofPartition, Nat.Partition.ones_parts] at hd1
    have hd10 : d.1 = 0 := by simp at hd1; omega
    have hd2 : d.2 < box1.rowLen 0 := YoungDiagram.mem_iff_lt_rowLen.mp (hd10 ▸ hd)
    rw [YoungDiagram.rowLen_ofPartition] at hd2
    have hd20 : d.2 = 0 := by simp at hd2; omega
    have hd0 : d = (0, 0) := Prod.ext hd10 hd20
    exact hd0 ▸ h00
  have hbox1_esymm :
      (DirectSum.of _ box1.card (stableSchur R (shapePartition box1)) : SymmetricFunction R) =
        DirectSum.of _ 1 (stableEsymm R 1) :=
    ext_specialization fun d ↦ by
      rw [specialization_of, specialization_of, coe_stableSymmetricProj_stableSchur,
        coe_stableSymmetricProj_stableEsymm, schurPoly_fin_shapePartition, ← schurPoly_ones,
        schurPoly_eq_rename, rename_diagramSchurPoly]
  have hpair_so :
      hallInner R (univOddOrthogonal R lam)
        (DirectSum.of _ ν.card (stableSchur R (shapePartition ν))) = 1 := by
    rw [hallInner_of_right, univOddOrthogonal_apply_of_succ_eq_card hν_succ, ← hallInner_of_right,
      hallInner_of_stableSkewSchur_left hbox1_le, hbox1_esymm, of_stableEsymm_mul_of_stableSchur,
      map_sum]
    let μ₀ : (ν.card + 1).Partition := hν_succ ▸ shapePartition lam
    rw [Finset.sum_eq_single μ₀]
    · rw [hallInner_of_stableSchur_of_eq_deg hν_succ (shapePartition lam) μ₀, ite_eq_left rfl]
    · intro μ _ hμne
      rw [hallInner_of_stableSchur_of_eq_deg hν_succ (shapePartition lam) μ, ite_eq_right hμne]
    · intro hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, μ₀,
        ofPartition_cast_eq hν_succ (shapePartition lam), ofPartition_shapePartition] at hnot
      exact (hnot hvert).elim
  have hsum_deg : (univOddOrthogonalMinus R lam + univOddOrthogonal R lam) ν.card = 0 := by
    have hdeg : (univOddOrthogonalMinus R lam : SymmetricFunction R) =
        ((-1 : R) ^ lam.card) • degreeSignAlgEquiv R (univOddOrthogonal R lam) := by
      rw [univOddOrthogonalMinus_eq_degreeSignAlgEquiv, Algebra.smul_def, map_pow, map_neg,
        map_one]
    rw [DirectSum.add_apply, hdeg, DirectSum.smul_apply, degreeSignAlgEquiv_apply_degree,
      smul_smul, ← pow_add, show lam.card + ν.card = 2 * ν.card + 1 by omega]
    conv_lhs => rhs; rw [← one_smul R (univOddOrthogonal R lam ν.card)]
    rw [← add_smul, show (-1 : R) ^ (2 * ν.card + 1) + 1 = 0 by
      rw [pow_add, pow_one, (even_two_mul ν.card).neg_one_pow]; ring, zero_smul]
  intro heq
  have hpair_sum :
      hallInner R (univOddOrthogonalMinus R lam + univOddOrthogonal R lam)
        (DirectSum.of _ ν.card (stableSchur R (shapePartition ν))) = 0 := by
    rw [hallInner_of_right, hsum_deg, map_zero, LinearMap.zero_apply]
  rw [map_add, LinearMap.add_apply, heq, hpair_so] at hpair_sum
  exact h2 (by linear_combination hpair_sum)
end TopDegreeAndNonVanishing

end TauCeti.SymmetricFunction
