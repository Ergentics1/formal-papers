module

public import PaperLib.LinearAlgebra.Matrix.GroupInverse
public import PaperLib.RingTheory.GeneralizedInverse.SpectralIdempotent
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.Matrix.Reindex

import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.ComputeDegree

/-!
# Similarity Conjugation, Annihilating Polynomials, and Minimal-Polynomial Drazin Index

This module extends `PaperLib.RingTheory.GeneralizedInverse` with unit-conjugation similarity
invariance, annihilating-polynomial Drazin invertibility criteria, and the exact identification of
the algebraic Drazin index with the multiplicity of $0$ as a root of the minimal polynomial over a
field:

1. **Unit conjugation and matrix reindex similarity**: bundled ring and algebra equivalences
   `Units.conjRingEquiv` and `Units.conjAlgEquiv` ($a \mapsto u a u^{-1}$), preserving Drazin
   invertibility, Drazin index, and minimal polynomial while transforming $a^d$ to $u a^d u^{-1}$,
   together with matrix unit-similarity (`Matrix.drazinInverse_conj`) and permutation reindexing
   (`Matrix.isDrazinInvertible_reindex`, `Matrix.minpoly_reindex`; `Matrix.drazinIndex_reindex`
   and `Matrix.drazinInverse_reindex` are re-exported from
   `PaperLib.LinearAlgebra.Matrix.GroupInverse`).
2. **One-sided power stabilization and annihilating polynomials**: the monoid stabilization formula
   `IsDrazinInverseOf.pow_mul_pow_succ_eq` ($a^k = a^{k+1} x \implies a^k x^{k+1} = a^d$ without
   assuming commutativity between $a$ and $x$), and the annihilating-polynomial criterion for
   $\lambda^k g(\lambda)$ with $g(0) \in R^\times$ in any associative $R$-algebra
   (`IsDrazinInvertible.of_aeval_X_pow_mul_eq_zero`,
   `drazinInverse_eq_of_aeval_X_pow_mul_eq_zero`).
3. **Minimal-polynomial multiplicity equals Drazin index**: for every integral element $a$ of a
   unital algebra over a field $K$ (in particular, every square matrix over a field $K$), $a$ is
   Drazin invertible and $\mathrm{ind}(a)$ coincides with `(minpoly K a).rootMultiplicity 0`
   (`IsIntegral.drazinIndex_eq_rootMultiplicity_minpoly`,
   `Matrix.drazinIndex_eq_rootMultiplicity_minpoly`), yielding an exact index criterion from a pair
   of annihilating and non-annihilating polynomials
   (`IsIntegral.drazinIndex_eq_of_aeval_X_pow_mul`).
4. **Matrix witnesses on `Fin 3`**: a nilpotent upper shift of index `3` and a cyclic permutation
   matrix of index `0`, illustrating minimal-polynomial root multiplicity vs group invertibility.

## Main declarations

- `Units.conjRingEquiv`, `Units.conjAlgEquiv`, `isDrazinInvertible_conj`, `drazinIndex_conj`,
  `drazinInverse_conj`, `minpoly_conj`
- `Matrix.isDrazinInvertible_reindex`, `Matrix.minpoly_reindex`, `Matrix.isDrazinInvertible_conj`,
  `Matrix.drazinIndex_conj`, `Matrix.drazinInverse_conj`, `Matrix.minpoly_conj`
- `IsDrazinInverseOf.pow_mul_pow_succ_eq`,
  `drazinInverse_eq_pow_mul_pow_succ_of_drazinIndex_le`,
  `pow_eq_pow_succ_mul_of_aeval_X_pow_mul_eq_zero`,
  `IsDrazinInvertible.of_aeval_X_pow_mul_eq_zero`,
  `drazinIndex_le_of_aeval_X_pow_mul_eq_zero`,
  `drazinInverse_eq_of_aeval_X_pow_mul_eq_zero`
- `IsDrazinInvertible.isGroupInvertible_iff_drazinIndex_le_one`,
  `IsIntegral.isDrazinInvertible`, `IsIntegral.rootMultiplicity_minpoly_le_of_isDrazinInverseOf`,
  `IsIntegral.drazinIndex_eq_rootMultiplicity_minpoly`,
  `IsIntegral.rootMultiplicity_minpoly_eq_of_aeval_X_pow_mul`,
  `IsIntegral.drazinIndex_eq_of_aeval_X_pow_mul`,
  `IsIntegral.isGroupInvertible_iff_rootMultiplicity_minpoly_le_one`
- `Matrix.isDrazinInvertible`, `Matrix.drazinIndex_eq_rootMultiplicity_minpoly`,
  `Matrix.drazinIndex_eq_of_aeval_X_pow_mul`,
  `Matrix.drazinIndex_jordanShiftThree`, `Matrix.drazinIndex_cyclePermThree`
-/

@[expose] public section

open Polynomial

/-! ### Conjugation Similarity and Matrix Reindexing -/

section UnitConjugation

namespace Units

/-- Conjugation by a unit `u : Aˣ` as a ring automorphism `A ≃+* A` sending `a` to
`(u : A) * a * (↑u⁻¹ : A)`. -/
def conjRingEquiv {A : Type*} [Semiring A] (u : Aˣ) : A ≃+* A where
  toFun a := (u : A) * a * (↑u⁻¹ : A)
  invFun a := (↑u⁻¹ : A) * a * (u : A)
  left_inv a := by
    calc (↑u⁻¹ : A) * ((u : A) * a * (↑u⁻¹ : A)) * (u : A)
        = ((↑u⁻¹ : A) * (u : A)) * a * ((↑u⁻¹ : A) * (u : A)) := by simp only [mul_assoc]
      _ = a := by simp only [Units.inv_mul, one_mul, mul_one]
  right_inv a := by
    calc (u : A) * ((↑u⁻¹ : A) * a * (u : A)) * (↑u⁻¹ : A)
        = ((u : A) * (↑u⁻¹ : A)) * a * ((u : A) * (↑u⁻¹ : A)) := by simp only [mul_assoc]
      _ = a := by simp only [Units.mul_inv, one_mul, mul_one]
  map_mul' a b := by
    calc (u : A) * (a * b) * (↑u⁻¹ : A)
        = (u : A) * a * ((↑u⁻¹ : A) * (u : A)) * b * (↑u⁻¹ : A) := by simp [mul_assoc]
      _ = ((u : A) * a * (↑u⁻¹ : A)) * ((u : A) * b * (↑u⁻¹ : A)) := by simp only [mul_assoc]
  map_add' a b := by simp only [mul_add, add_mul]

@[simp] theorem conjRingEquiv_apply {A : Type*} [Semiring A] (u : Aˣ) (a : A) :
    conjRingEquiv u a = (u : A) * a * (↑u⁻¹ : A) := rfl

@[simp] theorem conjRingEquiv_symm {A : Type*} [Semiring A] (u : Aˣ) :
    (conjRingEquiv u).symm = conjRingEquiv u⁻¹ := rfl

/-- Conjugation by a unit `u : Aˣ` as an `R`-algebra automorphism `A ≃ₐ[R] A` sending `a` to
`(u : A) * a * (↑u⁻¹ : A)`. -/
def conjAlgEquiv (R : Type*) {A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (u : Aˣ) : A ≃ₐ[R] A where
  __ := conjRingEquiv u
  commutes' r := by
    change (u : A) * algebraMap R A r * (↑u⁻¹ : A) = algebraMap R A r
    rw [← Algebra.commutes r (u : A), mul_assoc, Units.mul_inv, mul_one]

@[simp] theorem conjAlgEquiv_apply {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (u : Aˣ) (a : A) : conjAlgEquiv R u a = (u : A) * a * (↑u⁻¹ : A) := rfl

@[simp] theorem conjAlgEquiv_symm {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (u : Aˣ) : (conjAlgEquiv R u).symm = conjAlgEquiv R u⁻¹ :=
  AlgEquiv.ext fun _ ↦ rfl

end Units

section SemiringConj

variable {A : Type*} [Semiring A]

/-- Unit conjugation preserves and reflects Drazin invertibility. -/
theorem isDrazinInvertible_conj (u : Aˣ) (a : A) :
    IsDrazinInvertible ((u : A) * a * (↑u⁻¹ : A)) ↔ IsDrazinInvertible a :=
  (Units.conjRingEquiv u).isDrazinInvertible_iff

/-- Unit conjugation preserves the Drazin index. -/
@[simp] theorem drazinIndex_conj (u : Aˣ) (a : A) :
    drazinIndex ((u : A) * a * (↑u⁻¹ : A)) = drazinIndex a :=
  (Units.conjRingEquiv u).drazinIndex_apply a

/-- Unit conjugation transforms the Drazin inverse compatibly:
$(u a u^{-1})^d = u a^d u^{-1}$. -/
@[simp] theorem drazinInverse_conj (u : Aˣ) (a : A) :
    drazinInverse ((u : A) * a * (↑u⁻¹ : A)) = (u : A) * drazinInverse a * (↑u⁻¹ : A) :=
  ((Units.conjRingEquiv u).map_drazinInverse a).symm

end SemiringConj

/-- Unit conjugation preserves the minimal polynomial in any unital algebra over a commutative
ring. -/
@[simp] theorem minpoly_conj {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (u : Aˣ)
    (a : A) :
    minpoly R ((u : A) * a * (↑u⁻¹ : A)) = minpoly R a :=
  minpoly.algEquiv_eq (Units.conjAlgEquiv R u) a

end UnitConjugation

namespace Matrix

section Reindex

variable {R m n : Type*} [CommSemiring R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Permutation similarity (reindexing) preserves and reflects Drazin invertibility of matrices. -/
theorem isDrazinInvertible_reindex (e : m ≃ n) (M : Matrix m m R) :
    IsDrazinInvertible (M.reindex e e) ↔ IsDrazinInvertible M :=
  (Matrix.reindexRingEquiv R e).isDrazinInvertible_iff

/-- Permutation similarity (reindexing) preserves the minimal polynomial of square matrices over any
commutative ring. -/
theorem minpoly_reindex {S : Type*} [CommRing S] (e : m ≃ n) (M : Matrix m m S) :
    minpoly S (M.reindex e e) = minpoly S M :=
  minpoly.algEquiv_eq (Matrix.reindexAlgEquiv S S e) M

end Reindex

section MatrixSimilarity

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

private noncomputable def matrixUnitOfDet {U : Matrix n n R} (hU : IsUnit U.det) :
    (Matrix n n R)ˣ :=
  (Matrix.isUnit_iff_isUnit_det U).mpr hU |>.unit

private theorem matrixUnitOfDet_val {U : Matrix n n R} (hU : IsUnit U.det) :
    (matrixUnitOfDet hU : Matrix n n R) = U :=
  rfl

private theorem matrixUnitOfDet_inv_val {U : Matrix n n R} (hU : IsUnit U.det) :
    (↑(matrixUnitOfDet hU)⁻¹ : Matrix n n R) = U⁻¹ := by
  let u := matrixUnitOfDet hU
  calc (↑u⁻¹ : Matrix n n R) = (↑u⁻¹ : Matrix n n R) * (U * U⁻¹) := by
        rw [Matrix.mul_nonsing_inv U hU, mul_one]
    _ = ((↑u⁻¹ : Matrix n n R) * (u : Matrix n n R)) * U⁻¹ := by rw [Matrix.mul_assoc]; rfl
    _ = U⁻¹ := by rw [Units.inv_mul, one_mul]

/-- Similarity by an invertible matrix `U` preserves and reflects Drazin invertibility of `A`. -/
theorem isDrazinInvertible_conj {U : Matrix n n R} (hU : IsUnit U.det) (A : Matrix n n R) :
    IsDrazinInvertible (U * A * U⁻¹) ↔ IsDrazinInvertible A := by
  simpa [matrixUnitOfDet_val hU, matrixUnitOfDet_inv_val hU] using
    _root_.isDrazinInvertible_conj (matrixUnitOfDet hU) A

/-- Similarity by an invertible matrix `U` preserves the Drazin index:
$\mathrm{ind}(U A U^{-1}) = \mathrm{ind}(A)$. -/
theorem drazinIndex_conj {U : Matrix n n R} (hU : IsUnit U.det) (A : Matrix n n R) :
    drazinIndex (U * A * U⁻¹) = drazinIndex A := by
  simpa [matrixUnitOfDet_val hU, matrixUnitOfDet_inv_val hU] using
    _root_.drazinIndex_conj (matrixUnitOfDet hU) A

/-- Similarity by an invertible matrix `U` transforms the Drazin inverse compatibly:
$(U A U^{-1})^d = U A^d U^{-1}$. -/
theorem drazinInverse_conj {U : Matrix n n R} (hU : IsUnit U.det) (A : Matrix n n R) :
    drazinInverse (U * A * U⁻¹) = U * drazinInverse A * U⁻¹ := by
  simpa [matrixUnitOfDet_val hU, matrixUnitOfDet_inv_val hU] using
    _root_.drazinInverse_conj (matrixUnitOfDet hU) A

/-- Similarity by an invertible matrix `U` preserves the minimal polynomial:
$\psi_{U A U^{-1}} = \psi_A$. -/
theorem minpoly_conj {U : Matrix n n R} (hU : IsUnit U.det) (A : Matrix n n R) :
    minpoly R (U * A * U⁻¹) = minpoly R A := by
  simpa [matrixUnitOfDet_val hU, matrixUnitOfDet_inv_val hU] using
    _root_.minpoly_conj (matrixUnitOfDet hU) A

end MatrixSimilarity

end Matrix

/-! ### Power Stabilization and Annihilating Polynomials -/

section MonoidStabilization

variable {A : Type*} [Monoid A]

/-- If $d$ is an index-$k$ Drazin inverse of $a$ and $x$ satisfies the one-sided equation
$a^k = a^{k + 1} x$ in a monoid $A$ (without assuming $a x = x a$), then $a^k x^{k + 1} = d$. -/
theorem IsDrazinInverseOf.pow_mul_pow_succ_eq {a d x : A} {k : ℕ}
    (hd : IsDrazinInverseOf a d k) (hx : a ^ k = a ^ (k + 1) * x) :
    a ^ k * x ^ (k + 1) = d := by
  have hdeq : d = d ^ (k + 1) * a ^ k := eq_pow_succ_mul_pow_of_commute_of_mul_self hd.1 hd.2.1 k
  have hdax : d * a * x = d := by
    calc d * a * x = (d ^ (k + 1) * a ^ k) * a * x := by rw [← hdeq]
      _ = d ^ (k + 1) * (a ^ (k + 1) * x) := by rw [pow_succ a k]; simp only [mul_assoc]
      _ = d := by rw [← hx, ← hdeq]
  have hakx : a ^ k * x = a ^ k * d := by
    calc a ^ k * x = (a ^ k * d * a) * x := by rw [hd.2.2]
      _ = a ^ k * (d * a * x) := by simp only [mul_assoc]
      _ = a ^ k * d := by rw [hdax]
  have hstep : ∀ m : ℕ, m ≤ k → a ^ k * x ^ (m + 1) = a ^ (k - m) * d := by
    intro m
    induction m with
    | zero => intro _; simpa [pow_one] using hakx
    | succ m ih =>
      intro hmk
      have hkm : k - m = (k - (m + 1)) + 1 := by omega
      calc a ^ k * x ^ (m + 2) = (a ^ k * x ^ (m + 1)) * x := by
            rw [pow_succ x (m + 1), ← mul_assoc]
        _ = (a ^ (k - m) * d) * x := by rw [ih (Nat.le_of_succ_le hmk)]
        _ = a ^ (k - (m + 1)) * (a * d * x) := by
          rw [hkm, pow_succ a (k - (m + 1))]; simp only [mul_assoc]
        _ = a ^ (k - (m + 1)) * d := by rw [hd.1.eq, hdax]
  simpa [Nat.sub_self] using hstep k le_rfl

/-- If $a$ is Drazin invertible in a monoid with zero $A$, $\mathrm{ind}(a) \le k$, and
$a^k = a^{k + 1} x$, then $a^d = a^k x^{k + 1}$. -/
theorem drazinInverse_eq_pow_mul_pow_succ_of_drazinIndex_le {M : Type*} [Monoid M] [Zero M]
    {a x : M} {k : ℕ} (ha : IsDrazinInvertible a) (hk : drazinIndex a ≤ k)
    (hx : a ^ k = a ^ (k + 1) * x) :
    drazinInverse a = a ^ k * x ^ (k + 1) := by
  have hd := ha.isDrazinInverseOf_drazinInverse.mono hk
  exact (hd.pow_mul_pow_succ_eq hx).symm

end MonoidStabilization

section AnnihilatingPolynomial

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

private theorem commute_algebra_aeval {a : A} (p : R[X]) : Commute a (aeval a p) :=
  p.induction_on
    (fun r ↦ by simp only [aeval_C]; exact (Algebra.commutes r a).symm)
    (fun p q hp hq ↦ by simp only [map_add]; exact hp.add_right hq)
    (fun _ r h ↦ by
      simp only [map_mul, map_pow, aeval_C, aeval_X, pow_succ, ← mul_assoc] at h ⊢
      exact h.mul_right (Commute.refl a))

/-- If $X^k g(X)$ annihilates $a \in A$ and $g(0) \in R^\times$, then
$x := -g(0)^{-1} \cdot \mathrm{div}_X(g)(a)$ commutes with $a$ and satisfies
$a^k = a^{k + 1} x$. -/
theorem pow_eq_pow_succ_mul_of_aeval_X_pow_mul_eq_zero {a : A} {k : ℕ} {g : R[X]}
    (hg0 : IsUnit (g.coeff 0)) (hann : aeval a (X ^ k * g) = 0) :
    a ^ k = a ^ (k + 1) * (-(↑hg0.unit⁻¹ : R) • aeval a g.divX) := by
  have hdiv := X_mul_divX_add g
  have hev := congrArg (aeval a) (congrArg (fun p : R[X] ↦ X ^ k * p) hdiv)
  rw [hann] at hev
  simp only [mul_add, map_add, map_mul, map_pow, aeval_X, aeval_C] at hev
  have hev' : a ^ (k + 1) * aeval a g.divX + a ^ k * algebraMap R A (g.coeff 0) = 0 := by
    rw [pow_succ a k, mul_assoc]
    exact hev
  have h1 : a ^ k * algebraMap R A (g.coeff 0) = -(a ^ (k + 1) * aeval a g.divX) :=
    eq_neg_of_add_eq_zero_right hev'
  calc a ^ k = (1 : R) • a ^ k := (one_smul R _).symm
    _ = ((↑hg0.unit⁻¹ : R) * (hg0.unit : R)) • a ^ k := by rw [Units.inv_mul]
    _ = ((↑hg0.unit⁻¹ : R) * g.coeff 0) • a ^ k := by rw [hg0.unit_spec]
    _ = (↑hg0.unit⁻¹ : R) • (a ^ k * algebraMap R A (g.coeff 0)) := by
      rw [mul_smul]
      congr 1
      rw [Algebra.smul_def, Algebra.commutes]
    _ = a ^ (k + 1) * (-(↑hg0.unit⁻¹ : R) • aeval a g.divX) := by
      rw [h1, smul_neg, ← neg_smul, ← mul_smul_comm]

/-- **Annihilating-polynomial Drazin criterion**: if $X^k g(X)$ annihilates $a \in A$ and
$g(0) \in R^\times$, then $a$ is Drazin invertible with $\mathrm{ind}(a) \le k$. -/
theorem IsDrazinInvertible.of_aeval_X_pow_mul_eq_zero {a : A} {k : ℕ} {g : R[X]}
    (hg0 : IsUnit (g.coeff 0)) (hann : aeval a (X ^ k * g) = 0) :
    IsDrazinInvertible a := by
  let x : A := -(↑hg0.unit⁻¹ : R) • aeval a g.divX
  have hcomm : Commute a x := (commute_algebra_aeval g.divX).smul_right _
  have hpow : a ^ (k + 1) * x = a ^ k :=
    (pow_eq_pow_succ_mul_of_aeval_X_pow_mul_eq_zero hg0 hann).symm
  exact hcomm.isDrazinInvertible_of_pow_succ_mul_eq hpow

/-- If $X^k g(X)$ annihilates $a \in A$ and $g(0) \in R^\times$, then $\mathrm{ind}(a) \le k$. -/
theorem drazinIndex_le_of_aeval_X_pow_mul_eq_zero {a : A} {k : ℕ} {g : R[X]}
    (hg0 : IsUnit (g.coeff 0)) (hann : aeval a (X ^ k * g) = 0) :
    drazinIndex a ≤ k := by
  let x : A := -(↑hg0.unit⁻¹ : R) • aeval a g.divX
  have hcomm : Commute a x := (commute_algebra_aeval g.divX).smul_right _
  have hpow : a ^ (k + 1) * x = a ^ k :=
    (pow_eq_pow_succ_mul_of_aeval_X_pow_mul_eq_zero hg0 hann).symm
  exact (hcomm.isDrazinInverseOf_mul_mul_pow_of_pow_succ_mul_eq hpow).drazinIndex_le

/-- Explicit Drazin inverse formula from an annihilating polynomial $X^k g(X)$ with
$g(0) \in R^\times$: letting $x = -g(0)^{-1} \mathrm{div}_X(g)(a)$, we have
$a^d = a^k x^{k + 1}$. -/
theorem drazinInverse_eq_of_aeval_X_pow_mul_eq_zero {a : A} {k : ℕ} {g : R[X]}
    (hg0 : IsUnit (g.coeff 0)) (hann : aeval a (X ^ k * g) = 0) :
    drazinInverse a = a ^ k * (-(↑hg0.unit⁻¹ : R) • aeval a g.divX) ^ (k + 1) := by
  exact drazinInverse_eq_pow_mul_pow_succ_of_drazinIndex_le
    (IsDrazinInvertible.of_aeval_X_pow_mul_eq_zero hg0 hann)
    (drazinIndex_le_of_aeval_X_pow_mul_eq_zero hg0 hann)
    (pow_eq_pow_succ_mul_of_aeval_X_pow_mul_eq_zero hg0 hann)

end AnnihilatingPolynomial

/-! ### Minimal-Polynomial Zero Multiplicity and Drazin Index -/

section MinpolyDrazinIndex

/-- For a Drazin-invertible element $a$ of a monoid $A$, group invertibility is equivalent to
$\mathrm{ind}(a) \le 1$. -/
theorem IsDrazinInvertible.isGroupInvertible_iff_drazinIndex_le_one {M : Type*} [Monoid M]
    {a : M} (ha : IsDrazinInvertible a) : IsGroupInvertible a ↔ drazinIndex a ≤ 1 :=
  ⟨fun ⟨_, hx⟩ ↦ hx.drazinIndex_le, fun h ↦ by
    rcases ha.exists_isDrazinInverseOf_drazinIndex with ⟨x, hx⟩
    exact ⟨x, hx.mono h⟩⟩

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

private theorem isCoprime_X_of_coeff_zero_ne_zero {f : K[X]} (hf0 : f.coeff 0 ≠ 0) :
    IsCoprime (X : K[X]) f := by
  refine ⟨-(C (f.coeff 0)⁻¹ * f.divX), C (f.coeff 0)⁻¹, ?_⟩
  have hsub : f - X * f.divX = C (f.coeff 0) := sub_eq_of_eq_add' (X_mul_divX_add f).symm
  calc -(C (f.coeff 0)⁻¹ * f.divX) * X + C (f.coeff 0)⁻¹ * f
      = C (f.coeff 0)⁻¹ * (f - X * f.divX) := by ring
    _ = C (f.coeff 0)⁻¹ * C (f.coeff 0) := by rw [hsub]
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hf0, map_one]

private theorem minpoly_eq_X_pow_mul_divByMonic_zero {a : A} (ha : IsIntegral K a) :
    minpoly K a =
        X ^ (minpoly K a).rootMultiplicity 0 *
          (minpoly K a /ₘ (X - C (0 : K)) ^ (minpoly K a).rootMultiplicity 0) ∧
      (minpoly K a /ₘ (X - C (0 : K)) ^ (minpoly K a).rootMultiplicity 0) ≠ 0 ∧
      (minpoly K a /ₘ (X - C (0 : K)) ^ (minpoly K a).rootMultiplicity 0).coeff 0 ≠ 0 := by
  have hne : minpoly K a ≠ 0 := minpoly.ne_zero ha
  have hfac : minpoly K a =
      X ^ (minpoly K a).rootMultiplicity 0 *
        (minpoly K a /ₘ (X - C (0 : K)) ^ (minpoly K a).rootMultiplicity 0) := by
    simpa [C_0, sub_zero] using (pow_mul_divByMonic_rootMultiplicity_eq (minpoly K a) 0).symm
  have hh0 :
      (minpoly K a /ₘ (X - C (0 : K)) ^ (minpoly K a).rootMultiplicity 0).coeff 0 ≠ 0 := by
    simpa [coeff_zero_eq_eval_zero] using
      eval_divByMonic_pow_rootMultiplicity_ne_zero (0 : K) hne
  exact ⟨hfac, fun h0 ↦ hh0 (by rw [h0, coeff_zero]), hh0⟩

/-- Every element $a \in A$ integral over a field $K$ is Drazin invertible. -/
theorem IsIntegral.isDrazinInvertible {a : A} (ha : IsIntegral K a) :
    IsDrazinInvertible a := by
  set r := (minpoly K a).rootMultiplicity 0
  set h := minpoly K a /ₘ (X - C (0 : K)) ^ r
  obtain ⟨hfac, _, hh0⟩ := minpoly_eq_X_pow_mul_divByMonic_zero ha
  have hann : aeval a (X ^ r * h) = 0 := by rw [← hfac, minpoly.aeval]
  exact IsDrazinInvertible.of_aeval_X_pow_mul_eq_zero hh0.isUnit hann

/-- Any index-$m$ Drazin inverse forces `(minpoly K a).rootMultiplicity 0 ≤ m` when $a$ is integral
over a field $K$. -/
theorem IsIntegral.rootMultiplicity_minpoly_le_of_isDrazinInverseOf {a x : A} {m : ℕ}
    (ha : IsIntegral K a) (hx : IsDrazinInverseOf a x m) :
    (minpoly K a).rootMultiplicity 0 ≤ m := by
  set r := (minpoly K a).rootMultiplicity 0
  set h := minpoly K a /ₘ (X - C (0 : K)) ^ r
  obtain ⟨hfac, hhne, _⟩ := minpoly_eq_X_pow_mul_divByMonic_zero ha
  by_contra! hmr
  have hpow : ∀ j : ℕ, x ^ j * a ^ (m + j) = a ^ m := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc x ^ (j + 1) * a ^ (m + (j + 1))
          = x ^ j * (x * a ^ (m + j + 1)) := by
            rw [pow_succ x j, ← add_assoc, mul_assoc]
        _ = x ^ j * a ^ (m + j) := by
          rw [hx.mul_pow_succ_eq_pow (Nat.le_add_right m j)]
        _ = a ^ m := ih
  have hm_ann : aeval a (X ^ m * h) = 0 := by
    have har : a ^ r * aeval a h = 0 := by
      have haev : aeval a (X ^ r * h) = 0 := by rw [← hfac, minpoly.aeval]
      simpa only [map_mul, map_pow, aeval_X] using haev
    calc aeval a (X ^ m * h) = a ^ m * aeval a h := by simp
      _ = (x ^ (r - m) * a ^ (m + (r - m))) * aeval a h := by rw [hpow (r - m)]
      _ = x ^ (r - m) * (a ^ r * aeval a h) := by
        rw [Nat.add_sub_cancel' hmr.le, mul_assoc]
      _ = 0 := by rw [har, mul_zero]
  have hdvd : (X : K[X]) ^ r * h ∣ X ^ m * h := hfac ▸ minpoly.dvd K a hm_ann
  have hxpow : (X : K[X]) ^ r ∣ X ^ m := (mul_dvd_mul_iff_right hhne).mp hdvd
  have hrle : r ≤ m := by
    have hdeg := Polynomial.natDegree_le_of_dvd hxpow (pow_ne_zero m Polynomial.X_ne_zero)
    simpa using hdeg
  exact Nat.not_le_of_gt hmr hrle

/-- **Minimal-polynomial index theorem**: for every element $a$ integral over a field $K$,
$\mathrm{ind}(a)$ equals the multiplicity of $0$ as a root of the minimal polynomial
`minpoly K a`. -/
theorem IsIntegral.drazinIndex_eq_rootMultiplicity_minpoly {a : A} (ha : IsIntegral K a) :
    drazinIndex a = (minpoly K a).rootMultiplicity 0 := by
  set r := (minpoly K a).rootMultiplicity 0
  set h := minpoly K a /ₘ (X - C (0 : K)) ^ r
  obtain ⟨hfac, _, hh0⟩ := minpoly_eq_X_pow_mul_divByMonic_zero ha
  have hann : aeval a (X ^ r * h) = 0 := by rw [← hfac, minpoly.aeval]
  refine le_antisymm (drazinIndex_le_of_aeval_X_pow_mul_eq_zero hh0.isUnit hann) ?_
  rcases ha.isDrazinInvertible.exists_isDrazinInverseOf_drazinIndex with ⟨x, hx⟩
  exact ha.rootMultiplicity_minpoly_le_of_isDrazinInverseOf hx

/-- Exact root multiplicity of $0$ in `minpoly K a` via an annihilating polynomial $X^k f$ with
$f(0) \neq 0$ and non-annihilation of $X^{k - 1} f$ when $k > 0$. -/
theorem IsIntegral.rootMultiplicity_minpoly_eq_of_aeval_X_pow_mul {a : A} (ha : IsIntegral K a)
    {k : ℕ} {f : K[X]} (hf0 : f.coeff 0 ≠ 0) (hann : aeval a (X ^ k * f) = 0)
    (hmin : k = 0 ∨ aeval a (X ^ (k - 1) * f) ≠ 0) :
    (minpoly K a).rootMultiplicity 0 = k := by
  set r := (minpoly K a).rootMultiplicity 0
  set h := minpoly K a /ₘ (X - C (0 : K)) ^ r
  obtain ⟨hfac, _, hh0⟩ := minpoly_eq_X_pow_mul_divByMonic_zero ha
  have hdvd : X ^ r * h ∣ X ^ k * f := hfac ▸ minpoly.dvd K a hann
  have hxpow : (X : K[X]) ^ r ∣ X ^ k :=
    (isCoprime_X_of_coeff_zero_ne_zero hf0).pow_left.dvd_of_dvd_mul_right
      (dvd_trans (dvd_mul_right _ _) hdvd)
  have hrle : r ≤ k := by
    have hdeg := Polynomial.natDegree_le_of_dvd hxpow (pow_ne_zero k Polynomial.X_ne_zero)
    simpa using hdeg
  rcases hmin with rfl | hprev
  · exact Nat.le_zero.mp hrle
  · refine le_antisymm hrle ?_
    by_contra! hlt
    have hh_dvd_f : h ∣ f :=
      (isCoprime_X_of_coeff_zero_ne_zero hh0).symm.pow_right.dvd_of_dvd_mul_left
        (dvd_trans (dvd_mul_left _ _) hdvd)
    have hrk1 : r ≤ k - 1 := Nat.le_pred_of_lt hlt
    have hdvd_prev : minpoly K a ∣ X ^ (k - 1) * f := by
      rw [hfac]
      exact mul_dvd_mul (pow_dvd_pow X hrk1) hh_dvd_f
    exact hprev (minpoly.dvd_iff.mp hdvd_prev)

/-- Exact Drazin index of an integral element $a$ via an annihilating polynomial $X^k f$ with
$f(0) \neq 0$ and non-annihilation of $X^{k - 1} f$ when $k > 0$. -/
theorem IsIntegral.drazinIndex_eq_of_aeval_X_pow_mul {a : A} (ha : IsIntegral K a)
    {k : ℕ} {f : K[X]} (hf0 : f.coeff 0 ≠ 0) (hann : aeval a (X ^ k * f) = 0)
    (hmin : k = 0 ∨ aeval a (X ^ (k - 1) * f) ≠ 0) :
    drazinIndex a = k :=
  ha.drazinIndex_eq_rootMultiplicity_minpoly.trans
    (ha.rootMultiplicity_minpoly_eq_of_aeval_X_pow_mul hf0 hann hmin)

/-- An integral element $a \in A$ over a field $K$ is group invertible iff $0$ has multiplicity at
most $1$ in `minpoly K a`. -/
theorem IsIntegral.isGroupInvertible_iff_rootMultiplicity_minpoly_le_one {a : A}
    (ha : IsIntegral K a) :
    IsGroupInvertible a ↔ (minpoly K a).rootMultiplicity 0 ≤ 1 := by
  rw [ha.isDrazinInvertible.isGroupInvertible_iff_drazinIndex_le_one,
    ha.drazinIndex_eq_rootMultiplicity_minpoly]

end MinpolyDrazinIndex

namespace Matrix

section FieldMatrices

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- Every square matrix over a field $K$ is Drazin invertible. -/
theorem isDrazinInvertible (M : Matrix n n K) : IsDrazinInvertible M :=
  (Matrix.isIntegral M).isDrazinInvertible

/-- The Drazin index of any square matrix $M$ over a field $K$ equals the multiplicity of $0$ as a
root of its minimal polynomial `minpoly K M`. -/
theorem drazinIndex_eq_rootMultiplicity_minpoly (M : Matrix n n K) :
    drazinIndex M = (minpoly K M).rootMultiplicity 0 :=
  (Matrix.isIntegral M).drazinIndex_eq_rootMultiplicity_minpoly

/-- Exact Drazin index criterion for a square matrix $M$ over a field $K$ from an annihilating
polynomial $X^k f$ ($f(0) \neq 0$) whose $(k - 1)$-shifted reduction does not annihilate $M$. -/
theorem drazinIndex_eq_of_aeval_X_pow_mul (M : Matrix n n K) {k : ℕ} {f : K[X]}
    (hf0 : f.coeff 0 ≠ 0) (hann : aeval M (X ^ k * f) = 0)
    (hmin : k = 0 ∨ aeval M (X ^ (k - 1) * f) ≠ 0) :
    drazinIndex M = k :=
  (Matrix.isIntegral M).drazinIndex_eq_of_aeval_X_pow_mul hf0 hann hmin

end FieldMatrices

/-! ### Matrix Witnesses on `Fin 3` -/

section ConcreteWitnesses

/-- The $3 \times 3$ nilpotent upper-shift matrix over $\mathbb{R}$ mapping $(0, 1) \mapsto 1$ and
$(1, 2) \mapsto 1$, of Drazin index $3$. -/
def jordanShiftThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then 1 else 0

/-- The $3 \times 3$ cyclic permutation matrix over $\mathbb{R}$. -/
def cyclePermThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 0

@[simp] theorem jordanShiftThree_pow_two :
    jordanShiftThree ^ 2 = Matrix.of fun i j : Fin 3 ↦ if i = 0 ∧ j = 2 then 1 else 0 := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jordanShiftThree, Matrix.mul_apply]

@[simp] theorem jordanShiftThree_pow_three : jordanShiftThree ^ 3 = 0 := by
  rw [pow_succ jordanShiftThree 2, jordanShiftThree_pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jordanShiftThree, Matrix.mul_apply]

/-- The $3 \times 3$ Jordan shift matrix over $\mathbb{R}$ has exact Drazin index $3$, witnessed
via `Matrix.drazinIndex_eq_of_aeval_X_pow_mul`. -/
theorem drazinIndex_jordanShiftThree : drazinIndex jordanShiftThree = 3 := by
  refine drazinIndex_eq_of_aeval_X_pow_mul jordanShiftThree (k := 3) (f := 1)
    (by simp) (by simp) (Or.inr ?_)
  intro h0
  simp only [Nat.reduceSub, map_pow, aeval_X, mul_one, jordanShiftThree_pow_two] at h0
  have hentry := congrFun (congrFun h0 0) 2
  simp at hentry

/-- The $3 \times 3$ cyclic permutation matrix over $\mathbb{R}$ satisfies $M^3 = I$ and
therefore has Drazin index $0$. -/
theorem drazinIndex_cyclePermThree : drazinIndex cyclePermThree = 0 := by
  refine drazinIndex_eq_of_aeval_X_pow_mul cyclePermThree (k := 0) (f := X ^ 3 - 1)
    (by simp) ?_ (Or.inl rfl)
  simp only [pow_zero, one_mul, map_sub, map_pow, aeval_X, map_one, sub_eq_zero]
  have hsq : cyclePermThree ^ 2 =
      Matrix.of fun i j : Fin 3 ↦ if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1)
        then 1 else 0 := by
    rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cyclePermThree, Matrix.mul_apply]
  rw [pow_succ cyclePermThree 2, hsq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cyclePermThree, Matrix.mul_apply]

end ConcreteWitnesses

end Matrix
