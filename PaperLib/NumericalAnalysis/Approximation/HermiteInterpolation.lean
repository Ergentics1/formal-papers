module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Nonsingular

/-!
# Hermite Jet Interpolation, Confluent Vandermonde Matrices, and Stencil Kernels

This module develops univariate Hermite--Birkhoff jet polynomial interpolation, rectangular and
confluent Vandermonde matrices, annihilating jet stencil kernels, and universal invertibility of
future-node zeroth-order stencil submatrices over fields of characteristic zero, together with
explicit Crank--Nicolson, fourth-order Hermite--Obreshkov, and coalescent-node sharpness witnesses.

## Main declarations

* `Polynomial.iterDeriv`, `Polynomial.iterDeriv_comp_X_add_C`,
  `Polynomial.eval_iterDeriv_comp_X_add_C`, `Real.iteratedDeriv_eval_eq_eval_iterDeriv`.
* `Polynomial.X_sub_C_pow_dvd_iff_forall_eval_iterDeriv_eq_zero`,
  `Polynomial.eq_zero_of_forall_eval_iterDeriv_eq_zero`.
* `NumericalAnalysis.jetFunctional`, `NumericalAnalysis.realJetFunctional`,
  `NumericalAnalysis.jetFunctional_comp_X_add_C`,
  `NumericalAnalysis.jetFunctional_comp_X_add_C_eq_zero_of_forall`,
  `NumericalAnalysis.realJetFunctional_eval_eq_jetFunctional`.
* `Matrix.jetVandermonde`, `PaperLib.NumericalAnalysis.confluentVandermonde`,
  `PaperLib.NumericalAnalysis.det_confluentVandermonde_ne_zero`,
  `PaperLib.NumericalAnalysis.isUnit_confluentVandermonde`,
  `Polynomial.hermiteJetInterp`, `Polynomial.existsUnique_hermiteJetInterp`.
* `Matrix.mem_ker_jetVandermonde_iff`, `Matrix.surjective_mulVecLin_jetVandermonde`,
  `Matrix.finrank_ker_jetVandermonde`.
* `NumericalAnalysis.futureZeroProjLin`, `NumericalAnalysis.futureZeroProjEquiv`,
  `NumericalAnalysis.futureZeroMatrix`, `NumericalAnalysis.det_futureZeroMatrix_ne_zero`,
  `NumericalAnalysis.isUnit_futureZeroMatrix`,
  `NumericalAnalysis.det_of_futureZero_basis_ne_zero`,
  `NumericalAnalysis.isUnit_of_futureZero_basis`.
* `NumericalAnalysis.crankNicolsonWeights`, `NumericalAnalysis.hermiteObreshkovWeights`,
  `PaperLib.NumericalAnalysis.det_confluentVandermonde_eq_zero_of_not_injective`,
  `NumericalAnalysis.not_injective_futureZeroProjLin_coalescent`.
-/

@[expose] public section

open scoped Polynomial Matrix

/-! ### 1. Iterated polynomial derivatives, shift equivariance, and multiplicity divisibility -/

namespace Polynomial

section Semiring

variable {R : Type*} [Semiring R]

/-- The `d`-th iterated formal algebraic derivative `Polynomial.derivative^[d] P` of `P : R[X]`. -/
noncomputable def iterDeriv (d : ℕ) (P : R[X]) : R[X] := Polynomial.derivative^[d] P

/-- Definitional unfolding of `Polynomial.iterDeriv` as `Polynomial.derivative^[d]`. -/
theorem iterDeriv_def (d : ℕ) (P : R[X]) : iterDeriv d P = Polynomial.derivative^[d] P := rfl

@[simp, grind =]
theorem iterDeriv_zero (P : R[X]) : iterDeriv 0 P = P := rfl

@[simp, grind =]
theorem iterDeriv_one (P : R[X]) : iterDeriv 1 P = derivative P := rfl

/-- Stepping `Polynomial.iterDeriv` on the inner argument: `P^{(d+1)} = (P')^{(d)}`. -/
theorem iterDeriv_succ (d : ℕ) (P : R[X]) : iterDeriv (d + 1) P = iterDeriv d (derivative P) :=
  Function.iterate_succ_apply derivative d P

/-- Stepping `Polynomial.iterDeriv` on the outer derivation: `P^{(d+1)} = (P^{(d)})'`. -/
theorem iterDeriv_succ' (d : ℕ) (P : R[X]) : iterDeriv (d + 1) P = derivative (iterDeriv d P) :=
  Function.iterate_succ_apply' derivative d P

@[simp, grind =]
theorem iterDeriv_zero_right (d : ℕ) : iterDeriv d (0 : R[X]) = 0 := iterate_derivative_zero

/-- Additivity of `Polynomial.iterDeriv`. -/
@[simp, grind =]
theorem iterDeriv_add (d : ℕ) (P Q : R[X]) :
    iterDeriv d (P + Q) = iterDeriv d P + iterDeriv d Q := by
  induction d with
  | zero => rfl
  | succ d ih => simp [iterDeriv_succ', ih]

/-- Scalar homogeneity of `Polynomial.iterDeriv`. -/
@[simp, grind =]
theorem iterDeriv_smul {S : Type*} [SMulZeroClass S R] [IsScalarTower S R R]
    (d : ℕ) (c : S) (P : R[X]) : iterDeriv d (c • P) = c • iterDeriv d P :=
  iterate_derivative_smul c P d

@[simp, grind =]
theorem iterDeriv_C_mul (d : ℕ) (a : R) (P : R[X]) : iterDeriv d (C a * P) = C a * iterDeriv d P :=
  iterate_derivative_C_mul a P d

/-- Finite-sum linearity of `Polynomial.iterDeriv`. -/
theorem iterDeriv_sum {ι : Type*} (d : ℕ) (s : Finset ι) (f : ι → R[X]) :
    iterDeriv d (∑ i ∈ s, f i) = ∑ i ∈ s, iterDeriv d (f i) :=
  iterate_derivative_sum d s f

/-- Iterated formal derivative of a constant polynomial `C a`. -/
theorem iterDeriv_C (d : ℕ) (a : R) : iterDeriv d (C a) = if d = 0 then C a else 0 := by
  rcases d with _ | d
  · simp
  · simp [iterDeriv_def, iterate_derivative_C (Nat.succ_pos d)]

@[simp, grind =]
theorem iterDeriv_C_of_pos {d : ℕ} (hd : 0 < d) (a : R) : iterDeriv d (C a) = 0 :=
  iterate_derivative_C hd

@[simp, grind =]
theorem iterDeriv_one_poly_of_pos {d : ℕ} (hd : 0 < d) : iterDeriv d (1 : R[X]) = 0 :=
  iterate_derivative_one hd

/-- Falling-factorial monomial formula `(X ^ n)^{(d)} = C (n.descFactorial d) * X ^ (n - d)`. -/
theorem iterDeriv_X_pow (d n : ℕ) :
    iterDeriv d (X ^ n : R[X]) = C (Nat.descFactorial n d : R) * X ^ (n - d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [iterDeriv_succ', ih, derivative_C_mul_X_pow, Nat.descFactorial_succ, Nat.sub_sub,
      mul_comm (n - d), Nat.cast_mul]

/-- Each application of `Polynomial.derivative` reduces `natDegree` by at least `1`. -/
theorem natDegree_iterDeriv_le (d : ℕ) (P : R[X]) :
    (iterDeriv d P).natDegree ≤ P.natDegree - d :=
  natDegree_iterate_derivative P d

end Semiring

section Ring

variable {R : Type*} [Ring R]

@[simp, grind =]
theorem iterDeriv_neg (d : ℕ) (P : R[X]) : iterDeriv d (-P) = -iterDeriv d P :=
  iterate_derivative_neg

@[simp, grind =]
theorem iterDeriv_sub (d : ℕ) (P Q : R[X]) : iterDeriv d (P - Q) = iterDeriv d P - iterDeriv d Q :=
  iterate_derivative_sub

end Ring

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Algebraic shift equivariance of `Polynomial.iterDeriv` under composition with `X + C c`. -/
theorem iterDeriv_comp_X_add_C (d : ℕ) (P : R[X]) (c : R) :
    iterDeriv d (P.comp (X + C c)) = (iterDeriv d P).comp (X + C c) := by
  induction d generalizing P with
  | zero => rfl
  | succ d ih =>
    rw [iterDeriv_succ, derivative_comp, derivative_add, derivative_X, derivative_C,
      add_zero, one_mul, ih, ← iterDeriv_succ]

/-- Pointwise shift equivariance `(P(X + c))^{(d)}(x) = P^{(d)}(x + c)`. -/
@[simp, grind =]
theorem eval_iterDeriv_comp_X_add_C (d : ℕ) (P : R[X]) (c x : R) :
    (iterDeriv d (P.comp (X + C c))).eval x = (iterDeriv d P).eval (x + c) := by
  rw [iterDeriv_comp_X_add_C, eval_comp, eval_add, eval_X, eval_C]

end CommSemiring

section CharZeroField

variable {K : Type*} [Field K] [CharZero K]

/-- **Jet vanishing characterization of root multiplicity divisibility**: over a field `K` of
characteristic zero, `(X - C a) ^ S` divides `P` if and only if all iterated derivatives of order
`d < S` vanish at `a`. -/
theorem X_sub_C_pow_dvd_iff_forall_eval_iterDeriv_eq_zero {P : K[X]} {a : K} {S : ℕ} :
    (X - C a) ^ S ∣ P ↔ ∀ d < S, (iterDeriv d P).eval a = 0 := by
  by_cases hP : P = 0
  · subst hP; simp
  · rcases S with _ | n
    · simp
    · rw [← le_rootMultiplicity_iff hP, Nat.succ_le_iff,
        lt_rootMultiplicity_iff_isRoot_iterate_derivative hP]
      exact ⟨fun h d hd ↦ h d (Nat.lt_succ_iff.mp hd),
        fun h d hd ↦ h d (Nat.lt_succ_iff.mpr hd)⟩

/-- **Multi-node jet vanishing uniqueness**: over a field `K` of characteristic zero, if `P` is
either zero or has degree strictly below `n * S` and all `S`-jets `(iterDeriv d P).eval (x r)`
(`d < S`) vanish at `n` pairwise distinct nodes `x r`, then `P = 0`. -/
theorem eq_zero_of_forall_eval_iterDeriv_eq_zero {n S : ℕ} {x : Fin n → K}
    (hx : Function.Injective x) {P : K[X]} (hdeg : P = 0 ∨ P.natDegree < n * S)
    (hjet : ∀ r : Fin n, ∀ d < S, (iterDeriv d P).eval (x r) = 0) : P = 0 := by
  rcases hdeg with rfl | hdeg
  · rfl
  · by_contra hP
    have hdvd_each : ∀ r : Fin n, (X - C (x r)) ^ S ∣ P := fun r ↦
      X_sub_C_pow_dvd_iff_forall_eval_iterDeriv_eq_zero.mpr (hjet r)
    have hcop : Pairwise fun r₁ r₂ : Fin n ↦
        IsCoprime ((X - C (x r₁)) ^ S) ((X - C (x r₂)) ^ S) := fun r₁ r₂ hr ↦
      (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hx.ne hr)))).pow
    have hprod_dvd : (∏ r : Fin n, (X - C (x r)) ^ S) ∣ P :=
      Finset.prod_dvd_of_coprime (fun r₁ _ r₂ _ hr ↦ hcop hr) (fun r _ ↦ hdvd_each r)
    have hmonic : ∀ r : Fin n, ((X - C (x r)) ^ S).Monic := fun r ↦ (monic_X_sub_C (x r)).pow S
    have hprod_deg : (∏ r : Fin n, (X - C (x r)) ^ S).natDegree = n * S := by
      rw [natDegree_prod_of_monic _ _ (fun r _ ↦ hmonic r)]
      have hdeg_each : ∀ r : Fin n, ((X - C (x r)) ^ S).natDegree = S := fun r ↦ by
        rw [(monic_X_sub_C (x r)).natDegree_pow, natDegree_X_sub_C, mul_one]
      simp [hdeg_each]
    have hle : n * S ≤ P.natDegree := hprod_deg ▸ Polynomial.natDegree_le_of_dvd hprod_dvd hP
    omega

end CharZeroField

end Polynomial

namespace Real

/-- Compatibility between real analytic `iteratedDeriv` and algebraic `Polynomial.iterDeriv` on
polynomial evaluation functions `s ↦ P.eval s`. -/
theorem iteratedDeriv_eval_eq_eval_iterDeriv (d : ℕ) (P : ℝ[X]) (t : ℝ) :
    iteratedDeriv d (fun s ↦ P.eval s) t = (Polynomial.iterDeriv d P).eval t := by
  induction d generalizing P with
  | zero => simp
  | succ d ih =>
    have hderiv : deriv (fun s ↦ P.eval s) = fun s ↦ P.derivative.eval s :=
      funext fun s ↦ (P.hasDerivAt s).deriv
    rw [iteratedDeriv_succ', hderiv, ih, Polynomial.iterDeriv_succ]

end Real

/-! ### 2. Discrete and real jet functionals -/

namespace NumericalAnalysis

section Semiring

variable {K : Type*} [Semiring K]

/-- Discrete algebraic `S`-jet functional `∑ r, ∑ d, a (r, d) * (iterDeriv d P).eval (x r)`. -/
noncomputable def jetFunctional {n S : ℕ} (x : Fin n → K) (a : Fin n × Fin S → K) (P : K[X]) : K :=
  ∑ r : Fin n, ∑ d : Fin S, a (r, d) * (Polynomial.iterDeriv d.val P).eval (x r)

/-- Definitional unfolding of `NumericalAnalysis.jetFunctional`. -/
theorem jetFunctional_def {n S : ℕ} (x : Fin n → K) (a : Fin n × Fin S → K) (P : K[X]) :
    jetFunctional x a P =
      ∑ r : Fin n, ∑ d : Fin S, a (r, d) * (Polynomial.iterDeriv d.val P).eval (x r) := rfl

@[simp, grind =]
theorem jetFunctional_zero_right {n S : ℕ} (x : Fin n → K) (a : Fin n × Fin S → K) :
    jetFunctional x a 0 = 0 := by simp [jetFunctional_def]

@[simp, grind =]
theorem jetFunctional_zero_weights {n S : ℕ} (x : Fin n → K) (P : K[X]) :
    jetFunctional x (0 : Fin n × Fin S → K) P = 0 := by simp [jetFunctional_def]

@[simp, grind =]
theorem jetFunctional_add {n S : ℕ} (x : Fin n → K) (a : Fin n × Fin S → K) (P Q : K[X]) :
    jetFunctional x a (P + Q) = jetFunctional x a P + jetFunctional x a Q := by
  simp only [jetFunctional_def, Polynomial.iterDeriv_add, Polynomial.eval_add, mul_add,
    Finset.sum_add_distrib]

/-- Finite-sum linearity of `NumericalAnalysis.jetFunctional` in the polynomial argument. -/
theorem jetFunctional_sum {ι : Type*} {n S : ℕ} (x : Fin n → K) (a : Fin n × Fin S → K)
    (s : Finset ι) (f : ι → K[X]) :
    jetFunctional x a (∑ i ∈ s, f i) = ∑ i ∈ s, jetFunctional x a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

end Semiring

section CommSemiring

variable {K : Type*} [CommSemiring K]

@[simp, grind =]
theorem jetFunctional_C_mul {n S : ℕ} (x : Fin n → K) (a : Fin n × Fin S → K) (c : K) (P : K[X]) :
    jetFunctional x a (Polynomial.C c * P) = c * jetFunctional x a P := by
  simp only [jetFunctional_def, Polynomial.iterDeriv_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring

@[simp, grind =]
theorem jetFunctional_smul {n S : ℕ} (x : Fin n → K) (a : Fin n × Fin S → K) (c : K) (P : K[X]) :
    jetFunctional x a (c • P) = c * jetFunctional x a P := by
  rw [Polynomial.smul_eq_C_mul, jetFunctional_C_mul]

/-- Shift equivariance of `NumericalAnalysis.jetFunctional` under `X + C t₀`. -/
@[simp, grind =]
theorem jetFunctional_comp_X_add_C {n S : ℕ} (x : Fin n → K) (a : Fin n × Fin S → K)
    (P : K[X]) (t₀ : K) :
    jetFunctional x a (P.comp (Polynomial.X + Polynomial.C t₀)) =
      jetFunctional (fun r ↦ x r + t₀) a P := by
  simp [jetFunctional_def]

/-- Translation invariance of polynomial annihilation: if `jetFunctional x a` annihilates all
polynomials that are zero or have degree strictly below `M`, then it also annihilates
`P.comp (X + C t₀)` (equivalently, `jetFunctional (fun r ↦ x r + t₀) a P = 0`) for all `t₀ : K`. -/
theorem jetFunctional_comp_X_add_C_eq_zero_of_forall {n S M : ℕ} {x : Fin n → K}
    {a : Fin n × Fin S → K}
    (hann : ∀ Q : K[X], (Q = 0 ∨ Q.natDegree < M) → jetFunctional x a Q = 0)
    (t₀ : K) {P : K[X]} (hP : P = 0 ∨ P.natDegree < M) :
    jetFunctional x a (P.comp (Polynomial.X + Polynomial.C t₀)) = 0 := by
  apply hann
  rcases hP with rfl | hdeg
  · left; simp
  · right
    have hle : (P.comp (Polynomial.X + Polynomial.C t₀)).natDegree ≤
        P.natDegree * (Polynomial.X + Polynomial.C t₀).natDegree := Polynomial.natDegree_comp_le
    have hX : (Polynomial.X + Polynomial.C t₀).natDegree ≤ 1 :=
      le_trans (Polynomial.natDegree_add_le _ _) (by simp [Polynomial.natDegree_X_le])
    have hmul : P.natDegree * (Polynomial.X + Polynomial.C t₀).natDegree ≤ P.natDegree := by
      simpa using Nat.mul_le_mul_left P.natDegree hX
    exact lt_of_le_of_lt (le_trans hle hmul) hdeg

/-- Shifted-node corollary of `jetFunctional_comp_X_add_C_eq_zero_of_forall`. -/
theorem jetFunctional_shift_nodes_eq_zero_of_forall {n S M : ℕ} {x : Fin n → K}
    {a : Fin n × Fin S → K}
    (hann : ∀ Q : K[X], (Q = 0 ∨ Q.natDegree < M) → jetFunctional x a Q = 0)
    (t₀ : K) {P : K[X]} (hP : P = 0 ∨ P.natDegree < M) :
    jetFunctional (fun r ↦ x r + t₀) a P = 0 := by
  rw [← jetFunctional_comp_X_add_C]
  exact jetFunctional_comp_X_add_C_eq_zero_of_forall hann t₀ hP

end CommSemiring

section CommRing

variable {K : Type*} [CommRing K]

@[simp, grind =]
theorem jetFunctional_neg {n S : ℕ} (x : Fin n → K) (a : Fin n × Fin S → K) (P : K[X]) :
    jetFunctional x a (-P) = -jetFunctional x a P := by
  simp [jetFunctional_def, Finset.sum_neg_distrib]

@[simp, grind =]
theorem jetFunctional_sub {n S : ℕ} (x : Fin n → K) (a : Fin n × Fin S → K) (P Q : K[X]) :
    jetFunctional x a (P - Q) = jetFunctional x a P - jetFunctional x a Q := by
  rw [sub_eq_add_neg, jetFunctional_add, jetFunctional_neg, sub_eq_add_neg]

end CommRing

/-- Real analytic `S`-jet functional `∑ r, ∑ d, a (r, d) * iteratedDeriv d.val f (x r)`. -/
noncomputable def realJetFunctional {n S : ℕ} (x : Fin n → ℝ) (a : Fin n × Fin S → ℝ)
    (f : ℝ → ℝ) : ℝ :=
  ∑ r : Fin n, ∑ d : Fin S, a (r, d) * iteratedDeriv d.val f (x r)

/-- Definitional unfolding of `NumericalAnalysis.realJetFunctional`. -/
theorem realJetFunctional_def {n S : ℕ} (x : Fin n → ℝ) (a : Fin n × Fin S → ℝ) (f : ℝ → ℝ) :
    realJetFunctional x a f = ∑ r : Fin n, ∑ d : Fin S, a (r, d) * iteratedDeriv d.val f (x r) :=
  rfl

/-- Agreement of `NumericalAnalysis.realJetFunctional` and `NumericalAnalysis.jetFunctional` on
real polynomial evaluation functions `s ↦ P.eval s`. -/
@[simp]
theorem realJetFunctional_eval_eq_jetFunctional {n S : ℕ} (x : Fin n → ℝ)
    (a : Fin n × Fin S → ℝ) (P : ℝ[X]) :
    realJetFunctional x a (fun s ↦ P.eval s) = jetFunctional x a P := by
  simp [realJetFunctional_def, jetFunctional_def, Real.iteratedDeriv_eval_eq_eval_iterDeriv]

end NumericalAnalysis

/-! ### 3. Rectangular jet Vandermonde and square confluent Vandermonde matrices -/

namespace Matrix

section Semiring

variable {K : Type*} [Semiring K]

/-- Rectangular `M × (Fin n × Fin S)` jet Vandermonde matrix with `(ℓ, (r, d))` entry
`(iterDeriv d (X ^ ℓ)).eval (x r)`. -/
noncomputable def jetVandermonde {n : ℕ} (M S : ℕ) (x : Fin n → K) :
    Matrix (Fin M) (Fin n × Fin S) K :=
  Matrix.of fun (ℓ : Fin M) (p : Fin n × Fin S) ↦
    (Polynomial.iterDeriv p.2.val (Polynomial.X ^ ℓ.val)).eval (x p.1)

/-- Definitional unfolding of `Matrix.jetVandermonde`. -/
theorem jetVandermonde_def {n : ℕ} (M S : ℕ) (x : Fin n → K) :
    jetVandermonde M S x = Matrix.of fun (ℓ : Fin M) (p : Fin n × Fin S) ↦
      (Polynomial.iterDeriv p.2.val (Polynomial.X ^ ℓ.val)).eval (x p.1) := rfl

@[simp, grind =]
theorem jetVandermonde_apply {n : ℕ} (M S : ℕ) (x : Fin n → K) (ℓ : Fin M) (p : Fin n × Fin S) :
    jetVandermonde M S x ℓ p =
      (Polynomial.iterDeriv p.2.val (Polynomial.X ^ ℓ.val)).eval (x p.1) := rfl

end Semiring

section CommRing

variable {K : Type*} [CommRing K]

@[simp, grind =]
theorem mulVec_jetVandermonde_apply {n M S : ℕ} (x : Fin n → K)
    (a : Fin n × Fin S → K) (ℓ : Fin M) :
    (jetVandermonde M S x *ᵥ a) ℓ =
      NumericalAnalysis.jetFunctional x a (Polynomial.X ^ ℓ.val) := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type, NumericalAnalysis.jetFunctional_def]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun d _ ↦ by
    rw [jetVandermonde_apply, mul_comm]

private lemma poly_eq_sum_fin {M : ℕ} {P : K[X]} (hP : P = 0 ∨ P.natDegree < M) :
    P = ∑ ℓ : Fin M, Polynomial.C (P.coeff ℓ.val) * Polynomial.X ^ ℓ.val := by
  rcases hP with rfl | hdeg
  · simp
  · rw [Fin.sum_univ_eq_sum_range (fun i ↦ Polynomial.C (P.coeff i) * Polynomial.X ^ i) M]
    simpa [Polynomial.C_mul_X_pow_eq_monomial] using Polynomial.as_sum_range' P M hdeg

private lemma sum_fin_C_mul_X_pow_deg {M : ℕ} (c : Fin M → K) :
    (∑ ℓ : Fin M, Polynomial.C (c ℓ) * Polynomial.X ^ ℓ.val) = 0 ∨
      (∑ ℓ : Fin M, Polynomial.C (c ℓ) * Polynomial.X ^ ℓ.val).natDegree < M := by
  rcases M with _ | m
  · left; simp
  · right
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_lt]
    exact ⟨Nat.succ_pos m, fun ℓ _ ↦
      lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le (c ℓ) ℓ.val) ℓ.isLt⟩

private lemma coeff_sum_fin_C_mul_X_pow {M : ℕ} (c : Fin M → K) (ℓ : Fin M) :
    (∑ i : Fin M, Polynomial.C (c i) * Polynomial.X ^ i.val).coeff ℓ.val = c ℓ := by
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single ℓ]
  · simp
  · intro i _ hi; simp [(Fin.val_ne_of_ne hi).symm]
  · intro h; exact absurd (Finset.mem_univ ℓ) h

/-- **Exactness characterization of the row-truncated jet Vandermonde kernel**: a jet weight vector
`a` belongs to `LinearMap.ker (Matrix.mulVecLin (Matrix.jetVandermonde M S x))` if and only if
`NumericalAnalysis.jetFunctional x a` annihilates all polynomials in `K[X]` that are zero or have
degree strictly below `M`. -/
theorem mem_ker_jetVandermonde_iff {n M S : ℕ} {x : Fin n → K} {a : Fin n × Fin S → K} :
    a ∈ LinearMap.ker (Matrix.mulVecLin (Matrix.jetVandermonde M S x)) ↔
      ∀ P : K[X], (P = 0 ∨ P.natDegree < M) → NumericalAnalysis.jetFunctional x a P = 0 := by
  rw [LinearMap.mem_ker, mulVecLin_apply, funext_iff]
  constructor
  · intro ha P hP
    rw [poly_eq_sum_fin hP, NumericalAnalysis.jetFunctional_sum]
    refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
    have hℓ : NumericalAnalysis.jetFunctional x a (Polynomial.X ^ ℓ.val) = 0 := by
      simpa [mulVec_jetVandermonde_apply] using ha ℓ
    rw [NumericalAnalysis.jetFunctional_C_mul, hℓ, mul_zero]
  · intro hann ℓ
    rw [Pi.zero_apply, mulVec_jetVandermonde_apply]
    apply hann
    by_cases hc : (Polynomial.X ^ ℓ.val : K[X]) = 0
    · exact Or.inl hc
    · exact Or.inr (lt_of_le_of_lt (Polynomial.natDegree_X_pow_le ℓ.val) ℓ.isLt)

end CommRing

end Matrix

namespace PaperLib.NumericalAnalysis

section Semiring

variable {K : Type*} [Semiring K]

/-- Square `(n * S) × (n * S)` confluent Vandermonde matrix obtained by reindexing the columns of
`Matrix.jetVandermonde (n * S) S x` along `finProdFinEquiv.symm`. -/
noncomputable def confluentVandermonde {n : ℕ} (S : ℕ) (x : Fin n → K) :
    Matrix (Fin (n * S)) (Fin (n * S)) K :=
  (Matrix.jetVandermonde (n * S) S x).submatrix id finProdFinEquiv.symm

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.confluentVandermonde`. -/
theorem confluentVandermonde_def {n : ℕ} (S : ℕ) (x : Fin n → K) :
    confluentVandermonde S x =
      (Matrix.jetVandermonde (n * S) S x).submatrix id finProdFinEquiv.symm :=
  rfl

@[simp, grind =]
theorem confluentVandermonde_apply {n : ℕ} (S : ℕ) (x : Fin n → K) (ℓ q : Fin (n * S)) :
    confluentVandermonde S x ℓ q =
      Matrix.jetVandermonde (n * S) S x ℓ (finProdFinEquiv.symm q) := rfl

/-- Entry of `PaperLib.NumericalAnalysis.confluentVandermonde` at column `finProdFinEquiv p`. -/
@[grind =]
theorem confluentVandermonde_finProdFinEquiv {n : ℕ} (S : ℕ) (x : Fin n → K)
    (ℓ : Fin (n * S)) (p : Fin n × Fin S) :
    confluentVandermonde S x ℓ (finProdFinEquiv p) =
      (Polynomial.iterDeriv p.2.val (Polynomial.X ^ ℓ.val)).eval (x p.1) := by
  simp [confluentVandermonde_apply]

end Semiring

section CommRing

variable {K : Type*} [CommRing K]

/-- **Coalescent-node singularity**: over any commutative ring `K`, if `0 < S` and `x : Fin n → K`
is not injective, then `(PaperLib.NumericalAnalysis.confluentVandermonde S x).det = 0`. -/
theorem det_confluentVandermonde_eq_zero_of_not_injective {n S : ℕ} (hS : 0 < S)
    {x : Fin n → K} (hx : ¬ Function.Injective x) :
    (confluentVandermonde S x).det = 0 := by
  simp only [Function.Injective, not_forall, exists_prop] at hx
  rcases hx with ⟨r₁, r₂, hxeq, hrne⟩
  let q₁ : Fin (n * S) := finProdFinEquiv (r₁, ⟨0, hS⟩)
  let q₂ : Fin (n * S) := finProdFinEquiv (r₂, ⟨0, hS⟩)
  have hqne : q₁ ≠ q₂ := fun hq ↦ hrne (Prod.mk.inj (finProdFinEquiv.injective hq)).1
  exact Matrix.det_zero_of_column_eq hqne fun ℓ ↦ by simp [q₁, q₂, hxeq]

end CommRing

section CharZeroField

variable {K : Type*} [Field K] [CharZero K]

/-- **Confluent Vandermonde determinant nonvanishing**: over a field `K` of characteristic zero, if
the nodes `x : Fin n → K` are pairwise distinct, then
`(PaperLib.NumericalAnalysis.confluentVandermonde S x).det ≠ 0`. -/
theorem det_confluentVandermonde_ne_zero {n S : ℕ} {x : Fin n → K}
    (hx : Function.Injective x) : (confluentVandermonde S x).det ≠ 0 := by
  rw [← Matrix.nonsingular_iff_det_ne_zero, ← Matrix.linearIndependent_row_iff,
    ← Matrix.vecMul_injective_iff]
  intro c₁ c₂ hc
  dsimp only at hc
  have hdiff : (c₁ - c₂) ᵥ* confluentVandermonde S x = 0 := by
    rw [Matrix.sub_vecMul, hc, sub_self]
  let P : K[X] := ∑ ℓ : Fin (n * S), Polynomial.C ((c₁ - c₂) ℓ) * Polynomial.X ^ ℓ.val
  have hPdeg : P = 0 ∨ P.natDegree < n * S := Matrix.sum_fin_C_mul_X_pow_deg (c₁ - c₂)
  have hPjet : ∀ r : Fin n, ∀ d < S, (Polynomial.iterDeriv d P).eval (x r) = 0 := by
    intro r d hd
    let q : Fin (n * S) := finProdFinEquiv (r, ⟨d, hd⟩)
    have hq : ((c₁ - c₂) ᵥ* confluentVandermonde S x) q = 0 := congrFun hdiff q
    rw [Matrix.vecMul, dotProduct] at hq
    simp only [q, confluentVandermonde_finProdFinEquiv] at hq
    rw [← hq, Polynomial.iterDeriv_sum, Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by
      rw [Polynomial.iterDeriv_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
  have hP0 : P = 0 := Polynomial.eq_zero_of_forall_eval_iterDeriv_eq_zero hx hPdeg hPjet
  ext ℓ
  have hcoeff : P.coeff ℓ.val = 0 := by simp [hP0]
  rw [Matrix.coeff_sum_fin_C_mul_X_pow] at hcoeff
  exact sub_eq_zero.mp hcoeff

/-- **Confluent Vandermonde invertibility**: over a field `K` of characteristic zero, if
`x : Fin n → K` is injective, then `PaperLib.NumericalAnalysis.confluentVandermonde S x` is an
invertible unit. -/
theorem isUnit_confluentVandermonde {n S : ℕ} {x : Fin n → K} (hx : Function.Injective x) :
    IsUnit (confluentVandermonde S x) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr ((det_confluentVandermonde_ne_zero hx).isUnit)

end CharZeroField

end PaperLib.NumericalAnalysis

namespace Matrix

section CharZeroField

variable {K : Type*} [Field K] [CharZero K]

/-- **Full row rank of row-truncated jet Vandermonde matrices**: when `x : Fin n → K` is injective
and `M ≤ n * S`, the linear map `Matrix.mulVecLin (Matrix.jetVandermonde M S x)` is surjective. -/
theorem surjective_mulVecLin_jetVandermonde {n M S : ℕ} {x : Fin n → K}
    (hx : Function.Injective x) (hM : M ≤ n * S) :
    Function.Surjective (Matrix.mulVecLin (jetVandermonde M S x)) := by
  intro v
  let vExt : Fin (n * S) → K := fun i ↦ if hi : i.val < M then v ⟨i.val, hi⟩ else 0
  let W := PaperLib.NumericalAnalysis.confluentVandermonde S x
  have hW : IsUnit W.det :=
    (PaperLib.NumericalAnalysis.det_confluentVandermonde_ne_zero hx).isUnit
  let u : Fin (n * S) → K := W⁻¹ *ᵥ vExt
  have hWu : W *ᵥ u = vExt := by
    dsimp only [u]; rw [mulVec_mulVec, mul_nonsing_inv W hW, one_mulVec]
  refine ⟨fun p ↦ u (finProdFinEquiv p), ?_⟩
  ext ℓ
  have hvExt : vExt (Fin.castLE hM ℓ) = v ℓ := by simp [vExt, ℓ.isLt]
  rw [mulVecLin_apply, mulVec, dotProduct, ← hvExt, ← hWu, mulVec, dotProduct]
  exact Fintype.sum_equiv finProdFinEquiv _ _ fun p ↦ by simp [W]

/-- **Nullity formula for row-truncated jet Vandermonde matrices**: over a field `K` of
characteristic zero, for `n` pairwise distinct nodes `x : Fin n → K` and `k ≤ n * S`, the kernel of
`Matrix.mulVecLin (Matrix.jetVandermonde (n * S - k) S x)` has `K`-dimension `k`. -/
theorem finrank_ker_jetVandermonde {n S k : ℕ} {x : Fin n → K}
    (hx : Function.Injective x) (hk : k ≤ n * S) :
    Module.finrank K (LinearMap.ker (Matrix.mulVecLin (jetVandermonde (n * S - k) S x))) = k := by
  let L := Matrix.mulVecLin (jetVandermonde (n * S - k) S x)
  have hrange : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr
    (surjective_mulVecLin_jetVandermonde hx (Nat.sub_le (n * S) k))
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [hrange, finrank_top, Module.finrank_pi, Module.finrank_pi] at hrn
  simp only [Fintype.card_fin, Fintype.card_prod] at hrn
  dsimp only [L] at hrn
  omega

end CharZeroField

end Matrix

/-! ### 4. Unique Hermite jet polynomial interpolation -/

namespace Polynomial

section Field

variable {K : Type*} [Field K]

/-- Canonical Hermite jet interpolating polynomial of degree strictly below `n * S` (or `0`)
matching `y : Fin n × Fin S → K` at `x : Fin n → K`, defined via
`(PaperLib.NumericalAnalysis.confluentVandermonde S x)ᵀ⁻¹`. -/
noncomputable def hermiteJetInterp {n S : ℕ} (x : Fin n → K) (y : Fin n × Fin S → K) : K[X] :=
  let c : Fin (n * S) → K :=
    ((PaperLib.NumericalAnalysis.confluentVandermonde S x)ᵀ)⁻¹ *ᵥ
      (fun q ↦ y (finProdFinEquiv.symm q))
  ∑ ℓ : Fin (n * S), C (c ℓ) * X ^ ℓ.val

/-- Definitional unfolding of `Polynomial.hermiteJetInterp`. -/
theorem hermiteJetInterp_def {n S : ℕ} (x : Fin n → K) (y : Fin n × Fin S → K) :
    hermiteJetInterp x y = ∑ ℓ : Fin (n * S),
      C ((((PaperLib.NumericalAnalysis.confluentVandermonde S x)ᵀ)⁻¹ *ᵥ
        (fun q ↦ y (finProdFinEquiv.symm q))) ℓ) * X ^ ℓ.val := rfl

/-- Degree bound for `Polynomial.hermiteJetInterp`: either `0` or of `natDegree < n * S`. -/
theorem hermiteJetInterp_eq_zero_or_natDegree_lt {n S : ℕ} (x : Fin n → K)
    (y : Fin n × Fin S → K) :
    hermiteJetInterp x y = 0 ∨ (hermiteJetInterp x y).natDegree < n * S := by
  by_cases h0 : n * S = 0
  · left
    have : IsEmpty (Fin (n * S)) := by rw [h0]; infer_instance
    rw [hermiteJetInterp_def]; simp
  · right
    rw [hermiteJetInterp_def]
    refine lt_of_le_of_lt (natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_lt]
    exact ⟨Nat.pos_of_ne_zero h0,
      fun ℓ _ ↦ lt_of_le_of_lt (natDegree_C_mul_X_pow_le _ ℓ.val) ℓ.isLt⟩

end Field

section CharZeroField

variable {K : Type*} [Field K] [CharZero K]

/-- Evaluation of the `d`-th iterated derivative of `Polynomial.hermiteJetInterp x y` at `x r`
recovers `y (r, d)` when `x` is injective. -/
@[simp]
theorem eval_iterDeriv_hermiteJetInterp {n S : ℕ} {x : Fin n → K} (hx : Function.Injective x)
    (y : Fin n × Fin S → K) (r : Fin n) (d : Fin S) :
    (iterDeriv d.val (hermiteJetInterp x y)).eval (x r) = y (r, d) := by
  let W := PaperLib.NumericalAnalysis.confluentVandermonde S x
  have hWT : IsUnit Wᵀ.det := by
    rw [Matrix.det_transpose]
    exact (PaperLib.NumericalAnalysis.det_confluentVandermonde_ne_zero hx).isUnit
  let yVec : Fin (n * S) → K := fun q ↦ y (finProdFinEquiv.symm q)
  let c : Fin (n * S) → K := Wᵀ⁻¹ *ᵥ yVec
  have hWc : Wᵀ *ᵥ c = yVec := by
    dsimp only [c]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Wᵀ hWT, Matrix.one_mulVec]
  have hq := congrFun hWc (finProdFinEquiv (r, d))
  simp only [yVec, Equiv.symm_apply_apply] at hq
  rw [← hq, Matrix.mulVec, dotProduct, hermiteJetInterp_def, iterDeriv_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  dsimp only [W, c, yVec]
  rw [iterDeriv_C_mul, eval_mul, eval_C, Matrix.transpose_apply,
    PaperLib.NumericalAnalysis.confluentVandermonde_finProdFinEquiv, mul_comm]

/-- **Unique Hermite jet polynomial interpolation**: over a field `K` of characteristic zero, for
`n` pairwise distinct nodes `x : Fin n → K`, jet order `S : ℕ`, and any prescribed jet table
`y : Fin n × Fin S → K`, there exists a unique polynomial `P : K[X]` that is either zero or of
degree strictly below `n * S` and satisfies `(iterDeriv d.val P).eval (x r) = y (r, d)` for all
`r : Fin n` and `d : Fin S`. -/
theorem existsUnique_hermiteJetInterp {n S : ℕ} {x : Fin n → K} (hx : Function.Injective x)
    (y : Fin n × Fin S → K) :
    ∃! P : K[X], (P = 0 ∨ P.natDegree < n * S) ∧
      ∀ (r : Fin n) (d : Fin S), (iterDeriv d.val P).eval (x r) = y (r, d) := by
  refine ⟨hermiteJetInterp x y,
    ⟨hermiteJetInterp_eq_zero_or_natDegree_lt x y, eval_iterDeriv_hermiteJetInterp hx y⟩, ?_⟩
  rintro P ⟨hPdeg, hPjet⟩
  have hdiff_deg : P - hermiteJetInterp x y = 0 ∨
      (P - hermiteJetInterp x y).natDegree < n * S := by
    by_cases h0 : P - hermiteJetInterp x y = 0
    · exact Or.inl h0
    · right
      have h2 := hermiteJetInterp_eq_zero_or_natDegree_lt x y
      rcases hPdeg with rfl | hPd
      · rcases h2 with h20 | h2d
        · exact absurd (by simp [h20]) h0
        · simpa using h2d
      · rcases h2 with h20 | h2d
        · simpa [h20] using hPd
        · exact lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt hPd h2d)
  have hdiff_jet : ∀ r : Fin n, ∀ d < S,
      (iterDeriv d (P - hermiteJetInterp x y)).eval (x r) = 0 := fun r d hd ↦ by
    rw [iterDeriv_sub, eval_sub, hPjet r ⟨d, hd⟩,
      eval_iterDeriv_hermiteJetInterp hx y r ⟨d, hd⟩, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_forall_eval_iterDeriv_eq_zero hx hdiff_deg hdiff_jet)

end CharZeroField

end Polynomial

/-! ### 5. Universal future-node zeroth-order submatrix invertibility -/

namespace NumericalAnalysis

section FutureZeroDefs

variable {K : Type*} [Field K]

private noncomputable def polyAntideriv (Q : K[X]) : K[X] :=
  ∑ ℓ ∈ Finset.range (Q.natDegree + 1),
    Polynomial.C (Q.coeff ℓ / ((ℓ : K) + 1)) * Polynomial.X ^ (ℓ + 1)

private lemma polyAntideriv_deg {N : ℕ} {Q : K[X]} (hQ : Q = 0 ∨ Q.natDegree < N) :
    polyAntideriv Q = 0 ∨ (polyAntideriv Q).natDegree < N + 1 := by
  rcases hQ with rfl | hdeg
  · left; simp [polyAntideriv]
  · right
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_lt]
    refine ⟨Nat.succ_pos N, fun ℓ hℓ ↦ ?_⟩
    have hℓ_lt : ℓ < Q.natDegree + 1 := Finset.mem_range.mp hℓ
    exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ (ℓ + 1)) (by omega)

/-- The `K`-linear future-node zeroth-order projection `a ↦ fun j ↦ a (j.succ, ⟨0, hS⟩)` on
`LinearMap.ker (Matrix.mulVecLin (Matrix.jetVandermonde ((R + 1) * S - R) S x))`. -/
noncomputable def futureZeroProjLin {R S : ℕ} (hS : 0 < S) (x : Fin (R + 1) → K) :
    LinearMap.ker (Matrix.mulVecLin (Matrix.jetVandermonde ((R + 1) * S - R) S x)) →ₗ[K]
      (Fin R → K) where
  toFun a j := (a : Fin (R + 1) × Fin S → K) (j.succ, ⟨0, hS⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem futureZeroProjLin_apply {R S : ℕ} (hS : 0 < S) (x : Fin (R + 1) → K)
    (a : LinearMap.ker (Matrix.mulVecLin (Matrix.jetVandermonde ((R + 1) * S - R) S x)))
    (j : Fin R) :
    futureZeroProjLin hS x a j = (a : Fin (R + 1) × Fin S → K) (j.succ, ⟨0, hS⟩) := rfl

/-- The `R × R` future-node zeroth-order weight matrix `A_z(b)` associated with a basis `b` of
`LinearMap.ker (Matrix.mulVecLin (Matrix.jetVandermonde ((R + 1) * S - R) S x))`. -/
noncomputable def futureZeroMatrix {R S : ℕ} (hS : 0 < S) {x : Fin (R + 1) → K}
    (b : Module.Basis (Fin R) K
      (LinearMap.ker (Matrix.mulVecLin (Matrix.jetVandermonde ((R + 1) * S - R) S x)))) :
    Matrix (Fin R) (Fin R) K :=
  Matrix.of fun m j : Fin R ↦ (b m : Fin (R + 1) × Fin S → K) (j.succ, ⟨0, hS⟩)

/-- Definitional unfolding of `NumericalAnalysis.futureZeroMatrix`. -/
theorem futureZeroMatrix_def {R S : ℕ} (hS : 0 < S) {x : Fin (R + 1) → K}
    (b : Module.Basis (Fin R) K
      (LinearMap.ker (Matrix.mulVecLin (Matrix.jetVandermonde ((R + 1) * S - R) S x)))) :
    futureZeroMatrix hS b =
      Matrix.of fun m j : Fin R ↦ (b m : Fin (R + 1) × Fin S → K) (j.succ, ⟨0, hS⟩) := rfl

@[simp, grind =]
theorem futureZeroMatrix_apply {R S : ℕ} (hS : 0 < S) {x : Fin (R + 1) → K}
    (b : Module.Basis (Fin R) K
      (LinearMap.ker (Matrix.mulVecLin (Matrix.jetVandermonde ((R + 1) * S - R) S x))))
    (m j : Fin R) :
    futureZeroMatrix hS b m j = (b m : Fin (R + 1) × Fin S → K) (j.succ, ⟨0, hS⟩) := rfl

end FutureZeroDefs

section FutureZeroSubmatrix

variable {K : Type*} [Field K] [CharZero K]

private lemma derivative_polyAntideriv (Q : K[X]) :
    Polynomial.derivative (polyAntideriv Q) = Q := by
  rw [polyAntideriv, Polynomial.derivative_sum]
  conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow Q]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hne : ((ℓ : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero ℓ
  rw [Polynomial.derivative_C_mul_X_pow]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, div_mul_cancel₀ _ hne]

/-- Injectivity of `NumericalAnalysis.futureZeroProjLin` for pairwise distinct nodes. -/
theorem injective_futureZeroProjLin {R S : ℕ} (hS : 0 < S) {x : Fin (R + 1) → K}
    (hx : Function.Injective x) : Function.Injective (futureZeroProjLin hS x) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro a ha_ker
  rw [LinearMap.mem_ker] at ha_ker
  have hann : ∀ P : K[X], (P = 0 ∨ P.natDegree < (R + 1) * S - R) →
      jetFunctional x (a : Fin (R + 1) × Fin S → K) P = 0 :=
    Matrix.mem_ker_jetVandermonde_iff.mp a.property
  have hM_eq : (R + 1) * S - R = (R + 1) * (S - 1) + 1 := by
    rcases S with _ | S'
    · omega
    · simp only [Nat.add_sub_cancel, Nat.mul_succ]; omega
  have ha_fut : ∀ j : Fin R, (a : Fin (R + 1) × Fin S → K) (j.succ, ⟨0, hS⟩) = 0 :=
    fun j ↦ congrFun ha_ker j
  have ha_zero_all : ∀ r : Fin (R + 1), (a : Fin (R + 1) × Fin S → K) (r, ⟨0, hS⟩) = 0 := by
    have h1 : jetFunctional x (a : Fin (R + 1) × Fin S → K) 1 = 0 := by
      apply hann; right; rw [hM_eq]; simp
    rw [jetFunctional_def] at h1
    have hsum_d : ∀ r : Fin (R + 1),
        (∑ d : Fin S, (a : Fin (R + 1) × Fin S → K) (r, d) *
          (Polynomial.iterDeriv d.val (1 : K[X])).eval (x r)) =
          (a : Fin (R + 1) × Fin S → K) (r, ⟨0, hS⟩) := fun r ↦ by
      rw [Finset.sum_eq_single ⟨0, hS⟩]
      · simp
      · intro d _ hd
        simp [Polynomial.iterDeriv_one_poly_of_pos (Nat.pos_of_ne_zero fun h0 ↦ hd (Fin.ext h0))]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [hsum_d, Fin.sum_univ_succ, ha_fut, Finset.sum_const_zero, add_zero] at h1
    exact fun r ↦ Fin.cases h1 ha_fut r
  ext ⟨r₀, d₀⟩
  change (a : Fin (R + 1) × Fin S → K) (r₀, d₀) = 0
  rcases Nat.eq_zero_or_pos d₀.val with hd0 | hd_pos
  · rw [show d₀ = ⟨0, hS⟩ from Fin.ext hd0]; exact ha_zero_all r₀
  · let e₀ : Fin (S - 1) := ⟨d₀.val - 1, by omega⟩
    let y : Fin (R + 1) × Fin (S - 1) → K := fun p ↦ if p = (r₀, e₀) then 1 else 0
    let Q : K[X] := Polynomial.hermiteJetInterp x y
    let P : K[X] := polyAntideriv Q
    have hP_deg : P = 0 ∨ P.natDegree < (R + 1) * S - R := by
      rw [hM_eq]
      exact polyAntideriv_deg (Polynomial.hermiteJetInterp_eq_zero_or_natDegree_lt x y)
    have hP_ann : jetFunctional x (a : Fin (R + 1) × Fin S → K) P = 0 := hann P hP_deg
    rw [jetFunctional_def] at hP_ann
    have hterm : ∀ (r : Fin (R + 1)) (d : Fin S),
        (a : Fin (R + 1) × Fin S → K) (r, d) * (Polynomial.iterDeriv d.val P).eval (x r) =
          if r = r₀ ∧ d = d₀ then (a : Fin (R + 1) × Fin S → K) (r₀, d₀) else 0 := by
      intro r d
      rcases Nat.eq_zero_or_pos d.val with hd' | hd'_pos
      · have hd_eq : d = ⟨0, hS⟩ := Fin.ext hd'
        have hd0_ne : (⟨0, hS⟩ : Fin S) ≠ d₀ := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp at hv; omega
        rw [hd_eq, ha_zero_all r, zero_mul]; simp [hd0_ne]
      · have hd_succ : d.val = (d.val - 1) + 1 := by omega
        let e : Fin (S - 1) := ⟨d.val - 1, by omega⟩
        have hderiv : Polynomial.iterDeriv d.val P = Polynomial.iterDeriv e.val Q := by
          rw [hd_succ, Polynomial.iterDeriv_succ, derivative_polyAntideriv]
        rw [hderiv, Polynomial.eval_iterDeriv_hermiteJetInterp hx y r e]
        dsimp only [y]
        by_cases hre : (r, e) = (r₀, e₀)
        · have hr_eq : r = r₀ := (Prod.mk.inj hre).1
          have he_eq : e = e₀ := (Prod.mk.inj hre).2
          have hd_eq : d = d₀ := by
            apply Fin.ext; have hv := congrArg Fin.val he_eq; dsimp only [e, e₀] at hv; omega
          simp [hr_eq, he_eq, hd_eq]
        · have hne : ¬ (r = r₀ ∧ d = d₀) := by rintro ⟨rfl, rfl⟩; exact hre rfl
          simp [hre, hne]
    simp_rw [hterm] at hP_ann
    rw [Finset.sum_eq_single r₀] at hP_ann
    · rw [Finset.sum_eq_single d₀] at hP_ann
      · simpa using hP_ann
      · intro d _ hd; simp [hd]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r _ hr; exact Finset.sum_eq_zero fun d _ ↦ by simp [hr]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **Universal future-node zeroth-order projection isomorphism**: for `R + 1` pairwise distinct
nodes `x : Fin (R + 1) → K` over a field `K` of characteristic zero and jet order `0 < S`, the
future zeroth-order coordinate projection `a ↦ fun j : Fin R ↦ a (j.succ, ⟨0, hS⟩)` is a `K`-linear
equivalence onto `Fin R → K`. -/
noncomputable def futureZeroProjEquiv {R S : ℕ} (hS : 0 < S) {x : Fin (R + 1) → K}
    (hx : Function.Injective x) :
    LinearMap.ker (Matrix.mulVecLin (Matrix.jetVandermonde ((R + 1) * S - R) S x)) ≃ₗ[K]
      (Fin R → K) :=
  LinearEquiv.ofBijective (futureZeroProjLin hS x) <| by
    have hinj := injective_futureZeroProjLin hS hx
    have hk : R ≤ (R + 1) * S := by
      calc R ≤ R + 1 := Nat.le_succ R
        _ = (R + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (R + 1) * S := Nat.mul_le_mul_left (R + 1) hS
    have hdim : Module.finrank K
        (LinearMap.ker (Matrix.mulVecLin (Matrix.jetVandermonde ((R + 1) * S - R) S x))) =
        Module.finrank K (Fin R → K) := by
      rw [Matrix.finrank_ker_jetVandermonde hx hk, Module.finrank_pi, Fintype.card_fin]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

/-- Definitional unfolding of `NumericalAnalysis.futureZeroProjEquiv`. -/
theorem futureZeroProjEquiv_def {R S : ℕ} (hS : 0 < S) {x : Fin (R + 1) → K}
    (hx : Function.Injective x)
    (a : LinearMap.ker (Matrix.mulVecLin (Matrix.jetVandermonde ((R + 1) * S - R) S x))) :
    futureZeroProjEquiv hS hx a = futureZeroProjLin hS x a := rfl

@[simp, grind =]
theorem futureZeroProjEquiv_apply {R S : ℕ} (hS : 0 < S) {x : Fin (R + 1) → K}
    (hx : Function.Injective x)
    (a : LinearMap.ker (Matrix.mulVecLin (Matrix.jetVandermonde ((R + 1) * S - R) S x)))
    (j : Fin R) :
    futureZeroProjEquiv hS hx a j = (a : Fin (R + 1) × Fin S → K) (j.succ, ⟨0, hS⟩) := rfl

/-- **Universal determinant nonvanishing of the future-node zeroth-order submatrix**: for every
basis `b` of the maximally exact stencil kernel on `R + 1` pairwise distinct nodes,
`(futureZeroMatrix hS b).det ≠ 0`. -/
theorem det_futureZeroMatrix_ne_zero {R S : ℕ} (hS : 0 < S) {x : Fin (R + 1) → K}
    (hx : Function.Injective x)
    (b : Module.Basis (Fin R) K
      (LinearMap.ker (Matrix.mulVecLin (Matrix.jetVandermonde ((R + 1) * S - R) S x)))) :
    (futureZeroMatrix hS b).det ≠ 0 := by
  rw [← Matrix.nonsingular_iff_det_ne_zero, ← Matrix.linearIndependent_row_iff]
  have hrow : (futureZeroMatrix hS b).row = ⇑(b.map (futureZeroProjEquiv hS hx)) := by
    ext m j; simp [Matrix.row, futureZeroMatrix_apply]
  rw [hrow]
  exact (b.map (futureZeroProjEquiv hS hx)).linearIndependent

/-- **Universal invertibility of the future-node zeroth-order submatrix**: for every basis `b` of
the maximally exact stencil kernel on `R + 1` pairwise distinct nodes, `futureZeroMatrix hS b` is an
invertible `R × R` matrix unit. -/
theorem isUnit_futureZeroMatrix {R S : ℕ} (hS : 0 < S) {x : Fin (R + 1) → K}
    (hx : Function.Injective x)
    (b : Module.Basis (Fin R) K
      (LinearMap.ker (Matrix.mulVecLin (Matrix.jetVandermonde ((R + 1) * S - R) S x)))) :
    IsUnit (futureZeroMatrix hS b) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr ((det_futureZeroMatrix_ne_zero hS hx b).isUnit)

/-- Direct `Matrix.of` form of `det_futureZeroMatrix_ne_zero`. -/
theorem det_of_futureZero_basis_ne_zero {R S : ℕ} (hS : 0 < S) {x : Fin (R + 1) → K}
    (hx : Function.Injective x)
    (b : Module.Basis (Fin R) K
      (LinearMap.ker (Matrix.mulVecLin (Matrix.jetVandermonde ((R + 1) * S - R) S x)))) :
    (Matrix.of fun m j : Fin R ↦ (b m : Fin (R + 1) × Fin S → K) (j.succ, ⟨0, hS⟩)).det ≠ 0 :=
  det_futureZeroMatrix_ne_zero hS hx b

/-- Direct `Matrix.of` form of `isUnit_futureZeroMatrix`. -/
theorem isUnit_of_futureZero_basis {R S : ℕ} (hS : 0 < S) {x : Fin (R + 1) → K}
    (hx : Function.Injective x)
    (b : Module.Basis (Fin R) K
      (LinearMap.ker (Matrix.mulVecLin (Matrix.jetVandermonde ((R + 1) * S - R) S x)))) :
    IsUnit (Matrix.of fun m j : Fin R ↦ (b m : Fin (R + 1) × Fin S → K) (j.succ, ⟨0, hS⟩)) :=
  isUnit_futureZeroMatrix hS hx b

end FutureZeroSubmatrix

/-! ### 6. Concrete Crank--Nicolson, Hermite--Obreshkov, and coalescent-node witnesses -/

section WitnessDefs

variable {K : Type*} [Field K]

/-- Explicit jet weights for the two-node (`n = 2, R = 1`), first-derivative (`S = 2`)
trapezoidal / Crank--Nicolson relation `(Z₁ - Z₀) / h - (D₀ + D₁) / 2 = 0` at step size `h`. -/
def crankNicolsonWeights (h : K) : Fin 2 × Fin 2 → K
  | (0, 0) => -1 / h
  | (1, 0) => 1 / h
  | (0, 1) => -1 / 2
  | (1, 1) => -1 / 2

/-- Definitional unfolding of `NumericalAnalysis.crankNicolsonWeights`. -/
theorem crankNicolsonWeights_def (h : K) (p : Fin 2 × Fin 2) :
    crankNicolsonWeights h p =
      match p with | (0, 0) => -1 / h | (1, 0) => 1 / h | (0, 1) => -1 / 2 | (1, 1) => -1 / 2 :=
  rfl

@[simp, grind =]
theorem crankNicolsonWeights_zero_zero (h : K) : crankNicolsonWeights h (0, 0) = -1 / h := rfl

@[simp, grind =]
theorem crankNicolsonWeights_one_zero (h : K) : crankNicolsonWeights h (1, 0) = 1 / h := rfl

@[simp, grind =]
theorem crankNicolsonWeights_zero_one (h : K) : crankNicolsonWeights h (0, 1) = -1 / 2 := rfl

@[simp, grind =]
theorem crankNicolsonWeights_one_one (h : K) : crankNicolsonWeights h (1, 1) = -1 / 2 := rfl

/-- Evaluation of `NumericalAnalysis.jetFunctional` with `crankNicolsonWeights h` on
`![x₀, x₀ + h]` recovers `(P(x₀ + h) - P(x₀)) / h - (P'(x₀) + P'(x₀ + h)) / 2`. -/
theorem jetFunctional_crankNicolsonWeights (x₀ h : K) (P : K[X]) :
    jetFunctional ![x₀, x₀ + h] (crankNicolsonWeights h) P =
      (P.eval (x₀ + h) - P.eval x₀) / h -
        (P.derivative.eval x₀ + P.derivative.eval (x₀ + h)) / 2 := by
  rw [jetFunctional_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.isValue, crankNicolsonWeights_zero_zero, crankNicolsonWeights_zero_one,
    crankNicolsonWeights_one_zero, crankNicolsonWeights_one_one,
    Fin.val_zero, Fin.val_one, Polynomial.iterDeriv_zero, Polynomial.iterDeriv_one]
  ring

/-- Explicit jet weights for the two-node (`n = 2, R = 1`), second-derivative (`S = 3`)
fourth-order Hermite--Obreshkov relation
`12 (Z₁ - Z₀) / h^2 - 6 (D₁ + D₀) / h + (S₁ - S₀) = 0` at step size `h`. -/
def hermiteObreshkovWeights (h : K) : Fin 2 × Fin 3 → K
  | (0, 0) => -12 / h ^ 2
  | (1, 0) => 12 / h ^ 2
  | (0, 1) => -6 / h
  | (1, 1) => -6 / h
  | (0, 2) => -1
  | (1, 2) => 1

/-- Definitional unfolding of `NumericalAnalysis.hermiteObreshkovWeights`. -/
theorem hermiteObreshkovWeights_def (h : K) (p : Fin 2 × Fin 3) :
    hermiteObreshkovWeights h p =
      match p with
      | (0, 0) => -12 / h ^ 2 | (1, 0) => 12 / h ^ 2
      | (0, 1) => -6 / h | (1, 1) => -6 / h
      | (0, 2) => -1 | (1, 2) => 1 := rfl

@[simp, grind =]
theorem hermiteObreshkovWeights_zero_zero (h : K) :
    hermiteObreshkovWeights h (0, 0) = -12 / h ^ 2 := rfl

@[simp, grind =]
theorem hermiteObreshkovWeights_one_zero (h : K) :
    hermiteObreshkovWeights h (1, 0) = 12 / h ^ 2 := rfl

@[simp, grind =]
theorem hermiteObreshkovWeights_zero_one (h : K) :
    hermiteObreshkovWeights h (0, 1) = -6 / h := rfl

@[simp, grind =]
theorem hermiteObreshkovWeights_one_one (h : K) :
    hermiteObreshkovWeights h (1, 1) = -6 / h := rfl

@[simp, grind =]
theorem hermiteObreshkovWeights_zero_two (h : K) : hermiteObreshkovWeights h (0, 2) = -1 := rfl

@[simp, grind =]
theorem hermiteObreshkovWeights_one_two (h : K) : hermiteObreshkovWeights h (1, 2) = 1 := rfl

/-- Evaluation of `NumericalAnalysis.jetFunctional` with `hermiteObreshkovWeights h` on
`![x₀, x₀ + h]` yields the fourth-order Hermite--Obreshkov two-derivative defect. -/
theorem jetFunctional_hermiteObreshkovWeights (x₀ h : K) (P : K[X]) :
    jetFunctional ![x₀, x₀ + h] (hermiteObreshkovWeights h) P =
      12 * (P.eval (x₀ + h) - P.eval x₀) / h ^ 2 -
        6 * (P.derivative.eval (x₀ + h) + P.derivative.eval x₀) / h +
        ((Polynomial.iterDeriv 2 P).eval (x₀ + h) - (Polynomial.iterDeriv 2 P).eval x₀) := by
  rw [jetFunctional_def, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.isValue, hermiteObreshkovWeights_zero_zero, hermiteObreshkovWeights_zero_one,
    hermiteObreshkovWeights_zero_two, hermiteObreshkovWeights_one_zero,
    hermiteObreshkovWeights_one_one, hermiteObreshkovWeights_one_two,
    Fin.val_zero, Fin.val_one, Fin.val_two, Polynomial.iterDeriv_zero, Polynomial.iterDeriv_one]
  ring

/-- Coalescent-node sharpness witness for `NumericalAnalysis.futureZeroProjLin`: when `R = 1`,
`S = 2`, and the two nodes coalesce (`x = ![x₀, x₀]`), the future zeroth-order projection is no
longer injective. -/
theorem not_injective_futureZeroProjLin_coalescent (x₀ : K) :
    ¬ Function.Injective (futureZeroProjLin (R := 1) Nat.zero_lt_two ![x₀, x₀]) := by
  intro hinj
  let aVec : Fin 2 × Fin 2 → K
    | (0, 0) => 0 | (1, 0) => 0 | (0, 1) => -1 | (1, 1) => 1
  have ha_mem : aVec ∈
      LinearMap.ker (Matrix.mulVecLin (Matrix.jetVandermonde 3 2 ![x₀, x₀])) := by
    rw [Matrix.mem_ker_jetVandermonde_iff]
    intro P _
    rw [jetFunctional_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [aVec]
  let a : LinearMap.ker (Matrix.mulVecLin (Matrix.jetVandermonde 3 2 ![x₀, x₀])) := ⟨aVec, ha_mem⟩
  have hproj : futureZeroProjLin (R := 1) Nat.zero_lt_two ![x₀, x₀] a = 0 := by
    ext j; fin_cases j; rfl
  have ha0 : a = 0 := hinj (hproj.trans (map_zero _).symm)
  have h11 : (a : Fin 2 × Fin 2 → K) (1, 1) = 0 := by rw [ha0]; rfl
  exact one_ne_zero h11

end WitnessDefs

section WitnessesCharZero

variable {K : Type*} [Field K] [CharZero K]

/-- For `h ≠ 0`, `crankNicolsonWeights h` belongs to the `M = 3, S = 2` jet Vandermonde kernel on
`![x₀, x₀ + h]`, annihilating all polynomials of degree at most `2` while having nonzero future
zeroth-order weight `1 / h ≠ 0`. -/
theorem crankNicolsonWeights_mem_ker {x₀ h : K} (hh : h ≠ 0) :
    crankNicolsonWeights h ∈
      LinearMap.ker (Matrix.mulVecLin (Matrix.jetVandermonde 3 2 ![x₀, x₀ + h])) := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  ext ℓ
  rw [Pi.zero_apply, Matrix.mulVec_jetVandermonde_apply, jetFunctional_crankNicolsonWeights,
    Polynomial.derivative_X_pow]
  fin_cases ℓ <;> simp <;> field_simp [hh] <;> ring

/-- Sharpness of degree-`2` exactness for `crankNicolsonWeights h`: on `(X - C x₀) ^ 3`, the
truncation defect equals `-h ^ 2 / 2 ≠ 0` whenever `h ≠ 0`. -/
theorem jetFunctional_crankNicolsonWeights_shifted_pow_three {x₀ h : K} (hh : h ≠ 0) :
    jetFunctional ![x₀, x₀ + h] (crankNicolsonWeights h) ((Polynomial.X - Polynomial.C x₀) ^ 3) =
      -h ^ 2 / 2 ∧ -h ^ 2 / 2 ≠ 0 := by
  refine ⟨?_, div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hh)) two_ne_zero⟩
  rw [jetFunctional_crankNicolsonWeights, Polynomial.derivative_pow,
    Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
  simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_mul, add_sub_cancel_left, sub_self]
  field_simp [hh]
  ring

/-- For `h ≠ 0`, `hermiteObreshkovWeights h` belongs to the `M = 5, S = 3` jet Vandermonde kernel
on `![x₀, x₀ + h]`, annihilating all polynomials of degree at most `4` while having nonzero future
zeroth-order weight `12 / h ^ 2 ≠ 0`. -/
theorem hermiteObreshkovWeights_mem_ker {x₀ h : K} (hh : h ≠ 0) :
    hermiteObreshkovWeights h ∈
      LinearMap.ker (Matrix.mulVecLin (Matrix.jetVandermonde 5 3 ![x₀, x₀ + h])) := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  ext ℓ
  rw [Pi.zero_apply, Matrix.mulVec_jetVandermonde_apply, jetFunctional_hermiteObreshkovWeights,
    Polynomial.iterDeriv_X_pow, Polynomial.derivative_X_pow]
  fin_cases ℓ <;> simp [Nat.descFactorial] <;> field_simp [hh] <;> ring

/-- Sharpness of degree-`4` exactness for `hermiteObreshkovWeights h`: on `(X - C x₀) ^ 5` (and on
`X ^ 5` at `x₀ = 0`), the truncation defect equals `2 * h ^ 3 ≠ 0` whenever `h ≠ 0`. -/
theorem jetFunctional_hermiteObreshkovWeights_shifted_pow_five {x₀ h : K} (hh : h ≠ 0) :
    jetFunctional ![x₀, x₀ + h] (hermiteObreshkovWeights h) ((Polynomial.X - Polynomial.C x₀) ^ 5) =
      2 * h ^ 3 ∧ 2 * h ^ 3 ≠ 0 := by
  refine ⟨?_, mul_ne_zero two_ne_zero (pow_ne_zero 3 hh)⟩
  have h1 : Polynomial.derivative ((Polynomial.X - Polynomial.C x₀) ^ 5) =
      Polynomial.C 5 * (Polynomial.X - Polynomial.C x₀) ^ 4 := by
    rw [Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, mul_one, Polynomial.C_eq_natCast]
    rfl
  have h2 : Polynomial.iterDeriv 2 ((Polynomial.X - Polynomial.C x₀) ^ 5) =
      Polynomial.C 20 * (Polynomial.X - Polynomial.C x₀) ^ 3 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Polynomial.iterDeriv_succ, Polynomial.iterDeriv_one, h1,
      Polynomial.derivative_C_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one, ← mul_assoc]
    simp only [Nat.cast_ofNat, ← Polynomial.C_mul]
    norm_num
  rw [jetFunctional_hermiteObreshkovWeights, h1, h2]
  simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_mul, add_sub_cancel_left, sub_self]
  field_simp [hh]
  ring

end WitnessesCharZero

end NumericalAnalysis
