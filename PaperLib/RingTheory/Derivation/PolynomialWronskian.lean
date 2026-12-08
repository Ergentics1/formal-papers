module

public import PaperLib.RingTheory.Derivation.Wronskian
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import TauCeti.Algebra.Polynomial.Laurent.Derivative

import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Falling-Factorial Vandermonde Determinants and Polynomial Wronskians

This module develops the determinantal and degree calculus of Wronskians for univariate
polynomials and Laurent polynomials, culminating in the characterization of linearly independent
polynomial tuples with nonzero constant Wronskian over fields of characteristic zero:

1. **Falling-factorial Vandermonde determinant (`Matrix.det_prod_sub_range`)**:
   for any commutative ring `R` and `m : Fin n → R`, the determinant of the `n × n` matrix with
   `(i, j)`-entry `∏ r ∈ Finset.range i.1, (m j - (r : R))` equals the Vandermonde product
   `∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (m j - m i)`.
2. **Monomial Wronskians (`LaurentPolynomial.iterate_derivative'_T`,
   `LaurentPolynomial.wronskian_T`, `Polynomial.wronskian_X_pow`)**:
   explicit falling-factorial formulas for iterated derivatives and Wronskians of Laurent monomials
   `T (m j)` over any commutative ring and polynomial monomials `X ^ d j` via embedding along
   `Polynomial.toLaurent`.
3. **Polynomial Wronskian degree bound and exact degree formula
   (`Polynomial.degree_wronskian_add_choose_le`, `Polynomial.degree_wronskian_of_injective`,
   `Polynomial.natDegree_wronskian_of_injective`)**:
   over any field `K`, `(wronskian f).degree + n.choose 2 ≤ ∑ j, (f j).degree`; when `CharZero K`
   and the degrees `d i` of `q i` are pairwise distinct, `wronskian q ≠ 0` and has exact degree
   `∑ i, d i - n.choose 2`.
4. **Distinct-degree reduction and constant-Wronskian characterization
   (`Polynomial.exists_distinct_degree_wronskian_eq`,
   `Polynomial.strictAnti_natDegree_eq_of_wronskian_eq_C`,
   `Polynomial.exists_C_ne_zero_wronskian_iff`)**:
   any `K`-linearly independent tuple `p : Fin n → K[X]` reduces by column transvections (preserving
   Wronskian, `K`-span, and supremum degree) to a tuple with pairwise distinct degrees; in
   characteristic zero, `wronskian p = C c` with `c ≠ 0` if and only if `p` is an invertible
   `K`-linear transformation of `(1, X, ..., X ^ (n - 1))`.
5. **Explicit examples and characteristic-`2` counterexamples**:
   explicit constant-Wronskian (`-8`) and nonconstant-Wronskian (`12 * X ^ 2`) triples over `ℚ[X]`,
   together with `(ZMod 2)[X]` counterexamples showing that `CharZero K` cannot be dropped.

## Main declarations

* `Matrix.det_prod_sub_range`: falling-factorial Vandermonde determinant over a commutative ring.
* `LaurentPolynomial.iterate_derivative'_T`, `LaurentPolynomial.wronskian_T`,
  `Polynomial.wronskian_X_pow`: explicit Wronskians of Laurent and polynomial monomials.
* `Polynomial.degree_wronskian_add_choose_le`, `Polynomial.degree_wronskian_of_injective`,
  `Polynomial.wronskian_ne_zero_of_injective`, `Polynomial.natDegree_wronskian_of_injective`:
  Wronskian degree inequality and exact degree formula for distinct-degree tuples.
* `Polynomial.exists_distinct_degree_wronskian_eq`,
  `Polynomial.strictAnti_natDegree_eq_of_wronskian_eq_C`,
  `Polynomial.exists_C_ne_zero_wronskian_iff`: distinct-degree reduction and characterization of
  polynomial tuples with nonzero constant Wronskian.
-/

public section

open scoped Matrix Polynomial LaurentPolynomial

/-! ### Falling-factorial Vandermonde determinant -/

namespace Matrix

private noncomputable def fallingPoly (R : Type*) [CommRing R] (k : ℕ) : R[X] :=
  ∏ r ∈ Finset.range k, (Polynomial.X - Polynomial.C (r : R))

private theorem fallingPoly_monic (R : Type*) [CommRing R] (k : ℕ) :
    (fallingPoly R k).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun r _ ↦ Polynomial.monic_X_sub_C (r : R)

private theorem fallingPoly_natDegree (R : Type*) [CommRing R] [Nontrivial R] (k : ℕ) :
    (fallingPoly R k).natDegree = k := by
  rw [fallingPoly, Polynomial.natDegree_prod_of_monic (s := Finset.range k)
    (f := fun r : ℕ ↦ Polynomial.X - Polynomial.C (r : R))
    (fun r _ ↦ Polynomial.monic_X_sub_C (r : R))]
  rw [Finset.sum_congr (s₁ := Finset.range k) (s₂ := Finset.range k) rfl
    fun r _ ↦ Polynomial.natDegree_X_sub_C (r : R)]
  simp

private theorem fallingPoly_eval (R : Type*) [CommRing R] (k : ℕ) (x : R) :
    (fallingPoly R k).eval x = ∏ r ∈ Finset.range k, (x - (r : R)) := by
  simp [fallingPoly, Polynomial.eval_prod]

/-- **Falling-factorial Vandermonde determinant**: over any commutative ring `R`, the `n × n`
matrix whose `(i, j)`-entry is `∏ r ∈ Finset.range i.1, (m j - (r : R))` has determinant equal to
the Vandermonde product `∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (m j - m i)`. -/
theorem det_prod_sub_range {R : Type*} [CommRing R] {n : ℕ} (m : Fin n → R) :
    (Matrix.of fun i j : Fin n ↦ ∏ r ∈ Finset.range i.1, (m j - (r : R))).det =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (m j - m i) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · have hmat :
        (Matrix.of fun i j : Fin n ↦ ∏ r ∈ Finset.range i.1, (m j - (r : R))) =
          (Matrix.of fun i j : Fin n ↦ (fallingPoly R j.1).eval (m i))ᵀ := by
      ext i j
      simp [fallingPoly_eval]
    rw [hmat, Matrix.det_transpose,
      ← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde m
        (fun i : Fin n ↦ fallingPoly R i.1)
        (fun i ↦ fallingPoly_natDegree R i.1)
        (fun i ↦ fallingPoly_monic R i.1),
      Matrix.det_vandermonde]

end Matrix

/-! ### Monomial Wronskians on Laurent and univariate polynomials -/

namespace LaurentPolynomial

private theorem prod_T {ι R : Type*} [CommRing R] (s : Finset ι) (e : ι → ℤ) :
    (∏ i ∈ s, (T (e i) : R[T;T⁻¹])) = T (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, T_add]

private theorem sum_fin_val_eq_choose_two (n : ℕ) :
    (∑ i : Fin n, (i.1 : ℤ)) = (n.choose 2 : ℤ) := by
  have hnat : (∑ i : Fin n, i.1) = n.choose 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) n, Finset.sum_range_id,
      Nat.choose_two_right]
  exact_mod_cast hnat

/-- The `k`-th iterated formal derivative of the Laurent monomial `T m` over a commutative ring `R`
is `C (∏ r ∈ Finset.range k, ((m : R) - (r : R))) * T (m - k)`. -/
theorem iterate_derivative'_T {R : Type*} [CommRing R] (k : ℕ) (m : ℤ) :
    (LaurentPolynomial.derivative' R : R[T;T⁻¹] → R[T;T⁻¹])^[k] (LaurentPolynomial.T m) =
      LaurentPolynomial.C (∏ r ∈ Finset.range k, ((m : R) - (r : R))) *
        LaurentPolynomial.T (m - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative'_apply, derivative_C_mul_T,
      Int.cast_sub, Int.cast_natCast, ← Finset.prod_range_succ]
    congr 2
    push_cast
    ring

/-- **Laurent monomial Wronskian**: over any commutative ring `R`, the Wronskian of
`j ↦ LaurentPolynomial.T (m j)` with respect to `LaurentPolynomial.derivative' R` equals
`C (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((m j : R) - (m i : R))) * T (∑ j, m j - n.choose 2)`. -/
theorem wronskian_T {R : Type*} [CommRing R] {n : ℕ} (m : Fin n → ℤ) :
    (LaurentPolynomial.derivative' R).wronskian (fun j ↦ LaurentPolynomial.T (m j)) =
      LaurentPolynomial.C (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((m j : R) - (m i : R))) *
        LaurentPolynomial.T (∑ j, m j - (n.choose 2 : ℤ)) := by
  rw [Derivation.wronskian_def, Matrix.det_apply]
  let f : Fin n → Fin n → R := fun i j ↦ ∏ r ∈ Finset.range i.1, ((m j : R) - (r : R))
  have hperm : ∀ σ : Equiv.Perm (Fin n),
      Equiv.Perm.sign σ •
        ∏ i : Fin n,
          (derivative' R : R[T;T⁻¹] → R[T;T⁻¹])^[(σ i).1] (T (m i)) =
      C (Equiv.Perm.sign σ • ∏ i : Fin n, f (σ i) i) *
        T (∑ j, m j - (n.choose 2 : ℤ)) := by
    intro σ
    have hprod :
        (∏ i : Fin n,
          (derivative' R : R[T;T⁻¹] → R[T;T⁻¹])^[(σ i).1] (T (m i))) =
        C (∏ i : Fin n, f (σ i) i) * T (∑ j, m j - (n.choose 2 : ℤ)) := by
      simp_rw [iterate_derivative'_T]
      rw [Finset.prod_mul_distrib, ← map_prod C, prod_T]
      have hexp :
          (∑ i : Fin n, (m i - ((σ i).1 : ℤ))) = ∑ j : Fin n, m j - (n.choose 2 : ℤ) := by
        rw [Finset.sum_sub_distrib, Equiv.sum_comp σ (fun k : Fin n ↦ (k.1 : ℤ)),
          sum_fin_val_eq_choose_two]
      rw [hexp]
    rw [hprod, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, ← mul_assoc,
      ← map_intCast (C : R →+* R[T;T⁻¹]), ← map_mul C]
  have hdet : (Matrix.of f).det =
      ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, f (σ i) i := by
    rw [Matrix.det_apply]
    simp only [Matrix.of_apply]
  have hsum :
      (∑ σ : Equiv.Perm (Fin n),
        Equiv.Perm.sign σ •
          ∏ i : Fin n,
            (Matrix.of fun i j : Fin n ↦
              (derivative' R : R[T;T⁻¹] → R[T;T⁻¹])^[i.1] (T (m j))) (σ i) i) =
      C (Matrix.of f).det * T (∑ j, m j - (n.choose 2 : ℤ)) := by
    simp only [Matrix.of_apply, hperm, ← Finset.sum_mul, ← map_sum C, ← hdet]
  rw [hsum, Matrix.det_prod_sub_range (fun j : Fin n ↦ (m j : R))]

end LaurentPolynomial

namespace Polynomial

private theorem choose_two_le_sum_finset :
    ∀ (k : ℕ) (s : Finset ℕ), s.card = k → k.choose 2 ≤ ∑ x ∈ s, x := by
  intro k
  induction k with
  | zero =>
    intro s _
    simp
  | succ k ih =>
    intro s hcard
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let m := s.max' hne
    have hm_mem : m ∈ s := Finset.max'_mem s hne
    have hsub : s ⊆ Finset.range (m + 1) := fun x hx ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' s x hx))
    have hkm : k ≤ m := by
      have hle := Finset.card_le_card hsub
      rw [Finset.card_range, hcard] at hle
      omega
    have herase_card : (s.erase m).card = k := by
      rw [Finset.card_erase_of_mem hm_mem, hcard, Nat.add_sub_cancel]
    have hsum : ∑ x ∈ s, x = ∑ x ∈ s.erase m, x + m := by
      rw [← Finset.add_sum_erase s (fun x ↦ x) hm_mem, add_comm]
    have hchoose : (k + 1).choose 2 = k.choose 2 + k := by
      rw [Nat.choose_succ_succ k 1, Nat.choose_one_right, add_comm]
    have hih := ih (s.erase m) herase_card
    omega

private theorem choose_two_le_sum_of_injective {n : ℕ} (d : Fin n → ℕ)
    (hinj : Function.Injective d) : n.choose 2 ≤ ∑ j : Fin n, d j := by
  have hsum : ∑ j : Fin n, d j = ∑ x ∈ Finset.univ.image d, x :=
    (Finset.sum_image (f := fun x : ℕ ↦ x) fun a _ b _ h ↦ hinj h).symm
  have hcard : (Finset.univ.image d).card = n := by
    rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]
  rw [hsum]
  exact choose_two_le_sum_finset n (Finset.univ.image d) hcard

/-- **Univariate monomial Wronskian**: over any commutative ring `R`, the Wronskian of
`j ↦ Polynomial.X ^ d j` with respect to `Polynomial.derivative'` equals
`C (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((d j : R) - (d i : R))) * X ^ (∑ j, d j - n.choose 2)`. -/
theorem wronskian_X_pow {R : Type*} [CommRing R] {n : ℕ} (d : Fin n → ℕ) :
    (Polynomial.derivative' : Derivation R R[X] R[X]).wronskian (fun j ↦ Polynomial.X ^ d j) =
      Polynomial.C (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((d j : R) - (d i : R))) *
        Polynomial.X ^ (∑ j, d j - n.choose 2) := by
  by_cases hinj : Function.Injective d
  · have hchoose : n.choose 2 ≤ ∑ j : Fin n, d j := choose_two_le_sum_of_injective d hinj
    let φ : R[X] →+* R[T;T⁻¹] := Polynomial.toLaurent
    have hintertwine : ∀ a : R[X],
        φ ((Polynomial.derivative' : Derivation R R[X] R[X]) a) =
          (LaurentPolynomial.derivative' R) (φ a) := fun a ↦ by
      simp [φ, LaurentPolynomial.derivative_toLaurent]
    apply Polynomial.toLaurent_injective
    change φ _ = φ _
    rw [(Polynomial.derivative' : Derivation R R[X] R[X]).map_wronskian
      (LaurentPolynomial.derivative' R) φ hintertwine (fun j ↦ Polynomial.X ^ d j)]
    have hcomp : (φ ∘ fun j : Fin n ↦ Polynomial.X ^ d j) =
        fun j : Fin n ↦ LaurentPolynomial.T (d j : ℤ) := by
      ext j
      simp [φ, Polynomial.toLaurent_X_pow]
    rw [hcomp, LaurentPolynomial.wronskian_T (fun j : Fin n ↦ (d j : ℤ))]
    simp only [map_mul, φ, Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow, Int.cast_natCast]
    congr 2
    rw [Int.ofNat_sub hchoose, Nat.cast_sum]
  · simp only [Function.Injective, not_forall] at hinj
    obtain ⟨i, j, hdij, hij⟩ := hinj
    have hzero_lhs :
        (Polynomial.derivative' : Derivation R R[X] R[X]).wronskian
          (fun k ↦ Polynomial.X ^ d k) = 0 :=
      Derivation.wronskian_eq_zero_of_eq _ hij (by simp [hdij])
    have hzero_prod :
        (∏ a : Fin n, ∏ b ∈ Finset.Ioi a, ((d b : R) - (d a : R))) = 0 := by
      rcases lt_trichotomy i j with hij_lt | rfl | hji_lt
      · exact Finset.prod_eq_zero (Finset.mem_univ i)
          (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hij_lt) (by simp [hdij]))
      · exact absurd rfl hij
      · exact Finset.prod_eq_zero (Finset.mem_univ j)
          (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hji_lt) (by simp [hdij]))
    rw [hzero_lhs, hzero_prod, map_zero, zero_mul]

/-! ### Wronskian degree bound and exact degree formula -/

private theorem degree_iterate_derivative_add_le {K : Type*} [Field K] (p : K[X]) (k : ℕ) :
    (Polynomial.derivative^[k] p).degree + (k : WithBot ℕ) ≤ p.degree := by
  have h1 : ∀ q : K[X], q.derivative.degree + (1 : WithBot ℕ) ≤ q.degree := by
    intro q
    by_cases hq : q = 0
    · simp [hq]
    · by_cases hqd : q.derivative = 0
      · simp [hqd]
      · have hlt : q.derivative.degree < q.degree := Polynomial.degree_derivative_lt hq
        rw [Polynomial.degree_eq_natDegree hqd, Polynomial.degree_eq_natDegree hq] at hlt ⊢
        norm_cast at hlt ⊢
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Nat.cast_add, Nat.cast_one, add_comm (k : WithBot ℕ) 1,
      ← add_assoc]
    exact (add_le_add (h1 (Polynomial.derivative^[k] p)) le_rfl).trans ih

private theorem degree_sum_add_le {ι K : Type*} [Field K] (s : Finset ι) (g : ι → K[X])
    (c b : WithBot ℕ) (h : ∀ x ∈ s, (g x).degree + c ≤ b) :
    (∑ x ∈ s, g x).degree + c ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    rcases le_total (g x).degree (∑ y ∈ s, g y).degree with hab | hab
    · have hdeg : (g x + ∑ y ∈ s, g y).degree ≤ (∑ y ∈ s, g y).degree := by
        simpa [max_eq_right hab] using Polynomial.degree_add_le (g x) (∑ y ∈ s, g y)
      exact (add_le_add hdeg le_rfl).trans (ih fun y hy ↦ h y (Finset.mem_insert_of_mem hy))
    · have hdeg : (g x + ∑ y ∈ s, g y).degree ≤ (g x).degree := by
        simpa [max_eq_left hab] using Polynomial.degree_add_le (g x) (∑ y ∈ s, g y)
      exact (add_le_add hdeg le_rfl).trans (h x (Finset.mem_insert_self x s))

private theorem iterate_derivative'_eq {R : Type*} [CommRing R] (k : ℕ) (p : R[X]) :
    (Polynomial.derivative' : Derivation R R[X] R[X])^[k] p = Polynomial.derivative^[k] p := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply', ih]

/-- **Polynomial Wronskian degree bound**: over any field `K` and for any tuple `f : Fin n → K[X]`,
`((Polynomial.derivative' : Derivation K K[X] K[X]).wronskian f).degree + n.choose 2 ≤
∑ j : Fin n, (f j).degree`. -/
theorem degree_wronskian_add_choose_le {K : Type*} [Field K] {n : ℕ} (f : Fin n → K[X]) :
    ((Polynomial.derivative' : Derivation K K[X] K[X]).wronskian f).degree + (n.choose 2 : ℕ) ≤
      ∑ j : Fin n, (f j).degree := by
  rw [Derivation.wronskian_def, Matrix.det_apply]
  refine degree_sum_add_le Finset.univ _ ((n.choose 2 : ℕ) : WithBot ℕ)
    (∑ j : Fin n, (f j).degree) fun σ _ ↦ ?_
  let W := PaperLib.Derivation.wronskianMatrix (Polynomial.derivative' : Derivation K K[X] K[X]) f
  have hsign :
      (Equiv.Perm.sign σ • ∏ i : Fin n, W (σ i) i).degree ≤
      (∏ i : Fin n, W (σ i) i).degree := by
    rw [Units.smul_def, zsmul_eq_mul]
    have h0 : ((Equiv.Perm.sign σ : ℤ) : K[X]).degree ≤ 0 := Polynomial.degree_intCast_le _
    refine (Polynomial.degree_mul_le _ _).trans ?_
    simpa using add_le_add h0 (le_refl (∏ i : Fin n, W (σ i) i).degree)
  refine (add_le_add hsign le_rfl).trans ?_
  simp only [W, Derivation.wronskianMatrix_apply, iterate_derivative'_eq]
  have hchoose : ((n.choose 2 : ℕ) : WithBot ℕ) = ∑ i : Fin n, ((σ i).1 : WithBot ℕ) := by
    have hnat : n.choose 2 = ∑ i : Fin n, (σ i).1 := by
      rw [Equiv.sum_comp σ (fun k : Fin n ↦ k.1), Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) n,
        Finset.sum_range_id, Nat.choose_two_right]
    rw [hnat, Nat.cast_sum]
  calc
    (∏ i : Fin n, Polynomial.derivative^[(σ i).1] (f i)).degree + ((n.choose 2 : ℕ) : WithBot ℕ)
      ≤ (∑ i : Fin n, (Polynomial.derivative^[(σ i).1] (f i)).degree) +
          ∑ i : Fin n, ((σ i).1 : WithBot ℕ) := by
        rw [hchoose]
        exact add_le_add (Polynomial.degree_prod_le _ _) le_rfl
    _ = ∑ i : Fin n,
          ((Polynomial.derivative^[(σ i).1] (f i)).degree + ((σ i).1 : WithBot ℕ)) :=
        (Finset.sum_add_distrib).symm
    _ ≤ ∑ i : Fin n, (f i).degree :=
        Finset.sum_le_sum fun i _ ↦ degree_iterate_derivative_add_le (f i) (σ i).1

private theorem wronskian_update_add {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) {n : ℕ} (f : Fin n → A) (k : Fin n) (u v : A) :
    D.wronskian (Function.update f k (u + v)) =
      D.wronskian (Function.update f k u) + D.wronskian (Function.update f k v) := by
  open PaperLib.Derivation in
  rw [← D.det_wronskianMatrix, ← D.det_wronskianMatrix, ← D.det_wronskianMatrix,
    ← Matrix.det_transpose (wronskianMatrix D (Function.update f k (u + v))),
    ← Matrix.det_transpose (wronskianMatrix D (Function.update f k u)),
    ← Matrix.det_transpose (wronskianMatrix D (Function.update f k v))]
  have hrow :
      (PaperLib.Derivation.wronskianMatrix D (Function.update f k (u + v)))ᵀ =
        (PaperLib.Derivation.wronskianMatrix D (Function.update f k u))ᵀ.updateRow k
          ((fun i : Fin n ↦ (D : A → A)^[i.1] u) + (fun i : Fin n ↦ (D : A → A)^[i.1] v)) := by
    ext j i
    by_cases hj : j = k
    · subst hj
      simp
    · simp [Matrix.updateRow_ne hj, Function.update_of_ne hj]
  have hrowu :
      (PaperLib.Derivation.wronskianMatrix D (Function.update f k u))ᵀ.updateRow k
        (fun i : Fin n ↦ (D : A → A)^[i.1] u) =
      (PaperLib.Derivation.wronskianMatrix D (Function.update f k u))ᵀ := by
    ext j i
    by_cases hj : j = k
    · subst hj
      simp
    · simp [Matrix.updateRow_ne hj]
  have hrowv :
      (PaperLib.Derivation.wronskianMatrix D (Function.update f k u))ᵀ.updateRow k
        (fun i : Fin n ↦ (D : A → A)^[i.1] v) =
      (PaperLib.Derivation.wronskianMatrix D (Function.update f k v))ᵀ := by
    ext j i
    by_cases hj : j = k
    · subst hj
      simp
    · simp [Matrix.updateRow_ne hj, Function.update_of_ne hj]
  rw [hrow, Matrix.det_updateRow_add, hrowu, hrowv]

private theorem wronskian_diagonal_smul {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) {n : ℕ} (c : Fin n → R) (f : Fin n → A) :
    D.wronskian (fun j ↦ c j • f j) = D.wronskian f * algebraMap R A (∏ i : Fin n, c i) := by
  have hmat :
      (fun j : Fin n ↦ c j • f j) =
        fun j : Fin n ↦ ∑ i : Fin n, Matrix.diagonal c i j • f i := by
    ext j
    simp [Matrix.diagonal_apply]
  rw [hmat, D.wronskian_sum_smul, Matrix.det_diagonal]

/-- **Exact degree of the Wronskian for distinct-degree polynomials**: over a characteristic-zero
field `K`, if `q : Fin n → K[X]` has `(q i).degree = (d i : WithBot ℕ)` with `d : Fin n → ℕ`
injective, then `(wronskian q).degree = ((∑ i, d i - n.choose 2 : ℕ) : WithBot ℕ)`. -/
theorem degree_wronskian_of_injective {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {q : Fin n → K[X]} {d : Fin n → ℕ} (hd : ∀ i, (q i).degree = (d i : WithBot ℕ))
    (hinj : Function.Injective d) :
    ((Polynomial.derivative' : Derivation K K[X] K[X]).wronskian q).degree =
      ((∑ i, d i - n.choose 2 : ℕ) : WithBot ℕ) := by
  let D : Derivation K K[X] K[X] := Polynomial.derivative'
  have hq0 : ∀ i : Fin n, q i ≠ 0 := fun i h0 ↦ by
    have h := hd i
    rw [h0, Polynomial.degree_zero] at h
    exact WithBot.bot_ne_coe h
  have hlead0 : ∀ i : Fin n, (q i).leadingCoeff ≠ 0 :=
    fun i ↦ Polynomial.leadingCoeff_ne_zero.mpr (hq0 i)
  let lead : Fin n → K[X] := fun j ↦ Polynomial.C (q j).leadingCoeff * Polynomial.X ^ d j
  let rem : Fin n → K[X] := fun j ↦ q j - lead j
  have hlead_deg : ∀ j : Fin n, (lead j).degree = (d j : WithBot ℕ) :=
    fun j ↦ Polynomial.degree_C_mul_X_pow (d j) (hlead0 j)
  have hrem_deg : ∀ j : Fin n, (rem j).degree < (d j : WithBot ℕ) := by
    intro j
    rw [← hd j]
    refine Polynomial.degree_sub_lt_left ?_ (hq0 j) ?_
    · rw [hd j, hlead_deg j]
    · rw [Polynomial.leadingCoeff_C_mul_X_pow]
  have hchoose : n.choose 2 ≤ ∑ i : Fin n, d i := choose_two_le_sum_of_injective d hinj
  let M : ℕ := ∑ i : Fin n, d i - n.choose 2
  have hM_add : M + n.choose 2 = ∑ i : Fin n, d i := Nat.sub_add_cancel hchoose
  let mix : ℕ → Fin n → K[X] := fun k j ↦ if j.1 < k then q j else lead j
  have hmix_deg : ∀ k : ℕ, ∀ j : Fin n, (mix k j).degree = (d j : WithBot ℕ) := by
    intro k j
    dsimp [mix]
    split_ifs
    · exact hd j
    · exact hlead_deg j
  have hdiff_lt : ∀ k : ℕ, k ≤ n → (D.wronskian (mix k) - D.wronskian lead).degree <
      (M : WithBot ℕ) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : mix 0 = lead := by
        ext j
        simp [mix]
      rw [h0, sub_self, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe M
    | succ k ih =>
      intro hk
      have hk_lt : k < n := Nat.lt_of_succ_le hk
      let kFin : Fin n := ⟨k, hk_lt⟩
      have hmix_succ : mix (k + 1) = Function.update (mix k) kFin (q kFin) := by
        ext j
        by_cases hj : j = kFin
        · subst hj
          simp [mix, kFin]
        · have hj1 : j.1 ≠ k := fun h ↦ hj (Fin.ext h)
          have hiff : j.1 < k + 1 ↔ j.1 < k := by omega
          simp [mix, Function.update_of_ne hj, hiff]
      have hmix_k : mix k = Function.update (mix k) kFin (lead kFin) := by
        ext j
        by_cases hj : j = kFin
        · subst hj
          simp [mix, kFin]
        · simp [Function.update_of_ne hj]
      have hsplit : q kFin = lead kFin + rem kFin := by simp [rem]
      have hstep :
          D.wronskian (mix (k + 1)) - D.wronskian (mix k) =
            D.wronskian (Function.update (mix k) kFin (rem kFin)) := by
        rw [hmix_succ, hsplit, wronskian_update_add, ← hmix_k, add_sub_cancel_left]
      let g : Fin n → K[X] := Function.update (mix k) kFin (rem kFin)
      have hbound := degree_wronskian_add_choose_le g
      have hsum_lt : (∑ j : Fin n, (g j).degree) < ((∑ j : Fin n, d j : ℕ) : WithBot ℕ) := by
        rw [← Finset.add_sum_erase Finset.univ (fun j : Fin n ↦ (g j).degree)
          (Finset.mem_univ kFin)]
        have herase_eq :
            (∑ j ∈ Finset.univ.erase kFin, (g j).degree) =
              ((∑ j ∈ Finset.univ.erase kFin, d j : ℕ) : WithBot ℕ) := by
          rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hne : j ≠ kFin := Finset.ne_of_mem_erase hj
          simp [g, Function.update_of_ne hne, hmix_deg k j]
        have hsum_nat :
            ∑ j : Fin n, d j = d kFin + ∑ j ∈ Finset.univ.erase kFin, d j := by
          rw [← Finset.add_sum_erase Finset.univ d (Finset.mem_univ kFin)]
        rw [herase_eq, hsum_nat, Nat.cast_add]
        have hgk : (g kFin).degree < (d kFin : WithBot ℕ) := by
          simpa [g] using hrem_deg kFin
        by_cases hrem0 : rem kFin = 0
        · have hgk_bot : (g kFin).degree = ⊥ := by simp [g, hrem0]
          rw [hgk_bot, WithBot.bot_add]
          exact WithBot.bot_lt_coe _
        · have hgk_ne : g kFin ≠ 0 := by simpa [g] using hrem0
          rw [Polynomial.degree_eq_natDegree hgk_ne] at hgk ⊢
          norm_cast at hgk ⊢
          omega
      have hWg_lt : (D.wronskian g).degree < (M : WithBot ℕ) := by
        have hlt : (D.wronskian g).degree + ((n.choose 2 : ℕ) : WithBot ℕ) <
            ((M + n.choose 2 : ℕ) : WithBot ℕ) := by
          rw [hM_add]
          exact hbound.trans_lt hsum_lt
        by_cases hWg0 : D.wronskian g = 0
        · rw [hWg0, Polynomial.degree_zero]
          exact WithBot.bot_lt_coe M
        · rw [Polynomial.degree_eq_natDegree hWg0] at hlt ⊢
          norm_cast at hlt ⊢
          omega
      have hdecomp :
          D.wronskian (mix (k + 1)) - D.wronskian lead =
            (D.wronskian (mix (k + 1)) - D.wronskian (mix k)) +
              (D.wronskian (mix k) - D.wronskian lead) := by
        ring
      rw [hdecomp, hstep]
      exact (Polynomial.degree_add_le _ _).trans_lt
        (max_lt hWg_lt (ih (Nat.le_of_succ_le hk)))
  have hmix_n : mix n = q := by
    ext j
    simp [mix, j.isLt]
  have hdiff_q : (D.wronskian q - D.wronskian lead).degree < (M : WithBot ℕ) := by
    rw [← hmix_n]
    exact hdiff_lt n le_rfl
  have hlead_eq :
      D.wronskian lead =
        Polynomial.C
          ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((d j : K) - (d i : K))) *
            (∏ i : Fin n, (q i).leadingCoeff)) *
          Polynomial.X ^ M := by
    have hlead_smul : lead = fun j : Fin n ↦ (q j).leadingCoeff • (Polynomial.X ^ d j) := by
      ext j
      simp [lead, Algebra.smul_def, Polynomial.algebraMap_eq]
    rw [hlead_smul, wronskian_diagonal_smul, wronskian_X_pow d, Polynomial.algebraMap_eq,
      mul_comm _ (Polynomial.C (∏ i : Fin n, (q i).leadingCoeff)), ← mul_assoc, ← map_mul,
      mul_comm (∏ i : Fin n, (q i).leadingCoeff)]
  have hc0 :
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((d j : K) - (d i : K))) *
        (∏ i : Fin n, (q i).leadingCoeff) ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · rw [Finset.prod_ne_zero_iff]
      intro i _
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      have hne : d j ≠ d i := hinj.ne (Finset.mem_Ioi.mp hj).ne'
      exact sub_ne_zero.mpr (Nat.cast_injective.ne hne)
    · rw [Finset.prod_ne_zero_iff]
      intro i _
      exact hlead0 i
  have hlead_W_deg : (D.wronskian lead).degree = (M : WithBot ℕ) := by
    rw [hlead_eq]
    exact Polynomial.degree_C_mul_X_pow M hc0
  have hq_decomp : D.wronskian q = D.wronskian lead + (D.wronskian q - D.wronskian lead) := by
    ring
  rw [hq_decomp, Polynomial.degree_add_eq_left_of_degree_lt (hlead_W_deg ▸ hdiff_q), hlead_W_deg]

/-- Over a characteristic-zero field `K`, if `q : Fin n → K[X]` satisfies
`(q i).degree = (d i : WithBot ℕ)` with `d : Fin n → ℕ` injective, then
`(Polynomial.derivative' : Derivation K K[X] K[X]).wronskian q` is nonzero. -/
theorem wronskian_ne_zero_of_injective {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {q : Fin n → K[X]} {d : Fin n → ℕ} (hd : ∀ i, (q i).degree = (d i : WithBot ℕ))
    (hinj : Function.Injective d) :
    (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian q ≠ 0 := by
  rw [← Polynomial.degree_ne_bot, degree_wronskian_of_injective hd hinj]
  exact WithBot.coe_ne_bot

/-- Over a characteristic-zero field `K`, if `q : Fin n → K[X]` satisfies
`(q i).degree = (d i : WithBot ℕ)` with `d : Fin n → ℕ` injective, then
`((Polynomial.derivative' : Derivation K K[X] K[X]).wronskian q).natDegree =
∑ i, d i - n.choose 2`. -/
theorem natDegree_wronskian_of_injective {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {q : Fin n → K[X]} {d : Fin n → ℕ} (hd : ∀ i, (q i).degree = (d i : WithBot ℕ))
    (hinj : Function.Injective d) :
    ((Polynomial.derivative' : Derivation K K[X] K[X]).wronskian q).natDegree =
      ∑ i, d i - n.choose 2 :=
  Polynomial.natDegree_eq_of_degree_eq_some (degree_wronskian_of_injective hd hinj)

/-! ### Distinct-degree reduction and constant-Wronskian characterization -/

/-- **Distinct-degree reduction**: over any field `K`, any `K`-linearly independent tuple
`p : Fin n → K[X]` can be transformed by column transvections into a tuple `q : Fin n → K[X]` of
nonzero polynomials with pairwise distinct `natDegree`s, preserving the supremum degree, the
Wronskian under `Polynomial.derivative'`, and the `K`-linear span. -/
theorem exists_distinct_degree_wronskian_eq {K : Type*} [Field K] {n : ℕ} {p : Fin n → K[X]}
    (hp : LinearIndependent K p) :
    ∃ q : Fin n → K[X],
      Finset.univ.sup (fun i ↦ (q i).degree) = Finset.univ.sup (fun i ↦ (p i).degree) ∧
      (∀ i, q i ≠ 0) ∧
      Function.Injective (fun i ↦ (q i).natDegree) ∧
      (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian q =
        (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian p ∧
      Submodule.span K (Set.range q) = Submodule.span K (Set.range p) := by
  suffices h :
      ∀ N : ℕ, ∀ f : Fin n → K[X],
        LinearIndependent K f →
        ∑ i : Fin n, (f i).natDegree = N →
        ∃ q : Fin n → K[X],
          Finset.univ.sup (fun i ↦ (q i).degree) = Finset.univ.sup (fun i ↦ (f i).degree) ∧
          (∀ i, q i ≠ 0) ∧
          Function.Injective (fun i ↦ (q i).natDegree) ∧
          (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian q =
            (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian f ∧
          Submodule.span K (Set.range q) = Submodule.span K (Set.range f) from
    h (∑ i : Fin n, (p i).natDegree) p hp rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro f hf hN
    by_cases hinj : Function.Injective (fun i ↦ (f i).natDegree)
    · exact ⟨f, rfl, fun i ↦ hf.ne_zero i, hinj, rfl, rfl⟩
    · simp only [Function.Injective, not_forall] at hinj
      obtain ⟨i, j, hdeg, hij⟩ := hinj
      have hfi0 : f i ≠ 0 := hf.ne_zero i
      have hfj0 : f j ≠ 0 := hf.ne_zero j
      let c : K := (f j).leadingCoeff / (f i).leadingCoeff
      let f' : Fin n → K[X] := Function.update f j (f j - Polynomial.C c * f i)
      have hj_update : f' j = f j - Polynomial.C c * f i := Function.update_self j _ f
      have hne_update : ∀ k : Fin n, k ≠ j → f' k = f k :=
        fun k hk ↦ Function.update_of_ne hk _ f
      have hi_update : f' i = f i := hne_update i hij
      have hf' : LinearIndependent K f' := by
        rw [Fintype.linearIndependent_iff]
        intro a ha
        have hsum :
            (∑ k : Fin n, (a k - if k = i then a j * c else 0) • f k) = 0 := by
          rw [← ha, ← Finset.add_sum_erase Finset.univ (fun k ↦ a k • f' k) (Finset.mem_univ j),
            ← Finset.add_sum_erase Finset.univ
              (fun k ↦ (a k - if k = i then a j * c else 0) • f k) (Finset.mem_univ j)]
          have hj_eq : f' j = f j - c • f i := by
            rw [hj_update, Algebra.smul_def, Polynomial.algebraMap_eq]
          rw [hj_eq, smul_sub, smul_smul, ite_eq_right (Ne.symm hij), sub_zero]
          have herase :
              (∑ k ∈ Finset.univ.erase j,
                (a k - if k = i then a j * c else 0) • f k) =
              (∑ k ∈ Finset.univ.erase j, a k • f' k) - (a j * c) • f i := by
            have hcongr :
                (∑ k ∈ Finset.univ.erase j, a k • f' k) =
                  ∑ k ∈ Finset.univ.erase j, a k • f k :=
              Finset.sum_congr rfl fun k hk ↦ by
                rw [hne_update k (Finset.ne_of_mem_erase hk)]
            rw [hcongr, ← Finset.add_sum_erase (Finset.univ.erase j)
                (fun k ↦ (a k - if k = i then a j * c else 0) • f k)
                (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩),
              ← Finset.add_sum_erase (Finset.univ.erase j)
                (fun k ↦ a k • f k)
                (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)]
            simp only [↓reduceIte, sub_smul]
            have hrest :
                (∑ k ∈ (Finset.univ.erase j).erase i,
                  (a k • f k - (if k = i then a j * c else 0) • f k)) =
                ∑ k ∈ (Finset.univ.erase j).erase i, a k • f k :=
              Finset.sum_congr rfl fun k hk ↦ by
                rw [ite_eq_right (Finset.ne_of_mem_erase hk), zero_smul, sub_zero]
            rw [hrest]
            abel
          rw [herase]
          abel
        have ha' := Fintype.linearIndependent_iff.mp hf _ hsum
        have haj : a j = 0 := by
          have h := ha' j
          simpa [Ne.symm hij] using h
        intro k
        have h := ha' k
        simpa [haj] using h
      have hfj'_deg : (f' j).degree < (f j).degree := by
        have hlc_i : (f i).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hfi0
        have hlc_j : (f j).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hfj0
        have hc0 : c ≠ 0 := div_ne_zero hlc_j hlc_i
        have hg_deg : (Polynomial.C c * f i).degree = (f j).degree := by
          rw [Polynomial.degree_C_mul hc0, Polynomial.degree_eq_natDegree hfi0,
            Polynomial.degree_eq_natDegree hfj0, hdeg]
        have hg_lc : (Polynomial.C c * f i).leadingCoeff = (f j).leadingCoeff := by
          have hmul0 : (Polynomial.C c).leadingCoeff * (f i).leadingCoeff ≠ 0 := by
            rw [Polynomial.leadingCoeff_C]
            exact mul_ne_zero hc0 hlc_i
          rw [Polynomial.leadingCoeff_mul' hmul0, Polynomial.leadingCoeff_C]
          exact div_mul_cancel₀ _ hlc_i
        rw [hj_update]
        exact Polynomial.degree_sub_lt_left hg_deg.symm hfj0 hg_lc.symm
      have hfj'_nat : (f' j).natDegree < (f j).natDegree := by
        have hne : f' j ≠ 0 := hf'.ne_zero j
        rw [Polynomial.degree_eq_natDegree hne, Polynomial.degree_eq_natDegree hfj0] at hfj'_deg
        exact WithBot.coe_lt_coe.mp hfj'_deg
      have hsum_lt : ∑ k : Fin n, (f' k).natDegree < N := by
        rw [← hN,
          ← Finset.add_sum_erase Finset.univ (fun k ↦ (f' k).natDegree) (Finset.mem_univ j),
          ← Finset.add_sum_erase Finset.univ (fun k ↦ (f k).natDegree) (Finset.mem_univ j)]
        have herase :
            (∑ k ∈ Finset.univ.erase j, (f' k).natDegree) =
              ∑ k ∈ Finset.univ.erase j, (f k).natDegree :=
          Finset.sum_congr rfl fun k hk ↦ by
            rw [hne_update k (Finset.ne_of_mem_erase hk)]
        omega
      have hsup_eq :
          Finset.univ.sup (fun k ↦ (f' k).degree) = Finset.univ.sup (fun k ↦ (f k).degree) := by
        refine le_antisymm (Finset.sup_le fun k _ ↦ ?_) (Finset.sup_le fun k _ ↦ ?_)
        · by_cases hk : k = j
          · subst hk
            exact hfj'_deg.le.trans (Finset.le_sup (f := fun m ↦ (f m).degree) (Finset.mem_univ k))
          · rw [hne_update k hk]
            exact Finset.le_sup (f := fun m ↦ (f m).degree) (Finset.mem_univ k)
        · by_cases hk : k = j
          · subst hk
            have hfj_eq : f k = f' k + Polynomial.C c * f' i := by
              rw [hj_update, hi_update, sub_add_cancel]
            rw [hfj_eq]
            refine (Polynomial.degree_add_le _ _).trans
              (max_le (Finset.le_sup (f := fun m ↦ (f' m).degree) (Finset.mem_univ k)) ?_)
            refine (Polynomial.degree_mul_le (Polynomial.C c) (f' i)).trans ?_
            calc
              (Polynomial.C c).degree + (f' i).degree
                ≤ 0 + Finset.univ.sup (fun m ↦ (f' m).degree) :=
                    add_le_add Polynomial.degree_C_le
                      (Finset.le_sup (f := fun m ↦ (f' m).degree) (Finset.mem_univ i))
              _ = Finset.univ.sup (fun m ↦ (f' m).degree) := zero_add _
          · rw [← hne_update k hk]
            exact Finset.le_sup (f := fun m ↦ (f' m).degree) (Finset.mem_univ k)
      have hw_eq :
          (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian f' =
            (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian f := by
        classical
        have htrans :
            f' = fun k : Fin n ↦ ∑ r : Fin n, (Matrix.transvection i j (-c)) r k • f r := by
          funext k
          by_cases hk : k = j
          · subst hk
            rw [hj_update,
              ← Finset.add_sum_erase Finset.univ
                (fun r : Fin n ↦ (Matrix.transvection i k (-c)) r k • f r) (Finset.mem_univ k),
              ← Finset.add_sum_erase (Finset.univ.erase k)
                (fun r : Fin n ↦ (Matrix.transvection i k (-c)) r k • f r)
                (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)]
            have hrest :
                (∑ r ∈ (Finset.univ.erase k).erase i,
                  (Matrix.transvection i k (-c)) r k • f r) = 0 := by
              refine Finset.sum_eq_zero fun r hr ↦ ?_
              have hri : r ≠ i := Finset.ne_of_mem_erase hr
              have hrk : r ≠ k := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
              simp [Matrix.transvection, hrk, hri.symm]
            have hkk : (Matrix.transvection i k (-c)) k k = 1 := by
              simp [Matrix.transvection, hij]
            have hik : (Matrix.transvection i k (-c)) i k = -c := by
              simp [Matrix.transvection, hij]
            rw [hkk, hik, hrest, one_smul, neg_smul, add_zero, ← sub_eq_add_neg,
              Algebra.smul_def, Polynomial.algebraMap_eq]
          · rw [hne_update k hk]
            have hkk : (Matrix.transvection i j (-c)) k k = 1 := by
              simp [Matrix.transvection, Ne.symm hk]
            rw [← one_smul K (f k), ← hkk]
            refine (Finset.sum_eq_single
              (f := fun r : Fin n ↦ (Matrix.transvection i j (-c)) r k • f r)
              k (fun r _ hrk ↦ ?_) (fun hk_univ ↦ ?_)).symm
            · have hjk : ¬ (i = r ∧ j = k) := fun h ↦ hk h.2.symm
              simp [Matrix.transvection, hrk, hjk]
            · exact absurd (Finset.mem_univ k) hk_univ
        rw [htrans, Derivation.wronskian_sum_smul, Matrix.det_transvection_of_ne i j hij (-c),
          map_one, mul_one]
      have hspan_eq : Submodule.span K (Set.range f') = Submodule.span K (Set.range f) := by
        refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
        · rintro _ ⟨k, rfl⟩
          by_cases hk : k = j
          · subst hk
            have hj_mem : f k ∈ Submodule.span K (Set.range f) :=
              Submodule.subset_span ⟨k, rfl⟩
            have hi_mem : f i ∈ Submodule.span K (Set.range f) :=
              Submodule.subset_span ⟨i, rfl⟩
            have hsub : f k - c • f i ∈ Submodule.span K (Set.range f) :=
              Submodule.sub_mem (p := Submodule.span K (Set.range f)) hj_mem
                (Submodule.smul_mem _ c hi_mem)
            have hfk_eq : f' k = f k - c • f i := by
              rw [hj_update, Algebra.smul_def, Polynomial.algebraMap_eq]
            rwa [hfk_eq]
          · rw [hne_update k hk]
            exact Submodule.subset_span ⟨k, rfl⟩
        · rintro _ ⟨k, rfl⟩
          by_cases hk : k = j
          · subst hk
            have hj'_mem : f' k ∈ Submodule.span K (Set.range f') :=
              Submodule.subset_span ⟨k, rfl⟩
            have hi'_mem : f' i ∈ Submodule.span K (Set.range f') :=
              Submodule.subset_span ⟨i, rfl⟩
            have hadd : f' k + c • f' i ∈ Submodule.span K (Set.range f') :=
              Submodule.add_mem (p := Submodule.span K (Set.range f')) hj'_mem
                (Submodule.smul_mem _ c hi'_mem)
            have hfk_eq : f k = f' k + c • f' i := by
              rw [hj_update, hi_update, Algebra.smul_def, Polynomial.algebraMap_eq, sub_add_cancel]
            rwa [← hfk_eq] at hadd
          · rw [← hne_update k hk]
            exact Submodule.subset_span ⟨k, rfl⟩
      obtain ⟨q, hq_sup, hq_ne, hq_inj, hq_w, hq_span⟩ := ih _ hsum_lt f' hf' rfl
      exact ⟨q, hq_sup.trans hsup_eq, hq_ne, hq_inj, hq_w.trans hw_eq, hq_span.trans hspan_eq⟩

private theorem sum_rev_val_eq_choose_two (n : ℕ) :
    (∑ i : Fin n, (n - 1 - i.1)) = n.choose 2 := by
  have hrev : (∑ i : Fin n, (n - 1 - i.1)) = ∑ i : Fin n, (Fin.revPerm i).1 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change n - 1 - i.1 = (Fin.rev i).1
    rw [Fin.val_rev]
    omega
  rw [hrev, Equiv.sum_comp Fin.revPerm (fun k : Fin n ↦ k.1),
    Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) n, Finset.sum_range_id, Nat.choose_two_right]

private theorem sub_one_sub_le_of_strictAnti {n : ℕ} {d : Fin n → ℕ} (hanti : StrictAnti d) :
    ∀ i : Fin n, n - 1 - i.1 ≤ d i := by
  suffices h : ∀ k : ℕ, ∀ i : Fin n, i.1 + k + 1 = n → k ≤ d i from
    fun i ↦ h (n - 1 - i.1) i (by omega)
  intro k
  induction k with
  | zero =>
    intro i _
    exact Nat.zero_le _
  | succ k ih =>
    intro i hik
    let i' : Fin n := ⟨i.1 + 1, by omega⟩
    have hlt : i < i' := Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1)
    have hik' : i'.1 + k + 1 = n := by
      dsimp [i']
      omega
    exact Nat.succ_le_of_lt ((ih i' hik').trans_lt (hanti hlt))

/-- **Strictly decreasing degree rigidity for constant Wronskians**: over a characteristic-zero
field `K`, if `q : Fin n → K[X]` has `(q i).degree = (d i : WithBot ℕ)` with `d : Fin n → ℕ`
strictly antitone, and `(Polynomial.derivative' : Derivation K K[X] K[X]).wronskian q = C c` for
some `c ≠ 0`, then `d i = n - 1 - i.1` for every `i : Fin n`. -/
theorem strictAnti_natDegree_eq_of_wronskian_eq_C {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {q : Fin n → K[X]} {d : Fin n → ℕ} (hd : ∀ i, (q i).degree = (d i : WithBot ℕ))
    (hanti : StrictAnti d) {c : K} (hc : c ≠ 0)
    (hw : (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian q = Polynomial.C c) :
    ∀ i : Fin n, d i = n - 1 - i.1 := by
  have hdeg := degree_wronskian_of_injective hd hanti.injective
  rw [hw, Polynomial.degree_C hc] at hdeg
  have hsub0 : ∑ i : Fin n, d i - n.choose 2 = 0 := by
    exact_mod_cast hdeg.symm
  have hle : ∑ i : Fin n, d i ≤ n.choose 2 := Nat.sub_eq_zero_iff_le.mp hsub0
  have hge : n.choose 2 ≤ ∑ i : Fin n, d i :=
    choose_two_le_sum_of_injective d hanti.injective
  have heq : ∑ i : Fin n, (n - 1 - i.1) = ∑ i : Fin n, d i := by
    rw [sum_rev_val_eq_choose_two]
    exact le_antisymm hge hle
  have hpoint : ∀ i : Fin n, n - 1 - i.1 ≤ d i := sub_one_sub_le_of_strictAnti hanti
  intro i
  exact ((Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hpoint j)).mp heq i (Finset.mem_univ i)).symm

private theorem wronskian_monomial_basis_ne_zero (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    ∃ c₀ : K, c₀ ≠ 0 ∧
      (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian
        (fun j : Fin n ↦ Polynomial.X ^ j.1) = Polynomial.C c₀ := by
  let c₀ : K := ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((j.1 : K) - (i.1 : K))
  refine ⟨c₀, ?_, ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    exact sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne (Finset.mem_Ioi.mp hj).ne'))
  · have hexp : (∑ j : Fin n, j.1) - n.choose 2 = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) n, Finset.sum_range_id,
        Nat.choose_two_right, Nat.sub_self]
    rw [wronskian_X_pow (fun j : Fin n ↦ j.1), hexp, pow_zero, mul_one]

/-- **Characterization of nonzero constant Wronskians**: over a field `K` of characteristic zero,
a `K`-linearly independent tuple `p : Fin n → K[X]` has
`(Polynomial.derivative' : Derivation K K[X] K[X]).wronskian p = Polynomial.C c` for some `c ≠ 0`
if and only if there exists an invertible matrix `A : Matrix (Fin n) (Fin n) K` (`IsUnit A.det`)
such that `p i = ∑ j : Fin n, Polynomial.C (A i j) * Polynomial.X ^ j.1` for all `i : Fin n`. -/
theorem exists_C_ne_zero_wronskian_iff {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {p : Fin n → K[X]} (hp : LinearIndependent K p) :
    (∃ c : K, c ≠ 0 ∧
      (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian p = Polynomial.C c) ↔
      ∃ A : Matrix (Fin n) (Fin n) K, IsUnit A.det ∧
        ∀ i : Fin n, p i = ∑ j : Fin n, Polynomial.C (A i j) * Polynomial.X ^ j.1 := by
  obtain ⟨c₀, hc₀, hw₀⟩ := wronskian_monomial_basis_ne_zero K n
  have hwronsk_mat : ∀ A : Matrix (Fin n) (Fin n) K,
      (∀ i : Fin n, p i = ∑ j : Fin n, Polynomial.C (A i j) * Polynomial.X ^ j.1) →
      (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian p =
        Polynomial.C (c₀ * A.det) := by
    intro A hpA
    have hp_smul : p = fun i : Fin n ↦ ∑ j : Fin n, Aᵀ j i • (Polynomial.X ^ j.1 : K[X]) := by
      funext i
      rw [hpA i]
      refine Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun j _ ↦ ?_
      change Polynomial.C (A i j) * Polynomial.X ^ j.1 =
        (A i j : K) • (Polynomial.X ^ j.1 : K[X])
      rw [Algebra.smul_def, Polynomial.algebraMap_eq]
    rw [hp_smul,
      Derivation.wronskian_sum_smul (Polynomial.derivative' : Derivation K K[X] K[X])
        (fun j : Fin n ↦ Polynomial.X ^ j.1) Aᵀ,
      hw₀, Matrix.det_transpose, Polynomial.algebraMap_eq, ← map_mul (Polynomial.C : K →+* K[X])]
  constructor
  · rintro ⟨c, hc, hw⟩
    obtain ⟨q, hq_sup, hq_ne, hq_inj, hq_w, _⟩ := exists_distinct_degree_wronskian_eq hp
    let S : Finset ℕ := Finset.univ.image (fun i : Fin n ↦ (q i).natDegree)
    have hScard : S.card = n := by
      rw [Finset.card_image_of_injective Finset.univ hq_inj, Finset.card_univ, Fintype.card_fin]
    let eS : Fin n ≃o S := S.orderIsoOfFin hScard
    let eDeg : Fin n ≃ S :=
      Equiv.ofBijective
        (fun i : Fin n ↦ ⟨(q i).natDegree, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
        ⟨fun i j h ↦ hq_inj (congrArg Subtype.val h),
         fun ⟨m, hm⟩ ↦ let ⟨i, _, hi⟩ := Finset.mem_image.mp hm; ⟨i, Subtype.ext hi⟩⟩
    let σ : Equiv.Perm (Fin n) := Fin.revPerm.trans (eS.toEquiv.trans eDeg.symm)
    have hσ_nat : ∀ i : Fin n, (q (σ i)).natDegree = (eS (Fin.rev i)).1 := by
      intro i
      exact congrArg Subtype.val (eDeg.apply_symm_apply (eS (Fin.rev i)))
    let d : Fin n → ℕ := fun i ↦ (q (σ i)).natDegree
    have hanti : StrictAnti d := by
      intro i j hij
      dsimp [d]
      rw [hσ_nat i, hσ_nat j]
      exact eS.strictMono (Fin.rev_lt_rev.mpr hij)
    have hd : ∀ i : Fin n, (q (σ i)).degree = (d i : WithBot ℕ) :=
      fun i ↦ Polynomial.degree_eq_natDegree (hq_ne (σ i))
    have hqσ_w :
        (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian (q ∘ σ) =
          Polynomial.C (Equiv.Perm.sign σ • c) := by
      rw [Derivation.wronskian_comp_perm, hq_w, hw, Units.smul_def, Units.smul_def,
        zsmul_eq_mul, zsmul_eq_mul, ← map_intCast (Polynomial.C : K →+* K[X]),
        ← map_mul (Polynomial.C : K →+* K[X])]
    have hsign_c : Equiv.Perm.sign σ • c ≠ 0 := by
      rw [Units.smul_def, zsmul_eq_mul]
      exact mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero (Equiv.Perm.sign σ))) hc
    have hd_eq := strictAnti_natDegree_eq_of_wronskian_eq_C hd hanti hsign_c hqσ_w
    have hq_lt : ∀ i : Fin n, (q i).degree < (n : WithBot ℕ) := by
      intro i
      rw [Polynomial.degree_eq_natDegree (hq_ne i)]
      have hnat := hd_eq (σ.symm i)
      simp only [d, Equiv.apply_symm_apply] at hnat
      have hlt : (σ.symm i).1 < n := (σ.symm i).isLt
      exact_mod_cast (by omega : (q i).natDegree < n)
    have hp_lt : ∀ i : Fin n, (p i).natDegree < n := by
      intro i
      have hsup_lt : Finset.univ.sup (fun k : Fin n ↦ (q k).degree) < (n : WithBot ℕ) :=
        (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun k _ ↦ hq_lt k
      rw [hq_sup] at hsup_lt
      have hpi_deg : (p i).degree < (n : WithBot ℕ) :=
        (Finset.le_sup (Finset.mem_univ i)).trans_lt hsup_lt
      rw [Polynomial.degree_eq_natDegree (hp.ne_zero i)] at hpi_deg
      exact_mod_cast hpi_deg
    let A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j : Fin n ↦ (p i).coeff j.1
    have hpA : ∀ i : Fin n, p i = ∑ j : Fin n, Polynomial.C (A i j) * Polynomial.X ^ j.1 := by
      intro i
      rw [(p i).as_sum_range_C_mul_X_pow' (hp_lt i),
        ← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ Polynomial.C ((p i).coeff j) * Polynomial.X ^ j) n]
      rfl
    refine ⟨A, ?_, hpA⟩
    have hC_eq : Polynomial.C c = Polynomial.C (c₀ * A.det) := hw.symm.trans (hwronsk_mat A hpA)
    have hc_eq : c = c₀ * A.det := Polynomial.C_inj.mp hC_eq
    have hdet0 : A.det ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hc_eq
      exact hc hc_eq
    exact isUnit_iff_ne_zero.mpr hdet0
  · rintro ⟨A, hA, hpA⟩
    exact ⟨c₀ * A.det, mul_ne_zero hc₀ hA.ne_zero, hwronsk_mat A hpA⟩

/-! ### Explicit examples and characteristic-`2` counterexamples -/

/-- Example over `ℚ`: the linearly independent triple `![X ^ 2 + X, 2 * X ^ 2, X - 2]` has
nonzero constant Wronskian `-8` and admits an explicit invertible transition matrix `A`
(`A.det = -4`) expressing it in the monomial basis `(1, X, X ^ 2)`. -/
theorem wronskian_rat_poly_constant_witness :
    let p : Fin 3 → ℚ[X] := ![Polynomial.X ^ 2 + Polynomial.X, 2 * Polynomial.X ^ 2,
      Polynomial.X - 2]
    (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).wronskian p = Polynomial.C (-8) ∧
    LinearIndependent ℚ p ∧
    ∃ A : Matrix (Fin 3) (Fin 3) ℚ, A.det = -4 ∧ IsUnit A.det ∧
      ∀ i : Fin 3, p i = ∑ j : Fin 3, Polynomial.C (A i j) * Polynomial.X ^ j.1 := by
  intro p
  have hw : (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).wronskian p = Polynomial.C (-8) := by
    rw [Derivation.wronskian_def, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      Function.iterate_zero_apply, Function.iterate_succ_apply', Polynomial.derivative'_apply]
    simp [p, map_ofNat, map_neg]
    ring
  have hne : (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).wronskian p ≠ 0 :=
    hw ▸ Polynomial.C_ne_zero.mpr (by norm_num)
  let A : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![0, 1, 1], ![0, 0, 2], ![-2, 1, 0]]
  have hdet : A.det = -4 := by
    rw [Matrix.det_fin_three]
    simp [A]
    norm_num
  refine ⟨hw, (Polynomial.wronskian_derivative'_ne_zero_iff p).mp hne,
    A, hdet, hdet ▸ (by norm_num : IsUnit (-4 : ℚ)), ?_⟩
  intro i
  fin_cases i
  · simp [p, A, Fin.sum_univ_three]
    ring
  · simp [p, A, Fin.sum_univ_three, map_ofNat]
  · simp [p, A, Fin.sum_univ_three, map_ofNat, map_neg]
    ring

/-- Non-constant Wronskian example over `ℚ`: the triple `![X ^ 3, X ^ 3 + X ^ 2, X ^ 2 - 2]` has
Wronskian `12 * X ^ 2` of `natDegree = 2`, and therefore has no nonzero constant Wronskian. -/
theorem wronskian_rat_poly_nonconstant_witness :
    let q : Fin 3 → ℚ[X] := ![Polynomial.X ^ 3, Polynomial.X ^ 3 + Polynomial.X ^ 2,
      Polynomial.X ^ 2 - 2]
    (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).wronskian q = 12 * Polynomial.X ^ 2 ∧
    ((Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).wronskian q).natDegree = 2 ∧
    LinearIndependent ℚ q ∧
    ¬ ∃ c : ℚ, (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).wronskian q = Polynomial.C c := by
  intro q
  have hw : (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).wronskian q =
      12 * Polynomial.X ^ 2 := by
    rw [Derivation.wronskian_def, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      Function.iterate_zero_apply, Function.iterate_succ_apply', Polynomial.derivative'_apply]
    simp [q, map_ofNat]
    ring
  have hdeg : ((Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).wronskian q).natDegree = 2 := by
    rw [hw]
    have h12 : (12 : ℚ[X]) = Polynomial.C (12 : ℚ) :=
      (map_ofNat (Polynomial.C : ℚ →+* ℚ[X]) 12).symm
    rw [h12, Polynomial.natDegree_C_mul_X_pow 2 (a := (12 : ℚ)) (by norm_num)]
  have hne : (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).wronskian q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    exact absurd hdeg (by norm_num)
  refine ⟨hw, hdeg, (Polynomial.wronskian_derivative'_ne_zero_iff q).mp hne, ?_⟩
  rintro ⟨c, hc⟩
  rw [hc, Polynomial.natDegree_C] at hdeg
  exact absurd hdeg (by norm_num)

/-- Positive-characteristic counterexample to the distinct-degree formula: over `ZMod 2`, the
pair `![X ^ 2, 1]` has strictly decreasing degrees `![2, 0]`, yet its Wronskian vanishes. -/
theorem exists_char_two_strictAnti_wronskian_eq_zero :
    ∃ (q : Fin 2 → (ZMod 2)[X]) (d : Fin 2 → ℕ),
      (∀ i, (q i).degree = (d i : WithBot ℕ)) ∧
      StrictAnti d ∧
      (Polynomial.derivative' : Derivation (ZMod 2) (ZMod 2)[X] (ZMod 2)[X]).wronskian q = 0 := by
  refine ⟨![Polynomial.X ^ 2, (1 : (ZMod 2)[X])], ![2, 0], ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · simp
    · simp
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · rw [Derivation.wronskian_pair]
    simp only [Polynomial.derivative'_apply, Polynomial.derivative_one, mul_zero,
      Polynomial.derivative_X_pow]
    rw [CharP.cast_eq_zero (ZMod 2) 2, map_zero, zero_mul, mul_zero, sub_self]

/-- Positive-characteristic counterexample to the constant-Wronskian characterization: over
`ZMod 2`, `![X ^ 2 + X, 1]` is `ZMod 2`-linearly independent with nonzero constant Wronskian
`Polynomial.C 1`, yet admits no transition matrix `A : Matrix (Fin 2) (Fin 2) (ZMod 2)` expressing
it in the monomial basis `(1, X)`. -/
theorem exists_char_two_constant_wronskian_not_span :
    ∃ p : Fin 2 → (ZMod 2)[X],
      LinearIndependent (ZMod 2) p ∧
      (Polynomial.derivative' : Derivation (ZMod 2) (ZMod 2)[X] (ZMod 2)[X]).wronskian p =
        Polynomial.C 1 ∧
      ¬ ∃ A : Matrix (Fin 2) (Fin 2) (ZMod 2),
        ∀ i : Fin 2, p i = ∑ j : Fin 2, Polynomial.C (A i j) * Polynomial.X ^ j.1 := by
  let p : Fin 2 → (ZMod 2)[X] := ![Polynomial.X ^ 2 + Polynomial.X, (1 : (ZMod 2)[X])]
  refine ⟨p, ?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h2 := congrArg (fun f : (ZMod 2)[X] ↦ f.coeff 2) hc
    have h0 := congrArg (fun f : (ZMod 2)[X] ↦ f.coeff 0) hc
    simp only [p, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one, smul_eq_mul] at h2 h0
    fin_cases i
    · simpa using h2
    · simpa using h0
  · rw [Derivation.wronskian_pair, Polynomial.derivative'_apply, Polynomial.derivative'_apply,
      Polynomial.derivative_one, mul_zero, zero_sub, Polynomial.derivative_add,
      Polynomial.derivative_X_pow, Polynomial.derivative_X]
    have h2 : Polynomial.C ((2 : ℕ) : ZMod 2) = (0 : (ZMod 2)[X]) := by
      change Polynomial.C (0 : ZMod 2) = 0
      exact map_zero _
    have hm1 : (-1 : (ZMod 2)[X]) = Polynomial.C 1 := by
      rw [← map_one (Polynomial.C : ZMod 2 →+* (ZMod 2)[X]),
        ← map_neg (Polynomial.C : ZMod 2 →+* (ZMod 2)[X])]
      rfl
    rw [h2, zero_mul, zero_add, mul_one, hm1]
  · rintro ⟨A, hA⟩
    have h0 := congrArg (fun f : (ZMod 2)[X] ↦ f.coeff 2) (hA 0)
    simp only [p, Matrix.cons_val_zero, Fin.sum_univ_two, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C_mul] at h0
    norm_num at h0

end Polynomial
