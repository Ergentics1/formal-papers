/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.RingTheory.Derivation.LaurentDegree
public import PaperLib.RingTheory.Derivation.PolynomialWronskian

import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Degree Bounds, Coupled Reductions, and Constant Wronskians of Laurent Polynomials

Building on the minimum-degree and integer-degree calculus of
`PaperLib.RingTheory.Derivation.LaurentDegree`, this module establishes universal Wronskian
bounds and exact distinct-exponent formulas for `LaurentPolynomial.derivative'`, and proves the
coupled column-transvection reduction and full characterization of linearly independent
Laurent polynomial tuples with nonzero constant Wronskian over fields of characteristic zero:

1. **Laurent Wronskian degree bounds and exact formulas
   (`LaurentPolynomial.degree_wronskian_add_choose_le`,
   `LaurentPolynomial.le_minDegree_wronskian_add_choose`,
   `LaurentPolynomial.degree_wronskian_of_injective`,
   `LaurentPolynomial.minDegree_wronskian_of_injective`)**:
   over any field `K`, `((derivative' K).wronskian f).degree + n.choose 2 ≤ ∑ j, (f j).degree`
   and `∑ j, (f j).minDegree ≤ ((derivative' K).wronskian f).minDegree + n.choose 2`; when
   `CharZero K` and the degrees `d i` (respectively minimum degrees `e i`) of `q i` are pairwise
   distinct, `(derivative' K).wronskian q` has exact degree `∑ i, d i - n.choose 2`
   (respectively exact minimum degree `∑ i, e i - n.choose 2`).
2. **Distinct max-degree, distinct min-degree, and coupled column reductions
   (`LaurentPolynomial.exists_distinct_degree_wronskian_eq`,
   `LaurentPolynomial.exists_distinct_minDegree_wronskian_eq_le_max`,
   `LaurentPolynomial.exists_distinct_minDegree_wronskian_eq`,
   `LaurentPolynomial.exists_coupled_degree_minDegree_wronskian_eq`)**:
   over any field `K`, any `K`-linearly independent tuple `p : Fin n → K[T;T⁻¹]` reduces via
   column transvections (preserving Wronskian and `K`-span) to a tuple `q` with pairwise distinct
   `maxIntDegree`s, and `q` in turn reduces to a tuple `qtilde` with pairwise distinct
   `minIntDegree`s while satisfying `(qtilde i).maxIntDegree ≤ (q i).maxIntDegree` for every `i`.
3. **Monomial basis and characterization of nonzero constant Laurent Wronskians
   (`LaurentPolynomial.exists_monomial_basis_of_wronskian_eq_C`,
   `LaurentPolynomial.exists_C_ne_zero_wronskian_iff`)**:
   over a field `K` of characteristic zero, a `K`-linearly independent tuple `p : Fin n → K[T;T⁻¹]`
   satisfies `(derivative' K).wronskian p = C c` for some `c ≠ 0` if and only if there exist an
   invertible matrix `A : Matrix (Fin n) (Fin n) K` (`IsUnit A.det`) and an injective exponent
   tuple `r : Fin n → ℤ` with `∑ i, r i = n.choose 2` such that
   `p i = ∑ j : Fin n, C (A i j) * T (r j)` for all `i : Fin n`.

## Main declarations

* `LaurentPolynomial.degree_derivative_add_one_le`,
  `LaurentPolynomial.degree_iterate_derivative'_le`,
  `LaurentPolynomial.le_minDegree_derivative_add_one`,
  `LaurentPolynomial.le_minDegree_iterate_derivative'`,
  `LaurentPolynomial.degree_wronskian_add_choose_le`,
  `LaurentPolynomial.le_minDegree_wronskian_add_choose`: Wronskian degree and minimum-degree
  inequalities over any field `K`.
* `LaurentPolynomial.degree_wronskian_of_injective`,
  `LaurentPolynomial.minDegree_wronskian_of_injective`: exact degree and minimum-degree formulas
  for distinct-exponent tuples in characteristic zero.
* `LaurentPolynomial.exists_distinct_degree_wronskian_eq`,
  `LaurentPolynomial.exists_distinct_minDegree_wronskian_eq_le_max`,
  `LaurentPolynomial.exists_distinct_minDegree_wronskian_eq`,
  `LaurentPolynomial.exists_coupled_degree_minDegree_wronskian_eq`: column-transvection reductions
  to distinct max-degrees and coupled distinct min-degrees.
* `LaurentPolynomial.exists_monomial_basis_of_wronskian_eq_C`,
  `LaurentPolynomial.exists_C_ne_zero_wronskian_iff`: monomial-basis theorem and full
  characterization of nonzero constant Laurent Wronskians in characteristic zero.

## References

* I. Kaplansky, *An Introduction to Differential Algebra*, Hermann, Paris, 1957.
* M. van der Put and M. F. Singer, *Galois Theory of Linear Differential Equations*,
  Grundlehren der mathematischen Wissenschaften, Springer-Verlag, Berlin, 2003,
  doi:10.1007/978-3-642-55750-7.
* A. Garcia and J. F. Voloch, *Wronskians and linear independence in fields of prime
  characteristic*, Manuscripta Mathematica (1987), doi:10.1007/bf01170848.
-/

public section

open scoped Matrix LaurentPolynomial

namespace LaurentPolynomial

/-! ### Wronskian degree and minimum-degree bounds and exact formulas -/

section WronskianBounds

variable {K : Type*} [Field K]

/-- Differentiating a Laurent polynomial lowers its degree by at least `1`:
`(derivative f).degree + (1 : ℤ) ≤ f.degree`. -/
theorem degree_derivative_add_one_le (f : K[T;T⁻¹]) :
    (derivative f).degree + (1 : ℤ) ≤ f.degree := by
  by_cases hdf : derivative f = 0
  · rw [hdf, degree_zero, WithBot.bot_add]; exact bot_le
  · let m : ℤ := (derivative f).maxIntDegree
    have hm_ne : (derivative f).coeff m ≠ 0 := coeff_maxIntDegree_ne_zero hdf
    rw [coeff_derivative] at hm_ne
    have hle : ((m + 1 : ℤ) : WithBot ℤ) ≤ f.degree :=
      Finset.le_max (Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hm_ne))
    rwa [WithBot.coe_add, ← degree_eq_maxIntDegree hdf] at hle

/-- Iterating `LaurentPolynomial.derivative' K` `k` times lowers degree by at least `k`:
`((derivative' K)^[k] f).degree + (k : ℤ) ≤ f.degree`. -/
theorem degree_iterate_derivative'_le (k : ℕ) (f : K[T;T⁻¹]) :
    ((derivative' K : K[T;T⁻¹] → K[T;T⁻¹])^[k] f).degree + (k : ℤ) ≤ f.degree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', derivative'_apply, Nat.cast_succ, add_comm (k : ℤ) 1,
      WithBot.coe_add, ← add_assoc]
    exact (add_le_add (degree_derivative_add_one_le _) le_rfl).trans ih

/-- Differentiating a Laurent polynomial lowers its minimum degree by at most `1`:
`f.minDegree ≤ (derivative f).minDegree + (1 : ℤ)`. -/
theorem le_minDegree_derivative_add_one (f : K[T;T⁻¹]) :
    f.minDegree ≤ (derivative f).minDegree + (1 : ℤ) := by
  by_cases hdf : derivative f = 0
  · rw [hdf, minDegree_zero, WithTop.top_add]; exact le_top
  · let m : ℤ := (derivative f).minIntDegree
    have hm_ne : (derivative f).coeff m ≠ 0 := coeff_minIntDegree_ne_zero hdf
    rw [coeff_derivative] at hm_ne
    have hle : f.minDegree ≤ ((m + 1 : ℤ) : WithTop ℤ) :=
      Finset.min_le (Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hm_ne))
    rwa [WithTop.coe_add, ← minDegree_eq_minIntDegree hdf] at hle

/-- Iterating `LaurentPolynomial.derivative' K` `k` times lowers minimum degree by at most `k`:
`f.minDegree ≤ ((derivative' K)^[k] f).minDegree + (k : ℤ)`. -/
theorem le_minDegree_iterate_derivative' (k : ℕ) (f : K[T;T⁻¹]) :
    f.minDegree ≤ ((derivative' K : K[T;T⁻¹] → K[T;T⁻¹])^[k] f).minDegree + (k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', derivative'_apply, Nat.cast_succ, add_comm (k : ℤ) 1,
      WithTop.coe_add, ← add_assoc]
    exact ih.trans (add_le_add (le_minDegree_derivative_add_one _) le_rfl)

private theorem sum_fin_val_eq_choose_two_int (n : ℕ) :
    (∑ i : Fin n, (i.1 : ℤ)) = (n.choose 2 : ℤ) := by
  have hnat : (∑ i : Fin n, i.1) = n.choose 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) n, Finset.sum_range_id, Nat.choose_two_right]
  exact_mod_cast hnat

private lemma withBot_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ((∑ i ∈ s, f i : ℤ) : WithBot ℤ) = ∑ i ∈ s, (f i : WithBot ℤ) :=
  map_sum (WithBot.addHom : ℤ →+ WithBot ℤ) f s

private lemma withTop_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ((∑ i ∈ s, f i : ℤ) : WithTop ℤ) = ∑ i ∈ s, (f i : WithTop ℤ) :=
  map_sum (WithTop.addHom : ℤ →+ WithTop ℤ) f s

private lemma withBot_add_lt_add_coe {a b : WithBot ℤ} {c d : ℤ}
    (hac : a < c) (hbd : b ≤ d) : a + b < (c + d : ℤ) := by
  rcases eq_or_ne b ⊥ with rfl | hb
  · simp
  · rw [WithBot.coe_add]; exact WithBot.add_lt_add_of_lt_of_le hb hac hbd

/-- **Laurent Wronskian upper degree bound**: over any field `K` and for any tuple
`f : Fin n → K[T;T⁻¹]`,
`((derivative' K).wronskian f).degree + (n.choose 2 : ℤ) ≤ ∑ j : Fin n, (f j).degree`. -/
theorem degree_wronskian_add_choose_le {n : ℕ} (f : Fin n → K[T;T⁻¹]) :
    ((derivative' K).wronskian f).degree + (n.choose 2 : ℤ) ≤ ∑ j : Fin n, (f j).degree := by
  rw [Derivation.wronskian_def, Matrix.det_apply]
  let W := PaperLib.Derivation.wronskianMatrix (derivative' K) f
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ • ∏ i : Fin n, W (σ i) i).degree +
        ((n.choose 2 : ℤ) : WithBot ℤ) ≤ ∑ j : Fin n, (f j).degree := by
    intro σ
    have hsign :
        (Equiv.Perm.sign σ • ∏ i : Fin n, W (σ i) i).degree ≤
          (∏ i : Fin n, W (σ i) i).degree := by
      rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (C : K →+* K[T;T⁻¹])]
      refine (degree_mul_le _ _).trans ?_
      simpa using add_le_add (degree_C_le ((Equiv.Perm.sign σ : ℤ) : K)) le_rfl
    have hchoose :
        ((n.choose 2 : ℤ) : WithBot ℤ) = ∑ i : Fin n, (((σ i).1 : ℤ) : WithBot ℤ) := by
      rw [← sum_fin_val_eq_choose_two_int n, ← Equiv.sum_comp σ (fun k : Fin n ↦ (k.1 : ℤ)),
        withBot_coe_sum]
    calc
      (Equiv.Perm.sign σ • ∏ i : Fin n, W (σ i) i).degree +
          ((n.choose 2 : ℤ) : WithBot ℤ)
        ≤ (∏ i : Fin n, W (σ i) i).degree +
            ((n.choose 2 : ℤ) : WithBot ℤ) := add_le_add hsign le_rfl
      _ ≤ (∑ i : Fin n, (W (σ i) i).degree) +
            ∑ i : Fin n, (((σ i).1 : ℤ) : WithBot ℤ) :=
          add_le_add (degree_prod_le _ _) hchoose.le
      _ = ∑ i : Fin n, (((derivative' K : K[T;T⁻¹] → K[T;T⁻¹])^[(σ i).1] (f i)).degree +
            (((σ i).1 : ℤ) : WithBot ℤ)) := by
          rw [← Finset.sum_add_distrib]; simp [W, Derivation.wronskianMatrix_apply]
      _ ≤ ∑ i : Fin n, (f i).degree :=
          Finset.sum_le_sum fun i _ ↦ degree_iterate_derivative'_le (σ i).1 (f i)
  obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_sup
    (Finset.univ : Finset (Equiv.Perm (Fin n))) Finset.univ_nonempty
    (fun σ ↦ (Equiv.Perm.sign σ • ∏ i : Fin n, W (σ i) i).degree)
  exact (add_le_add ((degree_sum_le Finset.univ _).trans_eq hσ) le_rfl).trans (hterm σ)

/-- **Laurent Wronskian lower minimum-degree bound**: over any field `K` and for any tuple
`f : Fin n → K[T;T⁻¹]`,
`∑ j : Fin n, (f j).minDegree ≤ ((derivative' K).wronskian f).minDegree + (n.choose 2 : ℤ)`. -/
theorem le_minDegree_wronskian_add_choose {n : ℕ} (f : Fin n → K[T;T⁻¹]) :
    ∑ j : Fin n, (f j).minDegree ≤ ((derivative' K).wronskian f).minDegree + (n.choose 2 : ℤ) := by
  rw [Derivation.wronskian_def, Matrix.det_apply]
  let W := PaperLib.Derivation.wronskianMatrix (derivative' K) f
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      ∑ j : Fin n, (f j).minDegree ≤
        (Equiv.Perm.sign σ • ∏ i : Fin n, W (σ i) i).minDegree +
          ((n.choose 2 : ℤ) : WithTop ℤ) := by
    intro σ
    have hsign :
        (∏ i : Fin n, W (σ i) i).minDegree ≤
          (Equiv.Perm.sign σ • ∏ i : Fin n, W (σ i) i).minDegree := by
      rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (C : K →+* K[T;T⁻¹])]
      refine le_trans ?_ (le_minDegree_mul _ _)
      simpa using add_le_add (zero_le_minDegree_C ((Equiv.Perm.sign σ : ℤ) : K)) le_rfl
    have hchoose :
        ((n.choose 2 : ℤ) : WithTop ℤ) = ∑ i : Fin n, (((σ i).1 : ℤ) : WithTop ℤ) := by
      rw [← sum_fin_val_eq_choose_two_int n, ← Equiv.sum_comp σ (fun k : Fin n ↦ (k.1 : ℤ)),
        withTop_coe_sum]
    calc
      ∑ i : Fin n, (f i).minDegree
        ≤ ∑ i : Fin n, (((derivative' K : K[T;T⁻¹] → K[T;T⁻¹])^[(σ i).1] (f i)).minDegree +
            (((σ i).1 : ℤ) : WithTop ℤ)) :=
          Finset.sum_le_sum fun i _ ↦ le_minDegree_iterate_derivative' (σ i).1 (f i)
      _ = (∑ i : Fin n, (W (σ i) i).minDegree) +
            ∑ i : Fin n, (((σ i).1 : ℤ) : WithTop ℤ) := by
          rw [← Finset.sum_add_distrib]; simp [W, Derivation.wronskianMatrix_apply]
      _ ≤ (∏ i : Fin n, W (σ i) i).minDegree +
            ((n.choose 2 : ℤ) : WithTop ℤ) := add_le_add (le_minDegree_prod _ _) hchoose.ge
      _ ≤ (Equiv.Perm.sign σ • ∏ i : Fin n, W (σ i) i).minDegree +
            ((n.choose 2 : ℤ) : WithTop ℤ) := add_le_add hsign le_rfl
  obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_inf
    (Finset.univ : Finset (Equiv.Perm (Fin n))) Finset.univ_nonempty
    (fun σ ↦ (Equiv.Perm.sign σ • ∏ i : Fin n, W (σ i) i).minDegree)
  exact (hterm σ).trans (add_le_add (hσ.symm.trans_le (le_minDegree_sum Finset.univ _)) le_rfl)

private theorem wronskian_update_add {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) {n : ℕ} (f : Fin n → A) (k : Fin n) (u v : A) :
    D.wronskian (Function.update f k (u + v)) =
      D.wronskian (Function.update f k u) + D.wronskian (Function.update f k v) := by
  open PaperLib.Derivation in
  rw [← D.det_wronskianMatrix, ← D.det_wronskianMatrix, ← D.det_wronskianMatrix,
    ← Matrix.det_transpose (wronskianMatrix D (Function.update f k (u + v))),
    ← Matrix.det_transpose (wronskianMatrix D (Function.update f k u)),
    ← Matrix.det_transpose (wronskianMatrix D (Function.update f k v))]
  have hrow : (PaperLib.Derivation.wronskianMatrix D (Function.update f k (u + v)))ᵀ =
      (PaperLib.Derivation.wronskianMatrix D (Function.update f k u))ᵀ.updateRow k
        ((fun i : Fin n ↦ (D : A → A)^[i.1] u) + (fun i : Fin n ↦ (D : A → A)^[i.1] v)) := by
    ext j i; by_cases hj : j = k <;> simp [hj, Matrix.updateRow_ne]
  have hrowu : (PaperLib.Derivation.wronskianMatrix D (Function.update f k u))ᵀ.updateRow k
      (fun i : Fin n ↦ (D : A → A)^[i.1] u) =
      (PaperLib.Derivation.wronskianMatrix D (Function.update f k u))ᵀ := by
    ext j i; by_cases hj : j = k <;> simp [hj, Matrix.updateRow_ne]
  have hrowv : (PaperLib.Derivation.wronskianMatrix D (Function.update f k u))ᵀ.updateRow k
      (fun i : Fin n ↦ (D : A → A)^[i.1] v) =
      (PaperLib.Derivation.wronskianMatrix D (Function.update f k v))ᵀ := by
    ext j i; by_cases hj : j = k <;> simp [hj, Matrix.updateRow_ne]
  rw [hrow, Matrix.det_updateRow_add, hrowu, hrowv]

private theorem wronskian_diagonal_smul {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) {n : ℕ} (c : Fin n → R) (f : Fin n → A) :
    D.wronskian (fun j ↦ c j • f j) = D.wronskian f * algebraMap R A (∏ i : Fin n, c i) := by
  have hmat : (fun j : Fin n ↦ c j • f j) =
      fun j : Fin n ↦ ∑ i : Fin n, Matrix.diagonal c i j • f i := by
    ext j; simp [Matrix.diagonal_apply]
  rw [hmat, D.wronskian_sum_smul, Matrix.det_diagonal]

private def mixTuple {α : Type*} {n : ℕ} (q base : Fin n → α) (k : ℕ) (j : Fin n) : α :=
  if j.1 < k then q j else base j

private theorem wronskian_mixTuple_succ_sub {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) {n : ℕ} (q base : Fin n → A) {k : ℕ} (hk : k + 1 ≤ n) :
    let kFin : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
    D.wronskian (mixTuple q base (k + 1)) - D.wronskian (mixTuple q base k) =
      D.wronskian (Function.update (mixTuple q base k) kFin (q kFin - base kFin)) := by
  intro kFin
  have hmix_succ :
      mixTuple q base (k + 1) = Function.update (mixTuple q base k) kFin (q kFin) := by
    ext j
    by_cases hj : j = kFin
    · subst hj; simp [mixTuple, kFin]
    · have hj1 : j.1 ≠ k := fun h ↦ hj (Fin.ext h)
      simp [mixTuple, Function.update_of_ne hj, show j.1 < k + 1 ↔ j.1 < k by omega]
  have hmix_k :
      mixTuple q base k = Function.update (mixTuple q base k) kFin (base kFin) := by
    ext j; by_cases hj : j = kFin <;> simp [mixTuple, kFin, hj]
  conv_lhs =>
    rw [hmix_succ, show q kFin = base kFin + (q kFin - base kFin) by ring, wronskian_update_add,
      ← hmix_k, add_sub_cancel_left]

private theorem wronskian_sub_base_degree_lt {n : ℕ} (q base : Fin n → K[T;T⁻¹])
    (d : Fin n → ℤ) (M : ℤ) (hM : M + (n.choose 2 : ℤ) = ∑ i : Fin n, d i)
    (hbase : ∀ j, (base j).degree = (d j : WithBot ℤ))
    (hrem : ∀ j, (q j - base j).degree < (d j : WithBot ℤ)) :
    ((derivative' K).wronskian q - (derivative' K).wronskian base).degree < (M : WithBot ℤ) := by
  let D : Derivation K K[T;T⁻¹] K[T;T⁻¹] := derivative' K
  have hq : ∀ j, (q j).degree ≤ (d j : WithBot ℤ) := fun j ↦
    (show q j = base j + (q j - base j) by ring) ▸
      (degree_add_le _ _).trans (max_le (hbase j).le (hrem j).le)
  have hmix_deg : ∀ k j, (mixTuple q base k j).degree ≤ (d j : WithBot ℤ) := fun k j ↦ by
    dsimp [mixTuple]; split_ifs <;> [exact hq j; exact (hbase j).le]
  -- Step 1: induct along the column-by-column interpolation `mixTuple q base k`.
  have hdiff_lt : ∀ k : ℕ, k ≤ n →
      (D.wronskian (mixTuple q base k) - D.wronskian base).degree < (M : WithBot ℤ) := by
    intro k
    induction k with
    | zero =>
      intro _; have h0 : mixTuple q base 0 = base := by ext j; simp [mixTuple]
      rw [h0, sub_self, degree_zero]; exact WithBot.bot_lt_coe M
    | succ k ih =>
      intro hk
      let kFin : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
      let g : Fin n → K[T;T⁻¹] := Function.update (mixTuple q base k) kFin (q kFin - base kFin)
      have hsum_lt : (∑ j : Fin n, (g j).degree) < ((∑ j : Fin n, d j : ℤ) : WithBot ℤ) := by
        rw [← Finset.add_sum_erase Finset.univ (fun j : Fin n ↦ (g j).degree)
            (Finset.mem_univ kFin),
          ← Finset.add_sum_erase Finset.univ d (Finset.mem_univ kFin)]
        refine withBot_add_lt_add_coe (by simpa [g] using hrem kFin) ?_
        rw [withBot_coe_sum]
        exact Finset.sum_le_sum fun j hj ↦ by
          simpa [g, Function.update_of_ne (Finset.ne_of_mem_erase hj)] using hmix_deg k j
      have hWg_lt : (D.wronskian g).degree < (M : WithBot ℤ) := by
        have hlt : (D.wronskian g).degree + ((n.choose 2 : ℤ) : WithBot ℤ) <
            ((M + (n.choose 2 : ℤ) : ℤ) : WithBot ℤ) :=
          hM ▸ (degree_wronskian_add_choose_le g).trans_lt hsum_lt
        rw [WithBot.coe_add] at hlt; exact lt_of_add_lt_add_right hlt
      rw [show D.wronskian (mixTuple q base (k + 1)) - D.wronskian base =
          (D.wronskian (mixTuple q base (k + 1)) - D.wronskian (mixTuple q base k)) +
            (D.wronskian (mixTuple q base k) - D.wronskian base) by ring,
        wronskian_mixTuple_succ_sub D q base hk]
      exact (degree_add_le _ _).trans_lt (max_lt hWg_lt (ih (Nat.le_of_succ_le hk)))
  exact (show mixTuple q base n = q by ext j; simp [mixTuple, j.isLt]) ▸ hdiff_lt n le_rfl

private theorem lt_wronskian_sub_base_minDegree {n : ℕ} (q base : Fin n → K[T;T⁻¹])
    (e : Fin n → ℤ) (M : ℤ) (hM : M + (n.choose 2 : ℤ) = ∑ i : Fin n, e i)
    (hbase : ∀ j, (base j).minDegree = (e j : WithTop ℤ))
    (hrem : ∀ j, (e j : WithTop ℤ) < (q j - base j).minDegree) :
    (M : WithTop ℤ) < ((derivative' K).wronskian q - (derivative' K).wronskian base).minDegree := by
  let D : Derivation K K[T;T⁻¹] K[T;T⁻¹] := derivative' K
  have hq : ∀ j, (e j : WithTop ℤ) ≤ (q j).minDegree := fun j ↦
    (show q j = base j + (q j - base j) by ring) ▸
      (le_min (hbase j).ge (hrem j).le).trans (le_minDegree_add _ _)
  have hmix_deg : ∀ k j, (e j : WithTop ℤ) ≤ (mixTuple q base k j).minDegree := fun k j ↦ by
    dsimp [mixTuple]; split_ifs <;> [exact hq j; exact (hbase j).ge]
  -- Step 1: induct along the column-by-column interpolation `mixTuple q base k`.
  have hdiff_gt : ∀ k : ℕ, k ≤ n →
      (M : WithTop ℤ) < (D.wronskian (mixTuple q base k) - D.wronskian base).minDegree := by
    intro k
    induction k with
    | zero =>
      intro _; have h0 : mixTuple q base 0 = base := by ext j; simp [mixTuple]
      rw [h0, sub_self, minDegree_zero]; exact WithTop.coe_lt_top M
    | succ k ih =>
      intro hk
      let kFin : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
      let g : Fin n → K[T;T⁻¹] := Function.update (mixTuple q base k) kFin (q kFin - base kFin)
      have hsum_gt : ((∑ j : Fin n, e j : ℤ) : WithTop ℤ) < ∑ j : Fin n, (g j).minDegree := by
        rw [← Finset.add_sum_erase Finset.univ e (Finset.mem_univ kFin),
          ← Finset.add_sum_erase Finset.univ (fun j : Fin n ↦ (g j).minDegree)
            (Finset.mem_univ kFin),
          WithTop.coe_add]
        refine WithTop.add_lt_add_of_lt_of_le WithTop.coe_ne_top (by simpa [g] using hrem kFin) ?_
        rw [withTop_coe_sum]
        exact Finset.sum_le_sum fun j hj ↦ by
          simpa [g, Function.update_of_ne (Finset.ne_of_mem_erase hj)] using hmix_deg k j
      have hWg_gt : (M : WithTop ℤ) < (D.wronskian g).minDegree := by
        have hlt : ((M + (n.choose 2 : ℤ) : ℤ) : WithTop ℤ) <
            (D.wronskian g).minDegree + ((n.choose 2 : ℤ) : WithTop ℤ) :=
          hM ▸ hsum_gt.trans_le (le_minDegree_wronskian_add_choose g)
        rw [WithTop.coe_add] at hlt; exact lt_of_add_lt_add_right hlt
      rw [show D.wronskian (mixTuple q base (k + 1)) - D.wronskian base =
          (D.wronskian (mixTuple q base (k + 1)) - D.wronskian (mixTuple q base k)) +
            (D.wronskian (mixTuple q base k) - D.wronskian base) by ring,
        wronskian_mixTuple_succ_sub D q base hk]
      exact (lt_min hWg_gt (ih (Nat.le_of_succ_le hk))).trans_le (le_minDegree_add _ _)
  exact (show mixTuple q base n = q by ext j; simp [mixTuple, j.isLt]) ▸ hdiff_gt n le_rfl

private theorem wronskian_C_mul_T_eq {n : ℕ} (a : Fin n → K) (e : Fin n → ℤ) :
    (derivative' K).wronskian (fun j : Fin n ↦ C (a j) * T (e j)) =
      C ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((e j : K) - (e i : K))) *
        (∏ i : Fin n, a i)) * T (∑ i : Fin n, e i - (n.choose 2 : ℤ)) := by
  have hsmul : (fun j : Fin n ↦ C (a j) * T (e j)) =
      fun j : Fin n ↦ a j • (T (e j) : K[T;T⁻¹]) := by
    ext j; simp [smul_eq_C_mul]
  rw [hsmul, wronskian_diagonal_smul, wronskian_T e, algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, mul_comm _ (C (∏ i : Fin n, a i)),
    ← mul_assoc, ← map_mul, mul_comm (∏ i : Fin n, a i)]

private theorem vandermonde_intCast_ne_zero [CharZero K] {n : ℕ}
    {e : Fin n → ℤ} (hinj : Function.Injective e) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((e j : K) - (e i : K))) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Finset.prod_ne_zero_iff.mpr fun _ hj ↦
    sub_ne_zero.mpr (Int.cast_injective.ne (hinj.ne (Finset.mem_Ioi.mp hj).ne'))

/-- **Exact degree of the Laurent Wronskian for distinct max-degrees**: over a characteristic-zero
field `K`, if `q : Fin n → K[T;T⁻¹]` satisfies `(q i).degree = (d i : WithBot ℤ)` with
`d : Fin n → ℤ` injective, then
`((derivative' K).wronskian q).degree = ((∑ i, d i - (n.choose 2 : ℤ) : ℤ) : WithBot ℤ)`. -/
theorem degree_wronskian_of_injective [CharZero K] {n : ℕ}
    {q : Fin n → K[T;T⁻¹]} {d : Fin n → ℤ} (hd : ∀ i, (q i).degree = (d i : WithBot ℤ))
    (hinj : Function.Injective d) :
    ((derivative' K).wronskian q).degree =
      ((∑ i, d i - (n.choose 2 : ℤ) : ℤ) : WithBot ℤ) := by
  have hq0 : ∀ i : Fin n, q i ≠ 0 := fun i h0 ↦ by
    have h := hd i; rw [h0, degree_zero] at h; exact WithBot.bot_ne_coe h
  have hmax_eq : ∀ i : Fin n, (q i).maxIntDegree = d i :=
    fun i ↦ WithBot.coe_injective ((degree_eq_maxIntDegree (hq0 i)).symm.trans (hd i))
  have hlead0 : ∀ i : Fin n, (q i).coeff (d i) ≠ 0 :=
    fun i ↦ hmax_eq i ▸ coeff_maxIntDegree_ne_zero (hq0 i)
  -- Step 1: isolate the leading monomials `lead j = C ((q j).coeff (d j)) * T (d j)`.
  let lead : Fin n → K[T;T⁻¹] := fun j ↦ C ((q j).coeff (d j)) * T (d j)
  have hlead_deg : ∀ j : Fin n, (lead j).degree = (d j : WithBot ℤ) :=
    fun j ↦ degree_C_mul_T (d j) ((q j).coeff (d j)) (hlead0 j)
  have hrem_deg : ∀ j : Fin n, (q j - lead j).degree < (d j : WithBot ℤ) := by
    intro j
    have hmax_lead : (lead j).maxIntDegree = d j :=
      maxIntDegree_C_mul_T (d j) ((q j).coeff (d j)) (hlead0 j)
    have hsub := degree_sub_C_mul_lt (hq0 j) (fun h0 ↦ by
      have h := hlead_deg j; rw [h0, degree_zero] at h; exact WithBot.bot_ne_coe h)
      (hmax_eq j ▸ hmax_lead.symm)
    have hlead_c : (lead j).coeff (lead j).maxIntDegree = (q j).coeff (d j) := by
      rw [hmax_lead]; simp [lead]
    have hq_c : (q j).coeff (q j).maxIntDegree = (q j).coeff (d j) := by rw [hmax_eq j]
    rw [hq_c, hlead_c, div_self (hlead0 j), map_one, one_mul] at hsub
    exact hsub.trans_eq (hd j)
  -- Step 2: evaluate the leading Wronskian and bound the remainder via column interpolation.
  let M : ℤ := ∑ i : Fin n, d i - (n.choose 2 : ℤ)
  have hdiff_q := wronskian_sub_base_degree_lt q lead d M (sub_add_cancel _ _) hlead_deg hrem_deg
  have hlead_eq : (derivative' K).wronskian lead =
      C ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((d j : K) - (d i : K))) *
        (∏ i : Fin n, (q i).coeff (d i))) * T M :=
    wronskian_C_mul_T_eq (fun i ↦ (q i).coeff (d i)) d
  have hc0 : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((d j : K) - (d i : K))) *
      (∏ i : Fin n, (q i).coeff (d i)) ≠ 0 :=
    mul_ne_zero (vandermonde_intCast_ne_zero hinj)
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hlead0 i)
  have hlead_W_deg : ((derivative' K).wronskian lead).degree = (M : WithBot ℤ) :=
    hlead_eq ▸ degree_C_mul_T M _ hc0
  rw [show (derivative' K).wronskian q = (derivative' K).wronskian lead +
      ((derivative' K).wronskian q - (derivative' K).wronskian lead) by ring,
    degree_add_eq_left_of_lt (hlead_W_deg ▸ hdiff_q), hlead_W_deg]

/-- **Exact minimum degree of the Laurent Wronskian for distinct min-degrees**: over a
characteristic-zero field `K`, if `q : Fin n → K[T;T⁻¹]` satisfies
`(q i).minDegree = (e i : WithTop ℤ)` with `e : Fin n → ℤ` injective, then
`((derivative' K).wronskian q).minDegree = ((∑ i, e i - (n.choose 2 : ℤ) : ℤ) : WithTop ℤ)`. -/
theorem minDegree_wronskian_of_injective [CharZero K] {n : ℕ}
    {q : Fin n → K[T;T⁻¹]} {e : Fin n → ℤ} (he : ∀ i, (q i).minDegree = (e i : WithTop ℤ))
    (hinj : Function.Injective e) :
    ((derivative' K).wronskian q).minDegree =
      ((∑ i, e i - (n.choose 2 : ℤ) : ℤ) : WithTop ℤ) := by
  have hq0 : ∀ i : Fin n, q i ≠ 0 := fun i h0 ↦ by
    have h := he i; rw [h0, minDegree_zero] at h; exact WithTop.top_ne_coe h
  have hmin_eq : ∀ i : Fin n, (q i).minIntDegree = e i :=
    fun i ↦ WithTop.coe_injective ((minDegree_eq_minIntDegree (hq0 i)).symm.trans (he i))
  have htrail0 : ∀ i : Fin n, (q i).coeff (e i) ≠ 0 :=
    fun i ↦ hmin_eq i ▸ coeff_minIntDegree_ne_zero (hq0 i)
  -- Step 1: isolate the trailing monomials `trail j = C ((q j).coeff (e j)) * T (e j)`.
  let trail : Fin n → K[T;T⁻¹] := fun j ↦ C ((q j).coeff (e j)) * T (e j)
  have htrail_deg : ∀ j : Fin n, (trail j).minDegree = (e j : WithTop ℤ) :=
    fun j ↦ minDegree_C_mul_T (e j) ((q j).coeff (e j)) (htrail0 j)
  have hrem_deg : ∀ j : Fin n, (e j : WithTop ℤ) < (q j - trail j).minDegree := by
    intro j
    have hmin_trail : (trail j).minIntDegree = e j :=
      minIntDegree_C_mul_T (e j) ((q j).coeff (e j)) (htrail0 j)
    have hsub := lt_minDegree_sub_C_mul (hq0 j) (fun h0 ↦ by
      have h := htrail_deg j; rw [h0, minDegree_zero] at h; exact WithTop.top_ne_coe h)
      (hmin_eq j ▸ hmin_trail.symm)
    have htrail_c : (trail j).coeff (trail j).minIntDegree = (q j).coeff (e j) := by
      rw [hmin_trail]; simp [trail]
    have hq_c : (q j).coeff (q j).minIntDegree = (q j).coeff (e j) := by rw [hmin_eq j]
    rw [hq_c, htrail_c, div_self (htrail0 j), map_one, one_mul] at hsub
    exact (he j).symm.trans_lt hsub
  -- Step 2: evaluate the trailing Wronskian and bound the remainder via column interpolation.
  let M : ℤ := ∑ i : Fin n, e i - (n.choose 2 : ℤ)
  have hdiff_q := lt_wronskian_sub_base_minDegree q trail e M (sub_add_cancel _ _)
    htrail_deg hrem_deg
  have htrail_eq : (derivative' K).wronskian trail =
      C ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((e j : K) - (e i : K))) *
        (∏ i : Fin n, (q i).coeff (e i))) * T M :=
    wronskian_C_mul_T_eq (fun i ↦ (q i).coeff (e i)) e
  have hc0 : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((e j : K) - (e i : K))) *
      (∏ i : Fin n, (q i).coeff (e i)) ≠ 0 :=
    mul_ne_zero (vandermonde_intCast_ne_zero hinj)
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ htrail0 i)
  have htrail_W_deg : ((derivative' K).wronskian trail).minDegree = (M : WithTop ℤ) :=
    htrail_eq ▸ minDegree_C_mul_T M _ hc0
  rw [show (derivative' K).wronskian q = (derivative' K).wronskian trail +
      ((derivative' K).wronskian q - (derivative' K).wronskian trail) by ring,
    minDegree_add_eq_left_of_lt (htrail_W_deg ▸ hdiff_q), htrail_W_deg]

end WronskianBounds

/-! ### Distinct max-degree, distinct min-degree, and coupled column reductions -/

section Reductions

variable {K : Type*} [Field K]

private theorem transvection_step {n : ℕ} (f : Fin n → K[T;T⁻¹]) (hf : LinearIndependent K f)
    {i j : Fin n} (hij : i ≠ j) (c : K) :
    let f' : Fin n → K[T;T⁻¹] := Function.update f j (f j - C c * f i)
    LinearIndependent K f' ∧
    (derivative' K).wronskian f' = (derivative' K).wronskian f ∧
    Submodule.span K (Set.range f') = Submodule.span K (Set.range f) := by
  intro f'
  have hj_up : f' j = f j - C c * f i := Function.update_self j _ f
  have hne_up : ∀ k : Fin n, k ≠ j → f' k = f k := fun k hk ↦ Function.update_of_ne hk _ f
  have hi_up : f' i = f i := hne_up i hij
  have hf' : LinearIndependent K f' := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have hsum : (∑ k : Fin n, (a k - if k = i then a j * c else 0) • f k) = 0 := by
      simp_rw [sub_smul]
      rw [Finset.sum_sub_distrib, ← ha]
      simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [← Finset.add_sum_erase Finset.univ (fun k ↦ a k • f k) (Finset.mem_univ j),
        ← Finset.add_sum_erase Finset.univ (fun k ↦ a k • f' k) (Finset.mem_univ j)]
      have herase : (∑ k ∈ Finset.univ.erase j, a k • f' k) =
          ∑ k ∈ Finset.univ.erase j, a k • f k :=
        Finset.sum_congr rfl fun k hk ↦ by rw [hne_up k (Finset.ne_of_mem_erase hk)]
      rw [herase, hj_up, smul_sub, ← smul_eq_C_mul, smul_smul]
      abel
    have ha' := Fintype.linearIndependent_iff.mp hf _ hsum
    have haj : a j = 0 := by simpa [hij.symm] using ha' j
    intro k; simpa [haj] using ha' k
  have hw_eq : (derivative' K).wronskian f' = (derivative' K).wronskian f := by
    classical
    have htrans : f' = fun k : Fin n ↦ ∑ r : Fin n, (Matrix.transvection i j (-c)) r k • f r := by
      funext k
      by_cases hk : k = j
      · subst hk
        rw [← Finset.add_sum_erase Finset.univ
            (fun r : Fin n ↦ (Matrix.transvection i k (-c)) r k • f r) (Finset.mem_univ k),
          ← Finset.add_sum_erase (Finset.univ.erase k)
            (fun r : Fin n ↦ (Matrix.transvection i k (-c)) r k • f r)
            (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)]
        have hrest : (∑ r ∈ (Finset.univ.erase k).erase i,
            (Matrix.transvection i k (-c)) r k • f r) = 0 := by
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          have hri : r ≠ i := Finset.ne_of_mem_erase hr
          have hrk : r ≠ k := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
          simp [Matrix.transvection, hrk, hri.symm]
        have hkk : (Matrix.transvection i k (-c)) k k = 1 := by
          simp [Matrix.transvection, hij]
        have hik : (Matrix.transvection i k (-c)) i k = -c := by
          simp [Matrix.transvection, hij]
        rw [hkk, hik, hrest, one_smul, neg_smul, add_zero, ← sub_eq_add_neg, smul_eq_C_mul, hj_up]
      · rw [hne_up k hk]
        have hkk : (Matrix.transvection i j (-c)) k k = 1 := by
          simp [Matrix.transvection, Ne.symm hk]
        rw [← one_smul K (f k), ← hkk]
        refine (Finset.sum_eq_single
          (f := fun r : Fin n ↦ (Matrix.transvection i j (-c)) r k • f r)
          k (fun r _ hrk ↦ ?_) (fun h ↦ absurd (Finset.mem_univ k) h)).symm
        · have hjk : ¬ (i = r ∧ j = k) := fun h ↦ hk h.2.symm
          simp [Matrix.transvection, hrk, hjk]
    rw [htrans, Derivation.wronskian_sum_smul, Matrix.det_transvection_of_ne i j hij (-c),
      map_one, mul_one]
  have hspan_eq : Submodule.span K (Set.range f') = Submodule.span K (Set.range f) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨k, rfl⟩
      by_cases hk : k = j
      · subst hk; rw [hj_up, ← smul_eq_C_mul]
        exact Submodule.sub_mem (p := Submodule.span K (Set.range f))
          (Submodule.subset_span ⟨k, rfl⟩)
          (Submodule.smul_mem _ c (Submodule.subset_span ⟨i, rfl⟩))
      · rw [hne_up k hk]; exact Submodule.subset_span ⟨k, rfl⟩
    · rintro _ ⟨k, rfl⟩
      by_cases hk : k = j
      · subst hk
        rw [show f k = f' k + c • f' i by rw [hj_up, hi_up, smul_eq_C_mul, sub_add_cancel]]
        exact Submodule.add_mem (p := Submodule.span K (Set.range f'))
          (Submodule.subset_span ⟨k, rfl⟩)
          (Submodule.smul_mem _ c (Submodule.subset_span ⟨i, rfl⟩))
      · rw [← hne_up k hk]; exact Submodule.subset_span ⟨k, rfl⟩
  exact ⟨hf', hw_eq, hspan_eq⟩

private theorem exists_distinct_degree_wronskian_eq_aux {n : ℕ}
    {p : Fin n → K[T;T⁻¹]} (hp : LinearIndependent K p) :
    ∃ q : Fin n → K[T;T⁻¹],
      LinearIndependent K q ∧
      Finset.univ.sup (fun i ↦ (q i).degree) = Finset.univ.sup (fun i ↦ (p i).degree) ∧
      (∀ i, q i ≠ 0) ∧
      Function.Injective (fun i ↦ (q i).maxIntDegree) ∧
      (derivative' K).wronskian q = (derivative' K).wronskian p ∧
      Submodule.span K (Set.range q) = Submodule.span K (Set.range p) := by
  let m₀ : ℤ := WithTop.untopD 0 (Finset.univ.inf fun i : Fin n ↦ (p i).minDegree)
  have hm₀_init : ∀ i : Fin n, m₀ ≤ (p i).minIntDegree := by
    intro i
    have hinf_le : (Finset.univ.inf fun k : Fin n ↦ (p k).minDegree) ≤ (p i).minDegree :=
      Finset.inf_le (Finset.mem_univ i)
    rw [minDegree_eq_minIntDegree (hp.ne_zero i)] at hinf_le
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (hinf_le.trans_lt (WithTop.coe_lt_top _)).ne
    have hm₀_eq : m₀ = m := by dsimp only [m₀]; rw [← hm]; rfl
    rw [← hm, WithTop.coe_le_coe] at hinf_le; exact hm₀_eq ▸ hinf_le
  suffices h :
      ∀ N : ℕ, ∀ f : Fin n → K[T;T⁻¹],
        LinearIndependent K f →
        (∀ i, m₀ ≤ (f i).minIntDegree) →
        ∑ i : Fin n, ((f i).maxIntDegree - m₀).toNat = N →
        ∃ q : Fin n → K[T;T⁻¹],
          LinearIndependent K q ∧
          Finset.univ.sup (fun i ↦ (q i).degree) = Finset.univ.sup (fun i ↦ (f i).degree) ∧
          (∀ i, q i ≠ 0) ∧
          Function.Injective (fun i ↦ (q i).maxIntDegree) ∧
          (derivative' K).wronskian q = (derivative' K).wronskian f ∧
          Submodule.span K (Set.range q) = Submodule.span K (Set.range f) from
    h (∑ i : Fin n, ((p i).maxIntDegree - m₀).toNat) p hp hm₀_init rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro f hf hm₀ hN
    by_cases hinj : Function.Injective (fun i ↦ (f i).maxIntDegree)
    · exact ⟨f, hf, rfl, fun i ↦ hf.ne_zero i, hinj, rfl, rfl⟩
    · simp only [Function.Injective, not_forall] at hinj
      obtain ⟨i, j, hdeg, hij⟩ := hinj
      have hfi0 : f i ≠ 0 := hf.ne_zero i
      have hfj0 : f j ≠ 0 := hf.ne_zero j
      let c : K := (f j).coeff (f j).maxIntDegree / (f i).coeff (f i).maxIntDegree
      let f' : Fin n → K[T;T⁻¹] := Function.update f j (f j - C c * f i)
      obtain ⟨hf', hw_eq, hspan_eq⟩ := transvection_step f hf hij c
      have hfj'_eq : f' j = f j - C c * f i := Function.update_self j _ f
      have hfj'_ne : f' j ≠ 0 := hf'.ne_zero j
      have hfj'_deg : (f' j).degree < (f j).degree :=
        hfj'_eq ▸ degree_sub_C_mul_lt hfj0 hfi0 hdeg.symm
      have hfj'_max : (f' j).maxIntDegree < (f j).maxIntDegree := by
        rw [degree_eq_maxIntDegree hfj'_ne, degree_eq_maxIntDegree hfj0,
          WithBot.coe_lt_coe] at hfj'_deg
        exact hfj'_deg
      have hm₀' : ∀ k : Fin n, m₀ ≤ (f' k).minIntDegree := by
        intro k; by_cases hk : k = j
        · subst hk
          have hmin_ge : (m₀ : WithTop ℤ) ≤ (f' k).minDegree := by
            rw [hfj'_eq]
            refine le_trans (le_min
              ((minDegree_eq_minIntDegree hfj0).symm ▸ WithTop.coe_le_coe.mpr (hm₀ k)) ?_)
              (le_minDegree_sub (f k) (C c * f i))
            simpa using (add_le_add (zero_le_minDegree_C c)
              ((minDegree_eq_minIntDegree hfi0).symm ▸ WithTop.coe_le_coe.mpr (hm₀ i))).trans
              (le_minDegree_mul _ _)
          rwa [minDegree_eq_minIntDegree hfj'_ne, WithTop.coe_le_coe] at hmin_ge
        · simpa [f', Function.update_of_ne hk] using hm₀ k
      have hsum_lt : ∑ k : Fin n, ((f' k).maxIntDegree - m₀).toNat < N := by
        rw [← hN,
          ← Finset.add_sum_erase Finset.univ
            (fun k ↦ ((f' k).maxIntDegree - m₀).toNat) (Finset.mem_univ j),
          ← Finset.add_sum_erase Finset.univ
            (fun k ↦ ((f k).maxIntDegree - m₀).toNat) (Finset.mem_univ j)]
        have herase : (∑ k ∈ Finset.univ.erase j, ((f' k).maxIntDegree - m₀).toNat) =
            ∑ k ∈ Finset.univ.erase j, ((f k).maxIntDegree - m₀).toNat :=
          Finset.sum_congr rfl fun k hk ↦ by
            simp [f', Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        have hm₀_j' : m₀ ≤ (f' j).maxIntDegree :=
          (hm₀' j).trans (minIntDegree_le_maxIntDegree (f' j))
        omega
      have hsup_eq :
          Finset.univ.sup (fun k ↦ (f' k).degree) = Finset.univ.sup (fun k ↦ (f k).degree) := by
        refine le_antisymm (Finset.sup_le fun k _ ↦ ?_) (Finset.sup_le fun k _ ↦ ?_)
        · by_cases hk : k = j
          · subst hk
            exact hfj'_deg.le.trans (Finset.le_sup (f := fun m ↦ (f m).degree) (Finset.mem_univ k))
          · simpa [f', Function.update_of_ne hk] using
              Finset.le_sup (f := fun m ↦ (f m).degree) (Finset.mem_univ k)
        · by_cases hk : k = j
          · subst hk; rw [show f k = f' k + C c * f' i by simp [f', hij]]
            refine (degree_add_le _ _).trans
              (max_le (Finset.le_sup (f := fun m ↦ (f' m).degree) (Finset.mem_univ k)) ?_)
            refine (degree_mul_le (C c) (f' i)).trans ?_
            have hle_i : (f' i).degree ≤ Finset.univ.sup (fun m ↦ (f' m).degree) :=
              Finset.le_sup (f := fun m ↦ (f' m).degree) (Finset.mem_univ i)
            simpa using add_le_add (degree_C_le c) hle_i
          · rw [show f k = f' k from (Function.update_of_ne hk (f j - C c * f i) f).symm]
            exact Finset.le_sup (f := fun m ↦ (f' m).degree) (Finset.mem_univ k)
      obtain ⟨q, hq_li, hq_sup, hq_ne, hq_inj, hq_w, hq_span⟩ := ih _ hsum_lt f' hf' hm₀' rfl
      exact ⟨q, hq_li, hq_sup.trans hsup_eq, hq_ne, hq_inj,
        hq_w.trans hw_eq, hq_span.trans hspan_eq⟩

/-- **Distinct max-degree reduction**: over any field `K`, any `K`-linearly independent tuple
`p : Fin n → K[T;T⁻¹]` can be transformed by column transvections into a tuple
`q : Fin n → K[T;T⁻¹]` of nonzero Laurent polynomials with pairwise distinct `maxIntDegree`s,
preserving the supremum degree, the Wronskian under `LaurentPolynomial.derivative'`, and the
`K`-linear span. -/
theorem exists_distinct_degree_wronskian_eq {n : ℕ}
    {p : Fin n → K[T;T⁻¹]} (hp : LinearIndependent K p) :
    ∃ q : Fin n → K[T;T⁻¹],
      Finset.univ.sup (fun i ↦ (q i).degree) = Finset.univ.sup (fun i ↦ (p i).degree) ∧
      (∀ i, q i ≠ 0) ∧
      Function.Injective (fun i ↦ (q i).maxIntDegree) ∧
      (derivative' K).wronskian q = (derivative' K).wronskian p ∧
      Submodule.span K (Set.range q) = Submodule.span K (Set.range p) := by
  obtain ⟨q, _, hsup, hne, hinj, hw, hspan⟩ := exists_distinct_degree_wronskian_eq_aux hp
  exact ⟨q, hsup, hne, hinj, hw, hspan⟩

/-- **Distinct min-degree reduction with max-degree bound**: over any field `K`, any `K`-linearly
independent tuple `q : Fin n → K[T;T⁻¹]` can be transformed by column transvections into a tuple
`qtilde : Fin n → K[T;T⁻¹]` of nonzero Laurent polynomials with pairwise distinct `minIntDegree`s
and `(qtilde i).maxIntDegree ≤ (q i).maxIntDegree` for every `i`, preserving the infimum
`minDegree`, the Wronskian under `LaurentPolynomial.derivative'`, and the `K`-linear span. -/
theorem exists_distinct_minDegree_wronskian_eq_le_max {n : ℕ}
    {q : Fin n → K[T;T⁻¹]} (hq : LinearIndependent K q) :
    ∃ qtilde : Fin n → K[T;T⁻¹],
      Finset.univ.inf (fun i ↦ (qtilde i).minDegree) = Finset.univ.inf (fun i ↦ (q i).minDegree) ∧
      (∀ i, qtilde i ≠ 0) ∧
      Function.Injective (fun i ↦ (qtilde i).minIntDegree) ∧
      (∀ i, (qtilde i).maxIntDegree ≤ (q i).maxIntDegree) ∧
      (derivative' K).wronskian qtilde = (derivative' K).wronskian q ∧
      Submodule.span K (Set.range qtilde) = Submodule.span K (Set.range q) := by
  -- Step 1: establish a global upper bound `M₀` on initial `maxIntDegree`s.
  let M₀ : ℤ := WithBot.unbotD 0 (Finset.univ.sup fun i : Fin n ↦ (q i).degree)
  have hM₀_init : ∀ i : Fin n, (q i).maxIntDegree ≤ M₀ := by
    intro i
    have hle_sup : (q i).degree ≤ Finset.univ.sup fun k : Fin n ↦ (q k).degree :=
      Finset.le_sup (f := fun k ↦ (q k).degree) (Finset.mem_univ i)
    rw [degree_eq_maxIntDegree (hq.ne_zero i)] at hle_sup
    obtain ⟨M, hM⟩ := WithBot.ne_bot_iff_exists.mp ((WithBot.bot_lt_coe _).trans_le hle_sup).ne'
    have hM₀_eq : M₀ = M := by dsimp only [M₀]; rw [← hM]; rfl
    rw [← hM, WithBot.coe_le_coe] at hle_sup; exact hM₀_eq ▸ hle_sup
  suffices h :
      ∀ N : ℕ, ∀ f : Fin n → K[T;T⁻¹],
        LinearIndependent K f →
        (∀ i, (f i).maxIntDegree ≤ M₀) →
        ∑ i : Fin n, (M₀ - (f i).minIntDegree).toNat = N →
        ∃ qtilde : Fin n → K[T;T⁻¹],
          Finset.univ.inf (fun i ↦ (qtilde i).minDegree) =
            Finset.univ.inf (fun i ↦ (f i).minDegree) ∧
          (∀ i, qtilde i ≠ 0) ∧
          Function.Injective (fun i ↦ (qtilde i).minIntDegree) ∧
          (∀ i, (qtilde i).maxIntDegree ≤ (f i).maxIntDegree) ∧
          (derivative' K).wronskian qtilde = (derivative' K).wronskian f ∧
          Submodule.span K (Set.range qtilde) = Submodule.span K (Set.range f) from
    h (∑ i : Fin n, (M₀ - (q i).minIntDegree).toNat) q hq hM₀_init rfl
  -- Step 2: oriented transvection step raising `minIntDegree` without increasing `maxIntDegree`.
  have hstep_oriented :
      ∀ {f : Fin n → K[T;T⁻¹]}, LinearIndependent K f →
        (∀ k, (f k).maxIntDegree ≤ M₀) →
        ∀ {a b : Fin n}, a ≠ b →
          (f a).minIntDegree = (f b).minIntDegree →
          (f a).maxIntDegree ≤ (f b).maxIntDegree →
          let c : K := (f b).coeff (f b).minIntDegree / (f a).coeff (f a).minIntDegree
          let f' : Fin n → K[T;T⁻¹] := Function.update f b (f b - C c * f a)
          LinearIndependent K f' ∧
          (∀ k, (f' k).maxIntDegree ≤ M₀) ∧
          (∀ k, (f' k).maxIntDegree ≤ (f k).maxIntDegree) ∧
          ∑ k : Fin n, (M₀ - (f' k).minIntDegree).toNat <
            ∑ k : Fin n, (M₀ - (f k).minIntDegree).toNat ∧
          Finset.univ.inf (fun k ↦ (f' k).minDegree) =
            Finset.univ.inf (fun k ↦ (f k).minDegree) ∧
          (derivative' K).wronskian f' = (derivative' K).wronskian f ∧
          Submodule.span K (Set.range f') = Submodule.span K (Set.range f) := by
    intro f hf hM₀ a b hab hmin hmax_le c f'
    have hfa0 : f a ≠ 0 := hf.ne_zero a
    have hfb0 : f b ≠ 0 := hf.ne_zero b
    obtain ⟨hf', hw_eq, hspan_eq⟩ := transvection_step f hf hab c
    have hfb'_eq : f' b = f b - C c * f a := Function.update_self b _ f
    have hfb'_ne : f' b ≠ 0 := hf'.ne_zero b
    have hfb'_min_deg : (f b).minDegree < (f' b).minDegree :=
      hfb'_eq ▸ lt_minDegree_sub_C_mul hfb0 hfa0 hmin.symm
    have hfb'_min : (f b).minIntDegree < (f' b).minIntDegree := by
      rw [minDegree_eq_minIntDegree hfb0, minDegree_eq_minIntDegree hfb'_ne,
        WithTop.coe_lt_coe] at hfb'_min_deg
      exact hfb'_min_deg
    have hmax_step : ∀ k : Fin n, (f' k).maxIntDegree ≤ (f k).maxIntDegree := by
      intro k; by_cases hk : k = b
      · subst hk
        have hdeg_le : (f' k).degree ≤ ((f k).maxIntDegree : WithBot ℤ) := by
          rw [hfb'_eq]
          refine (degree_sub_le (f k) (C c * f a)).trans
            (max_le (degree_eq_maxIntDegree hfb0).le ?_)
          refine (degree_mul_le (C c) (f a)).trans ?_
          rw [degree_eq_maxIntDegree hfa0]
          simpa using add_le_add (degree_C_le c) (WithBot.coe_le_coe.mpr hmax_le)
        rwa [degree_eq_maxIntDegree hfb'_ne, WithBot.coe_le_coe] at hdeg_le
      · simp [f', Function.update_of_ne hk]
    have hM₀' : ∀ k : Fin n, (f' k).maxIntDegree ≤ M₀ := fun k ↦ (hmax_step k).trans (hM₀ k)
    have hsum_lt :
        ∑ k : Fin n, (M₀ - (f' k).minIntDegree).toNat <
          ∑ k : Fin n, (M₀ - (f k).minIntDegree).toNat := by
      rw [← Finset.add_sum_erase Finset.univ
          (fun k ↦ (M₀ - (f' k).minIntDegree).toNat) (Finset.mem_univ b),
        ← Finset.add_sum_erase Finset.univ
          (fun k ↦ (M₀ - (f k).minIntDegree).toNat) (Finset.mem_univ b)]
      have herase : (∑ k ∈ Finset.univ.erase b, (M₀ - (f' k).minIntDegree).toNat) =
          ∑ k ∈ Finset.univ.erase b, (M₀ - (f k).minIntDegree).toNat :=
        Finset.sum_congr rfl fun k hk ↦ by
          simp [f', Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      have hmin_M₀' : (f' b).minIntDegree ≤ M₀ :=
        (minIntDegree_le_maxIntDegree (f' b)).trans (hM₀' b)
      omega
    have hinf_eq :
        Finset.univ.inf (fun k ↦ (f' k).minDegree) =
          Finset.univ.inf (fun k ↦ (f k).minDegree) := by
      refine le_antisymm (Finset.le_inf fun k _ ↦ ?_) (Finset.le_inf fun k _ ↦ ?_)
      · by_cases hk : k = b
        · subst hk; rw [show f k = f' k + C c * f' a by simp [f', hab]]
          refine le_trans (le_min (Finset.inf_le (f := fun m ↦ (f' m).minDegree)
            (Finset.mem_univ k)) ?_) (le_minDegree_add (f' k) (C c * f' a))
          have hle_a : Finset.univ.inf (fun m ↦ (f' m).minDegree) ≤ (f' a).minDegree :=
            Finset.inf_le (Finset.mem_univ a)
          simpa using (add_le_add (zero_le_minDegree_C c) hle_a).trans
            (le_minDegree_mul (C c) (f' a))
        · rw [show f k = f' k from (Function.update_of_ne hk (f b - C c * f a) f).symm]
          exact Finset.inf_le (Finset.mem_univ k)
      · by_cases hk : k = b
        · subst hk
          exact (Finset.inf_le (f := fun m ↦ (f m).minDegree) (Finset.mem_univ k)).trans
            hfb'_min_deg.le
        · simpa [f', Function.update_of_ne hk] using Finset.inf_le (Finset.mem_univ k)
    exact ⟨hf', hM₀', hmax_step, hsum_lt, hinf_eq, hw_eq, hspan_eq⟩
  -- Step 3: strong induction on the total slack `∑ i, (M₀ - (f i).minIntDegree).toNat`.
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro f hf hM₀ hN
    by_cases hinj : Function.Injective (fun i ↦ (f i).minIntDegree)
    · exact ⟨f, rfl, fun i ↦ hf.ne_zero i, hinj, fun _ ↦ le_rfl, rfl, rfl⟩
    · simp only [Function.Injective, not_forall] at hinj
      obtain ⟨i, j, hmin, hij⟩ := hinj
      wlog hij_max : (f i).maxIntDegree ≤ (f j).maxIntDegree generalizing i j
      · exact this j i hmin.symm (Ne.symm hij) (le_of_not_ge hij_max)
      obtain ⟨hf', hM₀', hmax_step, hsum_lt, hinf_eq, hw_eq, hspan_eq⟩ :=
        hstep_oriented hf hM₀ hij hmin hij_max
      obtain ⟨qtilde, hqt_inf, hqt_ne, hqt_inj, hqt_max, hqt_w, hqt_span⟩ :=
        ih _ (hN ▸ hsum_lt) _ hf' hM₀' rfl
      exact ⟨qtilde, hqt_inf.trans hinf_eq, hqt_ne, hqt_inj,
        fun k ↦ (hqt_max k).trans (hmax_step k), hqt_w.trans hw_eq, hqt_span.trans hspan_eq⟩

/-- **Distinct min-degree reduction**: over any field `K`, any `K`-linearly independent tuple
`p : Fin n → K[T;T⁻¹]` can be transformed by column transvections into a tuple
`q : Fin n → K[T;T⁻¹]` of nonzero Laurent polynomials with pairwise distinct `minIntDegree`s,
preserving the infimum `minDegree`, the Wronskian under `LaurentPolynomial.derivative'`, and the
`K`-linear span. -/
theorem exists_distinct_minDegree_wronskian_eq {n : ℕ}
    {p : Fin n → K[T;T⁻¹]} (hp : LinearIndependent K p) :
    ∃ q : Fin n → K[T;T⁻¹],
      Finset.univ.inf (fun i ↦ (q i).minDegree) = Finset.univ.inf (fun i ↦ (p i).minDegree) ∧
      (∀ i, q i ≠ 0) ∧
      Function.Injective (fun i ↦ (q i).minIntDegree) ∧
      (derivative' K).wronskian q = (derivative' K).wronskian p ∧
      Submodule.span K (Set.range q) = Submodule.span K (Set.range p) := by
  obtain ⟨q, hinf, hne, hinj, _, hw, hspan⟩ := exists_distinct_minDegree_wronskian_eq_le_max hp
  exact ⟨q, hinf, hne, hinj, hw, hspan⟩

/-- **Coupled max-degree and min-degree reduction**: over any field `K`, any `K`-linearly
independent tuple `p : Fin n → K[T;T⁻¹]` yields a distinct max-degree tuple `q` and a coupled
distinct min-degree tuple `qtilde` with
`(qtilde i).minIntDegree ≤ (qtilde i).maxIntDegree ≤ (q i).maxIntDegree` for every `i`, both
preserving the Wronskian under `LaurentPolynomial.derivative'` and the `K`-linear span of `p`. -/
theorem exists_coupled_degree_minDegree_wronskian_eq {n : ℕ}
    {p : Fin n → K[T;T⁻¹]} (hp : LinearIndependent K p) :
    ∃ q qtilde : Fin n → K[T;T⁻¹],
      (∀ i, q i ≠ 0) ∧
      (∀ i, qtilde i ≠ 0) ∧
      Function.Injective (fun i ↦ (q i).maxIntDegree) ∧
      Function.Injective (fun i ↦ (qtilde i).minIntDegree) ∧
      (∀ i, (qtilde i).minIntDegree ≤ (qtilde i).maxIntDegree) ∧
      (∀ i, (qtilde i).maxIntDegree ≤ (q i).maxIntDegree) ∧
      (derivative' K).wronskian q = (derivative' K).wronskian p ∧
      (derivative' K).wronskian qtilde = (derivative' K).wronskian p ∧
      Submodule.span K (Set.range q) = Submodule.span K (Set.range p) ∧
      Submodule.span K (Set.range qtilde) = Submodule.span K (Set.range p) := by
  obtain ⟨q, hq_li, _, hq_ne, hq_inj, hq_w, hq_span⟩ :=
    exists_distinct_degree_wronskian_eq_aux hp
  obtain ⟨qtilde, _, hqt_ne, hqt_inj, hqt_max, hqt_w, hqt_span⟩ :=
    exists_distinct_minDegree_wronskian_eq_le_max hq_li
  exact ⟨q, qtilde, hq_ne, hqt_ne, hq_inj, hqt_inj,
    fun i ↦ minIntDegree_le_maxIntDegree (qtilde i), hqt_max,
    hq_w, hqt_w.trans hq_w, hq_span, hqt_span.trans hq_span⟩

end Reductions

/-! ### Monomial basis and characterization of nonzero constant Laurent Wronskians -/

section ConstantWronskian

variable {K : Type*} [Field K] [CharZero K]

/-- **Monomial basis theorem for nonzero constant Laurent Wronskians**: over a field `K` of
characteristic zero, if `p : Fin n → K[T;T⁻¹]` is `K`-linearly independent and
`(derivative' K).wronskian p = C c` for some `c ≠ 0`, then there exists an injective exponent
tuple `d : Fin n → ℤ` with `∑ i, d i = (n.choose 2 : ℤ)` such that
`Submodule.span K (Set.range fun i : Fin n ↦ (T (d i) : K[T;T⁻¹])) =`
`Submodule.span K (Set.range p)`. -/
theorem exists_monomial_basis_of_wronskian_eq_C {n : ℕ}
    {p : Fin n → K[T;T⁻¹]} (hp : LinearIndependent K p) {c : K} (hc : c ≠ 0)
    (hw : (derivative' K).wronskian p = C c) :
    ∃ d : Fin n → ℤ,
      Function.Injective d ∧
      ∑ i, d i = (n.choose 2 : ℤ) ∧
      Submodule.span K (Set.range fun i : Fin n ↦ (T (d i) : K[T;T⁻¹])) =
        Submodule.span K (Set.range p) := by
  -- Step 1: apply the coupled reduction and compare the degree and minDegree sums.
  obtain ⟨q, qtilde, hq_ne, hqt_ne, hq_inj, hqt_inj, hqt_le, hqt_max,
    hq_w, hqt_w, _, hqt_span⟩ := exists_coupled_degree_minDegree_wronskian_eq hp
  let d : Fin n → ℤ := fun i ↦ (q i).maxIntDegree
  let e : Fin n → ℤ := fun i ↦ (qtilde i).minIntDegree
  have hdeg_q := degree_wronskian_of_injective (fun i ↦ degree_eq_maxIntDegree (hq_ne i)) hq_inj
  rw [hq_w, hw, degree_C hc] at hdeg_q
  have hsum_d : ∑ i : Fin n, d i = (n.choose 2 : ℤ) :=
    sub_eq_zero.mp (by exact_mod_cast hdeg_q.symm)
  have hmin_qt :=
    minDegree_wronskian_of_injective (fun i ↦ minDegree_eq_minIntDegree (hqt_ne i)) hqt_inj
  rw [hqt_w, hw, minDegree_C hc] at hmin_qt
  have hsum_e : ∑ i : Fin n, e i = (n.choose 2 : ℤ) :=
    sub_eq_zero.mp (by exact_mod_cast hmin_qt.symm)
  have hsum_eq : ∑ i : Fin n, e i = ∑ i : Fin n, d i := hsum_e.trans hsum_d.symm
  -- Step 2: squeeze `e i ≤ (qtilde i).maxIntDegree ≤ d i` to force monomials `qtilde i`.
  have hed_eq : ∀ i : Fin n, e i = d i := fun i ↦
    (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ (hqt_le j).trans (hqt_max j))).mp
      hsum_eq i (Finset.mem_univ i)
  have hqt_max_eq : ∀ i : Fin n, (qtilde i).maxIntDegree = d i :=
    fun i ↦ le_antisymm (hqt_max i) ((hed_eq i).symm.trans_le (hqt_le i))
  let α : Fin n → K := fun i ↦ (qtilde i).coeff (d i)
  have hqt_mono : ∀ i : Fin n, qtilde i = C (α i) * T (d i) :=
    fun i ↦ eq_C_mul_T_of_minIntDegree_eq_maxIntDegree (hed_eq i) (hqt_max_eq i)
  have hcoeff_ne : ∀ i : Fin n, α i ≠ 0 := by
    intro i; change (qtilde i).coeff (d i) ≠ 0
    rw [← hed_eq i]; exact coeff_minIntDegree_ne_zero (hqt_ne i)
  -- Step 3: conclude equality of spans.
  refine ⟨d, hq_inj, hsum_d, ?_⟩
  rw [← hqt_span]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨i, rfl⟩
    have hT_eq : (T (d i) : K[T;T⁻¹]) = (α i)⁻¹ • qtilde i := by
      rw [hqt_mono i, smul_eq_C_mul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hcoeff_ne i),
        map_one, one_mul]
    dsimp only; rw [hT_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    have hqt_eq : qtilde i = α i • (T (d i) : K[T;T⁻¹]) := by rw [hqt_mono i, smul_eq_C_mul]
    rw [hqt_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **Characterization of nonzero constant Laurent Wronskians**: over a field `K` of characteristic
zero, a `K`-linearly independent tuple `p : Fin n → K[T;T⁻¹]` satisfies
`(derivative' K).wronskian p = C c` for some `c ≠ 0` if and only if there exist an invertible
matrix `A : Matrix (Fin n) (Fin n) K` (`IsUnit A.det`) and an injective exponent tuple
`r : Fin n → ℤ` with `∑ i, r i = (n.choose 2 : ℤ)` such that
`p i = ∑ j : Fin n, C (A i j) * T (r j)` for all `i : Fin n`. -/
theorem exists_C_ne_zero_wronskian_iff {n : ℕ}
    {p : Fin n → K[T;T⁻¹]} (hp : LinearIndependent K p) :
    (∃ c : K, c ≠ 0 ∧ (derivative' K).wronskian p = C c) ↔
      ∃ (A : Matrix (Fin n) (Fin n) K) (r : Fin n → ℤ),
        IsUnit A.det ∧
        Function.Injective r ∧
        ∑ i, r i = (n.choose 2 : ℤ) ∧
        ∀ i : Fin n, p i = ∑ j : Fin n, C (A i j) * T (r j) := by
  have hwronsk_mat : ∀ (A : Matrix (Fin n) (Fin n) K) (r : Fin n → ℤ),
      ∑ i, r i = (n.choose 2 : ℤ) →
      (∀ i : Fin n, p i = ∑ j : Fin n, C (A i j) * T (r j)) →
      (derivative' K).wronskian p =
        C ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((r j : K) - (r i : K))) * A.det) := by
    intro A r hr_sum hpA
    have hp_smul : p = fun i : Fin n ↦ ∑ j : Fin n, Aᵀ j i • (T (r j) : K[T;T⁻¹]) := by
      funext i; rw [hpA i]
      exact Finset.sum_congr rfl fun j _ ↦ by
        change C (A i j) * T (r j) = (A i j : K) • (T (r j) : K[T;T⁻¹]); rw [smul_eq_C_mul]
    rw [hp_smul,
      Derivation.wronskian_sum_smul (derivative' K) (fun j : Fin n ↦ (T (r j) : K[T;T⁻¹])) Aᵀ,
      wronskian_T r, hr_sum, sub_self, T_zero, mul_one, Matrix.det_transpose, algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, ← map_mul (C : K →+* K[T;T⁻¹])]
  constructor
  · -- Step 1: extract the monomial basis and coefficient matrix `A`.
    rintro ⟨c, hc, hw⟩
    obtain ⟨r, hr_inj, hr_sum, hspan⟩ := exists_monomial_basis_of_wronskian_eq_C hp hc hw
    let A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j : Fin n ↦ (p i).coeff (r j)
    have hpA : ∀ i : Fin n, p i = ∑ j : Fin n, C (A i j) * T (r j) := by
      intro i
      have hmem : p i ∈ Submodule.span K (Set.range fun j : Fin n ↦ (T (r j) : K[T;T⁻¹])) :=
        hspan ▸ Submodule.subset_span ⟨i, rfl⟩
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hmem
      have ha_eq : ∀ j : Fin n, a j = A i j := by
        intro j
        have hcoeff := congrArg (fun f : K[T;T⁻¹] ↦ f.coeff (r j)) ha
        have hsum : (∑ k : Fin n, a k • (T (r k) : K[T;T⁻¹])).coeff (r j) = a j := by
          rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
          refine (Finset.sum_eq_single j (fun k _ hkj ↦ ?_)
            (fun hj_mem ↦ absurd (Finset.mem_univ j) hj_mem)).trans ?_
          · rw [smul_eq_C_mul, coeff_C_mul, T_apply, ite_eq_right (hr_inj.ne hkj), mul_zero]
          · rw [smul_eq_C_mul, coeff_C_mul, T_apply, ite_eq_left rfl, mul_one]
        exact hsum.symm.trans hcoeff
      rw [← ha]; exact Finset.sum_congr rfl fun j _ ↦ by rw [ha_eq j, smul_eq_C_mul]
    -- Step 2: deduce invertibility of `A` from `c ≠ 0`.
    refine ⟨A, r, ?_, hr_inj, hr_sum, hpA⟩
    have hC_eq : C c = C ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((r j : K) - (r i : K))) * A.det) :=
      hw.symm.trans (hwronsk_mat A r hr_sum hpA)
    have hc_eq : c = (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((r j : K) - (r i : K))) * A.det := by
      have h0 := congrArg (fun f : K[T;T⁻¹] ↦ f.coeff 0) hC_eq
      rwa [C_apply, C_apply] at h0
    have hdet0 : A.det ≠ 0 := fun h0 ↦ hc (by rw [h0, mul_zero] at hc_eq; exact hc_eq)
    exact isUnit_iff_ne_zero.mpr hdet0
  · rintro ⟨A, r, hA, hr_inj, hr_sum, hpA⟩
    exact ⟨(∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((r j : K) - (r i : K))) * A.det,
      mul_ne_zero (vandermonde_intCast_ne_zero hr_inj) hA.ne_zero, hwronsk_mat A r hr_sum hpA⟩

end ConstantWronskian

/-! ### Domain-authentic non-vacuity and characteristic-`2` sharpness witnesses -/

/-- Non-vacuity witness over `ℚ`: the linearly independent Laurent triple
`![T 6, T (-1), T (-2)]` has nonzero constant Wronskian `C (-56)`, has exponents summing to
`6 + (-1) + (-2) = 3 = 3.choose 2`, and does not lie in the image of `Polynomial.toLaurent`. -/
theorem wronskian_rat_laurent_constant_witness :
    let p : Fin 3 → ℚ[T;T⁻¹] := ![T 6, T (-1), T (-2)]
    (derivative' ℚ).wronskian p = C (-56) ∧
    LinearIndependent ℚ p ∧
    ¬ ∃ q : Fin 3 → Polynomial ℚ, ∀ i : Fin 3, Polynomial.toLaurent (q i) = p i := by
  intro p
  have hp_eq : p = fun j : Fin 3 ↦ (T (![6, -1, -2] j) : ℚ[T;T⁻¹]) := by
    ext j; fin_cases j <;> rfl
  have hw : (derivative' ℚ).wronskian p = C (-56) := by
    rw [hp_eq, wronskian_T]
    have hprod : (∏ i : Fin 3, ∏ j ∈ Finset.Ioi i,
        (((![6, -1, -2] j : ℤ) : ℚ) - ((![6, -1, -2] i : ℤ) : ℚ))) = -56 := by
      have hz : (∏ i : Fin 3, ∏ j ∈ Finset.Ioi i,
          ((![6, -1, -2] j : ℤ) - (![6, -1, -2] i : ℤ))) = -56 := by decide
      simpa using congrArg (Int.cast : ℤ → ℚ) hz
    have hexp : (∑ j : Fin 3, (![6, -1, -2] j : ℤ)) - ((3 : ℕ).choose 2 : ℤ) = 0 := by
      simp [Fin.sum_univ_three]
    rw [hprod, hexp, T_zero, mul_one]
  refine ⟨hw, hp_eq ▸ linearIndependent_T_of_injective (by decide), ?_⟩
  rintro ⟨q, hq⟩
  have h1 := congrArg (fun f : ℚ[T;T⁻¹] ↦ f.coeff (-1)) (hq 1)
  have hneg : (Polynomial.toLaurent (q 1)).coeff (-1) = 0 := by
    rw [Polynomial.toLaurent_apply]
    exact Finsupp.mapDomain_of_notMem_range _ (-1) (by rintro ⟨n, hn⟩; omega)
  rw [hneg] at h1
  simp [p] at h1

/-- Non-constant Laurent Wronskian witness over `ℚ`: the linearly independent triple
`![T 2, T 0, T (-2)]` has Wronskian `C (-16) * T (-3)`, with `degree = -3` and `minDegree = -3`,
and admits no `c : ℚ` with `(derivative' ℚ).wronskian q = C c`. -/
theorem wronskian_rat_laurent_nonconstant_witness :
    let q : Fin 3 → ℚ[T;T⁻¹] := ![T 2, T 0, T (-2)]
    (derivative' ℚ).wronskian q = C (-16) * T (-3) ∧
    ((derivative' ℚ).wronskian q).degree = (-3 : ℤ) ∧
    ((derivative' ℚ).wronskian q).minDegree = (-3 : ℤ) ∧
    LinearIndependent ℚ q ∧
    ¬ ∃ c : ℚ, (derivative' ℚ).wronskian q = C c := by
  intro q
  have hq_eq : q = fun j : Fin 3 ↦ (T (![2, 0, -2] j) : ℚ[T;T⁻¹]) := by
    ext j; fin_cases j <;> rfl
  have hw : (derivative' ℚ).wronskian q = C (-16) * T (-3) := by
    rw [hq_eq, wronskian_T]
    have hprod : (∏ i : Fin 3, ∏ j ∈ Finset.Ioi i,
        (((![2, 0, -2] j : ℤ) : ℚ) - ((![2, 0, -2] i : ℤ) : ℚ))) = -16 := by
      have hz : (∏ i : Fin 3, ∏ j ∈ Finset.Ioi i,
          ((![2, 0, -2] j : ℤ) - (![2, 0, -2] i : ℤ))) = -16 := by decide
      simpa using congrArg (Int.cast : ℤ → ℚ) hz
    have hexp : (∑ j : Fin 3, (![2, 0, -2] j : ℤ)) - ((3 : ℕ).choose 2 : ℤ) = -3 := by
      simp [Fin.sum_univ_three]
    rw [hprod, hexp]
  have hdeg : ((derivative' ℚ).wronskian q).degree = (-3 : ℤ) :=
    hw ▸ degree_C_mul_T (-3) (-16 : ℚ) (by norm_num)
  have hmin : ((derivative' ℚ).wronskian q).minDegree = (-3 : ℤ) :=
    hw ▸ minDegree_C_mul_T (-3) (-16 : ℚ) (by norm_num)
  refine ⟨hw, hdeg, hmin, hq_eq ▸ linearIndependent_T_of_injective (by decide), ?_⟩
  rintro ⟨c, hc⟩
  rw [hc] at hdeg
  by_cases hc0 : c = 0
  · subst hc0; rw [map_zero, degree_zero] at hdeg; exact absurd hdeg (by decide)
  · rw [degree_C hc0] at hdeg; have h0 : (0 : ℤ) = -3 := WithBot.coe_injective hdeg; omega

private theorem intCast_two_eq_zero_zmod2 : ((2 : ℤ) : (ZMod 2)[T;T⁻¹]) = 0 := by
  have hz : ((2 : ℤ) : ZMod 2) = 0 := rfl
  rw [← map_intCast (C : ZMod 2 →+* (ZMod 2)[T;T⁻¹]), hz, map_zero]

/-- Positive-characteristic sharpness witness for the distinct-degree and distinct-min-degree
Laurent Wronskian formulas: over `ZMod 2`, the pair `![T 2, T 0]` has distinct exponents
`![2, 0]`, yet its Wronskian vanishes. -/
theorem exists_char_two_laurent_injective_wronskian_eq_zero :
    ∃ (q : Fin 2 → (ZMod 2)[T;T⁻¹]) (d : Fin 2 → ℤ),
      (∀ i, (q i).degree = (d i : WithBot ℤ)) ∧
      (∀ i, (q i).minDegree = (d i : WithTop ℤ)) ∧
      Function.Injective d ∧
      (derivative' (ZMod 2)).wronskian q = 0 := by
  refine ⟨![T 2, T 0], ![2, 0], ?_, ?_, by decide, ?_⟩
  · intro i; fin_cases i <;> simp [degree_one]
  · intro i; fin_cases i <;> simp
  · rw [Derivation.wronskian_pair]
    simp only [derivative'_apply, T_zero, derivative_one, mul_zero, derivative_T]
    rw [intCast_two_eq_zero_zmod2, zero_mul, mul_zero, sub_self]

/-- Positive-characteristic sharpness witness for the constant-Wronskian characterization: over
`ZMod 2`, `![T 2 + T 1, 1]` is `ZMod 2`-linearly independent with nonzero constant Wronskian `C 1`,
yet admits no exponent tuple `r : Fin 2 → ℤ` with `∑ i, r i = (2.choose 2 : ℤ)` spanning
`Submodule.span (ZMod 2) (Set.range p)`. -/
theorem exists_char_two_laurent_constant_wronskian_not_span :
    ∃ p : Fin 2 → (ZMod 2)[T;T⁻¹],
      LinearIndependent (ZMod 2) p ∧
      (derivative' (ZMod 2)).wronskian p = C 1 ∧
      ¬ ∃ r : Fin 2 → ℤ,
        ∑ i, r i = ((2 : ℕ).choose 2 : ℤ) ∧
        Submodule.span (ZMod 2) (Set.range fun i : Fin 2 ↦ (T (r i) : (ZMod 2)[T;T⁻¹])) =
          Submodule.span (ZMod 2) (Set.range p) := by
  let p : Fin 2 → (ZMod 2)[T;T⁻¹] := ![T 2 + T 1, (1 : (ZMod 2)[T;T⁻¹])]
  refine ⟨p, ?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h2 := congrArg (fun f : (ZMod 2)[T;T⁻¹] ↦ f.coeff 2) hc
    have h0 := congrArg (fun f : (ZMod 2)[T;T⁻¹] ↦ f.coeff 0) hc
    simp only [p, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, smul_eq_C_mul,
      coeff_C_mul, T_apply, coeff_one, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
      Pi.zero_apply] at h2 h0
    fin_cases i
    · simpa using h2
    · simpa using h0
  · rw [Derivation.wronskian_pair, derivative'_apply, derivative'_apply, derivative_one, mul_zero,
      zero_sub, map_add, derivative_T, derivative_T]
    have h1 : ((1 : ℤ) : (ZMod 2)[T;T⁻¹]) = 1 := by
      have ho : ((1 : ℤ) : ZMod 2) = 1 := rfl
      rw [← map_intCast (C : ZMod 2 →+* (ZMod 2)[T;T⁻¹]), ho, map_one]
    have hm1 : (-1 : (ZMod 2)[T;T⁻¹]) = C 1 := by
      rw [← map_one (C : ZMod 2 →+* (ZMod 2)[T;T⁻¹]),
        ← map_neg (C : ZMod 2 →+* (ZMod 2)[T;T⁻¹])]
      rfl
    rw [intCast_two_eq_zero_zmod2, h1, zero_mul, zero_add, one_mul,
      show (1 : ℤ) - 1 = 0 by omega, T_zero, one_mul, hm1]
  · rintro ⟨r, hr_sum, hspan⟩
    have h1_mem : (1 : (ZMod 2)[T;T⁻¹]) ∈
        Submodule.span (ZMod 2) (Set.range fun i : Fin 2 ↦ (T (r i) : (ZMod 2)[T;T⁻¹])) :=
      hspan ▸ Submodule.subset_span ⟨1, rfl⟩
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp h1_mem
    have ha0 := congrArg (fun f : (ZMod 2)[T;T⁻¹] ↦ f.coeff 0) ha
    simp only [Fin.sum_univ_two, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, smul_eq_C_mul,
      coeff_C_mul, T_apply, coeff_one, ↓reduceIte] at ha0
    have hr0_or : r 0 = 0 ∨ r 1 = 0 := by
      by_contra! hne
      rcases hne with ⟨hr0, hr1⟩
      rw [ite_eq_right hr0, ite_eq_right hr1, mul_zero, mul_zero, add_zero] at ha0
      exact zero_ne_one ha0
    have hr_ne_two : r 0 ≠ 2 ∧ r 1 ≠ 2 := by
      simp only [Fin.sum_univ_two] at hr_sum
      change r 0 + r 1 = 1 at hr_sum
      rcases hr0_or with hr0 | hr1 <;> omega
    have hp0_mem : p 0 ∈
        Submodule.span (ZMod 2) (Set.range fun i : Fin 2 ↦ (T (r i) : (ZMod 2)[T;T⁻¹])) :=
      hspan ▸ Submodule.subset_span ⟨0, rfl⟩
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hp0_mem
    have hb2 := congrArg (fun f : (ZMod 2)[T;T⁻¹] ↦ f.coeff 2) hb
    simp only [p, Matrix.cons_val_zero, Fin.sum_univ_two, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, smul_eq_C_mul, coeff_C_mul, T_apply,
      ite_eq_right hr_ne_two.1, ite_eq_right hr_ne_two.2, mul_zero, add_zero] at hb2
    norm_num at hb2

end LaurentPolynomial
