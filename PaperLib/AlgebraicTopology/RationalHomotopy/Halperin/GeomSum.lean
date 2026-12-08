module

public import PaperLib.AlgebraicTopology.RationalHomotopy.PoincareSeries
public import TauCeti.RingTheory.GradedAlgebra.HilbertSeries

/-!
# Geometric-Sum Polynomials and $(1 - X)$-Cancellation

This module defines the geometric-sum polynomial $\Phi^{(m)}(X) = \sum_{s = 0}^{m - 1} X^s$ in
`Polynomial ℤ` and proves the Artinian $(1 - X)$-cancellation and relation-count balance theorem
($r = p$) for polynomial equations of the form
`P₀ * ∏ i, (1 - X ^ d i) = ∏ j, (1 - X ^ e j)` with `P₀.eval 1 ≠ 0`.
-/

@[expose] public section

namespace Polynomial

/-! ### Geometric-sum polynomials and $(1 - X)$-cancellation in $\mathbb{Z}[X]$ -/

section GeomSumPoly

/-- The geometric-sum polynomial $\Phi^{(m)}(X) = \sum_{s = 0}^{m - 1} X^s \in \mathbb{Z}[X]$
satisfying $(1 - X)\,\Phi^{(m)}(X) = 1 - X^m$. -/
noncomputable def geomSumPoly (m : ℕ) : Polynomial ℤ :=
  ∑ s ∈ Finset.range m, Polynomial.X ^ s

/-- Definitional expansion of `Polynomial.geomSumPoly`. -/
theorem geomSumPoly_def (m : ℕ) :
    geomSumPoly m = ∑ s ∈ Finset.range m, Polynomial.X ^ s := rfl

/-- The `0`-th geometric-sum polynomial is `0`. -/
@[simp, grind =] theorem geomSumPoly_zero : geomSumPoly 0 = 0 := by simp [geomSumPoly]

/-- The `1`-st geometric-sum polynomial is `1`. -/
@[simp, grind =] theorem geomSumPoly_one : geomSumPoly 1 = 1 := by simp [geomSumPoly]

/-- Step recurrence `geomSumPoly (m + 1) = geomSumPoly m + X ^ m`. -/
theorem geomSumPoly_succ (m : ℕ) :
    geomSumPoly (m + 1) = geomSumPoly m + Polynomial.X ^ m :=
  Finset.sum_range_succ (fun s ↦ (Polynomial.X : Polynomial ℤ) ^ s) m

/-- Multiplying `geomSumPoly m` on the left by `1 - X` gives `1 - X ^ m`. -/
theorem one_sub_X_mul_geomSumPoly (m : ℕ) :
    (1 - Polynomial.X) * geomSumPoly m = 1 - Polynomial.X ^ m :=
  mul_neg_geom_sum Polynomial.X m

/-- Multiplying `geomSumPoly m` on the right by `1 - X` gives `1 - X ^ m`. -/
theorem geomSumPoly_mul_one_sub_X (m : ℕ) :
    geomSumPoly m * (1 - Polynomial.X) = 1 - Polynomial.X ^ m := by
  rw [mul_comm, one_sub_X_mul_geomSumPoly]

/-- Evaluating `geomSumPoly m` at `1` yields `(m : ℤ)`. -/
@[simp, grind =] theorem eval_one_geomSumPoly (m : ℕ) : (geomSumPoly m).eval 1 = (m : ℤ) := by
  rw [geomSumPoly_def, eval_geom_sum]; simp

/-- The degree-`n` coefficient of `geomSumPoly m` is `1` when `n < m` and `0` otherwise. -/
@[simp, grind =] theorem coeff_geomSumPoly (m n : ℕ) :
    (geomSumPoly m).coeff n = if n < m then 1 else 0 := by
  rw [geomSumPoly_def, finsetSum_coeff]; simp_rw [coeff_X_pow]
  by_cases hnm : n < m
  · rw [Finset.sum_eq_single n]
    · simp [hnm]
    · intro s _ hsn; exact ite_eq_right_iff.mpr fun hns ↦ absurd hns.symm hsn
    · intro hn; exact absurd (Finset.mem_range.mpr hnm) hn
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnm]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [Finset.mem_range] at hs; exact ite_eq_right_iff.mpr fun hns ↦ by omega

private theorem one_sub_X_ne_zero_int : (1 - Polynomial.X : Polynomial ℤ) ≠ 0 := by
  intro h; have h0 := congrArg (Polynomial.eval 0) h; simp at h0

private theorem eval_one_list_prod_geomSumPoly (ds : List ℕ) :
    ((ds.map geomSumPoly).prod).eval 1 = (ds.map fun d : ℕ ↦ (d : ℤ)).prod := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.map_cons, List.prod_cons, eval_mul, eval_one_geomSumPoly, ih,
      List.map_cons, List.prod_cons]

private theorem list_prod_natCast_ne_zero {ds : List ℕ} (hds : ∀ d ∈ ds, d ≠ 0) :
    (ds.map fun d : ℕ ↦ (d : ℤ)).prod ≠ 0 := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.map_cons, List.prod_cons]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (hds d List.mem_cons_self))
      (ih fun x hx ↦ hds x (List.mem_cons_of_mem d hx))

/-- Factoring `(1 - X) ^ ds.length` out of a list product `∏_{d ∈ ds} (1 - X ^ d)`. -/
theorem list_prod_one_sub_X_pow_eq_pow_mul (ds : List ℕ) :
    (ds.map fun d ↦ (1 - Polynomial.X ^ d : Polynomial ℤ)).prod =
      (1 - Polynomial.X) ^ ds.length * (ds.map geomSumPoly).prod := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, List.map_cons, List.prod_cons,
      ← one_sub_X_mul_geomSumPoly, ih]; ring

/-- Factoring `(1 - X) ^ s.card` out of a finite-set product `∏_{i ∈ s} (1 - X ^ d i)`. -/
theorem prod_one_sub_X_pow_eq_pow_mul {ι : Type*} (s : Finset ι) (d : ι → ℕ) :
    (∏ i ∈ s, (1 - Polynomial.X ^ d i : Polynomial ℤ)) =
      (1 - Polynomial.X) ^ s.card * ∏ i ∈ s, geomSumPoly (d i) := by
  simp_rw [← one_sub_X_mul_geomSumPoly]; rw [Finset.prod_mul_distrib, Finset.prod_const]

/-- **Artinian $(1 - X)$-cancellation and relation balance (list form).** If `P₀ ∈ ℤ[X]` satisfies
`P₀.eval 1 ≠ 0`, `ds` and `es` are lists of positive exponents, and
`P₀ * ∏_{d ∈ ds} (1 - X ^ d) = ∏_{e ∈ es} (1 - X ^ e)`, then `es.length = ds.length`,
`P₀ * ∏_{d ∈ ds} geomSumPoly d = ∏_{e ∈ es} geomSumPoly e`, and
`P₀.eval 1 * ∏_{d ∈ ds} d = ∏_{e ∈ es} e`. -/
theorem length_eq_of_mul_prod_one_sub_X_pow_eq {P₀ : Polynomial ℤ} (hP₀ : P₀.eval 1 ≠ 0)
    {ds es : List ℕ} (hds : ∀ d ∈ ds, d ≠ 0) (hes : ∀ e ∈ es, e ≠ 0)
    (h : P₀ * (ds.map fun d ↦ (1 - Polynomial.X ^ d : Polynomial ℤ)).prod =
      (es.map fun e ↦ (1 - Polynomial.X ^ e : Polynomial ℤ)).prod) :
    es.length = ds.length ∧
      P₀ * (ds.map geomSumPoly).prod = (es.map geomSumPoly).prod ∧
      P₀.eval 1 * (ds.map fun d : ℕ ↦ (d : ℤ)).prod =
        (es.map fun e : ℕ ↦ (e : ℤ)).prod := by
  have hfac : (1 - Polynomial.X) ^ ds.length * (P₀ * (ds.map geomSumPoly).prod) =
      (1 - Polynomial.X) ^ es.length * (es.map geomSumPoly).prod := by
    calc (1 - Polynomial.X) ^ ds.length * (P₀ * (ds.map geomSumPoly).prod)
      _ = P₀ * ((1 - Polynomial.X) ^ ds.length * (ds.map geomSumPoly).prod) := by ring
      _ = P₀ * (ds.map fun d ↦ (1 - Polynomial.X ^ d : Polynomial ℤ)).prod := by
          rw [← list_prod_one_sub_X_pow_eq_pow_mul]
      _ = (es.map fun e ↦ (1 - Polynomial.X ^ e : Polynomial ℤ)).prod := h
      _ = (1 - Polynomial.X) ^ es.length * (es.map geomSumPoly).prod :=
          list_prod_one_sub_X_pow_eq_pow_mul es
  have hd_ne := list_prod_natCast_ne_zero hds
  have he_ne := list_prod_natCast_ne_zero hes
  have hlen : es.length = ds.length := by
    rcases lt_trichotomy es.length ds.length with hlt | heq | hgt
    · have hpow : (1 - Polynomial.X : Polynomial ℤ) ^ ds.length =
          (1 - Polynomial.X) ^ es.length * (1 - Polynomial.X) ^ (ds.length - es.length) := by
        rw [← pow_add, Nat.add_sub_of_le hlt.le]
      rw [hpow, mul_assoc] at hfac
      have hcan := mul_left_cancel₀ (pow_ne_zero es.length one_sub_X_ne_zero_int) hfac
      have hev := congrArg (Polynomial.eval 1) hcan
      have hzero : ((1 - Polynomial.X : Polynomial ℤ) ^ (ds.length - es.length)).eval 1 = 0 := by
        rw [eval_pow, eval_sub, eval_one, eval_X, sub_self, zero_pow (by omega)]
      rw [eval_mul, hzero, zero_mul, eval_one_list_prod_geomSumPoly] at hev
      exact absurd hev.symm he_ne
    · exact heq
    · have hpow : (1 - Polynomial.X : Polynomial ℤ) ^ es.length =
          (1 - Polynomial.X) ^ ds.length * (1 - Polynomial.X) ^ (es.length - ds.length) := by
        rw [← pow_add, Nat.add_sub_of_le hgt.le]
      rw [hpow, mul_assoc] at hfac
      have hcan := mul_left_cancel₀ (pow_ne_zero ds.length one_sub_X_ne_zero_int) hfac
      have hev := congrArg (Polynomial.eval 1) hcan
      have hzero : ((1 - Polynomial.X : Polynomial ℤ) ^ (es.length - ds.length)).eval 1 = 0 := by
        rw [eval_pow, eval_sub, eval_one, eval_X, sub_self, zero_pow (by omega)]
      rw [eval_mul, eval_mul, hzero, zero_mul, eval_one_list_prod_geomSumPoly] at hev
      exact absurd hev (mul_ne_zero hP₀ hd_ne)
  rw [hlen] at hfac
  have hcan := mul_left_cancel₀ (pow_ne_zero ds.length one_sub_X_ne_zero_int) hfac
  have hev := congrArg (Polynomial.eval 1) hcan
  rw [eval_mul, eval_one_list_prod_geomSumPoly, eval_one_list_prod_geomSumPoly] at hev
  exact ⟨hlen, hcan, hev⟩

/-- **Artinian $(1 - X)$-cancellation and relation balance (`Fin`-indexed form).** Given
`P₀ : Polynomial ℤ` with `P₀.eval 1 ≠ 0` and positive exponent families `d : Fin p → ℕ` and
`e : Fin r → ℕ` satisfying `P₀ * ∏ i, (1 - X ^ d i) = ∏ j, (1 - X ^ e j)`, we have `r = p`,
`P₀ * ∏ i, geomSumPoly (d i) = ∏ j, geomSumPoly (e j)`, and
`P₀.eval 1 * ∏ i, (d i : ℤ) = ∏ j, (e j : ℤ)`. -/
theorem card_eq_of_mul_prod_one_sub_X_pow_eq {P₀ : Polynomial ℤ} (hP₀ : P₀.eval 1 ≠ 0)
    {p r : ℕ} {d : Fin p → ℕ} {e : Fin r → ℕ}
    (hd : ∀ i, d i ≠ 0) (he : ∀ j, e j ≠ 0)
    (h : P₀ * ∏ i : Fin p, (1 - Polynomial.X ^ d i) =
      ∏ j : Fin r, (1 - Polynomial.X ^ e j)) :
    r = p ∧
      P₀ * ∏ i : Fin p, geomSumPoly (d i) = ∏ j : Fin r, geomSumPoly (e j) ∧
      P₀.eval 1 * ∏ i : Fin p, (d i : ℤ) = ∏ j : Fin r, (e j : ℤ) := by
  let ds := List.ofFn d
  let es := List.ofFn e
  have hds : ∀ x ∈ ds, x ≠ 0 := fun x hx ↦ by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx; exact hd i
  have hes : ∀ y ∈ es, y ≠ 0 := fun y hy ↦ by obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy; exact he j
  have hlist : P₀ * (ds.map fun x ↦ (1 - Polynomial.X ^ x : Polynomial ℤ)).prod =
      (es.map fun y ↦ (1 - Polynomial.X ^ y : Polynomial ℤ)).prod := by
    simpa [ds, es, List.map_ofFn, Fin.prod_ofFn] using h
  obtain ⟨hlen, hgeom, hprod⟩ := length_eq_of_mul_prod_one_sub_X_pow_eq hP₀ hds hes hlist
  refine ⟨by simpa [ds, es] using hlen, ?_, ?_⟩
  · simpa [ds, es, List.map_ofFn, Fin.prod_ofFn] using hgeom
  · simpa [ds, es, List.map_ofFn, Fin.prod_ofFn] using hprod

end GeomSumPoly

end Polynomial

namespace TauCeti

/-- Any integer polynomial `P₀` with non-negative coefficients and `P₀.coeff 0 = 1` satisfies
`1 ≤ P₀.eval 1`. -/
theorem one_le_eval_one_of_coeff_nonneg {P₀ : Polynomial ℤ}
    (hnonneg : ∀ n, 0 ≤ P₀.coeff n) (h0 : P₀.coeff 0 = 1) : 1 ≤ P₀.eval 1 := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ', h0]
  simp only [one_pow, mul_one, pow_zero]
  have hsum : 0 ≤ ∑ k ∈ Finset.range P₀.natDegree, P₀.coeff (k + 1) :=
    Finset.sum_nonneg fun k _ ↦ hnonneg (k + 1)
  omega

end TauCeti
