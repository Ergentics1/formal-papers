module

public import PaperLib.NumericalAnalysis.Approximation.BSplineInsertion
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Closed-Interval Continuity, $C^1$ Smoothness, and Endpoint Derivatives of NURBS

Extends `PaperLib.NumericalAnalysis.Approximation.{BSplineCalculus,BSplineInsertion}` to closed
intervals `[a, b]` with global $C^1$ regularity, Piegl–Tiller endpoint derivative formulas, and
piecewise $C^1$ gluing:

1. **Left-continuous closed-interval B-splines (`BSpline.clampedZBasis`)**: extends `BSpline.zBasis`
   at the right clamped endpoint `b = t N` by its Kronecker-delta left limit, preserving `[0, 1]`
   bounds, compact support, partition of unity on `Set.Icc a b`, and linear independence.
2. **Knot-multiplicity continuity & $C^1$ smoothness (`BSpline`)**: proves continuity of
   `BSpline.zBasis t p i` at every point of local knot multiplicity at most `p` (`1 ≤ p`), one-sided
   MVT derivative extension at knots and at `b`, global `ContDiffOn ℝ 1` smoothness on `Set.Icc a b`
   whenever `2 ≤ p` and interior knot multiplicities are at most `p - 1`, and a $C^1$
   interval-gluing principle `BSpline.contDiffOn_Icc_union_of_derivWithin_eq`.
3. **Closed-interval clamped NURBS & Piegl–Tiller endpoint derivatives (`NURBS`)**: defines
   `NURBS.clampedWeightDenomClosed`, `NURBS.clampedBasisClosed`, and their derivatives, proves
   `ContDiffOn ℝ 1` on `Set.Icc a b`, establishes exact Piegl–Tiller first-derivative formulas at
   both endpoints `a` and `b` for scalar and vector-valued NURBS curves, and proves linear
   independence on `Set.Icc a b`.

## Main declarations

* `BSpline.clampedZBasis`, `BSpline.clampedZBasisDeriv`, `BSpline.sum_clampedZBasis_eq_one`,
  `BSpline.hasDerivWithinAt_Icc_clampedZBasis`, `BSpline.contDiffOn_clampedZBasis`,
  `BSpline.contDiffOn_Icc_union_of_derivWithin_eq`,
  `BSpline.linearIndependent_clampedZBasis_on_Icc`
* `NURBS.clampedWeightDenomClosed`, `NURBS.clampedBasisClosed`,
  `NURBS.clampedWeightDenomClosedDeriv`, `NURBS.clampedBasisClosedDeriv`,
  `NURBS.sum_clampedBasisClosed_eq_one`, `NURBS.hasDerivWithinAt_Icc_clampedBasisClosed`,
  `NURBS.contDiffOn_clampedBasisClosed`,
  `NURBS.clampedBasisClosed_linearComb_hasDerivWithinAt_left`,
  `NURBS.clampedBasisClosed_linearComb_hasDerivWithinAt_right`,
  `NURBS.linearIndependent_clampedBasisClosed_on_Icc`
-/

public section

namespace BSpline

/-! ### 1. Left-Continuous Closed-Interval Clamped B-Splines -/

/-- Left-continuous closed-interval extension of `BSpline.zBasis` at the right clamped endpoint
`t N`: equals the Kronecker-delta left limit `if i = N - p then 1 else 0` when `x = t N` and
`t 0 < t N`, and coincides with `BSpline.zBasis t p i x` otherwise. -/
@[expose] noncomputable def clampedZBasis (t : ℤ → ℝ) (p N : ℕ) (i : ℤ) (x : ℝ) : ℝ :=
  if x = t (N : ℤ) ∧ t 0 < t (N : ℤ) then
    if i = (N : ℤ) - (p : ℤ) then 1 else 0
  else zBasis t p i x

theorem clampedZBasis_def (t : ℤ → ℝ) (p N : ℕ) (i : ℤ) :
    clampedZBasis t p N i = fun x ↦
      if x = t (N : ℤ) ∧ t 0 < t (N : ℤ) then
        if i = (N : ℤ) - (p : ℤ) then 1 else 0
      else zBasis t p i x := rfl

@[simp, grind =]
theorem clampedZBasis_apply (t : ℤ → ℝ) (p N : ℕ) (i : ℤ) (x : ℝ) :
    clampedZBasis t p N i x =
      if x = t (N : ℤ) ∧ t 0 < t (N : ℤ) then
        if i = (N : ℤ) - (p : ℤ) then 1 else 0
      else zBasis t p i x := rfl

/-- Left-continuous closed-interval derivative combination of a degree-`p` clamped B-spline on
`[t 0, t N]`. -/
@[expose] noncomputable def clampedZBasisDeriv (t : ℤ → ℝ) (p N : ℕ) (i : ℤ) (x : ℝ) : ℝ :=
  if x = t (N : ℤ) ∧ t 0 < t (N : ℤ) then
    if i = (N : ℤ) - (p : ℤ) - 1 then -((p : ℝ) / (t (N : ℤ) - t ((N : ℤ) - (p : ℤ) - 1)))
    else if i = (N : ℤ) - (p : ℤ) then (p : ℝ) / (t (N : ℤ) - t ((N : ℤ) - (p : ℤ) - 1))
    else 0
  else zBasisDeriv t (p - 1) i x

theorem clampedZBasisDeriv_def (t : ℤ → ℝ) (p N : ℕ) (i : ℤ) :
    clampedZBasisDeriv t p N i = fun x ↦
      if x = t (N : ℤ) ∧ t 0 < t (N : ℤ) then
        if i = (N : ℤ) - (p : ℤ) - 1 then -((p : ℝ) / (t (N : ℤ) - t ((N : ℤ) - (p : ℤ) - 1)))
        else if i = (N : ℤ) - (p : ℤ) then (p : ℝ) / (t (N : ℤ) - t ((N : ℤ) - (p : ℤ) - 1))
        else 0
      else zBasisDeriv t (p - 1) i x := rfl

@[simp, grind =]
theorem clampedZBasisDeriv_apply (t : ℤ → ℝ) (p N : ℕ) (i : ℤ) (x : ℝ) :
    clampedZBasisDeriv t p N i x =
      if x = t (N : ℤ) ∧ t 0 < t (N : ℤ) then
        if i = (N : ℤ) - (p : ℤ) - 1 then -((p : ℝ) / (t (N : ℤ) - t ((N : ℤ) - (p : ℤ) - 1)))
        else if i = (N : ℤ) - (p : ℤ) then (p : ℝ) / (t (N : ℤ) - t ((N : ℤ) - (p : ℤ) - 1))
        else 0
      else zBasisDeriv t (p - 1) i x := rfl

theorem clampedZBasis_eq_zBasis_of_ne (t : ℤ → ℝ) (p N : ℕ) (i : ℤ) {x : ℝ}
    (hx : x ≠ t (N : ℤ)) : clampedZBasis t p N i x = zBasis t p i x := by
  simp [clampedZBasis_apply, hx]

theorem clampedZBasis_eq_zBasis_of_mem_Ico {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : IsClampedKnotVector t p N a b) (i : ℤ) {x : ℝ} (hx : x ∈ Set.Ico a b) :
    clampedZBasis t p N i x = zBasis t p i x :=
  clampedZBasis_eq_zBasis_of_ne t p N i (ht.eval_N.symm ▸ hx.2.ne)

theorem clampedZBasisDeriv_eq_zBasisDeriv_of_ne (t : ℤ → ℝ) (p N : ℕ) (i : ℤ) {x : ℝ}
    (hx : x ≠ t (N : ℤ)) : clampedZBasisDeriv t p N i x = zBasisDeriv t (p - 1) i x := by
  simp [clampedZBasisDeriv_apply, hx]

theorem clampedZBasisDeriv_eq_zBasisDeriv_of_mem_Ico {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : IsClampedKnotVector t p N a b) (i : ℤ) {x : ℝ} (hx : x ∈ Set.Ico a b) :
    clampedZBasisDeriv t p N i x = zBasisDeriv t (p - 1) i x :=
  clampedZBasisDeriv_eq_zBasisDeriv_of_ne t p N i (ht.eval_N.symm ▸ hx.2.ne)

/-- Right-endpoint evaluation of `BSpline.clampedZBasis`. -/
theorem clampedZBasis_right_eq {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : IsClampedKnotVector t p N a b) (i : ℤ) :
    clampedZBasis t p N i b = if i = (N : ℤ) - (p : ℤ) then 1 else 0 := by
  have hlt : t 0 < t (N : ℤ) := by rw [ht.eval_zero, ht.eval_N]; exact ht.lt_endpoints
  rw [clampedZBasis_apply, ite_eq_left ⟨ht.eval_N.symm, hlt⟩]

/-- Left-endpoint evaluation of `BSpline.clampedZBasis`. -/
theorem clampedZBasis_left_eq {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : IsClampedKnotVector t p N a b) (i : ℤ) :
    clampedZBasis t p N i a = if i = 1 - (p : ℤ) then 1 else 0 := by
  rw [clampedZBasis_eq_zBasis_of_mem_Ico ht i ⟨le_rfl, ht.lt_endpoints⟩]
  split_ifs with h
  · rw [h, zBasis_clamped_left_endpoint ht]
  · exact zBasis_clamped_left_endpoint_eq_zero_of_ne ht h

/-- Nonnegativity of `BSpline.clampedZBasis` on monotone knot vectors. -/
theorem clampedZBasis_nonneg {t : ℤ → ℝ} (ht : Monotone t) (p N : ℕ) (i : ℤ) (x : ℝ) :
    0 ≤ clampedZBasis t p N i x := by
  rw [clampedZBasis_apply]; split_ifs with h1 h2
  · exact zero_le_one
  · exact le_rfl
  · exact zBasis_nonneg ht p i x

/-- Upper bound `BSpline.clampedZBasis ≤ 1` on monotone knot vectors. -/
theorem clampedZBasis_le_one {t : ℤ → ℝ} (ht : Monotone t) (p N : ℕ) (i : ℤ) (x : ℝ) :
    clampedZBasis t p N i x ≤ 1 := by
  rw [clampedZBasis_apply]; split_ifs with h1 h2
  · exact le_rfl
  · exact zero_le_one
  · exact zBasis_le_one ht p i x

/-- Closed-interval support inclusion for `BSpline.clampedZBasis` when `IsClampedKnotVector`. -/
theorem support_clampedZBasis_subset_Icc {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : IsClampedKnotVector t p N a b) (i : ℤ) :
    Function.support (clampedZBasis t p N i) ⊆ Set.Icc (t (i - 1)) (t (i + (p : ℤ))) := by
  intro x hx
  by_cases hxb : x = b
  · subst hxb
    have hlt : t 0 < t (N : ℤ) := by rw [ht.eval_zero, ht.eval_N]; exact ht.lt_endpoints
    by_cases hi : i = (N : ℤ) - (p : ℤ)
    · subst hi
      rw [show (N : ℤ) - (p : ℤ) + (p : ℤ) = (N : ℤ) by omega, ht.eval_N]
      exact ⟨ht.eval_N ▸ ht.monotone (by omega), le_rfl⟩
    · exfalso; apply hx
      rw [clampedZBasis_apply, ite_eq_left ⟨ht.eval_N.symm, hlt⟩, ite_eq_right hi]
  · have hxn : x ≠ t (N : ℤ) := ht.eval_N.symm ▸ hxb
    rw [Function.mem_support, clampedZBasis_eq_zBasis_of_ne t p N i hxn] at hx
    exact support_zBasis_subset_Icc ht.monotone p i hx

/-- **Closed-interval partition of unity** for `BSpline.clampedZBasis` on `Set.Icc a b`. -/
theorem sum_clampedZBasis_eq_one {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : IsClampedKnotVector t p N a b) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), clampedZBasis t p N i x = 1 := by
  rcases eq_or_lt_of_le hx.2 with rfl | hxb
  · simp_rw [clampedZBasis_right_eq ht]
    have hmem : (N : ℤ) - (p : ℤ) ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)) :=
      Finset.mem_Icc.mpr ⟨by have := ht.add_one_le; omega, le_rfl⟩
    simp [hmem]
  · calc
      ∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), clampedZBasis t p N i x =
          ∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), zBasis t p i x :=
        Finset.sum_congr rfl fun i _ ↦ clampedZBasis_eq_zBasis_of_mem_Ico ht i ⟨hx.1, hxb⟩
      _ = 1 := sum_zBasis_clamped_eq_one ht ⟨hx.1, hxb⟩

/-- Vanishing of `BSpline.clampedZBasis` on `Set.Icc a b` for indices outside `[1 - p, N - p]`. -/
theorem clampedZBasis_eq_zero_of_notMem_Icc {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : IsClampedKnotVector t p N a b) {i : ℤ}
    (hi : i ∉ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ))) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    clampedZBasis t p N i x = 0 := by
  rcases eq_or_lt_of_le hx.2 with rfl | hxb
  · rw [clampedZBasis_right_eq ht, ite_eq_right]
    rintro rfl; exact hi (Finset.mem_Icc.mpr ⟨by have := ht.add_one_le; omega, le_rfl⟩)
  · rw [clampedZBasis_eq_zBasis_of_mem_Ico ht i ⟨hx.1, hxb⟩]
    by_contra hne; exact hi (mem_clamped_Icc_of_zBasis_ne_zero ht ⟨hx.1, hxb⟩ hne)

/-- Extension invariance of `BSpline.clampedZBasis` on `[-p, N]`. -/
theorem clampedZBasis_congr_knots {t₁ t₂ : ℤ → ℝ} (p N : ℕ) {i : ℤ}
    (hi : i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ))) (x : ℝ)
    (ht : ∀ k ∈ Finset.Icc (-(p : ℤ)) (N : ℤ), t₁ k = t₂ k) :
    clampedZBasis t₁ p N i x = clampedZBasis t₂ p N i x := by
  have h0 : t₁ 0 = t₂ 0 := ht 0 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hN : t₁ (N : ℤ) = t₂ (N : ℤ) := ht (N : ℤ) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  rw [clampedZBasis_apply, clampedZBasis_apply, h0, hN]
  by_cases h1 : x = t₂ (N : ℤ) ∧ t₂ 0 < t₂ (N : ℤ)
  · simp [h1]
  · simp only [ite_eq_right h1]
    refine zBasis_congr_knots p i x fun k hk ↦ ht k ?_
    rw [Finset.mem_Icc] at hi hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-! ### 2. Knot-Multiplicity Continuity and Closed-Interval $C^1$ Smoothness -/

private lemma continuousAt_zBasis_zero_of_ne {t : ℤ → ℝ} (i : ℤ) {x : ℝ}
    (hlo : x ≠ t (i - 1)) (hhi : x ≠ t i) : ContinuousAt (zBasis t 0 i) x := by
  refine (continuousAt_const : ContinuousAt (fun _ ↦ zBasis t 0 i x) x).congr_of_eventuallyEq ?_
  rcases lt_or_gt_of_ne hlo with h1 | h1
  · filter_upwards [Iio_mem_nhds h1] with y hy
    simp [zBasis_zero, not_le_of_gt hy, not_le_of_gt h1]
  · rcases lt_or_gt_of_ne hhi with h2 | h2
    · filter_upwards [Ioo_mem_nhds h1 h2] with y hy
      simp [zBasis_zero, hy.1.le, hy.2, h1.le, h2]
    · filter_upwards [Ioi_mem_nhds h2] with y hy
      simp [zBasis_zero, not_lt_of_ge hy.le, not_lt_of_ge h2.le]

private lemma continuousAt_mul_zBasis_of_zero_factor {t : ℤ → ℝ} (ht : Monotone t) (p : ℕ)
    (i : ℤ) {f : ℝ → ℝ} {x : ℝ} (hfc : ContinuousAt f x) (hfx : f x = 0) :
    ContinuousAt (fun y ↦ f y * zBasis t p i y) x := by
  rw [ContinuousAt, hfx, zero_mul]
  refine squeeze_zero_norm (a := fun y ↦ ‖f y‖) (fun y ↦ ?_) ?_
  · rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    have hb : |zBasis t p i y| ≤ 1 :=
      abs_le.mpr ⟨by linarith [zBasis_nonneg ht p i y], zBasis_le_one ht p i y⟩
    exact mul_le_of_le_one_right (abs_nonneg _) hb
  · simpa [hfx] using hfc.tendsto.norm

private lemma continuousAt_zBasis_succ_of_knot_eq {t : ℤ → ℝ} (ht : Monotone t) (p : ℕ) (i : ℤ)
    {x : ℝ} (hlt : t (i - 1) < x)
    (hmult : ∀ k ∈ Finset.Icc i (i + (p : ℤ)), t k = x)
    (hright : x < t (i + ((p + 1 : ℕ) : ℤ))) : ContinuousAt (zBasis t (p + 1) i) x := by
  have hIio : Filter.Tendsto (zBasis t (p + 1) i) (nhdsWithin x (Set.Iio x)) (nhds 1) :=
    tendsto_zBasis_nhdsWithin_Iio_of_mult_eq_one ht p i x hlt hmult
  have hval : zBasis t (p + 1) i x = 1 :=
    zBasis_eval_knot_of_mult_eq_one ht (p + 1) i x hlt.le
      (fun k hk ↦ hmult k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
        by have := (Finset.mem_Icc.mp hk).2; omega⟩)) hright
  have hIci : Filter.Tendsto (zBasis t (p + 1) i) (nhdsWithin x (Set.Ici x)) (nhds 1) := by
    rw [← hval]; exact (continuousWithinAt_Ici_zBasis t (p + 1) i x).tendsto
  have hsup : Filter.Tendsto (zBasis t (p + 1) i)
      (nhdsWithin x (Set.Iio x) ⊔ nhdsWithin x (Set.Ici x)) (nhds 1) := hIio.sup hIci
  rw [← nhdsWithin_union, Set.Iio_union_Ici, nhdsWithin_univ] at hsup
  rw [ContinuousAt, hval]
  exact hsup

private lemma card_Icc_filter_eq_full {t : ℤ → ℝ} {l u : ℤ} {x : ℝ}
    (hcard : ((Finset.Icc l u).filter fun k ↦ t k = x).card = (u + 1 - l).toNat) :
    ∀ k ∈ Finset.Icc l u, t k = x := by
  have hsub : (Finset.Icc l u).filter (fun k ↦ t k = x) = Finset.Icc l u :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [Int.card_Icc]; omega)
  intro k hk; rw [← hsub, Finset.mem_filter] at hk; exact hk.2

/-- **Knot-multiplicity continuity of Cox–de Boor B-splines**: if `1 ≤ p`, `t` is monotone, and the
local knot multiplicity `BSpline.knotMult t (i - 1) (i + p) x` is at most `p`, then
`BSpline.zBasis t p i` is continuous at `x`. -/
private lemma continuousAt_zBasis_of_knotMult_le {t : ℤ → ℝ} (ht : Monotone t) {p : ℕ}
    (hp : 1 ≤ p) (i : ℤ) (x : ℝ) (hmult : knotMult t (i - 1) (i + (p : ℤ)) x ≤ p) :
    ContinuousAt (zBasis t p i) x := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  clear hp
  induction q generalizing i with
  | zero =>
    simp only [Nat.succ_eq_add_one, Nat.zero_add, Nat.cast_one] at hmult ⊢
    rw [show zBasis t 1 i = fun y ↦
        ((y - t (i - 1)) / (t i - t (i - 1))) * zBasis t 0 i y +
          ((t (i + 1) - y) / (t (i + 1) - t i)) * zBasis t 0 (i + 1) y
      from funext fun y ↦ by simpa [Int.ofNat_zero, add_zero] using zBasis_succ t 0 i y]
    by_cases h0 : t (i - 1) = x
    · have h1 : x < t i := by
        refine lt_of_le_of_ne (h0 ▸ ht (by omega)) fun hEq ↦ ?_
        have h2 : (2 : ℕ) ≤ knotMult t (i - 1) (i + 1) x := by
          rw [knotMult_apply]
          have hsub : {i - 1, i} ⊆ (Finset.Icc (i - 1) (i + 1)).filter fun k ↦ t k = x := by
            intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, ?_⟩
            · rcases hk with rfl | rfl <;> omega
            · rcases hk with rfl | rfl <;> [exact h0; exact hEq.symm]
          simpa using Finset.card_le_card hsub
        omega
      have hfc1 : ContinuousAt (fun y ↦ (y - t (i - 1)) / (t i - t (i - 1))) x :=
        (continuousAt_id.sub continuousAt_const).div_const _
      have hc1 := continuousAt_mul_zBasis_of_zero_factor ht 0 i hfc1 (by simp [h0])
      have hc2 : ContinuousAt (fun y ↦
          ((t (i + 1) - y) / (t (i + 1) - t i)) * zBasis t 0 (i + 1) y) x := by
        refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds h1] with y hy
        rw [zBasis_eq_zero_of_lt_left ht 0 (i + 1) (by simpa using hy), mul_zero]
      exact hc1.add hc2
    · by_cases h2 : t (i + 1) = x
      · have h1 : t i < x := by
          refine lt_of_le_of_ne (h2 ▸ ht (by omega)) fun hEq ↦ ?_
          have hcard : (2 : ℕ) ≤ knotMult t (i - 1) (i + 1) x := by
            rw [knotMult_apply]
            have hsub : {i, i + 1} ⊆ (Finset.Icc (i - 1) (i + 1)).filter fun k ↦ t k = x := by
              intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
              refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, ?_⟩
              · rcases hk with rfl | rfl <;> omega
              · rcases hk with rfl | rfl <;> [exact hEq; exact h2]
            simpa using Finset.card_le_card hsub
          omega
        have hc1 : ContinuousAt (fun y ↦
            ((y - t (i - 1)) / (t i - t (i - 1))) * zBasis t 0 i y) x := by
          refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
          filter_upwards [Ioi_mem_nhds h1] with y hy
          rw [zBasis_eq_zero_of_right_le ht 0 i (by simpa using hy.le), mul_zero]
        have hfc2 : ContinuousAt (fun y ↦ (t (i + 1) - y) / (t (i + 1) - t i)) x :=
          (continuousAt_const.sub continuousAt_id).div_const _
        have hc2 := continuousAt_mul_zBasis_of_zero_factor ht 0 (i + 1) hfc2 (by simp [h2])
        exact hc1.add hc2
      · by_cases h1 : t i = x
        · have hlt1 : t (i - 1) < x := lt_of_le_of_ne (h1 ▸ ht (by omega)) h0
          have hlt2 : x < t (i + 1) := lt_of_le_of_ne (h1 ▸ ht (by omega)) (Ne.symm h2)
          have hz := continuousAt_zBasis_succ_of_knot_eq ht 0 i hlt1
            (fun k hk ↦ by rw [show k = i by rw [Finset.mem_Icc] at hk; omega]; exact h1)
            (by simpa using hlt2)
          exact hz.congr (Filter.Eventually.of_forall fun y ↦ by
            simpa [Int.ofNat_zero, add_zero] using zBasis_succ t 0 i y)
        · exact (((continuous_id.sub continuous_const).div_const _).continuousAt.mul
            (continuousAt_zBasis_zero_of_ne i (Ne.symm h0) (Ne.symm h1))).add
            (((continuous_const.sub continuous_id).div_const _).continuousAt.mul
              (continuousAt_zBasis_zero_of_ne (i + 1) (by simpa using Ne.symm h1) (Ne.symm h2)))
  | succ q ih =>
    simp only [Nat.succ_eq_add_one] at ih hmult ⊢
    rw [show q + 1 + 1 = q + 2 by omega] at hmult
    by_cases hex : t (i - 1) < x ∧ (∀ k ∈ Finset.Icc i (i + ((q + 1 : ℕ) : ℤ)), t k = x) ∧
        x < t (i + ((q + 2 : ℕ) : ℤ))
    · exact continuousAt_zBasis_succ_of_knot_eq ht (q + 1) i hex.1 hex.2.1 hex.2.2
    · rw [show zBasis t (q + 1 + 1) i = fun y ↦
          ((y - t (i - 1)) / (t (i + ((q + 1 : ℕ) : ℤ)) - t (i - 1))) * zBasis t (q + 1) i y +
            ((t (i + ((q + 1 : ℕ) : ℤ) + 1) - y) /
              (t (i + ((q + 1 : ℕ) : ℤ) + 1) - t i)) * zBasis t (q + 1) (i + 1) y
        from funext fun y ↦ zBasis_succ t (q + 1) i y]
      have hc1 : ContinuousAt (fun y ↦
          ((y - t (i - 1)) / (t (i + ((q + 1 : ℕ) : ℤ)) - t (i - 1))) *
            zBasis t (q + 1) i y) x := by
        by_cases h0 : t (i - 1) = x
        · exact continuousAt_mul_zBasis_of_zero_factor ht (q + 1) i
            (((continuous_id.sub continuous_const).div_const _).continuousAt)
            (by rw [h0, sub_self, zero_div])
        · refine (((continuous_id.sub continuous_const).div_const _).continuousAt).mul (ih i ?_)
          rw [knotMult_apply] at hmult ⊢
          have hsub : (Finset.Icc (i - 1) (i + ((q + 1 : ℕ) : ℤ))).filter (fun k ↦ t k = x) ⊆
              Finset.Icc i (i + ((q + 1 : ℕ) : ℤ)) := by
            intro k hk; rw [Finset.mem_filter, Finset.mem_Icc] at hk
            refine Finset.mem_Icc.mpr ⟨?_, hk.1.2⟩
            by_contra hlt; exact h0 ((show k = i - 1 by omega) ▸ hk.2)
          have hle : ((Finset.Icc (i - 1) (i + ((q + 1 : ℕ) : ℤ))).filter
              (fun k ↦ t k = x)).card ≤ q + 2 :=
            (Finset.card_le_card hsub).trans (by rw [Int.card_Icc]; omega)
          rcases lt_or_eq_of_le hle with hlt | hEq
          · omega
          · exfalso; apply hex
            have hmid : ∀ k ∈ Finset.Icc i (i + ((q + 1 : ℕ) : ℤ)), t k = x := by
              refine card_Icc_filter_eq_full ?_
              have hfilter : (Finset.Icc i (i + ((q + 1 : ℕ) : ℤ))).filter (fun k ↦ t k = x) =
                  (Finset.Icc (i - 1) (i + ((q + 1 : ℕ) : ℤ))).filter (fun k ↦ t k = x) := by
                ext k; simp only [Finset.mem_filter, Finset.mem_Icc]
                refine ⟨fun ⟨hk, htk⟩ ↦ ⟨⟨by omega, hk.2⟩, htk⟩,
                  fun ⟨hk, htk⟩ ↦ ⟨⟨?_, hk.2⟩, htk⟩⟩
                by_contra hlt; exact h0 ((show k = i - 1 by omega) ▸ htk)
              rw [hfilter, hEq]; omega
            have hlt_lo : t (i - 1) < x :=
              lt_of_le_of_ne ((ht (by omega : i - 1 ≤ i)).trans
                (hmid i (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).le) h0
            have hne_hi : t (i + ((q + 2 : ℕ) : ℤ)) ≠ x := by
              intro hhi
              have hfull : Finset.Icc i (i + ((q + 2 : ℕ) : ℤ)) ⊆
                  (Finset.Icc (i - 1) (i + ((q + 2 : ℕ) : ℤ))).filter (fun k ↦ t k = x) := by
                intro k hk; rw [Finset.mem_Icc] at hk
                refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hk.2⟩, ?_⟩
                rcases eq_or_lt_of_le hk.2 with rfl | hklt
                · exact hhi
                · exact hmid k (Finset.mem_Icc.mpr ⟨hk.1, by omega⟩)
              have hcard := Finset.card_le_card hfull
              rw [Int.card_Icc] at hcard; omega
            exact ⟨hlt_lo, hmid, lt_of_le_of_ne'
              ((hmid (i + ((q + 1 : ℕ) : ℤ)) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).symm.le.trans
                (ht (by omega))) hne_hi⟩
      have hc2 : ContinuousAt (fun y ↦
          ((t (i + ((q + 1 : ℕ) : ℤ) + 1) - y) / (t (i + ((q + 1 : ℕ) : ℤ) + 1) - t i)) *
            zBasis t (q + 1) (i + 1) y) x := by
        by_cases h2 : t (i + ((q + 1 : ℕ) : ℤ) + 1) = x
        · exact continuousAt_mul_zBasis_of_zero_factor ht (q + 1) (i + 1)
            (((continuous_const.sub continuous_id).div_const _).continuousAt)
            (by rw [h2, sub_self, zero_div])
        · refine (((continuous_const.sub continuous_id).div_const _).continuousAt).mul
            (ih (i + 1) ?_)
          rw [knotMult_apply] at hmult ⊢
          rw [show i + 1 - 1 = i by omega,
            show i + 1 + ((q + 1 : ℕ) : ℤ) = i + ((q + 2 : ℕ) : ℤ) by omega]
          have hsub : (Finset.Icc i (i + ((q + 2 : ℕ) : ℤ))).filter (fun k ↦ t k = x) ⊆
              Finset.Icc i (i + ((q + 1 : ℕ) : ℤ)) := by
            intro k hk; rw [Finset.mem_filter, Finset.mem_Icc] at hk
            refine Finset.mem_Icc.mpr ⟨hk.1.1, ?_⟩
            by_contra hgt
            exact h2 ((show k = i + ((q + 1 : ℕ) : ℤ) + 1 by omega) ▸ hk.2)
          have hle : ((Finset.Icc i (i + ((q + 2 : ℕ) : ℤ))).filter
              (fun k ↦ t k = x)).card ≤ q + 2 :=
            (Finset.card_le_card hsub).trans (by rw [Int.card_Icc]; omega)
          rcases lt_or_eq_of_le hle with hlt | hEq
          · omega
          · exfalso; apply hex
            have hmid : ∀ k ∈ Finset.Icc i (i + ((q + 1 : ℕ) : ℤ)), t k = x := by
              refine card_Icc_filter_eq_full ?_
              have hfilter : (Finset.Icc i (i + ((q + 1 : ℕ) : ℤ))).filter (fun k ↦ t k = x) =
                  (Finset.Icc i (i + ((q + 2 : ℕ) : ℤ))).filter (fun k ↦ t k = x) := by
                ext k; simp only [Finset.mem_filter, Finset.mem_Icc]
                refine ⟨fun ⟨hk, htk⟩ ↦ ⟨⟨hk.1, by omega⟩, htk⟩,
                  fun ⟨hk, htk⟩ ↦ ⟨⟨hk.1, ?_⟩, htk⟩⟩
                by_contra hgt; exact h2 ((show k = i + ((q + 1 : ℕ) : ℤ) + 1 by omega) ▸ htk)
              rw [hfilter, hEq]; omega
            have hne_lo : t (i - 1) ≠ x := by
              intro hlo
              have hfull : Finset.Icc (i - 1) (i + ((q + 1 : ℕ) : ℤ)) ⊆
                  (Finset.Icc (i - 1) (i + ((q + 2 : ℕ) : ℤ))).filter (fun k ↦ t k = x) := by
                intro k hk; rw [Finset.mem_Icc] at hk
                refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk.1, by omega⟩, ?_⟩
                rcases eq_or_lt_of_le hk.1 with rfl | hkgt
                · exact hlo
                · exact hmid k (Finset.mem_Icc.mpr ⟨by omega, hk.2⟩)
              have hcard := Finset.card_le_card hfull
              rw [Int.card_Icc] at hcard; omega
            have hlt_lo : t (i - 1) < x :=
              lt_of_le_of_ne ((ht (by omega : i - 1 ≤ i)).trans
                (hmid i (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).le) hne_lo
            have hq2 : i + ((q + 1 : ℕ) : ℤ) + 1 = i + ((q + 2 : ℕ) : ℤ) := by push_cast; ring
            have hlt_hi : x < t (i + ((q + 2 : ℕ) : ℤ)) :=
              lt_of_le_of_ne' ((hmid (i + ((q + 1 : ℕ) : ℤ))
                (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).symm.le.trans (ht (by omega))) (hq2 ▸ h2)
            exact ⟨hlt_lo, hmid, hlt_hi⟩
      exact hc1.add hc2

private lemma isClampedKnotVector_pred {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (hp : 1 ≤ p) (ht : IsClampedKnotVector t p N a b) :
    IsClampedKnotVector t (p - 1) (N - 1) a b := by
  have hpN := ht.add_one_le
  refine ⟨by omega, ht.lt_endpoints, ht.monotone, fun k hk ↦ ht.left_clamped ?_, ht.lt_one,
    ?_, fun k hk ↦ ht.right_clamped ?_⟩
  · rw [Finset.mem_Icc] at hk ⊢; omega
  · rw [show ((N - 1 : ℕ) : ℤ) - ((p - 1 : ℕ) : ℤ) - 1 = (N : ℤ) - (p : ℤ) - 1 by omega]
    exact ht.sub_one_lt
  · rw [Finset.mem_Icc] at hk ⊢; omega

private lemma tendsto_zBasisDeriv_right_endpoint {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (hp : 1 ≤ p) (ht : IsClampedKnotVector t p N a b) (i : ℤ) :
    Filter.Tendsto (zBasisDeriv t (p - 1) i) (nhdsWithin b (Set.Iio b))
      (nhds (clampedZBasisDeriv t p N i b)) := by
  have ht' := isClampedKnotVector_pred hp ht
  have hlt0N : t 0 < t (N : ℤ) := by rw [ht.eval_zero, ht.eval_N]; exact ht.lt_endpoints
  have hpm1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
  have htend : ∀ j : ℤ, Filter.Tendsto (zBasis t (p - 1) j) (nhdsWithin b (Set.Iio b))
      (nhds (if j = (N : ℤ) - (p : ℤ) then (1 : ℝ) else 0)) := fun j ↦ by
    have hidx : ((N - 1 : ℕ) : ℤ) - ((p - 1 : ℕ) : ℤ) = (N : ℤ) - (p : ℤ) := by
      have := ht.add_one_le; omega
    split_ifs with hj
    · subst hj; simpa [hidx] using tendsto_zBasis_clamped_right_endpoint ht'
    · exact tendsto_zBasis_clamped_right_endpoint_eq_zero_of_ne ht' (by omega)
  have hcomb : Filter.Tendsto (zBasisDeriv t (p - 1) i) (nhdsWithin b (Set.Iio b))
      (nhds (((((p - 1 : ℕ) : ℝ) + 1) / (t (i + ((p - 1 : ℕ) : ℤ)) - t (i - 1))) *
        (if i = (N : ℤ) - (p : ℤ) then (1 : ℝ) else 0) -
      ((((p - 1 : ℕ) : ℝ) + 1) / (t (i + ((p - 1 : ℕ) : ℤ) + 1) - t i)) *
        (if i + 1 = (N : ℤ) - (p : ℤ) then (1 : ℝ) else 0))) := by
    simp_rw [zBasisDeriv_def]
    exact ((htend i).const_mul _).sub ((htend (i + 1)).const_mul _)
  convert hcomb using 2
  rw [clampedZBasisDeriv_apply, ite_eq_left ⟨ht.eval_N.symm, hlt0N⟩]
  have hp1 : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by norm_cast; omega
  have hN1 : t ((N : ℤ) - 1) = t (N : ℤ) := by
    have := ht.add_one_le
    rw [ht.eval_N]; exact ht.right_clamped (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [hp1]
  by_cases h1 : i = (N : ℤ) - (p : ℤ) - 1
  · have h2 : (N : ℤ) - (p : ℤ) - 1 ≠ (N : ℤ) - (p : ℤ) := by omega
    have h3 : (N : ℤ) - (p : ℤ) - 1 + 1 = (N : ℤ) - (p : ℤ) := by omega
    have h4 : (N : ℤ) - (p : ℤ) - 1 + ((p - 1 : ℕ) : ℤ) + 1 = (N : ℤ) - 1 := by
      rw [hpm1]; omega
    rw [h1, h4, hN1]; simp only [h2, h3, ↓reduceIte]; ring
  · by_cases h2 : i = (N : ℤ) - (p : ℤ)
    · have h1' : (N : ℤ) - (p : ℤ) ≠ (N : ℤ) - (p : ℤ) - 1 := by omega
      have h3 : (N : ℤ) - (p : ℤ) + 1 ≠ (N : ℤ) - (p : ℤ) := by omega
      have h4 : (N : ℤ) - (p : ℤ) + ((p - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by rw [hpm1]; omega
      rw [h2, h4, hN1]; simp only [h1', h3, ↓reduceIte]; ring
    · have h3 : i + 1 ≠ (N : ℤ) - (p : ℤ) := by omega
      simp only [h1, h2, h3, ↓reduceIte]; ring

private lemma tendsto_clampedZBasis_right_endpoint {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : IsClampedKnotVector t p N a b) (i : ℤ) :
    Filter.Tendsto (clampedZBasis t p N i) (nhdsWithin b (Set.Iio b))
      (nhds (clampedZBasis t p N i b)) := by
  have hEq : clampedZBasis t p N i =ᶠ[nhdsWithin b (Set.Iio b)] zBasis t p i := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact clampedZBasis_eq_zBasis_of_ne t p N i (ht.eval_N.symm ▸ ne_of_lt hy)
  refine Filter.Tendsto.congr' hEq.symm ?_
  rw [clampedZBasis_right_eq ht i]
  split_ifs with hi
  · subst hi; exact tendsto_zBasis_clamped_right_endpoint ht
  · exact tendsto_zBasis_clamped_right_endpoint_eq_zero_of_ne ht hi

private lemma knotMult_full_eq_interior {t : ℤ → ℝ} {p N : ℕ} {a b τ : ℝ}
    (ht : IsClampedKnotVector t p N a b) (hτ : τ ∈ Set.Ioo a b) :
    knotMult t (-(p : ℤ)) (N : ℤ) τ = knotMult t 1 ((N : ℤ) - (p : ℤ) - 1) τ := by
  have hpN := ht.add_one_le
  simp only [knotMult_apply]; congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun ⟨hk, htk⟩ ↦ ⟨⟨?_, ?_⟩, htk⟩, fun ⟨hk, htk⟩ ↦ ⟨⟨by omega, by omega⟩, htk⟩⟩
  · by_contra hle
    have hlt := ht.left_clamped (Finset.mem_Icc.mpr ⟨hk.1, by omega⟩)
    linarith [hτ.1]
  · by_contra hgt
    have hrt := ht.right_clamped (Finset.mem_Icc.mpr ⟨by omega, hk.2⟩)
    linarith [hτ.2]

private lemma continuousAt_zBasisDeriv_interior {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (hp : 2 ≤ p) (ht : IsClampedKnotVector t p N a b)
    (hmult : ∀ τ ∈ Set.Ioo a b, knotMult t 1 ((N : ℤ) - (p : ℤ) - 1) τ ≤ p - 1)
    {i : ℤ} (hi : i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)))
    {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    ContinuousAt (zBasisDeriv t (p - 1) i) x := by
  have hm := hmult x hx
  rw [← knotMult_full_eq_interior ht hx] at hm
  have hc : ∀ {j : ℤ}, (-(p : ℤ) ≤ j - 1) → (j + ((p - 1 : ℕ) : ℤ) ≤ (N : ℤ)) →
      ContinuousAt (zBasis t (p - 1) j) x := fun {j} hj1 hj2 ↦ by
    refine continuousAt_zBasis_of_knotMult_le ht.monotone (by omega) j x ?_
    refine le_trans (Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.Icc_subset_Icc hj1 hj2))) ?_
    simpa [knotMult_apply] using hm
  rw [Finset.mem_Icc] at hi
  simp_rw [zBasisDeriv_def]
  have hpN := ht.add_one_le
  exact ((hc (by omega) (by omega)).const_mul _).sub ((hc (by omega) (by omega)).const_mul _)

private lemma exists_left_knotFree_Ioo {t : ℤ → ℝ} {p N : ℕ} {a b x : ℝ}
    (ht : IsClampedKnotVector t p N a b) (hx : x ∈ Set.Ioc a b) :
    ∃ c < x, a ≤ c ∧ ∀ y ∈ Set.Ioo c x, ∃ m ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - (p : ℤ)),
      y ∈ Set.Ioo (t (m - 1)) (t m) := by
  let K : Finset ℝ := (Finset.Icc (-(p : ℤ)) (N : ℤ)).image t
  let Klt : Finset ℝ := K.filter (· < x)
  have ha_mem : a ∈ Klt := Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ht.eval_zero⟩, hx.1⟩
  let c : ℝ := Klt.max' ⟨a, ha_mem⟩
  have hc_mem : c ∈ Klt := Klt.max'_mem ⟨a, ha_mem⟩
  refine ⟨c, (Finset.mem_filter.mp hc_mem).2, Klt.le_max' a ha_mem, fun y hy ↦ ?_⟩
  have hy_ab : y ∈ Set.Ico a b := ⟨(Klt.le_max' a ha_mem).trans hy.1.le, hy.2.trans_le hx.2⟩
  obtain ⟨m, hm, hym⟩ := exists_mem_Ico_knot_span ht.monotone (l := 0) (u := (N : ℤ) - (p : ℤ))
    (by rw [ht.eval_zero, ht.eval_N_sub_p]; exact hy_ab)
  refine ⟨m, hm, ?_, hym.2⟩
  refine lt_of_le_of_ne hym.1 fun hEq ↦ ?_
  have hm1_K : t (m - 1) ∈ K := by
    rw [Finset.mem_Icc] at hm
    exact Finset.mem_image.mpr ⟨m - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
  have hm1_lt : t (m - 1) ∈ Klt := Finset.mem_filter.mpr ⟨hm1_K, hEq.symm ▸ hy.2⟩
  exact absurd (hEq.symm ▸ hy.1) (not_lt_of_ge (Klt.le_max' (t (m - 1)) hm1_lt))

private lemma hasDerivWithinAt_Iic_of_tendsto_deriv {f f' : ℝ → ℝ} {c b L : ℝ} (hcb : c < b)
    (hcont : ContinuousWithinAt f (Set.Iic b) b)
    (hderiv : ∀ y ∈ Set.Ioo c b, HasDerivAt f (f' y) y)
    (htend : Filter.Tendsto f' (nhdsWithin b (Set.Iio b)) (nhds L)) :
    HasDerivWithinAt f L (Set.Iic b) b := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hset : Set.Iic b \ {b} = Set.Iio b := by
    ext z; simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_singleton_iff, Set.mem_Iio]
    exact lt_iff_le_and_ne.symm
  rw [hset]
  rw [Metric.tendsto_nhdsWithin_nhds] at htend ⊢
  intro ε hε
  obtain ⟨δ, hδ, hL⟩ := htend ε hε
  refine ⟨min δ (b - c), lt_min hδ (sub_pos.mpr hcb), fun y hy_mem hy_dist ↦ ?_⟩
  have hy_lt : y < b := hy_mem
  have hcy : c < y := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy_lt)] at hy_dist
    linarith [min_le_right δ (b - c)]
  have hcontOn : ContinuousOn f (Set.Icc y b) := fun z hz ↦ by
    rcases eq_or_lt_of_le hz.2 with rfl | hzb
    · exact hcont.mono fun w hw ↦ hw.2
    · exact (hderiv z ⟨hcy.trans_le hz.1, hzb⟩).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ_mem, hslope⟩ := exists_hasDerivAt_eq_slope f f' hy_lt hcontOn
    fun z hz ↦ hderiv z ⟨hcy.trans hz.1, hz.2⟩
  rw [slope_def_field]
  have hslope' : (f y - f b) / (y - b) = f' ξ := by
    have h1 : y - b ≠ 0 := sub_ne_zero.mpr hy_lt.ne
    have h2 : b - y ≠ 0 := sub_ne_zero.mpr hy_lt.ne.symm
    rw [hslope]; field_simp; ring
  rw [hslope']
  refine hL hξ_mem.2 ?_
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hξ_mem.2)]
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy_lt)] at hy_dist
  linarith [hξ_mem.1, min_le_left δ (b - c)]

private lemma clampedZBasis_eq_zero_outside {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : IsClampedKnotVector t p N a b) {i : ℤ}
    (hi : i ∉ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ))) :
    Set.EqOn (clampedZBasis t p N i) 0 (Set.Icc a b) := fun _ hx ↦
  clampedZBasis_eq_zero_of_notMem_Icc ht hi hx

private lemma clampedZBasisDeriv_eq_zero_outside {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (hp : 1 ≤ p) (ht : IsClampedKnotVector t p N a b) {i : ℤ}
    (hi : i ∉ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ))) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    clampedZBasisDeriv t p N i x = 0 := by
  have hpN := ht.add_one_le
  rcases eq_or_lt_of_le hx.2 with rfl | hxb
  · have hlt : t 0 < t (N : ℤ) := by rw [ht.eval_zero, ht.eval_N]; exact ht.lt_endpoints
    rw [clampedZBasisDeriv_apply, ite_eq_left ⟨ht.eval_N.symm, hlt⟩]
    rw [Finset.mem_Icc] at hi
    split_ifs with h1 h2 <;> first | rfl | exact False.elim (hi ⟨by omega, by omega⟩)
  · rw [clampedZBasisDeriv_eq_zBasisDeriv_of_mem_Ico ht i ⟨hx.1, hxb⟩, zBasisDeriv_apply]
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi
    rcases hi with hlt | hgt
    · have hb1 : zBasis t (p - 1) i x = 0 :=
        zBasis_eq_zero_of_right_le ht.monotone (p - 1) i
          ((ht.monotone (by omega : i + ((p - 1 : ℕ) : ℤ) ≤ 0)).trans
            (ht.eval_zero.trans_le hx.1))
      have hb2 : zBasis t (p - 1) (i + 1) x = 0 :=
        zBasis_eq_zero_of_right_le ht.monotone (p - 1) (i + 1)
          ((ht.monotone (by omega : (i + 1) + ((p - 1 : ℕ) : ℤ) ≤ 0)).trans
            (ht.eval_zero.trans_le hx.1))
      rw [hb1, hb2, mul_zero, mul_zero, sub_zero]
    · have hb1 : zBasis t (p - 1) i x = 0 :=
        zBasis_eq_zero_of_lt_left ht.monotone (p - 1) i
          (hxb.trans_le (ht.eval_N_sub_p.symm.trans_le (ht.monotone (by omega))))
      have hb2 : zBasis t (p - 1) (i + 1) x = 0 :=
        zBasis_eq_zero_of_lt_left ht.monotone (p - 1) (i + 1)
          (hxb.trans_le (ht.eval_N_sub_p.symm.trans_le (ht.monotone (by omega))))
      rw [hb1, hb2, mul_zero, mul_zero, sub_zero]

/-- Pointwise closed-interval differentiability of `BSpline.clampedZBasis t p N i` on
`Set.Icc a b` when `2 ≤ p` and all interior knots have multiplicity at most `p - 1`. -/
theorem hasDerivWithinAt_Icc_clampedZBasis {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (hp : 2 ≤ p) (ht : IsClampedKnotVector t p N a b)
    (hmult : ∀ τ ∈ Set.Ioo a b, knotMult t 1 ((N : ℤ) - (p : ℤ) - 1) τ ≤ p - 1)
    (i : ℤ) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    HasDerivWithinAt (clampedZBasis t p N i) (clampedZBasisDeriv t p N i x) (Set.Icc a b) x := by
  by_cases hi : i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ))
  · have hleft : ∀ y ∈ Set.Ioc a b,
        HasDerivWithinAt (clampedZBasis t p N i) (clampedZBasisDeriv t p N i y) (Set.Iic y) y := by
      intro y hy
      obtain ⟨c, hcy, _, hfree⟩ := exists_left_knotFree_Ioo ht hy
      have hderiv : ∀ z ∈ Set.Ioo c y,
          HasDerivAt (clampedZBasis t p N i) (clampedZBasisDeriv t p N i z) z := by
        intro z hz
        obtain ⟨m, _, hzm⟩ := hfree z hz
        have hzy : z < b := hz.2.trans_le hy.2
        have hEq : clampedZBasis t p N i =ᶠ[nhds z] zBasis t p i := by
          filter_upwards [Iio_mem_nhds hzy] with w hw
          exact clampedZBasis_eq_zBasis_of_ne t p N i (ht.eval_N.symm ▸ hw.ne)
        rw [clampedZBasisDeriv_eq_zBasisDeriv_of_ne t p N i (ht.eval_N.symm ▸ hzy.ne)]
        have hp_eq : (p - 1) + 1 = p := by omega
        have hd := hasDerivAt_zBasis_succ ht.monotone (p - 1) i hzm
        rw [hp_eq] at hd
        exact hd.congr_of_eventuallyEq hEq
      have hcont : ContinuousWithinAt (clampedZBasis t p N i) (Set.Iic y) y := by
        rcases eq_or_lt_of_le hy.2 with rfl | hyb
        · rw [← continuousWithinAt_Iio_iff_Iic]
          exact tendsto_clampedZBasis_right_endpoint ht i
        · have hy_int : y ∈ Set.Ioo a b := ⟨hy.1, hyb⟩
          have hcm : ContinuousAt (zBasis t p i) y := by
            refine continuousAt_zBasis_of_knotMult_le ht.monotone (by omega) i y ?_
            have hm := hmult y hy_int
            rw [← knotMult_full_eq_interior ht hy_int] at hm
            rw [Finset.mem_Icc] at hi
            rw [knotMult_apply] at hm ⊢
            refine le_trans (Finset.card_le_card (Finset.filter_subset_filter _
              (Finset.Icc_subset_Icc (a₂ := -(p : ℤ)) (b₂ := (N : ℤ)) (by omega) (by omega)))) ?_
            exact le_trans hm (by omega)
          have hEq : clampedZBasis t p N i =ᶠ[nhds y] zBasis t p i := by
            filter_upwards [Iio_mem_nhds hyb] with w hw
            exact clampedZBasis_eq_zBasis_of_ne t p N i (ht.eval_N.symm ▸ hw.ne)
          exact (hcm.congr hEq.symm).continuousWithinAt
      have htend : Filter.Tendsto (clampedZBasisDeriv t p N i) (nhdsWithin y (Set.Iio y))
          (nhds (clampedZBasisDeriv t p N i y)) := by
        have hEq : clampedZBasisDeriv t p N i =ᶠ[nhdsWithin y (Set.Iio y)]
            zBasisDeriv t (p - 1) i := by
          filter_upwards [self_mem_nhdsWithin] with w hw
          have hwb : w < b := lt_of_lt_of_le hw hy.2
          exact clampedZBasisDeriv_eq_zBasisDeriv_of_ne t p N i (ht.eval_N.symm ▸ hwb.ne)
        refine Filter.Tendsto.congr' hEq.symm ?_
        rcases eq_or_lt_of_le hy.2 with rfl | hyb
        · exact tendsto_zBasisDeriv_right_endpoint (by omega) ht i
        · rw [clampedZBasisDeriv_eq_zBasisDeriv_of_ne t p N i (ht.eval_N.symm ▸ hyb.ne)]
          exact (continuousAt_zBasisDeriv_interior hp ht hmult hi ⟨hy.1, hyb⟩).continuousWithinAt
      exact hasDerivWithinAt_Iic_of_tendsto_deriv hcy hcont hderiv htend
    have hright : ∀ y ∈ Set.Ico a b,
        HasDerivWithinAt (clampedZBasis t p N i) (clampedZBasisDeriv t p N i y)
          (Set.Ico y b) y := by
      intro y hy
      have hEq : clampedZBasis t p N i =ᶠ[nhdsWithin y (Set.Ico y b)] zBasis t p i := by
        filter_upwards [self_mem_nhdsWithin] with w hw
        exact clampedZBasis_eq_zBasis_of_ne t p N i (ht.eval_N.symm ▸ hw.2.ne)
      rw [clampedZBasisDeriv_eq_zBasisDeriv_of_mem_Ico ht i hy]
      have hd := (hasDerivWithinAt_Ici_zBasis_succ ht.monotone (p - 1) i y).mono
        (fun _ hz ↦ hz.1 : Set.Ico y b ⊆ Set.Ici y)
      rw [show (p - 1) + 1 = p by omega] at hd
      exact hd.congr_of_eventuallyEq hEq
        (clampedZBasis_eq_zBasis_of_mem_Ico ht i hy)
    rcases eq_or_lt_of_le hx.1 with rfl | hax
    · have hnhd : Set.Ico a b ∈ nhdsWithin a (Set.Icc a b) := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ht.lt_endpoints)] with
          w hw1 hw2
        exact ⟨hw1.1, hw2⟩
      exact (hright a ⟨le_rfl, ht.lt_endpoints⟩).mono_of_mem_nhdsWithin hnhd
    · rcases eq_or_lt_of_le hx.2 with rfl | hxb
      · exact (hleft x ⟨hax, le_rfl⟩).mono Set.Icc_subset_Iic_self
      · have hL := hleft x ⟨hax, hxb.le⟩
        have hnhd : Set.Ico x b ∈ nhdsWithin x (Set.Ici x) := Ico_mem_nhdsGE hxb
        have hR := (hright x ⟨hax.le, hxb⟩).mono_of_mem_nhdsWithin hnhd
        exact (hL.union hR).mono fun _ _ ↦ le_total _ _
  · rw [clampedZBasisDeriv_eq_zero_outside (by omega) ht hi hx]
    exact (hasDerivWithinAt_const x (Set.Icc a b) (0 : ℝ)).congr
      (fun y hy ↦ clampedZBasis_eq_zero_outside ht hi hy)
      (clampedZBasis_eq_zero_outside ht hi hx)

/-- Continuity of `BSpline.clampedZBasisDeriv t p N i` on `Set.Icc a b` when `2 ≤ p` and interior
knot multiplicities do not exceed `p - 1`. -/
theorem continuousOn_clampedZBasisDeriv {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (hp : 2 ≤ p) (ht : IsClampedKnotVector t p N a b)
    (hmult : ∀ τ ∈ Set.Ioo a b, knotMult t 1 ((N : ℤ) - (p : ℤ) - 1) τ ≤ p - 1) (i : ℤ) :
    ContinuousOn (clampedZBasisDeriv t p N i) (Set.Icc a b) := by
  by_cases hi : i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ))
  · intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hax
    · have hEq : clampedZBasisDeriv t p N i =ᶠ[nhdsWithin a (Set.Icc a b)]
          zBasisDeriv t (p - 1) i := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht.lt_endpoints)] with y hy
        exact clampedZBasisDeriv_eq_zBasisDeriv_of_ne t p N i (ht.eval_N.symm ▸ hy.ne)
      refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hEq
        (clampedZBasisDeriv_eq_zBasisDeriv_of_mem_Ico ht i ⟨le_rfl, ht.lt_endpoints⟩)
      simp_rw [zBasisDeriv_def]
      exact (((continuousWithinAt_Ici_zBasis t (p - 1) i a).const_mul _).sub
        ((continuousWithinAt_Ici_zBasis t (p - 1) (i + 1) a).const_mul _)).mono
        Set.Icc_subset_Ici_self
    · rcases eq_or_lt_of_le hx.2 with rfl | hxb
      · have hEq : clampedZBasisDeriv t p N i =ᶠ[nhdsWithin x (Set.Iio x)]
            zBasisDeriv t (p - 1) i := by
          filter_upwards [self_mem_nhdsWithin] with y hy
          exact clampedZBasisDeriv_eq_zBasisDeriv_of_ne t p N i (ht.eval_N.symm ▸ ne_of_lt hy)
        have htend := (tendsto_zBasisDeriv_right_endpoint (by omega) ht i).congr' hEq.symm
        exact (continuousWithinAt_Iio_iff_Iic.mp htend).mono Set.Icc_subset_Iic_self
      · have hEq : clampedZBasisDeriv t p N i =ᶠ[nhds x] zBasisDeriv t (p - 1) i := by
          filter_upwards [Iio_mem_nhds hxb] with y hy
          exact clampedZBasisDeriv_eq_zBasisDeriv_of_ne t p N i (ht.eval_N.symm ▸ hy.ne)
        exact ((continuousAt_zBasisDeriv_interior hp ht hmult hi ⟨hax, hxb⟩).congr
          hEq.symm).continuousWithinAt
  · exact continuousOn_const.congr fun x hx ↦ clampedZBasisDeriv_eq_zero_outside (by omega) ht hi hx

/-- **Global $C^1$ smoothness of closed-interval B-splines**: if `2 ≤ p`, `IsClampedKnotVector`, and
every interior knot has multiplicity at most `p - 1`, then `BSpline.clampedZBasis t p N i` is
`ContDiffOn ℝ 1` on `Set.Icc a b`. -/
theorem contDiffOn_clampedZBasis {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (hp : 2 ≤ p) (ht : IsClampedKnotVector t p N a b)
    (hmult : ∀ τ ∈ Set.Ioo a b, knotMult t 1 ((N : ℤ) - (p : ℤ) - 1) τ ≤ p - 1) (i : ℤ) :
    ContDiffOn ℝ 1 (clampedZBasis t p N i) (Set.Icc a b) := by
  have hu := uniqueDiffOn_Icc ht.lt_endpoints
  rw [contDiffOn_one_iff_derivWithin hu]
  refine ⟨fun x hx ↦ (hasDerivWithinAt_Icc_clampedZBasis hp ht hmult i hx).differentiableWithinAt,
    ?_⟩
  refine (continuousOn_clampedZBasisDeriv hp ht hmult i).congr fun x hx ↦ ?_
  exact (hasDerivWithinAt_Icc_clampedZBasis hp ht hmult i hx).derivWithin (hu x hx)

/-- **Interval gluing for $C^1$ functions**: if `a < b < c`, `f` is `ContDiffOn ℝ 1` on `[a, b]`
and on `[b, c]`, and its left and right within-interval derivatives agree at `b`, then `f` is
`ContDiffOn ℝ 1` on `[a, c]`. -/
theorem contDiffOn_Icc_union_of_derivWithin_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (hf₁ : ContDiffOn ℝ 1 f (Set.Icc a b)) (hf₂ : ContDiffOn ℝ 1 f (Set.Icc b c))
    (hd : derivWithin f (Set.Icc a b) b = derivWithin f (Set.Icc b c) b) :
    ContDiffOn ℝ 1 f (Set.Icc a c) := by
  have hac : a < c := hab.trans hbc
  have hu₁ := uniqueDiffOn_Icc hab
  have hu₂ := uniqueDiffOn_Icc hbc
  have hu := uniqueDiffOn_Icc hac
  rw [contDiffOn_one_iff_derivWithin hu₁] at hf₁
  rw [contDiffOn_one_iff_derivWithin hu₂] at hf₂
  rw [contDiffOn_one_iff_derivWithin hu]
  have hhas : ∀ x ∈ Set.Icc a c, HasDerivWithinAt f
      (if x ≤ b then derivWithin f (Set.Icc a b) x else derivWithin f (Set.Icc b c) x)
      (Set.Icc a c) x := by
    intro x hx
    rcases lt_trichotomy x b with hxb | hxb | hbx
    · rw [ite_eq_left hxb.le]
      have hx₁ : x ∈ Set.Icc a b := ⟨hx.1, hxb.le⟩
      have hnhd : Set.Icc a b ∈ nhdsWithin x (Set.Icc a c) := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hxb)] with y hy1 hy2
        exact ⟨hy1.1, hy2.le⟩
      exact (((hf₁.1 x hx₁).hasDerivWithinAt).mono_of_mem_nhdsWithin hnhd)
    · rw [ite_eq_left hxb.le]
      have h1 : HasDerivWithinAt f (derivWithin f (Set.Icc a b) b) (Set.Icc a b) b :=
        (hf₁.1 b ⟨hab.le, le_rfl⟩).hasDerivWithinAt
      have h2 : HasDerivWithinAt f (derivWithin f (Set.Icc a b) b) (Set.Icc b c) b := by
        rw [hd]; exact (hf₂.1 b ⟨le_rfl, hbc.le⟩).hasDerivWithinAt
      simpa [hxb, Set.Icc_union_Icc_eq_Icc hab.le hbc.le] using h1.union h2
    · rw [ite_eq_right (not_le.mpr hbx)]
      have hx₂ : x ∈ Set.Icc b c := ⟨hbx.le, hx.2⟩
      have hnhd : Set.Icc b c ∈ nhdsWithin x (Set.Icc a c) := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hbx)] with y hy1 hy2
        exact ⟨hy2.le, hy1.2⟩
      exact (((hf₂.1 x hx₂).hasDerivWithinAt).mono_of_mem_nhdsWithin hnhd)
  refine ⟨fun x hx ↦ (hhas x hx).differentiableWithinAt, ?_⟩
  have hcont₁ : ContinuousOn (fun x ↦ if x ≤ b then derivWithin f (Set.Icc a b) x
      else derivWithin f (Set.Icc b c) x) (Set.Icc a b) :=
    hf₁.2.congr fun x hx ↦ ite_eq_left hx.2
  have hcont₂ : ContinuousOn (fun x ↦ if x ≤ b then derivWithin f (Set.Icc a b) x
      else derivWithin f (Set.Icc b c) x) (Set.Icc b c) :=
    hf₂.2.congr fun x hx ↦ by
      by_cases h : x ≤ b
      · rw [ite_eq_left h, show x = b by exact le_antisymm h hx.1, hd]
      · rw [ite_eq_right h]
  have hcont := hcont₁.union_of_isClosed hcont₂ isClosed_Icc isClosed_Icc
  rw [Set.Icc_union_Icc_eq_Icc hab.le hbc.le] at hcont
  exact hcont.congr fun x hx ↦ (hhas x hx).derivWithin (hu x hx)

/-! ### 3. Closed-Interval Linear Independence, NURBS Smoothness, and Endpoint Derivatives -/

/-- **Closed-interval linear independence of clamped B-splines**: if any linear combination of
`BSpline.clampedZBasis t p N i` vanishes on `Set.Icc a b`, every coefficient vanishes. -/
theorem eq_zero_of_sum_clampedZBasis_eq_zero_on_Icc {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : IsClampedKnotVector t p N a b)
    (hsupp : ∀ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), t (i - 1) < t (i + (p : ℤ)))
    (c : ℤ → ℝ)
    (hsum : ∀ x ∈ Set.Icc a b,
      ∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), c i * clampedZBasis t p N i x = 0) :
    ∀ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), c i = 0 := by
  refine eq_zero_of_sum_zBasis_clamped_eq_zero ht hsupp c fun x hx ↦ ?_
  calc
    ∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), c i * zBasis t p i x =
        ∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), c i * clampedZBasis t p N i x :=
      Finset.sum_congr rfl fun i _ ↦ by rw [clampedZBasis_eq_zBasis_of_mem_Ico ht i hx]
    _ = 0 := hsum x (Set.Ico_subset_Icc_self hx)

/-- Bundled `LinearIndependent` of `BSpline.clampedZBasis` restricted to `Set.Icc a b`. -/
theorem linearIndependent_clampedZBasis_on_Icc {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : IsClampedKnotVector t p N a b)
    (hsupp : ∀ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), t (i - 1) < t (i + (p : ℤ))) :
    LinearIndependent ℝ (fun i : Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)) ↦
      Set.domRestrict (Set.Icc a b) (clampedZBasis t p N i.1)) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro g hg
  let c : ℤ → ℝ := fun i ↦
    if hi : i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)) then g ⟨i, hi⟩ else 0
  have hc : ∀ j : Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), c j.1 = g j := fun j ↦ by
    have hj := j.2; dsimp only [c]; split_ifs; rfl
  have hzero := eq_zero_of_sum_clampedZBasis_eq_zero_on_Icc ht hsupp c fun x hx ↦ by
    have hx' := congr_fun hg ⟨x, hx⟩
    simp only [Finset.sum_apply, Pi.smul_apply, Set.domRestrict_apply, smul_eq_mul,
      Pi.zero_apply] at hx'
    rw [← hx', ← Finset.sum_attach (Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)))]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [hc i]
  intro i; have hi := hzero i.1 i.2; rwa [hc i] at hi

end BSpline

namespace NURBS

/-- Left-continuous closed-interval NURBS weight denominator on `[t 0, t N]`. -/
@[expose] noncomputable def clampedWeightDenomClosed (t w : ℤ → ℝ) (p N : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), w i * BSpline.clampedZBasis t p N i x

theorem clampedWeightDenomClosed_def (t w : ℤ → ℝ) (p N : ℕ) :
    clampedWeightDenomClosed t w p N = fun x ↦
      ∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)),
        w i * BSpline.clampedZBasis t p N i x := rfl

@[simp, grind =]
theorem clampedWeightDenomClosed_apply (t w : ℤ → ℝ) (p N : ℕ) (x : ℝ) :
    clampedWeightDenomClosed t w p N x =
      ∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)),
        w i * BSpline.clampedZBasis t p N i x := rfl

/-- Left-continuous closed-interval clamped NURBS basis function on `[t 0, t N]`. -/
@[expose] noncomputable def clampedBasisClosed (t w : ℤ → ℝ) (p N : ℕ) (i : ℤ) (x : ℝ) : ℝ :=
  (w i * BSpline.clampedZBasis t p N i x) / clampedWeightDenomClosed t w p N x

theorem clampedBasisClosed_def (t w : ℤ → ℝ) (p N : ℕ) (i : ℤ) :
    clampedBasisClosed t w p N i = fun x ↦
      (w i * BSpline.clampedZBasis t p N i x) / clampedWeightDenomClosed t w p N x := rfl

@[simp, grind =]
theorem clampedBasisClosed_apply (t w : ℤ → ℝ) (p N : ℕ) (i : ℤ) (x : ℝ) :
    clampedBasisClosed t w p N i x =
      (w i * BSpline.clampedZBasis t p N i x) / clampedWeightDenomClosed t w p N x := rfl

/-- Closed-interval derivative of `NURBS.clampedWeightDenomClosed` on `[t 0, t N]`. -/
@[expose] noncomputable def clampedWeightDenomClosedDeriv (t w : ℤ → ℝ) (p N : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), w i * BSpline.clampedZBasisDeriv t p N i x

theorem clampedWeightDenomClosedDeriv_def (t w : ℤ → ℝ) (p N : ℕ) :
    clampedWeightDenomClosedDeriv t w p N = fun x ↦
      ∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)),
        w i * BSpline.clampedZBasisDeriv t p N i x := rfl

@[simp, grind =]
theorem clampedWeightDenomClosedDeriv_apply (t w : ℤ → ℝ) (p N : ℕ) (x : ℝ) :
    clampedWeightDenomClosedDeriv t w p N x =
      ∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)),
        w i * BSpline.clampedZBasisDeriv t p N i x := rfl

/-- Quotient-rule closed-interval derivative of `NURBS.clampedBasisClosed` on `[t 0, t N]`. -/
@[expose] noncomputable def clampedBasisClosedDeriv (t w : ℤ → ℝ) (p N : ℕ) (i : ℤ) (x : ℝ) : ℝ :=
  (w i * BSpline.clampedZBasisDeriv t p N i x * clampedWeightDenomClosed t w p N x -
    w i * BSpline.clampedZBasis t p N i x * clampedWeightDenomClosedDeriv t w p N x) /
    (clampedWeightDenomClosed t w p N x) ^ 2

theorem clampedBasisClosedDeriv_def (t w : ℤ → ℝ) (p N : ℕ) (i : ℤ) :
    clampedBasisClosedDeriv t w p N i = fun x ↦
      (w i * BSpline.clampedZBasisDeriv t p N i x * clampedWeightDenomClosed t w p N x -
        w i * BSpline.clampedZBasis t p N i x * clampedWeightDenomClosedDeriv t w p N x) /
        (clampedWeightDenomClosed t w p N x) ^ 2 := rfl

@[simp, grind =]
theorem clampedBasisClosedDeriv_apply (t w : ℤ → ℝ) (p N : ℕ) (i : ℤ) (x : ℝ) :
    clampedBasisClosedDeriv t w p N i x =
      (w i * BSpline.clampedZBasisDeriv t p N i x * clampedWeightDenomClosed t w p N x -
        w i * BSpline.clampedZBasis t p N i x * clampedWeightDenomClosedDeriv t w p N x) /
        (clampedWeightDenomClosed t w p N x) ^ 2 := rfl

theorem clampedWeightDenomClosed_eq_of_mem_Ico {t w : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : BSpline.IsClampedKnotVector t p N a b) {x : ℝ} (hx : x ∈ Set.Ico a b) :
    clampedWeightDenomClosed t w p N x = clampedWeightDenom t w p N x :=
  Finset.sum_congr rfl fun i _ ↦ by
    rw [BSpline.clampedZBasis_eq_zBasis_of_mem_Ico ht i hx]

theorem clampedBasisClosed_eq_of_mem_Ico {t w : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : BSpline.IsClampedKnotVector t p N a b) (i : ℤ) {x : ℝ} (hx : x ∈ Set.Ico a b) :
    clampedBasisClosed t w p N i x = clampedBasis t w p N i x := by
  rw [clampedBasisClosed_apply, clampedBasis_apply,
    BSpline.clampedZBasis_eq_zBasis_of_mem_Ico ht i hx,
    clampedWeightDenomClosed_eq_of_mem_Ico ht hx]

theorem clampedWeightDenomClosed_right_eq {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : BSpline.IsClampedKnotVector t p N a b) (w : ℤ → ℝ) :
    clampedWeightDenomClosed t w p N b = w ((N : ℤ) - (p : ℤ)) := by
  rw [clampedWeightDenomClosed_apply]
  have hmem : (N : ℤ) - (p : ℤ) ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)) :=
    Finset.mem_Icc.mpr ⟨by have := ht.add_one_le; omega, le_rfl⟩
  rw [← Finset.add_sum_erase _ _ hmem, BSpline.clampedZBasis_right_eq ht, ite_eq_left rfl,
    mul_one, Finset.sum_eq_zero fun j hj ↦ by
      rw [BSpline.clampedZBasis_right_eq ht, ite_eq_right (Finset.mem_erase.mp hj).1, mul_zero],
    add_zero]

theorem clampedWeightDenomClosed_left_eq {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : BSpline.IsClampedKnotVector t p N a b) (w : ℤ → ℝ) :
    clampedWeightDenomClosed t w p N a = w (1 - (p : ℤ)) := by
  rw [clampedWeightDenomClosed_eq_of_mem_Ico ht ⟨le_rfl, ht.lt_endpoints⟩]
  exact clampedWeightDenom_left_eq ht w

/-- Strict positivity of `NURBS.clampedWeightDenomClosed` on the closed interval `Set.Icc a b`. -/
theorem clampedWeightDenomClosed_pos_on_Icc {t w : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : BSpline.IsClampedKnotVector t p N a b)
    (hw : ∀ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), 0 < w i)
    {x : ℝ} (hx : x ∈ Set.Icc a b) : 0 < clampedWeightDenomClosed t w p N x := by
  rcases eq_or_lt_of_le hx.2 with rfl | hxb
  · rw [clampedWeightDenomClosed_right_eq ht w]
    exact hw _ (Finset.mem_Icc.mpr ⟨by have := ht.add_one_le; omega, le_rfl⟩)
  · rw [clampedWeightDenomClosed_eq_of_mem_Ico ht ⟨hx.1, hxb⟩]
    exact clampedWeightDenom_pos ht hw ⟨hx.1, hxb⟩

/-- Nonnegativity of `NURBS.clampedBasisClosed` on `Set.Icc a b`. -/
theorem clampedBasisClosed_nonneg {t w : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : BSpline.IsClampedKnotVector t p N a b)
    (hw : ∀ j ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), 0 < w j)
    (i : ℤ) {x : ℝ} (hx : x ∈ Set.Icc a b) : 0 ≤ clampedBasisClosed t w p N i x := by
  by_cases hi : i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ))
  · exact div_nonneg (mul_nonneg (hw i hi).le (BSpline.clampedZBasis_nonneg ht.monotone p N i x))
      (clampedWeightDenomClosed_pos_on_Icc ht hw hx).le
  · rw [clampedBasisClosed_apply, BSpline.clampedZBasis_eq_zero_of_notMem_Icc ht hi hx,
      mul_zero, zero_div]

/-- Upper bound `NURBS.clampedBasisClosed ≤ 1` on `Set.Icc a b`. -/
theorem clampedBasisClosed_le_one {t w : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : BSpline.IsClampedKnotVector t p N a b)
    (hw : ∀ j ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), 0 < w j)
    (i : ℤ) {x : ℝ} (hx : x ∈ Set.Icc a b) : clampedBasisClosed t w p N i x ≤ 1 := by
  rcases eq_or_lt_of_le hx.2 with rfl | hxb
  · rw [clampedBasisClosed_apply, clampedWeightDenomClosed_right_eq ht w,
      BSpline.clampedZBasis_right_eq ht]
    split_ifs with hi
    · rw [hi, mul_one, div_self (ne_of_gt (hw _ (Finset.mem_Icc.mpr
        ⟨by have := ht.add_one_le; omega, le_rfl⟩)))]
    · rw [mul_zero, zero_div]; exact zero_le_one
  · rw [clampedBasisClosed_eq_of_mem_Ico ht i ⟨hx.1, hxb⟩]
    exact clampedBasis_le_one ht (fun j hj ↦ (hw j hj).le) i ⟨hx.1, hxb⟩

/-- **Closed-interval partition of unity** for `NURBS.clampedBasisClosed` on `Set.Icc a b`. -/
theorem sum_clampedBasisClosed_eq_one {t w : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : BSpline.IsClampedKnotVector t p N a b)
    (hw : ∀ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), 0 < w i)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), clampedBasisClosed t w p N i x = 1 := by
  simp_rw [clampedBasisClosed_apply, ← Finset.sum_div, ← clampedWeightDenomClosed_apply]
  exact div_self (ne_of_gt (clampedWeightDenomClosed_pos_on_Icc ht hw hx))

/-- Left-endpoint Kronecker-delta evaluation of `NURBS.clampedBasisClosed`. -/
theorem clampedBasisClosed_left_eq {t w : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : BSpline.IsClampedKnotVector t p N a b) (hw : w (1 - (p : ℤ)) ≠ 0) (i : ℤ) :
    clampedBasisClosed t w p N i a = if i = 1 - (p : ℤ) then 1 else 0 := by
  rw [clampedBasisClosed_eq_of_mem_Ico ht i ⟨le_rfl, ht.lt_endpoints⟩]
  exact clampedBasis_left_eq ht hw i

/-- Right-endpoint Kronecker-delta evaluation of `NURBS.clampedBasisClosed`. -/
theorem clampedBasisClosed_right_eq {t w : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : BSpline.IsClampedKnotVector t p N a b) (hw : w ((N : ℤ) - (p : ℤ)) ≠ 0) (i : ℤ) :
    clampedBasisClosed t w p N i b = if i = (N : ℤ) - (p : ℤ) then 1 else 0 := by
  rw [clampedBasisClosed_apply, clampedWeightDenomClosed_right_eq ht w,
    BSpline.clampedZBasis_right_eq ht]
  split_ifs with hi
  · rw [hi, mul_one, div_self hw]
  · rw [mul_zero, zero_div]

/-- Closed-interval support inclusion for `NURBS.clampedBasisClosed`. -/
theorem support_clampedBasisClosed_subset_Icc {t w : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : BSpline.IsClampedKnotVector t p N a b) (i : ℤ) :
    Function.support (clampedBasisClosed t w p N i) ⊆ Set.Icc (t (i - 1)) (t (i + (p : ℤ))) := by
  intro x hx; rw [Function.mem_support, clampedBasisClosed_apply] at hx
  refine BSpline.support_clampedZBasis_subset_Icc ht i ?_
  rw [Function.mem_support]; intro hz; apply hx; rw [hz, mul_zero, zero_div]

/-- Quotient-rule closed-interval differentiability of `NURBS.clampedWeightDenomClosed`. -/
theorem hasDerivWithinAt_Icc_clampedWeightDenomClosed {t w : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (hp : 2 ≤ p) (ht : BSpline.IsClampedKnotVector t p N a b)
    (hmult : ∀ τ ∈ Set.Ioo a b, BSpline.knotMult t 1 ((N : ℤ) - (p : ℤ) - 1) τ ≤ p - 1)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    HasDerivWithinAt (clampedWeightDenomClosed t w p N)
      (clampedWeightDenomClosedDeriv t w p N x) (Set.Icc a b) x := by
  rw [show clampedWeightDenomClosed t w p N =
      ∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)),
        fun y ↦ w i * BSpline.clampedZBasis t p N i y by
    ext y; simp [clampedWeightDenomClosed_apply]]
  exact HasDerivWithinAt.sum fun i _ ↦
    (BSpline.hasDerivWithinAt_Icc_clampedZBasis hp ht hmult i hx).const_mul (w i)

/-- Quotient-rule closed-interval differentiability of `NURBS.clampedBasisClosed`. -/
theorem hasDerivWithinAt_Icc_clampedBasisClosed {t w : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (hp : 2 ≤ p) (ht : BSpline.IsClampedKnotVector t p N a b)
    (hmult : ∀ τ ∈ Set.Ioo a b, BSpline.knotMult t 1 ((N : ℤ) - (p : ℤ) - 1) τ ≤ p - 1)
    (hw : ∀ j ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), 0 < w j)
    (i : ℤ) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    HasDerivWithinAt (clampedBasisClosed t w p N i)
      (clampedBasisClosedDeriv t w p N i x) (Set.Icc a b) x :=
  ((BSpline.hasDerivWithinAt_Icc_clampedZBasis hp ht hmult i hx).const_mul (w i)).div
    (hasDerivWithinAt_Icc_clampedWeightDenomClosed hp ht hmult hx)
    (ne_of_gt (clampedWeightDenomClosed_pos_on_Icc ht hw hx))

/-- Continuity of `NURBS.clampedWeightDenomClosedDeriv` on `Set.Icc a b`. -/
theorem continuousOn_clampedWeightDenomClosedDeriv {t w : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (hp : 2 ≤ p) (ht : BSpline.IsClampedKnotVector t p N a b)
    (hmult : ∀ τ ∈ Set.Ioo a b, BSpline.knotMult t 1 ((N : ℤ) - (p : ℤ) - 1) τ ≤ p - 1) :
    ContinuousOn (clampedWeightDenomClosedDeriv t w p N) (Set.Icc a b) := by
  rw [show clampedWeightDenomClosedDeriv t w p N =
      fun y ↦ ∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)),
        w i * BSpline.clampedZBasisDeriv t p N i y by
    ext y; simp [clampedWeightDenomClosedDeriv_apply]]
  exact continuousOn_finsetSum _ fun i _ ↦
    continuousOn_const.mul (BSpline.continuousOn_clampedZBasisDeriv hp ht hmult i)

/-- **Global $C^1$ smoothness of closed-interval NURBS**: for `2 ≤ p`, `IsClampedKnotVector`,
positive weights, and interior knot multiplicities at most `p - 1`, `NURBS.clampedBasisClosed` is
`ContDiffOn ℝ 1` on `Set.Icc a b`. -/
theorem contDiffOn_clampedBasisClosed {t w : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (hp : 2 ≤ p) (ht : BSpline.IsClampedKnotVector t p N a b)
    (hmult : ∀ τ ∈ Set.Ioo a b, BSpline.knotMult t 1 ((N : ℤ) - (p : ℤ) - 1) τ ≤ p - 1)
    (hw : ∀ j ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), 0 < w j) (i : ℤ) :
    ContDiffOn ℝ 1 (clampedBasisClosed t w p N i) (Set.Icc a b) := by
  have hu := uniqueDiffOn_Icc ht.lt_endpoints
  rw [contDiffOn_one_iff_derivWithin hu]
  refine ⟨fun x hx ↦
    (hasDerivWithinAt_Icc_clampedBasisClosed hp ht hmult hw i hx).differentiableWithinAt,
    ?_⟩
  have hcontW : ContinuousOn (clampedWeightDenomClosed t w p N) (Set.Icc a b) :=
    continuousOn_finsetSum _ fun j _ ↦ continuousOn_const.mul
      ((BSpline.contDiffOn_clampedZBasis hp ht hmult j).continuousOn)
  have hcontN : ContinuousOn (fun y ↦ w i * BSpline.clampedZBasis t p N i y) (Set.Icc a b) :=
    continuousOn_const.mul (BSpline.contDiffOn_clampedZBasis hp ht hmult i).continuousOn
  have hcontD : ContinuousOn (clampedBasisClosedDeriv t w p N i) (Set.Icc a b) := by
    simp_rw [clampedBasisClosedDeriv_def]
    exact (((continuousOn_const.mul (BSpline.continuousOn_clampedZBasisDeriv hp ht hmult i)).mul
        hcontW).sub (hcontN.mul (continuousOn_clampedWeightDenomClosedDeriv hp ht hmult))).div
      (hcontW.pow 2) fun x hx ↦
        pow_ne_zero 2 (ne_of_gt (clampedWeightDenomClosed_pos_on_Icc ht hw hx))
  exact hcontD.congr fun x hx ↦
    (hasDerivWithinAt_Icc_clampedBasisClosed hp ht hmult hw i hx).derivWithin (hu x hx)

/-! #### Piegl–Tiller Endpoint Derivative Formulas -/

private lemma clampedZBasisDeriv_left_eq {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (hp : 1 ≤ p) (ht : BSpline.IsClampedKnotVector t p N a b) (i : ℤ) :
    BSpline.clampedZBasisDeriv t p N i a =
      if i = 1 - (p : ℤ) then -((p : ℝ) / (t 1 - a))
      else if i = 2 - (p : ℤ) then (p : ℝ) / (t 1 - a)
      else 0 := by
  rw [BSpline.clampedZBasisDeriv_eq_zBasisDeriv_of_mem_Ico ht i ⟨le_rfl, ht.lt_endpoints⟩,
    BSpline.zBasisDeriv_apply]
  have hp1 : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by norm_cast; omega
  have hpm1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
  rw [hp1]
  have hN : 1 ≤ N - 1 := by have := ht.add_one_le; omega
  have ht' : BSpline.IsClampedKnotVector t (p - 1) (N - 1) a b := by
    refine ⟨by have := ht.add_one_le; omega, ht.lt_endpoints, ht.monotone,
      fun k hk ↦ ht.left_clamped (Finset.mem_Icc.mpr ⟨by rw [Finset.mem_Icc] at hk; omega,
        (Finset.mem_Icc.mp hk).2⟩), ht.lt_one, ?_, fun k hk ↦ ht.right_clamped
        (Finset.mem_Icc.mpr
          ⟨by rw [Finset.mem_Icc] at hk; omega, by rw [Finset.mem_Icc] at hk; omega⟩)⟩
    rw [show ((N - 1 : ℕ) : ℤ) - ((p - 1 : ℕ) : ℤ) - 1 = (N : ℤ) - (p : ℤ) - 1 by
      have := ht.add_one_le; omega]
    exact ht.sub_one_lt
  have eval_pred : ∀ j : ℤ, BSpline.zBasis t (p - 1) j a =
      if j = 2 - (p : ℤ) then 1 else 0 := fun j ↦ by
    have hidx : 1 - ((p - 1 : ℕ) : ℤ) = 2 - (p : ℤ) := by omega
    split_ifs with hj
    · rw [hj, ← hidx]; exact BSpline.zBasis_clamped_left_endpoint ht'
    · exact BSpline.zBasis_clamped_left_endpoint_eq_zero_of_ne ht' (by omega)
  rw [eval_pred i, eval_pred (i + 1)]
  by_cases h1 : i = 1 - (p : ℤ)
  · have h2 : i ≠ 2 - (p : ℤ) := by omega
    have h3 : i + 1 = 2 - (p : ℤ) := by omega
    have h4 : i + ((p - 1 : ℕ) : ℤ) + 1 = 1 := by rw [hpm1]; omega
    have h5 : t i = a := ht.left_clamped (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    simp only [ite_eq_left h1, ite_eq_right h2, ite_eq_left h3, h4, h5]; ring
  · by_cases h2 : i = 2 - (p : ℤ)
    · have h3 : i + 1 ≠ 2 - (p : ℤ) := by omega
      have h4 : i + ((p - 1 : ℕ) : ℤ) = 1 := by rw [hpm1]; omega
      have h5 : t (i - 1) = a := ht.left_clamped (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      simp only [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, h4, h5]; ring
    · have h3 : i + 1 ≠ 2 - (p : ℤ) := by omega
      simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]; ring

/-- Piegl–Tiller left-endpoint derivative of `NURBS.clampedBasisClosed` at `a`. -/
theorem clampedBasisClosedDeriv_left_eq {t w : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (hp : 1 ≤ p) (ht : BSpline.IsClampedKnotVector t p N a b)
    (hw1 : w (1 - (p : ℤ)) ≠ 0) (i : ℤ) :
    clampedBasisClosedDeriv t w p N i a =
      if i = 1 - (p : ℤ) then -((p : ℝ) / (t 1 - a)) * (w (2 - (p : ℤ)) / w (1 - (p : ℤ)))
      else if i = 2 - (p : ℤ) then ((p : ℝ) / (t 1 - a)) * (w (2 - (p : ℤ)) / w (1 - (p : ℤ)))
      else 0 := by
  have hpN := ht.add_one_le
  have hmem1 : 1 - (p : ℤ) ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)) :=
    Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hmem2 : 2 - (p : ℤ) ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hW : clampedWeightDenomClosed t w p N a = w (1 - (p : ℤ)) :=
    clampedWeightDenomClosed_left_eq ht w
  have hWd : clampedWeightDenomClosedDeriv t w p N a =
      ((p : ℝ) / (t 1 - a)) * (w (2 - (p : ℤ)) - w (1 - (p : ℤ))) := by
    rw [clampedWeightDenomClosedDeriv_apply]
    have hsum : ∑ j ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)),
          w j * BSpline.clampedZBasisDeriv t p N j a =
        w (1 - (p : ℤ)) * (-((p : ℝ) / (t 1 - a))) +
          w (2 - (p : ℤ)) * ((p : ℝ) / (t 1 - a)) := by
      rw [← Finset.add_sum_erase _ _ hmem1,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, hmem2⟩),
        clampedZBasisDeriv_left_eq hp ht, ite_eq_left rfl,
        clampedZBasisDeriv_left_eq hp ht, ite_eq_right (by omega), ite_eq_left rfl,
        Finset.sum_eq_zero fun j hj ↦ by
          have hj1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          have hj2 := (Finset.mem_erase.mp hj).1
          rw [clampedZBasisDeriv_left_eq hp ht, ite_eq_right hj1, ite_eq_right hj2, mul_zero],
        add_zero]
    rw [hsum]; ring
  rw [clampedBasisClosedDeriv_apply, hW, hWd,
    BSpline.clampedZBasis_left_eq ht, clampedZBasisDeriv_left_eq hp ht]
  split_ifs with h1 h2
  · rw [h1]; field_simp; ring
  · rw [h2]; field_simp; ring
  · simp

/-- Piegl–Tiller right-endpoint derivative of `NURBS.clampedBasisClosed` at `b`. -/
theorem clampedBasisClosedDeriv_right_eq {t w : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (hp : 1 ≤ p) (ht : BSpline.IsClampedKnotVector t p N a b)
    (hwN : w ((N : ℤ) - (p : ℤ)) ≠ 0) (i : ℤ) :
    clampedBasisClosedDeriv t w p N i b =
      if i = (N : ℤ) - (p : ℤ) - 1 then
        -((p : ℝ) / (b - t ((N : ℤ) - (p : ℤ) - 1))) *
          (w ((N : ℤ) - (p : ℤ) - 1) / w ((N : ℤ) - (p : ℤ)))
      else if i = (N : ℤ) - (p : ℤ) then
        ((p : ℝ) / (b - t ((N : ℤ) - (p : ℤ) - 1))) *
          (w ((N : ℤ) - (p : ℤ) - 1) / w ((N : ℤ) - (p : ℤ)))
      else 0 := by
  have hpN := ht.add_one_le
  have hmem1 : (N : ℤ) - (p : ℤ) - 1 ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hmem2 : (N : ℤ) - (p : ℤ) ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)) :=
    Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hlt : t 0 < t (N : ℤ) := by rw [ht.eval_zero, ht.eval_N]; exact ht.lt_endpoints
  have hW : clampedWeightDenomClosed t w p N b = w ((N : ℤ) - (p : ℤ)) :=
    clampedWeightDenomClosed_right_eq ht w
  have hWd : clampedWeightDenomClosedDeriv t w p N b =
      ((p : ℝ) / (b - t ((N : ℤ) - (p : ℤ) - 1))) *
        (w ((N : ℤ) - (p : ℤ)) - w ((N : ℤ) - (p : ℤ) - 1)) := by
    rw [clampedWeightDenomClosedDeriv_apply, ← Finset.add_sum_erase _ _ hmem1,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, hmem2⟩),
      BSpline.clampedZBasisDeriv_apply, ite_eq_left ⟨ht.eval_N.symm, hlt⟩, ite_eq_left rfl,
      BSpline.clampedZBasisDeriv_apply, ite_eq_left ⟨ht.eval_N.symm, hlt⟩, ite_eq_right (by omega),
      ite_eq_left rfl, Finset.sum_eq_zero fun j hj ↦ by
        have hj1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hj2 := (Finset.mem_erase.mp hj).1
        rw [BSpline.clampedZBasisDeriv_apply, ite_eq_left ⟨ht.eval_N.symm, hlt⟩,
          ite_eq_right hj1, ite_eq_right hj2, mul_zero],
      add_zero, ht.eval_N]
    ring
  rw [clampedBasisClosedDeriv_apply, hW, hWd, BSpline.clampedZBasis_right_eq ht,
    BSpline.clampedZBasisDeriv_apply, ite_eq_left ⟨ht.eval_N.symm, hlt⟩, ht.eval_N]
  by_cases h1 : i = (N : ℤ) - (p : ℤ) - 1
  · have hne : (N : ℤ) - (p : ℤ) - 1 ≠ (N : ℤ) - (p : ℤ) := by omega
    rw [h1]; simp only [hne, ↓reduceIte]; field_simp; ring
  · by_cases h2 : i = (N : ℤ) - (p : ℤ)
    · have hne : (N : ℤ) - (p : ℤ) ≠ (N : ℤ) - (p : ℤ) - 1 := by omega
      rw [h2]; simp only [hne, ↓reduceIte]; field_simp; ring
    · simp only [ite_eq_right h1, ite_eq_right h2]; simp

/-- **Piegl–Tiller left-endpoint value and derivative** for any vector-valued closed-interval
clamped NURBS curve `f(x) = ∑ i, clampedBasisClosed t w p N i x • c i`. -/
theorem clampedBasisClosed_linearComb_hasDerivWithinAt_left {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {t w : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (hp : 2 ≤ p) (ht : BSpline.IsClampedKnotVector t p N a b)
    (hmult : ∀ τ ∈ Set.Ioo a b, BSpline.knotMult t 1 ((N : ℤ) - (p : ℤ) - 1) τ ≤ p - 1)
    (hw : ∀ j ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), 0 < w j) (c : ℤ → E) :
    let f : ℝ → E := fun x ↦
      ∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), clampedBasisClosed t w p N i x • c i
    f a = c (1 - (p : ℤ)) ∧
      HasDerivWithinAt f
        ((((p : ℝ) / (t 1 - a)) * (w (2 - (p : ℤ)) / w (1 - (p : ℤ)))) •
          (c (2 - (p : ℤ)) - c (1 - (p : ℤ))))
        (Set.Icc a b) a := by
  intro f
  have hpN := ht.add_one_le
  have hmem1 : 1 - (p : ℤ) ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)) :=
    Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hmem2 : 2 - (p : ℤ) ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hw1 : w (1 - (p : ℤ)) ≠ 0 := ne_of_gt (hw _ hmem1)
  refine ⟨?_, ?_⟩
  · dsimp only [f]
    rw [Finset.sum_congr rfl fun i _ ↦ congrArg (· • c i) (clampedBasisClosed_left_eq ht hw1 i)]
    rw [← Finset.add_sum_erase _ _ hmem1, ite_eq_left rfl, one_smul,
      Finset.sum_eq_zero fun j hj ↦ by rw [ite_eq_right (Finset.mem_erase.mp hj).1, zero_smul],
      add_zero]
  · have hfun : (∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)),
        fun y ↦ clampedBasisClosed t w p N i y • c i) = f := by
      ext y; simp only [Finset.sum_apply]; rfl
    have hsum : HasDerivWithinAt f
        (∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)),
          clampedBasisClosedDeriv t w p N i a • c i) (Set.Icc a b) a := by
      rw [← hfun]
      exact HasDerivWithinAt.sum fun i _ ↦
        (hasDerivWithinAt_Icc_clampedBasisClosed hp ht hmult hw i
          ⟨le_rfl, ht.lt_endpoints.le⟩).smul_const (c i)
    convert hsum using 1
    rw [← Finset.add_sum_erase _ _ hmem1,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, hmem2⟩),
      clampedBasisClosedDeriv_left_eq (by omega) ht hw1, ite_eq_left rfl,
      clampedBasisClosedDeriv_left_eq (by omega) ht hw1, ite_eq_right (by omega), ite_eq_left rfl,
      Finset.sum_eq_zero fun j hj ↦ by
        have hj1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hj2 := (Finset.mem_erase.mp hj).1
        rw [clampedBasisClosedDeriv_left_eq (by omega) ht hw1, ite_eq_right hj1,
          ite_eq_right hj2, zero_smul],
      add_zero]
    simp only [neg_mul, neg_smul, smul_sub]
    abel

/-- **Piegl–Tiller right-endpoint value and derivative** for any vector-valued closed-interval
clamped NURBS curve `f(x) = ∑ i, clampedBasisClosed t w p N i x • c i`. -/
theorem clampedBasisClosed_linearComb_hasDerivWithinAt_right {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {t w : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (hp : 2 ≤ p) (ht : BSpline.IsClampedKnotVector t p N a b)
    (hmult : ∀ τ ∈ Set.Ioo a b, BSpline.knotMult t 1 ((N : ℤ) - (p : ℤ) - 1) τ ≤ p - 1)
    (hw : ∀ j ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), 0 < w j) (c : ℤ → E) :
    let f : ℝ → E := fun x ↦
      ∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), clampedBasisClosed t w p N i x • c i
    f b = c ((N : ℤ) - (p : ℤ)) ∧
      HasDerivWithinAt f
        ((((p : ℝ) / (b - t ((N : ℤ) - (p : ℤ) - 1))) *
          (w ((N : ℤ) - (p : ℤ) - 1) / w ((N : ℤ) - (p : ℤ)))) •
          (c ((N : ℤ) - (p : ℤ)) - c ((N : ℤ) - (p : ℤ) - 1)))
        (Set.Icc a b) b := by
  intro f
  have hpN := ht.add_one_le
  have hmem1 : (N : ℤ) - (p : ℤ) - 1 ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hmem2 : (N : ℤ) - (p : ℤ) ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)) :=
    Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hwN : w ((N : ℤ) - (p : ℤ)) ≠ 0 := ne_of_gt (hw _ hmem2)
  refine ⟨?_, ?_⟩
  · dsimp only [f]
    rw [Finset.sum_congr rfl fun i _ ↦ congrArg (· • c i) (clampedBasisClosed_right_eq ht hwN i)]
    rw [← Finset.add_sum_erase _ _ hmem2, ite_eq_left rfl, one_smul,
      Finset.sum_eq_zero fun j hj ↦ by rw [ite_eq_right (Finset.mem_erase.mp hj).1, zero_smul],
      add_zero]
  · have hfun : (∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)),
        fun y ↦ clampedBasisClosed t w p N i y • c i) = f := by
      ext y; simp only [Finset.sum_apply]; rfl
    have hsum : HasDerivWithinAt f
        (∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)),
          clampedBasisClosedDeriv t w p N i b • c i) (Set.Icc a b) b := by
      rw [← hfun]
      exact HasDerivWithinAt.sum fun i _ ↦
        (hasDerivWithinAt_Icc_clampedBasisClosed hp ht hmult hw i
          ⟨ht.lt_endpoints.le, le_rfl⟩).smul_const (c i)
    convert hsum using 1
    rw [← Finset.add_sum_erase _ _ hmem1,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, hmem2⟩),
      clampedBasisClosedDeriv_right_eq (by omega) ht hwN, ite_eq_left rfl,
      clampedBasisClosedDeriv_right_eq (by omega) ht hwN, ite_eq_right (by omega), ite_eq_left rfl,
      Finset.sum_eq_zero fun j hj ↦ by
        have hj1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hj2 := (Finset.mem_erase.mp hj).1
        rw [clampedBasisClosedDeriv_right_eq (by omega) ht hwN, ite_eq_right hj1,
          ite_eq_right hj2, zero_smul],
      add_zero]
    simp only [neg_mul, neg_smul, smul_sub]
    abel

/-- **Closed-interval linear independence of clamped NURBS**: if any linear combination of
`NURBS.clampedBasisClosed t w p N i` vanishes on `Set.Icc a b`, every coefficient vanishes. -/
theorem eq_zero_of_sum_clampedBasisClosed_eq_zero_on_Icc {t w : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : BSpline.IsClampedKnotVector t p N a b)
    (hw : ∀ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), 0 < w i)
    (hsupp : ∀ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), t (i - 1) < t (i + (p : ℤ)))
    (c : ℤ → ℝ)
    (hsum : ∀ x ∈ Set.Icc a b,
      ∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)),
        c i * clampedBasisClosed t w p N i x = 0) :
    ∀ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), c i = 0 := by
  refine eq_zero_of_sum_clampedBasis_eq_zero ht hw hsupp c fun x hx ↦ ?_
  calc
    ∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), c i * clampedBasis t w p N i x =
        ∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)),
          c i * clampedBasisClosed t w p N i x :=
      Finset.sum_congr rfl fun i _ ↦ by rw [clampedBasisClosed_eq_of_mem_Ico ht i hx]
    _ = 0 := hsum x (Set.Ico_subset_Icc_self hx)

/-- Bundled `LinearIndependent` of `NURBS.clampedBasisClosed` restricted to `Set.Icc a b`. -/
theorem linearIndependent_clampedBasisClosed_on_Icc {t w : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : BSpline.IsClampedKnotVector t p N a b)
    (hw : ∀ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), 0 < w i)
    (hsupp : ∀ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), t (i - 1) < t (i + (p : ℤ))) :
    LinearIndependent ℝ (fun i : Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)) ↦
      Set.domRestrict (Set.Icc a b) (clampedBasisClosed t w p N i.1)) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro g hg
  let c : ℤ → ℝ := fun i ↦
    if hi : i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)) then g ⟨i, hi⟩ else 0
  have hc : ∀ j : Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), c j.1 = g j := fun j ↦ by
    have hj := j.2; dsimp only [c]; split_ifs; rfl
  have hzero := eq_zero_of_sum_clampedBasisClosed_eq_zero_on_Icc ht hw hsupp c fun x hx ↦ by
    have hx' := congr_fun hg ⟨x, hx⟩
    simp only [Finset.sum_apply, Pi.smul_apply, Set.domRestrict_apply, smul_eq_mul,
      Pi.zero_apply] at hx'
    rw [← hx', ← Finset.sum_attach (Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)))]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [hc i]
  intro i; have hi := hzero i.1 i.2; rwa [hc i] at hi

/-- **Concrete closed-interval quadratic Bézier NURBS witness**: verifies `ContDiffOn ℝ 1` on
`[0, 1]`, endpoint derivative formula at `x = 1`, and linear independence on `[0, 1]`. -/
theorem exists_quadratic_nurbs_smoothness_witness :
    let t := BSpline.bezierKnotVector 0 1
    let w : ℤ → ℝ := fun _ ↦ 1
    (∀ i ∈ Finset.Icc (-1 : ℤ) 1, ContDiffOn ℝ 1 (clampedBasisClosed t w 2 3 i) (Set.Icc 0 1)) ∧
      clampedBasisClosed t w 2 3 1 1 = 1 ∧
      clampedBasisClosedDeriv t w 2 3 1 1 = 2 ∧
      LinearIndependent ℝ (fun i : Finset.Icc (-1 : ℤ) 1 ↦
        Set.domRestrict (Set.Icc 0 1) (clampedBasisClosed t w 2 3 i.1)) := by
  intro t w
  have ht := BSpline.isClampedKnotVector_bezierKnotVector 2 zero_lt_one
  have hmult : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, BSpline.knotMult t 1 ((3 : ℤ) - (2 : ℤ) - 1) τ ≤ 2 - 1 := by
    intro τ _; rw [BSpline.knotMult_apply]; simp
  have hw : ∀ j ∈ Finset.Icc (1 - ((2 : ℕ) : ℤ)) (((3 : ℕ) : ℤ) - ((2 : ℕ) : ℤ)), 0 < w j :=
    fun _ _ ↦ zero_lt_one
  have hsupp : ∀ j ∈ Finset.Icc (1 - ((2 : ℕ) : ℤ)) (((3 : ℕ) : ℤ) - ((2 : ℕ) : ℤ)),
      t (j - 1) < t (j + ((2 : ℕ) : ℤ)) := fun j hj ↦ by
    rw [Finset.mem_Icc] at hj
    have h1 : t (j - 1) = 0 := by simp [t]; omega
    have h2 : t (j + ((2 : ℕ) : ℤ)) = 1 := by simp [t]; omega
    rw [h1, h2]; exact zero_lt_one
  refine ⟨fun i _ ↦ contDiffOn_clampedBasisClosed le_rfl ht hmult hw i, ?_, ?_, ?_⟩
  · rw [clampedBasisClosed_right_eq ht (w := w) (by norm_num [w]) 1]; norm_num
  · rw [clampedBasisClosedDeriv_right_eq (by omega) ht (w := w) (by norm_num [w]) 1]
    simp only [w, BSpline.bezierKnotVector_apply]
    norm_num
  · simpa using linearIndependent_clampedBasisClosed_on_Icc ht hw hsupp

end NURBS
