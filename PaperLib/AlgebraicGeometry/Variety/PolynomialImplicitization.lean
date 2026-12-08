/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Variety.AffineOverField
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.MvPolynomial.ZariskiClosure

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Fintype.Card
import Mathlib.RingTheory.Algebraic.MvPolynomial
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Polynomial Implicitization and Dimension-Drop Vanishing Ideals

This module proves the algebraic polynomial implicitization theorem over an arbitrary field `K`
and derives its geometric consequences for polynomial maps `K^τ → K^σ` when `|τ| < |σ|`, under
standard Lean axioms:

1. **Algebraic relation for low-dimensional parametrizations**
   (`MvPolynomial.exists_nonzero_aeval_eq_zero_of_card_lt`): any polynomial map
   `f : σ → MvPolynomial τ K` with `Fintype.card τ < Fintype.card σ` admits a nonzero
   annihilating polynomial `F ∈ MvPolynomial σ K` satisfying `MvPolynomial.aeval f F = 0`,
   proved by comparing transcendence degrees via `MvPolynomial.trdeg_of_isDomain` and
   `AlgebraicIndependent.lift_cardinalMk_le_trdeg`.
2. **Proper hypersurface containment over infinite fields**
   (`MvPolynomial.range_polyMapEval_subset_zeroLocus`): when `K` is infinite, the image of
   `MvPolynomial.polyMapEval f : (τ → K) → (σ → K)` is contained in the zero locus of a
   nonzero polynomial `F` that does not vanish identically on `σ → K`.
3. **Nontriviality of the vanishing ideal**
   (`MvPolynomial.vanishingIdeal_range_polyMapEval_ne_bot`): over an arbitrary field `K`, the
   vanishing ideal of `Set.range (MvPolynomial.polyMapEval f)` is nonzero whenever
   `Fintype.card τ < Fintype.card σ`.
4. **Sharpness for equal dimensions**
   (`MvPolynomial.vanishingIdeal_range_polyMapEval_X_eq_bot`): over an infinite field `K`, the
   identity polynomial map on `σ → K` has trivial vanishing ideal `⊥`, showing that the strict
   inequality `Fintype.card τ < Fintype.card σ` is necessary.

## Main declarations

* `MvPolynomial.exists_nonzero_aeval_eq_zero_of_card_lt`
* `MvPolynomial.range_polyMapEval_subset_zeroLocus`
* `MvPolynomial.vanishingIdeal_range_polyMapEval_ne_bot`
* `MvPolynomial.vanishingIdeal_range_polyMapEval_X_eq_bot`
-/

public section

namespace MvPolynomial

/-- Any polynomial map `f : σ → MvPolynomial τ K` with `Fintype.card τ < Fintype.card σ`
admits a nonzero polynomial relation `F ∈ MvPolynomial σ K` with `MvPolynomial.aeval f F = 0`. -/
theorem exists_nonzero_aeval_eq_zero_of_card_lt {K : Type*} [Field K] {σ τ : Type*}
    [Fintype σ] [Fintype τ] (hcard : Fintype.card τ < Fintype.card σ)
    (f : σ → MvPolynomial τ K) :
    ∃ F : MvPolynomial σ K, F ≠ 0 ∧ MvPolynomial.aeval f F = 0 := by
  have hnot : ¬ AlgebraicIndependent K f := by
    intro hind
    have hle := hind.lift_cardinalMk_le_trdeg
    rw [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fintype, Cardinal.mk_fintype,
      Cardinal.lift_natCast, Cardinal.lift_lift, Cardinal.lift_natCast,
      Nat.cast_le] at hle
    exact Nat.not_le_of_gt hcard hle
  by_contra! h
  apply hnot
  rw [algebraicIndependent_iff_ker_eq_bot, eq_bot_iff]
  intro F hF
  rw [Ideal.mem_bot]
  by_contra hF_ne
  exact h F hF_ne (RingHom.mem_ker.mp hF)

/-- Over an infinite field `K`, the image of a polynomial map `MvPolynomial.polyMapEval f`
from `τ → K` to `σ → K` with `Fintype.card τ < Fintype.card σ` lies in the zero locus of a
nonzero polynomial `F` that does not vanish identically on `σ → K`. -/
theorem range_polyMapEval_subset_zeroLocus {K : Type*} [Field K] [Infinite K]
    {σ τ : Type*} [Fintype σ] [Fintype τ]
    (hcard : Fintype.card τ < Fintype.card σ) (f : σ → MvPolynomial τ K) :
    ∃ F : MvPolynomial σ K, F ≠ 0 ∧ (∃ x : σ → K, MvPolynomial.eval x F ≠ 0) ∧
      Set.range (MvPolynomial.polyMapEval f : (τ → K) → (σ → K)) ⊆
        MvPolynomial.zeroLocus K (Ideal.span {F}) := by
  obtain ⟨F, hF_ne, hF_aeval⟩ := exists_nonzero_aeval_eq_zero_of_card_lt hcard f
  refine ⟨F, hF_ne, ?_, ?_⟩
  · by_contra! hx
    exact hF_ne (MvPolynomial.funext fun x ↦ by rw [hx x, map_zero])
  · rintro _ ⟨t, rfl⟩
    rw [MvPolynomial.mem_zeroLocus_iff]
    intro p hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    rw [MvPolynomial.aeval_polyMapEval, map_mul, hF_aeval, zero_mul, map_zero]

/-- Over an arbitrary field `K`, the vanishing ideal of the image of a polynomial map
`MvPolynomial.polyMapEval f` from `τ → K` to `σ → K` is nonzero whenever
`Fintype.card τ < Fintype.card σ`. -/
theorem vanishingIdeal_range_polyMapEval_ne_bot {K : Type*} [Field K]
    {σ τ : Type*} [Fintype σ] [Fintype τ]
    (hcard : Fintype.card τ < Fintype.card σ) (f : σ → MvPolynomial τ K) :
    MvPolynomial.vanishingIdeal K
      (Set.range (MvPolynomial.polyMapEval f : (τ → K) → (σ → K))) ≠ ⊥ := by
  obtain ⟨F, hF_ne, hF_aeval⟩ := exists_nonzero_aeval_eq_zero_of_card_lt hcard f
  intro hbot
  have hF_mem :
      F ∈ MvPolynomial.vanishingIdeal K
        (Set.range (MvPolynomial.polyMapEval f : (τ → K) → (σ → K))) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    rintro _ ⟨t, rfl⟩
    rw [MvPolynomial.aeval_polyMapEval, hF_aeval, map_zero]
  rw [hbot, Ideal.mem_bot] at hF_mem
  exact hF_ne hF_mem

/-- Over an infinite field `K`, the identity polynomial map
`MvPolynomial.polyMapEval (MvPolynomial.X : σ → MvPolynomial σ K)` on `σ → K` has trivial
vanishing ideal `⊥`, showing that the strict inequality `Fintype.card τ < Fintype.card σ` in
`MvPolynomial.vanishingIdeal_range_polyMapEval_ne_bot` is necessary. -/
theorem vanishingIdeal_range_polyMapEval_X_eq_bot {K : Type*} [Field K] [Infinite K]
    {σ : Type*} :
    MvPolynomial.vanishingIdeal K
      (Set.range
        (MvPolynomial.polyMapEval (K := K)
          (MvPolynomial.X : σ → MvPolynomial σ K))) =
      ⊥ := by
  have hrange :
      Set.range
        (MvPolynomial.polyMapEval (K := K)
          (MvPolynomial.X : σ → MvPolynomial σ K)) =
        Set.univ := by
    ext x
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    refine ⟨x, ?_⟩
    ext j
    simp [MvPolynomial.polyMapEval_apply]
  rw [hrange, eq_bot_iff]
  intro p hp
  rw [Ideal.mem_bot]
  exact MvPolynomial.funext fun x ↦ by
    simpa using MvPolynomial.mem_vanishingIdeal_iff.mp hp x (Set.mem_univ x)

/-- Polynomial parametrization `t ↦ (t, t^2, t^3)` of the twisted cubic in `ℝ^3`. -/
noncomputable def twistedCubicParam : Fin 3 → MvPolynomial (Fin 1) ℝ
  | 0 => X 0
  | 1 => X 0 ^ 2
  | 2 => X 0 ^ 3

/-- Unfolding equation for `MvPolynomial.twistedCubicParam`. -/
theorem twistedCubicParam_def :
    twistedCubicParam = fun i : Fin 3 ↦ X 0 ^ (i.1 + 1) := by
  ext i
  fin_cases i <;> simp [twistedCubicParam]

/-- Coordinate formula for `MvPolynomial.twistedCubicParam`. -/
@[simp]
theorem twistedCubicParam_apply (i : Fin 3) :
    twistedCubicParam i = X 0 ^ (i.1 + 1) := by
  fin_cases i <;> simp [twistedCubicParam]

/-- Positive implicitization witness for the real twisted cubic: `X 0 ^ 2 - X 1` is nonzero,
lies in the vanishing ideal of the image of `MvPolynomial.twistedCubicParam`, and does not
vanish at `(0, 1, 0)`. -/
theorem witness_twistedCubic_implicitization :
    (X 0 ^ 2 - X 1 : MvPolynomial (Fin 3) ℝ) ≠ 0 ∧
      (X 0 ^ 2 - X 1 : MvPolynomial (Fin 3) ℝ) ∈
        MvPolynomial.vanishingIdeal ℝ
          (Set.range
            (MvPolynomial.polyMapEval twistedCubicParam : (Fin 1 → ℝ) → (Fin 3 → ℝ))) ∧
      MvPolynomial.eval ![(0 : ℝ), 1, 0] (X 0 ^ 2 - X 1 : MvPolynomial (Fin 3) ℝ) ≠ 0 := by
  have hne :
      MvPolynomial.eval ![(0 : ℝ), 1, 0] (X 0 ^ 2 - X 1 : MvPolynomial (Fin 3) ℝ) ≠ 0 := by
    simp [map_sub, map_pow, eval_X]
  refine ⟨fun h ↦ hne (by rw [h, map_zero]), ?_, hne⟩
  rw [MvPolynomial.mem_vanishingIdeal_iff]
  rintro _ ⟨t, rfl⟩
  rw [MvPolynomial.aeval_polyMapEval]
  simp [map_sub, map_pow]

/-- Negative sharpness witness: when `Fintype.card τ = Fintype.card σ`, the vanishing ideal of
the image of a polynomial map need not be nonzero, as shown by the identity map on `ℝ^2`. -/
theorem witness_identity_vanishingIdeal_eq_bot :
    MvPolynomial.vanishingIdeal ℝ
      (Set.range
        (MvPolynomial.polyMapEval (K := ℝ)
          (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℝ))) =
      ⊥ :=
  vanishingIdeal_range_polyMapEval_X_eq_bot

end MvPolynomial
