module

public import PaperLib.NumericalAnalysis.Approximation.BSplineRiesz.Marsden
public import PaperLib.NumericalAnalysis.Approximation.SplineProduct.Closure
public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import PaperLib.NumericalAnalysis.Quadrature.SplineQuasiInterp.Helpers
import PaperLib.NumericalAnalysis.Quadrature.SplineQuasiInterp.LocalWindow

/-!
# Symmetrized Banded Spline Quasi-Interpolation and Superconvergent Quadrature

Develops uniform open B-spline knot grids (`Quadrature.uniformOpenKnotVector`,
`Quadrature.uniformBreakpoint`), the domain-independent symmetrized banded nodal-to-B-spline
quasi-interpolation matrix (`Quadrature.splineQuasiInterpMatrix`) built from mirrored local
Lagrange windows and de Boor–Fix dual functionals, the nodal spline quasi-interpolant
(`Quadrature.nodalSplineQuasiInterp`) with exact degree-`p` polynomial reproduction and genuine
mesh-independent $O(((b - a) / n)^{p + 1})$ $C^{p+1}$ error bounds under standard Lean axioms,
and the induced spline quasi-interpolation quadrature rule (`Quadrature.splineQuasiInterpWeights`,
`Quadrature.splineQuasiInterpQuad`, `Quadrature.splineQuasiInterpUnitRule`) with
reflection-symmetric weights, even-degree `p + 1` polynomial superconvergence, genuine
mesh-independent $O((b - a) ((b - a) / n)^{p + 2})$ error bounds, and sharp witnesses.

## Main declarations

* `Quadrature.uniformBreakpoint`, `Quadrature.uniformOpenKnotVector`,
  `Quadrature.isClampedGrid_uniformOpenKnotVector`, `Quadrature.isOpen_uniformOpenKnotVector`,
  `Quadrature.firstKnot_uniformOpenKnotVector`, `Quadrature.lastKnot_uniformOpenKnotVector`,
  `Quadrature.numBasis_uniformOpenKnotVector`, `Quadrature.expandedKnot_uniformOpenKnotVector`.
* `Quadrature.splineQuasiInterpMatrix`, `Quadrature.splineQuasiInterpMatrix_symm`,
  `Quadrature.splineQuasiInterpMatrix_eq_zero_of_bandwidth`.
* `Quadrature.nodalSplineQuasiInterpCoeff`, `Quadrature.nodalSplineQuasiInterp`,
  `Quadrature.nodalSplineQuasiInterp_mem_splineSpace`,
  `Quadrature.nodalSplineQuasiInterp_eval_poly`, `Quadrature.splineQuasiInterpErrorConst`,
  `Quadrature.abs_sub_nodalSplineQuasiInterp_le_of_contDiffOn`,
  `Quadrature.abs_sub_nodalSplineQuasiInterp_le`,
  `Quadrature.exists_abs_sub_nodalSplineQuasiInterp_le`.
* `Quadrature.splineQuasiInterpWeights`, `Quadrature.splineQuasiInterpQuad`,
  `Quadrature.splineQuasiInterpUnitRule`, `Quadrature.splineQuasiInterpQuad_eq_integral`,
  `Quadrature.splineQuasiInterpWeights_symm`,
  `Quadrature.abs_integral_sub_splineQuasiInterpQuad_le_of_contDiffOn`,
  `Quadrature.abs_integral_sub_splineQuasiInterpQuad_le`,
  `Quadrature.splineQuasiInterpQuad_eval_poly_of_even`,
  `Quadrature.splineQuasiInterpEvenQuadErrorConst`,
  `Quadrature.abs_integral_sub_splineQuasiInterpQuad_le_of_even_of_contDiffOn`,
  `Quadrature.abs_integral_sub_splineQuasiInterpQuad_le_of_even`,
  `Quadrature.splineQuasiInterpQuad_two_two_cube`,
  `Quadrature.splineQuasiInterpQuad_two_two_fourth_pow_ne`.
-/

public section

open Finset Matrix MeasureTheory Polynomial
open scoped BigOperators Matrix Polynomial

namespace Quadrature

open SplineQuasiInterpHelpers

/-! ### 1. Uniform Breakpoints and Uniform Open Knot Vector -/

/-- Uniform breakpoint coordinate `a + (r / n) * (b - a)` on `[a, b]` (taking `a` if `n = 0`). -/
noncomputable def uniformBreakpoint (n : ℕ) (a b : ℝ) (r : Fin (n + 1)) : ℝ :=
  if n = 0 then a else a + (r.val : ℝ) / (n : ℝ) * (b - a)

theorem uniformBreakpoint_def (n : ℕ) (a b : ℝ) :
    uniformBreakpoint n a b =
      fun r ↦ if n = 0 then a else a + (r.val : ℝ) / (n : ℝ) * (b - a) := by rfl

@[simp, grind =]
theorem uniformBreakpoint_apply (n : ℕ) (a b : ℝ) (r : Fin (n + 1)) :
    uniformBreakpoint n a b r =
      if n = 0 then a else a + (r.val : ℝ) / (n : ℝ) * (b - a) := by rfl

/-- Left endpoint identity for `Quadrature.uniformBreakpoint`. -/
theorem uniformBreakpoint_zero (n : ℕ) (a b : ℝ) : uniformBreakpoint n a b 0 = a := by
  simp [uniformBreakpoint_apply]

/-- Right endpoint identity for `Quadrature.uniformBreakpoint` when `1 ≤ n`. -/
theorem uniformBreakpoint_last {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) :
    uniformBreakpoint n a b (Fin.last n) = b := by
  have hne : n ≠ 0 := by omega
  simp only [uniformBreakpoint_apply, hne, ↓reduceIte, Fin.val_last,
    div_self (Nat.cast_ne_zero.mpr hne : (n : ℝ) ≠ 0), one_mul]; ring

/-- Uniform spacing `(b - a) / n` between consecutive breakpoints when `1 ≤ n`. -/
theorem uniformBreakpoint_sub_castSucc {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) (e : Fin n) :
    uniformBreakpoint n a b e.succ - uniformBreakpoint n a b e.castSucc = (b - a) / (n : ℝ) := by
  have hne : n ≠ 0 := by omega
  simp only [uniformBreakpoint_apply, hne, ↓reduceIte, Fin.val_succ, Fin.val_castSucc,
    Nat.cast_add, Nat.cast_one]
  field_simp [Nat.cast_ne_zero.mpr hne]; ring

/-- Every uniform breakpoint lies in `Set.Icc a b` when `a ≤ b`. -/
theorem uniformBreakpoint_mem_Icc (n : ℕ) {a b : ℝ} (hab : a ≤ b) (r : Fin (n + 1)) :
    uniformBreakpoint n a b r ∈ Set.Icc a b := by
  rw [uniformBreakpoint_apply]; split_ifs with hn
  · exact ⟨le_rfl, hab⟩
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have h0 : 0 ≤ (r.val : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg _) hn_pos.le
    have h1 : (r.val : ℝ) / (n : ℝ) ≤ 1 :=
      (div_le_one hn_pos).mpr (by exact_mod_cast Nat.lt_succ_iff.mp r.isLt)
    exact ⟨by nlinarith, by nlinarith⟩

/-- Reflection identity for `Quadrature.uniformBreakpoint` under `Fin.rev` when `1 ≤ n`. -/
theorem uniformBreakpoint_rev {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) (r : Fin (n + 1)) :
    uniformBreakpoint n a b (Fin.rev r) = a + b - uniformBreakpoint n a b r := by
  have hne : n ≠ 0 := by omega
  have hrev : (Fin.rev r).val = n - r.val := by rw [Fin.val_rev]; omega
  simp only [uniformBreakpoint_apply, hne, ↓reduceIte, hrev,
    Nat.cast_sub (Nat.lt_succ_iff.mp r.isLt)]
  field_simp [Nat.cast_ne_zero.mpr hne]; ring

private lemma uniformBreakpoint_eq_affine (n : ℕ) (a b : ℝ) (r : Fin (n + 1)) :
    uniformBreakpoint n a b r = a + equidistantUnitNodes n r * (b - a) := by
  simp only [uniformBreakpoint_apply, equidistantUnitNodes_apply]; split_ifs <;> ring

/-- Uniform open (clamped) knot vector of degree `p` on `[a, b]` with `max n 1` uniform spans,
boundary knot multiplicities `p + 1`, and interior knot multiplicities `1`. -/
noncomputable def uniformOpenKnotVector (n p : ℕ) (a b : ℝ) : BSpline.KnotVector where
  numIntervals := max n 1
  knot i := a + (i.val : ℝ) / (max n 1 : ℝ) * (b - a)
  mult i := if i.val = 0 ∨ i.val = max n 1 then p + 1 else 1
  degree := p

theorem uniformOpenKnotVector_def (n p : ℕ) (a b : ℝ) :
    uniformOpenKnotVector n p a b = ⟨max n 1, fun i ↦ a + (i.val : ℝ) / (max n 1 : ℝ) * (b - a),
      fun i ↦ if i.val = 0 ∨ i.val = max n 1 then p + 1 else 1, p⟩ := by rfl

@[simp, grind =]
theorem uniformOpenKnotVector_numIntervals (n p : ℕ) (a b : ℝ) :
    (uniformOpenKnotVector n p a b).numIntervals = max n 1 := by rfl

@[simp, grind =]
theorem uniformOpenKnotVector_degree (n p : ℕ) (a b : ℝ) :
    (uniformOpenKnotVector n p a b).degree = p := by rfl

@[simp, grind =]
theorem uniformOpenKnotVector_knot (n p : ℕ) (a b : ℝ)
    (i : Fin ((uniformOpenKnotVector n p a b).numIntervals + 1)) :
    (uniformOpenKnotVector n p a b).knot i = a + (i.val : ℝ) / (max n 1 : ℝ) * (b - a) := by rfl

@[simp, grind =]
theorem uniformOpenKnotVector_mult (n p : ℕ) (a b : ℝ)
    (i : Fin ((uniformOpenKnotVector n p a b).numIntervals + 1)) :
    (uniformOpenKnotVector n p a b).mult i =
      if i.val = 0 ∨ i.val = max n 1 then p + 1 else 1 := by rfl

/-- Left parameter endpoint of `Quadrature.uniformOpenKnotVector`. -/
theorem firstKnot_uniformOpenKnotVector (n p : ℕ) (a b : ℝ) :
    (uniformOpenKnotVector n p a b).firstKnot = a := by
  rw [BSpline.KnotVector.firstKnot_def]; simp

/-- Right parameter endpoint of `Quadrature.uniformOpenKnotVector`. -/
theorem lastKnot_uniformOpenKnotVector (n p : ℕ) (a b : ℝ) :
    (uniformOpenKnotVector n p a b).lastKnot = b := by
  rw [BSpline.KnotVector.lastKnot_def]
  have hpos : (0 : ℝ) < max (n : ℝ) 1 := lt_max_of_lt_right zero_lt_one
  simp only [uniformOpenKnotVector_knot, Fin.val_last, uniformOpenKnotVector_numIntervals,
    Nat.cast_max, Nat.cast_one, div_self hpos.ne', one_mul]
  ring

private lemma cumMult_uniformOpenKnotVector_general (n p : ℕ) (a b : ℝ)
    (i : Fin ((uniformOpenKnotVector n p a b).numIntervals + 1)) :
    (uniformOpenKnotVector n p a b).cumMult i =
      if i.val = 0 then p + 1
      else if i.val = max n 1 then max n 1 + 2 * p + 1 else p + i.val + 1 := by
  let Ξ := uniformOpenKnotVector n p a b
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero => change Ξ.cumMult 0 = _; rw [Ξ.cumMult_zero]; simp [Ξ]
  | succ k ih =>
    have hk_lt : k + 1 < max n 1 + 1 := hk
    let e : Fin Ξ.numIntervals := ⟨k, by rw [uniformOpenKnotVector_numIntervals]; omega⟩
    have he_succ : e.succ = ⟨k + 1, hk⟩ := by ext; rfl
    have he_cast : e.castSucc = ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩ := by ext; rfl
    change Ξ.cumMult ⟨k + 1, hk⟩ = _
    rw [← he_succ, Ξ.cumMult_succ, he_cast, ih (Nat.lt_trans (Nat.lt_succ_self k) hk)]
    have hm : Ξ.mult e.succ = if k + 1 = max n 1 then p + 1 else 1 := by
      simp only [Ξ, uniformOpenKnotVector_mult, Fin.val_succ, e, Nat.succ_ne_zero, false_or]
    rw [hm]; simp [e]; split_ifs <;> omega

private lemma prevCumMult_uniformOpenKnotVector_general (n p : ℕ) (a b : ℝ)
    (i : Fin ((uniformOpenKnotVector n p a b).numIntervals + 1)) :
    (uniformOpenKnotVector n p a b).prevCumMult i = if i.val = 0 then 0 else p + i.val := by
  rw [BSpline.KnotVector.prevCumMult_def, cumMult_uniformOpenKnotVector_general]
  simp only [uniformOpenKnotVector_mult]
  have := Nat.lt_succ_iff.mp i.isLt; split_ifs <;> omega

private lemma totalKnots_uniformOpenKnotVector_general (n p : ℕ) (a b : ℝ) :
    (uniformOpenKnotVector n p a b).totalKnots = max n 1 + 2 * p + 1 := by
  rw [← BSpline.KnotVector.cumMult_last, cumMult_uniformOpenKnotVector_general]
  have := le_max_right n 1; simp only [Fin.val_last, uniformOpenKnotVector_numIntervals]
  split_ifs <;> omega

private lemma numBasis_uniformOpenKnotVector_general (n p : ℕ) (a b : ℝ) :
    (uniformOpenKnotVector n p a b).numBasis = max n 1 + p := by
  rw [BSpline.KnotVector.numBasis_def, totalKnots_uniformOpenKnotVector_general,
    uniformOpenKnotVector_degree]; omega

/-- Total knot count `n + 2 * p + 1` of `Quadrature.uniformOpenKnotVector` when `1 ≤ n`. -/
theorem totalKnots_uniformOpenKnotVector {n : ℕ} (hn : 1 ≤ n) (p : ℕ) (a b : ℝ) :
    (uniformOpenKnotVector n p a b).totalKnots = n + 2 * p + 1 := by
  rw [totalKnots_uniformOpenKnotVector_general, Nat.max_eq_left hn]

/-- Basis dimension `(uniformOpenKnotVector n p a b).numBasis = n + p` when `1 ≤ n`. -/
theorem numBasis_uniformOpenKnotVector {n : ℕ} (hn : 1 ≤ n) (p : ℕ) (a b : ℝ) :
    (uniformOpenKnotVector n p a b).numBasis = n + p := by
  rw [numBasis_uniformOpenKnotVector_general, Nat.max_eq_left hn]

/-- For `a < b`, `Quadrature.uniformOpenKnotVector n p a b` is admissible. -/
theorem isAdmissible_uniformOpenKnotVector {n p : ℕ} {a b : ℝ} (hab : a < b) :
    (uniformOpenKnotVector n p a b).IsAdmissible := by
  rw [BSpline.KnotVector.isAdmissible_iff]
  have hM_pos : 0 < max n 1 := lt_of_lt_of_le Nat.zero_lt_one (le_max_right n 1)
  have hba : 0 < b - a := sub_pos.mpr hab
  refine ⟨hM_pos, fun i j hij ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [uniformOpenKnotVector_knot]
    have hM_posR : (0 : ℝ) < max (n : ℝ) 1 := lt_max_of_lt_right zero_lt_one
    have hdiv : (i.val : ℝ) / max (n : ℝ) 1 < (j.val : ℝ) / max (n : ℝ) 1 :=
      div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hM_posR
    nlinarith
  · simp only [uniformOpenKnotVector_mult]; split_ifs <;> omega
  · simp only [uniformOpenKnotVector_mult, uniformOpenKnotVector_degree]; split_ifs <;> omega

/-- For `a < b`, `Quadrature.uniformOpenKnotVector n p a b` is a clamped knot grid. -/
theorem isClampedGrid_uniformOpenKnotVector {n p : ℕ} {a b : ℝ} (hab : a < b) :
    (uniformOpenKnotVector n p a b).IsClampedGrid := by
  rw [BSpline.KnotVector.isClampedGrid_iff]
  refine ⟨isAdmissible_uniformOpenKnotVector hab, ?_, ?_⟩ <;> simp

/-- For `1 ≤ p` and `a < b`, `Quadrature.uniformOpenKnotVector n p a b` is an open knot vector. -/
theorem isOpen_uniformOpenKnotVector {n p : ℕ} (hp : 1 ≤ p) {a b : ℝ} (hab : a < b) :
    (uniformOpenKnotVector n p a b).IsOpen := by
  rw [BSpline.KnotVector.isOpen_iff]
  refine ⟨isAdmissible_uniformOpenKnotVector hab, by simp, by simp, fun i hi0 hiM ↦ ?_⟩
  simp only [uniformOpenKnotVector_numIntervals] at hiM
  simp only [uniformOpenKnotVector_mult, uniformOpenKnotVector_degree]; split_ifs <;> omega

private lemma expandedKnot_uniformOpenKnotVector_general (n p : ℕ) (a b : ℝ) (idx : ℕ) :
    (uniformOpenKnotVector n p a b).expandedKnot idx =
      a + ((min (max n 1) (idx - p) : ℕ) : ℝ) / (max n 1 : ℝ) * (b - a) := by
  let Ξ := uniformOpenKnotVector n p a b
  rcases le_or_gt idx p with hle | hgt
  · rw [Ξ.expandedKnot_eq_of_mem_block (i := 0) (by simp [Ξ]) (by simp [Ξ]; omega),
      show idx - p = 0 by omega]
    simp [Ξ]
  · rcases lt_or_ge idx (max n 1 + p) with hlt | hge
    · let i : Fin (Ξ.numIntervals + 1) :=
        ⟨idx - p, by rw [uniformOpenKnotVector_numIntervals]; omega⟩
      have hi : i.val = idx - p := rfl
      rw [Ξ.expandedKnot_eq_of_mem_block (i := i)
        (by simp only [Ξ, prevCumMult_uniformOpenKnotVector_general, hi]; split_ifs <;> omega)
        (by simp only [Ξ, cumMult_uniformOpenKnotVector_general, hi]; split_ifs <;> omega),
        show min (max n 1) (idx - p) = idx - p by omega]
      simp [Ξ, hi]
    · have hlast : Ξ.expandedKnot idx = Ξ.knot (Fin.last Ξ.numIntervals) := by
        rcases lt_or_ge idx Ξ.totalKnots with htot | htot
        · exact Ξ.expandedKnot_eq_of_mem_block (i := Fin.last Ξ.numIntervals) (by
            simp only [Ξ, prevCumMult_uniformOpenKnotVector_general, Fin.val_last,
              uniformOpenKnotVector_numIntervals]; split_ifs <;> omega) (by rwa [Ξ.cumMult_last])
        · exact Ξ.expandedKnot_eq_last_of_ge htot
      rw [hlast, show min (max n 1) (idx - p) = max n 1 by omega]
      simp only [Ξ, uniformOpenKnotVector_knot, Fin.val_last, uniformOpenKnotVector_numIntervals]

/-- Closed-form expanded knot formula for `Quadrature.uniformOpenKnotVector` when `1 ≤ n`. -/
theorem expandedKnot_uniformOpenKnotVector {n : ℕ} (hn : 1 ≤ n) (p : ℕ) (a b : ℝ) (idx : ℕ) :
    (uniformOpenKnotVector n p a b).expandedKnot idx =
      a + ((min n (idx - p) : ℕ) : ℝ) / (n : ℝ) * (b - a) := by
  rw [expandedKnot_uniformOpenKnotVector_general, Nat.max_eq_left hn,
    max_eq_left (by exact_mod_cast hn)]

private lemma expandedKnot_uniformOpenKnotVector_rev {n : ℕ} (hn : 1 ≤ n) (p : ℕ) (a b : ℝ)
    {idx : ℕ} :
    (uniformOpenKnotVector n p a b).expandedKnot (n + 2 * p - idx) =
      a + b - (uniformOpenKnotVector n p a b).expandedKnot idx := by
  have hneR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [expandedKnot_uniformOpenKnotVector hn, expandedKnot_uniformOpenKnotVector hn,
    show min n ((n + 2 * p - idx) - p) = n - min n (idx - p) by omega,
    Nat.cast_sub (Nat.min_le_left _ _)]
  field_simp [hneR]; ring

/-! ### 2. Symmetrized Banded Nodal-to-B-Spline Coefficient Matrix -/

/-- Domain-independent `(n + 1) × (n + p)` nodal-to-B-spline quasi-interpolation matrix built on
`[0, 1]` from mirrored `(p + 1)`-node local Lagrange windows and de Boor–Fix dual functionals. -/
noncomputable def splineQuasiInterpMatrix (n p : ℕ) : Matrix (Fin (n + 1)) (Fin (n + p)) ℝ :=
  if 1 ≤ n ∧ p ≤ n then
    let Ξ₀ := uniformOpenKnotVector n p 0 1
    let winPoly (s : ℕ) (r : Fin (n + 1)) : ℝ[X] :=
      if hsr : s ≤ r.val ∧ r.val ≤ s + p then
        Lagrange.basis Finset.univ (fun j : Fin (p + 1) ↦ ((s + j.val : ℕ) : ℝ) / (n : ℝ))
          ⟨r.val - s, by omega⟩
      else 0
    Matrix.of fun r m ↦
      let s₁ := min (n - p) (m.val - p / 2)
      let s₂ := (n - p) - min (n - p) ((Fin.rev m).val - p / 2)
      BSpline.deBoorFixDual Ξ₀.expandedKnot p m.val
        ((Ξ₀.expandedKnot m.val + Ξ₀.expandedKnot (m.val + p + 1)) / 2)
        ((1 / 2 : ℝ) • (winPoly s₁ r + winPoly s₂ r))
  else 0

theorem splineQuasiInterpMatrix_def (n p : ℕ) :
    splineQuasiInterpMatrix n p =
      if 1 ≤ n ∧ p ≤ n then
        let Ξ₀ := uniformOpenKnotVector n p 0 1
        let winPoly (s : ℕ) (r : Fin (n + 1)) : ℝ[X] :=
          if hsr : s ≤ r.val ∧ r.val ≤ s + p then
            Lagrange.basis Finset.univ (fun j : Fin (p + 1) ↦ ((s + j.val : ℕ) : ℝ) / (n : ℝ))
              ⟨r.val - s, by omega⟩
          else 0
        Matrix.of fun r m ↦
          let s₁ := min (n - p) (m.val - p / 2)
          let s₂ := (n - p) - min (n - p) ((Fin.rev m).val - p / 2)
          BSpline.deBoorFixDual Ξ₀.expandedKnot p m.val
            ((Ξ₀.expandedKnot m.val + Ξ₀.expandedKnot (m.val + p + 1)) / 2)
            ((1 / 2 : ℝ) • (winPoly s₁ r + winPoly s₂ r))
      else 0 := by rfl

private lemma splineQuasiInterpMatrix_apply_of_le {n p : ℕ} (hn : 1 ≤ n) (hpn : p ≤ n)
    (r : Fin (n + 1)) (m : Fin (n + p)) :
    splineQuasiInterpMatrix n p r m =
      let Ξ₀ := uniformOpenKnotVector n p 0 1
      let s₁ := min (n - p) (m.val - p / 2)
      let s₂ := (n - p) - min (n - p) ((Fin.rev m).val - p / 2)
      BSpline.deBoorFixDual Ξ₀.expandedKnot p m.val
        ((Ξ₀.expandedKnot m.val + Ξ₀.expandedKnot (m.val + p + 1)) / 2)
        ((1 / 2 : ℝ) • (localWinPoly n p s₁ r + localWinPoly n p s₂ r)) := by
  rw [splineQuasiInterpMatrix_def]; simp only [hn, hpn, and_self, ↓reduceIte, Matrix.of_apply]; rfl

private lemma marsdenPoly_unit_rev {n : ℕ} (hn : 1 ≤ n) (p : ℕ) (m : Fin (n + p)) :
    BSpline.marsdenPoly (uniformOpenKnotVector n p 0 1).expandedKnot p (Fin.rev m).val =
      (-1 : ℝ) ^ p • (BSpline.marsdenPoly
        (uniformOpenKnotVector n p 0 1).expandedKnot p m.val).comp (1 - X) := by
  let k := (uniformOpenKnotVector n p 0 1).expandedKnot
  refine Polynomial.funext fun y ↦ ?_
  rw [eval_smul, eval_comp, eval_sub, eval_one, eval_X, smul_eq_mul, BSpline.marsdenPoly_eval,
    BSpline.marsdenPoly_eval]
  have hprod : ∏ r ∈ Finset.Icc 1 p, (k ((Fin.rev m).val + r) - y) =
      ∏ r ∈ Finset.Icc 1 p, (-(k (m.val + r) - (1 - y))) :=
    Finset.prod_bij (fun r _ ↦ p + 1 - r) (fun r hr ↦ by rw [Finset.mem_Icc] at hr ⊢; omega)
      (fun _ hr₁ _ hr₂ _ ↦ by rw [Finset.mem_Icc] at hr₁ hr₂; omega)
      (fun r hr ↦ ⟨p + 1 - r, by rw [Finset.mem_Icc] at hr ⊢; omega,
        by rw [Finset.mem_Icc] at hr; omega⟩) fun r hr ↦ by
        rw [Finset.mem_Icc] at hr
        have hidx : (Fin.rev m).val + r = n + 2 * p - (m.val + (p + 1 - r)) := by
          rw [Fin.val_rev]; omega
        have hk : k ((Fin.rev m).val + r) = 1 - k (m.val + (p + 1 - r)) := by
          dsimp only [k]; rw [hidx, expandedKnot_uniformOpenKnotVector_rev hn p 0 1]; ring
        rw [hk]; ring
  rw [hprod, Finset.prod_neg, Nat.card_Icc, show p + 1 - 1 = p by omega]

private lemma deBoorFixDual_unit_rev {n : ℕ} (hn : 1 ≤ n) (p : ℕ) (m : Fin (n + p))
    (τ : ℝ) (f : ℝ[X]) :
    BSpline.deBoorFixDual (uniformOpenKnotVector n p 0 1).expandedKnot p (Fin.rev m).val (1 - τ)
        (f.comp (1 - X)) =
      BSpline.deBoorFixDual (uniformOpenKnotVector n p 0 1).expandedKnot p m.val τ f := by
  let k := (uniformOpenKnotVector n p 0 1).expandedKnot
  rw [BSpline.deBoorFixDual_def, BSpline.deBoorFixDual_def, marsdenPoly_unit_rev hn p m]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  have hν_le : ν ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hν)
  rw [iterate_derivative_smul_real, iterate_derivative_comp_one_sub_X (p - ν),
    iterate_derivative_comp_one_sub_X ν]
  simp only [eval_smul, eval_comp, eval_sub, eval_one, eval_X, sub_sub_cancel, smul_eq_mul]
  have hsign : (-1 : ℝ) ^ p * (-1 : ℝ) ^ (p - ν) * (-1 : ℝ) ^ ν = 1 := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hν_le, ← pow_add, ← two_mul, pow_mul]; norm_num
  linear_combination ((-1 : ℝ) ^ (p - ν) / (p.factorial : ℝ)) *
    ((derivative^[p - ν] (BSpline.marsdenPoly k p m.val)).eval τ) *
    ((derivative^[ν] f).eval τ) * hsign

/-- **Reflection symmetry** of `Quadrature.splineQuasiInterpMatrix` under simultaneous reversal of
node and basis indices when `1 ≤ n` and `p ≤ n`. -/
theorem splineQuasiInterpMatrix_symm {n p : ℕ} (hn : 1 ≤ n) (hpn : p ≤ n)
    (r : Fin (n + 1)) (m : Fin (n + p)) :
    splineQuasiInterpMatrix n p (Fin.rev r) (Fin.rev m) = splineQuasiInterpMatrix n p r m := by
  rw [splineQuasiInterpMatrix_apply_of_le hn hpn, splineQuasiInterpMatrix_apply_of_le hn hpn]
  let Ξ₀ := uniformOpenKnotVector n p 0 1
  let s₁ := min (n - p) (m.val - p / 2)
  let s₂ := (n - p) - min (n - p) ((Fin.rev m).val - p / 2)
  change BSpline.deBoorFixDual Ξ₀.expandedKnot p (Fin.rev m).val
      ((Ξ₀.expandedKnot (Fin.rev m).val + Ξ₀.expandedKnot ((Fin.rev m).val + p + 1)) / 2)
      ((1 / 2 : ℝ) • (localWinPoly n p (min (n - p) ((Fin.rev m).val - p / 2)) (Fin.rev r) +
        localWinPoly n p ((n - p) - min (n - p) ((Fin.rev (Fin.rev m)).val - p / 2)) (Fin.rev r))) =
    BSpline.deBoorFixDual Ξ₀.expandedKnot p m.val
      ((Ξ₀.expandedKnot m.val + Ξ₀.expandedKnot (m.val + p + 1)) / 2)
      ((1 / 2 : ℝ) • (localWinPoly n p s₁ r + localWinPoly n p s₂ r))
  have hs₁_rev : min (n - p) ((Fin.rev m).val - p / 2) = (n - p) - s₂ := by
    dsimp [s₂]; have := Nat.min_le_left (n - p) ((Fin.rev m).val - p / 2); omega
  have hs₂_rev : (n - p) - min (n - p) ((Fin.rev (Fin.rev m)).val - p / 2) = (n - p) - s₁ := by
    rw [Fin.rev_rev]
  have hτ : (Ξ₀.expandedKnot (Fin.rev m).val + Ξ₀.expandedKnot ((Fin.rev m).val + p + 1)) / 2 =
      1 - (Ξ₀.expandedKnot m.val + Ξ₀.expandedKnot (m.val + p + 1)) / 2 := by
    have h2 : (Fin.rev m).val + p + 1 = n + 2 * p - m.val := by rw [Fin.val_rev]; omega
    have h1 : (Fin.rev m).val = n + 2 * p - (m.val + p + 1) := by rw [Fin.val_rev]; omega
    rw [h2, h1, expandedKnot_uniformOpenKnotVector_rev hn p 0 1,
      expandedKnot_uniformOpenKnotVector_rev hn p 0 1]; ring
  have hpoly : ((1 / 2 : ℝ) • (localWinPoly n p ((n - p) - s₂) (Fin.rev r) +
        localWinPoly n p ((n - p) - s₁) (Fin.rev r))).comp (1 - X) =
      (1 / 2 : ℝ) • (localWinPoly n p s₁ r + localWinPoly n p s₂ r) := by
    rw [smul_comp, add_comp, localWinPoly_rev_comp hn hpn (Nat.sub_le _ _),
      localWinPoly_rev_comp hn hpn (Nat.min_le_left _ _), add_comm]
  rw [hs₁_rev, hs₂_rev, hτ, ← hpoly]
  simpa only [Fin.rev_rev, sub_sub_cancel] using
    (deBoorFixDual_unit_rev hn p (Fin.rev m)
      (1 - (Ξ₀.expandedKnot m.val + Ξ₀.expandedKnot (m.val + p + 1)) / 2) _).symm

/-- **Uniform `O(p)` bandwidth bound** for `Quadrature.splineQuasiInterpMatrix`: every entry outside
the band `|(r : ℤ) - (m : ℤ)| ≤ 2 * p + 2` vanishes identically, independently of `n`. -/
theorem splineQuasiInterpMatrix_eq_zero_of_bandwidth {n p : ℕ} {r : Fin (n + 1)}
    {m : Fin (n + p)} (hband : 2 * (p : ℤ) + 2 < |(r.val : ℤ) - (m.val : ℤ)|) :
    splineQuasiInterpMatrix n p r m = 0 := by
  by_cases hnp : 1 ≤ n ∧ p ≤ n
  · rw [splineQuasiInterpMatrix_apply_of_le hnp.1 hnp.2]; dsimp only
    have hr_lt := r.isLt; have hm_lt := m.isLt; have hrev := Fin.val_rev m
    have h₁ : ¬ (min (n - p) (m.val - p / 2) ≤ r.val ∧
        r.val ≤ min (n - p) (m.val - p / 2) + p) := fun h ↦ by rw [lt_abs] at hband; omega
    have h₂ : ¬ ((n - p) - min (n - p) ((Fin.rev m).val - p / 2) ≤ r.val ∧
        r.val ≤ (n - p) - min (n - p) ((Fin.rev m).val - p / 2) + p) :=
      fun h ↦ by rw [lt_abs] at hband; omega
    unfold localWinPoly
    rw [dite_eq_right_of_eq_false (eq_false h₁), dite_eq_right_of_eq_false (eq_false h₂),
      add_zero, smul_zero]
    simp [BSpline.deBoorFixDual_def]
  · rw [splineQuasiInterpMatrix_def]; split_ifs; rfl

/-! ### 3. Nodal Spline Quasi-Interpolant, Polynomial Reproduction, and $C^{p+1}$ Error Bound -/

/-- B-spline control-point vector `(g(t_r))_r ᵥ* splineQuasiInterpMatrix n p` on `[a, b]`. -/
noncomputable def nodalSplineQuasiInterpCoeff (n p : ℕ) (a b : ℝ) (g : ℝ → ℝ) :
    Fin (n + p) → ℝ :=
  Matrix.vecMul (fun r : Fin (n + 1) ↦ g (uniformBreakpoint n a b r)) (splineQuasiInterpMatrix n p)

theorem nodalSplineQuasiInterpCoeff_def (n p : ℕ) (a b : ℝ) (g : ℝ → ℝ) :
    nodalSplineQuasiInterpCoeff n p a b g = Matrix.vecMul
      (fun r : Fin (n + 1) ↦ g (uniformBreakpoint n a b r)) (splineQuasiInterpMatrix n p) := by rfl

@[simp, grind =]
theorem nodalSplineQuasiInterpCoeff_apply (n p : ℕ) (a b : ℝ) (g : ℝ → ℝ) (m : Fin (n + p)) :
    nodalSplineQuasiInterpCoeff n p a b g m =
      ∑ r : Fin (n + 1), g (uniformBreakpoint n a b r) * splineQuasiInterpMatrix n p r m := by rfl

/-- Nodal B-spline quasi-interpolant `S_{n, p}^{[a, b]} g` on `[a, b]`. -/
noncomputable def nodalSplineQuasiInterp (n p : ℕ) (a b : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ m : Fin (n + p), nodalSplineQuasiInterpCoeff n p a b g m *
    BSpline.clampedBasisFun (uniformOpenKnotVector n p a b) m.val x

theorem nodalSplineQuasiInterp_def (n p : ℕ) (a b : ℝ) (g : ℝ → ℝ) :
    nodalSplineQuasiInterp n p a b g = fun x ↦ ∑ m : Fin (n + p),
      nodalSplineQuasiInterpCoeff n p a b g m *
        BSpline.clampedBasisFun (uniformOpenKnotVector n p a b) m.val x := by rfl

@[simp, grind =]
theorem nodalSplineQuasiInterp_apply (n p : ℕ) (a b : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    nodalSplineQuasiInterp n p a b g x = ∑ m : Fin (n + p),
      nodalSplineQuasiInterpCoeff n p a b g m *
        BSpline.clampedBasisFun (uniformOpenKnotVector n p a b) m.val x := by rfl

/-- `Quadrature.nodalSplineQuasiInterp` depends on `g` only through its breakpoint values. -/
theorem nodalSplineQuasiInterp_congr (n p : ℕ) (a b : ℝ) {g₁ g₂ : ℝ → ℝ}
    (h : ∀ r : Fin (n + 1), g₁ (uniformBreakpoint n a b r) = g₂ (uniformBreakpoint n a b r))
    (x : ℝ) :
    nodalSplineQuasiInterp n p a b g₁ x = nodalSplineQuasiInterp n p a b g₂ x := by
  simp only [nodalSplineQuasiInterp_apply, nodalSplineQuasiInterpCoeff_apply]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [Finset.sum_congr rfl fun r _ ↦ by rw [h r]]

private lemma nodalSplineQuasiInterp_sub (n p : ℕ) (a b : ℝ) (g₁ g₂ : ℝ → ℝ) (x : ℝ) :
    nodalSplineQuasiInterp n p a b (fun t ↦ g₁ t - g₂ t) x =
      nodalSplineQuasiInterp n p a b g₁ x - nodalSplineQuasiInterp n p a b g₂ x := by
  simp only [nodalSplineQuasiInterp_apply, nodalSplineQuasiInterpCoeff_apply, sub_mul,
    Finset.sum_sub_distrib]

/-- The nodal spline quasi-interpolant belongs to `BSpline.splineSpace` for all parameters. -/
theorem nodalSplineQuasiInterp_mem_splineSpace (n p : ℕ) (a b : ℝ) (g : ℝ → ℝ) :
    nodalSplineQuasiInterp n p a b g ∈ BSpline.splineSpace (uniformOpenKnotVector n p a b) := by
  let Ξ := uniformOpenKnotVector n p a b
  have hdim : n + p ≤ Ξ.numBasis := by
    rw [numBasis_uniformOpenKnotVector_general]; have := le_max_left n 1; omega
  have hfn : nodalSplineQuasiInterp n p a b g =
      ∑ m : Fin (n + p), nodalSplineQuasiInterpCoeff n p a b g m •
        BSpline.clampedBasisFun Ξ m.val := by
    ext x; simp [nodalSplineQuasiInterp_apply, Ξ]
  rw [hfn]
  exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _
    (BSpline.clampedBasisFun_mem_splineSpace Ξ ⟨m.val, lt_of_lt_of_le m.isLt hdim⟩)

private lemma clampedBasisFun_uniformOpenKnotVector_affine {n : ℕ} (hn : 1 ≤ n) (p : ℕ)
    {a b : ℝ} (hab : a < b) (i : ℕ) (u : ℝ) :
    BSpline.clampedBasisFun (uniformOpenKnotVector n p a b) i (a + u * (b - a)) =
      BSpline.clampedBasisFun (uniformOpenKnotVector n p 0 1) i u := by
  have hh : 0 < b - a := sub_pos.mpr hab
  let Ξ := uniformOpenKnotVector n p a b
  let Ξ₀ := uniformOpenKnotVector n p 0 1
  have hk : Ξ.expandedKnot = fun j ↦ a + Ξ₀.expandedKnot j * (b - a) := by
    ext j; rw [expandedKnot_uniformOpenKnotVector hn, expandedKnot_uniformOpenKnotVector hn]; ring
  rw [BSpline.clampedBasisFun_apply, BSpline.clampedBasisFun_apply,
    numBasis_uniformOpenKnotVector hn p a b, numBasis_uniformOpenKnotVector hn p 0 1,
    uniformOpenKnotVector_degree, uniformOpenKnotVector_degree, hk,
    BSpline.clampedBasis_def, BSpline.clampedBasis_def, bspline_basis_affine hh]
  have heq : a + u * (b - a) = a + Ξ₀.expandedKnot (n + p - 1 + 1) * (b - a) ↔
      u = Ξ₀.expandedKnot (n + p - 1 + 1) := ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  have hlt : a + Ξ₀.expandedKnot p * (b - a) < a + Ξ₀.expandedKnot (n + p - 1 + 1) * (b - a) ↔
      Ξ₀.expandedKnot p < Ξ₀.expandedKnot (n + p - 1 + 1) :=
    ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  simp [Ξ₀, heq, hlt]

/-- Affine pullback identity reducing `Quadrature.nodalSplineQuasiInterp` on `[a, b]` to
`[0, 1]`. -/
theorem nodalSplineQuasiInterp_affine {n : ℕ} (hn : 1 ≤ n) (p : ℕ) {a b : ℝ} (hab : a < b)
    (g : ℝ → ℝ) (u : ℝ) :
    nodalSplineQuasiInterp n p a b g (a + u * (b - a)) =
      nodalSplineQuasiInterp n p 0 1 (fun t ↦ g (a + t * (b - a))) u := by
  simp only [nodalSplineQuasiInterp_apply, nodalSplineQuasiInterpCoeff_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [clampedBasisFun_uniformOpenKnotVector_affine hn p hab]; congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hne : n ≠ 0 := by omega
  simp [uniformBreakpoint_apply, hne]

/-- **Degree-`p` polynomial reproduction** of `Quadrature.nodalSplineQuasiInterp` on `Set.Icc a b`
when `1 ≤ n`, `p ≤ n`, and `a < b`. -/
theorem nodalSplineQuasiInterp_eval_poly {n p : ℕ} (hn : 1 ≤ n) (hpn : p ≤ n) {a b : ℝ}
    (hab : a < b) {P : ℝ[X]} (hP : P.natDegree ≤ p) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    nodalSplineQuasiInterp n p a b (fun t ↦ P.eval t) x = P.eval x := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let u : ℝ := (x - a) / (b - a)
  have hu_eq : a + u * (b - a) = x := by dsimp [u]; field_simp [hba.ne']; ring
  have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hx.1) hba.le, (div_le_one hba).mpr (sub_le_sub_right hx.2 a)⟩
  let Q : ℝ[X] := P.comp (C a + X * C (b - a))
  have hQ_deg : Q.natDegree ≤ p := by
    have hlin : (C a + X * C (b - a)).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
    exact natDegree_comp_le.trans (by nlinarith)
  have hQ_eval : ∀ t : ℝ, Q.eval t = P.eval (a + t * (b - a)) := fun t ↦ by simp [Q]
  rw [← hu_eq, nodalSplineQuasiInterp_affine hn p hab, ← hQ_eval u]
  simp_rw [← hQ_eval]
  let Ξ₀ := uniformOpenKnotVector n p 0 1
  have hΞ₀ : Ξ₀.IsClampedGrid := isClampedGrid_uniformOpenKnotVector zero_lt_one
  have hcoeff : ∀ m : Fin (n + p),
      nodalSplineQuasiInterpCoeff n p 0 1 (fun t ↦ Q.eval t) m =
        BSpline.deBoorFixDual Ξ₀.expandedKnot p m.val 0 Q := fun m ↦ by
    rw [nodalSplineQuasiInterpCoeff_apply]
    simp_rw [splineQuasiInterpMatrix_apply_of_le hn hpn _ m]
    let s₁ := min (n - p) (m.val - p / 2)
    let s₂ := (n - p) - min (n - p) ((Fin.rev m).val - p / 2)
    let τ := (Ξ₀.expandedKnot m.val + Ξ₀.expandedKnot (m.val + p + 1)) / 2
    have hsum : ∑ r : Fin (n + 1), Q.eval (uniformBreakpoint n 0 1 r) *
          BSpline.deBoorFixDual Ξ₀.expandedKnot p m.val τ
            ((1 / 2 : ℝ) • (localWinPoly n p s₁ r + localWinPoly n p s₂ r)) =
        BSpline.deBoorFixDual Ξ₀.expandedKnot p m.val τ
          (∑ r : Fin (n + 1), Q.eval (uniformBreakpoint n 0 1 r) •
            ((1 / 2 : ℝ) • (localWinPoly n p s₁ r + localWinPoly n p s₂ r))) := by
      rw [BSpline.deBoorFixDual_sum]
      exact Finset.sum_congr rfl fun r _ ↦ (BSpline.deBoorFixDual_smul _ _ _ _ _ _).symm
    have hwin : ∑ r : Fin (n + 1), Q.eval (uniformBreakpoint n 0 1 r) •
          ((1 / 2 : ℝ) • (localWinPoly n p s₁ r + localWinPoly n p s₂ r)) = Q := by
      have hbp : ∀ r : Fin (n + 1), uniformBreakpoint n 0 1 r = (r.val : ℝ) / (n : ℝ) := fun r ↦ by
        rw [uniformBreakpoint_apply]; simp [show n ≠ 0 by omega]
      simp_rw [hbp, smul_comm _ (1 / 2 : ℝ), smul_add]
      rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum,
        sum_localWinPoly_smul_eq_poly hn hpn (Nat.min_le_left _ _) hQ_deg,
        sum_localWinPoly_smul_eq_poly hn hpn (Nat.sub_le _ _) hQ_deg]
      module
    rw [hsum, hwin]
    exact deBoorFixDual_eq_of_natDegree_le _ _ _ _ 0 hQ_deg
  rw [nodalSplineQuasiInterp_apply]
  simp_rw [hcoeff, BSpline.clampedBasisFun_apply, numBasis_uniformOpenKnotVector hn p 0 1,
    uniformOpenKnotVector_degree]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ BSpline.deBoorFixDual Ξ₀.expandedKnot p i 0 Q *
    BSpline.clampedBasis Ξ₀.expandedKnot p (n + p - 1) i u) (n + p),
    show n + p = (n + p - 1) + 1 by omega]
  have hk0 : Ξ₀.expandedKnot p = 0 := by
    rw [hΞ₀.expandedKnot_eq_firstKnot_of_le (by simp [Ξ₀])]
    exact firstKnot_uniformOpenKnotVector n p 0 1
  have hk1 : Ξ₀.expandedKnot ((n + p - 1) + 1) = 1 := by
    rw [hΞ₀.expandedKnot_eq_lastKnot_of_ge (by rw [numBasis_uniformOpenKnotVector hn p 0 1]; omega)]
    exact lastKnot_uniformOpenKnotVector n p 0 1
  have hclamp : ∀ r ∈ Finset.Icc 1 p,
      Ξ₀.expandedKnot ((n + p - 1) + r) = Ξ₀.expandedKnot ((n + p - 1) + 1) := fun r hr ↦ by
    rw [Finset.mem_Icc] at hr; rw [hk1, hΞ₀.expandedKnot_eq_lastKnot_of_ge
      (by rw [numBasis_uniformOpenKnotVector hn p 0 1]; omega)]
    exact lastKnot_uniformOpenKnotVector n p 0 1
  exact sum_deBoorFixDual_zero_mul_clampedBasis (Ξ₀.expandedKnot_monotone hΞ₀.isAdmissible)
    (by omega) (by rw [hk0, hk1]; exact zero_lt_one) hclamp (by rwa [hk0, hk1]) hQ_deg

private lemma sum_abs_splineQuasiInterpMatrix_col_le {n p : ℕ} (hn : 1 ≤ n) (hpn : p ≤ n)
    (m : Fin (n + p)) :
    ∑ r : Fin (n + 1), |splineQuasiInterpMatrix n p r m| ≤
      ((p + 1 : ℕ) : ℝ) * ((3 * p + 2 : ℕ) : ℝ) ^ p := by
  let Ξ₀ := uniformOpenKnotVector n p 0 1
  let s₁ := min (n - p) (m.val - p / 2)
  let s₂ := (n - p) - min (n - p) ((Fin.rev m).val - p / 2)
  let τ := (Ξ₀.expandedKnot m.val + Ξ₀.expandedKnot (m.val + p + 1)) / 2
  have hs₁_le : s₁ ≤ n - p := Nat.min_le_left _ _
  have hs₂_le : s₂ ≤ n - p := Nat.sub_le _ _
  have hdist_aux : ∀ (k : Fin (n + p)),
      |(((min n (k.val - p) : ℕ) : ℝ) + ((min n (k.val + 1) : ℕ) : ℝ)) / 2 -
        ((min (n - p) (k.val - p / 2) : ℕ) : ℝ)| ≤ ((p + 1 : ℕ) : ℝ) := fun k ↦ by
    have hk_lt := k.isLt
    have hlo : 2 * min (n - p) (k.val - p / 2) ≤ min n (k.val - p) + min n (k.val + 1) := by omega
    have hhi : min n (k.val - p) + min n (k.val + 1) ≤
        2 * min (n - p) (k.val - p / 2) + 2 * (p + 1) := by omega
    have hloR : 2 * ((min (n - p) (k.val - p / 2) : ℕ) : ℝ) ≤
        ((min n (k.val - p) : ℕ) : ℝ) + ((min n (k.val + 1) : ℕ) : ℝ) := by exact_mod_cast hlo
    have hhiR : ((min n (k.val - p) : ℕ) : ℝ) + ((min n (k.val + 1) : ℕ) : ℝ) ≤
        2 * ((min (n - p) (k.val - p / 2) : ℕ) : ℝ) + 2 * ((p + 1 : ℕ) : ℝ) := by
      exact_mod_cast hhi
    rw [abs_le]; constructor <;> linarith
  have hdist₁ :
      |(((min n (m.val - p) : ℕ) : ℝ) + ((min n (m.val + 1) : ℕ) : ℝ)) / 2 - (s₁ : ℝ)| ≤
        ((p + 1 : ℕ) : ℝ) := hdist_aux m
  have hdist₂ :
      |(((min n (m.val - p) : ℕ) : ℝ) + ((min n (m.val + 1) : ℕ) : ℝ)) / 2 - (s₂ : ℝ)| ≤
        ((p + 1 : ℕ) : ℝ) := by
    have hm_lt := m.isLt
    have hrev := Fin.val_rev m
    have hlo : 2 * s₂ ≤ min n (m.val - p) + min n (m.val + 1) + 2 * (p + 1) := by
      dsimp only [s₂]; omega
    have hhi : min n (m.val - p) + min n (m.val + 1) ≤ 2 * s₂ + 2 * (p + 1) := by
      dsimp only [s₂]; omega
    have hloR : 2 * (s₂ : ℝ) ≤
        ((min n (m.val - p) : ℕ) : ℝ) + ((min n (m.val + 1) : ℕ) : ℝ) + 2 * ((p + 1 : ℕ) : ℝ) := by
      exact_mod_cast hlo
    have hhiR : ((min n (m.val - p) : ℕ) : ℝ) + ((min n (m.val + 1) : ℕ) : ℝ) ≤
        2 * (s₂ : ℝ) + 2 * ((p + 1 : ℕ) : ℝ) := by exact_mod_cast hhi
    rw [abs_le]; constructor <;> linarith
  have hwin_sum : ∀ (s : ℕ) (hs : s ≤ n - p),
      |(((min n (m.val - p) : ℕ) : ℝ) + ((min n (m.val + 1) : ℕ) : ℝ)) / 2 - (s : ℝ)| ≤
        ((p + 1 : ℕ) : ℝ) →
      ∑ r : Fin (n + 1),
        |BSpline.deBoorFixDual Ξ₀.expandedKnot p m.val τ (localWinPoly n p s r)| ≤
      ((p + 1 : ℕ) : ℝ) * ((3 * p + 2 : ℕ) : ℝ) ^ p := fun s hs hdist ↦ by
    let emb : Fin (p + 1) ↪ Fin (n + 1) :=
      ⟨fun j ↦ ⟨s + j.val, by omega⟩, fun j₁ j₂ h ↦
        Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
    · rw [Finset.sum_map]
      calc ∑ j : Fin (p + 1),
            |BSpline.deBoorFixDual Ξ₀.expandedKnot p m.val τ (localWinPoly n p s (emb j))|
          ≤ ∑ _j : Fin (p + 1), ((3 * p + 2 : ℕ) : ℝ) ^ p :=
            Finset.sum_le_sum fun j _ ↦
              abs_deBoorFixDual_localWinPoly_le hn
                (fun idx ↦ by simpa using expandedKnot_uniformOpenKnotVector hn p 0 1 idx)
                m (emb j) hdist
        _ = ((p + 1 : ℕ) : ℝ) * ((3 * p + 2 : ℕ) : ℝ) ^ p := by simp
    · intro r _ hr
      have hnot : ¬ (s ≤ r.val ∧ r.val ≤ s + p) := fun hsr ↦
        hr (Finset.mem_map.mpr ⟨⟨r.val - s, by omega⟩, Finset.mem_univ _,
          Fin.ext (by change s + (r.val - s) = r.val; omega)⟩)
      simp [localWinPoly, hnot, BSpline.deBoorFixDual_def]
  have hsplit : ∀ r : Fin (n + 1),
      |splineQuasiInterpMatrix n p r m| ≤
        (1 / 2 : ℝ) *
          |BSpline.deBoorFixDual Ξ₀.expandedKnot p m.val τ (localWinPoly n p s₁ r)| +
        (1 / 2 : ℝ) *
          |BSpline.deBoorFixDual Ξ₀.expandedKnot p m.val τ (localWinPoly n p s₂ r)| := by
    intro r
    rw [splineQuasiInterpMatrix_apply_of_le hn hpn r m]
    change |BSpline.deBoorFixDual Ξ₀.expandedKnot p m.val τ
        ((1 / 2 : ℝ) • (localWinPoly n p s₁ r + localWinPoly n p s₂ r))| ≤ _
    rw [BSpline.deBoorFixDual_smul, BSpline.deBoorFixDual_add, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [abs_add_le
      (BSpline.deBoorFixDual Ξ₀.expandedKnot p m.val τ (localWinPoly n p s₁ r))
      (BSpline.deBoorFixDual Ξ₀.expandedKnot p m.val τ (localWinPoly n p s₂ r))]
  calc ∑ r : Fin (n + 1), |splineQuasiInterpMatrix n p r m|
      ≤ ∑ r : Fin (n + 1),
          ((1 / 2 : ℝ) *
              |BSpline.deBoorFixDual Ξ₀.expandedKnot p m.val τ (localWinPoly n p s₁ r)| +
            (1 / 2 : ℝ) *
              |BSpline.deBoorFixDual Ξ₀.expandedKnot p m.val τ (localWinPoly n p s₂ r)|) :=
        Finset.sum_le_sum fun r _ ↦ hsplit r
    _ = (1 / 2 : ℝ) *
          (∑ r : Fin (n + 1),
            |BSpline.deBoorFixDual Ξ₀.expandedKnot p m.val τ (localWinPoly n p s₁ r)|) +
        (1 / 2 : ℝ) *
          (∑ r : Fin (n + 1),
            |BSpline.deBoorFixDual Ξ₀.expandedKnot p m.val τ (localWinPoly n p s₂ r)|) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (1 / 2 : ℝ) * (((p + 1 : ℕ) : ℝ) * ((3 * p + 2 : ℕ) : ℝ) ^ p) +
        (1 / 2 : ℝ) * (((p + 1 : ℕ) : ℝ) * ((3 * p + 2 : ℕ) : ℝ) ^ p) := by
        gcongr
        · exact hwin_sum s₁ hs₁_le hdist₁
        · exact hwin_sum s₂ hs₂_le hdist₂
    _ = ((p + 1 : ℕ) : ℝ) * ((3 * p + 2 : ℕ) : ℝ) ^ p := by ring

private lemma abs_uniformBreakpoint_sub_le_of_active {n p : ℕ} (hn : 1 ≤ n)
    {a b : ℝ} (hab : a < b) {x : ℝ} (hx : x ∈ Set.Icc a b) {m : Fin (n + p)} {r : Fin (n + 1)}
    (hb : BSpline.clampedBasisFun (uniformOpenKnotVector n p a b) m.val x ≠ 0)
    (hA : splineQuasiInterpMatrix n p r m ≠ 0) :
    |uniformBreakpoint n a b r - x| ≤ ((3 * p + 3 : ℕ) : ℝ) * ((b - a) / (n : ℝ)) := by
  have hband : |(r.val : ℤ) - (m.val : ℤ)| ≤ 2 * (p : ℤ) + 2 := by
    by_contra hgt
    exact hA (splineQuasiInterpMatrix_eq_zero_of_bandwidth (not_le.mp hgt))
  have hbp : uniformBreakpoint n a b r = a + (r.val : ℝ) / (n : ℝ) * (b - a) := by
    rw [uniformBreakpoint_apply]; simp [show n ≠ 0 by omega]
  rw [hbp]
  exact abs_uniformNode_sub_le_of_clampedBasis_ne_zero hn hab
    (isClampedGrid_uniformOpenKnotVector hab) (uniformOpenKnotVector_degree n p a b)
    (numBasis_uniformOpenKnotVector hn p a b) (firstKnot_uniformOpenKnotVector n p a b)
    (lastKnot_uniformOpenKnotVector n p a b) (fun j ↦ expandedKnot_uniformOpenKnotVector hn p a b j)
    hx hb hband

/-- Explicit positive mesh-independent error constant depending solely on the spline degree `p`
(independent of `n, a, b, g, B`) for the nodal spline quasi-interpolant $C^{p+1}$ error bound. -/
noncomputable def splineQuasiInterpErrorConst (p : ℕ) : ℝ :=
  ((3 * p + 2 : ℕ) : ℝ) ^ p * ((3 * p + 3 : ℕ) : ℝ) ^ (p + 1) / (p.factorial : ℝ)

theorem splineQuasiInterpErrorConst_def (p : ℕ) :
    splineQuasiInterpErrorConst p =
      ((3 * p + 2 : ℕ) : ℝ) ^ p * ((3 * p + 3 : ℕ) : ℝ) ^ (p + 1) / (p.factorial : ℝ) := by rfl

@[simp, grind =]
theorem splineQuasiInterpErrorConst_apply (p : ℕ) :
    splineQuasiInterpErrorConst p =
      ((3 * p + 2 : ℕ) : ℝ) ^ p * ((3 * p + 3 : ℕ) : ℝ) ^ (p + 1) / (p.factorial : ℝ) := by rfl

/-- `Quadrature.splineQuasiInterpErrorConst p` is strictly positive for every degree `p`. -/
theorem splineQuasiInterpErrorConst_pos (p : ℕ) :
    0 < splineQuasiInterpErrorConst p := by
  rw [splineQuasiInterpErrorConst_apply]
  positivity

/-- **Uniform mesh-independent $C^{p+1}$ error bound** (`ContDiffOn` form) for
`Quadrature.nodalSplineQuasiInterp` with constant `splineQuasiInterpErrorConst p` completely
independent of `n, a, b, g, B`. -/
theorem abs_sub_nodalSplineQuasiInterp_le_of_contDiffOn {n p : ℕ} (hn : 1 ≤ n) (hpn : p ≤ n)
    {a b B : ℝ} (hab : a < b) {g : ℝ → ℝ} (hg : ContDiffOn ℝ (p + 1) g (Set.Icc a b))
    (hB : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin (p + 1) g (Set.Icc a b) t‖ ≤ B)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |g x - nodalSplineQuasiInterp n p a b g x| ≤
      splineQuasiInterpErrorConst p * ((b - a) / (n : ℝ)) ^ (p + 1) * B := by
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB a (Set.left_mem_Icc.mpr hab.le))
  let T : ℝ[X] := ∑ k ∈ Finset.range (p + 1),
    C ((k.factorial : ℝ)⁻¹ * iteratedDerivWithin k g (Set.Icc a b) x) * (X - C x) ^ k
  have hT_deg : T.natDegree ≤ p := (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le
    fun k hk ↦ (Polynomial.natDegree_C_mul_le _ _).trans (by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  have hT_eval : ∀ s : ℝ, T.eval s = taylorWithinEval g p (Set.Icc a b) x s := fun s ↦ by
    rw [taylor_within_apply, eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, smul_eq_mul]; ring
  have hT_x : T.eval x = g x := by rw [hT_eval, taylorWithinEval_self]
  have hsplit : g x - nodalSplineQuasiInterp n p a b g x =
      - nodalSplineQuasiInterp n p a b (fun s ↦ g s - T.eval s) x := by
    rw [nodalSplineQuasiInterp_sub, nodalSplineQuasiInterp_eval_poly hn hpn hab hT_deg hx, hT_x]
    ring
  let Ξ := uniformOpenKnotVector n p a b
  have hΞ : Ξ.IsClampedGrid := isClampedGrid_uniformOpenKnotVector hab
  have hk_mono : Monotone Ξ.expandedKnot := Ξ.expandedKnot_monotone hΞ.isAdmissible
  have hnum : Ξ.numBasis = n + p := numBasis_uniformOpenKnotVector hn p a b
  set M_loc : ℝ :=
    B * (((3 * p + 3 : ℕ) : ℝ) * ((b - a) / (n : ℝ))) ^ (p + 1) / ((p + 1).factorial : ℝ)
  have hM_loc_nonneg : 0 ≤ M_loc := by
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab.le
    dsimp [M_loc]; positivity
  have hsum_basis : ∑ m : Fin (n + p), BSpline.clampedBasisFun Ξ m.val x = 1 := by
    have hdeg : Ξ.degree = p := uniformOpenKnotVector_degree n p a b
    simp_rw [BSpline.clampedBasisFun_apply, hnum, hdeg]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ BSpline.clampedBasis Ξ.expandedKnot p (n + p - 1) i x)
      (n + p), show n + p = (n + p - 1) + 1 by omega]
    have hk0 : Ξ.expandedKnot p = a := by
      rw [hΞ.expandedKnot_eq_firstKnot_of_le (by simp [Ξ])]
      exact firstKnot_uniformOpenKnotVector n p a b
    have hk1 : Ξ.expandedKnot ((n + p - 1) + 1) = b := by
      rw [hΞ.expandedKnot_eq_lastKnot_of_ge (by rw [hnum]; omega)]
      exact lastKnot_uniformOpenKnotVector n p a b
    exact BSpline.sum_clampedBasis_eq_one hk_mono (by omega) (by rw [hk0, hk1]; exact hab)
      (by rwa [hk0, hk1])
  rw [hsplit, abs_neg, nodalSplineQuasiInterp_apply]
  calc |∑ m : Fin (n + p),
          nodalSplineQuasiInterpCoeff n p a b (fun s ↦ g s - T.eval s) m *
            BSpline.clampedBasisFun Ξ m.val x|
      ≤ ∑ m : Fin (n + p),
          |nodalSplineQuasiInterpCoeff n p a b (fun s ↦ g s - T.eval s) m *
            BSpline.clampedBasisFun Ξ m.val x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m : Fin (n + p),
          (((p + 1 : ℕ) : ℝ) * ((3 * p + 2 : ℕ) : ℝ) ^ p * M_loc) *
            BSpline.clampedBasisFun Ξ m.val x := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        have hb_nonneg : 0 ≤ BSpline.clampedBasisFun Ξ m.val x :=
          BSpline.clampedBasis_nonneg hk_mono _ _ _ _
        rw [abs_mul, abs_of_nonneg hb_nonneg]
        by_cases hb0 : BSpline.clampedBasisFun Ξ m.val x = 0
        · rw [hb0, mul_zero, mul_zero]
        · refine mul_le_mul_of_nonneg_right ?_ hb_nonneg
          rw [nodalSplineQuasiInterpCoeff_apply]
          calc |∑ r : Fin (n + 1),
                  (g (uniformBreakpoint n a b r) - T.eval (uniformBreakpoint n a b r)) *
                    splineQuasiInterpMatrix n p r m|
              ≤ ∑ r : Fin (n + 1),
                  |(g (uniformBreakpoint n a b r) - T.eval (uniformBreakpoint n a b r)) *
                    splineQuasiInterpMatrix n p r m| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ r : Fin (n + 1), M_loc * |splineQuasiInterpMatrix n p r m| := by
                refine Finset.sum_le_sum fun r _ ↦ ?_
                rw [abs_mul]
                by_cases hA0 : splineQuasiInterpMatrix n p r m = 0
                · simp [hA0]
                · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                  rw [hT_eval]
                  refine (abs_sub_taylorWithinEval_le hab hg hB hx
                    (uniformBreakpoint_mem_Icc n hab.le r)).trans ?_
                  dsimp [M_loc]
                  gcongr
                  exact abs_uniformBreakpoint_sub_le_of_active hn hab hx hb0 hA0
            _ = (∑ r : Fin (n + 1), |splineQuasiInterpMatrix n p r m|) * M_loc := by
                rw [← Finset.mul_sum, mul_comm]
            _ ≤ ((p + 1 : ℕ) : ℝ) * ((3 * p + 2 : ℕ) : ℝ) ^ p * M_loc :=
                mul_le_mul_of_nonneg_right (sum_abs_splineQuasiInterpMatrix_col_le hn hpn m)
                  hM_loc_nonneg
    _ = ((p + 1 : ℕ) : ℝ) * ((3 * p + 2 : ℕ) : ℝ) ^ p * M_loc := by
        rw [← Finset.mul_sum, hsum_basis, mul_one]
    _ = splineQuasiInterpErrorConst p * ((b - a) / (n : ℝ)) ^ (p + 1) * B := by
        rw [splineQuasiInterpErrorConst_apply]; dsimp [M_loc]
        rw [mul_pow, Nat.factorial_succ, Nat.cast_mul]
        have hp1_ne : ((p + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)
        have hpf_ne : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
        field_simp [hp1_ne, hpf_ne]

/-- **Uniform mesh-independent $C^{p+1}$ error bound** (global `ContDiff` form) for
`Quadrature.nodalSplineQuasiInterp`. -/
theorem abs_sub_nodalSplineQuasiInterp_le {n p : ℕ} (hn : 1 ≤ n) (hpn : p ≤ n)
    {a b B : ℝ} (hab : a < b) {g : ℝ → ℝ} (hg : ContDiff ℝ (p + 1) g)
    (hB : ∀ t ∈ Set.Icc a b, |iteratedDeriv (p + 1) g t| ≤ B)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |g x - nodalSplineQuasiInterp n p a b g x| ≤
      splineQuasiInterpErrorConst p * ((b - a) / (n : ℝ)) ^ (p + 1) * B :=
  abs_sub_nodalSplineQuasiInterp_le_of_contDiffOn hn hpn hab hg.contDiffOn (fun t ht ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hg.contDiffAt ht,
      Real.norm_eq_abs]
    exact hB t ht) hx

/-- Existential form of the mesh-independent $C^{p+1}$ error bound for
`Quadrature.nodalSplineQuasiInterp`: the constant `L₀ > 0` depends solely on `p` and holds
uniformly across all mesh sizes `n ≥ max 1 p`, intervals `[a, b]`, and `C^{p+1}` functions `g`. -/
theorem exists_abs_sub_nodalSplineQuasiInterp_le (p : ℕ) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ {n : ℕ}, 1 ≤ n → p ≤ n → ∀ {a b B : ℝ}, a < b → ∀ (g : ℝ → ℝ),
      ContDiffOn ℝ (p + 1) g (Set.Icc a b) →
      (∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin (p + 1) g (Set.Icc a b) t‖ ≤ B) →
      ∀ x ∈ Set.Icc a b,
        |g x - nodalSplineQuasiInterp n p a b g x| ≤
          L₀ * ((b - a) / (n : ℝ)) ^ (p + 1) * B :=
  ⟨splineQuasiInterpErrorConst p, splineQuasiInterpErrorConst_pos p,
    fun {_} hn hpn {_ _ _} hab _ hg hB _ hx ↦
      abs_sub_nodalSplineQuasiInterp_le_of_contDiffOn hn hpn hab hg hB hx⟩

/-! ### 4. Spline Quasi-Interpolation Quadrature, Even-Degree Superconvergence, and Witnesses -/

/-- Quadrature weight vector `(splineQuasiInterpMatrix n p).mulVec K` on `[a, b]`. -/
noncomputable def splineQuasiInterpWeights (n p : ℕ) (a b : ℝ) : Fin (n + 1) → ℝ :=
  Matrix.mulVec (splineQuasiInterpMatrix n p)
    (fun m : Fin (n + p) ↦ BSpline.bsplineIntegralVector (uniformOpenKnotVector n p a b) m.val)

theorem splineQuasiInterpWeights_def (n p : ℕ) (a b : ℝ) :
    splineQuasiInterpWeights n p a b = Matrix.mulVec (splineQuasiInterpMatrix n p)
      (fun m : Fin (n + p) ↦
        BSpline.bsplineIntegralVector (uniformOpenKnotVector n p a b) m.val) := by rfl

@[simp, grind =]
theorem splineQuasiInterpWeights_apply (n p : ℕ) (a b : ℝ) (r : Fin (n + 1)) :
    splineQuasiInterpWeights n p a b r = ∑ m : Fin (n + p),
      splineQuasiInterpMatrix n p r m *
        BSpline.bsplineIntegralVector (uniformOpenKnotVector n p a b) m.val := by rfl

/-- Spline quasi-interpolation quadrature rule `w ⬝ᵥ (g(t_r))_r` on `[a, b]`. -/
noncomputable def splineQuasiInterpQuad (n p : ℕ) (a b : ℝ) (g : ℝ → ℝ) : ℝ :=
  dotProduct (splineQuasiInterpWeights n p a b)
    (fun r : Fin (n + 1) ↦ g (uniformBreakpoint n a b r))

theorem splineQuasiInterpQuad_def (n p : ℕ) (a b : ℝ) (g : ℝ → ℝ) :
    splineQuasiInterpQuad n p a b g = dotProduct (splineQuasiInterpWeights n p a b)
      (fun r : Fin (n + 1) ↦ g (uniformBreakpoint n a b r)) := by rfl

@[simp, grind =]
theorem splineQuasiInterpQuad_apply (n p : ℕ) (a b : ℝ) (g : ℝ → ℝ) :
    splineQuasiInterpQuad n p a b g = dotProduct (splineQuasiInterpWeights n p a b)
      (fun r : Fin (n + 1) ↦ g (uniformBreakpoint n a b r)) := by rfl

/-- `Quadrature.splineQuasiInterpQuad` depends on `g` only through its breakpoint values. -/
theorem splineQuasiInterpQuad_congr (n p : ℕ) (a b : ℝ) {g₁ g₂ : ℝ → ℝ}
    (h : ∀ r : Fin (n + 1), g₁ (uniformBreakpoint n a b r) = g₂ (uniformBreakpoint n a b r)) :
    splineQuasiInterpQuad n p a b g₁ = splineQuasiInterpQuad n p a b g₂ := by
  rw [splineQuasiInterpQuad_apply, splineQuasiInterpQuad_apply, funext h]

/-- **Exact integral representation**: for `1 ≤ n` and `a < b`, `splineQuasiInterpQuad` equals the
definite integral of `nodalSplineQuasiInterp` over `a..b`. -/
theorem splineQuasiInterpQuad_eq_integral {n p : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hab : a < b)
    (g : ℝ → ℝ) :
    splineQuasiInterpQuad n p a b g = ∫ x in a..b, nodalSplineQuasiInterp n p a b g x := by
  let Ξ := uniformOpenKnotVector n p a b
  have hΞ : Ξ.IsClampedGrid := isClampedGrid_uniformOpenKnotVector hab
  have hnum : Ξ.numBasis = n + p := numBasis_uniformOpenKnotVector hn p a b
  have hf := firstKnot_uniformOpenKnotVector n p a b
  have hl := lastKnot_uniformOpenKnotVector n p a b
  have hint_basis : ∀ m : Fin (n + p),
      IntervalIntegrable (BSpline.clampedBasisFun Ξ m.val) volume a b := fun m ↦ by
    simpa only [Ξ, hf, hl, Fin.val_cast] using
      BSpline.intervalIntegrable_clampedBasisFun hΞ (m.cast hnum.symm)
  have heval_basis : ∀ m : Fin (n + p),
      (∫ x in a..b, BSpline.clampedBasisFun Ξ m.val x) =
        BSpline.bsplineIntegralVector Ξ m.val := fun m ↦ by
    simpa only [Ξ, hf, hl, Fin.val_cast] using
      BSpline.integral_clampedBasisFun_eq_bsplineIntegralVector hΞ (m.cast hnum.symm)
  simp only [nodalSplineQuasiInterp_apply]
  rw [intervalIntegral.integral_finsetSum fun m _ ↦ (hint_basis m).const_mul _]
  simp_rw [intervalIntegral.integral_const_mul, heval_basis]
  rw [splineQuasiInterpQuad_apply, splineQuasiInterpWeights_def, dotProduct_comm,
    Matrix.dotProduct_mulVec]; rfl

/-- **Weight reflection symmetry**: `splineQuasiInterpWeights n p a b (Fin.rev r) =
splineQuasiInterpWeights n p a b r` whenever `1 ≤ n` and `p ≤ n`. -/
theorem splineQuasiInterpWeights_symm {n p : ℕ} (hn : 1 ≤ n) (hpn : p ≤ n) (a b : ℝ)
    (r : Fin (n + 1)) :
    splineQuasiInterpWeights n p a b (Fin.rev r) = splineQuasiInterpWeights n p a b r := by
  let Ξ := uniformOpenKnotVector n p a b
  have hK_symm : ∀ m : Fin (n + p),
      BSpline.bsplineIntegralVector Ξ (Fin.rev m).val =
        BSpline.bsplineIntegralVector Ξ m.val := fun m ↦ by
    have h2 : (Fin.rev m).val + p + 1 = n + 2 * p - m.val := by rw [Fin.val_rev]; omega
    have h1 : (Fin.rev m).val = n + 2 * p - (m.val + p + 1) := by rw [Fin.val_rev]; omega
    rw [BSpline.bsplineIntegralVector_apply, BSpline.bsplineIntegralVector_apply]
    simp only [Ξ, uniformOpenKnotVector_degree]
    rw [h2, h1, expandedKnot_uniformOpenKnotVector_rev hn p a b,
      expandedKnot_uniformOpenKnotVector_rev hn p a b]; ring
  rw [splineQuasiInterpWeights_apply, splineQuasiInterpWeights_apply,
    ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  change splineQuasiInterpMatrix n p (Fin.rev r) (Fin.rev m) *
      BSpline.bsplineIntegralVector Ξ (Fin.rev m).val = _
  rw [splineQuasiInterpMatrix_symm hn hpn r m, hK_symm m]

/-- Linear scaling of `Quadrature.splineQuasiInterpWeights` with interval length `b - a`. -/
theorem splineQuasiInterpWeights_eq_mul_unit {n : ℕ} (hn : 1 ≤ n) (p : ℕ) (a b : ℝ)
    (r : Fin (n + 1)) :
    splineQuasiInterpWeights n p a b r = (b - a) * splineQuasiInterpWeights n p 0 1 r := by
  rw [splineQuasiInterpWeights_apply, splineQuasiInterpWeights_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [BSpline.bsplineIntegralVector_apply, BSpline.bsplineIntegralVector_apply]
  simp only [uniformOpenKnotVector_degree, expandedKnot_uniformOpenKnotVector hn]; ring

/-- Canonical `Quadrature.UnitRule (n + 1)` on `[0, 1]` attached to spline quasi-interpolation. -/
noncomputable def splineQuasiInterpUnitRule (n p : ℕ) : UnitRule (n + 1) where
  nodes := equidistantUnitNodes n
  weights := splineQuasiInterpWeights n p 0 1

theorem splineQuasiInterpUnitRule_def (n p : ℕ) :
    splineQuasiInterpUnitRule n p =
      ⟨equidistantUnitNodes n, splineQuasiInterpWeights n p 0 1⟩ := by rfl

@[simp, grind =]
theorem splineQuasiInterpUnitRule_nodes (n p : ℕ) :
    (splineQuasiInterpUnitRule n p).nodes = equidistantUnitNodes n := by rfl

@[simp, grind =]
theorem splineQuasiInterpUnitRule_weights (n p : ℕ) :
    (splineQuasiInterpUnitRule n p).weights = splineQuasiInterpWeights n p 0 1 := by rfl

/-- All nodes of `Quadrature.splineQuasiInterpUnitRule` lie in `[0, 1]`. -/
theorem isInUnitInterval_splineQuasiInterpUnitRule (n p : ℕ) :
    (splineQuasiInterpUnitRule n p).IsInUnitInterval := equidistantUnitNodes_mem_Icc n

/-- For `1 ≤ n`, `Quadrature.splineQuasiInterpUnitRule` includes both endpoints `0` and `1`. -/
theorem isLobatto_splineQuasiInterpUnitRule {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    (splineQuasiInterpUnitRule n p).IsLobatto :=
  ⟨equidistantUnitNodes_zero n, equidistantUnitNodes_last hn⟩

/-- Bridge identifying `Quadrature.splineQuasiInterpQuad` with `UnitRule.evalInterval`. -/
theorem splineQuasiInterpQuad_eq_evalInterval {n : ℕ} (hn : 1 ≤ n) (p : ℕ) (a b : ℝ)
    (g : ℝ → ℝ) :
    splineQuasiInterpQuad n p a b g =
      (splineQuasiInterpUnitRule n p).evalInterval a (b - a) g := by
  rw [splineQuasiInterpQuad_apply, UnitRule.evalInterval_apply]
  simp only [dotProduct, splineQuasiInterpUnitRule_weights, splineQuasiInterpUnitRule_nodes,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [splineQuasiInterpWeights_eq_mul_unit hn p a b r, uniformBreakpoint_eq_affine,
    mul_comm (b - a) (equidistantUnitNodes n r), mul_assoc]

/-- **Mesh-independent quadrature error bound** (`ContDiffOn` form) of order
`O((b - a) * ((b - a) / n) ^ (p + 1))` for $C^{p+1}$ integrands. -/
theorem abs_integral_sub_splineQuasiInterpQuad_le_of_contDiffOn {n p : ℕ} (hn : 1 ≤ n)
    (hpn : p ≤ n) {a b B : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ (p + 1) g (Set.Icc a b))
    (hB : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin (p + 1) g (Set.Icc a b) t‖ ≤ B) :
    |(∫ x in a..b, g x) - splineQuasiInterpQuad n p a b g| ≤
      splineQuasiInterpErrorConst p * (b - a) * ((b - a) / (n : ℝ)) ^ (p + 1) * B := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hint_g : IntervalIntegrable g volume a b :=
    hg.continuousOn.intervalIntegrable_of_Icc hab.le
  have hint_qi : IntervalIntegrable (nodalSplineQuasiInterp n p a b g) volume a b := by
    have hfn : nodalSplineQuasiInterp n p a b g =
        ∑ m : Fin (n + p), fun x ↦ nodalSplineQuasiInterpCoeff n p a b g m *
          BSpline.clampedBasisFun (uniformOpenKnotVector n p a b) m.val x := by
      ext x; simp [nodalSplineQuasiInterp_apply]
    rw [hfn]
    refine IntervalIntegrable.sum Finset.univ fun m _ ↦ ?_
    have hΞ := isClampedGrid_uniformOpenKnotVector (n := n) (p := p) hab
    have hnum := numBasis_uniformOpenKnotVector hn p a b
    have hf := firstKnot_uniformOpenKnotVector n p a b
    have hl := lastKnot_uniformOpenKnotVector n p a b
    have hb : IntervalIntegrable (BSpline.clampedBasisFun (uniformOpenKnotVector n p a b) m.val)
        volume a b := by
      simpa only [hf, hl, Fin.val_cast] using
        BSpline.intervalIntegrable_clampedBasisFun hΞ (m.cast hnum.symm)
    exact hb.const_mul _
  rw [splineQuasiInterpQuad_eq_integral hn hab, ← intervalIntegral.integral_sub hint_g hint_qi,
    ← Real.norm_eq_abs]
  set C := splineQuasiInterpErrorConst p * ((b - a) / (n : ℝ)) ^ (p + 1) * B
  have hpt : ∀ x ∈ Set.uIoc a b, ‖g x - nodalSplineQuasiInterp n p a b g x‖ ≤ C := fun x hx ↦ by
    rw [Set.uIoc_of_le hab.le] at hx; rw [Real.norm_eq_abs]
    exact abs_sub_nodalSplineQuasiInterp_le_of_contDiffOn hn hpn hab hg hB
      (Set.Ioc_subset_Icc_self hx)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans_eq ?_
  rw [abs_of_pos hba]; dsimp [C]; ring

/-- **Mesh-independent quadrature error bound** (global `ContDiff` form) of order
`O((b - a) * ((b - a) / n) ^ (p + 1))` for $C^{p+1}$ integrands. -/
theorem abs_integral_sub_splineQuasiInterpQuad_le {n p : ℕ} (hn : 1 ≤ n) (hpn : p ≤ n)
    {a b B : ℝ} (hab : a < b) {g : ℝ → ℝ} (hg : ContDiff ℝ (p + 1) g)
    (hB : ∀ t ∈ Set.Icc a b, |iteratedDeriv (p + 1) g t| ≤ B) :
    |(∫ x in a..b, g x) - splineQuasiInterpQuad n p a b g| ≤
      splineQuasiInterpErrorConst p * (b - a) * ((b - a) / (n : ℝ)) ^ (p + 1) * B :=
  abs_integral_sub_splineQuasiInterpQuad_le_of_contDiffOn hn hpn hab hg.contDiffOn fun t ht ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hg.contDiffAt ht,
      Real.norm_eq_abs]
    exact hB t ht

/-- `Quadrature.splineQuasiInterpUnitRule n p` is exact of degree `p` when `1 ≤ n` and `p ≤ n`. -/
theorem isExactOfDegree_splineQuasiInterpUnitRule {n p : ℕ} (hn : 1 ≤ n) (hpn : p ≤ n) :
    (splineQuasiInterpUnitRule n p).IsExactOfDegree p := by
  rw [UnitRule.isExactOfDegree_iff]; intro P hP
  have heval : (splineQuasiInterpUnitRule n p).eval (fun t ↦ P.eval t) =
      splineQuasiInterpQuad n p 0 1 (fun t ↦ P.eval t) := by
    have h := splineQuasiInterpQuad_eq_evalInterval hn p 0 1 (fun t ↦ P.eval t)
    rw [sub_zero, UnitRule.evalInterval_eq_smul_eval, one_smul] at h; simpa using h.symm
  rw [heval, splineQuasiInterpQuad_eq_integral hn zero_lt_one]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hx
  exact nodalSplineQuasiInterp_eval_poly hn hpn zero_lt_one hP hx

/-- **Even-degree superconvergence** on `[0, 1]`: when `Even p`, `1 ≤ n`, and `p ≤ n`,
`Quadrature.splineQuasiInterpUnitRule n p` is exact of degree `p + 1`. -/
theorem isExactOfDegree_succ_splineQuasiInterpUnitRule_of_even {n p : ℕ} (hp : Even p)
    (hn : 1 ≤ n) (hpn : p ≤ n) :
    (splineQuasiInterpUnitRule n p).IsExactOfDegree (p + 1) := by
  have hdeg_p := isExactOfDegree_splineQuasiInterpUnitRule hn hpn
  rw [UnitRule.isExactOfDegree_iff]; intro P hP
  let Q₀ : ℝ[X] := (X - C (1 / 2 : ℝ)) ^ (p + 1)
  have hQ₀_monic : Q₀.Monic := (Polynomial.monic_X_sub_C (1 / 2 : ℝ)).pow (p + 1)
  have hQ₀_deg : Q₀.natDegree = p + 1 := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  let c : ℝ := P.coeff (p + 1)
  let R : ℝ[X] := P - C c * Q₀
  have hR_deg : R.natDegree ≤ p := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
    simp only [R, coeff_sub, coeff_C_mul]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with rfl | hgt
    · have hlead : Q₀.coeff (p + 1) = 1 := by rw [← hQ₀_deg]; exact hQ₀_monic.leadingCoeff
      rw [hlead, mul_one]; exact sub_self c
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hQ₀_deg ▸ hgt), mul_zero, sub_zero]
  have hodd : Odd (p + 1) := hp.add_one
  let q : ℝ → ℝ := fun t ↦ (t - 1 / 2) ^ (p + 1)
  have hq_odd : ∀ t : ℝ, q (1 - t) = - q t := fun t ↦ by
    dsimp [q]; rw [show (1 - t - 1 / 2 : ℝ) = -(t - 1 / 2) by ring, hodd.neg_pow]
  have hquad_q : (splineQuasiInterpUnitRule n p).eval q = 0 := by
    rw [UnitRule.eval_apply]
    simp only [splineQuasiInterpUnitRule_weights, splineQuasiInterpUnitRule_nodes, smul_eq_mul]
    set S := ∑ j : Fin (n + 1), splineQuasiInterpWeights n p 0 1 j * q (equidistantUnitNodes n j)
    have hrev : S = -S := by
      calc S = ∑ j : Fin (n + 1), splineQuasiInterpWeights n p 0 1 (Fin.rev j) *
            q (equidistantUnitNodes n (Fin.rev j)) := (Equiv.sum_comp Fin.revPerm _).symm
        _ = ∑ j : Fin (n + 1), splineQuasiInterpWeights n p 0 1 j *
              (- q (equidistantUnitNodes n j)) := Finset.sum_congr rfl fun j _ ↦ by
            have hnode : equidistantUnitNodes n (Fin.rev j) = 1 - equidistantUnitNodes n j := by
              simpa [uniformBreakpoint_eq_affine] using uniformBreakpoint_rev hn 0 1 j
            rw [splineQuasiInterpWeights_symm hn hpn 0 1 j, hnode, hq_odd]
        _ = -S := by simp [S, mul_neg, Finset.sum_neg_distrib]
    linarith
  have hint_q : (∫ t in (0 : ℝ)..1, q t) = 0 := by
    set I := ∫ t in (0 : ℝ)..1, q t
    have hcomp := intervalIntegral.integral_comp_sub_left q (1 : ℝ) (a := (0 : ℝ)) (b := 1)
    simp only [sub_self, sub_zero] at hcomp
    have hrev : I = -I := by
      calc I = ∫ t in (0 : ℝ)..1, q (1 - t) := hcomp.symm
        _ = ∫ t in (0 : ℝ)..1, -q t := by simp_rw [hq_odd]
        _ = -I := intervalIntegral.integral_neg
    linarith
  have hP_decomp : ∀ t : ℝ, P.eval t = R.eval t + c * q t := fun t ↦ by
    have : P = R + C c * Q₀ := by simp [R]
    conv_lhs => rw [this]
    simp [Q₀, q]
  have hcont_q : Continuous q := by dsimp [q]; fun_prop
  have hcont_R : Continuous fun t ↦ R.eval t :=
    Polynomial.induction_on' R (fun p₁ p₂ hp₁ hp₂ ↦ by simp only [eval_add]; fun_prop)
      fun k a ↦ by simp only [eval_monomial]; fun_prop
  simp_rw [hP_decomp]
  have hsmul : (fun t : ℝ ↦ c * q t) = fun t ↦ c • q t := rfl
  rw [UnitRule.eval_add, hsmul, UnitRule.eval_smul, hquad_q, smul_zero, add_zero,
    intervalIntegral.integral_add (hcont_R.intervalIntegrable _ _)
      ((hcont_q.const_mul c).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, hint_q, mul_zero, add_zero]
  exact (UnitRule.isExactOfDegree_iff _ p).mp hdeg_p R hR_deg

/-- **Even-degree polynomial exactness** of `Quadrature.splineQuasiInterpQuad`: when `Even p`,
`1 ≤ n`, and `p ≤ n`, every polynomial of degree `≤ p + 1` is integrated exactly over `a..b`. -/
theorem splineQuasiInterpQuad_eval_poly_of_even {n p : ℕ} (hp : Even p) (hn : 1 ≤ n)
    (hpn : p ≤ n) (a b : ℝ) {P : ℝ[X]} (hP : P.natDegree ≤ p + 1) :
    splineQuasiInterpQuad n p a b (fun t ↦ P.eval t) = ∫ x in a..b, P.eval x := by
  rw [splineQuasiInterpQuad_eq_evalInterval hn,
    (isExactOfDegree_succ_splineQuasiInterpUnitRule_of_even hp hn hpn).evalInterval_poly
      a (b - a) hP, add_sub_cancel]

/-- Explicit positive mesh-independent error constant depending solely on the spline degree `p`
(independent of `n, a, b, g, B`) for the even-degree $C^{p+2}$ superconvergent quadrature error
bound. -/
noncomputable def splineQuasiInterpEvenQuadErrorConst (p : ℕ) : ℝ :=
  (1 + ((p + 1 : ℕ) : ℝ) * ((3 * p + 2 : ℕ) : ℝ) ^ p) *
    ((3 * p + 4 : ℕ) : ℝ) ^ (p + 1) *
    ((4 * p * (p + 2) + (3 * p + 4) : ℕ) : ℝ) / ((p + 2).factorial : ℝ)

theorem splineQuasiInterpEvenQuadErrorConst_def (p : ℕ) :
    splineQuasiInterpEvenQuadErrorConst p =
      (1 + ((p + 1 : ℕ) : ℝ) * ((3 * p + 2 : ℕ) : ℝ) ^ p) *
        ((3 * p + 4 : ℕ) : ℝ) ^ (p + 1) *
        ((4 * p * (p + 2) + (3 * p + 4) : ℕ) : ℝ) / ((p + 2).factorial : ℝ) := by rfl

@[simp, grind =]
theorem splineQuasiInterpEvenQuadErrorConst_apply (p : ℕ) :
    splineQuasiInterpEvenQuadErrorConst p =
      (1 + ((p + 1 : ℕ) : ℝ) * ((3 * p + 2 : ℕ) : ℝ) ^ p) *
        ((3 * p + 4 : ℕ) : ℝ) ^ (p + 1) *
        ((4 * p * (p + 2) + (3 * p + 4) : ℕ) : ℝ) / ((p + 2).factorial : ℝ) := by rfl

/-- `Quadrature.splineQuasiInterpEvenQuadErrorConst p` is strictly positive for every degree `p`. -/
theorem splineQuasiInterpEvenQuadErrorConst_pos (p : ℕ) :
    0 < splineQuasiInterpEvenQuadErrorConst p := by
  rw [splineQuasiInterpEvenQuadErrorConst_apply]
  positivity

private lemma splineQuasiInterpMatrix_interior_reflect {n p : ℕ} (hn : 1 ≤ n) (hpn : p ≤ n)
    {e : Fin n} (he_lo : 2 * p ≤ e.val) (he_hi : e.val + 2 * p < n)
    {m m' : Fin (n + p)} (hm_lo : e.val ≤ m.val) (hm_hi : m.val ≤ e.val + p)
    (hmm : m.val + m'.val = 2 * e.val + p)
    {r r' : Fin (n + 1)} (hrr : r.val + r'.val = 2 * e.val + 1) :
    splineQuasiInterpMatrix n p r' m' = splineQuasiInterpMatrix n p r m := by
  have hneR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let Ξ₀ := uniformOpenKnotVector n p 0 1
  let c : ℝ := ((2 * e.val + 1 : ℕ) : ℝ) / (n : ℝ)
  have hk_ref : ∀ q ≤ p + 1,
      Ξ₀.expandedKnot (m'.val + q) = c - Ξ₀.expandedKnot (m.val + (p + 1 - q)) := fun q hq ↦ by
    dsimp only [Ξ₀, c]
    rw [expandedKnot_uniformOpenKnotVector hn, expandedKnot_uniformOpenKnotVector hn]
    have h1 : min n (m'.val + q - p) = m'.val + q - p := by omega
    have h2 : min n (m.val + (p + 1 - q) - p) = m.val + (p + 1 - q) - p := by omega
    rw [h1, h2]
    have hnat : (m'.val + q - p) + (m.val + (p + 1 - q) - p) = 2 * e.val + 1 := by omega
    have hcast : ((m'.val + q - p : ℕ) : ℝ) + ((m.val + (p + 1 - q) - p : ℕ) : ℝ) =
        ((2 * e.val + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    field_simp [hneR]; linarith
  have hmars : BSpline.marsdenPoly Ξ₀.expandedKnot p m'.val =
      (-1 : ℝ) ^ p • (BSpline.marsdenPoly Ξ₀.expandedKnot p m.val).comp (C c - X) := by
    refine Polynomial.funext fun y ↦ ?_
    rw [eval_smul, eval_comp, eval_sub, eval_C, eval_X, smul_eq_mul, BSpline.marsdenPoly_eval,
      BSpline.marsdenPoly_eval]
    have hprod : ∏ q ∈ Finset.Icc 1 p, (Ξ₀.expandedKnot (m'.val + q) - y) =
        ∏ q ∈ Finset.Icc 1 p, (-(Ξ₀.expandedKnot (m.val + q) - (c - y))) :=
      Finset.prod_bij (fun q _ ↦ p + 1 - q)
        (fun q hq ↦ by rw [Finset.mem_Icc] at hq ⊢; omega)
        (fun _ hq₁ _ hq₂ _ ↦ by rw [Finset.mem_Icc] at hq₁ hq₂; omega)
        (fun q hq ↦ ⟨p + 1 - q, by rw [Finset.mem_Icc] at hq ⊢; omega,
          by rw [Finset.mem_Icc] at hq; omega⟩) fun q hq ↦ by
          rw [Finset.mem_Icc] at hq
          rw [hk_ref q (by omega)]; ring
    rw [hprod, Finset.prod_neg, Nat.card_Icc, show p + 1 - 1 = p by omega]
  have hdual_ref : ∀ (τ : ℝ) (f : ℝ[X]),
      BSpline.deBoorFixDual Ξ₀.expandedKnot p m'.val (c - τ) (f.comp (C c - X)) =
        BSpline.deBoorFixDual Ξ₀.expandedKnot p m.val τ f := fun τ f ↦ by
    rw [BSpline.deBoorFixDual_def, BSpline.deBoorFixDual_def, hmars]
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    have hν_le : ν ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hν)
    have hcomp_eq : C c - X = C c + C (-1 : ℝ) * X := by simp [sub_eq_add_neg]
    rw [hcomp_eq, iterate_derivative_smul_real, iterate_derivative_comp_affine,
      iterate_derivative_comp_affine]
    simp only [eval_smul, eval_mul, eval_C, eval_comp, eval_add, eval_X, smul_eq_mul]
    have harg : c + -1 * (c - τ) = τ := by ring
    rw [harg]
    have hsign : (-1 : ℝ) ^ p * (-1 : ℝ) ^ (p - ν) * (-1 : ℝ) ^ ν = 1 := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hν_le, ← pow_add, ← two_mul, pow_mul]; norm_num
    linear_combination ((-1 : ℝ) ^ (p - ν) / (p.factorial : ℝ)) *
      ((derivative^[p - ν] (BSpline.marsdenPoly Ξ₀.expandedKnot p m.val)).eval τ) *
      ((derivative^[ν] f).eval τ) * hsign
  rw [splineQuasiInterpMatrix_apply_of_le hn hpn r' m',
    splineQuasiInterpMatrix_apply_of_le hn hpn r m]
  let s₁ := min (n - p) (m.val - p / 2)
  let s₂ := (n - p) - min (n - p) ((Fin.rev m).val - p / 2)
  let s₁' := min (n - p) (m'.val - p / 2)
  let s₂' := (n - p) - min (n - p) ((Fin.rev m').val - p / 2)
  have hm_rev := Fin.val_rev m
  have hm'_rev := Fin.val_rev m'
  have hs₁_s₂' : s₁' + s₂ + p = 2 * e.val + 1 := by dsimp only [s₁', s₂]; omega
  have hs₂_s₁' : s₂' + s₁ + p = 2 * e.val + 1 := by dsimp only [s₂', s₁]; omega
  have hτ : (Ξ₀.expandedKnot m'.val + Ξ₀.expandedKnot (m'.val + p + 1)) / 2 =
      c - (Ξ₀.expandedKnot m.val + Ξ₀.expandedKnot (m.val + p + 1)) / 2 := by
    have h0 := hk_ref 0 (by omega)
    have h1 := hk_ref (p + 1) (le_rfl)
    simp only [Nat.add_zero, Nat.sub_zero, Nat.sub_self] at h0 h1
    rw [show m'.val + p + 1 = m'.val + (p + 1) by omega,
      show m.val + p + 1 = m.val + (p + 1) by omega, h0, h1]
    ring
  have hpoly : ((1 / 2 : ℝ) • (localWinPoly n p s₁' r' + localWinPoly n p s₂' r')).comp (C c - X) =
      (1 / 2 : ℝ) • (localWinPoly n p s₁ r + localWinPoly n p s₂ r) := by
    rw [smul_comp, add_comp,
      localWinPoly_reflect_comp hn hs₁_s₂' hrr,
      localWinPoly_reflect_comp hn hs₂_s₁' hrr,
      add_comm]
  change BSpline.deBoorFixDual Ξ₀.expandedKnot p m'.val
      ((Ξ₀.expandedKnot m'.val + Ξ₀.expandedKnot (m'.val + p + 1)) / 2)
      ((1 / 2 : ℝ) • (localWinPoly n p s₁' r' + localWinPoly n p s₂' r')) =
    BSpline.deBoorFixDual Ξ₀.expandedKnot p m.val
      ((Ξ₀.expandedKnot m.val + Ξ₀.expandedKnot (m.val + p + 1)) / 2)
      ((1 / 2 : ℝ) • (localWinPoly n p s₁ r + localWinPoly n p s₂ r))
  rw [hτ, ← hpoly]
  have hinv_comp :
      (((1 / 2 : ℝ) • (localWinPoly n p s₁' r' + localWinPoly n p s₂' r')).comp (C c - X)).comp
        (C c - X) =
      (1 / 2 : ℝ) • (localWinPoly n p s₁' r' + localWinPoly n p s₂' r') := by
    refine Polynomial.funext fun t ↦ by simp [eval_comp]
  conv_lhs => rw [← hinv_comp]
  exact hdual_ref ((Ξ₀.expandedKnot m.val + Ξ₀.expandedKnot (m.val + p + 1)) / 2)
    (((1 / 2 : ℝ) • (localWinPoly n p s₁' r' + localWinPoly n p s₂' r')).comp (C c - X))

private lemma abs_integral_sub_splineQuasiInterpQuad_unit_le_of_even {n p : ℕ} (hp : Even p)
    (hn : 1 ≤ n) (hpn : p ≤ n) {B : ℝ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ (p + 2) g (Set.Icc 0 1))
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedDerivWithin (p + 2) g (Set.Icc 0 1) t‖ ≤ B) :
    |(∫ x in (0 : ℝ)..1, g x) - splineQuasiInterpQuad n p 0 1 g| ≤
      splineQuasiInterpEvenQuadErrorConst p * (1 / (n : ℝ)) ^ (p + 2) * B := by
  have hunit_eq : ∀ (u : ℝ → ℝ) (x : ℝ),
      unitClampedQI (uniformOpenKnotVector n p 0 1) (splineQuasiInterpMatrix n p) u x =
        nodalSplineQuasiInterp n p 0 1 u x := fun u x ↦ by
    simp only [unitClampedQI, nodalSplineQuasiInterp_apply, nodalSplineQuasiInterpCoeff_apply]
    refine Finset.sum_congr rfl fun m _ ↦ congrArg (· * _) (Finset.sum_congr rfl fun r _ ↦ ?_)
    rw [uniformBreakpoint_apply]; simp [show n ≠ 0 by omega]
  have hA_zero : ∀ {e : Fin n}, 2 * p ≤ e.val → e.val + 2 * p < n →
      ∀ {k : Fin (n + p)}, e.val ≤ k.val → k.val ≤ e.val + p →
      ∀ {r : Fin (n + 1)}, ¬ (r.val ≤ 2 * e.val + 1 ∧ 2 * e.val + 1 - r.val ≤ n) →
        splineQuasiInterpMatrix n p r k = 0 := by
    intro e he_lo he_hi k hk_lo hk_hi r hr
    rw [splineQuasiInterpMatrix_apply_of_le hn hpn r k]
    have hk_rev := Fin.val_rev k
    have h1 : ¬ (min (n - p) (k.val - p / 2) ≤ r.val ∧
        r.val ≤ min (n - p) (k.val - p / 2) + p) := by omega
    have h2 : ¬ ((n - p) - min (n - p) ((Fin.rev k).val - p / 2) ≤ r.val ∧
        r.val ≤ (n - p) - min (n - p) ((Fin.rev k).val - p / 2) + p) := by omega
    dsimp only
    unfold localWinPoly
    rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2),
      add_zero, smul_zero]
    simp [BSpline.deBoorFixDual_def]
  have hmain := abs_integral_sub_unitClampedQI_le_of_even hp hn
    (isClampedGrid_uniformOpenKnotVector (n := n) (p := p) zero_lt_one)
    (uniformOpenKnotVector_degree n p 0 1)
    (numBasis_uniformOpenKnotVector hn p 0 1)
    (firstKnot_uniformOpenKnotVector n p 0 1)
    (lastKnot_uniformOpenKnotVector n p 0 1)
    (fun j ↦ by simpa using expandedKnot_uniformOpenKnotVector hn p 0 1 j)
    (sum_abs_splineQuasiInterpMatrix_col_le hn hpn)
    (fun r m hA ↦ by
      by_contra hgt; exact hA (splineQuasiInterpMatrix_eq_zero_of_bandwidth (not_le.mp hgt)))
    (fun {P} hP x hx ↦ by
      rw [hunit_eq]; exact nodalSplineQuasiInterp_eval_poly hn hpn zero_lt_one hP hx)
    (fun {P} hP ↦ by
      simp_rw [hunit_eq]
      rw [← splineQuasiInterpQuad_eq_integral hn zero_lt_one]
      exact splineQuasiInterpQuad_eval_poly_of_even hp hn hpn 0 1 hP)
    (fun {e} he_lo he_hi {m m'} hm_lo hm_hi hmm {r r'} hrr ↦
      splineQuasiInterpMatrix_interior_reflect hn hpn he_lo he_hi hm_lo hm_hi hmm hrr)
    hA_zero hg hB
  simp_rw [hunit_eq] at hmain
  rw [← splineQuasiInterpQuad_eq_integral hn zero_lt_one] at hmain
  refine hmain.trans_eq ?_
  rw [splineQuasiInterpEvenQuadErrorConst_apply]; push_cast; ring

/-- **Even-degree mesh-independent superconvergent quadrature error bound** (`ContDiffOn` form) of
order `O((b - a) * ((b - a) / n) ^ (p + 2))` for $C^{p+2}$ integrands when `Even p`, with explicit
constant `splineQuasiInterpEvenQuadErrorConst p` independent of `n, a, b, g, B`. -/
theorem abs_integral_sub_splineQuasiInterpQuad_le_of_even_of_contDiffOn {n p : ℕ} (hp : Even p)
    (hn : 1 ≤ n) (hpn : p ≤ n) {a b B : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ (p + 2) g (Set.Icc a b))
    (hB : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin (p + 2) g (Set.Icc a b) t‖ ≤ B) :
    |(∫ x in a..b, g x) - splineQuasiInterpQuad n p a b g| ≤
      splineQuasiInterpEvenQuadErrorConst p * (b - a) * ((b - a) / (n : ℝ)) ^ (p + 2) * B := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let g₀ : ℝ → ℝ := fun u ↦ g (a + u * (b - a))
  have hmaps : Set.MapsTo (fun u : ℝ ↦ a + u * (b - a)) (Set.Icc 0 1) (Set.Icc a b) :=
    fun u hu ↦ ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hg₀ : ContDiffOn ℝ (p + 2) g₀ (Set.Icc 0 1) :=
    hg.comp (by fun_prop : ContDiff ℝ (p + 2) (fun u : ℝ ↦ a + u * (b - a))).contDiffOn hmaps
  have hB₀ : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (p + 2) g₀ (Set.Icc 0 1) u‖ ≤ (b - a) ^ (p + 2) * B := fun u hu ↦ by
    rw [iteratedDerivWithin_comp_affine_Icc hab (p + 2) hg u hu, norm_mul,
      Real.norm_eq_abs, abs_of_pos (pow_pos hba _)]
    exact mul_le_mul_of_nonneg_left (hB _ (hmaps hu)) (pow_nonneg hba.le _)
  have hint_eq : (∫ x in a..b, g x) = (b - a) * ∫ u in (0 : ℝ)..1, g₀ u := by
    have h := intervalIntegral.integral_comp_mul_add (f := g) (a := (0 : ℝ)) (b := 1) hba.ne' a
    simp only [mul_zero, zero_add, mul_one, show b - a + a = b by ring, smul_eq_mul] at h
    have hfun : (fun u : ℝ ↦ g ((b - a) * u + a)) = g₀ := by ext u; dsimp [g₀]; ring_nf
    rw [hfun] at h
    have := congrArg (fun z ↦ (b - a) * z) h
    simp only [mul_inv_cancel_left₀ hba.ne'] at this
    exact this.symm
  have hquad_eq : splineQuasiInterpQuad n p a b g = (b - a) * splineQuasiInterpQuad n p 0 1 g₀ := by
    rw [splineQuasiInterpQuad_apply, splineQuasiInterpQuad_apply, dotProduct, dotProduct,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [splineQuasiInterpWeights_eq_mul_unit hn p a b r, uniformBreakpoint_eq_affine,
      uniformBreakpoint_eq_affine]
    dsimp only [g₀]; simp [mul_assoc]
  rw [hint_eq, hquad_eq, ← mul_sub, abs_mul, abs_of_pos hba]
  calc (b - a) * |(∫ u in (0 : ℝ)..1, g₀ u) - splineQuasiInterpQuad n p 0 1 g₀|
      ≤ (b - a) * (splineQuasiInterpEvenQuadErrorConst p * (1 / (n : ℝ)) ^ (p + 2) *
          ((b - a) ^ (p + 2) * B)) :=
        mul_le_mul_of_nonneg_left
          (abs_integral_sub_splineQuasiInterpQuad_unit_le_of_even hp hn hpn hg₀ hB₀) hba.le
    _ = splineQuasiInterpEvenQuadErrorConst p * (b - a) * ((b - a) / (n : ℝ)) ^ (p + 2) * B := by
        rw [div_pow, div_pow, one_pow]; ring

/-- **Even-degree mesh-independent superconvergent quadrature error bound** (global `ContDiff` form)
of order `O((b - a) * ((b - a) / n) ^ (p + 2))` for $C^{p+2}$ integrands when `Even p`. -/
theorem abs_integral_sub_splineQuasiInterpQuad_le_of_even {n p : ℕ} (hp : Even p)
    (hn : 1 ≤ n) (hpn : p ≤ n) {a b B : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ContDiff ℝ (p + 2) g)
    (hB : ∀ t ∈ Set.Icc a b, |iteratedDeriv (p + 2) g t| ≤ B) :
    |(∫ x in a..b, g x) - splineQuasiInterpQuad n p a b g| ≤
      splineQuasiInterpEvenQuadErrorConst p * (b - a) * ((b - a) / (n : ℝ)) ^ (p + 2) * B :=
  abs_integral_sub_splineQuasiInterpQuad_le_of_even_of_contDiffOn hp hn hpn hab hg.contDiffOn
    fun t ht ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hg.contDiffAt ht,
        Real.norm_eq_abs]
      exact hB t ht

/-! ### 5. Concrete Superconvergence and Sharpness Witnesses (`p = 2, n = 2`) -/

/-- **Positive superconvergence witness** (`p = 2, n = 2`): the quadratic spline quasi-interpolation
quadrature rule on `[0, 1]` integrates `t ↦ t ^ 3` (`deg = 3 = p + 1`) exactly to `1 / 4`. -/
theorem splineQuasiInterpQuad_two_two_cube :
    splineQuasiInterpQuad 2 2 0 1 (fun t ↦ t ^ 3) = ∫ x in (0 : ℝ)..1, x ^ 3 ∧
      splineQuasiInterpQuad 2 2 0 1 (fun t ↦ t ^ 3) = 1 / 4 := by
  have hexact : splineQuasiInterpQuad 2 2 0 1 (fun t ↦ ((X ^ 3 : ℝ[X]).eval t)) =
      ∫ x in (0 : ℝ)..1, (X ^ 3 : ℝ[X]).eval x :=
    splineQuasiInterpQuad_eval_poly_of_even ⟨1, rfl⟩ (by decide) le_rfl 0 1 (by simp)
  simp only [eval_pow, eval_X] at hexact
  have hint : (∫ x in (0 : ℝ)..1, x ^ 3) = 1 / 4 := by rw [integral_pow]; norm_num
  exact ⟨hexact, hexact.trans hint⟩

/-- **Sharpness witness** (`p = 2, n = 2`): the quadratic spline quasi-interpolation quadrature rule
on `[0, 1]` evaluates `t ↦ t ^ 4` to `5 / 24 ≠ 1 / 5 = ∫ x in 0..1, x ^ 4`, proving that even-degree
`p + 1` exactness does not extend to degree `p + 2 = 4`. -/
theorem splineQuasiInterpQuad_two_two_fourth_pow_ne :
    splineQuasiInterpQuad 2 2 0 1 (fun t ↦ t ^ 4) = 5 / 24 ∧
      splineQuasiInterpQuad 2 2 0 1 (fun t ↦ t ^ 4) ≠ ∫ x in (0 : ℝ)..1, x ^ 4 ∧
      ¬ (splineQuasiInterpUnitRule 2 2).IsExactOfDegree 4 := by
  let P : ℝ[X] := C (7 / 4 : ℝ) * X ^ 2 - C (3 / 4 : ℝ) * X
  have hP_deg : P.natDegree ≤ 3 := (Polynomial.natDegree_sub_le _ _).trans (max_le
    ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
    ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  have hnodes : ∀ r : Fin 3,
      (uniformBreakpoint 2 0 1 r) ^ 4 = P.eval (uniformBreakpoint 2 0 1 r) := fun r ↦ by
    fin_cases r <;> simp [P, uniformBreakpoint_apply] <;> norm_num
  have hquad_eq : splineQuasiInterpQuad 2 2 0 1 (fun t ↦ t ^ 4) =
      splineQuasiInterpQuad 2 2 0 1 (fun t ↦ P.eval t) :=
    splineQuasiInterpQuad_congr 2 2 0 1 hnodes
  have hexactP : splineQuasiInterpQuad 2 2 0 1 (fun t ↦ P.eval t) = ∫ x in (0 : ℝ)..1, P.eval x :=
    splineQuasiInterpQuad_eval_poly_of_even ⟨1, rfl⟩ (by decide) le_rfl 0 1 hP_deg
  have hintP : (∫ x in (0 : ℝ)..1, P.eval x) = 5 / 24 := by
    simp only [P, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
    rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun x : ℝ ↦ 7 / 4 * x ^ 2).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun x : ℝ ↦ 3 / 4 * x).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_id]
    norm_num
  have hval : splineQuasiInterpQuad 2 2 0 1 (fun t ↦ t ^ 4) = 5 / 24 :=
    hquad_eq.trans (hexactP.trans hintP)
  have hint4 : (∫ x in (0 : ℝ)..1, x ^ 4) = 1 / 5 := by rw [integral_pow]; norm_num
  refine ⟨hval, by rw [hval, hint4]; norm_num, fun hdeg4 ↦ ?_⟩
  have hpow := hdeg4.eval_pow (k := 4) le_rfl
  have h := splineQuasiInterpQuad_eq_evalInterval (by decide : 1 ≤ 2) 2 0 1 (fun t ↦ t ^ 4)
  rw [sub_zero, UnitRule.evalInterval_eq_smul_eval, one_smul] at h
  simp only [zero_add, one_mul] at h
  rw [← h, hval] at hpow; norm_num at hpow

end Quadrature
