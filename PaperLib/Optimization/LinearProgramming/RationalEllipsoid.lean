module

public import CslibFrontier.Algorithms.Ellipsoid.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Precision Rational Central-Cut Ellipsoid Step

This module formalizes one finite-precision rational central-cut ellipsoid update
[Grötschel–Lovász–Schrijver 1988, Section 3.2] on top of the exact real geometry in
`CslibFrontier.Algorithms.Ellipsoid.Basic` (`Matrix.centralCutShape`, `Matrix.centralCutCenter`,
`Matrix.ellipsoid_inter_halfspace_subset`, `Matrix.volume_ellipsoid`).

Each step performs exact rational matrix-vector arithmetic, computes an upper-bounding rational
square root of `aᵀ A a` via `Nat.sqrt`, inflates the shape matrix by `1 + 1 / (8 d (d + 1))`,
rounds all entries of the center and symmetric shape matrix to a dyadic grid `2 ^ (-p) ℤ`, and adds
the diagonal compensation `(d / 2 ^ p) • I`.

## Main definitions

* `PaperLib.Optimization.RationalEllipsoid.toVec`, `PaperLib.Optimization.RationalEllipsoid.toMat`:
  real semantics of list-encoded rational vectors and matrices.
* `PaperLib.Optimization.RationalEllipsoid.qRound`,
  `PaperLib.Optimization.RationalEllipsoid.qCeilSqrt`,
  `PaperLib.Optimization.RationalEllipsoid.qNormalizeCut`,
  `PaperLib.Optimization.RationalEllipsoid.qSymRoundAddDiag`,
  `PaperLib.Optimization.RationalEllipsoid.rationalCutUpdate`: finite-precision rational cut step.

## Main results

* `PaperLib.Optimization.RationalEllipsoid.loewner_inv_le`,
  `PaperLib.Optimization.RationalEllipsoid.loewner_det_le`: Loewner-order inverse reversal and
  determinant monotonicity for positive definite real matrices.
* `PaperLib.Optimization.RationalEllipsoid.ball_subset_ellipsoid_loewner_lower`: any ellipsoid
  containing a ball of radius `r` satisfies `r² • I ⪯ A`.
* `PaperLib.Optimization.RationalEllipsoid.rationalCutUpdate_spec`: positive definiteness, exact
  half-ellipsoid containment, per-step volume shrinkage by `exp (-1 / (4 (d + 1)))`, and
  quadratic-form growth bound for one finite-precision rational central-cut step.

## References

* M. Grötschel, L. Lovász, and A. Schrijver, *Geometric Algorithms and Combinatorial
  Optimization*, Springer, 1988, Section 3.2.
* L. G. Khachiyan, *A polynomial algorithm in linear programming*, Doklady Akademii Nauk SSSR 244
  (1979), 1093–1096.
-/

public section

namespace PaperLib

namespace Optimization

namespace RationalEllipsoid

open Finset Matrix MeasureTheory
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Real semantics and rational linear algebra primitives -/

/-- Interpret a `List ℚ` as a vector in `Fin d → ℝ` (padding missing entries with `0`). -/
def toVec (d : ℕ) (v : List ℚ) : Fin d → ℝ :=
  fun i => (v.getD i.1 0 : ℝ)

theorem toVec_apply (d : ℕ) (v : List ℚ) (i : Fin d) : toVec d v i = (v.getD i.1 0 : ℝ) := by rfl

@[simp]
theorem toVec_nil (d : ℕ) : toVec d [] = 0 := by
  ext i; simp [toVec]

/-- Interpret a `List (List ℚ)` as a `Matrix (Fin d) (Fin d) ℝ`. -/
def toMat (d : ℕ) (A : List (List ℚ)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => ((A.getD i.1 []).getD j.1 0 : ℝ)

theorem toMat_apply (d : ℕ) (A : List (List ℚ)) (i j : Fin d) :
    toMat d A i j = ((A.getD i.1 []).getD j.1 0 : ℝ) := by rfl

/-- Sum of a list of rationals. -/
@[expose] def qSum (l : List ℚ) : ℚ :=
  l.foldl (· + ·) 0

/-- Dot product of two list-encoded rational vectors of length `d`. -/
@[expose] def qDot (d : ℕ) (u v : List ℚ) : ℚ :=
  qSum ((List.range d).map fun i => u.getD i 0 * v.getD i 0)

/-- Matrix-vector product of a list-encoded rational `d × d` matrix and vector. -/
@[expose] def qMulVec (d : ℕ) (A : List (List ℚ)) (v : List ℚ) : List ℚ :=
  (List.range d).map fun i => qDot d (A.getD i []) v

/-- Round a rational `q` downward to the dyadic grid `2 ^ (-p) ℤ`. -/
def qRound (p : ℕ) (q : ℚ) : ℚ :=
  ((Rat.floor (q * ((2 ^ p : ℕ) : ℚ)) : ℤ) : ℚ) / ((2 ^ p : ℕ) : ℚ)

theorem qRound_eq_div (p : ℕ) (q : ℚ) :
    qRound p q = ((Rat.floor (q * ((2 ^ p : ℕ) : ℚ)) : ℤ) : ℚ) / ((2 ^ p : ℕ) : ℚ) := by rfl

@[simp]
theorem qRound_zero (p : ℕ) : qRound p 0 = 0 := by
  simp only [qRound, zero_mul]
  change ((Rat.floor 0 : ℤ) : ℚ) / ((2 ^ p : ℕ) : ℚ) = 0
  rw [show Rat.floor 0 = 0 from rfl, Int.cast_zero, zero_div]

theorem den_qRound_dvd (p : ℕ) (q : ℚ) : (qRound p q).den ∣ 2 ^ p := by
  unfold qRound
  have h : (((Rat.floor (q * ((2 ^ p : ℕ) : ℚ)) : ℤ) : ℚ) / ((2 ^ p : ℕ) : ℚ)) =
      Rat.divInt (Rat.floor (q * ((2 ^ p : ℕ) : ℚ))) ((2 ^ p : ℕ) : ℤ) := by
    rw [Rat.divInt_eq_div]; push_cast; rfl
  rw [h]
  exact Int.natCast_dvd_natCast.mp
    (Rat.den_dvd (Rat.floor (q * ((2 ^ p : ℕ) : ℚ))) ((2 ^ p : ℕ) : ℤ))

theorem den_qRound_add_pad_dvd (d p : ℕ) (q : ℚ) :
    (qRound p q + (d : ℚ) / ((2 ^ p : ℕ) : ℚ)).den ∣ 2 ^ p := by
  unfold qRound
  rw [← add_div]
  have h : ((((Rat.floor (q * ((2 ^ p : ℕ) : ℚ)) : ℤ) : ℚ) + (d : ℚ)) / ((2 ^ p : ℕ) : ℚ)) =
      Rat.divInt (Rat.floor (q * ((2 ^ p : ℕ) : ℚ)) + (d : ℤ)) ((2 ^ p : ℕ) : ℤ) := by
    rw [Rat.divInt_eq_div]; push_cast; rfl
  rw [h]
  exact Int.natCast_dvd_natCast.mp
    (Rat.den_dvd (Rat.floor (q * ((2 ^ p : ℕ) : ℚ)) + (d : ℤ)) ((2 ^ p : ℕ) : ℤ))

/-- Upper-bounding rational square root `⌈√τ⌉` to dyadic precision `2 ^ (-s)` using `Nat.sqrt`. -/
@[expose] def qCeilSqrt (s : ℕ) (τ : ℚ) : ℚ :=
  let P : ℕ := 2 ^ (2 * s)
  let m : ℕ := Int.toNat (Rat.floor (τ * (P : ℚ))) + 1
  let k : ℕ := if m = 0 then 0 else (m - 1).sqrt + 1
  (k : ℚ) / ((2 ^ s : ℕ) : ℚ)

/-- Scale a rational vector `a` so its maximum absolute coordinate equals `1` (or `0` if zero). -/
@[expose] def qNormalizeCut (d : ℕ) (a : List ℚ) : List ℚ :=
  let m : ℚ := (List.range d).foldl
    (fun acc i =>
      let v := a.getD i 0
      let av := if v < 0 then -v else v
      if acc < av then av else acc)
    0
  if m = 0 then List.replicate d 0
  else (List.range d).map fun i => a.getD i 0 / m

/-- Symmetrize `M`, round every entry to `2 ^ (-p) ℤ`, and add `(d / 2 ^ p) • I`. -/
@[expose] def qSymRoundAddDiag (d p : ℕ) (M : List (List ℚ)) : List (List ℚ) :=
  let pad : ℚ := (d : ℚ) / ((2 ^ p : ℕ) : ℚ)
  (List.range d).map fun i =>
    (List.range d).map fun j =>
      let raw := if i ≤ j then (M.getD i []).getD j 0 else (M.getD j []).getD i 0
      let r := qRound p raw
      if i = j then r + pad else r

/-- One finite-precision rational central-cut update of `(A, c)` along normal `a`. -/
@[expose] def rationalCutUpdate (d p s : ℕ) (A : List (List ℚ)) (c a : List ℚ) :
    List (List ℚ) × List ℚ :=
  let a' := qNormalizeCut d a
  let Aa := qMulVec d A a'
  let τ := qDot d a' Aa
  let uq := qCeilSqrt s τ
  let bq := (List.range d).map fun i => Aa.getD i 0 / uq
  let cHat := (List.range d).map fun i => c.getD i 0 - bq.getD i 0 / ((d + 1 : ℕ) : ℚ)
  let cq := cHat.map (qRound p)
  let σ : ℚ := 1 + 1 / ((8 * d * (d + 1) : ℕ) : ℚ)
  let Ahat : List (List ℚ) :=
    if d = 1 then
      (List.range d).map fun i => (List.range d).map fun j => (A.getD i []).getD j 0 / 4
    else
      let c1 : ℚ := ((d * d : ℕ) : ℚ) / ((d * d - 1 : ℕ) : ℚ)
      let c2 : ℚ := (2 : ℚ) / ((d + 1 : ℕ) : ℚ)
      (List.range d).map fun i => (List.range d).map fun j =>
        c1 * ((A.getD i []).getD j 0 - c2 * (bq.getD i 0 * bq.getD j 0))
  let Asig : List (List ℚ) :=
    (List.range d).map fun i => (List.range d).map fun j => σ * (Ahat.getD i []).getD j 0
  (qSymRoundAddDiag d p Asig, cq)

@[simp]
theorem qSymRoundAddDiag_length (d p : ℕ) (M : List (List ℚ)) :
    (qSymRoundAddDiag d p M).length = d := by
  simp [qSymRoundAddDiag]

@[simp]
theorem rationalCutUpdate_fst_length (d p s : ℕ) (A : List (List ℚ)) (c a : List ℚ) :
    (rationalCutUpdate d p s A c a).1.length = d := by
  simp [rationalCutUpdate, qSymRoundAddDiag]

@[simp]
theorem rationalCutUpdate_snd_length (d p s : ℕ) (A : List (List ℚ)) (c a : List ℚ) :
    (rationalCutUpdate d p s A c a).2.length = d := by
  simp [rationalCutUpdate]

theorem rationalCutUpdate_fst_row_spec (d p s : ℕ) (A : List (List ℚ)) (c a : List ℚ)
    {row : List ℚ} (hrow : row ∈ (rationalCutUpdate d p s A c a).1) :
    ∃ i : Fin d, row.length = d ∧
      (∀ q ∈ row, q.den ∣ 2 ^ p) ∧
      ∀ (j : Fin d) (hj : j.1 < row.length),
        (row[j.1]'hj : ℝ) = toMat d (rationalCutUpdate d p s A c a).1 i j := by
  simp only [rationalCutUpdate, qSymRoundAddDiag, List.mem_map, List.mem_range] at hrow
  obtain ⟨i, hi, rfl⟩ := hrow
  refine ⟨⟨i, hi⟩, by simp, fun q hq => ?_, fun j hj => ?_⟩
  · simp only [List.mem_map, List.mem_range] at hq
    obtain ⟨j, _, rfl⟩ := hq
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]; exact den_qRound_add_pad_dvd d p _
    · simp only [hij, ↓reduceIte]; exact den_qRound_dvd p _
  · simp only [rationalCutUpdate, qSymRoundAddDiag, toMat, Matrix.of_apply, List.getElem_map,
      List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi, List.getElem?_range j.2, Option.map_some, Option.getD_some]

theorem rationalCutUpdate_snd_den_dvd (d p s : ℕ) (A : List (List ℚ)) (c a : List ℚ)
    {q : ℚ} (hq : q ∈ (rationalCutUpdate d p s A c a).2) :
    q.den ∣ 2 ^ p := by
  simp only [rationalCutUpdate, List.mem_map] at hq
  obtain ⟨_, _, rfl⟩ := hq
  exact den_qRound_dvd p _

/-! ### 2. Semantic correctness of rational primitives -/

theorem toVec_qDot (d : ℕ) (u v : List ℚ) :
    (qDot d u v : ℝ) = toVec d u ⬝ᵥ toVec d v := by
  have hfold : ∀ (l : List ℚ) (acc : ℚ), ((l.foldl (· + ·) acc : ℚ) : ℝ) =
      (acc : ℝ) + (l.map fun q : ℚ => (q : ℝ)).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
        intro acc
        rw [List.foldl_cons, ih (acc + x), List.map_cons, List.sum_cons, Rat.cast_add]
        ring
  have hsum : ∀ (n : ℕ) (f : ℕ → ℝ), ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
        simp
  simp only [qDot, qSum, hfold, Rat.cast_zero, zero_add, List.map_map, Function.comp_def,
    Rat.cast_mul, dotProduct, toVec]
  rw [hsum, ← Fin.sum_univ_eq_sum_range]

theorem toVec_qMulVec (d : ℕ) (A : List (List ℚ)) (v : List ℚ) :
    toVec d (qMulVec d A v) = toMat d A *ᵥ toVec d v := by
  ext i
  simp only [toVec, qMulVec, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range i.2, Option.map_some, Option.getD_some, mulVec, dotProduct, toMat,
    Matrix.of_apply]
  exact toVec_qDot d (A.getD i.1 []) v

theorem qRound_bounds (p : ℕ) (q : ℚ) :
    (qRound p q : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) < (qRound p q : ℝ) + ((2 : ℝ) ^ p)⁻¹ := by
  have hP : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have hfl : ((Rat.floor (q * ((2 ^ p : ℕ) : ℚ)) : ℤ) : ℝ) ≤ (q : ℝ) * (2 : ℝ) ^ p := by
    have h : ((Rat.floor (q * ((2 ^ p : ℕ) : ℚ)) : ℤ) : ℚ) ≤ q * ((2 ^ p : ℕ) : ℚ) :=
      Int.floor_le (q * ((2 ^ p : ℕ) : ℚ))
    exact_mod_cast h
  have hlt : (q : ℝ) * (2 : ℝ) ^ p < ((Rat.floor (q * ((2 ^ p : ℕ) : ℚ)) : ℤ) : ℝ) + 1 := by
    have h : q * ((2 ^ p : ℕ) : ℚ) < ((Rat.floor (q * ((2 ^ p : ℕ) : ℚ)) : ℤ) : ℚ) + 1 :=
      Int.lt_floor_add_one (q * ((2 ^ p : ℕ) : ℚ))
    exact_mod_cast h
  have hcast : (qRound p q : ℝ) = ((Rat.floor (q * ((2 ^ p : ℕ) : ℚ)) : ℤ) : ℝ) / (2 : ℝ) ^ p := by
    simp [qRound]
  rw [hcast]
  constructor
  · exact (div_le_iff₀ hP).mpr hfl
  · have : ((Rat.floor (q * ((2 ^ p : ℕ) : ℚ)) : ℤ) : ℝ) / (2 : ℝ) ^ p + ((2 : ℝ) ^ p)⁻¹ =
        (((Rat.floor (q * ((2 ^ p : ℕ) : ℚ)) : ℤ) : ℝ) + 1) / (2 : ℝ) ^ p := by
      field_simp [hP.ne']
    rw [this]
    exact (lt_div_iff₀ hP).mpr hlt

theorem abs_qRound_sub_le (p : ℕ) (q : ℚ) :
    |(qRound p q : ℝ) - (q : ℝ)| ≤ ((2 : ℝ) ^ p)⁻¹ := by
  obtain ⟨h1, h2⟩ := qRound_bounds p q
  rw [abs_le]
  constructor <;> linarith

theorem qCeilSqrt_bounds {s : ℕ} {τ : ℚ} (hτ : 0 < τ) :
    Real.sqrt (τ : ℝ) ≤ (qCeilSqrt s τ : ℝ) ∧
      (qCeilSqrt s τ : ℝ) ≤ Real.sqrt (τ : ℝ) + ((2 : ℝ) ^ s)⁻¹ := by
  have hP : (0 : ℚ) < ((2 ^ (2 * s) : ℕ) : ℚ) := by positivity
  have hPs : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hτP : (0 : ℚ) < τ * ((2 ^ (2 * s) : ℕ) : ℚ) := mul_pos hτ hP
  have hfl_nn : (0 : ℤ) ≤ Rat.floor (τ * ((2 ^ (2 * s) : ℕ) : ℚ)) :=
    Int.floor_nonneg.mpr hτP.le
  set m : ℕ := Int.toNat (Rat.floor (τ * ((2 ^ (2 * s) : ℕ) : ℚ))) + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  set k : ℕ := (m - 1).sqrt + 1
  have hq : (qCeilSqrt s τ : ℝ) = (k : ℝ) / (2 : ℝ) ^ s := by
    unfold qCeilSqrt
    dsimp only
    simp only [Nat.succ_ne_zero, ↓reduceIte, Rat.cast_div, Rat.cast_natCast, Nat.cast_pow,
      Nat.cast_ofNat, k, m]
    push_cast; rfl
  rw [hq]
  have hm_cast : (m : ℝ) = ((Rat.floor (τ * ((2 ^ (2 * s) : ℕ) : ℚ)) : ℤ) : ℝ) + 1 := by
    have : ((Int.toNat (Rat.floor (τ * ((2 ^ (2 * s) : ℕ) : ℚ))) : ℕ) : ℤ) =
        Rat.floor (τ * ((2 ^ (2 * s) : ℕ) : ℚ)) := Int.toNat_of_nonneg hfl_nn
    simp only [m, Nat.cast_add, Nat.cast_one]
    exact_mod_cast congrArg (· + (1 : ℤ)) this
  have hlt_m : (τ : ℝ) * (2 : ℝ) ^ (2 * s) < (m : ℝ) := by
    rw [hm_cast]
    have h : τ * ((2 ^ (2 * s) : ℕ) : ℚ) <
        ((Rat.floor (τ * ((2 ^ (2 * s) : ℕ) : ℚ)) : ℤ) : ℚ) + 1 :=
      Int.lt_floor_add_one (τ * ((2 ^ (2 * s) : ℕ) : ℚ))
    exact_mod_cast h
  have hm1_le : ((m - 1 : ℕ) : ℝ) ≤ (τ : ℝ) * (2 : ℝ) ^ (2 * s) := by
    have : (m - 1 : ℕ) = Int.toNat (Rat.floor (τ * ((2 ^ (2 * s) : ℕ) : ℚ))) :=
      Nat.add_sub_cancel _ 1
    rw [this]
    have h1 : ((Int.toNat (Rat.floor (τ * ((2 ^ (2 * s) : ℕ) : ℚ))) : ℕ) : ℤ) =
        Rat.floor (τ * ((2 ^ (2 * s) : ℕ) : ℚ)) := Int.toNat_of_nonneg hfl_nn
    have h2 : ((Rat.floor (τ * ((2 ^ (2 * s) : ℕ) : ℚ)) : ℤ) : ℚ) ≤
        τ * ((2 ^ (2 * s) : ℕ) : ℚ) := Int.floor_le (τ * ((2 ^ (2 * s) : ℕ) : ℚ))
    have h3 : ((Int.toNat (Rat.floor (τ * ((2 ^ (2 * s) : ℕ) : ℚ))) : ℕ) : ℝ) =
        ((Rat.floor (τ * ((2 ^ (2 * s) : ℕ) : ℚ)) : ℤ) : ℝ) := by exact_mod_cast h1
    rw [h3]
    exact_mod_cast h2
  constructor
  · have hm_le_ksq : (m : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : m ≤ k * k := by
        dsimp [k]
        have h1 := Nat.lt_succ_sqrt (m - 1)
        rw [Nat.succ_eq_add_one] at h1
        omega
      exact_mod_cast (by simpa [sq] using this : m ≤ k ^ 2)
    have hsq : (τ : ℝ) ≤ ((k : ℝ) / (2 : ℝ) ^ s) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      have hpow : ((2 : ℝ) ^ s) ^ 2 = (2 : ℝ) ^ (2 * s) := by rw [← pow_mul, mul_comm]
      rw [hpow]
      linarith
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  · have hksq : (((m - 1).sqrt : ℕ) : ℝ) ^ 2 ≤ (τ : ℝ) * (2 : ℝ) ^ (2 * s) := by
      have h1 : ((m - 1).sqrt) ^ 2 ≤ m - 1 := by simpa [sq] using Nat.sqrt_le (m - 1)
      exact (by exact_mod_cast h1 : (((m - 1).sqrt : ℕ) : ℝ) ^ 2 ≤ ((m - 1 : ℕ) : ℝ)).trans hm1_le
    have hk1 : (((m - 1).sqrt : ℕ) : ℝ) ≤ Real.sqrt (τ : ℝ) * (2 : ℝ) ^ s := by
      have hsq : ((((m - 1).sqrt : ℕ) : ℝ)) ^ 2 ≤ (Real.sqrt (τ : ℝ) * (2 : ℝ) ^ s) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by exact_mod_cast hτ.le), ← pow_mul, mul_comm s 2]
        exact hksq
      have hnn : 0 ≤ Real.sqrt (τ : ℝ) * (2 : ℝ) ^ s := by positivity
      nlinarith [sq_nonneg ((((m - 1).sqrt : ℕ) : ℝ) - Real.sqrt (τ : ℝ) * (2 : ℝ) ^ s)]
    have hk_cast : (k : ℝ) = (((m - 1).sqrt : ℕ) : ℝ) + 1 := by
      simp [k]
    rw [hk_cast, add_div, div_eq_inv_mul (1 : ℝ), mul_one]
    have hdiv : (((m - 1).sqrt : ℕ) : ℝ) / (2 : ℝ) ^ s ≤ Real.sqrt (τ : ℝ) :=
      (div_le_iff₀ hPs).mpr hk1
    linarith

/-! ### 3. Loewner order lemmas for real positive definite matrices -/

open scoped MatrixOrder in
/-- Loewner order reversal for inverses of real symmetric positive definite matrices. -/
theorem loewner_inv_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hle : ∀ v : Fin n → ℝ, v ⬝ᵥ (A *ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v)) :
    ∀ v : Fin n → ℝ, v ⬝ᵥ (B⁻¹ *ᵥ v) ≤ v ⬝ᵥ (A⁻¹ *ᵥ v) := by
  intro v
  by_cases hv : v = 0
  · simp [hv]
  · set x : Fin n → ℝ := B⁻¹ *ᵥ v
    set y : Fin n → ℝ := A⁻¹ *ᵥ v
    have hBinv : v ⬝ᵥ (B⁻¹ *ᵥ v) = y ⬝ᵥ (A *ᵥ x) := by
      have hAy : A *ᵥ y = v := by
        dsimp [y]
        rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).mp hA.isUnit), one_mulVec]
      calc v ⬝ᵥ (B⁻¹ *ᵥ v) = (A *ᵥ y) ⬝ᵥ x := by rw [hAy]
        _ = x ⬝ᵥ (A *ᵥ y) := dotProduct_comm _ _
        _ = y ⬝ᵥ (A *ᵥ x) := hA.isHermitian.isSymm.dotProduct_mulVec_comm.symm
    have hcs := hA.star_dotProduct_mulVec_mul_le y x
    simp only [star_trivial] at hcs
    have hyAy : y ⬝ᵥ (A *ᵥ y) = v ⬝ᵥ (A⁻¹ *ᵥ v) := by
      have hAy : A *ᵥ y = v := by
        dsimp [y]
        rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).mp hA.isUnit), one_mulVec]
      rw [hAy, dotProduct_comm]
    have hxBx : x ⬝ᵥ (B *ᵥ x) = v ⬝ᵥ (B⁻¹ *ᵥ v) := by
      have hBx : B *ᵥ x = v := by
        dsimp [x]
        rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det B).mp hB.isUnit), one_mulVec]
      rw [hBx, dotProduct_comm]
    have hxle : x ⬝ᵥ (A *ᵥ x) ≤ v ⬝ᵥ (B⁻¹ *ᵥ v) := (hle x).trans_eq hxBx
    have hpos : 0 < v ⬝ᵥ (B⁻¹ *ᵥ v) := by simpa using hB.inv.dotProduct_mulVec_pos hv
    have hnnA : 0 ≤ v ⬝ᵥ (A⁻¹ *ᵥ v) := by simpa using hA.inv.posSemidef.dotProduct_mulVec_nonneg v
    have hsq : (v ⬝ᵥ (B⁻¹ *ᵥ v)) ^ 2 ≤ (v ⬝ᵥ (A⁻¹ *ᵥ v)) * (v ⬝ᵥ (B⁻¹ *ᵥ v)) := by
      calc (v ⬝ᵥ (B⁻¹ *ᵥ v)) ^ 2
          = (y ⬝ᵥ (A *ᵥ x)) * (y ⬝ᵥ (A *ᵥ x)) := by rw [sq, hBinv]
        _ ≤ (y ⬝ᵥ (A *ᵥ y)) * (x ⬝ᵥ (A *ᵥ x)) := hcs
        _ ≤ (v ⬝ᵥ (A⁻¹ *ᵥ v)) * (v ⬝ᵥ (B⁻¹ *ᵥ v)) := by
            rw [hyAy]; exact mul_le_mul_of_nonneg_left hxle hnnA
    nlinarith

open scoped MatrixOrder in
/-- Loewner-order monotonicity of determinant for real positive definite matrices. -/
theorem loewner_det_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hle : ∀ v : Fin n → ℝ, v ⬝ᵥ (A *ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v)) : A.det ≤ B.det := by
  set S := CFC.sqrt A
  have hSn : 0 ≤ S := CFC.sqrt_nonneg A
  have hSherm : S.IsHermitian := (nonneg_iff_posSemidef.mp hSn).isHermitian
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hSdet : S.det = √A.det := by simpa using hA.posSemidef.det_sqrt
  have hSdet0 : S.det ≠ 0 := by rw [hSdet]; exact (Real.sqrt_pos.mpr hA.det_pos).ne'
  have hSunit : IsUnit S := (isUnit_iff_isUnit_det S).mpr (isUnit_iff_ne_zero.mpr hSdet0)
  have hST : Sᵀ = S := hSherm.isSymm.eq
  have hSinvT : (S⁻¹)ᵀ = S⁻¹ := by rw [transpose_nonsing_inv, hST]
  let M : Matrix (Fin n) (Fin n) ℝ := S⁻¹ * B * S⁻¹
  have hMherm : M.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp only [M, transpose_mul, hSinvT, hB.isHermitian.isSymm.eq, Matrix.mul_assoc]
  have hMge : ∀ v : Fin n → ℝ, v ⬝ᵥ v ≤ v ⬝ᵥ (M *ᵥ v) := by
    intro v
    set u := S⁻¹ *ᵥ v
    have hSu : S *ᵥ u = v := by
      dsimp [u]
      rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det S).mp hSunit), one_mulVec]
    have hMuv : v ⬝ᵥ (M *ᵥ v) = u ⬝ᵥ (B *ᵥ u) := by
      calc v ⬝ᵥ (M *ᵥ v)
          = v ⬝ᵥ (S⁻¹ *ᵥ (B *ᵥ u)) := by
              simp only [M, u, Matrix.mul_assoc, ← mulVec_mulVec]
        _ = (v ᵥ* S⁻¹) ⬝ᵥ (B *ᵥ u) := dotProduct_mulVec _ _ _
        _ = (S⁻¹ᵀ *ᵥ v) ⬝ᵥ (B *ᵥ u) := by rw [mulVec_transpose]
        _ = u ⬝ᵥ (B *ᵥ u) := by rw [hSinvT]
    have hAuu : u ⬝ᵥ (A *ᵥ u) = v ⬝ᵥ v := by
      calc u ⬝ᵥ (A *ᵥ u)
          = u ⬝ᵥ (S *ᵥ (S *ᵥ u)) := by rw [← hSS, ← mulVec_mulVec]
        _ = (u ᵥ* S) ⬝ᵥ (S *ᵥ u) := dotProduct_mulVec _ _ _
        _ = (Sᵀ *ᵥ u) ⬝ᵥ (S *ᵥ u) := by rw [mulVec_transpose]
        _ = v ⬝ᵥ v := by rw [hST, hSu]
    rw [hMuv, ← hAuu]
    exact hle u
  have hMdet : 1 ≤ M.det := by
    rw [hMherm.det_eq_prod_eigenvalues]
    have heig_ge : ∀ i : Fin n, (1 : ℝ) ≤ hMherm.eigenvalues i := fun i => by
      let vi : Fin n → ℝ := fun j => hMherm.eigenvectorBasis i j
      have hnorm : vi ⬝ᵥ vi = 1 := by
        have h1 : ‖hMherm.eigenvectorBasis i‖ ^ 2 = 1 := by
          rw [hMherm.eigenvectorBasis.orthonormal.1 i, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at h1
        simpa [dotProduct, vi, sq, Real.norm_eq_abs, sq_abs] using h1
      have heig : M *ᵥ vi = (hMherm.eigenvalues i) • vi := by
        simpa [vi] using hMherm.mulVec_eigenvectorBasis i
      have hval := hMge vi
      rw [heig, dotProduct_smul, smul_eq_mul, hnorm, mul_one] at hval
      exact hval
    have hprod_ge : ∀ s : Finset (Fin n), 1 ≤ ∏ i ∈ s, hMherm.eigenvalues i := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          exact one_le_mul_of_one_le_of_one_le (heig_ge a) ih
    exact hprod_ge Finset.univ
  have hdet_eq : M.det = B.det / A.det := by
    simp only [M, det_mul, det_nonsing_inv, Ring.inverse_eq_inv']
    have hsq : S.det * S.det = A.det := by rw [← det_mul, hSS]
    have hA0 : A.det ≠ 0 := hA.det_pos.ne'
    field_simp [hSdet0, hA0]
    rw [sq, hsq]; ring
  rw [hdet_eq, one_le_div hA.det_pos] at hMdet
  exact hMdet

/-- If an ellipsoid `E(A, c)` contains a ball of radius `r > 0` around `z`, then `r² • I ⪯ A`. -/
theorem ball_subset_ellipsoid_loewner_lower {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {c z : Fin n → ℝ} {r : ℝ} (hr : 0 < r)
    (hsub : {x | (x - z) ⬝ᵥ (x - z) ≤ r ^ 2} ⊆ ellipsoid A c) :
    ∀ v : Fin n → ℝ, r ^ 2 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v) := by
  have hinv_ub : ∀ v : Fin n → ℝ, v ⬝ᵥ (A⁻¹ *ᵥ v) ≤ r⁻¹ ^ 2 * (v ⬝ᵥ v) := by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    · have hvn : 0 < v ⬝ᵥ v := by
        have : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
        obtain ⟨i, hi⟩ := this
        exact lt_of_lt_of_le (mul_self_pos.mpr hi)
          (Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i))
      set α : ℝ := r / Real.sqrt (v ⬝ᵥ v)
      have hα : 0 < α := div_pos hr (Real.sqrt_pos.mpr hvn)
      have hmem1 : z + α • v ∈ ellipsoid A c := by
        refine hsub ?_
        simp only [Set.mem_ofPred_eq, add_sub_cancel_left, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, ← mul_assoc]
        have : α * α * (v ⬝ᵥ v) = r ^ 2 := by
          dsimp [α]; field_simp [(Real.sqrt_pos.mpr hvn).ne']
          rw [Real.sq_sqrt hvn.le]
        exact le_of_eq this
      have hmem2 : z - α • v ∈ ellipsoid A c := by
        refine hsub ?_
        simp only [Set.mem_ofPred_eq, sub_sub_cancel_left, neg_dotProduct, dotProduct_neg,
          smul_dotProduct, dotProduct_smul, smul_eq_mul]
        have : -(α * -(α * (v ⬝ᵥ v))) = r ^ 2 := by
          dsimp [α]; field_simp [(Real.sqrt_pos.mpr hvn).ne']
          rw [Real.sq_sqrt hvn.le]
        exact le_of_eq this
      rw [mem_ellipsoid] at hmem1 hmem2
      set y := z - c
      set w := α • v
      have h1 : z + α • v - c = y + w := by dsimp [y, w]; abel
      have h2 : z - α • v - c = y - w := by dsimp [y, w]; abel
      rw [h1] at hmem1; rw [h2] at hmem2
      have hsym : ∀ x y : Fin n → ℝ, x ⬝ᵥ (A⁻¹ *ᵥ y) = y ⬝ᵥ (A⁻¹ *ᵥ x) :=
        fun _ _ => hA.inv.isHermitian.isSymm.dotProduct_mulVec_comm
      have hpar : (y + w) ⬝ᵥ (A⁻¹ *ᵥ (y + w)) + (y - w) ⬝ᵥ (A⁻¹ *ᵥ (y - w)) =
          2 * (y ⬝ᵥ (A⁻¹ *ᵥ y)) + 2 * (w ⬝ᵥ (A⁻¹ *ᵥ w)) := by
        simp only [mulVec_add, mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct,
          sub_dotProduct, hsym w y]
        ring
      have hy_nn : 0 ≤ y ⬝ᵥ (A⁻¹ *ᵥ y) := by
        simpa using hA.inv.posSemidef.dotProduct_mulVec_nonneg y
      have hw_le : w ⬝ᵥ (A⁻¹ *ᵥ w) ≤ 1 := by linarith
      have hw_eq : w ⬝ᵥ (A⁻¹ *ᵥ w) = α ^ 2 * (v ⬝ᵥ (A⁻¹ *ᵥ v)) := by
        simp only [w, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
      rw [hw_eq] at hw_le
      have hα2 : α ^ 2 = r ^ 2 / (v ⬝ᵥ v) := by
        dsimp [α]; rw [div_pow, Real.sq_sqrt hvn.le]
      rw [hα2] at hw_le
      have := (div_le_iff₀ hvn).mp (by
        have hmul : r ^ 2 * (v ⬝ᵥ (A⁻¹ *ᵥ v)) / (v ⬝ᵥ v) ≤ 1 := by
          simpa [div_mul_eq_mul_div] using hw_le
        exact hmul)
      rw [inv_pow, inv_mul_eq_div]
      exact (le_div_iff₀ (pow_pos hr 2)).mpr (by linarith)
  have h1 := loewner_inv_le hA.inv (PosDef.sq_smul_one (inv_ne_zero hr.ne')) (by
    intro v
    simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    exact hinv_ub v)
  intro v
  have hinv_inv : (A⁻¹)⁻¹ = A := nonsing_inv_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hA.isUnit)
  have hdiag : ((r⁻¹ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
    (r ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    refine inv_eq_left_inv ?_
    rw [smul_mul_smul_comm, Matrix.one_mul, inv_pow, mul_inv_cancel₀ (pow_pos hr 2).ne', one_smul]
  have h2 := h1 v
  rw [hinv_inv, hdiag, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at h2
  exact h2

/-! ### 4. Geometric guarantees of `rationalCutUpdate` -/

private theorem toMat_qSymRoundAddDiag_apply (d p : ℕ) (M : List (List ℚ)) (i j : Fin d) :
    toMat d (qSymRoundAddDiag d p M) i j =
      let raw := if i.1 ≤ j.1 then (M.getD i.1 []).getD j.1 0 else (M.getD j.1 []).getD i.1 0
      if i = j then (qRound p raw : ℝ) + (d : ℝ) * ((2 : ℝ) ^ p)⁻¹ else (qRound p raw : ℝ) := by
  simp only [toMat, Matrix.of_apply, qSymRoundAddDiag, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range i.2, List.getElem?_range j.2, Option.map_some,
    Option.getD_some]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Rat.cast_add, div_eq_mul_inv]
    push_cast; rfl
  · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    simp only [hij, hne, ↓reduceIte]

private theorem qNormalizeCut_spec {d : ℕ} (hd : 1 ≤ d) {a_list : List ℚ}
    (ha : toVec d a_list ≠ 0) :
    ∃ m : ℚ, 0 < m ∧ (∀ i : Fin d, |toVec d a_list i| ≤ (m : ℝ)) ∧
      (∃ i₀ : Fin d, |toVec d a_list i₀| = (m : ℝ)) ∧
      toVec d (qNormalizeCut d a_list) = ((m : ℝ)⁻¹) • toVec d a_list := by
  let step : ℚ → ℕ → ℚ := fun acc i =>
    let v := a_list.getD i 0
    let av := if v < 0 then -v else v
    if acc < av then av else acc
  have hfold : ∀ (k : ℕ),
      let m : ℚ := (List.range k).foldl step 0
      0 ≤ m ∧ (∀ i < k, |a_list.getD i 0| ≤ m) ∧
        (k = 0 ∨ m = 0 ∨ ∃ i < k, |a_list.getD i 0| = m) := by
    intro k
    induction k with
    | zero => exact ⟨le_rfl, fun _ h => (Nat.not_lt_zero _ h).elim, Or.inl rfl⟩
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev : ℚ := (List.range k).foldl step 0
      set v : ℚ := a_list.getD k 0
      set av : ℚ := if v < 0 then -v else v
      have hstep_eq : step prev k = if prev < av then av else prev := rfl
      rw [hstep_eq]
      have hav : av = |v| := by
        dsimp [av]; split_ifs with h
        · exact (abs_of_neg h).symm
        · exact (abs_of_nonneg (not_lt.mp h)).symm
      obtain ⟨hp0, hple, hpex⟩ := ih
      by_cases hlt : prev < av
      · simp only [hlt, ↓reduceIte]
        refine ⟨hp0.trans hlt.le, fun i hi => ?_, Or.inr (Or.inr ⟨k, Nat.lt_succ_self k,
          hav.symm⟩)⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
        · exact (hple i hi').trans hlt.le
        · exact hav.symm.le
      · simp only [hlt, ↓reduceIte]
        refine ⟨hp0, fun i hi => ?_, ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
          · exact hple i hi'
          · rw [← hav]; exact not_lt.mp hlt
        · rcases hpex with rfl | h0 | ⟨i, hi, heq⟩
          · right; left; rfl
          · right; left; exact h0
          · right; right; exact ⟨i, Nat.lt_succ_of_lt hi, heq⟩
  obtain ⟨hm0, hmle, hmex⟩ := hfold d
  set m : ℚ := (List.range d).foldl step 0
  have hm_ne : m ≠ 0 := by
    intro hmz
    apply ha
    ext i
    have h1 : |a_list.getD i.1 0| ≤ 0 := hmz ▸ hmle i.1 i.2
    have h2 : a_list.getD i.1 0 = 0 := abs_nonpos_iff.mp h1
    simp only [toVec, h2, Rat.cast_zero, Pi.zero_apply]
  have hm_pos : 0 < m := lt_of_le_of_ne hm0 (Ne.symm hm_ne)
  refine ⟨m, hm_pos, fun i => by simp only [toVec]; exact_mod_cast hmle i.1 i.2, ?_, ?_⟩
  · rcases hmex with hd0 | h0 | ⟨i, hi, heq⟩
    · omega
    · exact absurd h0 hm_ne
    · exact ⟨⟨i, hi⟩, by simp only [toVec]; exact_mod_cast heq⟩
  · ext i
    change toVec d (if m = 0 then List.replicate d 0
      else (List.range d).map fun j => a_list.getD j 0 / m) i = (((m : ℝ)⁻¹) • toVec d a_list) i
    simp only [hm_ne, ↓reduceIte, toVec, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range i.2, Option.map_some, Option.getD_some, Pi.smul_apply, smul_eq_mul]
    rw [Rat.cast_div, div_eq_inv_mul]

private theorem qSymRoundAddDiag_symm (d p : ℕ) (M : List (List ℚ)) :
    (toMat d (qSymRoundAddDiag d p M))ᵀ = toMat d (qSymRoundAddDiag d p M) := by
  ext i j
  rw [transpose_apply, toMat_qSymRoundAddDiag_apply, toMat_qSymRoundAddDiag_apply]
  dsimp only
  by_cases hij : i.1 ≤ j.1
  · by_cases hji : j.1 ≤ i.1
    · have heq : i = j := Fin.ext (le_antisymm hij hji)
      subst heq; simp
    · have hne1 : i ≠ j := fun h => hji (le_of_eq (congrArg Fin.val h.symm))
      have hne2 : j ≠ i := hne1.symm
      simp only [hij, hji, hne1, hne2, ↓reduceIte]
  · have hji : j.1 ≤ i.1 := le_of_lt (not_le.mp hij)
    have hne1 : i ≠ j := fun h => hij (le_of_eq (congrArg Fin.val h))
    have hne2 : j ≠ i := hne1.symm
    simp only [hij, hji, hne1, hne2, ↓reduceIte]

private theorem qSymRoundAddDiag_scale_loewner {d p : ℕ} {M : List (List ℚ)} {σ : ℚ}
    (hMsym : (toMat d M)ᵀ = toMat d M) :
    let Asig := (List.range d).map fun i => (List.range d).map fun j => σ * (M.getD i []).getD j 0
    let Aq := toMat d (qSymRoundAddDiag d p Asig)
    (∀ v : Fin d → ℝ, (σ : ℝ) * (v ⬝ᵥ (toMat d M *ᵥ v)) ≤ v ⬝ᵥ (Aq *ᵥ v)) ∧
    (∀ v : Fin d → ℝ, v ⬝ᵥ (Aq *ᵥ v) ≤
      (σ : ℝ) * (v ⬝ᵥ (toMat d M *ᵥ v)) + 2 * (d : ℝ) * ((2 : ℝ) ^ p)⁻¹ * (v ⬝ᵥ v)) := by
  intro Asig Aq
  have hE_bound : ∀ (v : Fin d → ℝ),
      |v ⬝ᵥ (Aq *ᵥ v) - (σ : ℝ) * (v ⬝ᵥ (toMat d M *ᵥ v)) -
          (d : ℝ) * ((2 : ℝ) ^ p)⁻¹ * (v ⬝ᵥ v)| ≤
        (d : ℝ) * ((2 : ℝ) ^ p)⁻¹ * (v ⬝ᵥ v) := by
    intro v
    set E : Matrix (Fin d) (Fin d) ℝ :=
      Aq - (σ : ℝ) • toMat d M - ((d : ℝ) * ((2 : ℝ) ^ p)⁻¹) • 1
    have hEv : v ⬝ᵥ (Aq *ᵥ v) - (σ : ℝ) * (v ⬝ᵥ (toMat d M *ᵥ v)) -
        (d : ℝ) * ((2 : ℝ) ^ p)⁻¹ * (v ⬝ᵥ v) = v ⬝ᵥ (E *ᵥ v) := by
      simp [E, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul]
    rw [hEv]
    have hEij : ∀ i j : Fin d, |E i j| ≤ ((2 : ℝ) ^ p)⁻¹ := by
      intro i j
      have hsym_ij : toMat d M i j = toMat d M j i := by
        simpa using congrFun (congrFun hMsym j) i
      have hAsig : ∀ (x y : Fin d),
          (Asig.getD x.1 []).getD y.1 0 = σ * (M.getD x.1 []).getD y.1 0 := fun x y => by
        simp [Asig, List.getD_eq_getElem?_getD, x.2, y.2]
      have hEentry : E i j =
          (qRound p (if i.1 ≤ j.1 then σ * (M.getD i.1 []).getD j.1 0
            else σ * (M.getD j.1 []).getD i.1 0) : ℝ) -
          (σ : ℝ) * toMat d M i j := by
        simp only [E, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        rw [show Aq i j = toMat d (qSymRoundAddDiag d p Asig) i j from rfl,
          toMat_qSymRoundAddDiag_apply]
        dsimp only
        by_cases hij : i = j
        · subst hij
          simp only [le_refl, ↓reduceIte, hAsig i i]
          ring
        · simp only [hij, ↓reduceIte, mul_zero, sub_zero]
          split_ifs with hle
          · rw [hAsig i j]
          · rw [hAsig j i]
      rw [hEentry]
      have hcast_eq :
          ((if i.1 ≤ j.1 then σ * (M.getD i.1 []).getD j.1 0
            else σ * (M.getD j.1 []).getD i.1 0 : ℚ) : ℝ) = (σ : ℝ) * toMat d M i j := by
        split_ifs with hle
        · simp only [Rat.cast_mul]; rfl
        · simp only [Rat.cast_mul]; exact congrArg ((σ : ℝ) * ·) hsym_ij.symm
      rw [← hcast_eq]
      exact abs_qRound_sub_le p _
    have hcs : (∑ i : Fin d, |v i|) ^ 2 ≤ (d : ℝ) * (v ⬝ᵥ v) := by
      have h0 : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, (|v i| - |v j|) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h1 : (∑ i : Fin d, ∑ j : Fin d, (|v i| - |v j|) ^ 2) =
          (∑ i : Fin d, ∑ _j : Fin d, |v i| ^ 2) -
            2 * (∑ i : Fin d, ∑ j : Fin d, |v i| * |v j|) +
            (∑ _i : Fin d, ∑ j : Fin d, |v j| ^ 2) := by
        simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have h2 : (∑ i : Fin d, ∑ _j : Fin d, |v i| ^ 2) = (d : ℝ) * (v ⬝ᵥ v) := by
        simp [dotProduct, sq, ← Finset.sum_mul, mul_comm]
      have h3 : (∑ _i : Fin d, ∑ j : Fin d, |v j| ^ 2) = (d : ℝ) * (v ⬝ᵥ v) := by
        simp [dotProduct, sq]
      have h4 : (∑ i : Fin d, ∑ j : Fin d, |v i| * |v j|) = (∑ i : Fin d, |v i|) ^ 2 := by
        rw [sq, Finset.sum_mul]; simp only [Finset.mul_sum]
      linarith only [h0, h1, h2, h3, h4]
    calc |v ⬝ᵥ (E *ᵥ v)|
        = |∑ i : Fin d, ∑ j : Fin d, v i * E i j * v j| := by
          simp only [dotProduct, mulVec, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, |v i * E i j * v j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, |v i| * ((2 : ℝ) ^ p)⁻¹ * |v j| := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hEij i j) (abs_nonneg _)) (abs_nonneg _)
      _ = ((2 : ℝ) ^ p)⁻¹ * (∑ i : Fin d, |v i|) ^ 2 := by
          rw [sq, Finset.sum_mul]
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ((2 : ℝ) ^ p)⁻¹ * ((d : ℝ) * (v ⬝ᵥ v)) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (d : ℝ) * ((2 : ℝ) ^ p)⁻¹ * (v ⬝ᵥ v) := by ring
  exact ⟨fun v => by linarith [(abs_le.mp (hE_bound v)).1],
    fun v => by linarith [(abs_le.mp (hE_bound v)).2]⟩

private theorem rationalCutUpdate_contain {d p : ℕ} (hd : 1 ≤ d)
    {A Aq : Matrix (Fin d) (Fin d) ℝ} {c cq a : Fin d → ℝ} {r γ : ℝ}
    (hA : A.PosDef) (ha : a ≠ 0) (hr : 0 < r)
    (hA'inv_ub : ∀ v : Fin d → ℝ, v ⬝ᵥ ((centralCutShape A a)⁻¹ *ᵥ v) ≤ (4 / r ^ 2) * (v ⬝ᵥ v))
    (hp : (4096 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2) / r ^ 2 ≤ (2 : ℝ) ^ p)
    (hp_abs : 4096 * (d : ℝ) ^ 3 * ((d : ℝ) + 1) ^ 2 ≤ (2 : ℝ) ^ p)
    (hγ_le : γ ≤ 1) (hγ_lo : 1 - 1 / (64 * (d : ℝ) * ((d : ℝ) + 1)) ≤ γ)
    {cHat_list : List ℚ}
    (hcHat_eq : centralCutCenter A c a - toVec d cHat_list =
      -((1 - γ) / ((d : ℝ) + 1)) • centralCutDir A a)
    (hcq_round : ∀ i : Fin d, cq i = (qRound p (cHat_list.getD i.1 0) : ℝ))
    (hAq_pd : Aq.PosDef)
    (hAq_ge : ∀ v : Fin d → ℝ,
      (1 + 1 / (8 * (d : ℝ) * ((d : ℝ) + 1))) * (v ⬝ᵥ (centralCutShape A a *ᵥ v)) ≤
        v ⬝ᵥ (Aq *ᵥ v)) :
    ellipsoid A c ∩ {x | a ⬝ᵥ x ≤ a ⬝ᵥ c} ⊆ ellipsoid Aq cq := by
  set A' := centralCutShape A a
  set c' := centralCutCenter A c a
  set b := centralCutDir A a
  set δ : ℝ := 1 / (64 * (d : ℝ) * ((d : ℝ) + 1))
  set σ_r : ℝ := 1 + 1 / (8 * (d : ℝ) * ((d : ℝ) + 1))
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hA'_pd : A'.PosDef := hA.centralCutShape ha
  intro x hx
  have hx' : x ∈ ellipsoid A' c' := ellipsoid_inter_halfspace_subset hA ha c hx
  rw [mem_ellipsoid] at hx' ⊢
  have hb_quad : b ⬝ᵥ (A'⁻¹ *ᵥ b) = (((d : ℝ) + 1) / (d : ℝ)) ^ 2 := by
    rw [inv_centralCutShape hA ha, Fintype.card_fin]
    have hpos : 0 < a ⬝ᵥ (A *ᵥ a) := by simpa using hA.dotProduct_mulVec_pos ha
    have hAb : A⁻¹ *ᵥ b = (√(a ⬝ᵥ (A *ᵥ a)))⁻¹ • a := by
      simp only [b, centralCutDir, mulVec_smul]
      rw [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det A).mp hA.isUnit), one_mulVec]
    have hba : b ⬝ᵥ a = √(a ⬝ᵥ (A *ᵥ a)) := by
      simp only [b, centralCutDir, smul_dotProduct, smul_eq_mul]
      rw [dotProduct_comm (A *ᵥ a) a, inv_mul_eq_div,
        div_eq_iff (Real.sqrt_pos.mpr hpos).ne', Real.mul_self_sqrt hpos.le]
    have hbab : b ⬝ᵥ (A⁻¹ *ᵥ b) = 1 := by
      rw [hAb, dotProduct_smul, hba, smul_eq_mul, inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne']
    have hWb : vecMulVec a a *ᵥ b = (a ⬝ᵥ b) • a := by rw [vecMulVec_mulVec, op_smul_eq_smul]
    simp only [add_mulVec, smul_mulVec, hWb, dotProduct_add, dotProduct_smul, smul_eq_mul, hbab,
      dotProduct_comm a b, hba]
    rw [Real.mul_self_sqrt hpos.le]
    field_simp [hd_pos.ne', hpos.ne']; ring
  set cHat := toVec d cHat_list
  set w₁ := c' - cHat
  set w₂ := cHat - cq
  have hw₁_quad : w₁ ⬝ᵥ (A'⁻¹ *ᵥ w₁) ≤ (δ / (d : ℝ)) ^ 2 := by
    simp only [hcHat_eq, mulVec_smul, dotProduct_smul, smul_dotProduct, hb_quad, smul_eq_mul]
    have heq : -((1 - γ) / ((d : ℝ) + 1)) * (-((1 - γ) / ((d : ℝ) + 1)) * (((d : ℝ) +
      1) / (d : ℝ)) ^ 2) =
        ((1 - γ) / (d : ℝ)) ^ 2 := by field_simp [hd_pos.ne', hd1_pos.ne']
    rw [heq]
    have h1g : 0 ≤ 1 - γ := sub_nonneg.mpr hγ_le
    have h1g_le : 1 - γ ≤ δ := by linarith only [hγ_lo]
    exact pow_le_pow_left₀ (div_nonneg h1g hd_pos.le)
      (div_le_div_of_nonneg_right h1g_le hd_pos.le) 2
  have hw₂_norm : w₂ ⬝ᵥ w₂ ≤ (d : ℝ) * (((2 : ℝ) ^ p)⁻¹) ^ 2 := by
    have hcomp : ∀ i : Fin d, |w₂ i| ≤ ((2 : ℝ) ^ p)⁻¹ := by
      intro i
      have hsub : w₂ i = (cHat_list.getD i.1 0 : ℝ) - (qRound p (cHat_list.getD i.1 0) : ℝ) := by
        simp [w₂, cHat, toVec, hcq_round i]
      rw [hsub, abs_sub_comm]
      exact abs_qRound_sub_le p _
    calc w₂ ⬝ᵥ w₂ = ∑ i : Fin d, (w₂ i) ^ 2 := by simp [dotProduct, sq]
      _ ≤ ∑ _i : Fin d, (((2 : ℝ) ^ p)⁻¹) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcomp i) 2
      _ = (d : ℝ) * (((2 : ℝ) ^ p)⁻¹) ^ 2 := by simp
  have hw₂_quad : w₂ ⬝ᵥ (A'⁻¹ *ᵥ w₂) ≤ 1 / (4096 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2) := by
    have h1 := (hA'inv_ub w₂).trans (mul_le_mul_of_nonneg_left hw₂_norm (by positivity))
    have h2 : ((2 : ℝ) ^ p)⁻¹ ≤ r ^ 2 / (4096 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2) := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < r ^ 2)).mp hp
      have hpos : (0 : ℝ) < 4096 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2 := by positivity
      have hmul : 1 ≤ r ^ 2 / (4096 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2) * (2 : ℝ) ^ p := by
        rw [show r ^ 2 / (4096 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2) * (2 : ℝ) ^ p =
            (r ^ 2 * (2 : ℝ) ^ p) / (4096 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2) by ring,
          one_le_div hpos]
        linarith
      linarith
    have h3 : (((2 : ℝ) ^ p)⁻¹) ^ 2 ≤
        r ^ 2 / (4096 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2) * ((2 : ℝ) ^ p)⁻¹ := by
      rw [sq]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
    have h4 : (4 / r ^ 2) * ((d : ℝ) * (((2 : ℝ) ^ p)⁻¹) ^ 2) ≤
        (4 * (d : ℝ) / (4096 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2)) * ((2 : ℝ) ^ p)⁻¹ := by
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hd_pos.le)
        (by positivity : (0 : ℝ) ≤ 4 / r ^ 2)
      calc (4 / r ^ 2) * ((d : ℝ) * (((2 : ℝ) ^ p)⁻¹) ^ 2)
          ≤ (4 / r ^ 2) * ((d : ℝ) * (r ^ 2 / (4096 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2) *
              ((2 : ℝ) ^ p)⁻¹)) := hmul
        _ = (4 * (d : ℝ) / (4096 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2)) * ((2 : ℝ) ^ p)⁻¹ := by
            field_simp [hr.ne']
    have h5 : ((2 : ℝ) ^ p)⁻¹ ≤ 1 / (4 * (d : ℝ)) := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have hpos : (0 : ℝ) < 4 * (d : ℝ) := by positivity
      have hle : 4 * (d : ℝ) ≤ (2 : ℝ) ^ p := by
        have h1d : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have h2d : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith only [h1d]
        have h3d : (1 : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := by nlinarith only [h1d]
        have hmul1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2 := by
          nlinarith only [h2d, h3d]
        have h4d : 4 * (d : ℝ) ≤ 4096 * (d : ℝ) ^ 3 * ((d : ℝ) + 1) ^ 2 := by
          have : 4 * (d : ℝ) * 1 ≤ 4096 * (d : ℝ) * ((d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2) := by
            nlinarith only [hd_pos, hmul1]
          linarith only [this]
        linarith only [h4d, hp_abs]
      have hmul : 1 ≤ 1 / (4 * (d : ℝ)) * (2 : ℝ) ^ p := by
        rw [one_div_mul_eq_div, one_le_div hpos]; exact hle
      linarith
    have h6 : (4 * (d : ℝ) / (4096 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2)) * ((2 : ℝ) ^ p)⁻¹ ≤
        1 / (4096 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2) := by
      calc (4 * (d : ℝ) / (4096 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2)) * ((2 : ℝ) ^ p)⁻¹
          ≤ (4 * (d : ℝ) / (4096 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2)) * (1 / (4 * (d : ℝ))) :=
            mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = 1 / (4096 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2) := by field_simp [hd_pos.ne']
    linarith
  have hw_quad : (w₁ + w₂) ⬝ᵥ (A'⁻¹ *ᵥ (w₁ + w₂)) ≤
      1 / (1024 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2) := by
    have hsym : ∀ u v : Fin d → ℝ, u ⬝ᵥ (A'⁻¹ *ᵥ v) = v ⬝ᵥ (A'⁻¹ *ᵥ u) :=
      fun _ _ => hA'_pd.inv.isHermitian.isSymm.dotProduct_mulVec_comm
    have hnn : 0 ≤ (w₁ - w₂) ⬝ᵥ (A'⁻¹ *ᵥ (w₁ - w₂)) := by
      simpa using hA'_pd.inv.posSemidef.dotProduct_mulVec_nonneg (w₁ - w₂)
    have hpar : (w₁ + w₂) ⬝ᵥ (A'⁻¹ *ᵥ (w₁ + w₂)) + (w₁ - w₂) ⬝ᵥ (A'⁻¹ *ᵥ (w₁ - w₂)) =
        2 * (w₁ ⬝ᵥ (A'⁻¹ *ᵥ w₁)) + 2 * (w₂ ⬝ᵥ (A'⁻¹ *ᵥ w₂)) := by
      simp only [mulVec_add, mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct,
        sub_dotProduct, hsym w₂ w₁]; ring
    have hδd : (δ / (d : ℝ)) ^ 2 ≤ 1 / (4096 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2) := by
      dsimp [δ]
      rw [div_div, div_pow, one_pow]
      refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
      have h1d : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have h2d : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith only [h1d]
      rw [show (64 * (d : ℝ) * ((d : ℝ) + 1) * (d : ℝ)) ^ 2 =
          4096 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2 * (d : ℝ) ^ 2 by ring]
      exact le_mul_of_one_le_right (by positivity) h2d
    have h41 : 4 * (1 / (4096 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2)) =
        1 / (1024 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2) := by
      field_simp [hd_pos.ne', hd1_pos.ne']; ring
    linarith only [hpar, hnn, hw₁_quad, hw₂_quad, hδd, h41]
  have hxcq : x - cq = (x - c') + (w₁ + w₂) := by dsimp [w₁, w₂]; abel
  have hquad_cq : (x - cq) ⬝ᵥ (A'⁻¹ *ᵥ (x - cq)) ≤ σ_r := by
    rw [hxcq]
    set z := x - c'
    set w := w₁ + w₂
    set α : ℝ := 1 / (16 * (d : ℝ) * ((d : ℝ) + 1))
    have hα : 0 < α := by positivity
    have hcs_zw : (z + w) ⬝ᵥ (A'⁻¹ *ᵥ (z + w)) ≤
        (1 + α) * (z ⬝ᵥ (A'⁻¹ *ᵥ z)) + (1 + α⁻¹) * (w ⬝ᵥ (A'⁻¹ *ᵥ w)) := by
      have hsym : ∀ u v : Fin d → ℝ, u ⬝ᵥ (A'⁻¹ *ᵥ v) = v ⬝ᵥ (A'⁻¹ *ᵥ u) :=
        fun _ _ => hA'_pd.inv.isHermitian.isSymm.dotProduct_mulVec_comm
      have hdiff : (1 + α) * (z ⬝ᵥ (A'⁻¹ *ᵥ z)) + (1 + α⁻¹) * (w ⬝ᵥ (A'⁻¹ *ᵥ w)) -
          (z + w) ⬝ᵥ (A'⁻¹ *ᵥ (z + w)) =
          (Real.sqrt α • z - (Real.sqrt α)⁻¹ • w) ⬝ᵥ
            (A'⁻¹ *ᵥ (Real.sqrt α • z - (Real.sqrt α)⁻¹ • w)) := by
        simp only [mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, dotProduct_sub,
          add_dotProduct, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym w z]
        field_simp [(Real.sqrt_pos.mpr hα).ne', hα.ne']
        rw [Real.sq_sqrt hα.le]; ring
      have hnn : 0 ≤ (Real.sqrt α • z - (Real.sqrt α)⁻¹ • w) ⬝ᵥ
          (A'⁻¹ *ᵥ (Real.sqrt α • z - (Real.sqrt α)⁻¹ • w)) := by
        simpa only [star_trivial] using
          hA'_pd.inv.posSemidef.dotProduct_mulVec_nonneg (Real.sqrt α • z - (Real.sqrt α)⁻¹ • w)
      linarith
    have hterm2 : (1 + α⁻¹) * (w ⬝ᵥ (A'⁻¹ *ᵥ w)) ≤ 1 / (16 * (d : ℝ) * ((d : ℝ) + 1)) := by
      have hαinv : 1 + α⁻¹ = 1 + 16 * (d : ℝ) * ((d : ℝ) + 1) := by dsimp [α]; simp
      rw [hαinv]
      have h17 : 1 + 16 * (d : ℝ) * ((d : ℝ) + 1) ≤ 32 * (d : ℝ) * ((d : ℝ) + 1) := by
        nlinarith only [hd_pos, hd1_pos, show (1 : ℝ) ≤ (d : ℝ) from by exact_mod_cast hd]
      calc (1 + 16 * (d : ℝ) * ((d : ℝ) + 1)) * (w ⬝ᵥ (A'⁻¹ *ᵥ w))
          ≤ (32 * (d : ℝ) * ((d : ℝ) + 1)) * (1 / (1024 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2)) :=
            mul_le_mul h17 hw_quad
              (by simpa using hA'_pd.inv.posSemidef.dotProduct_mulVec_nonneg w)
              (by positivity)
        _ = 1 / (32 * (d : ℝ) * ((d : ℝ) + 1)) := by field_simp [hd_pos.ne', hd1_pos.ne']; ring
        _ ≤ 1 / (16 * (d : ℝ) * ((d : ℝ) + 1)) := by
            refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
            nlinarith only [hd_pos, hd1_pos]
    have hterm1 : (1 + α) * (z ⬝ᵥ (A'⁻¹ *ᵥ z)) ≤ 1 + α := by nlinarith only [hx', hα]
    have hsum : (1 + α) + 1 / (16 * (d : ℝ) * ((d : ℝ) + 1)) = σ_r := by
      dsimp [α, σ_r]; field_simp [hd_pos.ne', hd1_pos.ne']; ring
    linarith
  have hinv_aq := loewner_inv_le (hA'_pd.smul (by positivity : 0 < σ_r)) hAq_pd (fun v => by
    simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact hAq_ge v) (x - cq)
  have hsmul_inv : (σ_r • A')⁻¹ = σ_r⁻¹ • A'⁻¹ := by
    refine inv_eq_left_inv ?_
    rw [smul_mul_smul_comm, inv_mul_cancel₀ (by positivity), one_smul,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det A').mp hA'_pd.isUnit)]
  rw [hsmul_inv, smul_mulVec, dotProduct_smul, smul_eq_mul] at hinv_aq
  calc (x - cq) ⬝ᵥ (Aq⁻¹ *ᵥ (x - cq))
      ≤ σ_r⁻¹ * ((x - cq) ⬝ᵥ (A'⁻¹ *ᵥ (x - cq))) := hinv_aq
    _ ≤ σ_r⁻¹ * σ_r := mul_le_mul_of_nonneg_left hquad_cq (by positivity)
    _ = 1 := inv_mul_cancel₀ (by positivity)

private theorem rationalCutUpdate_vol {d : ℕ} (hd : 1 ≤ d)
    {A Aq : Matrix (Fin d) (Fin d) ℝ} {c cq a : Fin d → ℝ}
    (hA : A.PosDef) (ha : a ≠ 0) (hAq_pd : Aq.PosDef)
    (hAq_le : ∀ v : Fin d → ℝ,
      v ⬝ᵥ (Aq *ᵥ v) ≤ (1 + 1 / (2 * (d : ℝ) * ((d : ℝ) + 1))) *
        (v ⬝ᵥ (centralCutShape A a *ᵥ v))) :
    volume (ellipsoid Aq cq) ≤
      ENNReal.ofReal (Real.exp (-1 / (4 * ((d : ℝ) + 1)))) * volume (ellipsoid A c) := by
  set A' := centralCutShape A a
  set c' := centralCutCenter A c a
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hA'_pd : A'.PosDef := hA.centralCutShape ha
  have hdet_le : Aq.det ≤ (1 + 1 / (2 * (d : ℝ) * ((d : ℝ) + 1))) ^ d * A'.det := by
    have h1 := loewner_det_le hAq_pd (hA'_pd.smul (by positivity : 0 < 1 +
      1 / (2 * (d : ℝ) * ((d : ℝ) + 1))))
      (fun v => by simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]; exact hAq_le v)
    rwa [det_smul, Fintype.card_fin] at h1
  have hpow_exp : (1 + 1 / (2 * (d : ℝ) * ((d : ℝ) + 1))) ^ d ≤
      Real.exp (1 / (2 * ((d : ℝ) + 1))) := by
    have hbase : 1 + 1 / (2 * (d : ℝ) * ((d : ℝ) + 1)) ≤
        Real.exp (1 / (2 * (d : ℝ) * ((d : ℝ) + 1))) := by
      linarith [Real.add_one_le_exp (1 / (2 * (d : ℝ) * ((d : ℝ) + 1)))]
    calc (1 + 1 / (2 * (d : ℝ) * ((d : ℝ) + 1))) ^ d
        ≤ (Real.exp (1 / (2 * (d : ℝ) * ((d : ℝ) + 1)))) ^ d :=
          pow_le_pow_left₀ (by positivity) hbase d
      _ = Real.exp ((d : ℝ) * (1 / (2 * (d : ℝ) * ((d : ℝ) + 1)))) :=
          (Real.exp_nat_mul _ d).symm
      _ = Real.exp (1 / (2 * ((d : ℝ) + 1))) := by congr 1; field_simp [hd_pos.ne']
  have hsqrt_le : Real.sqrt Aq.det ≤ Real.exp (1 / (4 * ((d : ℝ) + 1))) * Real.sqrt A'.det := by
    have h1 : Aq.det ≤ Real.exp (1 / (2 * ((d : ℝ) + 1))) * A'.det :=
      hdet_le.trans (mul_le_mul_of_nonneg_right hpow_exp hA'_pd.det_pos.le)
    calc Real.sqrt Aq.det
        ≤ Real.sqrt (Real.exp (1 / (2 * ((d : ℝ) + 1))) * A'.det) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (Real.exp (1 / (2 * ((d : ℝ) + 1)))) * Real.sqrt A'.det :=
          Real.sqrt_mul (Real.exp_pos _).le _
      _ = Real.exp (1 / (4 * ((d : ℝ) + 1))) * Real.sqrt A'.det := by
          congr 1
          rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le, sq, ← Real.exp_add]
          congr 1; field_simp [show (d : ℝ) + 1 ≠ 0 by positivity]; ring
  have hvol1 : volume (ellipsoid Aq cq) ≤
      ENNReal.ofReal (Real.exp (1 / (4 * ((d : ℝ) + 1)))) * volume (ellipsoid A' c') := by
    rw [volume_ellipsoid hAq_pd, volume_ellipsoid hA'_pd, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul_left ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mpr hsqrt_le) _
  have hvol2 : volume (ellipsoid A' c') ≤
      ENNReal.ofReal (Real.exp (-1 / (2 * ((d : ℝ) + 1)))) * volume (ellipsoid A c) := by
    simpa [A', c', Fintype.card_fin] using (volume_ellipsoid_centralCut_lt hA ha c).le
  refine (hvol1.trans (mul_le_mul_right hvol2 _)).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 3; field_simp [show (d : ℝ) + 1 ≠ 0 by positivity]; ring

private theorem rationalCutUpdate_growth {d : ℕ} (hd : 1 ≤ d)
    {A Aq : Matrix (Fin d) (Fin d) ℝ} {a : Fin d → ℝ}
    (hA : A.PosDef) (ha : a ≠ 0)
    (hAq_le : ∀ v : Fin d → ℝ,
      v ⬝ᵥ (Aq *ᵥ v) ≤ (1 + 1 / (2 * (d : ℝ) * ((d : ℝ) + 1))) *
        (v ⬝ᵥ (centralCutShape A a *ᵥ v))) :
    ∀ v : Fin d → ℝ, v ⬝ᵥ (Aq *ᵥ v) ≤ (1 + 2 / (d : ℝ) ^ 2) * (v ⬝ᵥ (A *ᵥ v)) := by
  set A' := centralCutShape A a
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  intro v
  have hAv_nn : 0 ≤ v ⬝ᵥ (A *ᵥ v) := by simpa using hA.posSemidef.dotProduct_mulVec_nonneg v
  have h1 := hAq_le v
  rcases Nat.eq_or_lt_of_le hd with rfl | hd2
  · rw [show A' =
      (1 / 4 : ℝ) • A from centralCutShape_of_card_eq_one hA ha (Fintype.card_fin 1)] at h1
    simp only [smul_mulVec, dotProduct_smul, smul_eq_mul] at h1
    norm_num at h1 ⊢
    linarith
  · have hd2r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    have hA'_le_A : v ⬝ᵥ (A' *ᵥ v) ≤ ((d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1)) * (v ⬝ᵥ (A *ᵥ v)) := by
      have hA'2 := centralCutShape_of_two_le_card A a
        (by simpa [Fintype.card_fin] using (by omega : 2 ≤ d))
      rw [show A' = _ from hA'2, Fintype.card_fin, smul_mulVec, sub_mulVec, smul_mulVec,
        dotProduct_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hbb_nn : 0 ≤ v ⬝ᵥ (vecMulVec (A.centralCutDir a) (A.centralCutDir a) *ᵥ v) := by
        simp only [vecMulVec_mulVec, dotProduct_smul, smul_eq_mul, op_smul_eq_smul]
        rw [dotProduct_comm _ v]; exact mul_self_nonneg _
      have hden : 0 < (d : ℝ) ^ 2 - 1 := by nlinarith only [hd2r]
      have hc1_nn : 0 ≤ (d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1) := div_nonneg (sq_nonneg _) hden.le
      have hc2_nn : 0 ≤ 2 / ((d : ℝ) + 1) := div_nonneg (by norm_num) hd1_pos.le
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg hc2_nn hbb_nn)) hc1_nn
    have hprod : (1 + 1 / (2 * (d : ℝ) * ((d : ℝ) + 1))) * ((d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1)) ≤
        1 + 2 / (d : ℝ) ^ 2 := by
      have hden : 0 < (d : ℝ) ^ 2 - 1 := by nlinarith only [hd2r]
      have hden2 : 0 < 2 * (d : ℝ) * ((d : ℝ) + 1) := by positivity
      rw [show (1 + 1 / (2 * (d : ℝ) * ((d : ℝ) + 1))) * ((d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1)) =
          ((2 * (d : ℝ) * ((d : ℝ) + 1) + 1) * (d : ℝ) ^ 2) /
            (2 * (d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) ^ 2 - 1)) by
          field_simp [hden.ne', hden2.ne']]
      rw [div_le_iff₀ (by positivity)]
      have hkey : ((2 * (d : ℝ) * ((d : ℝ) + 1) + 1) * (d : ℝ) ^ 2) * (d : ℝ) ^ 2 ≤
          ((d : ℝ) ^ 2 + 2) * (2 * (d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) ^ 2 - 1)) := by
        have hdiff : ((d : ℝ) ^ 2 + 2) * (2 * (d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) ^ 2 - 1)) -
            (2 * (d : ℝ) * ((d : ℝ) + 1) + 1) * (d : ℝ) ^ 2 * (d : ℝ) ^ 2 =
            (d : ℝ) * (((d : ℝ) - 2) * ((d : ℝ) ^ 2 + 4 * (d : ℝ) + 4) + 4) := by ring
        have hpos2 : 0 ≤ (d : ℝ) - 2 := by linarith only [hd2r]
        have hcub : 0 ≤ (d : ℝ) ^ 2 + 4 * (d : ℝ) + 4 := by positivity
        have hpos3 : 0 ≤ (d : ℝ) * (((d : ℝ) - 2) * ((d : ℝ) ^ 2 + 4 * (d : ℝ) + 4) + 4) :=
          mul_nonneg hd_pos.le (add_nonneg (mul_nonneg hpos2 hcub) (by norm_num))
        linarith only [hdiff, hpos3]
      have hd2_pos : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
      rw [show (1 + 2 / (d : ℝ) ^ 2) =
        ((d : ℝ) ^ 2 + 2) / (d : ℝ) ^ 2 by field_simp [hd_pos.ne']]
      rw [div_mul_eq_mul_div, le_div_iff₀ hd2_pos]
      exact hkey
    calc v ⬝ᵥ (Aq *ᵥ v)
        ≤ (1 + 1 / (2 * (d : ℝ) * ((d : ℝ) + 1))) * (v ⬝ᵥ (A' *ᵥ v)) := h1
      _ ≤ (1 + 1 / (2 * (d : ℝ) * ((d : ℝ) + 1))) *
            (((d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1)) * (v ⬝ᵥ (A *ᵥ v))) :=
          mul_le_mul_of_nonneg_left hA'_le_A (by positivity)
      _ = ((1 + 1 / (2 * (d : ℝ) * ((d : ℝ) + 1))) * ((d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1))) *
            (v ⬝ᵥ (A *ᵥ v)) := by ring
      _ ≤ (1 + 2 / (d : ℝ) ^ 2) * (v ⬝ᵥ (A *ᵥ v)) :=
          mul_le_mul_of_nonneg_right hprod hAv_nn

/-- Exact Loewner sandwich, half-ellipsoid containment, and volume shrinkage for one
finite-precision rational central-cut step. -/
theorem rationalCutUpdate_spec {d p s : ℕ} (hd : 1 ≤ d)
    {A_list : List (List ℚ)} {c_list a_list : List ℚ}
    (hA : (toMat d A_list).PosDef) (ha : toVec d a_list ≠ 0)
    {r : ℝ} (hr : 0 < r)
    (hAmin : ∀ v : Fin d → ℝ, r ^ 2 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (toMat d A_list *ᵥ v))
    (hs : (64 * (d : ℝ) * ((d : ℝ) + 1)) / r ≤ (2 : ℝ) ^ s)
    (hp : (4096 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2) / r ^ 2 ≤ (2 : ℝ) ^ p)
    (hp_abs : 4096 * (d : ℝ) ^ 3 * ((d : ℝ) + 1) ^ 2 ≤ (2 : ℝ) ^ p) :
    let res := rationalCutUpdate d p s A_list c_list a_list
    let Aq := toMat d res.1
    let cq := toVec d res.2
    let A := toMat d A_list
    let c := toVec d c_list
    let a := toVec d a_list
    Aq.PosDef ∧
    (ellipsoid A c ∩ {x | a ⬝ᵥ x ≤ a ⬝ᵥ c} ⊆ ellipsoid Aq cq) ∧
    (volume (ellipsoid Aq cq) ≤
      ENNReal.ofReal (Real.exp (-1 / (4 * ((d : ℝ) + 1)))) * volume (ellipsoid A c)) ∧
    (∀ v : Fin d → ℝ, v ⬝ᵥ (Aq *ᵥ v) ≤ (1 + 2 / (d : ℝ) ^ 2) * (v ⬝ᵥ (A *ᵥ v))) := by
  set res := rationalCutUpdate d p s A_list c_list a_list
  set Aq := toMat d res.1
  set cq := toVec d res.2
  set A := toMat d A_list
  set c := toVec d c_list
  set a := toVec d a_list
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  -- Normalized cut vector `a' = (maxAbs)⁻¹ • a`.
  set a'_list := qNormalizeCut d a_list
  set a' := toVec d a'_list
  obtain ⟨m_q, hm_pos, -, ⟨i₀, hi₀⟩, ha'_eq⟩ := qNormalizeCut_spec hd ha
  change a' = ((m_q : ℝ)⁻¹) • a at ha'_eq
  have ha'_norm : 1 ≤ a' ⬝ᵥ a' := by
    have h1 : |a' i₀| = 1 := by
      rw [ha'_eq, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv,
        abs_of_pos (by exact_mod_cast hm_pos),
        hi₀, inv_mul_cancel₀ (by exact_mod_cast hm_pos.ne')]
    have h2 : a' i₀ * a' i₀ = 1 := by
      simpa [sq, sq_abs] using (show |a' i₀| ^ 2 = 1 by rw [h1]; norm_num)
    exact h2 ▸ Finset.single_le_sum (fun j _ => mul_self_nonneg (a' j)) (Finset.mem_univ i₀)
  set τ_q : ℚ := qDot d a'_list (qMulVec d A_list a'_list)
  have hτ_eq : (τ_q : ℝ) = a' ⬝ᵥ (A *ᵥ a') := by rw [toVec_qDot, toVec_qMulVec]
  have hτ_ge : r ^ 2 ≤ (τ_q : ℝ) := by
    rw [hτ_eq]
    calc r ^ 2 = r ^ 2 * 1 := (mul_one _).symm
      _ ≤ r ^ 2 * (a' ⬝ᵥ a') := mul_le_mul_of_nonneg_left ha'_norm (by positivity)
      _ ≤ a' ⬝ᵥ (A *ᵥ a') := hAmin a'
  have hτ_pos_q : 0 < τ_q := by
    exact_mod_cast (lt_of_lt_of_le (by positivity) hτ_ge : (0 : ℝ) < (τ_q : ℝ))
  set A' := centralCutShape A a
  set c' := centralCutCenter A c a
  have hdir_eq : centralCutDir A a' = centralCutDir A a := by
    simp only [centralCutDir, ha'_eq, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    have hminv : (0 : ℝ) < (m_q : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hm_pos)
    have hsq : Real.sqrt ((m_q : ℝ)⁻¹ * ((m_q : ℝ)⁻¹ * (a ⬝ᵥ (A *ᵥ a)))) =
        (m_q : ℝ)⁻¹ * Real.sqrt (a ⬝ᵥ (A *ᵥ a)) := by
      rw [← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hminv.le]
    rw [hsq, mul_inv, smul_smul]; congr 1; field_simp [hminv.ne']
  have hA'_pd : A'.PosDef := hA.centralCutShape ha
  set uq : ℚ := qCeilSqrt s τ_q
  set δ : ℝ := 1 / (64 * (d : ℝ) * ((d : ℝ) + 1))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨huq_lo, huq_hi⟩ := qCeilSqrt_bounds (s := s) hτ_pos_q
  have huq_pos : 0 < (uq : ℝ) :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr (by exact_mod_cast hτ_pos_q)) huq_lo
  have hsqrt_ge : r ≤ Real.sqrt (τ_q : ℝ) := by
    rw [← Real.sqrt_sq hr.le]; exact Real.sqrt_le_sqrt hτ_ge
  have hinv_s : ((2 : ℝ) ^ s)⁻¹ ≤ δ * Real.sqrt (τ_q : ℝ) := by
    have h1 : ((2 : ℝ) ^ s)⁻¹ ≤ δ * r := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have := (div_le_iff₀ hr).mp hs
      have hpos : (0 : ℝ) < 64 * (d : ℝ) * ((d : ℝ) + 1) := by positivity
      have h2 : δ * r * (2 : ℝ) ^ s = (r * (2 : ℝ) ^ s) / (64 * (d : ℝ) * ((d : ℝ) + 1)) := by
        dsimp [δ]; ring
      rw [h2, one_le_div hpos]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hsqrt_ge hδ_pos.le)
  set γ : ℝ := Real.sqrt (τ_q : ℝ) / (uq : ℝ)
  have hγ_le : γ ≤ 1 := (div_le_one huq_pos).mpr huq_lo
  have hγ_lo : 1 - δ ≤ γ := by
    have h1 : (uq : ℝ) ≤ (1 + δ) * Real.sqrt (τ_q : ℝ) := by linarith
    have h2 : (1 + δ)⁻¹ ≤ γ := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have h3 := (one_le_div huq_pos).mpr h1
      have h4 : (1 + δ) * Real.sqrt (τ_q : ℝ) / (uq : ℝ) = (1 + δ) * γ := by dsimp [γ]; ring
      linarith
    have h5 : 1 - δ ≤ (1 + δ)⁻¹ :=
      ((le_inv_mul_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg δ])).trans_eq (mul_one _)
    exact h5.trans h2
  have hγ_pos : 0 < γ := div_pos (Real.sqrt_pos.mpr (by exact_mod_cast hτ_pos_q)) huq_pos
  -- Relate `bq` to `centralCutDir A a' = centralCutDir A a`.
  set b := centralCutDir A a
  have hbq_eq : toVec d ((List.range d).map fun i =>
      (qMulVec d A_list a'_list).getD i 0 / uq) = γ • b := by
    rw [show b = centralCutDir A a' from hdir_eq.symm]
    ext i
    simp only [toVec, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.2,
      Option.map_some, Option.getD_some, Rat.cast_div, Pi.smul_apply, smul_eq_mul, centralCutDir]
    have hmul := congrFun (toVec_qMulVec d A_list a'_list) i
    simp only [toVec, List.getD_eq_getElem?_getD] at hmul
    rw [hmul, ← hτ_eq]
    have hτ_pos_r : (0 : ℝ) < (τ_q : ℝ) := by exact_mod_cast hτ_pos_q
    change (A *ᵥ a') i / (uq : ℝ) = γ * ((Real.sqrt (τ_q : ℝ))⁻¹ * (A *ᵥ a') i)
    dsimp [γ]
    field_simp [huq_pos.ne', (Real.sqrt_pos.mpr hτ_pos_r).ne']
  -- Lower bound `A' ⪰ (1 / 4) • A ⪰ (r² / 4) • I`.
  have hA'_ge_quarter : ∀ v : Fin d → ℝ, (1 / 4 : ℝ) * (v ⬝ᵥ (A *ᵥ v)) ≤ v ⬝ᵥ (A' *ᵥ v) := by
    intro v
    have hbb : v ⬝ᵥ (vecMulVec b b *ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v) := by
      have hcs := hA.star_dotProduct_mulVec_mul_le v a
      simp only [star_trivial] at hcs
      have hpos : 0 < a ⬝ᵥ (A *ᵥ a) := by simpa using hA.dotProduct_mulVec_pos ha
      have h1 : v ⬝ᵥ (vecMulVec b b *ᵥ v) = (v ⬝ᵥ (A *ᵥ a)) ^ 2 / (a ⬝ᵥ (A *ᵥ a)) := by
        simp only [vecMulVec_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, b,
          centralCutDir, op_smul_eq_smul]
        rw [dotProduct_comm (A *ᵥ a) v]
        have hsq : (√(a ⬝ᵥ (A *ᵥ a)))⁻¹ * (√(a ⬝ᵥ (A *ᵥ a)))⁻¹ = (a ⬝ᵥ (A *ᵥ a))⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt hpos.le]
        rw [div_eq_mul_inv, ← hsq]; ring
      rw [h1, div_le_iff₀ hpos]
      rw [sq]; exact hcs
    rcases (Nat.eq_or_lt_of_le hd) with rfl | hd2
    · rw [show A' = (1 / 4 : ℝ) • A from centralCutShape_of_card_eq_one hA ha (Fintype.card_fin 1)]
      simp [smul_mulVec, dotProduct_smul]
    · have hd2r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      have h2d : 2 ≤ Fintype.card (Fin d) := by simpa [Fintype.card_fin] using (by omega : 2 ≤ d)
      have hA'form : v ⬝ᵥ (A' *ᵥ v) =
          ((d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1)) * (v ⬝ᵥ (A *ᵥ v) - v ⬝ᵥ (vecMulVec b b *ᵥ v)) +
          ((d : ℝ) / ((d : ℝ) + 1)) ^ 2 * (v ⬝ᵥ (vecMulVec b b *ᵥ v)) := by
        rw [show A' = centralCutShape A a from rfl, centralCutShape_of_two_le_card A a h2d]
        simp only [Fintype.card_fin, b, smul_mulVec, sub_mulVec, dotProduct_smul, dotProduct_sub,
          smul_eq_mul]
        have hd2_ne : (d : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
        field_simp [hd2_ne, hd1_pos.ne']
        ring
      have hcoeff1 : (1 / 4 : ℝ) ≤ (d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1) := by
        rw [le_div_iff₀ (by nlinarith)]; nlinarith
      have hcoeff2 : (1 / 4 : ℝ) ≤ ((d : ℝ) / ((d : ℝ) + 1)) ^ 2 := by
        have : (1 / 2 : ℝ) ≤ (d : ℝ) / ((d : ℝ) + 1) := by rw [le_div_iff₀ hd1_pos]; linarith
        nlinarith
      rw [hA'form]
      have hnn : 0 ≤ v ⬝ᵥ (A *ᵥ v) - v ⬝ᵥ (vecMulVec b b *ᵥ v) := sub_nonneg.mpr hbb
      have hbb_nn : 0 ≤ v ⬝ᵥ (vecMulVec b b *ᵥ v) := by
        simp only [vecMulVec_mulVec, dotProduct_smul, smul_eq_mul, op_smul_eq_smul]
        rw [dotProduct_comm b v]; exact mul_self_nonneg _
      nlinarith
  have hA'_r2 : ∀ v : Fin d → ℝ, (r ^ 2 / 4) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A' *ᵥ v) := fun v => by
    have h1 := hAmin v
    have h2 := hA'_ge_quarter v
    linarith
  have hA'inv_ub : ∀ v : Fin d → ℝ, v ⬝ᵥ (A'⁻¹ *ᵥ v) ≤ (4 / r ^ 2) * (v ⬝ᵥ v) := by
    have h1 := loewner_inv_le (PosDef.sq_smul_one (div_ne_zero hr.ne' two_ne_zero)) hA'_pd (by
      intro v
      simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
      have : (r / 2) ^ 2 = r ^ 2 / 4 := by ring
      rw [this]; exact hA'_r2 v)
    intro v
    have hdiag : (((r / 2) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
        (4 / r ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      refine inv_eq_left_inv ?_
      rw [smul_mul_smul_comm, Matrix.one_mul]
      have : (4 / r ^ 2) * (r / 2) ^ 2 = 1 := by field_simp [hr.ne']; ring
      rw [this, one_smul]
    have h2 := h1 v
    rw [hdiag, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at h2
    exact h2
  -- Relate `Ahat` to `A'`: `A' ⪯ Ahat ⪯ (1 + 16 δ) • A'`.
  set Ahat_list :=
    if d = 1 then
      (List.range d).map fun i => (List.range d).map fun j => (A_list.getD i []).getD j 0 / 4
    else
      let c1 : ℚ := ((d * d : ℕ) : ℚ) / ((d * d - 1 : ℕ) : ℚ)
      let c2 : ℚ := (2 : ℚ) / ((d + 1 : ℕ) : ℚ)
      (List.range d).map fun i => (List.range d).map fun j =>
        c1 * ((A_list.getD i []).getD j 0 - c2 * ((((List.range d).map fun k =>
          (qMulVec d A_list a'_list).getD k 0 / uq).getD i 0) *
          (((List.range d).map fun k => (qMulVec d A_list a'_list).getD k 0 / uq).getD j 0)))
  set Ahat := toMat d Ahat_list
  have hAhat_symm : Ahatᵀ = Ahat := by
    ext i j
    simp only [transpose_apply, Ahat, toMat, Matrix.of_apply, Ahat_list]
    split_ifs with hd1
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.2,
        List.getElem?_range j.2, Option.map_some, Option.getD_some, Rat.cast_div]
      have hsym := congrFun (congrFun hA.isHermitian.isSymm.eq j) i
      simpa [A, toMat] using hsym.symm
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.2,
        List.getElem?_range j.2, Option.map_some, Option.getD_some, Rat.cast_mul, Rat.cast_sub]
      have hsym := congrFun (congrFun hA.isHermitian.isSymm.eq j) i
      simp only [transpose_apply, A, toMat, Matrix.of_apply, List.getD_eq_getElem?_getD] at hsym
      rw [hsym.symm]; ring
  have hAhat_loewner : (∀ v : Fin d → ℝ, v ⬝ᵥ (A' *ᵥ v) ≤ v ⬝ᵥ (Ahat *ᵥ v)) ∧
      (∀ v : Fin d → ℝ, v ⬝ᵥ (Ahat *ᵥ v) ≤ (1 + 16 * δ) * (v ⬝ᵥ (A' *ᵥ v))) := by
    rcases Nat.eq_or_lt_of_le hd with rfl | hd2
    · have hAhat_eq : Ahat = A' := by
        rw [show A' = (1 / 4 : ℝ) • A from
          centralCutShape_of_card_eq_one hA ha (Fintype.card_fin 1)]
        ext i j
        simp [Ahat, Ahat_list, A, toMat, div_eq_inv_mul]
      rw [hAhat_eq]
      refine ⟨fun _ => le_rfl, fun v => ?_⟩
      have hnn : 0 ≤ v ⬝ᵥ (A' *ᵥ v) := by simpa using hA'_pd.posSemidef.dotProduct_mulVec_nonneg v
      nlinarith
    · have hd1 : d ≠ 1 := by omega
      have hd2r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      have hAhat_eq : Ahat = A' +
          (((d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1)) * (2 / ((d : ℝ) + 1)) * (1 - γ ^ 2)) •
            vecMulVec b b := by
        have hA'_2 := centralCutShape_of_two_le_card A a
          (by simpa [Fintype.card_fin] using (by omega : 2 ≤ d))
        have hform : Ahat = ((d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1)) •
            (A - (2 / ((d : ℝ) + 1)) • vecMulVec (γ • b) (γ • b)) := by
          ext i j
          have hbi : (((qMulVec d A_list a'_list)[i.1]?.getD 0 / uq : ℚ) : ℝ) = γ * b i := by
            have := congrFun hbq_eq i
            simpa [toVec, List.getD_eq_getElem?_getD, i.2] using this
          have hbj : (((qMulVec d A_list a'_list)[j.1]?.getD 0 / uq : ℚ) : ℝ) = γ * b j := by
            have := congrFun hbq_eq j
            simpa [toVec, List.getD_eq_getElem?_getD, j.2] using this
          have hcast_c1 : ((((d * d : ℕ) : ℚ) / ((d * d - 1 : ℕ) : ℚ) : ℚ) : ℝ) =
              (d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1) := by
            rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
              Nat.cast_sub (Nat.mul_pos hd hd)]
            push_cast; ring
          simp only [Ahat, Ahat_list, hd1, ↓reduceIte, toMat, Matrix.of_apply,
            List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.2,
            List.getElem?_range j.2, Option.map_some, Option.getD_some,
            Matrix.smul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.smul_apply,
            smul_eq_mul, A, Rat.cast_mul, Rat.cast_sub, hcast_c1, Rat.cast_div,
            Rat.cast_natCast, Rat.cast_ofNat] at hbi hbj ⊢
          rw [hbi, hbj]
          push_cast; ring
        have hAhat_eq' : Ahat = A' +
            (((d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1)) * (2 / ((d : ℝ) + 1)) * (1 - γ ^ 2)) •
              vecMulVec b b := by
          ext i j
          rw [hform, show A' = A.centralCutShape a from rfl, hA'_2, Fintype.card_fin]
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
            Pi.smul_apply, smul_eq_mul, b]
          ring
        exact hAhat_eq'
      have h1_sub_γ2 : 0 ≤ 1 - γ ^ 2 := by nlinarith only [hγ_le, hγ_pos]
      have h1_sub_γ2_le : 1 - γ ^ 2 ≤ 2 * δ := by nlinarith only [hγ_lo, hγ_le, hδ_pos]
      have hden_pos : 0 < (d : ℝ) ^ 2 - 1 := by nlinarith only [hd2r]
      have hcoef_nn : 0 ≤
        ((d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1)) * (2 / ((d : ℝ) + 1)) * (1 - γ ^ 2) :=
        mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) hden_pos.le)
          (div_nonneg (by norm_num) hd1_pos.le)) h1_sub_γ2
      have hcoef_le : ((d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1)) * (2 / ((d : ℝ) + 1)) * (1 - γ ^ 2) ≤
          4 * δ := by
        have hfac1 : (d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1) ≤ 4 / 3 := by
          rw [div_le_iff₀ hden_pos]; nlinarith only [hd2r]
        have hfac2 : (2 : ℝ) / ((d : ℝ) + 1) ≤ 2 / 3 := by
          rw [div_le_iff₀ hd1_pos]; linarith only [hd2r]
        have hfac1_nn : 0 ≤ (d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1) := div_nonneg (sq_nonneg _) hden_pos.le
        have hfac2_nn : 0 ≤ (2 : ℝ) / ((d : ℝ) + 1) := div_nonneg (by norm_num) hd1_pos.le
        have hfac3 : ((d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1)) * (2 / ((d : ℝ) + 1)) ≤ 2 := by
          nlinarith only [hfac1, hfac2, hfac1_nn, hfac2_nn]
        nlinarith only [hfac3, h1_sub_γ2, h1_sub_γ2_le, hfac1_nn, hfac2_nn]
      constructor
      · intro v
        rw [hAhat_eq, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
        have hbb_nn : 0 ≤ v ⬝ᵥ (vecMulVec b b *ᵥ v) := by
          simp only [vecMulVec_mulVec, dotProduct_smul, smul_eq_mul, op_smul_eq_smul]
          rw [dotProduct_comm b v]; exact mul_self_nonneg _
        nlinarith only [hcoef_nn, hbb_nn]
      · intro v
        rw [hAhat_eq, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
        have hbb_le_A : v ⬝ᵥ (vecMulVec b b *ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v) := by
          have hcs := hA.star_dotProduct_mulVec_mul_le v a
          simp only [star_trivial] at hcs
          have hpos : 0 < a ⬝ᵥ (A *ᵥ a) := by simpa using hA.dotProduct_mulVec_pos ha
          have h1 : v ⬝ᵥ (vecMulVec b b *ᵥ v) = (v ⬝ᵥ (A *ᵥ a)) ^ 2 / (a ⬝ᵥ (A *ᵥ a)) := by
            simp only [vecMulVec_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, b,
              centralCutDir, op_smul_eq_smul]
            rw [dotProduct_comm (A *ᵥ a) v]
            have hsq : (√(a ⬝ᵥ (A *ᵥ a)))⁻¹ * (√(a ⬝ᵥ (A *ᵥ a)))⁻¹ = (a ⬝ᵥ (A *ᵥ a))⁻¹ := by
              rw [← mul_inv, Real.mul_self_sqrt hpos.le]
            rw [div_eq_mul_inv, ← hsq]; ring
          rw [h1, div_le_iff₀ hpos]
          rw [sq]; exact hcs
        have hbb_le : v ⬝ᵥ (vecMulVec b b *ᵥ v) ≤ 4 * (v ⬝ᵥ (A' *ᵥ v)) := by
          linarith only [hbb_le_A, hA'_ge_quarter v]
        have hbb_nn : 0 ≤ v ⬝ᵥ (vecMulVec b b *ᵥ v) := by
          simp only [vecMulVec_mulVec, dotProduct_smul, smul_eq_mul, op_smul_eq_smul]
          rw [dotProduct_comm b v]; exact mul_self_nonneg _
        nlinarith only [hcoef_le, hbb_le, hbb_nn, hcoef_nn]
  -- Symmetric rounding + diagonal pad `Aq`: `σ • Ahat ⪯ Aq ⪯ σ • Ahat + 2 d 2^(-p) • I`.
  set σ_q : ℚ := 1 + 1 / ((8 * d * (d + 1) : ℕ) : ℚ)
  set σ_r : ℝ := 1 + 1 / (8 * (d : ℝ) * ((d : ℝ) + 1))
  have hσ_eq : (σ_q : ℝ) = σ_r := by
    simp [σ_q, σ_r]
  have hσ_pos : 0 < σ_r := by dsimp [σ_r]; positivity
  set Asig_list : List (List ℚ) :=
    (List.range d).map fun i => (List.range d).map fun j => σ_q * (Ahat_list.getD i []).getD j 0
  have hAq_def : Aq = toMat d (qSymRoundAddDiag d p Asig_list) := rfl
  have hAq_symm : Aqᵀ = Aq := hAq_def ▸ qSymRoundAddDiag_symm d p Asig_list
  have hAq_loewner :
      (∀ v : Fin d → ℝ, σ_r * (v ⬝ᵥ (Ahat *ᵥ v)) ≤ v ⬝ᵥ (Aq *ᵥ v)) ∧
      (∀ v : Fin d → ℝ, v ⬝ᵥ (Aq *ᵥ v) ≤
        σ_r * (v ⬝ᵥ (Ahat *ᵥ v)) + 2 * (d : ℝ) * ((2 : ℝ) ^ p)⁻¹ * (v ⬝ᵥ v)) := by
    rw [← hσ_eq, hAq_def]
    exact qSymRoundAddDiag_scale_loewner (p := p) hAhat_symm
  -- Combine into `σ_r • A' ⪯ Aq ⪯ (1 + 1 / (2 d (d + 1))) • A'`.
  have hAq_ge : ∀ v : Fin d → ℝ, σ_r * (v ⬝ᵥ (A' *ᵥ v)) ≤ v ⬝ᵥ (Aq *ᵥ v) := fun v =>
    (mul_le_mul_of_nonneg_left (hAhat_loewner.1 v) hσ_pos.le).trans (hAq_loewner.1 v)
  have hAq_pd : Aq.PosDef :=
    Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hAq_symm,
        fun v hv => by
          rw [star_trivial]
          have hA'pos : 0 < v ⬝ᵥ (A' *ᵥ v) := by simpa using hA'_pd.dotProduct_mulVec_pos hv
          exact lt_of_lt_of_le (mul_pos hσ_pos hA'pos) (hAq_ge v)⟩
  have hpad_le : 2 * (d : ℝ) * ((2 : ℝ) ^ p)⁻¹ ≤
      (r ^ 2 / 4) * (1 / (512 * (d : ℝ) * ((d : ℝ) + 1))) := by
    have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < r ^ 2)).mp hp
    have h2 : 2 * (d : ℝ) * (2048 * (d : ℝ) * ((d : ℝ) + 1)) ≤
        4096 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2 := by nlinarith only [hd_pos, hd1_pos]
    have h3 : 2 * (d : ℝ) * (2048 * (d : ℝ) * ((d : ℝ) + 1)) ≤ r ^ 2 * (2 : ℝ) ^ p := by
      linarith only [h1, h2]
    have hpos : (0 : ℝ) < 2048 * (d : ℝ) * ((d : ℝ) + 1) := by positivity
    have h4 : 2 * (d : ℝ) * ((2 : ℝ) ^ p)⁻¹ ≤ r ^ 2 / (2048 * (d : ℝ) * ((d : ℝ) + 1)) := by
      rw [le_div_iff₀ hpos]
      rw [show 2 * (d : ℝ) * ((2 : ℝ) ^ p)⁻¹ * (2048 * (d : ℝ) * ((d : ℝ) + 1)) =
          (2 * (d : ℝ) * (2048 * (d : ℝ) * ((d : ℝ) + 1))) / (2 : ℝ) ^ p by ring]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith only [h3])
    have h5 : r ^ 2 / (2048 * (d : ℝ) * ((d : ℝ) + 1)) =
        (r ^ 2 / 4) * (1 / (512 * (d : ℝ) * ((d : ℝ) + 1))) := by
      field_simp [hd_pos.ne', hd1_pos.ne']; ring
    linarith only [h4, h5]
  have hAq_le : ∀ v : Fin d → ℝ,
      v ⬝ᵥ (Aq *ᵥ v) ≤ (1 + 1 / (2 * (d : ℝ) * ((d : ℝ) + 1))) * (v ⬝ᵥ (A' *ᵥ v)) := by
    intro v
    have h1 := hAq_loewner.2 v
    have h2 := hAhat_loewner.2 v
    have h3 := hA'_r2 v
    have h4 : 2 * (d : ℝ) * ((2 : ℝ) ^ p)⁻¹ * (v ⬝ᵥ v) ≤
        (1 / (512 * (d : ℝ) * ((d : ℝ) + 1))) * (v ⬝ᵥ (A' *ᵥ v)) := by
      have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
      calc 2 * (d : ℝ) * ((2 : ℝ) ^ p)⁻¹ * (v ⬝ᵥ v)
          ≤ (r ^ 2 / 4) * (1 / (512 * (d : ℝ) * ((d : ℝ) + 1))) * (v ⬝ᵥ v) :=
            mul_le_mul_of_nonneg_right hpad_le hvv
        _ = (1 / (512 * (d : ℝ) * ((d : ℝ) + 1))) * ((r ^ 2 / 4) * (v ⬝ᵥ v)) := by ring
        _ ≤ (1 / (512 * (d : ℝ) * ((d : ℝ) + 1))) * (v ⬝ᵥ (A' *ᵥ v)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : σ_r * (1 + 16 * δ) + 1 / (512 * (d : ℝ) * ((d : ℝ) + 1)) ≤
        1 + 1 / (2 * (d : ℝ) * ((d : ℝ) + 1)) := by
      set t : ℝ := 1 / (8 * (d : ℝ) * ((d : ℝ) + 1))
      have ht_pos : 0 < t := by positivity
      have ht_le : t ≤ 1 / 16 := by
        dsimp [t]; rw [div_le_iff₀ (by positivity)]
        nlinarith only [hd_pos, show (1 : ℝ) ≤ (d : ℝ) from by exact_mod_cast hd]
      have hσ_t : σ_r = 1 + t := rfl
      have hδ_t : 16 * δ = 2 * t := by
        dsimp [δ, t]; field_simp [hd_pos.ne', hd1_pos.ne']; ring
      have hq_t : 1 / (512 * (d : ℝ) * ((d : ℝ) + 1)) = t / 64 := by
        dsimp [t]; field_simp [hd_pos.ne', hd1_pos.ne']; ring
      have hh_t : 1 / (2 * (d : ℝ) * ((d : ℝ) + 1)) = 4 * t := by
        dsimp [t]; field_simp [hd_pos.ne', hd1_pos.ne']; ring
      rw [hσ_t, hδ_t, hq_t, hh_t]
      nlinarith only [ht_pos, ht_le]
    have hA'nn : 0 ≤ v ⬝ᵥ (A' *ᵥ v) := by simpa using hA'_pd.posSemidef.dotProduct_mulVec_nonneg v
    have h6 : σ_r * (v ⬝ᵥ (Ahat *ᵥ v)) ≤ σ_r * (1 + 16 * δ) * (v ⬝ᵥ (A' *ᵥ v)) := by
      have hmul := mul_le_mul_of_nonneg_left h2 hσ_pos.le
      linarith only [hmul]
    calc v ⬝ᵥ (Aq *ᵥ v)
        ≤ σ_r * (v ⬝ᵥ (Ahat *ᵥ v)) + 2 * (d : ℝ) * ((2 : ℝ) ^ p)⁻¹ * (v ⬝ᵥ v) := h1
      _ ≤ σ_r * (1 + 16 * δ) * (v ⬝ᵥ (A' *ᵥ v)) +
          (1 / (512 * (d : ℝ) * ((d : ℝ) + 1))) * (v ⬝ᵥ (A' *ᵥ v)) := add_le_add h6 h4
      _ = (σ_r * (1 + 16 * δ) + 1 / (512 * (d : ℝ) * ((d : ℝ) + 1))) * (v ⬝ᵥ (A' *ᵥ v)) := by
          ring
      _ ≤ (1 + 1 / (2 * (d : ℝ) * ((d : ℝ) + 1))) * (v ⬝ᵥ (A' *ᵥ v)) :=
          mul_le_mul_of_nonneg_right h5 hA'nn
  -- Part 2: Half-ellipsoid containment.
  set cHat_list := (List.range d).map fun i =>
    c_list.getD i 0 - ((List.range d).map fun k =>
      (qMulVec d A_list a'_list).getD k 0 / uq).getD i 0 / ((d + 1 : ℕ) : ℚ)
  have hcHat_eq : c' - toVec d cHat_list = -((1 - γ) / ((d : ℝ) + 1)) • b := by
    ext i
    have hbi : (((qMulVec d A_list a'_list)[i.1]?.getD 0 / uq : ℚ) : ℝ) = γ * b i := by
      have := congrFun hbq_eq i
      simpa [toVec, List.getD_eq_getElem?_getD, i.2] using this
    simp only [c', centralCutCenter, Fintype.card_fin, cHat_list, toVec,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.2, Option.map_some,
      Option.getD_some, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, b, c]
    simp only [Rat.cast_div] at hbi
    rw [hbi]
    push_cast; ring
  have hcq_def : res.2 = cHat_list.map (qRound p) := rfl
  have hcq_round : ∀ i : Fin d, cq i = (qRound p (cHat_list.getD i.1 0) : ℝ) := by
    intro i
    rw [show cq i = toVec d res.2 i from rfl, hcq_def]
    have hlen : i.1 < cHat_list.length := by simp [cHat_list, i.2]
    simp only [toVec, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hlen, Option.map_some, Option.getD_some]
  have hcontain : ellipsoid A c ∩ {x | a ⬝ᵥ x ≤ a ⬝ᵥ c} ⊆ ellipsoid Aq cq :=
    rationalCutUpdate_contain hd hA ha hr hA'inv_ub hp hp_abs hγ_le hγ_lo
      hcHat_eq hcq_round hAq_pd hAq_ge
  -- Part 3: Volume shrinkage.
  have hvol : volume (ellipsoid Aq cq) ≤
      ENNReal.ofReal (Real.exp (-1 / (4 * ((d : ℝ) + 1)))) * volume (ellipsoid A c) :=
    rationalCutUpdate_vol hd hA ha hAq_pd hAq_le
  -- Part 4: Eigenvalue / quadratic-form growth bound.
  have hgrowth : ∀ v : Fin d → ℝ,
      v ⬝ᵥ (Aq *ᵥ v) ≤ (1 + 2 / (d : ℝ) ^ 2) * (v ⬝ᵥ (A *ᵥ v)) :=
    rationalCutUpdate_growth hd hA ha hAq_le
  exact ⟨hAq_pd, hcontain, hvol, hgrowth⟩

end RationalEllipsoid

end Optimization

end PaperLib
