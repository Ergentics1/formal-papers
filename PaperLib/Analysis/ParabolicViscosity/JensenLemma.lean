/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Convex.Alexandrov
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Vec
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Jensen's Lemma and the Crandall–Ishii Sup-Convolution Matrix Estimate

This module develops the two core analytical and linear-algebraic pillars behind the
Crandall–Ishii theorem on sums for viscosity solutions of second-order elliptic partial
differential equations:

1. **Jensen's Lemma and Alexandrov second-order expansion** (`namespace Viscosity`):
   Let `E` be a finite-dimensional real inner product space with an additive Haar measure `μ`, and
   let `w : E → ℝ` be semiconvex on an open ball `B(x₀, r)` (meaning `x ↦ w x + (K / 2) * ‖x‖ ^ 2`
   is convex on `B(x₀, r)` for some `K ≥ 0`). If `w` attains a strict maximum on
   `closedBall x₀ r₁` (`0 < r₁ < r`) at `x₀`, then for every `δ > 0` the Jensen contact set
   `jensenContactSet w x₀ r₁ δ` of points `x ∈ ball x₀ r₁` at which `y ↦ w y - ⟪p, y⟫_ℝ` attains
   a maximum on `closedBall x₀ r₁` for some `p ∈ closedBall 0 δ` has strictly positive Haar
   measure (`Viscosity.jensen_measure_pos`). Combining this with Alexandrov's theorem
   (`ConvexOn.ae_existsUnique_isPositive_isLittleO`) yields a point `x ∈ ball x₀ r₁`, a slope
   `p ∈ closedBall 0 δ`, and a symmetric operator `M` with `-K I ≤ M ≤ 0` giving a second-order
   Taylor expansion of `w` at `x`
   (`Viscosity.exists_hasSecondOrderTaylor_of_semiconvex_strictMax`), together with its symmetric
   matrix specialization on `EuclideanSpace ℝ ι`
   (`Viscosity.exists_matrix_hasSecondOrderTaylor_of_semiconvex_strictMax`).

2. **Positive semidefinite trace monotonicity and the Crandall–Ishii resolvent**
   (`namespace Matrix`):
   We prove Loewner monotonicity of the matrix trace pairing against positive semidefinite
   matrices (`Matrix.PosSemidef.trace_mul_le_trace_mul_of_le`,
   `Matrix.PosSemidef.trace_mul_le_trace_mul_of_le_left`), define the Crandall–Ishii
   sup-convolution resolvent `Matrix.crandallIshiiResolvent A lam = A * (1 - lam • A)⁻¹`, prove
   its exact quadratic sup-convolution identity (`Matrix.crandallIshii_quad_identity`,
   `Matrix.crandallIshii_quad_identity_euclidean`) and inequality (`Matrix.crandallIshii_quad_le`,
   `Matrix.crandallIshii_quad_le_euclidean`), prove positive definiteness of `1 - lam • A` for
   `0 ≤ lam` with `lam * ‖A‖ < 1` (`Matrix.posDef_one_sub_smul_of_mul_norm_lt_one`), and establish
   the Loewner upper bound `crandallIshiiResolvent A lam ≤ A + κ • A ^ 2` for `κ > 0` and
   `0 < lam ≤ κ / (1 + κ * ‖A‖)` (`Matrix.crandallIshii_resolvent_le_add_sq_of_le`,
   `Matrix.crandallIshii_resolvent_le_add_sq`).

## Main declarations

* `Viscosity.jensenContactSet`, `Viscosity.jensenContactSet_def`,
  `Viscosity.mem_jensenContactSet_iff`, `Viscosity.jensenContactSet_mono_delta`
* `Viscosity.jensen_measure_pos`
* `Viscosity.exists_hasSecondOrderTaylor_of_semiconvex_strictMax`
* `Viscosity.exists_matrix_hasSecondOrderTaylor_of_semiconvex_strictMax`
* `Matrix.PosSemidef.trace_mul_le_trace_mul_of_le`,
  `Matrix.PosSemidef.trace_mul_le_trace_mul_of_le_left`
* `Matrix.crandallIshiiResolvent`, `Matrix.crandallIshiiResolvent_def`,
  `Matrix.crandallIshiiResolvent_zero`, `Matrix.crandallIshiiResolvent_zero_left`,
  `Matrix.crandallIshiiResolvent_eq_inv_mul`, `Matrix.isSymm_crandallIshiiResolvent`
* `Matrix.IsSymm.abs_eigenvalues_le_norm`, `Matrix.inv_crandallIshiiParam`,
  `Matrix.posDef_one_sub_smul_of_mul_norm_lt_one`, `Matrix.posDef_one_sub_crandallIshiiParam`
* `Matrix.crandallIshii_quad_identity`, `Matrix.crandallIshii_quad_identity_euclidean`,
  `Matrix.crandallIshii_quad_le`, `Matrix.crandallIshii_quad_le_euclidean`
* `Matrix.crandallIshii_resolvent_le_add_sq_of_le`, `Matrix.crandallIshii_resolvent_le_add_sq`
* `Viscosity.jensenContactSet_witness`, `Matrix.crandallIshiiResolvent_witness`
-/

public section

open Filter Set Metric Asymptotics MeasureTheory
open scoped Topology InnerProductSpace NNReal Matrix MatrixOrder Matrix.Norms.L2Operator

/-! ### Part 1: Jensen's Lemma and Alexandrov Second-Order Expansion -/

namespace Viscosity

section ContactSet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Jensen contact set of `w` on `closedBall x₀ r₁` with slope bound `δ`: the points
`x ∈ ball x₀ r₁` at which `y ↦ w y - ⟪p, y⟫_ℝ` attains its maximum on `closedBall x₀ r₁`
for some `p ∈ closedBall 0 δ`. -/
def jensenContactSet (w : E → ℝ) (x₀ : E) (r₁ δ : ℝ) : Set E :=
  {x ∈ ball x₀ r₁ | ∃ p ∈ closedBall (0 : E) δ,
    ∀ y ∈ closedBall x₀ r₁, w y - ⟪p, y⟫_ℝ ≤ w x - ⟪p, x⟫_ℝ}

/-- Definitional unfolding of `jensenContactSet`. -/
theorem jensenContactSet_def (w : E → ℝ) (x₀ : E) (r₁ δ : ℝ) :
    jensenContactSet w x₀ r₁ δ =
      {x ∈ ball x₀ r₁ | ∃ p ∈ closedBall (0 : E) δ,
        ∀ y ∈ closedBall x₀ r₁, w y - ⟪p, y⟫_ℝ ≤ w x - ⟪p, x⟫_ℝ} :=
  (rfl)

@[simp, grind =]
theorem mem_jensenContactSet_iff {w : E → ℝ} {x₀ x : E} {r₁ δ : ℝ} :
    x ∈ jensenContactSet w x₀ r₁ δ ↔
      x ∈ ball x₀ r₁ ∧ ∃ p ∈ closedBall (0 : E) δ,
        ∀ y ∈ closedBall x₀ r₁, w y - ⟪p, y⟫_ℝ ≤ w x - ⟪p, x⟫_ℝ :=
  (Iff.rfl)

/-- Increasing the slope bound `δ` enlarges the Jensen contact set. -/
theorem jensenContactSet_mono_delta {w : E → ℝ} {x₀ : E} {r₁ δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    jensenContactSet w x₀ r₁ δ₁ ⊆ jensenContactSet w x₀ r₁ δ₂ := by
  rintro x ⟨hxball, p, hp, hmax⟩
  exact ⟨hxball, p, closedBall_subset_closedBall hδ hp, hmax⟩

end ContactSet

section JensenHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_sq_sub_norm_sq (x y : E) :
    ‖y‖ ^ 2 - ‖x‖ ^ 2 = 2 * ⟪y - x, x⟫_ℝ + ‖y - x‖ ^ 2 := by
  have h : y = (y - x) + x := by abel
  conv_lhs => rw [h]
  rw [norm_add_sq_real]
  ring

private lemma convexOn_norm_sq {s : Set E} (hs : Convex ℝ s) :
    ConvexOn ℝ s (fun x : E ↦ ‖x‖ ^ 2) := by
  refine ⟨hs, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hident : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb, real_inner_smul_left,
      real_inner_smul_right]
    have ha1 : a * (1 - a) = a * b := by nlinarith
    have hb1 : b * (1 - b) = a * b := by nlinarith
    nlinarith
  have hnonneg : 0 ≤ a * b * ‖x - y‖ ^ 2 := by positivity
  linarith

private lemma convexOn_add_half_mul_norm_sq {s : Set E} {w : E → ℝ} {K c : ℝ}
    (hc : 0 ≤ c) (hconv : ConvexOn ℝ s (fun x ↦ w x + (K / 2) * ‖x‖ ^ 2)) :
    ConvexOn ℝ s (fun x ↦ w x + ((K + c) / 2) * ‖x‖ ^ 2) := by
  have hadd := hconv.add ((convexOn_norm_sq hconv.1).smul (show 0 ≤ c / 2 by positivity))
  refine hadd.congr fun x _ ↦ ?_
  simp only [Pi.add_apply, smul_eq_mul]
  ring

private lemma hasGradientAt_of_semiconvex_isMaxOn [FiniteDimensional ℝ E]
    {w : E → ℝ} {x₀ x p : E} {r r₁ K' : ℝ}
    (hr₁ : 0 < r₁) (hr₁r : r₁ < r) (hK' : 0 < K')
    (hconv : ConvexOn ℝ (ball x₀ r) (fun z ↦ w z + (K' / 2) * ‖z‖ ^ 2))
    (hx : x ∈ ball x₀ (r₁ / 2))
    (hmax : ∀ y ∈ closedBall x₀ r₁, w y - ⟪p, y⟫_ℝ ≤ w x - ⟪p, x⟫_ℝ) :
    (∀ y ∈ ball x₀ r, w x + ⟪y - x, p⟫_ℝ - (K' / 2) * ‖y - x‖ ^ 2 ≤ w y) ∧
      HasGradientAt w p x := by
  have hxball : x ∈ ball x₀ r := ball_subset_ball (by linarith) hx
  obtain ⟨q, hq⟩ := hconv.exists_forall_add_inner_le isOpen_ball hxball
  have hlower_q : ∀ y ∈ ball x₀ r,
      w x + ⟪y - x, q - K' • x⟫_ℝ - (K' / 2) * ‖y - x‖ ^ 2 ≤ w y := by
    intro y hy
    have hqy := hq y hy
    have hsq : K' / 2 * (‖y‖ ^ 2 - ‖x‖ ^ 2) = K' * ⟪y - x, x⟫_ℝ + K' / 2 * ‖y - x‖ ^ 2 := by
      rw [norm_sq_sub_norm_sq x y]; ring
    rw [inner_sub_right, real_inner_smul_right]
    linarith
  have hsubball : ball x (r₁ / 2) ⊆ closedBall x₀ r₁ := by
    intro y hy
    rw [mem_closedBall]
    linarith [dist_triangle y x x₀, mem_ball.mp hy, mem_ball.mp hx]
  have hvzero : q - K' • x - p = 0 := by
    set v := q - K' • x - p
    by_contra hv
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set t := min (r₁ / (4 * ‖v‖)) (1 / (K' + 1))
    have htpos : 0 < t := lt_min (by positivity) (by positivity)
    have htv : t * ‖v‖ < r₁ / 2 := by
      have h2 : t * ‖v‖ ≤ r₁ / 4 := by
        calc t * ‖v‖ ≤ (r₁ / (4 * ‖v‖)) * ‖v‖ :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) hvpos.le
          _ = r₁ / 4 := by field_simp
      linarith
    have hy_mem : x + t • v ∈ closedBall x₀ r₁ := by
      refine hsubball ?_
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos htpos]
      exact htv
    have hlow := hlower_q (x + t • v) (closedBall_subset_ball hr₁r hy_mem)
    have hup := hmax (x + t • v) hy_mem
    have hcomb : ⟪(x + t • v) - x, v⟫_ℝ ≤ (K' / 2) * ‖(x + t • v) - x‖ ^ 2 := by
      have hp1 : ⟪p, (x + t • v) - x⟫_ℝ = ⟪(x + t • v) - x, p⟫_ℝ := real_inner_comm _ _
      have hp2 : ⟪p, (x + t • v) - x⟫_ℝ = ⟪p, x + t • v⟫_ℝ - ⟪p, x⟫_ℝ := inner_sub_right _ _ _
      have hv1 : ⟪(x + t • v) - x, v⟫_ℝ =
          ⟪(x + t • v) - x, q - K' • x⟫_ℝ - ⟪(x + t • v) - x, p⟫_ℝ := inner_sub_right _ _ _
      linarith
    simp only [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_smul, Real.norm_eq_abs, abs_of_pos htpos, mul_pow] at hcomb
    have hkt : (K' / 2) * t < 1 := by
      have h1 : (K' / 2) * t ≤ (K' / 2) * (1 / (K' + 1)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      have h2 : (K' / 2) * (1 / (K' + 1)) < 1 := by
        rw [mul_one_div, div_lt_one (by linarith)]
        linarith
      linarith
    have hpos_fac : 0 < t * ‖v‖ ^ 2 := by positivity
    nlinarith
  have hqp : q - K' • x = p := sub_eq_zero.mp hvzero
  rw [hqp] at hlower_q
  refine ⟨hlower_q, ?_⟩
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  have hbound : ∀ᶠ h in 𝓝 (0 : E),
      ‖w (x + h) - w x - (InnerProductSpace.toDual ℝ E p) h‖ ≤ (K' / 2) * ‖h‖ ^ 2 := by
    refine eventually_of_mem (Metric.ball_mem_nhds (0 : E) (by positivity : 0 < r₁ / 2)) ?_
    intro h hh
    have hxmem : x + h ∈ closedBall x₀ r₁ := by
      refine hsubball ?_
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact mem_ball_zero_iff.mp hh
    have hlow := hlower_q (x + h) (closedBall_subset_ball hr₁r hxmem)
    have hup := hmax (x + h) hxmem
    simp only [add_sub_cancel_left] at hlow
    have hdual : (InnerProductSpace.toDual ℝ E p) h = ⟪p, h⟫_ℝ := rfl
    have hcomm : ⟪h, p⟫_ℝ = ⟪p, h⟫_ℝ := real_inner_comm _ _
    have hlin : ⟪p, x + h⟫_ℝ = ⟪p, x⟫_ℝ + ⟪p, h⟫_ℝ := inner_add_right _ _ _
    rw [hdual, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hO : (fun h : E ↦ w (x + h) - w x - (InnerProductSpace.toDual ℝ E p) h)
      =O[𝓝 0] (fun h : E ↦ ‖h‖ ^ 2) :=
    IsBigO.of_bound (K' / 2) <| hbound.mono fun h hh ↦ by
      rw [Real.norm_eq_abs (‖h‖ ^ 2), abs_of_nonneg (sq_nonneg ‖h‖)]
      exact hh
  have ho : (fun h : E ↦ ‖h‖ ^ 2) =o[𝓝 (0 : E)] (fun h : E ↦ h) := by
    rw [isLittleO_iff]
    intro c hc
    refine eventually_of_mem (Metric.ball_mem_nhds (0 : E) hc) fun h hh ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hh).le (norm_nonneg h)
  exact hO.trans_isLittleO ho

private lemma exists_delta_interior_max [FiniteDimensional ℝ E]
    {w : E → ℝ} {x₀ : E} {r₁ K' δ : ℝ}
    (hr₁ : 0 < r₁) (hK' : 0 < K') (hδ : 0 < δ)
    (hcont : ContinuousOn w (closedBall x₀ r₁))
    (hstrict : ∀ x ∈ closedBall x₀ r₁, x ≠ x₀ → w x < w x₀) :
    ∃ δ' > 0, δ' ≤ δ ∧ 2 * δ' / K' < r₁ / 2 ∧
      ∀ p ∈ closedBall (0 : E) δ',
        ∃ x ∈ ball x₀ (r₁ / 2), ∀ y ∈ closedBall x₀ r₁, w y - ⟪p, y⟫_ℝ ≤ w x - ⟪p, x⟫_ℝ := by
  set A : Set E := closedBall x₀ r₁ \ ball x₀ (r₁ / 2)
  have hcb_compact : IsCompact (closedBall x₀ r₁) := isCompact_closedBall x₀ r₁
  have hcb_nonempty : (closedBall x₀ r₁).Nonempty := ⟨x₀, mem_closedBall_self hr₁.le⟩
  by_cases hA : A.Nonempty
  · obtain ⟨x_max, hx_max_mem, hx_max⟩ :=
      (hcb_compact.diff isOpen_ball).exists_isMaxOn hA (hcont.mono sdiff_subset)
    have hx_ne : x_max ≠ x₀ := by
      rintro rfl
      exact hx_max_mem.2 (mem_ball_self (by positivity))
    have hgap : 0 < w x₀ - w x_max := sub_pos.mpr (hstrict x_max hx_max_mem.1 hx_ne)
    set δ' := min δ (min (K' * r₁ / 8) ((w x₀ - w x_max) / (2 * r₁)))
    have hδ'pos : 0 < δ' := lt_min hδ (lt_min (by positivity) (by positivity))
    have hδ'K : 2 * δ' / K' < r₁ / 2 := by
      have h1 : δ' ≤ K' * r₁ / 8 := (min_le_right _ _).trans (min_le_left _ _)
      rw [div_lt_iff₀ hK']
      nlinarith
    have hδ'gap : δ' * r₁ < w x₀ - w x_max := by
      have h1 : δ' ≤ (w x₀ - w x_max) / (2 * r₁) := (min_le_right _ _).trans (min_le_right _ _)
      have h2 : δ' * r₁ ≤ (w x₀ - w x_max) / 2 := by
        calc δ' * r₁ ≤ ((w x₀ - w x_max) / (2 * r₁)) * r₁ :=
              mul_le_mul_of_nonneg_right h1 hr₁.le
          _ = (w x₀ - w x_max) / 2 := by field_simp
      linarith
    refine ⟨δ', hδ'pos, min_le_left _ _, hδ'K, fun p hp ↦ ?_⟩
    have hcont_p : ContinuousOn (fun y ↦ w y - ⟪p, y⟫_ℝ) (closedBall x₀ r₁) :=
      hcont.sub ((continuous_const.inner continuous_id).continuousOn)
    obtain ⟨x, hx_mem, hx_isMax⟩ := hcb_compact.exists_isMaxOn hcb_nonempty hcont_p
    have hx_ball : x ∈ ball x₀ (r₁ / 2) := by
      by_contra hnot
      have hwx : w x ≤ w x_max := hx_max ⟨hx_mem, hnot⟩
      have hcs : ⟪p, x₀ - x⟫_ℝ ≤ δ' * r₁ := by
        have hxnorm : ‖x₀ - x‖ ≤ r₁ := by
          rw [norm_sub_rev, ← dist_eq_norm]
          exact mem_closedBall.mp hx_mem
        calc ⟪p, x₀ - x⟫_ℝ ≤ ‖p‖ * ‖x₀ - x‖ := real_inner_le_norm p (x₀ - x)
          _ ≤ δ' * r₁ :=
            mul_le_mul (mem_closedBall_zero_iff.mp hp) hxnorm (norm_nonneg _) hδ'pos.le
      rw [inner_sub_right] at hcs
      have hge : w x₀ - ⟪p, x₀⟫_ℝ ≤ w x - ⟪p, x⟫_ℝ := hx_isMax (mem_closedBall_self hr₁.le)
      linarith
    exact ⟨x, hx_ball, fun y hy ↦ hx_isMax hy⟩
  · set δ' := min δ (K' * r₁ / 8)
    have hδ'K : 2 * δ' / K' < r₁ / 2 := by
      have h1 : δ' ≤ K' * r₁ / 8 := min_le_right _ _
      rw [div_lt_iff₀ hK']
      nlinarith
    refine ⟨δ', lt_min hδ (by positivity), min_le_left _ _, hδ'K, fun p _ ↦ ?_⟩
    have hcont_p : ContinuousOn (fun y ↦ w y - ⟪p, y⟫_ℝ) (closedBall x₀ r₁) :=
      hcont.sub ((continuous_const.inner continuous_id).continuousOn)
    obtain ⟨x, hx_mem, hx_isMax⟩ := hcb_compact.exists_isMaxOn hcb_nonempty hcont_p
    have hx_ball : x ∈ ball x₀ (r₁ / 2) := by
      by_contra hnot
      exact hA ⟨x, hx_mem, hnot⟩
    exact ⟨x, hx_ball, fun y hy ↦ hx_isMax hy⟩

private lemma lipschitzOnWith_gradient_jensenContact [FiniteDimensional ℝ E]
    {w : E → ℝ} {x₀ : E} {r r₁ K' δ' : ℝ}
    (hr₁ : 0 < r₁) (hr₁r : r₁ < r) (hK' : 0 < K') (hδ'K : 2 * δ' / K' < r₁ / 2)
    (hconv : ConvexOn ℝ (ball x₀ r) (fun z ↦ w z + (K' / 2) * ‖z‖ ^ 2)) :
    LipschitzOnWith ⟨2 * K', by positivity⟩ (gradient w)
      {x ∈ ball x₀ (r₁ / 2) | ∃ p ∈ closedBall (0 : E) δ',
        ∀ y ∈ closedBall x₀ r₁, w y - ⟪p, y⟫_ℝ ≤ w x - ⟪p, x⟫_ℝ} := by
  refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_
  rcases hx₁ with ⟨hx₁_ball, p₁, hp₁_ball, hmax₁⟩
  rcases hx₂ with ⟨hx₂_ball, p₂, hp₂_ball, hmax₂⟩
  obtain ⟨_, hgrad₁⟩ := hasGradientAt_of_semiconvex_isMaxOn hr₁ hr₁r hK' hconv hx₁_ball hmax₁
  obtain ⟨hlow₂, hgrad₂⟩ := hasGradientAt_of_semiconvex_isMaxOn hr₁ hr₁r hK' hconv hx₂_ball hmax₂
  rw [hgrad₁.gradient, hgrad₂.gradient, dist_eq_norm, dist_eq_norm]
  set h : E := K'⁻¹ • (p₂ - p₁)
  have hh_norm : ‖h‖ < r₁ / 2 := by
    have hdiff : ‖p₂ - p₁‖ ≤ 2 * δ' := by
      have := add_le_add (mem_closedBall_zero_iff.mp hp₂_ball) (mem_closedBall_zero_iff.mp hp₁_ball)
      linarith [norm_sub_le p₂ p₁]
    calc ‖h‖ = K'⁻¹ * ‖p₂ - p₁‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hK')]
      _ ≤ K'⁻¹ * (2 * δ') := mul_le_mul_of_nonneg_left hdiff (inv_pos.mpr hK').le
      _ = 2 * δ' / K' := by ring
      _ < r₁ / 2 := hδ'K
  have hy_cb : x₂ + h ∈ closedBall x₀ r₁ := by
    rw [mem_closedBall]
    have h1 : dist (x₂ + h) x₂ = ‖h‖ := by rw [dist_eq_norm, add_sub_cancel_left]
    linarith [dist_triangle (x₂ + h) x₂ x₀, mem_ball.mp hx₂_ball]
  have h1 := hlow₂ (x₂ + h) (closedBall_subset_ball hr₁r hy_cb)
  simp only [add_sub_cancel_left] at h1
  have h2 := hmax₁ (x₂ + h) hy_cb
  have h3 := hmax₂ x₁ (ball_subset_closedBall (ball_subset_ball (by linarith) hx₁_ball))
  have hineq : ⟪h, p₂ - p₁⟫_ℝ - (K' / 2) * ‖h‖ ^ 2 ≤ ⟪x₂ - x₁, p₁ - p₂⟫_ℝ := by
    have ha : ⟪p₁, x₂ + h⟫_ℝ = ⟪p₁, x₂⟫_ℝ + ⟪p₁, h⟫_ℝ := inner_add_right _ _ _
    have hb : ⟪h, p₂ - p₁⟫_ℝ = ⟪h, p₂⟫_ℝ - ⟪p₁, h⟫_ℝ := by
      rw [inner_sub_right, real_inner_comm h p₁]
    have hc : ⟪x₂ - x₁, p₁ - p₂⟫_ℝ =
        ⟪p₁, x₂⟫_ℝ - ⟪p₁, x₁⟫_ℝ - ⟪p₂, x₂⟫_ℝ + ⟪p₂, x₁⟫_ℝ := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_comm x₂ p₁, real_inner_comm x₂ p₂,
        real_inner_comm x₁ p₁, real_inner_comm x₁ p₂]
      ring
    linarith
  have hlhs : ⟪h, p₂ - p₁⟫_ℝ - (K' / 2) * ‖h‖ ^ 2 = (2 * K')⁻¹ * ‖p₂ - p₁‖ ^ 2 := by
    simp only [h, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hK'), mul_pow]
    field_simp
    ring
  have hrhs : ⟪x₂ - x₁, p₁ - p₂⟫_ℝ ≤ ‖p₂ - p₁‖ * ‖x₁ - x₂‖ := by
    calc ⟪x₂ - x₁, p₁ - p₂⟫_ℝ ≤ ‖x₂ - x₁‖ * ‖p₁ - p₂‖ := real_inner_le_norm _ _
      _ = ‖p₂ - p₁‖ * ‖x₁ - x₂‖ := by rw [norm_sub_rev x₂ x₁, norm_sub_rev p₁ p₂, mul_comm]
  have hsq : ‖p₂ - p₁‖ ^ 2 ≤ (2 * K' * ‖x₁ - x₂‖) * ‖p₂ - p₁‖ := by
    have hmul : (2 * K') * ((2 * K')⁻¹ * ‖p₂ - p₁‖ ^ 2) ≤
        (2 * K') * (‖p₂ - p₁‖ * ‖x₁ - x₂‖) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [mul_inv_cancel_left₀ (by positivity)] at hmul
    linarith
  change ‖p₁ - p₂‖ ≤ (2 * K') * ‖x₁ - x₂‖
  rw [norm_sub_rev p₁ p₂]
  rcases (norm_nonneg (p₂ - p₁)).eq_or_lt with hzero | hpos
  · rw [← hzero]; positivity
  · nlinarith

end JensenHelpers

section JensenMain

/-- **Jensen's Lemma** (Crandall–Ishii).
Let `w : E → ℝ` be semiconvex on an open ball `ball x₀ r` in a finite-dimensional real inner
product space `E` with an additive Haar measure `μ` (meaning `x ↦ w x + (K / 2) * ‖x‖ ^ 2` is
convex on `ball x₀ r` for some `K ≥ 0`). If `w` attains a strict maximum on `closedBall x₀ r₁`
(`0 < r₁ < r`) at `x₀`, then for every `δ > 0` the Jensen contact set `jensenContactSet w x₀ r₁ δ`
has strictly positive `μ`-measure. -/
theorem jensen_measure_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {w : E → ℝ} {x₀ : E} {r r₁ K δ : ℝ}
    (hr₁ : 0 < r₁) (hr₁r : r₁ < r) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hconv : ConvexOn ℝ (ball x₀ r) (fun x ↦ w x + (K / 2) * ‖x‖ ^ 2))
    (hstrict : ∀ x ∈ closedBall x₀ r₁, x ≠ x₀ → w x < w x₀) :
    0 < μ (jensenContactSet w x₀ r₁ δ) := by
  set K' : ℝ := K + 1
  have hK' : 0 < K' := by positivity
  have hconv' : ConvexOn ℝ (ball x₀ r) (fun x ↦ w x + (K' / 2) * ‖x‖ ^ 2) :=
    convexOn_add_half_mul_norm_sq zero_le_one hconv
  have hcont_g : ContinuousOn (fun x ↦ w x + (K' / 2) * ‖x‖ ^ 2) (ball x₀ r) := by
    simpa only [isOpen_ball.interior_eq] using hconv'.continuousOn_interior
  have hcont_w : ContinuousOn w (closedBall x₀ r₁) := by
    have hsub : ContinuousOn (fun x ↦ (w x + (K' / 2) * ‖x‖ ^ 2) - (K' / 2) * ‖x‖ ^ 2)
        (closedBall x₀ r₁) :=
      (hcont_g.mono (closedBall_subset_ball hr₁r)).sub
        ((continuous_const.mul (continuous_norm.pow 2)).continuousOn)
    exact hsub.congr fun x _ ↦ by ring
  obtain ⟨δ', hδ'pos, hδ'le, hδ'K, hsurj⟩ :=
    exists_delta_interior_max hr₁ hK' hδ hcont_w hstrict
  set S' : Set E :=
    {x ∈ ball x₀ (r₁ / 2) | ∃ p ∈ closedBall (0 : E) δ',
      ∀ y ∈ closedBall x₀ r₁, w y - ⟪p, y⟫_ℝ ≤ w x - ⟪p, x⟫_ℝ}
  have hsub : S' ⊆ jensenContactSet w x₀ r₁ δ := by
    rintro x ⟨hxball, p, hp, hmax⟩
    exact ⟨ball_subset_ball (by linarith) hxball, p, closedBall_subset_closedBall hδ'le hp, hmax⟩
  have hlip : LipschitzOnWith ⟨2 * K', by positivity⟩ (gradient w) S' :=
    lipschitzOnWith_gradient_jensenContact hr₁ hr₁r hK' hδ'K hconv'
  have himg : closedBall (0 : E) δ' ⊆ gradient w '' S' := by
    intro p hp
    obtain ⟨x, hxball, hmax⟩ := hsurj p hp
    obtain ⟨_, hgrad⟩ := hasGradientAt_of_semiconvex_isMaxOn hr₁ hr₁r hK' hconv' hxball hmax
    exact ⟨x, ⟨hxball, p, hp, hmax⟩, hgrad.gradient⟩
  have hpos' : 0 < μ S' := by
    rw [pos_iff_ne_zero]
    intro hzero
    have hnull_ball : μ (closedBall (0 : E) δ') = 0 :=
      measure_mono_null himg (hlip.addHaar_image_eq_zero μ μ le_rfl hzero)
    have hball_pos : 0 < μ (closedBall (0 : E) δ') :=
      (measure_ball_pos μ (0 : E) hδ'pos).trans_le (measure_mono ball_subset_closedBall)
    exact hball_pos.ne' hnull_ball
  exact hpos'.trans_le (measure_mono hsub)

/-- **Jensen's Lemma combined with Alexandrov's theorem.**
Under the hypotheses of `jensen_measure_pos`, there exist a contact point `x ∈ ball x₀ r₁`,
a slope `p ∈ closedBall 0 δ`, and a symmetric continuous linear operator `M : E →L[ℝ] E` such that:
* `y ↦ w y - ⟪p, y⟫_ℝ` attains its maximum on `closedBall x₀ r₁` at `x`,
* `w` has gradient `p` at `x`,
* `-K • I ≤ M ≤ 0` (meaning `(M + K • I).IsPositive` and `(-M).IsPositive`),
* `w y = w x + ⟪p, y - x⟫_ℝ + ⟪M (y - x), y - x⟫_ℝ / 2 + o(‖y - x‖ ^ 2)` as `y → x`. -/
theorem exists_hasSecondOrderTaylor_of_semiconvex_strictMax {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {w : E → ℝ} {x₀ : E} {r r₁ K δ : ℝ}
    (hr₁ : 0 < r₁) (hr₁r : r₁ < r) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hconv : ConvexOn ℝ (ball x₀ r) (fun x ↦ w x + (K / 2) * ‖x‖ ^ 2))
    (hstrict : ∀ x ∈ closedBall x₀ r₁, x ≠ x₀ → w x < w x₀) :
    ∃ x ∈ ball x₀ r₁, ∃ p ∈ closedBall (0 : E) δ, ∃ M : E →L[ℝ] E,
      (∀ y ∈ closedBall x₀ r₁, w y - ⟪p, y⟫_ℝ ≤ w x - ⟪p, x⟫_ℝ) ∧
      HasGradientAt w p x ∧
      M.IsSymmetric ∧
      (M + K • ContinuousLinearMap.id ℝ E).IsPositive ∧
      (-M).IsPositive ∧
      (fun y ↦ w y - w x - ⟪p, y - x⟫_ℝ - ⟪M (y - x), y - x⟫_ℝ / 2)
        =o[𝓝 x] fun y ↦ ‖y - x‖ ^ 2 := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  set μ : Measure E := Measure.addHaar
  have hpos : 0 < μ (jensenContactSet w x₀ r₁ δ) :=
    jensen_measure_pos μ hr₁ hr₁r hK hδ hconv hstrict
  obtain ⟨x, ⟨hx_ball, p, hp_cb, hmax⟩, hx_alex⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne'
      (ae_restrict_of_ae (hconv.ae_existsUnique_isPositive_isLittleO (μ := μ)))
  obtain ⟨hg_diff, A, ⟨hA_pos, hA_taylor⟩, -⟩ := hx_alex (ball_subset_ball hr₁r.le hx_ball)
  have hnorm_grad : HasGradientAt (fun y : E ↦ (K / 2) * ‖y‖ ^ 2) (K • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hinner_deriv : HasFDerivAt (fun y : E ↦ ⟪y, y⟫_ℝ)
        (InnerProductSpace.toDual ℝ E ((2 : ℝ) • x)) x := by
      refine ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq,
        InnerProductSpace.toDual_apply_apply, real_inner_smul_left, real_inner_comm v x]
      ring
    have heq_norm : (fun y : E ↦ (K / 2) * ‖y‖ ^ 2) = fun y : E ↦ (K / 2) * ⟪y, y⟫_ℝ := by
      ext y; rw [real_inner_self_eq_norm_sq]
    rw [heq_norm]
    refine (hinner_deriv.const_mul (K / 2)).congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
    ring
  have hw_diff : DifferentiableAt ℝ w x := by
    have hsub := hg_diff.sub hnorm_grad.differentiableAt
    have heq : (fun y : E ↦ w y + (K / 2) * ‖y‖ ^ 2) - (fun y : E ↦ (K / 2) * ‖y‖ ^ 2) = w := by
      ext y; simp
    rwa [heq] at hsub
  have hlocalMax : IsLocalMax (fun y ↦ w y - ⟪p, y⟫_ℝ) x := by
    filter_upwards [closedBall_mem_nhds_of_mem hx_ball] with y hy
    exact hmax y hy
  have hp_grad : HasGradientAt (fun y : E ↦ ⟪p, y⟫_ℝ) p x :=
    (InnerProductSpace.toDual ℝ E p).hasFDerivAt
  have hzero_fderiv := hlocalMax.hasFDerivAt_eq_zero
    (hw_diff.hasGradientAt.hasFDerivAt.sub hp_grad.hasFDerivAt)
  have hgrad_w : HasGradientAt w p x := by
    have hpeq : gradient w x = p := by
      apply (InnerProductSpace.toDual ℝ E).injective
      rw [← sub_eq_zero, ← map_sub]
      simpa only [map_sub] using hzero_fderiv
    rw [← hpeq]
    exact hw_diff.hasGradientAt
  have hgrad_g : gradient (fun y : E ↦ w y + (K / 2) * ‖y‖ ^ 2) x = p + K • x := by
    have hadd : HasGradientAt (fun y : E ↦ w y + (K / 2) * ‖y‖ ^ 2) (p + K • x) x := by
      rw [hasGradientAt_iff_hasFDerivAt, map_add]
      exact hgrad_w.hasFDerivAt.add hnorm_grad.hasFDerivAt
    exact hadd.gradient
  set M : E →L[ℝ] E := A - K • ContinuousLinearMap.id ℝ E
  have hM_taylor : (fun y ↦ w y - w x - ⟪p, y - x⟫_ℝ - ⟪M (y - x), y - x⟫_ℝ / 2)
      =o[𝓝 x] fun y ↦ ‖y - x‖ ^ 2 := by
    rw [hgrad_g] at hA_taylor
    refine hA_taylor.congr_left fun y ↦ ?_
    have hsq : K / 2 * (‖y‖ ^ 2 - ‖x‖ ^ 2) = K * ⟪y - x, x⟫_ℝ + K / 2 * ‖y - x‖ ^ 2 := by
      rw [norm_sq_sub_norm_sq x y]; ring
    have hM_app : ⟪M (y - x), y - x⟫_ℝ = ⟪A (y - x), y - x⟫_ℝ - K * ‖y - x‖ ^ 2 := by
      rw [show M (y - x) = A (y - x) - K • (y - x) from rfl, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hinner : ⟪p + K • x, y - x⟫_ℝ = ⟪p, y - x⟫_ℝ + K * ⟪y - x, x⟫_ℝ := by
      rw [inner_add_left, real_inner_smul_left, real_inner_comm x (y - x)]
    linarith
  have hM_symm : M.IsSymmetric := fun u v ↦ by
    change ⟪M u, v⟫_ℝ = ⟪u, M v⟫_ℝ
    have hA_uv : ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ := hA_pos.isSymmetric u v
    rw [show M u = A u - K • u from rfl, show M v = A v - K • v from rfl,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hA_uv]
  have hM_lower : (M + K • ContinuousLinearMap.id ℝ E).IsPositive := by
    have : M + K • ContinuousLinearMap.id ℝ E = A := by simp [M]
    rwa [this]
  have hM_nonpos : ∀ v : E, ⟪M v, v⟫_ℝ ≤ 0 := by
    intro v
    by_contra hlt
    push Not at hlt
    by_cases hv : v = 0
    · subst hv; simp at hlt
    have hvpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    set c : ℝ := ⟪M v, v⟫_ℝ / (4 * ‖v‖ ^ 2)
    have hc : 0 < c := by positivity
    have hev : ∀ᶠ y in 𝓝 x,
        y ∈ closedBall x₀ r₁ ∧
        ‖w y - w x - ⟪p, y - x⟫_ℝ - ⟪M (y - x), y - x⟫_ℝ / 2‖ ≤ c * ‖‖y - x‖ ^ 2‖ :=
      Filter.Eventually.and (closedBall_mem_nhds_of_mem hx_ball) (hM_taylor.bound hc)
    have hlim : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] 0) (𝓝 x) :=
      (Continuous.tendsto' (by fun_prop) 0 x (by simp)).mono_left nhdsWithin_le_nhds
    have hev_t : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi (0 : ℝ) ∧
        (x + t • v ∈ closedBall x₀ r₁ ∧
        ‖w (x + t • v) - w x - ⟪p, (x + t • v) - x⟫_ℝ -
          ⟪M ((x + t • v) - x), (x + t • v) - x⟫_ℝ / 2‖ ≤ c * ‖‖(x + t • v) - x‖ ^ 2‖) :=
      Filter.Eventually.and self_mem_nhdsWithin (hlim.eventually hev)
    obtain ⟨t, ht_pos, ht_mem, ht_bd⟩ := hev_t.exists
    have hmax_t : w (x + t • v) - w x - t * ⟪p, v⟫_ℝ ≤ 0 := by
      have hm := hmax (x + t • v) ht_mem
      have hlin : ⟪p, x + t • v⟫_ℝ = ⟪p, x⟫_ℝ + t * ⟪p, v⟫_ℝ := by
        rw [inner_add_right, real_inner_smul_right]
      linarith
    simp only [add_sub_cancel_left, map_smul, real_inner_smul_left, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, mul_pow,
      abs_of_nonneg (by positivity : 0 ≤ t ^ 2 * ‖v‖ ^ 2)] at ht_bd
    have habs := (abs_le.mp ht_bd).1
    have hc_val : c * (t ^ 2 * ‖v‖ ^ 2) = t ^ 2 * ⟪M v, v⟫_ℝ / 4 := by
      simp only [c]; field_simp
    have ht2pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
    nlinarith
  have hM_upper : (-M).IsPositive := by
    refine ⟨fun u v ↦ ?_, fun v ↦ ?_⟩
    · change ⟪-M u, v⟫_ℝ = ⟪u, -M v⟫_ℝ
      have hM_uv : ⟪M u, v⟫_ℝ = ⟪u, M v⟫_ℝ := hM_symm u v
      rw [inner_neg_left, inner_neg_right, hM_uv]
    · change 0 ≤ ⟪-M v, v⟫_ℝ
      rw [inner_neg_left]
      linarith [hM_nonpos v]
  exact ⟨x, hx_ball, p, hp_cb, M, hmax, hgrad_w, hM_symm, hM_lower, hM_upper, hM_taylor⟩

/-- Euclidean matrix specialization of `exists_hasSecondOrderTaylor_of_semiconvex_strictMax`:
on `EuclideanSpace ℝ ι`, the Alexandrov Hessian is a symmetric matrix `X : Matrix ι ι ℝ`
satisfying `-(K • 1) ≤ X ≤ 0` in the Loewner order. -/
theorem exists_matrix_hasSecondOrderTaylor_of_semiconvex_strictMax
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : EuclideanSpace ℝ ι → ℝ} {x₀ : EuclideanSpace ℝ ι} {r r₁ K δ : ℝ}
    (hr₁ : 0 < r₁) (hr₁r : r₁ < r) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hconv : ConvexOn ℝ (ball x₀ r) (fun x ↦ w x + (K / 2) * ‖x‖ ^ 2))
    (hstrict : ∀ x ∈ closedBall x₀ r₁, x ≠ x₀ → w x < w x₀) :
    ∃ x ∈ ball x₀ r₁, ∃ p ∈ closedBall (0 : EuclideanSpace ℝ ι) δ, ∃ X : Matrix ι ι ℝ,
      (∀ y ∈ closedBall x₀ r₁, w y - ⟪p, y⟫_ℝ ≤ w x - ⟪p, x⟫_ℝ) ∧
      HasGradientAt w p x ∧
      X.IsSymm ∧
      -(K • (1 : Matrix ι ι ℝ)) ≤ X ∧
      X ≤ 0 ∧
      (fun y ↦ w y - w x - ⟪p, y - x⟫_ℝ -
          ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) X (y - x), y - x⟫_ℝ / 2)
        =o[𝓝 x] fun y ↦ ‖y - x‖ ^ 2 := by
  obtain ⟨x, hx_ball, p, hp_cb, M, hmax, hgrad, hM_symm, hM_lower, hM_upper, hM_taylor⟩ :=
    exists_hasSecondOrderTaylor_of_semiconvex_strictMax hr₁ hr₁r hK hδ hconv hstrict
  set X : Matrix ι ι ℝ := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm M
  have hXM : Matrix.toEuclideanCLM (𝕜 := ℝ) X = M :=
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).apply_symm_apply M
  have hX_herm : X.IsHermitian := by
    rw [← Matrix.isSymmetric_toEuclideanLin_iff]
    intro u v
    have hM_uv : ⟪M u, v⟫_ℝ = ⟪u, M v⟫_ℝ := hM_symm u v
    simpa only [← Matrix.toEuclideanCLM_apply, hXM] using hM_uv
  have hX_symm : X.IsSymm := Matrix.isHermitian_iff_isSymm.mp hX_herm
  have hX_lower : -(K • (1 : Matrix ι ι ℝ)) ≤ X := by
    rw [Matrix.le_iff, sub_neg_eq_add]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]
      exact hX_symm.add (Matrix.isSymm_one.smul K)
    · set u : EuclideanSpace ℝ ι := WithLp.toLp 2 v
      have hquad : star v ⬝ᵥ (X + K • (1 : Matrix ι ι ℝ)) *ᵥ v =
          ⟪(M + K • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) u, u⟫_ℝ := by
        have h1 := Matrix.inner_toEuclideanCLM (X + K • (1 : Matrix ι ι ℝ)) u u
        rw [star_trivial, ← h1, real_inner_comm, map_add, map_smul, map_one, hXM]
        rfl
      rw [hquad]
      simpa only [RCLike.re_to_real] using hM_lower.re_inner_nonneg_left u
  have hX_upper : X ≤ 0 := by
    rw [Matrix.le_iff, zero_sub]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]
      exact hX_symm.neg
    · set u : EuclideanSpace ℝ ι := WithLp.toLp 2 v
      have hquad : star v ⬝ᵥ (-X) *ᵥ v = ⟪(-M) u, u⟫_ℝ := by
        have h1 := Matrix.inner_toEuclideanCLM (-X) u u
        rw [star_trivial, ← h1, real_inner_comm, map_neg, hXM]
      rw [hquad]
      simpa only [RCLike.re_to_real] using hM_upper.re_inner_nonneg_left u
  refine ⟨x, hx_ball, p, hp_cb, X, hmax, hgrad, hX_symm, hX_lower, hX_upper, ?_⟩
  simpa only [hXM] using hM_taylor

end JensenMain

end Viscosity

/-! ### Part 2: Positive Semidefinite Trace Monotonicity and Crandall–Ishii Matrix Resolvent -/

namespace Matrix

section TraceMonotonicity

variable {ι : Type*} [Fintype ι]

/-- Trace pairing on the left against a positive semidefinite matrix is monotone in the Loewner
order: if `A` is positive semidefinite and `B ≤ C`, then `(A * B).trace ≤ (A * C).trace`. -/
theorem PosSemidef.trace_mul_le_trace_mul_of_le {A B C : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hBC : B ≤ C) : (A * B).trace ≤ (A * C).trace := by
  have hsub : 0 ≤ (A * (C - B)).trace := hA.trace_mul_nonneg hBC
  rw [mul_sub, trace_sub] at hsub
  linarith

/-- Trace pairing on the right against a positive semidefinite matrix is monotone in the Loewner
order: if `C` is positive semidefinite and `A ≤ B`, then `(A * C).trace ≤ (B * C).trace`. -/
theorem PosSemidef.trace_mul_le_trace_mul_of_le_left {A B C : Matrix ι ι ℝ}
    (hC : C.PosSemidef) (hAB : A ≤ B) : (A * C).trace ≤ (B * C).trace := by
  rw [trace_mul_comm A C, trace_mul_comm B C]
  exact hC.trace_mul_le_trace_mul_of_le hAB

end TraceMonotonicity

section CrandallIshiiResolvent

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Crandall–Ishii sup-convolution resolvent `A * (1 - lam • A)⁻¹`. -/
noncomputable def crandallIshiiResolvent (A : Matrix ι ι ℝ) (lam : ℝ) : Matrix ι ι ℝ :=
  A * (1 - lam • A)⁻¹

/-- Definitional unfolding of `crandallIshiiResolvent`. -/
theorem crandallIshiiResolvent_def (A : Matrix ι ι ℝ) (lam : ℝ) :
    crandallIshiiResolvent A lam = A * (1 - lam • A)⁻¹ :=
  (rfl)

@[simp, grind =]
theorem crandallIshiiResolvent_zero (A : Matrix ι ι ℝ) :
    crandallIshiiResolvent A 0 = A := by
  simp [crandallIshiiResolvent]

@[simp, grind =]
theorem crandallIshiiResolvent_zero_left (lam : ℝ) :
    crandallIshiiResolvent (0 : Matrix ι ι ℝ) lam = 0 := by
  simp [crandallIshiiResolvent]

/-- When `1 - lam • A` is a unit, `A` commutes with `(1 - lam • A)⁻¹`, so
`crandallIshiiResolvent A lam = (1 - lam • A)⁻¹ * A`. -/
theorem crandallIshiiResolvent_eq_inv_mul {A : Matrix ι ι ℝ} {lam : ℝ}
    (hM : IsUnit (1 - lam • A)) :
    crandallIshiiResolvent A lam = (1 - lam • A)⁻¹ * A := by
  rw [crandallIshiiResolvent]
  have hcomm : (1 - lam • A) * A = A * (1 - lam • A) := by
    simp [mul_sub, sub_mul]
  have hmul_left : (1 - lam • A)⁻¹ * (1 - lam • A) = 1 :=
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hM)
  have hmul_right : (1 - lam • A) * (1 - lam • A)⁻¹ = 1 :=
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hM)
  calc A * (1 - lam • A)⁻¹
      = ((1 - lam • A)⁻¹ * (1 - lam • A)) * (A * (1 - lam • A)⁻¹) := by rw [hmul_left, one_mul]
    _ = (1 - lam • A)⁻¹ * ((1 - lam • A) * A) * (1 - lam • A)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (1 - lam • A)⁻¹ * (A * (1 - lam • A)) * (1 - lam • A)⁻¹ := by rw [hcomm]
    _ = (1 - lam • A)⁻¹ * A * ((1 - lam • A) * (1 - lam • A)⁻¹) := by simp only [Matrix.mul_assoc]
    _ = (1 - lam • A)⁻¹ * A := by rw [hmul_right, mul_one]

/-- The Crandall–Ishii resolvent of a symmetric matrix is symmetric whenever `1 - lam • A` is
invertible. -/
theorem isSymm_crandallIshiiResolvent {A : Matrix ι ι ℝ} (hA : A.IsSymm) {lam : ℝ}
    (hM : IsUnit (1 - lam • A)) :
    (crandallIshiiResolvent A lam).IsSymm := by
  have hMsym : (1 - lam • A)ᵀ = 1 - lam • A := by
    rw [transpose_sub, transpose_one, transpose_smul, hA.eq]
  have hinv_sym : ((1 - lam • A)⁻¹)ᵀ = (1 - lam • A)⁻¹ := by
    rw [transpose_nonsing_inv, hMsym]
  rw [IsSymm, crandallIshiiResolvent, transpose_mul, hinv_sym, hA.eq,
    ← crandallIshiiResolvent_eq_inv_mul hM, crandallIshiiResolvent]

/-- Every eigenvalue of a real symmetric matrix is bounded in absolute value by its Euclidean
operator norm. -/
theorem IsSymm.abs_eigenvalues_le_norm {A : Matrix ι ι ℝ} (hA : A.IsSymm) (i : ι) :
    |(isHermitian_iff_isSymm.mpr hA).eigenvalues i| ≤ ‖A‖ := by
  set hAh := isHermitian_iff_isSymm.mpr hA
  set v : EuclideanSpace ℝ ι := hAh.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hAh.eigenvectorBasis.orthonormal.1 i
  have hAv : toEuclideanCLM (𝕜 := ℝ) A v = (hAh.eigenvalues i) • v := by
    apply WithLp.ofLp_injective 2
    simpa only [ofLp_toEuclideanCLM, WithLp.ofLp_smul] using hAh.mulVec_eigenvectorBasis i
  calc |hAh.eigenvalues i| = ‖(hAh.eigenvalues i) • v‖ := by
        rw [norm_smul, Real.norm_eq_abs, hv_norm, mul_one]
    _ = ‖toEuclideanCLM (𝕜 := ℝ) A v‖ := by rw [hAv]
    _ ≤ ‖toEuclideanCLM (𝕜 := ℝ) A‖ * ‖v‖ := (toEuclideanCLM (𝕜 := ℝ) A).le_opNorm v
    _ = ‖A‖ := by rw [hv_norm, mul_one, l2_opNorm_toEuclideanCLM]

private lemma one_sub_smul_eq_conjStarAlgAut_diagonal {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (lam : ℝ) :
    1 - lam • A = Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ)
      (isHermitian_iff_isSymm.mpr hA).eigenvectorUnitary
      (diagonal (fun i ↦ 1 - lam * (isHermitian_iff_isSymm.mpr hA).eigenvalues i)) := by
  set hAh := isHermitian_iff_isSymm.mpr hA
  set U := hAh.eigenvectorUnitary
  set d := hAh.eigenvalues
  have hspec : A = Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) U (diagonal d) := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hAh.spectral_theorem
  have h1 : (1 : Matrix ι ι ℝ) = Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) U 1 := by simp
  conv_lhs => rw [h1, hspec]
  rw [← map_smul, ← map_sub]
  congr 1; ext i j; by_cases hij : i = j <;> simp [hij]

/-- For symmetric `A`, if `0 ≤ lam` and `lam * ‖A‖ < 1`, then `1 - lam • A` is positive
definite. -/
theorem posDef_one_sub_smul_of_mul_norm_lt_one {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    {lam : ℝ} (hlam : 0 ≤ lam) (hsmall : lam * ‖A‖ < 1) :
    (1 - lam • A).PosDef := by
  rw [one_sub_smul_eq_conjStarAlgAut_diagonal hA lam, Unitary.conjStarAlgAut_apply,
    Matrix.IsUnit.posDef_star_right_conjugate_iff
      (Unitary.isUnit_coe (U := (isHermitian_iff_isSymm.mpr hA).eigenvectorUnitary)),
    posDef_diagonal_iff]
  intro i
  have hdi := (le_abs_self _).trans (hA.abs_eigenvalues_le_norm i)
  have hmul := mul_le_mul_of_nonneg_left hdi hlam
  linarith

/-- For symmetric `A` and `κ > 0`, the canonical Crandall–Ishii parameter
`lam = κ / (1 + κ * ‖A‖)` satisfies `lam⁻¹ = κ⁻¹ + ‖A‖`. -/
theorem inv_crandallIshiiParam (A : Matrix ι ι ℝ) {κ : ℝ} (hκ : 0 < κ) :
    (κ / (1 + κ * ‖A‖))⁻¹ = κ⁻¹ + ‖A‖ := by
  have hpos : 0 < 1 + κ * ‖A‖ := by positivity
  field_simp

/-- For symmetric `A` and `κ > 0`, the matrix `1 - (κ / (1 + κ * ‖A‖)) • A` is positive
definite. -/
theorem posDef_one_sub_crandallIshiiParam {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    {κ : ℝ} (hκ : 0 < κ) :
    (1 - (κ / (1 + κ * ‖A‖)) • A).PosDef := by
  have hden : 0 < 1 + κ * ‖A‖ := by positivity
  refine posDef_one_sub_smul_of_mul_norm_lt_one hA (by positivity) ?_
  rw [div_mul_eq_mul_div, div_lt_one hden]
  linarith

/-- **Exact Crandall–Ishii quadratic sup-convolution identity** (coordinate form).
For a symmetric matrix `A`, `lam ≠ 0`, and invertible `M = 1 - lam • A`,
`(1 / 2) ⟨A_lam x, x⟩ - ((1 / 2) ⟨A y, y⟩ - (1 / (2 * lam)) ‖x - y‖²)
  = (1 / (2 * lam)) ⟨M (y - M⁻¹ x), y - M⁻¹ x⟩`. -/
theorem crandallIshii_quad_identity {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    {lam : ℝ} (hlam : lam ≠ 0) (hM : IsUnit (1 - lam • A)) (x y : ι → ℝ) :
    (1 / 2) * (x ⬝ᵥ crandallIshiiResolvent A lam *ᵥ x) -
        ((1 / 2) * (y ⬝ᵥ A *ᵥ y) - (1 / (2 * lam)) * ((x - y) ⬝ᵥ (x - y))) =
      (1 / (2 * lam)) *
        ((y - (1 - lam • A)⁻¹ *ᵥ x) ⬝ᵥ ((1 - lam • A) *ᵥ (y - (1 - lam • A)⁻¹ *ᵥ x))) := by
  set M : Matrix ι ι ℝ := 1 - lam • A
  set z : ι → ℝ := M⁻¹ *ᵥ x
  have hMz : M *ᵥ z = x := by
    simp only [z, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hM), one_mulVec]
  have hAz : A *ᵥ z = crandallIshiiResolvent A lam *ᵥ x := by
    simp only [z, M, crandallIshiiResolvent, mulVec_mulVec]
  have hz_sub : z - lam • (A *ᵥ z) = x := by
    simpa only [M, sub_mulVec, one_mulVec, smul_mulVec] using hMz
  have hz_eq : z = x + lam • (A *ᵥ z) := eq_add_of_sub_eq hz_sub
  have hsym_zy : z ⬝ᵥ (A *ᵥ y) = (A *ᵥ z) ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← vecMul_transpose, hA.eq]
  have hRHS_inner :
      (y - z) ⬝ᵥ (M *ᵥ (y - z)) =
        (x - y) ⬝ᵥ (x - y) - lam * (y ⬝ᵥ (A *ᵥ y)) +
          lam * (x ⬝ᵥ (crandallIshiiResolvent A lam *ᵥ x)) := by
    have hMsub : M *ᵥ (y - z) = (y - lam • (A *ᵥ y)) - x := by
      rw [mulVec_sub, hMz]
      simp only [M, sub_mulVec, one_mulVec, smul_mulVec]
    rw [hMsub]
    have hexp1 : (y - z) ⬝ᵥ ((y - lam • (A *ᵥ y)) - x) =
        y ⬝ᵥ y - lam * (y ⬝ᵥ (A *ᵥ y)) - y ⬝ᵥ x -
        (z ⬝ᵥ y - lam * (z ⬝ᵥ (A *ᵥ y))) + z ⬝ᵥ x := by
      simp only [sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      ring
    have hexp2 : z ⬝ᵥ y - lam * (z ⬝ᵥ (A *ᵥ y)) = x ⬝ᵥ y := by
      rw [hsym_zy, ← smul_eq_mul, ← smul_dotProduct, ← sub_dotProduct, hz_sub]
    have hexp3 : z ⬝ᵥ x = x ⬝ᵥ x + lam * (x ⬝ᵥ (crandallIshiiResolvent A lam *ᵥ x)) := by
      rw [hz_eq, add_dotProduct, smul_dotProduct, smul_eq_mul, hAz,
        dotProduct_comm (crandallIshiiResolvent A lam *ᵥ x) x]
    have hexp4 : (x - y) ⬝ᵥ (x - y) = x ⬝ᵥ x - 2 * (x ⬝ᵥ y) + y ⬝ᵥ y := by
      simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm y x]
      ring
    rw [hexp1, hexp2, hexp3, hexp4, dotProduct_comm y x]
    ring
  rw [hRHS_inner]
  field_simp
  ring

/-- **Exact Crandall–Ishii quadratic sup-convolution identity** on `EuclideanSpace ℝ ι`. -/
theorem crandallIshii_quad_identity_euclidean {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    {lam : ℝ} (hlam : lam ≠ 0) (hM : IsUnit (1 - lam • A))
    (x y : EuclideanSpace ℝ ι) :
    (1 / 2) * ⟪x, toEuclideanCLM (𝕜 := ℝ) (crandallIshiiResolvent A lam) x⟫_ℝ -
        ((1 / 2) * ⟪y, toEuclideanCLM (𝕜 := ℝ) A y⟫_ℝ - (1 / (2 * lam)) * ‖x - y‖ ^ 2) =
      (1 / (2 * lam)) *
        ⟪y - toEuclideanCLM (𝕜 := ℝ) (1 - lam • A)⁻¹ x,
          toEuclideanCLM (𝕜 := ℝ) (1 - lam • A)
            (y - toEuclideanCLM (𝕜 := ℝ) (1 - lam • A)⁻¹ x)⟫_ℝ := by
  have hnorm_xy : (x.ofLp - y.ofLp) ⬝ᵥ (x.ofLp - y.ofLp) = ‖x - y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      WithLp.ofLp_sub]
  have hid := crandallIshii_quad_identity hA hlam hM x.ofLp y.ofLp
  simp only [inner_toEuclideanCLM, WithLp.ofLp_sub, ofLp_toEuclideanCLM]
  rwa [hnorm_xy] at hid

/-- **Crandall–Ishii quadratic sup-convolution inequality** (coordinate form). -/
theorem crandallIshii_quad_le {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    {lam : ℝ} (hlam : 0 < lam) (hM : (1 - lam • A).PosDef) (x y : ι → ℝ) :
    (1 / 2) * (y ⬝ᵥ A *ᵥ y) - (1 / (2 * lam)) * ((x - y) ⬝ᵥ (x - y)) ≤
      (1 / 2) * (x ⬝ᵥ crandallIshiiResolvent A lam *ᵥ x) := by
  have hid := crandallIshii_quad_identity hA hlam.ne' hM.isUnit x y
  have hnonneg : 0 ≤ (y - (1 - lam • A)⁻¹ *ᵥ x) ⬝ᵥ
      ((1 - lam • A) *ᵥ (y - (1 - lam • A)⁻¹ *ᵥ x)) := by
    simpa only [star_trivial] using
      hM.posSemidef.dotProduct_mulVec_nonneg (y - (1 - lam • A)⁻¹ *ᵥ x)
  have hfac : 0 ≤ (1 / (2 * lam)) *
      ((y - (1 - lam • A)⁻¹ *ᵥ x) ⬝ᵥ ((1 - lam • A) *ᵥ (y - (1 - lam • A)⁻¹ *ᵥ x))) :=
    mul_nonneg (by positivity) hnonneg
  linarith

/-- **Crandall–Ishii quadratic sup-convolution inequality** on `EuclideanSpace ℝ ι`. -/
theorem crandallIshii_quad_le_euclidean {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    {lam : ℝ} (hlam : 0 < lam) (hM : (1 - lam • A).PosDef)
    (x y : EuclideanSpace ℝ ι) :
    (1 / 2) * ⟪y, toEuclideanCLM (𝕜 := ℝ) A y⟫_ℝ - (1 / (2 * lam)) * ‖x - y‖ ^ 2 ≤
      (1 / 2) * ⟪x, toEuclideanCLM (𝕜 := ℝ) (crandallIshiiResolvent A lam) x⟫_ℝ := by
  have hdot : (x.ofLp - y.ofLp) ⬝ᵥ (x.ofLp - y.ofLp) = ‖x - y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      WithLp.ofLp_sub]
  simpa only [inner_toEuclideanCLM, hdot] using
    crandallIshii_quad_le hA hlam hM x.ofLp y.ofLp

/-- **Crandall–Ishii Loewner resolvent bound** (general parameter `lam ≤ κ / (1 + κ * ‖A‖)`).
For any real symmetric matrix `A`, `κ > 0`, and `0 < lam ≤ κ / (1 + κ * ‖A‖)`,
`crandallIshiiResolvent A lam ≤ A + κ • A ^ 2` in the Loewner order. -/
theorem crandallIshii_resolvent_le_add_sq_of_le {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    {κ lam : ℝ} (hκ : 0 < κ) (hlam_pos : 0 < lam)
    (hlam_le : lam ≤ κ / (1 + κ * ‖A‖)) :
    crandallIshiiResolvent A lam ≤ A + κ • (A ^ 2) := by
  set hAh := isHermitian_iff_isSymm.mpr hA
  set U := hAh.eigenvectorUnitary
  set d := hAh.eigenvalues
  have hden : 0 < 1 + κ * ‖A‖ := by positivity
  have hsmall : lam * ‖A‖ < 1 := by
    calc lam * ‖A‖ ≤ (κ / (1 + κ * ‖A‖)) * ‖A‖ :=
          mul_le_mul_of_nonneg_right hlam_le (norm_nonneg A)
      _ = (κ * ‖A‖) / (1 + κ * ‖A‖) := by ring
      _ < 1 := by rw [div_lt_one hden]; linarith
  have hpos_eig : ∀ i, 0 < 1 - lam * d i := fun i ↦ by
    have hdi := (le_abs_self _).trans (hA.abs_eigenvalues_le_norm i)
    have hmul := mul_le_mul_of_nonneg_left hdi hlam_pos.le
    linarith
  have hA_spec : A = Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) U (diagonal d) := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hAh.spectral_theorem
  have hMinv_diag : (1 - lam • A)⁻¹ =
      Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) U (diagonal (fun i ↦ (1 - lam * d i)⁻¹)) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [one_sub_smul_eq_conjStarAlgAut_diagonal hA lam, ← map_mul, diagonal_mul_diagonal]
    have hone : diagonal (fun i ↦ (1 - lam * d i) * (1 - lam * d i)⁻¹) = 1 := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [(hpos_eig i).ne']
      · simp [diagonal_apply_ne _ hij, one_apply_ne hij]
    rw [hone, map_one]
  have hres_diag : crandallIshiiResolvent A lam =
      Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) U (diagonal (fun i ↦ d i / (1 - lam * d i))) := by
    rw [crandallIshiiResolvent, hMinv_diag, hA_spec, ← map_mul, diagonal_mul_diagonal]
    simp only [div_eq_mul_inv]
  have hrhs_diag : A + κ • (A ^ 2) =
      Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) U (diagonal (fun i ↦ d i + κ * d i ^ 2)) := by
    rw [hA_spec, sq, ← map_mul, diagonal_mul_diagonal, ← map_smul, ← map_add]
    congr 1; ext i j; by_cases hij : i = j <;> simp [hij, sq]
  rw [Matrix.le_iff, hrhs_diag, hres_diag, ← map_sub, Unitary.conjStarAlgAut_apply,
    Matrix.IsUnit.posSemidef_star_right_conjugate_iff (Unitary.isUnit_coe (U := U))]
  have hsub_diag : diagonal (fun i ↦ d i + κ * d i ^ 2) - diagonal (fun i ↦ d i / (1 - lam * d i)) =
      diagonal (fun i ↦ d i + κ * d i ^ 2 - d i / (1 - lam * d i)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hsub_diag, posSemidef_diagonal_iff]
  intro i
  have h1 : 0 < 1 - lam * d i := hpos_eig i
  have hdi : d i ≤ ‖A‖ := (le_abs_self _).trans (hA.abs_eigenvalues_le_norm i)
  have hparam : lam * (1 + κ * ‖A‖) ≤ κ := (le_div_iff₀ hden).mp hlam_le
  have hfac : 0 ≤ κ - lam - κ * lam * d i := by
    have : κ * lam * d i ≤ κ * lam * ‖A‖ := mul_le_mul_of_nonneg_left hdi (by positivity)
    linarith
  have hident : d i + κ * d i ^ 2 - d i / (1 - lam * d i) =
      d i ^ 2 * (κ - lam - κ * lam * d i) / (1 - lam * d i) := by
    rw [eq_div_iff h1.ne']
    linear_combination -(div_mul_cancel₀ (d i) h1.ne')
  rw [hident]
  exact div_nonneg (mul_nonneg (sq_nonneg _) hfac) h1.le

/-- **Crandall–Ishii Loewner resolvent bound** at the canonical parameter
`lam = κ / (1 + κ * ‖A‖)` (where `lam⁻¹ = κ⁻¹ + ‖A‖`). -/
theorem crandallIshii_resolvent_le_add_sq {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    {κ : ℝ} (hκ : 0 < κ) :
    crandallIshiiResolvent A (κ / (1 + κ * ‖A‖)) ≤ A + κ • (A ^ 2) :=
  crandallIshii_resolvent_le_add_sq_of_le hA hκ (by positivity) le_rfl

end CrandallIshiiResolvent

end Matrix

/-! ### Part 3: Nontrivial Non-Vacuity Witnesses -/

section Witnesses

/-- Nontrivial non-vacuity witness for Jensen's contact set on `EuclideanSpace ℝ (Fin 2)`:
for `w(x) = -‖x‖ ^ 2`, `0` lies in `jensenContactSet w 0 1 1`, while `EuclideanSpace.single 0 2`
does not, and the contact set has strictly positive volume. -/
theorem Viscosity.jensenContactSet_witness :
    let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -(‖x‖ ^ 2)
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ Viscosity.jensenContactSet w 0 1 1 ∧
      EuclideanSpace.single (0 : Fin 2) (2 : ℝ) ∉ Viscosity.jensenContactSet w 0 1 1 ∧
      0 < MeasureTheory.volume (Viscosity.jensenContactSet w 0 1 1) := by
  intro w
  have hconv : ConvexOn ℝ (ball (0 : EuclideanSpace ℝ (Fin 2)) 2)
      (fun x ↦ w x + (2 / 2 : ℝ) * ‖x‖ ^ 2) := by
    have hconst : (fun x : EuclideanSpace ℝ (Fin 2) ↦ w x + (2 / 2 : ℝ) * ‖x‖ ^ 2) = fun _ ↦ 0 := by
      ext x; simp [w]
    rw [hconst]
    exact convexOn_const 0 (convex_ball 0 2)
  have hstrict : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, x ≠ 0 → w x < w 0 := by
    intro x _ hx
    simp only [w, norm_zero, sq, mul_zero, neg_zero, neg_lt_zero]
    exact mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hx)
  refine ⟨?_, ?_, Viscosity.jensen_measure_pos volume zero_lt_one one_lt_two
    (by norm_num) zero_lt_one hconv hstrict⟩
  · rw [Viscosity.mem_jensenContactSet_iff]
    refine ⟨mem_ball_self zero_lt_one, 0, mem_closedBall_self zero_le_one, fun y _ ↦ ?_⟩
    simp only [w, inner_zero_left, sub_zero, norm_zero, sq, mul_zero, neg_zero]
    nlinarith [norm_nonneg y]
  · intro hmem
    have hlt := mem_ball_zero_iff.mp hmem.1
    have hnorm : ‖EuclideanSpace.single (0 : Fin 2) (2 : ℝ)‖ = 2 := by
      simp [EuclideanSpace.single, PiLp.norm_single]
    linarith

/-- Nontrivial non-vacuity witness for the Crandall–Ishii resolvent bound on
`Matrix (Fin 2) (Fin 2) ℝ`: for `A = diag(1, -1)` and `κ = 1`, `A` is symmetric with `‖A‖ = 1`,
`1 - (1 / 2) • A` is positive definite, and `crandallIshiiResolvent A (1 / 2) ≤ A + 1 • A ^ 2`. -/
theorem Matrix.crandallIshiiResolvent_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
    A.IsSymm ∧
      (1 - (1 / 2 : ℝ) • A).PosDef ∧
      Matrix.crandallIshiiResolvent A (1 / 2) ≤ A + (1 : ℝ) • (A ^ 2) := by
  intro A
  have hsymm : A.IsSymm := Matrix.isSymm_diagonal _
  have hnorm : ‖A‖ = 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
      fin_cases i <;> norm_num
    · simpa using norm_le_pi_norm (![1, -1] : Fin 2 → ℝ) 0
  have hparam : (1 : ℝ) / (1 + 1 * ‖A‖) = 1 / 2 := by rw [hnorm]; norm_num
  refine ⟨hsymm, ?_, ?_⟩
  · rw [← hparam]
    exact Matrix.posDef_one_sub_crandallIshiiParam hsymm zero_lt_one
  · rw [← hparam]
    exact Matrix.crandallIshii_resolvent_le_add_sq hsymm zero_lt_one

end Witnesses
