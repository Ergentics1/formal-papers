module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Scatter M-Estimation Loss Functions, Weight Bounds, and Parametric Limits

This module develops the real-analytic theory of scalar loss functions, weight functions, and
$\psi$-functions governing scatter and covariance M-estimators, proved under standard Lean axioms:

1. **General scatter loss class**:
   - `ProbabilityTheory.IsScatterLoss`: continuity and monotonicity on $[0, \infty)$ together with
     convexity of $x \mapsto \rho(\mathrm{e}^x)$ on $\mathbb{R}$.
2. **Classical parametric loss families and uniform weight bounds**:
   - Gaussian (`gaussScatterLoss`, `gaussScatterWeight`, `gaussScatterPsi`),
   - Huber (`huberScatterLoss`, `huberScatterWeight`, `huberScatterPsi`),
   - Complex circularly-symmetric multivariate-$t$ (`mvtScatterLoss`, `mvtScatterWeight`,
     `mvtScatterPsi`), parameterized by complex dimension $N$ (real dimension $2N$),
   - Tyler (`tylerScatterLoss`, `tylerScatterWeight`, `tylerScatterPsi`),
   together with derivatives, log-exponential convexity, weight antitonicity, and uniform bounds
   on $[0, \infty)$ (`gaussScatterWeight_bdd`, `huberScatterWeight_bdd`, `mvtScatterWeight_bdd`).
3. **Limiting regimes and loss-class separation**:
   - Convergence of complex multivariate-$t$ loss and weights to Tyler's loss (up to $N \log 2$)
     and weights as $\nu \to 0^+$, rescaled Huber-to-Tyler weight identity for $0 < c < \sqrt{t}$,
     vanishing of Huber loss as $c \to 0^+$, intrinsic failure of `IsScatterLoss` for any
     real-valued extension of Tyler's loss to $t = 0$
     (`not_isScatterLoss_of_eqOn_tylerScatterLoss`, `not_isScatterLoss_tylerScatterLoss`),
     and a concrete separation witness (`scatterLoss_family_witness`).

## Main declarations

* `ProbabilityTheory.IsScatterLoss`, `ProbabilityTheory.isScatterLoss_def`,
  `ProbabilityTheory.isScatterLoss_iff`.
* `ProbabilityTheory.gaussScatterLoss`, `ProbabilityTheory.gaussScatterWeight`,
  `ProbabilityTheory.gaussScatterPsi`, `ProbabilityTheory.isScatterLoss_gaussScatterLoss`,
  `ProbabilityTheory.gaussScatterWeight_bdd`.
* `ProbabilityTheory.huberScatterLoss`, `ProbabilityTheory.huberScatterWeight`,
  `ProbabilityTheory.huberScatterPsi`, `ProbabilityTheory.hasDerivAt_huberScatterLoss`,
  `ProbabilityTheory.isScatterLoss_huberScatterLoss`,
  `ProbabilityTheory.antitoneOn_huberScatterWeight`, `ProbabilityTheory.huberScatterWeight_bdd`.
* `ProbabilityTheory.mvtScatterLoss`, `ProbabilityTheory.mvtScatterWeight`,
  `ProbabilityTheory.mvtScatterPsi`, `ProbabilityTheory.hasDerivAt_mvtScatterLoss`,
  `ProbabilityTheory.isScatterLoss_mvtScatterLoss`,
  `ProbabilityTheory.hasDerivAt_mvtScatterWeight`,
  `ProbabilityTheory.antitoneOn_mvtScatterWeight`, `ProbabilityTheory.mvtScatterWeight_bdd`.
* `ProbabilityTheory.tylerScatterLoss`, `ProbabilityTheory.tylerScatterWeight`,
  `ProbabilityTheory.tylerScatterPsi`, `ProbabilityTheory.hasDerivAt_tylerScatterLoss`,
  `ProbabilityTheory.not_isScatterLoss_of_eqOn_tylerScatterLoss`,
  `ProbabilityTheory.not_isScatterLoss_tylerScatterLoss`.
* `ProbabilityTheory.tendsto_mvtScatterLoss_nhdsGT_zero`,
  `ProbabilityTheory.tendsto_mvtScatterWeight_nhdsGT_zero`,
  `ProbabilityTheory.mul_huberScatterWeight_eq_tylerScatterWeight`,
  `ProbabilityTheory.tendsto_huberScatterLoss_nhdsGT_zero`,
  `ProbabilityTheory.scatterLoss_family_witness`.
-/

public section

noncomputable section

open Filter Topology

namespace ProbabilityTheory

/-! ### 1. General Scatter Loss Predicate -/

/-- A real function `ρ : ℝ → ℝ` is a scatter M-estimation loss function if it is continuous and
monotone nondecreasing on `[0, ∞)` and `x ↦ ρ (Real.exp x)` is convex on `ℝ`. -/
def IsScatterLoss (ρ : ℝ → ℝ) : Prop :=
  ContinuousOn ρ (Set.Ici 0) ∧ MonotoneOn ρ (Set.Ici 0) ∧
    ConvexOn ℝ Set.univ (fun x ↦ ρ (Real.exp x))

/-- Definitional unfolding of `ProbabilityTheory.IsScatterLoss`. -/
theorem isScatterLoss_def (ρ : ℝ → ℝ) :
    IsScatterLoss ρ ↔ ContinuousOn ρ (Set.Ici 0) ∧ MonotoneOn ρ (Set.Ici 0) ∧
      ConvexOn ℝ Set.univ (fun x ↦ ρ (Real.exp x)) := Iff.rfl

/-- Characterization of `ProbabilityTheory.IsScatterLoss`. -/
theorem isScatterLoss_iff (ρ : ℝ → ℝ) :
    IsScatterLoss ρ ↔ ContinuousOn ρ (Set.Ici 0) ∧ MonotoneOn ρ (Set.Ici 0) ∧
      ConvexOn ℝ Set.univ (fun x ↦ ρ (Real.exp x)) := Iff.rfl

/-! ### 2. Gauss Loss Family -/

/-- The Gaussian scatter loss function `ρ_Gauss(t) = t`. -/
def gaussScatterLoss (t : ℝ) : ℝ := t

/-- Definitional equation for `ProbabilityTheory.gaussScatterLoss`. -/
theorem gaussScatterLoss_def : gaussScatterLoss = fun t ↦ t := by rfl

/-- Evaluation of `ProbabilityTheory.gaussScatterLoss`. -/
@[simp, grind =] theorem gaussScatterLoss_apply (t : ℝ) : gaussScatterLoss t = t := by rfl

/-- The Gaussian scatter weight function `u_Gauss(t) = 1`. -/
def gaussScatterWeight (_t : ℝ) : ℝ := 1

/-- Definitional equation for `ProbabilityTheory.gaussScatterWeight`. -/
theorem gaussScatterWeight_def : gaussScatterWeight = fun _ ↦ 1 := by rfl

/-- Evaluation of `ProbabilityTheory.gaussScatterWeight`. -/
@[simp, grind =] theorem gaussScatterWeight_apply (t : ℝ) : gaussScatterWeight t = 1 := by rfl

/-- The Gaussian `ψ`-function `ψ_Gauss(t) = t * u_Gauss(t) = t`. -/
def gaussScatterPsi (t : ℝ) : ℝ := t

/-- Definitional equation for `ProbabilityTheory.gaussScatterPsi`. -/
theorem gaussScatterPsi_def : gaussScatterPsi = fun t ↦ t := by rfl

/-- Evaluation of `ProbabilityTheory.gaussScatterPsi`. -/
@[simp, grind =] theorem gaussScatterPsi_apply (t : ℝ) : gaussScatterPsi t = t := by rfl

/-- The derivative of `gaussScatterLoss` everywhere on `ℝ` is `gaussScatterWeight`. -/
theorem hasDerivAt_gaussScatterLoss (t : ℝ) :
    HasDerivAt gaussScatterLoss (gaussScatterWeight t) t := by
  simpa only [gaussScatterLoss_def, gaussScatterWeight_apply] using hasDerivAt_id' t

/-- Multiplicative relation `t * u_Gauss(t) = ψ_Gauss(t)`. -/
theorem mul_gaussScatterWeight (t : ℝ) : t * gaussScatterWeight t = gaussScatterPsi t := by
  simp [gaussScatterWeight_apply, gaussScatterPsi_apply]

/-- The Gaussian loss `gaussScatterLoss` is a valid scatter loss function. -/
theorem isScatterLoss_gaussScatterLoss : IsScatterLoss gaussScatterLoss := by
  refine ⟨continuousOn_id, monotoneOn_id, ?_⟩
  simpa only [gaussScatterLoss_apply] using convexOn_exp

/-- On `[0, ∞)`, the Gaussian scatter weight satisfies `|gaussScatterWeight t| ≤ 1`. -/
theorem gaussScatterWeight_bdd : ∀ t : ℝ, 0 ≤ t → |gaussScatterWeight t| ≤ 1 := by
  intro t _
  simp

/-! ### 3. Huber Loss Family -/

/-- The Huber scatter loss function with threshold `c`:
`t` for `t ≤ c ^ 2` and `c ^ 2 * (Real.log (t / c ^ 2) + 1)` for `t > c ^ 2`. -/
def huberScatterLoss (c t : ℝ) : ℝ :=
  if t ≤ c ^ 2 then t else c ^ 2 * (Real.log (t / c ^ 2) + 1)

/-- Definitional equation for `ProbabilityTheory.huberScatterLoss`. -/
theorem huberScatterLoss_def (c t : ℝ) :
    huberScatterLoss c t =
      if t ≤ c ^ 2 then t else c ^ 2 * (Real.log (t / c ^ 2) + 1) := by rfl

/-- Evaluation of `huberScatterLoss` on the quadratic region `t ≤ c ^ 2`. -/
@[simp] theorem huberScatterLoss_of_le {c t : ℝ} (h : t ≤ c ^ 2) :
    huberScatterLoss c t = t := by simp [huberScatterLoss_def, h]

/-- Evaluation of `huberScatterLoss` on the logarithmic tail `c ^ 2 < t`. -/
@[simp] theorem huberScatterLoss_of_gt {c t : ℝ} (h : c ^ 2 < t) :
    huberScatterLoss c t = c ^ 2 * (Real.log (t / c ^ 2) + 1) := by
  simp [huberScatterLoss_def, h.not_ge]

/-- The Huber scatter weight function: `1` for `t ≤ c ^ 2` and `c ^ 2 / t` for `t > c ^ 2`. -/
def huberScatterWeight (c t : ℝ) : ℝ := if t ≤ c ^ 2 then 1 else c ^ 2 / t

/-- Definitional equation for `ProbabilityTheory.huberScatterWeight`. -/
theorem huberScatterWeight_def (c t : ℝ) :
    huberScatterWeight c t = if t ≤ c ^ 2 then 1 else c ^ 2 / t := by rfl

/-- Evaluation of `huberScatterWeight` on `t ≤ c ^ 2`. -/
@[simp] theorem huberScatterWeight_of_le {c t : ℝ} (h : t ≤ c ^ 2) :
    huberScatterWeight c t = 1 := by simp [huberScatterWeight_def, h]

/-- Evaluation of `huberScatterWeight` on `c ^ 2 < t`. -/
@[simp] theorem huberScatterWeight_of_gt {c t : ℝ} (h : c ^ 2 < t) :
    huberScatterWeight c t = c ^ 2 / t := by simp [huberScatterWeight_def, h.not_ge]

/-- The Huber `ψ`-function `ψ_Huber(t; c) = if t ≤ c ^ 2 then t else c ^ 2`. -/
def huberScatterPsi (c t : ℝ) : ℝ :=
  if t ≤ c ^ 2 then t else c ^ 2

/-- Definitional equation for `ProbabilityTheory.huberScatterPsi`. -/
theorem huberScatterPsi_def (c t : ℝ) :
    huberScatterPsi c t = if t ≤ c ^ 2 then t else c ^ 2 := by rfl

/-- `huberScatterPsi c t` equals `min t (c ^ 2)` everywhere. -/
@[simp, grind =]
theorem huberScatterPsi_eq_min (c t : ℝ) : huberScatterPsi c t = min t (c ^ 2) := by
  rw [huberScatterPsi_def, min_def]

/-- Multiplicative relation `t * u_Huber(t; c) = ψ_Huber(t; c)` for all `c, t : ℝ`. -/
theorem mul_huberScatterWeight (c t : ℝ) :
    t * huberScatterWeight c t = huberScatterPsi c t := by
  by_cases h : t ≤ c ^ 2
  · simp [h]
  · have ht0 : t ≠ 0 := ((sq_nonneg c).trans_lt (lt_of_not_ge h)).ne'
    rw [huberScatterWeight_of_gt (lt_of_not_ge h), huberScatterPsi_def]
    simp [h, mul_div_cancel₀ _ ht0]

private lemma hasDerivAt_huberTail {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ c ^ 2 * (Real.log (s / c ^ 2) + 1)) (c ^ 2 / t) t := by
  have hc2 : c ^ 2 ≠ 0 := (pow_pos hc 2).ne'
  have hdiv : HasDerivAt (fun s : ℝ ↦ s / c ^ 2) ((c ^ 2)⁻¹) t := by
    simpa only [div_eq_mul_inv, one_mul] using (hasDerivAt_id' t).div_const (c ^ 2)
  have hlog := hdiv.log (div_pos ht (pow_pos hc 2)).ne'
  refine ((hlog.add_const 1).const_mul (c ^ 2)).congr_deriv ?_
  have htc : t / c ^ 2 ≠ 0 := (div_pos ht (pow_pos hc 2)).ne'
  field_simp [hc2, htc]

/-- For `0 < c`, `huberScatterLoss c` has derivative `huberScatterWeight c t` at every `t > 0`,
including at the threshold `t = c ^ 2` where both one-sided derivatives equal `1`. -/
theorem hasDerivAt_huberScatterLoss {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    HasDerivAt (huberScatterLoss c) (huberScatterWeight c t) t := by
  rcases lt_trichotomy t (c ^ 2) with hlt | rfl | hgt
  · rw [huberScatterWeight_of_le hlt.le]
    refine (hasDerivAt_id' t).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with s hs
    exact huberScatterLoss_of_le (le_of_lt hs)
  · have hc2pos : 0 < c ^ 2 := pow_pos hc 2
    rw [huberScatterWeight_of_le le_rfl]
    have hleft : HasDerivWithinAt (huberScatterLoss c) 1 (Set.Iic (c ^ 2)) (c ^ 2) := by
      refine (hasDerivAt_id' (c ^ 2)).hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with s hs; exact huberScatterLoss_of_le hs
      · exact huberScatterLoss_of_le le_rfl
    have hright : HasDerivWithinAt (huberScatterLoss c) 1 (Set.Ici (c ^ 2)) (c ^ 2) := by
      have htail := (hasDerivAt_huberTail hc hc2pos).hasDerivWithinAt (s := Set.Ici (c ^ 2))
      rw [div_self hc2pos.ne'] at htail
      refine htail.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with s hs
        rcases eq_or_lt_of_le hs with rfl | hgt
        · rw [huberScatterLoss_of_le le_rfl, div_self hc2pos.ne', Real.log_one, zero_add, mul_one]
        · exact huberScatterLoss_of_gt hgt
      · rw [huberScatterLoss_of_le le_rfl, div_self hc2pos.ne', Real.log_one, zero_add, mul_one]
    have huniv : Set.Iic (c ^ 2) ∪ Set.Ici (c ^ 2) = Set.univ := Set.Iic_union_Ici
    exact hasDerivWithinAt_univ.mp (huniv ▸ hleft.union hright)
  · rw [huberScatterWeight_of_gt hgt]
    refine (hasDerivAt_huberTail hc ht).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with s hs
    exact huberScatterLoss_of_gt hs

/-- For `0 < c`, `huberScatterLoss c` is continuous on `[0, ∞)` (in fact on all of `ℝ`). -/
theorem continuousOn_huberScatterLoss {c : ℝ} (hc : 0 < c) :
    ContinuousOn (huberScatterLoss c) (Set.Ici 0) := by
  intro t _
  refine ContinuousAt.continuousWithinAt ?_
  rcases lt_or_ge 0 t with ht | ht
  · exact (hasDerivAt_huberScatterLoss hc ht).continuousAt
  · refine continuousAt_id.congr ?_
    filter_upwards [Iio_mem_nhds (ht.trans_lt (pow_pos hc 2))] with s hs
    exact (huberScatterLoss_of_le (le_of_lt hs)).symm

private lemma huberScatterWeight_nonneg {c t : ℝ} (ht : 0 < t) :
    0 ≤ huberScatterWeight c t := by
  by_cases h : t ≤ c ^ 2
  · rw [huberScatterWeight_of_le h]; exact zero_le_one
  · rw [huberScatterWeight_of_gt (lt_of_not_ge h)]
    exact div_nonneg (sq_nonneg c) ht.le

/-- For `0 < c`, `huberScatterLoss c` is monotone nondecreasing on `[0, ∞)`. -/
theorem monotoneOn_huberScatterLoss {c : ℝ} (hc : 0 < c) :
    MonotoneOn (huberScatterLoss c) (Set.Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (continuousOn_huberScatterLoss hc) ?_ ?_
  · rw [interior_Ici]
    exact fun t ht ↦ (hasDerivAt_huberScatterLoss hc ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro t ht
    rw [(hasDerivAt_huberScatterLoss hc ht).deriv]
    exact huberScatterWeight_nonneg ht

/-- For `0 < c`, `x ↦ huberScatterLoss c (Real.exp x)` is convex on `ℝ`. -/
theorem convexOn_huberScatterLoss_exp {c : ℝ} (hc : 0 < c) :
    ConvexOn ℝ Set.univ (fun x ↦ huberScatterLoss c (Real.exp x)) := by
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun x ↦ huberScatterLoss c (Real.exp x)) (min (Real.exp x) (c ^ 2)) x := by
    intro x
    have hcomp := (hasDerivAt_huberScatterLoss hc (Real.exp_pos x)).comp x (Real.hasDerivAt_exp x)
    refine hcomp.congr_deriv ?_
    rw [mul_comm, mul_huberScatterWeight, huberScatterPsi_eq_min]
  refine Monotone.convexOn_univ_of_deriv (fun x ↦ (hderiv x).differentiableAt) ?_
  intro x y hxy
  rw [(hderiv x).deriv, (hderiv y).deriv]
  exact min_le_min (Real.exp_le_exp.mpr hxy) le_rfl

/-- For `0 < c`, `huberScatterLoss c` satisfies `IsScatterLoss`. -/
theorem isScatterLoss_huberScatterLoss {c : ℝ} (hc : 0 < c) :
    IsScatterLoss (huberScatterLoss c) :=
  ⟨continuousOn_huberScatterLoss hc, monotoneOn_huberScatterLoss hc,
    convexOn_huberScatterLoss_exp hc⟩

/-- The Huber weight function `huberScatterWeight c` is antitone on `(0, ∞)`. -/
theorem antitoneOn_huberScatterWeight (c : ℝ) :
    AntitoneOn (huberScatterWeight c) (Set.Ioi 0) := by
  intro x hx y hy hxy
  by_cases hyc : y ≤ c ^ 2
  · rw [huberScatterWeight_of_le (hxy.trans hyc), huberScatterWeight_of_le hyc]
  · have hygt : c ^ 2 < y := lt_of_not_ge hyc
    rw [huberScatterWeight_of_gt hygt]
    by_cases hxc : x ≤ c ^ 2
    · rw [huberScatterWeight_of_le hxc]; exact (div_le_one hy).mpr hygt.le
    · rw [huberScatterWeight_of_gt (lt_of_not_ge hxc)]
      exact div_le_div_of_nonneg_left (sq_nonneg c) hx hxy

/-- On the quadratic core `t < c ^ 2`, `huberScatterWeight c` has derivative `0`. -/
theorem hasDerivAt_huberScatterWeight_of_lt (c : ℝ) {t : ℝ} (ht : t < c ^ 2) :
    HasDerivAt (huberScatterWeight c) 0 t := by
  refine (hasDerivAt_const t 1).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds ht] with s hs
  exact huberScatterWeight_of_le (le_of_lt hs)

/-- On the logarithmic tail `c ^ 2 < t`, `huberScatterWeight c` has derivative
`-(c ^ 2) / t ^ 2`. -/
theorem hasDerivAt_huberScatterWeight_of_gt (c : ℝ) {t : ℝ} (ht : c ^ 2 < t) :
    HasDerivAt (huberScatterWeight c) (-(c ^ 2) / t ^ 2) t := by
  have ht_pos : 0 < t := (sq_nonneg c).trans_lt ht
  have hinv : HasDerivAt (fun s : ℝ ↦ c ^ 2 / s) (-(c ^ 2) / t ^ 2) t := by
    have h := (hasDerivAt_inv ht_pos.ne').const_mul (c ^ 2)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · rw [div_eq_mul_inv]
    · ring
  refine hinv.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact huberScatterWeight_of_gt hs

/-- For `0 < c`, the Huber scatter weight satisfies `|huberScatterWeight c t| ≤ 1` on `[0, ∞)`. -/
theorem huberScatterWeight_bdd {c : ℝ} (hc : 0 < c) :
    ∀ t : ℝ, 0 ≤ t → |huberScatterWeight c t| ≤ 1 := by
  intro t _
  by_cases h : t ≤ c ^ 2
  · rw [huberScatterWeight_of_le h, abs_one]
  · have hgt : c ^ 2 < t := lt_of_not_ge h
    have hc2 : 0 < c ^ 2 := pow_pos hc 2
    have ht_pos : 0 < t := hc2.trans hgt
    rw [huberScatterWeight_of_gt hgt, abs_of_pos (div_pos hc2 ht_pos), div_le_one ht_pos]
    exact hgt.le

/-! ### 4. Multivariate-$t$ (MVT) Loss Family -/

/-- The multivariate-$t$ (MVT) scatter loss with dimension `N` and degrees of freedom `ν`:
`((ν + 2 * N) / 2) * Real.log (ν + 2 * t)`. -/
def mvtScatterLoss (N : ℕ) (ν t : ℝ) : ℝ := ((ν + 2 * N) / 2) * Real.log (ν + 2 * t)

/-- Definitional equation for `ProbabilityTheory.mvtScatterLoss`. -/
theorem mvtScatterLoss_def (N : ℕ) (ν t : ℝ) :
    mvtScatterLoss N ν t = ((ν + 2 * N) / 2) * Real.log (ν + 2 * t) := by rfl

/-- Evaluation of `ProbabilityTheory.mvtScatterLoss`. -/
@[simp, grind =] theorem mvtScatterLoss_apply (N : ℕ) (ν t : ℝ) :
    mvtScatterLoss N ν t = ((ν + 2 * N) / 2) * Real.log (ν + 2 * t) := by rfl

/-- The MVT scatter weight function `u_MVT(t; ν) = (ν + 2 * N) / (ν + 2 * t)`. -/
def mvtScatterWeight (N : ℕ) (ν t : ℝ) : ℝ := (ν + 2 * N) / (ν + 2 * t)

/-- Definitional equation for `ProbabilityTheory.mvtScatterWeight`. -/
theorem mvtScatterWeight_def (N : ℕ) (ν t : ℝ) :
    mvtScatterWeight N ν t = (ν + 2 * N) / (ν + 2 * t) := by rfl

/-- Evaluation of `ProbabilityTheory.mvtScatterWeight`. -/
@[simp, grind =] theorem mvtScatterWeight_apply (N : ℕ) (ν t : ℝ) :
    mvtScatterWeight N ν t = (ν + 2 * N) / (ν + 2 * t) := by rfl

/-- The MVT `ψ`-function `ψ_MVT(t; ν) = t * ((ν + 2 * N) / (ν + 2 * t))`. -/
def mvtScatterPsi (N : ℕ) (ν t : ℝ) : ℝ := t * ((ν + 2 * N) / (ν + 2 * t))

/-- Definitional equation for `ProbabilityTheory.mvtScatterPsi`. -/
theorem mvtScatterPsi_def (N : ℕ) (ν t : ℝ) :
    mvtScatterPsi N ν t = t * ((ν + 2 * N) / (ν + 2 * t)) := by rfl

/-- Evaluation of `ProbabilityTheory.mvtScatterPsi`. -/
@[simp, grind =] theorem mvtScatterPsi_apply (N : ℕ) (ν t : ℝ) :
    mvtScatterPsi N ν t = t * ((ν + 2 * N) / (ν + 2 * t)) := by rfl

/-- Multiplicative relation `t * u_MVT(t; ν) = ψ_MVT(t; ν)`. -/
theorem mul_mvtScatterWeight (N : ℕ) (ν t : ℝ) :
    t * mvtScatterWeight N ν t = mvtScatterPsi N ν t := by rfl

/-- Alternate expression `ψ_MVT(t; ν) = (ν + 2 * N) / (2 + ν / t)` for `0 < t`. -/
theorem mvtScatterPsi_eq_div (N : ℕ) (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    mvtScatterPsi N ν t = (ν + 2 * N) / (2 + ν / t) := by
  rw [mvtScatterPsi_apply]
  by_cases hden : ν + 2 * t = 0
  · have h2 : 2 + ν / t = 0 := by field_simp [ht.ne']; linarith
    rw [hden, h2, div_zero, mul_zero]
  · field_simp [ht.ne', hden]; ring

/-- For `0 < ν` and `0 ≤ t`, `mvtScatterLoss N ν` has derivative `mvtScatterWeight N ν t`. -/
theorem hasDerivAt_mvtScatterLoss (N : ℕ) {ν t : ℝ} (hν : 0 < ν) (ht : 0 ≤ t) :
    HasDerivAt (mvtScatterLoss N ν) (mvtScatterWeight N ν t) t := by
  have hpos : 0 < ν + 2 * t := by positivity
  have hlin : HasDerivAt (fun s : ℝ ↦ ν + 2 * s) 2 t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul 2).const_add ν
  have hlog := (hlin.log hpos.ne').const_mul ((ν + 2 * N) / 2)
  refine (hlog.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
    rw [mvtScatterLoss_apply])).congr_deriv ?_
  rw [mvtScatterWeight_apply]; field_simp [hpos.ne']

/-- For `0 < ν`, `mvtScatterLoss N ν` satisfies `IsScatterLoss`. -/
theorem isScatterLoss_mvtScatterLoss (N : ℕ) {ν : ℝ} (hν : 0 < ν) :
    IsScatterLoss (mvtScatterLoss N ν) := by
  refine ⟨?_, ?_, ?_⟩
  · exact fun t ht ↦ (hasDerivAt_mvtScatterLoss N hν ht).continuousAt.continuousWithinAt
  · intro x hx y _ hxy
    have hx_pos : 0 < ν + 2 * x := by have hx0 : 0 ≤ x := hx; positivity
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hx_pos (by linarith)) (by positivity)
  · have hderiv : ∀ x : ℝ,
        HasDerivAt (fun x ↦ mvtScatterLoss N ν (Real.exp x))
          ((ν + 2 * N) / (2 + ν / Real.exp x)) x := by
      intro x
      have hcomp := (hasDerivAt_mvtScatterLoss N hν (Real.exp_pos x).le).comp x
        (Real.hasDerivAt_exp x)
      refine hcomp.congr_deriv ?_
      rw [mul_comm, mul_mvtScatterWeight, mvtScatterPsi_eq_div N ν (Real.exp_pos x)]
    refine Monotone.convexOn_univ_of_deriv (fun x ↦ (hderiv x).differentiableAt) ?_
    intro x y hxy
    rw [(hderiv x).deriv, (hderiv y).deriv]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact add_le_add_right
      (div_le_div_of_nonneg_left hν.le (Real.exp_pos x) (Real.exp_le_exp.mpr hxy)) 2

/-- For `0 < ν` and `0 ≤ t`, `mvtScatterWeight N ν` has derivative
`-2 * (ν + 2 * N) / (ν + 2 * t) ^ 2` at `t`. -/
theorem hasDerivAt_mvtScatterWeight (N : ℕ) {ν t : ℝ} (hν : 0 < ν) (ht : 0 ≤ t) :
    HasDerivAt (mvtScatterWeight N ν) (-2 * (ν + 2 * N) / (ν + 2 * t) ^ 2) t := by
  have hpos : 0 < ν + 2 * t := by positivity
  have hlin : HasDerivAt (fun s : ℝ ↦ ν + 2 * s) 2 t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul 2).const_add ν
  have hinv := (hlin.inv hpos.ne').const_mul (ν + 2 * N)
  refine (hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · dsimp only [Pi.inv_apply]; rw [mvtScatterWeight_apply, div_eq_mul_inv]
  · ring

/-- The derivative `-2 * (ν + 2 * N) / (ν + 2 * t) ^ 2` of the MVT weight is nonpositive. -/
theorem mvtScatterWeight_deriv_nonpos (N : ℕ) {ν t : ℝ} (hν : 0 < ν) :
    -2 * (ν + 2 * N) / (ν + 2 * t) ^ 2 ≤ 0 := by
  have hnum : -2 * (ν + 2 * N) ≤ 0 := by linarith [hν, Nat.cast_nonneg (α := ℝ) N]
  exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg _)

/-- For `0 < ν`, `mvtScatterWeight N ν` is antitone on `[0, ∞)`. -/
theorem antitoneOn_mvtScatterWeight (N : ℕ) {ν : ℝ} (hν : 0 < ν) :
    AntitoneOn (mvtScatterWeight N ν) (Set.Ici 0) := by
  intro x hx y _ hxy
  have hx_pos : 0 < ν + 2 * x := by have hx0 : 0 ≤ x := hx; positivity
  exact div_le_div_of_nonneg_left (by positivity) hx_pos (by linarith)

/-- For `0 < ν`, the MVT scatter weight satisfies
`|mvtScatterWeight N ν t| ≤ (ν + 2 * N) / ν` for all `t ≥ 0`. -/
theorem mvtScatterWeight_bdd (N : ℕ) {ν : ℝ} (hν : 0 < ν) (t : ℝ) (ht : 0 ≤ t) :
    |mvtScatterWeight N ν t| ≤ (ν + 2 * (N : ℝ)) / ν := by
  have hden_pos : 0 < ν + 2 * t := by positivity
  have hnonneg : 0 ≤ (ν + 2 * (N : ℝ)) / (ν + 2 * t) := by positivity
  rw [mvtScatterWeight_apply, abs_of_nonneg hnonneg]
  exact div_le_div_of_nonneg_left (by positivity) hν (by linarith)

/-! ### 5. Tyler Loss Family -/

/-- The Tyler scatter loss function `ρ_Tyler(t) = N * Real.log t`. -/
def tylerScatterLoss (N : ℕ) (t : ℝ) : ℝ := (N : ℝ) * Real.log t

/-- Definitional equation for `ProbabilityTheory.tylerScatterLoss`. -/
theorem tylerScatterLoss_def (N : ℕ) (t : ℝ) :
    tylerScatterLoss N t = (N : ℝ) * Real.log t := by rfl

/-- Evaluation of `ProbabilityTheory.tylerScatterLoss`. -/
@[simp, grind =] theorem tylerScatterLoss_apply (N : ℕ) (t : ℝ) :
    tylerScatterLoss N t = (N : ℝ) * Real.log t := by rfl

/-- The Tyler scatter weight function `u_Tyler(t) = N / t`. -/
def tylerScatterWeight (N : ℕ) (t : ℝ) : ℝ := (N : ℝ) / t

/-- Definitional equation for `ProbabilityTheory.tylerScatterWeight`. -/
theorem tylerScatterWeight_def (N : ℕ) (t : ℝ) : tylerScatterWeight N t = (N : ℝ) / t := by rfl

/-- Evaluation of `ProbabilityTheory.tylerScatterWeight`. -/
@[simp, grind =] theorem tylerScatterWeight_apply (N : ℕ) (t : ℝ) :
    tylerScatterWeight N t = (N : ℝ) / t := by rfl

/-- The Tyler `ψ`-function `ψ_Tyler(t) = N`. -/
def tylerScatterPsi (N : ℕ) (_t : ℝ) : ℝ := (N : ℝ)

/-- Definitional equation for `ProbabilityTheory.tylerScatterPsi`. -/
theorem tylerScatterPsi_def (N : ℕ) (t : ℝ) : tylerScatterPsi N t = (N : ℝ) := by rfl

/-- Evaluation of `ProbabilityTheory.tylerScatterPsi`. -/
@[simp, grind =] theorem tylerScatterPsi_apply (N : ℕ) (t : ℝ) :
    tylerScatterPsi N t = (N : ℝ) := by rfl

/-- For `0 < t`, `tylerScatterLoss N` has derivative `tylerScatterWeight N t` at `t`. -/
theorem hasDerivAt_tylerScatterLoss (N : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (tylerScatterLoss N) (tylerScatterWeight N t) t := by
  have h := (Real.hasDerivAt_log ht.ne').const_mul (N : ℝ)
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
    rw [tylerScatterLoss_apply])).congr_deriv ?_
  rw [tylerScatterWeight_apply, div_eq_mul_inv]

/-- Multiplicative relation `t * u_Tyler(t) = ψ_Tyler(t)` for `0 < t`. -/
theorem mul_tylerScatterWeight (N : ℕ) {t : ℝ} (ht : 0 < t) :
    t * tylerScatterWeight N t = tylerScatterPsi N t := by
  rw [tylerScatterWeight_apply, tylerScatterPsi_apply, mul_div_cancel₀ _ ht.ne']

/-- `tylerScatterLoss N` is continuous on `(0, ∞)`. -/
theorem continuousOn_tylerScatterLoss (N : ℕ) :
    ContinuousOn (tylerScatterLoss N) (Set.Ioi 0) := by
  rw [show tylerScatterLoss N = fun t : ℝ ↦ (N : ℝ) * Real.log t from
    funext (tylerScatterLoss_apply N)]
  exact continuousOn_const.mul (Real.continuousOn_log.mono fun _ hx ↦ ne_of_gt hx)

/-- `tylerScatterLoss N` is monotone nondecreasing on `(0, ∞)`. -/
theorem monotoneOn_tylerScatterLoss (N : ℕ) :
    MonotoneOn (tylerScatterLoss N) (Set.Ioi 0) := fun _ hx _ _ hxy ↦
  mul_le_mul_of_nonneg_left (Real.log_le_log hx hxy) (Nat.cast_nonneg N)

/-- `x ↦ tylerScatterLoss N (Real.exp x)` is linear (`x ↦ N * x`), hence convex on `ℝ`. -/
theorem convexOn_tylerScatterLoss_exp (N : ℕ) :
    ConvexOn ℝ Set.univ (fun x ↦ tylerScatterLoss N (Real.exp x)) := by
  have heq : (fun x : ℝ ↦ tylerScatterLoss N (Real.exp x)) = fun x : ℝ ↦ (N : ℝ) * x := by
    ext x; rw [tylerScatterLoss_apply, Real.log_exp]
  rw [heq]
  exact (LinearMap.mul ℝ ℝ (N : ℝ)).convexOn convex_univ

/-- For `0 < t`, `tylerScatterWeight N` has derivative `-(N : ℝ) / t ^ 2` at `t`. -/
theorem hasDerivAt_tylerScatterWeight (N : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (tylerScatterWeight N) (-(N : ℝ) / t ^ 2) t := by
  have h := (hasDerivAt_inv ht.ne').const_mul (N : ℝ)
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
    rw [tylerScatterWeight_apply, div_eq_mul_inv])).congr_deriv ?_
  ring

/-- `tylerScatterWeight N` is antitone on `(0, ∞)`. -/
theorem antitoneOn_tylerScatterWeight (N : ℕ) :
    AntitoneOn (tylerScatterWeight N) (Set.Ioi 0) := fun _ hx _ _ hxy ↦
  div_le_div_of_nonneg_left (Nat.cast_nonneg N) hx hxy

/-- Intrinsic sharpness: for `0 < N`, no real-valued extension `ρ : ℝ → ℝ` agreeing with
`tylerScatterLoss N` on `(0, ∞)` satisfies `IsScatterLoss`, regardless of the value assigned at
`t = 0`. Indeed, `t = Real.exp ((ρ 0 - 1) / N) > 0` gives `ρ t = ρ 0 - 1 < ρ 0`, violating
monotonicity on `[0, ∞)`. -/
theorem not_isScatterLoss_of_eqOn_tylerScatterLoss {N : ℕ} (hN : 0 < N) {ρ : ℝ → ℝ}
    (hρ : Set.EqOn ρ (tylerScatterLoss N) (Set.Ioi 0)) :
    ¬ IsScatterLoss ρ := by
  intro h
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let t : ℝ := Real.exp ((ρ 0 - 1) / N)
  have ht : 0 < t := Real.exp_pos _
  have hmono : ρ 0 ≤ ρ t := h.2.1 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht.le) ht.le
  rw [hρ ht, tylerScatterLoss_apply, Real.log_exp, mul_div_cancel₀ _ hNpos.ne'] at hmono
  linarith

/-- Sharpness witness: for `0 < N`, `tylerScatterLoss N` fails `IsScatterLoss` (as a special case
of `not_isScatterLoss_of_eqOn_tylerScatterLoss`, independent of the value assigned at `t = 0`). -/
theorem not_isScatterLoss_tylerScatterLoss {N : ℕ} (hN : 0 < N) :
    ¬ IsScatterLoss (tylerScatterLoss N) :=
  not_isScatterLoss_of_eqOn_tylerScatterLoss hN (Set.eqOn_refl _ _)

/-! ### 6. Limiting Relations and Separation Witness -/

/-- As `ν → 0⁺`, `mvtScatterLoss N ν t` converges to `tylerScatterLoss N t + N * Real.log 2` for
every fixed `t > 0`. -/
theorem tendsto_mvtScatterLoss_nhdsGT_zero (N : ℕ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun ν ↦ mvtScatterLoss N ν t) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (tylerScatterLoss N t + (N : ℝ) * Real.log 2)) := by
  have hcont1 : ContinuousAt (fun ν : ℝ ↦ (ν + 2 * N) / 2) 0 := by fun_prop
  have hlin : ContinuousAt (fun ν : ℝ ↦ ν + 2 * t) 0 := by fun_prop
  have hcont2 : ContinuousAt (fun ν : ℝ ↦ Real.log (ν + 2 * t)) 0 :=
    hlin.log (by linarith : (0 : ℝ) + 2 * t ≠ 0)
  have hcont : ContinuousAt (fun ν ↦ mvtScatterLoss N ν t) 0 := by
    simpa only [mvtScatterLoss_apply] using hcont1.fun_mul hcont2
  have hval : mvtScatterLoss N 0 t = tylerScatterLoss N t + (N : ℝ) * Real.log 2 := by
    rw [mvtScatterLoss_apply, zero_add, mul_div_cancel_left₀ _ two_ne_zero, zero_add,
      Real.log_mul two_ne_zero ht.ne', tylerScatterLoss_apply]; ring
  exact hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- As `ν → 0⁺`, `mvtScatterWeight N ν t` converges to `tylerScatterWeight N t` for `t > 0`. -/
theorem tendsto_mvtScatterWeight_nhdsGT_zero (N : ℕ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun ν ↦ mvtScatterWeight N ν t) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (tylerScatterWeight N t)) := by
  have hcont : ContinuousAt (fun ν : ℝ ↦ mvtScatterWeight N ν t) 0 := by
    rw [show (fun ν : ℝ ↦ mvtScatterWeight N ν t) = fun ν ↦ (ν + 2 * (N : ℝ)) / (ν + 2 * t)
      from funext fun _ ↦ mvtScatterWeight_apply N _ t]
    fun_prop (disch := linarith)
  have hval : mvtScatterWeight N 0 t = tylerScatterWeight N t := by
    rw [mvtScatterWeight_apply, zero_add, zero_add, tylerScatterWeight_apply]; field_simp
  exact hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- For `0 < c < √t`, rescaling the Huber weight by `N / c ^ 2` recovers the Tyler weight
`tylerScatterWeight N t`. -/
theorem mul_huberScatterWeight_eq_tylerScatterWeight (N : ℕ) {c t : ℝ} (hc : 0 < c)
    (hct : c < Real.sqrt t) :
    ((N : ℝ) / c ^ 2) * huberScatterWeight c t = tylerScatterWeight N t := by
  have hlt : c ^ 2 < t := (Real.lt_sqrt hc.le).mp hct
  rw [huberScatterWeight_of_gt hlt, tylerScatterWeight_apply]
  field_simp [(pow_pos hc 2).ne']

/-- For fixed `t > 0`, `huberScatterLoss c t → 0` as `c → 0⁺`. -/
theorem tendsto_huberScatterLoss_nhdsGT_zero {t : ℝ} (ht : 0 < t) :
    Tendsto (fun c ↦ huberScatterLoss c t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let g : ℝ → ℝ := fun c ↦ c ^ 2 * Real.log t - c ^ 2 * Real.log (c ^ 2) + c ^ 2
  have hg_cont : ContinuousAt g 0 := by
    have hmul_log : Continuous fun c : ℝ ↦ c ^ 2 * Real.log (c ^ 2) :=
      Real.continuous_mul_log.comp (continuous_pow 2)
    exact (((continuous_pow 2).mul continuous_const).sub hmul_log |>.add
      (continuous_pow 2)).continuousAt
  have hg0 : g 0 = 0 := by simp [g]
  have hev : (fun c ↦ huberScatterLoss c t) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] g := by
    have hmem : Set.Ioo 0 (Real.sqrt t) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds (Real.sqrt_pos.mpr ht))
    filter_upwards [hmem] with c hc
    have hlt : c ^ 2 < t := (Real.lt_sqrt hc.1.le).mp hc.2
    rw [huberScatterLoss_of_gt hlt, Real.log_div ht.ne' (pow_pos hc.1 2).ne']
    dsimp [g]; ring
  exact (hg0 ▸ hg_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm

/-- Concrete separation and non-vacuity witness at `c = 1`, `ν = 2`, and `N = 2`: the Gaussian,
Huber, and multivariate-$t$ losses satisfy `IsScatterLoss`, whereas `tylerScatterLoss 2` does
not. -/
theorem scatterLoss_family_witness :
    IsScatterLoss gaussScatterLoss ∧
      IsScatterLoss (huberScatterLoss 1) ∧
      IsScatterLoss (mvtScatterLoss 2 2) ∧
      ¬ IsScatterLoss (tylerScatterLoss 2) :=
  ⟨isScatterLoss_gaussScatterLoss,
    isScatterLoss_huberScatterLoss zero_lt_one,
    isScatterLoss_mvtScatterLoss 2 zero_lt_two,
    not_isScatterLoss_tylerScatterLoss zero_lt_two⟩

end ProbabilityTheory
