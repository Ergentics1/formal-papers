/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Analysis.ODE.Wronskian
public import PaperLib.Analysis.Sobolev.RealLineLocal

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Linear Carathéodory Second-Order Scalar ODEs `y'' = q y`

This module develops global mild-solution theory on `ℝ` for scalar second-order linear equations
`y''(t) = q(t) y(t)` with locally integrable (and especially bounded measurable) coefficient `q`:

1. **Mild-solution predicate `ODE.IsSecondOrderMildSol q y`**: `y ∈ C¹(ℝ)`, `q y ∈ L¹_{loc}(ℝ)`,
   and `deriv y t = deriv y 0 + ∫ s in 0..t, q s * y s` for all `t : ℝ`.
2. **Global Carathéodory well-posedness (`ODE.secondOrderMildSol`)**: existence via the
   first-order planar Carathéodory reduction `(y, y')' = (y', q y)` on symmetric intervals `[-N, N]`
   stitched coherently across `ℝ`, global uniqueness from Cauchy data at any `t₀ : ℝ`, linearity,
   a.e. second differentiability `HasDerivAt (deriv y) (q t * y t) t`, `W^{2,\infty}_{loc}(ℝ)`
   regularity when `q ∈ L^\infty_{loc}(ℝ)`, and `C²(ℝ)` smoothness when `q` is continuous.
3. **Wronskian constancy & two-dimensional solution-space basis**: constancy of
   `TauCeti.scalarWronskian u (deriv u) v (deriv v)` for any two mild solutions and global linear
   combination decomposition `w = c₁ u + c₂ v` whenever the Wronskian is nonzero.
4. **Comparison inequalities and Riccati quotient regularity**: exponential integrating-factor
   comparison for first-order AC differential inequalities (`z'(t) ≥ k z(t)`, `z'(t) ≤ k z(t)`,
   and inhomogeneous `z' + k z` bounds), positivity propagation for `y'' = q y` when `q ≥ 0` a.e.
   and `y(0) > 0, y'(0) ≥ 0`, and `W^{1,\infty}_{loc}(ℝ)` regularity of `y' / y` when `y > 0` and
   `q ∈ L^\infty_{loc}(ℝ)`.
5. **Nontrivial witnesses**: `exp` and `exp (-·)` as global mild solutions for `q ≡ 1`, together
   with their constant nonzero Wronskian `-2`.

## Main declarations

* `ODE.IsSecondOrderMildSol`, `ODE.isSecondOrderMildSol_def`, `ODE.isSecondOrderMildSol_iff`,
  `ODE.IsSecondOrderMildSol.contDiff`, `ODE.IsSecondOrderMildSol.continuous_deriv`,
  `ODE.IsSecondOrderMildSol.deriv_eq_add_intervalIntegral`,
  `ODE.IsSecondOrderMildSol.deriv_sub_eq_intervalIntegral`,
  `ODE.IsSecondOrderMildSol.ae_hasDerivAt_deriv`,
  `ODE.IsSecondOrderMildSol.memWkpLocReal_two`,
  `ODE.IsSecondOrderMildSol.contDiff_two_of_continuous`.
* `ODE.secondOrderMildSol`, `ODE.isSecondOrderMildSol_secondOrderMildSol`,
  `ODE.secondOrderMildSol_zero`, `ODE.deriv_secondOrderMildSol_zero`,
  `ODE.eq_secondOrderMildSol`, `ODE.eq_of_isSecondOrderMildSol_eq_at`,
  `ODE.eq_zero_of_isSecondOrderMildSol_eq_zero_at`,
  `ODE.isSecondOrderMildSol_add`, `ODE.isSecondOrderMildSol_sub`,
  `ODE.isSecondOrderMildSol_smul`.
* `ODE.scalarWronskian_eq_of_isSecondOrderMildSol`,
  `ODE.exists_eq_add_smul_of_isSecondOrderMildSol`.
* `ODE.mul_exp_le_of_mul_le_deriv`, `ODE.le_mul_exp_of_deriv_le_mul`,
  `ODE.add_exp_le_of_deriv_ge`, `ODE.le_add_exp_of_deriv_le`,
  `ODE.isSecondOrderMildSol_pos_of_nonneg_of_initial_pos`,
  `ODE.memWkpLocReal_one_deriv_div_of_isSecondOrderMildSol`.
* `ODE.isSecondOrderMildSol_const_one_exp`, `ODE.isSecondOrderMildSol_const_one_neg_exp`,
  `ODE.scalarWronskian_exp_neg_exp`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace ODE

/-! ### Second-order mild-solution predicate and algebraic closure -/

section Predicate

/-- Mild solution on `ℝ` of the scalar second-order linear ODE `y''(t) = q(t) * y(t)`:
`y ∈ C¹(ℝ)`, `q * y ∈ L¹_{loc}(ℝ)`, and `deriv y t = deriv y 0 + ∫ s in 0..t, q s * y s`
for all `t : ℝ`. -/
@[expose] def IsSecondOrderMildSol (q y : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 y ∧ LocallyIntegrable (fun t ↦ q t * y t) volume ∧
    ∀ t : ℝ, deriv y t = deriv y 0 + ∫ s in (0 : ℝ)..t, q s * y s

/-- Definitional formula for `ODE.IsSecondOrderMildSol`. -/
theorem isSecondOrderMildSol_def (q y : ℝ → ℝ) :
    IsSecondOrderMildSol q y =
      (ContDiff ℝ 1 y ∧ LocallyIntegrable (fun t ↦ q t * y t) volume ∧
        ∀ t : ℝ, deriv y t = deriv y 0 + ∫ s in (0 : ℝ)..t, q s * y s) := rfl

/-- Characterization of `ODE.IsSecondOrderMildSol`. -/
@[simp]
theorem isSecondOrderMildSol_iff (q y : ℝ → ℝ) :
    IsSecondOrderMildSol q y ↔
      ContDiff ℝ 1 y ∧ LocallyIntegrable (fun t ↦ q t * y t) volume ∧
        ∀ t : ℝ, deriv y t = deriv y 0 + ∫ s in (0 : ℝ)..t, q s * y s := Iff.rfl

section Accessors

variable {q y : ℝ → ℝ}

theorem IsSecondOrderMildSol.contDiff (hy : IsSecondOrderMildSol q y) : ContDiff ℝ 1 y := hy.1

theorem IsSecondOrderMildSol.continuous (hy : IsSecondOrderMildSol q y) : Continuous y :=
  hy.1.continuous

theorem IsSecondOrderMildSol.continuous_deriv (hy : IsSecondOrderMildSol q y) :
    Continuous (deriv y) := hy.1.continuous_deriv le_rfl

theorem IsSecondOrderMildSol.hasDerivAt (hy : IsSecondOrderMildSol q y) (t : ℝ) :
    HasDerivAt y (deriv y t) t :=
  (hy.1.differentiable one_ne_zero t).hasDerivAt

theorem IsSecondOrderMildSol.locallyIntegrable_mul (hy : IsSecondOrderMildSol q y) :
    LocallyIntegrable (fun t ↦ q t * y t) volume := hy.2.1

theorem IsSecondOrderMildSol.intervalIntegrable_mul (hy : IsSecondOrderMildSol q y) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ q t * y t) volume a b :=
  (hy.locallyIntegrable_mul.integrableOn_isCompact isCompact_uIcc).intervalIntegrable

theorem IsSecondOrderMildSol.deriv_eq_add_intervalIntegral (hy : IsSecondOrderMildSol q y)
    (t : ℝ) : deriv y t = deriv y 0 + ∫ s in (0 : ℝ)..t, q s * y s := hy.2.2 t

/-- Increment identity for `deriv y` between arbitrary endpoints `a, b : ℝ`. -/
theorem IsSecondOrderMildSol.deriv_sub_eq_intervalIntegral (hy : IsSecondOrderMildSol q y)
    (a b : ℝ) : deriv y b - deriv y a = ∫ s in a..b, q s * y s := by
  rw [hy.deriv_eq_add_intervalIntegral b, hy.deriv_eq_add_intervalIntegral a]
  have h1 := hy.intervalIntegrable_mul 0 a
  have h2 := hy.intervalIntegrable_mul a b
  linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]

/-- Base-point shifted mild integral formula
`deriv y t = deriv y t₀ + ∫ s in t₀..t, q s * y s`. -/
theorem IsSecondOrderMildSol.deriv_eq_add_intervalIntegral_at (hy : IsSecondOrderMildSol q y)
    (t₀ t : ℝ) : deriv y t = deriv y t₀ + ∫ s in t₀..t, q s * y s := by
  linarith [hy.deriv_sub_eq_intervalIntegral t₀ t]

/-- Almost-everywhere congruence of the potential `q₁ =ᵐ q₂` preserves `IsSecondOrderMildSol`. -/
theorem IsSecondOrderMildSol.congr_potential {q₁ q₂ : ℝ → ℝ} (hq : q₁ =ᵐ[volume] q₂)
    (hy : IsSecondOrderMildSol q₁ y) : IsSecondOrderMildSol q₂ y := by
  have hmul : (fun t ↦ q₁ t * y t) =ᵐ[volume] fun t ↦ q₂ t * y t := by
    filter_upwards [hq] with t ht; rw [ht]
  refine ⟨hy.contDiff, hy.locallyIntegrable_mul.congr hmul, fun t ↦ ?_⟩
  rw [hy.deriv_eq_add_intervalIntegral t]
  congr 1
  exact intervalIntegral.integral_congr_ae (hmul.mono fun _ hx _ ↦ hx)

/-- The zero function is a mild solution for every `q`. -/
theorem isSecondOrderMildSol_zero (q : ℝ → ℝ) : IsSecondOrderMildSol q 0 := by
  refine ⟨contDiff_zero_fun, ?_, fun t ↦ ?_⟩
  · simpa only [Pi.zero_apply, mul_zero] using
      (locallyIntegrable_zero : LocallyIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume)
  · simp

/-- Sum of two mild solutions of `y'' = q y` is a mild solution. -/
theorem isSecondOrderMildSol_add {q u v : ℝ → ℝ}
    (hu : IsSecondOrderMildSol q u) (hv : IsSecondOrderMildSol q v) :
    IsSecondOrderMildSol q (u + v) := by
  have hdiff : ∀ x, deriv (u + v) x = deriv u x + deriv v x := fun x ↦
    deriv_add ((hu.contDiff.differentiable one_ne_zero) x)
      ((hv.contDiff.differentiable one_ne_zero) x)
  have hmul : (fun t ↦ q t * (u + v) t) = (fun t ↦ q t * u t) + (fun t ↦ q t * v t) := by
    ext t; simp [mul_add]
  refine ⟨hu.contDiff.add hv.contDiff, ?_, fun t ↦ ?_⟩
  · rw [hmul]
    exact hu.locallyIntegrable_mul.add hv.locallyIntegrable_mul
  · rw [hdiff t, hdiff 0, hu.deriv_eq_add_intervalIntegral t, hv.deriv_eq_add_intervalIntegral t]
    have hi : ∫ s in (0 : ℝ)..t, q s * (u + v) s =
        (∫ s in (0 : ℝ)..t, q s * u s) + ∫ s in (0 : ℝ)..t, q s * v s := by
      have heq : ∫ s in (0 : ℝ)..t, q s * (u + v) s =
          ∫ s in (0 : ℝ)..t, (q s * u s + q s * v s) :=
        intervalIntegral.integral_congr fun _ _ ↦ mul_add _ _ _
      rw [heq, intervalIntegral.integral_add (hu.intervalIntegrable_mul 0 t)
        (hv.intervalIntegrable_mul 0 t)]
    rw [hi]; ring

/-- Scalar multiple of a mild solution of `y'' = q y` is a mild solution. -/
theorem isSecondOrderMildSol_smul {q u : ℝ → ℝ} (c : ℝ) (hu : IsSecondOrderMildSol q u) :
    IsSecondOrderMildSol q (c • u) := by
  have hdiff : ∀ x, deriv (c • u) x = c * deriv u x := fun x ↦
    deriv_const_smul c ((hu.contDiff.differentiable one_ne_zero) x)
  have hmul : (fun t ↦ q t * (c • u) t) = c • fun t ↦ q t * u t := by
    ext t; simp [Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨hu.contDiff.const_smul c, ?_, fun t ↦ ?_⟩
  · rw [hmul]
    exact hu.locallyIntegrable_mul.smul c
  · rw [hdiff t, hdiff 0, hu.deriv_eq_add_intervalIntegral t]
    have hi : ∫ s in (0 : ℝ)..t, q s * (c • u) s = c * ∫ s in (0 : ℝ)..t, q s * u s := by
      have heq : ∫ s in (0 : ℝ)..t, q s * (c • u) s = ∫ s in (0 : ℝ)..t, c * (q s * u s) :=
        intervalIntegral.integral_congr fun s _ ↦ by rw [Pi.smul_apply, smul_eq_mul]; ring
      rw [heq, intervalIntegral.integral_const_mul]
    rw [hi]; ring

/-- Difference of two mild solutions of `y'' = q y` is a mild solution. -/
theorem isSecondOrderMildSol_sub {q u v : ℝ → ℝ}
    (hu : IsSecondOrderMildSol q u) (hv : IsSecondOrderMildSol q v) :
    IsSecondOrderMildSol q (u - v) := by
  have hsub : u - v = u + (-1 : ℝ) • v := by ext x; simp [sub_eq_add_neg]
  rw [hsub]
  exact isSecondOrderMildSol_add hu (isSecondOrderMildSol_smul (-1) hv)

/-- Absolute continuity of `deriv y` on every compact interval `[a, b]` for a mild solution `y`. -/
theorem IsSecondOrderMildSol.absolutelyContinuousOnInterval_deriv (hy : IsSecondOrderMildSol q y)
    {a b : ℝ} (hab : a ≤ b) : AbsolutelyContinuousOnInterval (deriv y) a b :=
  ((absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab
    (hy.locallyIntegrable_mul.integrableOn_isCompact isCompact_Icc)).2 fun t _ ↦
      hy.deriv_eq_add_intervalIntegral_at a t).1

/-- Almost everywhere on `ℝ`, `deriv y` is classically differentiable with derivative
`q t * y t`. -/
theorem IsSecondOrderMildSol.ae_hasDerivAt_deriv (hy : IsSecondOrderMildSol q y) :
    ∀ᵐ t ∂volume, HasDerivAt (deriv y) (q t * y t) t := by
  have hn : ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Icc (-(n : ℝ) - 1) ((n : ℝ) + 1)),
      HasDerivAt (deriv y) (q t * y t) t := fun n ↦
    ((absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (by linarith : -(n : ℝ) - 1 ≤ (n : ℝ) + 1)
      (hy.locallyIntegrable_mul.integrableOn_isCompact isCompact_Icc)).2 fun t _ ↦
        hy.deriv_eq_add_intervalIntegral_at (-(n : ℝ) - 1) t).2
  have hn' : ∀ n : ℕ, ∀ᵐ t ∂volume,
      t ∈ Icc (-(n : ℝ) - 1) ((n : ℝ) + 1) → HasDerivAt (deriv y) (q t * y t) t :=
    fun n ↦ (ae_restrict_iff' measurableSet_Icc).mp (hn n)
  filter_upwards [ae_all_iff.2 hn'] with t ht
  obtain ⟨n, hn_gt⟩ := exists_nat_gt |t|
  have := abs_lt.1 hn_gt
  exact ht n ⟨by linarith, by linarith⟩

/-- Almost everywhere on `ℝ`, `deriv (deriv y) t = q t * y t` for any mild solution `y`. -/
theorem IsSecondOrderMildSol.ae_deriv_deriv_eq (hy : IsSecondOrderMildSol q y) :
    ∀ᵐ t ∂volume, deriv (deriv y) t = q t * y t := by
  filter_upwards [hy.ae_hasDerivAt_deriv] with t ht
  exact ht.deriv

/-- Any mild solution of `y'' = q y` with `q ∈ L^\infty_{loc}(ℝ)` belongs to
`W^{2,\infty}_{loc}(ℝ)`. -/
theorem IsSecondOrderMildSol.memWkpLocReal_two (hy : IsSecondOrderMildSol q y)
    (hq : TauCeti.MemLpLocReal ⊤ univ q) : TauCeti.MemWkpLocReal ⊤ univ 2 y := by
  have hqy : TauCeti.MemLpLocReal ⊤ univ (fun t ↦ q t * y t) :=
    hq.mul hy.continuous.continuousOn.memLpLocReal
  have hdy : TauCeti.MemWkpLocReal ⊤ univ 1 (deriv y) :=
    TauCeti.memWkpLocReal_one_univ_of_absolutelyContinuousOnInterval
      (fun a b hab ↦ hy.absolutelyContinuousOnInterval_deriv hab) hqy hy.ae_hasDerivAt_deriv
  exact TauCeti.memWkpLocReal_two_univ_of_contDiff hy.contDiff hdy

/-- Any mild solution of `y'' = q y` with continuous `q` belongs to `C²(ℝ)`. -/
theorem IsSecondOrderMildSol.contDiff_two_of_continuous (hy : IsSecondOrderMildSol q y)
    (hq : Continuous q) : ContDiff ℝ 2 y := by
  rw [show (2 : ℕ∞ω) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨hy.contDiff.differentiable one_ne_zero, by simp, ?_⟩
  rw [show ((1 : ℕ) : ℕ∞ω) = ((0 : ℕ) : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
  have hderiv : ∀ t : ℝ, HasDerivAt (deriv y) (q t * y t) t := fun t ↦ by
    have hprim := intervalIntegral.integral_hasDerivAt_right
      ((hq.mul hy.continuous).intervalIntegrable 0 t)
      ((hq.mul hy.continuous).aestronglyMeasurable.stronglyMeasurableAtFilter)
      (hq.mul hy.continuous).continuousAt
    refine (hprim.const_add (deriv y 0)).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    exact hy.deriv_eq_add_intervalIntegral s
  refine ⟨fun t ↦ (hderiv t).differentiableAt, by simp, ?_⟩
  rw [show ((0 : ℕ) : ℕ∞ω) = 0 from rfl, contDiff_zero]
  have heq : deriv (deriv y) = fun t ↦ q t * y t := funext fun t ↦ (hderiv t).deriv
  rw [heq]
  exact hq.mul hy.continuous

end Accessors

end Predicate

/-! ### Global existence and uniqueness via planar Carathéodory stitching -/

section WellPosedness

private abbrev secondOrderVecField (q : ℝ → ℝ) : ℝ → (ℝ × ℝ) → (ℝ × ℝ) :=
  fun t z ↦ (z.2, q t * z.1)

private def secondOrderOp (q : ℝ → ℝ) (t : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod ((q t) • ContinuousLinearMap.fst ℝ ℝ ℝ)

private lemma secondOrderOp_apply (q : ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) :
    secondOrderOp q t z = (z.2, q t * z.1) := by
  simp [secondOrderOp, smul_eq_mul]

private lemma secondOrderOp_continuous_of_measurable :
    Continuous (fun r : ℝ ↦
      (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (r • ContinuousLinearMap.fst ℝ ℝ ℝ)) := by
  let pL : ((ℝ × ℝ →L[ℝ] ℝ) × (ℝ × ℝ →L[ℝ] ℝ)) →L[ℝ] (ℝ × ℝ →L[ℝ] ℝ × ℝ) :=
    ContinuousLinearMap.prodL (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ) (G := ℝ) ℝ
  have heq : (fun r : ℝ ↦
      (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (r • ContinuousLinearMap.fst ℝ ℝ ℝ)) =
      fun r : ℝ ↦ pL (ContinuousLinearMap.snd ℝ ℝ ℝ, r • ContinuousLinearMap.fst ℝ ℝ ℝ) := rfl
  rw [heq]
  exact pL.continuous.comp (continuous_const.prodMk (continuous_id.smul continuous_const))

private lemma norm_secondOrderOp_le (q : ℝ → ℝ) (t : ℝ) : ‖secondOrderOp q t‖ ≤ 1 + |q t| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  rw [secondOrderOp_apply]
  have h1 : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
  have h2 : ‖q t * z.1‖ ≤ |q t| * ‖z‖ := by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (norm_fst_le z) (abs_nonneg _)
  have hprod : ‖(z.2, q t * z.1)‖ = max ‖z.2‖ ‖q t * z.1‖ := rfl
  rw [hprod]
  exact max_le (h1.trans (le_mul_of_one_le_left (norm_nonneg z) (by linarith [abs_nonneg (q t)])))
    (h2.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z)))

private lemma intervalIntegral_prodMk {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b) :
    ∫ s in a..b, (f s, g s) = (∫ s in a..b, f s, ∫ s in a..b, g s) := by
  have hfg : IntervalIntegrable (fun s ↦ (f s, g s)) volume a b :=
    ⟨hf.1.prodMk hg.1, hf.2.prodMk hg.2⟩
  ext
  · change (ContinuousLinearMap.fst ℝ ℝ ℝ) (∫ s in a..b, (f s, g s)) = ∫ s in a..b, f s
    rw [← (ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm hfg]; rfl
  · change (ContinuousLinearMap.snd ℝ ℝ ℝ) (∫ s in a..b, (f s, g s)) = ∫ s in a..b, g s
    rw [← (ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm hfg]; rfl

private lemma isCaratheodoryLipschitzOn_secondOrder {q : ℝ → ℝ}
    (hq : LocallyIntegrable q volume) (a b : ℝ) (hab : a ≤ b) :
    IsCaratheodoryLipschitzOn (secondOrderVecField q) a b (fun t ↦ 1 + |q t|) := by
  have hqIcc : IntegrableOn q (Icc a b) := hq.integrableOn_isCompact isCompact_Icc
  have hnorm_int : IntegrableOn (fun t ↦ 1 + |q t|) (Icc a b) :=
    (integrableOn_const (measure_Icc_lt_top.ne)).add hqIcc.norm
  have hOp : AEStronglyMeasurable (secondOrderOp q) (volume.restrict (Icc a b)) :=
    secondOrderOp_continuous_of_measurable.comp_aestronglyMeasurable hqIcc.aestronglyMeasurable
  have hOp_norm : IntegrableOn (fun t ↦ ‖secondOrderOp q t‖) (Icc a b) :=
    hnorm_int.mono' hOp.norm (Eventually.of_forall fun t ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_secondOrderOp_le q t)
  refine ⟨hab, hnorm_int, Eventually.of_forall fun t ↦ by positivity, fun z ↦ ?_, ?_, ?_⟩
  · have hlin := isCaratheodoryLipschitzOn_linear (g := fun _ : ℝ ↦ (0 : ℝ × ℝ)) hab hOp hOp_norm
      integrableOn_zero
    simpa only [secondOrderOp_apply, add_zero] using hlin.aestronglyMeasurable z
  · have hzero : (fun t ↦ secondOrderVecField q t 0) = fun _ : ℝ ↦ (0 : ℝ × ℝ) := by
      ext t <;> simp
    rw [hzero]
    exact integrableOn_zero
  · refine Eventually.of_forall fun t z w ↦ ?_
    have hdiff : secondOrderVecField q t z - secondOrderVecField q t w =
        secondOrderOp q t (z - w) := by ext <;> simp [secondOrderOp_apply, mul_sub]
    rw [hdiff]
    exact (secondOrderOp q t).le_opNorm (z - w) |>.trans
      (mul_le_mul_of_nonneg_right (norm_secondOrderOp_le q t) (norm_nonneg _))

private lemma eqOn_secondOrder_symm_Icc {q : ℝ → ℝ} (hq : LocallyIntegrable q volume)
    {y₀ y₁ : ℝ} {N : ℕ} {w z : ℝ → ℝ × ℝ}
    (hw_cont : ContinuousOn w (Icc (-(N : ℝ)) N))
    (hz_cont : ContinuousOn z (Icc (-(N : ℝ)) N))
    (hw_eq : ∀ r ∈ Icc (-(N : ℝ)) N,
      w r = (y₀, y₁) + ∫ s in (0 : ℝ)..r, secondOrderVecField q s (w s))
    (hz_eq : ∀ r ∈ Icc (-(N : ℝ)) N,
      z r = (y₀, y₁) + ∫ s in (0 : ℝ)..r, secondOrderVecField q s (z s)) :
    EqOn w z (Icc (-(N : ℝ)) N) := by
  have hN0 : -(N : ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have h0N : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  intro t ht
  rcases le_total t 0 with hle | hge
  · have hcar := isCaratheodoryLipschitzOn_secondOrder hq (-(N : ℝ)) 0 hN0
    have hw_bwd : ∀ r ∈ Icc (-(N : ℝ)) 0,
        w r = (y₀, y₁) - ∫ s in r..0, secondOrderVecField q s (w s) := fun r hr ↦ by
      rw [hw_eq r ⟨hr.1, hr.2.trans h0N⟩, intervalIntegral.integral_symm, sub_eq_add_neg]
    have hz_bwd : ∀ r ∈ Icc (-(N : ℝ)) 0,
        z r = (y₀, y₁) - ∫ s in r..0, secondOrderVecField q s (z s) := fun r hr ↦ by
      rw [hz_eq r ⟨hr.1, hr.2.trans h0N⟩, intervalIntegral.integral_symm, sub_eq_add_neg]
    have hwt := (hcar.eqOn_backwardSol_of_eq_sub_intervalIntegral
      (hw_cont.mono (Icc_subset_Icc_right h0N)) hw_bwd) ⟨ht.1, hle⟩
    have hzt := (hcar.eqOn_backwardSol_of_eq_sub_intervalIntegral
      (hz_cont.mono (Icc_subset_Icc_right h0N)) hz_bwd) ⟨ht.1, hle⟩
    exact hwt.trans hzt.symm
  · have hcar := isCaratheodoryLipschitzOn_secondOrder hq 0 N h0N
    have hwt := (hcar.eqOn_forwardSol_of_eq_add_intervalIntegral
      (hw_cont.mono (Icc_subset_Icc_left hN0)) (fun r hr ↦ hw_eq r ⟨hN0.trans hr.1, hr.2⟩))
      ⟨hge, ht.2⟩
    have hzt := (hcar.eqOn_forwardSol_of_eq_add_intervalIntegral
      (hz_cont.mono (Icc_subset_Icc_left hN0)) (fun r hr ↦ hz_eq r ⟨hN0.trans hr.1, hr.2⟩))
      ⟨hge, ht.2⟩
    exact hwt.trans hzt.symm

/-- Uniqueness on `[a, b]` of mild solutions of `y'' = q y` from any point `t₀ ∈ [a, b]`. -/
private lemma eqOn_of_isSecondOrderMildSol_Icc {q u v : ℝ → ℝ} {a b t₀ : ℝ}
    (hq : LocallyIntegrable q volume) (hu : IsSecondOrderMildSol q u)
    (hv : IsSecondOrderMildSol q v) (ht₀ : t₀ ∈ Icc a b)
    (h0 : u t₀ = v t₀) (h1 : deriv u t₀ = deriv v t₀) :
    EqOn u v (Icc a b) := by
  let w := u - v
  have hw : IsSecondOrderMildSol q w := isSecondOrderMildSol_sub hu hv
  have hw0 : w t₀ = 0 := by simp [w, h0]
  have hw1 : deriv w t₀ = 0 := by
    have hd := deriv_sub ((hu.contDiff.differentiable one_ne_zero) t₀)
      ((hv.contDiff.differentiable one_ne_zero) t₀)
    dsimp only [w]
    rw [hd, h1, sub_self]
  let z : ℝ → ℝ × ℝ := fun t ↦ (w t, deriv w t)
  have hz_cont : Continuous z := hw.continuous.prodMk hw.continuous_deriv
  have hz_eq : ∀ t : ℝ, z t = z t₀ + ∫ s in t₀..t, secondOrderVecField q s (z s) := by
    intro t
    have hi_snd : IntervalIntegrable (deriv w) volume t₀ t :=
      hw.continuous_deriv.intervalIntegrable t₀ t
    have hi_q : IntervalIntegrable (fun s ↦ q s * w s) volume t₀ t :=
      hw.intervalIntegrable_mul t₀ t
    have hftc1 : w t = w t₀ + ∫ s in t₀..t, deriv w s := by
      have h := intervalIntegral.integral_deriv_eq_sub
        (fun s _ ↦ (hw.contDiff.differentiable one_ne_zero) s) hi_snd
      linarith
    have hftc2 : deriv w t = deriv w t₀ + ∫ s in t₀..t, q s * w s :=
      hw.deriv_eq_add_intervalIntegral_at t₀ t
    have hint_prod : ∫ s in t₀..t, (deriv w s, q s * w s) =
        (∫ s in t₀..t, deriv w s, ∫ s in t₀..t, q s * w s) :=
      intervalIntegral_prodMk hi_snd hi_q
    ext
    · change w t = w t₀ + (∫ s in t₀..t, (deriv w s, q s * w s)).1
      rw [hint_prod]; exact hftc1
    · change deriv w t = deriv w t₀ + (∫ s in t₀..t, (deriv w s, q s * w s)).2
      rw [hint_prod]; exact hftc2
  have hz₀ : z t₀ = 0 := Prod.ext hw0 hw1
  have hfwd : EqOn z 0 (Icc t₀ b) := by
    have hcar := isCaratheodoryLipschitzOn_secondOrder hq t₀ b ht₀.2
    have heq1 := hcar.eqOn_forwardSol_of_eq_add_intervalIntegral hz_cont.continuousOn
      (fun t _ ↦ by simpa only [hz₀] using hz_eq t)
    have h0sol : ∀ t ∈ Icc t₀ b, (0 : ℝ → ℝ × ℝ) t = 0 + ∫ s in t₀..t,
        secondOrderVecField q s ((0 : ℝ → ℝ × ℝ) s) := fun t _ ↦ by
      have hvec : (fun s ↦ secondOrderVecField q s ((0 : ℝ → ℝ × ℝ) s)) =
          fun _ ↦ (0 : ℝ × ℝ) := by
        ext s <;> simp
      rw [hvec, show ∫ _ in t₀..t, (0 : ℝ × ℝ) = 0 from intervalIntegral.integral_zero]
      simp
    have heq2 := hcar.eqOn_forwardSol_of_eq_add_intervalIntegral continuousOn_const h0sol
    intro t ht
    exact (heq1 ht).trans (heq2 ht).symm
  have hbwd : EqOn z 0 (Icc a t₀) := by
    have hcar := isCaratheodoryLipschitzOn_secondOrder hq a t₀ ht₀.1
    have hneg_sol : ∀ t ∈ Icc a t₀, z t = 0 - ∫ s in t..t₀, secondOrderVecField q s (z s) := by
      intro t ht
      rw [hz_eq t, hz₀, zero_add, intervalIntegral.integral_symm, sub_eq_add_neg, zero_add]
    have heq1 := hcar.eqOn_backwardSol_of_eq_sub_intervalIntegral hz_cont.continuousOn hneg_sol
    have h0sol : ∀ t ∈ Icc a t₀, (0 : ℝ → ℝ × ℝ) t = 0 - ∫ s in t..t₀,
        secondOrderVecField q s ((0 : ℝ → ℝ × ℝ) s) := fun t _ ↦ by
      have hvec : (fun s ↦ secondOrderVecField q s ((0 : ℝ → ℝ × ℝ) s)) =
          fun _ ↦ (0 : ℝ × ℝ) := by
        ext s <;> simp
      rw [hvec, show ∫ _ in t..t₀, (0 : ℝ × ℝ) = 0 from intervalIntegral.integral_zero]
      simp
    have heq2 := hcar.eqOn_backwardSol_of_eq_sub_intervalIntegral continuousOn_const h0sol
    intro t ht
    exact (heq1 ht).trans (heq2 ht).symm
  intro t ht
  have hzt : z t = 0 := by
    rcases le_total t t₀ with hle | hge
    · exact hbwd ⟨ht.1, hle⟩
    · exact hfwd ⟨hge, ht.2⟩
  have hwt : w t = 0 := congrArg Prod.fst hzt
  exact sub_eq_zero.mp hwt

/-- **Global uniqueness of mild solutions for `y'' = q y`** from Cauchy data `(y(t₀), y'(t₀))`
at any point `t₀ : ℝ`. -/
theorem eq_of_isSecondOrderMildSol_eq_at {q u v : ℝ → ℝ} (hq : LocallyIntegrable q volume)
    (hu : IsSecondOrderMildSol q u) (hv : IsSecondOrderMildSol q v) (t₀ : ℝ)
    (h0 : u t₀ = v t₀) (h1 : deriv u t₀ = deriv v t₀) (t : ℝ) : u t = v t := by
  let a := min t₀ t - 1
  let b := max t₀ t + 1
  have ht₀ : t₀ ∈ Icc a b :=
    ⟨by dsimp [a]; linarith [min_le_left t₀ t], by dsimp [b]; linarith [le_max_left t₀ t]⟩
  have ht : t ∈ Icc a b :=
    ⟨by dsimp [a]; linarith [min_le_right t₀ t], by dsimp [b]; linarith [le_max_right t₀ t]⟩
  exact eqOn_of_isSecondOrderMildSol_Icc hq hu hv ht₀ h0 h1 ht

/-- **Global uniqueness of vanishing mild solution** with `y(t₀) = 0` and `y'(t₀) = 0`. -/
theorem eq_zero_of_isSecondOrderMildSol_eq_zero_at {q y : ℝ → ℝ}
    (hq : LocallyIntegrable q volume) (hy : IsSecondOrderMildSol q y) (t₀ : ℝ)
    (h0 : y t₀ = 0) (h1 : deriv y t₀ = 0) (t : ℝ) : y t = 0 :=
  eq_of_isSecondOrderMildSol_eq_at hq hy (isSecondOrderMildSol_zero q) t₀
    (by simp [h0]) (by simp [h1]) t

private lemma exists_Icc_mildSol (q : ℝ → ℝ) (hq : LocallyIntegrable q volume) (y₀ y₁ : ℝ)
    (N : ℕ) : ∃ z : ℝ → ℝ × ℝ, ContinuousOn z (Icc (-(N : ℝ)) N) ∧ z 0 = (y₀, y₁) ∧
      ∀ t ∈ Icc (-(N : ℝ)) N,
        z t = (y₀, y₁) + ∫ s in (0 : ℝ)..t, secondOrderVecField q s (z s) := by
  have hN0 : -(N : ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have h0N : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  let carFwd := isCaratheodoryLipschitzOn_secondOrder hq 0 N h0N
  let carBwd := isCaratheodoryLipschitzOn_secondOrder hq (-(N : ℝ)) 0 hN0
  let zFwd := carFwd.forwardSol (y₀, y₁)
  let zBwd := carBwd.backwardSol (y₀, y₁)
  let z : ℝ → ℝ × ℝ := fun t ↦ if t ≤ 0 then zBwd t else zFwd t
  have hz_cont : ContinuousOn z (Icc (-(N : ℝ)) N) := by
    have hsplit : Icc (-(N : ℝ)) N = Icc (-(N : ℝ)) 0 ∪ Icc 0 N := by
      ext t; simp only [mem_Icc, mem_union]; constructor
      · rintro ⟨h1, h2⟩
        rcases le_total t 0 with h | h
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨h, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans h0N⟩
        · exact ⟨hN0.trans h1, h2⟩
    rw [hsplit, continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc]
    refine ⟨?_, ?_⟩
    · exact (carBwd.continuousOn_backwardSol (y₀, y₁)).congr fun t ht ↦
        ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h
    · exact (carFwd.continuousOn_forwardSol (y₀, y₁)).congr fun t ht ↦ by
        rcases ht.1.eq_or_lt with h0 | hpos
        · subst h0
          change (if (0 : ℝ) ≤ 0 then zBwd 0 else zFwd 0) = zFwd 0
          rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
          change carBwd.backwardSol (y₀, y₁) 0 = carFwd.forwardSol (y₀, y₁) 0
          rw [carBwd.backwardSol_terminal, carFwd.forwardSol_initial]
        · exact ite_eq_right_iff.mpr fun h ↦ absurd hpos (not_lt.mpr h)
  have hz0 : z 0 = (y₀, y₁) := by
    change (if (0 : ℝ) ≤ 0 then zBwd 0 else zFwd 0) = (y₀, y₁)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
    exact carBwd.backwardSol_terminal (y₀, y₁)
  have hzeq : ∀ t ∈ Icc (-(N : ℝ)) N,
      z t = (y₀, y₁) + ∫ s in (0 : ℝ)..t, secondOrderVecField q s (z s) := by
    intro t ht
    rcases le_or_gt t 0 with hle | hgt
    · have ht_bwd : t ∈ Icc (-(N : ℝ)) 0 := ⟨ht.1, hle⟩
      have hb := carBwd.backwardSol_eq_sub_intervalIntegral (y₀, y₁) t ht_bwd
      have hcongr : ∫ s in t..0, secondOrderVecField q s (zBwd s) =
          ∫ s in t..0, secondOrderVecField q s (z s) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hle] at hs
          change secondOrderVecField q s (zBwd s) =
            secondOrderVecField q s (if s ≤ 0 then zBwd s else zFwd s)
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h]
      change (if t ≤ 0 then zBwd t else zFwd t) = _
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
      change carBwd.backwardSol (y₀, y₁) t = _
      rw [hb, hcongr, intervalIntegral.integral_symm, sub_neg_eq_add]
    · have ht_fwd : t ∈ Icc (0 : ℝ) N := ⟨hgt.le, ht.2⟩
      have hf := carFwd.forwardSol_eq_add_intervalIntegral (y₀, y₁) t ht_fwd
      have hcongr : ∫ s in (0 : ℝ)..t, secondOrderVecField q s (zFwd s) =
          ∫ s in (0 : ℝ)..t, secondOrderVecField q s (z s) :=
        intervalIntegral.integral_congr_ae <| by
          filter_upwards with s hs
          rw [uIoc_of_le hgt.le] at hs
          change secondOrderVecField q s (zFwd s) =
            secondOrderVecField q s (if s ≤ 0 then zBwd s else zFwd s)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd hs.1 (not_lt.mpr h)]
      change (if t ≤ 0 then zBwd t else zFwd t) = _
      rw [ite_eq_right_iff.mpr fun h ↦ absurd hgt (not_lt.mpr h)]
      change carFwd.forwardSol (y₀, y₁) t = _
      rw [hf, hcongr]
  exact ⟨z, hz_cont, hz0, hzeq⟩

private lemma exists_unique_Icc_mildSol_glue {q : ℝ → ℝ} (hq : LocallyIntegrable q volume)
    (y₀ y₁ : ℝ) (N : ℕ) :
    ∃! z : ℝ → ℝ × ℝ, ContinuousOn z (Icc (-(N : ℝ)) N) ∧
      (∀ t ∉ Icc (-(N : ℝ)) N, z t = 0) ∧ ∀ t ∈ Icc (-(N : ℝ)) N,
        z t = (y₀, y₁) + ∫ s in (0 : ℝ)..t, secondOrderVecField q s (z s) := by
  classical
  obtain ⟨z₀, hz₀_cont, _, hz₀_eq⟩ := exists_Icc_mildSol q hq y₀ y₁ N
  let z : ℝ → ℝ × ℝ := fun t ↦ if t ∈ Icc (-(N : ℝ)) N then z₀ t else 0
  have hz_cont : ContinuousOn z (Icc (-(N : ℝ)) N) :=
    hz₀_cont.congr fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h
  have hz_eq : ∀ t ∈ Icc (-(N : ℝ)) N,
      z t = (y₀, y₁) + ∫ s in (0 : ℝ)..t, secondOrderVecField q s (z s) := by
    intro t ht
    have hcongr : ∫ s in (0 : ℝ)..t, secondOrderVecField q s (z s) =
        ∫ s in (0 : ℝ)..t, secondOrderVecField q s (z₀ s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs_mem : s ∈ Icc (-(N : ℝ)) N :=
        uIcc_subset_Icc ⟨by linarith [Nat.cast_nonneg (α := ℝ) N], Nat.cast_nonneg N⟩ ht hs
      dsimp only [z]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hs_mem h]
    change (if t ∈ Icc (-(N : ℝ)) N then z₀ t else 0) = _
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h, hz₀_eq t ht, hcongr]
  refine ⟨z, ⟨hz_cont, fun t ht ↦ ite_eq_right_iff.mpr fun h ↦ absurd h ht, hz_eq⟩,
    fun w ⟨hw_cont, hw_out, hw_eq⟩ ↦ funext fun t ↦ ?_⟩
  by_cases ht : t ∈ Icc (-(N : ℝ)) N
  · exact eqOn_secondOrder_symm_Icc hq hw_cont hz_cont hw_eq hz_eq ht
  · rw [hw_out t ht]
    change (0 : ℝ × ℝ) = if t ∈ Icc (-(N : ℝ)) N then z₀ t else 0
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht]

private noncomputable def localMildZ (q : ℝ → ℝ) (hq : LocallyIntegrable q volume)
    (y₀ y₁ : ℝ) (N : ℕ) : ℝ → ℝ × ℝ :=
  Classical.choose (exists_unique_Icc_mildSol_glue hq y₀ y₁ N).exists

private lemma localMildZ_spec {q : ℝ → ℝ} (hq : LocallyIntegrable q volume) (y₀ y₁ : ℝ) (N : ℕ) :
    ContinuousOn (localMildZ q hq y₀ y₁ N) (Icc (-(N : ℝ)) N) ∧
    (∀ t ∉ Icc (-(N : ℝ)) N, localMildZ q hq y₀ y₁ N t = 0) ∧
    ∀ t ∈ Icc (-(N : ℝ)) N,
      localMildZ q hq y₀ y₁ N t =
        (y₀, y₁) + ∫ s in (0 : ℝ)..t, secondOrderVecField q s (localMildZ q hq y₀ y₁ N s) :=
  Classical.choose_spec (exists_unique_Icc_mildSol_glue hq y₀ y₁ N).exists

private lemma localMildZ_agree {q : ℝ → ℝ} (hq : LocallyIntegrable q volume) (y₀ y₁ : ℝ)
    {M N : ℕ} (hMN : M ≤ N) {t : ℝ} (ht : t ∈ Icc (-(M : ℝ)) M) :
    localMildZ q hq y₀ y₁ M t = localMildZ q hq y₀ y₁ N t := by
  classical
  have hMleN : (M : ℝ) ≤ N := Nat.cast_le.mpr hMN
  have hsub : Icc (-(M : ℝ)) M ⊆ Icc (-(N : ℝ)) N := Icc_subset_Icc (by linarith) hMleN
  let u : ℝ → ℝ × ℝ := fun r ↦ if r ∈ Icc (-(M : ℝ)) M then localMildZ q hq y₀ y₁ N r else 0
  have hN := localMildZ_spec hq y₀ y₁ N
  have hu_prop : ContinuousOn u (Icc (-(M : ℝ)) M) ∧
      (∀ r ∉ Icc (-(M : ℝ)) M, u r = 0) ∧
      ∀ r ∈ Icc (-(M : ℝ)) M,
        u r = (y₀, y₁) + ∫ s in (0 : ℝ)..r, secondOrderVecField q s (u s) := by
    refine ⟨(hN.1.mono hsub).congr (fun _ hr ↦ ite_eq_left_iff.mpr fun h ↦ absurd hr h),
      fun _ hr ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hr, fun r hr ↦ ?_⟩
    have hcongr : ∫ s in (0 : ℝ)..r, secondOrderVecField q s (u s) =
        ∫ s in (0 : ℝ)..r, secondOrderVecField q s (localMildZ q hq y₀ y₁ N s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        have hs_M : s ∈ Icc (-(M : ℝ)) M :=
          uIcc_subset_Icc ⟨by linarith [Nat.cast_nonneg (α := ℝ) M], Nat.cast_nonneg M⟩ hr hs
        dsimp only [u]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hs_M h]
    dsimp only [u]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h, hN.2.2 r (hsub hr), hcongr]
  have heq : localMildZ q hq y₀ y₁ M = u :=
    (exists_unique_Icc_mildSol_glue hq y₀ y₁ M).unique (localMildZ_spec hq y₀ y₁ M) hu_prop
  calc localMildZ q hq y₀ y₁ M t = u t := congrFun heq t
    _ = localMildZ q hq y₀ y₁ N t := ite_eq_left_iff.mpr fun h ↦ absurd ht h

private lemma localMildZ_integral_prod {q : ℝ → ℝ} (hq : LocallyIntegrable q volume)
    (y₀ y₁ : ℝ) (N : ℕ) {t : ℝ} (ht : t ∈ Icc (-(N : ℝ)) N) :
    ∫ s in (0 : ℝ)..t, secondOrderVecField q s (localMildZ q hq y₀ y₁ N s) =
      (∫ s in (0 : ℝ)..t, (localMildZ q hq y₀ y₁ N s).2,
        ∫ s in (0 : ℝ)..t, q s * (localMildZ q hq y₀ y₁ N s).1) := by
  have hN := localMildZ_spec hq y₀ y₁ N
  have hsub : uIcc (0 : ℝ) t ⊆ Icc (-(N : ℝ)) N :=
    uIcc_subset_Icc ⟨by linarith [Nat.cast_nonneg (α := ℝ) N], Nat.cast_nonneg N⟩ ht
  exact intervalIntegral_prodMk
    (((continuous_snd.comp_continuousOn hN.1).mono hsub).integrableOn_compact
      isCompact_uIcc |>.intervalIntegrable)
    (((hq.integrableOn_isCompact isCompact_Icc).mul_continuousOn
      (continuous_fst.comp_continuousOn hN.1)
      isCompact_Icc |>.mono_set hsub).intervalIntegrable)

/-- Global mild solution `secondOrderMildSol q y₀ y₁` of `y'' = q y` with initial data
`y(0) = y₀` and `y'(0) = y₁`, defined coherently from the unique stitched Carathéodory
solutions on `[-N, N]`. For non-locally-integrable `q`, defaults to `0`. -/
def secondOrderMildSol (q : ℝ → ℝ) (y₀ y₁ : ℝ) (t : ℝ) : ℝ := by
  classical
  exact if hq : LocallyIntegrable q volume then
    (localMildZ q hq y₀ y₁ (Nat.ceil |t| + 1) t).1
  else 0

private lemma mem_Icc_ceil_add_one (t : ℝ) :
    t ∈ Icc (-((Nat.ceil |t| + 1 : ℕ) : ℝ)) (Nat.ceil |t| + 1 : ℕ) := by
  have hle : |t| ≤ (Nat.ceil |t| : ℝ) + 1 := (Nat.le_ceil |t|).trans (by linarith)
  have hab := abs_le.mp hle
  exact ⟨by push_cast; linarith, by push_cast; linarith⟩

private lemma secondOrderMildSol_eq_localMildZ_fst {q : ℝ → ℝ} (hq : LocallyIntegrable q volume)
    (y₀ y₁ : ℝ) {N : ℕ} {t : ℝ} (ht : t ∈ Icc (-(N : ℝ)) N) :
    secondOrderMildSol q y₀ y₁ t = (localMildZ q hq y₀ y₁ N t).1 := by
  have hdef : secondOrderMildSol q y₀ y₁ t = (localMildZ q hq y₀ y₁ (Nat.ceil |t| + 1) t).1 := by
    classical
    unfold secondOrderMildSol
    split_ifs
    rfl
  rw [hdef]
  have h1 := localMildZ_agree hq y₀ y₁ (le_max_right N (Nat.ceil |t| + 1)) (mem_Icc_ceil_add_one t)
  have h2 := localMildZ_agree hq y₀ y₁ (le_max_left N (Nat.ceil |t| + 1)) ht
  exact congrArg Prod.fst (h1.trans h2.symm)

private lemma secondOrderMildZ_snd_agree {q : ℝ → ℝ} (hq : LocallyIntegrable q volume)
    (y₀ y₁ : ℝ) {N : ℕ} {t : ℝ} (ht : t ∈ Icc (-(N : ℝ)) N) :
    (localMildZ q hq y₀ y₁ (Nat.ceil |t| + 1) t).2 = (localMildZ q hq y₀ y₁ N t).2 := by
  have h1 := localMildZ_agree hq y₀ y₁ (le_max_right N (Nat.ceil |t| + 1)) (mem_Icc_ceil_add_one t)
  have h2 := localMildZ_agree hq y₀ y₁ (le_max_left N (Nat.ceil |t| + 1)) ht
  exact congrArg Prod.snd (h1.trans h2.symm)

/-- Global mild-solution verification for `ODE.secondOrderMildSol`: when `q ∈ L¹_{loc}(ℝ)`,
`y := secondOrderMildSol q y₀ y₁` satisfies `IsSecondOrderMildSol q y`. -/
theorem isSecondOrderMildSol_secondOrderMildSol {q : ℝ → ℝ} (hq : LocallyIntegrable q volume)
    (y₀ y₁ : ℝ) : IsSecondOrderMildSol q (secondOrderMildSol q y₀ y₁) := by
  let y := secondOrderMildSol q y₀ y₁
  let v : ℝ → ℝ := fun t ↦ (localMildZ q hq y₀ y₁ (Nat.ceil |t| + 1) t).2
  have hv_eq : ∀ {N : ℕ} {t : ℝ}, t ∈ Icc (-(N : ℝ)) N →
      v t = (localMildZ q hq y₀ y₁ N t).2 := fun ht ↦ secondOrderMildZ_snd_agree hq y₀ y₁ ht
  have hcont_of : ∀ f : ℝ → ℝ, (∀ N : ℕ, ContinuousOn f (Icc (-(N : ℝ)) N)) → Continuous f :=
    fun f hf ↦ continuous_iff_continuousAt.mpr fun t ↦ by
      let N := Nat.ceil |t| + 2
      have hle : |t| < (N : ℝ) := (Nat.le_ceil |t|).trans_lt (by push_cast [N]; linarith)
      exact (hf N).continuousAt (Icc_mem_nhds (abs_lt.mp hle).1 (abs_lt.mp hle).2)
  have hy_cont : Continuous y := hcont_of y fun N ↦
    (continuous_fst.comp_continuousOn (localMildZ_spec hq y₀ y₁ N).1).congr
      fun _ hs ↦ secondOrderMildSol_eq_localMildZ_fst hq y₀ y₁ hs
  have hv_cont : Continuous v := hcont_of v fun N ↦
    (continuous_snd.comp_continuousOn (localMildZ_spec hq y₀ y₁ N).1).congr
      fun _ hs ↦ hv_eq hs
  have hy_int : ∀ t : ℝ, y t = y₀ + ∫ s in (0 : ℝ)..t, v s := fun t ↦ by
    let N := Nat.ceil |t| + 1
    have ht : t ∈ Icc (-(N : ℝ)) N := mem_Icc_ceil_add_one t
    have hcongr : ∫ s in (0 : ℝ)..t, v s = ∫ s in (0 : ℝ)..t, (localMildZ q hq y₀ y₁ N s).2 :=
      intervalIntegral.integral_congr fun s hs ↦
        hv_eq (uIcc_subset_Icc ⟨by linarith [Nat.cast_nonneg (α := ℝ) N], Nat.cast_nonneg N⟩ ht hs)
    have h1 := congrArg Prod.fst ((localMildZ_spec hq y₀ y₁ N).2.2 t ht)
    dsimp only [y]
    rw [secondOrderMildSol_eq_localMildZ_fst hq y₀ y₁ ht, hcongr, h1]
    exact congrArg (y₀ + ·) (congrArg Prod.fst (localMildZ_integral_prod hq y₀ y₁ N ht))
  have hqy_loc : LocallyIntegrable (fun t ↦ q t * y t) volume := hq.mul_continuous hy_cont
  have hv_int : ∀ t : ℝ, v t = y₁ + ∫ s in (0 : ℝ)..t, q s * y s := fun t ↦ by
    let N := Nat.ceil |t| + 1
    have ht : t ∈ Icc (-(N : ℝ)) N := mem_Icc_ceil_add_one t
    have hcongr : ∫ s in (0 : ℝ)..t, q s * y s =
        ∫ s in (0 : ℝ)..t, q s * (localMildZ q hq y₀ y₁ N s).1 :=
      intervalIntegral.integral_congr fun s hs ↦ by
        have hs_mem := uIcc_subset_Icc
          ⟨by linarith [Nat.cast_nonneg (α := ℝ) N], Nat.cast_nonneg N⟩ ht hs
        change q s * secondOrderMildSol q y₀ y₁ s = _
        rw [secondOrderMildSol_eq_localMildZ_fst hq y₀ y₁ hs_mem]
    have h2 := congrArg Prod.snd ((localMildZ_spec hq y₀ y₁ N).2.2 t ht)
    rw [hv_eq ht, hcongr, h2]
    exact congrArg (y₁ + ·) (congrArg Prod.snd (localMildZ_integral_prod hq y₀ y₁ N ht))
  have hy_deriv : ∀ t : ℝ, HasDerivAt y (v t) t := fun t ↦
    ((intervalIntegral.integral_hasDerivAt_right (hv_cont.intervalIntegrable 0 t)
      (hv_cont.aestronglyMeasurable.stronglyMeasurableAtFilter) hv_cont.continuousAt).const_add
        y₀).congr_of_eventuallyEq (Eventually.of_forall hy_int)
  have heq : deriv y = v := funext fun t ↦ (hy_deriv t).deriv
  have hc1 : ContDiff ℝ 1 y := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hy_deriv t).differentiableAt, heq ▸ hv_cont⟩
  refine ⟨hc1, hqy_loc, fun t ↦ ?_⟩
  rw [heq, hv_int t, hv_int 0, intervalIntegral.integral_same, add_zero]

/-- Initial value `secondOrderMildSol q y₀ y₁ 0 = y₀` when `q ∈ L¹_{loc}(ℝ)`. -/
@[simp, grind =]
theorem secondOrderMildSol_zero {q : ℝ → ℝ} (hq : LocallyIntegrable q volume) (y₀ y₁ : ℝ) :
    secondOrderMildSol q y₀ y₁ 0 = y₀ := by
  have h0 : (0 : ℝ) ∈ Icc (-(1 : ℕ) : ℝ) (1 : ℕ) := by norm_num
  rw [secondOrderMildSol_eq_localMildZ_fst hq y₀ y₁ h0]
  have hspec := (localMildZ_spec hq y₀ y₁ 1).2.2 0 h0
  simpa only [intervalIntegral.integral_same, add_zero] using congrArg Prod.fst hspec

/-- Initial derivative `deriv (secondOrderMildSol q y₀ y₁) 0 = y₁` when `q ∈ L¹_{loc}(ℝ)`. -/
@[simp, grind =]
theorem deriv_secondOrderMildSol_zero {q : ℝ → ℝ} (hq : LocallyIntegrable q volume) (y₀ y₁ : ℝ) :
    deriv (secondOrderMildSol q y₀ y₁) 0 = y₁ := by
  let y := secondOrderMildSol q y₀ y₁
  let N := 1
  have hN := localMildZ_spec hq y₀ y₁ N
  let v : ℝ → ℝ := fun t ↦ (localMildZ q hq y₀ y₁ N t).2
  have hv_cont : ContinuousOn v (Icc (-1 : ℝ) 1) := by
    change ContinuousOn (fun t ↦ (localMildZ q hq y₀ y₁ N t).2) (Icc (-1 : ℝ) 1)
    exact continuous_snd.comp_continuousOn (by simpa only [N, Nat.cast_one] using hN.1)
  have hy_int : ∀ t ∈ Ioo (-1 : ℝ) 1, y t = y₀ + ∫ s in (0 : ℝ)..t, v s := fun t ht ↦ by
    have ht' : t ∈ Icc (-(N : ℝ)) N := by
      simp only [N, Nat.cast_one, mem_Icc]; exact ⟨ht.1.le, ht.2.le⟩
    have hcongr : ∫ s in (0 : ℝ)..t, v s = ∫ s in (0 : ℝ)..t, (localMildZ q hq y₀ y₁ N s).2 :=
      intervalIntegral.integral_congr fun _ _ ↦ rfl
    change secondOrderMildSol q y₀ y₁ t = _
    rw [secondOrderMildSol_eq_localMildZ_fst hq y₀ y₁ ht', hcongr]
    have h1 := congrArg Prod.fst (hN.2.2 t ht')
    rw [h1, localMildZ_integral_prod hq y₀ y₁ N ht']
    rfl
  have hprim : HasDerivAt (fun t ↦ y₀ + ∫ s in (0 : ℝ)..t, v s) (v 0) 0 := by
    have hint_v : IntervalIntegrable v volume (-1) 1 := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
      exact hv_cont.integrableOn_Icc
    have hmeas_v : StronglyMeasurableAtFilter v (𝓝 (0 : ℝ)) volume :=
      (hv_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo 0
        ⟨by norm_num, by norm_num⟩
    have hsub : uIcc (0 : ℝ) 0 ⊆ uIcc (-1) 1 := uIcc_subset_uIcc
      (Icc_subset_uIcc ⟨by norm_num, by norm_num⟩) (Icc_subset_uIcc ⟨by norm_num, by norm_num⟩)
    exact (intervalIntegral.integral_hasDerivAt_right (hint_v.mono_set hsub) hmeas_v
      (hv_cont.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num)))).const_add y₀
  have hy0_deriv : HasDerivAt y (v 0) 0 :=
    hprim.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds (by norm_num) (by norm_num)) fun t ht ↦ hy_int t ht)
  have hv0 : v 0 = y₁ := by
    have hspec := hN.2.2 0 (by simp [N])
    simpa only [intervalIntegral.integral_same, add_zero] using congrArg Prod.snd hspec
  rw [hy0_deriv.deriv, hv0]

/-- Identification `y = secondOrderMildSol q (y 0) (deriv y 0)` for any global mild solution `y`.
-/
theorem eq_secondOrderMildSol {q y : ℝ → ℝ} (hq : LocallyIntegrable q volume)
    (hy : IsSecondOrderMildSol q y) (t : ℝ) :
    y t = secondOrderMildSol q (y 0) (deriv y 0) t :=
  eq_of_isSecondOrderMildSol_eq_at hq hy
    (isSecondOrderMildSol_secondOrderMildSol hq (y 0) (deriv y 0)) 0 (by simp [hq]) (by simp [hq]) t

end WellPosedness

/-! ### Wronskian constancy and two-dimensional basis decomposition -/

section WronskianBasis

private lemma ac_of_contDiff_Icc {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (a b : ℝ) :
    AbsolutelyContinuousOnInterval f a b := by
  obtain ⟨K, hK⟩ := (hf.contDiffOn : ContDiffOn ℝ 1 f (uIcc a b)).exists_lipschitzOnWith
    one_ne_zero (convex_uIcc a b) isCompact_uIcc
  exact hK.absolutelyContinuousOnInterval

/-- Constancy of the Wronskian `scalarWronskian u (deriv u) v (deriv v)` for any two mild
solutions `u, v` of `y'' = q y` on `ℝ`. -/
theorem scalarWronskian_eq_of_isSecondOrderMildSol {q u v : ℝ → ℝ}
    (hu : IsSecondOrderMildSol q u) (hv : IsSecondOrderMildSol q v) (t a : ℝ) :
    TauCeti.scalarWronskian u (deriv u) v (deriv v) t =
      TauCeti.scalarWronskian u (deriv u) v (deriv v) a := by
  let W : ℝ → ℝ := TauCeti.scalarWronskian u (deriv u) v (deriv v)
  have hAC : ∀ x y : ℝ, x ≤ y → AbsolutelyContinuousOnInterval W x y := fun x y hxy ↦ by
    have hu_ac := ac_of_contDiff_Icc hu.contDiff x y
    have hv_ac := ac_of_contDiff_Icc hv.contDiff x y
    have hdu_ac := hu.absolutelyContinuousOnInterval_deriv hxy
    have hdv_ac := hv.absolutelyContinuousOnInterval_deriv hxy
    have heq : W = fun r ↦ u r * deriv v r - deriv u r * v r := funext fun r ↦ by
      simp [W, TauCeti.scalarWronskian_apply]
    rw [heq]
    exact (hu_ac.mul hdv_ac).sub (hdu_ac.mul hv_ac)
  have hderiv : ∀ᵐ s ∂volume, HasDerivAt W 0 s := by
    filter_upwards [hu.ae_hasDerivAt_deriv, hv.ae_hasDerivAt_deriv] with s hdu hdv
    have hu_d := hu.hasDerivAt s
    have hv_d := hv.hasDerivAt s
    have heq : W = fun r ↦ u r * deriv v r - deriv u r * v r := funext fun r ↦ by
      simp [W, TauCeti.scalarWronskian_apply]
    rw [heq]
    exact ((hu_d.mul hdv).sub (hdu.mul hv_d)).congr_deriv (by ring)
  rcases le_total a t with hat | hta
  · have h := (hAC a t hat).integral_eq_sub_of_ae_hasDerivAt
      (hderiv.mono fun _ h _ ↦ h)
    simp only [intervalIntegral.integral_zero] at h
    linarith
  · have h := (hAC t a hta).integral_eq_sub_of_ae_hasDerivAt
      (hderiv.mono fun _ h _ ↦ h)
    simp only [intervalIntegral.integral_zero] at h
    linarith

/-- **2D basis representation for mild solutions of `y'' = q y`**: if `u, v` are mild solutions
with nonzero Wronskian `W := u(0) * v'(0) - u'(0) * v(0) ≠ 0`, then every mild solution `w` is a
linear combination `w t = c₁ * u t + c₂ * v t`. -/
theorem exists_eq_add_smul_of_isSecondOrderMildSol {q u v w : ℝ → ℝ}
    (hq : LocallyIntegrable q volume) (hu : IsSecondOrderMildSol q u)
    (hv : IsSecondOrderMildSol q v) (hw : IsSecondOrderMildSol q w)
    (hW : TauCeti.scalarWronskian u (deriv u) v (deriv v) 0 ≠ 0) :
    ∃ c₁ c₂ : ℝ, ∀ t : ℝ, w t = c₁ * u t + c₂ * v t := by
  let W : ℝ := TauCeti.scalarWronskian u (deriv u) v (deriv v) 0
  let c₁ : ℝ := (w 0 * deriv v 0 - deriv w 0 * v 0) / W
  let c₂ : ℝ := (u 0 * deriv w 0 - deriv u 0 * w 0) / W
  refine ⟨c₁, c₂, fun t ↦ ?_⟩
  have hcomb : IsSecondOrderMildSol q (c₁ • u + c₂ • v) :=
    isSecondOrderMildSol_add (isSecondOrderMildSol_smul c₁ hu) (isSecondOrderMildSol_smul c₂ hv)
  have hW_eq : W = u 0 * deriv v 0 - deriv u 0 * v 0 := by
    simp [W, TauCeti.scalarWronskian_apply]
  have hW' : W ≠ 0 := hW
  have h0 : w 0 = (c₁ • u + c₂ • v) 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, c₁, c₂]
    calc w 0 = (w 0 * (u 0 * deriv v 0 - deriv u 0 * v 0)) / W := by rw [← hW_eq]; field_simp
      _ = (w 0 * deriv v 0 - deriv w 0 * v 0) / W * u 0 +
            (u 0 * deriv w 0 - deriv u 0 * w 0) / W * v 0 := by ring
  have h1 : deriv w 0 = deriv (c₁ • u + c₂ • v) 0 := by
    have hd : deriv (c₁ • u + c₂ • v) 0 = c₁ * deriv u 0 + c₂ * deriv v 0 := by
      have hadd : (c₁ • u + c₂ • v) = (fun x ↦ c₁ * u x) + fun x ↦ c₂ * v x := by
        ext x; simp [smul_eq_mul]
      have hd1 : HasDerivAt (fun x ↦ c₁ * u x) (c₁ * deriv u 0) 0 :=
        ((hu.contDiff.differentiable one_ne_zero 0).hasDerivAt).const_mul c₁
      have hd2 : HasDerivAt (fun x ↦ c₂ * v x) (c₂ * deriv v 0) 0 :=
        ((hv.contDiff.differentiable one_ne_zero 0).hasDerivAt).const_mul c₂
      rw [hadd]
      exact (hd1.add hd2).deriv
    rw [hd]
    dsimp only [c₁, c₂]
    calc deriv w 0 = (deriv w 0 * (u 0 * deriv v 0 - deriv u 0 * v 0)) / W := by
          rw [← hW_eq]; field_simp
      _ = (w 0 * deriv v 0 - deriv w 0 * v 0) / W * deriv u 0 +
            (u 0 * deriv w 0 - deriv u 0 * w 0) / W * deriv v 0 := by ring
  exact eq_of_isSecondOrderMildSol_eq_at hq hw hcomb 0 h0 h1 t

end WronskianBasis

/-! ### Exponential comparison inequalities, positivity propagation, and Riccati quotient -/

section ComparisonAndRiccati

/-- **First-order exponential comparison (lower bound)**: if `z` is AC on `[a, b]` with
`HasDerivAt z (z' t) t` a.e. and `z'(t) ≥ k * z(t)` a.e. on `[a, b]`, then
`z b ≥ z a * Real.exp (k * (b - a))` (via `d/dt (exp(-k t) z(t)) ≥ 0`). -/
theorem mul_exp_le_of_mul_le_deriv {z z' : ℝ → ℝ} {a b k : ℝ} (hab : a ≤ b)
    (hz : AbsolutelyContinuousOnInterval z a b)
    (hz' : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt z (z' t) t)
    (hineq : ∀ᵐ t ∂volume.restrict (Icc a b), k * z t ≤ z' t) :
    z a * Real.exp (k * (b - a)) ≤ z b := by
  let Φ : ℝ → ℝ := fun t ↦ z t * Real.exp (-k * t)
  have hExp_ac : AbsolutelyContinuousOnInterval (fun t ↦ Real.exp (-k * t)) a b :=
    ac_of_contDiff_Icc (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)) a b
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ a b := hz.mul hExp_ac
  have hderiv : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt Φ ((z' t - k * z t) * Real.exp (-k * t)) t := by
    rw [uIoc_of_le hab]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hz'] with t ht hmem
    have hexp : HasDerivAt (fun s ↦ Real.exp (-k * s)) (-k * Real.exp (-k * t)) t :=
      (((hasDerivAt_id' t).const_mul (-k)).exp).congr_deriv (by ring)
    exact ((ht (Ioc_subset_Icc_self hmem)).mul hexp).congr_deriv (by ring)
  have hInt := hΦ_ac.integral_eq_sub_of_ae_hasDerivAt hderiv
  have hnonneg : 0 ≤ Φ b - Φ a := by
    rw [← hInt]
    refine intervalIntegral.integral_nonneg_of_ae_restrict hab ?_
    change ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ (z' t - k * z t) * Real.exp (-k * t)
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hineq] with t ht hmem
    exact mul_nonneg (sub_nonneg.mpr (ht hmem)) (Real.exp_nonneg _)
  have hΦ_le : z a * Real.exp (-k * a) ≤ z b * Real.exp (-k * b) := sub_nonneg.mp hnonneg
  have hmul := mul_le_mul_of_nonneg_right hΦ_le (Real.exp_nonneg (k * b))
  calc z a * Real.exp (k * (b - a))
      = (z a * Real.exp (-k * a)) * Real.exp (k * b) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ (z b * Real.exp (-k * b)) * Real.exp (k * b) := hmul
    _ = z b := by
        rw [mul_assoc, ← Real.exp_add, show -k * b + k * b = 0 by ring, Real.exp_zero, mul_one]

/-- **First-order exponential comparison (upper bound)**: if `z` is AC on `[a, b]` with
`HasDerivAt z (z' t) t` a.e. and `z'(t) ≤ k * z(t)` a.e. on `[a, b]`, then
`z b ≤ z a * Real.exp (k * (b - a))`. -/
theorem le_mul_exp_of_deriv_le_mul {z z' : ℝ → ℝ} {a b k : ℝ} (hab : a ≤ b)
    (hz : AbsolutelyContinuousOnInterval z a b)
    (hz' : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt z (z' t) t)
    (hineq : ∀ᵐ t ∂volume.restrict (Icc a b), z' t ≤ k * z t) :
    z b ≤ z a * Real.exp (k * (b - a)) := by
  have h := mul_exp_le_of_mul_le_deriv hab hz.neg
    (hz'.mono fun t ht ↦ ht.neg) (hineq.mono fun t ht ↦ by dsimp only [Pi.neg_apply]; linarith)
  simp only [Pi.neg_apply] at h
  linarith

/-- Lower exponential comparison for `c * exp(k (t - a)) ≤ z' + k * z` integrated from `a` to
`x`. -/
theorem add_exp_le_of_deriv_ge {z z' : ℝ → ℝ} {a x k c : ℝ} (hax : a ≤ x) (hk : 0 < k)
    (hz : AbsolutelyContinuousOnInterval z a x)
    (hz' : ∀ᵐ t ∂volume.restrict (Icc a x), HasDerivAt z (z' t) t)
    (hineq : ∀ᵐ t ∂volume.restrict (Icc a x), c * Real.exp (k * (t - a)) ≤ z' t + k * z t) :
    z a * Real.exp (-k * (x - a)) +
        c / (2 * k) * (Real.exp (k * (x - a)) - Real.exp (-k * (x - a))) ≤ z x := by
  let Φ : ℝ → ℝ := fun t ↦ Real.exp (k * t) * z t - c / (2 * k) * Real.exp (k * (2 * t - a))
  have hExp1 : AbsolutelyContinuousOnInterval (fun t ↦ Real.exp (k * t)) a x :=
    ac_of_contDiff_Icc (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)) a x
  have hExp2 : AbsolutelyContinuousOnInterval (fun t ↦ Real.exp (k * (2 * t - a))) a x :=
    ac_of_contDiff_Icc
      (Real.contDiff_exp.comp (contDiff_const.mul
        ((contDiff_const.mul contDiff_id).sub contDiff_const))) a x
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ a x :=
    (hExp1.mul hz).sub (hExp2.const_smul (c / (2 * k)))
  have hderiv : ∀ᵐ t, t ∈ uIoc a x →
      HasDerivAt Φ (Real.exp (k * t) * (z' t + k * z t - c * Real.exp (k * (t - a)))) t := by
    rw [uIoc_of_le hax]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hz'] with t ht hmem
    have he1 : HasDerivAt (fun s ↦ Real.exp (k * s)) (k * Real.exp (k * t)) t :=
      (((hasDerivAt_id' t).const_mul k).exp).congr_deriv (by ring)
    have he2 : HasDerivAt (fun s ↦ Real.exp (k * (2 * s - a)))
        (2 * k * Real.exp (k * (2 * t - a))) t := by
      have hlin : HasDerivAt (fun s ↦ k * (2 * s - a)) (2 * k) t :=
        ((((hasDerivAt_id' t).const_mul 2).sub_const a).const_mul k).congr_deriv (by ring)
      exact (hlin.exp).congr_deriv (by ring)
    have hdiff := (he1.mul (ht (Ioc_subset_Icc_self hmem))).sub (he2.const_mul (c / (2 * k)))
    refine hdiff.congr_deriv ?_
    have hk_ne : k ≠ 0 := hk.ne'
    have hexp : Real.exp (k * (2 * t - a)) = Real.exp (k * t) * Real.exp (k * (t - a)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp2 : Real.exp (k * (t * 2 - a)) = Real.exp (k * (2 * t - a)) := by ring_nf
    field_simp [hk_ne]
    rw [hexp2, hexp]; ring
  have hInt := hΦ_ac.integral_eq_sub_of_ae_hasDerivAt hderiv
  have hnonneg : 0 ≤ Φ x - Φ a := by
    rw [← hInt]
    refine intervalIntegral.integral_nonneg_of_ae_restrict hax ?_
    change ∀ᵐ t ∂volume.restrict (Icc a x),
      0 ≤ Real.exp (k * t) * (z' t + k * z t - c * Real.exp (k * (t - a)))
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hineq] with t ht hmem
    exact mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr (ht hmem))
  have hΦ_le : Φ a ≤ Φ x := sub_nonneg.mp hnonneg
  have hmul := mul_le_mul_of_nonneg_left hΦ_le (Real.exp_nonneg (-k * x))
  have hsimpL : Real.exp (-k * x) * Φ a =
      z a * Real.exp (-k * (x - a)) - c / (2 * k) * Real.exp (-k * (x - a)) := by
    simp only [Φ, mul_sub]
    have h1 : Real.exp (-k * x) * (Real.exp (k * a) * z a) = z a * Real.exp (-k * (x - a)) := by
      rw [mul_comm (Real.exp (k * a)) (z a), ← mul_assoc, mul_comm (Real.exp (-k * x)) (z a),
        mul_assoc, ← Real.exp_add]; congr 2; ring
    have h2 : Real.exp (-k * x) * (c / (2 * k) * Real.exp (k * (2 * a - a))) =
        c / (2 * k) * Real.exp (-k * (x - a)) := by
      rw [mul_comm (c / (2 * k)), ← mul_assoc, ← Real.exp_add,
        mul_comm _ (c / (2 * k))]; congr 2; ring
    have h3 : z a * Real.exp (-k * x - -k * a) - c / (2 * k) * Real.exp (-k * x - -k * a) =
        z a * Real.exp (-k * (x - a)) - c / (2 * k) * Real.exp (-k * (x - a)) := by ring_nf
    rw [show Real.exp (-k * x) * (c / (2 * k) * Real.exp (k * (2 * a) - k * a)) =
        Real.exp (-k * x) * (c / (2 * k) * Real.exp (k * (2 * a - a))) by ring_nf, h1, h2, h3]
  have hsimpR : Real.exp (-k * x) * Φ x = z x - c / (2 * k) * Real.exp (k * (x - a)) := by
    simp only [Φ, mul_sub]
    have h1 : Real.exp (-k * x) * (Real.exp (k * x) * z x) = z x := by
      rw [← mul_assoc, ← Real.exp_add, show -k * x + k * x = 0 by ring, Real.exp_zero, one_mul]
    have h2 : Real.exp (-k * x) * (c / (2 * k) * Real.exp (k * (2 * x - a))) =
        c / (2 * k) * Real.exp (k * (x - a)) := by
      rw [mul_comm (c / (2 * k)), ← mul_assoc, ← Real.exp_add,
        mul_comm _ (c / (2 * k))]; congr 2; ring
    have h3 : z x - c / (2 * k) * Real.exp (k * x - k * a) =
        z x - c / (2 * k) * Real.exp (k * (x - a)) := by ring_nf
    rw [show Real.exp (-k * x) * (c / (2 * k) * Real.exp (k * (2 * x) - k * a)) =
        Real.exp (-k * x) * (c / (2 * k) * Real.exp (k * (2 * x - a))) by ring_nf, h1, h2, h3]
  rw [hsimpL, hsimpR] at hmul
  linarith [show c / (2 * k) * (Real.exp (k * (x - a)) - Real.exp (-k * (x - a))) =
    c / (2 * k) * Real.exp (k * (x - a)) - c / (2 * k) * Real.exp (-k * (x - a)) by ring]

/-- Upper exponential comparison for `z' + k * z ≤ c * exp(k (t - a))`. -/
theorem le_add_exp_of_deriv_le {z z' : ℝ → ℝ} {a x k c : ℝ} (hax : a ≤ x) (hk : 0 < k)
    (hz : AbsolutelyContinuousOnInterval z a x)
    (hz' : ∀ᵐ t ∂volume.restrict (Icc a x), HasDerivAt z (z' t) t)
    (hineq : ∀ᵐ t ∂volume.restrict (Icc a x), z' t + k * z t ≤ c * Real.exp (k * (t - a))) :
    z x ≤ z a * Real.exp (-k * (x - a)) +
      c / (2 * k) * (Real.exp (k * (x - a)) - Real.exp (-k * (x - a))) := by
  have hineq' : ∀ᵐ t ∂volume.restrict (Icc a x),
      (-c) * Real.exp (k * (t - a)) ≤ (-z') t + k * (-z) t :=
    hineq.mono fun t ht ↦ by dsimp only [Pi.neg_apply]; linarith
  have h := add_exp_le_of_deriv_ge hax hk hz.neg (hz'.mono fun t ht ↦ ht.neg) hineq'
  simp only [Pi.neg_apply] at h
  have hdiv : (-c) / (2 * k) = -(c / (2 * k)) := neg_div (2 * k) c
  rw [hdiv] at h
  linarith

/-- Positivity and monotonicity propagation for mild solutions of `y'' = q y` on `[0, ∞)`:
if `q ≥ 0` a.e., `y(0) > 0`, and `y'(0) ≥ 0`, then `y(t) ≥ y(0) > 0` and `y'(t) ≥ y'(0) ≥ 0`
for all `t ≥ 0`. -/
theorem isSecondOrderMildSol_pos_of_nonneg_of_initial_pos {q y : ℝ → ℝ}
    (hq : ∀ᵐ t ∂volume, 0 ≤ q t) (hy : IsSecondOrderMildSol q y)
    (hy0 : 0 < y 0) (hdy0 : 0 ≤ deriv y 0) :
    ∀ t : ℝ, 0 ≤ t → y 0 ≤ y t ∧ 0 < y t ∧ deriv y 0 ≤ deriv y t := by
  have hpos : ∀ t : ℝ, 0 ≤ t → 0 < y t := by
    intro t ht
    by_contra hle
    push Not at hle
    let S := {s ∈ Icc 0 t | y s ≤ 0}
    have hS_ne : S.Nonempty := ⟨t, ⟨ht, le_rfl⟩, hle⟩
    have hS_closed : IsClosed S :=
      isClosed_Icc.inter (isClosed_le hy.continuous continuous_const)
    let t₀ := sInf S
    have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne ⟨0, fun s hs ↦ hs.1.1⟩
    have ht₀_min : ∀ s ∈ S, t₀ ≤ s := fun s hs ↦ csInf_le ⟨0, fun r hr ↦ hr.1.1⟩ hs
    have ht₀_pos : 0 < t₀ := by
      rcases ht₀_mem.1.1.eq_or_lt with h0 | hpos
      · have hy_t₀ : y t₀ ≤ 0 := ht₀_mem.2
        rw [← h0] at hy_t₀
        linarith
      · exact hpos
    have hlt_t₀ : ∀ s ∈ Ico 0 t₀, 0 < y s := fun s hs ↦ by
      by_contra hns
      push Not at hns
      have hsS : s ∈ S := ⟨⟨hs.1, hs.2.le.trans ht₀_mem.1.2⟩, hns⟩
      exact (ht₀_min s hsS).not_gt hs.2
    have hdy_nonneg : ∀ s ∈ Icc 0 t₀, 0 ≤ deriv y s := fun s hs ↦ by
      rw [hy.deriv_eq_add_intervalIntegral s]
      refine add_nonneg hdy0 (intervalIntegral.integral_nonneg_of_ae_restrict hs.1 ?_)
      change ∀ᵐ r ∂volume.restrict (Icc 0 s), 0 ≤ q r * y r
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hq] with r hr hrm
      rcases (hrm.2.trans hs.2).eq_or_lt with rfl | hr_lt
      · have hy_t₀_zero : y t₀ = 0 := by
          have : 0 ≤ y t₀ := by
            by_contra hlt_neg
            push Not at hlt_neg
            have hcont := hy.continuous.continuousAt (x := t₀)
            obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (-(y t₀) / 2)
              (by linarith)
            let r' := max 0 (t₀ - δ / 2)
            have hr'_lt : r' < t₀ := max_lt ht₀_pos (by linarith)
            have hr'_mem : r' ∈ Ico 0 t₀ := ⟨le_max_left _ _, hr'_lt⟩
            have hdist : dist r' t₀ < δ := by
              rw [Real.dist_eq, abs_lt]
              exact ⟨by linarith [le_max_right 0 (t₀ - δ / 2)], by linarith⟩
            have hy_r' : y r' < 0 := by
              have := abs_lt.mp (by simpa only [Real.dist_eq] using hδ hdist)
              linarith
            linarith [hlt_t₀ r' hr'_mem]
          linarith [ht₀_mem.2]
        rw [hy_t₀_zero, mul_zero]
      · exact mul_nonneg hr (hlt_t₀ r ⟨hrm.1, hr_lt⟩).le
    have hy_mono : y 0 ≤ y t₀ := by
      have hftc := intervalIntegral.integral_deriv_eq_sub
        (fun s _ ↦ (hy.contDiff.differentiable one_ne_zero) s)
        (hy.continuous_deriv.intervalIntegrable 0 t₀)
      have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t₀, deriv y s :=
        intervalIntegral.integral_nonneg_of_ae_restrict ht₀_pos.le
          ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hdy_nonneg))
      linarith
    linarith [ht₀_mem.2]
  intro t ht
  have hdy : deriv y 0 ≤ deriv y t := by
    rw [hy.deriv_eq_add_intervalIntegral t]
    refine le_add_of_nonneg_right (intervalIntegral.integral_nonneg_of_ae_restrict ht ?_)
    change ∀ᵐ r ∂volume.restrict (Icc 0 t), 0 ≤ q r * y r
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hq] with r hr hrm
    exact mul_nonneg hr (hpos r hrm.1).le
  have hdy_all : ∀ s ∈ Icc 0 t, 0 ≤ deriv y s := fun s hs ↦ by
    rw [hy.deriv_eq_add_intervalIntegral s]
    refine add_nonneg hdy0 (intervalIntegral.integral_nonneg_of_ae_restrict hs.1 ?_)
    change ∀ᵐ r ∂volume.restrict (Icc 0 s), 0 ≤ q r * y r
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hq] with r hr hrm
    exact mul_nonneg hr (hpos r hrm.1).le
  have hy_mono : y 0 ≤ y t := by
    have hftc := intervalIntegral.integral_deriv_eq_sub
      (fun s _ ↦ (hy.contDiff.differentiable one_ne_zero) s)
      (hy.continuous_deriv.intervalIntegrable 0 t)
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, deriv y s :=
      intervalIntegral.integral_nonneg_of_ae_restrict ht
        ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hdy_all))
    linarith
  exact ⟨hy_mono, hpos t ht, hdy⟩

/-- Logarithmic-derivative regularity: for a positive mild solution `y` of `y'' = q y` with
`q ∈ L^\infty_{loc}(ℝ)`, `deriv y / y` belongs to `W^{1,\infty}_{loc}(ℝ)`. -/
theorem memWkpLocReal_one_deriv_div_of_isSecondOrderMildSol {q y : ℝ → ℝ}
    (hy : IsSecondOrderMildSol q y) (hq : TauCeti.MemLpLocReal ⊤ univ q)
    (hy_pos : ∀ t : ℝ, 0 < y t) :
    TauCeti.MemWkpLocReal ⊤ univ 1 (fun t ↦ deriv y t / y t) := by
  have hdy_wkp : TauCeti.MemWkpLocReal ⊤ univ 1 (deriv y) :=
    TauCeti.memWkpLocReal_one_univ_of_absolutelyContinuousOnInterval
      (fun a b hab ↦ hy.absolutelyContinuousOnInterval_deriv hab)
      (hq.mul hy.continuous.continuousOn.memLpLocReal) hy.ae_hasDerivAt_deriv
  exact hdy_wkp.div_top_one hy.continuous_deriv
    ((hy.memWkpLocReal_two hq).of_succ) hy.continuous fun t ↦ (hy_pos t).ne'

end ComparisonAndRiccati

/-! ### Nontrivial witnesses -/

section Witnesses

/-- `Real.exp` is a global mild solution of `y'' = 1 * y` on `ℝ`. -/
theorem isSecondOrderMildSol_const_one_exp :
    IsSecondOrderMildSol (fun _ ↦ (1 : ℝ)) Real.exp := by
  have hderiv : deriv Real.exp = Real.exp := by
    ext t; exact Real.hasDerivAt_exp t |>.deriv
  refine ⟨Real.contDiff_exp.of_le le_top, by
    simpa only [one_mul] using Real.continuous_exp.locallyIntegrable, fun t ↦ ?_⟩
  simp only [hderiv, Real.exp_zero, one_mul]
  have h := _root_.integral_exp (a := (0 : ℝ)) (b := t)
  rw [Real.exp_zero] at h
  linarith

/-- `t ↦ Real.exp (-t)` is a global mild solution of `y'' = 1 * y` on `ℝ`. -/
theorem isSecondOrderMildSol_const_one_neg_exp :
    IsSecondOrderMildSol (fun _ ↦ (1 : ℝ)) (fun t ↦ Real.exp (-t)) := by
  have hc1 : ContDiff ℝ 1 (fun t : ℝ ↦ Real.exp (-t)) :=
    (Real.contDiff_exp.comp contDiff_neg).of_le le_top
  have hd_fun : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ -Real.exp (-s)) (1 * Real.exp (-t)) t := fun t ↦
    ((hasDerivAt_neg t).exp.neg).congr_deriv (by ring)
  have hderiv : deriv (fun t : ℝ ↦ Real.exp (-t)) = fun t ↦ -Real.exp (-t) := funext fun t ↦
    (((hasDerivAt_neg t).exp).congr_deriv (by ring)).deriv
  refine ⟨hc1, by simpa only [one_mul] using hc1.continuous.locallyIntegrable, fun t ↦ ?_⟩
  rw [hderiv]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd_fun s)
    ((Continuous.intervalIntegrable (by fun_prop)) 0 t)
  simp only [neg_zero, Real.exp_zero] at hftc ⊢
  linarith

/-- The exponential fundamental pair `(exp, exp (-·))` has constant nonzero Wronskian `-2`. -/
theorem scalarWronskian_exp_neg_exp (t : ℝ) :
    TauCeti.scalarWronskian Real.exp (deriv Real.exp)
      (fun s ↦ Real.exp (-s)) (deriv (fun s ↦ Real.exp (-s))) t = -2 := by
  have hw := scalarWronskian_eq_of_isSecondOrderMildSol isSecondOrderMildSol_const_one_exp
    isSecondOrderMildSol_const_one_neg_exp t 0
  have h1 : deriv Real.exp 0 = 1 := by simp
  have h2 : deriv (fun s : ℝ ↦ Real.exp (-s)) 0 = -1 := by
    simpa only [neg_zero, Real.exp_zero, mul_neg, mul_one] using
      ((hasDerivAt_neg (0 : ℝ)).exp).deriv
  rw [hw]
  simp only [TauCeti.scalarWronskian_apply, Real.exp_zero, neg_zero, h1, h2]
  norm_num

end Witnesses

end ODE

end
