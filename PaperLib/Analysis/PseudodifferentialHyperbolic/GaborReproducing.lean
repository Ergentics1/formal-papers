/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the LICENSE file.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.GaborBounds
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Gabor Reproducing Formula and Uniform Gaussian Wigner Derivative Bounds

This file establishes Gabor matrix-element representations, uniform-in-`τ ∈ [0, 1]` derivative
bounds on the Gaussian Wigner window, and the Gabor reproducing identities for `wignerTau τ`
and `quadTau τ`:

1. Universal phase-space shift identity `wignerTau_schwartzTranslateMod_left`, reducing matrix
   elements `Q_τ(f; g_w, g_{w'})` to Fourier transforms of `z ↦ f(z + c) * W_τ(φ₀, φ₀) z`.
2. Uniform-in-`τ ∈ [0, 1]` decay and `L¹` bounds on `iteratedFDeriv ℝ k (W_τ(φ₀, φ₀))`.
3. Pointwise Gabor inversion `u x = ∫ V u w * g_w x dw` and the Gabor reproducing identity for
   `wignerTau τ` and `quadTau τ`.
-/

public section

open MeasureTheory Complex Real Filter Topology GaussianFourier
open scoped FourierTransform ContDiff RealInnerProductSpace InnerProductSpace SchwartzMap
  NNReal ENNReal

namespace TauCeti.Symbol

/-! ### Section 1: Universal Shift Identity and Matrix Elements -/

section ShiftIdentity

private theorem gaborAtom_eq_translateMod {n : ℕ} (w : CoordinateSpace (n + n)) :
    gaborAtom w = schwartzTranslateMod w (gaborWindow n) := by
  ext x
  rw [gaborAtom_apply, schwartzTranslateMod_apply]

theorem wignerTau_smul_left {n : ℕ} (τ : ℝ) (c : ℂ) (u v : 𝓢(CoordinateSpace n, ℂ))
    (z : CoordinateSpace (n + n)) :
    wignerTau τ (c • u) v z = c * wignerTau τ u v z := by
  rw [wignerTau_def, wignerTau_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  simp only [smul_apply, smul_eq_mul]
  ring

theorem quadTau_smul_left {n : ℕ} (τ : ℝ) (c : ℂ) (f : CoordinateSpace (n + n) → ℂ)
    (u v : 𝓢(CoordinateSpace n, ℂ)) :
    quadTau τ f (c • u) v = c * quadTau τ f u v := by
  rw [quadTau_def, quadTau_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [wignerTau_smul_left]
  ring

/-- Universal phase-space shift identity for `wignerTau τ (U_h u) v`: shifting `z` by
`((1 - τ) h_x, τ h_ζ)` pulls out `𝐞((1 - τ) ⟪h_x, h_ζ⟫) · 𝐞(-⟪z, J h⟫)`. -/
theorem wignerTau_schwartzTranslateMod_left {n : ℕ} (τ : ℝ)
    (h : CoordinateSpace (n + n)) (u v : 𝓢(CoordinateSpace n, ℂ))
    (z : CoordinateSpace (n + n)) :
    wignerTau τ (schwartzTranslateMod h u) v
        (z + phaseJoin n ((1 - τ) • phaseFst h, τ • phaseSnd h)) =
      (𝐞 ((1 - τ) * ⟪phaseFst h, phaseSnd h⟫) : ℂ) *
        (𝐞 (-⟪z, sympJ n h⟫) : ℂ) * wignerTau τ u v z := by
  set s₀ := phaseJoin n ((1 - τ) • phaseFst h, τ • phaseSnd h)
  rw [wignerTau_def, wignerTau_def]
  have hshift := MeasureTheory.integral_add_right_eq_self
    (μ := (volume : Measure (CoordinateSpace n)))
    (fun t : CoordinateSpace n ↦
      (𝐞 (-⟪t, phaseSnd (z + s₀)⟫) : ℂ) *
        (schwartzTranslateMod h u (phaseFst (z + s₀) + τ • t) *
        starRingEnd ℂ (v (phaseFst (z + s₀) - (1 - τ) • t))))
    (phaseFst h)
  rw [← hshift, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  dsimp only [s₀]
  simp only [phaseFst_add, phaseSnd_add, phaseFst_phaseJoin, phaseSnd_phaseJoin,
    schwartzTranslateMod_apply]
  have hx1 : phaseFst z + (1 - τ) • phaseFst h + τ • (s + phaseFst h) - phaseFst h =
      phaseFst z + τ • s := by module
  have hx2 : phaseFst z + (1 - τ) • phaseFst h - (1 - τ) • (s + phaseFst h) =
      phaseFst z - (1 - τ) • s := by module
  rw [hx1, hx2]
  set p := phaseFst z + (1 - τ) • phaseFst h + τ • (s + phaseFst h)
  have hchar : (𝐞 (-⟪s + phaseFst h, phaseSnd z + τ • phaseSnd h⟫) : ℂ) *
      (𝐞 (⟪p, phaseSnd h⟫) : ℂ) =
      (𝐞 ((1 - τ) * ⟪phaseFst h, phaseSnd h⟫) : ℂ) * (𝐞 (-⟪z, sympJ n h⟫) : ℂ) *
        (𝐞 (-⟪s, phaseSnd z⟫) : ℂ) := by
    rw [← Circle.coe_mul, ← Circle.coe_mul, ← Circle.coe_mul,
      ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 2
    rw [phaseJoin_inner z (sympJ n h), phaseFst_sympJ, phaseSnd_sympJ, inner_neg_right]
    simp only [p, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial]
    rw [real_inner_comm (phaseSnd z) (phaseFst h)]
    ring
  calc (𝐞 (-⟪s + phaseFst h, phaseSnd z + τ • phaseSnd h⟫) : ℂ) *
        ((𝐞 (⟪p, phaseSnd h⟫) : ℂ) * u (phaseFst z + τ • s) *
          starRingEnd ℂ (v (phaseFst z - (1 - τ) • s)))
      = ((𝐞 (-⟪s + phaseFst h, phaseSnd z + τ • phaseSnd h⟫) : ℂ) *
          (𝐞 (⟪p, phaseSnd h⟫) : ℂ)) *
        (u (phaseFst z + τ • s) * starRingEnd ℂ (v (phaseFst z - (1 - τ) • s))) := by ring
    _ = _ := by rw [hchar]; ring

theorem gaborAtom_eq_smul_schwartzTranslateMod {n : ℕ}
    (w w' : CoordinateSpace (n + n)) :
    gaborAtom w =
      (𝐞 (⟪phaseFst w', phaseSnd (w - w')⟫) : ℂ) •
        schwartzTranslateMod w' (gaborAtom (w - w')) := by
  ext x
  simp only [gaborAtom_apply, smul_apply, schwartzTranslateMod_apply, smul_eq_mul,
    phaseFst_sub, phaseSnd_sub]
  have hx : x - phaseFst w' - (phaseFst w - phaseFst w') = x - phaseFst w := by module
  rw [hx]
  have hchar : (𝐞 (⟪phaseFst w', phaseSnd w - phaseSnd w'⟫) : ℂ) *
      (𝐞 (⟪x, phaseSnd w'⟫) : ℂ) *
      (𝐞 (⟪x - phaseFst w', phaseSnd w - phaseSnd w'⟫) : ℂ) =
      (𝐞 (⟪x, phaseSnd w⟫) : ℂ) := by
    rw [← Circle.coe_mul, ← Circle.coe_mul,
      ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 2
    simp only [inner_sub_left, inner_sub_right]
    ring
  calc (𝐞 (⟪x, phaseSnd w⟫) : ℂ) * gaborWindow n (x - phaseFst w)
      = ((𝐞 (⟪phaseFst w', phaseSnd w - phaseSnd w'⟫) : ℂ) *
          (𝐞 (⟪x, phaseSnd w'⟫) : ℂ) *
          (𝐞 (⟪x - phaseFst w', phaseSnd w - phaseSnd w'⟫) : ℂ)) *
        gaborWindow n (x - phaseFst w) := by rw [hchar]
    _ = _ := by ring

/-- Exact cross-Wigner formula for two Gabor atoms `g_w`, `g_{w'}`. -/
theorem wignerTau_gaborAtom_eq {n : ℕ} (τ : ℝ)
    (w w' z : CoordinateSpace (n + n)) :
    wignerTau τ (gaborAtom w) (gaborAtom w') z =
      (𝐞 (⟪phaseFst w', phaseSnd (w - w')⟫) : ℂ) *
        ((𝐞 ((1 - τ) * ⟪phaseFst (w - w'), phaseSnd (w - w')⟫) : ℂ) *
          (𝐞 (-⟪z - w' - phaseJoin n ((1 - τ) • phaseFst (w - w'),
            τ • phaseSnd (w - w')), sympJ n (w - w')⟫) : ℂ) *
          wignerTau τ (gaborWindow n) (gaborWindow n)
            (z - w' - phaseJoin n ((1 - τ) • phaseFst (w - w'),
              τ • phaseSnd (w - w')))) := by
  set h := w - w'
  set s := phaseJoin n ((1 - τ) • phaseFst h, τ • phaseSnd h)
  have h1 : wignerTau τ (gaborAtom w) (gaborAtom w') z =
      (𝐞 (⟪phaseFst w', phaseSnd h⟫) : ℂ) *
        wignerTau τ (gaborAtom h) (gaborWindow n) (z - w') := by
    conv_lhs => rw [gaborAtom_eq_smul_schwartzTranslateMod w w', gaborAtom_eq_translateMod w']
    rw [wignerTau_smul_left, wignerTau_schwartzTranslateMod]
  have h2 := wignerTau_schwartzTranslateMod_left τ h (gaborWindow n) (gaborWindow n)
    (z - w' - s)
  rw [h1, gaborAtom_eq_translateMod]
  simpa [s, sub_add_cancel] using congrArg
    ((𝐞 (⟪phaseFst w', phaseSnd h⟫) : ℂ) * ·) h2

/-- Joint continuity of `(z, (w, w')) ↦ W_τ(g_w, g_{w'}) z`. -/
theorem continuous_wignerTau_gaborAtom_uncurry {n : ℕ} (τ : ℝ) :
    Continuous (fun p : CoordinateSpace (n + n) ×
        (CoordinateSpace (n + n) × CoordinateSpace (n + n)) ↦
      wignerTau τ (gaborAtom p.2.1) (gaborAtom p.2.2) p.1) := by
  have heq : (fun p : CoordinateSpace (n + n) ×
        (CoordinateSpace (n + n) × CoordinateSpace (n + n)) ↦
        wignerTau τ (gaborAtom p.2.1) (gaborAtom p.2.2) p.1) =
      fun p ↦ (𝐞 (⟪phaseFst p.2.2, phaseSnd (p.2.1 - p.2.2)⟫) : ℂ) *
        ((𝐞 ((1 - τ) * ⟪phaseFst (p.2.1 - p.2.2), phaseSnd (p.2.1 - p.2.2)⟫) : ℂ) *
          (𝐞 (-⟪p.1 - p.2.2 - phaseJoin n ((1 - τ) • phaseFst (p.2.1 - p.2.2),
            τ • phaseSnd (p.2.1 - p.2.2)), sympJ n (p.2.1 - p.2.2)⟫) : ℂ) *
          wignerTau τ (gaborWindow n) (gaborWindow n)
            (p.1 - p.2.2 - phaseJoin n ((1 - τ) • phaseFst (p.2.1 - p.2.2),
              τ • phaseSnd (p.2.1 - p.2.2)))) := by
    funext ⟨z, w, w'⟩; exact wignerTau_gaborAtom_eq τ w w' z
  rw [heq]
  have hd : Continuous
      (fun p : CoordinateSpace (n + n) × (CoordinateSpace (n + n) × CoordinateSpace (n + n)) ↦
        p.2.1 - p.2.2) :=
    (continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd)
  have hs : Continuous
      (fun p : CoordinateSpace (n + n) × (CoordinateSpace (n + n) × CoordinateSpace (n + n)) ↦
        phaseJoin n ((1 - τ) • phaseFst (p.2.1 - p.2.2),
          τ • phaseSnd (p.2.1 - p.2.2))) :=
    (phaseJoin n).continuous.comp
      (((continuous_phaseFst.comp hd).const_smul (1 - τ)).prodMk
        ((continuous_phaseSnd.comp hd).const_smul τ))
  have hz : Continuous
      (fun p : CoordinateSpace (n + n) × (CoordinateSpace (n + n) × CoordinateSpace (n + n)) ↦
        p.1 - p.2.2 - phaseJoin n ((1 - τ) • phaseFst (p.2.1 - p.2.2),
          τ • phaseSnd (p.2.1 - p.2.2))) :=
    (continuous_fst.sub (continuous_snd.comp continuous_snd)).sub hs
  have hc1 : Continuous
      (fun p : CoordinateSpace (n + n) × (CoordinateSpace (n + n) × CoordinateSpace (n + n)) ↦
        (𝐞 (⟪phaseFst p.2.2, phaseSnd (p.2.1 - p.2.2)⟫) : ℂ)) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      ((continuous_phaseFst.comp (continuous_snd.comp continuous_snd)).inner
        (continuous_phaseSnd.comp hd)))
  have hc2 : Continuous
      (fun p : CoordinateSpace (n + n) × (CoordinateSpace (n + n) × CoordinateSpace (n + n)) ↦
        (𝐞 ((1 - τ) * ⟪phaseFst (p.2.1 - p.2.2), phaseSnd (p.2.1 - p.2.2)⟫) : ℂ)) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_const.mul ((continuous_phaseFst.comp hd).inner
        (continuous_phaseSnd.comp hd))))
  have hc3 : Continuous
      (fun p : CoordinateSpace (n + n) × (CoordinateSpace (n + n) × CoordinateSpace (n + n)) ↦
        (𝐞 (-⟪p.1 - p.2.2 - phaseJoin n ((1 - τ) • phaseFst (p.2.1 - p.2.2),
          τ • phaseSnd (p.2.1 - p.2.2)), sympJ n (p.2.1 - p.2.2)⟫) : ℂ)) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      ((hz.inner ((sympJ n).continuous.comp hd)).neg))
  exact hc1.mul ((hc2.mul hc3).mul
    ((continuous_wignerTau τ (gaborWindow n) (gaborWindow n)).comp hz))

/-- Pointwise modulus of the cross-Wigner function `W_τ(g_w, g_{w'})` is a translate of
`‖W_τ(φ₀, φ₀)‖`. -/
theorem norm_wignerTau_gaborAtom_eq {n : ℕ} (τ : ℝ)
    (w w' z : CoordinateSpace (n + n)) :
    ‖wignerTau τ (gaborAtom w) (gaborAtom w') z‖ =
      ‖wignerTau τ (gaborWindow n) (gaborWindow n)
        (z - w' - phaseJoin n ((1 - τ) • phaseFst (w - w'),
          τ • phaseSnd (w - w')))‖ := by
  rw [wignerTau_gaborAtom_eq]
  simp only [norm_mul, Circle.norm_coe, one_mul]

/-- Exact Fourier representation of a Gabor matrix element `Q_τ(f; g_w, g_{w'})`. -/
theorem quadTau_gaborAtom_eq_fourier {n : ℕ} (τ : ℝ)
    (f : CoordinateSpace (n + n) → ℂ) (w w' : CoordinateSpace (n + n)) :
    quadTau τ f (gaborAtom w) (gaborAtom w') =
      (𝐞 (⟪phaseFst w', phaseSnd (w - w')⟫) : ℂ) *
        (𝐞 ((1 - τ) * ⟪phaseFst (w - w'), phaseSnd (w - w')⟫) : ℂ) *
        𝓕 (fun z : CoordinateSpace (n + n) ↦
            f (z + (w' + phaseJoin n ((1 - τ) • phaseFst (w - w'),
              τ • phaseSnd (w - w')))) *
              wignerTau τ (gaborWindow n) (gaborWindow n) z)
          (sympJ n (w - w')) := by
  set h := w - w'
  set s := phaseJoin n ((1 - τ) • phaseFst h, τ • phaseSnd h)
  have h1 : quadTau τ f (gaborAtom w) (gaborAtom w') =
      (𝐞 (⟪phaseFst w', phaseSnd h⟫) : ℂ) *
        quadTau τ (fun z ↦ f (z + w')) (gaborAtom h) (gaborWindow n) := by
    conv_lhs => rw [gaborAtom_eq_smul_schwartzTranslateMod w w', gaborAtom_eq_translateMod w']
    rw [quadTau_smul_left, quadTau_schwartzTranslateMod]
  rw [h1, quadTau_def]
  have hshift := MeasureTheory.integral_add_right_eq_self
    (μ := (volume : Measure (CoordinateSpace (n + n))))
    (fun z : CoordinateSpace (n + n) ↦
      f (z + w') * wignerTau τ (gaborAtom h) (gaborWindow n) z) s
  rw [← hshift]
  have hint_eq : (fun z : CoordinateSpace (n + n) ↦
      f (z + s + w') * wignerTau τ (gaborAtom h) (gaborWindow n) (z + s)) =
      fun z ↦ (𝐞 ((1 - τ) * ⟪phaseFst h, phaseSnd h⟫) : ℂ) *
        ((𝐞 (-⟪z, sympJ n h⟫) : ℂ) *
          (f (z + (w' + s)) * wignerTau τ (gaborWindow n) (gaborWindow n) z)) := by
    funext z
    rw [gaborAtom_eq_translateMod, wignerTau_schwartzTranslateMod_left,
      show z + s + w' = z + (w' + s) by abel]
    ring
  rw [hint_eq, integral_const_mul, ← mul_assoc, Real.fourier_eq]
  congr 1

/-- The modulus of a Gabor matrix element `Q_τ(f; g_w, g_{w'})` equals the modulus of the Fourier
transform of `z ↦ f(z + c) * W_τ(φ₀, φ₀)(z)` evaluated at `J(w - w')`. -/
theorem norm_quadTau_gaborAtom_eq_norm_fourier {n : ℕ} (τ : ℝ)
    (f : CoordinateSpace (n + n) → ℂ) (w w' : CoordinateSpace (n + n)) :
    ‖quadTau τ f (gaborAtom w) (gaborAtom w')‖ =
      ‖𝓕 (fun z : CoordinateSpace (n + n) ↦
          f (z + (w' + phaseJoin n ((1 - τ) • phaseFst (w - w'),
            τ • phaseSnd (w - w')))) *
            wignerTau τ (gaborWindow n) (gaborWindow n) z)
        (sympJ n (w - w'))‖ := by
  rw [quadTau_gaborAtom_eq_fourier]
  simp only [norm_mul, Circle.norm_coe, one_mul]

/-- Joint continuity of `(w, w') ↦ Q_τ(f; g_w, g_{w'})` for bounded continuous `f`. -/
theorem continuous_quadTau_gaborAtom_uncurry {n : ℕ} (τ : ℝ)
    {f : CoordinateSpace (n + n) → ℂ} (hf_cont : Continuous f)
    {B : ℝ} (hf_bd : ∀ z, ‖f z‖ ≤ B) :
    Continuous (fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
      quadTau τ f (gaborAtom q.1) (gaborAtom q.2)) := by
  set B' := max B 0
  have heq : (fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
        quadTau τ f (gaborAtom q.1) (gaborAtom q.2)) =
      fun q ↦ (𝐞 (⟪phaseFst q.2, phaseSnd (q.1 - q.2)⟫) : ℂ) *
        (𝐞 ((1 - τ) * ⟪phaseFst (q.1 - q.2), phaseSnd (q.1 - q.2)⟫) : ℂ) *
        ∫ z : CoordinateSpace (n + n),
          (𝐞 (-⟪z, sympJ n (q.1 - q.2)⟫) : ℂ) *
            (f (z + (q.2 + phaseJoin n ((1 - τ) • phaseFst (q.1 - q.2),
              τ • phaseSnd (q.1 - q.2)))) *
              wignerTau τ (gaborWindow n) (gaborWindow n) z) := by
    funext ⟨w, w'⟩
    rw [quadTau_gaborAtom_eq_fourier, Real.fourier_eq]
    congr 1
  rw [heq]
  have hd : Continuous (fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
      q.1 - q.2) := continuous_fst.sub continuous_snd
  have hc : Continuous (fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
      q.2 + phaseJoin n ((1 - τ) • phaseFst (q.1 - q.2),
        τ • phaseSnd (q.1 - q.2))) :=
    continuous_snd.add ((phaseJoin n).continuous.comp
      (((continuous_phaseFst.comp hd).const_smul (1 - τ)).prodMk
        ((continuous_phaseSnd.comp hd).const_smul τ)))
  have hp1 : Continuous (fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
      (𝐞 (⟪phaseFst q.2, phaseSnd (q.1 - q.2)⟫) : ℂ)) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      ((continuous_phaseFst.comp continuous_snd).inner (continuous_phaseSnd.comp hd)))
  have hp2 : Continuous (fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
      (𝐞 ((1 - τ) * ⟪phaseFst (q.1 - q.2), phaseSnd (q.1 - q.2)⟫) : ℂ)) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_const.mul ((continuous_phaseFst.comp hd).inner
        (continuous_phaseSnd.comp hd))))
  have hint : Continuous (fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
      ∫ z : CoordinateSpace (n + n),
        (𝐞 (-⟪z, sympJ n (q.1 - q.2)⟫) : ℂ) *
          (f (z + (q.2 + phaseJoin n ((1 - τ) • phaseFst (q.1 - q.2),
            τ • phaseSnd (q.1 - q.2)))) *
            wignerTau τ (gaborWindow n) (gaborWindow n) z)) := by
    refine continuous_of_dominated (bound := fun z : CoordinateSpace (n + n) ↦
      B' * ‖wignerTau τ (gaborWindow n) (gaborWindow n) z‖) ?_ ?_ ?_ ?_
    · intro q
      exact ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        ((continuous_id.inner continuous_const).neg))).mul
        ((hf_cont.comp (continuous_id.add continuous_const)).mul
          (continuous_wignerTau τ (gaborWindow n) (gaborWindow n)))).aestronglyMeasurable
    · intro q
      refine .of_forall fun z ↦ ?_
      rw [norm_mul, Circle.norm_coe, one_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right ((hf_bd _).trans (le_max_left _ _)) (norm_nonneg _)
    · exact (integrable_wignerTau τ (gaborWindow n) (gaborWindow n)).norm.const_mul B'
    · refine .of_forall fun z ↦ ?_
      exact ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        ((continuous_const.inner ((sympJ n).continuous.comp hd)).neg))).mul
        ((hf_cont.comp (continuous_const.add hc)).mul continuous_const))
  exact (hp1.mul hp2).mul hint

end ShiftIdentity

/-! ### Section 2: Uniform-in-`τ ∈ [0, 1]` Derivative Bounds on `W_τ(φ₀, φ₀)` -/

section UniformGaussianWindow

private theorem hasTemperateGrowth_phaseCrossExp (n : ℕ) :
    (fun z : CoordinateSpace (n + n) ↦
      Complex.exp ((⟪phaseFst z, phaseSnd z⟫ : ℝ) * Complex.I)).HasTemperateGrowth := by
  have hinner :
      (fun z : CoordinateSpace (n + n) ↦ ⟪phaseFst z, phaseSnd z⟫).HasTemperateGrowth := by
    have hfst_eq : (phaseFst (n := n)) =
        ⇑(ContinuousLinearMap.fst ℝ (CoordinateSpace n) (CoordinateSpace n) |>.comp
          (phaseJoin n).symm.toContinuousLinearMap) := by
      funext z
      calc phaseFst z = phaseFst (phaseJoin n ((phaseJoin n).symm z)) := by
            rw [ContinuousLinearEquiv.apply_symm_apply]
        _ = ((phaseJoin n).symm z).1 := phaseFst_phaseJoin _
    have hsnd_eq : (phaseSnd (n := n)) =
        ⇑(ContinuousLinearMap.snd ℝ (CoordinateSpace n) (CoordinateSpace n) |>.comp
          (phaseJoin n).symm.toContinuousLinearMap) := by
      funext z
      calc phaseSnd z = phaseSnd (phaseJoin n ((phaseJoin n).symm z)) := by
            rw [ContinuousLinearEquiv.apply_symm_apply]
        _ = ((phaseJoin n).symm z).2 := phaseSnd_phaseJoin _
    have hfst : (phaseFst (n := n)).HasTemperateGrowth := by
      rw [hfst_eq]; exact ContinuousLinearMap.hasTemperateGrowth _
    have hsnd : (phaseSnd (n := n)).HasTemperateGrowth := by
      rw [hsnd_eq]; exact ContinuousLinearMap.hasTemperateGrowth _
    exact (innerSL ℝ).bilinear_hasTemperateGrowth hfst hsnd
  exact Complex.hasTemperateGrowth_exp_mul_I.comp hinner

/-- For every derivative order `k` and polynomial weight `L`,
`(1 + ‖z‖)^L * ‖D^k W_τ(φ₀, φ₀) z‖` is bounded uniformly in `τ ∈ [0, 1]` and `z`. -/
theorem exists_uniform_decay_iteratedFDeriv_wignerTau_gaborWindow (n k L : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ContDiff ℝ ∞ (wignerTau τ (gaborWindow n) (gaborWindow n)) ∧
      ∀ z : CoordinateSpace (n + n),
        (1 + ‖z‖) ^ L *
          ‖iteratedFDeriv ℝ k (wignerTau τ (gaborWindow n) (gaborWindow n)) z‖ ≤ C := by
  let H : CoordinateSpace (n + n) → ℂ :=
    fun z ↦ Complex.exp ((⟪phaseFst z, phaseSnd z⟫ : ℝ) * Complex.I)
  have hH : H.HasTemperateGrowth := hasTemperateGrowth_phaseCrossExp n
  obtain ⟨mH, CH, hCH0, hCH⟩ := hH.norm_iteratedFDeriv_le_uniform k
  let g₀ : 𝓢(CoordinateSpace (n + n), ℂ) :=
    SchwartzMap.gaussian (V := CoordinateSpace (n + n)) (b := (π : ℂ))
      (by simpa using Real.pi_pos)
  let M : ℕ := L + mH
  have hg₀_bd : ∀ j ≤ k, ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ z : CoordinateSpace (n + n),
      (1 + ‖z‖) ^ M *
        ‖iteratedFDeriv ℝ j (g₀ : CoordinateSpace (n + n) → ℂ) z‖ ≤ Cg := by
    intro j _
    obtain ⟨C0, hC0⟩ := g₀.decay' 0 j
    obtain ⟨CM, hCM⟩ := g₀.decay' M j
    refine ⟨(2 : ℝ) ^ M * (max C0 0 + max CM 0), by positivity, fun z ↦ ?_⟩
    have hpow : (1 + ‖z‖) ^ M ≤ (2 : ℝ) ^ M * (1 + ‖z‖ ^ M) := by
      rcases le_total 1 ‖z‖ with h1 | h1
      · calc (1 + ‖z‖) ^ M ≤ (2 * ‖z‖) ^ M := by gcongr; linarith
          _ = (2 : ℝ) ^ M * ‖z‖ ^ M := mul_pow _ _ _
          _ ≤ (2 : ℝ) ^ M * (1 + ‖z‖ ^ M) := by gcongr; linarith
      · calc (1 + ‖z‖) ^ M ≤ (2 : ℝ) ^ M := by gcongr; linarith
          _ = (2 : ℝ) ^ M * 1 := (mul_one _).symm
          _ ≤ (2 : ℝ) ^ M * (1 + ‖z‖ ^ M) := by
              gcongr; linarith [pow_nonneg (norm_nonneg z) M]
    have h0 :
        ‖iteratedFDeriv ℝ j (g₀ : CoordinateSpace (n + n) → ℂ) z‖ ≤ max C0 0 := by
      have := hC0 z; simp only [pow_zero, one_mul] at this
      exact this.trans (le_max_left _ _)
    have hM : ‖z‖ ^ M *
        ‖iteratedFDeriv ℝ j (g₀ : CoordinateSpace (n + n) → ℂ) z‖ ≤ max CM 0 :=
      (hCM z).trans (le_max_left _ _)
    calc (1 + ‖z‖) ^ M * ‖iteratedFDeriv ℝ j (g₀ : CoordinateSpace (n + n) → ℂ) z‖
        ≤ (2 : ℝ) ^ M * (1 + ‖z‖ ^ M) *
            ‖iteratedFDeriv ℝ j (g₀ : CoordinateSpace (n + n) → ℂ) z‖ := by gcongr
      _ = (2 : ℝ) ^ M * (‖iteratedFDeriv ℝ j (g₀ : CoordinateSpace (n + n) → ℂ) z‖ +
            ‖z‖ ^ M *
              ‖iteratedFDeriv ℝ j (g₀ : CoordinateSpace (n + n) → ℂ) z‖) := by ring
      _ ≤ (2 : ℝ) ^ M * (max C0 0 + max CM 0) := by gcongr
  choose Cg hCg0 hCg using hg₀_bd
  set CgMax : ℝ := ∑ j ∈ Finset.range (k + 1), if hj : j ≤ k then Cg j hj else 0
  have hCgMax0 : 0 ≤ CgMax := Finset.sum_nonneg fun j _ ↦ by
    split_ifs with hj
    · exact hCg0 j hj
    · exact le_rfl
  have hCg_le : ∀ j (hj : j ≤ k), Cg j hj ≤ CgMax := fun j hj ↦ by
    have hmem : j ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    calc Cg j hj = (if h : j ≤ k then Cg j h else 0) := by simp [hj]
      _ ≤ CgMax := Finset.single_le_sum
          (f := fun i ↦ if hi : i ≤ k then Cg i hi else 0)
          (fun i _ ↦ by
            split_ifs with hi
            · exact hCg0 i hi
            · exact le_rfl) hmem
  set sMax : ℝ := max 1 (Real.sqrt (4 * π))
  have hsMax1 : 1 ≤ sMax := le_max_left _ _
  set Ctot : ℝ := (2 : ℝ) ^ n * (∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * (sMax ^ i * CH * sMax ^ mH) * ((Real.sqrt 2) ^ (k - i) * CgMax))
  refine ⟨Ctot, by positivity, fun τ hτ ↦ ?_⟩
  set α : ℝ := τ ^ 2 + (1 - τ) ^ 2
  have hα_ge : (1 : ℝ) / 2 ≤ α := by nlinarith [sq_nonneg (τ - 1 / 2)]
  have hα_pos : 0 < α := lt_of_lt_of_le (by norm_num) hα_ge
  have hα_le : α ≤ 1 := by
    have h0 : 0 ≤ τ := hτ.1
    have h1 : τ ≤ 1 := hτ.2
    nlinarith
  set β : ℝ := 2 * π * (2 * τ - 1) / α
  set c : ℂ := (((2 / α) ^ ((n : ℝ) / 2) : ℝ) : ℂ)
  set s : ℝ := Real.sqrt |β|
  set r : ℝ := (Real.sqrt α)⁻¹
  have hr_ge : 1 ≤ r := by
    have hsq : Real.sqrt α ≤ 1 := by
      rw [Real.sqrt_le_one]; exact hα_le
    exact one_le_inv₀ (Real.sqrt_pos.mpr hα_pos) |>.mpr hsq
  have hr_le : r ≤ Real.sqrt 2 := by
    have hsq : (Real.sqrt 2)⁻¹ ≤ Real.sqrt α := by
      rw [← Real.sqrt_inv]
      exact Real.sqrt_le_sqrt (by linarith)
    rw [← inv_inv (Real.sqrt 2)]
    exact inv_anti₀ (by positivity) hsq
  have hs_le : s ≤ sMax := by
    have hβ_le : |β| ≤ 4 * π := by
      rw [abs_div, abs_of_pos hα_pos, div_le_iff₀ hα_pos, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
      have h2τ : |2 * τ - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      nlinarith [Real.pi_pos]
    exact (Real.sqrt_le_sqrt hβ_le).trans (le_max_right _ _)
  let E : CoordinateSpace (n + n) → ℂ :=
    fun z ↦ Complex.exp (((β * ⟪phaseFst z, phaseSnd z⟫ : ℝ) : ℂ) * Complex.I)
  let G : CoordinateSpace (n + n) → ℂ := fun z ↦ g₀ (r • z)
  have hfact : wignerTau τ (gaborWindow n) (gaborWindow n) =
      fun z ↦ c * (E z * G z) := by
    funext z
    rw [wignerTau_gaborWindow]
    dsimp only [c, E, G, g₀]
    rw [SchwartzMap.gaussian_apply, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), ← Complex.exp_add]
    congr 2
    have hr_sq : r ^ 2 = α⁻¹ := by
      simp only [r, inv_pow, Real.sq_sqrt hα_pos.le]
    have hreal : π / α * ‖z‖ ^ 2 = π * (r * ‖z‖) ^ 2 := by
      rw [mul_pow, hr_sq, div_eq_mul_inv]; ring
    rw [hreal]
    simp only [β, α]
    push_cast
    ring
  have hE_eq : E = (if 0 ≤ β then fun z ↦ H (s • z)
      else fun z ↦ Complex.conjCLE (H (s • z))) := by
    funext z
    split_ifs with hβ
    · dsimp only [E, H]
      rw [phaseFst_smul, phaseSnd_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      have hs2 : s * s = β := by
        rw [← sq, Real.sq_sqrt (abs_nonneg β), abs_of_nonneg hβ]
      have harg : β * ⟪phaseFst z, phaseSnd z⟫ = s * (s * ⟪phaseFst z, phaseSnd z⟫) := by
        rw [← mul_assoc, hs2]
      rw [harg]
    · dsimp only [E, H]
      rw [Complex.conjCLE_apply, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I, phaseFst_smul, phaseSnd_smul, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real]
      have hs2 : s * s = -β := by
        rw [← sq, Real.sq_sqrt (abs_nonneg β), abs_of_neg (not_le.mp hβ)]
      have harg : β * ⟪phaseFst z, phaseSnd z⟫ =
          -(s * (s * ⟪phaseFst z, phaseSnd z⟫)) := by
        rw [← mul_assoc, hs2]; ring
      rw [harg]
      congr 1; push_cast; ring
  have hE_smooth : ContDiff ℝ ∞ E := by
    rw [hE_eq]
    split_ifs
    · exact hH.1.comp (contDiff_id.const_smul s)
    · exact Complex.conjCLE.contDiff.comp (hH.1.comp (contDiff_id.const_smul s))
  have hg₀_smooth : ContDiff ℝ ∞ (g₀ : CoordinateSpace (n + n) → ℂ) := g₀.smooth'
  have hG_smooth : ContDiff ℝ ∞ G :=
    hg₀_smooth.comp (contDiff_id.const_smul r)
  refine ⟨by rw [hfact]; exact contDiff_const.mul (hE_smooth.mul hG_smooth), fun z ↦ ?_⟩
  have hE_bd : ∀ i ≤ k,
      ‖iteratedFDeriv ℝ i E z‖ ≤ sMax ^ i * CH * sMax ^ mH * (1 + ‖z‖) ^ mH := by
    intro i hik
    have hnormE : ‖iteratedFDeriv ℝ i E z‖ =
        ‖iteratedFDeriv ℝ i (fun y ↦ H (s • y)) z‖ := by
      rw [hE_eq]
      split_ifs
      · rfl
      · exact Complex.conjLIE.norm_iteratedFDeriv_comp_left (fun y ↦ H (s • y)) z i
    rw [hnormE, iteratedFDeriv_comp_const_smul s (hH.1.of_le (mod_cast le_top)), norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) i)]
    have hsz : 1 + ‖s • z‖ ≤ sMax * (1 + ‖z‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      nlinarith [norm_nonneg z]
    calc s ^ i * ‖iteratedFDeriv ℝ i H (s • z)‖
        ≤ sMax ^ i * (CH * (1 + ‖s • z‖) ^ mH) := by
          gcongr
          exact hCH i hik (s • z)
      _ ≤ sMax ^ i * (CH * (sMax * (1 + ‖z‖)) ^ mH) := by gcongr
      _ = sMax ^ i * CH * sMax ^ mH * (1 + ‖z‖) ^ mH := by rw [mul_pow]; ring
  have hG_bd : ∀ j (hj : j ≤ k),
      (1 + ‖z‖) ^ M * ‖iteratedFDeriv ℝ j G z‖ ≤ (Real.sqrt 2) ^ j * CgMax := by
    intro j hj
    dsimp only [G]
    rw [iteratedFDeriv_comp_const_smul r (hg₀_smooth.of_le (mod_cast le_top)), norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by positivity) j)]
    have hrz : 1 + ‖z‖ ≤ 1 + ‖r • z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      nlinarith [norm_nonneg z]
    calc (1 + ‖z‖) ^ M *
            (r ^ j * ‖iteratedFDeriv ℝ j (g₀ : CoordinateSpace (n + n) → ℂ) (r • z)‖)
        = r ^ j * ((1 + ‖z‖) ^ M *
            ‖iteratedFDeriv ℝ j (g₀ : CoordinateSpace (n + n) → ℂ) (r • z)‖) := by
          ring
      _ ≤ (Real.sqrt 2) ^ j * ((1 + ‖r • z‖) ^ M *
            ‖iteratedFDeriv ℝ j (g₀ : CoordinateSpace (n + n) → ℂ) (r • z)‖) := by
          gcongr
      _ ≤ (Real.sqrt 2) ^ j * Cg j hj := by gcongr; exact hCg j hj (r • z)
      _ ≤ (Real.sqrt 2) ^ j * CgMax := by gcongr; exact hCg_le j hj
  have hc_bd : ‖c‖ ≤ (2 : ℝ) ^ n := by
    dsimp only [c]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h2α : 2 / α ≤ 4 := by rw [div_le_iff₀ hα_pos]; linarith
    calc (2 / α) ^ ((n : ℝ) / 2) ≤ (4 : ℝ) ^ ((n : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) h2α (by positivity)
      _ = ((2 : ℝ) ^ (2 : ℝ)) ^ ((n : ℝ) / 2) := by norm_num
      _ = (2 : ℝ) ^ n := by
          rw [← Real.rpow_mul (by norm_num), show (2 : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by ring,
            Real.rpow_natCast]
  rw [hfact]
  have hsmul : iteratedFDeriv ℝ k (fun y ↦ c * (E y * G y)) z =
      c • iteratedFDeriv ℝ k (fun y ↦ E y * G y) z := by
    have heq : (fun y ↦ c * (E y * G y)) = fun y ↦ c • (E y * G y) := by
      funext y; simp [smul_eq_mul]
    rw [heq]
    exact iteratedFDeriv_const_smul_apply'
      ((hE_smooth.mul hG_smooth).contDiffAt.of_le (mod_cast le_top))
  rw [hsmul, norm_smul]
  have hmul := norm_iteratedFDeriv_mul_le hE_smooth hG_smooth z (n := k) (mod_cast le_top)
  calc (1 + ‖z‖) ^ L * (‖c‖ * ‖iteratedFDeriv ℝ k (fun y ↦ E y * G y) z‖)
      ≤ (2 : ℝ) ^ n * ((1 + ‖z‖) ^ L *
          ∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i E z‖ *
              ‖iteratedFDeriv ℝ (k - i) G z‖) := by
        rw [← mul_assoc, mul_comm ((1 + ‖z‖) ^ L) ‖c‖, mul_assoc]
        gcongr
    _ = (2 : ℝ) ^ n * ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * ((1 + ‖z‖) ^ L * ‖iteratedFDeriv ℝ i E z‖ *
            ‖iteratedFDeriv ℝ (k - i) G z‖) := by
        rw [Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    _ ≤ Ctot := by
        dsimp only [Ctot]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) (by positivity)
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hki : k - i ≤ k := Nat.sub_le k i
        calc (k.choose i : ℝ) * ((1 + ‖z‖) ^ L * ‖iteratedFDeriv ℝ i E z‖ *
                ‖iteratedFDeriv ℝ (k - i) G z‖)
            ≤ (k.choose i : ℝ) * ((1 + ‖z‖) ^ L *
                (sMax ^ i * CH * sMax ^ mH * (1 + ‖z‖) ^ mH) *
                ‖iteratedFDeriv ℝ (k - i) G z‖) := by gcongr; exact hE_bd i hik
          _ = (k.choose i : ℝ) * (sMax ^ i * CH * sMax ^ mH) *
                ((1 + ‖z‖) ^ M * ‖iteratedFDeriv ℝ (k - i) G z‖) := by
              simp only [M, pow_add]; ring
          _ ≤ (k.choose i : ℝ) * (sMax ^ i * CH * sMax ^ mH) *
                ((Real.sqrt 2) ^ (k - i) * CgMax) :=
              mul_le_mul_of_nonneg_left (hG_bd (k - i) hki) (by positivity)

theorem exists_uniform_L1_iteratedFDeriv_wignerTau_gaborWindow (n k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      Integrable (iteratedFDeriv ℝ k (wignerTau τ (gaborWindow n) (gaborWindow n))) ∧
      ∫ z : CoordinateSpace (n + n),
        ‖iteratedFDeriv ℝ k (wignerTau τ (gaborWindow n) (gaborWindow n)) z‖ ≤ C := by
  let L : ℕ := (volume : Measure (CoordinateSpace (n + n))).integrablePower
  obtain ⟨C₀, hC₀0, hC₀⟩ :=
    exists_uniform_decay_iteratedFDeriv_wignerTau_gaborWindow n k L
  have hbase : Integrable (fun z : CoordinateSpace (n + n) ↦ (1 + ‖z‖) ^ (-(L : ℝ))) :=
    Measure.integrable_pow_neg_integrablePower volume
  set I := ∫ z : CoordinateSpace (n + n), (1 + ‖z‖) ^ (-(L : ℝ))
  have hI0 : 0 ≤ I := integral_nonneg fun _ ↦ by positivity
  refine ⟨C₀ * I, mul_nonneg hC₀0 hI0, fun τ hτ ↦ ?_⟩
  obtain ⟨hsmooth, hbd⟩ := hC₀ τ hτ
  have hpt : ∀ z : CoordinateSpace (n + n),
      ‖iteratedFDeriv ℝ k (wignerTau τ (gaborWindow n) (gaborWindow n)) z‖ ≤
        C₀ * (1 + ‖z‖) ^ (-(L : ℝ)) := fun z ↦ by
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity),
      Real.rpow_natCast, mul_comm]
    exact hbd z
  have hint : Integrable (iteratedFDeriv ℝ k (wignerTau τ (gaborWindow n) (gaborWindow n))) :=
    (hbase.const_mul C₀).mono'
      (hsmooth.continuous_iteratedFDeriv (mod_cast le_top)).aestronglyMeasurable
      (.of_forall hpt)
  refine ⟨hint, ?_⟩
  calc ∫ z : CoordinateSpace (n + n),
          ‖iteratedFDeriv ℝ k (wignerTau τ (gaborWindow n) (gaborWindow n)) z‖
      ≤ ∫ z : CoordinateSpace (n + n), C₀ * (1 + ‖z‖) ^ (-(L : ℝ)) :=
        integral_mono hint.norm (hbase.const_mul C₀) hpt
    _ = C₀ * I := integral_const_mul _ _

end UniformGaussianWindow

/-! ### Section 3: Gabor Inversion and Reproducing Formula -/

section GaborReproducing

private theorem norm_gaborAtom_le {n : ℕ} (w : CoordinateSpace (n + n))
    (x : CoordinateSpace n) :
    ‖gaborAtom w x‖ ≤ (2 : ℝ) ^ ((n : ℝ) / 4) := by
  rw [gaborAtom_apply, norm_mul, Circle.norm_coe, one_mul, gaborWindow_apply, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), Complex.norm_exp]
  have hre : (-(π : ℂ) * (‖x - phaseFst w‖ : ℂ) ^ 2).re =
      -π * ‖x - phaseFst w‖ ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  rw [hre]
  have hexp : Real.exp (-π * ‖x - phaseFst w‖ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg ‖x - phaseFst w‖])
  calc (2 : ℝ) ^ ((n : ℝ) / 4) * Real.exp (-π * ‖x - phaseFst w‖ ^ 2)
      ≤ (2 : ℝ) ^ ((n : ℝ) / 4) * 1 := by gcongr
    _ = (2 : ℝ) ^ ((n : ℝ) / 4) := mul_one _

private theorem continuous_gaborAtom_uncurry (n : ℕ) :
    Continuous (fun p : CoordinateSpace (n + n) × CoordinateSpace n ↦ gaborAtom p.1 p.2) := by
  have heq : (fun p : CoordinateSpace (n + n) × CoordinateSpace n ↦ gaborAtom p.1 p.2) =
      fun p ↦ (𝐞 (⟪p.2, phaseSnd p.1⟫) : ℂ) * gaborWindow n (p.2 - phaseFst p.1) := by
    funext ⟨w, y⟩; exact gaborAtom_apply w y
  rw [heq]
  exact (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
    (continuous_snd.inner (continuous_phaseSnd.comp continuous_fst)))).mul
    ((gaborWindow n).continuous.comp
      (continuous_snd.sub (continuous_phaseFst.comp continuous_fst)))

/-- **Gabor inversion formula**: every Schwartz function `u` is reconstructed pointwise from its
Gabor transform by `u x = ∫ V u w · g_w x dw`. -/
theorem gaborTransform_inversion {n : ℕ} (u : 𝓢(CoordinateSpace n, ℂ))
    (x : CoordinateSpace n) :
    u x = ∫ w : CoordinateSpace (n + n), gaborTransform u w * gaborAtom w x := by
  let g : CoordinateSpace n → ℂ :=
    fun y ↦ ∫ w : CoordinateSpace (n + n), gaborTransform u w * gaborAtom w y
  let h : CoordinateSpace n → ℂ := fun y ↦ u y - g y
  have hg_cont : Continuous g := by
    refine continuous_of_dominated
      (bound := fun w : CoordinateSpace (n + n) ↦
        (2 : ℝ) ^ ((n : ℝ) / 4) * ‖gaborTransform u w‖) ?_ ?_ ?_ ?_
    · intro y
      have h1 : Continuous (fun w : CoordinateSpace (n + n) ↦ gaborAtom w y) :=
        (continuous_gaborAtom_uncurry n).comp (continuous_id.prodMk continuous_const)
      exact ((continuous_gaborTransform u).mul h1).aestronglyMeasurable
    · intro y
      refine .of_forall fun w ↦ ?_
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_gaborAtom_le w y) (norm_nonneg _)
    · exact (integrable_gaborTransform u).norm.const_mul _
    · refine .of_forall fun w ↦ continuous_const.mul (gaborAtom w).continuous
  have hh_cont : Continuous h := u.continuous.sub hg_cont
  have hg_le : ∀ y : CoordinateSpace n,
      ‖g y‖ ≤ (2 : ℝ) ^ ((n : ℝ) / 4) *
        ∫ w : CoordinateSpace (n + n), ‖gaborTransform u w‖ := fun y ↦ by
    have h1 : Continuous (fun w' : CoordinateSpace (n + n) ↦ gaborAtom w' y) :=
      (continuous_gaborAtom_uncurry n).comp (continuous_id.prodMk continuous_const)
    have hint : Integrable (fun w' : CoordinateSpace (n + n) ↦
        ‖gaborTransform u w' * gaborAtom w' y‖) := by
      refine ((integrable_gaborTransform u).norm.const_mul
        ((2 : ℝ) ^ ((n : ℝ) / 4))).mono'
        ((continuous_gaborTransform u).mul h1).norm.aestronglyMeasurable
        (.of_forall fun w' ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_gaborAtom_le w' y) (norm_nonneg _)
    calc ‖g y‖
        ≤ ∫ w : CoordinateSpace (n + n), ‖gaborTransform u w * gaborAtom w y‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ w : CoordinateSpace (n + n),
            (2 : ℝ) ^ ((n : ℝ) / 4) * ‖gaborTransform u w‖ := by
          refine integral_mono hint ((integrable_gaborTransform u).norm.const_mul _) fun w ↦ ?_
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (norm_gaborAtom_le w y) (norm_nonneg _)
      _ = (2 : ℝ) ^ ((n : ℝ) / 4) *
            ∫ w : CoordinateSpace (n + n), ‖gaborTransform u w‖ := integral_const_mul _ _
  obtain ⟨Cu, hCu⟩ := u.decay' 0 0
  set Ch : ℝ := max Cu 0 + (2 : ℝ) ^ ((n : ℝ) / 4) *
    ∫ w : CoordinateSpace (n + n), ‖gaborTransform u w‖
  have hh_bd : ∀ y : CoordinateSpace n, ‖h y‖ ≤ Ch := fun y ↦ by
    have hu_le : ‖u y‖ ≤ max Cu 0 := by
      have h0 := hCu y
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0
      exact le_trans h0 (le_max_left _ _)
    exact (norm_sub_le (u y) (g y)).trans (add_le_add hu_le (hg_le y))
  -- `h` is orthogonal to every Schwartz function `φ`
  have horth : ∀ φ : 𝓢(CoordinateSpace n, ℂ),
      ∫ y : CoordinateSpace n, h y * starRingEnd ℂ (φ y) = 0 := fun φ ↦ by
    have hparseval := integral_gaborTransform_mul_conj u φ
    have hprod_int : Integrable (fun p : CoordinateSpace (n + n) × CoordinateSpace n ↦
        gaborTransform u p.1 * gaborAtom p.1 p.2 * starRingEnd ℂ (φ p.2))
        (volume.prod volume) := by
      have hcont : Continuous (fun p : CoordinateSpace (n + n) × CoordinateSpace n ↦
          gaborTransform u p.1 * gaborAtom p.1 p.2 * starRingEnd ℂ (φ p.2)) :=
        (((continuous_gaborTransform u).comp continuous_fst).mul
          (continuous_gaborAtom_uncurry n)).mul
          (continuous_conj.comp (φ.continuous.comp continuous_snd))
      have hdom : Integrable (fun p : CoordinateSpace (n + n) × CoordinateSpace n ↦
          ((2 : ℝ) ^ ((n : ℝ) / 4) * ‖gaborTransform u p.1‖) * ‖φ p.2‖)
          (volume.prod volume) :=
        ((integrable_gaborTransform u).norm.const_mul _).mul_prod
          (φ.integrable (μ := volume)).norm
      refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun ⟨w, y⟩ ↦ ?_)
      rw [norm_mul, norm_mul, RCLike.norm_conj]
      calc ‖gaborTransform u w‖ * ‖gaborAtom w y‖ * ‖φ y‖
          ≤ ‖gaborTransform u w‖ * (2 : ℝ) ^ ((n : ℝ) / 4) * ‖φ y‖ := by
            gcongr; exact norm_gaborAtom_le w y
        _ = (2 : ℝ) ^ ((n : ℝ) / 4) * ‖gaborTransform u w‖ * ‖φ y‖ := by ring
    have hfg : ∫ y : CoordinateSpace n, g y * starRingEnd ℂ (φ y) =
        ∫ y : CoordinateSpace n, u y * starRingEnd ℂ (φ y) := by
      calc ∫ y : CoordinateSpace n, g y * starRingEnd ℂ (φ y)
          = ∫ y : CoordinateSpace n, ∫ w : CoordinateSpace (n + n),
              gaborTransform u w * gaborAtom w y * starRingEnd ℂ (φ y) := by
            refine integral_congr_ae (.of_forall fun y ↦ ?_)
            dsimp only [g]; rw [← integral_mul_const]
        _ = ∫ w : CoordinateSpace (n + n), ∫ y : CoordinateSpace n,
              gaborTransform u w * gaborAtom w y * starRingEnd ℂ (φ y) :=
            (MeasureTheory.integral_integral_swap hprod_int).symm
        _ = ∫ w : CoordinateSpace (n + n),
              gaborTransform u w * starRingEnd ℂ (gaborTransform φ w) := by
            refine integral_congr_ae (.of_forall fun w ↦ ?_)
            dsimp only
            conv_rhs => arg 2; rw [gaborTransform_def]; rw [← integral_conj]
            rw [← integral_const_mul]
            refine integral_congr_ae (.of_forall fun y ↦ ?_)
            dsimp only
            rw [map_mul, starRingEnd_self_apply]
            ring
        _ = ∫ y : CoordinateSpace n, u y * starRingEnd ℂ (φ y) := hparseval
    have hint_u : Integrable (fun y : CoordinateSpace n ↦ u y * starRingEnd ℂ (φ y)) := by
      obtain ⟨Cφ, hCφ⟩ := φ.decay' 0 0
      refine ((u.integrable (μ := volume)).norm.const_mul (max Cφ 0)).mono'
        (u.continuous.mul (continuous_conj.comp φ.continuous)).aestronglyMeasurable
        (.of_forall fun y ↦ ?_)
      rw [norm_mul, RCLike.norm_conj, mul_comm]
      have hle : ‖φ y‖ ≤ max Cφ 0 := by
        have h0 := hCφ y
        simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0
        exact le_trans h0 (le_max_left _ _)
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    have hint_g : Integrable (fun y : CoordinateSpace n ↦ g y * starRingEnd ℂ (φ y)) := by
      refine ((φ.integrable (μ := volume)).norm.const_mul ((2 : ℝ) ^ ((n : ℝ) / 4) *
        ∫ w : CoordinateSpace (n + n), ‖gaborTransform u w‖)).mono'
        (hg_cont.mul (continuous_conj.comp φ.continuous)).aestronglyMeasurable
        (.of_forall fun y ↦ ?_)
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_right (hg_le y) (norm_nonneg _)
    have hsub : (fun y : CoordinateSpace n ↦ h y * starRingEnd ℂ (φ y)) =
        fun y ↦ u y * starRingEnd ℂ (φ y) - g y * starRingEnd ℂ (φ y) := by
      funext y; dsimp only [h]; ring
    rw [hsub, integral_sub hint_u hint_g, hfg, sub_self]
  -- Test `horth` against Gaussian approximate identity centered at `x`
  have hzero : ∀ m : ℕ, ∫ t : CoordinateSpace n,
      h (x + (((m + 1 : ℕ) : ℝ)⁻¹ • t)) *
        ((Real.exp (-π * ‖t‖ ^ 2) : ℝ) : ℂ) = 0 := fun m ↦ by
    set r : ℝ := ((m + 1 : ℕ) : ℝ)
    have hr : 0 < r := by positivity
    let φm : 𝓢(CoordinateSpace n, ℂ) :=
      schwartzTranslateMod (phaseJoin n (x, 0))
        (SchwartzMap.gaussian (V := CoordinateSpace n) (b := ((π * r ^ 2 : ℝ) : ℂ))
          (by rw [Complex.ofReal_re]; exact mul_pos Real.pi_pos (sq_pos_of_pos hr)))
    have hφm_apply : ∀ y : CoordinateSpace n,
        starRingEnd ℂ (φm y) =
          ((Real.exp (-π * r ^ 2 * ‖y - x‖ ^ 2) : ℝ) : ℂ) := fun y ↦ by
      simp only [φm, schwartzTranslateMod_apply, phaseFst_phaseJoin, phaseSnd_phaseJoin,
        inner_zero_right, AddChar.map_zero_eq_one, Circle.coe_one, one_mul,
        SchwartzMap.gaussian_apply, ← Complex.exp_conj]
      rw [Complex.ofReal_exp]
      congr 1
      simp only [map_mul, map_neg, map_pow, Complex.conj_ofReal]
      push_cast; ring
    have h0 := horth φm
    simp_rw [hφm_apply] at h0
    have hshift := MeasureTheory.integral_add_left_eq_self (μ := volume)
      (fun y : CoordinateSpace n ↦ h y * ((Real.exp (-π * r ^ 2 * ‖y - x‖ ^ 2) : ℝ) : ℂ))
      x
    rw [← hshift] at h0
    have hscale := Measure.integral_comp_inv_smul (μ := (volume : Measure (CoordinateSpace n)))
      (fun y : CoordinateSpace n ↦
        h (x + y) * ((Real.exp (-π * r ^ 2 * ‖y‖ ^ 2) : ℝ) : ℂ)) r
    have h0' : ∫ y : CoordinateSpace n,
        h (x + y) * ((Real.exp (-π * r ^ 2 * ‖y‖ ^ 2) : ℝ) : ℂ) = 0 := by
      simpa [add_sub_cancel_left] using h0
    rw [h0', smul_zero] at hscale
    have harg : (fun t : CoordinateSpace n ↦
        h (x + r⁻¹ • t) * ((Real.exp (-π * r ^ 2 * ‖r⁻¹ • t‖ ^ 2) : ℝ) : ℂ)) =
        fun t ↦ h (x + r⁻¹ • t) * ((Real.exp (-π * ‖t‖ ^ 2) : ℝ) : ℂ) := by
      funext t
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), mul_pow, inv_pow]
      congr 3
      field_simp [hr.ne']
    rw [← harg]
    exact hscale
  have htend : Tendsto (fun m : ℕ ↦ ∫ t : CoordinateSpace n,
      h (x + (((m + 1 : ℕ) : ℝ)⁻¹ • t)) * ((Real.exp (-π * ‖t‖ ^ 2) : ℝ) : ℂ))
      atTop (𝓝 (∫ t : CoordinateSpace n,
        h x * ((Real.exp (-π * ‖t‖ ^ 2) : ℝ) : ℂ))) := by
    let G0 := SchwartzMap.gaussian (V := CoordinateSpace n) (b := (π : ℂ))
      (by simpa using Real.pi_pos)
    have hdom : Integrable (fun t : CoordinateSpace n ↦ Ch * Real.exp (-π * ‖t‖ ^ 2)) := by
      have heq : (fun t : CoordinateSpace n ↦ Ch * Real.exp (-π * ‖t‖ ^ 2)) =
          fun t ↦ Ch * ‖G0 t‖ := by
        funext t
        rw [SchwartzMap.gaussian_apply, Complex.norm_exp]
        congr 2
        rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      rw [heq]
      exact (G0.integrable (μ := volume)).norm.const_mul Ch
    refine tendsto_integral_of_dominated_convergence
      (bound := fun t : CoordinateSpace n ↦ Ch * Real.exp (-π * ‖t‖ ^ 2)) ?_ hdom ?_ ?_
    · intro m
      exact ((hh_cont.comp (continuous_const.add
        (continuous_id.const_smul (((m + 1 : ℕ) : ℝ)⁻¹)))).mul
        (Complex.continuous_ofReal.comp (by fun_prop))).aestronglyMeasurable
    · intro m
      refine .of_forall fun t ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (hh_bd _) (Real.exp_nonneg _)
    · refine .of_forall fun t ↦ ?_
      have ht0 :
          Tendsto (fun m : ℕ ↦ x + (((m + 1 : ℕ) : ℝ)⁻¹ • t)) atTop (𝓝 x) := by
        have hinv : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        simpa using tendsto_const_nhds.add (hinv.smul_const t)
      exact (hh_cont.continuousAt.tendsto.comp ht0).mul tendsto_const_nhds
  simp_rw [hzero] at htend
  have hlim : ∫ t : CoordinateSpace n, h x * ((Real.exp (-π * ‖t‖ ^ 2) : ℝ) : ℂ) = 0 :=
    tendsto_nhds_unique htend tendsto_const_nhds
  rw [integral_const_mul] at hlim
  have hg1 : ∫ t : CoordinateSpace n, ((Real.exp (-π * ‖t‖ ^ 2) : ℝ) : ℂ) = 1 := by
    have hofReal : (∫ t : CoordinateSpace n, ((Real.exp (-π * ‖t‖ ^ 2) : ℝ) : ℂ)) =
        ((∫ t : CoordinateSpace n, Real.exp (-π * ‖t‖ ^ 2) : ℝ) : ℂ) :=
      integral_ofReal
    rw [hofReal]
    have hgauss := integral_rexp_neg_mul_sq_norm (V := CoordinateSpace n) (b := π) Real.pi_pos
    have harg : (fun t : CoordinateSpace n ↦ Real.exp (-π * ‖t‖ ^ 2)) =
        fun t ↦ Real.exp (-(π) * ‖t‖ ^ 2) := rfl
    rw [harg, hgauss, div_self Real.pi_ne_zero, Real.one_rpow, Complex.ofReal_one]
  rw [hg1, mul_one] at hlim
  exact sub_eq_zero.mp hlim

/-- Gabor reproducing formula for `wignerTau τ u v z` at every `τ : ℝ` and `z ∈ ℝ^{2n}`. -/
theorem wignerTau_eq_double_integral_gabor {n : ℕ} (τ : ℝ)
    (u v : 𝓢(CoordinateSpace n, ℂ)) (z : CoordinateSpace (n + n)) :
    wignerTau τ u v z =
      ∫ w : CoordinateSpace (n + n), ∫ w' : CoordinateSpace (n + n),
        gaborTransform u w * starRingEnd ℂ (gaborTransform v w') *
          wignerTau τ (gaborAtom w) (gaborAtom w') z := by
  let F : CoordinateSpace n × (CoordinateSpace (n + n) × CoordinateSpace (n + n)) → ℂ :=
    fun p ↦ (𝐞 (-⟪p.1, phaseSnd z⟫) : ℂ) *
      ((gaborTransform u p.2.1 * gaborAtom p.2.1 (phaseFst z + τ • p.1)) *
        starRingEnd ℂ (gaborTransform v p.2.2 *
          gaborAtom p.2.2 (phaseFst z - (1 - τ) • p.1)))
  have hF_cont : Continuous F := by
    have hga1 : Continuous
        (fun p : CoordinateSpace n × (CoordinateSpace (n + n) × CoordinateSpace (n + n)) ↦
          gaborAtom p.2.1 (phaseFst z + τ • p.1)) :=
      (continuous_gaborAtom_uncurry n).comp
        ((continuous_fst.comp continuous_snd).prodMk
          (continuous_const.add (continuous_fst.const_smul τ)))
    have hga2 : Continuous
        (fun p : CoordinateSpace n × (CoordinateSpace (n + n) × CoordinateSpace (n + n)) ↦
          gaborAtom p.2.2 (phaseFst z - (1 - τ) • p.1)) :=
      (continuous_gaborAtom_uncurry n).comp
        ((continuous_snd.comp continuous_snd).prodMk
          (continuous_const.sub (continuous_fst.const_smul (1 - τ))))
    exact (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      ((continuous_fst.inner continuous_const).neg))).mul
      ((((continuous_gaborTransform u).comp (continuous_fst.comp continuous_snd)).mul hga1).mul
        (continuous_conj.comp (((continuous_gaborTransform v).comp
          (continuous_snd.comp continuous_snd)).mul hga2)))
  have hga_prod_le : ∀ (t : CoordinateSpace n) (w w' : CoordinateSpace (n + n)),
      ‖gaborAtom w (phaseFst z + τ • t)‖ *
          ‖gaborAtom w' (phaseFst z - (1 - τ) • t)‖ ≤
        (2 : ℝ) ^ ((n : ℝ) / 2) *
          Real.exp (-(π / 2) * ‖t - (phaseFst w - phaseFst w')‖ ^ 2) := by
    intro t w w'
    rw [gaborAtom_apply, gaborAtom_apply, norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe,
      one_mul, one_mul, gaborWindow_apply, gaborWindow_apply, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      Complex.norm_exp, Complex.norm_exp]
    have hre1 : (-(π : ℂ) * (‖phaseFst z + τ • t - phaseFst w‖ : ℂ) ^ 2).re =
        -π * ‖phaseFst z + τ • t - phaseFst w‖ ^ 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hre2 : (-(π : ℂ) * (‖phaseFst z - (1 - τ) • t - phaseFst w'‖ : ℂ) ^ 2).re =
        -π * ‖phaseFst z - (1 - τ) • t - phaseFst w'‖ ^ 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre1, hre2]
    have hpow : (2 : ℝ) ^ ((n : ℝ) / 4) * (2 : ℝ) ^ ((n : ℝ) / 4) =
        (2 : ℝ) ^ ((n : ℝ) / 2) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have hdiff : (phaseFst z + τ • t - phaseFst w) -
        (phaseFst z - (1 - τ) • t - phaseFst w') =
        t - (phaseFst w - phaseFst w') := by module
    have hsq : ‖t - (phaseFst w - phaseFst w')‖ ^ 2 ≤
        2 * (‖phaseFst z + τ • t - phaseFst w‖ ^ 2 +
          ‖phaseFst z - (1 - τ) • t - phaseFst w'‖ ^ 2) := by
      rw [← hdiff]
      have htri := norm_sub_le (phaseFst z + τ • t - phaseFst w)
        (phaseFst z - (1 - τ) • t - phaseFst w')
      nlinarith [sq_nonneg (‖phaseFst z + τ • t - phaseFst w‖ -
        ‖phaseFst z - (1 - τ) • t - phaseFst w'‖),
        norm_nonneg (phaseFst z + τ • t - phaseFst w),
        norm_nonneg (phaseFst z - (1 - τ) • t - phaseFst w'),
        norm_nonneg (phaseFst z + τ • t - phaseFst w -
          (phaseFst z - (1 - τ) • t - phaseFst w'))]
    set a := ‖phaseFst z + τ • t - phaseFst w‖ ^ 2
    set b := ‖phaseFst z - (1 - τ) • t - phaseFst w'‖ ^ 2
    calc (2 : ℝ) ^ ((n : ℝ) / 4) * Real.exp (-π * a) *
            ((2 : ℝ) ^ ((n : ℝ) / 4) * Real.exp (-π * b))
        = ((2 : ℝ) ^ ((n : ℝ) / 4) * (2 : ℝ) ^ ((n : ℝ) / 4)) *
            (Real.exp (-π * a) * Real.exp (-π * b)) := by ring
      _ = (2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-π * (a + b)) := by
          rw [hpow, ← Real.exp_add]; congr 2; ring
      _ ≤ (2 : ℝ) ^ ((n : ℝ) / 2) *
            Real.exp (-(π / 2) * ‖t - (phaseFst w - phaseFst w')‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) (by positivity)
  have hGhalf_int :
      Integrable (fun t : CoordinateSpace n ↦ Real.exp (-(π / 2) * ‖t‖ ^ 2)) := by
    let g := SchwartzMap.gaussian (V := CoordinateSpace n) (b := ((π / 2 : ℝ) : ℂ))
      (by simpa using div_pos Real.pi_pos two_pos)
    have heq : (fun t : CoordinateSpace n ↦ Real.exp (-(π / 2) * ‖t‖ ^ 2)) =
        fun t ↦ ‖g t‖ := by
      funext t
      rw [SchwartzMap.gaussian_apply, Complex.norm_exp]
      congr 1
      rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [heq]; exact (g.integrable (μ := volume)).norm
  set IG := ∫ t : CoordinateSpace n, Real.exp (-(π / 2) * ‖t‖ ^ 2)
  have hIG0 : 0 ≤ IG := integral_nonneg fun _ ↦ Real.exp_nonneg _
  have hF_bd : ∀ (t : CoordinateSpace n) (w w' : CoordinateSpace (n + n)),
      ‖F (t, (w, w'))‖ ≤
        (‖gaborTransform u w‖ * ‖gaborTransform v w'‖ * (2 : ℝ) ^ ((n : ℝ) / 2)) *
          Real.exp (-(π / 2) * ‖t - (phaseFst w - phaseFst w')‖ ^ 2) := fun t w w' ↦ by
    dsimp only [F]
    rw [norm_mul, Circle.norm_coe, one_mul, norm_mul, norm_mul, RCLike.norm_conj, norm_mul]
    calc ‖gaborTransform u w‖ * ‖gaborAtom w (phaseFst z + τ • t)‖ *
            (‖gaborTransform v w'‖ * ‖gaborAtom w' (phaseFst z - (1 - τ) • t)‖)
        = (‖gaborTransform u w‖ * ‖gaborTransform v w'‖) *
            (‖gaborAtom w (phaseFst z + τ • t)‖ *
              ‖gaborAtom w' (phaseFst z - (1 - τ) • t)‖) := by ring
      _ ≤ (‖gaborTransform u w‖ * ‖gaborTransform v w'‖) *
            ((2 : ℝ) ^ ((n : ℝ) / 2) *
              Real.exp (-(π / 2) * ‖t - (phaseFst w - phaseFst w')‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hga_prod_le t w w') (by positivity)
      _ = _ := by ring
  have hF_int : Integrable F (volume.prod (volume.prod volume)) := by
    rw [MeasureTheory.integrable_prod_iff' hF_cont.aestronglyMeasurable]
    have hcol : ∀ q : CoordinateSpace (n + n) × CoordinateSpace (n + n),
        Integrable (fun t : CoordinateSpace n ↦ F (t, q)) := fun ⟨w, w'⟩ ↦ by
      have hdom : Integrable (fun t : CoordinateSpace n ↦
          (‖gaborTransform u w‖ * ‖gaborTransform v w'‖ * (2 : ℝ) ^ ((n : ℝ) / 2)) *
            Real.exp (-(π / 2) * ‖t - (phaseFst w - phaseFst w')‖ ^ 2)) :=
        (hGhalf_int.comp_sub_right (phaseFst w - phaseFst w')).const_mul _
      exact hdom.mono'
        (hF_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
        (.of_forall fun t ↦ hF_bd t w w')
    refine ⟨.of_forall hcol, ?_⟩
    have houter : Integrable (fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
        ((2 : ℝ) ^ ((n : ℝ) / 2) * IG) *
          (‖gaborTransform u q.1‖ * ‖gaborTransform v q.2‖))
        (volume.prod volume) :=
      ((integrable_gaborTransform u).norm.mul_prod
        (integrable_gaborTransform v).norm).const_mul _
    refine houter.mono' hF_cont.aestronglyMeasurable.norm.prod_swap.integral_prod_right'
      (.of_forall fun ⟨w, w'⟩ ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hdom : Integrable (fun t : CoordinateSpace n ↦
        (‖gaborTransform u w‖ * ‖gaborTransform v w'‖ * (2 : ℝ) ^ ((n : ℝ) / 2)) *
          Real.exp (-(π / 2) * ‖t - (phaseFst w - phaseFst w')‖ ^ 2)) :=
      (hGhalf_int.comp_sub_right (phaseFst w - phaseFst w')).const_mul _
    calc ∫ t : CoordinateSpace n, ‖F (t, (w, w'))‖
        ≤ ∫ t : CoordinateSpace n,
            (‖gaborTransform u w‖ * ‖gaborTransform v w'‖ * (2 : ℝ) ^ ((n : ℝ) / 2)) *
              Real.exp (-(π / 2) * ‖t - (phaseFst w - phaseFst w')‖ ^ 2) :=
          integral_mono (hcol (w, w')).norm hdom fun t ↦ hF_bd t w w'
      _ = (‖gaborTransform u w‖ * ‖gaborTransform v w'‖ *
            (2 : ℝ) ^ ((n : ℝ) / 2)) * IG := by
          rw [integral_const_mul]
          congr 1
          exact MeasureTheory.integral_sub_right_eq_self
            (μ := (volume : Measure (CoordinateSpace n)))
            (fun t : CoordinateSpace n ↦ Real.exp (-(π / 2) * ‖t‖ ^ 2))
            (phaseFst w - phaseFst w')
      _ = _ := by ring
  rw [wignerTau_def]
  have hlhs : (∫ t : CoordinateSpace n,
      (𝐞 (-⟪t, phaseSnd z⟫) : ℂ) *
        (u (phaseFst z + τ • t) * starRingEnd ℂ (v (phaseFst z - (1 - τ) • t)))) =
      ∫ t : CoordinateSpace n, ∫ q : CoordinateSpace (n + n) × CoordinateSpace (n + n),
        F (t, q) ∂(volume.prod volume) := by
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only [F]
    rw [gaborTransform_inversion u (phaseFst z + τ • t),
      gaborTransform_inversion v (phaseFst z - (1 - τ) • t),
      ← integral_conj, ← MeasureTheory.integral_prod_mul, ← integral_const_mul]
  rw [hlhs, MeasureTheory.integral_integral_swap hF_int,
    MeasureTheory.integral_prod _ hF_int.integral_prod_right]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  dsimp only
  refine integral_congr_ae (.of_forall fun w' ↦ ?_)
  dsimp only
  rw [wignerTau_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only [F]
  rw [map_mul]
  ring

/-- Gabor reproducing formula for `quadTau τ f u v` for any bounded measurable symbol `f`. -/
theorem quadTau_eq_double_integral_gabor {n : ℕ} (τ : ℝ)
    {f : CoordinateSpace (n + n) → ℂ} (hf_meas : AEStronglyMeasurable f volume)
    {M : ℝ} (hf_bd : ∀ z, ‖f z‖ ≤ M) (u v : 𝓢(CoordinateSpace n, ℂ)) :
    quadTau τ f u v =
      ∫ w : CoordinateSpace (n + n), ∫ w' : CoordinateSpace (n + n),
        gaborTransform u w * starRingEnd ℂ (gaborTransform v w') *
          quadTau τ f (gaborAtom w) (gaborAtom w') := by
  set M' := max M 0
  let Φ : CoordinateSpace (n + n) ×
      (CoordinateSpace (n + n) × CoordinateSpace (n + n)) → ℂ :=
    fun p ↦ f p.1 * (gaborTransform u p.2.1 * starRingEnd ℂ (gaborTransform v p.2.2) *
      wignerTau τ (gaborAtom p.2.1) (gaborAtom p.2.2) p.1)
  have hΦ_meas : AEStronglyMeasurable Φ (volume.prod (volume.prod volume)) := by
    have h1 : AEStronglyMeasurable
        (fun p : CoordinateSpace (n + n) × (CoordinateSpace (n + n) × CoordinateSpace (n + n)) ↦
          f p.1) (volume.prod (volume.prod volume)) := hf_meas.comp_fst
    have h2 : Continuous
        (fun p : CoordinateSpace (n + n) × (CoordinateSpace (n + n) × CoordinateSpace (n + n)) ↦
          gaborTransform u p.2.1 * starRingEnd ℂ (gaborTransform v p.2.2)) :=
      ((continuous_gaborTransform u).comp (continuous_fst.comp continuous_snd)).mul
        (continuous_conj.comp ((continuous_gaborTransform v).comp
          (continuous_snd.comp continuous_snd)))
    exact h1.mul (h2.mul (continuous_wignerTau_gaborAtom_uncurry τ)).aestronglyMeasurable
  set IW := ∫ z : CoordinateSpace (n + n),
    ‖wignerTau τ (gaborWindow n) (gaborWindow n) z‖
  have hIW0 : 0 ≤ IW := integral_nonneg fun _ ↦ norm_nonneg _
  have hΦ_int : Integrable Φ (volume.prod (volume.prod volume)) := by
    rw [MeasureTheory.integrable_prod_iff' hΦ_meas]
    have hcol : ∀ q : CoordinateSpace (n + n) × CoordinateSpace (n + n),
        Integrable (fun z : CoordinateSpace (n + n) ↦ Φ (z, q)) := fun ⟨w, w'⟩ ↦ by
      set s := w' + phaseJoin n ((1 - τ) • phaseFst (w - w'), τ • phaseSnd (w - w'))
      have hdom : Integrable (fun z : CoordinateSpace (n + n) ↦
          (M' * (‖gaborTransform u w‖ * ‖gaborTransform v w'‖)) *
            ‖wignerTau τ (gaborWindow n) (gaborWindow n) (z - s)‖) :=
        ((integrable_wignerTau τ (gaborWindow n) (gaborWindow n)).norm.comp_sub_right
          s).const_mul _
      refine hdom.mono' ?_ (.of_forall fun z ↦ ?_)
      · dsimp only [Φ]
        exact hf_meas.mul ((continuous_const.mul
          (continuous_wignerTau τ (gaborAtom w) (gaborAtom w'))).aestronglyMeasurable)
      · dsimp only [Φ]
        rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, norm_wignerTau_gaborAtom_eq,
          show z - w' - phaseJoin n ((1 - τ) • phaseFst (w - w'),
            τ • phaseSnd (w - w')) = z - s by simp only [s]; abel]
        have hfz : ‖f z‖ ≤ M' := (hf_bd z).trans (le_max_left _ _)
        calc ‖f z‖ * (‖gaborTransform u w‖ * ‖gaborTransform v w'‖ *
                ‖wignerTau τ (gaborWindow n) (gaborWindow n) (z - s)‖)
            ≤ M' * (‖gaborTransform u w‖ * ‖gaborTransform v w'‖ *
                ‖wignerTau τ (gaborWindow n) (gaborWindow n) (z - s)‖) := by gcongr
          _ = _ := by ring
    refine ⟨.of_forall hcol, ?_⟩
    have houter : Integrable (fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
        (M' * IW) * (‖gaborTransform u q.1‖ * ‖gaborTransform v q.2‖))
        (volume.prod volume) :=
      ((integrable_gaborTransform u).norm.mul_prod (integrable_gaborTransform v).norm).const_mul _
    refine houter.mono' hΦ_meas.norm.prod_swap.integral_prod_right'
      (.of_forall fun ⟨w, w'⟩ ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    set s := w' + phaseJoin n ((1 - τ) • phaseFst (w - w'), τ • phaseSnd (w - w'))
    have hdom : Integrable (fun z : CoordinateSpace (n + n) ↦
        (M' * (‖gaborTransform u w‖ * ‖gaborTransform v w'‖)) *
          ‖wignerTau τ (gaborWindow n) (gaborWindow n) (z - s)‖) :=
      ((integrable_wignerTau τ (gaborWindow n) (gaborWindow n)).norm.comp_sub_right
        s).const_mul _
    calc ∫ z : CoordinateSpace (n + n), ‖Φ (z, (w, w'))‖
        ≤ ∫ z : CoordinateSpace (n + n),
            (M' * (‖gaborTransform u w‖ * ‖gaborTransform v w'‖)) *
              ‖wignerTau τ (gaborWindow n) (gaborWindow n) (z - s)‖ := by
          refine integral_mono (hcol (w, w')).norm hdom fun z ↦ ?_
          dsimp only [Φ]
          rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, norm_wignerTau_gaborAtom_eq,
            show z - w' - phaseJoin n ((1 - τ) • phaseFst (w - w'),
              τ • phaseSnd (w - w')) = z - s by simp only [s]; abel]
          have hfz : ‖f z‖ ≤ M' := (hf_bd z).trans (le_max_left _ _)
          calc ‖f z‖ * (‖gaborTransform u w‖ * ‖gaborTransform v w'‖ *
                  ‖wignerTau τ (gaborWindow n) (gaborWindow n) (z - s)‖)
              ≤ M' * (‖gaborTransform u w‖ * ‖gaborTransform v w'‖ *
                  ‖wignerTau τ (gaborWindow n) (gaborWindow n) (z - s)‖) := by gcongr
            _ = _ := by ring
      _ = M' * (‖gaborTransform u w‖ * ‖gaborTransform v w'‖) * IW := by
          rw [integral_const_mul]
          congr 1
          exact MeasureTheory.integral_sub_right_eq_self
            (μ := (volume : Measure (CoordinateSpace (n + n))))
            (fun z : CoordinateSpace (n + n) ↦
              ‖wignerTau τ (gaborWindow n) (gaborWindow n) z‖) s
      _ = _ := by ring
  rw [quadTau_def]
  have hlhs : (∫ z : CoordinateSpace (n + n), f z * wignerTau τ u v z) =
      ∫ z : CoordinateSpace (n + n), ∫ q : CoordinateSpace (n + n) × CoordinateSpace (n + n),
        Φ (z, q) ∂(volume.prod volume) := by
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only [Φ]
    have hrow : Integrable (fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
        gaborTransform u q.1 * starRingEnd ℂ (gaborTransform v q.2) *
          wignerTau τ (gaborAtom q.1) (gaborAtom q.2) z) (volume.prod volume) := by
      obtain ⟨Cw, _, hCw⟩ := exists_one_add_norm_pow_mul_norm_wignerTau_le τ
        (gaborWindow n) (gaborWindow n) 0
      have hdom : Integrable (fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
          Cw * (‖gaborTransform u q.1‖ * ‖gaborTransform v q.2‖)) (volume.prod volume) :=
        ((integrable_gaborTransform u).norm.mul_prod
          (integrable_gaborTransform v).norm).const_mul Cw
      have h3 : Continuous
          (fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
            wignerTau τ (gaborAtom q.1) (gaborAtom q.2) z) :=
        (continuous_wignerTau_gaborAtom_uncurry τ).comp
          (continuous_const.prodMk continuous_id)
      have hmeas_q : AEStronglyMeasurable
          (fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
            gaborTransform u q.1 * starRingEnd ℂ (gaborTransform v q.2) *
              wignerTau τ (gaborAtom q.1) (gaborAtom q.2) z) (volume.prod volume) :=
        ((((continuous_gaborTransform u).comp continuous_fst).mul
          (continuous_conj.comp ((continuous_gaborTransform v).comp continuous_snd))).mul
          h3).aestronglyMeasurable
      refine hdom.mono' hmeas_q (.of_forall fun ⟨w, w'⟩ ↦ ?_)
      rw [norm_mul, norm_mul, RCLike.norm_conj, norm_wignerTau_gaborAtom_eq, mul_comm Cw]
      exact mul_le_mul_of_nonneg_left (by simpa using hCw _) (by positivity)
    rw [wignerTau_eq_double_integral_gabor τ u v z, ← MeasureTheory.integral_prod _ hrow,
      ← integral_const_mul]
  rw [hlhs, MeasureTheory.integral_integral_swap hΦ_int,
    MeasureTheory.integral_prod _ hΦ_int.integral_prod_right]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  dsimp only
  refine integral_congr_ae (.of_forall fun w' ↦ ?_)
  dsimp only
  rw [quadTau_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only [Φ]
  ring

end GaborReproducing


end TauCeti.Symbol
