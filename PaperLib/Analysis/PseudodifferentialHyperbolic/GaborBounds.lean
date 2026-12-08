/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the LICENSE file.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.WeylSymmetry
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Calculus.Hadamard
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.Decay

/-!
# Gabor Transform, Moyal Identity, and Anti-Wick Positivity

This file develops the phase-space Gaussian / Gabor toolkit for `wignerTau` and `quadTau`:

1. Normalized Gaussian window `gaborWindow`, phase-space atoms `gaborAtom`, and the continuous
   Gabor transform `gaborTransform`.
2. General Moyal identity for `wignerTau τ` at every `τ : ℝ`.
3. Closed Gaussian formula for `wignerTau τ (gaborWindow n) (gaborWindow n)`, specializing at
   `τ = 1/2` to the positive normalized kernel `gaussianKernel n z = 2^n exp(-2π ‖z‖²)`.
4. Rapid decay of `gaborTransform`, the anti-Wick identity for `gaussianConvolve`, the Gabor
   Parseval / `L²` isometry identities, and anti-Wick positivity.
-/

public section

open MeasureTheory Complex Real Filter Topology GaussianFourier
open scoped FourierTransform ContDiff RealInnerProductSpace InnerProductSpace SchwartzMap
  NNReal ENNReal

namespace TauCeti.Symbol

/-! ### Section 1: Gabor Window, Atoms, and Transform -/

section GaborDefs

/-- The `L²`-normalized Gaussian window `φ₀(x) = 2^{n/4} exp(-π ‖x‖²)`. -/
noncomputable def gaborWindow (n : ℕ) : 𝓢(CoordinateSpace n, ℂ) :=
  ((2 : ℝ) ^ ((n : ℝ) / 4)) •
    SchwartzMap.gaussian (V := CoordinateSpace n) (b := (π : ℂ)) (by simpa using Real.pi_pos)

theorem gaborWindow_apply {n : ℕ} (x : CoordinateSpace n) :
    gaborWindow n x = (((2 : ℝ) ^ ((n : ℝ) / 4) : ℝ) : ℂ) *
      Complex.exp (-(π : ℂ) * (‖x‖ : ℂ) ^ 2) := by
  simp [gaborWindow, SchwartzMap.gaussian_apply, Complex.real_smul]

@[simp]
theorem starRingEnd_gaborWindow {n : ℕ} (x : CoordinateSpace n) :
    starRingEnd ℂ (gaborWindow n x) = gaborWindow n x := by
  rw [gaborWindow_apply, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp [map_mul, map_neg, map_pow, Complex.conj_ofReal]

theorem norm_gaborWindow_sq {n : ℕ} (x : CoordinateSpace n) :
    ‖gaborWindow n x‖ ^ 2 = (2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-2 * π * ‖x‖ ^ 2) := by
  rw [gaborWindow_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), Complex.norm_exp]
  have hre : (-(π : ℂ) * (‖x‖ : ℂ) ^ 2).re = -π * ‖x‖ ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre, ← Real.exp_nat_mul, ← Real.rpow_natCast ((2 : ℝ) ^ ((n : ℝ) / 4)) 2,
    ← Real.rpow_mul (by norm_num)]
  congr 1 <;> ring_nf

@[simp]
theorem norm_toLp_gaborWindow_sq (n : ℕ) :
    ‖(gaborWindow n).toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 = 1 := by
  have h := congrArg Complex.re (quadTau_half_one_self (gaborWindow n))
  rw [← Complex.ofReal_pow, Complex.ofReal_re] at h
  rw [← h, quadTau_half_one]
  have h1 : (fun x : CoordinateSpace n ↦
      gaborWindow n x * starRingEnd ℂ (gaborWindow n x)) =
      fun x : CoordinateSpace n ↦ ((‖gaborWindow n x‖ ^ 2 : ℝ) : ℂ) := by
    funext x
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h1]
  have hof : (∫ x : CoordinateSpace n, ((‖gaborWindow n x‖ ^ 2 : ℝ) : ℂ)).re =
      ∫ x : CoordinateSpace n, ‖gaborWindow n x‖ ^ 2 :=
    (congrArg Complex.re (integral_ofReal (f := fun x : CoordinateSpace n ↦
      ‖gaborWindow n x‖ ^ 2))).trans (Complex.ofReal_re _)
  rw [hof]
  simp_rw [norm_gaborWindow_sq, integral_const_mul]
  have hgauss := integral_rexp_neg_mul_sq_norm (V := CoordinateSpace n) (b := 2 * π)
    (by positivity)
  have hfin : Module.finrank ℝ (CoordinateSpace n) = n := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n
    rw [finrank_euclideanSpace_fin]
  rw [hfin] at hgauss
  have harg : (fun x : CoordinateSpace n ↦ Real.exp (-2 * π * ‖x‖ ^ 2)) =
      fun x : CoordinateSpace n ↦ Real.exp (-(2 * π) * ‖x‖ ^ 2) := by
    funext x; congr 1; ring
  rw [harg, hgauss]
  have hdiv : π / (2 * π) = (2 : ℝ)⁻¹ := by
    field_simp [Real.pi_ne_zero]
  rw [hdiv, Real.inv_rpow (by norm_num), mul_inv_cancel₀ (by positivity)]

/-- The phase-space Gabor atom `g_w = U_w φ₀` centered at `w ∈ ℝ^{2n}`. -/
noncomputable def gaborAtom {n : ℕ} (w : CoordinateSpace (n + n)) :
    𝓢(CoordinateSpace n, ℂ) :=
  schwartzTranslateMod w (gaborWindow n)

theorem gaborAtom_apply {n : ℕ} (w : CoordinateSpace (n + n)) (x : CoordinateSpace n) :
    gaborAtom w x = (𝐞 (⟪x, phaseSnd w⟫) : ℂ) * gaborWindow n (x - phaseFst w) := by
  rw [gaborAtom, schwartzTranslateMod_apply]

@[simp]
theorem norm_toLp_gaborAtom_sq {n : ℕ} (w : CoordinateSpace (n + n)) :
    ‖(gaborAtom w).toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 = 1 := by
  rw [gaborAtom, norm_toLp_schwartzTranslateMod, norm_toLp_gaborWindow_sq]

/-- The continuous Gabor transform `V u w = ∫ x, u x * conj(g_w x)`. -/
noncomputable def gaborTransform {n : ℕ} (u : 𝓢(CoordinateSpace n, ℂ))
    (w : CoordinateSpace (n + n)) : ℂ :=
  ∫ x : CoordinateSpace n, u x * starRingEnd ℂ (gaborAtom w x)

theorem gaborTransform_def {n : ℕ} (u : 𝓢(CoordinateSpace n, ℂ))
    (w : CoordinateSpace (n + n)) :
    gaborTransform u w = ∫ x : CoordinateSpace n, u x * starRingEnd ℂ (gaborAtom w x) := by
  rw [gaborTransform]

theorem continuous_gaborTransform {n : ℕ} (u : 𝓢(CoordinateSpace n, ℂ)) :
    Continuous (gaborTransform u) := by
  refine continuous_of_dominated
    (bound := fun x : CoordinateSpace n ↦ (2 : ℝ) ^ ((n : ℝ) / 4) * ‖u x‖) ?_ ?_ ?_ ?_
  · intro w
    exact (u.continuous.mul (continuous_conj.comp (gaborAtom w).continuous)).aestronglyMeasurable
  · intro w
    refine .of_forall fun x ↦ ?_
    rw [norm_mul, RCLike.norm_conj, gaborAtom_apply, norm_mul, Circle.norm_coe, one_mul,
      gaborWindow_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), Complex.norm_exp]
    have hre : (-(π : ℂ) * (‖x - phaseFst w‖ : ℂ) ^ 2).re =
        -π * ‖x - phaseFst w‖ ^ 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre, mul_comm ‖u x‖]
    have hexp : Real.exp (-π * ‖x - phaseFst w‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg ‖x - phaseFst w‖])
    calc (2 : ℝ) ^ ((n : ℝ) / 4) * Real.exp (-π * ‖x - phaseFst w‖ ^ 2) * ‖u x‖
        ≤ (2 : ℝ) ^ ((n : ℝ) / 4) * 1 * ‖u x‖ := by gcongr
      _ = (2 : ℝ) ^ ((n : ℝ) / 4) * ‖u x‖ := by ring
  · exact (u.integrable (μ := volume)).norm.const_mul _
  · refine .of_forall fun x ↦ ?_
    have hg : Continuous (fun w : CoordinateSpace (n + n) ↦ gaborAtom w x) := by
      simp_rw [gaborAtom_apply]
      have h1 : Continuous
          (fun w : CoordinateSpace (n + n) ↦ (𝐞 (⟪x, phaseSnd w⟫) : ℂ)) :=
        continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          (continuous_const.inner continuous_phaseSnd))
      have h2 : Continuous (fun w : CoordinateSpace (n + n) ↦ gaborWindow n (x - phaseFst w)) :=
        (gaborWindow n).continuous.comp (continuous_const.sub continuous_phaseFst)
      exact h1.mul h2
    exact continuous_const.mul (continuous_conj.comp hg)

end GaborDefs

/-! ### Section 2: General Moyal Identity -/

section Moyal

private noncomputable def shearEquiv (n : ℕ) (τ : ℝ) :
    (CoordinateSpace n × CoordinateSpace n) ≃L[ℝ] (CoordinateSpace n × CoordinateSpace n) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ (p.1 + τ • p.2, p.1 - (1 - τ) • p.2)
      invFun := fun q ↦ ((1 - τ) • q.1 + τ • q.2, q.1 - q.2)
      map_add' := fun ⟨x₁, t₁⟩ ⟨x₂, t₂⟩ ↦
        Prod.ext (by dsimp; module) (by dsimp; module)
      map_smul' := fun c ⟨x, t⟩ ↦ Prod.ext (by dsimp; module) (by dsimp; module)
      left_inv := fun ⟨x, t⟩ ↦ Prod.ext (by dsimp; module) (by dsimp; module)
      right_inv := fun ⟨a, b⟩ ↦ Prod.ext (by dsimp; module) (by dsimp; module) }

private theorem measurePreserving_shearEquiv (n : ℕ) (τ : ℝ) :
    MeasurePreserving (shearEquiv n τ) volume volume := by
  let S₁ : CoordinateSpace n × CoordinateSpace n → CoordinateSpace n × CoordinateSpace n :=
    fun p ↦ (p.1 + τ • p.2, p.2)
  let S₂ : CoordinateSpace n × CoordinateSpace n → CoordinateSpace n × CoordinateSpace n :=
    fun p ↦ (p.1, p.1 - p.2)
  have hS₁_meas : Measurable S₁ := (by fun_prop : Continuous S₁).measurable
  have hS₂_meas : Measurable S₂ := (by fun_prop : Continuous S₂).measurable
  have hS₁ : MeasurePreserving S₁ volume volume := by
    refine ⟨hS₁_meas, ?_⟩
    ext s hs
    rw [Measure.map_apply hS₁_meas hs, Measure.volume_eq_prod,
      ← lintegral_indicator_one (hs.preimage hS₁_meas),
      ← lintegral_indicator_one hs,
      MeasureTheory.lintegral_prod_symm _ (measurable_one.indicator
        (hs.preimage hS₁_meas)).aemeasurable,
      MeasureTheory.lintegral_prod_symm _ (measurable_one.indicator hs).aemeasurable]
    refine lintegral_congr fun t ↦ ?_
    have hshift := MeasureTheory.lintegral_add_right_eq_self
      (μ := (volume : Measure (CoordinateSpace n)))
      (fun x : CoordinateSpace n ↦
        s.indicator (1 : CoordinateSpace n × CoordinateSpace n → ℝ≥0∞) (x, t)) (τ • t)
    refine (lintegral_congr fun x ↦ ?_).trans hshift
    simp only [Set.indicator, Pi.one_apply, S₁]
    rfl
  have hS₂ : MeasurePreserving S₂ volume volume := by
    refine ⟨hS₂_meas, ?_⟩
    ext s hs
    rw [Measure.map_apply hS₂_meas hs, Measure.volume_eq_prod,
      ← lintegral_indicator_one (hs.preimage hS₂_meas),
      ← lintegral_indicator_one hs,
      MeasureTheory.lintegral_prod _ (measurable_one.indicator
        (hs.preimage hS₂_meas)).aemeasurable,
      MeasureTheory.lintegral_prod _ (measurable_one.indicator hs).aemeasurable]
    refine lintegral_congr fun a ↦ ?_
    have hneg := (Measure.measurePreserving_neg
      (volume : Measure (CoordinateSpace n))).lintegral_comp_emb
      (Homeomorph.neg _).measurableEmbedding
      (fun t : CoordinateSpace n ↦
        s.indicator (1 : CoordinateSpace n × CoordinateSpace n → ℝ≥0∞) (a, a + t))
    have hshift := MeasureTheory.lintegral_add_left_eq_self
      (μ := (volume : Measure (CoordinateSpace n)))
      (fun t : CoordinateSpace n ↦
        s.indicator (1 : CoordinateSpace n × CoordinateSpace n → ℝ≥0∞) (a, t)) a
    have hcomb : ∫⁻ t : CoordinateSpace n,
        s.indicator (1 : CoordinateSpace n × CoordinateSpace n → ℝ≥0∞) (a, a - t) =
        ∫⁻ t : CoordinateSpace n,
        s.indicator (1 : CoordinateSpace n × CoordinateSpace n → ℝ≥0∞) (a, t) := by
      calc ∫⁻ t : CoordinateSpace n,
            s.indicator (1 : CoordinateSpace n × CoordinateSpace n → ℝ≥0∞) (a, a - t)
          = ∫⁻ t : CoordinateSpace n, s.indicator
              (1 : CoordinateSpace n × CoordinateSpace n → ℝ≥0∞) (a, a + -t) := by
              refine lintegral_congr fun t ↦ ?_; rw [sub_eq_add_neg]
        _ = ∫⁻ t : CoordinateSpace n, s.indicator
              (1 : CoordinateSpace n × CoordinateSpace n → ℝ≥0∞) (a, a + t) := hneg
        _ = _ := hshift
    refine (lintegral_congr fun t ↦ ?_).trans hcomb
    simp only [Set.indicator, Pi.one_apply, S₂]
    rfl
  have hcomp : (shearEquiv n τ : CoordinateSpace n × CoordinateSpace n →
      CoordinateSpace n × CoordinateSpace n) = S₂ ∘ S₁ := by
    funext ⟨x, t⟩
    change (x + τ • t, x - (1 - τ) • t) = (x + τ • t, (x + τ • t) - t)
    refine Prod.ext rfl ?_
    module
  rw [hcomp]
  exact hS₂.comp hS₁

/-- **Moyal's identity** for the `τ`-Wigner distribution at arbitrary `τ : ℝ`:
`∫ W_τ(u, v) · conj(W_τ(φ, ψ)) = ⟪u, φ⟫ · conj(⟪v, ψ⟫)`. -/
theorem integral_wignerTau_mul_conj {n : ℕ} (τ : ℝ)
    (u v φ ψ : 𝓢(CoordinateSpace n, ℂ)) :
    ∫ z : CoordinateSpace (n + n),
        wignerTau τ u v z * starRingEnd ℂ (wignerTau τ φ ψ z) =
      (∫ x : CoordinateSpace n, u x * starRingEnd ℂ (φ x)) *
        starRingEnd ℂ (∫ y : CoordinateSpace n, v y * starRingEnd ℂ (ψ y)) := by
  have hint_z : Integrable (fun z : CoordinateSpace (n + n) ↦
      wignerTau τ u v z * starRingEnd ℂ (wignerTau τ φ ψ z)) := by
    obtain ⟨C, hC0, hC⟩ := exists_one_add_norm_pow_mul_norm_wignerTau_le τ φ ψ 0
    have hcont : Continuous (fun z : CoordinateSpace (n + n) ↦
        wignerTau τ u v z * starRingEnd ℂ (wignerTau τ φ ψ z)) :=
      (continuous_wignerTau τ u v).mul (continuous_conj.comp (continuous_wignerTau τ φ ψ))
    refine ((integrable_wignerTau τ u v).norm.const_mul C).mono' hcont.aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [norm_mul, RCLike.norm_conj, mul_comm]
    have hcz : ‖wignerTau τ φ ψ z‖ ≤ C := by simpa using hC z
    exact mul_le_mul_of_nonneg_right hcz (norm_nonneg _)
  rw [integral_phaseSpace_eq_double hint_z]
  have hslice : ∀ x : CoordinateSpace n,
      (∫ ζ : CoordinateSpace n,
        wignerTau τ u v (phaseJoin n (x, ζ)) *
          starRingEnd ℂ (wignerTau τ φ ψ (phaseJoin n (x, ζ)))) =
      ∫ t : CoordinateSpace n,
        wignerKernelSchwartz τ u v (x, t) *
          starRingEnd ℂ (wignerKernelSchwartz τ φ ψ (x, t)) := fun x ↦ by
    let U := SchwartzMap.sliceRightCLM ℂ x (wignerKernelSchwartz τ u v)
    let Φ := SchwartzMap.sliceRightCLM ℂ x (wignerKernelSchwartz τ φ ψ)
    have hpl := SchwartzMap.integral_inner_fourier_fourier Φ U
    have hlhs : (∫ ζ : CoordinateSpace n,
        wignerTau τ u v (phaseJoin n (x, ζ)) *
          starRingEnd ℂ (wignerTau τ φ ψ (phaseJoin n (x, ζ)))) =
        ∫ ζ : CoordinateSpace n, ⟪(𝓕 Φ : 𝓢(CoordinateSpace n, ℂ)) ζ,
          (𝓕 U : 𝓢(CoordinateSpace n, ℂ)) ζ⟫_ℂ := by
      refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
      dsimp only
      rw [wignerTau_eq_fourier_slice, wignerTau_eq_fourier_slice]
      simp only [phaseFst_phaseJoin, phaseSnd_phaseJoin, RCLike.inner_apply,
        SchwartzMap.fourier_coe]
      rfl
    rw [hlhs, hpl]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [RCLike.inner_apply, U, Φ, SchwartzMap.sliceRightCLM_apply]
  simp_rw [hslice]
  have hcomp_pt : ∀ p : CoordinateSpace n × CoordinateSpace n,
      wignerKernelSchwartz τ u v p * starRingEnd ℂ (wignerKernelSchwartz τ φ ψ p) =
        (u (shearEquiv n τ p).1 * starRingEnd ℂ (φ (shearEquiv n τ p).1)) *
          starRingEnd ℂ (v (shearEquiv n τ p).2 *
            starRingEnd ℂ (ψ (shearEquiv n τ p).2)) := by
    intro ⟨x, t⟩
    simp only [wignerKernelSchwartz_apply, map_mul, starRingEnd_self_apply]
    change u (x + τ • t) * starRingEnd ℂ (v (x - (1 - τ) • t)) *
        (starRingEnd ℂ (φ (x + τ • t)) * ψ (x - (1 - τ) • t)) =
      u (x + τ • t) * starRingEnd ℂ (φ (x + τ • t)) *
        (starRingEnd ℂ (v (x - (1 - τ) • t)) * ψ (x - (1 - τ) • t))
    ring
  have hfactor1 :
      Integrable (fun x : CoordinateSpace n ↦ u x * starRingEnd ℂ (φ x)) volume := by
    obtain ⟨C, hC⟩ := φ.decay' 0 0
    refine ((u.integrable (μ := volume)).norm.const_mul C).mono'
      (u.continuous.mul (continuous_conj.comp φ.continuous)).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [norm_mul, RCLike.norm_conj, mul_comm]
    have hφx : ‖φ x‖ ≤ C := by
      have h := hC x
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
      exact h
    exact mul_le_mul_of_nonneg_right hφx (norm_nonneg _)
  have hfactor2 : Integrable
      (fun y : CoordinateSpace n ↦ starRingEnd ℂ (v y * starRingEnd ℂ (ψ y))) volume := by
    obtain ⟨C, hC⟩ := ψ.decay' 0 0
    refine ((v.integrable (μ := volume)).norm.const_mul C).mono'
      (continuous_conj.comp (v.continuous.mul
        (continuous_conj.comp ψ.continuous))).aestronglyMeasurable (.of_forall fun y ↦ ?_)
    rw [RCLike.norm_conj, norm_mul, RCLike.norm_conj, mul_comm]
    have hψy : ‖ψ y‖ ≤ C := by
      have h := hC y
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
      exact h
    exact mul_le_mul_of_nonneg_right hψy (norm_nonneg _)
  have hprod_int : Integrable (fun p : CoordinateSpace n × CoordinateSpace n ↦
      wignerKernelSchwartz τ u v p * starRingEnd ℂ (wignerKernelSchwartz τ φ ψ p))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    have hq_int : Integrable (fun q : CoordinateSpace n × CoordinateSpace n ↦
        (u q.1 * starRingEnd ℂ (φ q.1)) *
          starRingEnd ℂ (v q.2 * starRingEnd ℂ (ψ q.2))) volume := by
      rw [Measure.volume_eq_prod]
      exact hfactor1.mul_prod hfactor2
    have hpull := ((measurePreserving_shearEquiv n τ).integrable_comp_emb
      (shearEquiv n τ).toHomeomorph.measurableEmbedding).mpr hq_int
    exact hpull.congr (.of_forall fun p ↦ (hcomp_pt p).symm)
  rw [← MeasureTheory.integral_prod _ hprod_int, ← Measure.volume_eq_prod]
  simp_rw [hcomp_pt]
  rw [(measurePreserving_shearEquiv n τ).integral_comp
    (shearEquiv n τ).toHomeomorph.measurableEmbedding
    (fun q : CoordinateSpace n × CoordinateSpace n ↦
      (u q.1 * starRingEnd ℂ (φ q.1)) *
        starRingEnd ℂ (v q.2 * starRingEnd ℂ (ψ q.2))),
    Measure.volume_eq_prod,
    MeasureTheory.integral_prod_mul
      (f := fun x : CoordinateSpace n ↦ u x * starRingEnd ℂ (φ x))
      (g := fun y : CoordinateSpace n ↦ starRingEnd ℂ (v y * starRingEnd ℂ (ψ y))),
    integral_conj]

end Moyal

/-! ### Section 3: Closed Gaussian Formula for `W_τ(φ₀, φ₀)` -/

section GaussianWigner

private theorem wignerAlpha_ge_half (τ : ℝ) : (1 : ℝ) / 2 ≤ τ ^ 2 + (1 - τ) ^ 2 := by
  nlinarith [sq_nonneg (τ - 1 / 2)]

private theorem wignerAlpha_pos (τ : ℝ) : 0 < τ ^ 2 + (1 - τ) ^ 2 :=
  lt_of_lt_of_le (by norm_num) (wignerAlpha_ge_half τ)

/-- Exact Gaussian formula for `wignerTau τ (gaborWindow n) (gaborWindow n)` for all `τ : ℝ`. -/
theorem wignerTau_gaborWindow {n : ℕ} (τ : ℝ) (z : CoordinateSpace (n + n)) :
    wignerTau τ (gaborWindow n) (gaborWindow n) z =
      (((2 / (τ ^ 2 + (1 - τ) ^ 2)) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp ((((2 * π * (2 * τ - 1) / (τ ^ 2 + (1 - τ) ^ 2)) *
          ⟪phaseFst z, phaseSnd z⟫ : ℝ) : ℂ) * Complex.I -
          (((π / (τ ^ 2 + (1 - τ) ^ 2)) * ‖z‖ ^ 2 : ℝ) : ℂ)) := by
  set α : ℝ := τ ^ 2 + (1 - τ) ^ 2
  have hα : 0 < α := wignerAlpha_pos τ
  have hα_ne : α ≠ 0 := hα.ne'
  set β : ℝ := (2 * τ - 1) / α
  set x := phaseFst z
  set ζ := phaseSnd z
  rw [wignerTau_def]
  have hshift := MeasureTheory.integral_add_right_eq_self
    (μ := (volume : Measure (CoordinateSpace n)))
    (fun t : CoordinateSpace n ↦
      (𝐞 (-⟪t, ζ⟫) : ℂ) *
        (gaborWindow n (x + τ • t) * starRingEnd ℂ (gaborWindow n (x - (1 - τ) • t))))
    (-(β • x))
  rw [← hshift]
  have hintegrand : ∀ s : CoordinateSpace n,
      (𝐞 (-⟪s + -(β • x), ζ⟫) : ℂ) *
        (gaborWindow n (x + τ • (s + -(β • x))) *
          starRingEnd ℂ (gaborWindow n (x - (1 - τ) • (s + -(β • x))))) =
      ((((2 : ℝ) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp ((((2 * π * β) * ⟪x, ζ⟫ : ℝ) : ℂ) * Complex.I -
          (((π / α) * ‖x‖ ^ 2 : ℝ) : ℂ))) *
        Complex.exp (-((π * α : ℝ) : ℂ) * (‖s‖ : ℂ) ^ 2 +
          (-(2 * (π : ℂ) * Complex.I)) * (⟪ζ, s⟫ : ℂ)) := fun s ↦ by
    rw [starRingEnd_gaborWindow, gaborWindow_apply, gaborWindow_apply,
      Real.fourierChar_apply]
    have hpow : ((((2 : ℝ) ^ ((n : ℝ) / 4) : ℝ) : ℂ) *
        (((2 : ℝ) ^ ((n : ℝ) / 4) : ℝ) : ℂ)) =
        (((2 : ℝ) ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add (by norm_num)]
      congr 2; ring
    have hnorm : ‖x + τ • (s + -(β • x))‖ ^ 2 +
        ‖x - (1 - τ) • (s + -(β • x))‖ ^ 2 =
        (1 / α) * ‖x‖ ^ 2 + α * ‖s‖ ^ 2 := by
      set t := s + -(β • x)
      have h1 : ‖x + τ • t‖ ^ 2 =
          ‖x‖ ^ 2 + 2 * τ * ⟪x, t⟫ + τ ^ 2 * ‖t‖ ^ 2 := by
        rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      have h2 : ‖x - (1 - τ) • t‖ ^ 2 =
          ‖x‖ ^ 2 - 2 * (1 - τ) * ⟪x, t⟫ + (1 - τ) ^ 2 * ‖t‖ ^ 2 := by
        rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      have ht_norm : ‖t‖ ^ 2 = ‖s‖ ^ 2 - 2 * β * ⟪x, s⟫ + β ^ 2 * ‖x‖ ^ 2 := by
        change ‖s + -(β • x)‖ ^ 2 = _
        rw [← sub_eq_add_neg, norm_sub_sq_real, inner_smul_right, real_inner_comm s x,
          norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      have ht_inner : ⟪x, t⟫ = ⟪x, s⟫ - β * ‖x‖ ^ 2 := by
        change ⟪x, s + -(β • x)⟫ = _
        rw [inner_add_right, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
        ring
      rw [h1, h2, ht_norm, ht_inner]
      have hα_def : τ ^ 2 + (1 - τ) ^ 2 = α := rfl
      have hkey : 2 - 2 * (2 * τ - 1) * β + α * β ^ 2 = 1 / α := by
        simp only [β]
        field_simp [hα_ne]
        linear_combination 2 * hα_def
      have hcross : 2 * (2 * τ - 1) - 2 * α * β = 0 := by
        simp only [β]
        field_simp [hα_ne]
        ring
      linear_combination ‖x‖ ^ 2 * hkey + ⟪x, s⟫ * hcross +
        (‖s‖ ^ 2 - 2 * β * ⟪x, s⟫ + β ^ 2 * ‖x‖ ^ 2) * hα_def
    have hinner : -⟪s + -(β • x), ζ⟫ = β * ⟪x, ζ⟫ - ⟪ζ, s⟫ := by
      rw [inner_add_left, inner_neg_left, inner_smul_left, real_inner_comm s ζ]
      simp only [conj_trivial]
      ring
    calc Complex.exp (((2 * π * -⟪s + -(β • x), ζ⟫ : ℝ) : ℂ) * Complex.I) *
          ((((2 : ℝ) ^ ((n : ℝ) / 4) : ℝ) : ℂ) *
              Complex.exp (-(π : ℂ) * (‖x + τ • (s + -(β • x))‖ : ℂ) ^ 2) *
            ((((2 : ℝ) ^ ((n : ℝ) / 4) : ℝ) : ℂ) *
              Complex.exp (-(π : ℂ) * (‖x - (1 - τ) • (s + -(β • x))‖ : ℂ) ^ 2)))
        = (((2 : ℝ) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
            (Complex.exp (((2 * π * -⟪s + -(β • x), ζ⟫ : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-(π : ℂ) * (‖x + τ • (s + -(β • x))‖ : ℂ) ^ 2) *
              Complex.exp (-(π : ℂ) *
                (‖x - (1 - τ) • (s + -(β • x))‖ : ℂ) ^ 2)) := by
            rw [← hpow]; ring
      _ = (((2 : ℝ) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp ((((2 * π * β) * ⟪x, ζ⟫ : ℝ) : ℂ) * Complex.I -
              (((π / α) * ‖x‖ ^ 2 : ℝ) : ℂ) +
              (-((π * α : ℝ) : ℂ) * (‖s‖ : ℂ) ^ 2 +
                (-(2 * (π : ℂ) * Complex.I)) * (⟪ζ, s⟫ : ℂ))) := by
            rw [← Complex.exp_add, ← Complex.exp_add]
            congr 2
            have hnormC : ((‖x + τ • (s + -(β • x))‖ : ℂ) ^ 2 +
                (‖x - (1 - τ) • (s + -(β • x))‖ : ℂ) ^ 2) =
                ((1 / α) * ‖x‖ ^ 2 + α * ‖s‖ ^ 2 : ℝ) := by
              rw [← hnorm]; push_cast; rfl
            rw [hinner]
            calc (((2 * π * (β * ⟪x, ζ⟫ - ⟪ζ, s⟫) : ℝ) : ℂ) * Complex.I +
                  -(π : ℂ) * (‖x + τ • (s + -(β • x))‖ : ℂ) ^ 2) +
                  -(π : ℂ) * (‖x - (1 - τ) • (s + -(β • x))‖ : ℂ) ^ 2
                = ((2 * π * (β * ⟪x, ζ⟫ - ⟪ζ, s⟫) : ℝ) : ℂ) * Complex.I -
                    (π : ℂ) * ((‖x + τ • (s + -(β • x))‖ : ℂ) ^ 2 +
                      (‖x - (1 - τ) • (s + -(β • x))‖ : ℂ) ^ 2) := by ring
              _ = ((2 * π * (β * ⟪x, ζ⟫ - ⟪ζ, s⟫) : ℝ) : ℂ) * Complex.I -
                    (π : ℂ) * (((1 / α) * ‖x‖ ^ 2 + α * ‖s‖ ^ 2 : ℝ) : ℂ) := by
                  rw [hnormC]
              _ = _ := by push_cast; ring
      _ = _ := by rw [Complex.exp_add]; ring
  simp_rw [hintegrand, integral_const_mul]
  have hgauss := integral_cexp_neg_mul_sq_norm_add (V := CoordinateSpace n)
    (b := ((π * α : ℝ) : ℂ)) (by simpa using mul_pos Real.pi_pos hα)
    (-(2 * (π : ℂ) * Complex.I)) ζ
  have hfin : Module.finrank ℝ (CoordinateSpace n) = n := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n
    rw [finrank_euclideanSpace_fin]
  rw [hgauss, hfin]
  have hpow2 : ((((2 : ℝ) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
      ((π : ℂ) / ((π * α : ℝ) : ℂ)) ^ ((n : ℂ) / 2)) =
      (((2 / α) ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
    have hdiv : (π : ℂ) / ((π * α : ℝ) : ℂ) = ((α⁻¹ : ℝ) : ℂ) := by
      push_cast
      field_simp [Real.pi_ne_zero, hα_ne]
    rw [hdiv]
    have hexp_eq : ((n : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hexp_eq, ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_mul,
      ← Real.mul_rpow (by norm_num) (by positivity)]
    rfl
  have hz_sq : ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖ζ‖ ^ 2 := phaseJoin_norm_sq z
  have hcoeff : (-(2 * (π : ℂ) * Complex.I)) ^ 2 * (‖ζ‖ : ℂ) ^ 2 /
      (4 * ((π * α : ℝ) : ℂ)) = -(((π / α) * ‖ζ‖ ^ 2 : ℝ) : ℂ) := by
    rw [neg_sq, mul_pow, mul_pow, Complex.I_sq]
    push_cast
    field_simp [Real.pi_ne_zero, hα_ne]
    ring
  calc ((((2 : ℝ) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp ((((2 * π * β) * ⟪x, ζ⟫ : ℝ) : ℂ) * Complex.I -
            (((π / α) * ‖x‖ ^ 2 : ℝ) : ℂ))) *
        (((π : ℂ) / ((π * α : ℝ) : ℂ)) ^ ((n : ℂ) / 2) *
          Complex.exp ((-(2 * (π : ℂ) * Complex.I)) ^ 2 * (‖ζ‖ : ℂ) ^ 2 /
            (4 * ((π * α : ℝ) : ℂ))))
      = ((((2 : ℝ) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
          ((π : ℂ) / ((π * α : ℝ) : ℂ)) ^ ((n : ℂ) / 2)) *
        (Complex.exp ((((2 * π * β) * ⟪x, ζ⟫ : ℝ) : ℂ) * Complex.I -
            (((π / α) * ‖x‖ ^ 2 : ℝ) : ℂ)) *
          Complex.exp (-(((π / α) * ‖ζ‖ ^ 2 : ℝ) : ℂ))) := by rw [hcoeff]; ring
    _ = (((2 / α) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp ((((2 * π * (2 * τ - 1) / α) * ⟪x, ζ⟫ : ℝ) : ℂ) * Complex.I -
          (((π / α) * ‖z‖ ^ 2 : ℝ) : ℂ)) := by
        rw [hpow2, ← Complex.exp_add]
        congr 2
        rw [hz_sq]
        simp only [β]
        push_cast
        ring

/-- The normalized positive phase-space Gaussian kernel `G_n(z) = 2^n exp(-2π ‖z‖²)`. -/
noncomputable def gaussianKernel (n : ℕ) (z : CoordinateSpace (n + n)) : ℝ :=
  (2 : ℝ) ^ n * Real.exp (-2 * π * ‖z‖ ^ 2)

theorem gaussianKernel_nonneg (n : ℕ) (z : CoordinateSpace (n + n)) :
    0 ≤ gaussianKernel n z := by
  unfold gaussianKernel; positivity

theorem continuous_gaussianKernel (n : ℕ) : Continuous (gaussianKernel n) := by
  unfold gaussianKernel; fun_prop

@[simp]
theorem gaussianKernel_neg (n : ℕ) (z : CoordinateSpace (n + n)) :
    gaussianKernel n (-z) = gaussianKernel n z := by
  simp [gaussianKernel]

theorem wignerHalf_gaborWindow {n : ℕ} (z : CoordinateSpace (n + n)) :
    wignerTau (1 / 2) (gaborWindow n) (gaborWindow n) z = (gaussianKernel n z : ℂ) := by
  rw [wignerTau_gaborWindow]
  have hα : ((1 : ℝ) / 2) ^ 2 + (1 - (1 : ℝ) / 2) ^ 2 = 1 / 2 := by norm_num
  have h2τ : 2 * ((1 : ℝ) / 2) - 1 = 0 := by norm_num
  rw [hα, h2τ]
  have h4 : (2 : ℝ) / (1 / 2 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
  rw [h4, ← Real.rpow_mul (by norm_num)]
  have hexp : (2 : ℝ) * ((n : ℝ) / 2) = (n : ℝ) := by ring
  rw [hexp, Real.rpow_natCast]
  simp only [gaussianKernel, mul_zero, zero_div, zero_mul, Complex.ofReal_zero, zero_sub,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_exp]
  congr 2
  push_cast
  ring

theorem wignerHalf_gaborAtom {n : ℕ} (w z : CoordinateSpace (n + n)) :
    wignerTau (1 / 2) (gaborAtom w) (gaborAtom w) z = (gaussianKernel n (z - w) : ℂ) := by
  rw [gaborAtom, wignerTau_schwartzTranslateMod, wignerHalf_gaborWindow]

theorem integral_gaussianKernel (n : ℕ) :
    ∫ z : CoordinateSpace (n + n), gaussianKernel n z = 1 := by
  unfold gaussianKernel
  rw [integral_const_mul]
  have hgauss := integral_rexp_neg_mul_sq_norm (V := CoordinateSpace (n + n)) (b := 2 * π)
    (by positivity)
  have hfin : Module.finrank ℝ (CoordinateSpace (n + n)) = n + n := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + n))) = n + n
    rw [finrank_euclideanSpace_fin]
  rw [hfin] at hgauss
  have harg : (fun z : CoordinateSpace (n + n) ↦ Real.exp (-2 * π * ‖z‖ ^ 2)) =
      fun z : CoordinateSpace (n + n) ↦ Real.exp (-(2 * π) * ‖z‖ ^ 2) := by
    funext z; congr 1; ring
  rw [harg, hgauss]
  have hdiv : π / (2 * π) = (2 : ℝ)⁻¹ := by field_simp [Real.pi_ne_zero]
  have he : ((n + n : ℕ) : ℝ) / 2 = (n : ℝ) := by push_cast; ring
  rw [hdiv, he, Real.rpow_natCast, inv_pow, mul_inv_cancel₀ (by positivity)]

theorem integrable_one_add_norm_pow_mul_gaussianKernel (n M : ℕ) :
    Integrable (fun z : CoordinateSpace (n + n) ↦ (1 + ‖z‖) ^ M * gaussianKernel n z) := by
  let g := SchwartzMap.gaussian (V := CoordinateSpace (n + n)) (b := ((2 * π : ℝ) : ℂ))
    (by simpa using mul_pos two_pos Real.pi_pos)
  have hnorm : ∀ z : CoordinateSpace (n + n), gaussianKernel n z = (2 : ℝ) ^ n * ‖g z‖ := by
    intro z
    rw [gaussianKernel, SchwartzMap.gaussian_apply, Complex.norm_exp]
    congr 2
    rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have hdom : Integrable (fun z : CoordinateSpace (n + n) ↦
      ((2 : ℝ) ^ n * (2 : ℝ) ^ M) * (‖g z‖ + ‖z‖ ^ M * ‖g z‖)) :=
    ((g.integrable (μ := volume)).norm.add (g.integrable_pow_mul volume M)).const_mul _
  refine hdom.mono' (((continuous_const.add continuous_norm).pow M).mul
    (continuous_gaussianKernel n)).aestronglyMeasurable (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (gaussianKernel_nonneg n z)), hnorm z]
  have hpow : (1 + ‖z‖) ^ M ≤ (2 : ℝ) ^ M * (1 + ‖z‖ ^ M) := by
    rcases le_total 1 ‖z‖ with h1 | h1
    · calc (1 + ‖z‖) ^ M ≤ (2 * ‖z‖) ^ M := by gcongr; linarith
        _ = (2 : ℝ) ^ M * ‖z‖ ^ M := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ M * (1 + ‖z‖ ^ M) := by gcongr; linarith
    · calc (1 + ‖z‖) ^ M ≤ (2 : ℝ) ^ M := by gcongr; linarith
        _ = (2 : ℝ) ^ M * 1 := (mul_one _).symm
        _ ≤ (2 : ℝ) ^ M * (1 + ‖z‖ ^ M) := by
            gcongr; linarith [pow_nonneg (norm_nonneg z) M]
  calc (1 + ‖z‖) ^ M * ((2 : ℝ) ^ n * ‖g z‖)
      ≤ ((2 : ℝ) ^ M * (1 + ‖z‖ ^ M)) * ((2 : ℝ) ^ n * ‖g z‖) := by gcongr
    _ = ((2 : ℝ) ^ n * (2 : ℝ) ^ M) * (‖g z‖ + ‖z‖ ^ M * ‖g z‖) := by ring

theorem integrable_gaussianKernel (n : ℕ) :
    Integrable (gaussianKernel n) := by
  simpa using integrable_one_add_norm_pow_mul_gaussianKernel n 0

end GaussianWigner

/-! ### Section 4: Gabor Parseval and Anti-Wick Positivity -/

section AntiWick

theorem integral_gaussianKernel_mul_wignerHalf {n : ℕ}
    (u v : 𝓢(CoordinateSpace n, ℂ)) (w : CoordinateSpace (n + n)) :
    ∫ z : CoordinateSpace (n + n),
        (gaussianKernel n (z - w) : ℂ) * wignerTau (1 / 2) u v z =
      gaborTransform u w * starRingEnd ℂ (gaborTransform v w) := by
  have h := integral_wignerTau_mul_conj (1 / 2) u v (gaborAtom w) (gaborAtom w)
  simp_rw [wignerHalf_gaborAtom, Complex.conj_ofReal, mul_comm (wignerTau (1 / 2) u v _)] at h
  exact h

/-- Rapid decay of `gaborTransform u` on phase space `ℝ^{2n}`. -/
theorem exists_one_add_norm_pow_mul_norm_gaborTransform_le {n : ℕ}
    (u : 𝓢(CoordinateSpace n, ℂ)) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : CoordinateSpace (n + n),
      (1 + ‖w‖) ^ M * ‖gaborTransform u w‖ ≤ C := by
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    exists_one_add_norm_pow_mul_norm_wignerTau_le (1 / 2) u u (2 * M)
  set I := ∫ y : CoordinateSpace (n + n), (1 + ‖y‖) ^ (2 * M) * gaussianKernel n y
  have hI0 : 0 ≤ I :=
    integral_nonneg fun y ↦ mul_nonneg (by positivity) (gaussianKernel_nonneg n y)
  refine ⟨Real.sqrt (C₁ * I), Real.sqrt_nonneg _, fun w ↦ ?_⟩
  have hsq : ((1 + ‖w‖) ^ M * ‖gaborTransform u w‖) ^ 2 ≤ C₁ * I := by
    have hnorm_sq : ‖gaborTransform u w‖ ^ 2 =
        (∫ z : CoordinateSpace (n + n),
          (gaussianKernel n (z - w) : ℂ) * wignerTau (1 / 2) u u z).re := by
      rw [integral_gaussianKernel_mul_wignerHalf, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hle : ‖gaborTransform u w‖ ^ 2 ≤
        ∫ z : CoordinateSpace (n + n),
          gaussianKernel n (z - w) * ‖wignerTau (1 / 2) u u z‖ := by
      rw [hnorm_sq]
      calc (∫ z : CoordinateSpace (n + n),
              (gaussianKernel n (z - w) : ℂ) * wignerTau (1 / 2) u u z).re
          ≤ ‖∫ z : CoordinateSpace (n + n),
              (gaussianKernel n (z - w) : ℂ) * wignerTau (1 / 2) u u z‖ :=
            Complex.re_le_norm _
        _ ≤ ∫ z : CoordinateSpace (n + n),
              ‖(gaussianKernel n (z - w) : ℂ) * wignerTau (1 / 2) u u z‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ z : CoordinateSpace (n + n),
              gaussianKernel n (z - w) * ‖wignerTau (1 / 2) u u z‖ := by
            refine integral_congr_ae (.of_forall fun z ↦ ?_)
            dsimp only
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (gaussianKernel_nonneg n _)]
    have hpow : ((1 + ‖w‖) ^ M * ‖gaborTransform u w‖) ^ 2 =
        (1 + ‖w‖) ^ (2 * M) * ‖gaborTransform u w‖ ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm M 2]
    rw [hpow]
    calc (1 + ‖w‖) ^ (2 * M) * ‖gaborTransform u w‖ ^ 2
        ≤ (1 + ‖w‖) ^ (2 * M) *
            ∫ z : CoordinateSpace (n + n),
              gaussianKernel n (z - w) * ‖wignerTau (1 / 2) u u z‖ :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ∫ z : CoordinateSpace (n + n),
            (1 + ‖w‖) ^ (2 * M) *
              (gaussianKernel n (z - w) * ‖wignerTau (1 / 2) u u z‖) := by
          rw [integral_const_mul]
      _ ≤ ∫ z : CoordinateSpace (n + n),
            C₁ * ((1 + ‖z - w‖) ^ (2 * M) * gaussianKernel n (z - w)) := by
          have hint1 : Integrable (fun z : CoordinateSpace (n + n) ↦
              (1 + ‖w‖) ^ (2 * M) *
                (gaussianKernel n (z - w) * ‖wignerTau (1 / 2) u u z‖)) := by
            refine (((integrable_wignerTau (1 / 2) u u).norm.const_mul
              ((2 : ℝ) ^ n)).const_mul ((1 + ‖w‖) ^ (2 * M))).mono' ?_
              (.of_forall fun z ↦ ?_)
            · exact (continuous_const.mul
                (((continuous_gaussianKernel n).comp
                  (continuous_id.sub continuous_const)).mul
                  (continuous_wignerTau (1 / 2) u u).norm)).aestronglyMeasurable
            · rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
                (mul_nonneg (gaussianKernel_nonneg n _) (norm_nonneg _)))]
              have hG : gaussianKernel n (z - w) ≤ (2 : ℝ) ^ n := by
                unfold gaussianKernel
                have hexp : Real.exp (-2 * π * ‖z - w‖ ^ 2) ≤ 1 :=
                  Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg ‖z - w‖])
                nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]
              gcongr
          have hint2 : Integrable (fun z : CoordinateSpace (n + n) ↦
              C₁ * ((1 + ‖z - w‖) ^ (2 * M) * gaussianKernel n (z - w))) :=
            ((integrable_one_add_norm_pow_mul_gaussianKernel n (2 * M)).comp_sub_right w).const_mul
              C₁
          refine integral_mono hint1 hint2 fun z ↦ ?_
          have htri : 1 + ‖w‖ ≤ (1 + ‖z‖) * (1 + ‖z - w‖) := by
            have hnw : ‖w‖ ≤ ‖z‖ + ‖z - w‖ := by
              calc ‖w‖ = ‖z - (z - w)‖ := by congr 1; abel
                _ ≤ ‖z‖ + ‖z - w‖ := norm_sub_le _ _
            nlinarith [norm_nonneg z, norm_nonneg (z - w)]
          have hpow_le : (1 + ‖w‖) ^ (2 * M) ≤
              (1 + ‖z‖) ^ (2 * M) * (1 + ‖z - w‖) ^ (2 * M) := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) htri _
          calc (1 + ‖w‖) ^ (2 * M) * (gaussianKernel n (z - w) * ‖wignerTau (1 / 2) u u z‖)
              ≤ ((1 + ‖z‖) ^ (2 * M) * (1 + ‖z - w‖) ^ (2 * M)) *
                  (gaussianKernel n (z - w) * ‖wignerTau (1 / 2) u u z‖) := by
                gcongr; exact mul_nonneg (gaussianKernel_nonneg n _) (norm_nonneg _)
            _ = ((1 + ‖z‖) ^ (2 * M) * ‖wignerTau (1 / 2) u u z‖) *
                  ((1 + ‖z - w‖) ^ (2 * M) * gaussianKernel n (z - w)) := by ring
            _ ≤ C₁ * ((1 + ‖z - w‖) ^ (2 * M) * gaussianKernel n (z - w)) :=
                mul_le_mul_of_nonneg_right (hC₁ z)
                  (mul_nonneg (by positivity) (gaussianKernel_nonneg n _))
      _ = C₁ * I := by
          rw [integral_const_mul]
          congr 1
          exact MeasureTheory.integral_sub_right_eq_self
            (μ := (volume : Measure (CoordinateSpace (n + n))))
            (fun y : CoordinateSpace (n + n) ↦ (1 + ‖y‖) ^ (2 * M) * gaussianKernel n y) w
  calc (1 + ‖w‖) ^ M * ‖gaborTransform u w‖
      = Real.sqrt (((1 + ‖w‖) ^ M * ‖gaborTransform u w‖) ^ 2) :=
        (Real.sqrt_sq (by positivity)).symm
    _ ≤ Real.sqrt (C₁ * I) := Real.sqrt_le_sqrt hsq

theorem integrable_one_add_norm_pow_mul_gaborTransform {n : ℕ}
    (u : 𝓢(CoordinateSpace n, ℂ)) (M : ℕ) :
    Integrable (fun w : CoordinateSpace (n + n) ↦
      (1 + ‖w‖) ^ M * ‖gaborTransform u w‖) := by
  let k : ℕ := (volume : Measure (CoordinateSpace (n + n))).integrablePower
  obtain ⟨C, hC0, hC⟩ :=
    exists_one_add_norm_pow_mul_norm_gaborTransform_le u (M + k)
  refine ((Measure.integrable_pow_neg_integrablePower volume).const_mul C).mono' ?_
    (.of_forall fun w ↦ ?_)
  · exact ((continuous_const.add continuous_norm).pow M |>.mul
      (continuous_gaborTransform u).norm).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity), ← div_eq_mul_inv,
      le_div_iff₀ (by positivity), Real.rpow_natCast]
    calc (1 + ‖w‖) ^ M * ‖gaborTransform u w‖ * (1 + ‖w‖) ^ k
        = (1 + ‖w‖) ^ (M + k) * ‖gaborTransform u w‖ := by rw [pow_add]; ring
      _ ≤ C := hC w

theorem integrable_gaborTransform {n : ℕ} (u : 𝓢(CoordinateSpace n, ℂ)) :
    Integrable (gaborTransform u) := by
  refine (integrable_one_add_norm_pow_mul_gaborTransform u 0).mono'
    (continuous_gaborTransform u).aestronglyMeasurable (.of_forall fun w ↦ by simp)

/-- Gaussian phase-space convolution `(G_n * f)(z) = ∫ G_n(z - w) f(w) dw`. -/
noncomputable def gaussianConvolve {n : ℕ} (f : CoordinateSpace (n + n) → ℝ)
    (z : CoordinateSpace (n + n)) : ℝ :=
  ∫ w : CoordinateSpace (n + n), gaussianKernel n (z - w) * f w

theorem gaussianConvolve_eq_sub {n : ℕ} (f : CoordinateSpace (n + n) → ℝ)
    (z : CoordinateSpace (n + n)) :
    gaussianConvolve f z = ∫ y : CoordinateSpace (n + n), gaussianKernel n y * f (z - y) := by
  unfold gaussianConvolve
  have h := MeasureTheory.integral_sub_left_eq_self
    (fun w : CoordinateSpace (n + n) ↦ gaussianKernel n (z - w) * f w)
    (volume : Measure (CoordinateSpace (n + n))) z
  simpa [sub_sub_cancel] using h.symm

/-- Anti-Wick identity: `Q_{1/2}(G_n * f; u, v) = ∫ f(w) V u w conj(V v w) dw`. -/
theorem quadHalf_gaussianConvolve {n : ℕ} {f : CoordinateSpace (n + n) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    {C : ℝ} {M : ℕ} (hf_bd : ∀ w, |f w| ≤ C * (1 + ‖w‖) ^ M)
    (u v : 𝓢(CoordinateSpace n, ℂ)) :
    quadTau (1 / 2) (fun z ↦ (gaussianConvolve f z : ℂ)) u v =
      ∫ w : CoordinateSpace (n + n),
        (f w : ℂ) * (gaborTransform u w * starRingEnd ℂ (gaborTransform v w)) := by
  set C' := max C 0
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hprod_int : Integrable (fun p : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
      ((gaussianKernel n (p.1 - p.2) * f p.2 : ℝ) : ℂ) * wignerTau (1 / 2) u v p.1)
      (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable
        (fun p : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
          ((gaussianKernel n (p.1 - p.2) * f p.2 : ℝ) : ℂ) * wignerTau (1 / 2) u v p.1)
        (volume.prod volume) := by
      have h1 : AEStronglyMeasurable
          (fun p : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
            gaussianKernel n (p.1 - p.2)) (volume.prod volume) :=
        ((continuous_gaussianKernel n).comp
          (continuous_fst.sub continuous_snd)).aestronglyMeasurable
      have h2 : AEStronglyMeasurable
          (fun p : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦ f p.2)
          (volume.prod volume) := hf_meas.comp_snd
      have h3 : AEStronglyMeasurable
          (fun p : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
            wignerTau (1 / 2) u v p.1) (volume.prod volume) :=
        ((continuous_wignerTau (1 / 2) u v).comp continuous_fst).aestronglyMeasurable
      exact (Complex.continuous_ofReal.comp_aestronglyMeasurable (h1.mul h2)).mul h3
    rw [MeasureTheory.integrable_prod_iff hmeas]
    have hrow : ∀ z : CoordinateSpace (n + n),
        Integrable (fun w : CoordinateSpace (n + n) ↦
          ((gaussianKernel n (z - w) * f w : ℝ) : ℂ) * wignerTau (1 / 2) u v z) := fun z ↦ by
      have hdom : Integrable (fun w : CoordinateSpace (n + n) ↦
          (C' * (1 + ‖z‖) ^ M * ‖wignerTau (1 / 2) u v z‖) *
            ((1 + ‖z - w‖) ^ M * gaussianKernel n (z - w))) := by
        have hbase := (integrable_one_add_norm_pow_mul_gaussianKernel n M).comp_sub_left z
        exact hbase.const_mul _
      refine hdom.mono' ?_ (.of_forall fun w ↦ ?_)
      · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
          (((continuous_gaussianKernel n).comp
            (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hf_meas)).mul_const _
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (gaussianKernel_nonneg n _)]
        have htri : 1 + ‖w‖ ≤ (1 + ‖z‖) * (1 + ‖z - w‖) := by
          have hnw : ‖w‖ ≤ ‖z‖ + ‖z - w‖ := by
            calc ‖w‖ = ‖z - (z - w)‖ := by congr 1; abel
              _ ≤ ‖z‖ + ‖z - w‖ := norm_sub_le _ _
          nlinarith [norm_nonneg z, norm_nonneg (z - w)]
        have hfw : |f w| ≤ C' * ((1 + ‖z‖) ^ M * (1 + ‖z - w‖) ^ M) := by
          calc |f w| ≤ C * (1 + ‖w‖) ^ M := hf_bd w
            _ ≤ C' * (1 + ‖w‖) ^ M := by gcongr; exact le_max_left _ _
            _ ≤ C' * ((1 + ‖z‖) * (1 + ‖z - w‖)) ^ M := by gcongr
            _ = C' * ((1 + ‖z‖) ^ M * (1 + ‖z - w‖) ^ M) := by rw [mul_pow]
        calc gaussianKernel n (z - w) * |f w| * ‖wignerTau (1 / 2) u v z‖
            ≤ gaussianKernel n (z - w) * (C' * ((1 + ‖z‖) ^ M * (1 + ‖z - w‖) ^ M)) *
                ‖wignerTau (1 / 2) u v z‖ := by
              gcongr; exact gaussianKernel_nonneg n _
          _ = C' * (1 + ‖z‖) ^ M * ‖wignerTau (1 / 2) u v z‖ *
                ((1 + ‖z - w‖) ^ M * gaussianKernel n (z - w)) := by ring
    refine ⟨.of_forall hrow, ?_⟩
    set I := ∫ y : CoordinateSpace (n + n), (1 + ‖y‖) ^ M * gaussianKernel n y
    have hI0 : 0 ≤ I :=
      integral_nonneg fun y ↦ mul_nonneg (by positivity) (gaussianKernel_nonneg n y)
    have houter : Integrable (fun z : CoordinateSpace (n + n) ↦
        (C' * I) * ((1 + ‖z‖) ^ M * ‖wignerTau (1 / 2) u v z‖)) :=
      (integrable_one_add_norm_pow_mul_wignerTau (1 / 2) u v M).const_mul _
    refine houter.mono' ?_ (.of_forall fun z ↦ ?_)
    · exact hmeas.norm.integral_prod_right'
    · rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hdom : Integrable (fun w : CoordinateSpace (n + n) ↦
          (C' * (1 + ‖z‖) ^ M * ‖wignerTau (1 / 2) u v z‖) *
            ((1 + ‖z - w‖) ^ M * gaussianKernel n (z - w))) :=
        ((integrable_one_add_norm_pow_mul_gaussianKernel n M).comp_sub_left z).const_mul _
      calc ∫ w : CoordinateSpace (n + n),
              ‖((gaussianKernel n (z - w) * f w : ℝ) : ℂ) * wignerTau (1 / 2) u v z‖
          ≤ ∫ w : CoordinateSpace (n + n),
              (C' * (1 + ‖z‖) ^ M * ‖wignerTau (1 / 2) u v z‖) *
                ((1 + ‖z - w‖) ^ M * gaussianKernel n (z - w)) := by
            refine integral_mono (hrow z).norm hdom fun w ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (gaussianKernel_nonneg n _)]
            have htri : 1 + ‖w‖ ≤ (1 + ‖z‖) * (1 + ‖z - w‖) := by
              have hnw : ‖w‖ ≤ ‖z‖ + ‖z - w‖ := by
                calc ‖w‖ = ‖z - (z - w)‖ := by congr 1; abel
                  _ ≤ ‖z‖ + ‖z - w‖ := norm_sub_le _ _
              nlinarith [norm_nonneg z, norm_nonneg (z - w)]
            have hfw : |f w| ≤ C' * ((1 + ‖z‖) ^ M * (1 + ‖z - w‖) ^ M) := by
              calc |f w| ≤ C * (1 + ‖w‖) ^ M := hf_bd w
                _ ≤ C' * (1 + ‖w‖) ^ M := by gcongr; exact le_max_left _ _
                _ ≤ C' * ((1 + ‖z‖) * (1 + ‖z - w‖)) ^ M := by gcongr
                _ = C' * ((1 + ‖z‖) ^ M * (1 + ‖z - w‖) ^ M) := by rw [mul_pow]
            calc gaussianKernel n (z - w) * |f w| * ‖wignerTau (1 / 2) u v z‖
                ≤ gaussianKernel n (z - w) * (C' * ((1 + ‖z‖) ^ M * (1 + ‖z - w‖) ^ M)) *
                    ‖wignerTau (1 / 2) u v z‖ := by
                  gcongr; exact gaussianKernel_nonneg n _
              _ = C' * (1 + ‖z‖) ^ M * ‖wignerTau (1 / 2) u v z‖ *
                    ((1 + ‖z - w‖) ^ M * gaussianKernel n (z - w)) := by ring
        _ = C' * (1 + ‖z‖) ^ M * ‖wignerTau (1 / 2) u v z‖ * I := by
            rw [integral_const_mul]
            congr 1
            exact MeasureTheory.integral_sub_left_eq_self
              (fun y : CoordinateSpace (n + n) ↦ (1 + ‖y‖) ^ M * gaussianKernel n y) volume z
        _ = C' * I * ((1 + ‖z‖) ^ M * ‖wignerTau (1 / 2) u v z‖) := by ring
  rw [quadTau_def]
  have h1 : (∫ z : CoordinateSpace (n + n),
      (gaussianConvolve f z : ℂ) * wignerTau (1 / 2) u v z) =
      ∫ z : CoordinateSpace (n + n), ∫ w : CoordinateSpace (n + n),
        ((gaussianKernel n (z - w) * f w : ℝ) : ℂ) * wignerTau (1 / 2) u v z := by
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    have hof : (∫ w : CoordinateSpace (n + n), ((gaussianKernel n (z - w) * f w : ℝ) : ℂ)) =
        ((∫ w : CoordinateSpace (n + n), gaussianKernel n (z - w) * f w : ℝ) : ℂ) :=
      integral_ofReal
    rw [gaussianConvolve, ← hof, ← integral_mul_const]
  rw [h1, MeasureTheory.integral_integral_swap hprod_int]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  dsimp only
  have h2 : (fun z : CoordinateSpace (n + n) ↦
      ((gaussianKernel n (z - w) * f w : ℝ) : ℂ) * wignerTau (1 / 2) u v z) =
      fun z ↦ (f w : ℂ) * ((gaussianKernel n (z - w) : ℂ) * wignerTau (1 / 2) u v z) := by
    funext z; push_cast; ring
  rw [h2, integral_const_mul, integral_gaussianKernel_mul_wignerHalf]

/-- **Gabor Parseval identity**: `∫ V u w * conj(V v w) dw = ∫ u x * conj(v x) dx`. -/
theorem integral_gaborTransform_mul_conj {n : ℕ}
    (u v : 𝓢(CoordinateSpace n, ℂ)) :
    ∫ w : CoordinateSpace (n + n),
        gaborTransform u w * starRingEnd ℂ (gaborTransform v w) =
      ∫ x : CoordinateSpace n, u x * starRingEnd ℂ (v x) := by
  have h := quadHalf_gaussianConvolve (f := fun _ : CoordinateSpace (n + n) ↦ (1 : ℝ))
    aestronglyMeasurable_const (C := 1) (M := 0) (fun _ ↦ by simp) u v
  have hconv : ∀ z : CoordinateSpace (n + n),
      gaussianConvolve (fun _ ↦ (1 : ℝ)) z = 1 := fun z ↦ by
    rw [gaussianConvolve_eq_sub]
    simpa using integral_gaussianKernel n
  simp_rw [hconv, Complex.ofReal_one, one_mul] at h
  rw [← h, quadTau_half_one]

/-- **Gabor `L²` isometry**: `∫ ‖V u w‖² dw = ‖u‖_{L²}²`. -/
theorem integral_norm_sq_gaborTransform {n : ℕ} (u : 𝓢(CoordinateSpace n, ℂ)) :
    ∫ w : CoordinateSpace (n + n), ‖gaborTransform u w‖ ^ 2 =
      ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 := by
  have h := congrArg Complex.re (integral_gaborTransform_mul_conj u u)
  have hlhs : (∫ w : CoordinateSpace (n + n),
      gaborTransform u w * starRingEnd ℂ (gaborTransform u w)).re =
      ∫ w : CoordinateSpace (n + n), ‖gaborTransform u w‖ ^ 2 := by
    have heq : (fun w : CoordinateSpace (n + n) ↦
        gaborTransform u w * starRingEnd ℂ (gaborTransform u w)) =
        fun w ↦ ((‖gaborTransform u w‖ ^ 2 : ℝ) : ℂ) := by
      funext w; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [heq]
    exact (congrArg Complex.re (integral_ofReal
      (f := fun w : CoordinateSpace (n + n) ↦ ‖gaborTransform u w‖ ^ 2)
      (μ := volume))).trans (Complex.ofReal_re _)
  have hrhs : (∫ x : CoordinateSpace n, u x * starRingEnd ℂ (u x)).re =
      ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 := by
    have hq := congrArg Complex.re (quadTau_half_one_self u)
    rw [quadTau_half_one, ← Complex.ofReal_pow, Complex.ofReal_re] at hq
    exact hq
  rw [← hlhs, h, hrhs]

/-- Real part of `Q_{1/2}(G_n * f; u, u)` equals `∫ f(w) ‖V u w‖² dw`. -/
theorem re_quadHalf_gaussianConvolve_self {n : ℕ} {f : CoordinateSpace (n + n) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    {C : ℝ} {M : ℕ} (hf_bd : ∀ w, |f w| ≤ C * (1 + ‖w‖) ^ M)
    (u : 𝓢(CoordinateSpace n, ℂ)) :
    (quadTau (1 / 2) (fun z ↦ (gaussianConvolve f z : ℂ)) u u).re =
      ∫ w : CoordinateSpace (n + n), f w * ‖gaborTransform u w‖ ^ 2 := by
  rw [quadHalf_gaussianConvolve hf_meas hf_bd u u]
  have heq : (fun w : CoordinateSpace (n + n) ↦
      (f w : ℂ) * (gaborTransform u w * starRingEnd ℂ (gaborTransform u w))) =
      fun w ↦ ((f w * ‖gaborTransform u w‖ ^ 2 : ℝ) : ℂ) := by
    funext w
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  rw [heq]
  exact (congrArg Complex.re (integral_ofReal
    (f := fun w : CoordinateSpace (n + n) ↦ f w * ‖gaborTransform u w‖ ^ 2)
    (μ := volume))).trans (Complex.ofReal_re _)

/-- **Anti-Wick positivity**: if `f ≥ 0`, then `Re Q_{1/2}(G_n * f; u, u) ≥ 0`. -/
theorem re_quadHalf_gaussianConvolve_nonneg {n : ℕ} {f : CoordinateSpace (n + n) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    {C : ℝ} {M : ℕ} (hf_bd : ∀ w, |f w| ≤ C * (1 + ‖w‖) ^ M)
    (hf_nn : ∀ w, 0 ≤ f w) (u : 𝓢(CoordinateSpace n, ℂ)) :
    0 ≤ (quadTau (1 / 2) (fun z ↦ (gaussianConvolve f z : ℂ)) u u).re := by
  rw [re_quadHalf_gaussianConvolve_self hf_meas hf_bd u]
  exact integral_nonneg fun w ↦ mul_nonneg (hf_nn w) (sq_nonneg _)

end AntiWick

end TauCeti.Symbol
