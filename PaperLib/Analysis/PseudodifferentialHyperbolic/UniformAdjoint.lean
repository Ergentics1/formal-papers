module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.LatticeSymbol
public import TauCeti.Analysis.Pseudodifferential.Adjoint.Expansion

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# Global Uniform Formal Adjoint Symbol Calculus

This module extends TauCeti's compact-spatial-support formal adjoint calculus (`Symbol.adjoint`
and `Symbol.adjointRemainder`) to arbitrary global uniform Hörmander symbols
`a ∈ S^m_{\mathrm{unif}}(ℝⁿ; 𝓛(V, W))`:

1. **Uniform spatial decay of localized adjoint slices**: for a smooth compactly supported cutoff
   `φ`, the shifted adjoint integral `scaledAdjoint (cutoffSymbol φ c a) t x ξ` is the Hilbert
   space adjoint of the Fourier transform at `c - x` of a smooth `θ`-slice `adjSlice`. Integrating
   by parts `2n` times yields `(1 + ‖x - c‖)^(2n)` spatial decay uniformly in `c`, `|t| ≤ 2`, `x`,
   and `ξ`.
2. **Uniform spatial decay of remainder derivatives**: differentiating the interpolating family in
   `t` and applying the Leibniz rules for `cutoffSymbol` and `adjointRemainder` lifts the
   `(1 + ‖x - c‖)^(2n)` decay to all mixed derivatives of
   `(cutoffSymbol φ c a).adjointRemainder _ N`.
3. **Global uniform formal adjoint symbol and remainder**: summing over the lattice partition
   `a.latticePiece k` via `Symbol.symbolTsum` defines `Symbol.uniformAdjointRemainder` and
   `Symbol.uniformAdjoint` as uniform symbols of orders `m - N` and `m`, satisfying the exact
   asymptotic expansion `a* - a† ∈ S^{m - 1}_{\mathrm{unif}}` and the formal `L²` adjoint identity
   `∫ ⟪Op(a) u, v⟫ = ∫ ⟪u, Op(a*) v⟫` for all Schwartz functions `u, v`.
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform Finset
open scoped ContDiff RealInnerProductSpace SchwartzMap Topology

namespace TauCeti

namespace Symbol

/-! ### Smoothness and decay of the translated adjoint slice -/

section AdjSlice

variable {n : ℕ} {m : ℝ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The `θ`-slice `𝓕 (z ↦ φ z • a(z + c, ξ - sθ)) θ` whose Fourier transform at `c - x` equals
the shifted adjoint integral `∫ exp(2πi ⟪θ, x⟫) â_c(θ, ξ - sθ) dθ`. -/
private def adjSlice (φ : CoordinateSpace n → ℝ) (c : CoordinateSpace n)
    (a : Symbol n V W m) (s : ℝ) (ξ θ : CoordinateSpace n) : V →L[ℂ] W :=
  𝓕 (fun z ↦ φ z • a.coefficient (z + c, ξ - s • θ)) θ

/-- The shifted adjoint integral for `cutoffSymbol φ c a` equals the Fourier transform of
`adjSlice φ c a s ξ` evaluated at `c - x`. -/
private lemma integral_shiftIntegrand_cutoffSymbol_eq_fourier_adjSlice
    (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    (c : CoordinateSpace n) (a : Symbol n V W m) (s : ℝ) (x ξ : CoordinateSpace n) :
    ∫ θ, (𝐞 ⟪θ, x⟫ : ℂ) •
        𝓕 (fun y ↦ (cutoffSymbol φ hφ hφs c a).coefficient (y, ξ - s • θ)) θ =
      𝓕 (adjSlice φ c a s ξ) (c - x) := by
  rw [Real.fourier_eq]
  refine integral_congr_ae (.of_forall fun θ ↦ ?_)
  simp only [fourier_cutoffSymbol_slice, adjSlice, Circle.smul_def, smul_smul,
    ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
  congr 3
  rw [real_inner_comm θ c, inner_sub_right]
  ring

/-- The integrand `(θ, z) ↦ exp(-2πi ⟪z, θ⟫) φ(z) a(z + c, ξ - sθ)` of `adjSlice` is smooth. -/
private lemma contDiff_adjSliceIntegrand
    (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (c : CoordinateSpace n) (a : Symbol n V W m) (s : ℝ) (ξ : CoordinateSpace n) :
    ContDiff ℝ ∞ (fun q : CoordinateSpace n × CoordinateSpace n ↦
      (𝐞 (-⟪q.2, q.1⟫) : ℂ) • (φ q.2 • a.coefficient (q.2 + c, ξ - s • q.1))) := by
  have hchar : ContDiff ℝ ∞ (fun q : CoordinateSpace n × CoordinateSpace n ↦
      (𝐞 (-⟪q.2, q.1⟫) : ℂ)) := by
    have heq : (fun q : CoordinateSpace n × CoordinateSpace n ↦ (𝐞 (-⟪q.2, q.1⟫) : ℂ)) =
        fun q ↦ Complex.exp (↑(2 * π * (-⟪q.2, q.1⟫)) * Complex.I) := by
      funext q
      exact Real.fourierChar_apply _
    rw [heq]
    exact Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp
        ((contDiff_const (c := (2 * π : ℝ))).mul
          (ContDiff.inner ℝ contDiff_snd contDiff_fst).neg)).mul contDiff_const)
  have hval : ContDiff ℝ ∞ (fun q : CoordinateSpace n × CoordinateSpace n ↦
      φ q.2 • a.coefficient (q.2 + c, ξ - s • q.1)) :=
    (hφ.comp contDiff_snd).smul
      (a.contDiff_coefficient.comp
        ((contDiff_snd.add contDiff_const).prodMk
          (contDiff_const.sub (contDiff_fst.const_smul s))))
  exact hchar.smul hval

/-- Smoothness of `adjSlice` in the `θ` variable. -/
private lemma contDiff_adjSlice
    (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    (c : CoordinateSpace n) (a : Symbol n V W m) (s : ℝ) (ξ : CoordinateSpace n) :
    ContDiff ℝ ∞ (adjSlice φ c a s ξ) := by
  have heq : adjSlice φ c a s ξ = fun θ ↦ ∫ z,
      (𝐞 (-⟪z, θ⟫) : ℂ) • (φ z • a.coefficient (z + c, ξ - s • θ)) := by
    funext θ
    rw [adjSlice, Real.fourier_eq]
    simp only [Circle.smul_def]
  rw [heq]
  exact contDiff_integral_of_compact_support (K := tsupport φ)
    (F := fun q : CoordinateSpace n × CoordinateSpace n ↦
      (𝐞 (-⟪q.2, q.1⟫) : ℂ) • (φ q.2 • a.coefficient (q.2 + c, ξ - s • q.1)))
    hφs (contDiff_adjSliceIntegrand φ hφ c a s ξ) fun θ z hz ↦ by
      rw [image_eq_zero_of_notMem_tsupport hz, zero_smul, smul_zero]

/-- First coordinate derivative of `adjSlice` in `θ`. -/
private lemma coordinateDeriv_singleton_adjSlice
    (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    (c : CoordinateSpace n) (a : Symbol n V W m) (s : ℝ) (ξ θ : CoordinateSpace n) (j : Fin n) :
    coordinateDeriv [j] (adjSlice φ c a s ξ) θ =
      (-(2 * π * Complex.I)) • adjSlice (fun z ↦ z j * φ z) c a s ξ θ +
        (-s) • adjSlice φ c (frequencyDeriv j a) s ξ θ := by
  let F : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W := fun q ↦
    (𝐞 (-⟪q.2, q.1⟫) : ℂ) • (φ q.2 • a.coefficient (q.2 + c, ξ - s • q.1))
  have hF_cd : ContDiff ℝ ∞ F := contDiff_adjSliceIntegrand φ hφ c a s ξ
  have hKF : ∀ θ', ∀ z ∉ tsupport φ, F (θ', z) = 0 := fun θ' z hz ↦ by
    simp only [F, image_eq_zero_of_notMem_tsupport hz, zero_smul, smul_zero]
  have heq : adjSlice φ c a s ξ = fun θ' ↦ ∫ z, F (θ', z) := by
    funext θ'
    rw [adjSlice, Real.fourier_eq]
    simp only [Circle.smul_def, F]
  have hderiv : HasFDerivAt (adjSlice φ c a s ξ)
      (∫ z, fderiv ℝ (fun θ' ↦ F (θ', z)) θ) θ := by
    rw [heq]
    exact PaperLib.PseudodifferentialHyperbolic.hasFDerivAt_integral_of_compact_support
      hφs (hF_cd.of_le (by simp)) hKF θ
  have hF'_cd : ContDiff ℝ ∞ (fun q : CoordinateSpace n × CoordinateSpace n ↦
      fderiv ℝ (fun θ' ↦ F (θ', q.2)) q.1) := by
    have hcomp : ContDiff ℝ ∞ (fun r : (CoordinateSpace n × CoordinateSpace n) ×
        CoordinateSpace n ↦ F (r.2, r.1.2)) :=
      hF_cd.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    exact ContDiff.fderiv (f := fun (q : CoordinateSpace n × CoordinateSpace n)
      (θ' : CoordinateSpace n) ↦ F (θ', q.2)) hcomp contDiff_fst (by simp)
  have hint_deriv : Integrable (fun z ↦ fderiv ℝ (fun θ' ↦ F (θ', z)) θ) := by
    refine (hF'_cd.continuous.comp
      (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact hφs fun z hz ↦ by
      by_contra hnot
      apply hz
      simp only [Function.comp_apply, id_eq]
      have h0 : (fun θ' ↦ F (θ', z)) = 0 := funext fun θ' ↦ hKF θ' z hnot
      rw [h0, fderiv_zero, Pi.zero_apply]
  have hpt (z : CoordinateSpace n) :
      fderiv ℝ (fun θ' ↦ F (θ', z)) θ (EuclideanSpace.single j 1) =
        (-(2 * π * Complex.I)) •
          ((𝐞 (-⟪z, θ⟫) : ℂ) • ((z j * φ z) • a.coefficient (z + c, ξ - s • θ))) +
        (-s) • ((𝐞 (-⟪z, θ⟫) : ℂ) •
          (φ z • (frequencyDeriv j a).coefficient (z + c, ξ - s • θ))) := by
    let g1 : CoordinateSpace n → ℂ := fun θ' ↦ (𝐞 (-⟪z, θ'⟫) : ℂ)
    let g2 : CoordinateSpace n → V →L[ℂ] W := fun θ' ↦ φ z • a.coefficient (z + c, ξ - s • θ')
    have hinner : HasFDerivAt (fun θ' : CoordinateSpace n ↦ -⟪z, θ'⟫) (-(innerSL ℝ z)) θ :=
      (innerSL ℝ z).hasFDerivAt.neg
    have hmul : HasFDerivAt (fun θ' : CoordinateSpace n ↦ (2 * π : ℝ) * (-⟪z, θ'⟫))
        ((2 * π : ℝ) • (-(innerSL ℝ z))) θ := hinner.const_mul (2 * π)
    have hexp_arg : HasFDerivAt
        (fun θ' : CoordinateSpace n ↦ ((2 * π * (-⟪z, θ'⟫) : ℝ) : ℂ) * Complex.I)
        (((2 * π : ℝ) • (-(innerSL ℝ z))).smulRight Complex.I) θ := by
      have h := hmul.smul_const Complex.I
      simpa only [Complex.real_smul] using h
    have hfun_exp : (Complex.exp ∘ fun θ' : CoordinateSpace n ↦
        ((2 * π * (-⟪z, θ'⟫) : ℝ) : ℂ) * Complex.I) = g1 := by
      funext θ'
      exact (Real.fourierChar_apply _).symm
    have hexp := ((Complex.hasDerivAt_exp
      (((2 * π * (-⟪z, θ⟫) : ℝ) : ℂ) * Complex.I)).hasFDerivAt.restrictScalars ℝ).comp
      θ hexp_arg
    rw [hfun_exp] at hexp
    have hg : HasFDerivAt (fun ζ ↦ a.coefficient (z + c, ζ))
        (fderiv ℝ (fun ζ ↦ a.coefficient (z + c, ζ)) (ξ - s • θ)) (ξ - s • θ) :=
      ((a.contDiff_coefficient.comp (contDiff_prodMk_right (z + c))).differentiable (by simp)
        _).hasFDerivAt
    have hl : HasFDerivAt (fun θ' : CoordinateSpace n ↦ ξ - s • θ')
        (-(s • ContinuousLinearMap.id ℝ (CoordinateSpace n))) θ := by
      simpa using ((hasFDerivAt_id θ).const_smul s).const_sub ξ
    have hg2 : HasFDerivAt g2
        (φ z • ((fderiv ℝ (fun ζ ↦ a.coefficient (z + c, ζ)) (ξ - s • θ)).comp
          (-(s • ContinuousLinearMap.id ℝ (CoordinateSpace n))))) θ := by
      have h := (hg.comp θ hl).const_smul (φ z)
      have hfun : (φ z • ((fun ζ ↦ a.coefficient (z + c, ζ)) ∘
          fun θ' : CoordinateSpace n ↦ ξ - s • θ')) = g2 := rfl
      rwa [hfun] at h
    have hsmul : HasFDerivAt (fun θ' ↦ F (θ', z)) _ θ := hexp.fun_smul hg2
    rw [hsmul.fderiv]
    simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.id_apply, ContinuousLinearMap.toSpanSingleton_apply,
      innerSL_apply_apply ℝ, EuclideanSpace.inner_single_right, conj_trivial, one_mul,
      map_neg, map_smul, smul_eq_mul, g1]
    have hchar : Complex.exp (↑(2 * π * (-⟪z, θ⟫)) * Complex.I) = (𝐞 (-⟪z, θ⟫) : ℂ) :=
      (Real.fourierChar_apply _).symm
    have hfreq : (fderiv ℝ (fun ζ ↦ a.coefficient (z + c, ζ)) (ξ - s • θ))
        (EuclideanSpace.single j 1) =
        (frequencyDeriv j a).coefficient (z + c, ξ - s • θ) := by
      rw [coefficient_frequencyDeriv, coordinateDeriv_cons, coordinateDeriv_nil]
    rw [hchar, hfreq, add_comm]
    congr 1
    · simp only [← Complex.coe_smul (E := V →L[ℂ] W), smul_smul]
      congr 1
      rw [Complex.real_smul]
      push_cast
      ring
    · simp only [← neg_smul, ← Complex.coe_smul (E := V →L[ℂ] W), smul_smul]
      congr 1
      push_cast
      ring
  have hchar_cont : Continuous (fun z : CoordinateSpace n ↦ (𝐞 (-⟪z, θ⟫) : ℂ)) :=
    (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg).subtype_val
  have hint1 : Integrable (fun z ↦
      (-(2 * π * Complex.I)) •
        ((𝐞 (-⟪z, θ⟫) : ℂ) • ((z j * φ z) • a.coefficient (z + c, ξ - s • θ)))) := by
    have hcont : Continuous (fun z : CoordinateSpace n ↦
        (-(2 * π * Complex.I)) •
          ((𝐞 (-⟪z, θ⟫) : ℂ) • ((z j * φ z) • a.coefficient (z + c, ξ - s • θ)))) :=
      (hchar_cont.fun_smul
        ((((EuclideanSpace.proj j).continuous).fun_mul hφ.continuous).fun_smul
          (a.contDiff_coefficient.continuous.comp
            ((continuous_id.fun_add continuous_const).prodMk continuous_const)))).fun_const_smul
        (-(2 * π * Complex.I))
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact hφs fun z hz ↦ by
      by_contra hnot
      apply hz
      simp [image_eq_zero_of_notMem_tsupport hnot]
  have hint2 : Integrable (fun z ↦
      (-s) • ((𝐞 (-⟪z, θ⟫) : ℂ) •
        (φ z • (frequencyDeriv j a).coefficient (z + c, ξ - s • θ)))) := by
    have hcont : Continuous (fun z : CoordinateSpace n ↦
        (-s) • ((𝐞 (-⟪z, θ⟫) : ℂ) •
          (φ z • (frequencyDeriv j a).coefficient (z + c, ξ - s • θ)))) :=
      (hchar_cont.fun_smul
        (hφ.continuous.fun_smul
          ((frequencyDeriv j a).contDiff_coefficient.continuous.comp
            ((continuous_id.fun_add continuous_const).prodMk continuous_const)))).fun_const_smul
        (-s)
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact hφs fun z hz ↦ by
      by_contra hnot
      apply hz
      simp [image_eq_zero_of_notMem_tsupport hnot]
  rw [coordinateDeriv_cons, coordinateDeriv_nil, hderiv.fderiv,
    ContinuousLinearMap.integral_apply hint_deriv]
  simp_rw [hpt]
  rw [integral_add hint1 hint2, integral_smul, integral_smul]
  simp only [adjSlice, Real.fourier_eq, Circle.smul_def]

/-- Uniform-in-`c`, `|s| ≤ R`, `ξ` rapid decay of `adjSlice` in `θ`. -/
private lemma exists_norm_adjSlice_le
    (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    {a : Symbol n V W m} (ha : a.IsUniform) {R r : ℝ} (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : CoordinateSpace n) (s : ℝ), |s| ≤ R →
      ∀ (ξ θ : CoordinateSpace n),
        ‖adjSlice φ c a s ξ θ‖ ≤
          C * (1 + ‖ξ‖ ^ 2) ^ (m / 2) * (1 + ‖θ‖) ^ (-r) := by
  let N : ℕ := ⌈r + |m|⌉₊
  obtain ⟨C₀, hC₀, hF⟩ :=
    exists_one_add_norm_pow_mul_norm_fourier_translated_le φ hφ hφs ha N
  refine ⟨C₀ * 2 ^ (|m| / 2) * R ^ |m|, by positivity, fun c s hs ξ θ ↦ ?_⟩
  have h1 : (1 + ‖θ‖) ^ N * ‖adjSlice φ c a s ξ θ‖ ≤
      C₀ * (1 + ‖ξ - s • θ‖ ^ 2) ^ (m / 2) :=
    hF c θ (ξ - s • θ)
  have hpeetre : (1 + ‖ξ - s • θ‖ ^ 2) ^ (m / 2) ≤
      2 ^ (|m| / 2) * (1 + ‖s • θ‖ ^ 2) ^ (|m| / 2) * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
    have hp := one_add_norm_sq_rpow_le_mul_sub m (ξ - s • θ) ξ
    rwa [sub_sub_cancel_left, norm_neg] at hp
  have hshift : (1 + ‖s • θ‖ ^ 2) ^ (|m| / 2) ≤ R ^ |m| * (1 + ‖θ‖ ^ 2) ^ (|m| / 2) := by
    have hsn : ‖s • θ‖ ≤ ‖R • θ‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (by linarith)]
      gcongr
    have hle : (1 + ‖s • θ‖ ^ 2) ^ (|m| / 2) ≤ (1 + ‖R • θ‖ ^ 2) ^ (|m| / 2) := by gcongr
    have hsc := one_add_norm_smul_sq_rpow_le hR |m| θ
    rw [abs_abs] at hsc
    exact hle.trans hsc
  have hbr : (1 + ‖θ‖ ^ 2) ^ (|m| / 2) ≤ (1 + ‖θ‖) ^ |m| :=
    one_add_norm_sq_rpow_le_one_add_norm_rpow θ (abs_nonneg m)
  have ht_pos : (0 : ℝ) < 1 + ‖θ‖ := by positivity
  have ht_ge1 : (1 : ℝ) ≤ 1 + ‖θ‖ := le_add_of_nonneg_right (norm_nonneg θ)
  have hpow : (1 + ‖θ‖) ^ |m| * ((1 + ‖θ‖) ^ N)⁻¹ ≤ (1 + ‖θ‖) ^ (-r) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos]
    refine Real.rpow_le_rpow_of_exponent_le ht_ge1 ?_
    have hceil : r + |m| ≤ (N : ℝ) := Nat.le_ceil _
    linarith
  have hpow_pos : (0 : ℝ) < (1 + ‖θ‖) ^ N := by positivity
  have hnorm : ‖adjSlice φ c a s ξ θ‖ ≤
      C₀ * (1 + ‖ξ - s • θ‖ ^ 2) ^ (m / 2) * ((1 + ‖θ‖) ^ N)⁻¹ := by
    rw [le_mul_inv_iff₀ hpow_pos, mul_comm]
    exact h1
  calc ‖adjSlice φ c a s ξ θ‖
      ≤ C₀ * (1 + ‖ξ - s • θ‖ ^ 2) ^ (m / 2) * ((1 + ‖θ‖) ^ N)⁻¹ := hnorm
    _ ≤ C₀ * (2 ^ (|m| / 2) * (R ^ |m| * (1 + ‖θ‖) ^ |m|) * (1 + ‖ξ‖ ^ 2) ^ (m / 2)) *
          ((1 + ‖θ‖) ^ N)⁻¹ := by
        gcongr
        refine hpeetre.trans ?_
        gcongr
        exact hshift.trans (by gcongr)
    _ = C₀ * 2 ^ (|m| / 2) * R ^ |m| * (1 + ‖ξ‖ ^ 2) ^ (m / 2) *
          ((1 + ‖θ‖) ^ |m| * ((1 + ‖θ‖) ^ N)⁻¹) := by ring
    _ ≤ C₀ * 2 ^ (|m| / 2) * R ^ |m| * (1 + ‖ξ‖ ^ 2) ^ (m / 2) * (1 + ‖θ‖) ^ (-r) := by
        gcongr

/-- Uniform rapid decay in `θ` for every iterated coordinate derivative of `adjSlice`. -/
private lemma exists_norm_coordinateDeriv_adjSlice_le (w : List (Fin n)) :
    ∀ (m : ℝ) (φ : CoordinateSpace n → ℝ) (_hφ : ContDiff ℝ ∞ φ) (_hφs : HasCompactSupport φ)
      {a : Symbol n V W m} (_ha : a.IsUniform) {R r : ℝ} (_hR : 1 ≤ R),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : CoordinateSpace n) (s : ℝ), |s| ≤ R →
        ∀ (ξ θ : CoordinateSpace n),
          ‖coordinateDeriv w (adjSlice φ c a s ξ) θ‖ ≤
            C * (1 + ‖ξ‖ ^ 2) ^ (m / 2) * (1 + ‖θ‖) ^ (-r) := by
  refine List.reverseRecOn w ?_ ?_
  · intro m φ hφ hφs a ha R r hR
    simpa only [coordinateDeriv_nil] using exists_norm_adjSlice_le φ hφ hφs ha hR (r := r)
  · intro w j ih m φ hφ hφs a ha R r hR
    have hφj : ContDiff ℝ ∞ (fun z : CoordinateSpace n ↦ z j * φ z) :=
      ((EuclideanSpace.proj j).contDiff).mul hφ
    have hφjs : HasCompactSupport (fun z : CoordinateSpace n ↦ z j * φ z) :=
      HasCompactSupport.of_support_subset_isCompact hφs fun z hz ↦ by
        refine subset_tsupport _ fun h0 ↦ hz ?_
        simp [h0]
    obtain ⟨C₁, hC₁0, hC₁⟩ := ih m (fun z ↦ z j * φ z) hφj hφjs ha hR (r := r)
    obtain ⟨C₂, hC₂0, hC₂⟩ := ih (m - 1) φ hφ hφs (ha.frequencyDeriv j) hR (r := r)
    refine ⟨(2 * π) * C₁ + R * C₂, by positivity, fun c s hs ξ θ ↦ ?_⟩
    have hfun : coordinateDeriv [j] (adjSlice φ c a s ξ) =
        (-(2 * π * Complex.I)) • adjSlice (fun z ↦ z j * φ z) c a s ξ +
          (-s) • adjSlice φ c (frequencyDeriv j a) s ξ := by
      funext θ'
      exact coordinateDeriv_singleton_adjSlice φ hφ hφs c a s ξ θ' j
    have h1_cd : ContDiff ℝ ∞
        ((-(2 * π * Complex.I)) • adjSlice (fun z ↦ z j * φ z) c a s ξ) := by
      simpa only [Pi.smul_def] using
        (contDiff_adjSlice (fun z ↦ z j * φ z) hφj hφjs c a s ξ).const_smul (-(2 * π * Complex.I))
    have h2_cd : ContDiff ℝ ∞
        ((-s) • adjSlice φ c (frequencyDeriv j a) s ξ) := by
      simpa only [Pi.smul_def] using
        (contDiff_adjSlice φ hφ hφs c (frequencyDeriv j a) s ξ).const_smul (-s)
    rw [coordinateDeriv_append, hfun,
      coordinateDeriv_add w (h1_cd.of_le (WithTop.coe_le_coe.2 le_top))
        (h2_cd.of_le (WithTop.coe_le_coe.2 le_top)),
      coordinateDeriv_const_smul, coordinateDeriv_const_smul]
    have hnormI : ‖-(2 * π * Complex.I)‖ = 2 * π := by
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg pi_pos.le, Complex.norm_I, mul_one]
    have hbr_le : (1 + ‖ξ‖ ^ 2) ^ ((m - 1) / 2) ≤ (1 + ‖ξ‖ ^ 2) ^ (m / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖ξ‖]) (by linarith)
    calc ‖(-(2 * π * Complex.I)) •
            coordinateDeriv w (adjSlice (fun z ↦ z j * φ z) c a s ξ) θ +
            (-s) • coordinateDeriv w (adjSlice φ c (frequencyDeriv j a) s ξ) θ‖
        ≤ ‖(-(2 * π * Complex.I)) •
            coordinateDeriv w (adjSlice (fun z ↦ z j * φ z) c a s ξ) θ‖ +
          ‖(-s) • coordinateDeriv w (adjSlice φ c (frequencyDeriv j a) s ξ) θ‖ :=
            norm_add_le _ _
      _ = (2 * π) * ‖coordinateDeriv w (adjSlice (fun z ↦ z j * φ z) c a s ξ) θ‖ +
            |s| * ‖coordinateDeriv w (adjSlice φ c (frequencyDeriv j a) s ξ) θ‖ := by
            rw [norm_smul, norm_smul, hnormI, Real.norm_eq_abs, abs_neg]
      _ ≤ (2 * π) * (C₁ * (1 + ‖ξ‖ ^ 2) ^ (m / 2) * (1 + ‖θ‖) ^ (-r)) +
            R * (C₂ * (1 + ‖ξ‖ ^ 2) ^ ((m - 1) / 2) * (1 + ‖θ‖) ^ (-r)) := by
            gcongr
            · exact hC₁ c s hs ξ θ
            · exact hC₂ c s hs ξ θ
      _ ≤ (2 * π) * (C₁ * (1 + ‖ξ‖ ^ 2) ^ (m / 2) * (1 + ‖θ‖) ^ (-r)) +
            R * (C₂ * (1 + ‖ξ‖ ^ 2) ^ (m / 2) * (1 + ‖θ‖) ^ (-r)) := by
            gcongr
      _ = ((2 * π) * C₁ + R * C₂) * (1 + ‖ξ‖ ^ 2) ^ (m / 2) * (1 + ‖θ‖) ^ (-r) := by ring

end AdjSlice

/-! ### Uniform spatial decay of localized adjoint remainders -/

section LocalizedRemainder

variable {n : ℕ} {m : ℝ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

private def shiftIntegrand (a : Symbol n V W m) (s : ℝ) (x ξ θ : CoordinateSpace n) : V →L[ℂ] W :=
  (𝐞 ⟪θ, x⟫ : ℂ) • 𝓕 (fun y ↦ a.coefficient (y, ξ - s • θ)) θ

private lemma abs_mul_two_pi_le {t : ℝ} (ht : |t| ≤ 2) : |t * (2 * π)| ≤ 4 * π := by
  rw [abs_mul, abs_of_pos two_pi_pos]
  nlinarith [pi_pos]

private lemma exists_norm_shiftIntegrand_le {a : Symbol n V W m} (ha : a.HasCompactSpatialSupport) :
    ∃ C, 0 ≤ C ∧ ∀ s : ℝ, |s| ≤ 4 * π → ∀ x ξ θ : CoordinateSpace n,
      ‖shiftIntegrand a s x ξ θ‖ ≤
        C * ((1 + ‖θ‖) ^ (-((n : ℝ) + 1)) * (1 + ‖ξ‖ ^ 2) ^ (m / 2)) := by
  obtain ⟨C, hC0, hC⟩ := ha.exists_norm_fourier_slice_sub_smul_le (4 * π)
  refine ⟨C, hC0, fun s hs x ξ θ ↦ ?_⟩
  rw [shiftIntegrand, norm_smul, Circle.norm_coe, one_mul]
  exact hC s hs θ ξ

private lemma hasDerivAt_shiftIntegrand {a : Symbol n V W m} (ha : a.HasCompactSpatialSupport)
    (t : ℝ) (x ξ θ : CoordinateSpace n) :
    HasDerivAt (fun t ↦ shiftIntegrand a (t * (2 * π)) x ξ θ)
      (∑ j, Complex.I •
        shiftIntegrand (spatialDeriv j (frequencyDeriv j a)) (t * (2 * π)) x ξ θ) t := by
  set ζ := ξ - (t * (2 * π)) • θ
  have hF := ha.hasFDerivAt_fourier_slice θ ζ
  have hl : HasDerivAt (fun t : ℝ ↦ ξ - (t * (2 * π)) • θ) (-((2 * π) • θ)) t := by
    simpa using (((hasDerivAt_id t).mul_const (2 * π)).smul_const θ).const_sub ξ
  have h := (hF.comp_hasDerivAt t hl).const_smul (𝐞 ⟪θ, x⟫ : ℂ)
  refine h.congr_deriv ?_
  have hD (j : Fin n) : (∫ y, (𝐞 (-⟪y, θ⟫) : ℂ) •
      fderiv ℝ (fun ζ ↦ a.coefficient (y, ζ)) ζ) (EuclideanSpace.single j 1) =
        𝓕 (fun y ↦ (frequencyDeriv j a).coefficient (y, ζ)) θ := by
    rw [← ha.coordinateDeriv_fourier_slice j θ ζ, coordinateDeriv_cons, coordinateDeriv_nil,
      hF.fderiv]
  rw [ContinuousLinearMap.apply_eq_sum_single, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [hD, shiftIntegrand, (ha.frequencyDeriv j).fourier_spatialDeriv_slice,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul, PiLp.neg_apply, PiLp.smul_apply,
    smul_eq_mul, ← Complex.coe_smul, smul_smul]
  congr 1
  push_cast
  linear_combination (-(↑(𝐞 ⟪θ, x⟫) * 2 * ↑π * ↑(θ.ofLp j)) : ℂ) * Complex.I_sq

variable [CompleteSpace V] [CompleteSpace W]

open ContinuousLinearMap (adjointRealCLM adjointRealCLM_apply)

private def scaledAdjoint (a : Symbol n V W m) (t : ℝ) (x ξ : CoordinateSpace n) : W →L[ℂ] V :=
  ContinuousLinearMap.adjoint (∫ θ, shiftIntegrand a (t * (2 * π)) x ξ θ)

private lemma scaledAdjoint_one {a : Symbol n V W m} (ha : a.HasCompactSpatialSupport)
    (x ξ : CoordinateSpace n) :
    scaledAdjoint a 1 x ξ = (adjoint a ha).coefficient (x, ξ) := by
  simp only [scaledAdjoint, shiftIntegrand, one_mul, coefficient_adjoint]

private lemma scaledAdjoint_zero {a : Symbol n V W m} (ha : a.HasCompactSpatialSupport)
    (x ξ : CoordinateSpace n) :
    scaledAdjoint a 0 x ξ = ContinuousLinearMap.adjoint (a.coefficient (x, ξ)) := by
  set f : CoordinateSpace n → V →L[ℂ] W := fun y ↦ a.coefficient (y, ξ)
  set φ : 𝓢(CoordinateSpace n, V →L[ℂ] W) := ha.sliceSchwartz ξ
  have hfS : ⇑φ = f := ha.coe_sliceSchwartz ξ
  have hFS : 𝓕 f = ⇑(𝓕 φ : 𝓢(CoordinateSpace n, V →L[ℂ] W)) := by
    rw [SchwartzMap.fourier_coe, hfS]
  have hint : Integrable (𝓕 f) := hFS ▸ (𝓕 φ : 𝓢(CoordinateSpace n, V →L[ℂ] W)).integrable
  have hinv : 𝓕⁻ (𝓕 f) = f :=
    Continuous.fourierInv_fourier_eq (hfS ▸ φ.continuous) (hfS ▸ φ.integrable) hint
  rw [scaledAdjoint]
  congr 1
  calc ∫ θ, shiftIntegrand a (0 * (2 * π)) x ξ θ = 𝓕⁻ (𝓕 f) x := by
        simp only [shiftIntegrand, zero_mul, zero_smul, sub_zero, Real.fourierInv_eq,
          Circle.smul_def, f]
    _ = f x := by rw [hinv]

private lemma hasDerivAt_scaledAdjoint {a : Symbol n V W m} (ha : a.HasCompactSpatialSupport)
    {t₀ : ℝ} (ht₀ : |t₀| ≤ 1) (x ξ : CoordinateSpace n) :
    HasDerivAt (fun t ↦ scaledAdjoint a t x ξ)
      ((-Complex.I) • ∑ j, scaledAdjoint (spatialDeriv j (frequencyDeriv j a)) t₀ x ξ) t₀ := by
  have hb (j : Fin n) := (ha.frequencyDeriv j).spatialDeriv j
  choose C hC0 hC using fun j ↦ exists_norm_shiftIntegrand_le (hb j)
  have hball : ∀ t ∈ Metric.ball t₀ 1, |t * (2 * π)| ≤ 4 * π := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have := abs_sub_abs_le_abs_sub t t₀
    exact abs_mul_two_pi_le (by linarith)
  set F' : ℝ → CoordinateSpace n → V →L[ℂ] W := fun t θ ↦
    ∑ j, Complex.I • shiftIntegrand (spatialDeriv j (frequencyDeriv j a)) (t * (2 * π)) x ξ θ
  set bound : CoordinateSpace n → ℝ := fun θ ↦
    ∑ j, C j * ((1 + ‖θ‖) ^ (-((n : ℝ) + 1)) * (1 + ‖ξ‖ ^ 2) ^ ((m - 1) / 2))
  have hint (j : Fin n) : Integrable fun θ ↦ Complex.I •
      shiftIntegrand (spatialDeriv j (frequencyDeriv j a)) (t₀ * (2 * π)) x ξ θ :=
    ((hb j).integrable_fourierChar_smul_fourier_slice_sub_smul _ x ξ).fun_smul _
  have hbound : ∀ᵐ θ ∂(volume : Measure (CoordinateSpace n)), ∀ t ∈ Metric.ball t₀ 1,
      ‖F' t θ‖ ≤ bound θ := .of_forall fun θ t ht ↦ by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, Complex.norm_I, one_mul]
    exact hC j _ (hball t ht) x ξ θ
  have hbound_int : Integrable bound :=
    integrable_finsetSum _ fun j _ ↦
      (integrable_one_add_norm_rpow_neg_add_one.mul_const _).const_mul _
  obtain ⟨-, h⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t θ ↦ shiftIntegrand a (t * (2 * π)) x ξ θ) (F' := F')
    (Metric.ball_mem_nhds t₀ one_pos)
    (.of_forall fun t ↦
      (ha.continuous_fourierChar_smul_fourier_slice_sub_smul _ x ξ).aestronglyMeasurable)
    (ha.integrable_fourierChar_smul_fourier_slice_sub_smul _ x ξ)
    (continuous_finsetSum _ fun j _ ↦
      ((hb j).continuous_fourierChar_smul_fourier_slice_sub_smul _ x ξ).const_smul
        Complex.I).aestronglyMeasurable
    hbound hbound_int (.of_forall fun θ t _ ↦ hasDerivAt_shiftIntegrand ha t x ξ θ)
  have h' := adjointRealCLM.hasFDerivAt.comp_hasDerivAt t₀ h
  simp only [Function.comp_def, adjointRealCLM_apply] at h'
  refine h'.congr_deriv ?_
  simp only [F', integral_finsetSum _ fun j _ ↦ hint j, integral_smul, map_sum,
    LinearIsometryEquiv.map_smulₛₗ, Complex.conj_I, Finset.smul_sum, scaledAdjoint]

private def remainderAt (a : Symbol n V W m) (N : ℕ) (t : ℝ) (x ξ : CoordinateSpace n) :
    W →L[ℂ] V :=
  scaledAdjoint a t x ξ - ∑ k ∈ range N, t ^ k • (a.adjointTerm k).coefficient (x, ξ)

private lemma hasDerivAt_sum_pow_smul_adjointTerm (N : ℕ) (a : Symbol n V W m)
    (x ξ : CoordinateSpace n) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∑ k ∈ range (N + 1), t ^ k • (a.adjointTerm k).coefficient (x, ξ))
      (∑ k ∈ range N, t ^ k • ((-Complex.I) •
        ∑ j, ((spatialDeriv j (frequencyDeriv j a)).adjointTerm k).coefficient (x, ξ))) t := by
  have h := HasDerivAt.fun_sum (u := range (N + 1)) fun k _ ↦
    (hasDerivAt_pow k t).smul_const ((a.adjointTerm k).coefficient (x, ξ))
  refine h.congr_deriv ?_
  rw [Finset.sum_range_succ']
  simp only [CharP.cast_eq_zero, zero_mul, zero_smul, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coefficient_adjointTerm_succ, Nat.add_sub_cancel, mul_comm, mul_smul]
  congr 1
  rw [← Complex.coe_smul, smul_smul]
  congr 1
  push_cast
  field_simp

private lemma hasDerivAt_remainderAt {a : Symbol n V W m} (ha : a.HasCompactSpatialSupport)
    (N : ℕ) {t : ℝ} (ht : |t| ≤ 1) (x ξ : CoordinateSpace n) :
    HasDerivAt (fun t ↦ remainderAt a (N + 1) t x ξ)
      ((-Complex.I) • ∑ j, remainderAt (spatialDeriv j (frequencyDeriv j a)) N t x ξ) t := by
  refine ((hasDerivAt_scaledAdjoint ha ht x ξ).fun_sub
    (hasDerivAt_sum_pow_smul_adjointTerm N a x ξ t)).congr_deriv ?_
  simp only [remainderAt, smul_sub, Finset.smul_sum, Finset.sum_sub_distrib, smul_comm (t ^ _)]
  rw [Finset.sum_comm]

private lemma remainderAt_zero {a : Symbol n V W m} (ha : a.HasCompactSpatialSupport)
    (N : ℕ) (x ξ : CoordinateSpace n) : remainderAt a (N + 1) 0 x ξ = 0 := by
  rw [remainderAt, scaledAdjoint_zero ha, Finset.sum_range_succ']
  simp

/-- Uniform spatial decay of `scaledAdjoint` for a cutoff symbol. -/
private lemma exists_decay_scaledAdjoint_cutoffSymbol
    (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    {a : Symbol n V W m} (ha : a.IsUniform) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : CoordinateSpace n) (t : ℝ), |t| ≤ 2 →
      ∀ (x ξ : CoordinateSpace n),
        (1 + ‖x - c‖) ^ (2 * n) * ‖scaledAdjoint (cutoffSymbol φ hφ hφs c a) t x ξ‖ ≤
          C * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
  choose D hD0 hD using fun (w : List (Fin n)) ↦
    exists_norm_coordinateDeriv_adjSlice_le w m φ hφ hφs ha
      (R := 4 * π) (r := (n : ℝ) + 1) (by linarith [Real.two_le_pi])
  set I : ℝ := ∫ θ : CoordinateSpace n, (1 + ‖θ‖) ^ (-((n : ℝ) + 1))
  have hI0 : 0 ≤ I := integral_nonneg fun _ ↦ by positivity
  let M : ℕ → ℝ := fun p ↦ ∑ w : Fin p → Fin n, D (List.ofFn w)
  have hM0 (p : ℕ) : 0 ≤ M p := Finset.sum_nonneg fun _ _ ↦ hD0 _
  let C₀ : ℝ := ∑ p ∈ range (2 * n + 1), M p
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun p _ ↦ hM0 p
  refine ⟨2 ^ (2 * n) * (C₀ * I), by positivity, fun c t ht x ξ ↦ ?_⟩
  set f := adjSlice φ c a (t * (2 * π)) ξ
  have hf_cd : ContDiff ℝ (2 * n : ℕ) f :=
    (contDiff_adjSlice φ hφ hφs c a (t * (2 * π)) ξ).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hpt (p : ℕ) (hp : p ≤ 2 * n) (θ : CoordinateSpace n) :
      ‖iteratedFDeriv ℝ p f θ‖ ≤
        C₀ * (1 + ‖ξ‖ ^ 2) ^ (m / 2) * (1 + ‖θ‖) ^ (-((n : ℝ) + 1)) := by
    have h1 : ‖iteratedFDeriv ℝ p f θ‖ ≤
        M p * (1 + ‖ξ‖ ^ 2) ^ (m / 2) * (1 + ‖θ‖) ^ (-((n : ℝ) + 1)) := by
      refine (norm_iteratedFDeriv_le_sum_coordinateDeriv
        (hf_cd.of_le (by exact_mod_cast hp)) θ).trans ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_le_sum fun w _ ↦ hD (List.ofFn w) c _ (abs_mul_two_pi_le ht) ξ θ
    refine h1.trans ?_
    gcongr
    exact Finset.single_le_sum (fun q _ ↦ hM0 q) (Finset.mem_range_succ_iff.2 hp)
  have hint (p : ℕ) (hp : p ≤ 2 * n) : Integrable (iteratedFDeriv ℝ p f) := by
    have hcont : Continuous (iteratedFDeriv ℝ p f) :=
      hf_cd.continuous_iteratedFDeriv (by exact_mod_cast hp)
    refine (integrable_one_add_norm_rpow_neg_add_one.const_mul
      (C₀ * (1 + ‖ξ‖ ^ 2) ^ (m / 2))).mono' hcont.aestronglyMeasurable
      (.of_forall fun θ ↦ hpt p hp θ)
  have hB (p : ℕ) (hp : p ≤ 2 * n) :
      ∫ θ, ‖iteratedFDeriv ℝ p f θ‖ ≤ C₀ * I * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
    refine (integral_mono (hint p hp).norm
      (integrable_one_add_norm_rpow_neg_add_one.const_mul _) (hpt p hp)).trans_eq ?_
    rw [integral_const_mul]
    ring
  have hdec := one_add_norm_pow_mul_norm_fourier_le_of_integral_iteratedFDeriv hf_cd hint hB (c - x)
  rw [norm_sub_rev,
    ← integral_shiftIntegrand_cutoffSymbol_eq_fourier_adjSlice φ hφ hφs] at hdec
  have hnorm : ‖scaledAdjoint (cutoffSymbol φ hφ hφs c a) t x ξ‖ =
      ‖∫ θ, (𝐞 ⟪θ, x⟫ : ℂ) •
        𝓕 (fun y ↦ (cutoffSymbol φ hφ hφs c a).coefficient (y, ξ - (t * (2 * π)) • θ)) θ‖ := by
    rw [scaledAdjoint, LinearIsometryEquiv.norm_map]
    rfl
  rw [hnorm]
  exact hdec.trans_eq (by ring)

/-- Additivity of `scaledAdjoint` for compactly supported symbols. -/
private lemma scaledAdjoint_eq_add {a₀ a₁ a₂ : Symbol n V W m}
    (ha₁ : a₁.HasCompactSpatialSupport) (ha₂ : a₂.HasCompactSpatialSupport)
    (heq : a₀.coefficient = a₁.coefficient + a₂.coefficient) (t : ℝ) (x ξ : CoordinateSpace n) :
    scaledAdjoint a₀ t x ξ = scaledAdjoint a₁ t x ξ + scaledAdjoint a₂ t x ξ := by
  have hint1 := ha₁.integrable_fourierChar_smul_fourier_slice_sub_smul (t * (2 * π)) x ξ
  have hint2 := ha₂.integrable_fourierChar_smul_fourier_slice_sub_smul (t * (2 * π)) x ξ
  simp only [scaledAdjoint, shiftIntegrand, ← map_add, ← integral_add hint1 hint2]
  congr 1
  refine integral_congr_ae (.of_forall fun θ ↦ ?_)
  have hslice : (fun y ↦ a₀.coefficient (y, ξ - (t * (2 * π)) • θ)) =
      (fun y ↦ a₁.coefficient (y, ξ - (t * (2 * π)) • θ)) +
        (fun y ↦ a₂.coefficient (y, ξ - (t * (2 * π)) • θ)) := by
    funext y
    exact congrFun heq (y, ξ - (t * (2 * π)) • θ)
  have hi1 : Integrable (fun y ↦ a₁.coefficient (y, ξ - (t * (2 * π)) • θ)) :=
    (a₁.contDiff_coefficient.continuous.comp
      (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (ha₁.hasCompactSupport_slice _)
  have hi2 : Integrable (fun y ↦ a₂.coefficient (y, ξ - (t * (2 * π)) • θ)) :=
    (a₂.contDiff_coefficient.continuous.comp
      (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (ha₂.hasCompactSupport_slice _)
  simp only [hslice, hi1.fourier_add hi2, Pi.add_apply, smul_add]

/-- Additivity of `adjointTerm` coefficients. -/
private lemma coefficient_adjointTerm_eq_add {a₀ a₁ a₂ : Symbol n V W m}
    (heq : a₀.coefficient = a₁.coefficient + a₂.coefficient) (k : ℕ)
    (x ξ : CoordinateSpace n) :
    (a₀.adjointTerm k).coefficient (x, ξ) =
      (a₁.adjointTerm k).coefficient (x, ξ) + (a₂.adjointTerm k).coefficient (x, ξ) := by
  simp only [coefficient_adjointTerm, ← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [heq, mixedDeriv_add a₁.contDiff_coefficient a₂.contDiff_coefficient, map_add]

/-- Additivity of `remainderAt`. -/
private lemma remainderAt_eq_add {a₀ a₁ a₂ : Symbol n V W m}
    (ha₁ : a₁.HasCompactSpatialSupport) (ha₂ : a₂.HasCompactSpatialSupport)
    (heq : a₀.coefficient = a₁.coefficient + a₂.coefficient)
    (N : ℕ) (t : ℝ) (x ξ : CoordinateSpace n) :
    remainderAt a₀ N t x ξ = remainderAt a₁ N t x ξ + remainderAt a₂ N t x ξ := by
  simp only [remainderAt, scaledAdjoint_eq_add ha₁ ha₂ heq,
    coefficient_adjointTerm_eq_add heq, smul_add, Finset.sum_add_distrib]
  abel

/-- Additivity of `adjoint` coefficients. -/
private lemma coefficient_adjoint_eq_add {a₀ a₁ a₂ : Symbol n V W m}
    (ha₀ : a₀.HasCompactSpatialSupport) (ha₁ : a₁.HasCompactSpatialSupport)
    (ha₂ : a₂.HasCompactSpatialSupport)
    (heq : a₀.coefficient = a₁.coefficient + a₂.coefficient)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (adjoint a₀ ha₀).coefficient p =
      (adjoint a₁ ha₁).coefficient p + (adjoint a₂ ha₂).coefficient p := by
  obtain ⟨x, ξ⟩ := p
  rw [← scaledAdjoint_one ha₀, ← scaledAdjoint_one ha₁, ← scaledAdjoint_one ha₂]
  exact scaledAdjoint_eq_add ha₁ ha₂ heq 1 x ξ

/-- Uniform spatial decay of `remainderAt (cutoffSymbol φ c a) N t x ξ` for `t ∈ [0, 1]`. -/
private lemma exists_decay_remainderAt_cutoffSymbol (N : ℕ) :
    ∀ {m : ℝ} (φ : CoordinateSpace n → ℝ) (_hφ : ContDiff ℝ ∞ φ) (_hφs : HasCompactSupport φ)
      {a : Symbol n V W m} (_ha : a.IsUniform),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : CoordinateSpace n) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
        ∀ (x ξ : CoordinateSpace n),
          (1 + ‖x - c‖) ^ (2 * n) *
            ‖remainderAt (cutoffSymbol φ _hφ _hφs c a) N t x ξ‖ ≤
            C * (1 + ‖ξ‖ ^ 2) ^ ((m - N) / 2) := by
  induction N with
  | zero =>
    intro m φ hφ hφs a ha
    obtain ⟨C, hC0, hC⟩ := exists_decay_scaledAdjoint_cutoffSymbol φ hφ hφs ha
    refine ⟨C, hC0, fun c t ht x ξ ↦ ?_⟩
    have ht2 : |t| ≤ 2 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa only [remainderAt, Finset.range_zero, Finset.sum_empty, sub_zero, Nat.cast_zero,
      sub_zero] using hC c t ht2 x ξ
  | succ N ih =>
    intro m φ hφ hφs a ha
    choose C₁ hC₁0 hC₁ using fun j : Fin n ↦
      ih (coordinateDeriv [j] φ) (hφ.coordinateDeriv [j])
        (hasCompactSupport_coordinateDeriv hφs [j]) (ha.frequencyDeriv j)
    choose C₂ hC₂0 hC₂ using fun j : Fin n ↦
      ih φ hφ hφs ((ha.frequencyDeriv j).spatialDeriv j)
    refine ⟨∑ j, (C₁ j + C₂ j), Finset.sum_nonneg fun j _ ↦ add_nonneg (hC₁0 j) (hC₂0 j),
      fun c t ht x ξ ↦ ?_⟩
    have hw : (1 + ‖ξ‖ ^ 2) ^ ((m - 1 - N) / 2) =
        (1 + ‖ξ‖ ^ 2) ^ ((m - ((N + 1 : ℕ) : ℝ)) / 2) := by
      congr 1
      push_cast
      ring
    have hsplit (j : Fin n) (s : ℝ) :
        remainderAt (spatialDeriv j (frequencyDeriv j (cutoffSymbol φ hφ hφs c a))) N s x ξ =
          remainderAt (cutoffSymbol (coordinateDeriv [j] φ) (hφ.coordinateDeriv [j])
            (hasCompactSupport_coordinateDeriv hφs [j]) c (frequencyDeriv j a)) N s x ξ +
          remainderAt (cutoffSymbol φ hφ hφs c (spatialDeriv j (frequencyDeriv j a))) N s x ξ := by
      refine remainderAt_eq_add (hasCompactSpatialSupport_cutoffSymbol _ _ _ _ _)
        (hasCompactSpatialSupport_cutoffSymbol _ _ _ _ _) ?_ N s x ξ
      rw [frequencyDeriv_cutoffSymbol, spatialDeriv_cutoffSymbol]
      rfl
    have hpos : (0 : ℝ) < (1 + ‖x - c‖) ^ (2 * n) := by positivity
    let B : ℝ := (∑ j, (C₁ j + C₂ j)) * (1 + ‖ξ‖ ^ 2) ^ ((m - ((N + 1 : ℕ) : ℝ)) / 2) *
      ((1 + ‖x - c‖) ^ (2 * n))⁻¹
    have hB0 : 0 ≤ B := by
      have hS : 0 ≤ ∑ j, (C₁ j + C₂ j) :=
        Finset.sum_nonneg fun j _ ↦ add_nonneg (hC₁0 j) (hC₂0 j)
      positivity
    have hbound : ∀ s ∈ Set.Ico (0 : ℝ) 1,
        ‖(-Complex.I) • ∑ j, remainderAt
            (spatialDeriv j (frequencyDeriv j (cutoffSymbol φ hφ hφs c a))) N s x ξ‖ ≤ B := by
      intro s hs
      rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
      refine (norm_sum_le _ _).trans ?_
      rw [le_mul_inv_iff₀ hpos, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [hsplit j s]
      have h1 := hC₁ j c s (Set.Ico_subset_Icc_self hs) x ξ
      have h2 := hC₂ j c s (Set.Ico_subset_Icc_self hs) x ξ
      rw [hw] at h1 h2
      have htri := norm_add_le
        (remainderAt (cutoffSymbol (coordinateDeriv [j] φ) (hφ.coordinateDeriv [j])
          (hasCompactSupport_coordinateDeriv hφs [j]) c (frequencyDeriv j a)) N s x ξ)
        (remainderAt (cutoffSymbol φ hφ hφs c (spatialDeriv j (frequencyDeriv j a))) N s x ξ)
      nlinarith
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s hs ↦ (hasDerivAt_remainderAt (hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c a) N
        (abs_le.2 ⟨by linarith [hs.1], hs.2⟩) x ξ).hasDerivWithinAt) hbound t ht
    rw [remainderAt_zero (hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c a),
      sub_zero, sub_zero] at hmv
    have hle : ‖remainderAt (cutoffSymbol φ hφ hφs c a) (N + 1) t x ξ‖ ≤ B :=
      hmv.trans (mul_le_of_le_one_right hB0 ht.2)
    rw [mul_comm, ← le_mul_inv_iff₀ hpos]
    exact hle

/-- Uniform `(1 + ‖x - c‖)^(2n)` spatial decay for all mixed derivatives of the localized adjoint
remainder `(cutoffSymbol φ c a).adjointRemainder _ N`. -/
private lemma exists_decay_mixedDeriv_adjointRemainder_cutoffSymbol
    (N : ℕ) (α β : List (Fin n)) :
    ∀ {m : ℝ} (φ : CoordinateSpace n → ℝ) (_hφ : ContDiff ℝ ∞ φ) (_hφs : HasCompactSupport φ)
      {a : Symbol n V W m} (_ha : a.IsUniform),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (c x ξ : CoordinateSpace n),
        (1 + ‖x - c‖) ^ (2 * n) *
          ‖mixedDeriv α β ((cutoffSymbol φ _hφ _hφs c a).adjointRemainder
            (hasCompactSpatialSupport_cutoffSymbol φ _hφ _hφs c a) N).coefficient x ξ‖ ≤
          C * (1 + ‖ξ‖ ^ 2) ^ ((m - N - β.length) / 2) := by
  obtain ⟨D, hD⟩ : ∃ D, α.length + β.length = D := ⟨_, rfl⟩
  induction D generalizing α β with
  | zero =>
    obtain ⟨rfl, rfl⟩ : α = [] ∧ β = [] := by simpa [List.length_eq_zero_iff] using hD
    intro m φ hφ hφs a ha
    obtain ⟨C, hC0, hC⟩ := exists_decay_remainderAt_cutoffSymbol N φ hφ hφs ha
    refine ⟨C, hC0, fun c x ξ ↦ ?_⟩
    have hcoeff : ((cutoffSymbol φ hφ hφs c a).adjointRemainder
        (hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c a) N).coefficient (x, ξ) =
        remainderAt (cutoffSymbol φ hφ hφs c a) N 1 x ξ := by
      simp [coefficient_adjointRemainder, remainderAt,
        scaledAdjoint_one (hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c a)]
    rw [mixedDeriv_nil_nil, hcoeff]
    simpa only [List.length_nil, Nat.cast_zero, sub_zero] using hC c 1 ⟨zero_le_one, le_rfl⟩ x ξ
  | succ D ih =>
    intro m φ hφ hφs a ha
    rcases List.eq_nil_or_concat' β with rfl | ⟨β', j, rfl⟩
    · rcases List.eq_nil_or_concat' α with rfl | ⟨α', j, rfl⟩
      · simp at hD
      · have hlen : α'.length + ([] : List (Fin n)).length = D := by
          simp only [List.length_append, List.length_singleton, List.length_nil] at hD ⊢
          omega
        obtain ⟨C₁, hC₁0, hC₁⟩ := ih α' [] hlen (coordinateDeriv [j] φ) (hφ.coordinateDeriv [j])
          (hasCompactSupport_coordinateDeriv hφs [j]) ha
        obtain ⟨C₂, hC₂0, hC₂⟩ := ih α' [] hlen φ hφ hφs (ha.spatialDeriv j)
        refine ⟨C₁ + C₂, by positivity, fun c x ξ ↦ ?_⟩
        let s0 := (cutoffSymbol φ hφ hφs c a).adjointRemainder
          (hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c a) N
        let s1 := (cutoffSymbol (coordinateDeriv [j] φ) (hφ.coordinateDeriv [j])
          (hasCompactSupport_coordinateDeriv hφs [j]) c a).adjointRemainder
          (hasCompactSpatialSupport_cutoffSymbol _ _ _ _ _) N
        let s2 := (cutoffSymbol φ hφ hφs c (spatialDeriv j a)).adjointRemainder
          (hasCompactSpatialSupport_cutoffSymbol _ _ _ _ _) N
        have hfun : (fun q : CoordinateSpace n × CoordinateSpace n ↦
            coordinateDeriv [j] (fun y ↦ s0.coefficient (y, q.2)) q.1) =
            s1.coefficient + s2.coefficient := by
          funext ⟨y, η⟩
          dsimp only [Pi.add_apply]
          rw [← coefficient_spatialDeriv]
          have hadj : (spatialDeriv j (adjoint (cutoffSymbol φ hφ hφs c a)
              (hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c a))).coefficient (y, η) =
              (adjoint (cutoffSymbol (coordinateDeriv [j] φ) (hφ.coordinateDeriv [j])
                (hasCompactSupport_coordinateDeriv hφs [j]) c a)
                (hasCompactSpatialSupport_cutoffSymbol _ _ _ _ _)).coefficient (y, η) +
              (adjoint (cutoffSymbol φ hφ hφs c (spatialDeriv j a))
                (hasCompactSpatialSupport_cutoffSymbol _ _ _ _ _)).coefficient (y, η) := by
            rw [spatialDeriv_adjoint]
            exact coefficient_adjoint_eq_add _ (hasCompactSpatialSupport_cutoffSymbol _ _ _ _ _)
              (hasCompactSpatialSupport_cutoffSymbol _ _ _ _ _)
              (by rw [spatialDeriv_cutoffSymbol]; rfl) (y, η)
          have hterm (k : ℕ) :
              (spatialDeriv j ((cutoffSymbol φ hφ hφs c a).adjointTerm k)).coefficient (y, η) =
              ((cutoffSymbol (coordinateDeriv [j] φ) (hφ.coordinateDeriv [j])
                (hasCompactSupport_coordinateDeriv hφs [j]) c a).adjointTerm k).coefficient (y, η) +
              ((cutoffSymbol φ hφ hφs c (spatialDeriv j a)).adjointTerm k).coefficient (y, η) := by
            rw [spatialDeriv_adjointTerm]
            exact coefficient_adjointTerm_eq_add (by rw [spatialDeriv_cutoffSymbol]; rfl) k y η
          have hrem : (spatialDeriv j s0).coefficient (y, η) =
              (spatialDeriv j (adjoint (cutoffSymbol φ hφ hφs c a)
                (hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c a))).coefficient (y, η) -
              ∑ k ∈ range N, (spatialDeriv j
                ((cutoffSymbol φ hφ hφs c a).adjointTerm k)).coefficient (y, η) := by
            have h := congrFun (congrArg Symbol.coefficient
              (congrArg (spatialDeriv j) (adjoint_eq_sum_adjointTerm_add_adjointRemainder
                (hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c a) N))) (y, η)
            simp only [map_add, map_sum, spatialDeriv_inclusion, coefficient_add, coefficient_sum,
              coefficient_inclusion, Pi.add_apply, Finset.sum_apply] at h
            exact eq_sub_of_add_eq' h.symm
          rw [hrem, hadj]
          simp only [s1, s2, coefficient_adjointRemainder, Pi.sub_apply, Finset.sum_apply, hterm,
            Finset.sum_add_distrib]
          abel
        rw [← mixedDeriv_coordinateDeriv_fst s0.contDiff_coefficient, hfun,
          mixedDeriv_add s1.contDiff_coefficient s2.contDiff_coefficient]
        have hpos : (0 : ℝ) ≤ (1 + ‖x - c‖) ^ (2 * n) := by positivity
        calc (1 + ‖x - c‖) ^ (2 * n) *
              ‖mixedDeriv α' [] s1.coefficient x ξ + mixedDeriv α' [] s2.coefficient x ξ‖
            ≤ (1 + ‖x - c‖) ^ (2 * n) * ‖mixedDeriv α' [] s1.coefficient x ξ‖ +
              (1 + ‖x - c‖) ^ (2 * n) * ‖mixedDeriv α' [] s2.coefficient x ξ‖ := by
                nlinarith [norm_add_le (mixedDeriv α' [] s1.coefficient x ξ)
                  (mixedDeriv α' [] s2.coefficient x ξ)]
          _ ≤ C₁ * (1 + ‖ξ‖ ^ 2) ^ ((m - N - ([] : List (Fin n)).length) / 2) +
              C₂ * (1 + ‖ξ‖ ^ 2) ^ ((m - N - ([] : List (Fin n)).length) / 2) :=
              add_le_add (hC₁ c x ξ) (hC₂ c x ξ)
          _ = (C₁ + C₂) * (1 + ‖ξ‖ ^ 2) ^ ((m - N - ([] : List (Fin n)).length) / 2) := by ring
    · have hlen : α.length + β'.length = D := by
        simp only [List.length_append, List.length_singleton] at hD
        omega
      obtain ⟨C₁, hC₁0, hC₁⟩ := ih α β' hlen φ hφ hφs (ha.frequencyDeriv j)
      refine ⟨C₁, hC₁0, fun c x ξ ↦ ?_⟩
      let s0 := (cutoffSymbol φ hφ hφs c a).adjointRemainder
        (hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c a) N
      let s1 := (cutoffSymbol φ hφ hφs c (frequencyDeriv j a)).adjointRemainder
        (hasCompactSpatialSupport_cutoffSymbol _ _ _ _ _) N
      have hfun : (fun q : CoordinateSpace n × CoordinateSpace n ↦
          coordinateDeriv [j] (fun η ↦ s0.coefficient (q.1, η)) q.2) = s1.coefficient := by
        funext ⟨y, η⟩
        dsimp only
        rw [← coefficient_frequencyDeriv]
        have hrem : (frequencyDeriv j s0).coefficient (y, η) =
            (frequencyDeriv j (adjoint (cutoffSymbol φ hφ hφs c a)
              (hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c a))).coefficient (y, η) -
            ∑ k ∈ range N, (frequencyDeriv j
              ((cutoffSymbol φ hφ hφs c a).adjointTerm k)).coefficient (y, η) := by
          have h := congrFun (congrArg Symbol.coefficient
            (congrArg (frequencyDeriv j) (adjoint_eq_sum_adjointTerm_add_adjointRemainder
              (hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c a) N))) (y, η)
          simp only [map_add, map_sum, frequencyDeriv_inclusion, coefficient_add, coefficient_sum,
            coefficient_inclusion, Pi.add_apply, Finset.sum_apply] at h
          exact eq_sub_of_add_eq' h.symm
        rw [hrem, frequencyDeriv_adjoint]
        simp only [s1, coefficient_adjointRemainder, Pi.sub_apply, Finset.sum_apply,
          coefficient_frequencyDeriv_adjointTerm, frequencyDeriv_cutoffSymbol]
      have hexp : (m - 1 - N - β'.length) / 2 = (m - N - (β' ++ [j]).length) / 2 := by
        simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
        ring
      rw [← mixedDeriv_coordinateDeriv_snd, hfun, ← hexp]
      exact hC₁ c x ξ

omit [CompleteSpace V] [CompleteSpace W] in
/-- `a.latticePiece k` equals `cutoffSymbol (latticeBump n) ... (latticePoint k) a`. -/
private lemma latticePiece_eq_cutoffSymbol (a : Symbol n V W m) (k : Fin n → ℤ) :
    a.latticePiece k =
      cutoffSymbol (latticeBump n) contDiff_latticeBump hasCompactSupport_latticeBump
        (latticePoint k) a := by
  ext1
  funext p
  rw [Symbol.coefficient_latticePiece, coefficient_cutoffSymbol]

/-- Uniform spatial decay of mixed derivatives of `(a.latticePiece k).adjointRemainder _ N`. -/
private theorem exists_decay_mixedDeriv_adjointRemainder_latticePiece
    (a : Symbol n V W m) (ha : a.IsUniform) (N : ℕ) (α β : List (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : Fin n → ℤ) (x ξ : CoordinateSpace n),
      (1 + ‖x - latticePoint k‖) ^ (2 * n) *
        ‖mixedDeriv α β ((a.latticePiece k).adjointRemainder
          (a.hasCompactSpatialSupport_latticePiece k) N).coefficient x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m - N - β.length) / 2) := by
  obtain ⟨C, hC0, hC⟩ := exists_decay_mixedDeriv_adjointRemainder_cutoffSymbol N α β
    (latticeBump n) contDiff_latticeBump hasCompactSupport_latticeBump ha
  refine ⟨C, hC0, fun k x ξ ↦ ?_⟩
  have hcoef : ((a.latticePiece k).adjointRemainder
      (a.hasCompactSpatialSupport_latticePiece k) N).coefficient =
      ((cutoffSymbol (latticeBump n) contDiff_latticeBump hasCompactSupport_latticeBump
        (latticePoint k) a).adjointRemainder
        (hasCompactSpatialSupport_cutoffSymbol _ _ _ _ _) N).coefficient := by
    simp only [coefficient_adjointRemainder, latticePiece_eq_cutoffSymbol]
  rw [hcoef]
  exact hC (latticePoint k) x ξ

end LocalizedRemainder

/-! ### Global uniform formal adjoint symbol and remainder -/

section UniformAdjoint

variable {n : ℕ} {m : ℝ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **Global uniform adjoint remainder** of order `m - N`:
`∑_{k ∈ ℤⁿ} (a.latticePiece k).adjointRemainder _ N`. -/
def uniformAdjointRemainder (a : Symbol n V W m) (ha : a.IsUniform) (N : ℕ) :
    Symbol n W V (m - N) :=
  symbolTsum
    (fun k ↦ (a.latticePiece k).adjointRemainder (a.hasCompactSpatialSupport_latticePiece k) N)
    (fun α β ↦ exists_decay_mixedDeriv_adjointRemainder_latticePiece a ha N α β)

/-- The global uniform adjoint remainder is uniform. -/
theorem isUniform_uniformAdjointRemainder (a : Symbol n V W m) (ha : a.IsUniform) (N : ℕ) :
    (uniformAdjointRemainder a ha N).IsUniform :=
  isUniform_symbolTsum _ _

/-- **Global uniform formal adjoint symbol** `a*` of order `m` for a uniform symbol
`a ∈ S^m_{\mathrm{unif}}(ℝⁿ; 𝓛(V, W))`. -/
def uniformAdjoint (a : Symbol n V W m) (ha : a.IsUniform) : Symbol n W V m :=
  inclusion (by simp) (uniformAdjointRemainder a ha 0)

/-- The global uniform adjoint symbol is uniform. -/
theorem isUniform_uniformAdjoint (a : Symbol n V W m) (ha : a.IsUniform) :
    (uniformAdjoint a ha).IsUniform :=
  (isUniform_uniformAdjointRemainder a ha 0).inclusion _

/-- Coefficient formula for `uniformAdjoint`: pointwise sum of the lattice-piece adjoints. -/
theorem coefficient_uniformAdjoint (a : Symbol n V W m) (ha : a.IsUniform)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (uniformAdjoint a ha).coefficient p =
      ∑' k : Fin n → ℤ,
        ((a.latticePiece k).adjoint (a.hasCompactSpatialSupport_latticePiece k)).coefficient p := by
  rw [uniformAdjoint, coefficient_inclusion, uniformAdjointRemainder, coefficient_symbolTsum]
  refine tsum_congr fun k ↦ ?_
  simp [coefficient_adjointRemainder]

/-- Exact remainder expansion for `uniformAdjointRemainder`:
`(uniformAdjointRemainder a ha N) = (uniformAdjoint a ha) - ∑_{j < N} adjointTerm a j`. -/
theorem coefficient_uniformAdjointRemainder (a : Symbol n V W m) (ha : a.IsUniform) (N : ℕ)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (uniformAdjointRemainder a ha N).coefficient p =
      (uniformAdjoint a ha).coefficient p -
        ∑ j ∈ range N, (a.adjointTerm j).coefficient p := by
  obtain ⟨x, ξ⟩ := p
  rw [uniformAdjointRemainder, coefficient_symbolTsum, coefficient_uniformAdjoint]
  obtain ⟨C, -, hC⟩ := exists_decay_mixedDeriv_adjointRemainder_latticePiece a ha 0 [] []
  have hsum_adj : Summable fun k : Fin n → ℤ ↦
      ((a.latticePiece k).adjoint (a.hasCompactSpatialSupport_latticePiece k)).coefficient
        (x, ξ) := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_inv_one_add_norm_pow x).mul_left (C * (1 + ‖ξ‖ ^ 2) ^ (m / 2))))
    have hpos : 0 < (1 + ‖x - latticePoint k‖) ^ (2 * n) := by positivity
    rw [le_mul_inv_iff₀ hpos, mul_comm]
    simpa [mixedDeriv_nil_nil, coefficient_adjointRemainder] using hC k x ξ
  have hpoly_zero (k : Fin n → ℤ) (hk : k ∉ localLatticeFinset x) :
      (∑ j ∈ range N, ((a.latticePiece k).adjointTerm j).coefficient (x, ξ)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [coefficient_adjointTerm]
    suffices ∑ w : Fin j → Fin n, ContinuousLinearMap.adjoint
        (mixedDeriv (List.ofFn w) (List.ofFn w) (a.latticePiece k).coefficient x ξ) = 0 by
      rw [this, smul_zero]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    rw [Symbol.mixedDeriv_latticePiece_eq_zero a hk (List.ofFn w) (List.ofFn w) ξ, map_zero]
  have hsum_poly : Summable fun k : Fin n → ℤ ↦
      ∑ j ∈ range N, ((a.latticePiece k).adjointTerm j).coefficient (x, ξ) :=
    summable_of_ne_finset_zero (s := localLatticeFinset x) fun k hk ↦ hpoly_zero k hk
  have htsum_poly : (∑' k : Fin n → ℤ,
      ∑ j ∈ range N, ((a.latticePiece k).adjointTerm j).coefficient (x, ξ)) =
      ∑ j ∈ range N, (a.adjointTerm j).coefficient (x, ξ) := by
    rw [tsum_eq_sum (s := localLatticeFinset x) fun k hk ↦ hpoly_zero k hk, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [coefficient_adjointTerm, ← Finset.smul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [← map_sum]
    congr 1
    have hts := Symbol.tsum_mixedDeriv_latticePiece a (List.ofFn w) (List.ofFn w) x ξ
    rw [tsum_eq_sum (s := localLatticeFinset x) fun k hk ↦
      Symbol.mixedDeriv_latticePiece_eq_zero a hk (List.ofFn w) (List.ofFn w) ξ] at hts
    exact hts
  have hpoint (k : Fin n → ℤ) :
      ((a.latticePiece k).adjointRemainder (a.hasCompactSpatialSupport_latticePiece k)
          N).coefficient (x, ξ) =
        ((a.latticePiece k).adjoint (a.hasCompactSpatialSupport_latticePiece k)).coefficient
            (x, ξ) -
          ∑ j ∈ range N, ((a.latticePiece k).adjointTerm j).coefficient (x, ξ) := by
    have h := congrFun (coefficient_adjointRemainder
      (a.hasCompactSpatialSupport_latticePiece k) N) (x, ξ)
    simpa only [Pi.sub_apply, Finset.sum_apply] using h
  simp_rw [hpoint]
  rw [hsum_adj.tsum_sub hsum_poly, htsum_poly]

/-- First-order remainder identity: `a* - a† = uniformAdjointRemainder a ha 1`. -/
theorem coefficient_uniformAdjoint_sub_adjoint (a : Symbol n V W m) (ha : a.IsUniform)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (uniformAdjoint a ha).coefficient p - ContinuousLinearMap.adjoint (a.coefficient p) =
      (uniformAdjointRemainder a ha 1).coefficient p := by
  rw [coefficient_uniformAdjointRemainder]
  simp

/-- Continuity of the lattice weight sum `x ↦ ∑' k, ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹`. -/
private lemma continuous_tsum_inv_one_add_norm_pow :
    Continuous (fun x : CoordinateSpace n ↦
      ∑' k : Fin n → ℤ, ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹) := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  let R : ℝ := ‖x₀‖ + 1
  have hR : 0 ≤ R := by positivity
  have hcontOn : ContinuousOn
      (fun x : CoordinateSpace n ↦ ∑' k : Fin n → ℤ, ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹)
      (Metric.closedBall (0 : CoordinateSpace n) R) := by
    refine continuousOn_tsum (u := fun k ↦ (1 + R) ^ (2 * n) * latticeWeight k)
      (fun k ↦ (((continuous_const.add (continuous_id.sub continuous_const).norm).pow
        (2 * n)).inv₀ fun x ↦
          (by positivity : (0 : ℝ) < (1 + ‖x - latticePoint k‖) ^ (2 * n)).ne').continuousOn)
      (summable_latticeWeight.mul_left _) fun k x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_one_add_norm_pow_le_of_norm_le hR hx k
  refine hcontOn.continuousAt (Metric.closedBall_mem_nhds_of_mem ?_)
  rw [Metric.mem_ball, dist_zero_right]
  linarith

/-- **Formal `L²` adjoint identity for global uniform symbols:**
`∫ ⟪Op(a) u, v⟫ = ∫ ⟪u, Op(a*) v⟫` for all Schwartz functions `u ∈ 𝓢(ℝⁿ, V)` and `v ∈ 𝓢(ℝⁿ, W)`. -/
theorem integral_inner_quantizeSchwartzValue_uniformAdjoint
    (a : Symbol n V W m) (ha : a.IsUniform)
    (u : 𝓢(CoordinateSpace n, V)) (v : 𝓢(CoordinateSpace n, W)) :
    ∫ x, inner ℂ (quantizeSchwartzValue a.coefficient u x) (v x) =
      ∫ x, inner ℂ (u x) (quantizeSchwartzValue (uniformAdjoint a ha).coefficient v x) := by
  -- Side 1: sum the left-hand side via the lattice partition of unity on `Op(a) u`.
  let w : 𝓢(CoordinateSpace n, W) := a.quantizeUniformCLM ha u
  have hw_eq : quantizeSchwartzValue a.coefficient u = ⇑w :=
    funext fun x ↦ (a.quantizeUniformCLM_apply ha u x).symm
  have hpiece_lhs (k : Fin n → ℤ) (x : CoordinateSpace n) :
      quantizeSchwartzValue (a.latticePiece k).coefficient u x =
        latticeBump n (x - latticePoint k) • quantizeSchwartzValue a.coefficient u x := by
    rw [latticePiece_eq_cutoffSymbol, quantizeSchwartzValue_cutoffSymbol]
  have hsum_lhs : HasSum
      (fun k : Fin n → ℤ ↦ ∫ x, inner ℂ (quantizeSchwartzValue (a.latticePiece k).coefficient u x)
        (v x))
      (∫ x, inner ℂ (quantizeSchwartzValue a.coefficient u x) (v x)) := by
    let F : (Fin n → ℤ) → CoordinateSpace n → ℂ := fun k x ↦
      inner ℂ (quantizeSchwartzValue (a.latticePiece k).coefficient u x) (v x)
    let bound : (Fin n → ℤ) → CoordinateSpace n → ℝ := fun k x ↦
      latticeBump n (x - latticePoint k) * (‖w x‖ * ‖v x‖)
    have hF_meas (k : Fin n → ℤ) : AEStronglyMeasurable (F k) volume := by
      have hcont : Continuous (F k) := by
        have hFeq : F k = fun x ↦
            inner ℂ (latticeBump n (x - latticePoint k) • w x) (v x) := by
          funext x
          simp only [F, hpiece_lhs, hw_eq]
        rw [hFeq]
        exact (((contDiff_latticeBump (k := ⊤)).continuous.comp
          (continuous_id.sub continuous_const)).smul w.continuous).inner v.continuous
      exact hcont.aestronglyMeasurable
    have hF_bound (k : Fin n → ℤ) : ∀ᵐ x ∂volume, ‖F k x‖ ≤ bound k x := .of_forall fun x ↦ by
      simp only [F, bound, hpiece_lhs]
      refine (norm_inner_le_norm _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (latticeBump_nonneg _), mul_assoc]
      simp [w, a.quantizeUniformCLM_apply]
    have hbound_sum : ∀ᵐ x ∂volume, Summable fun k ↦ bound k x := .of_forall fun x ↦
      (hasSum_latticeBump_sub x).summable.mul_right _
    have hbound_int : Integrable fun x ↦ ∑' k, bound k x := by
      have heq : (fun x ↦ ∑' k, bound k x) = fun x ↦ ‖w x‖ * ‖v x‖ := by
        funext x
        simp only [bound, tsum_mul_right, (hasSum_latticeBump_sub x).tsum_eq, one_mul]
      rw [heq]
      refine (v.integrable.norm.const_mul ‖w.toBoundedContinuousFunction‖).mono'
        (w.continuous.norm.mul v.continuous.norm).aestronglyMeasurable (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (w.toBoundedContinuousFunction.norm_coe_le_norm x)
        (norm_nonneg _)
    have hlim : ∀ᵐ x ∂volume, HasSum (fun k ↦ F k x)
        (inner ℂ (quantizeSchwartzValue a.coefficient u x) (v x)) := .of_forall fun x ↦ by
      have h1 := ((hasSum_latticeBump_sub x).smul_const
        (inner ℂ (quantizeSchwartzValue a.coefficient u x) (v x)))
      rw [one_smul] at h1
      refine h1.congr_fun fun k ↦ ?_
      simp only [F, hpiece_lhs, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal]
      rfl
    exact hasSum_integral_of_dominated_convergence bound hF_meas hF_bound hbound_sum hbound_int hlim
  -- Side 2: sum the right-hand side via spatial decay of `(a.latticePiece k).adjoint`.
  obtain ⟨C, hC0, hC⟩ := exists_decay_mixedDeriv_adjointRemainder_latticePiece a ha 0 [] []
  let Iv : ℝ := ∫ ζ : CoordinateSpace n, (1 + ‖(2 * π) • ζ‖ ^ 2) ^ (m / 2) * ‖𝓕 v ζ‖
  have hIv_int : Integrable (fun ζ : CoordinateSpace n ↦
      (1 + ‖(2 * π) • ζ‖ ^ 2) ^ (m / 2) * ‖𝓕 v ζ‖) :=
    (𝓕 v).integrable_one_add_norm_smul_sq_rpow_mul_norm (2 * π) m
  have hIv0 : 0 ≤ Iv := integral_nonneg fun _ ↦ by positivity
  have hpiece_bound (k : Fin n → ℤ) (x : CoordinateSpace n) :
      ‖quantizeSchwartzValue ((a.latticePiece k).adjoint
          (a.hasCompactSpatialSupport_latticePiece k)).coefficient v x‖ ≤
        (C * Iv) * ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹ := by
    rw [quantizeSchwartzValue_def]
    have hpos : 0 < (1 + ‖x - latticePoint k‖) ^ (2 * n) := by positivity
    refine (norm_integral_le_of_norm_le
      (hIv_int.const_mul (C * ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹))
      (.of_forall fun ζ ↦ ?_)).trans_eq ?_
    · rw [Circle.norm_smul]
      have hcoeff : ‖((a.latticePiece k).adjoint
          (a.hasCompactSpatialSupport_latticePiece k)).coefficient (x, (2 * π) • ζ)‖ ≤
          C * ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹ *
            (1 + ‖(2 * π) • ζ‖ ^ 2) ^ (m / 2) := by
        have h := hC k x ((2 * π) • ζ)
        rw [mixedDeriv_nil_nil, coefficient_adjointRemainder] at h
        simp only [Finset.range_zero, Finset.sum_empty, sub_zero, List.length_nil,
          Nat.cast_zero, Pi.sub_apply, Pi.zero_apply] at h
        rw [mul_right_comm, le_mul_inv_iff₀ hpos, mul_comm]
        exact h
      calc ‖((a.latticePiece k).adjoint
              (a.hasCompactSpatialSupport_latticePiece k)).coefficient (x, (2 * π) • ζ) (𝓕 v ζ)‖
          ≤ ‖((a.latticePiece k).adjoint
              (a.hasCompactSpatialSupport_latticePiece k)).coefficient (x, (2 * π) • ζ)‖ *
              ‖𝓕 v ζ‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (C * ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹ *
              (1 + ‖(2 * π) • ζ‖ ^ 2) ^ (m / 2)) * ‖𝓕 v ζ‖ := by gcongr
        _ = C * ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹ *
              ((1 + ‖(2 * π) • ζ‖ ^ 2) ^ (m / 2) * ‖𝓕 v ζ‖) := by ring
    · rw [integral_const_mul]
      ring
  have hpoint_rhs (x : CoordinateSpace n) : HasSum
      (fun k : Fin n → ℤ ↦ quantizeSchwartzValue
        ((a.latticePiece k).adjoint (a.hasCompactSpatialSupport_latticePiece k)).coefficient v x)
      (quantizeSchwartzValue (uniformAdjoint a ha).coefficient v x) := by
    let F : (Fin n → ℤ) → CoordinateSpace n → V := fun k ζ ↦
      𝐞 ⟪ζ, x⟫ • ((a.latticePiece k).adjoint
        (a.hasCompactSpatialSupport_latticePiece k)).coefficient (x, (2 * π) • ζ) (𝓕 v ζ)
    let bound : (Fin n → ℤ) → CoordinateSpace n → ℝ := fun k ζ ↦
      C * ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹ *
        ((1 + ‖(2 * π) • ζ‖ ^ 2) ^ (m / 2) * ‖𝓕 v ζ‖)
    have hF_meas (k : Fin n → ℤ) : AEStronglyMeasurable (F k) volume :=
      ((Real.continuous_fourierChar.comp (by fun_prop)).smul
        ((((a.latticePiece k).adjoint
          (a.hasCompactSpatialSupport_latticePiece k)).contDiff_coefficient.continuous.comp
          (by fun_prop)).clm_apply (𝓕 v).continuous)).aestronglyMeasurable
    have hF_bound (k : Fin n → ℤ) : ∀ᵐ ζ ∂volume, ‖F k ζ‖ ≤ bound k ζ := .of_forall fun ζ ↦ by
      have hpos : 0 < (1 + ‖x - latticePoint k‖) ^ (2 * n) := by positivity
      have hcoeff : ‖((a.latticePiece k).adjoint
          (a.hasCompactSpatialSupport_latticePiece k)).coefficient (x, (2 * π) • ζ)‖ ≤
          C * (1 + ‖(2 * π) • ζ‖ ^ 2) ^ (m / 2) *
            ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹ := by
        rw [le_mul_inv_iff₀ hpos, mul_comm]
        simpa [mixedDeriv_nil_nil, coefficient_adjointRemainder] using hC k x ((2 * π) • ζ)
      simp only [F, bound, Circle.norm_smul]
      calc ‖((a.latticePiece k).adjoint
              (a.hasCompactSpatialSupport_latticePiece k)).coefficient (x, (2 * π) • ζ) (𝓕 v ζ)‖
          ≤ ‖((a.latticePiece k).adjoint
              (a.hasCompactSpatialSupport_latticePiece k)).coefficient (x, (2 * π) • ζ)‖ *
              ‖𝓕 v ζ‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (C * (1 + ‖(2 * π) • ζ‖ ^ 2) ^ (m / 2) *
              ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹) * ‖𝓕 v ζ‖ := by gcongr
        _ = C * ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹ *
              ((1 + ‖(2 * π) • ζ‖ ^ 2) ^ (m / 2) * ‖𝓕 v ζ‖) := by ring
    have hbound_sum : ∀ᵐ ζ ∂volume, Summable fun k ↦ bound k ζ := .of_forall fun ζ ↦
      ((summable_inv_one_add_norm_pow x).mul_left C).mul_right _
    have hbound_int : Integrable fun ζ ↦ ∑' k, bound k ζ := by
      have heq : (fun ζ ↦ ∑' k, bound k ζ) = fun ζ ↦
          (C * ∑' k, ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹) *
            ((1 + ‖(2 * π) • ζ‖ ^ 2) ^ (m / 2) * ‖𝓕 v ζ‖) := by
        funext ζ
        simp only [bound, tsum_mul_right, tsum_mul_left]
      rw [heq]
      exact hIv_int.const_mul _
    have hlim : ∀ᵐ ζ ∂volume, HasSum (fun k ↦ F k ζ)
        (𝐞 ⟪ζ, x⟫ • (uniformAdjoint a ha).coefficient (x, (2 * π) • ζ) (𝓕 v ζ)) :=
      .of_forall fun ζ ↦ by
        have hsum_op : Summable fun k : Fin n → ℤ ↦
            ((a.latticePiece k).adjoint
              (a.hasCompactSpatialSupport_latticePiece k)).coefficient (x, (2 * π) • ζ) := by
          refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
            ((summable_inv_one_add_norm_pow x).mul_left
              (C * (1 + ‖(2 * π) • ζ‖ ^ 2) ^ (m / 2))))
          have hpos : 0 < (1 + ‖x - latticePoint k‖) ^ (2 * n) := by positivity
          rw [le_mul_inv_iff₀ hpos, mul_comm]
          simpa [mixedDeriv_nil_nil, coefficient_adjointRemainder] using hC k x ((2 * π) • ζ)
        have hhs_op : HasSum (fun k : Fin n → ℤ ↦
            ((a.latticePiece k).adjoint
              (a.hasCompactSpatialSupport_latticePiece k)).coefficient (x, (2 * π) • ζ))
            ((uniformAdjoint a ha).coefficient (x, (2 * π) • ζ)) := by
          rw [coefficient_uniformAdjoint]
          exact hsum_op.hasSum
        exact ((ContinuousLinearMap.apply ℂ V (𝓕 v ζ)).hasSum hhs_op).const_smul (𝐞 ⟪ζ, x⟫)
    simpa only [quantizeSchwartzValue_def, F] using
      hasSum_integral_of_dominated_convergence bound hF_meas hF_bound hbound_sum hbound_int hlim
  have hsum_rhs : HasSum
      (fun k : Fin n → ℤ ↦ ∫ x, inner ℂ (u x)
        (quantizeSchwartzValue ((a.latticePiece k).adjoint
          (a.hasCompactSpatialSupport_latticePiece k)).coefficient v x))
      (∫ x, inner ℂ (u x) (quantizeSchwartzValue (uniformAdjoint a ha).coefficient v x)) := by
    let F : (Fin n → ℤ) → CoordinateSpace n → ℂ := fun k x ↦
      inner ℂ (u x) (quantizeSchwartzValue ((a.latticePiece k).adjoint
        (a.hasCompactSpatialSupport_latticePiece k)).coefficient v x)
    let bound : (Fin n → ℤ) → CoordinateSpace n → ℝ := fun k x ↦
      (C * Iv) * ‖u x‖ * ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹
    have hF_meas (k : Fin n → ℤ) : AEStronglyMeasurable (F k) volume :=
      (u.continuous.inner (((a.latticePiece k).adjoint
        (a.hasCompactSpatialSupport_latticePiece k)).continuous_quantizeSchwartzValue_coefficient
          v)).aestronglyMeasurable
    have hF_bound (k : Fin n → ℤ) : ∀ᵐ x ∂volume, ‖F k x‖ ≤ bound k x := .of_forall fun x ↦ by
      simp only [F, bound]
      calc ‖inner ℂ (u x) (quantizeSchwartzValue ((a.latticePiece k).adjoint
              (a.hasCompactSpatialSupport_latticePiece k)).coefficient v x)‖
          ≤ ‖u x‖ * ‖quantizeSchwartzValue ((a.latticePiece k).adjoint
            (a.hasCompactSpatialSupport_latticePiece k)).coefficient v x‖ :=
            norm_inner_le_norm _ _
        _ ≤ ‖u x‖ * ((C * Iv) * ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹) :=
              mul_le_mul_of_nonneg_left (hpiece_bound k x) (norm_nonneg _)
        _ = (C * Iv) * ‖u x‖ * ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹ := by ring
    have hbound_sum : ∀ᵐ x ∂volume, Summable fun k ↦ bound k x := .of_forall fun x ↦
      (summable_inv_one_add_norm_pow x).mul_left _
    have hbound_int : Integrable fun x ↦ ∑' k, bound k x := by
      have heq : (fun x ↦ ∑' k, bound k x) = fun x ↦
          ((C * Iv) * ‖u x‖) * ∑' k, ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹ := by
        funext x
        simp only [bound, tsum_mul_left]
      rw [heq]
      refine (u.integrable.norm.const_mul ((C * Iv) * latticeSumConst n)).mono'
        (((u.continuous.norm.const_mul (C * Iv)).mul
          continuous_tsum_inv_one_add_norm_pow).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
      have hts0 : 0 ≤ ∑' k : Fin n → ℤ, ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹ :=
        tsum_nonneg fun _ ↦ by positivity
      rw [Real.norm_of_nonneg (by positivity)]
      calc (C * Iv) * ‖u x‖ * ∑' k, ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹
          ≤ (C * Iv) * ‖u x‖ * latticeSumConst n :=
            mul_le_mul_of_nonneg_left (tsum_inv_one_add_norm_pow_le x) (by positivity)
        _ = (C * Iv) * latticeSumConst n * ‖u x‖ := by ring
    have hlim : ∀ᵐ x ∂volume, HasSum (fun k ↦ F k x)
        (inner ℂ (u x) (quantizeSchwartzValue (uniformAdjoint a ha).coefficient v x)) :=
      .of_forall fun x ↦
        ((innerSL ℂ (u x)).hasSum (hpoint_rhs x))
    exact hasSum_integral_of_dominated_convergence bound hF_meas hF_bound hbound_sum hbound_int hlim
  -- Compare termwise via `integral_inner_quantizeSchwartzValue_adjoint`.
  have hsum_lhs' : HasSum
      (fun k : Fin n → ℤ ↦ ∫ x, inner ℂ (u x)
        (quantizeSchwartzValue ((a.latticePiece k).adjoint
          (a.hasCompactSpatialSupport_latticePiece k)).coefficient v x))
      (∫ x, inner ℂ (quantizeSchwartzValue a.coefficient u x) (v x)) :=
    hsum_lhs.congr_fun fun k ↦
      (integral_inner_quantizeSchwartzValue_adjoint (a.latticePiece k)
        (a.hasCompactSpatialSupport_latticePiece k) u v).symm
  exact hsum_lhs'.unique hsum_rhs

end UniformAdjoint

end Symbol

end TauCeti
