module

public import PaperLib.Analysis.FrequencyEnvelope.BesselMultiplier
public import PaperLib.Analysis.HarmonicAnalysis.CalderonZygmund
public import TauCeti.Analysis.Fourier.RieszTransform.Basic
public import TauCeti.Analysis.Sobolev.BesselPotential.Algebra

import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Convolution

/-!
# Hilbert Transform, Hardy Projections, and Algebra Structure on `H^{s}`

This module develops the Hilbert transform, the Hardy frequency projections `P_±`, the supercritical
Sobolev algebra product `mulCLM`, Hardy spectrum closure, and the quadratic null identity
`g · ℋ g = (-i) (P_+ g)^2 + i (P_- g)^2` on `H^{s}`.

## Main declarations

* `BesselPotentialSpace.hilbertTransformCLM`, `BesselPotentialSpace.hardyPosCLM`,
  `BesselPotentialSpace.hardyNegCLM`: Hilbert transform and Hardy projections `P_±` on `H^{s}(ℝ)`.
* `BesselPotentialSpace.mulCLM`, `BesselPotentialSpace.derivCLM_mulCLM`: supercritical Sobolev
  algebra multiplication on `H^{s}(E)` (`finrank ℝ E < 2 * s`) and Leibniz rule.
* `BesselPotentialSpace.hardyNegCLM_mulCLM_hardyPosCLM`,
  `BesselPotentialSpace.hardyPosCLM_mulCLM_hardyNegCLM`,
  `BesselPotentialSpace.mulCLM_hilbertTransformCLM_eq`,
  `BesselPotentialSpace.hardyPosCLM_mulCLM_hilbertTransformCLM`: Hardy spectrum closure and
  quadratic null identity.
-/

public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution Filter Topology ContinuousLinearMap
open scoped ENNReal SchwartzMap BesselPotentialSpace ComplexInnerProductSpace ZeroAtInfty
  LineDeriv RealInnerProductSpace Convolution

namespace BesselPotentialSpace

private theorem nonneg_of_finrank_lt_two_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s) : 0 ≤ s := by
  have : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
  linarith

private theorem ae_comp_neg {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f g : E → α}
    (h : f =ᵐ[volume] g) : (fun x : E ↦ f (-x)) =ᵐ[volume] (fun x : E ↦ g (-x)) :=
  (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae_eq_comp h

/-! ### 3. Hilbert Transform, Hardy Projections `P_±`, Algebra Product, and Null Identity -/

section HilbertAndHardy

/-- The **Hilbert transform** `ℋ` on `H^{s}(ℝ)`, with Fourier symbol `-i sgn(ξ)`. -/
def hilbertTransformCLM (s : ℝ) : H^{s}(ℝ) →L[ℂ] H^{s}(ℝ) :=
  fourierMultiplierCLM s (TauCeti.rieszSymbolLp (1 : ℝ))

/-- Defining formula for `BesselPotentialSpace.hilbertTransformCLM`. -/
theorem hilbertTransformCLM_def (s : ℝ) :
    hilbertTransformCLM s = fourierMultiplierCLM s (TauCeti.rieszSymbolLp (1 : ℝ)) := by rfl

@[simp, grind =] theorem toLp_hilbertTransformCLM (s : ℝ) (u : H^{s}(ℝ)) :
    (hilbertTransformCLM s u).toLp = MeasureTheory.hilbertTransform u.toLp := by
  rw [hilbertTransformCLM_def, toLp_fourierMultiplierCLM, MeasureTheory.hilbertTransform_def,
    TauCeti.rieszTransform_def]

@[simp] theorem norm_hilbertTransformCLM_apply (s : ℝ) (u : H^{s}(ℝ)) :
    ‖hilbertTransformCLM s u‖ = ‖u‖ := by
  rw [← norm_toLp_eq, toLp_hilbertTransformCLM, MeasureTheory.norm_hilbertTransform_apply,
    norm_toLp_eq]

@[simp] theorem hilbertTransformCLM_comp_hilbertTransformCLM (s : ℝ) :
    hilbertTransformCLM s ∘L hilbertTransformCLM s = -ContinuousLinearMap.id ℂ H^{s}(ℝ) := by
  ext1 u; refine injective_toLp ℝ ℂ s 2 ?_
  have h := congrArg (fun T ↦ T u.toLp) MeasureTheory.hilbertTransform_comp_hilbertTransform
  simpa using h

theorem adjoint_hilbertTransformCLM (s : ℝ) :
    ContinuousLinearMap.adjoint (hilbertTransformCLM s) = -hilbertTransformCLM s := by
  rw [hilbertTransformCLM_def, adjoint_fourierMultiplierCLM, TauCeti.star_rieszSymbolLp,
    show -TauCeti.rieszSymbolLp (1 : ℝ) = (-1 : ℂ) • TauCeti.rieszSymbolLp (1 : ℝ) by simp,
    fourierMultiplierCLM_smul, neg_one_smul]

theorem inclusion_hilbertTransformCLM {r s : ℝ} (h : r ≤ s) (u : H^{s}(ℝ)) :
    inclusion h (hilbertTransformCLM s u) = hilbertTransformCLM r (inclusion h u) :=
  inclusion_fourierMultiplierCLM h _ u

theorem derivCLM_hilbertTransformCLM (s : ℝ) (u : H^{s}(ℝ)) :
    derivCLM s (hilbertTransformCLM s u) = hilbertTransformCLM (s - 1) (derivCLM s u) :=
  derivCLM_fourierMultiplierCLM s _ u

/-- The Hilbert transform preserves `IsRealValued`. -/
theorem IsRealValued.hilbertTransformCLM {s : ℝ} {u : H^{s}(ℝ)} (hu : u.IsRealValued) :
    (hilbertTransformCLM s u).IsRealValued := by
  rw [hilbertTransformCLM_def]; refine hu.fourierMultiplierCLM ?_
  filter_upwards [TauCeti.coeFn_rieszSymbolLp (1 : ℝ),
    ae_comp_neg (TauCeti.coeFn_rieszSymbolLp (1 : ℝ))] with ξ h₁ h₂
  rw [h₁, h₂, TauCeti.star_rieszSymbol, TauCeti.rieszSymbol_apply, TauCeti.rieszSymbol_apply]
  simp [norm_neg, neg_div]

/-- The **positive Hardy frequency projection** `P_+ = (1/2)(I + i ℋ)` on `H^{s}(ℝ)`. -/
def hardyPosCLM (s : ℝ) : H^{s}(ℝ) →L[ℂ] H^{s}(ℝ) :=
  (2⁻¹ : ℂ) • (ContinuousLinearMap.id ℂ H^{s}(ℝ) + Complex.I • hilbertTransformCLM s)

/-- The **negative Hardy frequency projection** `P_- = (1/2)(I - i ℋ)` on `H^{s}(ℝ)`. -/
def hardyNegCLM (s : ℝ) : H^{s}(ℝ) →L[ℂ] H^{s}(ℝ) :=
  (2⁻¹ : ℂ) • (ContinuousLinearMap.id ℂ H^{s}(ℝ) - Complex.I • hilbertTransformCLM s)

/-- Defining formula for `BesselPotentialSpace.hardyPosCLM`. -/
theorem hardyPosCLM_def (s : ℝ) :
    hardyPosCLM s =
      (2⁻¹ : ℂ) • (ContinuousLinearMap.id ℂ H^{s}(ℝ) + Complex.I • hilbertTransformCLM s) := by rfl

/-- Defining formula for `BesselPotentialSpace.hardyNegCLM`. -/
theorem hardyNegCLM_def (s : ℝ) :
    hardyNegCLM s =
      (2⁻¹ : ℂ) • (ContinuousLinearMap.id ℂ H^{s}(ℝ) - Complex.I • hilbertTransformCLM s) := by rfl

private theorem ae_ne_zero_real : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ 0 := by rw [ae_iff]; simp

/-- Fourier characterization of `P_+`: `𝓕 (P_+ u).toLp ξ = 1_{ξ > 0} 𝓕 u.toLp ξ` a.e. -/
theorem fourier_toLp_hardyPosCLM (s : ℝ) (u : H^{s}(ℝ)) :
    (𝓕 (hardyPosCLM s u).toLp : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ if 0 < ξ then (𝓕 u.toLp : Lp ℂ 2 (volume : Measure ℝ)) ξ else 0 := by
  have hP : (hardyPosCLM s u).toLp =
      (2⁻¹ : ℂ) • (u.toLp + Complex.I • (hilbertTransformCLM s u).toLp) := by
    rw [hardyPosCLM_def]; simp
  rw [hP, FourierTransform.fourier_smul, FourierTransform.fourier_add,
    FourierTransform.fourier_smul, hilbertTransformCLM_def, fourier_toLp_fourierMultiplierCLM]
  set fH : Lp ℂ 2 (volume : Measure ℝ) := (TauCeti.rieszSymbolLp (1 : ℝ) • 𝓕 u.toLp : Lp ℂ 2 volume)
  filter_upwards [ae_ne_zero_real, Lp.coeFn_smul (2⁻¹ : ℂ) (𝓕 u.toLp + Complex.I • fH),
    Lp.coeFn_add (𝓕 u.toLp) (Complex.I • fH), Lp.coeFn_smul Complex.I fH,
    Lp.coeFn_lpSMul (r := 2) (TauCeti.rieszSymbolLp (1 : ℝ)) (𝓕 u.toLp),
    TauCeti.coeFn_rieszSymbolLp (1 : ℝ)] with ξ hξ h₁ h₂ h₃ h₄ h₅
  rw [h₁, Pi.smul_apply, h₂, Pi.add_apply, h₃, Pi.smul_apply, h₄, Pi.smul_apply', h₅,
    TauCeti.rieszSymbol_apply]
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial, one_mul, Real.norm_eq_abs]
  rcases lt_or_gt_of_ne hξ with hneg | hpos
  · rw [ite_eq_right (not_lt.2 hneg.le), abs_of_neg hneg, div_neg, div_self hneg.ne,
      Complex.ofReal_neg, Complex.ofReal_one]
    linear_combination ((2⁻¹ : ℂ) * (𝓕 u.toLp : Lp ℂ 2 volume) ξ) * Complex.I_sq
  · rw [ite_eq_left hpos, abs_of_pos hpos, div_self hpos.ne', Complex.ofReal_one]
    linear_combination -((2⁻¹ : ℂ) * (𝓕 u.toLp : Lp ℂ 2 volume) ξ) * Complex.I_sq

/-- Fourier characterization of `P_-`: `𝓕 (P_- u).toLp ξ = 1_{ξ < 0} 𝓕 u.toLp ξ` a.e. -/
theorem fourier_toLp_hardyNegCLM (s : ℝ) (u : H^{s}(ℝ)) :
    (𝓕 (hardyNegCLM s u).toLp : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ if ξ < 0 then (𝓕 u.toLp : Lp ℂ 2 (volume : Measure ℝ)) ξ else 0 := by
  have hP : (hardyNegCLM s u).toLp =
      (2⁻¹ : ℂ) • (u.toLp + (-(Complex.I • (hilbertTransformCLM s u).toLp))) := by
    rw [hardyNegCLM_def, sub_eq_add_neg]; simp
  rw [hP, FourierTransform.fourier_smul, FourierTransform.fourier_add, FourierTransform.fourier_neg,
    FourierTransform.fourier_smul, hilbertTransformCLM_def, fourier_toLp_fourierMultiplierCLM]
  set fH : Lp ℂ 2 (volume : Measure ℝ) := (TauCeti.rieszSymbolLp (1 : ℝ) • 𝓕 u.toLp : Lp ℂ 2 volume)
  filter_upwards [ae_ne_zero_real, Lp.coeFn_smul (2⁻¹ : ℂ) (𝓕 u.toLp + -(Complex.I • fH)),
    Lp.coeFn_add (𝓕 u.toLp) (-(Complex.I • fH)), Lp.coeFn_neg (Complex.I • fH),
    Lp.coeFn_smul Complex.I fH, Lp.coeFn_lpSMul (r := 2) (TauCeti.rieszSymbolLp (1 : ℝ)) (𝓕 u.toLp),
    TauCeti.coeFn_rieszSymbolLp (1 : ℝ)] with ξ hξ h₁ h₂ hn h₃ h₄ h₅
  rw [h₁, Pi.smul_apply, h₂, Pi.add_apply, hn, Pi.neg_apply, h₃, Pi.smul_apply, h₄, Pi.smul_apply',
    h₅, TauCeti.rieszSymbol_apply]
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial, one_mul, Real.norm_eq_abs]
  rcases lt_or_gt_of_ne hξ with hneg | hpos
  · rw [ite_eq_left hneg, abs_of_neg hneg, div_neg, div_self hneg.ne,
      Complex.ofReal_neg, Complex.ofReal_one]
    linear_combination -((2⁻¹ : ℂ) * (𝓕 u.toLp : Lp ℂ 2 volume) ξ) * Complex.I_sq
  · rw [ite_eq_right (not_lt.2 hpos.le), abs_of_pos hpos, div_self hpos.ne', Complex.ofReal_one]
    linear_combination ((2⁻¹ : ℂ) * (𝓕 u.toLp : Lp ℂ 2 volume) ξ) * Complex.I_sq

@[simp] theorem hardyPosCLM_add_hardyNegCLM (s : ℝ) :
    hardyPosCLM s + hardyNegCLM s = ContinuousLinearMap.id ℂ H^{s}(ℝ) := by
  ext1 u; rw [hardyPosCLM_def, hardyNegCLM_def]; simp; module

theorem hardyPosCLM_sub_hardyNegCLM (s : ℝ) :
    hardyPosCLM s - hardyNegCLM s = Complex.I • hilbertTransformCLM s := by
  ext1 u; rw [hardyPosCLM_def, hardyNegCLM_def]; simp; module

@[simp] theorem hardyPosCLM_comp_hardyPosCLM (s : ℝ) :
    hardyPosCLM s ∘L hardyPosCLM s = hardyPosCLM s := by
  ext1 u; refine injective_toLp ℝ ℂ s 2 ((Lp.fourierTransformₗᵢ ℝ ℂ).injective (Lp.ext ?_))
  filter_upwards [fourier_toLp_hardyPosCLM s (hardyPosCLM s u),
    fourier_toLp_hardyPosCLM s u] with ξ h₁ h₂
  change (𝓕 (hardyPosCLM s (hardyPosCLM s u)).toLp : Lp ℂ 2 volume) ξ =
    (𝓕 (hardyPosCLM s u).toLp : Lp ℂ 2 volume) ξ
  rw [h₁, h₂]; split_ifs <;> rfl

@[simp] theorem hardyNegCLM_comp_hardyNegCLM (s : ℝ) :
    hardyNegCLM s ∘L hardyNegCLM s = hardyNegCLM s := by
  ext1 u; refine injective_toLp ℝ ℂ s 2 ((Lp.fourierTransformₗᵢ ℝ ℂ).injective (Lp.ext ?_))
  filter_upwards [fourier_toLp_hardyNegCLM s (hardyNegCLM s u),
    fourier_toLp_hardyNegCLM s u] with ξ h₁ h₂
  change (𝓕 (hardyNegCLM s (hardyNegCLM s u)).toLp : Lp ℂ 2 volume) ξ =
    (𝓕 (hardyNegCLM s u).toLp : Lp ℂ 2 volume) ξ
  rw [h₁, h₂]; split_ifs <;> rfl

@[simp] theorem hardyPosCLM_comp_hardyNegCLM (s : ℝ) : hardyPosCLM s ∘L hardyNegCLM s = 0 := by
  ext1 u; refine injective_toLp ℝ ℂ s 2 ((Lp.fourierTransformₗᵢ ℝ ℂ).injective (Lp.ext ?_))
  filter_upwards [fourier_toLp_hardyPosCLM s (hardyNegCLM s u), fourier_toLp_hardyNegCLM s u,
    Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with ξ h₁ h₂ h₃
  change (𝓕 (hardyPosCLM s (hardyNegCLM s u)).toLp : Lp ℂ 2 volume) ξ =
    (𝓕 (0 : H^{s}(ℝ)).toLp : Lp ℂ 2 volume) ξ
  rw [toLp_zero, FourierTransform.fourier_zero, h₁, h₂, h₃]
  split_ifs with hp hn <;> [linarith; rfl; rfl]

@[simp] theorem hardyNegCLM_comp_hardyPosCLM (s : ℝ) : hardyNegCLM s ∘L hardyPosCLM s = 0 := by
  ext1 u; refine injective_toLp ℝ ℂ s 2 ((Lp.fourierTransformₗᵢ ℝ ℂ).injective (Lp.ext ?_))
  filter_upwards [fourier_toLp_hardyNegCLM s (hardyPosCLM s u), fourier_toLp_hardyPosCLM s u,
    Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with ξ h₁ h₂ h₃
  change (𝓕 (hardyNegCLM s (hardyPosCLM s u)).toLp : Lp ℂ 2 volume) ξ =
    (𝓕 (0 : H^{s}(ℝ)).toLp : Lp ℂ 2 volume) ξ
  rw [toLp_zero, FourierTransform.fourier_zero, h₁, h₂, h₃]
  split_ifs with hn hp <;> [linarith; rfl; rfl]

@[simp] theorem hilbertTransformCLM_comp_hardyPosCLM (s : ℝ) :
    hilbertTransformCLM s ∘L hardyPosCLM s = (-Complex.I) • hardyPosCLM s := by
  ext1 u
  have hH2 := congrArg (fun T ↦ T u) (hilbertTransformCLM_comp_hilbertTransformCLM s)
  simp only [comp_apply, neg_apply, id_apply] at hH2 ⊢
  rw [hardyPosCLM_def]; simp only [smul_apply, add_apply, id_apply, map_smul, map_add, hH2]
  rw [smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, smul_neg,
    show (-Complex.I) * (2⁻¹ : ℂ) * Complex.I = 2⁻¹ by
      linear_combination -(2⁻¹ : ℂ) * Complex.I_sq,
    show (-Complex.I) * (2⁻¹ : ℂ) = -(2⁻¹ * Complex.I) by ring, neg_smul, add_comm]

@[simp] theorem hilbertTransformCLM_comp_hardyNegCLM (s : ℝ) :
    hilbertTransformCLM s ∘L hardyNegCLM s = Complex.I • hardyNegCLM s := by
  ext1 u
  have hH2 := congrArg (fun T ↦ T u) (hilbertTransformCLM_comp_hilbertTransformCLM s)
  simp only [comp_apply, neg_apply, id_apply] at hH2 ⊢
  rw [hardyNegCLM_def]; simp only [smul_apply, sub_apply, id_apply, map_smul, map_sub, hH2]
  rw [smul_sub, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, smul_neg,
    show Complex.I * (2⁻¹ : ℂ) * Complex.I = -(2⁻¹ : ℂ) by
      linear_combination (2⁻¹ : ℂ) * Complex.I_sq,
    show Complex.I * (2⁻¹ : ℂ) = 2⁻¹ * Complex.I by ring, neg_smul, sub_neg_eq_add, sub_neg_eq_add,
    add_comm]

theorem norm_hardyPosCLM_apply_le (s : ℝ) (u : H^{s}(ℝ)) : ‖hardyPosCLM s u‖ ≤ ‖u‖ := by
  rw [← norm_fourier_toLp_eq, ← norm_fourier_toLp_eq u, Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
  filter_upwards [fourier_toLp_hardyPosCLM s u] with ξ hξ; rw [hξ]; split_ifs <;> simp

theorem norm_hardyNegCLM_apply_le (s : ℝ) (u : H^{s}(ℝ)) : ‖hardyNegCLM s u‖ ≤ ‖u‖ := by
  rw [← norm_fourier_toLp_eq, ← norm_fourier_toLp_eq u, Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
  filter_upwards [fourier_toLp_hardyNegCLM s u] with ξ hξ; rw [hξ]; split_ifs <;> simp

theorem adjoint_hardyPosCLM (s : ℝ) :
    ContinuousLinearMap.adjoint (hardyPosCLM s) = hardyPosCLM s := by
  rw [hardyPosCLM_def, map_smulₛₗ, map_add, map_smulₛₗ, ContinuousLinearMap.adjoint_id,
    adjoint_hilbertTransformCLM]
  simp [smul_neg, Complex.conj_I, map_inv₀, map_ofNat]

theorem adjoint_hardyNegCLM (s : ℝ) :
    ContinuousLinearMap.adjoint (hardyNegCLM s) = hardyNegCLM s := by
  rw [hardyNegCLM_def, map_smulₛₗ, map_sub, map_smulₛₗ, ContinuousLinearMap.adjoint_id,
    adjoint_hilbertTransformCLM]
  simp [smul_neg, Complex.conj_I, map_inv₀, map_ofNat]

theorem inclusion_hardyPosCLM {r s : ℝ} (h : r ≤ s) (u : H^{s}(ℝ)) :
    inclusion h (hardyPosCLM s u) = hardyPosCLM r (inclusion h u) := by
  rw [hardyPosCLM_def, hardyPosCLM_def]; simp [inclusion_hilbertTransformCLM]

theorem inclusion_hardyNegCLM {r s : ℝ} (h : r ≤ s) (u : H^{s}(ℝ)) :
    inclusion h (hardyNegCLM s u) = hardyNegCLM r (inclusion h u) := by
  rw [hardyNegCLM_def, hardyNegCLM_def]; simp [inclusion_hilbertTransformCLM]

theorem derivCLM_hardyPosCLM (s : ℝ) (u : H^{s}(ℝ)) :
    derivCLM s (hardyPosCLM s u) = hardyPosCLM (s - 1) (derivCLM s u) := by
  rw [hardyPosCLM_def, hardyPosCLM_def]; simp [derivCLM_hilbertTransformCLM]

theorem derivCLM_hardyNegCLM (s : ℝ) (u : H^{s}(ℝ)) :
    derivCLM s (hardyNegCLM s u) = hardyNegCLM (s - 1) (derivCLM s u) := by
  rw [hardyNegCLM_def, hardyNegCLM_def]; simp [derivCLM_hilbertTransformCLM]

theorem hardyPosCLM_comp_fourierMultiplierCLM (s : ℝ) (m : Lp ℂ ∞ (volume : Measure ℝ)) :
    hardyPosCLM s ∘L fourierMultiplierCLM s m = fourierMultiplierCLM s m ∘L hardyPosCLM s := by
  ext1 u; rw [hardyPosCLM_def]; simp only [comp_apply, smul_apply, add_apply, id_apply, map_smul,
    map_add, hilbertTransformCLM_def]
  have h := congrArg (fun T ↦ T u)
    (fourierMultiplierCLM_comm (F := ℂ) s (TauCeti.rieszSymbolLp 1) m)
  simp only [comp_apply] at h; rw [h]

theorem hardyPosCLM_comp_phasePropagator (s : ℝ) (ω : C(ℝ, ℝ)) (t : ℝ) :
    hardyPosCLM s ∘L phasePropagator s ω t = phasePropagator s ω t ∘L hardyPosCLM s := by
  rw [phasePropagator_def]
  exact hardyPosCLM_comp_fourierMultiplierCLM s _

/-- For real-valued `u ∈ H^{s}(ℝ)` (`1 < 2 * s`), `P_- u = star (P_+ u)` pointwise in `C₀(ℝ, ℂ)`. -/
theorem toZeroAtInftyCLM_hardyNegCLM_eq_star_hardyPosCLM {s : ℝ}
    (hs : (Module.finrank ℝ ℝ : ℝ) < 2 * s) {u : H^{s}(ℝ)} (hu : u.IsRealValued) (x : ℝ) :
    toZeroAtInftyCLM hs (hardyNegCLM s u) x = star (toZeroAtInftyCLM hs (hardyPosCLM s u) x) := by
  have hu_im := (isRealValued_iff_im_toZeroAtInftyCLM_eq_zero hs u).1 hu x
  have hH_im := (isRealValued_iff_im_toZeroAtInftyCLM_eq_zero hs _).1 hu.hilbertTransformCLM x
  rw [hardyNegCLM_def, hardyPosCLM_def]
  simp only [map_smul, map_sub, map_add, smul_apply, sub_apply, add_apply, id_apply,
    Complex.star_def]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hu_im, hH_im]

/-- For real-valued `u ∈ H^{s}(ℝ)` (`1 < 2 * s`), `2 * Re (P_+ u x) = Re (u x)`. -/
theorem two_mul_re_toZeroAtInftyCLM_hardyPosCLM {s : ℝ}
    (hs : (Module.finrank ℝ ℝ : ℝ) < 2 * s) {u : H^{s}(ℝ)} (hu : u.IsRealValued) (x : ℝ) :
    2 * (toZeroAtInftyCLM hs (hardyPosCLM s u) x).re = (toZeroAtInftyCLM hs u x).re := by
  have hsum := congrArg (fun T ↦ (toZeroAtInftyCLM hs (T u) x).re) (hardyPosCLM_add_hardyNegCLM s)
  simp only [add_apply, id_apply, map_add, Complex.add_re,
    toZeroAtInftyCLM_hardyNegCLM_eq_star_hardyPosCLM hs hu x, Complex.star_def,
    Complex.conj_re] at hsum
  linarith

section AlgebraAndNull

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

@[simp, grind =] theorem toZeroAtInftyCLM_mulCLM {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (u v : H^{s}(E)) (x : E) :
    toZeroAtInftyCLM hs (mulCLM hs u v) x =
      toZeroAtInftyCLM hs u x * toZeroAtInftyCLM hs v x := by
  set hs0 := nonneg_of_finrank_lt_two_mul hs
  have hEq : toZeroAtInftyCLM hs (mulCLM hs u v) =
      toZeroAtInftyCLM hs u * toZeroAtInftyCLM hs v := by
    rw [toZeroAtInftyCLM_eq_iff hs]
    filter_upwards [coeFn_toLp_inclusion_mulCLM hs hs0 u v,
      inclusion_toLp_ae_eq_toZeroAtInftyCLM hs hs0 u,
      inclusion_toLp_ae_eq_toZeroAtInftyCLM hs hs0 v] with y h₁ h₂ h₃
    rw [h₁, h₂, h₃]; rfl
  exact congrArg (fun f ↦ f x) hEq

theorem inclusion_mulCLM {r s : ℝ} (hr : (Module.finrank ℝ E : ℝ) < 2 * r) (hrs : r ≤ s)
    (u v : H^{s}(E)) :
    inclusion hrs (mulCLM (lt_of_lt_of_le hr (by linarith)) u v) =
      mulCLM hr (inclusion hrs u) (inclusion hrs v) :=
  toZeroAtInftyCLM_injective hr <| ZeroAtInftyContinuousMap.ext fun x ↦ by
    simp [toZeroAtInftyCLM_mulCLM, toZeroAtInftyCLM_inclusion]

theorem IsRealValued.mulCLM {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s) {u v : H^{s}(E)}
    (hu : u.IsRealValued) (hv : v.IsRealValued) : (mulCLM hs u v).IsRealValued := by
  rw [isRealValued_iff_im_toZeroAtInftyCLM_eq_zero hs] at hu hv ⊢
  intro x; rw [toZeroAtInftyCLM_mulCLM, Complex.mul_im, hu x, hv x]; ring

/-- **Leibniz rule for `derivCLM` and `mulCLM`** on `H^{s}(ℝ)` (`s > 3/2`). -/
theorem derivCLM_mulCLM {s : ℝ} (hs : (Module.finrank ℝ ℝ : ℝ) < 2 * s)
    (hs1 : (Module.finrank ℝ ℝ : ℝ) < 2 * (s - 1)) (u v : H^{s}(ℝ)) :
    derivCLM s (mulCLM hs u v) =
      mulCLM hs1 (derivCLM s u) (inclusion (by linarith) v) +
        mulCLM hs1 (inclusion (by linarith) u) (derivCLM s v) := by
  refine toZeroAtInftyCLM_injective hs1 (ZeroAtInftyContinuousMap.ext fun x ↦ ?_)
  have hprod := (hasDerivAt_toZeroAtInftyCLM hs hs1 u x).mul
    (hasDerivAt_toZeroAtInftyCLM hs hs1 v x)
  have hfun : (toZeroAtInftyCLM hs u : ℝ → ℂ) * (toZeroAtInftyCLM hs v : ℝ → ℂ) =
      toZeroAtInftyCLM hs (mulCLM hs u v) := funext fun y ↦ (toZeroAtInftyCLM_mulCLM hs u v y).symm
  rw [hfun] at hprod
  have hEq := (hasDerivAt_toZeroAtInftyCLM hs hs1 (mulCLM hs u v) x).unique hprod
  simpa [map_add, add_apply, toZeroAtInftyCLM_mulCLM, toZeroAtInftyCLM_inclusion] using hEq

/-- For `u ∈ H^{s}(E)` with `finrank ℝ E < 2 * s`, the distributional Fourier transform `𝓕 u` is
represented by an `L¹` function `v` satisfying `𝓕 u.toLp(ξ) = ⟨ξ⟩^s v(ξ)` a.e. -/
theorem exists_fourier_toL1 {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (u : H^{s}(E)) :
    ∃ v : Lp ℂ 1 (volume : Measure E), 𝓕 u.toDistr = v ∧
      (𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
        fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * v ξ := by
  obtain ⟨v, hv⟩ := u.memSobolev_toDistr.fourier_memL1 hs
  refine ⟨v, hv, ?_⟩
  have hwc : Continuous fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) :=
    (by fun_prop : Continuous fun ξ : E ↦ 1 + ‖ξ‖ ^ 2).rpow_const fun _ ↦
      Or.inl (by positivity : (0 : ℝ) < 1 + _).ne'
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq (𝓕 u.toLp) ?_ fun φ ↦ ?_
  · refine locallyIntegrable_iff.2 fun K hK ↦ ?_
    exact (L1.integrable_coeFn v).integrableOn.continuousOn_smul
      (Complex.continuous_ofReal.comp hwc).continuousOn hK
  · rw [← Lp.fourier_toTemperedDistribution_eq u.toLp, ← u.bessel_toDistr_eq_toLp,
      fourier_besselPotential_eq_smulLeftCLM_fourier_apply, hv,
      Lp.smulLeftCLM_toTemperedDistribution_apply (by fun_prop)]
    simp only [smul_eq_mul]

/-- The distributional Fourier transform of `mulCLM hs u v` is the `L¹` convolution `f ⋆ g` of
the `L¹` Fourier representatives of `u` and `v`. -/
theorem fourier_mulCLM_eq_convolution {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    {u v : H^{s}(E)} {f g : Lp ℂ 1 (volume : Measure E)}
    (hf : 𝓕 u.toDistr = f) (hg : 𝓕 v.toDistr = g) :
    𝓕 (mulCLM hs u v).toDistr =
      ((((L1.integrable_coeFn f).integrable_convolution (ContinuousLinearMap.mul ℂ ℂ)
        (L1.integrable_coeFn g)).toL1 _ : Lp ℂ 1 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
  have hi₁ := L1.integrable_coeFn f; have hi₂ := L1.integrable_coeFn g
  have hW := hi₁.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hi₂
  have hs0 := nonneg_of_finrank_lt_two_mul hs
  have hP : (mulCLM hs u v).toDistr =
      𝓕⁻ ((hW.toL1 _ : Lp ℂ 1 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    rw [← toDistr_toLp_inclusion hs0 (mulCLM hs u v)]
    ext φ
    rw [Lp.fourierInv_toTemperedDistribution_apply _ hW hW.coeFn_toL1,
      Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    have hf' : 𝓕 ((inclusion hs0 u).toLp : 𝓢'(E, ℂ)) = f := by rwa [toDistr_toLp_inclusion]
    have hg' : 𝓕 ((inclusion hs0 v).toLp : 𝓢'(E, ℂ)) = g := by rwa [toDistr_toLp_inclusion]
    filter_upwards [inclusion_toLp_ae_eq_toZeroAtInftyCLM hs hs0 (mulCLM hs u v),
      inclusion_toLp_ae_eq_toZeroAtInftyCLM hs hs0 u,
      inclusion_toLp_ae_eq_toZeroAtInftyCLM hs hs0 v,
      Lp.ae_eq_fourierInv_of_fourier_eq hf', Lp.ae_eq_fourierInv_of_fourier_eq hg'] with x h₀ h₁ h₂
        h₃ h₄
    rw [h₀, toZeroAtInftyCLM_mulCLM, ← h₁, ← h₂, h₃, h₄, Real.fourierInv_mul_convolution_eq hi₁ hi₂]
  rw [hP, FourierTransform.fourier_fourierInv_eq]

private theorem fourier_toL1_hardy_vanish {s : ℝ} (hs : (Module.finrank ℝ ℝ : ℝ) < 2 * s)
    (u : H^{s}(ℝ)) {f : Lp ℂ 1 (volume : Measure ℝ)} (hf : 𝓕 u.toDistr = f) :
    ((hardyPosCLM s u = u → ∀ᵐ ξ : ℝ ∂volume, ξ ≤ 0 → f ξ = 0) ∧
     (hardyNegCLM s u = u → ∀ᵐ ξ : ℝ ∂volume, 0 ≤ ξ → f ξ = 0)) := by
  obtain ⟨f', hf', hrel⟩ := exists_fourier_toL1 hs u
  have hff' : f = f' := LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
    (μ := (volume : Measure ℝ)) (p := 1)) (by simpa using hf.symm.trans hf')
  subst hff'
  refine ⟨fun hP ↦ ?_, fun hP ↦ ?_⟩
  · filter_upwards [fourier_toLp_hardyPosCLM s u, hrel] with ξ h₁ h₂ hle
    rw [hP, h₂, ite_eq_right (not_lt.2 hle)] at h₁
    have hpos : (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < (1 + ‖ξ‖ ^ 2) ^ (s / 2)).ne'
    exact (mul_eq_zero.1 h₁).resolve_left hpos
  · filter_upwards [fourier_toLp_hardyNegCLM s u, hrel] with ξ h₁ h₂ hge
    rw [hP, h₂, ite_eq_right (not_lt.2 hge)] at h₁
    have hpos : (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < (1 + ‖ξ‖ ^ 2) ^ (s / 2)).ne'
    exact (mul_eq_zero.1 h₁).resolve_left hpos

/-- **Hardy positive-spectrum closure**: `P_- (P_+ u · P_+ v) = 0` in `H^{s}(ℝ)` (`s > 1/2`). -/
theorem hardyNegCLM_mulCLM_hardyPosCLM {s : ℝ} (hs : (Module.finrank ℝ ℝ : ℝ) < 2 * s)
    (u v : H^{s}(ℝ)) :
    hardyNegCLM s (mulCLM hs (hardyPosCLM s u) (hardyPosCLM s v)) = 0 := by
  set u' := hardyPosCLM s u; set v' := hardyPosCLM s v
  have hu' : hardyPosCLM s u' = u' := congrArg (fun T ↦ T u) (hardyPosCLM_comp_hardyPosCLM s)
  have hv' : hardyPosCLM s v' = v' := congrArg (fun T ↦ T v) (hardyPosCLM_comp_hardyPosCLM s)
  obtain ⟨f, hf, _⟩ := exists_fourier_toL1 hs u'; obtain ⟨g, hg, _⟩ := exists_fourier_toL1 hs v'
  have hf0 := (fourier_toL1_hardy_vanish hs u' hf).1 hu'
  have hg0 := (fourier_toL1_hardy_vanish hs v' hg).1 hv'
  obtain ⟨w, hw, hwrel⟩ := exists_fourier_toL1 hs (mulCLM hs u' v')
  have hconv := fourier_mulCLM_eq_convolution hs hf hg
  have hw_eq : w = ((L1.integrable_coeFn f).integrable_convolution (ContinuousLinearMap.mul ℂ ℂ)
      (L1.integrable_coeFn g)).toL1 _ :=
    LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
      (μ := (volume : Measure ℝ)) (p := 1)) (by simpa using hw.symm.trans hconv)
  refine injective_toLp ℝ ℂ s 2 ((Lp.fourierTransformₗᵢ ℝ ℂ).injective (Lp.ext ?_))
  filter_upwards [fourier_toLp_hardyNegCLM s (mulCLM hs u' v'), hwrel,
    Lp.coeFn_zero ℂ 2 (volume : Measure ℝ),
    hw_eq ▸ ((L1.integrable_coeFn f).integrable_convolution (ContinuousLinearMap.mul ℂ ℂ)
      (L1.integrable_coeFn g)).coeFn_toL1] with ξ h₁ h₂ h₃ h₄
  change (𝓕 (hardyNegCLM s (mulCLM hs u' v')).toLp : Lp ℂ 2 volume) ξ =
    (𝓕 (0 : H^{s}(ℝ)).toLp : Lp ℂ 2 volume) ξ
  rw [toLp_zero, FourierTransform.fourier_zero, h₁, h₃]
  split_ifs with hξ
  · rw [h₂, h₄, convolution_def]
    suffices h0 : ∫ t : ℝ, f t * g (ξ - t) = 0 by simp [h0]
    refine integral_eq_zero_of_ae ?_
    have hg_shift : ∀ᵐ t : ℝ ∂volume, ξ - t ≤ 0 → g (ξ - t) = 0 :=
      (Measure.measurePreserving_sub_left (volume : Measure ℝ) ξ).quasiMeasurePreserving.ae hg0
    filter_upwards [hf0, hg_shift] with t hft hgt
    by_cases ht : t ≤ 0
    · simp [hft ht]
    · simp [hgt (by linarith)]
  · rfl

/-- **Hardy negative-spectrum closure**: `P_+ (P_- u · P_- v) = 0` in `H^{s}(ℝ)` (`s > 1/2`). -/
theorem hardyPosCLM_mulCLM_hardyNegCLM {s : ℝ} (hs : (Module.finrank ℝ ℝ : ℝ) < 2 * s)
    (u v : H^{s}(ℝ)) :
    hardyPosCLM s (mulCLM hs (hardyNegCLM s u) (hardyNegCLM s v)) = 0 := by
  set u' := hardyNegCLM s u; set v' := hardyNegCLM s v
  have hu' : hardyNegCLM s u' = u' := congrArg (fun T ↦ T u) (hardyNegCLM_comp_hardyNegCLM s)
  have hv' : hardyNegCLM s v' = v' := congrArg (fun T ↦ T v) (hardyNegCLM_comp_hardyNegCLM s)
  obtain ⟨f, hf, _⟩ := exists_fourier_toL1 hs u'; obtain ⟨g, hg, _⟩ := exists_fourier_toL1 hs v'
  have hf0 := (fourier_toL1_hardy_vanish hs u' hf).2 hu'
  have hg0 := (fourier_toL1_hardy_vanish hs v' hg).2 hv'
  obtain ⟨w, hw, hwrel⟩ := exists_fourier_toL1 hs (mulCLM hs u' v')
  have hconv := fourier_mulCLM_eq_convolution hs hf hg
  have hw_eq : w = ((L1.integrable_coeFn f).integrable_convolution (ContinuousLinearMap.mul ℂ ℂ)
      (L1.integrable_coeFn g)).toL1 _ :=
    LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
      (μ := (volume : Measure ℝ)) (p := 1)) (by simpa using hw.symm.trans hconv)
  refine injective_toLp ℝ ℂ s 2 ((Lp.fourierTransformₗᵢ ℝ ℂ).injective (Lp.ext ?_))
  filter_upwards [fourier_toLp_hardyPosCLM s (mulCLM hs u' v'), hwrel,
    Lp.coeFn_zero ℂ 2 (volume : Measure ℝ),
    hw_eq ▸ ((L1.integrable_coeFn f).integrable_convolution (ContinuousLinearMap.mul ℂ ℂ)
      (L1.integrable_coeFn g)).coeFn_toL1] with ξ h₁ h₂ h₃ h₄
  change (𝓕 (hardyPosCLM s (mulCLM hs u' v')).toLp : Lp ℂ 2 volume) ξ =
    (𝓕 (0 : H^{s}(ℝ)).toLp : Lp ℂ 2 volume) ξ
  rw [toLp_zero, FourierTransform.fourier_zero, h₁, h₃]
  split_ifs with hξ
  · rw [h₂, h₄, convolution_def]
    suffices h0 : ∫ t : ℝ, f t * g (ξ - t) = 0 by simp [h0]
    refine integral_eq_zero_of_ae ?_
    have hg_shift : ∀ᵐ t : ℝ ∂volume, 0 ≤ ξ - t → g (ξ - t) = 0 :=
      (Measure.measurePreserving_sub_left (volume : Measure ℝ) ξ).quasiMeasurePreserving.ae hg0
    filter_upwards [hf0, hg_shift] with t hft hgt
    by_cases ht : 0 ≤ t
    · simp [hft ht]
    · simp [hgt (by linarith)]
  · rfl

/-- **Quadratic Hilbert–Hardy null identity** (`prop:null`): for `g ∈ H^{r}(ℝ)` (`r > 1/2`),
`g · ℋ g = (-i) (P_+ g)² + i (P_- g)²`. -/
theorem mulCLM_hilbertTransformCLM_eq {r : ℝ} (hr : (Module.finrank ℝ ℝ : ℝ) < 2 * r)
    (g : H^{r}(ℝ)) :
    mulCLM hr g (hilbertTransformCLM r g) =
      (-Complex.I) • mulCLM hr (hardyPosCLM r g) (hardyPosCLM r g) +
        Complex.I • mulCLM hr (hardyNegCLM r g) (hardyNegCLM r g) := by
  set p := hardyPosCLM r g; set m := hardyNegCLM r g
  have hg : g = p + m := (congrArg (fun T ↦ T g) (hardyPosCLM_add_hardyNegCLM r)).symm
  have hHg : hilbertTransformCLM r g = (-Complex.I) • p + Complex.I • m := by
    conv_lhs => rw [hg]
    rw [map_add]
    have h1 := congrArg (fun T ↦ T g) (hilbertTransformCLM_comp_hardyPosCLM r)
    have h2 := congrArg (fun T ↦ T g) (hilbertTransformCLM_comp_hardyNegCLM r)
    simp only [comp_apply, smul_apply] at h1 h2; rw [h1, h2]
  rw [hHg]; conv_lhs => rw [hg]
  simp only [map_add, add_apply, map_smul, mulCLM_comm hr m p]
  module

/-- **Projected quadratic null identity**: `P_+ (g · ℋ g) = (-i) (P_+ g)²` in `H^{r}(ℝ)`. -/
theorem hardyPosCLM_mulCLM_hilbertTransformCLM {r : ℝ} (hr : (Module.finrank ℝ ℝ : ℝ) < 2 * r)
    (g : H^{r}(ℝ)) :
    hardyPosCLM r (mulCLM hr g (hilbertTransformCLM r g)) =
      (-Complex.I) • mulCLM hr (hardyPosCLM r g) (hardyPosCLM r g) := by
  rw [mulCLM_hilbertTransformCLM_eq hr g, map_add, map_smul, map_smul,
    hardyPosCLM_mulCLM_hardyNegCLM hr g g, smul_zero, add_zero]
  congr 1
  have hsum := congrArg (fun T ↦ T (mulCLM hr (hardyPosCLM r g) (hardyPosCLM r g)))
    (hardyPosCLM_add_hardyNegCLM r)
  simp only [add_apply, id_apply, hardyNegCLM_mulCLM_hardyPosCLM hr g g, add_zero] at hsum
  exact hsum

end AlgebraAndNull
end HilbertAndHardy

end BesselPotentialSpace
