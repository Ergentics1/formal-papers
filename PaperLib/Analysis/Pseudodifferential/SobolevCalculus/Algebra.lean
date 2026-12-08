module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Pseudodifferential.Adjoint.Basic
public import TauCeti.Analysis.Pseudodifferential.CalderonVaillancourt
public import TauCeti.Analysis.Pseudodifferential.Composition.Basic
public import TauCeti.Analysis.Pseudodifferential.L2
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
public import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication

import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Pseudodifferential.CompactOperator
import TauCeti.Analysis.Sobolev.BesselPotential.Duality
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Sobolev Operator Algebra, `L²`-Adjoint Duality, and Smoothing Compactness

This module develops the operator-level Sobolev algebra of compactly spatially supported
pseudodifferential symbols on the `L²` Bessel-potential scale `H^{s}(CoordinateSpace n, V)`:
spatial Schwartz multiplication symbols, order-inclusion and source-inclusion compatibility of
`Symbol.quantizeSobolev`, operator-level `#` composition functoriality, characterizations of the
`H^{0}` Calderón–Vaillancourt extension `Symbol.quantizeUniformOrderZero`, Hilbert-space
`L²`-adjoint duality on `H^{0}`, compactness of smoothing quantizations, and the obstruction ruling
out simultaneous global ellipticity and global compact spatial support in positive dimension.

## Main declarations

* `TauCeti.Symbol.ofSpatialSchwartz`, `TauCeti.Symbol.ofSpatialSchwartz_def`,
  `TauCeti.Symbol.coefficient_ofSpatialSchwartz`,
  `TauCeti.Symbol.hasCompactSpatialSupport_ofSpatialSchwartz`
* `TauCeti.Symbol.quantizeSobolev_inclusion_algebra`,
  `TauCeti.Symbol.inclusion_comp_quantizeSobolev`,
  `TauCeti.Symbol.quantizeSobolev_ofSpatial_eq_smulLeftCLM`,
  `TauCeti.Symbol.quantizeSobolev_ofSpatialSchwartz_eq_smulLeftCLM`,
  `TauCeti.Symbol.quantizeSobolev_sharp_algebra`
* `TauCeti.Symbol.quantizeUniformOrderZero_def`,
  `TauCeti.Symbol.eq_quantizeUniformOrderZero_of_forall`,
  `TauCeti.Symbol.quantizeUniformOrderZero_eq_quantizeSobolev`
* `TauCeti.Symbol.inner_quantizeSobolev_zero_eq`, `TauCeti.Symbol.adjoint_quantizeSobolev_zero`,
  `TauCeti.Symbol.adjoint_quantizeSobolev_zero_of_hasCompactSpatialSupport`
* `TauCeti.Symbol.isCompactOperator_inclusion_comp_quantizeSobolev_of_isSmoothing`
* `TauCeti.Symbol.not_isElliptic_and_hasCompactSpatialSupport`
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform TemperedDistribution Finset Filter Topology Set
open scoped ENNReal SchwartzMap BesselPotentialSpace ContDiff

namespace TauCeti

namespace Symbol

private theorem inclusion_comp_quantizeSobolev_eq_of_coefficient_eq {n : ℕ} {m₁ m₂ : ℝ}
    {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    {a : Symbol n V W m₁} {b : Symbol n V W m₂} (hcoeff : a.coefficient = b.coefficient)
    (ha : a.HasCompactSpatialSupport) (hb : b.HasCompactSpatialSupport)
    {s t : ℝ} (h₁ : t ≤ s - m₁) (h₂ : t ≤ s - m₂) :
    BesselPotentialSpace.inclusion h₁ ∘L a.quantizeSobolev ha s =
      BesselPotentialSpace.inclusion h₂ ∘L b.quantizeSobolev hb s := by
  refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦
    BesselPotentialSpace.ext ?_
  ext φ
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    BesselPotentialSpace.toDistr_inclusion, BesselPotentialSpace.toDistr_inclusion,
    toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply,
    toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply, hcoeff]

section SpatialSchwartz

variable {n : ℕ} (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The order-`0` symbol `(x, ξ) ↦ χ(x) • id_V` of left multiplication by a scalar Schwartz
function `χ` on `CoordinateSpace n`. -/
def ofSpatialSchwartz (χ : 𝓢(CoordinateSpace n, ℂ)) : Symbol n V V 0 :=
  ofSpatial (fun x ↦ χ x • ContinuousLinearMap.id ℂ V) ((χ.smooth ⊤).smul contDiff_const)

/-- Definitional unfolding of `Symbol.ofSpatialSchwartz` via `Symbol.ofSpatial`. -/
theorem ofSpatialSchwartz_def (χ : 𝓢(CoordinateSpace n, ℂ)) :
    ofSpatialSchwartz V χ =
      ofSpatial (fun x ↦ χ x • ContinuousLinearMap.id ℂ V)
        ((χ.smooth ⊤).smul contDiff_const) :=
  (rfl)

/-- Pointwise evaluation of the spatial Schwartz multiplication symbol `ofSpatialSchwartz V χ`. -/
@[simp, grind =]
theorem coefficient_ofSpatialSchwartz (χ : 𝓢(CoordinateSpace n, ℂ))
    (p : CoordinateSpace n × CoordinateSpace n) :
    (ofSpatialSchwartz V χ).coefficient p = χ p.1 • ContinuousLinearMap.id ℂ V := by
  rw [ofSpatialSchwartz_def, coefficient_ofSpatial]

/-- When `χ` has compact support, its spatial multiplication symbol `ofSpatialSchwartz V χ` has
compact spatial support. -/
theorem hasCompactSpatialSupport_ofSpatialSchwartz {χ : 𝓢(CoordinateSpace n, ℂ)}
    (hχ : HasCompactSupport (χ : CoordinateSpace n → ℂ)) :
    (ofSpatialSchwartz V χ).HasCompactSpatialSupport := by
  rw [ofSpatialSchwartz_def, hasCompactSpatialSupport_ofSpatial_iff]
  exact hχ.smul_right

end SpatialSchwartz

section Algebra

variable {n : ℕ} {m m' : ℝ} {V W U : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]

/-- **Order-inclusion compatibility of Sobolev quantization.** Raising the order of a compactly
spatially supported symbol `a` from `m` to `m' ≥ m` composes its Sobolev quantization
`H^s → H^{s - m}` on the left with the canonical Sobolev inclusion `H^{s - m} ↪ H^{s - m'}`. -/
theorem quantizeSobolev_inclusion_algebra (h : m ≤ m') {a : Symbol n V W m}
    (ha : a.HasCompactSpatialSupport) (s : ℝ) :
    (Symbol.inclusion h a).quantizeSobolev (ha.inclusion h) s =
      BesselPotentialSpace.inclusion (by linarith : s - m' ≤ s - m) ∘L
        a.quantizeSobolev ha s := by
  refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦
    BesselPotentialSpace.ext ?_
  ext φ
  rw [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
    toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply,
    toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply, coefficient_inclusion]

/-- **Naturality of Sobolev quantization across source Sobolev inclusions.** For `s₀ ≤ s₁` and
any compactly spatially supported symbol `a` of order `m`, the Sobolev quantizations at orders
`s₁` and `s₀` intertwine the source and target Bessel-potential inclusions. -/
theorem inclusion_comp_quantizeSobolev {a : Symbol n V W m}
    (ha : a.HasCompactSpatialSupport) {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) :
    BesselPotentialSpace.inclusion (by linarith : s₀ - m ≤ s₁ - m) ∘L
        a.quantizeSobolev ha s₁ =
      a.quantizeSobolev ha s₀ ∘L BesselPotentialSpace.inclusion hs := by
  refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦
    BesselPotentialSpace.ext ?_
  ext φ
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    BesselPotentialSpace.toDistr_inclusion,
    BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
    toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply,
    toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply]

/-- **Sobolev quantization of a compactly supported spatial multiplier.** For a scalar Schwartz
function `χ` whose spatial symbol `M_χ(x, ξ) = χ(x) • id_V` has compact spatial support, the
Sobolev quantization of `M_χ` at order `s` agrees with `BesselPotentialSpace.smulLeftCLM s χ`. -/
theorem quantizeSobolev_ofSpatial_eq_smulLeftCLM (χ : 𝓢(CoordinateSpace n, ℂ))
    {hf : ContDiff ℝ ∞ fun x : CoordinateSpace n ↦ χ x • ContinuousLinearMap.id ℂ V}
    (hMχ :
      (ofSpatial (fun x ↦ χ x • ContinuousLinearMap.id ℂ V) hf).HasCompactSpatialSupport)
    (s : ℝ) :
    BesselPotentialSpace.inclusion ((sub_zero s).symm.le : s ≤ s - 0) ∘L
        (ofSpatial (fun x ↦ χ x • ContinuousLinearMap.id ℂ V) hf).quantizeSobolev hMχ s =
      BesselPotentialSpace.smulLeftCLM s χ := by
  refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦
    BesselPotentialSpace.ext ?_
  ext φ
  rw [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
    toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply,
    BesselPotentialSpace.toDistr_smulLeftCLM, TemperedDistribution.smulLeftCLM_apply_apply,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM, SchwartzMap.coe_apply]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  have hc : (ofSpatial (fun x ↦ χ x • ContinuousLinearMap.id ℂ V) hf).coefficient =
      fun p ↦ (fun y ↦ χ y • ContinuousLinearMap.id ℂ V) p.1 :=
    funext (coefficient_ofSpatial _ _)
  rw [hc, quantizeSchwartzValue_comp_fst (fun y ↦ χ y • ContinuousLinearMap.id ℂ V) u x,
    smul_apply, ContinuousLinearMap.id_apply,
    SchwartzMap.smulLeftCLM_apply_apply χ.hasTemperateGrowth, smul_eq_mul, mul_comm (χ x),
    mul_smul]

/-- Specialization of `quantizeSobolev_ofSpatial_eq_smulLeftCLM` to `Symbol.ofSpatialSchwartz`. -/
theorem quantizeSobolev_ofSpatialSchwartz_eq_smulLeftCLM {χ : 𝓢(CoordinateSpace n, ℂ)}
    (hχ : HasCompactSupport (χ : CoordinateSpace n → ℂ)) (s : ℝ) :
    BesselPotentialSpace.inclusion ((sub_zero s).symm.le : s ≤ s - 0) ∘L
        (ofSpatialSchwartz V χ).quantizeSobolev (hasCompactSpatialSupport_ofSpatialSchwartz V hχ)
          s =
      BesselPotentialSpace.smulLeftCLM s χ :=
  quantizeSobolev_ofSpatial_eq_smulLeftCLM χ _ s

/-- **Functoriality of Sobolev quantization under `#` composition.** For compactly spatially
supported symbols `a` of order `m'` and `b` of order `m` between complex Hilbert spaces, the
operator product `Op_{s - m}(a) ∘ Op_s(b)` on `H^s` equals `Op_s(a # b)`, up to the canonical
identification `s - (m' + m) = s - m - m'`. -/
theorem quantizeSobolev_sharp_algebra {a : Symbol n W U m'} {b : Symbol n V W m}
    (ha : a.HasCompactSpatialSupport) (hb : b.HasCompactSpatialSupport) (s : ℝ) :
    a.quantizeSobolev ha (s - m) ∘L b.quantizeSobolev hb s =
      BesselPotentialSpace.inclusion (le_of_eq (by ring) : s - m - m' ≤ s - (m' + m)) ∘L
        (a.sharp b hb).quantizeSobolev (ha.sharp hb) s := by
  refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦ ?_
  set w : 𝓢(CoordinateSpace n, W) :=
    (hb.hasCompactSupport_quantizeSchwartzValue u).toSchwartzMap
      (b.contDiff_quantizeSchwartzValue u)
  have hw_coe : ⇑w = quantizeSchwartzValue b.coefficient u :=
    funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  have hbu : b.quantizeSobolev hb s (SchwartzMap.toBesselPotentialSpaceCLM s 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM (s - m) 2 w := by
    refine BesselPotentialSpace.ext ?_
    ext φ
    rw [toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply,
      SchwartzMap.toDistr_toBesselPotentialSpaceCLM, SchwartzMap.coe_apply, hw_coe]
  refine BesselPotentialSpace.ext ?_
  ext φ
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hbu,
    BesselPotentialSpace.toDistr_inclusion,
    toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply,
    toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [quantizeSchwartzValue_sharp_eq_quantizeSchwartzValue hb u x]

/-- Characterization of `Symbol.quantizeUniformOrderZero` by conjugating the `L²`
Calderón–Vaillancourt operator with `BesselPotentialSpace.toLpₗᵢ`. -/
theorem quantizeUniformOrderZero_def (a : Symbol n V W 0) (ha : a.IsUniform) :
    a.quantizeUniformOrderZero ha =
      ((BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) W 0 2).symm.toContinuousLinearEquiv :
          Lp W 2 (volume : Measure (CoordinateSpace n)) →L[ℂ] H^{0}(CoordinateSpace n, W)) ∘L
        (a.exists_quantizeUniformOrderZeroLp ha).choose ∘L
        ((BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) V 0 2).toContinuousLinearEquiv :
          H^{0}(CoordinateSpace n, V) →L[ℂ] Lp V 2 (volume : Measure (CoordinateSpace n))) := by
  refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦
    BesselPotentialSpace.ext ?_
  ext φ
  rw [toDistr_quantizeUniformOrderZero_toBesselPotentialSpaceCLM_apply ha
      ha.exists_eLpNorm_quantizeSchwartzValue_le,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, BesselPotentialSpace.toLpₗᵢ_apply,
    SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero,
    BesselPotentialSpace.toDistr_toLpₗᵢ_zero_symm_apply, Lp.toTemperedDistribution_apply]
  exact (integral_congr_ae
    (((a.exists_quantizeUniformOrderZeroLp ha).choose_spec u).mono
      fun x hx ↦ by simp only [hx])).symm

/-- **Uniqueness of the `H^{0}` Calderón–Vaillancourt extension.** Any bounded operator
`H^{0} →L[ℂ] H^{0}` whose underlying tempered distribution on Schwartz inputs represents
`Op(a) u` equals `a.quantizeUniformOrderZero ha`. -/
theorem eq_quantizeUniformOrderZero_of_forall (a : Symbol n V W 0) (ha : a.IsUniform)
    {T : H^{0}(CoordinateSpace n, V) →L[ℂ] H^{0}(CoordinateSpace n, W)}
    (hT : ∀ (u : 𝓢(CoordinateSpace n, V)) (φ : 𝓢(CoordinateSpace n, ℂ)),
      (T (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u)).toDistr φ =
        ∫ x, φ x • quantizeSchwartzValue a.coefficient u x) :
    T = a.quantizeUniformOrderZero ha := by
  refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦
    BesselPotentialSpace.ext ?_
  ext φ
  rw [hT, toDistr_quantizeUniformOrderZero_toBesselPotentialSpaceCLM_apply ha
    ha.exists_eLpNorm_quantizeSchwartzValue_le]

/-- When `a` has compact spatial support, its uniform order-`0` quantization on `H^{0}` coincides
with `quantizeSobolev` at `s = 0`. -/
theorem quantizeUniformOrderZero_eq_quantizeSobolev (a : Symbol n V W 0)
    (ha : a.HasCompactSpatialSupport) :
    a.quantizeUniformOrderZero ha.isUniform =
      BesselPotentialSpace.inclusion ((sub_zero (0 : ℝ)).symm.le : (0 : ℝ) ≤ 0 - 0) ∘L
        a.quantizeSobolev ha 0 := by
  symm
  refine eq_quantizeUniformOrderZero_of_forall a ha.isUniform fun u φ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
    toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply]

private theorem coeFn_toLp_quantizeUniformOrderZero_toBesselPotentialSpaceCLM
    (a : Symbol n V W 0) (ha : a.IsUniform) (u : 𝓢(CoordinateSpace n, V)) :
    (a.quantizeUniformOrderZero ha (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u)).toLp =ᵐ[volume]
      quantizeSchwartzValue a.coefficient u := by
  rw [quantizeUniformOrderZero_toBesselPotentialSpaceCLM ha
      ha.exists_eLpNorm_quantizeSchwartzValue_le,
    SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
  filter_upwards [(quantizeUniformCLM a ha u).coeFn_toLp 2 volume] with x hx
  rw [hx, coe_quantizeUniformCLM]

/-- **`L²`-adjoint inner-product identity on `H^{0}`.** For an order-`0` symbol `a` with compact
spatial support between complex Hilbert spaces, the `H^{0}` inner product pairs `Op_0(a) u` against
`v` as `u` against the Calderón–Vaillancourt extension of the formal adjoint symbol `a*`. -/
theorem inner_quantizeSobolev_zero_eq (a : Symbol n V W 0) (ha : a.HasCompactSpatialSupport)
    (u : H^{0}(CoordinateSpace n, V)) (v : H^{0}(CoordinateSpace n, W)) :
    inner ℂ
        ((BesselPotentialSpace.inclusion ((sub_zero (0 : ℝ)).symm.le : (0 : ℝ) ≤ 0 - 0) ∘L
          a.quantizeSobolev ha 0) u) v =
      inner ℂ u ((a.adjoint ha).quantizeUniformOrderZero (isUniform_adjoint a ha) v) := by
  set A := BesselPotentialSpace.inclusion ((sub_zero (0 : ℝ)).symm.le : (0 : ℝ) ≤ 0 - 0) ∘L
    a.quantizeSobolev ha 0
  set B := (a.adjoint ha).quantizeUniformOrderZero (isUniform_adjoint a ha)
  have h_schwartz : ∀ (u₀ : 𝓢(CoordinateSpace n, V)) (v₀ : 𝓢(CoordinateSpace n, W)),
      inner ℂ (A (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u₀))
        (SchwartzMap.toBesselPotentialSpaceCLM 0 2 v₀) =
      inner ℂ (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u₀)
        (B (SchwartzMap.toBesselPotentialSpaceCLM 0 2 v₀)) := by
    intro u₀ v₀
    have hA : A = a.quantizeUniformOrderZero ha.isUniform :=
      (quantizeUniformOrderZero_eq_quantizeSobolev a ha).symm
    rw [← BesselPotentialSpace.inner_toLp_toLp, ← BesselPotentialSpace.inner_toLp_toLp,
      L2.inner_def, L2.inner_def, hA,
      SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero,
      SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
    have hl : ∫ x, inner ℂ
        ((a.quantizeUniformOrderZero ha.isUniform
          (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u₀)).toLp x) ((v₀.toLp 2 volume) x) =
        ∫ x, inner ℂ (quantizeSchwartzValue a.coefficient u₀ x) (v₀ x) := by
      refine integral_congr_ae ?_
      filter_upwards [
        coeFn_toLp_quantizeUniformOrderZero_toBesselPotentialSpaceCLM a ha.isUniform u₀,
        v₀.coeFn_toLp 2 volume] with x hx₁ hx₂
      rw [hx₁, hx₂]
    have hr : ∫ x, inner ℂ ((u₀.toLp 2 volume) x)
        ((B (SchwartzMap.toBesselPotentialSpaceCLM 0 2 v₀)).toLp x) =
        ∫ x, inner ℂ (u₀ x) (quantizeSchwartzValue (a.adjoint ha).coefficient v₀ x) := by
      refine integral_congr_ae ?_
      filter_upwards [u₀.coeFn_toLp 2 volume,
        coeFn_toLp_quantizeUniformOrderZero_toBesselPotentialSpaceCLM (a.adjoint ha)
          (isUniform_adjoint a ha) v₀] with x hx₁ hx₂
      rw [hx₁, hx₂]
    exact hl.trans ((integral_inner_quantizeSchwartzValue_adjoint a ha u₀ v₀).trans hr.symm)
  have h_u : ∀ u₀ : 𝓢(CoordinateSpace n, V),
      inner ℂ (A (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u₀)) v =
        inner ℂ (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u₀) (B v) := by
    intro u₀
    refine congrFun ((SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := CoordinateSpace n)
      (F := W) (p := 2) 0 ENNReal.ofNat_ne_top).equalizer
      (continuous_const.inner continuous_id)
      (continuous_const.inner B.continuous)
      (funext (h_schwartz u₀))) v
  exact congrFun ((SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := CoordinateSpace n)
    (F := V) (p := 2) 0 ENNReal.ofNat_ne_top).equalizer
    (A.continuous.inner continuous_const)
    (continuous_id.inner continuous_const)
    (funext h_u)) u

/-- **`L²`-adjoint duality on `H^{0}`.** The Hilbert-space adjoint of `Op_0(a)` on `H^{0}` is the
Calderón–Vaillancourt quantization of the formal adjoint symbol `a*`. -/
theorem adjoint_quantizeSobolev_zero (a : Symbol n V W 0) (ha : a.HasCompactSpatialSupport) :
    ContinuousLinearMap.adjoint
        (BesselPotentialSpace.inclusion ((sub_zero (0 : ℝ)).symm.le : (0 : ℝ) ≤ 0 - 0) ∘L
          a.quantizeSobolev ha 0) =
      (a.adjoint ha).quantizeUniformOrderZero (isUniform_adjoint a ha) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro v u
  apply (starRingEnd ℂ).injective
  rw [inner_conj_symm, inner_conj_symm]
  exact (inner_quantizeSobolev_zero_eq a ha u v).symm

/-- When the formal adjoint symbol `a*` also has compact spatial support, `(Op_0(a))† = Op_0(a*)`
directly via `quantizeSobolev`. -/
theorem adjoint_quantizeSobolev_zero_of_hasCompactSpatialSupport
    (a : Symbol n V W 0) (ha : a.HasCompactSpatialSupport)
    (ha_adj : (a.adjoint ha).HasCompactSpatialSupport) :
    ContinuousLinearMap.adjoint
        (BesselPotentialSpace.inclusion ((sub_zero (0 : ℝ)).symm.le : (0 : ℝ) ≤ 0 - 0) ∘L
          a.quantizeSobolev ha 0) =
      BesselPotentialSpace.inclusion ((sub_zero (0 : ℝ)).symm.le : (0 : ℝ) ≤ 0 - 0) ∘L
        (a.adjoint ha).quantizeSobolev ha_adj 0 := by
  rw [adjoint_quantizeSobolev_zero, quantizeUniformOrderZero_eq_quantizeSobolev]

end Algebra

section SmoothingCompact

variable {n : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] [FiniteDimensional ℂ W]

/-- **Compactness of smoothing quantizations on Hilbert Bessel-potential spaces.** For a smoothing
symbol `r` of order `m` with compact spatial support and finite-dimensional target Hilbert space
`W`, `I_{s - m, t} ∘ Op_s(r) : H^s → H^t` is a compact operator for all `t ≤ s - m`. -/
theorem isCompactOperator_inclusion_comp_quantizeSobolev_of_isSmoothing
    {m : ℝ} {r : Symbol n V W m} (hr_smooth : r.IsSmoothing)
    (hr_supp : r.HasCompactSpatialSupport) {s t : ℝ} (h : t ≤ s - m) :
    IsCompactOperator (BesselPotentialSpace.inclusion h ∘L r.quantizeSobolev hr_supp s) := by
  obtain ⟨r₁, hr₁⟩ := isSmoothing_iff.1 hr_smooth (s - t - 1)
  have hr₁_supp : r₁.HasCompactSpatialSupport := hr_supp.of_coefficient_eq hr₁
  rw [inclusion_comp_quantizeSobolev_eq_of_coefficient_eq hr₁.symm hr_supp hr₁_supp h
    (by linarith)]
  exact isCompactOperator_inclusion_comp_quantizeSobolev hr₁_supp (by linarith)

end SmoothingCompact

section ErrataCounterexample

/-- In positive spatial dimension `n > 0` with `[Nontrivial V]`, no classical symbol can satisfy
both global ellipticity (`a.IsElliptic`) and global compact spatial support
(`a.toSymbol.HasCompactSpatialSupport`): outside the compact support, `a` vanishes identically,
forcing its principal symbol to vanish and hence fail invertibility. -/
theorem not_isElliptic_and_hasCompactSpatialSupport {n : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [Nontrivial V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] {m : ℝ} (hn : 0 < n)
    (a : ClassicalSymbol n V W m) :
    ¬ (a.IsElliptic ∧ a.toSymbol.HasCompactSpatialSupport) := by
  rintro ⟨ha_ell, ha_supp⟩
  obtain ⟨K, hK, hKa⟩ := hasCompactSpatialSupport_iff.mp ha_supp
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  let x₀ : CoordinateSpace n := EuclideanSpace.single ⟨0, hn⟩ (max R 0 + 1)
  have hx₀ : x₀ ∉ K := by
    intro hx
    have h1 : ‖x₀‖ ≤ R := by simpa using hR hx
    have h2 : ‖x₀‖ = max R 0 + 1 := by
      rw [PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
    linarith [le_max_left R 0]
  let e₀ : CoordinateSpace n := EuclideanSpace.single ⟨0, hn⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    rw [h, norm_zero] at he₀_norm
    norm_num at he₀_norm
  have hp0 : a.principal.coefficient (x₀, e₀) = 0 := by
    rw [← norm_le_zero_iff]
    set rem : Symbol n V W (m - (1 : ℕ)) := a.remainder default 1
    obtain ⟨C, hC0, hC⟩ := rem.exists_bound {x₀} isCompact_singleton [] []
    set D := C * 2 ^ (|m - (1 : ℕ)| / 2)
    have key : ∀ᶠ t in atTop, ‖a.principal.coefficient (x₀, e₀)‖ ≤ D * t ^ (-1 : ℝ) := by
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
      have ht0 : 0 < t := by linarith
      have ht_norm : ‖t • e₀‖ = t := by
        rw [norm_smul, Real.norm_of_nonneg ht0.le, he₀_norm, mul_one]
      have hrem : rem.coefficient (x₀, t • e₀) = -a.principal.coefficient (x₀, t • e₀) := by
        simp [rem, ClassicalSymbol.coefficient_remainder, hKa x₀ hx₀ (t • e₀),
          FrequencyCutoff.apply_eq_one_of_two_le_norm default
            (by linarith [ht_norm] : 2 ≤ ‖t • e₀‖)]
      have h := hC x₀ rfl (t • e₀)
      rw [mixedDeriv_nil_nil, hrem, norm_neg, HomogeneousSymbol.norm_homogeneous _ x₀ e₀ ht0] at h
      have hw := one_add_norm_sq_rpow_le_norm_rpow (by linarith [ht_norm] : 1 ≤ ‖t • e₀‖)
        (m - (1 : ℕ))
      simp only [List.length_nil, Nat.cast_zero, sub_zero, ht_norm] at h hw
      refine le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos ht0 m)
      calc t ^ m * ‖a.principal.coefficient (x₀, e₀)‖
          ≤ C * (2 ^ (|m - (1 : ℕ)| / 2) * t ^ (m - (1 : ℕ))) :=
            h.trans (mul_le_mul_of_nonneg_left hw hC0)
        _ = t ^ m * (D * t ^ (-1 : ℝ)) := by
            have ht_split : t ^ (m - (1 : ℕ)) = t ^ m * t ^ (-1 : ℝ) := by
              rw [← Real.rpow_add ht0]
              congr 1
              push_cast
              ring
            rw [ht_split]
            dsimp only [D]
            ring
    have hlim : Tendsto (fun t : ℝ ↦ D * t ^ (-1 : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop zero_lt_one).const_mul D
    exact ge_of_tendsto hlim key
  have hinv := ClassicalSymbol.isElliptic_iff.1 ha_ell x₀ e₀ he₀_ne
  rw [hp0] at hinv
  exact not_subsingleton V (ContinuousLinearMap.isInvertible_zero_iff.1 hinv).1

end ErrataCounterexample

end Symbol

end TauCeti
