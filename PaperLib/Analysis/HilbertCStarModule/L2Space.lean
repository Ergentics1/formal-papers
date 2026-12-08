/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CStarAlgebra.CuntzPimsner.ModuleCompletion
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Analysis.CStarAlgebra.PureState
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Unitization
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# `L²` Hilbert `C*`-Modules over Measure Spaces

This module develops Bochner-integral order properties in `C*`-algebras and Hilbert `C*`-modules,
constructs the pre-Hilbert `L²`-module `WithCStarModuleLp A E μ` and its Banach completion
`L2CStarModule A E μ` (`l²(Ω, E)`), identifies `L2CStarModule ℂ E μ` isometrically with `Lp E 2 μ`,
provides continuous linear extension from dense submodules (`extendOfDenseSubmodule`), and
constructs the bundled adjointable analysis operator `analysisAdjointable` for measurable Bessel
families of adjointable operators together with its continuous adjoint synthesis extension from the
dense Bochner-integrable adjoint domain.

## Main declarations

* `CStarAlgebra.integral_star`, `CStarAlgebra.integral_nonneg_of_ae`,
  `CStarAlgebra.integral_nonneg`, `CStarAlgebra.integral_mono_ae`, `CStarAlgebra.integral_mono`,
  `CStarAlgebra.integral_eq_zero_iff_of_nonneg_ae`, `CStarAlgebra.integral_eq_zero_iff_of_nonneg`.
* `CStarModule.opSMulCLM`, `CStarModule.integral_op_smul`, `CStarModule.integral_inner_left`,
  `CStarModule.integral_inner_right`, `CStarModule.aestronglyMeasurable_inner`,
  `CStarModule.integrable_inner_of_memLp`, `CStarModule.norm_integral_inner_le`,
  `CStarModule.norm_integral_inner_self_le`.
* `CStarModule.WithCStarModuleLp`, `CStarModule.L2CStarModule`, `CStarModule.ofLpCLM`,
  `CStarModule.L2CStarModule.complexEquiv`.
* `CStarModule.extendOfDenseSubmodule`, `CStarModule.integrableAdjointSubmodule`,
  `CStarModule.dense_integrableAdjointSubmodule`, `CStarModule.analysisAdjointable`.
* `CStarModule.nontrivial_l2CStarModule_witness`,
  `CStarModule.ofLpCLM_norm_strict_lt_witness`,
  `CStarModule.analysisAdjointable_bool_witness`.
-/

@[expose] public section

open scoped ComplexOrder CStarAlgebra InnerProductSpace ENNReal NNReal
open Filter MeasureTheory Topology

/-! ### Bochner Integral Positivity and Order in `C*`-Algebras -/

namespace CStarAlgebra

private noncomputable def toUnitizationLI (A : Type*) [NonUnitalCStarAlgebra A] :
    A →ₗᵢ[ℂ] A⁺¹ where
  toLinearMap :=
    { toFun a := (a : A⁺¹)
      map_add' x y := (Unitization.inrNonUnitalStarAlgHom ℂ A).map_add x y
      map_smul' c x := (Unitization.inrNonUnitalStarAlgHom ℂ A).map_smul c x }
  norm_map' := Unitization.norm_inr

private noncomputable def starLinearIsometryReal (A : Type*) [NonUnitalCStarAlgebra A] :
    A →ₗᵢ[ℝ] A where
  toFun := star
  map_add' := star_add
  map_smul' r a := by simp
  norm_map' := norm_star

section BochnerOrder

variable {A Ω : Type*} [NonUnitalCStarAlgebra A] [MeasurableSpace Ω] {μ : Measure Ω}

/-- Bochner integration commutes with `star` in any `C*`-algebra. -/
theorem integral_star (f : Ω → A) : ∫ ω, star (f ω) ∂μ = star (∫ ω, f ω ∂μ) :=
  (starLinearIsometryReal A).integral_comp_comm f

variable [PartialOrder A] [StarOrderedRing A]

/-- If `f : Ω → A` is almost everywhere nonnegative in the `C*`-spectral order, then its Bochner
integral is nonnegative. -/
theorem integral_nonneg_of_ae {f : Ω → A} (hf : ∀ᵐ ω ∂μ, 0 ≤ f ω) : 0 ≤ ∫ ω, f ω ∂μ := by
  by_cases hfi : Integrable f μ
  · rw [← Unitization.inr_nonneg_iff,
      show ((∫ ω, f ω ∂μ : A) : A⁺¹) = toUnitizationLI A (∫ ω, f ω ∂μ) from rfl,
      ← (toUnitizationLI A).integral_comp_comm f,
      TauCeti.nonneg_iff_forall_stateSpace_nonneg]
    intro φ hφ
    let L : A⁺¹ →L[ℂ] ℂ := WeakDual.toStrongDual φ
    have hfin : Integrable (fun ω ↦ (f ω : A⁺¹)) μ :=
      (toUnitizationLI A).toContinuousLinearMap.integrable_comp hfi
    have hL : Integrable (fun ω ↦ L (f ω : A⁺¹)) μ := L.integrable_comp hfin
    change 0 ≤ L (∫ ω, (f ω : A⁺¹) ∂μ)
    rw [← L.integral_comp_comm hfin]
    have hre : 0 ≤ (∫ ω, L (f ω : A⁺¹) ∂μ).re := by
      change 0 ≤ RCLike.re (∫ ω, L (f ω : A⁺¹) ∂μ)
      rw [← integral_re hL]
      refine MeasureTheory.integral_nonneg_of_ae ?_
      filter_upwards [hf] with ω hω
      exact (Complex.nonneg_iff.mp (TauCeti.map_nonneg_of_mem_stateSpace hφ
        (Unitization.inr_nonneg_iff.mpr hω))).1
    have him : (∫ ω, L (f ω : A⁺¹) ∂μ).im = 0 := by
      change RCLike.im (∫ ω, L (f ω : A⁺¹) ∂μ) = 0
      rw [← integral_im hL]
      rw [integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_, integral_zero]
      filter_upwards [hf] with ω hω
      exact (Complex.nonneg_iff.mp (TauCeti.map_nonneg_of_mem_stateSpace hφ
        (Unitization.inr_nonneg_iff.mpr hω))).2.symm
    exact Complex.nonneg_iff.mpr ⟨hre, him.symm⟩
  · rw [integral_undef hfi]

/-- If `f : Ω → A` is everywhere nonnegative, then `0 ≤ ∫ ω, f ω ∂μ`. -/
theorem integral_nonneg {f : Ω → A} (hf : ∀ ω, 0 ≤ f ω) : 0 ≤ ∫ ω, f ω ∂μ :=
  integral_nonneg_of_ae (Eventually.of_forall hf)

/-- Monotonicity of the Bochner integral in the `C*`-spectral order under almost-everywhere
inequality. -/
theorem integral_mono_ae {f g : Ω → A} (hf : Integrable f μ) (hg : Integrable g μ)
    (hle : ∀ᵐ ω ∂μ, f ω ≤ g ω) : ∫ ω, f ω ∂μ ≤ ∫ ω, g ω ∂μ := by
  rw [← sub_nonneg, ← integral_sub hg hf]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hle] with ω hω
  exact sub_nonneg.mpr hω

/-- Monotonicity of the Bochner integral in the `C*`-spectral order. -/
theorem integral_mono {f g : Ω → A} (hf : Integrable f μ) (hg : Integrable g μ)
    (hle : ∀ ω, f ω ≤ g ω) : ∫ ω, f ω ∂μ ≤ ∫ ω, g ω ∂μ :=
  integral_mono_ae hf hg (Eventually.of_forall hle)

/-- An integrable almost-everywhere nonnegative `A`-valued function has zero Bochner integral if
and only if it vanishes almost everywhere. -/
theorem integral_eq_zero_iff_of_nonneg_ae {f : Ω → A} (hf : ∀ᵐ ω ∂μ, 0 ≤ f ω)
    (hfi : Integrable f μ) : ∫ ω, f ω ∂μ = 0 ↔ f =ᵐ[μ] 0 := by
  refine ⟨fun hint ↦ ?_, fun h0 ↦ integral_eq_zero_of_ae h0⟩
  obtain ⟨g, hg_sm, hfg⟩ := hfi.aestronglyMeasurable
  have hg_int : Integrable g μ := hfi.congr hfg
  have hg_nn : ∀ᵐ ω ∂μ, 0 ≤ g ω := by
    filter_upwards [hf, hfg] with ω hω hfgω
    exact hfgω ▸ hω
  have hg_int0 : ∫ ω, g ω ∂μ = 0 := (integral_congr_ae hfg.symm).trans hint
  let S : Set Ω := {ω | 0 ≤ g ω}
  have hsep : TopologicalSpace.IsSeparable (g '' S) :=
    hg_sm.isSeparable_range.mono (Set.image_subset_range g S)
  let _ : TopologicalSpace.SeparableSpace (g '' S) :=
    TopologicalSpace.IsSeparable.separableSpace hsep
  obtain ⟨D, hD_cnt, hD_sub, hD_dense⟩ := TopologicalSpace.exists_countable_dense_subset (g '' S)
  let D₀ : Set A := D \ {0}
  have hD₀_cnt : D₀.Countable := hD_cnt.mono Set.sdiff_subset
  have hD₀_mem : ∀ d : D₀, ∃ φ ∈ Set.extremePoints ℝ (TauCeti.stateSpace A⁺¹),
      φ (d.1 : A⁺¹) = ‖d.1‖ := by
    rintro ⟨d, hdD, hd0⟩
    have hd_ne : (d : A⁺¹) ≠ 0 := fun h ↦ hd0 (Set.mem_singleton_iff.mpr
      (Unitization.inr_injective (h.trans (Unitization.inr_zero ℂ).symm)))
    have _ : Nontrivial A⁺¹ := ⟨(d : A⁺¹), 0, hd_ne⟩
    obtain ⟨ω₀, hω₀, hdg⟩ := hD_sub hdD
    have hd_nn : 0 ≤ (d : A⁺¹) := Unitization.inr_nonneg_iff.mpr (hdg ▸ hω₀)
    obtain ⟨φ, hφ, hval⟩ := TauCeti.exists_mem_extremePoints_stateSpace_apply_eq_norm hd_nn
    refine ⟨φ, hφ, ?_⟩
    rw [hval, Unitization.norm_inr]
  choose φ hφ_mem hφ_val using hD₀_mem
  have hae_d : ∀ d : D₀, ∀ᵐ ω ∂μ, (φ d (g ω : A⁺¹)).re = 0 := by
    intro d
    let L : A⁺¹ →L[ℂ] ℂ := WeakDual.toStrongDual (φ d)
    have hg_unit : Integrable (fun ω ↦ (g ω : A⁺¹)) μ := by
      change Integrable (fun ω ↦ toUnitizationLI A (g ω)) μ
      exact (toUnitizationLI A).toContinuousLinearMap.integrable_comp hg_int
    have hL : Integrable (fun ω ↦ L (g ω : A⁺¹)) μ := L.integrable_comp hg_unit
    have hre_int : Integrable (fun ω ↦ (φ d (g ω : A⁺¹)).re) μ := hL.re
    have hre_nn : ∀ᵐ ω ∂μ, 0 ≤ (φ d (g ω : A⁺¹)).re := by
      filter_upwards [hg_nn] with ω hω
      exact (Complex.nonneg_iff.mp (TauCeti.map_nonneg_of_mem_stateSpace (hφ_mem d).1
        (Unitization.inr_nonneg_iff.mpr hω))).1
    have hre_zero : ∫ ω, (φ d (g ω : A⁺¹)).re ∂μ = 0 := by
      change ∫ ω, RCLike.re (L (g ω : A⁺¹)) ∂μ = 0
      rw [integral_re hL, L.integral_comp_comm hg_unit]
      change (L (∫ ω, (g ω : A⁺¹) ∂μ)).re = 0
      rw [show (fun ω ↦ (g ω : A⁺¹)) = fun ω ↦ toUnitizationLI A (g ω) from rfl,
        (toUnitizationLI A).integral_comp_comm g]
      change (L ((∫ ω, g ω ∂μ : A) : A⁺¹)).re = 0
      rw [hg_int0, Unitization.inr_zero, map_zero, Complex.zero_re]
    exact (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hre_nn hre_int).mp hre_zero
  have _ : Countable D₀ := hD₀_cnt.to_subtype
  have hae_all : ∀ᵐ ω ∂μ, 0 ≤ g ω ∧ ∀ d : D₀, (φ d (g ω : A⁺¹)).re = 0 :=
    hg_nn.and (ae_all_iff.mpr hae_d)
  have hg0 : g =ᵐ[μ] 0 := by
    filter_upwards [hae_all] with ω ⟨hω_nn, hω_d⟩
    change g ω = 0
    by_contra hne
    have hpos : 0 < ‖g ω‖ := norm_pos_iff.mpr hne
    obtain ⟨d, hdD, hdist⟩ := Metric.mem_closure_iff.mp
      (hD_dense (Set.mem_image_of_mem g hω_nn)) (‖g ω‖ / 2) (half_pos hpos)
    have hd_norm : ‖g ω‖ / 2 < ‖d‖ := by
      have h1 : ‖g ω‖ - ‖d‖ ≤ ‖g ω - d‖ := norm_sub_norm_le _ _
      rw [dist_eq_norm] at hdist
      linarith
    have hd0 : d ≠ 0 := by
      intro hdzero
      rw [hdzero, norm_zero] at hd_norm
      linarith
    let d₀ : D₀ := ⟨d, hdD, fun h ↦ hd0 (Set.mem_singleton_iff.mp h)⟩
    have hdiff_eq : φ d₀ (d : A⁺¹) - φ d₀ (g ω : A⁺¹) =
        WeakDual.toStrongDual (φ d₀) ((d - g ω : A) : A⁺¹) := by
      change WeakDual.toStrongDual (φ d₀) (d : A⁺¹) - WeakDual.toStrongDual (φ d₀) (g ω : A⁺¹) =
        WeakDual.toStrongDual (φ d₀) ((d - g ω : A) : A⁺¹)
      rw [← map_sub, Unitization.inr_sub]
    have hnorm_d_le : ‖d‖ ≤ ‖d - g ω‖ := by
      calc ‖d‖ = (φ d₀ (d : A⁺¹)).re := by rw [hφ_val d₀, Complex.ofReal_re]
        _ = (φ d₀ (d : A⁺¹) - φ d₀ (g ω : A⁺¹)).re := by
            rw [Complex.sub_re, hω_d d₀, sub_zero]
        _ ≤ ‖φ d₀ (d : A⁺¹) - φ d₀ (g ω : A⁺¹)‖ := Complex.re_le_norm _
        _ = ‖WeakDual.toStrongDual (φ d₀) ((d - g ω : A) : A⁺¹)‖ := by rw [hdiff_eq]
        _ ≤ ‖((d - g ω : A) : A⁺¹)‖ :=
            TauCeti.norm_apply_le_of_mem_stateSpace (hφ_mem d₀).1 _
        _ = ‖d - g ω‖ := Unitization.norm_inr _
    rw [dist_eq_norm, norm_sub_rev] at hdist
    linarith
  exact hfg.trans hg0

/-- An integrable everywhere nonnegative `A`-valued function has zero Bochner integral if and
only if it vanishes almost everywhere. -/
theorem integral_eq_zero_iff_of_nonneg {f : Ω → A} (hf : ∀ ω, 0 ≤ f ω)
    (hfi : Integrable f μ) : ∫ ω, f ω ∂μ = 0 ↔ f =ᵐ[μ] 0 :=
  integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hf) hfi

end BochnerOrder

end CStarAlgebra

/-! ### Bochner Integrals in Hilbert `C*`-Modules -/

namespace CStarModule

section OpSMul

variable (A E : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

/-- Continuous `ℂ`-linear map `x ↦ a • x` induced by left `A`-action on a Hilbert `C*`-module. -/
noncomputable def opSMulCLM (a : A) : E →L[ℂ] E :=
  let f : E →ₗ[ℂ] E :=
    { toFun x := a • x
      map_add' := op_smul_add a
      map_smul' c x := by rw [RingHom.id_apply, op_smul_comm_complex] }
  f.mkContinuous ‖a‖ (CStarModule.norm_smul_le a)

variable {A E}

@[simp, grind =] lemma opSMulCLM_apply (a : A) (x : E) : opSMulCLM A E a x = a • x := rfl

/-- Operator norm bound `‖opSMulCLM A E a‖ ≤ ‖a‖`. -/
lemma opNorm_opSMulCLM_le (a : A) : ‖opSMulCLM A E a‖ ≤ ‖a‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) (CStarModule.norm_smul_le a)

end OpSMul

section BochnerModule

variable {A E Ω : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
  [MeasurableSpace Ω] {μ : Measure Ω}

/-- Bochner integration commutes with the `A`-module action on a complete Hilbert `C*`-module. -/
theorem integral_op_smul [CompleteSpace E] {f : Ω → E} (hf : Integrable f μ) (a : A) :
    ∫ ω, a • f ω ∂μ = a • ∫ ω, f ω ∂μ :=
  (opSMulCLM A E a).integral_comp_comm hf

/-- Bochner integration commutes with the right slot of `⟪y, ·⟫_A` in a complete Hilbert
`C*`-module. -/
theorem integral_inner_left [CompleteSpace E] {f : Ω → E} (hf : Integrable f μ) (y : E) :
    ∫ ω, ⟪y, f ω⟫_A ∂μ = ⟪y, ∫ ω, f ω ∂μ⟫_A :=
  ((CStarModule.innerSL (A := A) y).restrictScalars ℝ).integral_comp_comm hf

/-- Bochner integration commutes with the left slot of `⟪·, y⟫_A` in a complete Hilbert
`C*`-module. -/
theorem integral_inner_right [CompleteSpace E] {f : Ω → E} (hf : Integrable f μ) (y : E) :
    ∫ ω, ⟪f ω, y⟫_A ∂μ = ⟪∫ ω, f ω ∂μ, y⟫_A := by
  have heq : (fun ω ↦ ⟪f ω, y⟫_A) = fun ω ↦ star ⟪y, f ω⟫_A := by
    funext ω; exact (star_inner y (f ω)).symm
  rw [heq, CStarAlgebra.integral_star, integral_inner_left hf y, star_inner]

/-- Strong measurability of pointwise `A`-valued inner products. -/
lemma aestronglyMeasurable_inner {f g : Ω → E} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun ω ↦ ⟪f ω, g ω⟫_A) μ :=
  CStarModule.continuous_inner.comp_aestronglyMeasurable (hf.prodMk hg)

/-- Pointwise `A`-valued inner product of two `L²` functions is Bochner integrable. -/
theorem integrable_inner_of_memLp {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫_A) μ := by
  refine Integrable.mono' ((hf.norm.integrable_sq).add (hg.norm.integrable_sq))
    (aestronglyMeasurable_inner hf.aestronglyMeasurable hg.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  calc ‖⟪f ω, g ω⟫_A‖ ≤ ‖f ω‖ * ‖g ω‖ := norm_inner_le E
    _ ≤ 2 * ‖f ω‖ * ‖g ω‖ := by gcongr; linarith [norm_nonneg (f ω)]
    _ ≤ ‖f ω‖ ^ 2 + ‖g ω‖ ^ 2 := two_mul_le_add_sq _ _

/-- Cauchy–Schwarz bound for the `A`-valued integral inner product on `Lp E 2 μ`. -/
theorem norm_integral_inner_le (f g : Lp E 2 μ) :
    ‖∫ ω, ⟪f ω, g ω⟫_A ∂μ‖ ≤ ‖f‖ * ‖g‖ := by
  have hpq : (2 : ℝ).HolderConjugate 2 := ⟨by norm_num, by norm_num, by norm_num⟩
  have hmul_int : Integrable (fun ω ↦ ‖f ω‖ * ‖g ω‖) μ := by
    refine Integrable.mono'
      (((Lp.memLp f).norm.integrable_sq).add ((Lp.memLp g).norm.integrable_sq))
      ((Lp.aestronglyMeasurable f).norm.mul (Lp.aestronglyMeasurable g).norm)
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc ‖f ω‖ * ‖g ω‖ ≤ 2 * ‖f ω‖ * ‖g ω‖ := by gcongr; linarith [norm_nonneg (f ω)]
      _ ≤ ‖f ω‖ ^ 2 + ‖g ω‖ ^ 2 := two_mul_le_add_sq _ _
  have h1 : ‖∫ ω, ⟪f ω, g ω⟫_A ∂μ‖ ≤ ∫ ω, ‖f ω‖ * ‖g ω‖ ∂μ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine MeasureTheory.integral_mono
      (integrable_inner_of_memLp (Lp.memLp f) (Lp.memLp g)).norm hmul_int
      fun ω ↦ norm_inner_le E
  have h2 : ∫ ω, ‖f ω‖ * ‖g ω‖ ∂μ ≤
      (∫ ω, ‖f ω‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
        (∫ ω, ‖g ω‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) :=
    MeasureTheory.integral_mul_norm_le_Lp_mul_Lq hpq
      (by simpa using Lp.memLp f) (by simpa using Lp.memLp g)
  have hnorm : ∀ u : Lp E 2 μ,
      (∫ ω, ‖u ω‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = ‖u‖ := fun u ↦ by
    have hlp := MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal (f := (u : Ω → E))
      (p := 2) (μ := μ) two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable u)
    have h2r : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [← MeasureTheory.toReal_eLpNorm, ← Lp.norm_def, h2r] at hlp
    simpa [one_div] using hlp.symm
  calc ‖∫ ω, ⟪f ω, g ω⟫_A ∂μ‖ ≤ ∫ ω, ‖f ω‖ * ‖g ω‖ ∂μ := h1
    _ ≤ (∫ ω, ‖f ω‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
          (∫ ω, ‖g ω‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := h2
    _ = ‖f‖ * ‖g‖ := by rw [hnorm f, hnorm g]

/-- Squared-norm bound `‖∫ ω, ⟪f ω, f ω⟫_A ∂μ‖ ≤ ‖f‖ ^ 2` for `f : Lp E 2 μ`. -/
theorem norm_integral_inner_self_le (f : Lp E 2 μ) :
    ‖∫ ω, ⟪f ω, f ω⟫_A ∂μ‖ ≤ ‖f‖ ^ 2 := by
  simpa [sq] using norm_integral_inner_le (A := A) f f

end BochnerModule

/-! ### Pre-Hilbert `L²` Module `WithCStarModuleLp` and Banach Completion `L2CStarModule` -/

section WithCStarModuleLpDefs

/-- Pre-Hilbert `L²`-module `WithCStarModuleLp A E μ`, wrapping `Lp E 2 μ` with the `C*`-algebraic
inner product `⟪f, g⟫_A = ∫ ω, ⟪f ω, g ω⟫_A ∂μ` and induced Hilbert `C*`-module norm
`‖f‖ = √‖⟪f, f⟫_A‖` (without replacing `Lp`'s own norm or creating typeclass diamonds). -/
@[ext]
structure WithCStarModuleLp (A E : Type*) {Ω : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (μ : Measure Ω) : Type _ where
  /-- Underlying equivalence class in `MeasureTheory.Lp E 2 μ`. -/
  toLp : Lp E 2 μ

namespace WithCStarModuleLp

section Algebraic

variable {A E Ω : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {μ : Measure Ω}

/-- Zero element of `WithCStarModuleLp A E μ`. -/
noncomputable instance instZero : Zero (WithCStarModuleLp A E μ) where zero := ⟨0⟩

/-- Pointwise addition on `WithCStarModuleLp A E μ`. -/
noncomputable instance instAdd : Add (WithCStarModuleLp A E μ) where
  add f g := ⟨f.toLp + g.toLp⟩

/-- Pointwise negation on `WithCStarModuleLp A E μ`. -/
noncomputable instance instNeg : Neg (WithCStarModuleLp A E μ) where neg f := ⟨-f.toLp⟩

/-- Pointwise subtraction on `WithCStarModuleLp A E μ`. -/
noncomputable instance instSub : Sub (WithCStarModuleLp A E μ) where
  sub f g := ⟨f.toLp - g.toLp⟩

/-- Natural-number scalar action on `WithCStarModuleLp A E μ`. -/
noncomputable instance instSMulNat : SMul ℕ (WithCStarModuleLp A E μ) where
  smul n f := ⟨n • f.toLp⟩

/-- Integer scalar action on `WithCStarModuleLp A E μ`. -/
noncomputable instance instSMulInt : SMul ℤ (WithCStarModuleLp A E μ) where
  smul n f := ⟨n • f.toLp⟩

lemma toLp_injective : Function.Injective (toLp : WithCStarModuleLp A E μ → Lp E 2 μ) :=
  fun _ _ h ↦ WithCStarModuleLp.ext h

@[simp, grind =] lemma toLp_zero : (0 : WithCStarModuleLp A E μ).toLp = 0 := rfl

@[simp, grind =] lemma toLp_add (f g : WithCStarModuleLp A E μ) :
    (f + g).toLp = f.toLp + g.toLp := rfl

@[simp, grind =] lemma toLp_neg (f : WithCStarModuleLp A E μ) : (-f).toLp = -f.toLp := rfl

@[simp, grind =] lemma toLp_sub (f g : WithCStarModuleLp A E μ) :
    (f - g).toLp = f.toLp - g.toLp := rfl

/-- Additive commutative group structure on `WithCStarModuleLp A E μ`. -/
noncomputable instance instAddCommGroup : AddCommGroup (WithCStarModuleLp A E μ) :=
  toLp_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Forgetful additive homomorphism `WithCStarModuleLp A E μ →+ Lp E 2 μ`. -/
noncomputable def toLpAddHom : WithCStarModuleLp A E μ →+ Lp E 2 μ :=
  ⟨⟨toLp, rfl⟩, fun _ _ ↦ rfl⟩

@[simp, grind =] lemma toLpAddHom_apply (f : WithCStarModuleLp A E μ) :
    toLpAddHom f = f.toLp := rfl

variable [NormedSpace ℂ E]

/-- Complex scalar multiplication on `WithCStarModuleLp A E μ`. -/
noncomputable instance instSMulComplex : SMul ℂ (WithCStarModuleLp A E μ) where
  smul c f :=
    ⟨⟨AEEqFun.comp (c • ·) (continuous_id.const_smul c) (f.toLp : Ω →ₘ[μ] E),
      Lp.const_smul_mem_Lp c f.toLp⟩⟩

@[simp, grind =] lemma toLp_smul_complex (c : ℂ) (f : WithCStarModuleLp A E μ) :
    (c • f).toLp = c • f.toLp := rfl

/-- Complex vector space structure on `WithCStarModuleLp A E μ`. -/
noncomputable instance instModuleComplex : Module ℂ (WithCStarModuleLp A E μ) :=
  toLp_injective.module ℂ toLpAddHom fun _ _ ↦ rfl

end Algebraic

section CStarStructure

variable {A E Ω : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [SMul A E] [CStarModule A E]

/-- Pointwise left `A`-action on `WithCStarModuleLp A E μ`, defined via `AEEqFun.comp` so that
`SMul A` coincides definitionally with `SMul ℂ` when `A = ℂ`. -/
noncomputable instance instSMul : SMul A (WithCStarModuleLp A E μ) where
  smul a f :=
    ⟨⟨AEEqFun.comp (a • ·) (opSMulCLM A E a).continuous (f.toLp : Ω →ₘ[μ] E),
      Lp.mem_Lp_of_ae_le_mul (g := f.toLp) (c := ‖a‖) <|
        (AEEqFun.coeFn_comp (a • ·) (opSMulCLM A E a).continuous (f.toLp : Ω →ₘ[μ] E)).mono
          fun ω hω ↦ by simpa [hω] using CStarModule.norm_smul_le a (f.toLp ω)⟩⟩

/-- Almost-everywhere representative of the left `A`-action on `WithCStarModuleLp A E μ`. -/
lemma toLp_smul_op_coeFn (a : A) (f : WithCStarModuleLp A E μ) :
    ⇑((a • f).toLp) =ᵐ[μ] fun ω ↦ a • f.toLp ω :=
  AEEqFun.coeFn_comp (a • ·) (opSMulCLM A E a).continuous (f.toLp : Ω →ₘ[μ] E)

/-- `A`-valued inner product on `WithCStarModuleLp A E μ`: `⟪f, g⟫_A = ∫ ω, ⟪f ω, g ω⟫_A ∂μ`. -/
noncomputable instance instInner : Inner A (WithCStarModuleLp A E μ) where
  inner f g := ∫ ω, ⟪f.toLp ω, g.toLp ω⟫_A ∂μ

omit [StarOrderedRing A] in
lemma inner_def (f g : WithCStarModuleLp A E μ) :
    ⟪f, g⟫_A = ∫ ω, ⟪f.toLp ω, g.toLp ω⟫_A ∂μ := rfl

/-- Hilbert `C*`-module norm on `WithCStarModuleLp A E μ`: `‖f‖ = √‖∫ ω, ⟪f ω, f ω⟫_A ∂μ‖`. -/
noncomputable instance instNorm : Norm (WithCStarModuleLp A E μ) where
  norm f := √‖⟪f, f⟫_A‖

omit [StarOrderedRing A] in
lemma norm_def (f : WithCStarModuleLp A E μ) : ‖f‖ = √‖⟪f, f⟫_A‖ := rfl

/-- Pre-Hilbert `C*`-module structure on `WithCStarModuleLp A E μ`. -/
noncomputable instance instCStarModule : CStarModule A (WithCStarModuleLp A E μ) where
  inner_add_right {x y z} := by
    simp only [inner_def]
    have hcon : (fun ω ↦ ⟪x.toLp ω, (y + z).toLp ω⟫_A) =ᵐ[μ]
        fun ω ↦ ⟪x.toLp ω, y.toLp ω⟫_A + ⟪x.toLp ω, z.toLp ω⟫_A := by
      filter_upwards [Lp.coeFn_add y.toLp z.toLp] with ω hω
      rw [toLp_add, hω, Pi.add_apply, inner_add_right]
    rw [integral_congr_ae hcon, integral_add
      (integrable_inner_of_memLp (Lp.memLp x.toLp) (Lp.memLp y.toLp))
      (integrable_inner_of_memLp (Lp.memLp x.toLp) (Lp.memLp z.toLp))]
  inner_self_nonneg {x} := CStarAlgebra.integral_nonneg fun _ ↦ inner_self_nonneg
  inner_self {x} := by
    rw [inner_def]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hae := (CStarAlgebra.integral_eq_zero_iff_of_nonneg (fun _ ↦ inner_self_nonneg)
        (integrable_inner_of_memLp (Lp.memLp x.toLp) (Lp.memLp x.toLp))).mp h
      refine WithCStarModuleLp.ext ?_
      rw [toLp_zero]
      refine Lp.ext ?_
      filter_upwards [hae, Lp.coeFn_zero E 2 μ] with ω hω h0
      rw [h0, Pi.zero_apply]
      exact inner_self.mp hω
    · subst h
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero E 2 μ] with ω hω
      change ⟪(0 : Lp E 2 μ) ω, (0 : Lp E 2 μ) ω⟫_A = 0
      rw [hω, Pi.zero_apply, inner_zero_left]
  inner_op_smul_right {a x y} := by
    simp only [inner_def]
    have hcon : (fun ω ↦ ⟪x.toLp ω, (a • y).toLp ω⟫_A) =ᵐ[μ]
        fun ω ↦ a * ⟪x.toLp ω, y.toLp ω⟫_A := by
      filter_upwards [toLp_smul_op_coeFn a y] with ω hω
      rw [hω, inner_op_smul_right]
    rw [integral_congr_ae hcon,
      integral_const_mul_of_integrable
        (integrable_inner_of_memLp (Lp.memLp x.toLp) (Lp.memLp y.toLp))]
  inner_smul_right_complex {z x y} := by
    simp only [inner_def]
    have hcon : (fun ω ↦ ⟪x.toLp ω, (z • y).toLp ω⟫_A) =ᵐ[μ]
        fun ω ↦ z • ⟪x.toLp ω, y.toLp ω⟫_A := by
      filter_upwards [Lp.coeFn_smul z y.toLp] with ω hω
      rw [toLp_smul_complex, hω, Pi.smul_apply, inner_smul_right_complex]
    rw [integral_congr_ae hcon, integral_smul]
  star_inner x y := by
    simp only [inner_def, ← CStarAlgebra.integral_star, star_inner]
  norm_eq_sqrt_norm_inner_self x := rfl

/-- Normed additive commutative group structure on `WithCStarModuleLp A E μ`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (WithCStarModuleLp A E μ) :=
  NormedAddCommGroup.ofCore (CStarModule.normedSpaceCore A)

/-- Complex normed space structure on `WithCStarModuleLp A E μ`. -/
noncomputable instance instNormedSpaceComplex : NormedSpace ℂ (WithCStarModuleLp A E μ) :=
  NormedSpace.ofCore (CStarModule.normedSpaceCore A)

/-- Squared-norm identity `‖f‖ ^ 2 = ‖⟪f, f⟫_A‖` on `WithCStarModuleLp A E μ`. -/
lemma norm_sq_eq (f : WithCStarModuleLp A E μ) : ‖f‖ ^ 2 = ‖⟪f, f⟫_A‖ :=
  CStarModule.norm_sq_eq A

/-- Comparison `‖f‖ ≤ ‖f.toLp‖` between the Hilbert `C*`-module norm and the Bochner `L²`-norm. -/
lemma norm_le_norm_toLp (f : WithCStarModuleLp A E μ) : ‖f‖ ≤ ‖f.toLp‖ := by
  rw [norm_def, ← Real.sqrt_sq (norm_nonneg f.toLp)]
  exact Real.sqrt_le_sqrt (norm_integral_inner_self_le (A := A) f.toLp)

end CStarStructure

end WithCStarModuleLp

end WithCStarModuleLpDefs

/-! ### Completed `L²` Hilbert `C*`-Module `L2CStarModule` and `A = ℂ` Isometry -/

section L2CStarModuleSection

/-- Complete `L²` Hilbert `C*`-module
`L2CStarModule A E μ := PaperLib.CStarModule.Completion A (WithCStarModuleLp A E μ)` over a
measure space `(Ω, μ)`. -/
abbrev L2CStarModule (A E : Type*) {Ω : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [SMul A E] [CStarModule A E] (μ : Measure Ω) : Type _ :=
  PaperLib.CStarModule.Completion A (WithCStarModuleLp A E μ)

section OfLp

variable (A E : Type*) {Ω : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [MeasurableSpace Ω] (μ : Measure Ω) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [SMul A E] [CStarModule A E]

/-- Canonical contractive, injective, dense-range `ℂ`-linear embedding of `Lp E 2 μ` into
`L2CStarModule A E μ`. -/
noncomputable def ofLpCLM : Lp E 2 μ →L[ℂ] L2CStarModule A E μ :=
  let toLpCLM : Lp E 2 μ →L[ℂ] WithCStarModuleLp A E μ :=
    LinearMap.mkContinuous
      { toFun := WithCStarModuleLp.mk
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1
      fun _ ↦ (WithCStarModuleLp.norm_le_norm_toLp _).trans (one_mul _).symm.le
  (PaperLib.CStarModule.coeCLM A).comp toLpCLM

/-- Pointwise unfolding of `ofLpCLM A E μ f` as `PaperLib.CStarModule.coeCLM A ⟨f⟩`. -/
lemma ofLpCLM_apply (f : Lp E 2 μ) :
    ofLpCLM A E μ f = PaperLib.CStarModule.coeCLM A (WithCStarModuleLp.mk f) := rfl

/-- Contractive norm bound `‖ofLpCLM A E μ f‖ ≤ ‖f‖` for `f : Lp E 2 μ`. -/
lemma norm_ofLpCLM_le (f : Lp E 2 μ) : ‖ofLpCLM A E μ f‖ ≤ ‖f‖ := by
  rw [ofLpCLM_apply, PaperLib.CStarModule.norm_coeCLM]
  exact WithCStarModuleLp.norm_le_norm_toLp _

/-- Operator norm bound `‖ofLpCLM A E μ‖ ≤ 1`. -/
lemma opNorm_ofLpCLM_le : ‖ofLpCLM A E μ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦
    (norm_ofLpCLM_le A E μ f).trans (one_mul _).symm.le

/-- Injectivity of the canonical inclusion `ofLpCLM A E μ : Lp E 2 μ →L[ℂ] L2CStarModule A E μ`. -/
theorem ofLpCLM_injective : Function.Injective (ofLpCLM A E μ) := by
  intro f g h
  rw [ofLpCLM_apply, ofLpCLM_apply] at h
  have h1 : (⟨f⟩ : WithCStarModuleLp A E μ) = ⟨g⟩ :=
    PaperLib.CStarModule.isometry_coeCLM.injective h
  exact congrArg WithCStarModuleLp.toLp h1

/-- Density of the range of `ofLpCLM A E μ` in `L2CStarModule A E μ`. -/
theorem denseRange_ofLpCLM : DenseRange (ofLpCLM A E μ) :=
  PaperLib.CStarModule.denseRange_coeCLM.comp
    (Function.Surjective.denseRange fun ⟨f⟩ ↦ ⟨f, rfl⟩)
    (PaperLib.CStarModule.coeCLM A).continuous

@[simp, grind =] theorem inner_ofLpCLM (f g : Lp E 2 μ) :
    ⟪ofLpCLM A E μ f, ofLpCLM A E μ g⟫_A = ∫ ω, ⟪f ω, g ω⟫_A ∂μ := by
  rw [ofLpCLM_apply, ofLpCLM_apply, PaperLib.CStarModule.inner_coeCLM,
    WithCStarModuleLp.inner_def]

@[simp, grind =] theorem smul_ofLpCLM (a : A) (f : Lp E 2 μ) :
    a • ofLpCLM A E μ f =
      PaperLib.CStarModule.coeCLM A (a • (⟨f⟩ : WithCStarModuleLp A E μ)) := by
  rw [ofLpCLM_apply, PaperLib.CStarModule.smul_coeCLM]

end OfLp

section ComplexEquiv

variable (E : Type*) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Over `A = ℂ`, `ofLpCLM ℂ E μ` is isometric. -/
theorem isometry_ofLpCLM_complex : Isometry (ofLpCLM ℂ E μ) := by
  refine AddMonoidHomClass.isometry_of_norm (ofLpCLM ℂ E μ) fun f ↦ ?_
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ofLpCLM_apply,
    PaperLib.CStarModule.norm_coeCLM,
    WithCStarModuleLp.norm_sq_eq, WithCStarModuleLp.inner_def]
  have heq : ‖∫ ω, ⟪f ω, f ω⟫_ℂ ∂μ‖ = ‖(⟪f, f⟫_ℂ : ℂ)‖ := by
    rw [MeasureTheory.L2.inner_def]
  rw [heq, inner_self_eq_norm_sq_to_K]
  simp

variable [CompleteSpace E]

/-- Canonical linear isometric equivalence `L2CStarModule ℂ E μ ≃ₗᵢ[ℂ] Lp E 2 μ` when `A = ℂ`
and `E` is a complex Hilbert space. -/
noncomputable def L2CStarModule.complexEquiv : L2CStarModule ℂ E μ ≃ₗᵢ[ℂ] Lp E 2 μ :=
  let idL : Lp E 2 μ →ₗ[ℂ] Lp E 2 μ := .id
  let e : Lp E 2 μ →ₗ[ℂ] L2CStarModule ℂ E μ := (ofLpCLM ℂ E μ).toLinearMap
  let hd : DenseRange e := denseRange_ofLpCLM ℂ E μ
  let hnorm : ∀ f : Lp E 2 μ, ‖idL f‖ = ‖e f‖ := fun f ↦
    ((isometry_ofLpCLM_complex E μ).norm_map_of_map_zero (map_zero _) f).symm
  let inv : L2CStarModule ℂ E μ →ₗᵢ[ℂ] Lp E 2 μ := idL.extendOfIsometry hd hnorm
  { toLinearMap := inv.toLinearMap
    invFun := ofLpCLM ℂ E μ
    left_inv := fun x ↦ by
      refine PaperLib.CStarModule.Completion.induction_on x (isClosed_eq ?_ continuous_id)
        fun ⟨f⟩ ↦ ?_
      · exact (ofLpCLM ℂ E μ).continuous.comp inv.continuous
      · change ofLpCLM ℂ E μ (inv (ofLpCLM ℂ E μ f)) = ofLpCLM ℂ E μ f
        have hid : inv (e f) = f := idL.extendOfIsometry_eq hd hnorm f
        rw [show inv (ofLpCLM ℂ E μ f) = inv (e f) from rfl, hid]
    right_inv := fun f ↦ idL.extendOfIsometry_eq hd hnorm f
    norm_map' := inv.norm_map' }

@[simp, grind =] lemma L2CStarModule.complexEquiv_ofLpCLM (f : Lp E 2 μ) :
    L2CStarModule.complexEquiv E μ (ofLpCLM ℂ E μ f) = f :=
  (L2CStarModule.complexEquiv E μ).apply_symm_apply f

@[simp, grind =] lemma L2CStarModule.complexEquiv_symm_apply (f : Lp E 2 μ) :
    (L2CStarModule.complexEquiv E μ).symm f = ofLpCLM ℂ E μ f := rfl

@[simp, grind =] theorem L2CStarModule.inner_complexEquiv (x y : L2CStarModule ℂ E μ) :
    ⟪L2CStarModule.complexEquiv E μ x, L2CStarModule.complexEquiv E μ y⟫_ℂ = ⟪x, y⟫_ℂ := by
  refine PaperLib.CStarModule.Completion.induction_on₂ x y (isClosed_eq ?_ ?_)
    fun ⟨f⟩ ⟨g⟩ ↦ ?_
  · exact continuous_inner.comp
      (((L2CStarModule.complexEquiv E μ).continuous.comp continuous_fst).prodMk
        ((L2CStarModule.complexEquiv E μ).continuous.comp continuous_snd))
  · exact CStarModule.continuous_inner
  · change ⟪L2CStarModule.complexEquiv E μ (ofLpCLM ℂ E μ f),
        L2CStarModule.complexEquiv E μ (ofLpCLM ℂ E μ g)⟫_ℂ =
      ⟪ofLpCLM ℂ E μ f, ofLpCLM ℂ E μ g⟫_ℂ
    rw [L2CStarModule.complexEquiv_ofLpCLM, L2CStarModule.complexEquiv_ofLpCLM, inner_ofLpCLM]
    rfl

end ComplexEquiv

end L2CStarModuleSection

/-! ### Dense Submodule Extension and Adjointable Analysis Operators -/

section DenseExtension

variable {M F : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Continuous `ℂ`-linear extension of a bounded `ℂ`-linear map defined on a dense `ℂ`-submodule
`S ≤ M` into a complete normed space `F`. -/
noncomputable def extendOfDenseSubmodule (S : Submodule ℂ M) (f : S →ₗ[ℂ] F) (C : ℝ)
    (_hS : Dense (S : Set M)) (_hf : ∀ x : S, ‖f x‖ ≤ C * ‖(x : M)‖) : M →L[ℂ] F :=
  f.extendOfNorm S.subtype

lemma extendOfDenseSubmodule_def (S : Submodule ℂ M) (f : S →ₗ[ℂ] F) (C : ℝ)
    (hS : Dense (S : Set M)) (hf : ∀ x : S, ‖f x‖ ≤ C * ‖(x : M)‖) :
    extendOfDenseSubmodule S f C hS hf = f.extendOfNorm S.subtype := rfl

@[simp, grind =] lemma extendOfDenseSubmodule_apply (S : Submodule ℂ M) (f : S →ₗ[ℂ] F) (C : ℝ)
    (hS : Dense (S : Set M)) (hf : ∀ x : S, ‖f x‖ ≤ C * ‖(x : M)‖) (x : S) :
    extendOfDenseSubmodule S f C hS hf (x : M) = f x :=
  f.extendOfNorm_eq (by simpa [DenseRange] using hS) ⟨C, hf⟩ x

/-- Pointwise norm bound `‖extendOfDenseSubmodule S f C hS hf x‖ ≤ C * ‖x‖`. -/
theorem norm_extendOfDenseSubmodule_apply_le (S : Submodule ℂ M) (f : S →ₗ[ℂ] F) (C : ℝ)
    (hS : Dense (S : Set M)) (hf : ∀ x : S, ‖f x‖ ≤ C * ‖(x : M)‖) (x : M) :
    ‖extendOfDenseSubmodule S f C hS hf x‖ ≤ C * ‖x‖ :=
  f.norm_extendOfNorm_apply_le (by simpa [DenseRange] using hS) C hf x

/-- Operator norm bound `‖extendOfDenseSubmodule S f C hS hf‖ ≤ C` when `0 ≤ C`. -/
theorem opNorm_extendOfDenseSubmodule_le (S : Submodule ℂ M) (f : S →ₗ[ℂ] F) (C : ℝ) (hC : 0 ≤ C)
    (hS : Dense (S : Set M)) (hf : ∀ x : S, ‖f x‖ ≤ C * ‖(x : M)‖) :
    ‖extendOfDenseSubmodule S f C hS hf‖ ≤ C :=
  f.opNorm_extendOfNorm_le (by simpa [DenseRange] using hS) hC hf

/-- Uniqueness of the continuous linear extension from a dense submodule. -/
theorem extendOfDenseSubmodule_unique (S : Submodule ℂ M) (f : S →ₗ[ℂ] F) (C : ℝ)
    (hS : Dense (S : Set M)) (hf : ∀ x : S, ‖f x‖ ≤ C * ‖(x : M)‖) {g : M →L[ℂ] F}
    (hg : ∀ x : S, g (x : M) = f x) : g = extendOfDenseSubmodule S f C hS hf :=
  (f.extendOfNorm_unique (by simpa [DenseRange] using hS) C hf g (LinearMap.ext hg)).symm

end DenseExtension

section IntegrableAdjointDomain

variable {A E F Ω : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]

/-- The `ℂ`-submodule of `Lp F 2 μ` consisting of elements `x` for which `ω ↦ (T ω).adjoint (x ω)`
is Bochner integrable. -/
noncomputable def integrableAdjointSubmodule (T : Ω → AdjointableMap A E F) :
    Submodule ℂ (Lp F 2 μ) where
  carrier := {x : Lp F 2 μ | Integrable (fun ω ↦ (T ω).adjoint (x ω)) μ}
  zero_mem' := by
    refine integrable_zero _ _ _ |>.congr ?_
    filter_upwards [Lp.coeFn_zero F 2 μ] with ω hω
    change (0 : E) = (T ω).adjoint ((0 : Lp F 2 μ) ω)
    rw [hω, Pi.zero_apply, map_zero]
  add_mem' {x y} hx hy := by
    refine (hx.add hy).congr ?_
    filter_upwards [Lp.coeFn_add x y] with ω hω
    change (T ω).adjoint (x ω) + (T ω).adjoint (y ω) = (T ω).adjoint ((x + y) ω)
    rw [hω, Pi.add_apply, map_add]
  smul_mem' c {x} hx := by
    refine (hx.smul c).congr ?_
    filter_upwards [Lp.coeFn_smul c x] with ω hω
    change c • (T ω).adjoint (x ω) = (T ω).adjoint ((c • x) ω)
    rw [hω, Pi.smul_apply, map_smul]

@[simp, grind =] lemma mem_integrableAdjointSubmodule_iff (T : Ω → AdjointableMap A E F)
    (x : Lp F 2 μ) :
    x ∈ integrableAdjointSubmodule μ T ↔ Integrable (fun ω ↦ (T ω).adjoint (x ω)) μ :=
  Iff.rfl

/-- Density of `integrableAdjointSubmodule μ T` in `Lp F 2 μ` whenever `ω ↦ (T ω).adjoint y` is
almost everywhere strongly measurable for every `y : F`. -/
theorem dense_integrableAdjointSubmodule (T : Ω → AdjointableMap A E F)
    (hTadj : ∀ y : F, AEStronglyMeasurable (fun ω ↦ (T ω).adjoint y) μ) :
    Dense (integrableAdjointSubmodule μ T : Set (Lp F 2 μ)) := by
  let S : Submodule ℂ (Lp F 2 μ) := (integrableAdjointSubmodule μ T).topologicalClosure
  change Dense (integrableAdjointSubmodule μ T : Set (Lp F 2 μ))
  rw [dense_iff_closure_eq]
  change (S : Set (Lp F 2 μ)) = Set.univ
  have hS_closed : IsClosed (S : Set (Lp F 2 μ)) := Submodule.isClosed_topologicalClosure _
  have hsf : ∀ f : Lp.simpleFunc F 2 μ, (f : Lp F 2 μ) ∈ S := by
    refine Lp.simpleFunc.induction (hp_pos := by norm_num) (hp_ne_top := by norm_num) ?_ ?_
    · intro c s hs hμs
      obtain ⟨g, hg_sm, hg_ae⟩ := hTadj c
      let sn : ℕ → Set Ω := fun n ↦ s ∩ {ω | ‖g ω‖ ≤ (n : ℝ)}
      have hsn_meas : ∀ n : ℕ, MeasurableSet (sn n) := fun n ↦
        hs.inter (hg_sm.norm.measurable measurableSet_Iic)
      have hsn_fin : ∀ n : ℕ, μ (sn n) ≠ ⊤ := fun n ↦
        ((measure_mono Set.inter_subset_left).trans_lt hμs).ne
      let xn : ℕ → Lp F 2 μ := fun n ↦ indicatorConstLp 2 (hsn_meas n) (hsn_fin n) c
      have hxn_mem : ∀ n : ℕ, xn n ∈ integrableAdjointSubmodule μ T := fun n ↦ by
        rw [mem_integrableAdjointSubmodule_iff]
        have hcon : (sn n).indicator g =ᵐ[μ] fun ω ↦ (T ω).adjoint (xn n ω) := by
          filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hsn_meas n) (hμs := hsn_fin n)
            (c := c), hg_ae] with ω hω1 hω2
          dsimp only [xn]
          rw [hω1]
          by_cases hω : ω ∈ sn n
          · simp [hω, hω2]
          · simp [hω]
        have hint : Integrable ((sn n).indicator g) μ := by
          refine (Measure.integrableOn_of_bounded (hsn_fin n) hg_sm.aestronglyMeasurable
            (M := n) ?_).integrable_indicator (hsn_meas n)
          filter_upwards [ae_restrict_mem (hsn_meas n)] with ω hω
          exact hω.2
        exact hint.congr hcon
      have hdiff_norm : ∀ n : ℕ, ‖indicatorConstLp 2 hs hμs.ne c - xn n‖ =
          ‖c‖ * (μ.real (s \ sn n)) ^ (1 / (2 : ℝ)) := fun n ↦ by
        rw [Lp.norm_def, MeasureTheory.measureReal_def]
        have hsub : (⇑(indicatorConstLp 2 hs hμs.ne c - xn n)) =ᵐ[μ]
            (s \ sn n).indicator (fun _ ↦ c) := by
          filter_upwards [Lp.coeFn_sub (indicatorConstLp 2 hs hμs.ne c) (xn n),
            indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := c),
            indicatorConstLp_coeFn (p := 2) (hs := hsn_meas n) (hμs := hsn_fin n) (c := c)]
            with ω hω h1 h2
          rw [hω, Pi.sub_apply, h1, h2]
          by_cases hsω : ω ∈ s
          · by_cases hsnω : ω ∈ sn n <;> simp [hsω, hsnω]
          · have hnot : ω ∉ sn n := fun h ↦ hsω h.1
            simp [hsω, hnot]
        rw [eLpNorm_congr_ae hsub,
          eLpNorm_indicator_const (hs.diff (hsn_meas n)).nullMeasurableSet two_ne_zero
            ENNReal.ofNat_ne_top]
        simp [ENNReal.toReal_rpow]
      have hanti : Antitone (fun n ↦ s \ sn n) := fun m n hmn ↦
        Set.sdiff_subset_sdiff_right fun ω ⟨hωs, hωm⟩ ↦
          ⟨hωs, show ‖g ω‖ ≤ (n : ℝ) from le_trans hωm (Nat.cast_le.mpr hmn)⟩
      have hinter : (⋂ n : ℕ, s \ sn n) = ∅ := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
        intro hω
        obtain ⟨n, hn⟩ := exists_nat_ge ‖g ω‖
        exact (hω n).2 ⟨(hω 0).1, hn⟩
      have hmeas_tend : Tendsto (fun n ↦ μ (s \ sn n)) atTop (𝓝 0) := by
        have h0 : μ (⋂ n : ℕ, s \ sn n) = 0 := by rw [hinter, measure_empty]
        rw [← h0]
        exact tendsto_measure_iInter_atTop
          (fun n ↦ (hs.diff (hsn_meas n)).nullMeasurableSet) hanti
          ⟨0, ((measure_mono Set.sdiff_subset).trans_lt hμs).ne⟩
      have hreal_tend : Tendsto (fun n ↦ μ.real (s \ sn n)) atTop (𝓝 0) := by
        simpa [MeasureTheory.measureReal_def, Function.comp_def] using
          (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hmeas_tend
      have hnorm_tend : Tendsto (fun n ↦ ‖indicatorConstLp 2 hs hμs.ne c - xn n‖) atTop (𝓝 0) := by
        simp_rw [hdiff_norm]
        have hpow : Continuous (fun r : ℝ ↦ r ^ (1 / (2 : ℝ))) :=
          continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)
        have hr : Tendsto (fun n ↦ ‖c‖ * (μ.real (s \ sn n)) ^ (1 / (2 : ℝ))) atTop
            (𝓝 (‖c‖ * (0 : ℝ) ^ (1 / (2 : ℝ)))) :=
          tendsto_const_nhds.mul ((hpow.tendsto 0).comp hreal_tend)
        simpa using hr
      have htend : Tendsto xn atTop (𝓝 (indicatorConstLp 2 hs hμs.ne c)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        simpa [norm_sub_rev] using hnorm_tend
      exact hS_closed.mem_of_tendsto htend <|
        Eventually.of_forall fun n ↦
          (integrableAdjointSubmodule μ T).le_topologicalClosure (hxn_mem n)
    · intro f g _ _ _ hf hg
      exact S.add_mem hf hg
  ext f
  simp only [Set.mem_univ, iff_true]
  exact (Lp.simpleFunc.denseRange (E := F) (μ := μ) (p := 2) (by norm_num)).induction_on f
    hS_closed hsf

end IntegrableAdjointDomain

section AnalysisAdjointable

variable {A E F Ω : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]

omit [StarOrderedRing A] [CompleteSpace E] in
/-- For a Bochner-integrable Bessel family `T`, each `ω ↦ T ω x` lies in `MemLp ... 2 μ`. -/
lemma memLp_apply_of_bessel (T : Ω → AdjointableMap A E F)
    (hTm : ∀ x : E, AEStronglyMeasurable (fun ω ↦ T ω x) μ)
    (hTint : ∀ x : E, Integrable (fun ω ↦ ⟪T ω x, T ω x⟫_A) μ) (x : E) :
    MemLp (fun ω ↦ T ω x) 2 μ := by
  rw [memLp_two_iff_integrable_sq_norm (hTm x)]
  simpa [norm_sq_eq A] using (hTint x).norm

/-- Bundled adjointable analysis operator `R_T : AdjointableMap A E (L2CStarModule A F μ)` for a
measurable `B`-Bessel operator family `T : Ω → AdjointableMap A E F`, with adjoint `R_T^*` obtained
by continuous extension of the Bochner integral `x ↦ ∫ ω, (T ω).adjoint (x ω) ∂μ` from the dense
integrable adjoint submodule `integrableAdjointSubmodule μ T`. -/
noncomputable def analysisAdjointable (T : Ω → AdjointableMap A E F) (B : ℝ) (hB : 0 ≤ B)
    (hTm : ∀ x : E, AEStronglyMeasurable (fun ω ↦ T ω x) μ)
    (hTint : ∀ x : E, Integrable (fun ω ↦ ⟪T ω x, T ω x⟫_A) μ)
    (hBessel : ∀ x : E, ∫ ω, ⟪T ω x, T ω x⟫_A ∂μ ≤ B • ⟪x, x⟫_A)
    (hTadj : ∀ y : F, AEStronglyMeasurable (fun ω ↦ (T ω).adjoint y) μ) :
    AdjointableMap A E (L2CStarModule A F μ) :=
  let hmem : ∀ x : E, MemLp (fun ω ↦ T ω x) 2 μ := memLp_apply_of_bessel μ T hTm hTint
  let R₀ : E →ₗ[ℂ] L2CStarModule A F μ :=
    { toFun x := ofLpCLM A F μ ((hmem x).toLp (fun ω ↦ T ω x))
      map_add' x y := by
        rw [← map_add]
        congr 1
        refine Lp.ext ?_
        filter_upwards [(hmem (x + y)).coeFn_toLp, Lp.coeFn_add ((hmem x).toLp _) ((hmem y).toLp _),
          (hmem x).coeFn_toLp, (hmem y).coeFn_toLp] with ω hxy hadd hx hy
        rw [hxy, hadd, Pi.add_apply, hx, hy, map_add]
      map_smul' c x := by
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        refine Lp.ext ?_
        filter_upwards [(hmem (c • x)).coeFn_toLp, Lp.coeFn_smul c ((hmem x).toLp _),
          (hmem x).coeFn_toLp] with ω hcx hsm hx
        rw [hcx, hsm, Pi.smul_apply, hx, map_smul] }
  let hR₀_inner : ∀ x : E, ⟪R₀ x, R₀ x⟫_A = ∫ ω, ⟪T ω x, T ω x⟫_A ∂μ := fun x ↦ by
    change ⟪ofLpCLM A F μ ((hmem x).toLp _), ofLpCLM A F μ ((hmem x).toLp _)⟫_A = _
    rw [inner_ofLpCLM]
    refine integral_congr_ae ?_
    filter_upwards [(hmem x).coeFn_toLp] with ω hω
    rw [hω]
  let hR₀_bound : ∀ x : E, ‖R₀ x‖ ≤ √B * ‖x‖ := fun x ↦ by
    have hsq : ‖R₀ x‖ ^ 2 ≤ (√B * ‖x‖) ^ 2 := by
      calc ‖R₀ x‖ ^ 2 = ‖⟪R₀ x, R₀ x⟫_A‖ := CStarModule.norm_sq_eq A
        _ = ‖∫ ω, ⟪T ω x, T ω x⟫_A ∂μ‖ := by rw [hR₀_inner x]
        _ ≤ ‖B • ⟪x, x⟫_A‖ :=
            CStarAlgebra.norm_le_norm_of_le_of_nonneg (hBessel x)
              (CStarAlgebra.integral_nonneg fun _ ↦ inner_self_nonneg)
        _ = B * ‖x‖ ^ 2 := by
            rw [norm_smul, Real.norm_of_nonneg hB, CStarModule.norm_sq_eq A]
        _ = (√B * ‖x‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hB]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
  let R : E →L[ℂ] L2CStarModule A F μ := R₀.mkContinuous (√B) hR₀_bound
  let D : Submodule ℂ (Lp F 2 μ) := integrableAdjointSubmodule μ T
  let e : D →ₗ[ℂ] L2CStarModule A F μ := (ofLpCLM A F μ).toLinearMap.comp D.subtype
  have he_dense : DenseRange e := by
    rw [DenseRange, show Set.range e = (ofLpCLM A F μ) '' (D : Set (Lp F 2 μ)) from
      Set.ext fun z ↦ ⟨by rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩,
        by rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩⟩]
    exact (denseRange_ofLpCLM A F μ).dense_image (ofLpCLM A F μ).continuous
      (dense_integrableAdjointSubmodule μ T hTadj)
  let S₀ : D →ₗ[ℂ] E :=
    { toFun g := ∫ ω, (T ω).adjoint (g.1 ω) ∂μ
      map_add' g₁ g₂ := by
        have hcon : (fun ω ↦ (T ω).adjoint ((g₁ + g₂).1 ω)) =ᵐ[μ]
            fun ω ↦ (T ω).adjoint (g₁.1 ω) + (T ω).adjoint (g₂.1 ω) := by
          filter_upwards [Lp.coeFn_add g₁.1 g₂.1] with ω hω
          change (T ω).adjoint ((g₁.1 + g₂.1) ω) = _
          rw [hω, Pi.add_apply, map_add]
        rw [integral_congr_ae hcon, integral_add g₁.2 g₂.2]
      map_smul' c g := by
        rw [RingHom.id_apply]
        have hcon : (fun ω ↦ (T ω).adjoint ((c • g).1 ω)) =ᵐ[μ]
            fun ω ↦ c • (T ω).adjoint (g.1 ω) := by
          filter_upwards [Lp.coeFn_smul c g.1] with ω hω
          change (T ω).adjoint ((c • g.1) ω) = _
          rw [hω, Pi.smul_apply, map_smul]
        rw [integral_congr_ae hcon, integral_smul] }
  have hadj_D : ∀ (y : E) (g : D), ⟪R y, e g⟫_A = ⟪y, S₀ g⟫_A := fun y g ↦ by
    change ⟪ofLpCLM A F μ ((hmem y).toLp _), ofLpCLM A F μ g.1⟫_A =
      ⟪y, ∫ ω, (T ω).adjoint (g.1 ω) ∂μ⟫_A
    rw [inner_ofLpCLM, ← integral_inner_left g.2 y]
    refine integral_congr_ae ?_
    filter_upwards [(hmem y).coeFn_toLp] with ω hω
    rw [hω, (T ω).inner_map_left]
  have hS₀_bound : ∀ g : D, ‖S₀ g‖ ≤ √B * ‖e g‖ := fun g ↦ by
    have hsq : ‖S₀ g‖ ^ 2 ≤ (√B * ‖e g‖) * ‖S₀ g‖ := by
      calc ‖S₀ g‖ ^ 2 = ‖⟪S₀ g, S₀ g⟫_A‖ := CStarModule.norm_sq_eq A
        _ = ‖⟪R (S₀ g), e g⟫_A‖ := by rw [hadj_D (S₀ g) g]
        _ ≤ ‖R (S₀ g)‖ * ‖e g‖ := norm_inner_le (L2CStarModule A F μ)
        _ ≤ (√B * ‖S₀ g‖) * ‖e g‖ := by gcongr; exact hR₀_bound (S₀ g)
        _ = (√B * ‖e g‖) * ‖S₀ g‖ := by ring
    by_cases h0 : S₀ g = 0
    · rw [h0, norm_zero]; positivity
    · exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr h0)).mp (by simpa [sq] using hsq)
  let S : L2CStarModule A F μ →L[ℂ] E := S₀.extendOfNorm e
  { toContinuousLinearMap := R
    adjoint := S
    inner_map_left' := fun y z ↦ by
      refine he_dense.induction_on z (isClosed_eq ?_ ?_) fun g ↦ ?_
      · exact CStarModule.continuous_inner.comp (continuous_const.prodMk continuous_id)
      · exact CStarModule.continuous_inner.comp (continuous_const.prodMk S.continuous)
      · change ⟪R y, e g⟫_A = ⟪y, S₀.extendOfNorm e (e g)⟫_A
        rw [S₀.extendOfNorm_eq he_dense ⟨√B, hS₀_bound⟩ g, hadj_D y g] }

@[simp, grind =] theorem analysisAdjointable_apply_coeFn (T : Ω → AdjointableMap A E F)
    (B : ℝ) (hB : 0 ≤ B) (hTm : ∀ x : E, AEStronglyMeasurable (fun ω ↦ T ω x) μ)
    (hTint : ∀ x : E, Integrable (fun ω ↦ ⟪T ω x, T ω x⟫_A) μ)
    (hBessel : ∀ x : E, ∫ ω, ⟪T ω x, T ω x⟫_A ∂μ ≤ B • ⟪x, x⟫_A)
    (hTadj : ∀ y : F, AEStronglyMeasurable (fun ω ↦ (T ω).adjoint y) μ) (x : E) :
    analysisAdjointable μ T B hB hTm hTint hBessel hTadj x =
      ofLpCLM A F μ ((memLp_apply_of_bessel μ T hTm hTint x).toLp (fun ω ↦ T ω x)) := rfl

/-- Exact inner product formula `⟪R_T x, ofLpCLM g⟫_A = ∫ ω, ⟪T ω x, g ω⟫_A ∂μ`. -/
theorem inner_analysisAdjointable_ofLpCLM (T : Ω → AdjointableMap A E F)
    (B : ℝ) (hB : 0 ≤ B) (hTm : ∀ x : E, AEStronglyMeasurable (fun ω ↦ T ω x) μ)
    (hTint : ∀ x : E, Integrable (fun ω ↦ ⟪T ω x, T ω x⟫_A) μ)
    (hBessel : ∀ x : E, ∫ ω, ⟪T ω x, T ω x⟫_A ∂μ ≤ B • ⟪x, x⟫_A)
    (hTadj : ∀ y : F, AEStronglyMeasurable (fun ω ↦ (T ω).adjoint y) μ)
    (x : E) (g : Lp F 2 μ) :
    ⟪analysisAdjointable μ T B hB hTm hTint hBessel hTadj x, ofLpCLM A F μ g⟫_A =
      ∫ ω, ⟪T ω x, g ω⟫_A ∂μ := by
  rw [analysisAdjointable_apply_coeFn, inner_ofLpCLM]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_apply_of_bessel μ T hTm hTint x).coeFn_toLp] with ω hω
  rw [hω]

/-- Exact inner product formula `⟪R_T x, R_T y⟫_A = ∫ ω, ⟪T ω x, T ω y⟫_A ∂μ`. -/
theorem inner_analysisAdjointable (T : Ω → AdjointableMap A E F)
    (B : ℝ) (hB : 0 ≤ B) (hTm : ∀ x : E, AEStronglyMeasurable (fun ω ↦ T ω x) μ)
    (hTint : ∀ x : E, Integrable (fun ω ↦ ⟪T ω x, T ω x⟫_A) μ)
    (hBessel : ∀ x : E, ∫ ω, ⟪T ω x, T ω x⟫_A ∂μ ≤ B • ⟪x, x⟫_A)
    (hTadj : ∀ y : F, AEStronglyMeasurable (fun ω ↦ (T ω).adjoint y) μ)
    (x y : E) :
    ⟪analysisAdjointable μ T B hB hTm hTint hBessel hTadj x,
        analysisAdjointable μ T B hB hTm hTint hBessel hTadj y⟫_A =
      ∫ ω, ⟪T ω x, T ω y⟫_A ∂μ := by
  rw [analysisAdjointable_apply_coeFn (x := y),
    inner_analysisAdjointable_ofLpCLM μ T B hB hTm hTint hBessel hTadj x]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_apply_of_bessel μ T hTm hTint y).coeFn_toLp] with ω hω
  rw [hω]

/-- Operator norm bound `‖analysisAdjointable ...‖ ≤ √B`. -/
theorem norm_analysisAdjointable_le (T : Ω → AdjointableMap A E F)
    (B : ℝ) (hB : 0 ≤ B) (hTm : ∀ x : E, AEStronglyMeasurable (fun ω ↦ T ω x) μ)
    (hTint : ∀ x : E, Integrable (fun ω ↦ ⟪T ω x, T ω x⟫_A) μ)
    (hBessel : ∀ x : E, ∫ ω, ⟪T ω x, T ω x⟫_A ∂μ ≤ B • ⟪x, x⟫_A)
    (hTadj : ∀ y : F, AEStronglyMeasurable (fun ω ↦ (T ω).adjoint y) μ) :
    ‖analysisAdjointable μ T B hB hTm hTint hBessel hTadj‖ ≤ √B := by
  refine AdjointableMap.opNorm_le_bound _ (Real.sqrt_nonneg B) fun x ↦ ?_
  have hsq : ‖analysisAdjointable μ T B hB hTm hTint hBessel hTadj x‖ ^ 2 ≤ (√B * ‖x‖) ^ 2 := by
    calc ‖analysisAdjointable μ T B hB hTm hTint hBessel hTadj x‖ ^ 2
        = ‖⟪analysisAdjointable μ T B hB hTm hTint hBessel hTadj x,
            analysisAdjointable μ T B hB hTm hTint hBessel hTadj x⟫_A‖ := CStarModule.norm_sq_eq A
      _ = ‖∫ ω, ⟪T ω x, T ω x⟫_A ∂μ‖ := by
          rw [inner_analysisAdjointable]
      _ ≤ ‖B • ⟪x, x⟫_A‖ :=
          CStarAlgebra.norm_le_norm_of_le_of_nonneg (hBessel x)
            (CStarAlgebra.integral_nonneg fun _ ↦ inner_self_nonneg)
      _ = B * ‖x‖ ^ 2 := by rw [norm_smul, Real.norm_of_nonneg hB, CStarModule.norm_sq_eq A]
      _ = (√B * ‖x‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hB]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- On the Bochner-integrable adjoint domain, `(analysisAdjointable ...).adjoint` literally equals
the Bochner integral `∫ ω, (T ω).adjoint (g ω) ∂μ`. -/
theorem adjoint_analysisAdjointable_ofLpCLM_eq_integral (T : Ω → AdjointableMap A E F)
    (B : ℝ) (hB : 0 ≤ B) (hTm : ∀ x : E, AEStronglyMeasurable (fun ω ↦ T ω x) μ)
    (hTint : ∀ x : E, Integrable (fun ω ↦ ⟪T ω x, T ω x⟫_A) μ)
    (hBessel : ∀ x : E, ∫ ω, ⟪T ω x, T ω x⟫_A ∂μ ≤ B • ⟪x, x⟫_A)
    (hTadj : ∀ y : F, AEStronglyMeasurable (fun ω ↦ (T ω).adjoint y) μ)
    {g : Lp F 2 μ} (hg : Integrable (fun ω ↦ (T ω).adjoint (g ω)) μ) :
    (analysisAdjointable μ T B hB hTm hTint hBessel hTadj).adjoint (ofLpCLM A F μ g) =
      ∫ ω, (T ω).adjoint (g ω) ∂μ := by
  refine ext_inner_left (A := A) fun y ↦ ?_
  rw [← (analysisAdjointable μ T B hB hTm hTint hBessel hTadj).inner_map_left,
    inner_analysisAdjointable_ofLpCLM μ T B hB hTm hTint hBessel hTadj y g,
    ← integral_inner_left hg y]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  exact (T ω).inner_map_left y (g ω)

/-- On `E`, the frame operator `S_T := R_T^* R_T` satisfies
`⟪x, S_T y⟫_A = ∫ ω, ⟪T ω x, T ω y⟫_A ∂μ`. -/
theorem frameOp_inner_eq_integral (T : Ω → AdjointableMap A E F)
    (B : ℝ) (hB : 0 ≤ B) (hTm : ∀ x : E, AEStronglyMeasurable (fun ω ↦ T ω x) μ)
    (hTint : ∀ x : E, Integrable (fun ω ↦ ⟪T ω x, T ω x⟫_A) μ)
    (hBessel : ∀ x : E, ∫ ω, ⟪T ω x, T ω x⟫_A ∂μ ≤ B • ⟪x, x⟫_A)
    (hTadj : ∀ y : F, AEStronglyMeasurable (fun ω ↦ (T ω).adjoint y) μ)
    (x y : E) :
    let R := analysisAdjointable μ T B hB hTm hTint hBessel hTadj
    ⟪x, (R.symm.comp R) y⟫_A = ∫ ω, ⟪T ω x, T ω y⟫_A ∂μ := by
  let R := analysisAdjointable μ T B hB hTm hTint hBessel hTadj
  change ⟪x, R.adjoint (R y)⟫_A = _
  rw [← R.inner_map_left]
  exact inner_analysisAdjointable μ T B hB hTm hTint hBessel hTadj x y

/-- Whenever `ω ↦ (T ω).adjoint (T ω x)` is Bochner integrable, the frame operator acts literally as
`(R_T^* R_T) x = ∫ ω, (T ω).adjoint (T ω x) ∂μ`. -/
theorem frameOp_apply_eq_integral (T : Ω → AdjointableMap A E F)
    (B : ℝ) (hB : 0 ≤ B) (hTm : ∀ x : E, AEStronglyMeasurable (fun ω ↦ T ω x) μ)
    (hTint : ∀ x : E, Integrable (fun ω ↦ ⟪T ω x, T ω x⟫_A) μ)
    (hBessel : ∀ x : E, ∫ ω, ⟪T ω x, T ω x⟫_A ∂μ ≤ B • ⟪x, x⟫_A)
    (hTadj : ∀ y : F, AEStronglyMeasurable (fun ω ↦ (T ω).adjoint y) μ)
    {x : E} (hx : Integrable (fun ω ↦ (T ω).adjoint (T ω x)) μ) :
    let R := analysisAdjointable μ T B hB hTm hTint hBessel hTadj
    (R.symm.comp R) x = ∫ ω, (T ω).adjoint (T ω x) ∂μ := by
  let R := analysisAdjointable μ T B hB hTm hTint hBessel hTadj
  have hx_mem : Integrable (fun ω ↦ (T ω).adjoint
      ((memLp_apply_of_bessel μ T hTm hTint x).toLp (fun ω ↦ T ω x) ω)) μ := by
    refine hx.congr ?_
    filter_upwards [(memLp_apply_of_bessel μ T hTm hTint x).coeFn_toLp] with ω hω
    rw [hω]
  change R.adjoint (R x) = _
  rw [analysisAdjointable_apply_coeFn,
    adjoint_analysisAdjointable_ofLpCLM_eq_integral μ T B hB hTm hTint hBessel hTadj hx_mem]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_apply_of_bessel μ T hTm hTint x).coeFn_toLp] with ω hω
  rw [hω]

end AnalysisAdjointable

/-! ### Non-Vacuity, Diamond Checks, and Sharpness Witnesses -/

section Witnesses

-- Typeclass diamond sanity checks for `WithCStarModuleLp ℂ ℂ μ`.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    (WithCStarModuleLp.instSMul : SMul ℂ (WithCStarModuleLp ℂ ℂ μ)) =
      WithCStarModuleLp.instSMulComplex := by
  rfl

example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    (WithCStarModuleLp.instNormedAddCommGroup.toNorm : Norm (WithCStarModuleLp ℂ ℂ μ)) =
      WithCStarModuleLp.instNorm := by
  with_reducible_and_instances rfl

/-- Non-vacuity witness: `L2CStarModule ℂ ℂ Measure.count` on `Bool` contains a vector of norm
`√2` and self-inner product `2`. -/
theorem nontrivial_l2CStarModule_witness :
    let μ : Measure Bool := Measure.count
    ∃ x : L2CStarModule ℂ ℂ μ, ‖x‖ = √2 ∧ ⟪x, x⟫_ℂ = 2 := by
  let μ : Measure Bool := Measure.count
  have hmem : MemLp (fun _ : Bool ↦ (1 : ℂ)) 2 μ :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_const).mpr Integrable.of_finite
  refine ⟨ofLpCLM ℂ ℂ μ (hmem.toLp _), ?_, ?_⟩
  · have hnorm : ‖ofLpCLM ℂ ℂ μ (hmem.toLp _)‖ = ‖hmem.toLp (fun _ : Bool ↦ (1 : ℂ))‖ :=
      (isometry_ofLpCLM_complex ℂ μ).norm_map_of_map_zero (map_zero _) _
    rw [hnorm, Lp.norm_toLp,
      eLpNorm_const' (c := (1 : ℂ)) (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top]
    have hμ : μ Set.univ = 2 := by rw [Measure.count_univ]; simp
    rw [hμ, ENNReal.toReal_mul, toReal_eNorm, norm_one, one_mul, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow]
  · rw [inner_ofLpCLM]
    have hcon : (fun ω ↦ ⟪(hmem.toLp (fun _ : Bool ↦ (1 : ℂ))) ω,
        (hmem.toLp (fun _ : Bool ↦ (1 : ℂ))) ω⟫_ℂ) =ᵐ[μ] fun _ ↦ (1 : ℂ) := by
      filter_upwards [hmem.coeFn_toLp] with ω hω
      rw [hω]
      simp
    rw [integral_congr_ae hcon, integral_const]
    have hμ : μ.real Set.univ = 2 := by rw [Measure.real, Measure.count_univ]; simp
    rw [hμ]
    simp [Complex.real_smul]

private lemma norm_eq_one_of_isProj {A : Type*} [NonUnitalCStarAlgebra A] {p : A}
    (hp0 : p ≠ 0) (hp_sa : star p = p) (hp_idem : p * p = p) : ‖p‖ = 1 := by
  have hpos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
  have hsq : ‖p‖ * ‖p‖ = 1 * ‖p‖ := by
    calc ‖p‖ * ‖p‖ = ‖star p * p‖ := CStarRing.norm_star_mul_self.symm
      _ = ‖p‖ := by rw [hp_sa, hp_idem]
      _ = 1 * ‖p‖ := (one_mul _).symm
  exact mul_right_cancel₀ hpos.ne' hsq

/-- Sharpness witness: over the non-scalar `C*`-algebra
`EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)` and `Ω = Bool` with counting measure,
the `C*`-module norm of `ofLpCLM` can be strictly smaller than the Bochner `L²`-norm (`1 < √2`). -/
theorem ofLpCLM_norm_strict_lt_witness :
    let H := EuclideanSpace ℂ (Fin 2)
    let A := H →L[ℂ] H
    let μ : Measure Bool := Measure.count
    ∃ f : Lp A 2 μ, ‖ofLpCLM A A μ f‖ = 1 ∧ ‖f‖ = √2 ∧ ‖ofLpCLM A A μ f‖ < ‖f‖ := by
  let H := EuclideanSpace ℂ (Fin 2)
  let A := H →L[ℂ] H
  let μ : Measure Bool := Measure.count
  let e0 : H := (WithLp.equiv 2 (Fin 2 → ℂ)).symm ![1, 0]
  let e1 : H := (WithLp.equiv 2 (Fin 2 → ℂ)).symm ![0, 1]
  have he00 : ⟪e0, e0⟫_ℂ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [e0]
  have he11 : ⟪e1, e1⟫_ℂ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [e1]
  let p0 : A := InnerProductSpace.rankOne ℂ e0 e0
  let p1 : A := InnerProductSpace.rankOne ℂ e1 e1
  have hp0_ne : p0 ≠ 0 := by
    intro h
    have hv := congrArg (fun T : A ↦ (T e0).ofLp 0) h
    change (p0 e0).ofLp 0 = 0 at hv
    rw [show p0 e0 = ⟪e0, e0⟫_ℂ • e0 from rfl, he00, one_smul] at hv
    simp [e0] at hv
  have hp1_ne : p1 ≠ 0 := by
    intro h
    have hv := congrArg (fun T : A ↦ (T e1).ofLp 1) h
    change (p1 e1).ofLp 1 = 0 at hv
    rw [show p1 e1 = ⟪e1, e1⟫_ℂ • e1 from rfl, he11, one_smul] at hv
    simp [e1] at hv
  have hp0_sa : star p0 = p0 := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact InnerProductSpace.adjoint_rankOne e0 e0
  have hp1_sa : star p1 = p1 := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact InnerProductSpace.adjoint_rankOne e1 e1
  have hp0_idem : p0 * p0 = p0 := by
    ext v i
    change (p0 (p0 v)).ofLp i = (p0 v).ofLp i
    rw [show p0 v = ⟪e0, v⟫_ℂ • e0 from rfl, map_smul, show p0 e0 = ⟪e0, e0⟫_ℂ • e0 from rfl,
      he00, one_smul]
  have hp1_idem : p1 * p1 = p1 := by
    ext v i
    change (p1 (p1 v)).ofLp i = (p1 v).ofLp i
    rw [show p1 v = ⟪e1, v⟫_ℂ • e1 from rfl, map_smul, show p1 e1 = ⟪e1, e1⟫_ℂ • e1 from rfl,
      he11, one_smul]
  have hp01_sum : p0 + p1 = 1 := by
    ext v i
    have h0v : ⟪e0, v⟫_ℂ = v.ofLp 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [e0]
    have h1v : ⟪e1, v⟫_ℂ = v.ofLp 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [e1]
    change (p0 v + p1 v).ofLp i = v.ofLp i
    rw [PiLp.add_apply, show p0 v = ⟪e0, v⟫_ℂ • e0 from rfl,
      show p1 v = ⟪e1, v⟫_ℂ • e1 from rfl, h0v, h1v]
    fin_cases i
    · change (v.ofLp 0 • ![1, 0]) 0 + (v.ofLp 1 • ![0, 1]) 0 = v.ofLp 0
      simp
    · change (v.ofLp 0 • ![1, 0]) 1 + (v.ofLp 1 • ![0, 1]) 1 = v.ofLp 1
      simp
  have hp0_norm : ‖p0‖ = 1 := norm_eq_one_of_isProj hp0_ne hp0_sa hp0_idem
  have hp1_norm : ‖p1‖ = 1 := norm_eq_one_of_isProj hp1_ne hp1_sa hp1_idem
  let fn : Bool → A := fun b ↦ if b then p0 else p1
  have hmem : MemLp fn 2 μ := by
    rw [memLp_two_iff_integrable_sq_norm (StronglyMeasurable.of_discrete.aestronglyMeasurable)]
    exact Integrable.of_finite
  let f : Lp A 2 μ := hmem.toLp fn
  have hnorm_ofLp : ‖ofLpCLM A A μ f‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ofLpCLM_apply,
      PaperLib.CStarModule.norm_coeCLM,
      WithCStarModuleLp.norm_sq_eq, WithCStarModuleLp.inner_def]
    have hint : ∫ b : Bool, ⟪f b, f b⟫_A ∂μ = (1 : A) := by
      have hcon : (fun b : Bool ↦ ⟪f b, f b⟫_A) = fun b ↦ ⟪fn b, fn b⟫_A := by
        funext b
        have hb : f b = fn b := by
          have h : ∀ᵐ ω ∂μ, (⇑f : Bool → A) ω = fn ω := hmem.coeFn_toLp
          rw [ae_iff] at h
          by_contra hne
          have hmem_b : b ∈ {ω | ¬ (⇑f : Bool → A) ω = fn ω} := hne
          have hle := measure_mono (Set.singleton_subset_iff.mpr hmem_b) (μ := μ)
          rw [h, Measure.count_singleton] at hle
          norm_num at hle
        rw [hb]
      rw [hcon, integral_fintype (μ := μ) Integrable.of_finite]
      simp [μ, Measure.real, fn, WithCStarModule.inner_def, hp0_sa, hp1_sa, hp0_idem, hp1_idem,
        hp01_sum]
    rw [hint, norm_one]
  have hnorm_f : ‖f‖ = √2 := by
    rw [Lp.norm_toLp, eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top
      StronglyMeasurable.of_discrete.aestronglyMeasurable, eLpNorm']
    have h2r : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hfn_norm : ∀ b : Bool, ‖fn b‖ₑ = 1 := fun b ↦ by
      cases b
      · simp [fn, eNorm_eq_nnNorm, ← NNReal.coe_inj, hp1_norm]
      · simp [fn, eNorm_eq_nnNorm, ← NNReal.coe_inj, hp0_norm]
    have hl : ∫⁻ b : Bool, ‖fn b‖ₑ ^ (2 : ℝ) ∂μ = 2 := by
      rw [lintegral_fintype]
      simp [μ, hfn_norm]
    rw [h2r, hl, ← ENNReal.toReal_rpow, ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow]
  exact ⟨f, hnorm_ofLp, hnorm_f, by
    rw [hnorm_ofLp, hnorm_f]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)⟩

/-- Non-vacuity witness for `analysisAdjointable`: the identity operator family on `Bool` with
counting measure produces a bounded `AdjointableMap ℂ ℂ (L2CStarModule ℂ ℂ Measure.count)` whose
frame operator equals `2 • 1`. -/
theorem analysisAdjointable_bool_witness :
    let μ : Measure Bool := Measure.count
    ∃ R : AdjointableMap ℂ ℂ (L2CStarModule ℂ ℂ μ),
      R.symm.comp R = (2 : ℂ) • (1 : AdjointableEnd ℂ ℂ) ∧ ‖R‖ ≤ √2 := by
  let μ : Measure Bool := Measure.count
  let T : Bool → AdjointableEnd ℂ ℂ := fun _ ↦ 1
  have hTm : ∀ x : ℂ, AEStronglyMeasurable (fun ω ↦ T ω x) μ :=
    fun _ ↦ aestronglyMeasurable_const
  have hTint : ∀ x : ℂ, Integrable (fun ω ↦ ⟪T ω x, T ω x⟫_ℂ) μ :=
    fun _ ↦ Integrable.of_finite
  have hμ : μ.real Set.univ = 2 := by rw [Measure.real, Measure.count_univ]; simp
  have hBessel : ∀ x : ℂ, ∫ ω : Bool, ⟪T ω x, T ω x⟫_ℂ ∂μ ≤ (2 : ℝ) • ⟪x, x⟫_ℂ := fun x ↦ by
    dsimp only [T]
    rw [integral_const, hμ]
    simp [Complex.real_smul]
  have hTadj : ∀ y : ℂ, AEStronglyMeasurable (fun ω ↦ (T ω).adjoint y) μ :=
    fun _ ↦ aestronglyMeasurable_const
  let R := analysisAdjointable μ T 2 (by norm_num) hTm hTint hBessel hTadj
  refine ⟨R, ?_, norm_analysisAdjointable_le μ T 2 (by norm_num) hTm hTint hBessel hTadj⟩
  ext x
  have hframe := frameOp_apply_eq_integral μ T 2 (by norm_num) hTm hTint hBessel hTadj
    (x := x) Integrable.of_finite
  change (R.symm.comp R) x = ((2 : ℂ) • (1 : AdjointableEnd ℂ ℂ)) x
  rw [hframe]
  dsimp only [T]
  rw [integral_const, hμ]
  simp [Complex.real_smul]

end Witnesses

end CStarModule
