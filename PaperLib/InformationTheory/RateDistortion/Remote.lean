module

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Rate-Distortion Functions, Remote Block Codes, Scalar Quantizers, and Reverse Water-Filling

Foundational definitions and analytical properties for direct and remote rate-distortion theory,
operational block codes, scalar quantizers, and Gaussian reverse water-filling:

1. Information rate-distortion `infoRateDistortion` and distortion-rate `infoDistortionRate`.
2. Remote joint law `remoteJointMeasure`, remote information rate-distortion
   `remoteInfoRateDistortion`, and remote distortion-rate `remoteInfoDistortionRate`.
3. Operational block rate-distortion codes `RateDistortionCode`, average block distortions
   (`avgBlockDistortion`, `remoteAvgBlockDistortion`), achievable rate-distortion pairs
   `IsAchievableRemoteRD`, and operational remote functions (`remoteOpRateDistortion`,
   `remoteOpDistortionRate`).
4. Uniform real and complex scalar quantizers (`uniformScalarQuantizer`, `complexScalarQuantizer`),
   Borel measurability, zero-step identities, and worst-case quantization error bounds.
5. Reverse water-filling functions (`reverseWaterfillRate`, `reverseWaterfillDist`,
   `reverseWaterfillLevel`, `gaussianRateDistortion`, `gaussianDistortionRate`), continuity,
   monotonicity/antitonicity, unique intermediate-value inversion, inverse identities on
   $(0, \sum_i \lambda_i]$ and $[0, \infty)$, and high-rate / small-distortion closed forms.

## Main declarations

- `InformationTheory.infoRateDistortion`, `InformationTheory.infoDistortionRate`,
  `InformationTheory.infoRateDistortion_anti`, `InformationTheory.infoDistortionRate_anti`,
  `InformationTheory.infoDistortionRate_nonneg`.
- `InformationTheory.remoteJointMeasure`, `InformationTheory.remoteInfoRateDistortion`,
  `InformationTheory.remoteInfoDistortionRate`, `InformationTheory.remoteInfoRateDistortion_anti`,
  `InformationTheory.remoteInfoDistortionRate_anti`.
- `InformationTheory.RateDistortionCode`, `InformationTheory.avgBlockDistortion`,
  `InformationTheory.remoteAvgBlockDistortion`, `InformationTheory.IsAchievableRemoteRD`,
  `InformationTheory.remoteOpRateDistortion`, `InformationTheory.remoteOpDistortionRate`,
  `InformationTheory.remoteOpRateDistortion_nonneg`,
  `InformationTheory.remoteOpDistortionRate_nonneg`.
- `InformationTheory.uniformScalarQuantizer`, `InformationTheory.complexScalarQuantizer`,
  `InformationTheory.measurable_uniformScalarQuantizer`,
  `InformationTheory.measurable_complexScalarQuantizer`,
  `InformationTheory.abs_uniformScalarQuantizer_sub_le`.
- `InformationTheory.reverseWaterfillRate`, `InformationTheory.reverseWaterfillDist`,
  `InformationTheory.reverseWaterfillLevel`, `InformationTheory.gaussianRateDistortion`,
  `InformationTheory.gaussianDistortionRate`,
  `InformationTheory.existsUnique_reverseWaterfillDist_eq`,
  `InformationTheory.reverseWaterfillDist_reverseWaterfillLevel`,
  `InformationTheory.existsUnique_reverseWaterfillRate_eq`,
  `InformationTheory.gaussianDistortionRate_gaussianRateDistortion`,
  `InformationTheory.gaussianRateDistortion_gaussianDistortionRate`,
  `InformationTheory.gaussianDistortionRate_of_sum_logb_le`.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

noncomputable section

namespace InformationTheory

/-! ### Direct information rate-distortion and distortion-rate functions -/

section DirectRateDistortion
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The **information rate-distortion function** $R(D)$ of $(P, d)$. -/
def infoRateDistortion (P : Measure α) (d : α → β → ℝ) (D : ℝ) : ℝ≥0∞ :=
  sInf { r : ℝ≥0∞ | ∃ ρ : Measure (α × β), IsProbabilityMeasure ρ ∧ ρ.fst = P ∧
    Integrable (fun z ↦ d z.1 z.2) ρ ∧ (∫ z, d z.1 z.2 ∂ρ) ≤ D ∧ r = mutualInfo ρ }

/-- Definitional unfolding of `InformationTheory.infoRateDistortion`. -/
lemma infoRateDistortion_def (P : Measure α) (d : α → β → ℝ) (D : ℝ) :
    infoRateDistortion P d D =
      sInf { r : ℝ≥0∞ | ∃ ρ : Measure (α × β), IsProbabilityMeasure ρ ∧ ρ.fst = P ∧
        Integrable (fun z ↦ d z.1 z.2) ρ ∧ (∫ z, d z.1 z.2 ∂ρ) ≤ D ∧ r = mutualInfo ρ } := rfl

/-- The **information distortion-rate function** $D(R)$ of $(P, d)$. -/
def infoDistortionRate (P : Measure α) (d : α → β → ℝ) (R : ℝ) : ℝ :=
  sInf { D : ℝ | ∃ ρ : Measure (α × β), IsProbabilityMeasure ρ ∧ ρ.fst = P ∧
    Integrable (fun z ↦ d z.1 z.2) ρ ∧ mutualInfo ρ ≤ ENNReal.ofReal R ∧
    D = ∫ z, d z.1 z.2 ∂ρ }

/-- Definitional unfolding of `InformationTheory.infoDistortionRate`. -/
lemma infoDistortionRate_def (P : Measure α) (d : α → β → ℝ) (R : ℝ) :
    infoDistortionRate P d R =
      sInf { D : ℝ | ∃ ρ : Measure (α × β), IsProbabilityMeasure ρ ∧ ρ.fst = P ∧
        Integrable (fun z ↦ d z.1 z.2) ρ ∧ mutualInfo ρ ≤ ENNReal.ofReal R ∧
        D = ∫ z, d z.1 z.2 ∂ρ } := rfl

/-- `infoRateDistortion P d` is antitone in the distortion threshold `D`. -/
theorem infoRateDistortion_anti (P : Measure α) (d : α → β → ℝ) {D₁ D₂ : ℝ} (hD : D₁ ≤ D₂) :
    infoRateDistortion P d D₂ ≤ infoRateDistortion P d D₁ :=
  sInf_le_sInf fun _ ⟨ρ, hρ, hfst, hint, hle, h_eq⟩ ↦ ⟨ρ, hρ, hfst, hint, hle.trans hD, h_eq⟩

/-- `infoDistortionRate P d` is antitone in `R` when feasible at `R₁` and bounded below at `R₂`.
-/
theorem infoDistortionRate_anti {P : Measure α} {d : α → β → ℝ} {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂)
    (hne : ∃ ρ : Measure (α × β), IsProbabilityMeasure ρ ∧ ρ.fst = P ∧
      Integrable (fun z ↦ d z.1 z.2) ρ ∧ mutualInfo ρ ≤ ENNReal.ofReal R₁)
    (hbdd : BddBelow { D : ℝ | ∃ ρ : Measure (α × β), IsProbabilityMeasure ρ ∧ ρ.fst = P ∧
      Integrable (fun z ↦ d z.1 z.2) ρ ∧ mutualInfo ρ ≤ ENNReal.ofReal R₂ ∧
      D = ∫ z, d z.1 z.2 ∂ρ }) :
    infoDistortionRate P d R₂ ≤ infoDistortionRate P d R₁ := by
  obtain ⟨ρ, hρ, hfst, hint, hmi⟩ := hne
  refine csInf_le_csInf hbdd ⟨∫ z, d z.1 z.2 ∂ρ, ρ, hρ, hfst, hint, hmi, rfl⟩ ?_
  rintro D ⟨σ, hσ, hσfst, hσint, hσmi, rfl⟩
  exact ⟨σ, hσ, hσfst, hσint, hσmi.trans (ENNReal.ofReal_le_ofReal hR), rfl⟩

private lemma integrable_prod_dirac_of_singleton {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (P : Measure X) [SFinite P] {f : X → Y → ℝ} {y₀ : Y}
    (hy₀ : MeasurableSet ({y₀} : Set Y)) (hf : Integrable (fun x ↦ f x y₀) P) :
    Integrable (fun z : X × Y ↦ f z.1 z.2) (P.prod (Measure.dirac y₀)) := by
  rw [Measure.prod_dirac y₀]
  let φ : X → X × Y := fun x ↦ (x, y₀)
  have hφ : Measurable φ := measurable_id.prodMk measurable_const
  refine (integrable_map_measure ?_ hφ.aemeasurable).mpr hf
  obtain ⟨g₀, hg₀_sm, hg₀_ae⟩ := hf.aestronglyMeasurable
  refine ⟨fun z ↦ g₀ z.1, hg₀_sm.comp_measurable measurable_fst, ?_⟩
  let N : Set X := toMeasurable P {x | f x y₀ ≠ g₀ x}
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : P N = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp hg₀_ae
  have hSc : (P.map φ) (Nᶜ ×ˢ ({y₀} : Set Y))ᶜ = 0 := by
    rw [Measure.map_apply hφ (hNm.compl.prod hy₀).compl]
    have hpre : φ ⁻¹' (Nᶜ ×ˢ ({y₀} : Set Y))ᶜ = N := by ext x; simp [φ]
    rw [hpre, hN0]
  rw [EventuallyEq, ae_iff]
  refine measure_mono_null (fun z hz ↦ ?_) hSc
  rintro ⟨hz1, hz2⟩
  rw [mem_singleton_iff] at hz2
  have heq : f z.1 y₀ = g₀ z.1 := by_contradiction fun h ↦ hz1 (subset_toMeasurable _ _ h)
  exact hz (by simp [hz2, heq])

private lemma integrable_prod_dirac_of_measurable {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (P : Measure X) [SFinite P] {f : X → Y → ℝ}
    (hf_meas : Measurable (Function.uncurry f)) {y₀ : Y}
    (hf : Integrable (fun x ↦ f x y₀) P) :
    Integrable (fun z : X × Y ↦ f z.1 z.2) (P.prod (Measure.dirac y₀)) := by
  rw [Measure.prod_dirac y₀]
  exact (integrable_map_measure hf_meas.aestronglyMeasurable
    (measurable_id.prodMk measurable_const).aemeasurable).mpr hf

/-- When `P` is a probability measure, `d ≥ 0`, and some `b₀` has `MeasurableSet {b₀}` and
`P`-integrable `d · b₀`, `infoDistortionRate P d` is antitone on `ℝ`. -/
theorem infoDistortionRate_anti_of_nonneg {P : Measure α} [IsProbabilityMeasure P]
    {d : α → β → ℝ} (hd : ∀ x y, 0 ≤ d x y) {b₀ : β}
    (hb₀_meas : MeasurableSet ({b₀} : Set β)) (hb₀ : Integrable (fun x ↦ d x b₀) P)
    {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) : infoDistortionRate P d R₂ ≤ infoDistortionRate P d R₁ := by
  refine infoDistortionRate_anti hR ⟨P.prod (Measure.dirac b₀), inferInstance, by simp,
    integrable_prod_dirac_of_singleton P hb₀_meas hb₀, by simp⟩ ⟨0, ?_⟩
  rintro _ ⟨ρ, _, _, _, _, h_eq⟩; subst h_eq; exact integral_nonneg fun z ↦ hd z.1 z.2

/-- Measurable-distortion variant of `infoDistortionRate_anti_of_nonneg`. -/
theorem infoDistortionRate_anti_of_measurable_nonneg {P : Measure α} [IsProbabilityMeasure P]
    {d : α → β → ℝ} (hd_meas : Measurable (Function.uncurry d)) (hd : ∀ x y, 0 ≤ d x y)
    {b₀ : β} (hb₀ : Integrable (fun x ↦ d x b₀) P) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    infoDistortionRate P d R₂ ≤ infoDistortionRate P d R₁ := by
  refine infoDistortionRate_anti hR ⟨P.prod (Measure.dirac b₀), inferInstance, by simp,
    integrable_prod_dirac_of_measurable P hd_meas hb₀, by simp⟩ ⟨0, ?_⟩
  rintro _ ⟨ρ, _, _, _, _, h_eq⟩; subst h_eq; exact integral_nonneg fun z ↦ hd z.1 z.2

/-- When `d ≥ 0` everywhere, `infoDistortionRate P d R` is nonnegative for every `R : ℝ`. -/
theorem infoDistortionRate_nonneg (P : Measure α) {d : α → β → ℝ} (hd : ∀ x y, 0 ≤ d x y)
    (R : ℝ) : 0 ≤ infoDistortionRate P d R := by
  rw [infoDistortionRate_def]
  set S : Set ℝ := { D : ℝ | ∃ ρ : Measure (α × β), IsProbabilityMeasure ρ ∧ ρ.fst = P ∧
    Integrable (fun z ↦ d z.1 z.2) ρ ∧ mutualInfo ρ ≤ ENNReal.ofReal R ∧ D = ∫ z, d z.1 z.2 ∂ρ }
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Real.sInf_empty]
  · refine le_csInf hS ?_
    rintro _ ⟨ρ, _, _, _, _, h_eq⟩; subst h_eq; exact integral_nonneg fun z ↦ hd z.1 z.2
end DirectRateDistortion

/-! ### Remote joint laws and remote rate-distortion / distortion-rate functions -/

section RemoteRateDistortion
variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- The **remote joint measure** $P \otimes (\kappa \circ \mathrm{snd})$ on
$(\alpha \times \gamma) \times \beta$. -/
def remoteJointMeasure (P : Measure (α × γ)) (κ : ProbabilityTheory.Kernel γ β) :
    Measure ((α × γ) × β) := P ⊗ₘ (κ.comap Prod.snd measurable_snd)

/-- Definitional unfolding of `InformationTheory.remoteJointMeasure`. -/
lemma remoteJointMeasure_def (P : Measure (α × γ)) (κ : ProbabilityTheory.Kernel γ β) :
    remoteJointMeasure P κ = P ⊗ₘ (κ.comap Prod.snd measurable_snd) := rfl

/-- `remoteJointMeasure P κ` is a probability measure whenever `P` and `κ` are normalized. -/
instance isProbabilityMeasure_remoteJointMeasure (P : Measure (α × γ)) [IsProbabilityMeasure P]
    (κ : ProbabilityTheory.Kernel γ β) [IsMarkovKernel κ] :
    IsProbabilityMeasure (remoteJointMeasure P κ) := by
  rw [remoteJointMeasure_def]; infer_instance

/-- The first marginal of `remoteJointMeasure P κ` is `P`. -/
@[simp] lemma fst_remoteJointMeasure (P : Measure (α × γ)) [SFinite P]
    (κ : ProbabilityTheory.Kernel γ β) [IsMarkovKernel κ] :
    (remoteJointMeasure P κ).fst = P := by rw [remoteJointMeasure_def, Measure.fst_compProd]

/-- For a constant kernel `Kernel.const γ ν`, `remoteJointMeasure P (Kernel.const γ ν) = P.prod ν`.
-/
@[simp] lemma remoteJointMeasure_const (P : Measure (α × γ)) [SFinite P] (ν : Measure β)
    [SFinite ν] : remoteJointMeasure P (ProbabilityTheory.Kernel.const γ ν) = P.prod ν := by
  have hconst : (ProbabilityTheory.Kernel.const γ ν).comap Prod.snd measurable_snd =
      ProbabilityTheory.Kernel.const (α × γ) ν := by ext x s hs; rfl
  rw [remoteJointMeasure_def, hconst, Measure.compProd_const]

/-- The **remote information rate-distortion function** $R_{\mathrm{rem}}(D)$. -/
def remoteInfoRateDistortion (P : Measure (α × γ)) (d : α → β → ℝ) (D : ℝ) : ℝ≥0∞ :=
  sInf { r : ℝ≥0∞ | ∃ κ : ProbabilityTheory.Kernel γ β, IsMarkovKernel κ ∧
    Integrable (fun z : (α × γ) × β ↦ d z.1.1 z.2) (remoteJointMeasure P κ) ∧
    (∫ z : (α × γ) × β, d z.1.1 z.2 ∂(remoteJointMeasure P κ)) ≤ D ∧
    r = mutualInfo (P.snd ⊗ₘ κ) }

/-- Definitional unfolding of `InformationTheory.remoteInfoRateDistortion`. -/
lemma remoteInfoRateDistortion_def (P : Measure (α × γ)) (d : α → β → ℝ) (D : ℝ) :
    remoteInfoRateDistortion P d D =
      sInf { r : ℝ≥0∞ | ∃ κ : ProbabilityTheory.Kernel γ β, IsMarkovKernel κ ∧
        Integrable (fun z : (α × γ) × β ↦ d z.1.1 z.2) (remoteJointMeasure P κ) ∧
        (∫ z : (α × γ) × β, d z.1.1 z.2 ∂(remoteJointMeasure P κ)) ≤ D ∧
        r = mutualInfo (P.snd ⊗ₘ κ) } := rfl

/-- The **remote information distortion-rate function** $D_{\mathrm{rem}}(R)$. -/
def remoteInfoDistortionRate (P : Measure (α × γ)) (d : α → β → ℝ) (R : ℝ) : ℝ :=
  sInf { D : ℝ | ∃ κ : ProbabilityTheory.Kernel γ β, IsMarkovKernel κ ∧
    Integrable (fun z : (α × γ) × β ↦ d z.1.1 z.2) (remoteJointMeasure P κ) ∧
    mutualInfo (P.snd ⊗ₘ κ) ≤ ENNReal.ofReal R ∧
    D = ∫ z : (α × γ) × β, d z.1.1 z.2 ∂(remoteJointMeasure P κ) }

/-- Definitional unfolding of `InformationTheory.remoteInfoDistortionRate`. -/
lemma remoteInfoDistortionRate_def (P : Measure (α × γ)) (d : α → β → ℝ) (R : ℝ) :
    remoteInfoDistortionRate P d R =
      sInf { D : ℝ | ∃ κ : ProbabilityTheory.Kernel γ β, IsMarkovKernel κ ∧
        Integrable (fun z : (α × γ) × β ↦ d z.1.1 z.2) (remoteJointMeasure P κ) ∧
        mutualInfo (P.snd ⊗ₘ κ) ≤ ENNReal.ofReal R ∧
        D = ∫ z : (α × γ) × β, d z.1.1 z.2 ∂(remoteJointMeasure P κ) } := rfl

/-- `remoteInfoRateDistortion P d` is antitone in the distortion threshold `D`. -/
theorem remoteInfoRateDistortion_anti (P : Measure (α × γ)) (d : α → β → ℝ) {D₁ D₂ : ℝ}
    (hD : D₁ ≤ D₂) : remoteInfoRateDistortion P d D₂ ≤ remoteInfoRateDistortion P d D₁ :=
  sInf_le_sInf fun _ ⟨κ, hκ, hint, hle, h_eq⟩ ↦ ⟨κ, hκ, hint, hle.trans hD, h_eq⟩

/-- `remoteInfoDistortionRate P d` is antitone in `R` when feasible at `R₁` and bounded below at
`R₂`. -/
theorem remoteInfoDistortionRate_anti {P : Measure (α × γ)} {d : α → β → ℝ} {R₁ R₂ : ℝ}
    (hR : R₁ ≤ R₂)
    (hne : ∃ κ : ProbabilityTheory.Kernel γ β, IsMarkovKernel κ ∧
      Integrable (fun z : (α × γ) × β ↦ d z.1.1 z.2) (remoteJointMeasure P κ) ∧
      mutualInfo (P.snd ⊗ₘ κ) ≤ ENNReal.ofReal R₁)
    (hbdd : BddBelow { D : ℝ | ∃ κ : ProbabilityTheory.Kernel γ β, IsMarkovKernel κ ∧
      Integrable (fun z : (α × γ) × β ↦ d z.1.1 z.2) (remoteJointMeasure P κ) ∧
      mutualInfo (P.snd ⊗ₘ κ) ≤ ENNReal.ofReal R₂ ∧
      D = ∫ z : (α × γ) × β, d z.1.1 z.2 ∂(remoteJointMeasure P κ) }) :
    remoteInfoDistortionRate P d R₂ ≤ remoteInfoDistortionRate P d R₁ := by
  obtain ⟨κ, hκ, hint, hmi⟩ := hne
  refine csInf_le_csInf hbdd
    ⟨∫ z : (α × γ) × β, d z.1.1 z.2 ∂(remoteJointMeasure P κ), κ, hκ, hint, hmi, rfl⟩ ?_
  rintro D ⟨η, hη, hηint, hηmi, rfl⟩
  exact ⟨η, hη, hηint, hηmi.trans (ENNReal.ofReal_le_ofReal hR), rfl⟩

/-- When `P` is a probability measure, `d ≥ 0`, and some `b₀` has `MeasurableSet {b₀}` and
`P`-integrable `d ·.1 b₀`, `remoteInfoDistortionRate P d` is antitone on `ℝ`. -/
theorem remoteInfoDistortionRate_anti_of_nonneg {P : Measure (α × γ)} [IsProbabilityMeasure P]
    {d : α → β → ℝ} (hd : ∀ x y, 0 ≤ d x y) {b₀ : β}
    (hb₀_meas : MeasurableSet ({b₀} : Set β)) (hb₀ : Integrable (fun z : α × γ ↦ d z.1 b₀) P)
    {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    remoteInfoDistortionRate P d R₂ ≤ remoteInfoDistortionRate P d R₁ := by
  let κ₀ : ProbabilityTheory.Kernel γ β := ProbabilityTheory.Kernel.const γ (Measure.dirac b₀)
  refine remoteInfoDistortionRate_anti hR ⟨κ₀, inferInstance, ?_, ?_⟩ ⟨0, ?_⟩
  · rw [remoteJointMeasure_const]; exact integrable_prod_dirac_of_singleton P hb₀_meas hb₀
  · simp [κ₀]
  · rintro _ ⟨κ, _, _, _, h_eq⟩; subst h_eq; exact integral_nonneg fun z ↦ hd z.1.1 z.2

/-- Measurable-distortion variant of `remoteInfoDistortionRate_anti_of_nonneg`. -/
theorem remoteInfoDistortionRate_anti_of_measurable_nonneg {P : Measure (α × γ)}
    [IsProbabilityMeasure P] {d : α → β → ℝ} (hd_meas : Measurable (Function.uncurry d))
    (hd : ∀ x y, 0 ≤ d x y) {b₀ : β} (hb₀ : Integrable (fun z : α × γ ↦ d z.1 b₀) P)
    {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    remoteInfoDistortionRate P d R₂ ≤ remoteInfoDistortionRate P d R₁ := by
  let κ₀ : ProbabilityTheory.Kernel γ β := ProbabilityTheory.Kernel.const γ (Measure.dirac b₀)
  refine remoteInfoDistortionRate_anti hR ⟨κ₀, inferInstance, ?_, ?_⟩ ⟨0, ?_⟩
  · rw [remoteJointMeasure_const]
    exact integrable_prod_dirac_of_measurable (f := fun (z : α × γ) (y : β) ↦ d z.1 y) P
      (hd_meas.comp (measurable_fst.comp measurable_fst |>.prodMk measurable_snd)) hb₀
  · simp [κ₀]
  · rintro _ ⟨κ, _, _, _, h_eq⟩; subst h_eq; exact integral_nonneg fun z ↦ hd z.1.1 z.2

/-- When `d ≥ 0` everywhere, `remoteInfoDistortionRate P d R` is nonnegative for every `R : ℝ`. -/
theorem remoteInfoDistortionRate_nonneg (P : Measure (α × γ)) {d : α → β → ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (R : ℝ) : 0 ≤ remoteInfoDistortionRate P d R := by
  rw [remoteInfoDistortionRate_def]
  set S : Set ℝ := { D : ℝ | ∃ κ : ProbabilityTheory.Kernel γ β, IsMarkovKernel κ ∧
    Integrable (fun z : (α × γ) × β ↦ d z.1.1 z.2) (remoteJointMeasure P κ) ∧
    mutualInfo (P.snd ⊗ₘ κ) ≤ ENNReal.ofReal R ∧
    D = ∫ z : (α × γ) × β, d z.1.1 z.2 ∂(remoteJointMeasure P κ) }
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Real.sInf_empty]
  · refine le_csInf hS ?_
    rintro _ ⟨κ, _, _, _, h_eq⟩; subst h_eq; exact integral_nonneg fun z ↦ hd z.1.1 z.2
end RemoteRateDistortion

/-! ### Operational block rate-distortion codes and achievable rate-distortion pairs -/

section OperationalRateDistortion
/-- A deterministic $(S, M)$ block rate-distortion code from $\alpha$ to $\beta$. -/
@[ext]
structure RateDistortionCode (α β : Type*) [MeasurableSpace α] (S M : ℕ) where
  /-- Block encoder mapping length-`S` blocks in `α` to codebook indices in `Fin M`. -/
  encoder : (Fin S → α) → Fin M
  /-- Block decoder mapping codebook indices in `Fin M` to reconstruction blocks in `β`. -/
  decoder : Fin M → (Fin S → β)
  /-- Measurability of the block encoder. -/
  measurable_encoder : Measurable encoder
attribute [fun_prop] RateDistortionCode.measurable_encoder

/-- Per-letter average block distortion of a direct rate-distortion code `C` under $P^{\otimes S}$.
-/
def avgBlockDistortion {α β : Type*} [MeasurableSpace α] {S M : ℕ}
    (P : Measure α) (d : α → β → ℝ) (C : RateDistortionCode α β S M) : ℝ :=
  ∫ x : Fin S → α, (∑ i : Fin S, d (x i) (C.decoder (C.encoder x) i)) / (S : ℝ)
    ∂(Measure.pi fun _ : Fin S ↦ P)

/-- Definitional unfolding of `InformationTheory.avgBlockDistortion`. -/
lemma avgBlockDistortion_def {α β : Type*} [MeasurableSpace α] {S M : ℕ}
    (P : Measure α) (d : α → β → ℝ) (C : RateDistortionCode α β S M) :
    avgBlockDistortion P d C =
      ∫ x : Fin S → α, (∑ i : Fin S, d (x i) (C.decoder (C.encoder x) i)) / (S : ℝ)
        ∂(Measure.pi fun _ : Fin S ↦ P) := rfl

/-- Per-letter average block distortion of a remote rate-distortion code `C` observing the second
coordinate $\gamma^S$ under $P^{\otimes S}$ on $(\alpha \times \gamma)^S$. -/
def remoteAvgBlockDistortion {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {S M : ℕ} (P : Measure (α × γ)) (d : α → β → ℝ) (C : RateDistortionCode γ β S M) : ℝ :=
  ∫ z : Fin S → α × γ,
    (∑ i : Fin S, d (z i).1 (C.decoder (C.encoder fun j ↦ (z j).2) i)) / (S : ℝ)
    ∂(Measure.pi fun _ : Fin S ↦ P)

/-- Definitional unfolding of `InformationTheory.remoteAvgBlockDistortion`. -/
lemma remoteAvgBlockDistortion_def {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {S M : ℕ} (P : Measure (α × γ)) (d : α → β → ℝ) (C : RateDistortionCode γ β S M) :
    remoteAvgBlockDistortion P d C =
      ∫ z : Fin S → α × γ,
        (∑ i : Fin S, d (z i).1 (C.decoder (C.encoder fun j ↦ (z j).2) i)) / (S : ℝ)
        ∂(Measure.pi fun _ : Fin S ↦ P) := rfl

/-- When `d ≥ 0` everywhere, `avgBlockDistortion P d C` is nonnegative. -/
theorem avgBlockDistortion_nonneg {α β : Type*} [MeasurableSpace α] {S M : ℕ}
    (P : Measure α) {d : α → β → ℝ} (hd : ∀ x y, 0 ≤ d x y)
    (C : RateDistortionCode α β S M) : 0 ≤ avgBlockDistortion P d C :=
  integral_nonneg fun _ ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦ hd _ _) (Nat.cast_nonneg S)

/-- When `d ≥ 0` everywhere, `remoteAvgBlockDistortion P d C` is nonnegative. -/
theorem remoteAvgBlockDistortion_nonneg {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {S M : ℕ} (P : Measure (α × γ)) {d : α → β → ℝ} (hd : ∀ x y, 0 ≤ d x y)
    (C : RateDistortionCode γ β S M) : 0 ≤ remoteAvgBlockDistortion P d C :=
  integral_nonneg fun _ ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦ hd _ _) (Nat.cast_nonneg S)

/-- Operational achievability of a remote rate-distortion pair `(R, D)` (with rate `R` in bits per
source symbol) for `(P, d)`: there exists a sequence of deterministic `(S, M S)` remote block codes
with `1 ≤ M S` and `log₂ (M S) / S ≤ R` (for `S ≥ 1`) whose per-letter block distortion is
eventually `P^{\otimes S}`-integrable and eventually at most `D + ε` for every `ε > 0`. -/
def IsAchievableRemoteRD {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (P : Measure (α × γ)) (d : α → β → ℝ) (R D : ℝ) : Prop :=
  0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ S, RateDistortionCode γ β S (M S)),
    (∀ S, 1 ≤ S → 1 ≤ M S ∧ Real.logb 2 (M S) / (S : ℝ) ≤ R) ∧
      ∀ ε > 0, ∀ᶠ S in Filter.atTop,
        Integrable
          (fun z : Fin S → α × γ ↦
            (∑ i : Fin S,
              d (z i).1 ((C S).decoder ((C S).encoder fun j ↦ (z j).2) i)) / (S : ℝ))
          (Measure.pi fun _ : Fin S ↦ P) ∧
        remoteAvgBlockDistortion P d (C S) ≤ D + ε

/-- Definitional unfolding of `InformationTheory.IsAchievableRemoteRD`. -/
lemma isAchievableRemoteRD_def {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (P : Measure (α × γ)) (d : α → β → ℝ) (R D : ℝ) :
    IsAchievableRemoteRD P d R D =
      (0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ S, RateDistortionCode γ β S (M S)),
        (∀ S, 1 ≤ S → 1 ≤ M S ∧ Real.logb 2 (M S) / (S : ℝ) ≤ R) ∧
          ∀ ε > 0, ∀ᶠ S in Filter.atTop,
            Integrable
              (fun z : Fin S → α × γ ↦
                (∑ i : Fin S,
                  d (z i).1 ((C S).decoder ((C S).encoder fun j ↦ (z j).2) i)) / (S : ℝ))
              (Measure.pi fun _ : Fin S ↦ P) ∧
            remoteAvgBlockDistortion P d (C S) ≤ D + ε) := rfl

/-- Equivalence characterization of `InformationTheory.IsAchievableRemoteRD`. -/
@[simp, grind =] theorem isAchievableRemoteRD_iff {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace γ] {P : Measure (α × γ)} {d : α → β → ℝ} {R D : ℝ} :
    IsAchievableRemoteRD P d R D ↔
      0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ S, RateDistortionCode γ β S (M S)),
        (∀ S, 1 ≤ S → 1 ≤ M S ∧ Real.logb 2 (M S) / (S : ℝ) ≤ R) ∧
          ∀ ε > 0, ∀ᶠ S in Filter.atTop,
            Integrable
              (fun z : Fin S → α × γ ↦
                (∑ i : Fin S,
                  d (z i).1 ((C S).decoder ((C S).encoder fun j ↦ (z j).2) i)) / (S : ℝ))
              (Measure.pi fun _ : Fin S ↦ P) ∧
            remoteAvgBlockDistortion P d (C S) ≤ D + ε := Iff.rfl

/-- Upward monotonicity of `IsAchievableRemoteRD` in `R`. -/
theorem IsAchievableRemoteRD.mono_rate {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {P : Measure (α × γ)} {d : α → β → ℝ} {R R' D : ℝ}
    (h : IsAchievableRemoteRD P d R D) (hRR' : R ≤ R') : IsAchievableRemoteRD P d R' D := by
  obtain ⟨hR0, M, C, hM, hdist⟩ := h
  exact ⟨hR0.trans hRR', M, C, fun S hS ↦ ⟨(hM S hS).1, (hM S hS).2.trans hRR'⟩, hdist⟩

/-- Upward monotonicity of `IsAchievableRemoteRD` in `D`. -/
theorem IsAchievableRemoteRD.mono_distortion {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace γ] {P : Measure (α × γ)} {d : α → β → ℝ} {R D D' : ℝ}
    (h : IsAchievableRemoteRD P d R D) (hDD' : D ≤ D') : IsAchievableRemoteRD P d R D' := by
  obtain ⟨hR0, M, C, hM, hdist⟩ := h
  refine ⟨hR0, M, C, hM, fun ε hε ↦ ?_⟩
  filter_upwards [hdist ε hε] with S hS
  exact ⟨hS.1, by linarith [hS.2]⟩

/-- Diagonalization criterion for `IsAchievableRemoteRD`. -/
theorem isAchievableRemoteRD_of_forall_pos {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace γ] {P : Measure (α × γ)} {d : α → β → ℝ} {R D : ℝ} (hR0 : 0 ≤ R)
    (h : ∀ ε > 0, ∃ (M : ℕ → ℕ) (C : ∀ S, RateDistortionCode γ β S (M S)),
      (∀ S, 1 ≤ S → 1 ≤ M S ∧ Real.logb 2 (M S) / (S : ℝ) ≤ R) ∧
        ∀ᶠ S in Filter.atTop,
          Integrable
            (fun z : Fin S → α × γ ↦
              (∑ i : Fin S,
                d (z i).1 ((C S).decoder ((C S).encoder fun j ↦ (z j).2) i)) / (S : ℝ))
            (Measure.pi fun _ : Fin S ↦ P) ∧
          remoteAvgBlockDistortion P d (C S) ≤ D + ε) :
    IsAchievableRemoteRD P d R D := by
  classical
  choose M_seq C_seq hM_seq hdist_seq using fun k : ℕ ↦ h (1 / ((k : ℝ) + 1)) (by positivity)
  choose N₀ hN₀ using fun k : ℕ ↦ Filter.eventually_atTop.mp (hdist_seq k)
  let N : ℕ → ℕ := Nat.rec (N₀ 0) (fun k prev ↦ max (N₀ (k + 1)) (prev + 1))
  have hN_ge : ∀ k, N₀ k ≤ N k := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_left _ _
  have hN_strictMono : StrictMono N := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (N k)) (le_max_right _ _)
  have hN_gt : ∀ S, ∃ j, S < N j := fun S ↦
    ⟨S + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self S) (hN_strictMono.id_le (S + 1))⟩
  let p : ℕ → ℕ := fun S ↦ @Nat.find (fun j ↦ S < N j) (Classical.decPred _) (hN_gt S)
  have hp_spec : ∀ S, S < N (p S) := fun S ↦
    @Nat.find_spec (fun j ↦ S < N j) (Classical.decPred _) (hN_gt S)
  have hp_min : ∀ S j, j < p S → N j ≤ S := fun S j hj ↦ not_lt.mp
    (@Nat.find_min (fun j ↦ S < N j) (Classical.decPred _) (hN_gt S) j hj)
  let idx : ℕ → ℕ := fun S ↦ p S - 1
  let M : ℕ → ℕ := fun S ↦ M_seq (idx S) S
  let C : ∀ S, RateDistortionCode γ β S (M S) := fun S ↦ C_seq (idx S) S
  refine ⟨hR0, M, C, fun S hS ↦ hM_seq (idx S) S hS, fun ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  refine Filter.eventually_atTop.mpr ⟨N k, fun S hS ↦ ?_⟩
  have hk_lt_p : k < p S := by
    by_contra hle
    exact absurd (hp_spec S)
      (not_lt.mpr ((hN_strictMono.monotone (Nat.le_of_not_lt hle)).trans hS))
  have hp_pos : 0 < p S := Nat.lt_of_le_of_lt (Nat.zero_le k) hk_lt_p
  have hN_idx : N₀ (idx S) ≤ S :=
    (hN_ge (idx S)).trans (hp_min S (idx S) (Nat.sub_lt hp_pos Nat.one_pos))
  have hk_le_idx : k ≤ idx S := Nat.le_sub_one_of_lt hk_lt_p
  have h1 := hN₀ (idx S) S hN_idx
  have h2 : (1 : ℝ) / ((idx S : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by gcongr
  exact ⟨h1.1, by linarith [h1.2]⟩

/-- The **operational remote rate-distortion function** $R_{\mathrm{rem}}^{\mathrm{op}}(D)$. -/
def remoteOpRateDistortion {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (P : Measure (α × γ)) (d : α → β → ℝ) (D : ℝ) : ℝ :=
  sInf { R : ℝ | IsAchievableRemoteRD P d R D }

/-- Definitional unfolding of `InformationTheory.remoteOpRateDistortion`. -/
lemma remoteOpRateDistortion_def {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (P : Measure (α × γ)) (d : α → β → ℝ) (D : ℝ) :
    remoteOpRateDistortion P d D = sInf { R : ℝ | IsAchievableRemoteRD P d R D } := rfl

/-- The **operational remote distortion-rate function** $D_{\mathrm{rem}}^{\mathrm{op}}(R)$. -/
def remoteOpDistortionRate {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (P : Measure (α × γ)) (d : α → β → ℝ) (R : ℝ) : ℝ :=
  sInf { D : ℝ | IsAchievableRemoteRD P d R D }

/-- Definitional unfolding of `InformationTheory.remoteOpDistortionRate`. -/
lemma remoteOpDistortionRate_def {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (P : Measure (α × γ)) (d : α → β → ℝ) (R : ℝ) :
    remoteOpDistortionRate P d R = sInf { D : ℝ | IsAchievableRemoteRD P d R D } := rfl

/-- `remoteOpRateDistortion P d D` is nonnegative for every `D : ℝ`. -/
theorem remoteOpRateDistortion_nonneg {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (P : Measure (α × γ)) (d : α → β → ℝ) (D : ℝ) : 0 ≤ remoteOpRateDistortion P d D := by
  rw [remoteOpRateDistortion_def]
  set S : Set ℝ := { R : ℝ | IsAchievableRemoteRD P d R D }
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Real.sInf_empty]
  · exact le_csInf hS fun _ hR ↦ hR.1

/-- `remoteOpRateDistortion P d` is antitone in `D` whenever nonempty at `D₁`. -/
theorem remoteOpRateDistortion_anti {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (P : Measure (α × γ)) (d : α → β → ℝ) {D₁ D₂ : ℝ} (hD : D₁ ≤ D₂)
    (hne : ∃ R : ℝ, IsAchievableRemoteRD P d R D₁) :
    remoteOpRateDistortion P d D₂ ≤ remoteOpRateDistortion P d D₁ :=
  csInf_le_csInf ⟨0, fun _ hR ↦ hR.1⟩ hne fun _ hR ↦ hR.mono_distortion hD

/-- When `d ≥ 0` everywhere, `remoteOpDistortionRate P d R` is nonnegative for every `R : ℝ`. -/
theorem remoteOpDistortionRate_nonneg {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (P : Measure (α × γ)) {d : α → β → ℝ} (hd : ∀ x y, 0 ≤ d x y) (R : ℝ) :
    0 ≤ remoteOpDistortionRate P d R := by
  rw [remoteOpDistortionRate_def]
  set S : Set ℝ := { D : ℝ | IsAchievableRemoteRD P d R D }
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Real.sInf_empty]
  · refine le_csInf hS fun D hD ↦ ?_
    obtain ⟨_, M, C, _, hdist⟩ := hD
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := (hdist ε hε).exists
    exact (remoteAvgBlockDistortion_nonneg P hd (C n)).trans hn.2

/-- `remoteOpDistortionRate P d` is antitone in `R` when nonempty at `R₁` and bounded below at
`R₂`. -/
theorem remoteOpDistortionRate_anti {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (P : Measure (α × γ)) (d : α → β → ℝ) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂)
    (hne : ∃ D : ℝ, IsAchievableRemoteRD P d R₁ D)
    (hbdd : BddBelow { D : ℝ | IsAchievableRemoteRD P d R₂ D }) :
    remoteOpDistortionRate P d R₂ ≤ remoteOpDistortionRate P d R₁ :=
  csInf_le_csInf hbdd hne fun _ hD ↦ hD.mono_rate hR

/-- When `d ≥ 0` everywhere and `R₁ ≤ R₂` with some distortion achievable at `R₁`,
`remoteOpDistortionRate P d R₂ ≤ remoteOpDistortionRate P d R₁`. -/
theorem remoteOpDistortionRate_anti_of_nonneg {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace γ] (P : Measure (α × γ)) {d : α → β → ℝ} (hd : ∀ x y, 0 ≤ d x y)
    {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) (hne : ∃ D : ℝ, IsAchievableRemoteRD P d R₁ D) :
    remoteOpDistortionRate P d R₂ ≤ remoteOpDistortionRate P d R₁ := by
  refine remoteOpDistortionRate_anti P d hR hne ⟨0, fun D hD ↦ ?_⟩
  obtain ⟨_, M, C, _, hdist⟩ := hD
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := (hdist ε hε).exists
  exact (remoteAvgBlockDistortion_nonneg P hd (C n)).trans hn.2
end OperationalRateDistortion

/-! ### Uniform real and complex scalar quantizers -/

section ScalarQuantizers
/-- The **uniform real scalar quantizer**
$Q_\Delta(x) = \Delta \lfloor x / \Delta + 1/2 \rfloor$. -/
def uniformScalarQuantizer (Δ x : ℝ) : ℝ := Δ * (⌊x / Δ + 1 / 2⌋ : ℝ)

/-- Definitional unfolding of `InformationTheory.uniformScalarQuantizer`. -/
lemma uniformScalarQuantizer_def (Δ x : ℝ) :
    uniformScalarQuantizer Δ x = Δ * (⌊x / Δ + 1 / 2⌋ : ℝ) := rfl

/-- A zero step size collapses `uniformScalarQuantizer` to `0`. -/
@[simp] theorem uniformScalarQuantizer_zero_step (x : ℝ) :
    uniformScalarQuantizer 0 x = 0 := by simp [uniformScalarQuantizer_def]

/-- `uniformScalarQuantizer Δ` fixes `0` for every step size `Δ`. -/
@[simp] theorem uniformScalarQuantizer_zero (Δ : ℝ) : uniformScalarQuantizer Δ 0 = 0 := by
  rw [uniformScalarQuantizer_def, zero_div, zero_add]
  have hfloor : ⌊(1 / 2 : ℝ)⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [hfloor]; simp

/-- `uniformScalarQuantizer Δ` is Borel measurable for every step size `Δ : ℝ`. -/
@[fun_prop] theorem measurable_uniformScalarQuantizer (Δ : ℝ) :
    Measurable (uniformScalarQuantizer Δ) := by unfold uniformScalarQuantizer; fun_prop

/-- Worst-case scalar quantization error bound: `|uniformScalarQuantizer Δ x - x| ≤ Δ / 2` for
`0 < Δ`. -/
theorem abs_uniformScalarQuantizer_sub_le {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) :
    |uniformScalarQuantizer Δ x - x| ≤ Δ / 2 := by
  rw [uniformScalarQuantizer_def]
  have h1 : (⌊x / Δ + 1 / 2⌋ : ℝ) ≤ x / Δ + 1 / 2 := Int.floor_le _
  have h2 : x / Δ + 1 / 2 < (⌊x / Δ + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have habs : |(⌊x / Δ + 1 / 2⌋ : ℝ) - x / Δ| ≤ 1 / 2 :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  calc |Δ * (⌊x / Δ + 1 / 2⌋ : ℝ) - x|
      = |Δ * ((⌊x / Δ + 1 / 2⌋ : ℝ) - x / Δ)| := by rw [mul_sub, mul_div_cancel₀ x hΔ.ne']
    _ = Δ * |(⌊x / Δ + 1 / 2⌋ : ℝ) - x / Δ| := by rw [abs_mul, abs_of_pos hΔ]
    _ ≤ Δ * (1 / 2) := mul_le_mul_of_nonneg_left habs hΔ.le
    _ = Δ / 2 := by ring

/-- The **uniform complex scalar quantizer** $Q_\Delta^{\mathbb{C}}(z) =
Q_\Delta(\mathrm{Re}\, z) + i Q_\Delta(\mathrm{Im}\, z)$. -/
def complexScalarQuantizer (Δ : ℝ) (z : ℂ) : ℂ :=
  ⟨uniformScalarQuantizer Δ z.re, uniformScalarQuantizer Δ z.im⟩

/-- Definitional unfolding of `InformationTheory.complexScalarQuantizer`. -/
lemma complexScalarQuantizer_def (Δ : ℝ) (z : ℂ) :
    complexScalarQuantizer Δ z =
      ⟨uniformScalarQuantizer Δ z.re, uniformScalarQuantizer Δ z.im⟩ := rfl

/-- Real part of `complexScalarQuantizer Δ z`. -/
@[simp] lemma complexScalarQuantizer_re (Δ : ℝ) (z : ℂ) :
    (complexScalarQuantizer Δ z).re = uniformScalarQuantizer Δ z.re := rfl

/-- Imaginary part of `complexScalarQuantizer Δ z`. -/
@[simp] lemma complexScalarQuantizer_im (Δ : ℝ) (z : ℂ) :
    (complexScalarQuantizer Δ z).im = uniformScalarQuantizer Δ z.im := rfl

/-- A zero step size collapses `complexScalarQuantizer` to `0`. -/
@[simp] theorem complexScalarQuantizer_zero_step (z : ℂ) :
    complexScalarQuantizer 0 z = 0 := by apply Complex.ext <;> simp

/-- `complexScalarQuantizer Δ` fixes `0` for every step size `Δ`. -/
@[simp] theorem complexScalarQuantizer_zero (Δ : ℝ) :
    complexScalarQuantizer Δ 0 = 0 := by apply Complex.ext <;> simp

/-- `complexScalarQuantizer Δ` is Borel measurable for every step size `Δ : ℝ`. -/
@[fun_prop] theorem measurable_complexScalarQuantizer (Δ : ℝ) :
    Measurable (complexScalarQuantizer Δ) := by
  have hpair : Measurable fun z : ℂ ↦
      (uniformScalarQuantizer Δ z.re, uniformScalarQuantizer Δ z.im) :=
    ((measurable_uniformScalarQuantizer Δ).comp Complex.continuous_re.measurable).prodMk
      ((measurable_uniformScalarQuantizer Δ).comp Complex.continuous_im.measurable)
  exact Complex.equivRealProdCLM.symm.continuous.measurable.comp hpair

/-- Worst-case complex squared quantization error bound:
`‖complexScalarQuantizer Δ z - z‖ ^ 2 ≤ Δ ^ 2 / 2` for `0 < Δ`. -/
theorem norm_complexScalarQuantizer_sub_sq_le {Δ : ℝ} (hΔ : 0 < Δ) (z : ℂ) :
    ‖complexScalarQuantizer Δ z - z‖ ^ 2 ≤ Δ ^ 2 / 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, complexScalarQuantizer_re, complexScalarQuantizer_im]
  have hre : (uniformScalarQuantizer Δ z.re - z.re) ^ 2 ≤ (Δ / 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_uniformScalarQuantizer_sub_le hΔ z.re) 2
  have him : (uniformScalarQuantizer Δ z.im - z.im) ^ 2 ≤ (Δ / 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_uniformScalarQuantizer_sub_le hΔ z.im) 2
  linarith
end ScalarQuantizers

/-! ### Reverse water-filling functions and Gaussian rate-distortion API -/

section ReverseWaterFilling
/-- The **reverse water-filling rate** $R_{\mathrm{rw}}(\lambda, \gamma) =
\sum_i \max(0, \log_2(\lambda_i / \gamma))$ (in bits). -/
def reverseWaterfillRate {ι : Type*} [Fintype ι] (lam : ι → ℝ) (γ : ℝ) : ℝ :=
  ∑ i : ι, max 0 (Real.logb 2 (lam i / γ))

/-- Definitional unfolding of `InformationTheory.reverseWaterfillRate`. -/
lemma reverseWaterfillRate_def {ι : Type*} [Fintype ι] (lam : ι → ℝ) (γ : ℝ) :
    reverseWaterfillRate lam γ = ∑ i : ι, max 0 (Real.logb 2 (lam i / γ)) := rfl

/-- The **reverse water-filling distortion** $D_{\mathrm{rw}}(\lambda, \gamma) =
\sum_i \min(\gamma, \lambda_i)$. -/
def reverseWaterfillDist {ι : Type*} [Fintype ι] (lam : ι → ℝ) (γ : ℝ) : ℝ :=
  ∑ i : ι, min γ (lam i)

/-- Definitional unfolding of `InformationTheory.reverseWaterfillDist`. -/
lemma reverseWaterfillDist_def {ι : Type*} [Fintype ι] (lam : ι → ℝ) (γ : ℝ) :
    reverseWaterfillDist lam γ = ∑ i : ι, min γ (lam i) := rfl

/-- The **reverse water-filling level** $\gamma(\lambda, D_q) =
\sup \{ \gamma \in [0, \max(0, \max_i \lambda_i)] : D_{\mathrm{rw}}(\lambda, \gamma) \le D_q \}$.
Bounding $\gamma$ above by $\max(0, \max_i \lambda_i)$ ensures the supremum is taken over a bounded
set and attains $\max(0, \max_i \lambda_i)$ for all $D_q \ge \sum_i \lambda_i$. -/
def reverseWaterfillLevel {ι : Type*} [Fintype ι] (lam : ι → ℝ) (Dq : ℝ) : ℝ :=
  sSup { γ : ℝ | 0 ≤ γ ∧ γ ≤ ((Finset.univ.sup fun i ↦ Real.toNNReal (lam i) : ℝ≥0) : ℝ) ∧
    reverseWaterfillDist lam γ ≤ Dq }

/-- Definitional unfolding of `InformationTheory.reverseWaterfillLevel`. -/
lemma reverseWaterfillLevel_def {ι : Type*} [Fintype ι] (lam : ι → ℝ) (Dq : ℝ) :
    reverseWaterfillLevel lam Dq =
      sSup { γ : ℝ | 0 ≤ γ ∧ γ ≤ ((Finset.univ.sup fun i ↦ Real.toNNReal (lam i) : ℝ≥0) : ℝ) ∧
        reverseWaterfillDist lam γ ≤ Dq } := rfl

/-- The **Gaussian rate-distortion function** $R_{\mathrm{G}}(\lambda, D_q) =
R_{\mathrm{rw}}(\lambda, \gamma(\lambda, D_q))$ (in bits). -/
def gaussianRateDistortion {ι : Type*} [Fintype ι] (lam : ι → ℝ) (Dq : ℝ) : ℝ :=
  reverseWaterfillRate lam (reverseWaterfillLevel lam Dq)

/-- Definitional unfolding of `InformationTheory.gaussianRateDistortion`. -/
lemma gaussianRateDistortion_def {ι : Type*} [Fintype ι] (lam : ι → ℝ) (Dq : ℝ) :
    gaussianRateDistortion lam Dq = reverseWaterfillRate lam (reverseWaterfillLevel lam Dq) := rfl

/-- The **Gaussian distortion-rate function** $D_{\mathrm{G}}(\lambda, R)$. -/
def gaussianDistortionRate {ι : Type*} [Fintype ι] (lam : ι → ℝ) (R : ℝ) : ℝ :=
  if R ≤ 0 then ∑ i : ι, max 0 (lam i)
  else reverseWaterfillDist lam (sInf { γ : ℝ | 0 < γ ∧ reverseWaterfillRate lam γ ≤ R })

/-- Definitional unfolding of `InformationTheory.gaussianDistortionRate`. -/
lemma gaussianDistortionRate_def {ι : Type*} [Fintype ι] (lam : ι → ℝ) (R : ℝ) :
    gaussianDistortionRate lam R =
      if R ≤ 0 then ∑ i : ι, max 0 (lam i)
      else reverseWaterfillDist lam
        (sInf { γ : ℝ | 0 < γ ∧ reverseWaterfillRate lam γ ≤ R }) := rfl

/-- Continuity of `reverseWaterfillDist lam` on `ℝ`. -/
@[continuity, fun_prop] theorem continuous_reverseWaterfillDist {ι : Type*} [Fintype ι]
    (lam : ι → ℝ) : Continuous (reverseWaterfillDist lam) := by
  unfold reverseWaterfillDist; fun_prop

/-- Monotonicity of `reverseWaterfillDist lam` on `ℝ`. -/
theorem reverseWaterfillDist_mono {ι : Type*} [Fintype ι] (lam : ι → ℝ) :
    Monotone (reverseWaterfillDist lam) := fun _ _ hγ ↦
  Finset.sum_le_sum fun i _ ↦ min_le_min_right (lam i) hγ

/-- Strict monotonicity of `reverseWaterfillDist lam` on `(-∞, max_i lam i]` when `ι` is nonempty.
-/
theorem reverseWaterfillDist_strictMonoOn {ι : Type*} [Fintype ι] [Nonempty ι] (lam : ι → ℝ) :
    StrictMonoOn (reverseWaterfillDist lam)
      (Set.Iic (Finset.univ.sup' Finset.univ_nonempty lam)) := by
  intro γ₁ _ γ₂ hγ₂ hγ
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty lam
  have hγ₂' : γ₂ ≤ lam i₀ := hi₀ ▸ hγ₂
  refine Finset.sum_lt_sum (fun i _ ↦ min_le_min_right (lam i) hγ.le)
    ⟨i₀, Finset.mem_univ i₀, ?_⟩
  rw [min_eq_left (hγ.le.trans hγ₂'), min_eq_left hγ₂']
  exact hγ

/-- Evaluation of `reverseWaterfillDist lam` at `0` when all variances are nonnegative. -/
@[simp] lemma reverseWaterfillDist_zero {ι : Type*} [Fintype ι] {lam : ι → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) : reverseWaterfillDist lam 0 = 0 := by
  simp [reverseWaterfillDist_def, fun i ↦ min_eq_left (hlam i)]

/-- Above `max_i lam i`, `reverseWaterfillDist lam γ` equals `∑ i, lam i`. -/
lemma reverseWaterfillDist_of_sup_le {ι : Type*} [Fintype ι] [Nonempty ι] (lam : ι → ℝ)
    {γ : ℝ} (hγ : Finset.univ.sup' Finset.univ_nonempty lam ≤ γ) :
    reverseWaterfillDist lam γ = ∑ i, lam i :=
  Finset.sum_congr rfl fun i _ ↦ min_eq_right ((Finset.le_sup' lam (Finset.mem_univ i)).trans hγ)

/-- Existence and uniqueness of `γ > 0` solving `reverseWaterfillDist lam γ = Dq` for
`0 < Dq < ∑ i, lam i` when `∀ i, 0 < lam i`. -/
theorem existsUnique_reverseWaterfillDist_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) {Dq : ℝ} (hDq0 : 0 < Dq)
    (hDq : Dq < ∑ i, lam i) :
    ∃! γ : ℝ, 0 < γ ∧ reverseWaterfillDist lam γ = Dq := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty lam
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty lam
  have hM_pos : 0 < M := (hlam i₀).trans_eq hi₀.symm
  have h0 : reverseWaterfillDist lam 0 = 0 := reverseWaterfillDist_zero fun i ↦ (hlam i).le
  have hM : reverseWaterfillDist lam M = ∑ i, lam i := reverseWaterfillDist_of_sup_le lam le_rfl
  have hmem : Dq ∈ Set.Icc (reverseWaterfillDist lam 0) (reverseWaterfillDist lam M) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨γ, ⟨hγ0, hγM⟩, hγeq⟩ := intermediate_value_Icc hM_pos.le
    (continuous_reverseWaterfillDist lam).continuousOn hmem
  have hγ_pos : 0 < γ := by
    rcases eq_or_lt_of_le hγ0 with rfl | hpos
    · linarith
    · exact hpos
  refine ⟨γ, ⟨hγ_pos, hγeq⟩, fun γ' ⟨_, hγ'eq⟩ ↦ ?_⟩
  have hγ'M : γ' ≤ M := by
    by_contra hlt
    have hgt := reverseWaterfillDist_of_sup_le lam (not_le.mp hlt).le
    linarith
  exact (reverseWaterfillDist_strictMonoOn lam).injOn hγ'M hγM (hγ'eq.trans hγeq.symm)

/-- When `0 < γ` and `reverseWaterfillDist lam γ = Dq < ∑ i, lam i`, `reverseWaterfillLevel lam Dq`
equals `γ`. -/
theorem reverseWaterfillLevel_eq_of_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam : ι → ℝ} {Dq γ : ℝ} (hγ0 : 0 < γ)
    (hγ : reverseWaterfillDist lam γ = Dq) (hDq : Dq < ∑ i, lam i) :
    reverseWaterfillLevel lam Dq = γ := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty lam
  have hγM : γ ≤ M := by
    by_contra hlt
    have hgt := reverseWaterfillDist_of_sup_le lam (not_le.mp hlt).le
    linarith
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty lam
  have hγ_cap : γ ≤ ((Finset.univ.sup fun i ↦ Real.toNNReal (lam i) : ℝ≥0) : ℝ) := by
    calc γ ≤ lam i₀ := hi₀ ▸ hγM
      _ ≤ (Real.toNNReal (lam i₀) : ℝ) := Real.le_coe_toNNReal (lam i₀)
      _ ≤ ((Finset.univ.sup fun i ↦ Real.toNNReal (lam i) : ℝ≥0) : ℝ) :=
          NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun i ↦ Real.toNNReal (lam i))
            (Finset.mem_univ i₀))
  have hgreat : IsGreatest
      { x : ℝ | 0 ≤ x ∧ x ≤ ((Finset.univ.sup fun i ↦ Real.toNNReal (lam i) : ℝ≥0) : ℝ) ∧
        reverseWaterfillDist lam x ≤ Dq } γ := by
    refine ⟨⟨hγ0.le, hγ_cap, hγ.le⟩, fun x ⟨_, _, hx⟩ ↦ ?_⟩
    have hxM : x ≤ M := by
      by_contra hlt
      have hgt := reverseWaterfillDist_of_sup_le lam (not_le.mp hlt).le
      linarith
    by_contra hlt
    have hstrict := reverseWaterfillDist_strictMonoOn lam hγM hxM (not_le.mp hlt)
    linarith
  rw [reverseWaterfillLevel_def, hgreat.csSup_eq]

/-- Exact inversion of `reverseWaterfillDist` by `reverseWaterfillLevel` on
`0 ≤ Dq < ∑ i, lam i`. -/
theorem reverseWaterfillDist_reverseWaterfillLevel {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) {Dq : ℝ} (hDq0 : 0 ≤ Dq)
    (hDq : Dq < ∑ i, lam i) :
    reverseWaterfillDist lam (reverseWaterfillLevel lam Dq) = Dq := by
  rcases eq_or_lt_of_le hDq0 with rfl | hpos
  · have hzero :
        { x : ℝ | 0 ≤ x ∧ x ≤ ((Finset.univ.sup fun i ↦ Real.toNNReal (lam i) : ℝ≥0) : ℝ) ∧
          reverseWaterfillDist lam x ≤ 0 } = {0} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun ⟨hx0, _, hx⟩ ↦ ?_, fun h ↦ by
        subst h
        exact ⟨le_rfl, NNReal.coe_nonneg _, by
          rw [reverseWaterfillDist_zero fun i ↦ (hlam i).le]⟩⟩
      by_contra hne
      have hpos_sum : 0 < reverseWaterfillDist lam x := Finset.sum_pos
        (fun i _ ↦ lt_min (lt_of_le_of_ne hx0 (Ne.symm hne)) (hlam i)) Finset.univ_nonempty
      linarith
    rw [reverseWaterfillLevel_def, hzero, csSup_singleton,
      reverseWaterfillDist_zero fun i ↦ (hlam i).le]
  · obtain ⟨γ, ⟨hγ0, hγeq⟩, _⟩ := existsUnique_reverseWaterfillDist_eq hlam hpos hDq
    rw [reverseWaterfillLevel_eq_of_eq hγ0 hγeq hDq, hγeq]

/-- Positivity of `reverseWaterfillLevel lam Dq` for `0 < Dq < ∑ i, lam i`. -/
theorem reverseWaterfillLevel_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) {Dq : ℝ} (hDq0 : 0 < Dq)
    (hDq : Dq < ∑ i, lam i) : 0 < reverseWaterfillLevel lam Dq := by
  obtain ⟨γ, ⟨hγ0, hγeq⟩, _⟩ := existsUnique_reverseWaterfillDist_eq hlam hDq0 hDq
  rwa [reverseWaterfillLevel_eq_of_eq hγ0 hγeq hDq]

/-- When `∑ i, lam i ≤ Dq`, `reverseWaterfillLevel lam Dq` attains the upper cap
`max(0, max_i lam i)`. -/
lemma reverseWaterfillLevel_eq_sup_of_sum_le {ι : Type*} [Fintype ι]
    {lam : ι → ℝ} {Dq : ℝ} (hDq : ∑ i, lam i ≤ Dq) :
    reverseWaterfillLevel lam Dq = ((Finset.univ.sup fun i ↦ Real.toNNReal (lam i) : ℝ≥0) : ℝ) := by
  set M : ℝ := ((Finset.univ.sup fun i ↦ Real.toNNReal (lam i) : ℝ≥0) : ℝ)
  have hgreat : IsGreatest
      { γ : ℝ | 0 ≤ γ ∧ γ ≤ M ∧ reverseWaterfillDist lam γ ≤ Dq } M := by
    refine ⟨⟨NNReal.coe_nonneg _, le_rfl, ?_⟩, fun γ hγ ↦ hγ.2.1⟩
    exact (Finset.sum_le_sum fun i _ ↦ min_le_right M (lam i)).trans hDq
  rw [reverseWaterfillLevel_def, hgreat.csSup_eq]

/-- When `ι` is nonempty, `∀ i, 0 ≤ lam i`, and `∑ i, lam i ≤ Dq`, `reverseWaterfillLevel lam Dq`
equals `max_i lam i`. -/
lemma reverseWaterfillLevel_eq_sup'_of_sum_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) {Dq : ℝ} (hDq : ∑ i, lam i ≤ Dq) :
    reverseWaterfillLevel lam Dq = Finset.univ.sup' Finset.univ_nonempty lam := by
  rw [reverseWaterfillLevel_eq_sup_of_sum_le hDq]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty lam
  have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty lam := hi₀ ▸ hlam i₀
  refine le_antisymm ?_ ?_
  · rw [← Real.coe_toNNReal _ hsup_nn, NNReal.coe_le_coe]
    exact Finset.sup_le fun i _ ↦ Real.toNNReal_le_toNNReal (Finset.le_sup' lam (Finset.mem_univ i))
  · rw [hi₀, ← Real.coe_toNNReal (lam i₀) (hlam i₀), NNReal.coe_le_coe]
    exact Finset.le_sup (f := fun i ↦ Real.toNNReal (lam i)) (Finset.mem_univ i₀)

/-- Exact inversion of `reverseWaterfillDist` by `reverseWaterfillLevel` on the closed interval
`0 ≤ Dq ≤ ∑ i, lam i`. -/
theorem reverseWaterfillDist_reverseWaterfillLevel_of_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) {Dq : ℝ} (hDq0 : 0 ≤ Dq)
    (hDq : Dq ≤ ∑ i, lam i) :
    reverseWaterfillDist lam (reverseWaterfillLevel lam Dq) = Dq := by
  rcases eq_or_lt_of_le hDq with rfl | hDq_lt
  · rw [reverseWaterfillLevel_eq_sup'_of_sum_le (fun i ↦ (hlam i).le) le_rfl,
      reverseWaterfillDist_of_sup_le lam le_rfl]
  · exact reverseWaterfillDist_reverseWaterfillLevel hlam hDq0 hDq_lt

/-- Continuity of `reverseWaterfillRate lam` on `(0, ∞)`. -/
theorem continuousOn_reverseWaterfillRate {ι : Type*} [Fintype ι] (lam : ι → ℝ) :
    ContinuousOn (reverseWaterfillRate lam) (Set.Ioi 0) := by
  unfold reverseWaterfillRate
  refine continuousOn_finsetSum Finset.univ fun i _ ↦
    (continuous_const.max continuous_id).comp_continuousOn ?_
  by_cases hi : lam i = 0
  · simp [hi, continuousOn_const]
  · refine ContinuousOn.div_const (fun γ hγ ↦ ?_) (Real.log 2)
    exact (Real.continuousAt_log (div_ne_zero hi (ne_of_gt hγ))).continuousWithinAt.comp
      (continuousAt_const.div continuousAt_id (ne_of_gt hγ)).continuousWithinAt
      (Set.mapsTo_univ _ _)

/-- Antitonicity of `reverseWaterfillRate lam` on `(0, ∞)`. -/
theorem reverseWaterfillRate_antiOn {ι : Type*} [Fintype ι] (lam : ι → ℝ) :
    AntitoneOn (reverseWaterfillRate lam) (Set.Ioi 0) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hγ
  refine Finset.sum_le_sum fun i _ ↦ max_le_max_left 0 ?_
  by_cases hi : lam i = 0
  · simp [hi]
  · rw [← Real.logb_abs 2 (lam i / γ₂), ← Real.logb_abs 2 (lam i / γ₁), abs_div, abs_div,
      abs_of_pos hγ₁, abs_of_pos hγ₂]
    exact Real.logb_le_logb_of_le one_lt_two (div_pos (abs_pos.mpr hi) hγ₂)
      (div_le_div_of_nonneg_left (abs_nonneg _) hγ₁ hγ)

/-- Strict antitonicity of `reverseWaterfillRate lam` on `(0, max_i lam i]` when `ι` is nonempty
and `∀ i, 0 < lam i`. -/
theorem reverseWaterfillRate_strictAntiOn {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) :
    StrictAntiOn (reverseWaterfillRate lam)
      (Set.Ioc 0 (Finset.univ.sup' Finset.univ_nonempty lam)) := by
  intro γ₁ ⟨hγ₁0, _⟩ γ₂ ⟨hγ₂0, hγ₂M⟩ hγ
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty lam
  have hγ₂' : γ₂ ≤ lam i₀ := hi₀ ▸ hγ₂M
  refine Finset.sum_lt_sum
    (fun i _ ↦ max_le_max_left 0 (Real.logb_le_logb_of_le one_lt_two
      (div_pos (hlam i) hγ₂0) (div_le_div_of_nonneg_left (hlam i).le hγ₁0 hγ.le)))
    ⟨i₀, Finset.mem_univ i₀, ?_⟩
  have h1 : 0 ≤ Real.logb 2 (lam i₀ / γ₂) := by
    rw [← Real.logb_one (b := 2)]
    exact Real.logb_le_logb_of_le one_lt_two zero_lt_one ((one_le_div hγ₂0).mpr hγ₂')
  have hlt : Real.logb 2 (lam i₀ / γ₂) < Real.logb 2 (lam i₀ / γ₁) :=
    Real.logb_lt_logb one_lt_two (div_pos (hlam i₀) hγ₂0)
      (div_lt_div_of_pos_left (hlam i₀) hγ₁0 hγ)
  rw [max_eq_right h1, max_eq_right (h1.trans hlt.le)]
  exact hlt

/-- At `γ = 0`, `reverseWaterfillRate lam 0 = 0` by Lean's division-by-zero convention
(`x / 0 = 0`, `Real.logb 2 0 = 0`); mathematically `reverseWaterfillRate` is considered on
`(0, ∞)` and diverges as `γ → 0⁺` whenever some `lam i > 0`. -/
@[simp] lemma reverseWaterfillRate_zero {ι : Type*} [Fintype ι] (lam : ι → ℝ) :
    reverseWaterfillRate lam 0 = 0 := by simp [reverseWaterfillRate_def]

/-- For `γ ≥ max_i lam i` with `∀ i, 0 < lam i`, `reverseWaterfillRate lam γ = 0`. -/
lemma reverseWaterfillRate_of_sup_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i)
    {γ : ℝ} (hγ : Finset.univ.sup' Finset.univ_nonempty lam ≤ γ) :
    reverseWaterfillRate lam γ = 0 := by
  have hM_pos : 0 < Finset.univ.sup' Finset.univ_nonempty lam :=
    lt_of_lt_of_le (hlam (Classical.arbitrary ι)) (Finset.le_sup' lam (Finset.mem_univ _))
  have hγ_pos : 0 < γ := lt_of_lt_of_le hM_pos hγ
  refine Finset.sum_eq_zero fun i _ ↦ max_eq_left ?_
  rw [← Real.logb_one (b := 2)]
  exact Real.logb_le_logb_of_le one_lt_two (div_pos (hlam i) hγ_pos)
    ((div_le_one hγ_pos).mpr ((Finset.le_sup' lam (Finset.mem_univ i)).trans hγ))

/-- Existence and uniqueness of `γ' > 0` solving `reverseWaterfillRate lam γ' = R` for `0 < R`
when `ι` is nonempty and `∀ i, 0 < lam i`. -/
theorem existsUnique_reverseWaterfillRate_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) {R : ℝ} (hR : 0 < R) :
    ∃! γ' : ℝ, 0 < γ' ∧ reverseWaterfillRate lam γ' = R := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty lam
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty lam
  have hM_pos : 0 < M := (hlam i₀).trans_eq hi₀.symm
  let γ_lo : ℝ := M / (2 : ℝ) ^ (R + 1)
  have hpow_gt : 1 < (2 : ℝ) ^ (R + 1) := by
    rw [← Real.rpow_zero 2]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
  have hγ_lo_pos : 0 < γ_lo := div_pos hM_pos (by positivity)
  have hγ_lo_lt : γ_lo < M := div_lt_self hM_pos hpow_gt
  have hrate_lo : R + 1 ≤ reverseWaterfillRate lam γ_lo := by
    have hterm : R + 1 ≤ max 0 (Real.logb 2 (lam i₀ / γ_lo)) := by
      have hdiv : lam i₀ / γ_lo = (2 : ℝ) ^ (R + 1) := by
        dsimp only [γ_lo]
        rw [← hi₀, div_div_eq_mul_div, mul_div_cancel_left₀ _ hM_pos.ne']
      rw [hdiv, Real.logb_rpow zero_lt_two (by norm_num)]
      exact le_max_right _ _
    exact hterm.trans (Finset.single_le_sum
      (fun i _ ↦ le_max_left 0 (Real.logb 2 (lam i / γ_lo))) (Finset.mem_univ i₀))
  have hrate_M : reverseWaterfillRate lam M = 0 := reverseWaterfillRate_of_sup_le hlam le_rfl
  have hcont : ContinuousOn (reverseWaterfillRate lam) (Set.Icc γ_lo M) :=
    (continuousOn_reverseWaterfillRate lam).mono fun x hx ↦ lt_of_lt_of_le hγ_lo_pos hx.1
  have hmem : R ∈ Set.Icc (reverseWaterfillRate lam M) (reverseWaterfillRate lam γ_lo) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨γ', ⟨hγ'_lo, hγ'_M⟩, hγ'eq⟩ := intermediate_value_Icc' hγ_lo_lt.le hcont hmem
  have hγ'_pos : 0 < γ' := lt_of_lt_of_le hγ_lo_pos hγ'_lo
  refine ⟨γ', ⟨hγ'_pos, hγ'eq⟩, fun γ'' ⟨hγ''_pos, hγ''eq⟩ ↦ ?_⟩
  have hγ''_M : γ'' ≤ M := by
    by_contra hlt
    have h0 := reverseWaterfillRate_of_sup_le hlam (not_le.mp hlt).le
    linarith
  exact (reverseWaterfillRate_strictAntiOn hlam).injOn ⟨hγ''_pos, hγ''_M⟩ ⟨hγ'_pos, hγ'_M⟩
    (hγ''eq.trans hγ'eq.symm)

/-- Identification of the infimum in `gaussianDistortionRate` with the unique solution `γ' > 0`
of `reverseWaterfillRate lam γ' = R` when `0 < R`. -/
theorem sInf_reverseWaterfillRate_le_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) {R γ' : ℝ} (hγ' : 0 < γ')
    (hR : reverseWaterfillRate lam γ' = R) (hR_pos : 0 < R) :
    sInf { γ : ℝ | 0 < γ ∧ reverseWaterfillRate lam γ ≤ R } = γ' := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty lam
  have hγ'M : γ' ≤ M := by
    by_contra hlt
    have h0 := reverseWaterfillRate_of_sup_le hlam (not_le.mp hlt).le
    linarith
  have hleast : IsLeast { γ : ℝ | 0 < γ ∧ reverseWaterfillRate lam γ ≤ R } γ' := by
    refine ⟨⟨hγ', hR.le⟩, fun γ ⟨hγ0, hγle⟩ ↦ ?_⟩
    by_contra hlt
    have hstrict := reverseWaterfillRate_strictAntiOn hlam
      ⟨hγ0, (not_le.mp hlt).le.trans hγ'M⟩ ⟨hγ', hγ'M⟩ (not_le.mp hlt)
    linarith
  exact hleast.csInf_eq

/-- For `0 < R`, `reverseWaterfillRate lam` at `sInf { γ | 0 < γ ∧ reverseWaterfillRate lam γ ≤ R }`
equals `R`. -/
theorem reverseWaterfillRate_sInf_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) {R : ℝ} (hR : 0 < R) :
    reverseWaterfillRate lam (sInf { γ : ℝ | 0 < γ ∧ reverseWaterfillRate lam γ ≤ R }) = R := by
  obtain ⟨γ', ⟨hγ'0, hγ'eq⟩, _⟩ := existsUnique_reverseWaterfillRate_eq hlam hR
  rwa [sInf_reverseWaterfillRate_le_eq hlam hγ'0 hγ'eq hR]

/-- For `0 < R`, `0 < sInf { γ | 0 < γ ∧ reverseWaterfillRate lam γ ≤ R }`. -/
theorem sInf_reverseWaterfillRate_le_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) {R : ℝ} (hR : 0 < R) :
    0 < sInf { γ : ℝ | 0 < γ ∧ reverseWaterfillRate lam γ ≤ R } := by
  obtain ⟨γ', ⟨hγ'0, hγ'eq⟩, _⟩ := existsUnique_reverseWaterfillRate_eq hlam hR
  rwa [sInf_reverseWaterfillRate_le_eq hlam hγ'0 hγ'eq hR]

/-- For a nonnegative variance profile `∀ i, 0 ≤ lam i` and `∑ i, lam i ≤ Dq`,
`gaussianRateDistortion lam Dq = 0`. -/
lemma gaussianRateDistortion_eq_zero_of_sum_le {ι : Type*} [Fintype ι]
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) {Dq : ℝ} (hDq : ∑ i, lam i ≤ Dq) :
    gaussianRateDistortion lam Dq = 0 := by
  rw [gaussianRateDistortion_def, reverseWaterfillLevel_eq_sup_of_sum_le hDq,
    reverseWaterfillRate_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  set M : ℝ := ((Finset.univ.sup fun j ↦ Real.toNNReal (lam j) : ℝ≥0) : ℝ)
  rcases eq_or_lt_of_le (hlam i) with hi0 | hi_pos
  · simp [← hi0]
  · have hle : lam i ≤ M := by
      have h1 : (Real.toNNReal (lam i) : ℝ) ≤ M :=
        NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j ↦ Real.toNNReal (lam j))
          (Finset.mem_univ i))
      rwa [Real.coe_toNNReal (lam i) (hlam i)] at h1
    have hM_pos : 0 < M := lt_of_lt_of_le hi_pos hle
    refine max_eq_left ?_
    rw [← Real.logb_one (b := 2)]
    exact Real.logb_le_logb_of_le one_lt_two (div_pos hi_pos hM_pos)
      ((div_le_one hM_pos).mpr hle)

/-- For `R ≤ 0`, `gaussianDistortionRate lam R = ∑ i, max 0 (lam i)`. -/
lemma gaussianDistortionRate_nonpos {ι : Type*} [Fintype ι] (lam : ι → ℝ) {R : ℝ}
    (hR : R ≤ 0) : gaussianDistortionRate lam R = ∑ i, max 0 (lam i) := by
  rw [gaussianDistortionRate_def]; split_ifs; rfl

/-- First inverse identity: `gaussianDistortionRate lam (gaussianRateDistortion lam Dq) = Dq`
for all `0 < Dq ≤ ∑ i, lam i` when `ι` is nonempty and `∀ i, 0 < lam i`. -/
theorem gaussianDistortionRate_gaussianRateDistortion {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) {Dq : ℝ} (hDq0 : 0 < Dq)
    (hDq : Dq ≤ ∑ i, lam i) :
    gaussianDistortionRate lam (gaussianRateDistortion lam Dq) = Dq := by
  rcases eq_or_lt_of_le hDq with rfl | hDq_lt
  · rw [gaussianRateDistortion_eq_zero_of_sum_le (fun i ↦ (hlam i).le) le_rfl,
      gaussianDistortionRate_nonpos lam le_rfl]
    exact Finset.sum_congr rfl fun i _ ↦ max_eq_right (hlam i).le
  · obtain ⟨γ, ⟨hγ0, hγeq⟩, _⟩ := existsUnique_reverseWaterfillDist_eq hlam hDq0 hDq_lt
    have hlev : reverseWaterfillLevel lam Dq = γ := reverseWaterfillLevel_eq_of_eq hγ0 hγeq hDq_lt
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty lam
    have hγM : γ < M := by
      by_contra hlt
      have hsum := reverseWaterfillDist_of_sup_le lam (not_lt.mp hlt)
      linarith
    have hrate_pos : 0 < reverseWaterfillRate lam γ := by
      have h0 : reverseWaterfillRate lam M = 0 := reverseWaterfillRate_of_sup_le hlam le_rfl
      rw [← h0]
      exact reverseWaterfillRate_strictAntiOn hlam ⟨hγ0, hγM.le⟩ ⟨lt_trans hγ0 hγM, le_rfl⟩ hγM
    rw [gaussianRateDistortion_def, hlev, gaussianDistortionRate_def]
    split_ifs with hle
    · linarith
    · rw [sInf_reverseWaterfillRate_le_eq hlam hγ0 rfl hrate_pos, hγeq]

/-- Second inverse identity: `gaussianRateDistortion lam (gaussianDistortionRate lam R) = R`
for all `0 ≤ R` when `ι` is nonempty and `∀ i, 0 < lam i`. -/
theorem gaussianRateDistortion_gaussianDistortionRate {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) {R : ℝ} (hR : 0 ≤ R) :
    gaussianRateDistortion lam (gaussianDistortionRate lam R) = R := by
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · rw [gaussianDistortionRate_nonpos lam le_rfl]
    have hsum : (∑ i, max 0 (lam i)) = ∑ i, lam i :=
      Finset.sum_congr rfl fun i _ ↦ max_eq_right (hlam i).le
    rw [hsum, gaussianRateDistortion_eq_zero_of_sum_le (fun i ↦ (hlam i).le) le_rfl]
  · obtain ⟨γ', ⟨hγ'0, hγ'eq⟩, _⟩ := existsUnique_reverseWaterfillRate_eq hlam hR_pos
    have hsInf : sInf { γ : ℝ | 0 < γ ∧ reverseWaterfillRate lam γ ≤ R } = γ' :=
      sInf_reverseWaterfillRate_le_eq hlam hγ'0 hγ'eq hR_pos
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty lam
    have hγ'M : γ' < M := by
      by_contra hlt
      have h0 := reverseWaterfillRate_of_sup_le hlam (not_lt.mp hlt)
      linarith
    have hDq_lt : reverseWaterfillDist lam γ' < ∑ i, lam i := by
      rw [← reverseWaterfillDist_of_sup_le lam le_rfl]
      exact reverseWaterfillDist_strictMonoOn lam hγ'M.le le_rfl hγ'M
    rw [gaussianDistortionRate_def]
    split_ifs with hle
    · linarith
    · rw [hsInf, gaussianRateDistortion_def, reverseWaterfillLevel_eq_of_eq hγ'0 rfl hDq_lt, hγ'eq]

/-- Below the smallest eigenvalue (`∀ i, γ ≤ lam i`), `reverseWaterfillDist lam γ` equals
`(Fintype.card ι : ℝ) * γ`. -/
theorem reverseWaterfillDist_of_forall_le {ι : Type*} [Fintype ι] (lam : ι → ℝ) {γ : ℝ}
    (hγ : ∀ i, γ ≤ lam i) : reverseWaterfillDist lam γ = (Fintype.card ι : ℝ) * γ := by
  rw [reverseWaterfillDist_def]; simp [min_eq_left (hγ _)]

/-- For `0 < γ` with `∀ i, γ ≤ lam i`, `reverseWaterfillRate lam γ` equals
`∑ i, Real.logb 2 (lam i / γ)`. -/
theorem reverseWaterfillRate_of_forall_le {ι : Type*} [Fintype ι] (lam : ι → ℝ) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ : ∀ i, γ ≤ lam i) :
    reverseWaterfillRate lam γ = ∑ i, Real.logb 2 (lam i / γ) := by
  refine Finset.sum_congr rfl fun i _ ↦ max_eq_right ?_
  rw [← Real.logb_one (b := 2)]
  exact Real.logb_le_logb_of_le one_lt_two zero_lt_one ((one_le_div hγ0).mpr (hγ i))

/-- Small-distortion evaluation of `reverseWaterfillLevel`. -/
theorem reverseWaterfillLevel_of_le_card_mul_inf' {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam : ι → ℝ} {Dq : ℝ} (hDq0 : 0 < Dq)
    (hDq_small : Dq ≤ (Fintype.card ι : ℝ) * Finset.univ.inf' Finset.univ_nonempty lam)
    (hDq_lt : Dq < ∑ i, lam i) :
    reverseWaterfillLevel lam Dq = Dq / (Fintype.card ι : ℝ) := by
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  let γ : ℝ := Dq / (Fintype.card ι : ℝ)
  have hγ0 : 0 < γ := div_pos hDq0 hcard_pos
  have hγ_le : ∀ i, γ ≤ lam i := fun i ↦ (div_le_iff₀' hcard_pos).mpr (hDq_small.trans
    (mul_le_mul_of_nonneg_left (Finset.inf'_le lam (Finset.mem_univ i)) hcard_pos.le))
  have hdist : reverseWaterfillDist lam γ = Dq := by
    rw [reverseWaterfillDist_of_forall_le lam hγ_le, mul_div_cancel₀ _ hcard_pos.ne']
  exact reverseWaterfillLevel_eq_of_eq hγ0 hdist hDq_lt

/-- Small-distortion closed-form evaluation of `gaussianRateDistortion` for
`0 < Dq ≤ (Fintype.card ι : ℝ) * Finset.univ.inf' Finset.univ_nonempty lam`. -/
theorem gaussianRateDistortion_of_le_card_mul_inf' {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam : ι → ℝ} {Dq : ℝ} (hDq0 : 0 < Dq)
    (hDq_small : Dq ≤ (Fintype.card ι : ℝ) * Finset.univ.inf' Finset.univ_nonempty lam) :
    gaussianRateDistortion lam Dq = ∑ i, Real.logb 2 ((Fintype.card ι : ℝ) * lam i / Dq) := by
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hlam_nn : ∀ i, 0 ≤ lam i := fun i ↦ by
    have hγ_pos : 0 < Dq / (Fintype.card ι : ℝ) := div_pos hDq0 hcard_pos
    exact hγ_pos.le.trans ((div_le_iff₀' hcard_pos).mpr (hDq_small.trans
      (mul_le_mul_of_nonneg_left (Finset.inf'_le lam (Finset.mem_univ i)) hcard_pos.le)))
  have hDq_le_sum : Dq ≤ ∑ i, lam i := hDq_small.trans (by
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i _ ↦ Finset.inf'_le lam (Finset.mem_univ i))
  rcases eq_or_lt_of_le hDq_le_sum with hDq_eq | hDq_lt
  · have hinf_eq : (Fintype.card ι : ℝ) * Finset.univ.inf' Finset.univ_nonempty lam = Dq :=
      le_antisymm (by
        rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, hDq_eq]
        exact Finset.sum_le_sum fun i _ ↦ Finset.inf'_le lam (Finset.mem_univ i)) hDq_small
    have hall_eq : ∀ i, lam i = Finset.univ.inf' Finset.univ_nonempty lam := by
      have hdiff : ∑ i : ι, (lam i - Finset.univ.inf' Finset.univ_nonempty lam) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hDq_eq,
          hinf_eq, sub_self]
      rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        sub_nonneg.mpr (Finset.inf'_le lam (Finset.mem_univ i))] at hdiff
      exact fun i ↦ sub_eq_zero.mp (hdiff i (Finset.mem_univ i))
    rw [gaussianRateDistortion_eq_zero_of_sum_le hlam_nn hDq_eq.ge]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hnum : (Fintype.card ι : ℝ) * lam i = Dq := by rw [hall_eq i, hinf_eq]
    rw [hnum, div_self hDq0.ne', Real.logb_one]
  · rw [gaussianRateDistortion_def,
      reverseWaterfillLevel_of_le_card_mul_inf' hDq0 hDq_small hDq_lt]
    have hγ0 : 0 < Dq / (Fintype.card ι : ℝ) := div_pos hDq0 hcard_pos
    have hγ_le : ∀ i, Dq / (Fintype.card ι : ℝ) ≤ lam i := fun i ↦
      (div_le_iff₀' hcard_pos).mpr (hDq_small.trans
        (mul_le_mul_of_nonneg_left (Finset.inf'_le lam (Finset.mem_univ i)) hcard_pos.le))
    rw [reverseWaterfillRate_of_forall_le lam hγ0 hγ_le]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_div_eq_mul_div, mul_comm]

private lemma logb_prod_pos {ι : Type*} (b : ℝ) (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 < f i) :
    Real.logb b (∏ i ∈ s, f i) = ∑ i ∈ s, Real.logb b (f i) := by
  rw [Real.logb, Real.log_prod fun i hi ↦ (hf i hi).ne', Finset.sum_div]; rfl

/-- High-rate closed-form evaluation of `gaussianDistortionRate` when
`∑ i, Real.logb 2 (lam i / Finset.univ.inf' Finset.univ_nonempty lam) ≤ R`. -/
theorem gaussianDistortionRate_of_sum_logb_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) {R : ℝ}
    (hR : ∑ i, Real.logb 2 (lam i / Finset.univ.inf' Finset.univ_nonempty lam) ≤ R) :
    gaussianDistortionRate lam R =
      (Fintype.card ι : ℝ) * (∏ i, lam i) ^ ((1 : ℝ) / Fintype.card ι) *
        (2 : ℝ) ^ (-R / Fintype.card ι) := by
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty lam
  obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty lam
  have hm_pos : 0 < m := (hlam i₁).trans_eq hi₁.symm
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hterm_nn : ∀ i, 0 ≤ Real.logb 2 (lam i / m) := fun i ↦ by
    rw [← Real.logb_one (b := 2)]
    exact Real.logb_le_logb_of_le one_lt_two zero_lt_one
      ((one_le_div hm_pos).mpr (Finset.inf'_le lam (Finset.mem_univ i)))
  have hR_nn : 0 ≤ R := (Finset.sum_nonneg fun i _ ↦ hterm_nn i).trans hR
  rcases eq_or_lt_of_le hR_nn with rfl | hR_pos
  · have hterm0 : ∀ i, Real.logb 2 (lam i / m) = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm_nn j).mp
        (le_antisymm hR (Finset.sum_nonneg fun j _ ↦ hterm_nn j)) i (Finset.mem_univ i)
    have hall : ∀ i, lam i = m := fun i ↦ by
      have h1 : Real.logb 2 (lam i / m) = Real.logb 2 1 := (hterm0 i).trans Real.logb_one.symm
      exact (div_eq_one_iff_eq hm_pos.ne').mp
        (Real.logb_injOn_pos one_lt_two (div_pos (hlam i) hm_pos) zero_lt_one h1)
    rw [gaussianDistortionRate_nonpos lam le_rfl]
    have hlhs : (∑ i : ι, max 0 (lam i)) = (Fintype.card ι : ℝ) * m := by
      simp [hall, max_eq_right hm_pos.le]
    have hprod : (∏ i : ι, lam i) = m ^ (Fintype.card ι : ℝ) := by
      simp [hall, Real.rpow_natCast]
    rw [hlhs, hprod, ← Real.rpow_mul hm_pos.le, mul_one_div_cancel hcard_pos.ne',
      Real.rpow_one, neg_zero, zero_div, Real.rpow_zero, mul_one]
  · have hprod_pos : 0 < ∏ i : ι, lam i := Finset.prod_pos fun i _ ↦ hlam i
    let γ : ℝ := (∏ i, lam i) ^ ((1 : ℝ) / Fintype.card ι) * (2 : ℝ) ^ (-R / Fintype.card ι)
    have hγ_pos : 0 < γ := mul_pos (Real.rpow_pos_of_pos hprod_pos _) (by positivity)
    have hlog_γ : Real.logb 2 γ =
        (∑ i, Real.logb 2 (lam i)) / (Fintype.card ι : ℝ) - R / (Fintype.card ι : ℝ) := by
      rw [Real.logb_mul (Real.rpow_pos_of_pos hprod_pos _).ne' (by positivity),
        Real.logb_rpow_eq_mul_logb_of_pos hprod_pos,
        Real.logb_rpow zero_lt_two (by norm_num),
        logb_prod_pos 2 Finset.univ fun i _ ↦ hlam i]
      ring
    have hlog_thresh : ∑ i, Real.logb 2 (lam i / m) =
        (∑ i, Real.logb 2 (lam i)) - (Fintype.card ι : ℝ) * Real.logb 2 m := by
      simp_rw [Real.logb_div (hlam _).ne' hm_pos.ne', Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
    have hlog_le : Real.logb 2 γ ≤ Real.logb 2 m := by
      rw [hlog_thresh] at hR
      have hdiv := div_le_div_of_nonneg_right hR hcard_pos.le
      rw [sub_div, mul_div_cancel_left₀ _ hcard_pos.ne'] at hdiv
      linarith
    have hγ_le : ∀ i, γ ≤ lam i := fun i ↦
      ((Real.logb_le_logb one_lt_two hγ_pos hm_pos).mp hlog_le).trans
        (Finset.inf'_le lam (Finset.mem_univ i))
    have hrate_eq : reverseWaterfillRate lam γ = R := by
      rw [reverseWaterfillRate_of_forall_le lam hγ_pos hγ_le]
      simp_rw [Real.logb_div (hlam _).ne' hγ_pos.ne', Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, hlog_γ]
      field_simp [hcard_pos.ne']
      ring
    rw [gaussianDistortionRate_def]
    split_ifs with hle
    · linarith
    · rw [sInf_reverseWaterfillRate_le_eq hlam hγ_pos hrate_eq hR_pos,
        reverseWaterfillDist_of_forall_le lam hγ_le]
      dsimp only [γ]
      ring
end ReverseWaterFilling

end InformationTheory

end
