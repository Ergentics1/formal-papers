module

public import PaperLib.Geometry.GeometricFlowsMinMax.CurvatureObservables
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.Riemannian.Bochner.Basic
import TauCeti.Geometry.Manifold.Riemannian.Circle
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Scaling
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

/-!
# Riemannian Volume Evolution and Backward Heat Estimates

This module establishes the metric volume API, the first variation of Riemannian volume along
smooth metric families and Hamilton's Ricci flow, and backward heat maximum principles (including
gradient evolution via Bochner's identity) on compact manifolds:

1. **Metric volume API**: `metricRiemannianVolume`, `metricRiemannianVolume_def`,
   `metricRiemannianVolume_eq_riemannianVolume`, `isFiniteMeasure_metricRiemannianVolume`,
   `metricTotalVolume`, `metricTotalVolume_def`, `metricTotalVolume_nonneg`, and
   `metricTotalVolume_pos`.
2. **First variation of Riemannian volume**:
   `hasDerivAt_integral_metricFamily`, `IsSmoothRicciFlowOn.hasDerivAt_integral`,
   `IsSmoothRicciFlowOn.hasDerivAt_metricTotalVolume`, and the exponential volume comparison
   `IsSmoothRicciFlowOn.metricTotalVolume_ge_exp_mul`.
3. **Backward heat equation & maximum principles**: `IsBackwardHeatSolutionOn`,
   time-reversed scalar bounds (`IsBackwardHeatSolutionOn.le_sSup`, `sInf_le`, `abs_le_sSup`),
   gradient norm evolution `IsSmoothRicciFlowOn.hasDerivAt_metricGradNormSq` via Bochner's formula,
   and weighted gradient monotonicity `IsBackwardHeatSolutionOn.exp_mul_metricGradNorm_le_sSup`.

## Main declarations

* `TauCeti.Manifold.metricRiemannianVolume`, `TauCeti.Manifold.metricTotalVolume`,
  `TauCeti.Manifold.metricTotalVolume_pos`
* `TauCeti.Manifold.hasDerivAt_integral_metricFamily`,
  `TauCeti.Manifold.IsSmoothRicciFlowOn.hasDerivAt_integral`,
  `TauCeti.Manifold.IsSmoothRicciFlowOn.hasDerivAt_metricTotalVolume`,
  `TauCeti.Manifold.IsSmoothRicciFlowOn.metricTotalVolume_ge_exp_mul`
* `TauCeti.Manifold.IsBackwardHeatSolutionOn`,
  `TauCeti.Manifold.IsBackwardHeatSolutionOn.abs_le_sSup`,
  `TauCeti.Manifold.IsSmoothRicciFlowOn.hasDerivAt_metricGradNormSq`,
  `TauCeti.Manifold.IsBackwardHeatSolutionOn.exp_mul_metricGradNorm_le_sSup`
-/

public noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Module
  Riemannian.Tensor Set Topology
open scoped ContDiff InnerProductSpace Manifold Matrix Matrix.Norms.Operator
  RealInnerProductSpace TauCeti Topology

namespace TauCeti.Manifold

/-! ### 1. Intrinsic Metric Volume API -/

section MetricVolume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- Intrinsic Riemannian volume measure `dV_g` determined by a smooth Riemannian metric `g`. -/
def metricRiemannianVolume [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) : Measure M :=
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  TauCeti.riemannianVolume I M

/-- Unfolding lemma for `metricRiemannianVolume`. -/
theorem metricRiemannianVolume_def [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
    [LindelofSpace M] (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    metricRiemannianVolume I M g =
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
        ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
      let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
        Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
      TauCeti.riemannianVolume I M := by
  rw [metricRiemannianVolume]

variable {I M}

section
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- When `g` agrees fibrewise with an installed `RiemannianBundle`, `metricRiemannianVolume I M g`
equals `TauCeti.riemannianVolume I M`. -/
theorem metricRiemannianVolume_eq_riemannianVolume
    [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg : ∀ y (v w : TangentSpace I y), g.inner y v w = inner ℝ v w) :
    metricRiemannianVolume I M g = TauCeti.riemannianVolume I M := by
  rw [TauCeti.eq_riemannianVolume_iff]
  intro α; ext s hs
  have h1 :
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
        ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
      let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
        Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
      (TauCeti.riemannianVolume I M).restrict (chartAt H α).source s) =
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
        ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
      let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
        Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
      ∫⁻ y in (extChartAt I α) '' (s ∩ (extChartAt I α).source),
        ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I) α ((extChartAt I α).symm y))
          ∂(Module.finBasis ℝ E).addHaar := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
    dsimp only
    rw [TauCeti.riemannianVolume_restrict_source, TauCeti.chartRiemannianVolume_apply α hs]
  rw [metricRiemannianVolume_def]
  change (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
    (TauCeti.riemannianVolume I M).restrict (chartAt H α).source s) = _
  dsimp only at h1 ⊢
  rw [h1, TauCeti.chartRiemannianVolume_apply α hs]
  have hmeas : MeasurableSet ((extChartAt I α) '' (s ∩ (extChartAt I α).source)) := by
    rw [← Set.image_domRestrict]
    exact (measurableEmbedding_extChartAt_restrict α).measurableSet_image.mpr
      (hs.preimage measurable_subtype_coe)
  refine setLIntegral_congr_fun hmeas fun y _ ↦ ?_
  congr 1
  have hL : (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
        ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
      TauCeti.chartVolumeDensity (I := I) α ((extChartAt I α).symm y)) =
      Real.sqrt (Matrix.of fun i j ↦ g.inner ((extChartAt I α).symm y)
        (Riemannian.Tensor.chartLocalFrame (I := I) α i ((extChartAt I α).symm y))
        (Riemannian.Tensor.chartLocalFrame (I := I) α j ((extChartAt I α).symm y))).det := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
    rw [TauCeti.chartVolumeDensity_def]; congr 2; ext i j
    rw [Riemannian.Tensor.chartGramMatrix_apply]; rfl
  rw [hL, TauCeti.chartVolumeDensity_def]; congr 2; ext i j
  rw [Matrix.of_apply, Riemannian.Tensor.chartGramMatrix_apply]
  exact hg ((extChartAt I α).symm y) _ _

end

/-- On a compact manifold, `metricRiemannianVolume I M g` is a finite measure. -/
theorem isFiniteMeasure_metricRiemannianVolume
    [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    IsFiniteMeasure (metricRiemannianVolume I M g) := by
  rw [metricRiemannianVolume_def]
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  let _ := TauCeti.isLocallyFiniteMeasure_riemannianVolume (I := I) (M := M)
  exact CompactSpace.isFiniteMeasure

variable (I M) in
/-- Total Riemannian volume `Vol(M, g)` of a smooth metric `g` on a compact manifold `M`. -/
def metricTotalVolume [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) : ℝ :=
  (metricRiemannianVolume I M g).real Set.univ

/-- Unfolding lemma for `metricTotalVolume`. -/
theorem metricTotalVolume_def [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    metricTotalVolume I M g = (metricRiemannianVolume I M g).real Set.univ := by
  rw [metricTotalVolume]

/-- `metricTotalVolume` agrees with `TauCeti.riemannianTotalVolume` when `g` is installed. -/
theorem metricTotalVolume_eq_riemannianTotalVolume
    [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg : ∀ y (v w : TangentSpace I y), g.inner y v w = inner ℝ v w) :
    metricTotalVolume I M g = TauCeti.riemannianTotalVolume I M := by
  rw [metricTotalVolume_def, TauCeti.riemannianTotalVolume_def,
    metricRiemannianVolume_eq_riemannianVolume g hg]

/-- Total Riemannian volume is nonnegative. -/
theorem metricTotalVolume_nonneg [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    0 ≤ metricTotalVolume I M g :=
  measureReal_nonneg

/-- Total Riemannian volume of a nonempty compact manifold is strictly positive. -/
theorem metricTotalVolume_pos [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [Nonempty M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    0 < metricTotalVolume I M g := by
  rw [metricTotalVolume_def, metricRiemannianVolume_def]
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  rw [← TauCeti.riemannianTotalVolume_def]
  exact TauCeti.riemannianTotalVolume_pos

/-- Integral of `1` against `metricRiemannianVolume I M g` equals `metricTotalVolume I M g`. -/
theorem integral_one_metricRiemannianVolume [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    ∫ _ : M, (1 : ℝ) ∂metricRiemannianVolume I M g = metricTotalVolume I M g := by
  rw [integral_const, smul_eq_mul, mul_one, metricTotalVolume_def]

end MetricVolume

/-! ### 2. First Variation of Riemannian Volume and Exponential Comparison -/

section VolumeFirstVariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem hasDerivAt_and_contMDiffOn_timeDeriv
    {φ : ℝ → M → ℝ} {W : Set (ℝ × M)} (hW : IsOpen W)
    (hφ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry φ) W) :
    (∀ q ∈ W, HasDerivAt (fun r ↦ φ r q.2)
        (mvfderiv (𝓘(ℝ).prod I) (uncurry φ) q ((1 : ℝ), (0 : E))) q.1) ∧
      ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
        (fun q : ℝ × M ↦ mvfderiv (𝓘(ℝ).prod I) (uncurry φ) q ((1 : ℝ), (0 : E))) W := by
  refine ⟨fun ⟨τ, x⟩ hq ↦ ?_, fun q hq ↦ ?_⟩
  · have hpair : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ).prod I) (fun r : ℝ ↦ (r, x)) τ
        ((1 : ℝ →L[ℝ] ℝ).smulRight ((1 : ℝ), (0 : E))) := by
      refine ((hasMFDerivAt_id (I := 𝓘(ℝ)) τ).prodMk
        (hasMFDerivAt_const (I := 𝓘(ℝ)) x τ)).congr_mfderiv ?_
      apply ContinuousLinearMap.ext_ring
      change ((1 : ℝ), (0 : E)) = (1 : ℝ) • ((1 : ℝ), (0 : E)); rw [one_smul]
    exact hasDerivAt_comp_curve
      ((hφ.contMDiffAt (hW.mem_nhds hq)).mdifferentiableAt (by simp)) hpair
  · have h1 : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ).tangent ∞
        (fun r : ℝ ↦ (⟨r, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) q.1 :=
      (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const) q.1
    have h0 : ContMDiffAt I I.tangent ∞
        (fun y : M ↦ TotalSpace.mk' E (E := TangentSpace I) y (0 : E)) q.2 :=
      contMDiff_zeroSection (𝕜 := ℝ) (F := E) (E := TangentSpace I) (n := ∞) q.2
    have hsym := contMDiff_equivTangentBundleProd_symm
      (I := 𝓘(ℝ)) (M := ℝ) (I' := I) (M' := M) (n := ∞) (⟨q.1, (1 : ℝ)⟩, ⟨q.2, (0 : E)⟩)
    exact (((hφ.contMDiffAt (hW.mem_nhds hq)).contMDiffAt_mvfderiv_apply (m := ∞) (by simp)).comp
      q (hsym.comp q ((h1.comp q contMDiffAt_fst).prodMk
        (h0.comp q contMDiffAt_snd)))).contMDiffWithinAt

private def metricChartGram
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (α x : M) :
    Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ :=
  Matrix.of fun i j ↦ g.inner x (chartLocalFrame (I := I) α i x) (chartLocalFrame (I := I) α j x)

private def metricChartDensity
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (α x : M) : ℝ :=
  Real.sqrt (metricChartGram (I := I) g α x).det

omit [T2Space M] in
private theorem metricChartGram_eq_chartGramMatrix
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (α x : M) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
    metricChartGram (I := I) g α x = chartGramMatrix (I := I) α x := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
    ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
  ext i j; dsimp only [metricChartGram]
  rw [Matrix.of_apply, Riemannian.Tensor.chartGramMatrix_apply]; rfl

omit [T2Space M] in
private theorem metricChartDensity_eq_chartVolumeDensity
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (α x : M) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
    metricChartDensity (I := I) g α x = chartVolumeDensity (I := I) α x := by
  dsimp only [metricChartDensity]
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
    ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
  rw [metricChartGram_eq_chartGramMatrix, chartVolumeDensity_def]

omit [T2Space M] in
private theorem metricChartGram_det_pos
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (α : M) {x : M}
    (hx : x ∈ (chartAt H α).source) :
    0 < (metricChartGram (I := I) g α x).det := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
    ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
  rw [metricChartGram_eq_chartGramMatrix]
  exact chartGramMatrix_det_pos α (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)

omit [T2Space M] in
private theorem metricChartDensity_pos
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (α : M) {x : M}
    (hx : x ∈ (chartAt H α).source) :
    0 < metricChartDensity (I := I) g α x :=
  Real.sqrt_pos.mpr (metricChartGram_det_pos g α hx)

omit [T2Space M] in
private theorem contMDiffOn_metricChartGram_entry
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ}
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (U ×ˢ Set.univ))
    (α : M) (i j : Fin (finrank ℝ E)) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M ↦ metricChartGram (I := I) (g q.1) α q.2 i j)
      (U ×ˢ (chartAt H α).source) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hfr (k : Fin (finrank ℝ E)) : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' E q.2 (chartLocalFrame (I := I) α k q.2))
      (U ×ˢ (chartAt H α).source) :=
    (contMDiffOn_chartLocalFrame (I := I) (n := ∞) α k).comp contMDiffOn_snd
      fun q hq ↦ by simpa only [mem_preimage, TangentBundle.trivializationAt_baseSet] using hq.2
  have hg' := (hg.mono (prod_mono Subset.rfl (subset_univ _))).clm_bundle_apply₂
    (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) (hfr i) (hfr j)
  exact fun q hq ↦ (contMDiffWithinAt_totalSpace_iff.mp (hg' q hq)).2

omit [T2Space M] in
private theorem trace_inv_metricChartGram_mul_eq_trace_inverse_comp
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (α : M) {x : M} (hx : x ∈ (chartAt H α).source)
    (h : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hsymm : ∀ v w, h v w = h w v) :
    let G := metricChartGram (I := I) g α x
    let H := Matrix.of fun i j ↦
      h (chartLocalFrame (I := I) α i x) (chartLocalFrame (I := I) α j x)
    Matrix.trace (G⁻¹ * H) =
      LinearMap.trace ℝ (TangentSpace I x)
        (((g.toNondegenerateMetric x).inverse).comp h).toLinearMap := by
  let e := trivializationAt E (TangentSpace I) α
  have hx' : x ∈ e.baseSet := by simpa only [e, TangentBundle.trivializationAt_baseSet] using hx
  let bx : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) := e.basisAt (Module.finBasis ℝ E) hx'
  have hbx (i : Fin (finrank ℝ E)) : bx i = chartLocalFrame (I := I) α i x :=
    (chartLocalFrame_apply_of_mem_chart_source α hx i).symm
  let A : TangentSpace I x →L[ℝ] TangentSpace I x := (g.toNondegenerateMetric x).inverse.comp h
  let M_A := LinearMap.toMatrix bx bx A.toLinearMap
  let G := metricChartGram (I := I) g α x
  let H := Matrix.of fun i j ↦
    h (chartLocalFrame (I := I) α i x) (chartLocalFrame (I := I) α j x)
  have hGM : G * M_A = H := by
    ext i j; dsimp only [H]
    rw [Matrix.mul_apply, Matrix.of_apply, ← hbx i, ← hbx j]
    have hinv := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (bx i))
      ((g.toNondegenerateMetric.isInvertible x).self_apply_inverse (h (bx j)))
    have hinner : g.inner x (bx i) (A (bx j)) = h (bx i) (bx j) := by
      rw [hsymm (bx i) (bx j), ← g.toNondegenerateMetric_apply, g.toNondegenerateMetric.apply_comm]
      exact hinv
    have hrepr : A (bx j) = ∑ k, M_A k j • bx k := by
      conv_lhs => rw [← bx.sum_repr (A (bx j))]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [M_A, LinearMap.toMatrix_apply]
    rw [← hinner, hrepr, map_sum]; simp_rw [map_smul, smul_eq_mul, hbx]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [G, metricChartGram]; rw [Matrix.of_apply, mul_comm]
  have hM : M_A = G⁻¹ * H := by
    rw [← hGM, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (metricChartGram_det_pos g α hx).ne'.isUnit, Matrix.one_mul]
  dsimp only; rw [← hM, LinearMap.trace_eq_matrix_trace ℝ bx]

private theorem continuousOn_trace_inv_mul {α : Type*} [TopologicalSpace α]
    {n : ℕ} {s : Set α} {G H : α → Matrix (Fin n) (Fin n) ℝ}
    (hG : ∀ i j, ContinuousOn (fun p ↦ G p i j) s)
    (hH : ∀ i j, ContinuousOn (fun p ↦ H p i j) s)
    (hdet : ∀ p ∈ s, (G p).det ≠ 0) :
    ContinuousOn (fun p ↦ Matrix.trace ((G p)⁻¹ * H p)) s := by
  classical
  have hdet_on : ContinuousOn (fun p ↦ (G p).det) s := by
    simp_rw [Matrix.det_apply]
    exact continuousOn_finsetSum _ fun σ _ ↦
      (continuousOn_finsetProd _ fun i _ ↦ hG _ _).const_smul _
  have hadj (i j : Fin n) : ContinuousOn (fun p ↦ (G p).adjugate i j) s := by
    simp_rw [Matrix.adjugate_apply, Matrix.det_apply]
    refine continuousOn_finsetSum _ fun σ _ ↦ (continuousOn_finsetProd _ fun l _ ↦ ?_).const_smul _
    by_cases hlj : σ l = j
    · simp only [Matrix.updateRow_apply, hlj, ↓reduceIte]; exact continuousOn_const
    · simp only [Matrix.updateRow_apply, hlj, ↓reduceIte]; exact hG _ _
  have hinv (i j : Fin n) : ContinuousOn (fun p ↦ (G p)⁻¹ i j) s := by
    have heq : (fun p ↦ (G p)⁻¹ i j) = fun p ↦ ((G p).det)⁻¹ * (G p).adjugate i j := by
      funext p; rw [Matrix.inv_def]; simp [Ring.inverse_eq_inv]
    rw [heq]; exact (hdet_on.inv₀ hdet).mul (hadj i j)
  dsimp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  exact continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun l _ ↦
    (hinv i l).mul (hH l i)

omit [T2Space M] in
private theorem continuous_trace_deriv_metricFamily
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (U ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ U)
    {h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hderiv_g : ∀ y (v w : TangentSpace I y), HasDerivAt (fun τ ↦ (g τ).inner y v w) (h y v w) t) :
    Continuous (fun y : M ↦
      LinearMap.trace ℝ (TangentSpace I y)
        (((g t).toNondegenerateMetric y).inverse.comp (h y)).toLinearMap) := by
  have hsymm (y : M) (v w : TangentSpace I y) : h y v w = h y w v :=
    (hderiv_g y v w).unique ((hderiv_g y w v).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
      dsimp only
      rw [← (g τ).toNondegenerateMetric_apply, (g τ).toNondegenerateMetric.apply_comm,
        (g τ).toNondegenerateMetric_apply]))
  rw [continuous_iff_continuousAt]; intro α
  have hG_on : ∀ i j, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (uncurry fun r y ↦ metricChartGram (I := I) (g r) α y i j)
      (U ×ˢ (chartAt H α).source) := fun i j ↦ contMDiffOn_metricChartGram_entry hg α i j
  have htr_on := continuousOn_trace_inv_mul (s := (chartAt H α).source)
    (G := fun y ↦ metricChartGram (I := I) (g t) α y)
    (H := fun y ↦ Matrix.of fun i j ↦
      h y (chartLocalFrame (I := I) α i y) (chartLocalFrame (I := I) α j y))
    (fun i j ↦ (hG_on i j).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy ↦ ⟨ht, hy⟩)
    (fun i j ↦ by
      have hd := hasDerivAt_and_contMDiffOn_timeDeriv
        (hU.prod (chartAt H α).open_source) (hG_on i j)
      exact (hd.2.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y (hy : y ∈ (chartAt H α).source) ↦ (⟨ht, hy⟩ : (t, y) ∈ _ ×ˢ _)).congr
        fun y hy ↦ ((hd.1 (t, y) ⟨ht, hy⟩).unique (hderiv_g y _ _)).symm)
    (fun y hy ↦ (metricChartGram_det_pos (g t) α hy).ne')
  refine (htr_on.continuousAt ((chartAt H α).open_source.mem_nhds
    (mem_chart_source H α))).congr ?_
  filter_upwards [(chartAt H α).open_source.mem_nhds (mem_chart_source H α)] with y hy
  exact trace_inv_metricChartGram_mul_eq_trace_inverse_comp (g t) α hy (h y) (hsymm y)

omit [T2Space M] in
private theorem hasDerivAt_metricChartDensity
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (U ×ˢ Set.univ))
    (α : M) {x : M} (hx : x ∈ (chartAt H α).source) {τ : ℝ} (hτ : τ ∈ U) :
    let G := metricChartGram (I := I) (g τ) α x
    let H := Matrix.of fun i j ↦
      mvfderiv (𝓘(ℝ).prod I)
        (uncurry fun r y ↦ metricChartGram (I := I) (g r) α y i j) (τ, x) ((1 : ℝ), (0 : E))
    HasDerivAt (fun r ↦ metricChartDensity (I := I) (g r) α x)
      ((1 / 2 : ℝ) * metricChartDensity (I := I) (g τ) α x * Matrix.trace (G⁻¹ * H)) τ := by
  have hG_on : ∀ i j, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (uncurry fun r y ↦ metricChartGram (I := I) (g r) α y i j)
      (U ×ˢ (chartAt H α).source) := fun i j ↦ contMDiffOn_metricChartGram_entry hg α i j
  have hG_deriv (i j : Fin (finrank ℝ E)) :=
    (hasDerivAt_and_contMDiffOn_timeDeriv (hU.prod (chartAt H α).open_source)
      (hG_on i j)).1 (τ, x) ⟨hτ, hx⟩
  let G := metricChartGram (I := I) (g τ) α x
  let H := Matrix.of fun i j ↦
    mvfderiv (𝓘(ℝ).prod I)
      (uncurry fun r y ↦ metricChartGram (I := I) (g r) α y i j) (τ, x) ((1 : ℝ), (0 : E))
  have hdecomp (M_ : Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ) :
      M_ = ∑ i, ∑ j, M_ i j • Matrix.single i j (1 : ℝ) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, ite_and]; simp
  have hG_at : HasDerivAt (fun r ↦ metricChartGram (I := I) (g r) α x) H τ :=
    ((HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (hG_deriv i j).smul_const (Matrix.single i j (1 : ℝ))).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ hdecomp (metricChartGram (I := I) (g r) α x))).congr_deriv
      (hdecomp H).symm
  have hdet_pos : 0 < G.det := metricChartGram_det_pos (g τ) α hx
  have hsqrt := (Real.hasDerivAt_sqrt hdet_pos.ne').comp τ
    (((Matrix.hasFDerivAt_det hdet_pos.ne'.isUnit).comp_hasDerivAt τ hG_at).congr_deriv rfl)
  change HasDerivAt (fun r ↦ metricChartDensity (I := I) (g r) α x)
    (1 / (2 * Real.sqrt G.det) * (G.det * Matrix.trace (G⁻¹ * H))) τ at hsqrt
  refine hsqrt.congr_deriv ?_
  have hpos := metricChartDensity_pos (g τ) α hx
  have hsq : G.det = metricChartDensity (I := I) (g τ) α x ^ 2 :=
    (Real.sq_sqrt hdet_pos.le).symm
  rw [show Real.sqrt G.det = metricChartDensity (I := I) (g τ) α x from rfl, hsq]
  dsimp only [G, H]; field_simp [hpos.ne']

/-- First variation of a single partition-of-unity piece `∫ ρ_α F τ dV_{g(τ)}`
inside `chartAt H α`. -/
private theorem hasDerivAt_integral_chartPiece [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (U ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ U)
    {h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hderiv_g : ∀ y (v w : TangentSpace I y), HasDerivAt (fun τ ↦ (g τ).inner y v w) (h y v w) t)
    (hsymm : ∀ y (v w : TangentSpace I y), h y v w = h y w v)
    {F : ℝ → M → ℝ}
    (hF : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry F) (U ×ˢ Set.univ))
    {F_t : M → ℝ} (hderiv_F : ∀ y : M, HasDerivAt (fun τ ↦ F τ y) (F_t y) t)
    {α : M} {ρ_α : M → ℝ} (hρ_cont : Continuous ρ_α)
    (hK_sub : tsupport ρ_α ⊆ (chartAt H α).source) :
    HasDerivAt (fun τ ↦ ∫ x, ρ_α x * F τ x ∂metricRiemannianVolume I M (g τ))
      (∫ x, ρ_α x * (F_t x + (1 / 2 : ℝ) * F t x *
        LinearMap.trace ℝ (TangentSpace I x)
          (((g t).toNondegenerateMetric x).inverse.comp (h x)).toLinearMap)
        ∂metricRiemannianVolume I M (g t)) t := by
  let K : Set M := tsupport ρ_α
  have hK_comp : IsCompact K := (isClosed_tsupport _).isCompact
  have hK_sub' : K ⊆ (extChartAt I α).source := by simpa only [extChartAt_source] using hK_sub
  let k : Set E := (extChartAt I α) '' K
  have hk_comp : IsCompact k :=
    hK_comp.image_of_continuousOn ((continuousOn_extChartAt α).mono hK_sub')
  have hk_target : k ⊆ (extChartAt I α).target :=
    ((extChartAt I α).mapsTo.mono_left hK_sub').image_subset
  let x_of : E → M := (extChartAt I α).symm
  have hx_of_maps : MapsTo x_of k (chartAt H α).source := fun z hz ↦ by
    rw [← extChartAt_source (I := I)]; exact (extChartAt I α).map_target (hk_target hz)
  have hG_on : ∀ i j, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (uncurry fun r y ↦ metricChartGram (I := I) (g r) α y i j)
      (U ×ˢ (chartAt H α).source) := fun i j ↦ contMDiffOn_metricChartGram_entry hg α i j
  have hG_deriv (i j : Fin (finrank ℝ E)) :=
    hasDerivAt_and_contMDiffOn_timeDeriv (hU.prod (chartAt H α).open_source) (hG_on i j)
  have hF_deriv := hasDerivAt_and_contMDiffOn_timeDeriv (hU.prod isOpen_univ) hF
  let G_c : ℝ → E → Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ :=
    fun τ z ↦ metricChartGram (I := I) (g τ) α (x_of z)
  let H_c : ℝ → E → Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ :=
    fun τ z ↦ Matrix.of fun i j ↦ mvfderiv (𝓘(ℝ).prod I)
      (uncurry fun r y ↦ metricChartGram (I := I) (g r) α y i j) (τ, x_of z) ((1 : ℝ), (0 : E))
  let dens_c : ℝ → E → ℝ := fun τ z ↦ metricChartDensity (I := I) (g τ) α (x_of z)
  let F'_c : ℝ → E → ℝ :=
    fun τ z ↦ mvfderiv (𝓘(ℝ).prod I) (uncurry F) (τ, x_of z) ((1 : ℝ), (0 : E))
  let Φ : ℝ → E → ℝ := fun τ z ↦ ρ_α (x_of z) * (dens_c τ z * F τ (x_of z))
  let Φ' : ℝ → E → ℝ := fun τ z ↦ ρ_α (x_of z) * (dens_c τ z * F'_c τ z +
    (1 / 2 : ℝ) * dens_c τ z * F τ (x_of z) * Matrix.trace ((G_c τ z)⁻¹ * H_c τ z))
  have hpair_cont : ContinuousOn (fun p : ℝ × E ↦ (p.1, x_of p.2)) (U ×ˢ k) :=
    continuousOn_fst.prodMk ((continuousOn_extChartAt_symm α).comp continuousOn_snd
      fun _ hp ↦ hk_target hp.2)
  have hG_c_cont (i j : Fin (finrank ℝ E)) :
      ContinuousOn (fun p : ℝ × E ↦ G_c p.1 p.2 i j) (U ×ˢ k) :=
    (hG_on i j).continuousOn.comp hpair_cont fun p hp ↦ ⟨hp.1, hx_of_maps hp.2⟩
  have hdens_c_cont : ContinuousOn (fun p : ℝ × E ↦ dens_c p.1 p.2) (U ×ˢ k) :=
    Real.continuous_sqrt.comp_continuousOn (by
      simp_rw [Matrix.det_apply]
      exact continuousOn_finsetSum _ fun σ _ ↦
        (continuousOn_finsetProd _ fun i _ ↦ hG_c_cont _ _).const_smul _)
  have hρ_c_cont : ContinuousOn (fun p : ℝ × E ↦ ρ_α (x_of p.2)) (U ×ˢ k) :=
    hρ_cont.comp_continuousOn ((continuousOn_extChartAt_symm α).comp continuousOn_snd
      fun _ hp ↦ hk_target hp.2)
  have htr_c_cont : ContinuousOn (fun p : ℝ × E ↦ Matrix.trace ((G_c p.1 p.2)⁻¹ * H_c p.1 p.2))
      (U ×ˢ k) :=
    continuousOn_trace_inv_mul hG_c_cont
      (fun i j ↦ (hG_deriv i j).2.continuousOn.comp hpair_cont fun p hp ↦ ⟨hp.1, hx_of_maps hp.2⟩)
      fun p hp ↦ (metricChartGram_det_pos (g p.1) α (hx_of_maps hp.2)).ne'
  have hΦ_cont : ContinuousOn Φ.uncurry (U ×ˢ k) :=
    hρ_c_cont.mul (hdens_c_cont.mul (hF.continuousOn.comp hpair_cont fun p hp ↦ ⟨hp.1, mem_univ _⟩))
  have hΦ'_cont : ContinuousOn (uncurry Φ') (U ×ˢ k) :=
    hρ_c_cont.mul ((hdens_c_cont.mul (hF_deriv.2.continuousOn.comp hpair_cont
        fun p hp ↦ ⟨hp.1, mem_univ _⟩)).add
      (((continuousOn_const.mul hdens_c_cont).mul
        (hF.continuousOn.comp hpair_cont fun p hp ↦ ⟨hp.1, mem_univ _⟩)).mul htr_c_cont))
  have hΦ_deriv (z : E) (hz : z ∈ k) (τ : ℝ) (hτ : τ ∈ U) :
      HasDerivAt (fun r ↦ Φ r z) (Φ' τ z) τ :=
    (((hasDerivAt_metricChartDensity hU hg α (hx_of_maps hz) hτ).mul
      (hF_deriv.1 (τ, x_of z) ⟨hτ, mem_univ _⟩)).const_mul (ρ_α (x_of z))).congr_deriv (by ring)
  have hΦ_fderiv_cont :
      ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (fun r ↦ Φ r p.2) p.1) (U ×ˢ k) := by
    let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)
    refine (L.continuous.comp_continuousOn hΦ'_cont).congr fun p hp ↦ ?_
    rw [(hΦ_deriv p.2 hp.2 p.1 hp.1).hasFDerivAt.fderiv]; ext; simp [L]; rfl
  have hFTC := hasFDerivAt_integral_of_continuousOn_fderiv
    (μ := (Module.finBasis ℝ E).addHaar) (hU.mem_nhds ht) hk_comp hk_comp.measurableSet
    hk_comp.measure_lt_top.ne Subset.rfl hΦ_cont
    (fun z hz τ hτ ↦ (hΦ_deriv z hz τ hτ).differentiableAt.differentiableWithinAt) hΦ_fderiv_cont
  have hFTC_deriv : HasDerivAt (fun τ ↦ ∫ z in k, Φ τ z ∂(Module.finBasis ℝ E).addHaar)
      (∫ z in k, Φ' t z ∂(Module.finBasis ℝ E).addHaar) t := by
    have hfderiv_int : IntegrableOn (fun z ↦ fderiv ℝ (fun r ↦ Φ r z) t) k
        (Module.finBasis ℝ E).addHaar :=
      (hΦ_fderiv_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun z hz ↦ ⟨ht, hz⟩).integrableOn_compact hk_comp
    refine hFTC.hasDerivAt.congr_deriv ?_
    rw [ContinuousLinearMap.integral_apply hfderiv_int]
    refine setIntegral_congr_fun hk_comp.measurableSet fun z hz ↦ ?_
    rw [(hΦ_deriv z hz t ht).hasFDerivAt.fderiv]; simp
  have hcoord_eq (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
      (ψ : M → ℝ) :
      ∫ x, ρ_α x * ψ x ∂metricRiemannianVolume I M g₀ =
        ∫ z in k, ρ_α (x_of z) * (metricChartDensity (I := I) g₀ α (x_of z) * ψ (x_of z))
          ∂(Module.finBasis ℝ E).addHaar := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport hx, zero_mul], metricRiemannianVolume_def]
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨g₀.toContinuousRiemannianMetric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      Bundle.instIsContinuousRiemannianBundle g₀.toContinuousRiemannianMetric
    rw [TauCeti.setIntegral_riemannianVolume_of_subset hK_sub hK_comp.measurableSet]
    refine setIntegral_congr_fun hk_comp.measurableSet fun z _ ↦ ?_
    dsimp only [x_of]; rw [← metricChartDensity_eq_chartVolumeDensity (I := I) g₀ α _, smul_eq_mul]
    ring
  have hRHS : ∫ x, ρ_α x * (F_t x + (1 / 2 : ℝ) * F t x *
      LinearMap.trace ℝ (TangentSpace I x)
        (((g t).toNondegenerateMetric x).inverse.comp (h x)).toLinearMap)
      ∂metricRiemannianVolume I M (g t) =
      ∫ z in k, Φ' t z ∂(Module.finBasis ℝ E).addHaar := by
    rw [hcoord_eq (g t) _]
    refine setIntegral_congr_fun hk_comp.measurableSet fun z hz ↦ ?_
    have hy_src : x_of z ∈ (chartAt H α).source := hx_of_maps hz
    have hFt_eq : F'_c t z = F_t (x_of z) :=
      (hF_deriv.1 (t, x_of z) ⟨ht, mem_univ _⟩).unique (hderiv_F (x_of z))
    have hH_eq : H_c t z = Matrix.of fun i j ↦
        h (x_of z) (chartLocalFrame (I := I) α i (x_of z))
          (chartLocalFrame (I := I) α j (x_of z)) := by
      ext i j; exact (hG_deriv i j).1 (t, x_of z) ⟨ht, hy_src⟩ |>.unique (hderiv_g (x_of z) _ _)
    have htr_eq : Matrix.trace ((G_c t z)⁻¹ * H_c t z) =
        LinearMap.trace ℝ (TangentSpace I (x_of z))
          (((g t).toNondegenerateMetric (x_of z)).inverse.comp (h (x_of z))).toLinearMap := by
      rw [hH_eq]
      exact trace_inv_metricChartGram_mul_eq_trace_inverse_comp (g t) α hy_src (h (x_of z))
        (hsymm (x_of z))
    dsimp only [Φ', dens_c]; rw [hFt_eq, htr_eq]; ring
  rw [show (fun τ ↦ ∫ x, ρ_α x * F τ x ∂metricRiemannianVolume I M (g τ)) =
      fun τ ↦ ∫ z in k, Φ τ z ∂(Module.finBasis ℝ E).addHaar from
        funext fun τ ↦ hcoord_eq (g τ) (F τ),
    hRHS]
  exact hFTC_deriv

/-- **First variation of Riemannian integrals under a general smooth metric family**:
if `(τ, x) ↦ g(τ)_x` and `(τ, x) ↦ F(τ, x)` are jointly `C^∞` on `U ×ˢ univ` (`IsOpen U`),
`∂_τ g(τ) = h` at `t ∈ U`, and `∂_τ F(τ, x) = F_t x` at `t`, then
`∂_τ (∫ x, F τ x dV_{g(τ)})|_{τ = t} = ∫ x, (F_t x + (1/2) F t x tr_{g(t)} h x) dV_{g(t)}`. -/
theorem hasDerivAt_integral_metricFamily [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (U ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ U)
    {h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hderiv_g : ∀ y (v w : TangentSpace I y), HasDerivAt (fun τ ↦ (g τ).inner y v w) (h y v w) t)
    {F : ℝ → M → ℝ}
    (hF : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry F) (U ×ˢ Set.univ))
    {F_t : M → ℝ} (hderiv_F : ∀ y : M, HasDerivAt (fun τ ↦ F τ y) (F_t y) t) :
    HasDerivAt (fun τ ↦ ∫ x, F τ x ∂metricRiemannianVolume I M (g τ))
      (∫ x, (F_t x + (1 / 2 : ℝ) * F t x *
        LinearMap.trace ℝ (TangentSpace I x)
          (((g t).toNondegenerateMetric x).inverse.comp (h x)).toLinearMap)
        ∂metricRiemannianVolume I M (g t)) t := by
  classical
  have hsymm (y : M) (v w : TangentSpace I y) : h y v w = h y w v :=
    (hderiv_g y v w).unique ((hderiv_g y w v).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
      dsimp only
      rw [← (g τ).toNondegenerateMetric_apply, (g τ).toNondegenerateMetric.apply_comm,
        (g τ).toNondegenerateMetric_apply]))
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source I M
  have hfin := ρ.toPartitionOfUnity.locallyFinite_tsupport.finite_nonempty_inter_compact
    isCompact_univ
  set s : Finset M := hfin.toFinset
  have hsum_ρ (x : M) : ∑ α ∈ s, ρ α x = 1 := ρ.sum_finsupport' x (mem_univ x) fun α hα ↦
    hfin.mem_toFinset.mpr ⟨x, subset_tsupport (ρ α)
      (by simpa [SmoothPartitionOfUnity.mem_finsupport] using hα), mem_univ x⟩
  have hF_deriv := hasDerivAt_and_contMDiffOn_timeDeriv (hU.prod isOpen_univ) hF
  have hF_slice_cont (τ : ℝ) (hτ : τ ∈ U) : Continuous (F τ) :=
    hF.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦ ⟨hτ, mem_univ x⟩
  have hFt_cont : Continuous F_t :=
    (hF_deriv.2.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      fun x ↦ ⟨ht, mem_univ x⟩).congr
      fun x ↦ (hF_deriv.1 (t, x) ⟨ht, mem_univ x⟩).unique (hderiv_F x)
  let integrand : M → ℝ := fun x ↦ F_t x + (1 / 2 : ℝ) * F t x *
    LinearMap.trace ℝ (TangentSpace I x)
      (((g t).toNondegenerateMetric x).inverse.comp (h x)).toLinearMap
  have hintegrand_cont : Continuous integrand :=
    hFt_cont.add ((continuous_const.mul (hF_slice_cont t ht)).mul
      (continuous_trace_deriv_metricFamily hU hg ht hderiv_g))
  have hsum_deriv :
      HasDerivAt (fun τ ↦ ∑ α ∈ s, ∫ x, ρ α x * F τ x ∂metricRiemannianVolume I M (g τ))
        (∑ α ∈ s, ∫ x, ρ α x * integrand x ∂metricRiemannianVolume I M (g t)) t :=
    HasDerivAt.fun_sum fun α _ ↦
      hasDerivAt_integral_chartPiece hU hg ht hderiv_g hsymm hF hderiv_F
        (ρ α).contMDiff.continuous (hρ α)
  have hLHS_ev : (fun τ ↦ ∫ x, F τ x ∂metricRiemannianVolume I M (g τ)) =ᶠ[𝓝 t]
      fun τ ↦ ∑ α ∈ s, ∫ x, ρ α x * F τ x ∂metricRiemannianVolume I M (g τ) := by
    filter_upwards [hU.mem_nhds ht] with τ hτ
    let _ := isFiniteMeasure_metricRiemannianVolume (I := I) (M := M) (g τ)
    have hsum : ∑ α ∈ s, ∫ x, ρ α x * F τ x ∂metricRiemannianVolume I M (g τ) =
        ∫ x, ∑ α ∈ s, ρ α x * F τ x ∂metricRiemannianVolume I M (g τ) := by
      simp_rw [← Pi.mul_apply (f := ⇑(ρ _)) (g := F τ)]
      rw [← integral_finsetSum s fun α _ ↦ ((ρ α).contMDiff.continuous.mul
        (hF_slice_cont τ hτ)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    rw [hsum]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp; rw [← Finset.sum_mul, hsum_ρ, one_mul])
  have hRHS_eq : ∑ α ∈ s, ∫ x, ρ α x * integrand x ∂metricRiemannianVolume I M (g t) =
      ∫ x, integrand x ∂metricRiemannianVolume I M (g t) := by
    let _ := isFiniteMeasure_metricRiemannianVolume (I := I) (M := M) (g t)
    have hsum : ∑ α ∈ s, ∫ x, ρ α x * integrand x ∂metricRiemannianVolume I M (g t) =
        ∫ x, ∑ α ∈ s, ρ α x * integrand x ∂metricRiemannianVolume I M (g t) := by
      simp_rw [← Pi.mul_apply (f := ⇑(ρ _)) (g := integrand)]
      rw [← integral_finsetSum s fun α _ ↦ ((ρ α).contMDiff.continuous.mul
        hintegrand_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    rw [hsum]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp; rw [← Finset.sum_mul, hsum_ρ, one_mul])
  exact (hsum_deriv.congr_of_eventuallyEq hLHS_ev).congr_deriv hRHS_eq

/-- **First variation of weighted integrals along Hamilton's Ricci flow** (`∂_t g = -2 Ric`):
`∂_t ∫ F dV_{g(t)} = ∫ (∂_t F - F R_{g(t)}) dV_{g(t)}`. -/
theorem IsSmoothRicciFlowOn.hasDerivAt_integral [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothRicciFlowOn g U) {t : ℝ} (ht : t ∈ U)
    {F : ℝ → M → ℝ}
    (hF : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry F) (U ×ˢ Set.univ))
    {F_t : M → ℝ} (hderiv_F : ∀ y : M, HasDerivAt (fun τ ↦ F τ y) (F_t y) t) :
    HasDerivAt (fun τ ↦ ∫ x, F τ x ∂metricRiemannianVolume I M (g τ))
      (∫ x, (F_t x - F t x * metricScalarCurvature (g t) x)
        ∂metricRiemannianVolume I M (g t)) t := by
  let h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ (-2 : ℝ) • metricRicciCLM (g t) y
  have hderiv_g : ∀ y (v w : TangentSpace I y),
      HasDerivAt (fun τ ↦ (g τ).inner y v w) (h y v w) t := fun y v w ↦ by
    let _ : T2Space (WithMetric (g t)) := (WithMetric.homeomorph (g t)).symm.t2Space
    refine (hg.flow t ht y v w).congr_deriv ?_
    simp only [h, smul_apply, smul_eq_mul, metricRicciCLM_eq_toNondegenerateMetric,
      ricciTensor_toNondegenerateMetric_eq_withMetric]
  refine (hasDerivAt_integral_metricFamily hU hg.smooth ht hderiv_g hF hderiv_F).congr_deriv
    (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
  have htr : LinearMap.trace ℝ (TangentSpace I x)
      (((g t).toNondegenerateMetric x).inverse.comp (h x)).toLinearMap =
      -2 * metricScalarCurvature (g t) x := by
    let _ := contMDiffCovariantDerivative_toNondegenerateMetric (g t)
    have hcomp : (((g t).toNondegenerateMetric x).inverse.comp (h x)).toLinearMap =
        (-2 : ℝ) • (((g t).toNondegenerateMetric x).inverse.comp
          ((g t).toNondegenerateMetric.leviCivitaConnection.ricciTensor x
            |>.toContinuousBilinearMap)).toLinearMap := by
      ext v
      simp only [h, ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.coe_coe, LinearMap.smul_apply, smul_apply, map_smul]
      congr 2; ext w; exact metricRicciCLM_eq_toNondegenerateMetric (g t) x v w
    rw [hcomp, map_smul, smul_eq_mul, metricScalarCurvature_eq_trace]
  dsimp only; rw [htr]; ring

/-- **First variation of total Riemannian volume along Hamilton's Ricci flow**:
`d/dt Vol(M, g(t)) = - ∫_M R_{g(t)} dV_{g(t)}`. -/
theorem IsSmoothRicciFlowOn.hasDerivAt_metricTotalVolume
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothRicciFlowOn g U) {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (fun τ ↦ metricTotalVolume I M (g τ))
      (- ∫ x, metricScalarCurvature (g t) x ∂metricRiemannianVolume I M (g t)) t := by
  have h := hg.hasDerivAt_integral hU ht (F := fun _ _ ↦ (1 : ℝ)) contMDiffOn_const
    (F_t := fun _ ↦ (0 : ℝ)) (fun y ↦ hasDerivAt_const t (1 : ℝ))
  simp_rw [integral_one_metricRiemannianVolume, zero_sub, one_mul] at h
  exact h.congr_deriv (integral_neg _)

private theorem metricScalarCurvature_ge_finrank_mul
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) {κ : ℝ}
    (hric : ∀ (x : M) (v : TangentSpace I x), κ * g.inner x v v ≤ metricRicciCLM g x v v)
    (x : M) : (finrank ℝ E : ℝ) * κ ≤ metricScalarCurvature g x := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [metricScalarCurvature_eq_scalarCurvature g (fun _ _ _ ↦ rfl) x,
    (leviCivitaConnection I M).scalarCurvature_eq_sum x b]
  calc
    (finrank ℝ E : ℝ) * κ = ∑ _ : Fin (finrank ℝ (TangentSpace I x)), κ := by
      simp [finrank_tangentSpace, mul_comm]
    _ ≤ ∑ i, (leviCivitaConnection I M).ricciTensor x (b i) (b i) :=
      Finset.sum_le_sum fun i _ ↦ by
        have h1 := hric x (b i)
        have h2 : g.inner x (b i) (b i) = 1 := by
          change inner ℝ (b i) (b i) = 1
          rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
        rwa [h2, mul_one, metricRicciCLM_eq_ricciTensorCLM g (fun _ _ _ ↦ rfl) x,
          ricciTensorCLM_apply] at h1

/-- **Exponential volume comparison under Ricci lower bound along Ricci flow**:
if `Ric_{g(t)} ≥ κ g(t)` on `[s, T]`, then
`exp(n * κ * (T - s)) * Vol(M, g(T)) ≤ Vol(M, g(s))` where `n = finrank ℝ E`. -/
theorem IsSmoothRicciFlowOn.metricTotalVolume_ge_exp_mul
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothRicciFlowOn g U)
    {s T κ : ℝ} (hsT : s ≤ T) (hsub : Icc s T ⊆ U)
    (hric : ∀ t ∈ Icc s T, ∀ (x : M) (v : TangentSpace I x),
      κ * (g t).inner x v v ≤ metricRicciCLM (g t) x v v) :
    Real.exp ((finrank ℝ E : ℝ) * κ * (T - s)) * metricTotalVolume I M (g T) ≤
      metricTotalVolume I M (g s) := by
  let n : ℝ := (finrank ℝ E : ℝ)
  let φ : ℝ → ℝ := fun t ↦ Real.exp (n * κ * (t - s)) * metricTotalVolume I M (g t)
  have hφ_deriv : ∀ t ∈ Icc s T, HasDerivWithinAt φ
      (Real.exp (n * κ * (t - s)) * (n * κ * metricTotalVolume I M (g t) -
        ∫ x, metricScalarCurvature (g t) x ∂metricRiemannianVolume I M (g t)))
      (Icc s T) t := fun t ht ↦ by
    have hexp : HasDerivAt (fun τ ↦ Real.exp (n * κ * (τ - s)))
        (Real.exp (n * κ * (t - s)) * (n * κ)) t :=
      (((hasDerivAt_id' t).sub_const s).const_mul (n * κ)).exp.congr_deriv (by ring)
    exact ((hexp.mul (hg.hasDerivAt_metricTotalVolume hU (hsub ht))).congr_deriv
      (by ring)).hasDerivWithinAt
  have hφ_nonpos : ∀ t ∈ interior (Icc s T),
      Real.exp (n * κ * (t - s)) * (n * κ * metricTotalVolume I M (g t) -
        ∫ x, metricScalarCurvature (g t) x ∂metricRiemannianVolume I M (g t)) ≤ 0 := fun t ht ↦ by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
      Bundle.instIsContMDiffRiemannianBundle (g t)
    let _ := isFiniteMeasure_metricRiemannianVolume (I := I) (M := M) (g t)
    have hscal_cont : Continuous (fun x : M ↦ metricScalarCurvature (g t) x) := by
      have hfun : (fun x : M ↦ metricScalarCurvature (g t) x) =
          (leviCivitaConnection I M).scalarCurvature :=
        funext fun x ↦ metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) x
      rw [hfun]; exact (leviCivitaConnection I M).contMDiff_scalarCurvature.continuous
    have hint_ge : n * κ * metricTotalVolume I M (g t) ≤
        ∫ x, metricScalarCurvature (g t) x ∂metricRiemannianVolume I M (g t) := by
      have hconst := integral_const (μ := metricRiemannianVolume I M (g t)) (n * κ)
      rw [smul_eq_mul, ← metricTotalVolume_def, mul_comm (metricTotalVolume I M (g t))] at hconst
      rw [← hconst]
      exact integral_mono (integrable_const _)
        (hscal_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (metricScalarCurvature_ge_finrank_mul (g t) (hric t (interior_subset ht)))
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hint_ge)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s T)
    (fun t ht ↦ (hφ_deriv t ht).continuousWithinAt)
    (fun t ht ↦ (hφ_deriv t (interior_subset ht)).mono interior_subset) hφ_nonpos
  simpa [φ, sub_self, mul_zero, Real.exp_zero, one_mul] using
    hanti (left_mem_Icc.mpr hsT) (right_mem_Icc.mpr hsT) hsT

end VolumeFirstVariation

/-! ### 3. Backward Heat Equation, Maximum Principles, and Gradient Estimates -/

section BackwardHeat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A jointly `C^∞` function `F : ℝ → M → ℝ` on `U ×ˢ Set.univ` solves the backward heat equation
along a smooth metric family `g` on `U` if `∂_t F = -Δ_{g(t)} F` on `U × M`. -/
structure IsBackwardHeatSolutionOn
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (F : ℝ → M → ℝ) (U : Set ℝ) : Prop where
  smooth : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry F) (U ×ˢ Set.univ)
  pde : ∀ t ∈ U, ∀ x : M,
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    HasDerivAt (fun τ ↦ F τ x) (-laplaceBeltrami I (F t) x) t

theorem isBackwardHeatSolutionOn_iff
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {F : ℝ → M → ℝ} {U : Set ℝ} :
    IsBackwardHeatSolutionOn g F U ↔
      ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry F) (U ×ˢ Set.univ) ∧
        ∀ t ∈ U, ∀ x : M,
          let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
          HasDerivAt (fun τ ↦ F τ x) (-laplaceBeltrami I (F t) x) t :=
  ⟨fun h ↦ ⟨h.smooth, h.pde⟩, fun h ↦ ⟨h.1, h.2⟩⟩

theorem IsBackwardHeatSolutionOn.mono
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {F : ℝ → M → ℝ} {U U' : Set ℝ} (hF : IsBackwardHeatSolutionOn g F U) (hsub : U' ⊆ U) :
    IsBackwardHeatSolutionOn g F U' :=
  ⟨hF.smooth.mono (prod_mono hsub Subset.rfl), fun t ht ↦ hF.pde t (hsub ht)⟩

theorem IsBackwardHeatSolutionOn.contMDiff_slice
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {F : ℝ → M → ℝ} {U : Set ℝ} (hF : IsBackwardHeatSolutionOn g F U)
    {t : ℝ} (ht : t ∈ U) : ContMDiff I 𝓘(ℝ) ∞ (F t) :=
  contMDiffOn_univ.mp (hF.smooth.comp
    ((contMDiff_const (c := t)).prodMk contMDiff_id).contMDiffOn fun x _ ↦ ⟨ht, mem_univ x⟩)

theorem IsBackwardHeatSolutionOn.const
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (c : ℝ) (U : Set ℝ) : IsBackwardHeatSolutionOn g (fun _ _ ↦ c) U :=
  ⟨contMDiffOn_const, fun t _ x ↦ by
    dsimp only
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    simpa only [laplaceBeltrami_const, neg_zero] using hasDerivAt_const t c⟩

theorem IsBackwardHeatSolutionOn.neg
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {F : ℝ → M → ℝ} {U : Set ℝ} (hF : IsBackwardHeatSolutionOn g F U) :
    IsBackwardHeatSolutionOn g (fun τ x ↦ -F τ x) U :=
  ⟨hF.smooth.neg, fun t ht x ↦ by
    dsimp only
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    have hlap := laplaceBeltrami_neg I ((hF.contMDiff_slice ht).of_le (by simp)) x
    exact (hF.pde t ht x).neg.congr_deriv (by
      change - -laplaceBeltrami I (F t) x = -laplaceBeltrami I (-F t) x; rw [hlap])⟩

theorem IsBackwardHeatSolutionOn.add
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {F₁ F₂ : ℝ → M → ℝ} {U : Set ℝ}
    (hF₁ : IsBackwardHeatSolutionOn g F₁ U) (hF₂ : IsBackwardHeatSolutionOn g F₂ U) :
    IsBackwardHeatSolutionOn g (fun τ x ↦ F₁ τ x + F₂ τ x) U :=
  ⟨hF₁.smooth.add hF₂.smooth, fun t ht x ↦ by
    dsimp only
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    have hlap := laplaceBeltrami_add I
      ((hF₁.contMDiff_slice ht).of_le (by simp)) ((hF₂.contMDiff_slice ht).of_le (by simp)) x
    exact ((hF₁.pde t ht x).add (hF₂.pde t ht x)).congr_deriv (by
      change -laplaceBeltrami I (F₁ t) x + -laplaceBeltrami I (F₂ t) x =
        -laplaceBeltrami I (F₁ t + F₂ t) x; rw [hlap]; ring)⟩

theorem IsBackwardHeatSolutionOn.smul_const
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {F : ℝ → M → ℝ} {U : Set ℝ} (c : ℝ) (hF : IsBackwardHeatSolutionOn g F U) :
    IsBackwardHeatSolutionOn g (fun τ x ↦ c * F τ x) U :=
  ⟨contMDiffOn_const.mul hF.smooth, fun t ht x ↦ by
    dsimp only
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    have hlap := laplaceBeltrami_smul I c ((hF.contMDiff_slice ht).of_le (by simp)) x
    exact ((hF.pde t ht x).const_mul c).congr_deriv (by
      change c * -laplaceBeltrami I (F t) x = -laplaceBeltrami I (c • F t) x; rw [hlap]; ring)⟩

theorem IsBackwardHeatSolutionOn.sub
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {F₁ F₂ : ℝ → M → ℝ} {U : Set ℝ}
    (hF₁ : IsBackwardHeatSolutionOn g F₁ U) (hF₂ : IsBackwardHeatSolutionOn g F₂ U) :
    IsBackwardHeatSolutionOn g (fun τ x ↦ F₁ τ x - F₂ τ x) U := by
  simpa only [sub_eq_add_neg] using hF₁.add hF₂.neg

/-- **Backward heat maximum principle (upper bound)**: `sup_M F(s, ·) ≤ sup_M F(T, ·)`
whenever `s ≤ T` and `[s, T] ⊆ U`. -/
theorem IsBackwardHeatSolutionOn.le_sSup [I.Boundaryless] [CompactSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {F : ℝ → M → ℝ} {U : Set ℝ} (hF : IsBackwardHeatSolutionOn g F U)
    {s T : ℝ} (hsT : s ≤ T) (hsub : Icc s T ⊆ U) (x : M) :
    F s x ≤ sSup (Set.range (F T)) := by
  have hbdd : BddAbove (Set.range (F T)) := by
    rw [← Set.image_univ]
    exact (isCompact_univ.image
      (hF.contMDiff_slice (hsub (right_mem_Icc.mpr hsT))).continuous).bddAbove
  have hsub_neg : ∀ r ∈ Icc (-T) (-s), -r ∈ U :=
    fun r hr ↦ hsub ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hneg_cont : Continuous (fun p : ℝ × M ↦ (-p.1, p.2)) :=
    continuous_fst.neg.prodMk continuous_snd
  have hu_cont : ContinuousOn (fun p : ℝ × M ↦ F (-p.1) p.2) (Icc (-T) (-s) ×ˢ univ) :=
    hF.smooth.continuousOn.comp hneg_cont.continuousOn
      fun p hp ↦ ⟨hsub_neg p.1 hp.1, mem_univ p.2⟩
  have h := parabolic_upper_bound_of_le_laplaceBeltrami (g := fun r ↦ g (-r))
    (a := -T) (b := -s) (neg_le_neg hsT) (u := fun r y ↦ F (-r) y)
    (u_t := fun r y ↦
      let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g (-r)).toRiemannianMetric⟩
      laplaceBeltrami I (F (-r)) y)
    (X := fun _ _ ↦ 0) (φ := fun _ ↦ sSup (Set.range (F T))) (φ' := fun _ ↦ 0)
    (F := fun _ _ ↦ 0) hu_cont
    (fun r hr ↦ (hF.contMDiff_slice (hsub_neg r ⟨hr.1.le, hr.2⟩)).of_le (by simp))
    (fun r hr y ↦ ((hF.pde (-r) (hsub_neg r ⟨hr.1.le, hr.2⟩) y).comp r (hasDerivAt_neg r)
      |>.congr_deriv (by ring)).hasDerivWithinAt)
    continuousOn_const (fun _ _ ↦ (hasDerivAt_const _ _).hasDerivWithinAt)
    (fun y ↦ by simpa only [neg_neg] using le_csSup hbdd (mem_range_self y))
    (fun _ _ ↦ le_rfl)
    (fun r _ y ↦ by
      dsimp only
      let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g (-r)).toRiemannianMetric⟩
      rw [inner_zero_left, add_zero, add_zero])
    ⟨0, fun _ _ _ _ ↦ by simp⟩
  simpa only [neg_neg] using h (-s) (right_mem_Icc.mpr (neg_le_neg hsT)) x

/-- **Backward heat maximum principle (lower bound)**: `inf_M F(T, ·) ≤ F(s, x)`
whenever `s ≤ T` and `[s, T] ⊆ U`. -/
theorem IsBackwardHeatSolutionOn.sInf_le [I.Boundaryless] [CompactSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {F : ℝ → M → ℝ} {U : Set ℝ} (hF : IsBackwardHeatSolutionOn g F U)
    {s T : ℝ} (hsT : s ≤ T) (hsub : Icc s T ⊆ U) (x : M) :
    sInf (Set.range (F T)) ≤ F s x := by
  have hbdd : BddBelow (Set.range (F T)) := by
    rw [← Set.image_univ]
    exact (isCompact_univ.image
      (hF.contMDiff_slice (hsub (right_mem_Icc.mpr hsT))).continuous).bddBelow
  rw [← neg_le_neg_iff]
  refine (hF.neg.le_sSup hsT hsub x).trans (csSup_le ⟨-F T x, x, rfl⟩ ?_)
  rintro _ ⟨y, rfl⟩; exact neg_le_neg (csInf_le hbdd ⟨y, rfl⟩)

/-- **Backward heat `L^∞` monotonicity**: `|F(s, x)| ≤ sup_M |F(T, ·)|`
whenever `s ≤ T` and `[s, T] ⊆ U`. -/
theorem IsBackwardHeatSolutionOn.abs_le_sSup [I.Boundaryless] [CompactSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {F : ℝ → M → ℝ} {U : Set ℝ} (hF : IsBackwardHeatSolutionOn g F U)
    {s T : ℝ} (hsT : s ≤ T) (hsub : Icc s T ⊆ U) (x : M) :
    |F s x| ≤ sSup (Set.range fun y ↦ |F T y|) := by
  have hbdd : BddAbove (Set.range fun y ↦ |F T y|) := by
    rw [← Set.image_univ]
    exact (isCompact_univ.image
      (hF.contMDiff_slice (hsub (right_mem_Icc.mpr hsT))).continuous.abs).bddAbove
  have hne : (Set.range (F T)).Nonempty := ⟨F T x, x, rfl⟩
  have hsup : sSup (Set.range (F T)) ≤ sSup (Set.range fun y ↦ |F T y|) :=
    csSup_le hne fun _ ⟨y, hy⟩ ↦ hy ▸ (le_abs_self _).trans (le_csSup hbdd ⟨y, rfl⟩)
  have hinf : -sSup (Set.range fun y ↦ |F T y|) ≤ sInf (Set.range (F T)) :=
    le_csInf hne fun _ ⟨y, hy⟩ ↦ hy ▸ neg_le.mp ((neg_le_abs _).trans (le_csSup hbdd ⟨y, rfl⟩))
  exact abs_le.mpr ⟨hinf.trans (hF.sInf_le hsT hsub x), (hF.le_sSup hsT hsub x).trans hsup⟩

/-- Intrinsic squared gradient norm `‖∇_g f(x)‖²_g` at `x : M`. -/
def metricGradNormSq
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (f : M → ℝ) (x : M) : ℝ :=
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  ‖mgradient I f x‖ ^ 2

/-- Intrinsic gradient norm `‖∇_g f(x)‖_g` at `x : M`. -/
def metricGradNorm
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (f : M → ℝ) (x : M) : ℝ :=
  Real.sqrt (metricGradNormSq g f x)

@[simp]
theorem metricGradNormSq_def
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (f : M → ℝ) (x : M) :
    metricGradNormSq g f x =
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
      ‖mgradient I f x‖ ^ 2) := by
  rw [metricGradNormSq]

@[simp]
theorem metricGradNorm_def
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (f : M → ℝ) (x : M) :
    metricGradNorm g f x = Real.sqrt (metricGradNormSq g f x) := by
  rw [metricGradNorm]

theorem metricGradNormSq_nonneg
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (f : M → ℝ) (x : M) : 0 ≤ metricGradNormSq g f x := by
  rw [metricGradNormSq_def]; exact sq_nonneg _

theorem metricGradNorm_nonneg
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (f : M → ℝ) (x : M) : 0 ≤ metricGradNorm g f x :=
  Real.sqrt_nonneg _

theorem metricGradNorm_sq
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (f : M → ℝ) (x : M) :
    metricGradNorm g f x ^ 2 = metricGradNormSq g f x :=
  Real.sq_sqrt (metricGradNormSq_nonneg g f x)

private theorem mgradient_eq_of_inner_eq
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg : ∀ y (v w : TangentSpace I y), g.inner y v w = inner ℝ v w) (f : M → ℝ) (y : M) :
    (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
     mgradient I f y) = mgradient I f y := by
  have houter (w : TangentSpace I y) :
      w = mgradient I f y ↔ ∀ v, inner ℝ w v = mvfderiv I f y v := eq_mgradient_iff
  dsimp only; refine (houter _).mpr fun v ↦ ?_; rw [← hg y _ v]
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  exact inner_mgradient v

private theorem laplaceBeltrami_eq_of_inner_eq
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg : ∀ y (v w : TangentSpace I y), g.inner y v w = inner ℝ v w)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) (x : M) :
    (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
     let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
       Bundle.instIsContMDiffRiemannianBundle g
     laplaceBeltrami I f x) = laplaceBeltrami I f x := by
  let _ := contMDiffCovariantDerivative_toNondegenerateMetric g
  let gf : Π y : M, TangentSpace I y := mgradient I f
  have hgrad_eq : (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨g.toRiemannianMetric⟩; mgradient I f) = gf :=
    funext (mgradient_eq_of_inner_eq g hg f)
  have hG_diff : MDiffAt (T% gf) x := mdifferentiable_mgradient (I := I) hf x
  have h1 : (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
        Bundle.instIsContMDiffRiemannianBundle g
      ∀ v : TangentSpace I x,
        CovariantDerivative.leviCivitaConnection I M gf x v =
          g.toNondegenerateMetric.leviCivitaConnection gf x v) := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
      Bundle.instIsContMDiffRiemannianBundle g
    exact fun v ↦ (g.toNondegenerateMetric.leviCivitaConnection_apply_eq_of_apply_eq_inner
      (fun z a b ↦ g.toNondegenerateMetric_apply z a b) hG_diff v).symm
  have h2 := g.toNondegenerateMetric.leviCivitaConnection_apply_eq_of_apply_eq_inner
    (fun z a b ↦ (g.toNondegenerateMetric_apply z a b).trans (hg z a b)) hG_diff
  dsimp only; dsimp only at hgrad_eq h1
  rw [laplaceBeltrami_def, laplaceBeltrami_def, divergence_def, divergence_def, hgrad_eq]
  congr 1; congr 1; ext v; exact (h1 v).trans (h2 v)

theorem metricGradNormSq_eq_norm_sq
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg : ∀ y (v w : TangentSpace I y), g.inner y v w = inner ℝ v w) (f : M → ℝ) (x : M) :
    metricGradNormSq g f x = ‖mgradient I f x‖ ^ 2 := by
  dsimp only [metricGradNormSq]
  have hgr := mgradient_eq_of_inner_eq g hg f x
  have hns := g.norm_sq x (mgradient I f x)
  dsimp only at hgr hns; rw [hgr, hns, hg, real_inner_self_eq_norm_sq]

/-- Intrinsic formula `metricGradNormSq g f x = df_x(g_x⁻¹(df_x))`. -/
theorem metricGradNormSq_eq_inverse
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (f : M → ℝ) (x : M) :
    metricGradNormSq g f x =
      mvfderiv I f x ((g.toNondegenerateMetric x).inverse (mvfderiv I f x)) := by
  dsimp only [metricGradNormSq]
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let u := (g.toNondegenerateMetric x).inverse (mvfderiv I f x)
  have hu : u = mgradient I f x := by
    refine ext_inner_right ℝ fun v ↦ ?_
    have hinv := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L v)
      ((g.toNondegenerateMetric.isInvertible x).self_apply_inverse (mvfderiv I f x))
    have h1 : inner ℝ u v = mvfderiv I f x v := by
      change g.toNondegenerateMetric x u v = _ at hinv; rwa [g.toNondegenerateMetric_apply] at hinv
    rw [h1, inner_mgradient]
  rw [← hu, ← real_inner_self_eq_norm_sq]; change g.inner x u u = _
  rw [← g.toNondegenerateMetric_apply]
  exact congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L u)
    ((g.toNondegenerateMetric.isInvertible x).self_apply_inverse (mvfderiv I f x))

private theorem exists_local_frame_around [T2Space M] (x : M) :
    let e := trivializationAt E (TangentSpace I) x
    ∃ (V' : Set M) (_ : IsOpen V') (_ : x ∈ V') (_ : V' ⊆ e.baseSet)
      (s : Fin (finrank ℝ E) → Π y : M, TangentSpace I y) (_ : ∀ i, CMDiff ∞ (T% (s i))),
      ∀ y ∈ V', ∀ i, s i y = e.localFrame (finBasis ℝ E) i y := by
  let e := trivializationAt E (TangentSpace I) x
  obtain ⟨s, hs_sm, hs_eq⟩ :=
    e.exists_contMDiff_eventuallyEq_localFrame (I := I) (finBasis ℝ E)
      (mem_baseSet_trivializationAt _ _ x)
  obtain ⟨V, hVs, hV_open, hxV⟩ := eventually_nhds_iff.mp (Filter.eventually_all.mpr hs_eq)
  exact ⟨V ∩ e.baseSet, hV_open.inter e.open_baseSet, ⟨hxV, mem_baseSet_trivializationAt _ _ x⟩,
    inter_subset_right, s, hs_sm, fun y hy i ↦ hVs y hy.1 i⟩

omit [FiniteDimensional ℝ E] in
private theorem contMDiffAt_spatial_mvfderiv
    {f : ℝ × M → ℝ} {X : Π y : M, TangentSpace I y} {t : ℝ} {x : M}
    (hf : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ f (t, x)) (hX : CMDiff ∞ (T% X)) :
    ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M ↦ mvfderiv I (fun y ↦ f (q.1, y)) q.2 (X q.2)) (t, x) := by
  let sec : ℝ × M → TangentBundle (𝓘(ℝ).prod I) (ℝ × M) :=
    fun q ↦ TotalSpace.mk' (ℝ × E) q ((0 : ℝ), X q.2)
  have hsec : ContMDiffAt (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent ∞ sec (t, x) := by
    have h0 := contMDiff_zeroSection (𝕜 := ℝ) (F := ℝ) (E := TangentSpace 𝓘(ℝ)) (IB := 𝓘(ℝ))
      (B := ℝ) (n := ∞) t
    have hsym := contMDiff_equivTangentBundleProd_symm
      (I := 𝓘(ℝ)) (M := ℝ) (I' := I) (M' := M) (n := ∞) (⟨t, (0 : ℝ)⟩, ⟨x, X x⟩)
    exact hsym.comp (t, x)
      ((h0.comp (t, x) contMDiffAt_fst).prodMk ((hX x).comp (t, x) contMDiffAt_snd))
  refine ((hf.contMDiffAt_mvfderiv_apply (m := ∞) (by simp)).comp (t, x) hsec
    |>.congr_of_eventuallyEq ?_)
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp (hf.of_le (by simp))]
    with q hfq
  have happ := congrArg (fun L : TangentSpace I q.2 →L[ℝ] ℝ ↦ L (X q.2))
    (mfderiv_comp q.2 (hfq.mdifferentiableAt one_ne_zero)
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id))
  have hpair : mfderiv I (𝓘(ℝ).prod I) (fun y : M ↦ (q.1, y)) q.2 (X q.2) = ((0 : ℝ), X q.2) := by
    have h12 : mfderiv I (𝓘(ℝ).prod I) (fun y : M ↦ (q.1, y)) q.2 =
        (0 : TangentSpace I q.2 →L[ℝ] TangentSpace 𝓘(ℝ) q.1).prod
          (ContinuousLinearMap.id ℝ (TangentSpace I q.2)) :=
      ((hasMFDerivAt_const (I := I) q.1 q.2).prodMk (hasMFDerivAt_id q.2)).mfderiv
    rw [h12]; rfl
  change mfderiv I 𝓘(ℝ) (fun y ↦ f (q.1, y)) q.2 (X q.2) =
    mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) f q
      ((mfderiv I (𝓘(ℝ).prod I) (fun y ↦ (q.1, y)) q.2) (X q.2)) at happ
  rw [hpair] at happ
  exact (mvfderiv_apply_eq_mfderiv_apply (I := I) (f := fun y ↦ f (q.1, y)) (x := q.2)
    (v := X q.2)).trans ((show (mfderiv I 𝓘(ℝ) (fun y ↦ f (q.1, y)) q.2 (X q.2) : ℝ) =
      (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) f q ((0 : ℝ), X q.2) : ℝ) from happ).trans
    (mvfderiv_apply_eq_mfderiv_apply (I := 𝓘(ℝ).prod I) (f := f) (x := q)
      (v := ((0 : ℝ), X q.2))).symm)

/-- Joint `C^∞` smoothness of `metricGradNormSq (g t) (F t) x` on `U ×ˢ Set.univ`. -/
theorem contMDiffOn_metricGradNormSq_family [T2Space M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (U ×ˢ Set.univ))
    {F : ℝ → M → ℝ}
    (hF : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry F) (U ×ˢ Set.univ)) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M ↦ metricGradNormSq (g q.1) (F q.1) q.2) (U ×ˢ Set.univ) := by
  rintro ⟨t, x⟩ ⟨ht, _⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  let e := trivializationAt E (TangentSpace I) x
  obtain ⟨V', hV'_open, hxV', hsub, s, hs_sm, hVs⟩ := exists_local_frame_around (I := I) x
  have hW_open : IsOpen (U ×ˢ V') := hU.prod hV'_open
  have htriv_base : MapsTo Prod.snd (U ×ˢ V')
      (e.baseSet ∩ (trivializationAt ℝ (Trivial M ℝ) x).baseSet) :=
    fun _ hq ↦ ⟨hsub hq.2, by simp [Trivial.eq_trivialization]⟩
  have hdF : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) q.2 (mvfderiv I (F q.1) q.2))
      (U ×ˢ V') := by
    refine contMDiffOn_hom_of_localFrame (I := I) (e := e)
      (e' := trivializationAt ℝ (Trivial M ℝ) x) (finBasis ℝ E) contMDiffOn_snd htriv_base
      fun j ↦ ?_
    rintro q hq
    rw [contMDiffWithinAt_totalSpace_iff]; refine ⟨contMDiffWithinAt_snd, ?_⟩
    have hsp := contMDiffAt_spatial_mvfderiv
      (hF.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hq.1, mem_univ q.2⟩)) (hs_sm j)
    refine (hsp.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hW_open.mem_nhds hq] with p hp
    simp only [Trivial.eq_trivialization]; rw [← hVs p.2 hp.2 j]; rfl
  have hgN : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).toNondegenerateMetric q.2)) (U ×ˢ V') :=
    (hg.mono (prod_mono subset_rfl (subset_univ _))).congr fun q _ ↦
      congrArg (TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) q.2)
        (by ext u v; exact (g q.1).toNondegenerateMetric_apply q.2 u v)
  have hinv := ContMDiffOn.clm_bundle_inverse (E₁ := TangentSpace I)
    (E₂ := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ)
    (ϕ := fun q : ℝ × M ↦ (g q.1).toNondegenerateMetric q.2) hgN
    fun q _ ↦ (g q.1).toNondegenerateMetric.isInvertible q.2
  have heval := hdF.clm_bundle_apply (F₂ := ℝ) (E₂ := Bundle.Trivial M ℝ)
    (hinv.clm_bundle_apply hdF)
  have hval := (contMDiffAt_totalSpace_iff.mp (heval.contMDiffAt (hW_open.mem_nhds ⟨ht, hxV'⟩))).2
  refine hval.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ ?_)
  simp only [Trivial.eq_trivialization]; exact metricGradNormSq_eq_inverse (g q.1) (F q.1) q.2

/-- **Gradient norm evolution under Ricci flow for backward heat solutions**:
if `∂_t g = -2 Ric` and `∂_t F = -Δ F`, then
`∂_t ‖∇F‖²_{g(t)} = -Δ(‖∇F‖²) + 2 |Hess F|² + 4 Ric(∇F, ∇F)`. -/
theorem IsSmoothRicciFlowOn.hasDerivAt_metricGradNormSq [T2Space M] {ι : Type*} [Fintype ι]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothRicciFlowOn g U)
    {F : ℝ → M → ℝ} (hF : IsBackwardHeatSolutionOn g F U)
    {t : ℝ} (ht : t ∈ U)
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w)
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    HasDerivAt (fun r ↦ metricGradNormSq (g r) (F r) x)
      (-laplaceBeltrami I (fun y ↦ ‖mgradient I (F t) y‖ ^ 2) x +
        2 * ∑ i, ∑ j, hessian I (F t) x (b i) (b j) ^ 2 +
        4 * (leviCivitaConnection I M).ricciTensor x
          (mgradient I (F t) x) (mgradient I (F t) x)) t := by
  let f : M → ℝ := F t
  let G : ℝ → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    fun r ↦ (g r).toNondegenerateMetric x
  let α : ℝ → TangentSpace I x →L[ℝ] ℝ := fun r ↦ mvfderiv I (F r) x
  let u : ℝ → TangentSpace I x := fun r ↦ (G r).inverse (α r)
  have hG_deriv : HasDerivAt G ((-2 : ℝ) • ricciTensorCLM I M x) t :=
    hasDerivAt_clm_apply₂.mpr fun a c ↦ by
      simpa only [smul_apply, smul_eq_mul, ricciTensorCLM_apply] using
        (hg.hasDerivAt_inner ht hgt x a c).congr_of_eventuallyEq
          (Eventually.of_forall fun r ↦ (g r).toNondegenerateMetric_apply x a c)
  have hF_deriv_all : (fun y ↦ deriv (fun r ↦ F r y) t) = fun y ↦ -laplaceBeltrami I f y := by
    funext y; have hp := (hF.pde t ht y).deriv
    have hlap := laplaceBeltrami_eq_of_inner_eq (g t) hgt
      ((hF.contMDiff_slice ht).of_le (by simp)) y
    dsimp only at hp hlap; rw [hp, hlap]
  let α' : TangentSpace I x →L[ℝ] ℝ := mvfderiv I (fun y ↦ -laplaceBeltrami I f y) x
  have hα_deriv : HasDerivAt α α' t := hasDerivAt_clm_apply.mpr fun v ↦ by
    have hd := hasDerivAt_mvfderiv_apply
      ((hF.smooth.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).of_le (by simp)) v
    rwa [hF_deriv_all] at hd
  have hG_inv : DifferentiableAt ℝ (fun r ↦ (G r).inverse) t :=
    hG_deriv.differentiableAt.clm_inverse_of_completeSpace
      ((g t).toNondegenerateMetric.isInvertible x)
  have hu_diff : DifferentiableAt ℝ u t :=
    hG_inv.clm_apply hα_deriv.differentiableAt
  have hut_eq : u t = mgradient I f x := by
    refine ext_inner_right ℝ fun v ↦ ?_
    have hinv := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L v)
      (((g t).toNondegenerateMetric.isInvertible x).self_apply_inverse (α t))
    have h1 : inner ℝ (u t) v = α t v := by
      change (g t).toNondegenerateMetric x (u t) v = _ at hinv
      rwa [(g t).toNondegenerateMetric_apply, hgt] at hinv
    rw [h1]; dsimp only [α]; rw [inner_mgradient]
  have hd_Gu : HasDerivAt (fun r ↦ G r (u r) (u t))
      ((-2 : ℝ) * (leviCivitaConnection I M).ricciTensor x (u t) (u t) +
        inner ℝ (deriv u t) (u t)) t := by
    refine ((ContinuousLinearMap.apply ℝ ℝ (u t)).hasFDerivAt.comp_hasDerivAt t
      (hG_deriv.clm_apply hu_diff.hasDerivAt)).congr_deriv ?_
    simp only [ContinuousLinearMap.apply_apply, add_apply, smul_apply, smul_eq_mul,
      ricciTensorCLM_apply]
    dsimp only [G]; rw [(g t).toNondegenerateMetric_apply, hgt]
  have hdu_inner : inner ℝ (deriv u t) (u t) =
      α' (u t) + 2 * (leviCivitaConnection I M).ricciTensor x (u t) (u t) := by
    have heq := hd_Gu.unique
      (((ContinuousLinearMap.apply ℝ ℝ (u t)).hasFDerivAt.comp_hasDerivAt t
        hα_deriv).congr_of_eventuallyEq (Eventually.of_forall fun r ↦
        congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (u t))
          (((g r).toNondegenerateMetric.isInvertible x).self_apply_inverse (α r))))
    simp only [ContinuousLinearMap.apply_apply] at heq; linarith
  have hαt_du : α t (deriv u t) = inner ℝ (deriv u t) (u t) := by
    dsimp only [α]; rw [← inner_mgradient, ← hut_eq, real_inner_comm]
  have hα'_neg : α' (u t) = -mvfderiv I (laplaceBeltrami I f) x (mgradient I f x) := by
    dsimp only [α']
    rw [hut_eq, show (fun y ↦ -laplaceBeltrami I f y) = (-1 : ℝ) • laplaceBeltrami I f from by
      ext y; simp, mvfderiv_const_smul_field, smul_apply, smul_eq_mul]; ring
  have hboch := laplaceBeltrami_norm_sq_mgradient (hF.contMDiff_slice ht) x b
  refine ((hα_deriv.clm_apply hu_diff.hasDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall fun r ↦ metricGradNormSq_eq_inverse (g r) (F r) x)).congr_deriv ?_
  rw [hαt_du, hdu_inner, hα'_neg, hut_eq]; linarith

/-- **Weighted backward-heat gradient estimate (`(3.9)`–`(3.10)`)**:
if `∂_t g = -2 Ric`, `Ric_{g(t)} ≥ κ g(t)` on `[s, T]`, and `∂_t F = -Δ F`, then
`exp(-2 κ s) ‖∇F(s, x)‖_{g(s)} ≤ sup_M (exp(-2 κ T) ‖∇F(T, ·)‖_{g(T)})`. -/
theorem IsBackwardHeatSolutionOn.exp_mul_metricGradNorm_le_sSup [T2Space M]
    [I.Boundaryless] [CompactSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothRicciFlowOn g U)
    {F : ℝ → M → ℝ} (hF : IsBackwardHeatSolutionOn g F U)
    {s T κ : ℝ} (hsT : s ≤ T) (hsub : Icc s T ⊆ U)
    (hric : ∀ t ∈ Icc s T, ∀ (x : M) (v : TangentSpace I x),
      κ * (g t).inner x v v ≤ metricRicciCLM (g t) x v v)
    (x : M) :
    Real.exp (-2 * κ * s) * metricGradNorm (g s) (F s) x ≤
      sSup (Set.range fun y ↦ Real.exp (-2 * κ * T) * metricGradNorm (g T) (F T) y) := by
  let v : ℝ → M → ℝ := fun t y ↦ Real.exp (-4 * κ * t) * metricGradNormSq (g t) (F t) y
  have hv_fam : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry v) (U ×ˢ Set.univ) :=
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contMDiff.comp
      contMDiff_fst).contMDiffOn.mul
      (contMDiffOn_metricGradNormSq_family hU hg.smooth hF.smooth)
  have hsub_neg : ∀ r ∈ Icc (-T) (-s), -r ∈ Icc s T :=
    fun r hr ↦ ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hneg_cont : Continuous (fun p : ℝ × M ↦ (-p.1, p.2)) :=
    continuous_fst.neg.prodMk continuous_snd
  have hT_U : T ∈ U := hsub (right_mem_Icc.mpr hsT)
  have hbdd_v : BddAbove (Set.range (v T)) := by
    rw [← Set.image_univ]
    exact (isCompact_univ.image (hv_fam.continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) fun y ↦ ⟨hT_U, mem_univ y⟩)).bddAbove
  have hdiff_v : ∀ r ∈ Ioc (-T) (-s), ∀ y : M,
      let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g (-r)).toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle I ∞ E (fun z : M ↦ TangentSpace I z) :=
        Bundle.instIsContMDiffRiemannianBundle (g (-r))
      let b := stdOrthonormalBasis ℝ (TangentSpace I y)
      HasDerivAt (fun τ ↦ v (-τ) y)
        (Real.exp (-4 * κ * (-r)) * (4 * κ) * metricGradNormSq (g (-r)) (F (-r)) y +
          Real.exp (-4 * κ * (-r)) *
            ((-laplaceBeltrami I (fun z ↦ ‖mgradient I (F (-r)) z‖ ^ 2) y +
              2 * ∑ i, ∑ j, hessian I (F (-r)) y (b i) (b j) ^ 2 +
              4 * (leviCivitaConnection I M).ricciTensor y
                (mgradient I (F (-r)) y) (mgradient I (F (-r)) y)) * (-1))) r :=
    fun r hr y ↦ by
      let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g (-r)).toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle I ∞ E (fun z : M ↦ TangentSpace I z) :=
        Bundle.instIsContMDiffRiemannianBundle (g (-r))
      have hgrad := (hg.hasDerivAt_metricGradNormSq hU hF
        (hsub (hsub_neg r ⟨hr.1.le, hr.2⟩)) (fun _ _ _ ↦ rfl) y
        (stdOrthonormalBasis ℝ (TangentSpace I y))).comp r (hasDerivAt_neg r)
      have hexp : HasDerivAt (fun τ ↦ Real.exp (-4 * κ * (-τ)))
          (Real.exp (-4 * κ * (-r)) * (4 * κ)) r :=
        (((hasDerivAt_neg r).const_mul (-4 * κ)).exp).congr_deriv (by ring)
      exact hexp.mul hgrad
  have hle_sq : v s x ≤ sSup (Set.range (v T)) := by
    have h := parabolic_upper_bound_of_le_laplaceBeltrami (g := fun r ↦ g (-r))
      (a := -T) (b := -s) (neg_le_neg hsT) (u := fun r y ↦ v (-r) y)
      (u_t := fun r y ↦ deriv (fun τ ↦ v (-τ) y) r)
      (X := fun _ _ ↦ 0) (φ := fun _ ↦ sSup (Set.range (v T))) (φ' := fun _ ↦ 0)
      (F := fun _ _ ↦ 0)
      (hv_fam.continuousOn.comp hneg_cont.continuousOn
        fun p hp ↦ ⟨hsub (hsub_neg p.1 hp.1), mem_univ p.2⟩)
      (fun r hr ↦ (contMDiffOn_univ.mp (hv_fam.comp
        ((contMDiff_const (c := -r)).prodMk contMDiff_id).contMDiffOn
        fun y _ ↦ ⟨hsub (hsub_neg r ⟨hr.1.le, hr.2⟩), mem_univ y⟩)).of_le (by simp))
      (fun r hr y ↦ (hdiff_v r hr y).differentiableAt.hasDerivAt.hasDerivWithinAt)
      continuousOn_const (fun _ _ ↦ (hasDerivAt_const _ _).hasDerivWithinAt)
      (fun y ↦ by simpa only [neg_neg] using le_csSup hbdd_v (mem_range_self y))
      (fun _ _ ↦ le_rfl)
      (fun r hr y ↦ by
        dsimp only
        have hrt := hsub_neg r ⟨hr.1.le, hr.2⟩
        let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g (-r)).toRiemannianMetric⟩
        let _ : IsContMDiffRiemannianBundle I ∞ E (fun z : M ↦ TangentSpace I z) :=
          Bundle.instIsContMDiffRiemannianBundle (g (-r))
        let b := stdOrthonormalBasis ℝ (TangentSpace I y)
        have hveq : v (-r) =
            Real.exp (-4 * κ * (-r)) • fun y' ↦ ‖mgradient I (F (-r)) y'‖ ^ 2 := by
          ext y'; dsimp only [v, Pi.smul_apply, smul_eq_mul]
          rw [metricGradNormSq_eq_norm_sq (g (-r)) (fun _ _ _ ↦ rfl)]
        have hsq_sm : ContMDiff I 𝓘(ℝ) 2 (fun y' ↦ ‖mgradient I (F (-r)) y'‖ ^ 2) := by
          let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
          simpa only [real_inner_self_eq_norm_sq] using
            (contMDiff_inner_mgradient (n := ∞) (hF.contMDiff_slice (hsub hrt))
              (hF.contMDiff_slice (hsub hrt))).of_le (by simp)
        have hlap_smul : laplaceBeltrami I (v (-r)) y = Real.exp (-4 * κ * (-r)) *
            laplaceBeltrami I (fun y' ↦ ‖mgradient I (F (-r)) y'‖ ^ 2) y := by
          rw [hveq]; exact laplaceBeltrami_smul I _ hsq_sm y
        have hric_y : κ * ‖mgradient I (F (-r)) y‖ ^ 2 ≤
            (leviCivitaConnection I M).ricciTensor y
              (mgradient I (F (-r)) y) (mgradient I (F (-r)) y) := by
          have h1 := hric (-r) hrt y (mgradient I (F (-r)) y)
          change κ * inner ℝ (mgradient I (F (-r)) y) (mgradient I (F (-r)) y) ≤ _ at h1
          rwa [real_inner_self_eq_norm_sq,
            metricRicciCLM_eq_ricciTensorCLM (g (-r)) (fun _ _ _ ↦ rfl) y,
            ricciTensorCLM_apply] at h1
        have hhess_nn : 0 ≤ ∑ i, ∑ j, hessian I (F (-r)) y (b i) (b j) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hnorm_eq := metricGradNormSq_eq_norm_sq (g (-r)) (fun _ _ _ ↦ rfl) (F (-r)) y
        rw [(hdiff_v r hr y).deriv, inner_zero_left, add_zero, add_zero, hlap_smul, hnorm_eq]
        have hge0 := mul_nonneg (Real.exp_pos (-4 * κ * (-r))).le
          (by linarith : 0 ≤ 2 * ∑ i, ∑ j, hessian I (F (-r)) y (b i) (b j) ^ 2 +
            4 * ((leviCivitaConnection I M).ricciTensor y
              (mgradient I (F (-r)) y) (mgradient I (F (-r)) y) -
              κ * ‖mgradient I (F (-r)) y‖ ^ 2))
        linarith)
      ⟨0, fun _ _ _ _ ↦ by simp⟩
    simpa only [neg_neg] using h (-s) (right_mem_Icc.mpr (neg_le_neg hsT)) x
  have hsq_cont : Continuous (fun y ↦ metricGradNormSq (g T) (F T) y) :=
    (contMDiffOn_metricGradNormSq_family hU hg.smooth hF.smooth).continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) fun y ↦ ⟨hT_U, mem_univ y⟩
  let G : M → ℝ := fun y ↦ Real.exp (-2 * κ * T) * metricGradNorm (g T) (F T) y
  have hG_bdd : BddAbove (Set.range G) := by
    rw [← Set.image_univ]
    exact (isCompact_univ.image
      (continuous_const.mul (Real.continuous_sqrt.comp hsq_cont))).bddAbove
  have hG_sq (r : ℝ) (y : M) :
      (Real.exp (-2 * κ * r) * metricGradNorm (g r) (F r) y) ^ 2 = v r y := by
    dsimp only [v]; rw [mul_pow, metricGradNorm_sq, ← Real.exp_nat_mul]; congr 2; ring
  have hGT_nonneg : 0 ≤ sSup (Set.range G) :=
    (mul_nonneg (Real.exp_pos _).le (metricGradNorm_nonneg _ _ x)).trans
      (le_csSup hG_bdd (mem_range_self x))
  have hv_le : sSup (Set.range (v T)) ≤ sSup (Set.range G) ^ 2 := by
    refine csSup_le ⟨v T x, x, rfl⟩ ?_; rintro _ ⟨y, rfl⟩; rw [← hG_sq T y]
    have hGy : 0 ≤ Real.exp (-2 * κ * T) * metricGradNorm (g T) (F T) y :=
      mul_nonneg (Real.exp_pos _).le (metricGradNorm_nonneg _ _ _)
    exact sq_le_sq' (by linarith) (le_csSup hG_bdd (mem_range_self y))
  have hsqrt := Real.sqrt_le_sqrt ((hG_sq s x).symm ▸ (hle_sq.trans hv_le))
  rwa [Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le (metricGradNorm_nonneg _ _ x)),
    Real.sqrt_sq hGT_nonneg] at hsqrt

end BackwardHeat

end TauCeti.Manifold
