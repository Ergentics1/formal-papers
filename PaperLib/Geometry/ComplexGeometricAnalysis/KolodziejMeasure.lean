/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.DDbarStokes
public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerRicci.Basic
public import PaperLib.Geometry.ComplexGeometricAnalysis.MongeAmpere
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric

import PaperLib.Geometry.ComplexGeometricAnalysis.SlopeStability.HermitianEinstein
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm

/-!
# Kähler Volume Measure Bridge and Dini Convergence

This module provides (under standard Lean axioms) measure-theoretic foundations for Kołodziej's
$L^p$–$L^\infty$
Monge–Ampère theorem:

1. **Kähler volume measure bridge**: identifies the Riemannian volume pushforward
   `kahlerVolMeasure hσ` (definitionally equal to `IsKahler.kahlerMeasure`), proves
   `(σ.volumeForm n).1 = riemannianVolumeForm o`, relates Bochner integration against
   `kahlerVolMeasure` to `integralTopForm`, defines the smooth positive Monge–Ampère ratio
   `maRatio`, and proves `kahlerVolMeasure hτ = withDensity (maRatio)` and total mass invariance.
2. **Dini's theorem and weak-uniform integral convergence** on compact spaces.
-/

@[expose] public section
noncomputable section

open Bundle Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold RealInnerProductSpace Topology TauCeti.ComplexManifold

namespace TauCeti

namespace SmoothTwoForm.IsKahler

section KahlerVolMeasure

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [MeasurableSpace M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- Canonical Kähler volume measure on `M`, definitionally identical to
`IsKahler.kahlerMeasure`. -/
def kahlerVolMeasure [LindelofSpace M] (hσ : σ.IsKahlerForm E) : Measure M :=
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  Measure.map WithMetric.ofWithMetric
    (riemannianVolume 𝓘(ℝ, E) (WithMetric hσ.toContMDiffRiemannianMetric))

/-- Equal Kähler forms induce the same Kähler volume measure. -/
theorem kahlerVolMeasure_congr [LindelofSpace M] {σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M}
    (h : σ₁ = σ₂) (h₁ : σ₁.IsKahlerForm E) (h₂ : σ₂.IsKahlerForm E) :
    h₁.kahlerVolMeasure = h₂.kahlerVolMeasure := by
  subst h; rfl

/-- When the Kähler metric `hσ.toContMDiffRiemannianMetric` is installed as the `RiemannianBundle`
on `M`, `kahlerVolMeasure hσ` equals `riemannianVolume 𝓘(ℝ, E) M`. -/
theorem kahlerVolMeasure_eq_riemannianVolume [BorelSpace M] [LindelofSpace M]
    (hσ : σ.IsKahlerForm E) :
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
      ⟨hσ.toContMDiffRiemannianMetric.toContinuousRiemannianMetric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
      Bundle.instIsContinuousRiemannianBundle
        hσ.toContMDiffRiemannianMetric.toContinuousRiemannianMetric
    hσ.kahlerVolMeasure = riemannianVolume 𝓘(ℝ, E) M := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  set gσ := hσ.toContMDiffRiemannianMetric.toContinuousRiemannianMetric
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨gσ.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContinuousRiemannianBundle gσ
  exact (WithMetric.measurePreserving_ofWithMetric hσ.toContMDiffRiemannianMetric).map_eq

/-- On a compact complex manifold, `kahlerVolMeasure` is a finite measure. -/
instance isFiniteMeasure_kahlerVolMeasure [BorelSpace M] [CompactSpace M] (hσ : σ.IsKahlerForm E) :
    IsFiniteMeasure hσ.kahlerVolMeasure := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  refine ⟨?_⟩
  rw [kahlerVolMeasure,
    Measure.map_apply WithMetric.continuous_ofWithMetric.measurable MeasurableSet.univ,
    Set.preimage_univ]
  exact measure_lt_top _ _

/-- On a nonempty compact complex manifold, `kahlerVolMeasure Set.univ > 0`. -/
theorem kahlerVolMeasure_univ_pos [BorelSpace M] [CompactSpace M] [Nonempty M]
    (hσ : σ.IsKahlerForm E) : 0 < hσ.kahlerVolMeasure Set.univ := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : Nonempty (WithMetric hσ.toContMDiffRiemannianMetric) := (WithMetric.equiv _).nonempty
  rw [kahlerVolMeasure,
    Measure.map_apply WithMetric.continuous_ofWithMetric.measurable MeasurableSet.univ,
    Set.preimage_univ, ← ofReal_riemannianTotalVolume]
  exact ENNReal.ofReal_pos.mpr riemannianTotalVolume_pos

omit [MeasurableSpace M] in
/-- At every point `x : M`, the symplectic volume form `σ^n / n!` equals the Riemannian volume
form of the Kähler metric `g_σ` with respect to the canonical complex orientation. -/
theorem volumeForm_eq_riemannianVolumeForm (hσ : σ.IsKahlerForm E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) :
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
      ⟨hσ.toContMDiffRiemannianMetric.toContinuousRiemannianMetric.toRiemannianMetric⟩
    (σ.volumeForm n).1 =
      riemannianVolumeForm
        ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    ⟨hσ.toContMDiffRiemannianMetric.toContinuousRiemannianMetric.toRiemannianMetric⟩
  have hnR : Module.finrank ℝ E = 2 * n :=
    (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)
  set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
  funext x
  let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hσ x
  let _ : FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangent_finiteDimensional hσ x
  have : IsScalarTower ℝ ℂ (TangentSpace 𝓘(ℝ, E) x) :=
    AlmostComplexStructure.complexInnerProductSpace_isScalarTower _ _
  have hfinC : Module.finrank ℂ (TangentSpace 𝓘(ℝ, E) x) = n := by
    have h2 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) =
        2 * Module.finrank ℂ (TangentSpace 𝓘(ℝ, E) x) := by
      simpa [Complex.finrank_real_complex] using
        (Module.finrank_mul_finrank ℝ ℂ (TangentSpace 𝓘(ℝ, E) x)).symm
    have h2' : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) = 2 * n := hnR
    omega
  let bC : OrthonormalBasis (Fin n) ℂ (TangentSpace 𝓘(ℝ, E) x) :=
    (stdOrthonormalBasis ℂ (TangentSpace 𝓘(ℝ, E) x)).reindex (finCongr hfinC)
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  let vPair : Fin n × Fin 2 → TangentSpace 𝓘(ℝ, E) x := fun p ↦
    match p.2 with
    | 0 => bC p.1
    | 1 => J x (bC p.1)
  have hb_re (i j : Fin n) : (inner ℂ (bC i) (bC j)).re = if i = j then 1 else 0 := by
    by_cases h : i = j
    · subst h; rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, bC.orthonormal.1 i]; norm_num
    · rw [ite_eq_right h, bC.orthonormal.2 h]; simp
  have hb_im (i j : Fin n) : (inner ℂ (bC i) (Complex.I • bC j)).re = 0 := by
    rw [inner_smul_right]; by_cases h : i = j
    · subst h; rw [inner_self_eq_norm_sq_to_K, bC.orthonormal.1 i]; norm_num
    · rw [bC.orthonormal.2 h]; simp
  have hinner_00 (i j : Fin n) :
      hσ.toContMDiffRiemannianMetric.inner x (bC i) (bC j) = if i = j then 1 else 0 := by
    rw [← kahlerTangentInnerProductSpace_re_inner hσ x, hb_re]
  have hinner_01 (i j : Fin n) :
      hσ.toContMDiffRiemannianMetric.inner x (bC i) (J x (bC j)) = 0 := by
    rw [← kahlerTangentInnerProductSpace_re_inner hσ x,
      ← kahlerTangentInnerProductSpace_I_smul hσ x, hb_im]
  have hinner_11 (i j : Fin n) :
      hσ.toContMDiffRiemannianMetric.inner x (J x (bC i)) (J x (bC j)) =
        if i = j then 1 else 0 := by
    rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner hσ,
      SmoothTwoForm.invariant_iff.mp hσ.invariant x (bC i) _,
      ← SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner hσ, hinner_00]
  have horthPair : Orthonormal ℝ vPair := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, a⟩ ⟨j, b⟩
    fin_cases a <;> fin_cases b
    · simp only [Fin.mk_zero, Fin.isValue, vPair, Prod.mk.injEq, and_true]
      exact hinner_00 i j
    · simp only [Fin.mk_zero, Fin.mk_one, Fin.isValue, vPair, Prod.mk.injEq,
        Fin.zero_ne_one, and_false, ↓reduceIte]
      exact hinner_01 i j
    · simp only [Fin.mk_zero, Fin.mk_one, Fin.isValue, vPair, Prod.mk.injEq,
        Fin.zero_ne_one.symm, and_false, ↓reduceIte]
      change hσ.toContMDiffRiemannianMetric.inner x (J x (bC i)) (bC j) = 0
      rw [← kahlerTangentInnerProductSpace_re_inner hσ x,
        ← kahlerTangentInnerProductSpace_I_smul hσ x, ← inner_conj_symm, Complex.conj_re, hb_im]
    · simp only [Fin.mk_one, Fin.isValue, vPair, Prod.mk.injEq, and_true]
      exact hinner_11 i j
  have hcard : Fintype.card (Fin n × Fin 2) = Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) := by
    simp [hnR, mul_comm]
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range vPair) :=
    (Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card horthPair.linearIndependent).trans hcard)).ge
  let bPair : Module.Basis (Fin n × Fin 2) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    Module.Basis.mk horthPair.linearIndependent hspan
  have hbPair_apply (p : Fin n × Fin 2) : bPair p = vPair p := by
    simp [bPair]
  have hDarboux : (hσ.isNondegenerate.symplecticFormAt x).IsDarbouxBasis bPair := by
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, hbPair_apply, hbPair_apply]
      change σ.eval₂ x (bC i) (bC j) = 0
      have h4 : σ.eval₂ x (bC i) (bC j) =
          -hσ.toContMDiffRiemannianMetric.inner x (bC i) (J x (bC j)) := by
        rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner hσ, J.apply_apply,
          SmoothBundleForm.eval₂_neg_right, neg_neg]
      rw [h4, hinner_01, neg_zero]
    · rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, hbPair_apply, hbPair_apply]
      change σ.eval₂ x (J x (bC i)) (J x (bC j)) = 0
      rw [SmoothTwoForm.invariant_iff.mp hσ.invariant x (bC i) (bC j)]
      have h4 : σ.eval₂ x (bC i) (bC j) =
          -hσ.toContMDiffRiemannianMetric.inner x (bC i) (J x (bC j)) := by
        rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner hσ, J.apply_apply,
          SmoothBundleForm.eval₂_neg_right, neg_neg]
      rw [h4, hinner_01, neg_zero]
    · rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, hbPair_apply, hbPair_apply]
      change σ.eval₂ x (bC i) (J x (bC j)) = if i = j then 1 else 0
      rw [← SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner hσ]
      exact hinner_00 i j
  let eIdx : Fin n × Fin 2 ≃ Fin (2 * n) := finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))
  let bR_basis : Module.Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x) := bPair.reindex eIdx
  have horthR : Orthonormal ℝ bR_basis := by
    have hcoe : (bR_basis : Fin (2 * n) → TangentSpace 𝓘(ℝ, E) x) = vPair ∘ eIdx.symm := by
      funext r; simp [bR_basis, hbPair_apply]
    rw [hcoe]
    exact horthPair.comp eIdx.symm eIdx.symm.injective
  let bR : OrthonormalBasis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    bR_basis.toOrthonormalBasis horthR
  have hval : (σ.volumeForm n).1 x bR = 1 := by
    have hcoe : (bR : Fin (2 * n) → TangentSpace 𝓘(ℝ, E) x) = bR_basis := by
      simp [bR]
    rw [hcoe]
    exact hσ.isNondegenerate.volumeForm_apply_reindex hDarboux
  have horient : bR.toBasis.orientation = o.orientationAt x := by
    have ho : hσ.isNondegenerate.volumeOrientation hnR = o :=
      hσ.tames.volumeOrientation_eq_complexManifoldOrientation hn
    rw [← ho, hσ.isNondegenerate.orientation_eq_orientationAt_volumeOrientation_iff hnR]
    have hcoe : (bR.toBasis : Fin (2 * n) → TangentSpace 𝓘(ℝ, E) x) = bR := by simp
    rw [hcoe, hval]
    norm_num
  exact eq_riemannianVolumeForm_of_apply_orthonormal o x ((σ.volumeForm n).1 x) bR horient hval

omit [FiniteDimensional ℂ E] [MeasurableSpace M] in
/-- In a preferred chart, the coordinate evaluation of a rough form on a reindexed standard basis
equals its evaluation on the tangent trivialization frame `basisAt`. -/
private theorem inChartAt_eq_eval_basisAt {k : ℕ} (φ : RoughForm 𝓘(ℝ, E) M ℝ k)
    (b : Module.Basis (Fin k) ℝ E) {α x : M} (hx : x ∈ (extChartAt 𝓘(ℝ, E) α).source) :
    φ.inChartAt α (extChartAt 𝓘(ℝ, E) α x) b =
      φ x ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) α).basisAt b
        (by simpa only [TangentBundle.trivializationAt_baseSet,
          ← extChartAt_source (I := 𝓘(ℝ, E))] using hx)) := by
  have hx' : x ∈ (chartAt E α).source := by rwa [extChartAt_source] at hx
  rw [RoughForm.inChartAt_apply, (extChartAt 𝓘(ℝ, E) α).left_inv hx]
  congr 1
  funext i
  rw [TauCeti.Manifold.basisAt_apply, TangentBundle.symmL_trivializationAt hx']
  rfl

omit [FiniteDimensional ℂ E] [MeasurableSpace M] in
/-- The absolute value of `riemannianVolumeForm` on the chart frame equals `chartVolumeDensity`. -/
private theorem abs_riemannianVolumeForm_basisAt
    [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {m : ℕ} (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin m))
    (e : Fin (Module.finrank ℝ E) ≃ Fin m) {α x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) α).baseSet) :
    |riemannianVolumeForm o x
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) α).basisAt
          ((Module.finBasis ℝ E).reindex e) hx)| =
      chartVolumeDensity (I := 𝓘(ℝ, E)) α x := by
  set b := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) α).basisAt
    ((Module.finBasis ℝ E).reindex e) hx
  let _ := o.fact_finrank_tangentSpace x
  have hdet : (Matrix.gram ℝ b).det =
      (Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, E)) α x).det := by
    rw [Riemannian.Tensor.gram_basisAt_finBasis_reindex, Matrix.det_submatrix_equiv_self]
  rw [riemannianVolumeForm_apply, chartVolumeDensity_def, ← hdet]
  by_cases hor : b.orientation = o.orientationAt x
  · rw [(o.orientationAt x).volumeForm_apply_eq_sqrt_det_gram b hor,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  · rw [(o.orientationAt x).volumeForm_apply_eq_neg_sqrt_det_gram b hor, abs_neg,
      abs_of_nonneg (Real.sqrt_nonneg _)]

omit [FiniteDimensional ℂ E] [MeasurableSpace M] in
/-- In any preferred chart of an orientation lift, the signed chart coefficient of
`riemannianVolumeForm` equals `+chartVolumeDensity`. -/
private theorem signBasis_mul_signedInChartAt_riemannianVolumeForm
    [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {m : ℕ} [NeZero m] (l : Manifold.OrientationLift 𝓘(ℝ, E) M (Fin m))
    (e : Fin (Module.finrank ℝ E) ≃ Fin m) {α x : M}
    (hx : x ∈ (extChartAt 𝓘(ℝ, E) α).source) :
    (_root_.Orientation.signBasis l.modelOrientation ((Module.finBasis ℝ E).reindex e) : ℝ) *
        (riemannianVolumeForm (Manifold.Orientation.mk l)).signedInChartAt
          ((Module.finBasis ℝ E).reindex e) α (fun z ↦ l.signAt α z) (extChartAt 𝓘(ℝ, E) α x) =
      chartVolumeDensity (I := 𝓘(ℝ, E)) α x := by
  set b := (Module.finBasis ℝ E).reindex e
  set o := Manifold.Orientation.mk l
  set φ := riemannianVolumeForm o
  have hα : x ∈ (chartAt E α).source := by rwa [extChartAt_source] at hx
  have hxx : x ∈ (chartAt E x).source := mem_chart_source E x
  have hx_base : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hα
  set val := (_root_.Orientation.signBasis l.modelOrientation b : ℝ) *
    φ.signedInChartAt b α (fun z ↦ l.signAt α z) (extChartAt 𝓘(ℝ, E) α x)
  have habs : |val| = chartVolumeDensity (I := 𝓘(ℝ, E)) α x := by
    dsimp only [val]
    rw [RoughForm.signedInChartAt_apply_of_mem_source _ _ _ _ hx, inChartAt_eq_eval_basisAt _ _ hx]
    have hsign1 : |(_root_.Orientation.signBasis l.modelOrientation b : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (_root_.Orientation.signBasis l.modelOrientation b) with h | h <;>
        simp [h]
    have hsign2 : |(l.signAt α x : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (l.signAt α x) with h | h <;> simp [h]
    rw [abs_mul, abs_mul, hsign1, hsign2, one_mul, one_mul]
    exact abs_riemannianVolumeForm_basisAt o e hx_base
  have hnn : 0 ≤ val := by
    let D := fderivWithin ℝ (extChartAt 𝓘(ℝ, E) x ∘ (extChartAt 𝓘(ℝ, E) α).symm)
      (Set.range (𝓘(ℝ, E))) (extChartAt 𝓘(ℝ, E) α x)
    have hD : 0 < (l.signAt α x : ℝ) * (l.signAt x x : ℝ) * D.toLinearMap.det := by
      rw [l.signAt_of_mem hα, l.signAt_of_mem hxx]
      exact l.compatible α x x hα hxx
    let c : Module.Basis (Fin m) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
      b.adjustToOrientation (l.orientationAt x)
    have hc : c.orientation = l.orientationAt x := b.orientation_adjustToOrientation _
    have hcoef := φ.inChartAt_apply_basis_eq_det_mul b ((extChartAt 𝓘(ℝ, E) α).map_source hx)
      (x := x) (by rw [(extChartAt 𝓘(ℝ, E) α).left_inv hx]; exact mem_extChartAt_source x)
    rw [(extChartAt 𝓘(ℝ, E) α).left_inv hx,
      RoughForm.inChartAt_chart_apply φ x (mem_extChartAt_source x)] at hcoef
    simp only [tangentCoordChange_self (mem_extChartAt_source x)] at hcoef
    have key : (_root_.Orientation.signBasis (l.orientationAt x) b : ℝ) * φ x b =
        |c.det b| * φ x c := by
      have h := (φ x).toAlternatingMap.signBasis_mul_apply_eq_abs_det_mul c b
      rw [hc] at h
      exact h
    rw [l.signBasis_orientationAt b x, Units.val_mul, Int.cast_mul] at key
    have hsq : (l.signAt x x : ℝ) * l.signAt x x = 1 := by
      exact_mod_cast Int.isUnit_mul_self (l.signAt x x).isUnit
    have hval_eq : val =
        ((l.signAt α x : ℝ) * (l.signAt x x : ℝ) * D.toLinearMap.det * |c.det b|) * φ x c := by
      dsimp only [val]
      rw [RoughForm.signedInChartAt_apply_of_mem_source _ _ _ _ hx, hcoef, mul_assoc _ |c.det b|,
        ← key]
      linear_combination
        -((_root_.Orientation.signBasis l.modelOrientation b : ℝ) *
          (l.signAt α x : ℝ) * D.toLinearMap.det * φ x b) * hsq
    have hφc_nn : 0 ≤ φ x c := by
      let _ := o.fact_finrank_tangentSpace x
      rw [show φ x c = riemannianVolumeForm o x c from rfl, riemannianVolumeForm_apply,
        (o.orientationAt x).volumeForm_apply_eq_sqrt_det_gram c (by simpa [o] using hc)]
      exact Real.sqrt_nonneg _
    rw [hval_eq]
    exact mul_nonneg (mul_pos hD (abs_pos.mpr (c.isUnit_det b).ne_zero)).le hφc_nn
  rw [← abs_of_nonneg hnn, habs]

/-- **Bochner integral against `kahlerVolMeasure` equals `integralTopForm`**: for any continuous
real function `f` on a compact complex manifold of positive complex dimension `n`,
`∫ x, f x ∂hσ.kahlerVolMeasure = ∫_M f • (σ^n / n!)`. -/
theorem integral_kahlerVolMeasure_eq_integralTopForm [BorelSpace M] [CompactSpace M]
    (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    {f : M → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂hσ.kahlerVolMeasure =
      integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (fun x ↦ f x • (σ.volumeForm n).1 x) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    ⟨hσ.toContMDiffRiemannianMetric.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContinuousRiemannianBundle
      hσ.toContMDiffRiemannianMetric.toContinuousRiemannianMetric
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  have hnR : Module.finrank ℝ E = 2 * n :=
    (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)
  have _ : NeZero (2 * n) := ⟨by omega⟩
  rw [kahlerVolMeasure_eq_riemannianVolume hσ, volumeForm_eq_riemannianVolumeForm hσ hn]
  set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
  obtain ⟨l, hl⟩ := o.exists_lift
  rw [← hl]
  let e : Fin (Module.finrank ℝ E) ≃ Fin (2 * n) := finCongr hnR
  let b : Module.Basis (Fin (2 * n)) ℝ E := (Module.finBasis ℝ E).reindex e
  have hhaar : b.addHaar = (Module.finBasis ℝ E).addHaar := Module.Basis.addHaar_reindex _ _
  -- Finite open chart cover of compact `M`.
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover
    (fun x : M ↦ (extChartAt 𝓘(ℝ, E) x).source) (fun x _ ↦ extChartAt_source_mem_nhds x)
  let eFin := t.equivFin
  let m := t.card
  let α : Fin m → M := fun i ↦ (eFin.symm i).1
  let u : Fin m → Set M := fun i ↦ (extChartAt 𝓘(ℝ, E) (α i)).source
  have hu_open : ∀ i, IsOpen (u i) := fun i ↦ isOpen_extChartAt_source (α i)
  have hu_sub : ∀ i, u i ⊆ (extChartAt 𝓘(ℝ, E) (α i)).source := fun _ ↦ Subset.rfl
  have hu_cover : (Set.univ : Set M) ⊆ ⋃ i, u i := by
    intro x _
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact Set.mem_iUnion.mpr ⟨eFin ⟨y, hy⟩, by simpa [u, α] using hxy⟩
  let φ : RoughForm 𝓘(ℝ, E) M ℝ (2 * n) :=
    fun x ↦ f x • riemannianVolumeForm (Manifold.Orientation.mk l) x
  have hφ_smooth : IsSmoothForm 𝓘(ℝ, E) 0 φ := by
    have hvol : IsSmoothForm 𝓘(ℝ, E) 0 (riemannianVolumeForm (Manifold.Orientation.mk l)) := by
      rw [hl, ← volumeForm_eq_riemannianVolumeForm hσ hn]
      exact (σ.volumeForm n).isSmoothForm.of_le bot_le
    exact hvol.fun_smul (contMDiff_zero_iff.2 hf)
  have hφ_int : IntegrableTopForm φ :=
    hφ_smooth.integrableTopForm
      (IsCompact.of_isClosed_subset isCompact_univ
        (isClosed_tsupport (α := E [⋀^Fin (2 * n)]→L[ℝ] ℝ) φ) (subset_univ _)) b
  change ∫ x, f x ∂riemannianVolume 𝓘(ℝ, E) M = integralTopForm (Manifold.Orientation.mk l) φ
  rw [integralTopForm_eq_sum_disjointed_chart_integrals l φ hφ_int b α u hu_open hu_sub
    ((subset_univ _).trans hu_cover)]
  -- Split the Bochner integral over `disjointed u`.
  have hdisj_meas : ∀ i : Fin m, MeasurableSet (disjointed u i) := fun i ↦ by
    rw [disjointed_eq_inter_compl]
    exact (hu_open i).measurableSet.inter
      (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ (hu_open j).measurableSet.compl)
  have hdisj_union : (⋃ i : Fin m, disjointed u i) = Set.univ :=
    Set.Subset.antisymm (subset_univ _) (by rw [iUnion_disjointed]; exact hu_cover)
  have hf_int : Integrable f (riemannianVolume 𝓘(ℝ, E) M) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  calc ∫ x, f x ∂riemannianVolume 𝓘(ℝ, E) M
      = ∫ x in ⋃ i : Fin m, disjointed u i, f x ∂riemannianVolume 𝓘(ℝ, E) M := by
          rw [hdisj_union, Measure.restrict_univ]
    _ = ∑ i : Fin m, ∫ x in disjointed u i, f x ∂riemannianVolume 𝓘(ℝ, E) M := by
          rw [integral_iUnion_fintype hdisj_meas (disjoint_disjointed u)
            (fun i ↦ hf_int.integrableOn)]
    _ = (_root_.Orientation.signBasis l.modelOrientation b : ℝ) * ∑ i : Fin m,
          ∫ y in (extChartAt 𝓘(ℝ, E) (α i)) '' disjointed u i,
            φ.signedInChartAt b (α i) (fun z ↦ l.signAt (α i) z) y ∂b.addHaar := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hsub_i : disjointed u i ⊆ (chartAt E (α i)).source := by
            rw [← extChartAt_source (I := 𝓘(ℝ, E))]
            exact disjointed_subset u i
          rw [setIntegral_riemannianVolume_of_subset hsub_i (hdisj_meas i) f, ← hhaar,
            ← integral_const_mul]
          refine setIntegral_congr_fun
            ((hdisj_meas i).image_extChartAt (α i) (disjointed_subset u i)) fun y hy ↦ ?_
          rcases hy with ⟨x, hx, rfl⟩
          have hxs : x ∈ (extChartAt 𝓘(ℝ, E) (α i)).source := disjointed_subset u i hx
          have hinv : (extChartAt 𝓘(ℝ, E) (α i)).symm (extChartAt 𝓘(ℝ, E) (α i) x) = x :=
            (extChartAt 𝓘(ℝ, E) (α i)).left_inv hxs
          rw [hinv, smul_eq_mul, RoughForm.signedInChartAt_fun_smul, hinv]
          have hvol := signBasis_mul_signedInChartAt_riemannianVolumeForm l e hxs
          rw [mul_left_comm, show (_root_.Orientation.signBasis l.modelOrientation b : ℝ) *
            (riemannianVolumeForm (Manifold.Orientation.mk l)).signedInChartAt b (α i)
              (fun z ↦ l.signAt (α i) z) (extChartAt 𝓘(ℝ, E) (α i) x) =
            chartVolumeDensity (I := 𝓘(ℝ, E)) (α i) x from hvol, mul_comm]

omit [MeasurableSpace M] in
private theorem volumeForm_apply_basis_ne_zero (hσ : σ.IsKahlerForm E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (x : M)
    (b : Module.Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x)) :
    (σ.volumeForm n).1 x b ≠ 0 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hnR : Module.finrank ℝ E = 2 * n :=
    (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)
  intro hz
  apply hσ.isNondegenerate.volumeForm_apply_ne_zero hnR x
  ext v
  rw [ContinuousAlternatingMap.apply_eq_det_mul _ b v, hz, mul_zero]
  rfl

omit [MeasurableSpace M] in
/-- Standard real tangent basis at `x` induced by the tangent bundle trivialization and
`Module.finBasis ℝ E`. -/
def stdTangentBasisAt {n : ℕ} (hn : Module.finrank ℂ E = n) (x : M) :
    Module.Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hnR : Module.finrank ℝ E = 2 * n :=
    (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)
  (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).basisAt
    ((Module.finBasis ℝ E).reindex (finCongr hnR)) (FiberBundle.mem_baseSet_trivializationAt' x)

omit [MeasurableSpace M] in
/-- Pointwise Monge–Ampère ratio `(τ^n / n!) / (σ^n / n!)` of a smooth `2`-form `τ` relative to a
Kähler form `σ`. -/
def maRatio (_hσ : σ.IsKahlerForm E) (τ : SmoothTwoForm 𝓘(ℝ, E) M) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (x : M) : ℝ :=
  let b := stdTangentBasisAt (M := M) hn x
  (τ.volumeForm n).1 x b / (σ.volumeForm n).1 x b

omit [MeasurableSpace M] in
/-- `maRatio` is computed by evaluating `(τ^n / n!) / (σ^n / n!)` on any tangent basis. -/
theorem maRatio_eq_div_of_basis (hσ : σ.IsKahlerForm E) (τ : SmoothTwoForm 𝓘(ℝ, E) M) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (x : M)
    (c : Module.Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x)) :
    maRatio hσ τ hn x = (τ.volumeForm n).1 x c / (σ.volumeForm n).1 x c := by
  let b := stdTangentBasisAt (M := M) hn x
  have hτ : (τ.volumeForm n).1 x c = b.det c * (τ.volumeForm n).1 x b :=
    ContinuousAlternatingMap.apply_eq_det_mul _ b c
  have hσc : (σ.volumeForm n).1 x c = b.det c * (σ.volumeForm n).1 x b :=
    ContinuousAlternatingMap.apply_eq_det_mul _ b c
  have hdet : b.det c ≠ 0 := (b.isUnit_det c).ne_zero
  rw [hτ, hσc, mul_div_mul_left _ _ hdet]
  rfl

omit [MeasurableSpace M] in
/-- The Monge–Ampère ratio of a Kähler form with respect to itself is identically `1`. -/
@[simp]
theorem maRatio_self (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n) (x : M) :
    maRatio hσ σ hn x = 1 := by
  let b := stdTangentBasisAt (M := M) hn x
  rw [maRatio_eq_div_of_basis hσ σ hn x b, div_self (volumeForm_apply_basis_ne_zero hσ hn x b)]

omit [MeasurableSpace M] in
/-- At every point `x : M`, `(τ^n / n!)_x = maRatio hσ τ hn x • (σ^n / n!)_x`. -/
theorem volumeForm_eq_maRatio_smul (hσ : σ.IsKahlerForm E) (τ : SmoothTwoForm 𝓘(ℝ, E) M) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (x : M) :
    (τ.volumeForm n).1 x = maRatio hσ τ hn x • (σ.volumeForm n).1 x := by
  let b := stdTangentBasisAt (M := M) hn x
  have hne : (σ.volumeForm n).1 x b ≠ 0 := volumeForm_apply_basis_ne_zero hσ hn x b
  ext v
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.apply_eq_det_mul ((τ.volumeForm n).1 x) b v,
    ContinuousAlternatingMap.apply_eq_det_mul ((σ.volumeForm n).1 x) b v,
    maRatio_eq_div_of_basis hσ τ hn x b]
  field_simp [hne]

omit [MeasurableSpace M] in
/-- At every point `x : M`, `τ^n = maRatio hσ τ hn x • σ^n`. -/
theorem wedgePow_eq_maRatio_smul (hσ : σ.IsKahlerForm E) (τ : SmoothTwoForm 𝓘(ℝ, E) M) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (x : M) :
    (τ.wedgePow n).1 x = maRatio hσ τ hn x • (σ.wedgePow n).1 x := by
  have h := volumeForm_eq_maRatio_smul hσ τ hn x
  have hfac : ((n.factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hτ : (τ.volumeForm n).1 x = ((n.factorial : ℝ)⁻¹) • (τ.wedgePow n).1 x := by
    rw [SmoothTwoForm.volumeForm_apply, SmoothForm.wedgePow_apply]
  have hσ' : (σ.volumeForm n).1 x = ((n.factorial : ℝ)⁻¹) • (σ.wedgePow n).1 x := by
    rw [SmoothTwoForm.volumeForm_apply, SmoothForm.wedgePow_apply]
  rw [hτ, hσ', smul_comm] at h
  have h2 := congrArg ((n.factorial : ℝ) • ·) h
  simpa [smul_smul, hfac] using h2

omit [MeasurableSpace M] in
/-- If `τ^n = f • σ^n` pointwise, then `maRatio hσ τ hn = f`. -/
theorem maRatio_eq_of_wedgePow_eq (hσ : σ.IsKahlerForm E) {τ : SmoothTwoForm 𝓘(ℝ, E) M} {n : ℕ}
    (hn : Module.finrank ℂ E = n) {f : M → ℝ}
    (h : ∀ x, (τ.wedgePow n).1 x = f x • (σ.wedgePow n).1 x) (x : M) :
    maRatio hσ τ hn x = f x := by
  let b := stdTangentBasisAt (M := M) hn x
  have hne : (σ.wedgePow n).1 x b ≠ 0 := by
    have h1 := volumeForm_apply_basis_ne_zero hσ hn x b
    rw [SmoothTwoForm.volumeForm_apply, ← SmoothForm.wedgePow_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h1
    exact right_ne_zero_of_mul h1
  have heq := congrArg (fun η : TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * n)]→L[ℝ] ℝ ↦ η b)
    ((wedgePow_eq_maRatio_smul hσ τ hn x).symm.trans (h x))
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at heq
  exact mul_right_cancel₀ hne heq

omit [MeasurableSpace M] in
/-- If `τ` is also Kähler, then `maRatio hσ τ hn` is strictly positive everywhere. -/
theorem maRatio_pos (hσ : σ.IsKahlerForm E) {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (x : M) :
    0 < maRatio hσ τ hn x := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hnR : Module.finrank ℝ E = 2 * n :=
    (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)
  by_cases hn0 : n = 0
  · subst hn0
    let b := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).basisAt
      ((Module.finBasis ℝ E).reindex (finCongr hnR)) (FiberBundle.mem_baseSet_trivializationAt' x)
    rw [maRatio_eq_div_of_basis hσ τ hn x b, SmoothTwoForm.volumeForm_apply,
      SmoothTwoForm.volumeForm_apply]
    simp
  · have _ : NeZero (2 * n) := ⟨by omega⟩
    set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
    let b0 := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).basisAt
      ((Module.finBasis ℝ E).reindex (finCongr hnR)) (FiberBundle.mem_baseSet_trivializationAt' x)
    let c := b0.adjustToOrientation (o.orientationAt x)
    have hc : c.orientation = o.orientationAt x := b0.orientation_adjustToOrientation _
    have hσ_pos : 0 < (σ.volumeForm n).1 x c := by
      have ho : hσ.isNondegenerate.volumeOrientation hnR = o :=
        hσ.tames.volumeOrientation_eq_complexManifoldOrientation hn
      rwa [← hσ.isNondegenerate.orientation_eq_orientationAt_volumeOrientation_iff hnR, ho]
    have hτ_pos : 0 < (τ.volumeForm n).1 x c := by
      have ho : hτ.isNondegenerate.volumeOrientation hnR = o :=
        hτ.tames.volumeOrientation_eq_complexManifoldOrientation hn
      rwa [← hτ.isNondegenerate.orientation_eq_orientationAt_volumeOrientation_iff hnR, ho]
    rw [maRatio_eq_div_of_basis hσ τ hn x c]
    exact div_pos hτ_pos hσ_pos

omit [MeasurableSpace M] in
/-- The Monge–Ampère ratio `maRatio hσ τ hn` is smooth on `M`. -/
theorem contMDiff_maRatio (hσ : σ.IsKahlerForm E) (τ : SmoothTwoForm 𝓘(ℝ, E) M) {n : ℕ}
    (hn : Module.finrank ℂ E = n) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (maRatio hσ τ hn) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hnR : Module.finrank ℝ E = 2 * n :=
    (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)
  intro x₀
  set tr := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
  let b : Module.Basis (Fin (2 * n)) ℝ E := (Module.finBasis ℝ E).reindex (finCongr hnR)
  have hτ_cd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞
      (fun y ↦ (τ.volumeForm n).1 y (tr.symmL ℝ y ∘ b)) x₀ :=
    isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mp (τ.volumeForm n).isSmoothForm x₀ b
  have hσ_cd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞
      (fun y ↦ (σ.volumeForm n).1 y (tr.symmL ℝ y ∘ b)) x₀ :=
    isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mp (σ.volumeForm n).isSmoothForm x₀ b
  have hx₀ : x₀ ∈ tr.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hframe (y : M) (hy : y ∈ tr.baseSet) :
      (tr.symmL ℝ y ∘ b) = (tr.basisAt b hy : Fin (2 * n) → TangentSpace 𝓘(ℝ, E) y) := by
    funext i
    simp [TauCeti.Manifold.basisAt_apply]
  have hne : (σ.volumeForm n).1 x₀ (tr.symmL ℝ x₀ ∘ b) ≠ 0 := by
    rw [hframe x₀ hx₀]
    exact volumeForm_apply_basis_ne_zero hσ hn x₀ (tr.basisAt b hx₀)
  have heq : maRatio hσ τ hn =ᶠ[𝓝 x₀]
      fun y ↦ (τ.volumeForm n).1 y (tr.symmL ℝ y ∘ b) *
        ((σ.volumeForm n).1 y (tr.symmL ℝ y ∘ b))⁻¹ := by
    filter_upwards [tr.open_baseSet.mem_nhds hx₀] with y hy
    rw [← div_eq_mul_inv, hframe y hy]
    exact maRatio_eq_div_of_basis hσ τ hn y (tr.basisAt b hy)
  exact (hτ_cd.mul ((contDiffAt_inv ℝ hne).contMDiffAt.comp x₀ hσ_cd)).congr_of_eventuallyEq heq

private theorem setLIntegral_kahlerVolMeasure_of_subset [BorelSpace M] [CompactSpace M]
    (hσ : σ.IsKahlerForm E) {α : M} {s : Set M}
    (hsub : s ⊆ (chartAt E α).source) (hs : MeasurableSet s) (f : M → ℝ≥0∞) :
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    let _ : MeasurableSpace E := borel E
    let _ : BorelSpace E := ⟨rfl⟩
    ∫⁻ x in s, f x ∂hσ.kahlerVolMeasure =
      ∫⁻ y in (extChartAt 𝓘(ℝ, E) α) '' s,
        ENNReal.ofReal
          (let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
            ⟨hσ.toContMDiffRiemannianMetric.toContinuousRiemannianMetric.toRiemannianMetric⟩
          chartVolumeDensity (I := 𝓘(ℝ, E)) α ((extChartAt 𝓘(ℝ, E) α).symm y)) *
          f ((extChartAt 𝓘(ℝ, E) α).symm y)
        ∂(Module.finBasis ℝ E).addHaar := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let gσ := hσ.toContMDiffRiemannianMetric.toContinuousRiemannianMetric
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨gσ.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContinuousRiemannianBundle gσ
  rw [kahlerVolMeasure_eq_riemannianVolume hσ, setLIntegral_riemannianVolume_of_subset hsub hs]

/-- For any two Kähler forms `σ, τ` on a compact complex manifold, `hτ.kahlerVolMeasure` equals
`hσ.kahlerVolMeasure.withDensity (fun x ↦ ENNReal.ofReal (maRatio hσ τ hn x))`. -/
theorem kahlerVolMeasure_eq_withDensity_maRatio [BorelSpace M] [CompactSpace M]
    (hσ : σ.IsKahlerForm E) {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) :
    hτ.kahlerVolMeasure =
      hσ.kahlerVolMeasure.withDensity (fun x ↦ ENNReal.ofReal (maRatio hσ τ hn x)) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  have hnR : Module.finrank ℝ E = 2 * n :=
    (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)
  let e : Fin (Module.finrank ℝ E) ≃ Fin (2 * n) := finCongr hnR
  set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
  -- Equality on every measurable subset of a single chart source.
  have hlocal : ∀ (α : M) (s : Set M), MeasurableSet s → s ⊆ (chartAt E α).source →
      hτ.kahlerVolMeasure s =
        (hσ.kahlerVolMeasure.withDensity (fun x ↦ ENNReal.ofReal (maRatio hσ τ hn x))) s := by
    intro α s hs hsub
    rw [withDensity_apply _ hs, ← setLIntegral_one,
      setLIntegral_kahlerVolMeasure_of_subset hτ hsub hs (fun _ ↦ 1),
      setLIntegral_kahlerVolMeasure_of_subset hσ hsub hs]
    refine setLIntegral_congr_fun
      (hs.image_extChartAt α (by simpa only [extChartAt_source] using hsub)) fun y hy ↦ ?_
    rcases hy with ⟨x, hx, rfl⟩
    have hx_src : x ∈ (chartAt E α).source := hsub hx
    have hx_esrc : x ∈ (extChartAt 𝓘(ℝ, E) α).source := by rwa [extChartAt_source]
    have hx_base : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) α).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet] using hx_src
    rw [(extChartAt 𝓘(ℝ, E) α).left_inv hx_esrc, mul_one]
    set b_x := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) α).basisAt
      ((Module.finBasis ℝ E).reindex e) hx_base
    have hd (η : SmoothTwoForm 𝓘(ℝ, E) M) (hη : η.IsKahlerForm E) :
        (let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
          ⟨hη.toContMDiffRiemannianMetric.toContinuousRiemannianMetric.toRiemannianMetric⟩
        chartVolumeDensity (I := 𝓘(ℝ, E)) α x) = |(η.volumeForm n).1 x b_x| := by
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
        ⟨hη.toContMDiffRiemannianMetric.toContinuousRiemannianMetric.toRiemannianMetric⟩
      rw [volumeForm_eq_riemannianVolumeForm hη hn]
      exact (abs_riemannianVolumeForm_basisAt o e hx_base).symm
    rw [hd τ hτ, hd σ hσ, volumeForm_eq_maRatio_smul hσ τ hn x, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, abs_mul, abs_of_pos (maRatio_pos hσ hτ hn x), mul_comm,
      ENNReal.ofReal_mul (abs_nonneg _)]
  -- Glue over a finite open chart cover of compact `M`.
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover
    (fun x : M ↦ (chartAt E x).source)
    (fun x _ ↦ (chartAt E x).open_source.mem_nhds (mem_chart_source E x))
  let eFin := t.equivFin
  let m := t.card
  let α : Fin m → M := fun i ↦ (eFin.symm i).1
  let u : Fin m → Set M := fun i ↦ (chartAt E (α i)).source
  have hu_open : ∀ i, IsOpen (u i) := fun i ↦ (chartAt E (α i)).open_source
  have hu_cover : (⋃ i : Fin m, disjointed u i) = Set.univ := by
    rw [iUnion_disjointed]
    refine Set.Subset.antisymm (subset_univ _) fun x _ ↦ ?_
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact Set.mem_iUnion.mpr ⟨eFin ⟨y, hy⟩, by simpa [u, α] using hxy⟩
  have hdisj_meas : ∀ i : Fin m, MeasurableSet (disjointed u i) := fun i ↦ by
    rw [disjointed_eq_inter_compl]
    exact (hu_open i).measurableSet.inter
      (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ (hu_open j).measurableSet.compl)
  ext s hs
  have hs_split : s = ⋃ i : Fin m, (s ∩ disjointed u i) := by
    rw [← Set.inter_iUnion, hu_cover, Set.inter_univ]
  have hdisj_s : Pairwise (Function.onFun Disjoint fun i : Fin m ↦ s ∩ disjointed u i) :=
    fun i j hij ↦ (disjoint_disjointed u hij).mono inter_subset_right inter_subset_right
  rw [hs_split, measure_iUnion hdisj_s (fun i ↦ hs.inter (hdisj_meas i)),
    measure_iUnion hdisj_s (fun i ↦ hs.inter (hdisj_meas i))]
  refine tsum_congr fun i ↦ ?_
  exact hlocal (α i) (s ∩ disjointed u i) (hs.inter (hdisj_meas i))
    (inter_subset_right.trans (disjointed_subset u i))

/-- **Total mass invariance**: every smooth Kähler potential `φ ∈ σ.kahlerPotentials` induces a
Kähler volume measure with the same total mass as `σ`. -/
theorem kahlerVolMeasure_perturbed_univ [BorelSpace M] [CompactSpace M] [T2Space M]
    (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials) :
    (hσ.isKahler_perturbedForm_of_mem hφ).kahlerVolMeasure Set.univ =
      hσ.kahlerVolMeasure Set.univ := by
  have hτ := hσ.isKahler_perturbedForm_of_mem hφ
  have h1 := integral_kahlerVolMeasure_eq_integralTopForm hτ hn hn0
    (f := fun _ ↦ (1 : ℝ)) continuous_const
  have h2 := integral_kahlerVolMeasure_eq_integralTopForm hσ hn hn0
    (f := fun _ ↦ (1 : ℝ)) continuous_const
  simp only [one_smul] at h1 h2
  have htop :
      integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
          ((σ.perturbedForm φ).volumeForm n).1 =
        integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
          (σ.volumeForm n).1 := by
    have h := integralTopForm_perturbedForm_wedgePow_eq hn hn0 hσ φ
    have h1' : ((σ.perturbedForm φ).volumeForm n).1 =
        ((n.factorial : ℝ)⁻¹) • ((σ.perturbedForm φ).wedgePow n).1 := by
      funext x
      rw [SmoothTwoForm.volumeForm_apply, Pi.smul_apply, SmoothForm.wedgePow_apply]
    have h2' : (σ.volumeForm n).1 = ((n.factorial : ℝ)⁻¹) • (σ.wedgePow n).1 := by
      funext x
      rw [SmoothTwoForm.volumeForm_apply, Pi.smul_apply, SmoothForm.wedgePow_apply]
    rw [h1', h2', integralTopForm_smul, integralTopForm_smul, h]
  have hreal : (hτ.kahlerVolMeasure Set.univ).toReal = (hσ.kahlerVolMeasure Set.univ).toReal := by
    simpa [integral_const, Measure.real] using h1.trans (htop.trans h2.symm)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal

end KahlerVolMeasure

end SmoothTwoForm.IsKahler

/-! ### Dini's theorem and weak-uniform integral convergence -/

section DiniWeak

/-- **Dini's theorem** on a compact topological space: an antitone sequence of continuous real
functions converging pointwise to a continuous limit converges uniformly. -/
theorem tendstoUniformly_of_antitone_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : ℕ → C(X, ℝ)} {g : C(X, ℝ)}
    (hmono : ∀ k x, f (k + 1) x ≤ f k x)
    (hlim : ∀ x, Tendsto (fun k ↦ f k x) atTop (𝓝 (g x))) :
    TendstoUniformly (fun k x ↦ f k x) g atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hanti : ∀ x, Antitone (fun k ↦ f k x) := fun x ↦ antitone_nat_of_succ_le (fun k ↦ hmono k x)
  have hge : ∀ k x, g x ≤ f k x := fun k x ↦
    le_of_tendsto (hlim x) (eventually_atTop.2 ⟨k, fun m hm ↦ hanti x hm⟩)
  let U : ℕ → Set X := fun k ↦ {x | f k x - g x < ε}
  have hU_open : ∀ k, IsOpen (U k) := fun k ↦
    isOpen_lt ((f k).continuous.sub g.continuous) continuous_const
  have hU_cover : (Set.univ : Set X) ⊆ ⋃ k, U k := by
    intro x _
    have hx := (Metric.tendsto_atTop.1 (hlim x)) ε hε
    obtain ⟨k, hk⟩ := hx
    refine Set.mem_iUnion.2 ⟨k, ?_⟩
    have hdist := hk k le_rfl
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hge k x))] at hdist
    exact hdist
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cover
  let N := s.sup id
  refine eventually_atTop.2 ⟨N, fun k hk x ↦ ?_⟩
  obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ x))
  have hjk : j ≤ k := (Finset.le_sup (f := id) hj).trans hk
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hge k x))]
  have hle : f k x ≤ f j x := hanti x hjk
  linarith [show f j x - g x < ε from hxj]

/-- If `f_k → g` uniformly on a compact space `X`, `μ_k → μ` weakly against all `C(X, ℝ)`, and
`μ_k Set.univ = μ Set.univ < ⊤`, then `∫ f_k dμ_k → ∫ g dμ`. -/
theorem tendsto_integral_of_tendstoUniformly_of_weak {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : ℕ → Measure X} {ν : Measure X} [IsFiniteMeasure ν]
    (hmass : ∀ k, μ k Set.univ = ν Set.univ)
    (hweak : ∀ h : C(X, ℝ), Tendsto (fun k ↦ ∫ x, h x ∂μ k) atTop (𝓝 (∫ x, h x ∂ν)))
    {f : ℕ → C(X, ℝ)} {g : C(X, ℝ)}
    (hunif : TendstoUniformly (fun k x ↦ f k x) g atTop) :
    Tendsto (fun k ↦ ∫ x, f k x ∂μ k) atTop (𝓝 (∫ x, g x ∂ν)) := by
  have hfin : ∀ k, IsFiniteMeasure (μ k) := fun k ↦
    ⟨by rw [hmass k]; exact measure_lt_top ν Set.univ⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  set V : ℝ := (ν Set.univ).toReal
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  have h1 := (Metric.tendstoUniformly_iff.1 hunif) (ε / (2 * (V + 1))) (by positivity)
  have h2 := (Metric.tendsto_atTop.1 (hweak g)) (ε / 2) (half_pos hε)
  rw [eventually_atTop] at h1
  obtain ⟨N₁, hN₁⟩ := h1
  obtain ⟨N₂, hN₂⟩ := h2
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  have hk1 : N₁ ≤ k := le_of_max_le_left hk
  have hk2 : N₂ ≤ k := le_of_max_le_right hk
  have hint_fk : Integrable (f k) (μ k) :=
    (f k).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_g : Integrable g (μ k) :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdiff : ‖∫ x, f k x ∂μ k - ∫ x, g x ∂μ k‖ ≤ ε / 2 := by
    rw [← integral_sub hint_fk hint_g]
    calc ‖∫ x, (f k x - g x) ∂μ k‖
        ≤ ∫ x, ‖f k x - g x‖ ∂μ k := norm_integral_le_integral_norm _
      _ ≤ ∫ _, (ε / (2 * (V + 1))) ∂μ k := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun x ↦ norm_nonneg _)
            (integrable_const _) (Eventually.of_forall fun x ↦ ?_)
          have hx := hN₁ k hk1 x
          rw [Real.dist_eq, abs_sub_comm] at hx
          exact hx.le
      _ = (μ k Set.univ).toReal * (ε / (2 * (V + 1))) := by
          rw [integral_const, smul_eq_mul, Measure.real]
      _ = V * (ε / (2 * (V + 1))) := by rw [hmass k]
      _ ≤ (V + 1) * (ε / (2 * (V + 1))) := by gcongr; linarith
      _ = ε / 2 := by field_simp
  have hweak_k : dist (∫ x, g x ∂μ k) (∫ x, g x ∂ν) < ε / 2 := hN₂ k hk2
  calc dist (∫ x, f k x ∂μ k) (∫ x, g x ∂ν)
      ≤ dist (∫ x, f k x ∂μ k) (∫ x, g x ∂μ k) + dist (∫ x, g x ∂μ k) (∫ x, g x ∂ν) :=
        dist_triangle _ _ _
    _ = ‖∫ x, f k x ∂μ k - ∫ x, g x ∂μ k‖ + dist (∫ x, g x ∂μ k) (∫ x, g x ∂ν) := by
        rw [Real.dist_eq, Real.norm_eq_abs]
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hdiff hweak_k
    _ = ε := add_halves ε

end DiniWeak

end TauCeti
