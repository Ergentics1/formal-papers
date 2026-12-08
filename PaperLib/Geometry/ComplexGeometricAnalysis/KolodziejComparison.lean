/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejMeasure
public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejPotential

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Complex.LeviForm
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm

/-!
# Guo–Phong–Tong Pointwise Comparison and Support of Kähler Volume

This module proves the pointwise maximum-principle comparison lemma of Guo–Phong–Tong (2022)
together with the full-support property of the Kähler volume measure `hσ.kahlerVolMeasure`.

## Main Results

* `TauCeti.SmoothTwoForm.IsKahler.isOpenPosMeasure_kahlerVolMeasure`: full support of
  `hσ.kahlerVolMeasure`.
* `TauCeti.SmoothTwoForm.IsKahler.SmoothYauHyp`: smooth Yau existence interface.
* `TauCeti.SmoothTwoForm.IsKahler.gpt_pointwise_comparison`: Guo–Phong–Tong pointwise comparison
  bound `w - s ≤ δ (-ψ + Λ)^α` via an auxiliary smooth Monge–Ampère solution.
-/

@[expose] public section
noncomputable section

open Bundle Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold RealInnerProductSpace Topology TauCeti.ComplexManifold

namespace TauCeti

namespace SmoothTwoForm.IsKahler

section PointwiseHelpers

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- The Kähler volume measure `hσ.kahlerVolMeasure` is positive on every nonempty open set. -/
theorem isOpenPosMeasure_kahlerVolMeasure [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    (hσ : σ.IsKahlerForm E) : Measure.IsOpenPosMeasure hσ.kahlerVolMeasure := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let gσ : ContinuousRiemannianMetric E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    hσ.toContMDiffRiemannianMetric.toContinuousRiemannianMetric
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨gσ.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContinuousRiemannianBundle gσ
  rw [hσ.kahlerVolMeasure_eq_riemannianVolume]
  exact isOpenPosMeasure_riemannianVolume

omit [FiniteDimensional ℂ E] in
/-- Pointwise evaluation of `(realIDelDelBar E φ).1 x₀ ![v, J x₀ v]` in the preferred holomorphic
chart at `x₀` equals `2 * (leviForm (φ ∘ e⁻¹) (e x₀) v v).re`. -/
private theorem realIDelDelBar_eval_J_eq_re_leviForm
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x₀ : M) (v : TangentSpace 𝓘(ℝ, E) x₀) :
    (realIDelDelBar E φ).1 x₀ ![v, SmoothAlmostComplexStructure.ofComplexManifold E M x₀ v] =
      2 * (leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm)
        (extChartAt 𝓘(ℂ, E) x₀ x₀) (v : E) (v : E)).re := by
  let vE : E := v
  have hself : RoughForm.inChartAt (realIDelDelBar E φ).1 x₀ (extChartAt 𝓘(ℝ, E) x₀ x₀) =
      (realIDelDelBar E φ).1 x₀ :=
    RoughForm.inChartAt_extChartAt_self (realIDelDelBar E φ).1 x₀
  have hJv : (SmoothAlmostComplexStructure.ofComplexManifold E M x₀ v : E) =
      Complex.I • vE :=
    SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x₀ v
  have hvec : ![v, SmoothAlmostComplexStructure.ofComplexManifold E M x₀ v] =
      ![vE, Complex.I • vE] := by
    ext i; fin_cases i
    · rfl
    · exact hJv
  rw [← hself, hvec]
  exact realIDelDelBar_inChartAt_eval_I φ x₀ (mem_extChartAt_target x₀) vE vE

/-- One-dimensional second derivative test: a `C²` function at a local maximum has nonpositive
second derivative. -/
private theorem deriv_deriv_nonpos_of_isLocalMax {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g 0)
    (hmax : IsLocalMax g 0) : deriv (deriv g) 0 ≤ 0 := by
  by_contra hlt
  push Not at hlt
  have hd0 : deriv g 0 = 0 := hmax.deriv_eq_zero
  have hg_c1 : ContDiffAt ℝ 1 (deriv g) 0 := by
    have hfd : ContDiffAt ℝ 1 (fun t ↦ fderiv ℝ g t 1) 0 :=
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt).comp 0
        (hg.fderiv_right (m := 1) (by norm_num))
    exact hfd
  have hderiv2 : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 :=
    (hg_c1.differentiableAt one_ne_zero).hasDerivAt
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hderiv2
  have hpos_ev : ∀ᶠ t : ℝ in 𝓝[≠] 0, 0 < t⁻¹ • (deriv g (0 + t) - deriv g 0) :=
    hslope.eventually (Ioi_mem_nhds hlt)
  have hdiff_ev : ∀ᶠ t : ℝ in 𝓝 0, DifferentiableAt ℝ g t :=
    (hg.eventually (by simp)).mono fun t ht ↦ ht.differentiableAt (by norm_num)
  have hmem : {t : ℝ | g t ≤ g 0 ∧ DifferentiableAt ℝ g t ∧
      (t ≠ 0 → 0 < t⁻¹ • (deriv g (0 + t) - deriv g 0))} ∈ 𝓝 0 := by
    have h1 : ∀ᶠ t : ℝ in 𝓝 0, t ≠ 0 → 0 < t⁻¹ • (deriv g (0 + t) - deriv g 0) :=
      eventually_nhdsWithin_iff.mp hpos_ev
    exact hmax.and (hdiff_ev.and h1)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hmem
  set a : ℝ := δ / 2
  have ha_def : a = δ / 2 := rfl
  have ha_pos : 0 < a := half_pos hδ_pos
  have hcont : ContinuousOn g (Set.Icc 0 a) := fun t ht ↦
    (hδ (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2, ha_def]))).2.1.continuousAt
        |>.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (Set.Ioo 0 a) := fun t ht ↦
    (hδ (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1.le]; linarith [ht.2, ha_def]))).2.1
        |>.differentiableWithinAt
  obtain ⟨c, hc, hslope_eq⟩ := exists_deriv_eq_slope g ha_pos hcont hdiff
  have hc_ball : c ∈ Metric.ball 0 δ := Metric.mem_ball.mpr (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hc.1.le]; linarith [hc.2, ha_def])
  have hc_pos_deriv : 0 < deriv g c := by
    have h := (hδ hc_ball).2.2 hc.1.ne'
    rw [zero_add, hd0, sub_zero, smul_eq_mul] at h
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr hc.1)).mp h
  have ha_le : g a ≤ g 0 := (hδ (Metric.mem_ball.mpr (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ha_pos.le]; linarith [ha_def]))).1
  have hslope_nonpos : (g a - g 0) / (a - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith

omit [FiniteDimensional ℂ E] in
/-- Second derivative test for `realIDelDelBar` at a global maximum: if `φ` attains its global
maximum at `x₀`, then `(realIDelDelBar E φ).1 x₀ ![v, J x₀ v] ≤ 0` for every tangent vector `v`. -/
private theorem realIDelDelBar_nonpos_of_isMax
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {x₀ : M} (hmax : ∀ y : M, φ y ≤ φ x₀)
    (v : TangentSpace 𝓘(ℝ, E) x₀) :
    (realIDelDelBar E φ).1 x₀
      ![v, SmoothAlmostComplexStructure.ofComplexManifold E M x₀ v] ≤ 0 := by
  let vE : E := v
  rw [realIDelDelBar_eval_J_eq_re_leviForm φ x₀ v]
  change 2 * (leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm)
    (extChartAt 𝓘(ℂ, E) x₀ x₀) vE vE).re ≤ 0
  rw [re_leviForm_apply]
  set e := extChartAt 𝓘(ℂ, E) x₀
  set z₀ := e x₀
  set f : E → ℝ := φ ∘ e.symm
  have hf_c2 : ContDiffAt ℝ 2 f z₀ := by
    have hsm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (φ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm)
        (extChartAt 𝓘(ℝ, E) x₀).target :=
      φ.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)
    have hcd := (contMDiffOn_iff_contDiffOn.mp hsm) z₀ (mem_extChartAt_target x₀)
    exact (hcd.contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds
      (mem_extChartAt_target x₀))).of_le (by simp)
  have hf_max : IsLocalMax f z₀ := by
    refine Filter.eventually_of_mem ((isOpen_extChartAt_target x₀).mem_nhds
      (mem_extChartAt_target x₀)) fun y _ ↦ ?_
    change φ (e.symm y) ≤ φ (e.symm z₀)
    rw [e.left_inv (mem_extChartAt_source x₀)]
    exact hmax _
  have hdir (w : E) : fderiv ℝ (fderiv ℝ f) z₀ w w ≤ 0 := by
    let γ : ℝ → E := fun t ↦ z₀ + t • w
    have hγ_sm : ContDiff ℝ 2 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
    have hγ0 : γ 0 = z₀ := by simp [γ]
    have hf_c2' : ContDiffAt ℝ 2 f (γ 0) := hγ0.symm ▸ hf_c2
    have hg_c2 : ContDiffAt ℝ 2 (f ∘ γ) 0 := hf_c2'.comp 0 hγ_sm.contDiffAt
    have hf_max' : IsLocalMax f (γ 0) := hγ0.symm ▸ hf_max
    have hg_max : IsLocalMax (f ∘ γ) 0 :=
      hf_max'.comp_of_tendsto hγ_sm.continuous.continuousAt.tendsto
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ w t := fun t ↦ by
      have h := (hasDerivAt_const t z₀).add ((hasDerivAt_id t).smul_const w)
      simpa [γ, Pi.add_def] using h
    have h1 : deriv (f ∘ γ) =ᶠ[𝓝 0] fun t ↦ fderiv ℝ f (γ t) w := by
      have hf_diff : ∀ᶠ y : E in 𝓝 z₀, DifferentiableAt ℝ f y :=
        hf_c2.eventually (by simp) |>.mono fun y hy ↦ hy.differentiableAt (by norm_num)
      filter_upwards [(hγ0 ▸ hγ_sm.continuous.continuousAt.tendsto).eventually hf_diff] with t ht
      exact (ht.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)).deriv
    have h2 : deriv (deriv (f ∘ γ)) 0 = fderiv ℝ (fderiv ℝ f) z₀ w w := by
      rw [h1.deriv_eq]
      have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) z₀ :=
        (hf_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      have hg : HasFDerivAt (fun y ↦ fderiv ℝ f y w)
          ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ f) z₀)) (γ 0) := by
        rw [hγ0]
        exact (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp z₀ hfd_diff.hasFDerivAt
      simpa [Function.comp_def] using (hg.comp_hasDerivAt (0 : ℝ) (hγ_deriv 0)).deriv
    rw [← h2]
    exact deriv_deriv_nonpos_of_isLocalMax hg_c2 hg_max
  have h1 := hdir vE
  have h2 := hdir (Complex.I • vE)
  linarith

/-- Positive homogeneity of `maRatio`: `maRatio hσ (c • τ) hn x = c ^ n * maRatio hσ τ hn x`. -/
private theorem maRatio_smul (hσ : σ.IsKahlerForm E) (τ : SmoothTwoForm 𝓘(ℝ, E) M)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (c : ℝ) (x : M) :
    maRatio hσ (c • τ) hn x = c ^ n * maRatio hσ τ hn x := by
  refine maRatio_eq_of_wedgePow_eq hσ hn (f := fun y ↦ c ^ n * maRatio hσ τ hn y) (fun y ↦ ?_) x
  rw [SmoothForm.wedgePow_apply, SmoothForm.smul_toRoughForm, Pi.smul_apply,
    ContinuousAlternatingMap.wedgePow_smul, ← SmoothForm.wedgePow_apply,
    wedgePow_eq_maRatio_smul hσ τ hn y, smul_smul]

/-- Pointwise Monge–Ampère determinant monotonicity: if two Kähler forms satisfy
`τ₁(v, Jv) ≤ τ₂(v, Jv)` for all tangent vectors `v` at `x`, then
`maRatio hσ τ₁ hn x ≤ maRatio hσ τ₂ hn x`. -/
private theorem maRatio_le_of_pointwise_le (hσ : σ.IsKahlerForm E)
    {τ₁ τ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ₁ : τ₁.IsKahlerForm E) (hτ₂ : τ₂.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (x : M)
    (hle : ∀ v : TangentSpace 𝓘(ℝ, E) x,
      τ₁.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E M x v] ≤
        τ₂.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E M x v]) :
    maRatio hσ τ₁ hn x ≤ maRatio hσ τ₂ hn x := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hnR : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) = 2 * n :=
    (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)
  set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
  let g₁ := hτ₁.toContMDiffRiemannianMetric.toContinuousRiemannianMetric.toRiemannianMetric
  let g₂ := hτ₂.toContMDiffRiemannianMetric.toContinuousRiemannianMetric.toRiemannianMetric
  -- Bilinearity and symmetry of `g₂.inner x` using `g₂` as temporary Riemannian bundle.
  have hg₂_add_left (u₁ u₂ v : TangentSpace 𝓘(ℝ, E) x) :
      g₂.inner x (u₁ + u₂) v = g₂.inner x u₁ v + g₂.inner x u₂ v := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := ⟨g₂⟩
    exact inner_add_left u₁ u₂ v
  have hg₂_add_right (u v₁ v₂ : TangentSpace 𝓘(ℝ, E) x) :
      g₂.inner x u (v₁ + v₂) = g₂.inner x u v₁ + g₂.inner x u v₂ := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := ⟨g₂⟩
    exact inner_add_right u v₁ v₂
  have hg₂_smul_left (r : ℝ) (u v : TangentSpace 𝓘(ℝ, E) x) :
      g₂.inner x (r • u) v = r * g₂.inner x u v := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := ⟨g₂⟩
    exact real_inner_smul_left u v r
  have hg₂_smul_right (r : ℝ) (u v : TangentSpace 𝓘(ℝ, E) x) :
      g₂.inner x u (r • v) = r * g₂.inner x u v := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := ⟨g₂⟩
    exact real_inner_smul_right u v r
  have hg₂_symm (u v : TangentSpace 𝓘(ℝ, E) x) : g₂.inner x u v = g₂.inner x v u := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := ⟨g₂⟩
    exact real_inner_comm v u
  -- Equip `TangentSpace 𝓘(ℝ, E) x` with the inner product of `τ₁`.
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := ⟨g₁⟩
  -- Define the `g₁`-symmetric linear operator `T` representing `g₂(u, v) = g₁(T u, v)`.
  let toDual := InnerProductSpace.toDual ℝ (TangentSpace 𝓘(ℝ, E) x)
  let B₂_lin : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] StrongDual ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    { toFun := fun u ↦
        ({ toFun := fun v ↦ g₂.inner x u v
           map_add' := fun v₁ v₂ ↦ hg₂_add_right u v₁ v₂
           map_smul' := fun r v ↦ by simp [hg₂_smul_right] } :
          TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] ℝ).toContinuousLinearMap
      map_add' := fun u₁ u₂ ↦ by ext v; exact hg₂_add_left u₁ u₂ v
      map_smul' := fun r u ↦ by ext v; exact hg₂_smul_left r u v }
  let T : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x :=
    toDual.symm.toLinearMap.comp B₂_lin
  have hT_inner (u v : TangentSpace 𝓘(ℝ, E) x) :
      ⟪T u, v⟫ = hτ₂.toContMDiffRiemannianMetric.inner x u v := by
    change ⟪toDual.symm (B₂_lin u), v⟫ = _
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  have hT_symm : T.IsSymmetric := fun u v ↦ by
    rw [hT_inner u v, real_inner_comm, hT_inner v u]
    exact hg₂_symm u v
  let b : OrthonormalBasis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    hT_symm.eigenvectorBasis hnR
  let lam : Fin (2 * n) → ℝ := hT_symm.eigenvalues hnR
  have hlam_ge (i : Fin (2 * n)) : 1 ≤ lam i := by
    have heig := hT_symm.apply_eigenvectorBasis hnR i
    have h1 : lam i = ⟪T (b i), b i⟫ := by
      rw [heig, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i]
      simp [lam]
    rw [h1, hT_inner]
    have h2 : hτ₁.toContMDiffRiemannianMetric.inner x (b i) (b i) = 1 := by
      change ⟪b i, b i⟫ = 1
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i]; norm_num
    rw [← h2, SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner hτ₁,
      SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner hτ₂,
      SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply]
    exact hle (b i)
  have hlam_pos (i : Fin (2 * n)) : 0 < lam i := lt_of_lt_of_le zero_lt_one (hlam_ge i)
  have hinner2_b (i j : Fin (2 * n)) :
      g₂.inner x (b i) (b j) = if i = j then lam i else 0 := by
    change hτ₂.toContMDiffRiemannianMetric.inner x (b i) (b j) = _
    rw [← hT_inner, hT_symm.apply_eigenvectorBasis hnR i, real_inner_smul_left]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, b.orthonormal.1 i]
      simp [lam]
    · rw [ite_eq_right hij, b.orthonormal.2 hij]; ring
  have hvol1 : |(τ₁.volumeForm n).1 x b| = 1 := by
    have h1 := congrFun (hτ₁.volumeForm_eq_riemannianVolumeForm hn) x
    change (τ₁.volumeForm n).1 x = riemannianVolumeForm o x at h1
    rw [h1]
    exact abs_riemannianVolumeForm_apply_orthonormal o x b
  -- Build a `g₂`-orthonormal basis `b' i = (√(lam i))⁻¹ • b i`.
  let c : Fin (2 * n) → ℝ := fun i ↦ (Real.sqrt (lam i))⁻¹
  have hc_pos (i : Fin (2 * n)) : 0 < c i := inv_pos.mpr (Real.sqrt_pos.mpr (hlam_pos i))
  have hvol2_scaled : |(τ₂.volumeForm n).1 x (fun i ↦ c i • b i)| = 1 := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := ⟨g₂⟩
    have horth2 : Orthonormal ℝ (fun i : Fin (2 * n) ↦ c i • b i) := by
      rw [orthonormal_iff_ite]
      intro i j
      rw [real_inner_smul_left, real_inner_smul_right]
      change c i * (c j * g₂.inner x (b i) (b j)) = if i = j then 1 else 0
      rw [hinner2_b i j]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, ite_eq_left rfl]
        have hsq : Real.sqrt (lam i) * Real.sqrt (lam i) = lam i :=
          Real.mul_self_sqrt (hlam_pos i).le
        dsimp only [c]
        field_simp [(Real.sqrt_pos.mpr (hlam_pos i)).ne']
        nlinarith [hsq]
      · rw [ite_eq_right hij, ite_eq_right hij]; ring
    have hspan2 : ⊤ ≤ Submodule.span ℝ (Set.range fun i : Fin (2 * n) ↦ c i • b i) := by
      have hcard : Fintype.card (Fin (2 * n)) = Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) := by
        rw [Fintype.card_fin, hnR]
      exact (Submodule.eq_top_of_finrank_eq
        ((finrank_span_eq_card horth2.linearIndependent).trans hcard)).ge
    let b₂_basis : Module.Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
      Module.Basis.mk horth2.linearIndependent hspan2
    have hb₂_basis_coe : (b₂_basis : Fin (2 * n) → TangentSpace 𝓘(ℝ, E) x) =
        fun i ↦ c i • b i := by
      funext i; simp [b₂_basis]
    let b₂ : OrthonormalBasis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
      b₂_basis.toOrthonormalBasis (by rwa [hb₂_basis_coe])
    have hb₂_coe : (b₂ : Fin (2 * n) → TangentSpace 𝓘(ℝ, E) x) = fun i ↦ c i • b i := by
      funext i; simp [b₂, b₂_basis]
    have h2 := congrFun (hτ₂.volumeForm_eq_riemannianVolumeForm hn) x
    change (τ₂.volumeForm n).1 x = riemannianVolumeForm o x at h2
    rw [← hb₂_coe, h2]
    exact abs_riemannianVolumeForm_apply_orthonormal o x b₂
  -- Scale factor identity `(τ₂.volumeForm n).1 x (fun i ↦ c i • b i) = (∏ i, c i) * ...`.
  have hscale : (τ₂.volumeForm n).1 x (fun i ↦ c i • b i) =
      (∏ i : Fin (2 * n), c i) * (τ₂.volumeForm n).1 x b := by
    simpa [smul_eq_mul] using ((τ₂.volumeForm n).1 x).toAlternatingMap.map_smul_univ c b
  have hprod_le : ∏ i : Fin (2 * n), c i ≤ 1 := by
    suffices ∀ s : Finset (Fin (2 * n)), ∏ i ∈ s, c i ≤ 1 from this Finset.univ
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha1 : c a ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (hlam_ge a))
      have hs_nn : 0 ≤ ∏ i ∈ s, c i := Finset.prod_nonneg fun i _ ↦ (hc_pos i).le
      nlinarith
  have hprod_pos : 0 < ∏ i : Fin (2 * n), c i := Finset.prod_pos fun i _ ↦ hc_pos i
  have hvol2_ge : 1 ≤ |(τ₂.volumeForm n).1 x b| := by
    rw [hscale, abs_mul, abs_of_pos hprod_pos] at hvol2_scaled
    have hnn : 0 ≤ |(τ₂.volumeForm n).1 x b| := abs_nonneg _
    nlinarith
  have hv1 := congrArg (fun f : TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * n)]→L[ℝ] ℝ ↦ |f b|)
    (volumeForm_eq_maRatio_smul hσ τ₁ hn x)
  have hv2 := congrArg (fun f : TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * n)]→L[ℝ] ℝ ↦ |f b|)
    (volumeForm_eq_maRatio_smul hσ τ₂ hn x)
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, abs_mul,
    abs_of_pos (maRatio_pos hσ hτ₁ hn x), abs_of_pos (maRatio_pos hσ hτ₂ hn x)] at hv1 hv2
  have hσb_pos : 0 < |(σ.volumeForm n).1 x b| := by
    by_contra h0
    have h0' : |(σ.volumeForm n).1 x b| = 0 := le_antisymm (not_lt.mp h0) (abs_nonneg _)
    rw [h0', mul_zero] at hv1
    linarith [hvol1]
  nlinarith [hvol1, hvol2_ge, hv1, hv2]

end PointwiseHelpers

/-! ### Part 2: Smooth approximation `τ_ε` and GPT pointwise comparison -/

section GPTComparison

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- Smooth strictly positive approximation `τ_ε(t) = (t + √(t² + ε²)) / 2` to `max t 0`. -/
def tauEps (ε t : ℝ) : ℝ := (t + Real.sqrt (t ^ 2 + ε ^ 2)) / 2

/-- Value of `tauEps ε` at `0` for `0 ≤ ε`. -/
@[simp]
theorem tauEps_zero {ε : ℝ} (hε : 0 ≤ ε) : tauEps ε 0 = ε / 2 := by
  simp [tauEps, Real.sqrt_sq hε]

/-- Smoothness of `tauEps ε` for `ε > 0`. -/
theorem contDiff_tauEps {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (tauEps ε) := by
  have hpos : ∀ t : ℝ, t ^ 2 + ε ^ 2 ≠ 0 := fun t ↦ by positivity
  exact ((contDiff_id.add
    ((contDiff_id.pow 2 |>.add contDiff_const).sqrt hpos)).div_const 2)

/-- Strict positivity of `tauEps ε t` for `ε > 0`. -/
theorem tauEps_pos {ε : ℝ} (hε : 0 < ε) (t : ℝ) : 0 < tauEps ε t := by
  dsimp only [tauEps]
  have h1 : |t| < Real.sqrt (t ^ 2 + ε ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg t) (by nlinarith)
  linarith [neg_abs_le t]

/-- Strict lower bound `t < tauEps ε t` for `ε > 0`. -/
theorem lt_tauEps {ε : ℝ} (hε : 0 < ε) (t : ℝ) : t < tauEps ε t := by
  dsimp only [tauEps]
  have h1 : |t| < Real.sqrt (t ^ 2 + ε ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg t) (by nlinarith)
  linarith [le_abs_self t]

/-- Lower bound `max t 0 ≤ tauEps ε t` for `ε > 0`. -/
theorem max_le_tauEps {ε : ℝ} (hε : 0 < ε) (t : ℝ) : max t 0 ≤ tauEps ε t :=
  max_le (lt_tauEps hε t).le (tauEps_pos hε t).le

/-- Upper bound `tauEps ε t ≤ max t 0 + ε / 2` for `ε > 0`. -/
theorem tauEps_le_max_add {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    tauEps ε t ≤ max t 0 + ε / 2 := by
  dsimp only [tauEps]
  have hsq : Real.sqrt (t ^ 2 + ε ^ 2) ≤ |t| + ε := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hnn : 0 ≤ |t| := abs_nonneg t
    nlinarith [sq_abs t]
  have hmax : (t + |t|) / 2 = max t 0 := by
    rcases le_total t 0 with ht | ht
    · rw [abs_of_nonpos ht, max_eq_right ht]; ring
    · rw [abs_of_nonneg ht, max_eq_left ht]; ring
  linarith

/-- Subadditivity of concave powers: `(a + b) ^ α ≤ a ^ α + b ^ α` for `a, b ≥ 0` and
`0 < α ≤ 1`. -/
theorem rpow_add_le_add_rpow {a b α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hα0 : 0 < α) (hα1 : α ≤ 1) : (a + b) ^ α ≤ a ^ α + b ^ α := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with h0 | hpos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0, Real.zero_rpow hα0.ne']
  · have ha' : a / (a + b) ≤ (a / (a + b)) ^ α :=
      Real.self_le_rpow_of_le_one (div_nonneg ha hpos.le) ((div_le_one hpos).mpr (by linarith)) hα1
    have hb' : b / (a + b) ≤ (b / (a + b)) ^ α :=
      Real.self_le_rpow_of_le_one (div_nonneg hb hpos.le) ((div_le_one hpos).mpr (by linarith)) hα1
    have hsum : 1 ≤ (a / (a + b)) ^ α + (b / (a + b)) ^ α := by
      have h1 : a / (a + b) + b / (a + b) = 1 := by field_simp [hpos.ne']
      linarith
    rw [Real.div_rpow ha hpos.le, Real.div_rpow hb hpos.le, ← add_div] at hsum
    exact (one_le_div (Real.rpow_pos_of_pos hpos α)).mp hsum

/-- Smooth Yau existence property for `(M, σ)` in complex dimension `n`. -/
abbrev SmoothYauHyp (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n) : Prop :=
  ∀ (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
    (∀ x, 0 < f x) →
    (∫ x, f x ∂hσ.kahlerVolMeasure = (hσ.kahlerVolMeasure Set.univ).toReal) →
    ∃ φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      φ ∈ σ.kahlerPotentials ∧ sSup (Set.range φ) = 0 ∧
      ∀ x, maRatio hσ (σ.perturbedForm φ) hn x = f x

/-- **Guo–Phong–Tong pointwise comparison lemma**: given smooth Kähler potentials `φ₁, φ₂`,
`θ ∈ [0, 1)` with `η = 1 - θ > 0`, `w = θ • φ₂ - φ₁`, level `s`, and smoothing parameter `ε > 0`,
solving the auxiliary smooth Monge–Ampère equation with right-hand side `τ_ε(w - s) f₁ / A_{s,ε}`
yields a normalized smooth Kähler potential `ψ` satisfying `w - s ≤ δ (-ψ + Λ)^α` everywhere. -/
theorem gpt_pointwise_comparison [Nonempty M]
    (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    (hYau : SmoothYauHyp hσ hn)
    {φ₁ φ₂ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ₁ : φ₁ ∈ σ.kahlerPotentials) (hφ₂ : φ₂ ∈ σ.kahlerPotentials)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let μ := hσ.kahlerVolMeasure
    let V : ℝ := (μ Set.univ).toReal
    let f₁ : M → ℝ := maRatio hσ (σ.perturbedForm φ₁) hn
    let w : M → ℝ := fun x ↦ θ * φ₂ x - φ₁ x
    let A : ℝ := (∫ x, tauEps ε (w x - s) * f₁ x ∂μ) / V
    let α : ℝ := (n : ℝ) / ((n : ℝ) + 1)
    let η : ℝ := 1 - θ
    let δ : ℝ := α ^ (-α) * A ^ (1 / ((n : ℝ) + 1))
    let Λ : ℝ := α * A / η ^ (n + 1)
    0 < A ∧ ∃ ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      ψ ∈ σ.kahlerPotentials ∧ sSup (Set.range ψ) = 0 ∧
      ∀ x, w x - s ≤ δ * (-ψ x + Λ) ^ α := by
  intro μ V f₁ w A α η δ Λ
  have _ : IsFiniteMeasure μ := hσ.isFiniteMeasure_kahlerVolMeasure
  have _ : Measure.IsOpenPosMeasure μ := hσ.isOpenPosMeasure_kahlerVolMeasure
  have hV_pos : 0 < V :=
    ENNReal.toReal_pos hσ.kahlerVolMeasure_univ_pos.ne' (measure_ne_top μ Set.univ)
  have hη_pos : 0 < η := sub_pos.mpr hθ1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hα_pos : 0 < α := div_pos hn_pos hn1_pos
  have hω₁ : (σ.perturbedForm φ₁).IsKahlerForm E := hσ.isKahler_perturbedForm_of_mem hφ₁
  have hω₂ : (σ.perturbedForm φ₂).IsKahlerForm E := hσ.isKahler_perturbedForm_of_mem hφ₂
  have hf₁_sm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f₁ :=
    contMDiff_maRatio hσ (σ.perturbedForm φ₁) hn
  have hf₁_pos : ∀ x, 0 < f₁ x := fun x ↦ maRatio_pos hσ hω₁ hn x
  let wS : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := θ • φ₂ - φ₁
  have hwS_apply (x : M) : wS x = w x := rfl
  let g_num : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun x ↦ tauEps ε (w x - s) * f₁ x,
      ((contDiff_tauEps hε).contMDiff.comp (wS.contMDiff.sub contMDiff_const)).mul hf₁_sm⟩
  have hg_pos : ∀ x, 0 < g_num x := fun x ↦ mul_pos (tauEps_pos hε _) (hf₁_pos x)
  have hg_int : Integrable (fun x ↦ g_num x) μ :=
    g_num.contMDiff.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_pos : 0 < ∫ x, g_num x ∂μ :=
    integral_pos_of_integrable_nonneg_ne_zero (f := fun x ↦ g_num x)
      g_num.contMDiff.continuous hg_int (fun x ↦ (hg_pos x).le)
      (hg_pos (Classical.arbitrary M)).ne'
  have hA_pos : 0 < A := div_pos hint_pos hV_pos
  have hδ_pos : 0 < δ := by positivity
  have hΛ_pos : 0 < Λ := by positivity
  -- Build normalized smooth positive density `fψ = g_num / A` and solve Smooth Yau.
  let fψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun x ↦ g_num x / A, g_num.contMDiff.div_const A⟩
  have hfψ_pos : ∀ x, 0 < fψ x := fun x ↦ div_pos (hg_pos x) hA_pos
  have hfψ_int : ∫ x, fψ x ∂μ = V := by
    change ∫ x, (tauEps ε (w x - s) * f₁ x) / A ∂μ = V
    rw [integral_div]
    dsimp only [A]
    have hne : ∫ x, tauEps ε (w x - s) * f₁ x ∂μ ≠ 0 := hint_pos.ne'
    field_simp [hV_pos.ne', hne]
  obtain ⟨ψ, hψ_mem, hψ_sup, hψ_ma⟩ := hYau fψ hfψ_pos hfψ_int
  have hωψ : (σ.perturbedForm ψ).IsKahlerForm E := hσ.isKahler_perturbedForm_of_mem hψ_mem
  have hψ_nonpos : ∀ x, ψ x ≤ 0 := fun x ↦ by
    have hbdd : BddAbove (Set.range ψ) := by
      rw [← Set.image_univ]; exact (isCompact_univ.image ψ.contMDiff.continuous).bddAbove
    exact hψ_sup ▸ le_csSup hbdd ⟨x, rfl⟩
  refine ⟨hA_pos, ψ, hψ_mem, hψ_sup, ?_⟩
  let h : ℝ → ℝ := fun t ↦ -δ * (-t + Λ) ^ α
  have hψ_arg_pos (x : M) : 0 < -ψ x + Λ := by linarith [hψ_nonpos x]
  have h_cdAt {t : ℝ} (ht : 0 < -t + Λ) : ContDiffAt ℝ ∞ h t := by
    have h1 : ContDiffAt ℝ ∞ (fun r : ℝ ↦ -r + Λ) t := (contDiff_neg.add contDiff_const).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun r : ℝ ↦ r ^ α) (-t + Λ) := by
      have hexp : ContDiffAt ℝ ∞ (fun r : ℝ ↦ Real.exp (Real.log r * α)) (-t + Λ) :=
        Real.contDiff_exp.contDiffAt.comp _ ((Real.contDiffAt_log.mpr ht.ne').mul contDiffAt_const)
      refine hexp.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds ht] with r hr
      exact Real.rpow_def_of_pos hr α
    exact contDiffAt_const.mul (by simpa [Function.comp_def] using h2.comp t h1)
  let hψS : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun x ↦ h (ψ x), fun x ↦ ((h_cdAt (hψ_arg_pos x)).contMDiffAt).comp x (ψ.contMDiff x)⟩
  let sC : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨fun _ ↦ s, contMDiff_const⟩
  let Φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := (wS - sC) + hψS
  -- Take a global maximum `x₀` of `Φ` on compact `M`.
  obtain ⟨x₀, _, hmax₀⟩ :=
    isCompact_univ.exists_isMaxOn univ_nonempty Φ.contMDiff.continuous.continuousOn
  have hΦ_max : ∀ y : M, Φ y ≤ Φ x₀ := fun y ↦ hmax₀ (mem_univ y)
  -- Compute `h'(t)` and `h''(t)` at `t = ψ x₀`.
  set t₀ : ℝ := ψ x₀
  set u₀ : ℝ := -t₀ + Λ
  have hu₀_pos : 0 < u₀ := hψ_arg_pos x₀
  have hu₀_ge : Λ ≤ u₀ := by dsimp [u₀, t₀]; linarith [hψ_nonpos x₀]
  have hh_deriv_near : ∀ᶠ t : ℝ in 𝓝 t₀,
      HasDerivAt h (δ * α * (-t + Λ) ^ (α - 1)) t := by
    filter_upwards [(continuous_neg.add continuous_const).continuousAt.eventually
      (Ioi_mem_nhds hu₀_pos)] with t ht
    have hinner : HasDerivAt (fun r : ℝ ↦ -r + Λ) (-1) t := by
      simpa using (hasDerivAt_id t).neg.add_const Λ
    have hpow : HasDerivAt (fun r : ℝ ↦ (-r + Λ) ^ α) (-1 * α * (-t + Λ) ^ (α - 1)) t :=
      hinner.rpow_const (Or.inl ht.ne')
    have hmul := hpow.const_mul (-δ)
    convert hmul using 1
    ring
  have hh_d1 : deriv h t₀ = δ * α * u₀ ^ (α - 1) := hh_deriv_near.self_of_nhds.deriv
  have hh_d2 : iteratedDeriv 2 h t₀ = δ * α * (1 - α) * u₀ ^ (α - 2) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have heq : deriv h =ᶠ[𝓝 t₀] fun t ↦ δ * α * (-t + Λ) ^ (α - 1) :=
      hh_deriv_near.mono fun t ht ↦ ht.deriv
    rw [heq.deriv_eq]
    have hinner : HasDerivAt (fun r : ℝ ↦ -r + Λ) (-1) t₀ := by
      simpa using (hasDerivAt_id t₀).neg.add_const Λ
    have hpow : HasDerivAt (fun r : ℝ ↦ (-r + Λ) ^ (α - 1))
        (-1 * (α - 1) * (-t₀ + Λ) ^ (α - 1 - 1)) t₀ :=
      hinner.rpow_const (Or.inl hu₀_pos.ne')
    have hmul := hpow.const_mul (δ * α)
    rw [hmul.deriv]
    have hexp : α - 1 - 1 = α - 2 := by ring
    change δ * α * (-1 * (α - 1) * u₀ ^ (α - 1 - 1)) = _
    rw [hexp]; ring
  have hα_lt1 : α < 1 := (div_lt_one hn1_pos).mpr (by linarith)
  have hh_d2_nn : 0 ≤ iteratedDeriv 2 h t₀ := by
    rw [hh_d2]
    have h1 : 0 ≤ 1 - α := by linarith
    positivity
  -- Show `h'(t₀) > 0` and `h'(t₀) ≤ η`.
  set c₀ : ℝ := deriv h t₀
  have hc₀_pos : 0 < c₀ := by rw [show c₀ = δ * α * u₀ ^ (α - 1) from hh_d1]; positivity
  have hc₀_le_η : c₀ ≤ η := by
    have hexp : α - 1 = -(1 / ((n : ℝ) + 1)) := by dsimp only [α]; field_simp [hn1_pos.ne']; ring
    have hmono : u₀ ^ (α - 1) ≤ Λ ^ (α - 1) := by
      rw [hexp, Real.rpow_neg hu₀_pos.le, Real.rpow_neg hΛ_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hΛ_pos _)
        (Real.rpow_le_rpow hΛ_pos.le hu₀_ge (by positivity))
    have hcalc : δ * α * Λ ^ (α - 1) = η := by
      rw [hexp]
      dsimp only [δ, Λ]
      have h1 : (α * A / η ^ (n + 1)) ^ (-(1 / ((n : ℝ) + 1))) =
          α ^ (-(1 / ((n : ℝ) + 1))) * A ^ (-(1 / ((n : ℝ) + 1))) * η := by
        rw [Real.rpow_neg (by positivity), Real.div_rpow (by positivity) (by positivity),
          Real.mul_rpow hα_pos.le hA_pos.le, ← Real.rpow_natCast η (n + 1),
          ← Real.rpow_mul hη_pos.le]
        have hnat : ((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1)) = 1 := by
          push_cast; field_simp [hn1_pos.ne']
        rw [hnat, Real.rpow_one, inv_div, div_eq_mul_inv, mul_inv,
          ← Real.rpow_neg hα_pos.le, ← Real.rpow_neg hA_pos.le]
        ring
      rw [h1]
      have hA_cancel : A ^ (1 / ((n : ℝ) + 1)) * A ^ (-(1 / ((n : ℝ) + 1))) = 1 := by
        rw [← Real.rpow_add hA_pos, add_neg_cancel, Real.rpow_zero]
      have hα_cancel : α ^ (-α) * α * α ^ (-(1 / ((n : ℝ) + 1))) = 1 := by
        calc α ^ (-α) * α * α ^ (-(1 / ((n : ℝ) + 1)))
            = α ^ (-α) * α ^ (1 : ℝ) * α ^ (-(1 / ((n : ℝ) + 1))) := by rw [Real.rpow_one]
          _ = α ^ (-α + 1 + -(1 / ((n : ℝ) + 1))) := by
                rw [← Real.rpow_add hα_pos, ← Real.rpow_add hα_pos]
          _ = α ^ (0 : ℝ) := by
                congr 1; dsimp only [α]; field_simp [hn1_pos.ne']; ring
          _ = 1 := Real.rpow_zero α
      calc α ^ (-α) * A ^ (1 / ((n : ℝ) + 1)) * α *
            (α ^ (-(1 / ((n : ℝ) + 1))) * A ^ (-(1 / ((n : ℝ) + 1))) * η)
          = (α ^ (-α) * α * α ^ (-(1 / ((n : ℝ) + 1)))) *
              (A ^ (1 / ((n : ℝ) + 1)) * A ^ (-(1 / ((n : ℝ) + 1)))) * η := by ring
        _ = 1 * 1 * η := by rw [hα_cancel, hA_cancel]
        _ = η := by ring
    calc c₀ = δ * α * u₀ ^ (α - 1) := hh_d1
      _ ≤ δ * α * Λ ^ (α - 1) := mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = η := hcalc
  -- Apply second derivative test at `x₀` to get `c₀ • (σ + i∂∂̄ ψ) ≤ σ + i∂∂̄ φ₁` at `x₀`.
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have hcomp_le (v : TangentSpace 𝓘(ℝ, E) x₀) :
      c₀ * (realIDelDelBar E ψ).1 x₀ ![v, J x₀ v] ≤
        (realIDelDelBar E hψS).1 x₀ ![v, J x₀ v] := by
    rw [realIDelDelBar_eval_J_eq_re_leviForm ψ x₀ v, realIDelDelBar_eval_J_eq_re_leviForm hψS x₀ v]
    set e := extChartAt 𝓘(ℂ, E) x₀
    set z₀ := e x₀
    have hψ_c2 : ContDiffAt ℝ 2 (ψ ∘ e.symm) z₀ := by
      have hsm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (ψ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm)
          (extChartAt 𝓘(ℝ, E) x₀).target :=
        ψ.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)
      have hcd := (contMDiffOn_iff_contDiffOn.mp hsm) z₀ (mem_extChartAt_target x₀)
      exact (hcd.contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds
        (mem_extChartAt_target x₀))).of_le (by simp)
    have hcomp_eq : (hψS : M → ℝ) ∘ e.symm = h ∘ (ψ ∘ e.symm) := rfl
    have hz₀_val : (ψ ∘ e.symm) z₀ = t₀ := by
      simp only [Function.comp_apply, z₀, t₀, e.left_inv (mem_extChartAt_source x₀)]
    rw [hcomp_eq]
    have hh_c2 : ContDiffAt ℝ 2 h ((ψ ∘ e.symm) z₀) := by
      rw [hz₀_val]; exact (h_cdAt hu₀_pos).of_le (by simp)
    have hhh₂ : 0 ≤ iteratedDeriv 2 h ((ψ ∘ e.symm) z₀) := by rwa [hz₀_val]
    have hle := le_re_leviForm_scalar_comp_apply_self hh_c2 hψ_c2 hhh₂ (v : E)
    rw [hz₀_val] at hle
    change deriv h t₀ * (2 * (leviForm (ψ ∘ e.symm) z₀ (v : E) (v : E)).re) ≤ _
    linarith
  have hdd_Φ : realIDelDelBar E Φ =
      θ • realIDelDelBar E φ₂ - realIDelDelBar E φ₁ + realIDelDelBar E hψS := by
    have hc : realIDelDelBar E sC = 0 := realIDelDelBar_const (E := E) s
    dsimp only [Φ, wS]
    rw [map_add, map_sub, map_sub, map_smul, hc, sub_zero]
  have hform_le (v : TangentSpace 𝓘(ℝ, E) x₀) :
      (c₀ • σ.perturbedForm ψ).1 x₀ ![v, J x₀ v] ≤ (σ.perturbedForm φ₁).1 x₀ ![v, J x₀ v] := by
    have hmax_dd : (realIDelDelBar E Φ).1 x₀ ![v, J x₀ v] ≤ 0 :=
      realIDelDelBar_nonpos_of_isMax Φ hΦ_max v
    rw [hdd_Φ] at hmax_dd
    have hσ_nn : 0 ≤ σ.1 x₀ ![v, J x₀ v] := by
      by_cases hv : v = 0
      · subst hv
        have h0 : σ.1 x₀ ![0, J x₀ 0] = 0 := by
          simpa using (σ.1 x₀).map_coord_zero (0 : Fin 2) (m := ![0, J x₀ 0]) rfl
        rw [h0]
      · rw [← SmoothBundleForm.eval₂_apply]
        exact ((SmoothTwoForm.tames_iff.mp hσ.tames) x₀ v hv).le
    have hω₂_nn : 0 ≤ (σ.perturbedForm φ₂).1 x₀ ![v, J x₀ v] := by
      by_cases hv : v = 0
      · subst hv
        have h0 : (σ.perturbedForm φ₂).1 x₀ ![0, J x₀ 0] = 0 := by
          simpa using ((σ.perturbedForm φ₂).1 x₀).map_coord_zero (0 : Fin 2)
            (m := ![0, J x₀ 0]) rfl
        rw [h0]
      · rw [← SmoothBundleForm.eval₂_apply]
        exact ((SmoothTwoForm.tames_iff.mp hω₂.tames) x₀ v hv).le
    have hcomp := hcomp_le v
    simp only [SmoothForm.smul_toRoughForm, Submodule.coe_add, Submodule.coe_sub,
      SmoothTwoForm.perturbedForm_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hmax_dd hω₂_nn ⊢
    nlinarith [mul_nonneg hθ0 hω₂_nn, mul_nonneg (sub_nonneg.mpr hc₀_le_η) hσ_nn]
  -- Take Monge–Ampère determinants at `x₀` via `maRatio_le_of_pointwise_le`.
  have hma_le := maRatio_le_of_pointwise_le hσ (hωψ.smul_of_pos hc₀_pos) hω₁ hn x₀ hform_le
  rw [maRatio_smul hσ (σ.perturbedForm ψ) hn c₀ x₀, hψ_ma x₀] at hma_le
  change c₀ ^ n * (tauEps ε (w x₀ - s) * f₁ x₀ / A) ≤ f₁ x₀ at hma_le
  have hdiv : c₀ ^ n * tauEps ε (w x₀ - s) / A ≤ 1 := by
    have h1 : c₀ ^ n * (tauEps ε (w x₀ - s) * f₁ x₀ / A) =
        (c₀ ^ n * tauEps ε (w x₀ - s) / A) * f₁ x₀ := by ring
    rw [h1] at hma_le
    exact (mul_le_iff_le_one_left (hf₁_pos x₀)).mp hma_le
  -- Simplify `c₀^n / A = δ⁻¹ * u₀^(-α)` to conclude `tauEps ε (w x₀ - s) ≤ δ * u₀^α`.
  have hcn_eq : c₀ ^ n / A = δ⁻¹ * u₀ ^ (-α) := by
    rw [show c₀ = δ * α * u₀ ^ (α - 1) from hh_d1, mul_pow, mul_pow,
      ← Real.rpow_natCast (u₀ ^ (α - 1)) n, ← Real.rpow_mul hu₀_pos.le]
    have hexp1 : (α - 1) * (n : ℝ) = -α := by
      dsimp only [α]; field_simp [hn1_pos.ne']; ring
    rw [hexp1]
    have hδ_pow : δ ^ n * α ^ n / A = δ⁻¹ := by
      dsimp only [δ]
      rw [mul_pow, ← Real.rpow_natCast (α ^ (-α)) n, ← Real.rpow_mul hα_pos.le,
        ← Real.rpow_natCast (A ^ (1 / ((n : ℝ) + 1))) n, ← Real.rpow_mul hA_pos.le,
        ← Real.rpow_natCast α n, mul_inv, ← Real.rpow_neg hα_pos.le,
        ← Real.rpow_neg hA_pos.le]
      have hα_exp : α ^ (-α * (n : ℝ)) * α ^ (n : ℝ) = α ^ α := by
        rw [← Real.rpow_add hα_pos]
        congr 1; dsimp only [α]; field_simp [hn1_pos.ne']; ring
      have hA_exp : A ^ (1 / ((n : ℝ) + 1) * (n : ℝ)) / A = A ^ (-(1 / ((n : ℝ) + 1))) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one A, ← Real.rpow_add hA_pos]
        congr 1; field_simp [hn1_pos.ne']; ring
      calc α ^ (-α * (n : ℝ)) * A ^ (1 / ((n : ℝ) + 1) * (n : ℝ)) * α ^ (n : ℝ) / A
          = (α ^ (-α * (n : ℝ)) * α ^ (n : ℝ)) * (A ^ (1 / ((n : ℝ) + 1) * (n : ℝ)) / A) := by ring
        _ = α ^ α * A ^ (-(1 / ((n : ℝ) + 1))) := by rw [hα_exp, hA_exp]
        _ = α ^ (- -α) * A ^ (-(1 / ((n : ℝ) + 1))) := by rw [neg_neg]
    calc δ ^ n * α ^ n * u₀ ^ (-α) / A = (δ ^ n * α ^ n / A) * u₀ ^ (-α) := by ring
      _ = δ⁻¹ * u₀ ^ (-α) := by rw [hδ_pow]
  have htau_le : tauEps ε (w x₀ - s) ≤ δ * u₀ ^ α := by
    have h1 : (c₀ ^ n / A) * tauEps ε (w x₀ - s) ≤ 1 := by
      have heq : (c₀ ^ n / A) * tauEps ε (w x₀ - s) = c₀ ^ n * tauEps ε (w x₀ - s) / A := by ring
      rwa [heq]
    rw [hcn_eq, Real.rpow_neg hu₀_pos.le] at h1
    have hprod_pos : 0 < δ * u₀ ^ α := by positivity
    have h2 : tauEps ε (w x₀ - s) / (δ * u₀ ^ α) ≤ 1 := by
      have heq : tauEps ε (w x₀ - s) / (δ * u₀ ^ α) =
          δ⁻¹ * (u₀ ^ α)⁻¹ * tauEps ε (w x₀ - s) := by
        rw [div_eq_mul_inv, mul_inv]; ring
      rwa [heq]
    exact (div_le_one hprod_pos).mp h2
  have hΦ_x0_lt : Φ x₀ < 0 := by
    change (w x₀ - s) + (-δ * u₀ ^ α) < 0
    linarith [lt_tauEps hε (w x₀ - s), htau_le]
  intro x
  have hle_x : Φ x ≤ Φ x₀ := hΦ_max x
  change (w x - s) + (-δ * (-ψ x + Λ) ^ α) ≤ _ at hle_x
  linarith

end GPTComparison


end SmoothTwoForm.IsKahler

end TauCeti
