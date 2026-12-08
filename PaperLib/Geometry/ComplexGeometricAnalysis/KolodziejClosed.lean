/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejMeasure
public import PaperLib.Geometry.ComplexGeometricAnalysis.MongeAmpere

import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejBootstrap
import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejBridge
import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejChart
import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejHolder
import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejLaplacian
import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejSpace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow

/-!
# Closedness of Yau's Continuity Method for Complex Monge–Ampère

This module proves that the continuity set for Yau's complex Monge–Ampère equation on a compact
connected Kähler manifold `(M, σ)` is closed in `ℝ`:

* `TauCeti.SmoothTwoForm.IsKahler.isClosed_continuitySet`: the set of parameters `t ∈ [0, 1]`
  admitting a zero-mean smooth Kähler potential `φ ∈ σ.kahlerPotentials` and constant `c : ℝ`
  solving `maRatio (σ + i∂∂̄ φ) = exp (t F + c)` is closed.

## Proof outline

1. **Uniform a priori bounds**: for any `(t, φ, c)` along the continuity path, compactness bounds
   `|F| ≤ M_F`, volume normalization gives `|c| ≤ M_F` (`abs_const_le_of_maRatio_exp`), the ABP
   estimate gives uniform `C⁰` and oscillation bounds (`exists_c0_zeroMean_bound_of_maRatio_exp`),
   and the Laplacian estimate gives uniform two-sided metric bounds `0 < c₀ ≤ C₁`
   (`PaperLib.Geometry.ComplexGeometricAnalysis.exists_c2_metric_bounds_of_maRatio_exp`).
2. **Global `ManifoldC2Alpha` bound**: covering `M` by a finite holomorphic atlas adapted to the
   chart `C⁰`-only Evans–Krylov radii (`exists_chart_c2alpha_estimate_of_mongeAmpere_c0`,
   `exists_holomorphicAtlas_of_radii`), downgrading all chart Hölder exponents to their minimum
   `α ∈ (0, 1)` (`holderOnWith_mono_exponent`), and applying `C⁰`-to-`C^{2,α}` interpolation
   (`exists_manifoldC2Alpha_norm_le_of_c0_chart_holder`) yields a uniform bound
   `‖ManifoldC2Alpha.ofSmooth A hα φ‖ ≤ R_glob`.
3. **Compactness and smoothness bootstrap**: Arzelà–Ascoli
   (`ManifoldC2Alpha.exists_subseq_c2_tendsto`) extracts a `C²`-convergent subsequence
   `(ψ_k, d_k) → (v, c)`. Passing to the limit yields `∫ v = 0`, strict positivity
   `σ + i∂∂̄ v > 0`, and `(σ + i∂∂̄ v)^n = e^{t F + c} σ^n`. Higher regularity
   (`contMDiff_infty_of_mongeAmpere_c2alpha`) upgrades `v` to a smooth Kähler potential.
-/

@[expose] public section
noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal Topology TauCeti.ComplexManifold

namespace TauCeti

section ClosednessHelpers

/-- Pointwise convergence of `leviTwoForm E (φ k) x₀` from convergence of the second Fréchet
derivatives in the preferred holomorphic chart at `x₀`. -/
private lemma tendsto_leviTwoForm_apply
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {φ : ℕ → M → ℝ} {v : M → ℝ} (x₀ : M)
    (hD2 : Tendsto
      (fun k ↦ fderiv ℝ (fderiv ℝ (φ k ∘ (extChartAt 𝓘(ℂ, E) x₀).symm))
        (extChartAt 𝓘(ℂ, E) x₀ x₀))
      atTop
      (𝓝 (fderiv ℝ (fderiv ℝ (v ∘ (extChartAt 𝓘(ℂ, E) x₀).symm))
        (extChartAt 𝓘(ℂ, E) x₀ x₀))))
    (u : Fin 2 → TangentSpace 𝓘(ℝ, E) x₀) :
    Tendsto (fun k ↦ leviTwoForm E (φ k) x₀ u) atTop (𝓝 (leviTwoForm E v x₀ u)) := by
  let u0 : E := u 0
  let u1 : E := u 1
  let eval2 (a b : E) : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ b).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) a)
  have h1 := ((eval2 (Complex.I • u0) u1).continuous.tendsto _).comp hD2
  have h2 := ((eval2 (Complex.I • u1) u0).continuous.tendsto _).comp hD2
  exact tendsto_const_nhds.mul (h1.sub h2)

/-- Pointwise convergence of `m`-th wedge powers of real alternating 2-forms from pointwise
convergence of the 2-forms. -/
private lemma tendsto_wedgePow_apply
    {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    {η : ℕ → V [⋀^Fin 2]→L[ℝ] ℝ} {η₀ : V [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ u : Fin 2 → V, Tendsto (fun k ↦ η k u) atTop (𝓝 (η₀ u))) :
    ∀ (m : ℕ) (w : Fin (2 * m) → V),
      Tendsto (fun k ↦ (η k).wedgePow m w) atTop (𝓝 (η₀.wedgePow m w))
  | 0, w => by
      have h0 (α : V [⋀^Fin 2]→L[ℝ] ℝ) : α.wedgePow 0 w = 1 :=
        ContinuousAlternatingMap.wedgePow_zero_apply α w
      simp_rw [h0]
      exact tendsto_const_nhds
  | m + 1, w => by
      have h1 (α : V [⋀^Fin 2]→L[ℝ] ℝ) : α.wedgePow (m + 1) w =
          (((2 * m).factorial : ℝ) * ((2 : ℕ).factorial : ℝ))⁻¹ •
            ∑ p : Equiv.Perm (Fin (2 * m + 2)), Equiv.Perm.sign p •
              ((α.wedgePow m fun i ↦ w (p (Fin.castAdd 2 i))) *
                (α fun j ↦ w (p (Fin.natAdd (2 * m) j)))) := by
        rw [ContinuousAlternatingMap.wedgePow_succ]
        exact ContinuousAlternatingMap.pairedWedge_apply (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (α.wedgePow m) α w
      simp_rw [h1]
      refine tendsto_const_nhds.smul (tendsto_finsetSum Finset.univ fun p _ ↦ ?_)
      exact tendsto_const_nhds.smul ((tendsto_wedgePow_apply hη m _).mul (hη _))

/-- Zero integral passes to the uniform limit of continuous functions on a compact space with a
finite measure. -/
private lemma integral_eq_zero_of_tendstoUniformly
    {M : Type*} [TopologicalSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {μ : Measure M} [IsFiniteMeasure μ]
    {ψ : ℕ → M → ℝ} {v : M → ℝ}
    (hψ_cont : ∀ k, Continuous (ψ k))
    (hunif : TendstoUniformly ψ v atTop)
    (hmean : ∀ k, ∫ x, ψ k x ∂μ = 0) :
    ∫ x, v x ∂μ = 0 := by
  have hv_cont : Continuous v := hunif.continuous (Frequently.of_forall hψ_cont)
  have hv_int : Integrable v μ :=
    hv_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have habs_le : ∀ ε : ℝ, 0 < ε → |∫ x, v x ∂μ| ≤ ε * (μ Set.univ).toReal := by
    intro ε hε
    obtain ⟨k, hk⟩ := (Metric.tendstoUniformly_iff.mp hunif ε hε).exists
    have hψ_int : Integrable (ψ k) μ :=
      (hψ_cont k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hdiff : ∫ x, v x ∂μ = ∫ x, (v x - ψ k x) ∂μ := by
      rw [integral_sub hv_int hψ_int, hmean k, sub_zero]
    rw [hdiff]
    calc |∫ x, (v x - ψ k x) ∂μ|
        = ‖∫ x, (v x - ψ k x) ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x, ‖v x - ψ k x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : M, ε ∂μ := by
          refine integral_mono (hv_int.sub hψ_int).norm (integrable_const ε) fun x ↦ ?_
          have hlt := hk x
          rw [Real.dist_eq] at hlt
          rw [Real.norm_eq_abs]
          exact hlt.le
      _ = ε * (μ Set.univ).toReal := by
          rw [integral_const, Measure.real_def, smul_eq_mul, mul_comm]
  have hzero : |∫ x, v x ∂μ| ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hvol_nn : 0 ≤ (μ Set.univ).toReal := ENNReal.toReal_nonneg
    set ε : ℝ := |∫ x, v x ∂μ| / (2 * ((μ Set.univ).toReal + 1))
    have hε : 0 < ε := by positivity
    have hle := habs_le ε hε
    have hlt : ε * (μ Set.univ).toReal < |∫ x, v x ∂μ| := by
      dsimp only [ε]
      have hden : 0 < 2 * ((μ Set.univ).toReal + 1) := by positivity
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
      nlinarith
    linarith
  exact abs_nonpos_iff.mp hzero

/-- Uniform chart Lipschitz and lower-Levi bounds for the continuity-path family
`G = t • F + ContMDiffMap.const c` (`t ∈ [0, 1]`, `c : ℝ`) on `ball z₀ (4 * R)`. -/
private lemma exists_chart_lip_and_levi_bounds
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x₀ : M) {R : ℝ} (hR : 0 < R)
    (htgt : closedBall (extChartAt 𝓘(ℂ, E) x₀ x₀) (4 * R) ⊆ (extChartAt 𝓘(ℂ, E) x₀).target) :
    let z₀ := extChartAt 𝓘(ℂ, E) x₀ x₀
    ∃ B₁ B₂ : ℝ, 0 ≤ B₁ ∧ 0 ≤ B₂ ∧
      ∀ (t c : ℝ), 0 ≤ t → t ≤ 1 →
        let G : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := t • F + ContMDiffMap.const c
        (∀ z₁ ∈ ball z₀ (4 * R), ∀ z₂ ∈ ball z₀ (4 * R),
          G ((extChartAt 𝓘(ℂ, E) x₀).symm z₁) - G ((extChartAt 𝓘(ℂ, E) x₀).symm z₂) ≤
            B₁ * dist z₁ z₂) ∧
        (∀ z ∈ ball z₀ (4 * R), ∀ v : E, ‖v‖ = 1 →
          -(leviForm (G ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) z v v).re ≤ B₂) := by
  intro z₀
  have _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let F_ch : E → ℝ := F ∘ (extChartAt 𝓘(ℂ, E) x₀).symm
  have hF_cd : ContDiffOn ℝ ∞ F_ch (extChartAt 𝓘(ℂ, E) x₀).target :=
    contMDiffOn_iff_contDiffOn.mp (F.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))
  have hopen : IsOpen (extChartAt 𝓘(ℂ, E) x₀).target := isOpen_extChartAt_target x₀
  have hne : (closedBall z₀ (4 * R)).Nonempty := ⟨z₀, mem_closedBall_self (by positivity)⟩
  have hfd1_cont : ContinuousOn (fun z ↦ ‖fderiv ℝ F_ch z‖) (closedBall z₀ (4 * R)) :=
    ((hF_cd.fderiv_of_isOpen hopen (m := ∞) (by simp)).continuousOn.mono htgt).norm
  have hfd2_cont : ContinuousOn (fun z ↦ ‖fderiv ℝ (fderiv ℝ F_ch) z‖) (closedBall z₀ (4 * R)) :=
    (((hF_cd.fderiv_of_isOpen hopen (m := ∞) (by simp)).fderiv_of_isOpen hopen (m := ∞)
      (by simp)).continuousOn.mono htgt).norm
  obtain ⟨z₁, _, hz₁⟩ := (isCompact_closedBall z₀ (4 * R)).exists_isMaxOn hne hfd1_cont
  obtain ⟨z₂, _, hz₂⟩ := (isCompact_closedBall z₀ (4 * R)).exists_isMaxOn hne hfd2_cont
  set B₁ : ℝ := ‖fderiv ℝ F_ch z₁‖
  set B₂ : ℝ := ‖fderiv ℝ (fderiv ℝ F_ch) z₂‖
  have hB₁_nn : 0 ≤ B₁ := norm_nonneg (fderiv ℝ F_ch z₁)
  have hB₂_nn : 0 ≤ B₂ := norm_nonneg (fderiv ℝ (fderiv ℝ F_ch) z₂)
  refine ⟨B₁, B₂, hB₁_nn, hB₂_nn, fun t c ht0 ht1 ↦ ?_⟩
  intro G
  have hF_lip (a b : E) (ha : a ∈ ball z₀ (4 * R)) (hb : b ∈ ball z₀ (4 * R)) :
      |F_ch a - F_ch b| ≤ B₁ * dist a b := by
    have hmv := (convex_ball z₀ (4 * R)).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦
        (hF_cd.contDiffAt (hopen.mem_nhds (htgt (ball_subset_closedBall hz)))).differentiableAt
          (by simp))
      (fun z hz ↦ hz₁ (ball_subset_closedBall hz)) hb ha
    simpa only [Real.norm_eq_abs, dist_eq_norm] using hmv
  constructor
  · intro a ha b hb
    have hdiff : G ((extChartAt 𝓘(ℂ, E) x₀).symm a) - G ((extChartAt 𝓘(ℂ, E) x₀).symm b) =
        t * (F_ch a - F_ch b) := by
      change (t * F_ch a + c) - (t * F_ch b + c) = t * (F_ch a - F_ch b)
      ring
    rw [hdiff]
    have h1 := (abs_le.mp (hF_lip a b ha hb)).2
    have h2 : 0 ≤ B₁ * dist a b := mul_nonneg hB₁_nn dist_nonneg
    nlinarith
  · intro z hz v hv
    let G_ch : E → ℝ := G ∘ (extChartAt 𝓘(ℂ, E) x₀).symm
    have hG_eq : G_ch = fun w ↦ t * F_ch w + c := funext fun _ ↦ rfl
    have hfd1_ev : fderiv ℝ G_ch =ᶠ[𝓝 z] fun w ↦ t • fderiv ℝ F_ch w := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      have hd : DifferentiableAt ℝ F_ch w :=
        (hF_cd.contDiffAt (hopen.mem_nhds (htgt (ball_subset_closedBall hw)))).differentiableAt
          (by simp)
      rw [hG_eq]
      exact ((hd.hasFDerivAt.const_mul t).add_const c).fderiv
    have hfd2_eq : fderiv ℝ (fderiv ℝ G_ch) z = t • fderiv ℝ (fderiv ℝ F_ch) z := by
      rw [hfd1_ev.fderiv_eq]
      have hd2 : DifferentiableAt ℝ (fderiv ℝ F_ch) z :=
        ((hF_cd.fderiv_of_isOpen hopen (m := ∞) (by simp)).contDiffAt
          (hopen.mem_nhds (htgt (ball_subset_closedBall hz)))).differentiableAt (by simp)
      exact (hd2.hasFDerivAt.const_smul t).fderiv
    have hlevi : (leviForm G_ch z v v).re = t * (leviForm F_ch z v v).re := by
      simp only [re_leviForm_apply, hfd2_eq, smul_apply, smul_eq_mul]; ring
    have hIv : ‖Complex.I • v‖ = 1 := by rw [norm_smul, Complex.norm_I, one_mul, hv]
    have hbd1 : |fderiv ℝ (fderiv ℝ F_ch) z v v| ≤ B₂ := by
      have h1 := (fderiv ℝ (fderiv ℝ F_ch) z).le_opNorm₂ v v
      rw [Real.norm_eq_abs, hv, mul_one, mul_one] at h1
      exact h1.trans (hz₂ (ball_subset_closedBall hz))
    have hbd2 : |fderiv ℝ (fderiv ℝ F_ch) z (Complex.I • v) (Complex.I • v)| ≤ B₂ := by
      have h1 := (fderiv ℝ (fderiv ℝ F_ch) z).le_opNorm₂ (Complex.I • v) (Complex.I • v)
      rw [Real.norm_eq_abs, hIv, mul_one, mul_one] at h1
      exact h1.trans (hz₂ (ball_subset_closedBall hz))
    have hre_bd : -(leviForm F_ch z v v).re ≤ B₂ := by
      rw [re_leviForm_apply]
      linarith [(abs_le.mp hbd1).1, (abs_le.mp hbd2).1]
    have hre_ge : (leviForm F_ch z v v).re ≤ B₂ := by
      rw [re_leviForm_apply]
      linarith [(abs_le.mp hbd1).2, (abs_le.mp hbd2).2]
    change -(leviForm G_ch z v v).re ≤ B₂
    rw [hlevi]
    nlinarith

end ClosednessHelpers

namespace SmoothTwoForm.IsKahler

/-- **Closedness of Yau's continuity set**: on a compact connected Kähler manifold `(M, σ)` of
complex dimension `n > 0`, for any smooth function `F`, the set of parameters `t ∈ [0, 1]`
admitting a zero-mean smooth Kähler potential `φ ∈ σ.kahlerPotentials` and constant `c : ℝ`
solving `maRatio (σ + i∂∂̄ φ) = exp (t F + c)` is closed in `ℝ`. -/
theorem isClosed_continuitySet
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    (F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    IsClosed {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (c : ℝ),
        φ ∈ σ.kahlerPotentials ∧
        ∫ x, φ x ∂hσ.kahlerVolMeasure = 0 ∧
        ∀ x, hσ.maRatio (σ.perturbedForm φ) hn x = Real.exp (t * F x + c)} := by
  let S : Set ℝ := {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧
    ∃ (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (c : ℝ),
      φ ∈ σ.kahlerPotentials ∧
      ∫ x, φ x ∂hσ.kahlerVolMeasure = 0 ∧
      ∀ x, hσ.maRatio (σ.perturbedForm φ) hn x = Real.exp (t * F x + c)}
  -- Step 1: Uniform `C⁰`, constant `c`, and `C²` metric equivalence bounds along `S`.
  obtain ⟨x_F, _, hx_F⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    F.contMDiff.continuous.abs.continuousOn
  set M_F : ℝ := |F x_F|
  have hMF_nn : 0 ≤ M_F := abs_nonneg (F x_F)
  have hF_bd : ∀ x : M, |F x| ≤ M_F := fun x ↦ hx_F (Set.mem_univ x)
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := hσ.exists_c0_zeroMean_bound_of_maRatio_exp hn hn0 hMF_nn
  obtain ⟨c₀, C_met, hc₀_pos, hC_met_pos, hmet_glob⟩ :=
    PaperLib.Geometry.ComplexGeometricAnalysis.exists_c2_metric_bounds_of_maRatio_exp hσ hn F C₀ M_F
  set C₁ : ℝ := max c₀ C_met
  have hc₀_le_C₁ : c₀ ≤ C₁ := le_max_left c₀ C_met
  have hσ_nonneg (x : M) (w : TangentSpace 𝓘(ℝ, E) x) :
      0 ≤ σ.1 x ![w, SmoothAlmostComplexStructure.ofComplexManifold E M x w] := by
    by_cases hw : w = 0
    · subst hw
      have h0 := (σ.1 x).map_coord_zero (0 : Fin 2)
        (m := ![0, SmoothAlmostComplexStructure.ofComplexManifold E M x 0]) rfl
      rw [h0]
    · have hpos := (SmoothTwoForm.tames_iff.mp hσ.tames) x w hw
      rw [SmoothBundleForm.eval₂_apply] at hpos
      exact hpos.le
  -- Step 2: Finite holomorphic atlas and uniform `ManifoldC2Alpha` bound.
  have hEK_all (x₀ : M) :=
    hσ.exists_chart_c2alpha_estimate_of_mongeAmpere_c0 x₀ (hn ▸ hn0) hc₀_pos hc₀_le_C₁
  choose R_pt hR_pt_pos hR_pt_tgt α_pt hα_pt_pos hα_pt_lt1 hEK_pt using hEK_all
  obtain ⟨A, hAr⟩ := exists_holomorphicAtlas_of_radii E (fun x ↦ R_pt x / 2)
    (fun x ↦ half_pos (hR_pt_pos x))
  have hne_charts : (Finset.univ : Finset (Fin A.nCharts)).Nonempty := by
    obtain ⟨x_any⟩ := (inferInstance : Nonempty M)
    obtain ⟨i₀, _, _⟩ := A.cover x_any
    exact ⟨i₀, Finset.mem_univ i₀⟩
  let α : ℝ≥0 := Finset.univ.inf' hne_charts fun i ↦ α_pt (A.center i)
  have hα_pos : 0 < α := by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' hne_charts fun i ↦ α_pt (A.center i)
    rw [show α = α_pt (A.center i) from hi]
    exact hα_pt_pos (A.center i)
  have hα_le (i : Fin A.nCharts) : α ≤ α_pt (A.center i) := Finset.inf'_le _ (Finset.mem_univ i)
  have hα_lt1 : α < 1 := by
    obtain ⟨i₀, hi₀⟩ := hne_charts
    exact (hα_le i₀).trans_lt (hα_pt_lt1 (A.center i₀))
  have hF_chart (i : Fin A.nCharts) :=
    exists_chart_lip_and_levi_bounds F (A.center i) (hR_pt_pos (A.center i))
      (hR_pt_tgt (A.center i))
  choose B₁_ch B₂_ch hB₁_nn hB₂_nn hF_ch_bd using hF_chart
  have hEK_chart (i : Fin A.nCharts) :=
    hEK_pt (A.center i) hC₀_nn (hB₁_nn i) (hB₂_nn i)
  choose C_ch hC_ch using hEK_chart
  let C_down (i : Fin A.nCharts) : ℝ≥0 :=
    C_ch i * (2 * R_pt (A.center i)).toNNReal ^ ((α_pt (A.center i) : ℝ) - α)
  set H₂ : ℝ := ∑ i : Fin A.nCharts, (C_down i : ℝ)
  have hH₂_nn : 0 ≤ H₂ := Finset.sum_nonneg fun i _ ↦ (C_down i).coe_nonneg
  have hC_down_le (i : Fin A.nCharts) : C_down i ≤ H₂.toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal H₂ hH₂_nn]
    exact Finset.single_le_sum (fun j _ ↦ (C_down j).coe_nonneg) (Finset.mem_univ i)
  obtain ⟨C_glob, hC_glob_nn, hC_glob⟩ :=
    exists_manifoldC2Alpha_norm_le_of_c0_chart_holder A hα_lt1.le
  set R_glob : ℝ := C_glob * (C₀ + H₂)
  have hapriori : ∀ (t : ℝ) (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (c : ℝ),
      t ∈ Set.Icc (0 : ℝ) 1 → φ ∈ σ.kahlerPotentials →
      ∫ x, φ x ∂hσ.kahlerVolMeasure = 0 →
      (∀ x, hσ.maRatio (σ.perturbedForm φ) hn x = Real.exp (t * F x + c)) →
      |c| ≤ M_F ∧
      (∀ x : M, ∀ w : TangentSpace 𝓘(ℝ, E) x,
        c₀ * σ.1 x ![w, SmoothAlmostComplexStructure.ofComplexManifold E M x w] ≤
          (σ.perturbedForm φ).1 x ![w, SmoothAlmostComplexStructure.ofComplexManifold E M x w] ∧
        (σ.perturbedForm φ).1 x ![w, SmoothAlmostComplexStructure.ofComplexManifold E M x w] ≤
          C₁ * σ.1 x ![w, SmoothAlmostComplexStructure.ofComplexManifold E M x w]) ∧
      ‖ManifoldC2Alpha.ofSmooth A hα_lt1.le φ‖ ≤ R_glob := by
    intro t φ c ht hφ hmean hma
    have hc : |c| ≤ M_F := hσ.abs_const_le_of_maRatio_exp hn hn0 ht.1 ht.2 hMF_nn hF_bd hφ hma
    obtain ⟨hφ_c0, hφ_osc⟩ := hC₀ t c F φ ht.1 ht.2 hc hF_bd hφ hmean hma
    have hmet_raw := hmet_glob t c φ ht.1 ht.2
      (by rw [← SmoothTwoForm.perturbedForm_def]; exact hσ.isKahler_perturbedForm_of_mem hφ)
      (by intro x; rw [← SmoothTwoForm.perturbedForm_def]; exact hma x)
      hφ_osc hc
    have hmet_C₁ (x : M) (w : TangentSpace 𝓘(ℝ, E) x) :
        c₀ * σ.1 x ![w, SmoothAlmostComplexStructure.ofComplexManifold E M x w] ≤
          (σ.perturbedForm φ).1 x ![w, SmoothAlmostComplexStructure.ofComplexManifold E M x w] ∧
        (σ.perturbedForm φ).1 x ![w, SmoothAlmostComplexStructure.ofComplexManifold E M x w] ≤
          C₁ * σ.1 x ![w, SmoothAlmostComplexStructure.ofComplexManifold E M x w] := by
      have hx := hmet_raw x w
      rw [← SmoothTwoForm.perturbedForm_def] at hx
      exact ⟨hx.1, hx.2.trans (mul_le_mul_of_nonneg_right (le_max_right c₀ C_met) (hσ_nonneg x w))⟩
    refine ⟨hc, hmet_C₁, ?_⟩
    refine hC_glob φ C₀ H₂ hC₀_nn hH₂_nn hφ_c0 fun i ↦ ?_
    let G : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := t • F + ContMDiffMap.const c
    have hMA_wp : (σ.perturbedForm φ).wedgePow (Module.finrank ℂ E) =
        SmoothForm.funSMulₗ (expContMDiffMap G) (σ.wedgePow (Module.finrank ℂ E)) := by
      rw [hn, hσ.wedgePow_eq_funSMul_iff_maRatio_eq (σ.perturbedForm φ) hn G]
      intro x
      exact hma x
    have hchart_met : ∀ z ∈ ball (extChartAt 𝓘(ℂ, E) (A.center i) (A.center i))
        (4 * R_pt (A.center i)), ∀ w : E,
        c₀ * RoughForm.inChartAt σ.1 (A.center i) z ![w, Complex.I • w] ≤
          RoughForm.inChartAt (σ.perturbedForm φ).1 (A.center i) z ![w, Complex.I • w] ∧
        RoughForm.inChartAt (σ.perturbedForm φ).1 (A.center i) z ![w, Complex.I • w] ≤
          C₁ * RoughForm.inChartAt σ.1 (A.center i) z ![w, Complex.I • w] := fun z hz w ↦
      inChartAt_metric_bounds_of_global hmet_C₁ (A.center i)
        (hR_pt_tgt (A.center i) (ball_subset_closedBall hz)) w
    have hG_bd := hF_ch_bd i t c ht.1 ht.2
    have hhol_i := hC_ch i φ G hMA_wp hchart_met (fun z _ ↦ hφ_c0 _) hG_bd.1 hG_bd.2
    have hhol_down := holderOnWith_mono_exponent (hR_pt_pos (A.center i)) (hα_le i) hhol_i
    have hball_sub : A.ball₂ i ⊆
        closedBall (extChartAt 𝓘(ℂ, E) (A.center i) (A.center i)) (R_pt (A.center i)) :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [hAr i]))
    exact (hhol_down.mono hball_sub).mono_const (hC_down_le i)
  -- Step 3: Sequential closure via Arzelà–Ascoli and smoothness bootstrap.
  refine isSeqClosed_iff_isClosed.mp fun t_seq t ht_mem ht_lim ↦ ?_
  have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto ht_lim (Eventually.of_forall fun k ↦ (ht_mem k).1)
  choose φ_seq c_seq hφ_pot hφ_mean hφ_ma using fun k ↦ (ht_mem k).2
  have hc_mem (k : ℕ) : c_seq k ∈ Set.Icc (-M_F) M_F :=
    abs_le.mp (hapriori (t_seq k) (φ_seq k) (c_seq k) (ht_mem k).1 (hφ_pot k)
      (hφ_mean k) (hφ_ma k)).1
  obtain ⟨c, -, ρ₁, hρ₁_mono, hc_lim⟩ := isCompact_Icc.tendsto_subseq hc_mem
  have hu_bd (k : ℕ) : ‖ManifoldC2Alpha.ofSmooth A hα_lt1.le (φ_seq (ρ₁ k))‖ ≤ R_glob :=
    (hapriori (t_seq (ρ₁ k)) (φ_seq (ρ₁ k)) (c_seq (ρ₁ k)) (ht_mem (ρ₁ k)).1 (hφ_pot (ρ₁ k))
      (hφ_mean (ρ₁ k)) (hφ_ma (ρ₁ k))).2.2
  obtain ⟨ρ₂, v, hρ₂_mono, -, hv_lim⟩ :=
    ManifoldC2Alpha.exists_subseq_c2_tendsto A hα_pos hu_bd
  let idx : ℕ → ℕ := ρ₁ ∘ ρ₂
  have hidx_mono : StrictMono idx := hρ₁_mono.comp hρ₂_mono
  have ht_sub : Tendsto (t_seq ∘ idx) atTop (𝓝 t) := ht_lim.comp hidx_mono.tendsto_atTop
  have hc_sub : Tendsto (c_seq ∘ idx) atTop (𝓝 c) := hc_lim.comp hρ₂_mono.tendsto_atTop
  obtain ⟨hunif_u, hD2_u⟩ := ManifoldC2Alpha.tendsto_eval_and_secondFDeriv_extChartAt A hv_lim
  have hcoe_eq (k : ℕ) :
      ((ManifoldC2Alpha.ofSmooth A hα_lt1.le (φ_seq (ρ₁ (ρ₂ k))) : ManifoldC2Alpha A α) : M → ℝ) =
        (φ_seq (idx k) : M → ℝ) :=
    funext fun x ↦ ManifoldC2Alpha.ofSmooth_apply A hα_lt1.le (φ_seq (ρ₁ (ρ₂ k))) x
  have hunif : TendstoUniformly (fun k x ↦ φ_seq (idx k) x) (v : M → ℝ) atTop := by
    simpa only [hcoe_eq] using hunif_u
  have hD2_lim (x₀ : M) : Tendsto
      (fun k ↦ fderiv ℝ (fderiv ℝ ((φ_seq (idx k) : M → ℝ) ∘ (extChartAt 𝓘(ℂ, E) x₀).symm))
        (extChartAt 𝓘(ℂ, E) x₀ x₀))
      atTop
      (𝓝 (fderiv ℝ (fderiv ℝ ((v : M → ℝ) ∘ (extChartAt 𝓘(ℂ, E) x₀).symm))
        (extChartAt 𝓘(ℂ, E) x₀ x₀))) := by
    simpa only [hcoe_eq] using hD2_u x₀
  have hv_mean : ∫ x, (v : M → ℝ) x ∂hσ.kahlerVolMeasure = 0 :=
    integral_eq_zero_of_tendstoUniformly (fun k ↦ (φ_seq (idx k)).contMDiff.continuous)
      hunif (fun k ↦ hφ_mean (idx k))
  have hform_lim (x₀ : M) (u : Fin 2 → TangentSpace 𝓘(ℝ, E) x₀) :
      Tendsto (fun k ↦ (σ.1 x₀ + leviTwoForm E (φ_seq (idx k)) x₀) u) atTop
        (𝓝 ((σ.1 x₀ + leviTwoForm E (v : M → ℝ) x₀) u)) :=
    tendsto_const_nhds.add (tendsto_leviTwoForm_apply x₀ (hD2_lim x₀) u)
  have hform_eq (k : ℕ) (x₀ : M) :
      σ.1 x₀ + leviTwoForm E (φ_seq (idx k)) x₀ = (σ.perturbedForm (φ_seq (idx k))).1 x₀ := by
    rw [leviTwoForm_eq_realIDelDelBar, SmoothTwoForm.perturbedForm_def]; rfl
  have hv_pos (x₀ : M) (w : TangentSpace 𝓘(ℝ, E) x₀) (hw : w ≠ 0) :
      0 < (σ.1 x₀ + leviTwoForm E (v : M → ℝ) x₀)
        ![w, SmoothAlmostComplexStructure.ofComplexManifold E M x₀ w] := by
    have hge : c₀ * σ.1 x₀ ![w, SmoothAlmostComplexStructure.ofComplexManifold E M x₀ w] ≤
        (σ.1 x₀ + leviTwoForm E (v : M → ℝ) x₀)
          ![w, SmoothAlmostComplexStructure.ofComplexManifold E M x₀ w] := by
      refine ge_of_tendsto (hform_lim x₀ _) (Eventually.of_forall fun k ↦ ?_)
      rw [hform_eq k x₀]
      exact (hapriori (t_seq (idx k)) (φ_seq (idx k)) (c_seq (idx k)) (ht_mem (idx k)).1
        (hφ_pot (idx k)) (hφ_mean (idx k)) (hφ_ma (idx k))).2.1 x₀ w |>.1
    have hσ_pos := (SmoothTwoForm.tames_iff.mp hσ.tames) x₀ w hw
    rw [SmoothBundleForm.eval₂_apply] at hσ_pos
    exact lt_of_lt_of_le (mul_pos hc₀_pos hσ_pos) hge
  let G_lim : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := t • F + ContMDiffMap.const c
  have hG_lim_apply (x : M) : G_lim x = t * F x + c := rfl
  have hv_MA_n (x₀ : M) : (σ.1 x₀ + leviTwoForm E (v : M → ℝ) x₀).wedgePow n =
      Real.exp (t * F x₀ + c) • (σ.1 x₀).wedgePow n := by
    ext w
    have hlhs := tendsto_wedgePow_apply (hform_lim x₀) n w
    have hrhs_val (k : ℕ) :
        ((σ.1 x₀ + leviTwoForm E (φ_seq (idx k)) x₀).wedgePow n) w =
          Real.exp (t_seq (idx k) * F x₀ + c_seq (idx k)) * ((σ.1 x₀).wedgePow n) w := by
      rw [hform_eq k x₀]
      have hwp := (hσ.wedgePow_apply_eq_iff_maRatio_eq (σ.perturbedForm (φ_seq (idx k))) hn
        (fun y ↦ t_seq (idx k) * F y + c_seq (idx k))).mpr (hφ_ma (idx k)) x₀
      exact congrArg (fun A : TangentSpace 𝓘(ℝ, E) x₀ [⋀^Fin (2 * n)]→L[ℝ] ℝ ↦ A w) hwp
    have hrhs : Tendsto (fun k ↦ ((σ.1 x₀ + leviTwoForm E (φ_seq (idx k)) x₀).wedgePow n) w) atTop
        (𝓝 (Real.exp (t * F x₀ + c) * ((σ.1 x₀).wedgePow n) w)) := by
      simp_rw [hrhs_val]
      exact (Real.continuous_exp.continuousAt.tendsto.comp
        ((ht_sub.mul_const (F x₀)).add hc_sub)).mul_const _
    exact tendsto_nhds_unique hlhs hrhs
  have hv_MA (x₀ : M) : (σ.1 x₀ + leviTwoForm E (v : M → ℝ) x₀).wedgePow (Module.finrank ℂ E) =
      Real.exp (G_lim x₀) • (σ.1 x₀).wedgePow (Module.finrank ℂ E) := by
    rw [hn, hG_lim_apply]; exact hv_MA_n x₀
  have hv_sm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (v : M → ℝ) :=
    hσ.contMDiff_infty_of_mongeAmpere_c2alpha hα_pos hα_lt1 G_lim
      (fun x₀ ↦ ManifoldC2Alpha.isCkAlphaLoc_extChartAt A hα_lt1.le v x₀) hv_pos hv_MA
  let φ_lim : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨(v : M → ℝ), hv_sm⟩
  have hpert_lim (x₀ : M) :
      (σ.perturbedForm φ_lim).1 x₀ = σ.1 x₀ + leviTwoForm E (v : M → ℝ) x₀ := by
    rw [SmoothTwoForm.perturbedForm_def]
    change σ.1 x₀ + (realIDelDelBar E φ_lim).1 x₀ = _
    rw [← leviTwoForm_eq_realIDelDelBar φ_lim x₀]; rfl
  have hφ_lim_pot : φ_lim ∈ σ.kahlerPotentials := by
    rw [SmoothTwoForm.mem_kahlerPotentials_iff, SmoothTwoForm.tames_iff]
    intro x₀ w hw
    rw [SmoothBundleForm.eval₂_apply, hpert_lim x₀]
    exact hv_pos x₀ w hw
  have hφ_lim_ma : ∀ x, hσ.maRatio (σ.perturbedForm φ_lim) hn x = Real.exp (t * F x + c) := by
    rw [← hσ.wedgePow_apply_eq_iff_maRatio_eq (σ.perturbedForm φ_lim) hn (fun x ↦ t * F x + c)]
    intro x₀; rw [hpert_lim x₀]; exact hv_MA_n x₀
  exact ⟨ht_Icc, φ_lim, c, hφ_lim_pot, hv_mean, hφ_lim_ma⟩

end SmoothTwoForm.IsKahler

end TauCeti
end
