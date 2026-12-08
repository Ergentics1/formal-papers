/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejABP
public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejMeasure
public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejSchauder
public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejSpace
public import PaperLib.Geometry.ComplexGeometricAnalysis.MongeAmpere
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# Bridge Lemmas for the Continuity Method on Compact Kähler Manifolds

Self-contained bridge module connecting global Banach spaces (`ManifoldC2Alpha`), local
`IsCkAlphaLoc` regularity, $C^2$ chart convergence, Hölder exponent monotonicity, and
continuity-method a priori helpers for the complex Monge–Ampère equation:

1. `TauCeti.ManifoldC2Alpha.isCkAlphaLoc_extChartAt`: every global `u : ManifoldC2Alpha A α`
   is locally `C^{2,α}` (`IsCkAlphaLoc 2 α`) in every preferred holomorphic chart `extChartAt`.
2. `TauCeti.ManifoldC2Alpha.tendsto_eval_and_secondFDeriv_extChartAt`: componentwise $C^2$
   convergence in `ManifoldC2Alpha` implies global uniform convergence and pointwise convergence
   of second Fréchet derivatives in every preferred chart `extChartAt`.
3. `TauCeti.holderOnWith_mono_exponent`: decreasing the Hölder exponent on a closed ball.
4. `TauCeti.SmoothTwoForm.IsKahler`: continuity-method helpers (`abs_const_le_of_maRatio_exp`,
   `const_eq_zero_of_maRatio_exp_one`, `exists_c0_zeroMean_bound_of_maRatio_exp`,
   `inChartAt_metric_bounds_of_global`, `wedgePow_eq_funSMul_iff_maRatio_eq`,
   `wedgePow_apply_eq_iff_maRatio_eq`).
-/

@[expose] public section
noncomputable section

open Bundle Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold NNReal Topology BoundedContinuousFunction
open scoped TauCeti.ComplexManifold

namespace TauCeti

/-! ### Part 1: `ManifoldC2Alpha` chart regularity and $C^2$ convergence -/

section ManifoldC2AlphaBridge

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- Global partition-of-unity sum identity for any `u : ManifoldC2Alpha A α`. -/
private lemma manifoldC2Alpha_eq_sum_charts {A : HolomorphicAtlas E M} {α : ℝ≥0}
    (u : ManifoldC2Alpha A α) (x : M) :
    (u : M → ℝ) x = ∑ i : Fin A.nCharts,
      (by classical exact if x ∈ (A.chart i).source then u.1 i (A.chart i x) else 0) := by
  have hterm (i : Fin A.nCharts) :
      (by classical exact if x ∈ (A.chart i).source then u.1 i (A.chart i x) else 0) =
        A.ρ i x * u x := by
    classical split_ifs with hxi
    · have hxt := (A.chart i).map_source hxi
      have hce : chartEval A i u (A.chart i x) = u x := by
        classical
        change (if A.chart i x ∈ (A.chart i).target then
          u ((A.chart i).symm (A.chart i x)) else 0) = u x
        simp only [hxt, ↓reduceIte, (A.chart i).left_inv hxi]
      rw [ManifoldC2Alpha.val_eq u i (A.chart i x), A.ρChart_apply]
      simp only [hxt, ↓reduceIte, (A.chart i).left_inv hxi, hce]
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hxi (A.ρ_supp i h).1, zero_mul]
  simp_rw [hterm, ← Finset.sum_mul, A.ρ_sum x, one_mul]

/-- Every global `C2HolderSpace α E ℝ` function is `IsCkAlphaLoc 2 α` on any open set `U`. -/
private lemma isCkAlphaLoc_two_of_c2HolderSpace {α : ℝ≥0} (g : C2HolderSpace α E ℝ)
    {U : Set E} (hU : IsOpen U) : IsCkAlphaLoc 2 α (g : E → ℝ) U := by
  refine ⟨g.contDiff_two.contDiffOn, fun x hx ↦ ?_⟩
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x hx
  refine ⟨r / 2, half_pos hr, (closedBall_subset_ball (half_lt_self hr)).trans hsub,
    ‖g.secondFDeriv‖₊, HolderOnWith.of_dist_le fun y _ z _ ↦ ?_⟩
  rw [← (continuousMultilinearCurryFin2 ℝ E ℝ).isometry.dist_eq,
    continuousMultilinearCurryFin2_iteratedFDeriv_two,
    continuousMultilinearCurryFin2_iteratedFDeriv_two, g.fderiv_eq_fderiv,
    g.fderiv_fderiv_eq y, g.fderiv_fderiv_eq z]
  exact g.secondFDeriv.holderWith_nnnorm.dist_le y z

/-- Every `u : ManifoldC2Alpha A α` (`α ≤ 1`) is locally `C^{2,α}` (`IsCkAlphaLoc 2 α`) in every
preferred holomorphic chart `extChartAt 𝓘(ℂ, E) x₀`. -/
theorem ManifoldC2Alpha.isCkAlphaLoc_extChartAt
    [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
    (A : HolomorphicAtlas E M) {α : ℝ≥0} (hα : α ≤ 1)
    (u : ManifoldC2Alpha A α) (x₀ : M) :
    IsCkAlphaLoc 2 α ((u : M → ℝ) ∘ (extChartAt 𝓘(ℂ, E) x₀).symm)
      (extChartAt 𝓘(ℂ, E) x₀).target := by
  have _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  set e₀ := extChartAt 𝓘(ℂ, E) x₀
  have hopen_tgt : IsOpen e₀.target := isOpen_extChartAt_target x₀
  refine isCkAlphaLoc_of_locally fun z₀ hz₀ ↦ ?_
  set y₀ : M := e₀.symm z₀
  have hterm_loc (i : Fin A.nCharts) :
      ∃ r > 0, closedBall z₀ r ⊆ e₀.target ∧
        ∃ f : E → ℝ, IsCkAlphaLoc 2 α f (ball z₀ r) ∧
          ∀ z ∈ ball z₀ r, f z =
            (by
              classical
              exact if e₀.symm z ∈ (A.chart i).source then
                u.1 i (A.chart i (e₀.symm z)) else 0) := by
    by_cases hy₀ : y₀ ∈ (A.chart i).source
    · set W : Set E := e₀.target ∩ e₀.symm ⁻¹' (A.chart i).source
      have hW_open : IsOpen W :=
        (continuousOn_extChartAt_symm (I := 𝓘(ℂ, E)) x₀).isOpen_inter_preimage hopen_tgt
          (A.chart i).open_source
      have hz₀W : z₀ ∈ W := ⟨hz₀, hy₀⟩
      obtain ⟨δ, hδ, hδW⟩ := Metric.isOpen_iff.mp hW_open z₀ hz₀W
      set r : ℝ := δ / 4
      have hr : 0 < r := by positivity
      have h2rW : ball z₀ (2 * r) ⊆ W := ball_subset_ball (by dsimp [r]; linarith) |>.trans hδW
      obtain ⟨φ, hφ_sm, hφ_supp, hφ_sub, hφ_one, _, _⟩ := exists_smooth_cutoff_on_open
        (K := closedBall z₀ r) (W := ball z₀ (2 * r)) (isCompact_closedBall _ _) isOpen_ball
        (closedBall_subset_ball (by linarith))
      let τ : E → E := fun z ↦ A.chart i (e₀.symm z)
      have hτ_sm : ContDiffOn ℝ ∞ τ W :=
        ((contMDiffOn_chart (I := 𝓘(ℝ, E)) (x := A.center i)).comp
          ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) x₀).mono inter_subset_left)
          fun _ hz ↦ hz.2).contDiffOn
      let g : C2HolderSpace α E ℝ :=
        compCutoffC2HolderCLM hα hW_open hτ_sm hφ_sm hφ_supp (hφ_sub.trans h2rW) (u.1 i)
      refine ⟨r, hr, (closedBall_subset_ball (by dsimp [r]; linarith)).trans
        (hδW.trans inter_subset_left), g, isCkAlphaLoc_two_of_c2HolderSpace g isOpen_ball,
        fun z hz ↦ ?_⟩
      have hzW : z ∈ W := h2rW (ball_subset_ball (by linarith) hz)
      rw [compCutoffC2HolderCLM_apply, hφ_one z (ball_subset_closedBall hz), one_mul]
      have hsrc : e₀.symm z ∈ (A.chart i).source := hzW.2
      simp only [hsrc, ↓reduceIte]; rfl
    · have hnot : y₀ ∉ tsupport (A.ρ i : M → ℝ) := fun h ↦ hy₀ (A.ρ_supp i h).1
      have hnhds : e₀.target ∩ e₀.symm ⁻¹' (tsupport (A.ρ i : M → ℝ))ᶜ ∈ 𝓝 z₀ :=
        ((continuousOn_extChartAt_symm (I := 𝓘(ℂ, E)) x₀).isOpen_inter_preimage hopen_tgt
          (isClosed_tsupport _).isOpen_compl).mem_nhds ⟨hz₀, hnot⟩
      obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hnhds
      refine ⟨δ / 2, half_pos hδ,
        (closedBall_subset_ball (half_lt_self hδ)).trans (hδsub.trans inter_subset_left),
        fun _ ↦ (0 : ℝ), isCkAlphaLoc_const hα isOpen_ball 0, fun z hz ↦ ?_⟩
      have hzn : e₀.symm z ∉ tsupport (A.ρ i : M → ℝ) :=
        (hδsub (ball_subset_ball (half_le_self hδ.le) hz)).2
      classical split_ifs with hsrc
      · have hzt := (A.chart i).map_source hsrc
        rw [ManifoldC2Alpha.val_eq u i (A.chart i (e₀.symm z)), A.ρChart_apply]
        simp only [hzt, ↓reduceIte, (A.chart i).left_inv hsrc,
          image_eq_zero_of_notMem_tsupport hzn, zero_mul]
      · rfl
  choose ri hri hri_sub fi hfi hfi_eq using hterm_loc
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp hopen_tgt z₀ hz₀
  let r : ℝ := Finset.univ.fold min (r₀ / 2) ri
  have hfold_props : ∀ s : Finset (Fin A.nCharts),
      0 < s.fold min (r₀ / 2) ri ∧ s.fold min (r₀ / 2) ri ≤ r₀ / 2 ∧
        ∀ i ∈ s, s.fold min (r₀ / 2) ri ≤ ri i := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty => exact ⟨half_pos hr₀, le_rfl, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
    | insert a s ha ih =>
      rw [Finset.fold_insert ha]
      refine ⟨lt_min (hri a) ih.1, (min_le_right _ _).trans ih.2.1, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih.2.2 i his)
  have hr_pos : 0 < r := (hfold_props Finset.univ).1
  have hr_le_r0 : r ≤ r₀ / 2 := (hfold_props Finset.univ).2.1
  have hr_le (i : Fin A.nCharts) : r ≤ ri i := (hfold_props Finset.univ).2.2 i (Finset.mem_univ i)
  have hcb_sub : closedBall z₀ r ⊆ e₀.target :=
    (closedBall_subset_ball (lt_of_le_of_lt hr_le_r0 (half_lt_self hr₀))).trans hr₀_sub
  refine ⟨r, hr_pos, hcb_sub, ?_⟩
  have hsum : IsCkAlphaLoc 2 α (fun z ↦ ∑ i : Fin A.nCharts, fi i z) (ball z₀ r) :=
    IsCkAlphaLoc.sum hα isOpen_ball fun i _ ↦ (hfi i).mono isOpen_ball (ball_subset_ball (hr_le i))
  refine hsum.congr isOpen_ball fun z hz ↦ ?_
  change ∑ i : Fin A.nCharts, fi i z = u (e₀.symm z)
  rw [manifoldC2Alpha_eq_sum_charts u (e₀.symm z)]
  exact Finset.sum_congr rfl fun i _ ↦ hfi_eq i z (ball_subset_ball (hr_le i) hz)

/-- Second-order chain rule for `g ∘ τ` where `g : C2HolderSpace α E ℝ` and `τ` is smooth on an
open neighborhood `W` of `z₀`. -/
private lemma fderiv_fderiv_c2Holder_comp {α : ℝ≥0} {W : Set E} (hW : IsOpen W)
    {τ : E → E} (hτ : ContDiffOn ℝ ∞ τ W) {z₀ : E} (hz₀ : z₀ ∈ W) (g : C2HolderSpace α E ℝ) :
    let B := ContinuousLinearMap.compL ℝ E E ℝ
    let L₁ := fderiv ℝ τ z₀
    let L₂ := fderiv ℝ (fderiv ℝ τ) z₀
    fderiv ℝ (fderiv ℝ (fun z ↦ g (τ z))) z₀ =
      (B (g.fderiv (τ z₀))).comp L₂ + (B.flip L₁).comp ((g.secondFDeriv (τ z₀)).comp L₁) := by
  intro B L₁ L₂
  have hev : fderiv ℝ (fun z ↦ g (τ z)) =ᶠ[𝓝 z₀] fun z ↦ B (g.fderiv (τ z)) (fderiv ℝ τ z) := by
    filter_upwards [hW.mem_nhds hz₀] with z hz
    have hτz : DifferentiableAt ℝ τ z := (hτ.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)
    exact ((g.hasFDerivAt (τ z)).comp z hτz.hasFDerivAt).fderiv
  have hτ_d1 : HasFDerivAt τ L₁ z₀ :=
    ((hτ.contDiffAt (hW.mem_nhds hz₀)).differentiableAt (by simp)).hasFDerivAt
  have hτ_d2 : HasFDerivAt (fderiv ℝ τ) L₂ z₀ :=
    (((hτ.fderiv_of_isOpen hW (m := ∞) (by simp)).contDiffAt (hW.mem_nhds hz₀)).differentiableAt
      (by simp)).hasFDerivAt
  have hgd1 : HasFDerivAt (fun z ↦ g.fderiv (τ z)) ((g.secondFDeriv (τ z₀)).comp L₁) z₀ :=
    (g.hasFDerivAt_fderiv (τ z₀)).comp z₀ hτ_d1
  have hprod := (B.hasFDerivAt.comp z₀ hgd1).clm_apply hτ_d2
  rw [hev.fderiv_eq,
    show (fun z ↦ B (g.fderiv (τ z)) (fderiv ℝ τ z)) =
      fun y ↦ ((B ∘ fun z ↦ g.fderiv (τ z)) y) (fderiv ℝ τ y) from rfl,
    hprod.fderiv]
  ext v w; rfl

/-- Continuity of the second-order chain-rule bilinear expression from `BoundedContinuousFunction`
convergence of first and second derivatives. -/
private lemma tendsto_clm_chain_bcf {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (y₀ : F) (L₁ : F →L[ℝ] F) (L₂ : F →L[ℝ] F →L[ℝ] F)
    {a : ℕ → F →ᵇ (F →L[ℝ] ℝ)} {a₀ : F →ᵇ (F →L[ℝ] ℝ)}
    {h : ℕ → F →ᵇ (F →L[ℝ] F →L[ℝ] ℝ)} {h₀ : F →ᵇ (F →L[ℝ] F →L[ℝ] ℝ)}
    (ha : Tendsto a atTop (𝓝 a₀)) (hh : Tendsto h atTop (𝓝 h₀)) :
    let B := ContinuousLinearMap.compL ℝ F F ℝ
    Tendsto (fun k ↦ (B (a k y₀)).comp L₂ + (B.flip L₁).comp ((h k y₀).comp L₁)) atTop
      (𝓝 ((B (a₀ y₀)).comp L₂ + (B.flip L₁).comp ((h₀ y₀).comp L₁))) := by
  intro B
  let T₁ : (F →L[ℝ] ℝ) →L[ℝ] (F →L[ℝ] F →L[ℝ] ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ (B f).comp L₂
        map_add' := fun f g ↦ by ext x y; simp [B]
        map_smul' := fun c f ↦ by ext x y; simp [B] }
      ‖L₂‖ fun f ↦ by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
        change ‖f (L₂ x y)‖ ≤ _
        calc ‖f (L₂ x y)‖ ≤ ‖f‖ * ‖L₂ x y‖ := f.le_opNorm _
          _ ≤ ‖f‖ * (‖L₂‖ * ‖x‖ * ‖y‖) := by gcongr; exact L₂.le_opNorm₂ x y
          _ = ‖L₂‖ * ‖f‖ * ‖x‖ * ‖y‖ := by ring
  let T₂ : (F →L[ℝ] F →L[ℝ] ℝ) →L[ℝ] (F →L[ℝ] F →L[ℝ] ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun H ↦ (B.flip L₁).comp (H.comp L₁)
        map_add' := fun H₁ H₂ ↦ by ext x y; simp [B]
        map_smul' := fun c H ↦ by ext x y; simp [B] }
      (‖L₁‖ * ‖L₁‖) fun H ↦ by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
        change ‖H (L₁ x) (L₁ y)‖ ≤ _
        calc ‖H (L₁ x) (L₁ y)‖ ≤ ‖H‖ * ‖L₁ x‖ * ‖L₁ y‖ := H.le_opNorm₂ _ _
          _ ≤ ‖H‖ * (‖L₁‖ * ‖x‖) * (‖L₁‖ * ‖y‖) := by
              gcongr
              · exact L₁.le_opNorm x
              · exact L₁.le_opNorm y
          _ = ‖L₁‖ * ‖L₁‖ * ‖H‖ * ‖x‖ * ‖y‖ := by ring
  have ha' : Tendsto (fun k ↦ a k y₀) atTop (𝓝 (a₀ y₀)) :=
    ((BoundedContinuousFunction.evalCLM ℝ y₀).continuous.tendsto a₀).comp ha
  have hh' : Tendsto (fun k ↦ h k y₀) atTop (𝓝 (h₀ y₀)) :=
    ((BoundedContinuousFunction.evalCLM ℝ y₀).continuous.tendsto h₀).comp hh
  exact ((T₁.continuous.tendsto (a₀ y₀)).comp ha').add ((T₂.continuous.tendsto (h₀ y₀)).comp hh')

/-- Componentwise $C^2$ convergence in `ManifoldC2Alpha A α` implies global uniform convergence
and pointwise convergence of second Fréchet derivatives in every preferred chart `extChartAt`. -/
theorem ManifoldC2Alpha.tendsto_eval_and_secondFDeriv_extChartAt
    [IsManifold 𝓘(ℂ, E) ∞ M]
    (A : HolomorphicAtlas E M) {α : ℝ≥0}
    {u : ℕ → ManifoldC2Alpha A α} {v : ManifoldC2Alpha A α}
    (hlim : ∀ i : Fin A.nCharts,
      Tendsto (fun k ↦ ((u k).1 i).toBoundedContinuousFunction) atTop
        (𝓝 ((v.1 i).toBoundedContinuousFunction)) ∧
      Tendsto (fun k ↦ ((u k).1 i).fderiv) atTop (𝓝 ((v.1 i).fderiv)) ∧
      Tendsto (fun k ↦ ((u k).1 i).secondFDeriv.toBoundedContinuousFunction) atTop
        (𝓝 ((v.1 i).secondFDeriv.toBoundedContinuousFunction))) :
    TendstoUniformly (fun k x ↦ (u k : M → ℝ) x) (v : M → ℝ) atTop ∧
    ∀ x₀ : M,
      Tendsto (fun k ↦ fderiv ℝ (fderiv ℝ ((u k : M → ℝ) ∘ (extChartAt 𝓘(ℂ, E) x₀).symm))
          (extChartAt 𝓘(ℂ, E) x₀ x₀)) atTop
        (𝓝 (fderiv ℝ (fderiv ℝ ((v : M → ℝ) ∘ (extChartAt 𝓘(ℂ, E) x₀).symm))
          (extChartAt 𝓘(ℂ, E) x₀ x₀))) := by
  constructor
  · rw [Metric.tendstoUniformly_iff]; intro ε hε
    have hsum_lim : Tendsto (fun k ↦ ∑ i : Fin A.nCharts,
        dist (((u k).1 i).toBoundedContinuousFunction) ((v.1 i).toBoundedContinuousFunction))
        atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun i _ ↦
        tendsto_iff_dist_tendsto_zero.mp (hlim i).1
    filter_upwards [Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hsum_lim ε hε)] with k hk x
    rw [Real.dist_eq, abs_sub_comm]
    rw [manifoldC2Alpha_eq_sum_charts (u k) x, manifoldC2Alpha_eq_sum_charts v x,
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_lt (by
      have h0 : 0 ≤ ∑ i : Fin A.nCharts,
          dist (((u k).1 i).toBoundedContinuousFunction) ((v.1 i).toBoundedContinuousFunction) :=
        Finset.sum_nonneg fun i _ ↦ dist_nonneg
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg h0] using hk)
    classical split_ifs with hxi
    · rw [← Real.norm_eq_abs, ← C2HolderSpace.toBoundedContinuousFunction_apply,
        ← C2HolderSpace.toBoundedContinuousFunction_apply, ← dist_eq_norm]
      exact BoundedContinuousFunction.dist_coe_le_dist (A.chart i x)
    · rw [sub_self, abs_zero]; exact dist_nonneg
  · intro x₀
    set e₀ := extChartAt 𝓘(ℂ, E) x₀
    set z₀ : E := e₀ x₀
    have hopen_tgt : IsOpen e₀.target := isOpen_extChartAt_target x₀
    have hz₀ : z₀ ∈ e₀.target := mem_extChartAt_target x₀
    have hy₀ : e₀.symm z₀ = x₀ := e₀.left_inv (mem_extChartAt_source x₀)
    let term (w : ManifoldC2Alpha A α) (i : Fin A.nCharts) (z : E) : ℝ := by
      classical
      exact if e₀.symm z ∈ (A.chart i).source then w.1 i (A.chart i (e₀.symm z)) else 0
    have hterm_c2 (w : ManifoldC2Alpha A α) (i : Fin A.nCharts) :
        ContDiffAt ℝ 2 (term w i) z₀ := by
      by_cases hx₀i : x₀ ∈ (A.chart i).source
      · set W : Set E := e₀.target ∩ e₀.symm ⁻¹' (A.chart i).source
        have hW_open : IsOpen W :=
          (continuousOn_extChartAt_symm (I := 𝓘(ℂ, E)) x₀).isOpen_inter_preimage hopen_tgt
            (A.chart i).open_source
        have hz₀W : z₀ ∈ W := ⟨hz₀, by change e₀.symm z₀ ∈ (A.chart i).source; rwa [hy₀]⟩
        have hτ_sm : ContDiffOn ℝ ∞ (fun z ↦ A.chart i (e₀.symm z)) W :=
          ((contMDiffOn_chart (I := 𝓘(ℝ, E)) (x := A.center i)).comp
            ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) x₀).mono inter_subset_left)
            fun _ hz ↦ hz.2).contDiffOn
        refine ((w.1 i).contDiff_two.contDiffAt.comp z₀
          ((hτ_sm.of_le (by simp)).contDiffAt (hW_open.mem_nhds hz₀W))).congr_of_eventuallyEq ?_
        filter_upwards [hW_open.mem_nhds hz₀W] with z hz
        have hsrc : e₀.symm z ∈ (A.chart i).source := hz.2
        classical
        change (if e₀.symm z ∈ (A.chart i).source then w.1 i (A.chart i (e₀.symm z)) else 0) = _
        simp only [hsrc, ↓reduceIte]; rfl
      · have hnot : x₀ ∉ tsupport (A.ρ i : M → ℝ) := fun h ↦ hx₀i (A.ρ_supp i h).1
        have hnhds : e₀.target ∩ e₀.symm ⁻¹' (tsupport (A.ρ i : M → ℝ))ᶜ ∈ 𝓝 z₀ :=
          ((continuousOn_extChartAt_symm (I := 𝓘(ℂ, E)) x₀).isOpen_inter_preimage hopen_tgt
            (isClosed_tsupport _).isOpen_compl).mem_nhds
            ⟨hz₀, by change e₀.symm z₀ ∉ tsupport (A.ρ i : M → ℝ); rwa [hy₀]⟩
        refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [hnhds] with z hz
        classical
        change (if e₀.symm z ∈ (A.chart i).source then w.1 i (A.chart i (e₀.symm z)) else 0) = 0
        split_ifs with hsrc
        · have hzt := (A.chart i).map_source hsrc
          rw [ManifoldC2Alpha.val_eq w i (A.chart i (e₀.symm z)), A.ρChart_apply]
          simp only [hzt, ↓reduceIte, (A.chart i).left_inv hsrc,
            image_eq_zero_of_notMem_tsupport hz.2, zero_mul]
        · rfl
    have hfderiv2_sum (w : ManifoldC2Alpha A α) :
        fderiv ℝ (fderiv ℝ ((w : M → ℝ) ∘ e₀.symm)) z₀ =
          ∑ i : Fin A.nCharts, fderiv ℝ (fderiv ℝ (term w i)) z₀ := by
      have heq_f : ((w : M → ℝ) ∘ e₀.symm) = fun z ↦ ∑ i : Fin A.nCharts, term w i z :=
        funext fun z ↦ manifoldC2Alpha_eq_sum_charts w (e₀.symm z)
      have hev1 : fderiv ℝ ((w : M → ℝ) ∘ e₀.symm) =ᶠ[𝓝 z₀]
          fun z ↦ ∑ i : Fin A.nCharts, fderiv ℝ (term w i) z := by
        have hall : ∀ i : Fin A.nCharts, ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ (term w i) z :=
          fun i ↦ ((hterm_c2 w i).eventually (by norm_num)).mono fun z hz ↦
            hz.differentiableAt (by norm_num)
        filter_upwards [Filter.eventually_all.mpr hall] with z hz
        rw [heq_f]; exact fderiv_fun_sum fun i _ ↦ hz i
      rw [hev1.fderiv_eq]
      exact fderiv_fun_sum fun i _ ↦
        ((hterm_c2 w i).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    simp_rw [hfderiv2_sum]
    refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    by_cases hx₀i : x₀ ∈ (A.chart i).source
    · set W : Set E := e₀.target ∩ e₀.symm ⁻¹' (A.chart i).source
      have hW_open : IsOpen W :=
        (continuousOn_extChartAt_symm (I := 𝓘(ℂ, E)) x₀).isOpen_inter_preimage hopen_tgt
          (A.chart i).open_source
      have hz₀W : z₀ ∈ W := ⟨hz₀, by change e₀.symm z₀ ∈ (A.chart i).source; rwa [hy₀]⟩
      let τ : E → E := fun z ↦ A.chart i (e₀.symm z)
      have hτ_sm : ContDiffOn ℝ ∞ τ W :=
        ((contMDiffOn_chart (I := 𝓘(ℝ, E)) (x := A.center i)).comp
          ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) x₀).mono inter_subset_left)
          fun _ hz ↦ hz.2).contDiffOn
      have hterm_eq (w : ManifoldC2Alpha A α) :
          fderiv ℝ (fderiv ℝ (term w i)) z₀ =
            fderiv ℝ (fderiv ℝ (fun z ↦ w.1 i (τ z))) z₀ := by
        have hev : term w i =ᶠ[𝓝 z₀] fun z ↦ w.1 i (τ z) := by
          filter_upwards [hW_open.mem_nhds hz₀W] with z hz
          have hsrc : e₀.symm z ∈ (A.chart i).source := hz.2
          classical
          change (if e₀.symm z ∈ (A.chart i).source then w.1 i (A.chart i (e₀.symm z)) else 0) = _
          simp only [hsrc, ↓reduceIte]; rfl
        exact hev.fderiv.fderiv_eq
      simp_rw [hterm_eq, fderiv_fderiv_c2Holder_comp hW_open hτ_sm hz₀W]
      simpa only [HolderSpace.toBoundedContinuousFunction_apply] using
        tendsto_clm_chain_bcf (τ z₀) (fderiv ℝ τ z₀) (fderiv ℝ (fderiv ℝ τ) z₀)
          (hlim i).2.1 (hlim i).2.2
    · have hnot : x₀ ∉ tsupport (A.ρ i : M → ℝ) := fun h ↦ hx₀i (A.ρ_supp i h).1
      have hnhds : e₀.target ∩ e₀.symm ⁻¹' (tsupport (A.ρ i : M → ℝ))ᶜ ∈ 𝓝 z₀ :=
        ((continuousOn_extChartAt_symm (I := 𝓘(ℂ, E)) x₀).isOpen_inter_preimage hopen_tgt
          (isClosed_tsupport _).isOpen_compl).mem_nhds
          ⟨hz₀, by change e₀.symm z₀ ∉ tsupport (A.ρ i : M → ℝ); rwa [hy₀]⟩
      have hzero (w : ManifoldC2Alpha A α) : fderiv ℝ (fderiv ℝ (term w i)) z₀ = 0 := by
        have hev : term w i =ᶠ[𝓝 z₀] fun _ ↦ (0 : ℝ) := by
          filter_upwards [hnhds] with z hz
          classical
          change (if e₀.symm z ∈ (A.chart i).source then w.1 i (A.chart i (e₀.symm z)) else 0) = 0
          split_ifs with hsrc
          · have hzt := (A.chart i).map_source hsrc
            rw [ManifoldC2Alpha.val_eq w i (A.chart i (e₀.symm z)), A.ρChart_apply]
            simp only [hzt, ↓reduceIte, (A.chart i).left_inv hsrc,
              image_eq_zero_of_notMem_tsupport hz.2, zero_mul]
          · rfl
        rw [hev.fderiv.fderiv_eq]; simp
      simp_rw [hzero]; exact tendsto_const_nhds

end ManifoldC2AlphaBridge

/-! ### Part 2: Hölder exponent monotonicity on a closed ball -/

/-- Decreasing the Hölder exponent `α ≤ β` on a closed ball `closedBall x₀ R` (`R > 0`) scales
the Hölder constant by `(2 * R) ^ (β - α)`. -/
theorem holderOnWith_mono_exponent {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {x₀ : X} {R : ℝ} (hR : 0 < R) {α β C : ℝ≥0} (hαβ : α ≤ β)
    (hf : HolderOnWith C β f (Metric.closedBall x₀ R)) :
    HolderOnWith (C * (2 * R).toNNReal ^ ((β : ℝ) - α)) α f (Metric.closedBall x₀ R) := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  have h2R : 0 < 2 * R := by positivity
  have hdiff : 0 ≤ (β : ℝ) - α := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hαβ)
  have hdiam : dist x y ≤ 2 * R := by
    linarith [dist_triangle x x₀ y, dist_comm x₀ y, mem_closedBall.mp hx, mem_closedBall.mp hy]
  have hcoef : ((C * (2 * R).toNNReal ^ ((β : ℝ) - α) : ℝ≥0) : ℝ) =
      (C : ℝ) * (2 * R) ^ ((β : ℝ) - α) := by
    rw [NNReal.coe_mul, NNReal.coe_rpow, Real.coe_toNNReal (2 * R) h2R.le]
  rw [hcoef]
  refine (hf.dist_le hx hy).trans ?_
  by_cases hd0 : dist x y = 0
  · rw [hd0]
    by_cases hβ0 : (β : ℝ) = 0
    · have hα0 : (α : ℝ) = 0 := le_antisymm (hβ0 ▸ NNReal.coe_le_coe.mpr hαβ) α.coe_nonneg
      rw [hβ0, hα0, sub_zero, Real.rpow_zero, Real.rpow_zero, mul_one, mul_one]
    · rw [Real.zero_rpow hβ0, mul_zero]; positivity
  · have hdpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
    have hsplit : dist x y ^ (β : ℝ) = dist x y ^ ((β : ℝ) - α) * dist x y ^ (α : ℝ) := by
      rw [← Real.rpow_add hdpos, sub_add_cancel]
    rw [hsplit, mul_assoc]
    refine mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hdpos.le hdiam hdiff)
        (Real.rpow_nonneg dist_nonneg _)) C.coe_nonneg

/-! ### Part 3: Continuity-method a priori helpers on compact Kähler manifolds -/

namespace SmoothTwoForm.IsKahler

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- The integral of `maRatio hσ (σ.perturbedForm φ) hn` against `hσ.kahlerVolMeasure` equals the
total Kähler volume `(hσ.kahlerVolMeasure Set.univ).toReal`. -/
private lemma integral_maRatio_perturbedForm [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [T2Space M] (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (hn0 : 0 < n) {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials) :
    ∫ x, hσ.maRatio (σ.perturbedForm φ) hn x ∂hσ.kahlerVolMeasure =
      (hσ.kahlerVolMeasure Set.univ).toReal := by
  have hτ := hσ.isKahler_perturbedForm_of_mem hφ
  have hmass := kahlerVolMeasure_perturbed_univ hσ hn hn0 hφ
  have hwd := kahlerVolMeasure_eq_withDensity_maRatio hσ hτ hn
  have hlint : ∫⁻ x, ENNReal.ofReal (hσ.maRatio (σ.perturbedForm φ) hn x)
      ∂hσ.kahlerVolMeasure = hσ.kahlerVolMeasure Set.univ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hwd, hmass]
  have hint : Integrable (hσ.maRatio (σ.perturbedForm φ) hn) hσ.kahlerVolMeasure :=
    (contMDiff_maRatio hσ (σ.perturbedForm φ) hn).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hnn : 0 ≤ᶠ[ae hσ.kahlerVolMeasure] hσ.maRatio (σ.perturbedForm φ) hn :=
    ae_of_all _ fun x ↦ (maRatio_pos hσ hτ hn x).le
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint hnn
  rw [hlint] at hofReal
  have hne : hσ.kahlerVolMeasure Set.univ ≠ ⊤ := measure_ne_top _ _
  have h0 : 0 ≤ ∫ x, hσ.maRatio (σ.perturbedForm φ) hn x ∂hσ.kahlerVolMeasure :=
    integral_nonneg fun x ↦ (maRatio_pos hσ hτ hn x).le
  have h2 := congrArg ENNReal.toReal hofReal
  rwa [ENNReal.toReal_ofReal h0] at h2

/-- A priori bound `|c| ≤ M_F` on the normalization constant `c` along the continuity path
`maRatio (σ + i∂∂̄ φ) = exp (t F + c)` (`0 ≤ t ≤ 1`, `|F| ≤ M_F`). -/
theorem abs_const_le_of_maRatio_exp [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [T2Space M] [Nonempty M]
    (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    {t c M_F : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hMF : 0 ≤ M_F)
    {F : M → ℝ} (hF : ∀ x, |F x| ≤ M_F)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials)
    (hma : ∀ x, hσ.maRatio (σ.perturbedForm φ) hn x = Real.exp (t * F x + c)) :
    |c| ≤ M_F := by
  set μ := hσ.kahlerVolMeasure
  have hvol_pos : 0 < (μ Set.univ).toReal :=
    ENNReal.toReal_pos (kahlerVolMeasure_univ_pos hσ).ne' (measure_ne_top μ _)
  have hint_ma : Integrable (fun x ↦ Real.exp (t * F x + c)) μ := by
    have h1 : Integrable (hσ.maRatio (σ.perturbedForm φ) hn) μ :=
      (contMDiff_maRatio hσ (σ.perturbedForm φ) hn).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact h1.congr (ae_of_all _ fun x ↦ hma x)
  have heq_int : ∫ x, Real.exp (t * F x + c) ∂μ = (μ Set.univ).toReal := by
    simpa only [hma] using integral_maRatio_perturbedForm hσ hn hn0 hφ
  have htF_bd (x : M) : -M_F ≤ t * F x ∧ t * F x ≤ M_F := by
    have hx := abs_le.mp (hF x)
    constructor <;> nlinarith
  have hlo : Real.exp (c - M_F) * (μ Set.univ).toReal ≤ (μ Set.univ).toReal := by
    calc Real.exp (c - M_F) * (μ Set.univ).toReal
        = ∫ _ : M, Real.exp (c - M_F) ∂μ := by
          rw [integral_const, Measure.real_def, smul_eq_mul, mul_comm]
      _ ≤ ∫ x, Real.exp (t * F x + c) ∂μ :=
          integral_mono (integrable_const _) hint_ma fun x ↦
            Real.exp_le_exp.mpr (by linarith [(htF_bd x).1])
      _ = (μ Set.univ).toReal := heq_int
  have hhi : (μ Set.univ).toReal ≤ Real.exp (c + M_F) * (μ Set.univ).toReal := by
    calc (μ Set.univ).toReal
        = ∫ x, Real.exp (t * F x + c) ∂μ := heq_int.symm
      _ ≤ ∫ _ : M, Real.exp (c + M_F) ∂μ :=
          integral_mono hint_ma (integrable_const _) fun x ↦
            Real.exp_le_exp.mpr (by linarith [(htF_bd x).2])
      _ = Real.exp (c + M_F) * (μ Set.univ).toReal := by
          rw [integral_const, Measure.real_def, smul_eq_mul, mul_comm]
  have hle1 : Real.exp (c - M_F) ≤ 1 := le_of_mul_le_mul_right (by simpa using hlo) hvol_pos
  have hge1 : 1 ≤ Real.exp (c + M_F) := le_of_mul_le_mul_right (by simpa using hhi) hvol_pos
  rw [abs_le]
  exact ⟨by linarith [Real.one_le_exp_iff.mp hge1], by linarith [Real.exp_le_one_iff.mp hle1]⟩

/-- At `t = 1`, if `∫ exp F = Vol(M)` and `maRatio (σ + i∂∂̄ φ) = exp (F + c)`, then `c = 0`. -/
theorem const_eq_zero_of_maRatio_exp_one [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [T2Space M] [Nonempty M]
    (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    {c : ℝ} {F : M → ℝ}
    (hnorm : ∫ x, Real.exp (F x) ∂hσ.kahlerVolMeasure = (hσ.kahlerVolMeasure Set.univ).toReal)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials)
    (hma : ∀ x, hσ.maRatio (σ.perturbedForm φ) hn x = Real.exp (F x + c)) :
    c = 0 := by
  set μ := hσ.kahlerVolMeasure
  have hvol_pos : 0 < (μ Set.univ).toReal :=
    ENNReal.toReal_pos (kahlerVolMeasure_univ_pos hσ).ne' (measure_ne_top μ _)
  have heq : Real.exp c * (μ Set.univ).toReal = (μ Set.univ).toReal := by
    calc Real.exp c * (μ Set.univ).toReal
        = Real.exp c * ∫ x, Real.exp (F x) ∂μ := by rw [hnorm]
      _ = ∫ x, Real.exp c * Real.exp (F x) ∂μ := (integral_const_mul _ _).symm
      _ = ∫ x, Real.exp (F x + c) ∂μ :=
          integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [Real.exp_add, mul_comm])
      _ = ∫ x, hσ.maRatio (σ.perturbedForm φ) hn x ∂μ :=
          integral_congr_ae (ae_of_all _ fun x ↦ (hma x).symm)
      _ = (μ Set.univ).toReal := integral_maRatio_perturbedForm hσ hn hn0 hφ
  have hexp : Real.exp c = 1 := mul_right_cancel₀ hvol_pos.ne' (by simpa using heq)
  exact Real.exp_injective (hexp.trans Real.exp_zero.symm)

/-- Uniform $C^0$ and oscillation bound for zero-mean potentials solving
`maRatio (σ + i∂∂̄ φ) = exp (t F + c)` with `t ∈ [0, 1]`, `|F| ≤ M_F`, `|c| ≤ M_F`. -/
theorem exists_c0_zeroMean_bound_of_maRatio_exp [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [ConnectedSpace M]
    (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    {M_F : ℝ} (hMF : 0 ≤ M_F) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ (t c : ℝ) (F : M → ℝ) (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
        0 ≤ t → t ≤ 1 → |c| ≤ M_F → (∀ x, |F x| ≤ M_F) →
        φ ∈ σ.kahlerPotentials →
        ∫ x, φ x ∂hσ.kahlerVolMeasure = 0 →
        (∀ x, hσ.maRatio (σ.perturbedForm φ) hn x = Real.exp (t * F x + c)) →
        (∀ x, |φ x| ≤ C₀) ∧ (∀ x y, |φ x - φ y| ≤ C₀) := by
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := hσ.exists_c0_bound_of_maRatio_exp hn hn0 (2 * M_F)
  refine ⟨C₀, hC₀_nn, fun t c F φ ht0 ht1 hc hF hφ hmean hma ↦ ?_⟩
  set μ := hσ.kahlerVolMeasure
  have hvol_pos : 0 < (μ Set.univ).toReal :=
    ENNReal.toReal_pos (kahlerVolMeasure_univ_pos hσ).ne' (measure_ne_top μ _)
  set S : ℝ := sSup (Set.range (φ : M → ℝ))
  have hbdd : BddAbove (Set.range (φ : M → ℝ)) :=
    (isCompact_univ.image φ.contMDiff.continuous).bddAbove.mono (by simp)
  have hne : (Set.range (φ : M → ℝ)).Nonempty := Set.range_nonempty _
  let ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := φ + ContMDiffMap.const (-S)
  have hψ_apply (x : M) : ψ x = φ x - S := by
    change φ x + (-S) = φ x - S; ring
  have hψ_form : σ.perturbedForm ψ = σ.perturbedForm φ :=
    SmoothTwoForm.perturbedForm_add_const σ φ (-S)
  have hψ_pot : ψ ∈ σ.kahlerPotentials := by
    rw [← hσ.isKahler_perturbedForm_iff, hψ_form, hσ.isKahler_perturbedForm_iff]; exact hφ
  have hψ_sup : sSup (Set.range (ψ : M → ℝ)) = 0 := by
    refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) (le_csSup_of_le ?_ ?_ le_rfl)
    · rintro _ ⟨x, rfl⟩; rw [hψ_apply]
      linarith [le_csSup hbdd (Set.mem_range_self x)]
    · exact (isCompact_univ.image ψ.contMDiff.continuous).bddAbove.mono (by simp)
    · obtain ⟨x_max, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
        φ.contMDiff.continuous.continuousOn
      have hS_eq : S = φ x_max :=
        le_antisymm (csSup_le hne fun _ ⟨y, hy⟩ ↦ hy ▸ hmax (Set.mem_univ y))
          (le_csSup hbdd (Set.mem_range_self x_max))
      exact ⟨x_max, by rw [hψ_apply, hS_eq, sub_self]⟩
  have hG_le (x : M) : t * F x + c ≤ 2 * M_F := by
    have h1 := (abs_le.mp (hF x)).2; have h2 := (abs_le.mp hc).2; nlinarith
  have hbd_ψ := hC₀ ψ (fun x ↦ t * F x + c) hψ_pot hψ_sup hG_le fun x ↦ by
    rw [hψ_form]; exact hma x
  have hφ_sand (x : M) : S - C₀ ≤ φ x ∧ φ x ≤ S := by
    have hx := hbd_ψ x; rw [hψ_apply] at hx; exact ⟨by linarith, by linarith⟩
  have hint_φ : Integrable (φ : M → ℝ) μ :=
    φ.contMDiff.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hS_lo : (S - C₀) * (μ Set.univ).toReal ≤ 0 := by
    calc (S - C₀) * (μ Set.univ).toReal
        = ∫ _ : M, (S - C₀) ∂μ := by rw [integral_const, Measure.real_def, smul_eq_mul, mul_comm]
      _ ≤ ∫ x, φ x ∂μ := integral_mono (integrable_const _) hint_φ fun x ↦ (hφ_sand x).1
      _ = 0 := hmean
  have hS_hi : 0 ≤ S * (μ Set.univ).toReal := by
    calc 0 = ∫ x, φ x ∂μ := hmean.symm
      _ ≤ ∫ _ : M, S ∂μ := integral_mono hint_φ (integrable_const _) fun x ↦ (hφ_sand x).2
      _ = S * (μ Set.univ).toReal := by rw [integral_const, Measure.real_def, smul_eq_mul, mul_comm]
  have hS_le : S ≤ C₀ := by
    have h : S - C₀ ≤ 0 := le_of_mul_le_mul_right (by simpa using hS_lo) hvol_pos
    linarith
  have hS_nn : 0 ≤ S := le_of_mul_le_mul_right (by simpa using hS_hi) hvol_pos
  exact ⟨fun x ↦ abs_le.mpr ⟨by linarith [(hφ_sand x).1], by linarith [(hφ_sand x).2]⟩,
    fun x y ↦ abs_le.mpr ⟨by linarith [(hφ_sand x).1, (hφ_sand y).2],
      by linarith [(hφ_sand x).2, (hφ_sand y).1]⟩⟩

omit [FiniteDimensional ℂ E] in
/-- Convert global tangent-space metric comparison bounds between two smooth 2-forms `σ, τ` into
`RoughForm.inChartAt` bounds on every preferred chart target `(extChartAt 𝓘(ℂ, E) x₀).target`. -/
theorem inChartAt_metric_bounds_of_global {τ : SmoothTwoForm 𝓘(ℝ, E) M} {c₀ C₀ : ℝ}
    (hglob : ∀ x : M, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      c₀ * σ.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E M x v] ≤
        τ.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E M x v] ∧
      τ.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E M x v] ≤
        C₀ * σ.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E M x v])
    (x₀ : M) {z : E} (hz : z ∈ (extChartAt 𝓘(ℂ, E) x₀).target) (v : E) :
    c₀ * RoughForm.inChartAt σ.1 x₀ z ![v, Complex.I • v] ≤
      RoughForm.inChartAt τ.1 x₀ z ![v, Complex.I • v] ∧
    RoughForm.inChartAt τ.1 x₀ z ![v, Complex.I • v] ≤
      C₀ * RoughForm.inChartAt σ.1 x₀ z ![v, Complex.I • v] := by
  let y := (extChartAt 𝓘(ℝ, E) x₀).symm z
  let w := mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) z v
  have hpair : (fun k : Fin 2 ↦ mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
      (range 𝓘(ℝ, E)) z (![v, Complex.I • v] k)) =
      ![w, SmoothAlmostComplexStructure.ofComplexManifold E M y w] := by
    ext k; fin_cases k
    · rfl
    · exact (mfderivWithin_extChartAt_symm_smul (x := x₀) ℝ (𝕜' := ℂ) hz Complex.I v).trans
        (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) y w).symm
  rw [RoughForm.inChartAt_apply, RoughForm.inChartAt_apply, hpair]
  exact hglob y w

/-- Equivalence between the global Monge–Ampère equation
`τ.wedgePow n = SmoothForm.funSMulₗ (expContMDiffMap G) (σ.wedgePow n)` and the ratio equation
`∀ x, hσ.maRatio τ hn x = Real.exp (G x)`. -/
theorem wedgePow_eq_funSMul_iff_maRatio_eq (hσ : σ.IsKahlerForm E) (τ : SmoothTwoForm 𝓘(ℝ, E) M)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (G : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    τ.wedgePow n = SmoothForm.funSMulₗ (expContMDiffMap G) (σ.wedgePow n) ↔
      ∀ x, hσ.maRatio τ hn x = Real.exp (G x) := by
  constructor
  · intro h x
    exact hσ.maRatio_eq_of_wedgePow_eq (τ := τ) (f := fun z ↦ Real.exp (G z)) hn (fun y ↦ by
      have hy : (τ.wedgePow n).1 y =
          (SmoothForm.funSMulₗ (expContMDiffMap G) (σ.wedgePow n)).1 y :=
        congrFun (congrArg Subtype.val h) y
      simpa only [SmoothForm.coe_funSMulₗ, expContMDiffMap_apply] using hy) x
  · intro h
    ext x v
    rw [SmoothForm.coe_funSMulₗ]
    change (τ.wedgePow n).1 x v = (expContMDiffMap G x • (σ.wedgePow n).1 x) v
    rw [expContMDiffMap_apply, ← h x]
    exact congrArg (fun A : TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * n)]→L[ℝ] ℝ ↦ A v)
      (hσ.wedgePow_eq_maRatio_smul τ hn x)

/-- Pointwise equivalence between `∀ x, (τ.1 x).wedgePow n = Real.exp (G x) • (σ.1 x).wedgePow n`
and `∀ x, hσ.maRatio τ hn x = Real.exp (G x)`. -/
theorem wedgePow_apply_eq_iff_maRatio_eq (hσ : σ.IsKahlerForm E) (τ : SmoothTwoForm 𝓘(ℝ, E) M)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (G : M → ℝ) :
    (∀ x, (τ.1 x).wedgePow n = Real.exp (G x) • (σ.1 x).wedgePow n) ↔
      ∀ x, hσ.maRatio τ hn x = Real.exp (G x) := by
  constructor
  · intro h x
    exact hσ.maRatio_eq_of_wedgePow_eq hn
      (fun y ↦ by simpa only [SmoothForm.wedgePow_apply] using h y) x
  · intro h x
    simpa only [SmoothForm.wedgePow_apply, h x] using hσ.wedgePow_eq_maRatio_smul τ hn x

end SmoothTwoForm.IsKahler

end TauCeti
end
