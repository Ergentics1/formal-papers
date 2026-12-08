/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.MongeAtlas

import PaperLib.Analysis.Matrix.HermitianQuadForm
import TauCeti.Analysis.Holder.Interpolation

/-!
# Linearized Monge–Ampère Operator and Global Schauder Estimate

This module constructs the linearized complex Monge–Ampère operator
`linearizedMAOp : AtlasHolder2 A α →L[ℝ] AtlasHolder0 A α` at a smooth Kähler potential `φ`,
and proves its global `C⁰` maximum principle and global Schauder a priori estimate:
1. Coefficient regularity (`chartMetricInvHolder`), operator construction (`linearizedMAOp`),
   and chart-overlap / smooth evaluation formulas (`evalM0_linearizedMAOp_chartBigBall`,
   `evalM0_linearizedMAOp_ofSmooth2`).
2. Global `C⁰` maximum principle (`continuous_evalM0`, `continuous_evalM2`,
   `abs_evalM2_le_of_linearizedMAOp`).
3. Global Schauder a priori estimate (`exists_schauder_bound_linearizedMAOp`).
-/

public section
noncomputable section

open Complex ContinuousLinearMap Filter Matrix Metric Set TauCeti TauCeti.PDE
open PaperLib.Matrix (posDef_inv_quadForm_bounds)
open scoped BoundedContinuousFunction ComplexConjugate ComplexOrder ContDiff Manifold
  MatrixOrder NNReal RealInnerProductSpace Topology TauCeti.ComplexManifold

namespace TauCeti.MongeAmpere

section SchauderSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-! ### Section 1: Linearized Operator `linearizedMAOp` -/

/-- Matrix conjugation invariance of `trace(g⁻¹ * (2 • L))` under simultaneous conjugation. -/
private theorem trace_inv_mul_conj_eq {n : ℕ}
    {g₁ g₂ L₁ L₂ T : Matrix (Fin n) (Fin n) ℂ}
    (hT : IsUnit T) (hg₂ : IsUnit g₂)
    (hg : g₁ = Tᴴ * g₂ * T) (hL : L₁ = Tᴴ * L₂ * T) :
    (g₁⁻¹ * ((2 : ℂ) • L₁)).trace = (g₂⁻¹ * ((2 : ℂ) • L₂)).trace := by
  have hTdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hThdet : IsUnit Tᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact IsUnit.map (starRingEnd ℂ) hTdet
  have hg₂det : IsUnit g₂.det := (Matrix.isUnit_iff_isUnit_det g₂).mp hg₂
  have hg₁_inv : g₁⁻¹ = T⁻¹ * g₂⁻¹ * Tᴴ⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [hg]
    calc (T⁻¹ * g₂⁻¹ * Tᴴ⁻¹) * (Tᴴ * g₂ * T)
        = T⁻¹ * g₂⁻¹ * (Tᴴ⁻¹ * Tᴴ) * g₂ * T := by simp only [Matrix.mul_assoc]
      _ = T⁻¹ * (g₂⁻¹ * g₂) * T := by
            rw [Matrix.nonsing_inv_mul _ hThdet, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = T⁻¹ * T := by rw [Matrix.nonsing_inv_mul _ hg₂det, Matrix.mul_one]
      _ = 1 := Matrix.nonsing_inv_mul _ hTdet
  rw [hg₁_inv, hL, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]
  congr 1
  have hprod :
      T⁻¹ * g₂⁻¹ * Tᴴ⁻¹ * (Tᴴ * L₂ * T) = T⁻¹ * (g₂⁻¹ * L₂) * T := by
    calc T⁻¹ * g₂⁻¹ * Tᴴ⁻¹ * (Tᴴ * L₂ * T)
        = T⁻¹ * g₂⁻¹ * (Tᴴ⁻¹ * Tᴴ) * L₂ * T := by simp only [Matrix.mul_assoc]
      _ = T⁻¹ * (g₂⁻¹ * L₂) * T := by
            rw [Matrix.nonsing_inv_mul _ hThdet, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
  rw [hprod, Matrix.trace_mul_comm (T⁻¹ * (g₂⁻¹ * L₂)) T, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hTdet, Matrix.one_mul]

/-- Uniform positivity, ellipticity bounds, and entrywise `α`-Hölder regularity for the inverse
chart Hermitian matrix of `σ.perturbedForm φ` on any concentric closed ball `closedBall 0 R`
with `0 < R < 4 * A.r a`. -/
private theorem chartMetricInv_bounds_and_holder [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
    (A : AyHolAtlas E M n) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials)
    {α : ℝ≥0} (hα1 : α ≤ 1) (a : Fin A.N) {R : ℝ} (hR : 0 < R) (hR4 : R < 4 * A.r a) :
    let g : EuclideanSpace ℝ (Fin (2 * n)) → Matrix (Fin n) (Fin n) ℂ :=
      fun x ↦ chartHermitian A.b (σ.perturbedForm φ) (A.p a) ((realifyComplex n).symm x)
    ∃ (lamG LamG : ℝ) (Cg : ℝ≥0), 0 < lamG ∧ lamG ≤ LamG ∧
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) R,
        (g x)⁻¹.IsHermitian ∧
        ∀ v : Fin n → ℂ,
          lamG * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ ((g x)⁻¹ *ᵥ v)).re ∧
            (star v ⬝ᵥ ((g x)⁻¹ *ᵥ v)).re ≤ LamG * (star v ⬝ᵥ v).re) ∧
      (∀ i j, HolderOnWith Cg α (fun x ↦ (g x)⁻¹ i j) (closedBall 0 R)) := by
  intro g
  have hσ_φ : (σ.perturbedForm φ).IsKahlerForm E := (hσ.isKahler_perturbedForm_iff φ).mpr hφ
  have hK_sub : closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) R ⊆ chartBigBall A a :=
    closedBall_subset_ball hR4
  have hcd_g (i j : Fin n) : ContDiffOn ℝ 1 (fun x ↦ g x i j) (chartBigBall A a) := by
    have h1 := (contDiffOn_chartHermitian A.b (σ.perturbedForm φ) (A.p a) i j).comp
      (realifyComplex n).symm.contDiff.contDiffOn
      (fun x hx ↦ mem_target_of_mem_bigBall A a hx)
    exact h1.of_le (by simp)
  have hpos_g : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) R, (g x).PosDef :=
    fun x hx ↦ posDef_chartHermitian A.b hσ_φ (A.p a)
      (mem_target_of_mem_bigBall A a (hK_sub hx))
  obtain ⟨μ₁, μ₂, hμ₁, hμ₁₂, hqb⟩ := exists_posDef_quadForm_bounds_of_continuousOn
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) R)
    (fun i j ↦ (hcd_g i j).continuousOn.mono hK_sub) hpos_g
  have hμ₂ : 0 < μ₂ := hμ₁.trans_le hμ₁₂
  have hinv_info (x : EuclideanSpace ℝ (Fin (2 * n))) (hx : x ∈ closedBall 0 R) :=
    posDef_inv_quadForm_bounds hμ₁ (hpos_g x hx) (hqb x hx)
  have hhol_each (i j : Fin n) :
      ∃ C : ℝ≥0, HolderOnWith C α (fun x ↦ g x i j) (closedBall 0 R) :=
    exists_holderOnWith_of_contDiffOn_one_closedBall hα1 hR isOpen_ball hK_sub (hcd_g i j)
  choose C_ent hC_ent using hhol_each
  let C₀ : ℝ≥0 := ∑ i : Fin n, ∑ j : Fin n, C_ent i j
  have hC₀ (i j : Fin n) : HolderOnWith C₀ α (fun x ↦ g x i j) (closedBall 0 R) := by
    have hle : C_ent i j ≤ C₀ := by
      have h1 : C_ent i j ≤ ∑ k : Fin n, C_ent i k :=
        Finset.single_le_sum (f := fun k ↦ C_ent i k) (fun _ _ ↦ zero_le) (Finset.mem_univ j)
      have h2 : ∑ k : Fin n, C_ent i k ≤ ∑ r : Fin n, ∑ k : Fin n, C_ent r k :=
        Finset.single_le_sum (f := fun r ↦ ∑ k : Fin n, C_ent r k) (fun _ _ ↦ zero_le)
          (Finset.mem_univ i)
      exact h1.trans h2
    rw [holderOnWith_iff_dist_le]
    intro x hx y hy
    exact ((holderOnWith_iff_dist_le.mp (hC_ent i j)) x hx y hy).trans (by gcongr)
  have hbdd_inv : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) R, ∀ i j,
      ‖(g x)⁻¹ i j‖ ≤ 2 * μ₁⁻¹ := by
    intro x hx i j
    have hi := hinv_info x hx
    refine norm_entry_le_of_posDef_quadForm hi.1.1 (by positivity) (fun v ↦ ?_) i j
    have hv := hi.2 v
    have hnn : 0 ≤ (star v ⬝ᵥ v).re := by
      rw [dotProduct_star_self_re_eq_norm_sq]; positivity
    exact ⟨le_trans (mul_nonneg (inv_nonneg.mpr hμ₂.le) hnn) hv.1, hv.2⟩
  refine ⟨μ₂⁻¹, μ₁⁻¹, (n : ℝ≥0) ^ 2 * (2 * μ₁⁻¹).toNNReal ^ 2 * C₀,
    inv_pos.mpr hμ₂, inv_anti₀ hμ₁ hμ₁₂,
    fun x hx ↦ ⟨(hinv_info x hx).1.1, (hinv_info x hx).2⟩, fun i j ↦ ?_⟩
  exact holderOnWith_matrix_inv_complex (by positivity)
    (fun x hx ↦ (hpos_g x hx).isUnit) hbdd_inv hC₀ i j

/-- Inverse chart metric coefficient `(g_a(x)⁻¹)_{p, q}` as an element of
`HolderSpace α (chartBall A a) ℂ`. -/
def chartMetricInvHolder [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
    (A : AyHolAtlas E M n) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) (a : Fin A.N) (p q : Fin n) :
    HolderSpace α (chartBall A a) ℂ :=
  let hdata := chartMetricInv_bounds_and_holder A hσ hφ hα1 a (R := (9 / 8) * A.r a)
    (by linarith [A.hr a]) (by linarith [A.hr a])
  let hhol := hdata.choose_spec.choose_spec.choose_spec.2.2.2 p q
  holderSpaceOfHolderOnWith (isCompact_closedBall _ _) (hhol.continuousOn hα) hhol

@[simp]
theorem chartMetricInvHolder_apply [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
    (A : AyHolAtlas E M n) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) (a : Fin A.N) (p q : Fin n)
    (x : chartBall A a) :
    chartMetricInvHolder A hσ hφ hα hα1 a p q x =
      (chartHermitian A.b (σ.perturbedForm φ) (A.p a) ((realifyComplex n).symm x.1))⁻¹ p q :=
  holderSpaceOfHolderOnWith_apply _ _ _ x

/-- Single-chart linearized complex Monge–Ampère continuous linear map. -/
def linearizedChartCLM [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
    (A : AyHolAtlas E M n) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) (lam : ℝ) (a : Fin A.N) :
    AtlasHolder2 A α →L[ℝ] HolderSpace α (chartBall A a) ℝ :=
  (∑ p : Fin n, ∑ q : Fin n,
    (HolderSpace.compLeftL Complex.reCLM).comp
      ((ContinuousLinearMap.mul ℝ (HolderSpace α (chartBall A a) ℂ)
        (chartMetricInvHolder A hσ hφ hα hα1 a p q)).comp
          ((2 : ℝ) • leviEntryCLM A α a q p))) -
  lam • (((ContinuousLinearMap.proj (R := ℝ) a).comp
    (atlasHolder0Submodule A α).subtypeL).comp (toAtlasHolder0 A α))

private theorem linearizedTerm_apply {X U : Type*} [MetricSpace X] {α : ℝ≥0}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (g : HolderSpace α X ℂ) (L : U →L[ℝ] HolderSpace α X ℂ) (u : U) (x : X) :
    ((HolderSpace.compLeftL Complex.reCLM).comp
      ((ContinuousLinearMap.mul ℝ (HolderSpace α X ℂ) g).comp ((2 : ℝ) • L))) u x =
      (g x * ((2 : ℝ) • L u x)).re := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    HolderSpace.compLeftL_apply, ContinuousLinearMap.mul_apply', HolderSpace.mul_apply]
  rfl

/-- Explicit pointwise expansion of `linearizedChartCLM` in terms of `leviEntryMap`. -/
theorem linearizedChartCLM_eval [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
    (A : AyHolAtlas E M n) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) (lam : ℝ) (a : Fin A.N)
    (u : AtlasHolder2 A α) (x : chartBall A a) :
    linearizedChartCLM A hσ hφ hα hα1 lam a u x =
      (∑ p : Fin n, ∑ q : Fin n,
        (chartMetricInvHolder A hσ hφ hα hα1 a p q x *
          ((2 : ℝ) • leviEntryCLM A α a q p u x)).re) -
      lam * (u.1 a).1 x := by
  dsimp only [linearizedChartCLM]
  rw [sub_apply, HolderSpace.sub_apply]
  congr 1
  · rw [sum_apply, HolderSpace.sum_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [sum_apply, HolderSpace.sum_apply]
    refine Finset.sum_congr rfl fun q _ ↦
      linearizedTerm_apply (chartMetricInvHolder A hσ hφ hα hα1 a p q)
        (leviEntryCLM A α a q p) u x
  · rw [smul_apply, HolderSpace.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, ContinuousLinearMap.proj_apply,
      toAtlasHolder0_apply, smul_eq_mul]

theorem linearizedChartCLM_apply [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
    (A : AyHolAtlas E M n) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) (lam : ℝ) (a : Fin A.N)
    (u : AtlasHolder2 A α) (x : chartBall A a) :
    linearizedChartCLM A hσ hφ hα hα1 lam a u x =
      (((chartHermitian A.b (σ.perturbedForm φ) (A.p a) ((realifyComplex n).symm x.1))⁻¹ *
        ((2 : ℂ) • realifyLeviMatrix (evalM2 u ∘ chartMap A a) x.1)).trace).re -
      lam * (u.1 a).1 x := by
  rw [linearizedChartCLM_eval]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.re_sum, chartMetricInvHolder_apply, leviEntryCLM_apply, Complex.real_smul]
  norm_cast

/-- The linearized complex Monge–Ampère operator on atlas Hölder spaces. -/
def linearizedMAOp [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
    (A : AyHolAtlas E M n) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) (lam : ℝ) :
    AtlasHolder2 A α →L[ℝ] AtlasHolder0 A α :=
  (ContinuousLinearMap.pi fun a : Fin A.N ↦
    linearizedChartCLM A hσ hφ hα hα1 lam a).codRestrict
    (atlasHolder0Submodule A α) fun u ↦ by
      rw [mem_atlasHolder0Submodule_iff]
      intro a₁ a₂ x₁ x₂ hov
      simp only [ContinuousLinearMap.pi_apply, linearizedChartCLM_apply]
      have hσ_φ : (σ.perturbedForm φ).IsKahlerForm E := (hσ.isKahler_perturbedForm_iff φ).mpr hφ
      have hx₁_big : x₁.1 ∈ chartBigBall A a₁ := chartBall_subset_bigBall A a₁ x₁.2
      have hx₂_big : x₂.1 ∈ chartBigBall A a₂ := chartBall_subset_bigBall A a₂ x₂.2
      obtain ⟨T, hT, hg_ov, hL_ov⟩ :=
        chartHermitian_and_levi_overlap A a₁ a₂ hx₁_big hx₂_big hov
      have hg_eq := hg_ov (σ.perturbedForm φ) hσ_φ.invariant
      have hL_eq := hL_ov (evalM2 u)
        ((contDiffOn_bigBall_evalM2 u a₂).contDiffAt (isOpen_ball.mem_nhds hx₂_big))
      have hg₂_unit : IsUnit (chartHermitian A.b (σ.perturbedForm φ) (A.p a₂)
          ((realifyComplex n).symm x₂.1)) :=
        (posDef_chartHermitian A.b hσ_φ (A.p a₂)
          (mem_target_of_mem_bigBall A a₂ hx₂_big)).isUnit
      rw [trace_inv_mul_conj_eq hT hg₂_unit hg_eq hL_eq,
        ((mem_atlasHolder2Submodule_iff A α u.1).mp u.2).1 a₁ a₂ x₁ x₂ hov]

@[simp]
theorem linearizedMAOp_apply [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
    (A : AyHolAtlas E M n) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) (lam : ℝ)
    (u : AtlasHolder2 A α) (a : Fin A.N) :
    (linearizedMAOp A hσ hφ hα hα1 lam u).1 a =
      linearizedChartCLM A hσ hφ hα hα1 lam a u := by
  dsimp only [linearizedMAOp]
  rfl

/-- Pointwise chart formula for `evalM0 (linearizedMAOp ... u)` on all of `chartBigBall A a`. -/
theorem evalM0_linearizedMAOp_chartBigBall [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
    {n : ℕ} (A : AyHolAtlas E M n) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) (lam : ℝ)
    (u : AtlasHolder2 A α) (a : Fin A.N)
    {x : EuclideanSpace ℝ (Fin (2 * n))} (hx : x ∈ chartBigBall A a) :
    evalM0 (linearizedMAOp A hσ hφ hα hα1 lam u) (chartMap A a x) =
      (((chartHermitian A.b (σ.perturbedForm φ) (A.p a) ((realifyComplex n).symm x))⁻¹ *
        ((2 : ℂ) • realifyLeviMatrix (evalM2 u ∘ chartMap A a) x)).trace).re -
      lam * evalM2 u (chartMap A a x) := by
  have hσ_φ : (σ.perturbedForm φ).IsKahlerForm E := (hσ.isKahler_perturbedForm_iff φ).mpr hφ
  obtain ⟨a₃, y₃, hy₃_ball, hy₃_eq⟩ := A.hcov (chartMap A a x)
  have hy₃_cl : y₃ ∈ chartBall A a₃ :=
    ball_subset_closedBall (ball_subset_ball (by linarith [A.hr a₃]) hy₃_ball)
  have hy₃_big : y₃ ∈ chartBigBall A a₃ := chartBall_subset_bigBall A a₃ hy₃_cl
  rw [← hy₃_eq, evalM0_chartMap _ a₃ ⟨y₃, hy₃_cl⟩, linearizedMAOp_apply,
    linearizedChartCLM_apply, ← evalM2_chartMap u a₃ ⟨y₃, hy₃_cl⟩]
  obtain ⟨T, hT, hg_ov, hL_ov⟩ :=
    chartHermitian_and_levi_overlap A a₃ a hy₃_big hx hy₃_eq
  have hg_eq := hg_ov (σ.perturbedForm φ) hσ_φ.invariant
  have hL_eq := hL_ov (evalM2 u)
    ((contDiffOn_bigBall_evalM2 u a).contDiffAt (isOpen_ball.mem_nhds hx))
  have hg_unit : IsUnit (chartHermitian A.b (σ.perturbedForm φ) (A.p a)
      ((realifyComplex n).symm x)) :=
    (posDef_chartHermitian A.b hσ_φ (A.p a) (mem_target_of_mem_bigBall A a hx)).isUnit
  rw [trace_inv_mul_conj_eq hT hg_unit hg_eq hL_eq]

/-- On smooth functions `ofSmooth2 A hα1 ψ`, `linearizedMAOp` agrees everywhere on `M` with the
intrinsic linearized complex Monge–Ampère operator. -/
theorem evalM0_linearizedMAOp_ofSmooth2 [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
    {n : ℕ} (A : AyHolAtlas E M n) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) (lam : ℝ)
    (ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (q : M) :
    evalM0 (linearizedMAOp A hσ hφ hα hα1 lam (ofSmooth2 A hα1 ψ)) q =
      (((twoFormMatrix A.b (smoothTwoFormAt (σ.perturbedForm φ) q))⁻¹ *
        ((2 : ℂ) • manifoldLeviMatrix A.b ψ q)).trace).re - lam * ψ q := by
  have hσ_φ : (σ.perturbedForm φ).IsKahlerForm E := (hσ.isKahler_perturbedForm_iff φ).mpr hφ
  obtain ⟨a, y, hy_ball, rfl⟩ := A.hcov q
  have hy_big : y ∈ chartBigBall A a :=
    ball_subset_ball (by linarith [A.hr a]) hy_ball
  rw [evalM0_linearizedMAOp_chartBigBall A hσ hφ hα hα1 lam _ a hy_big,
    evalM2_ofSmooth2]
  have heq_f : evalM2 (ofSmooth2 A hα1 ψ) ∘ chartMap A a = fun x ↦ ψ (chartMap A a x) := by
    funext x; exact evalM2_ofSmooth2 A hα1 ψ (chartMap A a x)
  rw [heq_f]
  obtain ⟨P, hP, hg_eq, hL_eq⟩ :=
    chartHermitian_and_manifoldLevi_eq_conjTranspose_mul A.b (A.p a)
      (mem_target_of_mem_bigBall A a hy_big)
  have hg_unit : IsUnit (twoFormMatrix A.b
      (smoothTwoFormAt (σ.perturbedForm φ) (chartMap A a y))) :=
    (posDef_twoFormMatrix_of_isKahler A.b hσ_φ (chartMap A a y)).isUnit
  have hL_y : realifyLeviMatrix (fun x ↦ ψ (chartMap A a x)) y =
      Pᴴ * manifoldLeviMatrix A.b ψ (chartMap A a y) * P := by
    simpa [ContinuousLinearEquiv.apply_symm_apply] using hL_eq ψ
  rw [trace_inv_mul_conj_eq hP hg_unit (hg_eq (σ.perturbedForm φ) hσ_φ.invariant) hL_y]

/-! ### Section 2: Global `C⁰` Maximum Principle -/

/-- Pointwise evaluation `evalM0 f : M → ℝ` is continuous on `M`. -/
theorem continuous_evalM0 [FiniteDimensional ℂ E] {n : ℕ}
    {A : AyHolAtlas E M n} {α : ℝ≥0} (f : AtlasHolder0 A α) :
    Continuous (evalM0 f) := by
  rw [continuous_iff_continuousAt]
  intro q
  obtain ⟨a, y, hy, rfl⟩ := A.hcov q
  have hRa : 0 < (9 / 8) * A.r a := by linarith [A.hr a]
  let U : Set M := chartMap A a '' ball 0 (A.r a)
  have hU_sub : ball (0 : EuclideanSpace ℝ (Fin (2 * n))) (A.r a) ⊆
      closedBall 0 (4 * A.r a) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [A.hr a]))
  have hU_open : IsOpen U := isOpen_image_chartMap A a isOpen_ball hU_sub
  have hqU : chartMap A a y ∈ U := ⟨y, hy, rfl⟩
  let g : M → ℝ := fun z ↦ f.1 a (radialRetract hRa (chartInv A a z))
  have hg_cont : ContinuousAt g (chartMap A a y) := by
    have hsrc : chartMap A a y ∈ (chartAt E (A.p a)).source := by
      change chartPoint A.b (A.p a) ((realifyComplex n).symm y) ∈ (chartAt E (A.p a)).source
      rw [chartPoint_def]
      exact (chartAt E (A.p a)).map_target (A.hmem a y (hU_sub hy))
    have hinv_cont : ContinuousAt (chartInv A a) (chartMap A a y) :=
      (continuousOn_chartInv A a).continuousAt ((chartAt E (A.p a)).open_source.mem_nhds hsrc)
    exact ((f.1 a).continuous.comp (continuous_radialRetract hRa)).continuousAt.comp hinv_cont
  refine hg_cont.congr ?_
  filter_upwards [hU_open.mem_nhds hqU] with z hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hw_cl : w ∈ chartBall A a :=
    ball_subset_closedBall (ball_subset_ball (by linarith [A.hr a]) hw)
  have hret : radialRetract hRa (chartInv A a (chartMap A a w)) = ⟨w, hw_cl⟩ := by
    apply Subtype.ext
    rw [chartInv_chartMap A a (hU_sub hw), radialRetract_of_mem hRa hw_cl]
  dsimp only [g]
  rw [hret]
  exact (evalM0_chartMap f a ⟨w, hw_cl⟩).symm

/-- `evalM2 u` agrees with `evalM0 (toAtlasHolder0 A α u)` at every point of `M`. -/
theorem evalM0_toAtlasHolder0_eq {n : ℕ} {A : AyHolAtlas E M n} {α : ℝ≥0}
    (u : AtlasHolder2 A α) (q : M) :
    evalM0 (toAtlasHolder0 A α u) q = evalM2 u q := by
  obtain ⟨a, y, hy, rfl⟩ := A.hcov q
  have hy' : y ∈ chartBall A a :=
    ball_subset_closedBall (ball_subset_ball (by linarith [A.hr a]) hy)
  change evalM0 (toAtlasHolder0 A α u) (chartMap A a (⟨y, hy'⟩ : chartBall A a).1) =
    evalM2 u (chartMap A a (⟨y, hy'⟩ : chartBall A a).1)
  rw [evalM0_chartMap, toAtlasHolder0_apply, evalM2_chartMap]

/-- Pointwise evaluation `evalM2 u : M → ℝ` is continuous on `M`. -/
theorem continuous_evalM2 [FiniteDimensional ℂ E] {n : ℕ}
    {A : AyHolAtlas E M n} {α : ℝ≥0} (u : AtlasHolder2 A α) :
    Continuous (evalM2 u) := by
  have heq : evalM2 u = evalM0 (toAtlasHolder0 A α u) :=
    funext fun q ↦ (evalM0_toAtlasHolder0_eq u q).symm
  rw [heq]
  exact continuous_evalM0 (toAtlasHolder0 A α u)

/-- If `G` is positive definite and `B` has nonpositive Hermitian quadratic form, then
`Re tr(G⁻¹ * B) ≤ 0`. -/
private theorem re_trace_inv_mul_nonpos_of_quad_nonpos {n : ℕ}
    {G B : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    (hB : ∀ v : Fin n → ℂ, (star v ⬝ᵥ (B *ᵥ v)).re ≤ 0) :
    ((G⁻¹ * B).trace).re ≤ 0 := by
  let S := posDefInvSqrt hG
  have hSsq : S * S = G⁻¹ := posDefInvSqrt_sq hG
  have hSh : Sᴴ = S := (isHermitian_posDefInvSqrt hG).eq
  have htr : (G⁻¹ * B).trace = (Sᴴ * B * S).trace := by
    rw [← hSsq, Matrix.mul_assoc, Matrix.trace_mul_comm S (S * B), hSh]
  rw [htr, Matrix.trace, Complex.re_sum]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  let v : Fin n → ℂ := S *ᵥ Pi.single i (1 : ℂ)
  have hdiag : (Sᴴ * B * S) i i = star v ⬝ᵥ (B *ᵥ v) := by
    have h1 : star v ⬝ᵥ (B *ᵥ v) =
        star (Pi.single i (1 : ℂ)) ⬝ᵥ ((Sᴴ * B * S) *ᵥ Pi.single i (1 : ℂ)) := by
      dsimp only [v]
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    rw [Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same, star_one, one_mul]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  change ((Sᴴ * B * S) i i).re ≤ 0
  rw [hdiag]
  exact hB v

/-- Global `C⁰` maximum principle for `linearizedMAOp`. -/
theorem abs_evalM2_le_of_linearizedMAOp [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
    [CompactSpace M] {n : ℕ} (A : AyHolAtlas E M n) {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahlerForm E) {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ : φ ∈ σ.kahlerPotentials)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {lam : ℝ} (hlam : 0 < lam)
    (u : AtlasHolder2 A α) (q : M) :
    |evalM2 u q| ≤ lam⁻¹ * ‖linearizedMAOp A hσ hφ hα hα1 lam u‖ := by
  have hupper (w : AtlasHolder2 A α) (p : M) :
      evalM2 w p ≤ lam⁻¹ * ‖linearizedMAOp A hσ hφ hα hα1 lam w‖ := by
    have hσ_φ : (σ.perturbedForm φ).IsKahlerForm E := (hσ.isKahler_perturbedForm_iff φ).mpr hφ
    obtain ⟨q₀, -, hq₀_max⟩ :=
      isCompact_univ.exists_isMaxOn ⟨p, mem_univ p⟩ (continuous_evalM2 w).continuousOn
    obtain ⟨a, y, hy_ball, hy_eq⟩ := A.hcov q₀
    have hy_big : y ∈ chartBigBall A a := ball_subset_ball (by linarith [A.hr a]) hy_ball
    let v : (Fin n → ℂ) → ℝ := (evalM2 w ∘ chartMap A a) ∘ realifyComplex n
    let z₀ : Fin n → ℂ := (realifyComplex n).symm y
    have hv_cd : ContDiffAt ℝ 2 v z₀ := by
      have h1 := (contDiffOn_bigBall_evalM2 w a).contDiffAt (isOpen_ball.mem_nhds hy_big)
      have h2 : ContDiffAt ℝ 2 (evalM2 w ∘ chartMap A a) (realifyComplex n z₀) := by
        simpa [z₀] using h1
      exact h2.comp z₀ (realifyComplex n).contDiff.contDiffAt
    have hv_max : IsLocalMax v z₀ :=
      Filter.Eventually.of_forall fun z ↦ by
        have hpt : v z₀ = evalM2 w q₀ := by
          simp [v, z₀, Function.comp_apply, hy_eq]
        rw [hpt]
        exact hq₀_max (mem_univ _)
    have hL_quad (γ : Fin n → ℂ) :
        (star γ ⬝ᵥ (realifyLeviMatrix (evalM2 w ∘ chartMap A a) y *ᵥ γ)).re ≤ 0 := by
      rw [realifyLeviMatrix_def]
      let b₀ := Pi.basisFun ℂ (Fin n)
      have hγ_eq : γ = ∑ i : Fin n, γ i • b₀ i := by
        ext j; simp [b₀, Finset.sum_apply, Pi.basisFun_apply, Pi.single_apply]
      have hquad :
          star γ ⬝ᵥ (leviMatrix b₀ v z₀ *ᵥ γ) = TauCeti.leviForm v z₀ γ γ := by
        calc star γ ⬝ᵥ (leviMatrix b₀ v z₀ *ᵥ γ)
            = ∑ i : Fin n, star (γ i) *
                ∑ j : Fin n, TauCeti.leviForm v z₀ (b₀ i) (b₀ j) * γ j := by
                simp only [dotProduct, Matrix.mulVec, leviMatrix_apply, Pi.star_apply]
          _ = ∑ i : Fin n, ∑ j : Fin n,
                starRingEnd ℂ (γ i) * (γ j * TauCeti.leviForm v z₀ (b₀ i) (b₀ j)) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [RCLike.star_def]; ring
          _ = ∑ i : Fin n,
                TauCeti.leviForm v z₀ (γ i • b₀ i) (∑ j : Fin n, γ j • b₀ j) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_sum]
                simp only [map_smul, smul_eq_mul, Finset.mul_sum]
          _ = TauCeti.leviForm v z₀
                (∑ i : Fin n, γ i • b₀ i) (∑ j : Fin n, γ j • b₀ j) := by
                rw [map_sum (TauCeti.leviForm v z₀), LinearMap.sum_apply]
          _ = TauCeti.leviForm v z₀ γ γ := by rw [← hγ_eq]
      change (star γ ⬝ᵥ (leviMatrix b₀ v z₀ *ᵥ γ)).re ≤ 0
      rw [hquad]
      exact TauCeti.re_leviForm_nonpos_of_isLocalMax hv_cd hv_max γ
    have hg_pos : (chartHermitian A.b (σ.perturbedForm φ) (A.p a)
        ((realifyComplex n).symm y)).PosDef :=
      posDef_chartHermitian A.b hσ_φ (A.p a) (mem_target_of_mem_bigBall A a hy_big)
    have htr_nonpos :
        (((chartHermitian A.b (σ.perturbedForm φ) (A.p a) ((realifyComplex n).symm y))⁻¹ *
          ((2 : ℂ) • realifyLeviMatrix (evalM2 w ∘ chartMap A a) y)).trace).re ≤ 0 := by
      rw [Matrix.mul_smul, Matrix.trace_smul]
      have hre : (((2 : ℂ) • ((chartHermitian A.b (σ.perturbedForm φ) (A.p a)
          ((realifyComplex n).symm y))⁻¹ *
          realifyLeviMatrix (evalM2 w ∘ chartMap A a) y).trace)).re =
          2 * (((chartHermitian A.b (σ.perturbedForm φ) (A.p a)
          ((realifyComplex n).symm y))⁻¹ *
          realifyLeviMatrix (evalM2 w ∘ chartMap A a) y).trace).re := by
        simp [smul_eq_mul]
      rw [hre]
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (re_trace_inv_mul_nonpos_of_quad_nonpos hg_pos hL_quad)
    have heval := evalM0_linearizedMAOp_chartBigBall A hσ hφ hα hα1 lam w a hy_big
    have hy_map : chartMap A a y = q₀ := hy_eq
    rw [hy_map] at heval
    have habs := abs_evalM0_le (linearizedMAOp A hσ hφ hα hα1 lam w) q₀
    have hlo : -‖linearizedMAOp A hσ hφ hα hα1 lam w‖ ≤
        evalM0 (linearizedMAOp A hσ hφ hα hα1 lam w) q₀ := (abs_le.mp habs).1
    have hlam_le :
        lam * evalM2 w q₀ ≤ ‖linearizedMAOp A hσ hφ hα hα1 lam w‖ := by linarith
    have hq₀_le : evalM2 w q₀ ≤ lam⁻¹ * ‖linearizedMAOp A hσ hφ hα hα1 lam w‖ := by
      rw [inv_mul_eq_div, le_div_iff₀ hlam]
      linarith
    exact (hq₀_max (mem_univ p)).trans hq₀_le
  rw [abs_le]
  refine ⟨?_, hupper u q⟩
  have hneg := hupper (-u) q
  have hev_neg : evalM2 (-u) q = -evalM2 u q := by
    obtain ⟨a, y, hy, rfl⟩ := A.hcov q
    have hy' : y ∈ chartBall A a :=
      ball_subset_closedBall (ball_subset_ball (by linarith [A.hr a]) hy)
    rw [evalM2_chartMap (-u) a ⟨y, hy'⟩, evalM2_chartMap u a ⟨y, hy'⟩]
    rfl
  rw [hev_neg, map_neg, norm_neg] at hneg
  linarith

/-! ### Section 3: Global Schauder A Priori Estimate -/

/-- Infimal `α`-Hölder constant of `f` on `s`. -/
private def minHolderConst {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (α : ℝ≥0) (f : X → Y) (s : Set X) : ℝ≥0 :=
  sInf {C : ℝ≥0 | HolderOnWith C α f s}

private theorem minHolderConst_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {α C : ℝ≥0} {f : X → Y} {s : Set X} (h : HolderOnWith C α f s) :
    minHolderConst α f s ≤ C :=
  csInf_le (OrderBot.bddBelow _) h

private theorem holderOnWith_minHolderConst {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {α : ℝ≥0} {f : X → Y} {s : Set X}
    (hne : ∃ C : ℝ≥0, HolderOnWith C α f s) :
    HolderOnWith (minHolderConst α f s) α f s := by
  rw [holderOnWith_iff_dist_le]
  intro x hx y hy
  by_cases hpow : dist x y ^ (α : ℝ) = 0
  · obtain ⟨C, hC⟩ := hne
    have h0 := (holderOnWith_iff_dist_le.mp hC) x hx y hy
    rw [hpow, mul_zero] at h0 ⊢
    exact h0
  · have hpow_pos : 0 < dist x y ^ (α : ℝ) :=
      lt_of_le_of_ne (Real.rpow_nonneg dist_nonneg _) (Ne.symm hpow)
    let q : ℝ≥0 := (dist (f x) (f y) / dist x y ^ (α : ℝ)).toNNReal
    have hq_le : q ≤ minHolderConst α f s := by
      refine le_csInf hne fun C hC ↦ ?_
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
      rw [div_le_iff₀ hpow_pos]
      exact (holderOnWith_iff_dist_le.mp hC) x hx y hy
    have hq_real : dist (f x) (f y) / dist x y ^ (α : ℝ) ≤ (minHolderConst α f s : ℝ) := by
      have h := NNReal.coe_le_coe.mpr hq_le
      rwa [Real.coe_toNNReal _ (by positivity)] at h
    exact (div_le_iff₀ hpow_pos).mp hq_real

/-- Auxiliary Lipschitz-to-Hölder bound on a closed ball `closedBall 0 R`. -/
private theorem holderOnWith_of_fderiv_bound_closedBall {V₀ Y : Type*}
    [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {α : ℝ≥0} (hα1 : α ≤ 1) {R M : ℝ} (hR : 0 < R) (hM0 : 0 ≤ M)
    {U : Set V₀} (hU : IsOpen U) (hsub : closedBall (0 : V₀) R ⊆ U)
    {f : V₀ → Y} (hf : ContDiffOn ℝ 1 f U)
    (hfd : ∀ x ∈ closedBall (0 : V₀) R, ‖fderiv ℝ f x‖ ≤ M) :
    HolderOnWith (M.toNNReal * ((2 * R) ^ (1 - (α : ℝ))).toNNReal) α f
      (closedBall (0 : V₀) R) := by
  have hlip : LipschitzOnWith M.toNNReal f (closedBall (0 : V₀) R) :=
    (convex_closedBall (0 : V₀) R).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx ↦ (hf.contDiffAt (hU.mem_nhds (hsub hx))).differentiableAt (by norm_num))
      (fun x hx ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hM0]
        exact hfd x hx)
  rw [holderOnWith_iff_dist_le]
  intro x hx y hy
  have hdist_le : dist x y ≤ 2 * R := by
    calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle x 0 y
      _ = dist x 0 + dist y 0 := by rw [dist_comm 0 y]
      _ ≤ R + R := add_le_add (mem_closedBall.mp hx) (mem_closedBall.mp hy)
      _ = 2 * R := by ring
  have hdiff_nn : (0 : ℝ) ≤ 1 - (α : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hα1)
  have hpow_nn : (0 : ℝ) ≤ (2 * R) ^ (1 - (α : ℝ)) := by positivity
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hM0, Real.coe_toNNReal _ hpow_nn]
  by_cases hxy : dist x y = 0
  · have hEq : x = y := dist_eq_zero.mp hxy
    subst hEq; simp only [dist_self]; positivity
  · have hxy_pos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hxy)
    have hsplit : dist x y = dist x y ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by
      rw [← Real.rpow_add hxy_pos, sub_add_cancel, Real.rpow_one]
    calc dist (f x) (f y) ≤ (M.toNNReal : ℝ) * dist x y := hlip.dist_le_mul x hx y hy
      _ = M * (dist x y ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ)) := by
            rw [Real.coe_toNNReal _ hM0]; conv_lhs => rw [hsplit]
      _ = M * dist x y ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by ring
      _ ≤ M * (2 * R) ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by gcongr

/-- Entrywise `α`-Hölder regularity of `realifyHermitian ∘ gInv` from entrywise regularity of
`gInv`. -/
private theorem holderOnWith_realifyHermitian {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    {s : Set X} {α Cg : ℝ≥0} {G : X → Matrix (Fin n) (Fin n) ℂ}
    (hhol : ∀ p q, HolderOnWith Cg α (fun x ↦ G x p q) s) (i j : Fin (2 * n)) :
    HolderOnWith Cg α (fun x ↦ realifyHermitian (G x) i j) s := by
  rw [holderOnWith_iff_dist_le]
  intro x hx y hy
  have h_ent (p q : Fin n) : ‖G x p q - G y p q‖ ≤ (Cg : ℝ) * dist x y ^ (α : ℝ) := by
    simpa [dist_eq_norm] using (holderOnWith_iff_dist_le.mp (hhol p q)) x hx y hy
  by_cases hi : i.1 < n <;> by_cases hj : j.1 < n
  · have hi_eq : i = realIdx ⟨i.1, hi⟩ := Fin.ext (by simp [realIdx_val])
    have hj_eq : j = realIdx ⟨j.1, hj⟩ := Fin.ext (by simp [realIdx_val])
    rw [hi_eq, hj_eq, realifyHermitian_real_real, realifyHermitian_real_real, Real.dist_eq,
      ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (h_ent ⟨i.1, hi⟩ ⟨j.1, hj⟩)
  · have hi_eq : i = realIdx ⟨i.1, hi⟩ := Fin.ext (by simp [realIdx_val])
    have hj_eq : j = imagIdx ⟨j.1 - n, by omega⟩ := Fin.ext (by simp [imagIdx_val]; omega)
    rw [hi_eq, hj_eq, realifyHermitian_real_imag, realifyHermitian_real_imag, Real.dist_eq]
    have hneg : -(G x ⟨i.1, hi⟩ ⟨j.1 - n, by omega⟩).im -
        -(G y ⟨i.1, hi⟩ ⟨j.1 - n, by omega⟩).im =
        -((G x ⟨i.1, hi⟩ ⟨j.1 - n, by omega⟩ -
          G y ⟨i.1, hi⟩ ⟨j.1 - n, by omega⟩).im) := by
      simp only [Complex.sub_im]; ring
    rw [hneg, abs_neg]
    exact (Complex.abs_im_le_norm _).trans (h_ent ⟨i.1, hi⟩ ⟨j.1 - n, by omega⟩)
  · have hi_eq : i = imagIdx ⟨i.1 - n, by omega⟩ := Fin.ext (by simp [imagIdx_val]; omega)
    have hj_eq : j = realIdx ⟨j.1, hj⟩ := Fin.ext (by simp [realIdx_val])
    rw [hi_eq, hj_eq, realifyHermitian_imag_real, realifyHermitian_imag_real, Real.dist_eq,
      ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (h_ent ⟨i.1 - n, by omega⟩ ⟨j.1, hj⟩)
  · have hi_eq : i = imagIdx ⟨i.1 - n, by omega⟩ := Fin.ext (by simp [imagIdx_val]; omega)
    have hj_eq : j = imagIdx ⟨j.1 - n, by omega⟩ := Fin.ext (by simp [imagIdx_val]; omega)
    rw [hi_eq, hj_eq, realifyHermitian_imag_imag, realifyHermitian_imag_imag, Real.dist_eq,
      ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (h_ent ⟨i.1 - n, by omega⟩ ⟨j.1 - n, by omega⟩)

/-- Hölder bound on the second-order realified elliptic operator applied to
`evalM2 u ∘ chartMap A a` on `ball 0 (3 * A.r a)`. -/
private theorem chart_schauder_rhs_holder [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
    {n : ℕ} (A : AyHolAtlas E M n) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials)
    {α : ℝ≥0} (hα : 0 < α) (hα_le : α ≤ 1) {lam : ℝ} (hlam : 0 < lam) (a : Fin A.N)
    {C_0 : ℝ≥0}
    (hC_0 : ∀ f : AtlasHolder0 A α,
      HolderOnWith (C_0 * ‖f‖₊) α (evalM0 f ∘ chartMap A a) (closedBall 0 (3 * A.r a)))
    (u : AtlasHolder2 A α) :
    let f := linearizedMAOp A hσ hφ hα hα_le lam u
    let gInv : EuclideanSpace ℝ (Fin (2 * n)) → Matrix (Fin n) (Fin n) ℂ :=
      fun x ↦ (chartHermitian A.b (σ.perturbedForm φ) (A.p a) ((realifyComplex n).symm x))⁻¹
    HolderOnWith (2 * C_0 * ‖f‖₊ + 2 * lam.toNNReal * C_0 * ‖toAtlasHolder0 A α u‖₊) α
      (fun x ↦ ∑ i : Fin (2 * n), ∑ j : Fin (2 * n),
        realifyHermitian (gInv x) i j • fderiv ℝ (fderiv ℝ (evalM2 u ∘ chartMap A a)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      (ball 0 (3 * A.r a)) := by
  intro f gInv
  have hrhs_eq : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (2 * n))) (3 * A.r a),
      (∑ i : Fin (2 * n), ∑ j : Fin (2 * n),
        realifyHermitian (gInv x) i j • fderiv ℝ (fderiv ℝ (evalM2 u ∘ chartMap A a)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
      (2 : ℝ) * (evalM0 f ∘ chartMap A a) x +
        (2 * lam) * (evalM0 (toAtlasHolder0 A α u) ∘ chartMap A a) x := by
    intro x hx
    have hx_big : x ∈ chartBigBall A a :=
      ball_subset_ball (by linarith [A.hr a]) hx
    have hcd_x := (contDiffOn_bigBall_evalM2 u a).contDiffAt (isOpen_ball.mem_nhds hx_big)
    have hsum :=
      sum_realifyHermitian_fderiv_fderiv_eq_four_trace_realifyLeviMatrix (gInv x) hcd_x
    have hev := evalM0_linearizedMAOp_chartBigBall A hσ hφ hα hα_le lam u a hx_big
    have hre2 :
        (((gInv x) * ((2 : ℂ) • realifyLeviMatrix (evalM2 u ∘ chartMap A a) x)).trace).re =
        2 * (((gInv x) * realifyLeviMatrix (evalM2 u ∘ chartMap A a) x).trace).re := by
      rw [Matrix.mul_smul, Matrix.trace_smul]; simp [smul_eq_mul]
    simp only [smul_eq_mul, Function.comp_apply, evalM0_toAtlasHolder0_eq]
    rw [hsum]
    change evalM0 f (chartMap A a x) =
      (((gInv x) * ((2 : ℂ) • realifyLeviMatrix (evalM2 u ∘ chartMap A a) x)).trace).re -
        lam * evalM2 u (chartMap A a x) at hev
    rw [hre2] at hev
    linarith
  have hf_hol : HolderOnWith (2 * C_0 * ‖f‖₊) α
      (fun x ↦ (2 : ℝ) * (evalM0 f ∘ chartMap A a) x) (ball 0 (3 * A.r a)) := by
    rw [holderOnWith_iff_dist_le]
    intro x hx y hy
    have h := (holderOnWith_iff_dist_le.mp (hC_0 f)) x
      (ball_subset_closedBall hx) y (ball_subset_closedBall hy)
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [Real.dist_eq] at h
    have hmul : 2 * |(evalM0 f ∘ chartMap A a) x - (evalM0 f ∘ chartMap A a) y| ≤
        2 * (((C_0 * ‖f‖₊ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ)) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    refine hmul.trans_eq ?_; push_cast; ring
  have hu_hol : HolderOnWith (2 * lam.toNNReal * C_0 * ‖toAtlasHolder0 A α u‖₊) α
      (fun x ↦ (2 * lam) * (evalM0 (toAtlasHolder0 A α u) ∘ chartMap A a) x)
      (ball 0 (3 * A.r a)) := by
    rw [holderOnWith_iff_dist_le]
    intro x hx y hy
    have h := (holderOnWith_iff_dist_le.mp (hC_0 (toAtlasHolder0 A α u))) x
      (ball_subset_closedBall hx) y (ball_subset_closedBall hy)
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * lam)]
    rw [Real.dist_eq] at h
    have hmul : (2 * lam) * |(evalM0 (toAtlasHolder0 A α u) ∘ chartMap A a) x -
          (evalM0 (toAtlasHolder0 A α u) ∘ chartMap A a) y| ≤
        (2 * lam) *
          (((C_0 * ‖toAtlasHolder0 A α u‖₊ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    refine hmul.trans_eq ?_; push_cast; rw [Real.coe_toNNReal lam hlam.le]; ring
  have hsum_hol := hf_hol.add hu_hol
  rw [holderOnWith_iff_dist_le] at hsum_hol ⊢
  intro x hx y hy
  exact le_of_eq_of_le (congrArg₂ dist (hrhs_eq x hx) (hrhs_eq y hy)) (hsum_hol x hx y hy)

/-- Single-chart Schauder `C^{2, α}` estimate for `linearizedMAOp` on
`closedBall 0 ((3 / 2) * A.r a)`. -/
private theorem chart_schauder_bound [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
    [CompactSpace M] {n : ℕ} (hn1 : 1 ≤ n) (A : AyHolAtlas E M n)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ} (hlam : 0 < lam) (a : Fin A.N) :
    ∃ (C_S : ℝ) (C_0 : ℝ≥0), 0 ≤ C_S ∧
      ∀ u : AtlasHolder2 A α,
        let f := linearizedMAOp A hσ hφ hα hα1.le lam u
        (minHolderConst α (iteratedFDeriv ℝ 2 (evalM2 u ∘ chartMap A a))
          (closedBall 0 ((3 / 2) * A.r a)) : ℝ) ≤
          C_S * (((3 / 2) * A.r a) ^ (-(2 + (α : ℝ))) * (lam⁻¹ * ‖f‖) +
            (2 * (C_0 : ℝ) * ‖f‖ + 2 * lam * (C_0 : ℝ) * ‖toAtlasHolder0 A α u‖)) := by
  have hα_le : α ≤ 1 := hα1.le
  obtain ⟨C_0, hC_0⟩ := exists_holderOnWith_chartMap_evalM0 A α a (R := 3 * A.r a)
    (by linarith [A.hr a]) (by linarith [A.hr a])
  obtain ⟨lamG, LamG, Cg, hlamG, hlamLamG, hquadG, hholG⟩ :=
    chartMetricInv_bounds_and_holder A hσ hφ hα_le a (R := 3 * A.r a)
      (by linarith [A.hr a]) (by linarith [A.hr a])
  let gInv : EuclideanSpace ℝ (Fin (2 * n)) → Matrix (Fin n) (Fin n) ℂ :=
    fun x ↦ (chartHermitian A.b (σ.perturbedForm φ) (A.p a) ((realifyComplex n).symm x))⁻¹
  let aMat : EuclideanSpace ℝ (Fin (2 * n)) → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
    fun x ↦ realifyHermitian (gInv x)
  let rS : ℝ := (3 / 2) * A.r a
  have hrS : 0 < rS := by dsimp only [rS]; linarith [A.hr a]
  have h2rS : 2 * rS = 3 * A.r a := by dsimp only [rS]; ring
  have hEllip : UniformlyEllipticOn (ball (0 : EuclideanSpace ℝ (Fin (2 * n))) (2 * rS))
      aMat lamG LamG := by
    rw [h2rS]
    exact uniformlyEllipticOn_realifyHermitian hlamG hlamLamG
      (fun x hx ↦ (hquadG x (ball_subset_closedBall hx)).1)
      (fun x hx ↦ (hquadG x (ball_subset_closedBall hx)).2)
  have hhol_aMat : ∀ i j, HolderOnWith Cg α (fun x ↦ aMat x i j)
      (ball (0 : EuclideanSpace ℝ (Fin (2 * n))) (2 * rS)) := fun i j ↦ by
    rw [h2rS]
    exact (holderOnWith_realifyHermitian hholG i j).mono ball_subset_closedBall
  let Ma : ℝ≥0 := (Cg * rS ^ (α : ℝ)).toNNReal
  have hMa : (Cg : ℝ) * rS ^ (α : ℝ) ≤ (Ma : ℝ) := by
    rw [Real.coe_toNNReal _ (by positivity)]
  obtain ⟨C_S, hC_S0, hSch⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_closedBall_dim (d := 2 * n) (by omega)
      hα hα1 lamG LamG Ma
  refine ⟨C_S, C_0, hC_S0, fun u ↦ ?_⟩
  dsimp only
  let f := linearizedMAOp A hσ hφ hα hα_le lam u
  let M₀ : ℝ := lam⁻¹ * ‖f‖
  have hM₀_nn : 0 ≤ M₀ := by positivity
  let Kf : ℝ≥0 := 2 * C_0 * ‖f‖₊
  let Ku : ℝ≥0 := 2 * lam.toNNReal * C_0 * ‖toAtlasHolder0 A α u‖₊
  have hcd2 : ContDiffOn ℝ 2 (evalM2 u ∘ chartMap A a) (ball 0 (2 * rS)) :=
    (contDiffOn_bigBall_evalM2 u a).mono
      (by rw [h2rS]; exact ball_subset_ball (by linarith [A.hr a]))
  have hbd_u : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (2 * n))) (2 * rS),
      |(evalM2 u ∘ chartMap A a) x| ≤ (M₀.toNNReal : ℝ) := fun x _ ↦ by
    rw [Real.coe_toNNReal _ hM₀_nn]
    exact abs_evalM2_le_of_linearizedMAOp A hσ hφ hα hα_le hlam u (chartMap A a x)
  have hloc_u : ∀ ρ < 2 * rS, ∃ V : ℝ≥0,
      HolderOnWith V α (iteratedFDeriv ℝ 2 (evalM2 u ∘ chartMap A a)) (closedBall 0 ρ) :=
    fun ρ hρ ↦ exists_holderOnWith_iteratedFDeriv_two_bigBall hα_le u a
      (by linarith [A.hr a, h2rS])
  have hrhs_hol : HolderOnWith (Kf + Ku) α
      (fun x ↦ ∑ i : Fin (2 * n), ∑ j : Fin (2 * n),
        aMat x i j • fderiv ℝ (fderiv ℝ (evalM2 u ∘ chartMap A a)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      (ball 0 (2 * rS)) := by
    rw [h2rS]
    exact chart_schauder_rhs_holder A hσ hφ hα hα_le hlam a hC_0 u
  have hhol_res := hSch hrS hEllip hhol_aMat hMa hcd2 hbd_u hloc_u hrhs_hol
  have hmin := NNReal.coe_le_coe.mpr (minHolderConst_le hhol_res)
  have hnn_rhs : 0 ≤ C_S * (rS ^ (-(2 + (α : ℝ))) * (M₀.toNNReal : ℝ) +
      ((Kf + Ku : ℝ≥0) : ℝ)) := by positivity
  rw [Real.coe_toNNReal _ hnn_rhs, Real.coe_toNNReal _ hM₀_nn] at hmin
  refine hmin.trans_eq ?_
  dsimp only [rS, M₀, Kf, Ku]
  push_cast
  rw [Real.coe_toNNReal lam hlam.le]

/-- Given uniform `C⁰` and `C^{2, α}`-seminorm bounds `M₀` and `H_a` on
`closedBall 0 ((3/2) r_a)`, bound the three chart-jet Hölder norms. -/
private theorem chart_jet_norm_bound [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
    (A : AyHolAtlas E M n) {α : ℝ≥0} (hα_le : α ≤ 1) (a : Fin A.N)
    (u : AtlasHolder2 A α) {M₀ H ε : ℝ} (hM₀ : 0 ≤ M₀) (hH : 0 ≤ H) (hε : 0 < ε)
    (hε_r : ε ≤ (3 / 8) * A.r a)
    (hC0 : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) ((3 / 2) * A.r a),
      |(evalM2 u ∘ chartMap A a) x| ≤ M₀)
    {H_a : ℝ≥0} (hHa_le : (H_a : ℝ) ≤ H)
    (hHa_hol : HolderOnWith H_a α (iteratedFDeriv ℝ 2 (evalM2 u ∘ chartMap A a))
      (closedBall 0 ((3 / 2) * A.r a))) :
    let D_a : ℝ := ((9 / 4) * A.r a) ^ (1 - (α : ℝ))
    let M₁ : ℝ := M₀ / ε + H * ε ^ (1 + (α : ℝ))
    let M₂ : ℝ := 2 * M₀ / ((3 / 16) * A.r a) ^ 2 + 3 * H * ((3 / 16) * A.r a) ^ (α : ℝ)
    ‖(u.1 a).1‖ ≤ M₀ + D_a * M₁ ∧
    ‖(u.1 a).2.1‖ ≤ M₁ + M₂ * D_a ∧
    ‖(u.1 a).2.2‖ ≤ M₂ + H := by
  intro D_a M₁ M₂
  have hr_pos : 0 < A.r a := A.hr a
  have hD_nn : 0 ≤ D_a := Real.rpow_nonneg (by linarith) _
  have hM₁_nn : 0 ≤ M₁ := by dsimp only [M₁]; positivity
  have hM₂_nn : 0 ≤ M₂ := by dsimp only [M₂]; positivity
  have hdiam : 2 * ((9 / 8) * A.r a) = (9 / 4) * A.r a := by ring
  have hfd_bd (x : EuclideanSpace ℝ (Fin (2 * n))) (hx : x ∈ chartBall A a) :
      ‖fderiv ℝ (evalM2 u ∘ chartMap A a) x‖ ≤ M₁ := by
    have hsub_x : closedBall x ε ⊆
        closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) ((3 / 2) * A.r a) := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have htri : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by
        simpa [sub_add_cancel] using norm_add_le (z - x) x
      linarith
    have h1 := hHa_hol.norm_fderiv_le_of_contDiffOn isOpen_ball
      (contDiffOn_bigBall_evalM2 u a) (closedBall_subset_ball (by linarith))
      (fun y hy ↦ by rw [Real.norm_eq_abs]; exact hC0 y hy) hε hsub_x
    exact h1.trans (by dsimp only [M₁]; gcongr)
  have h1_le : ‖(u.1 a).1‖ ≤ M₀ + D_a * M₁ := by
    have hhol_v := holderOnWith_of_fderiv_bound_closedBall hα_le (by linarith) hM₁_nn
      isOpen_ball (chartBall_subset_bigBall A a)
      ((contDiffOn_bigBall_evalM2 u a).of_le (by norm_num)) hfd_bd
    have hnorm := HolderSpace.norm_le_of_norm_le_of_holderWith (f := (u.1 a).1) hM₀
      (fun x ↦ by
        rw [← evalM2_chartMap u a x, Real.norm_eq_abs]
        exact hC0 x.1 (closedBall_subset_closedBall (by linarith) x.2))
      (holderOnWith_univ.mp <| holderOnWith_iff_dist_le.mpr fun x _ y _ ↦ by
        rw [← evalM2_chartMap u a x, ← evalM2_chartMap u a y]
        exact (holderOnWith_iff_dist_le.mp hhol_v) x.1 x.2 y.1 y.2)
    refine hnorm.trans_eq ?_
    rw [hdiam, NNReal.coe_mul, Real.coe_toNNReal _ hM₁_nn, Real.coe_toNNReal _ hD_nn]
    ring
  let εa : ℝ := (3 / 16) * A.r a
  have hεa_pos : 0 < εa := by dsimp only [εa]; linarith
  have hhes_pt (x : EuclideanSpace ℝ (Fin (2 * n))) (hx : x ∈ chartBall A a) :
      ‖fderiv ℝ (fderiv ℝ (evalM2 u ∘ chartMap A a)) x‖ ≤ M₂ := by
    have hsub_x : closedBall x (2 * εa) ⊆
        closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) ((3 / 2) * A.r a) := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have htri : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by
        simpa [sub_add_cancel] using norm_add_le (z - x) x
      dsimp only [εa] at hz; linarith
    have h2 := hHa_hol.norm_iteratedFDeriv_two_le_of_contDiffOn isOpen_ball
      (contDiffOn_bigBall_evalM2 u a) (closedBall_subset_ball (by linarith))
      (fun y hy ↦ by rw [Real.norm_eq_abs]; exact hC0 y hy) hεa_pos hsub_x
    rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at h2
    exact h2.trans (by dsimp only [M₂, εa]; gcongr)
  have h2_le : ‖(u.1 a).2.1‖ ≤ M₁ + M₂ * D_a := by
    have hcd1 : ContDiffOn ℝ 1 (fderiv ℝ (evalM2 u ∘ chartMap A a)) (chartBigBall A a) :=
      (contDiffOn_bigBall_evalM2 u a).fderiv_of_isOpen isOpen_ball (by norm_num)
    have hhol_d := holderOnWith_of_fderiv_bound_closedBall hα_le (by linarith) hM₂_nn
      isOpen_ball (chartBall_subset_bigBall A a) hcd1 hhes_pt
    have hnorm_d := HolderSpace.norm_le_of_norm_le_of_holderWith (f := (u.1 a).2.1) hM₁_nn
      (fun x ↦ by rw [(deriv_and_hess_eq_on_chartBall u a x).1]; exact hfd_bd x.1 x.2)
      (holderOnWith_univ.mp <| holderOnWith_iff_dist_le.mpr fun x _ y _ ↦ by
        rw [(deriv_and_hess_eq_on_chartBall u a x).1, (deriv_and_hess_eq_on_chartBall u a y).1]
        exact (holderOnWith_iff_dist_le.mp hhol_d) x.1 x.2 y.1 y.2)
    refine hnorm_d.trans_eq ?_
    rw [hdiam, NNReal.coe_mul, Real.coe_toNNReal _ hM₂_nn, Real.coe_toNNReal _ hD_nn]
  have h3_le : ‖(u.1 a).2.2‖ ≤ M₂ + H := by
    have hhol_h : HolderOnWith H_a α (fderiv ℝ (fderiv ℝ (evalM2 u ∘ chartMap A a)))
        (chartBall A a) :=
      ((TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two _).mpr hHa_hol).mono
        (closedBall_subset_closedBall (by linarith))
    have hnorm_h := HolderSpace.norm_le_of_norm_le_of_holderWith (f := (u.1 a).2.2) hM₂_nn
      (fun x ↦ by rw [(deriv_and_hess_eq_on_chartBall u a x).2]; exact hhes_pt x.1 x.2)
      (holderOnWith_univ.mp <| holderOnWith_iff_dist_le.mpr fun x _ y _ ↦ by
        rw [(deriv_and_hess_eq_on_chartBall u a x).2, (deriv_and_hess_eq_on_chartBall u a y).2]
        exact (holderOnWith_iff_dist_le.mp hhol_h) x.1 x.2 y.1 y.2)
    exact hnorm_h.trans (by gcongr)
  exact ⟨h1_le, h2_le, h3_le⟩

/-- Pure real-arithmetic combination of single-chart jet bounds into the global Schauder bound. -/
private theorem schauder_combine_chart_norms
    {lam r α ε D D_max C_H C_u0 C_u1 C_u2 C_tot nf H n0 n1 n2 : ℝ}
    (hlam : 0 < lam) (hr : 0 < r) (hε : 0 < ε) (hD0 : 0 ≤ D) (hD_le : D ≤ D_max)
    (hD_max0 : 0 ≤ D_max) (hnf0 : 0 ≤ nf) (hH0 : 0 ≤ H) (hH_bd : H ≤ C_H * nf)
    (hCu1_eq : C_u1 = lam⁻¹ / ε + C_H * ε ^ (1 + α))
    (hCu0_eq : C_u0 = lam⁻¹ + D_max * C_u1)
    (hCu2_eq : C_u2 = 2 * lam⁻¹ / ((3 / 16) * r) ^ 2 + 3 * C_H * ((3 / 16) * r) ^ α)
    (hCu0_le : C_u0 ≤ C_tot) (hCu12_le : C_u1 + C_u2 * D ≤ C_tot)
    (hCu3_le : C_u2 + C_H ≤ C_tot)
    (hn0 : n0 ≤ lam⁻¹ * nf + D * (lam⁻¹ * nf / ε + H * ε ^ (1 + α)))
    (hn1 : n1 ≤ lam⁻¹ * nf / ε + H * ε ^ (1 + α) +
      (2 * (lam⁻¹ * nf) / ((3 / 16) * r) ^ 2 + 3 * H * ((3 / 16) * r) ^ α) * D)
    (hn2 : n2 ≤ 2 * (lam⁻¹ * nf) / ((3 / 16) * r) ^ 2 + 3 * H * ((3 / 16) * r) ^ α + H) :
    n0 ≤ C_tot * nf ∧ n1 ≤ C_tot * nf ∧ n2 ≤ C_tot * nf := by
  have hM₀0 : 0 ≤ lam⁻¹ * nf := by positivity
  have hε_pow_nn : 0 ≤ ε ^ (1 + α) := Real.rpow_nonneg hε.le _
  have hM1_le : lam⁻¹ * nf / ε + H * ε ^ (1 + α) ≤ C_u1 * nf := by
    have h1 : lam⁻¹ * nf / ε + H * ε ^ (1 + α) ≤
        lam⁻¹ * nf / ε + (C_H * nf) * ε ^ (1 + α) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hH_bd hε_pow_nn)
    refine h1.trans_eq ?_
    rw [hCu1_eq]; ring
  have hM2_le :
      2 * (lam⁻¹ * nf) / ((3 / 16) * r) ^ 2 + 3 * H * ((3 / 16) * r) ^ α ≤ C_u2 * nf := by
    have hr_pow_nn : 0 ≤ ((3 / 16) * r) ^ α := Real.rpow_nonneg (by positivity) _
    have h1 : 3 * H * ((3 / 16) * r) ^ α ≤ 3 * (C_H * nf) * ((3 / 16) * r) ^ α := by
      have : 3 * H ≤ 3 * (C_H * nf) := by linarith
      exact mul_le_mul_of_nonneg_right this hr_pow_nn
    have h2 : 2 * (lam⁻¹ * nf) / ((3 / 16) * r) ^ 2 + 3 * H * ((3 / 16) * r) ^ α ≤
        2 * (lam⁻¹ * nf) / ((3 / 16) * r) ^ 2 + 3 * (C_H * nf) * ((3 / 16) * r) ^ α :=
      add_le_add le_rfl h1
    refine h2.trans_eq ?_
    rw [hCu2_eq]; ring
  refine ⟨?_, ?_, ?_⟩
  · have hM1_nn : 0 ≤ lam⁻¹ * nf / ε + H * ε ^ (1 + α) :=
      add_nonneg (div_nonneg hM₀0 hε.le) (mul_nonneg hH0 hε_pow_nn)
    have h1 : n0 ≤ C_u0 * nf := by
      have h1' := hn0.trans (add_le_add le_rfl
        (mul_le_mul hD_le hM1_le hM1_nn hD_max0))
      refine h1'.trans_eq ?_
      rw [hCu0_eq]; ring
    exact h1.trans (mul_le_mul_of_nonneg_right hCu0_le hnf0)
  · have h2 : n1 ≤ (C_u1 + C_u2 * D) * nf := by
      have h2' := hn1.trans
        (add_le_add hM1_le (mul_le_mul_of_nonneg_right hM2_le hD0))
      refine h2'.trans_eq ?_; ring
    exact h2.trans (mul_le_mul_of_nonneg_right hCu12_le hnf0)
  · have h3 : n2 ≤ (C_u2 + C_H) * nf := by
      have h3' := hn2.trans (add_le_add hM2_le hH_bd)
      refine h3'.trans_eq ?_; ring
    exact h3.trans (mul_le_mul_of_nonneg_right hCu3_le hnf0)

/-- Pure real-arithmetic construction of the uniform Schauder constants from per-chart constants. -/
private theorem schauder_constants_exist {N : ℕ} (hN : N ≠ 0)
    (r C_S C_0 : Fin N → ℝ) (hr : ∀ a, 0 < r a) (hC_S0 : ∀ a, 0 ≤ C_S a)
    (hC_00 : ∀ a, 0 ≤ C_0 a) {lam α : ℝ} (hlam : 0 < lam) (hα0 : 0 ≤ α) :
    let D_a : Fin N → ℝ := fun a ↦ ((9 / 4) * r a) ^ (1 - α)
    let C_1 : ℝ := ∑ a : Fin N,
      C_S a * (((3 / 2) * r a) ^ (-(2 + α)) * lam⁻¹ + 2 * C_0 a)
    let C_2 : ℝ := ∑ a : Fin N, C_S a * (2 * lam * C_0 a)
    ∃ (D_max ε C_H C_u1 C_u0 C_tot : ℝ) (C_u2 : Fin N → ℝ),
      0 ≤ D_max ∧ (∀ a, D_a a ≤ D_max) ∧ 0 ≤ C_2 ∧
      0 < ε ∧ (∀ a, ε ≤ (3 / 8) * r a) ∧ C_2 * D_max * ε ^ (1 + α) ≤ 1 / 2 ∧
      C_H = 2 * (C_1 + C_2 * (lam⁻¹ + D_max * (lam⁻¹ / ε))) ∧ 0 ≤ C_H ∧
      C_u1 = lam⁻¹ / ε + C_H * ε ^ (1 + α) ∧
      C_u0 = lam⁻¹ + D_max * C_u1 ∧
      (∀ a, C_u2 a =
        2 * lam⁻¹ / ((3 / 16) * r a) ^ 2 + 3 * C_H * ((3 / 16) * r a) ^ α) ∧
      0 ≤ C_tot ∧ C_u0 ≤ C_tot ∧
      (∀ a, C_u1 + C_u2 a * D_a a ≤ C_tot) ∧
      (∀ a, C_u2 a + C_H ≤ C_tot) := by
  intro D_a C_1 C_2
  have huniv_ne : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero hN⟩, Finset.mem_univ _⟩
  let rMin : ℝ := Finset.univ.inf' huniv_ne r
  have hrMin : 0 < rMin := (Finset.lt_inf'_iff huniv_ne).mpr fun a _ ↦ hr a
  have hDa_nn (a : Fin N) : 0 ≤ D_a a := Real.rpow_nonneg (by linarith [hr a]) _
  let D_max : ℝ := ∑ a : Fin N, D_a a
  have hD_max0 : 0 ≤ D_max := Finset.sum_nonneg fun a _ ↦ hDa_nn a
  have hDa_le (a : Fin N) : D_a a ≤ D_max :=
    Finset.single_le_sum (fun b _ ↦ hDa_nn b) (Finset.mem_univ a)
  have hC_10 : 0 ≤ C_1 := Finset.sum_nonneg fun a _ ↦ by
    have hr_pos : 0 < r a := hr a
    have hc0 : 0 ≤ C_0 a := hC_00 a
    exact mul_nonneg (hC_S0 a) (by positivity)
  have hC_20 : 0 ≤ C_2 := Finset.sum_nonneg fun a _ ↦ by
    have hc0 : 0 ≤ C_0 a := hC_00 a
    exact mul_nonneg (hC_S0 a) (by positivity)
  let ε : ℝ := min 1 (min ((3 / 8) * rMin) (1 / (2 * (C_2 * D_max + 1))))
  have hε_pos : 0 < ε := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_r (a : Fin N) : ε ≤ (3 / 8) * r a := by
    have h1 : ε ≤ (3 / 8) * rMin := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : rMin ≤ r a := Finset.inf'_le r (Finset.mem_univ a)
    linarith
  have hε_abs : C_2 * D_max * ε ^ (1 + α) ≤ 1 / 2 := by
    have hpow : ε ^ (1 + α) ≤ ε := by
      calc ε ^ (1 + α) ≤ ε ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hε_pos hε_le1 (by linarith)
        _ = ε := Real.rpow_one ε
    have hε_le : ε ≤ 1 / (2 * (C_2 * D_max + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hden : 0 < C_2 * D_max + 1 := by positivity
    calc C_2 * D_max * ε ^ (1 + α)
        ≤ C_2 * D_max * ε := by gcongr
      _ ≤ (C_2 * D_max + 1) * (1 / (2 * (C_2 * D_max + 1))) :=
            mul_le_mul (by linarith) hε_le hε_pos.le (by positivity)
      _ = 1 / 2 := by field_simp [hden.ne']
  let C_H : ℝ := 2 * (C_1 + C_2 * (lam⁻¹ + D_max * (lam⁻¹ / ε)))
  have hC_H0 : 0 ≤ C_H := by positivity
  let C_u1 : ℝ := lam⁻¹ / ε + C_H * ε ^ (1 + α)
  have hC_u10 : 0 ≤ C_u1 := by positivity
  let C_u0 : ℝ := lam⁻¹ + D_max * C_u1
  have hC_u00 : 0 ≤ C_u0 := by positivity
  let C_u2 (a : Fin N) : ℝ :=
    2 * lam⁻¹ / ((3 / 16) * r a) ^ 2 + 3 * C_H * ((3 / 16) * r a) ^ α
  have hC_u20 (a : Fin N) : 0 ≤ C_u2 a := by
    have hr_pos : 0 < r a := hr a
    dsimp only [C_u2]; positivity
  let S : ℝ := ∑ a : Fin N, (C_u1 + C_u2 a * D_a a + (C_u2 a + C_H))
  have hterm0 (a : Fin N) : 0 ≤ C_u1 + C_u2 a * D_a a + (C_u2 a + C_H) := by
    have := hC_u20 a; have := hDa_nn a; positivity
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ ↦ hterm0 a
  refine ⟨D_max, ε, C_H, C_u1, C_u0, C_u0 + S, C_u2,
    hD_max0, hDa_le, hC_20, hε_pos, hε_r, hε_abs, rfl, hC_H0, rfl, rfl, fun _ ↦ rfl,
    add_nonneg hC_u00 hS0, le_add_of_nonneg_right hS0, fun a ↦ ?_, fun a ↦ ?_⟩
  · have hle := Finset.single_le_sum (fun b _ ↦ hterm0 b) (Finset.mem_univ a)
    have := hC_u20 a; linarith
  · have hle := Finset.single_le_sum (fun b _ ↦ hterm0 b) (Finset.mem_univ a)
    have := hC_u20 a; have := hDa_nn a; have : 0 ≤ C_u2 a * D_a a := by positivity
    linarith

/-- **Global Schauder a priori estimate** for `linearizedMAOp` on `AtlasHolder2 A α`:
there exists `C ≥ 0` independent of `u` such that `‖u‖ ≤ C * ‖linearizedMAOp ... u‖`. -/
theorem exists_schauder_bound_linearizedMAOp [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ, E) ∞ M] [CompactSpace M] {n : ℕ} (hn1 : 1 ≤ n)
    (A : AyHolAtlas E M n) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : AtlasHolder2 A α,
        ‖u‖ ≤ C * ‖linearizedMAOp A hσ hφ hα hα1.le lam u‖ := by
  by_cases hN : A.N = 0
  · refine ⟨0, le_rfl, fun u ↦ ?_⟩
    have hu0 : u = 0 := Subtype.ext (funext fun a ↦ absurd a.isLt (by omega))
    simp [hu0]
  choose C_S C_0 hC_S0 hSch_a using fun a : Fin A.N ↦
    chart_schauder_bound hn1 A hσ hφ hα hα1 hlam a
  obtain ⟨D_max, ε, C_H, C_u1, C_u0, C_tot, C_u2,
    hD_max0, hDa_le, hC_20, hε_pos, hε_r, hε_abs, hC_H_eq, _,
    hC_u1_eq, hC_u0_eq, hC_u2_eq, hC_tot0, hCu0_le, hCu12_le, hCu3_le⟩ :=
    schauder_constants_exist hN A.r C_S (fun a ↦ (C_0 a : ℝ)) A.hr hC_S0
      (fun a ↦ NNReal.coe_nonneg (C_0 a)) hlam α.coe_nonneg
  refine ⟨C_tot, hC_tot0, fun u ↦ ?_⟩
  set nf : ℝ := ‖linearizedMAOp A hσ hφ hα hα1.le lam u‖
  have hnf0 : 0 ≤ nf := norm_nonneg _
  have hM₀0 : 0 ≤ lam⁻¹ * nf := mul_nonneg (inv_nonneg.mpr hlam.le) hnf0
  have hε_pow_nn : 0 ≤ ε ^ (1 + (α : ℝ)) := Real.rpow_nonneg hε_pos.le _
  let H_a (a : Fin A.N) : ℝ≥0 :=
    minHolderConst α (iteratedFDeriv ℝ 2 (evalM2 u ∘ chartMap A a))
      (closedBall 0 ((3 / 2) * A.r a))
  let H : ℝ := ∑ a : Fin A.N, (H_a a : ℝ)
  have hH0 : 0 ≤ H := Finset.sum_nonneg fun a _ ↦ NNReal.coe_nonneg _
  have hH_a_le (a : Fin A.N) : (H_a a : ℝ) ≤ H :=
    Finset.single_le_sum (fun b _ ↦ NNReal.coe_nonneg (H_a b)) (Finset.mem_univ a)
  have hH_a_hol (a : Fin A.N) :
      HolderOnWith (H_a a) α (iteratedFDeriv ℝ 2 (evalM2 u ∘ chartMap A a))
        (closedBall 0 ((3 / 2) * A.r a)) :=
    holderOnWith_minHolderConst (exists_holderOnWith_iteratedFDeriv_two_bigBall hα1.le u a
      (by linarith [A.hr a]))
  have hjet (a : Fin A.N) := chart_jet_norm_bound A hα1.le a u hM₀0 hH0 hε_pos (hε_r a)
    (fun x _ ↦ abs_evalM2_le_of_linearizedMAOp A hσ hφ hα hα1.le hlam u (chartMap A a x))
    (hH_a_le a) (hH_a_hol a)
  have hM1_nn : 0 ≤ lam⁻¹ * nf / ε + H * ε ^ (1 + (α : ℝ)) :=
    add_nonneg (div_nonneg hM₀0 hε_pos.le) (mul_nonneg hH0 hε_pow_nn)
  have hto0_bd :
      ‖toAtlasHolder0 A α u‖ ≤ lam⁻¹ * nf + D_max * (lam⁻¹ * nf / ε + H * ε ^ (1 + (α : ℝ))) := by
    rw [← Submodule.norm_coe,
      pi_norm_le_iff_of_nonneg (add_nonneg hM₀0 (mul_nonneg hD_max0 hM1_nn))]
    intro a
    rw [toAtlasHolder0_apply]
    exact (hjet a).1.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hDa_le a) hM1_nn))
  have hH_sum : H ≤
      (∑ a : Fin A.N,
        C_S a * (((3 / 2) * A.r a) ^ (-(2 + (α : ℝ))) * lam⁻¹ + 2 * (C_0 a : ℝ))) * nf +
      (∑ a : Fin A.N, C_S a * (2 * lam * (C_0 a : ℝ))) * ‖toAtlasHolder0 A α u‖ := by
    have hterm (a : Fin A.N) :
        (H_a a : ℝ) ≤
          C_S a * (((3 / 2) * A.r a) ^ (-(2 + (α : ℝ))) * lam⁻¹ + 2 * (C_0 a : ℝ)) * nf +
          C_S a * (2 * lam * (C_0 a : ℝ)) * ‖toAtlasHolder0 A α u‖ := by
      refine (hSch_a a u).trans_eq ?_
      ring
    calc H = ∑ a : Fin A.N, (H_a a : ℝ) := rfl
      _ ≤ ∑ a : Fin A.N,
            (C_S a * (((3 / 2) * A.r a) ^ (-(2 + (α : ℝ))) * lam⁻¹ + 2 * (C_0 a : ℝ)) * nf +
            C_S a * (2 * lam * (C_0 a : ℝ)) * ‖toAtlasHolder0 A α u‖) :=
          Finset.sum_le_sum fun a _ ↦ hterm a
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  have hH_bd : H ≤ C_H * nf := by
    have h1 := hH_sum.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hto0_bd hC_20))
    have h2 : H ≤
        ((∑ a : Fin A.N,
            C_S a * (((3 / 2) * A.r a) ^ (-(2 + (α : ℝ))) * lam⁻¹ + 2 * (C_0 a : ℝ))) +
          (∑ a : Fin A.N, C_S a * (2 * lam * (C_0 a : ℝ))) *
            (lam⁻¹ + D_max * (lam⁻¹ / ε))) * nf +
        ((∑ a : Fin A.N, C_S a * (2 * lam * (C_0 a : ℝ))) * D_max * ε ^ (1 + (α : ℝ))) * H :=
      h1.trans_eq (by ring)
    have hhalf := mul_le_mul_of_nonneg_right hε_abs hH0
    rw [hC_H_eq]; linarith
  rw [← Submodule.norm_coe, pi_norm_le_iff_of_nonneg (mul_nonneg hC_tot0 hnf0)]
  intro a
  rw [Prod.norm_def, max_le_iff, Prod.norm_def, max_le_iff]
  exact schauder_combine_chart_norms hlam (A.hr a) hε_pos
    (Real.rpow_nonneg (by linarith [A.hr a]) _) (hDa_le a) hD_max0
    hnf0 hH0 hH_bd hC_u1_eq hC_u0_eq (hC_u2_eq a) hCu0_le (hCu12_le a) (hCu3_le a)
    (hjet a).1 (hjet a).2.1 (hjet a).2.2

end SchauderSection

end TauCeti.MongeAmpere
