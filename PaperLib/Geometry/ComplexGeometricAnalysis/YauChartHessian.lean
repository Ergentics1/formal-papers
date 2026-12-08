/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.YauBootstrap

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Holder.Bilinear
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Chart Wirtinger and Relative Hessian Operators on a Holomorphic Atlas

This module develops the holomorphic transition invariance and chart-level Banach operators for
the complex Monge–Ampère continuity method:

1. **Holomorphic atlas transitions and chart invariance** (`atlasHolo_posDef_and_logDet_invariant`):
   shows that positive-definiteness of `H_σ + W_f` and `det(1 + H_σ⁻¹ W_f)` are invariant across
   overlapping holomorphic atlas charts.
2. **Chart Wirtinger and relative Hessian CLMs** (`chartWirtHessCLM`, `chartRelHessCLM`):
   represents `wirtHess u` and `H_σ⁻¹ * wirtHess u` on each compact chart support
   `A.chartSupport j` as continuous linear maps out of `ManifoldCkHolder 2 A α`.
3. **Second-derivative Wirtinger Hessian helpers**
   (`wirtHess_comp_atlasHoloEquiv_eq_of_sndFDeriv_eq`, `tendsto_wirtHess_comp_atlasHoloEquiv`):
   relates equality and pointwise convergence of second Fréchet derivatives on `E_d` to those of
   Wirtinger Hessians pulled back along `atlasHoloEquiv`.
-/

public section
noncomputable section

open Bundle ContinuousLinearMap FiberBundle Filter Finset Matrix Metric Set TopologicalSpace
  Topology
open scoped ComplexOrder ContDiff Manifold Matrix Matrix.Norms.Elementwise NNReal
  TauCeti.ComplexManifold

namespace TauCeti


section AtlasTransitions

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M]

private lemma norm_matMul_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    ‖A * B‖ ≤ (n : ℝ) * ‖A‖ * ‖B‖ := by
  rw [Matrix.norm_le_iff (by positivity)]
  intro i j
  rw [Matrix.mul_apply]
  calc ‖∑ k : Fin n, A i k * B k j‖
      ≤ ∑ k : Fin n, ‖A i k * B k j‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin n, ‖A‖ * ‖B‖ := Finset.sum_le_sum fun k _ ↦ by
        rw [norm_mul]
        exact mul_le_mul (Matrix.norm_apply_le_norm A)
          (Matrix.norm_apply_le_norm B) (norm_nonneg _) (norm_nonneg _)
    _ = (n : ℝ) * ‖A‖ * ‖B‖ := by simp [mul_assoc]

/-- Continuity of a matrix-valued map via entrywise continuity (product topology). -/
theorem continuous_matrix_iff {X : Type*} [TopologicalSpace X] {n : ℕ}
    (f : X → Matrix (Fin n) (Fin n) ℂ) :
    Continuous f ↔ ∀ a b : Fin n, Continuous (fun x ↦ f x a b) :=
  continuous_pi_iff.trans (forall_congr' fun _ ↦ continuous_pi_iff)

/-- Continuity of a matrix-valued map under the elementwise-norm topology via entrywise
continuity. -/
theorem continuous_matrix_norm_iff {X : Type*} [TopologicalSpace X] {n : ℕ}
    (f : X → Matrix (Fin n) (Fin n) ℂ) :
    @Continuous X (Matrix (Fin n) (Fin n) ℂ) _ PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      f ↔ ∀ a b : Fin n, Continuous (fun x ↦ f x a b) := by
  let _ : TopologicalSpace (Matrix (Fin n) (Fin n) ℂ) :=
    PseudoMetricSpace.toUniformSpace.toTopologicalSpace
  constructor
  · intro hf a b
    rw [continuous_iff_continuousAt]
    intro x
    rw [Metric.continuousAt_iff']
    intro ε hε
    filter_upwards [Metric.continuousAt_iff'.mp (hf.continuousAt (x := x)) ε hε] with y hy
    rw [dist_eq_norm] at hy ⊢
    exact (Matrix.norm_apply_le_norm (f y - f x)).trans_lt hy
  · intro hf
    rw [continuous_iff_continuousAt]
    intro x
    rw [Metric.continuousAt_iff']
    intro ε hε
    have hall : ∀ p : Fin n × Fin n,
        ∀ᶠ y in 𝓝 x, dist (f y p.1 p.2) (f x p.1 p.2) < ε / 2 := fun p ↦
      Metric.continuousAt_iff'.mp ((hf p.1 p.2).continuousAt (x := x)) (ε / 2) (half_pos hε)
    filter_upwards [Filter.eventually_all.mpr hall] with y hy
    rw [dist_eq_norm]
    have hle : ‖f y - f x‖ ≤ ε / 2 := by
      rw [Matrix.norm_le_iff (half_pos hε).le]
      intro a b
      exact (by simpa [dist_eq_norm] using hy (a, b) : ‖f y a b - f x a b‖ < ε / 2).le
    exact hle.trans_lt (half_lt_self hε)

/-- Transfers matrix-valued continuity on a metric subtype to the metric-induced topologies. -/
private lemma continuous_metric_of_continuous_matrix {X : Type*} [MetricSpace X]
    {S : Set X} {n : ℕ} {f : S → Matrix (Fin n) (Fin n) ℂ} (hf : Continuous f) :
    @Continuous S (Matrix (Fin n) (Fin n) ℂ)
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace f := by
  rw [Metric.continuous_iff]
  intro x ε hε
  have hopen : IsOpen (⋂ a : Fin n, ⋂ b : Fin n, {z : S | dist (f z a b) (f x a b) < ε / 2}) :=
    isOpen_iInter_of_finite fun a ↦ isOpen_iInter_of_finite fun b ↦
      isOpen_lt (((continuous_matrix_iff f).mp hf a b).dist continuous_const) continuous_const
  obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp hopen
  have hxU : x.1 ∈ U := by
    have : x ∈ ⋂ a, ⋂ b, {z : S | dist (f z a b) (f x a b) < ε / 2} := by
      simp [half_pos hε]
    rwa [← hU_eq] at this
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open x.1 hxU
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  have hym : y ∈ ⋂ a, ⋂ b, {z : S | dist (f z a b) (f x a b) < ε / 2} := by
    rw [← hU_eq]; exact hball hy
  rw [dist_eq_norm]
  have hle : ‖f y - f x‖ ≤ ε / 2 := by
    rw [Matrix.norm_le_iff (half_pos hε).le]
    intro a b
    have hab := mem_iInter.mp (mem_iInter.mp hym a) b
    exact (by simpa [dist_eq_norm] using hab : ‖f y a b - f x a b‖ < ε / 2).le
  exact hle.trans_lt (half_lt_self hε)

/-- Matrix multiplication as a continuous `ℝ`-bilinear map under the elementwise norm. -/
private def matMulCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun A ↦
        { toFun := fun B ↦ A * B
          map_add' := fun B₁ B₂ ↦ Matrix.mul_add A B₁ B₂
          map_smul' := fun c B ↦ by
            ext i j; simp [Matrix.mul_apply, Finset.mul_sum, mul_left_comm] }
      map_add' := fun A₁ A₂ ↦ by ext B i j; simp [Matrix.add_mul]
      map_smul' := fun c A ↦ by
        ext B i j
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          Matrix.mul_apply, Matrix.smul_apply, Complex.real_smul, Finset.mul_sum, mul_assoc] }
    (n : ℝ) fun A B ↦ norm_matMul_le A B

private lemma matMulCLM_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    matMulCLM n A B = A * B := rfl

private lemma norm_conjTranspose_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ‖Aᴴ‖ = ‖A‖ := by
  apply le_antisymm
  · rw [Matrix.norm_le_iff (norm_nonneg A)]
    intro i j
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.norm_conj]
    exact Matrix.norm_apply_le_norm A
  · rw [Matrix.norm_le_iff (norm_nonneg Aᴴ)]
    intro i j
    have h := Matrix.norm_apply_le_norm Aᴴ (i := j) (j := i)
    rwa [Matrix.conjTranspose_apply, Complex.star_def, Complex.norm_conj] at h

/-- Holomorphic transition map between two `atlasHoloChart` domains. -/
private def atlasHoloTrans {n : ℕ} (A : TauCeti.Manifold.ManifoldAtlas 𝓘(ℝ, E) M)
    (hn : Module.finrank ℂ E = n) (j k : Fin A.count) (z : Fin n → ℂ) : Fin n → ℂ :=
  (atlasHoloEquiv E hn).symm (A.chartCoord k (TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E))
    (A.center j) (atlasHoloEquiv E hn z)))

omit [T2Space M] in
private lemma atlasHoloTrans_holo_local_step {n : ℕ}
    (A : TauCeti.Manifold.ManifoldAtlas 𝓘(ℝ, E) M) (hn : Module.finrank ℂ E = n)
    {j k : Fin A.count} {z : atlasHoloDom A hn j} {w : atlasHoloDom A hn k}
    (hzw : atlasHoloChart A hn j z = atlasHoloChart A hn k w) :
    ∃ (V : Opens (Fin n → ℂ)) (hV_sub : (V : Set (Fin n → ℂ)) ⊆ atlasHoloDom A hn j)
      (hzV : z.1 ∈ V) (Φ : V → atlasHoloDom A hn k),
      ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ Φ ∧
      (∀ y : V, atlasHoloChart A hn k (Φ y) = atlasHoloChart A hn j ⟨y.1, hV_sub y.2⟩) ∧
      (∀ y : V, (Φ y).1 = atlasHoloTrans A hn j k y.1) ∧
      Φ ⟨z.1, hzV⟩ = w ∧
      ContDiffAt ℂ ∞ (atlasHoloTrans A hn j k) z.1 ∧
      holoJac Φ ⟨z.1, hzV⟩ =
        Matrix.of (fun r a ↦ fderiv ℝ (atlasHoloTrans A hn j k) z.1 (stdReVec a) r) := by
  have hψj := atlasHoloChart_isLocalDiffeomorph A hn j
  have hψk := atlasHoloChart_isLocalDiffeomorph A hn k
  let inv := (hψk w).localInverse
  let V_sub : Set (atlasHoloDom A hn j) := atlasHoloChart A hn j ⁻¹' inv.source
  have hV_sub_open : IsOpen V_sub :=
    (hψk w).localInverse_open_source.preimage hψj.contMDiff.continuous
  let V : Opens (Fin n → ℂ) :=
    ⟨Subtype.val '' V_sub, (atlasHoloDom A hn j).isOpen.isOpenMap_subtype_val _ hV_sub_open⟩
  have hV_sub : (V : Set (Fin n → ℂ)) ⊆ atlasHoloDom A hn j := by
    rintro y ⟨u, _, rfl⟩; exact u.2
  have hzV : z.1 ∈ V := by
    refine ⟨z, ?_, rfl⟩
    change atlasHoloChart A hn j z ∈ inv.source
    rw [hzw]
    exact (hψk w).localInverse_mem_source
  let inc : V → atlasHoloDom A hn j := fun y ↦ ⟨y.1, hV_sub y.2⟩
  have hinc_cd : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ inc := by
    rw [← TauCeti.ContMDiff.subtypeVal_comp_iff]
    exact contMDiff_subtype_val
  let Φ : V → atlasHoloDom A hn k := fun y ↦ inv (atlasHoloChart A hn j (inc y))
  have hΦ_maps : ∀ y : V, atlasHoloChart A hn j (inc y) ∈ inv.source := fun y ↦ by
    rcases y.2 with ⟨u, hu, huy⟩
    have hu_eq : inc y = u := Subtype.ext huy.symm
    rw [hu_eq]; exact hu
  have hΦ_cd : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ Φ := fun y ↦
    ((hψk w).contMDiffOn_localInverse.contMDiffAt
      ((hψk w).localInverse_open_source.mem_nhds (hΦ_maps y))).comp y
      ((hψj.contMDiff.comp hinc_cd) y)
  have hΦ_chart : ∀ y : V, atlasHoloChart A hn k (Φ y) = atlasHoloChart A hn j (inc y) := fun y ↦
    (hψk w).localInverse_right_inv (hΦ_maps y)
  have hΦ_val : ∀ y : V, (Φ y).1 = atlasHoloTrans A hn j k y.1 := fun y ↦ by
    dsimp only [atlasHoloTrans]
    have h1 := hΦ_chart y
    rw [atlasHoloChart_apply, atlasHoloChart_apply] at h1
    have hmem : atlasHoloEquiv E hn (Φ y).1 ∈ A.chartClosedBall3 k :=
      A.chartBall3_subset_chartClosedBall3 k (A.chartBall2_subset_chartBall3 k
        ((mem_atlasHoloDom A hn k (Φ y).1).mp (Φ y).2))
    rw [← h1, A.chartCoord_chartInv k hmem, ContinuousLinearEquiv.symm_apply_apply]
  have hΦ_z : Φ ⟨z.1, hzV⟩ = w := by
    dsimp only [Φ, inc]
    have hz_eq : (⟨z.1, hV_sub hzV⟩ : atlasHoloDom A hn j) = z := Subtype.ext rfl
    rw [hz_eq, hzw]
    exact (hψk w).localInverse_left_inv (hψk w).localInverse_mem_target
  have hev : (extZero (F := Fin n → ℂ) (fun y : V ↦ (Φ y : Fin n → ℂ))) =ᶠ[𝓝 z.1]
      atlasHoloTrans A hn j k := by
    filter_upwards [V.isOpen.mem_nhds hzV] with y hy
    rw [extZero_of_mem _ hy]
    exact hΦ_val ⟨y, hy⟩
  have hcd_ext : ContDiffAt ℂ ∞ (extZero (F := Fin n → ℂ) (fun y : V ↦ (Φ y : Fin n → ℂ))) z.1 := by
    have hsub : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞
        (extZero (F := Fin n → ℂ) (fun y : V ↦ (Φ y : Fin n → ℂ)) ∘ Subtype.val) ⟨z.1, hzV⟩ := by
      have hval := ((contMDiff_subtype_val (U := atlasHoloDom A hn k)).comp hΦ_cd).contMDiffAt
        (x := ⟨z.1, hzV⟩)
      simpa only [Function.comp_def, extZero_coe] using hval
    have hopen := ((contDiffWithinAt_localInvariantProp (I := 𝓘(ℂ, Fin n → ℂ))
      (I' := 𝓘(ℂ, Fin n → ℂ)) (n := ∞)).liftPropAt_iff_comp_subtype_val (U := V)
      (extZero (F := Fin n → ℂ) (fun y : V ↦ (Φ y : Fin n → ℂ))) ⟨z.1, hzV⟩).2 hsub
    exact contMDiffAt_iff_contDiffAt.mp hopen
  have hcd_trans : ContDiffAt ℂ ∞ (atlasHoloTrans A hn j k) z.1 :=
    hcd_ext.congr_of_eventuallyEq hev.symm
  have hJ_eq : holoJac Φ ⟨z.1, hzV⟩ =
      Matrix.of (fun r a ↦ fderiv ℝ (atlasHoloTrans A hn j k) z.1 (stdReVec a) r) := by
    ext r a
    rw [holoJac_apply, Matrix.of_apply, hev.fderiv_eq]
  exact ⟨V, hV_sub, hzV, Φ, hΦ_cd, hΦ_chart, hΦ_val, hΦ_z, hcd_trans, hJ_eq⟩

omit [T2Space M] in
private lemma atlasHoloTrans_holo_local {n : ℕ} (A : TauCeti.Manifold.ManifoldAtlas 𝓘(ℝ, E) M)
    (hn : Module.finrank ℂ E = n) {j k : Fin A.count}
    {z : atlasHoloDom A hn j} {w : atlasHoloDom A hn k}
    (hzw : atlasHoloChart A hn j z = atlasHoloChart A hn k w) :
    ∃ (V : Opens (Fin n → ℂ)) (hV_sub : (V : Set (Fin n → ℂ)) ⊆ atlasHoloDom A hn j)
      (hzV : z.1 ∈ V) (Φ : V → atlasHoloDom A hn k),
      ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ Φ ∧
      (∀ y : V, atlasHoloChart A hn k (Φ y) = atlasHoloChart A hn j ⟨y.1, hV_sub y.2⟩) ∧
      (∀ y : V, (Φ y).1 = atlasHoloTrans A hn j k y.1) ∧
      Φ ⟨z.1, hzV⟩ = w ∧
      ContDiffAt ℂ ∞ (atlasHoloTrans A hn j k) z.1 ∧
      holoJac Φ ⟨z.1, hzV⟩ =
        Matrix.of (fun r a ↦ fderiv ℝ (atlasHoloTrans A hn j k) z.1 (stdReVec a) r) ∧
      IsUnit (holoJac Φ ⟨z.1, hzV⟩).det := by
  obtain ⟨V, hV_sub, hzV, Φ, hΦ_cd, hΦ_chart, hΦ_val, hΦ_z, hcd_trans, hJ_eq⟩ :=
    atlasHoloTrans_holo_local_step A hn hzw
  obtain ⟨_, _, _, _, _, _, _, _, hcd_inv, _⟩ :=
    atlasHoloTrans_holo_local_step A hn hzw.symm
  have hcomp_ev : (atlasHoloTrans A hn k j ∘ atlasHoloTrans A hn j k) =ᶠ[𝓝 z.1] id := by
    filter_upwards [V.isOpen.mem_nhds hzV] with y hy
    have h1 : atlasHoloTrans A hn j k y = (Φ ⟨y, hy⟩).1 := (hΦ_val ⟨y, hy⟩).symm
    change atlasHoloTrans A hn k j (atlasHoloTrans A hn j k y) = y
    rw [h1, atlasHoloTrans]
    have h2 : TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center k)
        (atlasHoloEquiv E hn (Φ ⟨y, hy⟩).1) = atlasHoloChart A hn j ⟨y, hV_sub hy⟩ := by
      rw [← atlasHoloChart_apply, hΦ_chart ⟨y, hy⟩]
    rw [h2, atlasHoloChart_apply]
    have hmem : atlasHoloEquiv E hn y ∈ A.chartClosedBall3 j :=
      A.chartBall3_subset_chartClosedBall3 j (A.chartBall2_subset_chartBall3 j
        ((mem_atlasHoloDom A hn j y).mp (hV_sub hy)))
    rw [A.chartCoord_chartInv j hmem, ContinuousLinearEquiv.symm_apply_apply]
  have hval_z : atlasHoloTrans A hn j k z.1 = w.1 := by
    rw [← hΦ_val ⟨z.1, hzV⟩, hΦ_z]
  have hdiff1 : DifferentiableAt ℂ (atlasHoloTrans A hn j k) z.1 :=
    hcd_trans.differentiableAt (by simp)
  have hdiff2 : DifferentiableAt ℂ (atlasHoloTrans A hn k j) (atlasHoloTrans A hn j k z.1) := by
    rw [hval_z]; exact hcd_inv.differentiableAt (by simp)
  have hcomp_deriv :
      (fderiv ℝ (atlasHoloTrans A hn k j) w.1).comp (fderiv ℝ (atlasHoloTrans A hn j k) z.1) =
        ContinuousLinearMap.id ℝ (Fin n → ℂ) := by
    rw [← hval_z, ← fderiv_comp z.1 (hdiff2.restrictScalars ℝ) (hdiff1.restrictScalars ℝ),
      hcomp_ev.fderiv_eq, fderiv_id]
  have h1C : ∀ v : Fin n → ℂ,
      fderiv ℝ (atlasHoloTrans A hn j k) z.1 v =
        ∑ r : Fin n, (v r) • fderiv ℝ (atlasHoloTrans A hn j k) z.1 (stdReVec r) := fun v ↦ by
    have hlin : fderiv ℝ (atlasHoloTrans A hn j k) z.1 =
        (fderiv ℂ (atlasHoloTrans A hn j k) z.1).restrictScalars ℝ :=
      (hdiff1.hasFDerivAt.restrictScalars ℝ).fderiv
    rw [hlin]
    have hv : v = ∑ r : Fin n, (v r) • stdReVec r := by
      ext i; simp [Finset.sum_apply]
    conv_lhs => rw [hv]
    simp [map_sum, map_smul]
  have h2C : ∀ v : Fin n → ℂ,
      fderiv ℝ (atlasHoloTrans A hn k j) w.1 v =
        ∑ r : Fin n, (v r) • fderiv ℝ (atlasHoloTrans A hn k j) w.1 (stdReVec r) := fun v ↦ by
    have hlin : fderiv ℝ (atlasHoloTrans A hn k j) w.1 =
        (fderiv ℂ (atlasHoloTrans A hn k j) w.1).restrictScalars ℝ :=
      ((hcd_inv.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ).fderiv
    rw [hlin]
    have hv : v = ∑ r : Fin n, (v r) • stdReVec r := by
      ext i; simp [Finset.sum_apply]
    conv_lhs => rw [hv]
    simp [map_sum, map_smul]
  let J₁ : Matrix (Fin n) (Fin n) ℂ := holoJac Φ ⟨z.1, hzV⟩
  let J₂ : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun r a ↦ fderiv ℝ (atlasHoloTrans A hn k j) w.1 (stdReVec a) r
  have hmul : J₂ * J₁ = 1 := by
    ext i a
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hstep := congrArg (fun L : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) ↦ L (stdReVec a) i) hcomp_deriv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hstep
    rw [h2C (fderiv ℝ (atlasHoloTrans A hn j k) z.1 (stdReVec a))] at hstep
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hstep
    have hsum_eq : ∑ r : Fin n, J₂ i r * J₁ r a =
        ∑ r : Fin n, fderiv ℝ (atlasHoloTrans A hn j k) z.1 (stdReVec a) r *
          fderiv ℝ (atlasHoloTrans A hn k j) w.1 (stdReVec r) i := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [J₁, J₂]
      rw [hJ_eq, Matrix.of_apply, Matrix.of_apply, mul_comm]
    rw [hsum_eq, hstep]
    by_cases hia : i = a <;> simp [hia]
  have hunit : IsUnit J₁.det := by
    have hdet : J₂.det * J₁.det = 1 := by rw [← Matrix.det_mul, hmul, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr fun h0 ↦ by rw [h0, mul_zero] at hdet; exact zero_ne_one hdet
  exact ⟨V, hV_sub, hzV, Φ, hΦ_cd, hΦ_chart, hΦ_val, hΦ_z, hcd_trans, hJ_eq, hunit⟩

omit [T2Space M] in
/-- Across overlapping holomorphic atlas charts, both positive-definiteness of `H_σ + W_f` and
`det(1 + H_σ⁻¹ W_f)` are chart-invariant for every `C²` real function `f` on `M`. -/
theorem atlasHolo_posDef_and_logDet_invariant {n : ℕ}
    (A : TauCeti.Manifold.ManifoldAtlas 𝓘(ℝ, E) M) (hn : Module.finrank ℂ E = n)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 f)
    {j k : Fin A.count} {z : atlasHoloDom A hn j} {w : atlasHoloDom A hn k}
    (hzw : atlasHoloChart A hn j z = atlasHoloChart A hn k w) :
    let Hj := hermMat (atlasPullbackForm A hn σ j) z
    let Hk := hermMat (atlasPullbackForm A hn σ k) w
    let Wj := wirtHess (extZero (F := ℝ) (fun y : atlasHoloDom A hn j ↦
      f (atlasHoloChart A hn j y))) z.1
    let Wk := wirtHess (extZero (F := ℝ) (fun y : atlasHoloDom A hn k ↦
      f (atlasHoloChart A hn k y))) w.1
    ((Hj + Wj).PosDef ↔ (Hk + Wk).PosDef) ∧
    (1 + Hj⁻¹ * Wj).det = (1 + Hk⁻¹ * Wk).det := by
  intro Hj Hk Wj Wk
  obtain ⟨V, hV_sub, hzV, Φ, hΦ_cd, hΦ_chart, hΦ_val, hΦ_z, hcd_trans, hJ_eq, hJ_unit⟩ :=
    atlasHoloTrans_holo_local A hn hzw
  let J : Matrix (Fin n) (Fin n) ℂ := holoJac Φ ⟨z.1, hzV⟩
  have hσj := hσ.mpullback_of_isLocalDiffeomorph (atlasHoloChart_isLocalDiffeomorph A hn j)
  have hσk := hσ.mpullback_of_isLocalDiffeomorph (atlasHoloChart_isLocalDiffeomorph A hn k)
  let inc : V → atlasHoloDom A hn j := fun y ↦ ⟨y.1, hV_sub y.2⟩
  have hinc_cd : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ inc := by
    rw [← TauCeti.ContMDiff.subtypeVal_comp_iff]; exact contMDiff_subtype_val
  have hinc_R : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ inc := by
    simpa using hinc_cd.restrictScalars ℝ
  have hΦ_R : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ Φ := by
    simpa using hΦ_cd.restrictScalars ℝ
  have hpull_eq :
      SmoothForm.mpullback Φ hΦ_R (atlasPullbackForm A hn σ k) =
        SmoothForm.mpullback inc hinc_R (atlasPullbackForm A hn σ j) := by
    have hk_cd : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) ∞ (atlasHoloChart A hn k) :=
      ((atlasHoloChart_isLocalDiffeomorph A hn k).restrictScalars ℝ).contMDiff
    have hj_cd : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) ∞ (atlasHoloChart A hn j) :=
      ((atlasHoloChart_isLocalDiffeomorph A hn j).restrictScalars ℝ).contMDiff
    have hcomp_k := congrArg (fun L ↦ L σ)
      (SmoothForm.mpullback_comp Φ (atlasHoloChart A hn k) hΦ_R hk_cd)
    have hcomp_j := congrArg (fun L ↦ L σ)
      (SmoothForm.mpullback_comp inc (atlasHoloChart A hn j) hinc_R hj_cd)
    change SmoothForm.mpullback Φ hΦ_R (SmoothForm.mpullback (atlasHoloChart A hn k) hk_cd σ) =
      SmoothForm.mpullback inc hinc_R (SmoothForm.mpullback (atlasHoloChart A hn j) hj_cd σ)
    change SmoothForm.mpullback (atlasHoloChart A hn k ∘ Φ) (hk_cd.comp hΦ_R) σ =
      SmoothForm.mpullback Φ hΦ_R
        (SmoothForm.mpullback (atlasHoloChart A hn k) hk_cd σ) at hcomp_k
    change SmoothForm.mpullback (atlasHoloChart A hn j ∘ inc) (hj_cd.comp hinc_R) σ =
      SmoothForm.mpullback inc hinc_R
        (SmoothForm.mpullback (atlasHoloChart A hn j) hj_cd σ) at hcomp_j
    rw [← hcomp_k, ← hcomp_j]
    have hmp_congr : ∀ {f₁ f₂ : V → M} (hf₁ : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) ∞ f₁)
        (hf₂ : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) ∞ f₂), f₁ = f₂ →
        SmoothForm.mpullback f₁ hf₁ σ = SmoothForm.mpullback f₂ hf₂ σ := by
      rintro f₁ _ hf₁ hf₂ rfl; rfl
    exact hmp_congr _ _ (funext hΦ_chart)
  have hH_rel : Hj = Jᴴ * Hk * J := by
    have h1 := hermMat_mpullback_holo hΦ_cd hσk.invariant ⟨z.1, hzV⟩
    have h2 := hermMat_mpullback_holo hinc_cd hσj.invariant ⟨z.1, hzV⟩
    have hinc_jac : holoJac inc ⟨z.1, hzV⟩ = 1 := by
      ext r a
      rw [holoJac_apply, Matrix.one_apply]
      have hev : (extZero (F := Fin n → ℂ) (fun y : V ↦ (inc y : Fin n → ℂ))) =ᶠ[𝓝 z.1] id := by
        filter_upwards [V.isOpen.mem_nhds hzV] with y hy
        rw [extZero_of_mem _ hy]; rfl
      rw [hev.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply]
      by_cases hra : r = a <;> simp [hra]
    have hinc_z : inc ⟨z.1, hzV⟩ = z := Subtype.ext rfl
    rw [hΦ_z] at h1
    change hermMat (SmoothForm.mpullback Φ hΦ_R (atlasPullbackForm A hn σ k)) ⟨z.1, hzV⟩ =
      Jᴴ * Hk * J at h1
    change hermMat (SmoothForm.mpullback inc hinc_R (atlasPullbackForm A hn σ j)) ⟨z.1, hzV⟩ =
      (holoJac inc ⟨z.1, hzV⟩)ᴴ * hermMat (atlasPullbackForm A hn σ j) (inc ⟨z.1, hzV⟩) *
        holoJac inc ⟨z.1, hzV⟩ at h2
    rw [hpull_eq, h2, hinc_jac, hinc_z, Matrix.conjTranspose_one, Matrix.one_mul,
      Matrix.mul_one] at h1
    exact h1
  have hW_rel : Wj = Jᴴ * Wk * J := by
    let fj : (Fin n → ℂ) → ℝ := extZero (F := ℝ) (fun y : atlasHoloDom A hn j ↦
      f (atlasHoloChart A hn j y))
    let fk : (Fin n → ℂ) → ℝ := extZero (F := ℝ) (fun y : atlasHoloDom A hn k ↦
      f (atlasHoloChart A hn k y))
    have hev : fj =ᶠ[𝓝 z.1] (fk ∘ atlasHoloTrans A hn j k) := by
      filter_upwards [V.isOpen.mem_nhds hzV] with y hy
      dsimp only [fj, fk, Function.comp_apply]
      rw [extZero_of_mem _ (hV_sub hy), ← hΦ_val ⟨y, hy⟩, extZero_of_mem _ (Φ ⟨y, hy⟩).2,
        hΦ_chart ⟨y, hy⟩]
    have hfk_cd : ContDiffAt ℝ 2 fk w.1 :=
      contDiffAt_extZero_of_contMDiffAt ((hf.comp
        (((atlasHoloChart_isLocalDiffeomorph A hn k).restrictScalars ℝ).contMDiff.of_le
          (by simp))).contMDiffAt)
    have hval_z : atlasHoloTrans A hn j k z.1 = w.1 := by
      rw [← hΦ_val ⟨z.1, hzV⟩, hΦ_z]
    have hcomp_w := wirtHess_comp_holo (f := fk) (Φ := atlasHoloTrans A hn j k) (z := z.1)
      (hval_z.symm ▸ hfk_cd) (hcd_trans.of_le (by simp))
    dsimp only [Wj, Wk]
    rw [wirtHess_congr_of_eventuallyEq hev, hcomp_w, hval_z, ← hJ_eq]
  have hJ_mul_inv : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hJ_unit
  have hJ_inv_mul : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J hJ_unit
  have hJH_unit : IsUnit Jᴴ.det := by
    rw [Matrix.det_conjTranspose, Complex.star_def]
    exact hJ_unit.map (starRingEnd ℂ)
  have hJH_mul_inv : Jᴴ * (Jᴴ)⁻¹ = 1 := Matrix.mul_nonsing_inv Jᴴ hJH_unit
  have hHj_pos : Hj.PosDef := hermMat_posDef hσj z
  have hHk_pos : Hk.PosDef := hermMat_posDef hσk w
  have hHk_unit : IsUnit Hk.det := isUnit_iff_ne_zero.mpr hHk_pos.det_pos.ne'
  have hHj_inv : Hj⁻¹ = J⁻¹ * Hk⁻¹ * (Jᴴ)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [hH_rel]
    calc (Jᴴ * Hk * J) * (J⁻¹ * Hk⁻¹ * (Jᴴ)⁻¹)
        = Jᴴ * Hk * (J * J⁻¹) * Hk⁻¹ * (Jᴴ)⁻¹ := by simp [Matrix.mul_assoc]
      _ = Jᴴ * (Hk * Hk⁻¹) * (Jᴴ)⁻¹ := by rw [hJ_mul_inv, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = Jᴴ * (Jᴴ)⁻¹ := by rw [Matrix.mul_nonsing_inv Hk hHk_unit, Matrix.mul_one]
      _ = 1 := hJH_mul_inv
  constructor
  · have hsum : Hj + Wj = Jᴴ * (Hk + Wk) * J := by
      rw [hH_rel, hW_rel, Matrix.mul_add, Matrix.add_mul]
    rw [hsum, Matrix.posDef_iff_dotProduct_mulVec, Matrix.posDef_iff_dotProduct_mulVec]
    have hH_iff : (Jᴴ * (Hk + Wk) * J).IsHermitian ↔ (Hk + Wk).IsHermitian := by
      constructor
      · intro h
        have h1 : (Jᴴ)⁻¹ * (Jᴴ * (Hk + Wk) * J) * J⁻¹ = Hk + Wk := by
          calc (Jᴴ)⁻¹ * (Jᴴ * (Hk + Wk) * J) * J⁻¹
              = ((Jᴴ)⁻¹ * Jᴴ) * (Hk + Wk) * (J * J⁻¹) := by simp [Matrix.mul_assoc]
            _ = Hk + Wk := by
                rw [Matrix.nonsing_inv_mul Jᴴ hJH_unit, hJ_mul_inv, Matrix.one_mul, Matrix.mul_one]
        rw [← h1]
        have hinvH : ((Jᴴ)⁻¹)ᴴ = J⁻¹ := by
          rw [← Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_conjTranspose]
        change ((Jᴴ)⁻¹ * (Jᴴ * (Hk + Wk) * J) * J⁻¹)ᴴ = _
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, h.eq, hinvH,
          Matrix.conjTranspose_nonsing_inv]
        simp only [Matrix.mul_assoc]
      · intro h
        change (Jᴴ * (Hk + Wk) * J)ᴴ = _
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          h.eq, Matrix.mul_assoc]
    have hquad (v : Fin n → ℂ) :
        star v ⬝ᵥ ((Jᴴ * (Hk + Wk) * J) *ᵥ v) = star (J *ᵥ v) ⬝ᵥ ((Hk + Wk) *ᵥ (J *ᵥ v)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
    constructor
    · rintro ⟨hH, hpos⟩
      refine ⟨hH_iff.mp hH, fun v hv ↦ ?_⟩
      let u := J⁻¹ *ᵥ v
      have hu : u ≠ 0 := by
        intro hu0
        apply hv
        have h1 := congrArg (J *ᵥ ·) hu0
        rw [Matrix.mulVec_mulVec, hJ_mul_inv, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
        exact h1
      have hJu : J *ᵥ u = v := by
        dsimp only [u]; rw [Matrix.mulVec_mulVec, hJ_mul_inv, Matrix.one_mulVec]
      have h := hpos hu
      rwa [hquad u, hJu] at h
    · rintro ⟨hH, hpos⟩
      refine ⟨hH_iff.mpr hH, fun v hv ↦ ?_⟩
      have hJv : J *ᵥ v ≠ 0 := by
        intro h0
        apply hv
        have h1 := congrArg (J⁻¹ *ᵥ ·) h0
        rw [Matrix.mulVec_mulVec, hJ_inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
        exact h1
      rw [hquad v]
      exact hpos hJv
  · have hconj : 1 + Hj⁻¹ * Wj = J⁻¹ * (1 + Hk⁻¹ * Wk) * J := by
      rw [hHj_inv, hW_rel]
      have hterm : (J⁻¹ * Hk⁻¹ * (Jᴴ)⁻¹) * (Jᴴ * Wk * J) = J⁻¹ * (Hk⁻¹ * Wk) * J := by
        calc (J⁻¹ * Hk⁻¹ * (Jᴴ)⁻¹) * (Jᴴ * Wk * J)
            = J⁻¹ * Hk⁻¹ * ((Jᴴ)⁻¹ * Jᴴ) * Wk * J := by simp [Matrix.mul_assoc]
          _ = J⁻¹ * (Hk⁻¹ * Wk) * J := by
              rw [Matrix.nonsing_inv_mul Jᴴ hJH_unit, Matrix.mul_one]; simp [Matrix.mul_assoc]
      rw [hterm, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hJ_inv_mul]
    rw [hconj, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    have hne : J.det ≠ 0 := isUnit_iff_ne_zero.mp hJ_unit
    rw [mul_right_comm, inv_mul_cancel₀ hne, one_mul]

end AtlasTransitions

/-! ### Chart Wirtinger and Relative Hessian CLMs -/

section ChartRelHessian

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M]

/-- Real-linear map turning a continuous bilinear form on `E_d` into the Wirtinger Hessian matrix
pulled back along `atlasHoloEquiv E hn`. -/
private def wirtHessOfMultilinearCLM {n : ℕ} (hn : Module.finrank ℂ E = n) :
    (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) [×2]→L[ℝ] ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  let vRe (a : Fin n) := atlasHoloEquiv E hn (stdReVec a)
  let vIm (a : Fin n) := atlasHoloEquiv E hn (stdImVec a)
  let M_norm : ℝ := ‖(atlasHoloEquiv E hn).toContinuousLinearMap‖
  LinearMap.mkContinuous
    { toFun := fun Q ↦ Matrix.of fun a b ↦
        ((2⁻¹ : ℝ) * (Q ![vRe a, vRe b] + Q ![vIm a, vIm b]) : ℂ) +
          Complex.I * ((2⁻¹ : ℝ) * (Q ![vIm a, vRe b] - Q ![vRe a, vIm b]) : ℂ)
      map_add' := fun Q₁ Q₂ ↦ by
        ext a b; simp only [Matrix.of_apply, Matrix.add_apply, add_apply]; push_cast; ring
      map_smul' := fun c Q ↦ by
        ext a b
        simp only [Matrix.of_apply, Matrix.smul_apply, smul_apply,
          RingHom.id_apply, smul_eq_mul, Complex.real_smul]
        push_cast; ring }
    (2 * (M_norm * M_norm)) fun Q ↦ by
      have hM_nn : 0 ≤ M_norm := norm_nonneg _
      rw [Matrix.norm_le_iff (by positivity)]
      intro a b
      have hstd (w : Fin n → ℂ) (hw : ‖w‖ ≤ 1) : ‖atlasHoloEquiv E hn w‖ ≤ M_norm :=
        ((atlasHoloEquiv E hn).toContinuousLinearMap.le_opNorm w).trans
          (by simpa [M_norm] using mul_le_mul_of_nonneg_left hw hM_nn)
      have hstdRe (r : Fin n) : ‖vRe r‖ ≤ M_norm := hstd _ <| by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro s; by_cases hrs : s = r <;> simp [hrs]
      have hstdIm (r : Fin n) : ‖vIm r‖ ≤ M_norm := hstd _ <| by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro s; by_cases hrs : s = r <;> simp [hrs]
      have hQ_le (u₁ u₂ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (hu₁ : ‖u₁‖ ≤ M_norm) (hu₂ : ‖u₂‖ ≤ M_norm) :
          ‖Q ![u₁, u₂]‖ ≤ M_norm * M_norm * ‖Q‖ := by
        calc ‖Q ![u₁, u₂]‖ ≤ ‖Q‖ * ∏ i : Fin 2, ‖(![u₁, u₂] : Fin 2 → _) i‖ := Q.le_opNorm _
          _ = ‖Q‖ * (‖u₁‖ * ‖u₂‖) := by simp [Fin.prod_univ_two]
          _ ≤ ‖Q‖ * (M_norm * M_norm) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hu₁ hu₂ (norm_nonneg _) hM_nn) (norm_nonneg _)
          _ = M_norm * M_norm * ‖Q‖ := by ring
      have h1 := hQ_le (vRe a) (vRe b) (hstdRe a) (hstdRe b)
      have h2 := hQ_le (vIm a) (vIm b) (hstdIm a) (hstdIm b)
      have h3 := hQ_le (vIm a) (vRe b) (hstdIm a) (hstdRe b)
      have h4 := hQ_le (vRe a) (vIm b) (hstdRe a) (hstdIm b)
      rw [Real.norm_eq_abs] at h1 h2 h3 h4
      change ‖((2⁻¹ : ℝ) * (Q ![vRe a, vRe b] + Q ![vIm a, vIm b]) : ℂ) +
        Complex.I * ((2⁻¹ : ℝ) * (Q ![vIm a, vRe b] - Q ![vRe a, vIm b]) : ℂ)‖ ≤ _
      have htri := norm_add_le
        (((2⁻¹ : ℝ) * (Q ![vRe a, vRe b] + Q ![vIm a, vIm b]) : ℂ))
        (Complex.I * ((2⁻¹ : ℝ) * (Q ![vIm a, vRe b] - Q ![vRe a, vIm b]) : ℂ))
      rw [norm_mul Complex.I, Complex.norm_I, one_mul, norm_mul, norm_mul,
        ← Complex.ofReal_add, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < 2⁻¹)] at htri
      have ha1 : |Q ![vRe a, vRe b] + Q ![vIm a, vIm b]| ≤ 2 * (M_norm * M_norm * ‖Q‖) :=
        (abs_add_le _ _).trans (by linarith)
      have ha2 : |Q ![vIm a, vRe b] - Q ![vRe a, vIm b]| ≤ 2 * (M_norm * M_norm * ‖Q‖) :=
        (abs_sub _ _).trans (by linarith)
      rw [← Complex.ofReal_add, ← Complex.ofReal_sub]; linarith

private lemma wirtHessOfMultilinearCLM_apply {n : ℕ} (hn : Module.finrank ℂ E = n)
    (Q : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) [×2]→L[ℝ] ℝ) (a b : Fin n) :
    wirtHessOfMultilinearCLM hn Q a b =
      ((2⁻¹ : ℝ) * (Q ![atlasHoloEquiv E hn (stdReVec a), atlasHoloEquiv E hn (stdReVec b)] +
        Q ![atlasHoloEquiv E hn (stdImVec a), atlasHoloEquiv E hn (stdImVec b)]) : ℂ) +
      Complex.I * ((2⁻¹ : ℝ) *
        (Q ![atlasHoloEquiv E hn (stdImVec a), atlasHoloEquiv E hn (stdReVec b)] -
         Q ![atlasHoloEquiv E hn (stdReVec a), atlasHoloEquiv E hn (stdImVec b)]) : ℂ) := rfl

private lemma wirtHessOfMultilinearCLM_iteratedFDeriv_eq {n : ℕ} (hn : Module.finrank ℂ E = n)
    {f : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hf : ContDiffAt ℝ 2 f y) :
    wirtHessOfMultilinearCLM hn (iteratedFDeriv ℝ 2 f y) =
      wirtHess (f ∘ atlasHoloEquiv E hn) ((atlasHoloEquiv E hn).symm y) := by
  let L := (atlasHoloEquiv E hn).toContinuousLinearMap
  let z := (atlasHoloEquiv E hn).symm y
  have hLz : L z = y := ContinuousLinearEquiv.apply_symm_apply _ y
  have hcomp_cd : ContDiffAt ℝ 2 (f ∘ L) z :=
    (hLz.symm ▸ hf).comp z L.contDiff.contDiffAt
  have hD2 (u v : Fin n → ℂ) :
      fderiv ℝ (fderiv ℝ (f ∘ L)) z u v = fderiv ℝ (fderiv ℝ f) y (L u) (L v) := by
    have hev : (fun w ↦ fderiv ℝ (f ∘ L) w v) =ᶠ[𝓝 z] (fun w ↦ fderiv ℝ f (L w) (L v)) := by
      have hf1 : ∀ᶠ w in 𝓝 y, DifferentiableAt ℝ f w :=
        (hf.eventually (by simp : (2 : ℕ∞ω) ≠ ∞)).mono fun w hw ↦ hw.differentiableAt (by simp)
      filter_upwards [L.continuous.continuousAt.eventually (hLz ▸ hf1)] with w hw
      rw [fderiv_comp w hw L.differentiableAt, L.fderiv, ContinuousLinearMap.comp_apply]
    have hdiff_d1 : DifferentiableAt ℝ (fderiv ℝ f) y :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hcomp_d : HasFDerivAt (fun w ↦ fderiv ℝ f (L w) (L v))
        (((ContinuousLinearMap.apply ℝ ℝ (L v)).comp (fderiv ℝ (fderiv ℝ f) y)).comp L) z := by
      have hdiff_Lz : DifferentiableAt ℝ (fderiv ℝ f) (L z) := hLz.symm ▸ hdiff_d1
      have h1 : HasFDerivAt (fun w ↦ fderiv ℝ f (L w)) ((fderiv ℝ (fderiv ℝ f) y).comp L) z := by
        have h := hdiff_Lz.hasFDerivAt.comp z L.hasFDerivAt
        rwa [hLz] at h
      exact (ContinuousLinearMap.apply ℝ ℝ (L v)).hasFDerivAt.comp z h1
    have h2 : fderiv ℝ (fun w ↦ fderiv ℝ (f ∘ L) w v) z u =
        fderiv ℝ (fderiv ℝ f) y (L u) (L v) := by
      rw [hev.fderiv_eq, hcomp_d.fderiv]; rfl
    have h3 : fderiv ℝ (fderiv ℝ (f ∘ L)) z u v = fderiv ℝ (fun w ↦ fderiv ℝ (f ∘ L) w v) z u := by
      have hd : DifferentiableAt ℝ (fderiv ℝ (f ∘ L)) z :=
        (hcomp_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      exact ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z hd.hasFDerivAt).fderiv.symm ▸ rfl
    exact h3.trans h2
  change wirtHessOfMultilinearCLM hn (iteratedFDeriv ℝ 2 f y) = wirtHess (f ∘ L) z
  ext a b
  rw [wirtHess_eq_fderiv_fderiv hcomp_cd, wirtHessOfMultilinearCLM_apply]
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply,
    iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  change ((2⁻¹ : ℝ) * (fderiv ℝ (fderiv ℝ f) y (L (stdReVec a)) (L (stdReVec b)) +
      fderiv ℝ (fderiv ℝ f) y (L (stdImVec a)) (L (stdImVec b))) : ℂ) +
    Complex.I * ((2⁻¹ : ℝ) * (fderiv ℝ (fderiv ℝ f) y (L (stdImVec a)) (L (stdReVec b)) -
      fderiv ℝ (fderiv ℝ f) y (L (stdReVec a)) (L (stdImVec b))) : ℂ) = _
  rw [hD2, hD2, hD2, hD2]

/-- Local Wirtinger Hessian of the `k`-th localized chart piece `u.chart k`, landing in
`supportedHolderSubmodule α (A.chartSupport k)`. -/
private def localWirtHessCLM {n : ℕ} (A : TauCeti.Manifold.ManifoldAtlas 𝓘(ℝ, E) M)
    (hn : Module.finrank ℂ E = n) {α : ℝ≥0} (k : Fin A.count) :
    TauCeti.Manifold.ManifoldCkHolder 2 A α →L[ℝ]
      supportedHolderSubmodule (Y := Matrix (Fin n) (Fin n) ℂ) α (A.chartSupport k) :=
  let L := (HolderSpace.compLeftL (wirtHessOfMultilinearCLM hn)).comp
    ((CkHolderSpace.iteratedFDerivHolderL (k := 2) (α := α)).comp
      (TauCeti.Manifold.ManifoldCkHolder.chartCLM 2 A α k))
  have hcomp_eval : ∀ (u : TauCeti.Manifold.ManifoldCkHolder 2 A α)
      (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
      L u y = wirtHessOfMultilinearCLM hn (iteratedFDeriv ℝ 2 (u.chart k : _ → ℝ) y) :=
    fun u y ↦ by
      have h1 : L u y = wirtHessOfMultilinearCLM hn
          ((CkHolderSpace.iteratedFDerivHolderL (k := 2) (α := α)
            (TauCeti.Manifold.ManifoldCkHolder.chartCLM 2 A α k u)) y) :=
        HolderSpace.compLeftL_apply (wirtHessOfMultilinearCLM hn) _ y
      rw [h1, CkHolderSpace.iteratedFDerivHolderL_apply, CkHolderSpace.iteratedFDerivHolder_apply,
        TauCeti.Manifold.ManifoldCkHolder.chartCLM_apply]
  have hsupp : ∀ u : TauCeti.Manifold.ManifoldCkHolder 2 A α,
      L u ∈ supportedHolderSubmodule (Y := Matrix (Fin n) (Fin n) ℂ) α (A.chartSupport k) :=
    fun u ↦ by
      rw [mem_supportedHolderSubmodule_iff]
      intro y hy
      rw [hcomp_eval u y, u.iteratedFDeriv_chart_eq_zero_of_notMem k 2 hy, map_zero]
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨L u, hsupp u⟩
      map_add' := fun u v ↦ Subtype.ext (map_add L u v)
      map_smul' := fun c u ↦ Subtype.ext (map_smul L c u) }
    ‖L‖ fun u ↦ L.le_opNorm u

omit [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] in
private lemma localWirtHessCLM_apply {n : ℕ} (A : TauCeti.Manifold.ManifoldAtlas 𝓘(ℝ, E) M)
    (hn : Module.finrank ℂ E = n) {α : ℝ≥0} (k : Fin A.count)
    (u : TauCeti.Manifold.ManifoldCkHolder 2 A α)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    (localWirtHessCLM A hn k u : HolderSpace α _ (Matrix (Fin n) (Fin n) ℂ)) y =
      wirtHess ((u.chart k : _ → ℝ) ∘ atlasHoloEquiv E hn) ((atlasHoloEquiv E hn).symm y) := by
  have h1 : (localWirtHessCLM A hn k u : HolderSpace α _ (Matrix (Fin n) (Fin n) ℂ)) y =
      wirtHessOfMultilinearCLM hn
        ((CkHolderSpace.iteratedFDerivHolderL (k := 2) (α := α)
          (TauCeti.Manifold.ManifoldCkHolder.chartCLM 2 A α k u)) y) :=
    HolderSpace.compLeftL_apply (wirtHessOfMultilinearCLM hn) _ y
  rw [h1, CkHolderSpace.iteratedFDerivHolderL_apply, CkHolderSpace.iteratedFDerivHolder_apply,
    TauCeti.Manifold.ManifoldCkHolder.chartCLM_apply]
  exact wirtHessOfMultilinearCLM_iteratedFDeriv_eq hn ((u.chart k).contDiff.contDiffAt)

/-- Bounded Lipschitz functions on a bounded metric space are `α`-Hölder for `α ≤ 1`. -/
private lemma holderWith_of_lipschitzWith_of_bounded {X Y : Type*} [MetricSpace X]
    [MetricSpace Y] {f : X → Y} {L : ℝ≥0} {D : ℝ} (_hD : 0 ≤ D)
    (hbd : ∀ x y : X, dist x y ≤ D) (hL : LipschitzWith L f) {α : ℝ≥0} (hα1 : α ≤ 1) :
    HolderWith (L * ⟨max 1 D, by positivity⟩) α f := by
  intro x y
  have h1 : dist (f x) (f y) ≤ (L : ℝ) * dist x y := hL.dist_le_mul x y
  have hpow : dist x y ≤ max 1 D * dist x y ^ (α : ℝ) := by
    by_cases h0 : dist x y = 0
    · rw [h0]; positivity
    · have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
      by_cases hle1 : dist x y ≤ 1
      · calc dist x y = 1 * dist x y ^ (1 : ℝ) := by rw [one_mul, Real.rpow_one]
          _ ≤ max 1 D * dist x y ^ (α : ℝ) :=
              mul_le_mul (le_max_left _ _)
                (Real.rpow_le_rpow_of_exponent_ge hpos hle1 (NNReal.coe_le_one.mpr hα1))
                (by positivity) (by positivity)
      · push Not at hle1
        have h1le : (1 : ℝ) ≤ dist x y ^ (α : ℝ) :=
          Real.one_le_rpow hle1.le α.coe_nonneg
        calc dist x y ≤ D * 1 := by rw [mul_one]; exact hbd x y
          _ ≤ max 1 D * dist x y ^ (α : ℝ) :=
              mul_le_mul (le_max_right _ _) h1le zero_le_one (by positivity)
  have hdist : dist (f x) (f y) ≤
      ((L * ⟨max 1 D, by positivity⟩ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
    calc dist (f x) (f y) ≤ (L : ℝ) * dist x y := h1
      _ ≤ (L : ℝ) * (max 1 D * dist x y ^ (α : ℝ)) := mul_le_mul_of_nonneg_left hpow L.coe_nonneg
      _ = ((L * ⟨max 1 D, by positivity⟩ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
          change (L : ℝ) * (max 1 D * dist x y ^ (α : ℝ)) =
            (L : ℝ) * max 1 D * dist x y ^ (α : ℝ)
          ring
  rw [edist_dist, edist_dist]
  calc ENNReal.ofReal (dist (f x) (f y))
      ≤ ENNReal.ofReal (((L * ⟨max 1 D, by positivity⟩ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ)) :=
        ENNReal.ofReal_le_ofReal hdist
    _ = ((L * ⟨max 1 D, by positivity⟩ : ℝ≥0) : ENNReal) *
          (ENNReal.ofReal (dist x y)) ^ (α : ℝ) := by
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg]

/-- Transfers a `Matrix (Fin n) (Fin n) ℂ`-valued `HolderSpace` field supported on
`A.chartSupport k` to `A.chartSupport j` via `W ↦ J_{jk}ᴴ * (W ∘ τ_{jk}) * J_{jk}`. -/
private def pieceHessTransferCLM {n : ℕ} (A : TauCeti.Manifold.ManifoldAtlas 𝓘(ℝ, E) M)
    (hn : Module.finrank ℂ E = n) {α : ℝ≥0} (hα1 : α ≤ 1) (j k : Fin A.count) :
    supportedHolderSubmodule (Y := Matrix (Fin n) (Fin n) ℂ) α (A.chartSupport k) →L[ℝ]
      HolderSpace α (A.chartSupport j) (Matrix (Fin n) (Fin n) ℂ) := by
  classical
  let E_d := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let U : Set E_d := A.chartBall2 j ∩
    TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center j) ⁻¹' A.chartOpen2 k
  have hU_open : IsOpen U :=
    (TauCeti.Manifold.continuousOn_chartInv (A.mapsTo_chartBall2 j)).isOpen_inter_preimage
      (A.isOpen_chartBall2 j) (A.isOpen_chartOpen2 k)
  let T : Set M :=
    TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center k) '' A.chartSupport k
  have hT_comp : IsCompact T := (A.isCompact_chartSupport k).image_of_continuousOn
    (TauCeti.Manifold.continuousOn_chartInv ((A.mapsTo_chartBall k).mono_left
      (A.chartSupport_subset_chartBall k)))
  let K : Set E_d := A.chartSupport j ∩
    TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center j) ⁻¹' T
  have hK_closed : IsClosed K :=
    (TauCeti.Manifold.continuousOn_chartInv ((A.mapsTo_chartBall j).mono_left
      (A.chartSupport_subset_chartBall j))).preimage_isClosed_of_isClosed
      (A.isClosed_chartSupport j) hT_comp.isClosed
  have hK_comp : IsCompact K := (A.isCompact_chartSupport j).of_isClosed_subset hK_closed
    inter_subset_left
  have hT_sub : T ⊆ A.chartOpen2 k := by
    dsimp only [T]
    rw [A.chartInv_image_eq_inter k ((A.chartSupport_subset_chartBall k).trans
      ((A.chartBall_subset_chartBall2 k).trans
        ((A.chartBall2_subset_chartBall3 k).trans (A.chartBall3_subset_chartClosedBall3 k)))),
      A.chartOpen2_eq_inter k]
    exact inter_subset_inter_right _ (preimage_mono
      ((A.chartSupport_subset_chartBall k).trans (A.chartBall_subset_chartBall2 k)))
  have hKU : K ⊆ U := fun y hy ↦
    ⟨A.chartBall_subset_chartBall2 j (A.chartSupport_subset_chartBall j hy.1), hT_sub hy.2⟩
  have hthick : ∃ δ : ℝ, 0 < δ ∧ cthickening δ K ⊆ U :=
    hK_comp.exists_cthickening_subset_open hU_open hKU
  let δ : ℝ := Classical.choose hthick
  have hδ_pos : 0 < δ := (Classical.choose_spec hthick).1
  have hδ_sub : cthickening δ K ⊆ U := (Classical.choose_spec hthick).2
  have hW_comp : IsCompact (cthickening δ K) := hK_comp.cthickening
  let τ : E_d → E_d := fun y ↦
    A.chartCoord k (TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center j) y)
  have hτ_cd : ContDiffOn ℝ 1 τ U :=
    ((A.contDiffOn_chartTransition j k).mono
      (inter_subset_inter (A.chartBall2_subset_chartBall3 j)
        (preimage_mono (A.chartOpen2_subset_chartOpen3 k)))).of_le (by simp)
  have hτ_lip_ex : ∃ Lτ : ℝ≥0, LipschitzOnWith Lτ τ (cthickening δ K) :=
    TauCeti.Manifold.exists_lipschitzOnWith_of_contDiffOn_isCompact hU_open hW_comp hδ_sub hτ_cd
  let Lτ : ℝ≥0 := Classical.choose hτ_lip_ex
  have hLτ : LipschitzOnWith Lτ τ (cthickening δ K) := Classical.choose_spec hτ_lip_ex
  let J : E_d → Matrix (Fin n) (Fin n) ℂ := fun y ↦
    Matrix.of fun r a ↦
      fderiv ℝ (atlasHoloTrans A hn j k) ((atlasHoloEquiv E hn).symm y) (stdReVec a) r
  have hJ_cd : ContDiffOn ℝ 1 J U := by
    have hV_open : IsOpen ((atlasHoloEquiv E hn).symm '' U) :=
      (atlasHoloEquiv E hn).symm.toHomeomorph.isOpenMap U hU_open
    have htrans_cd : ContDiffOn ℝ ∞ (atlasHoloTrans A hn j k)
        ((atlasHoloEquiv E hn).symm '' U) := by
      intro z hz
      rcases hz with ⟨y, hy, rfl⟩
      let zDom : atlasHoloDom A hn j :=
        ⟨(atlasHoloEquiv E hn).symm y, by
          rw [mem_atlasHoloDom, ContinuousLinearEquiv.apply_symm_apply]; exact hy.1⟩
      let x : M := atlasHoloChart A hn j zDom
      have hx2 : x ∈ A.chartOpen2 k := by
        dsimp only [x, zDom]
        rw [atlasHoloChart_apply, ContinuousLinearEquiv.apply_symm_apply]
        exact hy.2
      let wDom : atlasHoloDom A hn k :=
        ⟨(atlasHoloEquiv E hn).symm (A.chartCoord k x), by
          rw [mem_atlasHoloDom, ContinuousLinearEquiv.apply_symm_apply]
          exact A.chartCoord_mem_chartBall2 k hx2⟩
      have hzw : atlasHoloChart A hn j zDom = atlasHoloChart A hn k wDom := by
        dsimp only [wDom]
        conv_rhs => rw [atlasHoloChart_apply, ContinuousLinearEquiv.apply_symm_apply,
          A.chartInv_chartCoord k (A.chartOpen2_subset_chartOpen3 k hx2)]
      obtain ⟨_, _, _, _, _, _, _, _, hcd, _, _⟩ := atlasHoloTrans_holo_local A hn hzw
      exact (hcd.restrict_scalars ℝ).contDiffWithinAt
    let matEquiv : (Fin n → Fin n → ℂ) ≃L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
      { toFun := Matrix.of, invFun := fun M ↦ M
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_id, continuous_invFun := continuous_id }
    have hpi : ContDiffOn ℝ 1 (fun y : E_d ↦ fun r a : Fin n ↦ J y r a) U := by
      rw [contDiffOn_pi]; intro r; rw [contDiffOn_pi]; intro a
      have hdf : ContDiffOn ℝ 1 (fderiv ℝ (atlasHoloTrans A hn j k))
          ((atlasHoloEquiv E hn).symm '' U) :=
        ((htrans_cd.fderivWithin hV_open.uniqueDiffOn (m := 1) (by simp)).congr fun z hz ↦
          (fderivWithin_of_isOpen hV_open hz).symm)
      have hcomp : ContDiffOn ℝ 1 (fun y : E_d ↦
          fderiv ℝ (atlasHoloTrans A hn j k) ((atlasHoloEquiv E hn).symm y)) U :=
        hdf.comp (atlasHoloEquiv E hn).symm.contDiff.contDiffOn fun y hy ↦ ⟨y, hy, rfl⟩
      have heval : ContDiffOn ℝ 1 (fun y : E_d ↦
          fderiv ℝ (atlasHoloTrans A hn j k) ((atlasHoloEquiv E hn).symm y) (stdReVec a)) U :=
        (ContinuousLinearMap.apply ℝ (Fin n → ℂ) (stdReVec a)).contDiff.comp_contDiffOn hcomp
      exact (ContinuousLinearMap.proj (R := ℝ) r).contDiff.comp_contDiffOn heval
    exact matEquiv.contDiff.comp_contDiffOn hpi
  have hJ_lip_ex : ∃ LJ : ℝ≥0, LipschitzOnWith LJ J (cthickening δ K) :=
    TauCeti.Manifold.exists_lipschitzOnWith_of_contDiffOn_isCompact hU_open hW_comp hδ_sub hJ_cd
  let LJ : ℝ≥0 := Classical.choose hJ_lip_ex
  have hLJ : LipschitzOnWith LJ J (cthickening δ K) := Classical.choose_spec hJ_lip_ex
  have hJ_bd_ex : ∃ MJ : ℝ, 0 ≤ MJ ∧ ∀ y ∈ cthickening δ K, ‖J y‖ ≤ MJ := by
    obtain ⟨B, hB⟩ :=
      (hW_comp.image_of_continuousOn (hJ_cd.continuousOn.mono hδ_sub).norm).bddAbove
    exact ⟨max 0 B, le_max_left _ _, fun y hy ↦ (hB ⟨y, hy, rfl⟩).trans (le_max_right _ _)⟩
  let MJ : ℝ := Classical.choose hJ_bd_ex
  have hMJ_nn : 0 ≤ MJ := (Classical.choose_spec hJ_bd_ex).1
  have hMJ : ∀ y ∈ cthickening δ K, ‖J y‖ ≤ MJ := (Classical.choose_spec hJ_bd_ex).2
  have hD_ex : ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ A.chartSupport j, ∀ y ∈ A.chartSupport j, dist x y ≤ D := by
    obtain ⟨B, hB⟩ := (A.isCompact_chartSupport j).isBounded.subset_closedBall (0 : E_d)
    refine ⟨max 0 (2 * B), le_max_left _ _, fun x hx y hy ↦ ?_⟩
    have hx' : ‖x‖ ≤ B := by simpa [mem_closedBall_zero_iff] using hB hx
    have hy' : ‖y‖ ≤ B := by simpa [mem_closedBall_zero_iff] using hB hy
    calc dist x y = ‖x - y‖ := dist_eq_norm x y
      _ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ 2 * B := by linarith
      _ ≤ max 0 (2 * B) := le_max_right _ _
  let D : ℝ := Classical.choose hD_ex
  have hD_nn : 0 ≤ D := (Classical.choose_spec hD_ex).1
  have hD : ∀ x ∈ A.chartSupport j, ∀ y ∈ A.chartSupport j, dist x y ≤ D :=
    (Classical.choose_spec hD_ex).2
  let M_sup : ℝ := (n : ℝ) * (n : ℝ) * MJ * MJ
  let Ffun (W : supportedHolderSubmodule (Y := Matrix (Fin n) (Fin n) ℂ) α (A.chartSupport k))
      (y : A.chartSupport j) : Matrix (Fin n) (Fin n) ℂ :=
    if y.1 ∈ U then (J y.1)ᴴ * (W : HolderSpace α E_d (Matrix (Fin n) (Fin n) ℂ)) (τ y.1) * J y.1
    else 0
  have hF_zero (W : supportedHolderSubmodule (Y := Matrix (Fin n) (Fin n) ℂ) α (A.chartSupport k))
      {y : A.chartSupport j} (hy : y.1 ∉ K) : Ffun W y = 0 := by
    dsimp only [Ffun]
    split_ifs with hyU
    · have hτ_not : τ y.1 ∉ A.chartSupport k := by
        intro hmem
        apply hy
        refine ⟨y.2, ⟨τ y.1, hmem, ?_⟩⟩
        exact A.chartInv_chartCoord k (A.chartOpen2_subset_chartOpen3 k hyU.2)
      rw [mem_supportedHolderSubmodule_iff.mp W.2 _ hτ_not, Matrix.mul_zero, Matrix.zero_mul]
    · rfl
  have hF_bd (W : supportedHolderSubmodule (Y := Matrix (Fin n) (Fin n) ℂ) α (A.chartSupport k))
      (y : A.chartSupport j) : ‖Ffun W y‖ ≤ M_sup * ‖W‖ := by
    by_cases hyK : y.1 ∈ K
    · have hyW : y.1 ∈ cthickening δ K := self_subset_cthickening K hyK
      have hyU : y.1 ∈ U := hδ_sub hyW
      dsimp only [Ffun]
      simp only [hyU, ↓reduceIte]
      calc ‖(J y.1)ᴴ * W.1 (τ y.1) * J y.1‖
          ≤ (n : ℝ) * ‖(J y.1)ᴴ * W.1 (τ y.1)‖ * ‖J y.1‖ :=
            norm_matMul_le _ _
        _ ≤ (n : ℝ) * ((n : ℝ) * ‖(J y.1)ᴴ‖ * ‖W.1 (τ y.1)‖) * ‖J y.1‖ := by
            gcongr; exact norm_matMul_le _ _
        _ = (n : ℝ) * (n : ℝ) * ‖J y.1‖ * ‖J y.1‖ * ‖W.1 (τ y.1)‖ := by
            rw [norm_conjTranspose_eq]; ring
        _ ≤ (n : ℝ) * (n : ℝ) * MJ * MJ * ‖W‖ := by
            gcongr
            · exact hMJ _ hyW
            · exact hMJ _ hyW
            · exact W.1.norm_apply_le _
    · rw [hF_zero W hyK, norm_zero]; positivity
  let C_in : ℝ := (n : ℝ) * (n : ℝ) *
    (2 * MJ * (LJ : ℝ) * max 1 D + MJ * MJ * (Lτ : ℝ) ^ (α : ℝ))
  let C_out : ℝ := M_sup / δ ^ (α : ℝ)
  let C_H : ℝ≥0 := ⟨max C_in C_out, le_trans (by positivity : 0 ≤ C_out) (le_max_right _ _)⟩
  have hF_holder
      (W : supportedHolderSubmodule (Y := Matrix (Fin n) (Fin n) ℂ) α (A.chartSupport k)) :
      HolderWith (C_H * ‖W‖₊) α (Ffun W) := by
    intro x y
    have hdist : dist (Ffun W x) (Ffun W y) ≤ ((C_H * ‖W‖₊ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
      rw [dist_eq_norm]
      have hpow_le : dist x.1 y.1 ≤ max 1 D * dist x.1 y.1 ^ (α : ℝ) := by
        by_cases h0 : dist x.1 y.1 = 0
        · rw [h0]; positivity
        · have hpos : 0 < dist x.1 y.1 := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
          by_cases hle1 : dist x.1 y.1 ≤ 1
          · calc dist x.1 y.1 = 1 * dist x.1 y.1 ^ (1 : ℝ) := by rw [one_mul, Real.rpow_one]
              _ ≤ max 1 D * dist x.1 y.1 ^ (α : ℝ) :=
                  mul_le_mul (le_max_left _ _)
                    (Real.rpow_le_rpow_of_exponent_ge hpos hle1 (NNReal.coe_le_one.mpr hα1))
                    (by positivity) (by positivity)
          · push Not at hle1
            calc dist x.1 y.1 ≤ D * 1 := by rw [mul_one]; exact hD x.1 x.2 y.1 y.2
              _ ≤ max 1 D * dist x.1 y.1 ^ (α : ℝ) :=
                  mul_le_mul (le_max_right _ _) (Real.one_le_rpow hle1.le α.coe_nonneg)
                    zero_le_one (by positivity)
      by_cases hboth : x.1 ∈ cthickening δ K ∧ y.1 ∈ cthickening δ K
      · rcases hboth with ⟨hxW, hyW⟩
        have hxU : x.1 ∈ U := hδ_sub hxW
        have hyU : y.1 ∈ U := hδ_sub hyW
        dsimp only [Ffun]
        simp only [hxU, hyU, ↓reduceIte]
        let Wx := W.1 (τ x.1)
        let Wy := W.1 (τ y.1)
        have hsplit : (J x.1)ᴴ * Wx * J x.1 - (J y.1)ᴴ * Wy * J y.1 =
            ((J x.1 - J y.1)ᴴ * Wx * J x.1) +
              ((J y.1)ᴴ * (Wx - Wy) * J x.1) +
              ((J y.1)ᴴ * Wy * (J x.1 - J y.1)) := by
          rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.sub_mul, Matrix.mul_sub]
          abel
        rw [hsplit]
        have hJx : ‖J x.1‖ ≤ MJ := hMJ _ hxW
        have hJy : ‖J y.1‖ ≤ MJ := hMJ _ hyW
        have hJd : ‖J x.1 - J y.1‖ ≤ (LJ : ℝ) * dist x.1 y.1 := by
          rw [← dist_eq_norm]; exact hLJ.dist_le_mul x.1 hxW y.1 hyW
        have hWx : ‖Wx‖ ≤ ‖W‖ := W.1.norm_apply_le _
        have hWy : ‖Wy‖ ≤ ‖W‖ := W.1.norm_apply_le _
        have hWd : ‖Wx - Wy‖ ≤ ‖W‖ * ((Lτ : ℝ) ^ (α : ℝ) * dist x.1 y.1 ^ (α : ℝ)) := by
          rw [← dist_eq_norm]
          have h1 : dist Wx Wy ≤ ‖W‖ * dist (τ x.1) (τ y.1) ^ (α : ℝ) :=
            W.1.holderWith_nnnorm.dist_le (τ x.1) (τ y.1)
          have h2 : dist (τ x.1) (τ y.1) ≤ (Lτ : ℝ) * dist x.1 y.1 :=
            hLτ.dist_le_mul x.1 hxW y.1 hyW
          have h3 : dist (τ x.1) (τ y.1) ^ (α : ℝ) ≤
              (Lτ : ℝ) ^ (α : ℝ) * dist x.1 y.1 ^ (α : ℝ) := by
            rw [← Real.mul_rpow Lτ.coe_nonneg dist_nonneg]
            exact Real.rpow_le_rpow dist_nonneg h2 α.coe_nonneg
          exact h1.trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
        have ht1 : ‖(J x.1 - J y.1)ᴴ * Wx * J x.1‖ ≤
            (n : ℝ) * (n : ℝ) * (MJ * (LJ : ℝ) * max 1 D) * ‖W‖ * dist x.1 y.1 ^ (α : ℝ) := by
          calc ‖(J x.1 - J y.1)ᴴ * Wx * J x.1‖
              ≤ (n : ℝ) * ((n : ℝ) * ‖(J x.1 - J y.1)ᴴ‖ * ‖Wx‖) * ‖J x.1‖ :=
                (norm_matMul_le _ _).trans (by gcongr; exact norm_matMul_le _ _)
            _ = (n : ℝ) * (n : ℝ) * ‖J x.1‖ * ‖J x.1 - J y.1‖ * ‖Wx‖ := by
                rw [norm_conjTranspose_eq]; ring
            _ ≤ (n : ℝ) * (n : ℝ) * MJ * ((LJ : ℝ) * (max 1 D * dist x.1 y.1 ^ (α : ℝ))) * ‖W‖ := by
                gcongr; exact hJd.trans (mul_le_mul_of_nonneg_left hpow_le LJ.coe_nonneg)
            _ = (n : ℝ) * (n : ℝ) * (MJ * (LJ : ℝ) * max 1 D) * ‖W‖ * dist x.1 y.1 ^ (α : ℝ) := by
                ring
        have ht3 : ‖(J y.1)ᴴ * Wy * (J x.1 - J y.1)‖ ≤
            (n : ℝ) * (n : ℝ) * (MJ * (LJ : ℝ) * max 1 D) * ‖W‖ * dist x.1 y.1 ^ (α : ℝ) := by
          calc ‖(J y.1)ᴴ * Wy * (J x.1 - J y.1)‖
              ≤ (n : ℝ) * ((n : ℝ) * ‖(J y.1)ᴴ‖ * ‖Wy‖) * ‖J x.1 - J y.1‖ :=
                (norm_matMul_le _ _).trans (by gcongr; exact norm_matMul_le _ _)
            _ = (n : ℝ) * (n : ℝ) * ‖J y.1‖ * ‖J x.1 - J y.1‖ * ‖Wy‖ := by
                rw [norm_conjTranspose_eq]; ring
            _ ≤ (n : ℝ) * (n : ℝ) * MJ * ((LJ : ℝ) * (max 1 D * dist x.1 y.1 ^ (α : ℝ))) * ‖W‖ := by
                gcongr; exact hJd.trans (mul_le_mul_of_nonneg_left hpow_le LJ.coe_nonneg)
            _ = (n : ℝ) * (n : ℝ) * (MJ * (LJ : ℝ) * max 1 D) * ‖W‖ * dist x.1 y.1 ^ (α : ℝ) := by
                ring
        have ht2 : ‖(J y.1)ᴴ * (Wx - Wy) * J x.1‖ ≤
            (n : ℝ) * (n : ℝ) * (MJ * MJ * (Lτ : ℝ) ^ (α : ℝ)) * ‖W‖ * dist x.1 y.1 ^ (α : ℝ) := by
          calc ‖(J y.1)ᴴ * (Wx - Wy) * J x.1‖
              ≤ (n : ℝ) * ((n : ℝ) * ‖(J y.1)ᴴ‖ * ‖Wx - Wy‖) * ‖J x.1‖ :=
                (norm_matMul_le _ _).trans (by gcongr; exact norm_matMul_le _ _)
            _ = (n : ℝ) * (n : ℝ) * ‖J y.1‖ * ‖J x.1‖ * ‖Wx - Wy‖ := by
                rw [norm_conjTranspose_eq]; ring
            _ ≤ (n : ℝ) * (n : ℝ) * MJ * MJ *
                (‖W‖ * ((Lτ : ℝ) ^ (α : ℝ) * dist x.1 y.1 ^ (α : ℝ))) := by
                gcongr
            _ = (n : ℝ) * (n : ℝ) * (MJ * MJ * (Lτ : ℝ) ^ (α : ℝ)) *
                ‖W‖ * dist x.1 y.1 ^ (α : ℝ) := by
                ring
        have htot := (norm_add_le
          ((J x.1 - J y.1)ᴴ * Wx * J x.1 + (J y.1)ᴴ * (Wx - Wy) * J x.1)
          ((J y.1)ᴴ * Wy * (J x.1 - J y.1))).trans
          (add_le_add (norm_add_le ((J x.1 - J y.1)ᴴ * Wx * J x.1)
            ((J y.1)ᴴ * (Wx - Wy) * J x.1)) le_rfl)
        have hCin_le : C_in ≤ (C_H : ℝ) := le_max_left _ _
        have hd_eq : dist x.1 y.1 = dist x y := rfl
        rw [hd_eq] at ht1 ht2 ht3
        calc ‖(J x.1 - J y.1)ᴴ * Wx * J x.1 + (J y.1)ᴴ * (Wx - Wy) * J x.1 +
                (J y.1)ᴴ * Wy * (J x.1 - J y.1)‖
            ≤ C_in * ‖W‖ * dist x y ^ (α : ℝ) := by dsimp only [C_in]; linarith
          _ ≤ ((C_H * ‖W‖₊ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
              push_cast; gcongr
      · by_cases hxK : x.1 ∈ K
        · have hyW : y.1 ∉ cthickening δ K := fun hyW ↦
            hboth ⟨self_subset_cthickening K hxK, hyW⟩
          have hyK : y.1 ∉ K := fun hyK ↦ hyW (self_subset_cthickening K hyK)
          rw [hF_zero W hyK, sub_zero]
          have hdist_ge : δ ≤ dist x y := by
            by_contra hlt
            push Not at hlt
            exact hyW (mem_cthickening_iff.mpr
              (le_trans (infEDist_le_edist_of_mem hxK)
                (by rw [edist_comm, edist_dist]; exact ENNReal.ofReal_le_ofReal hlt.le)))
          have hδ_pow : 0 < δ ^ (α : ℝ) := Real.rpow_pos_of_pos hδ_pos _
          have hCout_le : C_out ≤ (C_H : ℝ) := le_max_right _ _
          calc ‖Ffun W x‖ ≤ M_sup * ‖W‖ := hF_bd W x
            _ = C_out * ‖W‖ * δ ^ (α : ℝ) := by dsimp only [C_out]; field_simp [hδ_pow.ne']
            _ ≤ ((C_H * ‖W‖₊ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
                push_cast
                exact mul_le_mul (mul_le_mul_of_nonneg_right hCout_le (norm_nonneg _))
                  (Real.rpow_le_rpow hδ_pos.le hdist_ge α.coe_nonneg) hδ_pow.le (by positivity)
        · by_cases hyK : y.1 ∈ K
          · have hxW : x.1 ∉ cthickening δ K := fun hxW ↦
              hboth ⟨hxW, self_subset_cthickening K hyK⟩
            rw [hF_zero W hxK, zero_sub, norm_neg]
            have hdist_ge : δ ≤ dist x y := by
              by_contra hlt
              push Not at hlt
              exact hxW (mem_cthickening_iff.mpr
                (le_trans (infEDist_le_edist_of_mem hyK)
                  (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hlt.le)))
            have hδ_pow : 0 < δ ^ (α : ℝ) := Real.rpow_pos_of_pos hδ_pos _
            have hCout_le : C_out ≤ (C_H : ℝ) := le_max_right _ _
            calc ‖Ffun W y‖ ≤ M_sup * ‖W‖ := hF_bd W y
              _ = C_out * ‖W‖ * δ ^ (α : ℝ) := by dsimp only [C_out]; field_simp [hδ_pow.ne']
              _ ≤ ((C_H * ‖W‖₊ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
                  push_cast
                  exact mul_le_mul (mul_le_mul_of_nonneg_right hCout_le (norm_nonneg _))
                    (Real.rpow_le_rpow hδ_pos.le hdist_ge α.coe_nonneg) hδ_pow.le (by positivity)
          · rw [hF_zero W hxK, hF_zero W hyK, sub_self, norm_zero]; positivity
    rw [edist_dist, edist_dist]
    calc ENNReal.ofReal (dist (Ffun W x) (Ffun W y))
        ≤ ENNReal.ofReal (((C_H * ‖W‖₊ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ)) :=
          ENNReal.ofReal_le_ofReal hdist
      _ = ((C_H * ‖W‖₊ : ℝ≥0) : ENNReal) * (ENNReal.ofReal (dist x y)) ^ (α : ℝ) := by
          rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg]
  have hF_cont
      (W : supportedHolderSubmodule (Y := Matrix (Fin n) (Fin n) ℂ) α (A.chartSupport k)) :
      Continuous (Ffun W) := by
    have hsum_c : ∀ (s : Finset (Fin n))
        (g : Fin n → Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ → ℂ),
        (∀ r ∈ s, Continuous (g r)) → Continuous (fun p ↦ ∑ r ∈ s, g r p) := fun s g hg ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert r s hrs ih =>
        have hrew : (fun p ↦ ∑ i ∈ insert r s, g i p) = fun p ↦ g r p + ∑ i ∈ s, g i p :=
          funext fun p ↦ Finset.sum_insert hrs
        rw [hrew]
        exact (hg r (Finset.mem_insert_self r s)).add
          (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    have hmul_c : Continuous
        (fun p : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ ↦ p.1 * p.2) := by
      rw [continuous_matrix_iff]; intro a b
      exact hsum_c Finset.univ (fun r p ↦ p.1 a r * p.2 r b) fun r _ ↦
        (((continuous_matrix_iff _).mp continuous_fst a r)).mul
          (((continuous_matrix_iff _).mp continuous_snd r b))
    have hconj_c : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ ↦ Mᴴ) :=
      (continuous_matrix_iff _).mpr fun a b ↦
        Complex.continuous_conj.comp ((continuous_matrix_iff _).mp continuous_id b a)
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hyU : y.1 ∈ U
    · have hopen : IsOpen ((Subtype.val : A.chartSupport j → E_d) ⁻¹' U) :=
        hU_open.preimage continuous_subtype_val
      have hev : Ffun W =ᶠ[𝓝 y] fun z : A.chartSupport j ↦ (J z.1)ᴴ * W.1 (τ z.1) * J z.1 := by
        filter_upwards [hopen.mem_nhds hyU] with z hz
        change z.1 ∈ U at hz
        dsimp only [Ffun]; simp only [hz, ↓reduceIte]
      have hJ_at : ContinuousAt (fun z : A.chartSupport j ↦ J z.1) y :=
        (hJ_cd.continuousOn.continuousAt (hU_open.mem_nhds hyU)).comp
          continuous_subtype_val.continuousAt
      have hW_at : ContinuousAt (fun z : A.chartSupport j ↦ W.1 (τ z.1)) y :=
        W.1.continuous.continuousAt.comp
          ((hτ_cd.continuousOn.continuousAt (hU_open.mem_nhds hyU)).comp
            continuous_subtype_val.continuousAt)
      have h1 : ContinuousAt (fun z : A.chartSupport j ↦ (J z.1)ᴴ * W.1 (τ z.1)) y :=
        hmul_c.continuousAt.comp ((hconj_c.continuousAt.comp hJ_at).prodMk hW_at)
      exact (hmul_c.continuousAt.comp (h1.prodMk hJ_at)).congr hev.symm
    · have hyK : y.1 ∉ K := fun h ↦ hyU (hKU h)
      have hopen : IsOpen ((Subtype.val : A.chartSupport j → E_d) ⁻¹' Kᶜ) :=
        hK_closed.isOpen_compl.preimage continuous_subtype_val
      have hev : Ffun W =ᶠ[𝓝 y] fun _ ↦ (0 : Matrix (Fin n) (Fin n) ℂ) := by
        filter_upwards [hopen.mem_nhds hyK] with z hz
        exact hF_zero W hz
      exact continuousAt_const.congr hev.symm
  have hF_mem (W) : MemHolder α
      (BoundedContinuousFunction.ofNormedAddCommGroup (Ffun W)
        (continuous_metric_of_continuous_matrix (hF_cont W)) (M_sup * ‖W‖) (hF_bd W) :
        A.chartSupport j → Matrix (Fin n) (Fin n) ℂ) :=
    ⟨C_H * ‖W‖₊, hF_holder W⟩
  let toHolder (W : supportedHolderSubmodule (Y := Matrix (Fin n) (Fin n) ℂ) α (A.chartSupport k)) :
      HolderSpace α (A.chartSupport j) (Matrix (Fin n) (Fin n) ℂ) :=
    HolderSpace.ofBoundedContinuousFunction _ (hF_mem W)
  have htoHolder_apply (W) (y) : toHolder W y = Ffun W y :=
    HolderSpace.ofBoundedContinuousFunction_apply _ (hF_mem W) y
  exact LinearMap.mkContinuous
    { toFun := toHolder
      map_add' := fun W₁ W₂ ↦ HolderSpace.ext fun y ↦ by
        rw [htoHolder_apply, HolderSpace.add_apply, htoHolder_apply, htoHolder_apply]
        dsimp only [Ffun]
        split_ifs
        · simp only [Submodule.coe_add, HolderSpace.add_apply, Matrix.mul_add, Matrix.add_mul]
        · simp
      map_smul' := fun c W ↦ HolderSpace.ext fun y ↦ by
        rw [htoHolder_apply, RingHom.id_apply, HolderSpace.smul_apply, htoHolder_apply]
        dsimp only [Ffun]
        split_ifs
        · simp only [Submodule.coe_smul_of_tower, HolderSpace.smul_apply, Matrix.mul_smul,
            Matrix.smul_mul]
        · simp }
    (M_sup + (C_H : ℝ)) fun W ↦ by
      change ‖toHolder W‖ ≤ (M_sup + (C_H : ℝ)) * ‖W‖
      have hfun : (toHolder W : A.chartSupport j → Matrix (Fin n) (Fin n) ℂ) = Ffun W :=
        funext (htoHolder_apply W)
      refine (HolderSpace.norm_le_of_norm_le_of_holderWith (M := M_sup * ‖W‖) (K := C_H * ‖W‖₊)
        (by positivity) (fun y ↦ by rw [htoHolder_apply]; exact hF_bd W y)
        (by rw [hfun]; exact hF_holder W)).trans ?_
      push_cast; linarith

private lemma pieceHessTransferCLM_apply_of_mem {n : ℕ}
    (A : TauCeti.Manifold.ManifoldAtlas 𝓘(ℝ, E) M) (hn : Module.finrank ℂ E = n)
    {α : ℝ≥0} (hα1 : α ≤ 1) (j k : Fin A.count)
    (W : supportedHolderSubmodule (Y := Matrix (Fin n) (Fin n) ℂ) α (A.chartSupport k))
    {y : A.chartSupport j}
    (hk : TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center j) y.1 ∈ A.chartOpen2 k) :
    pieceHessTransferCLM A hn hα1 j k W y =
      (Matrix.of fun r a ↦
          fderiv ℝ (atlasHoloTrans A hn j k) ((atlasHoloEquiv E hn).symm y.1) (stdReVec a) r)ᴴ *
        (W : HolderSpace α _ (Matrix (Fin n) (Fin n) ℂ))
          (A.chartCoord k (TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center j) y.1)) *
        (Matrix.of fun r a ↦
          fderiv ℝ (atlasHoloTrans A hn j k) ((atlasHoloEquiv E hn).symm y.1) (stdReVec a) r) := by
  classical
  dsimp only [pieceHessTransferCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  refine (HolderSpace.ofBoundedContinuousFunction_apply _ _ y).trans ?_
  have hy2 : y.1 ∈ A.chartBall2 j :=
    A.chartBall_subset_chartBall2 j (A.chartSupport_subset_chartBall j y.2)
  have hyU : y.1 ∈ A.chartBall2 j ∩
      TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center j) ⁻¹' A.chartOpen2 k := ⟨hy2, hk⟩
  change (if y.1 ∈ A.chartBall2 j ∩
      TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center j) ⁻¹' A.chartOpen2 k
      then _ else 0) = _
  simp only [hyU, ↓reduceIte]

private lemma pieceHessTransferCLM_apply_of_notMem {n : ℕ}
    (A : TauCeti.Manifold.ManifoldAtlas 𝓘(ℝ, E) M) (hn : Module.finrank ℂ E = n)
    {α : ℝ≥0} (hα1 : α ≤ 1) (j k : Fin A.count)
    (W : supportedHolderSubmodule (Y := Matrix (Fin n) (Fin n) ℂ) α (A.chartSupport k))
    {y : A.chartSupport j}
    (hk : TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center j) y.1 ∉ A.chartOpen2 k) :
    pieceHessTransferCLM A hn hα1 j k W y = 0 := by
  classical
  dsimp only [pieceHessTransferCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  refine (HolderSpace.ofBoundedContinuousFunction_apply _ _ y).trans ?_
  have hyU : y.1 ∉ A.chartBall2 j ∩
      TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center j) ⁻¹' A.chartOpen2 k := fun h ↦ hk h.2
  change (if y.1 ∈ A.chartBall2 j ∩
      TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center j) ⁻¹' A.chartOpen2 k
      then _ else 0) = 0
  simp only [hyU, ↓reduceIte]

/-- Global-to-chart Wirtinger Hessian operator on `A.chartSupport j`. -/
def chartWirtHessCLM {n : ℕ} (A : TauCeti.Manifold.ManifoldAtlas 𝓘(ℝ, E) M)
    (hn : Module.finrank ℂ E = n) {α : ℝ≥0} (hα1 : α ≤ 1) (j : Fin A.count) :
    TauCeti.Manifold.ManifoldCkHolder 2 A α →L[ℝ]
      HolderSpace α (A.chartSupport j) (Matrix (Fin n) (Fin n) ℂ) :=
  ∑ k : Fin A.count, (pieceHessTransferCLM A hn hα1 j k).comp (localWirtHessCLM A hn k)

private lemma wirtHess_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin n → ℂ) → ℝ)
    {z : Fin n → ℂ} (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) z) :
    wirtHess (fun w ↦ ∑ i ∈ s, f i w) z = ∑ i ∈ s, wirtHess (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wirtHess_zero]
  | insert a s ha ih =>
    have hfun : (fun w ↦ ∑ i ∈ insert a s, f i w) = (fun w ↦ f a w + ∑ i ∈ s, f i w) :=
      funext fun w ↦ Finset.sum_insert ha
    have hfa : ContDiffAt ℝ 2 (f a) z := hf a (Finset.mem_insert_self a s)
    have hfs : ContDiffAt ℝ 2 (fun w ↦ ∑ i ∈ s, f i w) z :=
      ContDiffAt.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [hfun, Finset.sum_insert ha, wirtHess_add hfa hfs,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

@[simp]
theorem chartWirtHessCLM_apply {n : ℕ} (A : TauCeti.Manifold.ManifoldAtlas 𝓘(ℝ, E) M)
    (hn : Module.finrank ℂ E = n) {α : ℝ≥0} (hα1 : α ≤ 1) (j : Fin A.count)
    (u : TauCeti.Manifold.ManifoldCkHolder 2 A α) (y : A.chartSupport j) :
    chartWirtHessCLM A hn hα1 j u y =
      wirtHess (extZero (F := ℝ) (fun w : atlasHoloDom A hn j ↦ u (atlasHoloChart A hn j w)))
        ((atlasHoloEquiv E hn).symm y.1) := by
  have heval : ∀ (s : Finset (Fin A.count))
      (g : Fin A.count → HolderSpace α (A.chartSupport j) (Matrix (Fin n) (Fin n) ℂ)),
      (∑ k ∈ s, g k) y = ∑ k ∈ s, g k y := fun s g ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, HolderSpace.add_apply, ih, Finset.sum_insert ha]
  dsimp only [chartWirtHessCLM]
  rw [FunLike.coe_sum, Finset.sum_apply, heval]
  let z₀ : atlasHoloDom A hn j :=
    ⟨(atlasHoloEquiv E hn).symm y.1, by
      rw [mem_atlasHoloDom, ContinuousLinearEquiv.apply_symm_apply]
      exact A.chartBall_subset_chartBall2 j (A.chartSupport_subset_chartBall j y.2)⟩
  let g_piece (k : Fin A.count) : (Fin n → ℂ) → ℝ :=
    extZero (F := ℝ) (fun w : atlasHoloDom A hn j ↦
      A.pushforward k (u.chart k : _ → ℝ) (atlasHoloChart A hn j w))
  have hg_cd (k : Fin A.count) : ContDiffAt ℝ 2 (g_piece k) z₀.1 := by
    have hpush : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (A.pushforward k (u.chart k : _ → ℝ)) :=
      A.pushforward_contMDiff (by simp) k (A.isCompact_chartSupport k)
        ((A.chartSupport_subset_chartBall k).trans
          ((A.chartBall_subset_chartBall2 k).trans (A.chartBall2_subset_chartBall3 k)))
        (u.chart k).contDiff (fun w hw ↦ u.chart_eq_zero_of_notMem k hw)
    exact contDiffAt_extZero_of_contMDiffAt ((hpush.comp
      (((atlasHoloChart_isLocalDiffeomorph A hn j).restrictScalars ℝ).contMDiff.of_le
        (by simp))).contMDiffAt)
  have hsum_ev :
      extZero (F := ℝ) (fun w : atlasHoloDom A hn j ↦ u (atlasHoloChart A hn j w)) =ᶠ[𝓝 z₀.1]
        fun w ↦ ∑ k : Fin A.count, g_piece k w := by
    filter_upwards [(atlasHoloDom A hn j).isOpen.mem_nhds z₀.2] with w hw
    rw [extZero_of_mem _ hw]
    have hreas := congrFun (A.reassemble_loc (u : M → ℝ)).symm (atlasHoloChart A hn j ⟨w, hw⟩)
    rw [hreas, A.reassemble_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [g_piece]
    rw [extZero_of_mem _ hw]
    have hloc : (u.chart k : _ → ℝ) = A.loc (u : M → ℝ) k := funext (u.chart_apply_eq_loc k)
    rw [hloc]
  rw [wirtHess_congr_of_eventuallyEq hsum_ev,
    wirtHess_finset_sum Finset.univ g_piece (fun k _ ↦ hg_cd k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ContinuousLinearMap.comp_apply]
  let x₀ : M := TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center j) y.1
  have hx₀_eq : atlasHoloChart A hn j z₀ = x₀ := by
    dsimp only [z₀, x₀]
    rw [atlasHoloChart_apply, ContinuousLinearEquiv.apply_symm_apply]
  by_cases hx₀_k : x₀ ∈ A.chartOpen2 k
  · rw [pieceHessTransferCLM_apply_of_mem A hn hα1 j k _ hx₀_k, localWirtHessCLM_apply]
    let w₀ : atlasHoloDom A hn k :=
      ⟨(atlasHoloEquiv E hn).symm (A.chartCoord k x₀), by
        rw [mem_atlasHoloDom, ContinuousLinearEquiv.apply_symm_apply]
        exact A.chartCoord_mem_chartBall2 k hx₀_k⟩
    have hzw : atlasHoloChart A hn j z₀ = atlasHoloChart A hn k w₀ := by
      rw [hx₀_eq]; dsimp only [w₀]
      rw [atlasHoloChart_apply, ContinuousLinearEquiv.apply_symm_apply,
        A.chartInv_chartCoord k (A.chartOpen2_subset_chartOpen3 k hx₀_k)]
    obtain ⟨V, hV_sub, hzV, Φ, _, hΦ_chart, hΦ_val, hΦ_z, hcd_trans, _⟩ :=
      atlasHoloTrans_holo_local A hn hzw
    have hpiece_ev : g_piece k =ᶠ[𝓝 z₀.1]
        ((fun w ↦ (u.chart k : _ → ℝ) (atlasHoloEquiv E hn w)) ∘ atlasHoloTrans A hn j k) := by
      filter_upwards [V.isOpen.mem_nhds hzV] with w hw
      dsimp only [g_piece, Function.comp_apply]
      rw [extZero_of_mem _ (hV_sub hw), ← hΦ_val ⟨w, hw⟩]
      have hchart := hΦ_chart ⟨w, hw⟩
      rw [← hchart]
      have hmem2 : atlasHoloEquiv E hn (Φ ⟨w, hw⟩).1 ∈ A.chartBall2 k :=
        (mem_atlasHoloDom A hn k (Φ ⟨w, hw⟩).1).mp (Φ ⟨w, hw⟩).2
      have hmem3 : atlasHoloEquiv E hn (Φ ⟨w, hw⟩).1 ∈ A.chartClosedBall3 k :=
        A.chartBall3_subset_chartClosedBall3 k (A.chartBall2_subset_chartBall3 k hmem2)
      have hx3 : atlasHoloChart A hn k (Φ ⟨w, hw⟩) ∈ A.chartOpen3 k := by
        rw [atlasHoloChart_apply, A.chartOpen3_eq_inter k]
        refine ⟨A.chartInv_mem_source_of_mem k hmem3, ?_⟩
        change A.chartCoord k _ ∈ A.chartBall3 k
        rw [A.chartCoord_chartInv k hmem3]
        exact A.chartBall2_subset_chartBall3 k hmem2
      rw [A.pushforward_of_mem k _ hx3, atlasHoloChart_apply, A.chartCoord_chartInv k hmem3]
    have hval_z : atlasHoloTrans A hn j k z₀.1 = w₀.1 := by
      rw [← hΦ_val ⟨z₀.1, hzV⟩, hΦ_z]
    have hcd_uk : ContDiffAt ℝ 2 (fun w ↦ (u.chart k : _ → ℝ) (atlasHoloEquiv E hn w))
        (atlasHoloTrans A hn j k z₀.1) :=
      ((u.chart k).contDiff.comp (atlasHoloEquiv E hn).contDiff).contDiffAt
    rw [wirtHess_congr_of_eventuallyEq hpiece_ev,
      wirtHess_comp_holo hcd_uk (hcd_trans.of_le (by simp)), hval_z]
    rfl
  · rw [pieceHessTransferCLM_apply_of_notMem A hn hα1 j k _ hx₀_k]
    let T_k : Set M :=
      TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center k) '' A.chartSupport k
    have hT_closed : IsClosed T_k :=
      ((A.isCompact_chartSupport k).image_of_continuousOn
        (TauCeti.Manifold.continuousOn_chartInv ((A.mapsTo_chartBall k).mono_left
          (A.chartSupport_subset_chartBall k)))).isClosed
    have hTk_sub : T_k ⊆ A.chartOpen2 k := by
      dsimp only [T_k]
      rw [A.chartInv_image_eq_inter k ((A.chartSupport_subset_chartBall k).trans
        ((A.chartBall_subset_chartBall2 k).trans
          ((A.chartBall2_subset_chartBall3 k).trans (A.chartBall3_subset_chartClosedBall3 k)))),
        A.chartOpen2_eq_inter k]
      exact inter_subset_inter_right _ (preimage_mono
        ((A.chartSupport_subset_chartBall k).trans (A.chartBall_subset_chartBall2 k)))
    have hx₀_notT : x₀ ∉ T_k := fun hxT ↦ hx₀_k (hTk_sub hxT)
    have hopen : IsOpen ((atlasHoloChart A hn j) ⁻¹' T_kᶜ) :=
      hT_closed.isOpen_compl.preimage
        (atlasHoloChart_isLocalDiffeomorph A hn j).contMDiff.continuous
    have hev0 : g_piece k =ᶠ[𝓝 z₀.1] fun _ ↦ (0 : ℝ) := by
      have hV_open : IsOpen (Subtype.val '' ((atlasHoloChart A hn j) ⁻¹' T_kᶜ)) :=
        (atlasHoloDom A hn j).isOpen.isOpenMap_subtype_val _ hopen
      have hz_mem : z₀.1 ∈ Subtype.val '' ((atlasHoloChart A hn j) ⁻¹' T_kᶜ) :=
        ⟨z₀, by change atlasHoloChart A hn j z₀ ∉ T_k; rw [hx₀_eq]; exact hx₀_notT, rfl⟩
      filter_upwards [hV_open.mem_nhds hz_mem] with w hw
      rcases hw with ⟨wDom, hwT, rfl⟩
      dsimp only [g_piece]
      rw [extZero_of_mem _ wDom.2]
      by_cases h3 : atlasHoloChart A hn j wDom ∈ A.chartOpen3 k
      · rw [A.pushforward_of_mem k _ h3]
        apply u.chart_eq_zero_of_notMem k
        intro hmem
        exact hwT ⟨A.chartCoord k (atlasHoloChart A hn j wDom), hmem,
          A.chartInv_chartCoord k h3⟩
      · exact A.pushforward_of_notMem k _ h3
    rw [wirtHess_congr_of_eventuallyEq hev0, wirtHess_zero]

/-- Smoothness-induced `HolderSpace` element `y ↦ (H_σ(y))⁻¹` on `A.chartSupport j`. -/
private def invHermMatHolder {n : ℕ} (A : TauCeti.Manifold.ManifoldAtlas 𝓘(ℝ, E) M)
    (hn : Module.finrank ℂ E = n) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {α : ℝ≥0} (hα1 : α ≤ 1) (j : Fin A.count) :
    HolderSpace α (A.chartSupport j) (Matrix (Fin n) (Fin n) ℂ) := by
  let E_d := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let H : E_d → Matrix (Fin n) (Fin n) ℂ := fun y ↦
    extZero (hermMat (atlasPullbackForm A hn σ j)) ((atlasHoloEquiv E hn).symm y)
  have hH_cd : ContDiffOn ℝ 1 H (A.chartBall2 j) := by
    let matEquiv : (Fin n → Fin n → ℂ) ≃L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
      { toFun := Matrix.of, invFun := fun M ↦ M
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_id, continuous_invFun := continuous_id }
    have hpi : ContDiffOn ℝ ∞ (fun y : E_d ↦ fun a b : Fin n ↦ H y a b) (A.chartBall2 j) := by
      rw [contDiffOn_pi]; intro a; rw [contDiffOn_pi]; intro b y hy
      have hz : (atlasHoloEquiv E hn).symm y ∈ atlasHoloDom A hn j := by
        rw [mem_atlasHoloDom, ContinuousLinearEquiv.apply_symm_apply]; exact hy
      have h1 := contDiffAt_extZero_hermMat_entry (atlasPullbackForm A hn σ j) ⟨_, hz⟩ a b
      exact (h1.comp y (atlasHoloEquiv E hn).symm.contDiff.contDiffAt).contDiffWithinAt
    exact ((matEquiv.contDiff.comp_contDiffOn hpi).of_le (by simp)).congr fun _ _ ↦ rfl
  have hσj := hσ.mpullback_of_isLocalDiffeomorph (atlasHoloChart_isLocalDiffeomorph A hn j)
  have hH_unit : ∀ y ∈ A.chartSupport j, IsUnit (H y).det := fun y hy ↦ by
    have hz : (atlasHoloEquiv E hn).symm y ∈ atlasHoloDom A hn j := by
      rw [mem_atlasHoloDom, ContinuousLinearEquiv.apply_symm_apply]
      exact A.chartBall_subset_chartBall2 j (A.chartSupport_subset_chartBall j hy)
    dsimp only [H]
    rw [extZero_of_mem _ hz]
    exact isUnit_iff_ne_zero.mpr (hermMat_posDef hσj ⟨_, hz⟩).det_pos.ne'
  have hH_lip_ex : ∃ LH : ℝ≥0, LipschitzOnWith LH H (A.chartSupport j) :=
    TauCeti.Manifold.exists_lipschitzOnWith_of_contDiffOn_isCompact (A.isOpen_chartBall2 j)
      (A.isCompact_chartSupport j)
      ((A.chartSupport_subset_chartBall j).trans (A.chartBall_subset_chartBall2 j)) hH_cd
  let LH : ℝ≥0 := Classical.choose hH_lip_ex
  have hLH : LipschitzOnWith LH H (A.chartSupport j) := Classical.choose_spec hH_lip_ex
  have hinv_cont : Continuous (fun y : A.chartSupport j ↦ (H y.1)⁻¹) := by
    have hH_sub_cont : Continuous (fun y : A.chartSupport j ↦ H y.1) :=
      (hH_cd.continuousOn.mono ((A.chartSupport_subset_chartBall j).trans
        (A.chartBall_subset_chartBall2 j))).comp_continuous continuous_subtype_val fun y ↦ y.2
    have hdet_cont : Continuous (fun y : A.chartSupport j ↦ (H y.1).det) :=
      (contDiff_matrix_det n).continuous.comp hH_sub_cont
    have hadj_cont : Continuous (fun y : A.chartSupport j ↦ (H y.1).adjugate) := by
      have hH_entry := hH_sub_cont
      rw [continuous_matrix_iff] at hH_entry
      rw [continuous_matrix_iff]; intro a b
      have hfun : (fun y : A.chartSupport j ↦ (H y.1).adjugate a b) =
          fun y ↦ (Matrix.updateRow (H y.1) b (Pi.single a 1)).det :=
        funext fun y ↦ Matrix.adjugate_apply (H y.1) a b
      rw [hfun]
      refine (contDiff_matrix_det n).continuous.comp ?_
      rw [continuous_matrix_norm_iff]; intro r c
      by_cases hrb : r = b
      · subst hrb; simp only [Matrix.updateRow_self]; exact continuous_const
      · simp only [Matrix.updateRow_ne hrb]
        exact hH_entry r c
    have hinv_eq : (fun y : A.chartSupport j ↦ (H y.1)⁻¹) =
        fun y ↦ ((H y.1).det)⁻¹ • (H y.1).adjugate := funext fun y ↦ by
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [hinv_eq]
    exact (hdet_cont.inv₀ fun y ↦ isUnit_iff_ne_zero.mp (hH_unit y.1 y.2)).smul hadj_cont
  have hcomp_s : IsCompact (univ : Set (A.chartSupport j)) :=
    isCompact_iff_isCompact_univ.mp (A.isCompact_chartSupport j)
  have hM_ex : ∃ M : ℝ, 0 ≤ M ∧ ∀ y : A.chartSupport j, ‖(H y.1)⁻¹‖ ≤ M := by
    obtain ⟨B, hB⟩ := (hcomp_s.image hinv_cont.norm).bddAbove
    exact ⟨max 0 B, le_max_left _ _, fun y ↦ (hB ⟨y, mem_univ _, rfl⟩).trans (le_max_right _ _)⟩
  let M : ℝ := Classical.choose hM_ex
  have hM_nn : 0 ≤ M := (Classical.choose_spec hM_ex).1
  have hM : ∀ y : A.chartSupport j, ‖(H y.1)⁻¹‖ ≤ M := (Classical.choose_spec hM_ex).2
  have hD_ex : ∃ D : ℝ, 0 ≤ D ∧ ∀ x y : A.chartSupport j, dist x y ≤ D := by
    obtain ⟨B, hB⟩ := (A.isCompact_chartSupport j).isBounded.subset_closedBall (0 : E_d)
    refine ⟨max 0 (2 * B), le_max_left _ _, fun x y ↦ ?_⟩
    have hx' : ‖x.1‖ ≤ B := by simpa [mem_closedBall_zero_iff] using hB x.2
    have hy' : ‖y.1‖ ≤ B := by simpa [mem_closedBall_zero_iff] using hB y.2
    calc dist x y = ‖x.1 - y.1‖ := dist_eq_norm x.1 y.1
      _ ≤ ‖x.1‖ + ‖y.1‖ := norm_sub_le _ _
      _ ≤ 2 * B := by linarith
      _ ≤ max 0 (2 * B) := le_max_right _ _
  let D : ℝ := Classical.choose hD_ex
  have hD_nn : 0 ≤ D := (Classical.choose_spec hD_ex).1
  have hD : ∀ x y : A.chartSupport j, dist x y ≤ D := (Classical.choose_spec hD_ex).2
  let L_inv : ℝ≥0 := ⟨(n : ℝ) * (n : ℝ) * M * M * (LH : ℝ), by positivity⟩
  have hLip : LipschitzWith L_inv (fun y : A.chartSupport j ↦ (H y.1)⁻¹) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [dist_eq_norm]
    have hres : (H x.1)⁻¹ - (H y.1)⁻¹ = (H x.1)⁻¹ * (H y.1 - H x.1) * (H y.1)⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv (H y.1) (hH_unit y.1 y.2), Matrix.mul_one,
        Matrix.nonsing_inv_mul (H x.1) (hH_unit x.1 x.2), Matrix.one_mul]
    rw [hres]
    have hHd : ‖H y.1 - H x.1‖ ≤ (LH : ℝ) * dist x y := by
      rw [← dist_eq_norm, dist_comm]
      exact hLH.dist_le_mul x.1 x.2 y.1 y.2
    calc ‖(H x.1)⁻¹ * (H y.1 - H x.1) * (H y.1)⁻¹‖
        ≤ (n : ℝ) * ((n : ℝ) * ‖(H x.1)⁻¹‖ * ‖H y.1 - H x.1‖) * ‖(H y.1)⁻¹‖ :=
          (norm_matMul_le _ _).trans (by gcongr; exact norm_matMul_le _ _)
      _ ≤ (n : ℝ) * ((n : ℝ) * M * ((LH : ℝ) * dist x y)) * M := by
          gcongr
          · exact hM x
          · exact hM y
      _ = (L_inv : ℝ) * dist x y := by
          change (n : ℝ) * ((n : ℝ) * M * ((LH : ℝ) * dist x y)) * M =
            ((n : ℝ) * (n : ℝ) * M * M * (LH : ℝ)) * dist x y
          ring
  have hH_inv := holderWith_of_lipschitzWith_of_bounded hD_nn hD hLip hα1
  let bcf := BoundedContinuousFunction.ofNormedAddCommGroup (fun y : A.chartSupport j ↦ (H y.1)⁻¹)
    hLip.continuous M hM
  have hmem : MemHolder α (bcf : A.chartSupport j → Matrix (Fin n) (Fin n) ℂ) := ⟨_, hH_inv⟩
  exact HolderSpace.ofBoundedContinuousFunction bcf hmem

omit [T2Space M] in
private lemma invHermMatHolder_apply {n : ℕ} (A : TauCeti.Manifold.ManifoldAtlas 𝓘(ℝ, E) M)
    (hn : Module.finrank ℂ E = n) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {α : ℝ≥0} (hα1 : α ≤ 1) (j : Fin A.count) (y : A.chartSupport j) :
    invHermMatHolder A hn hσ hα1 j y =
      (hermMat (atlasPullbackForm A hn σ j)
        ⟨(atlasHoloEquiv E hn).symm y.1, by
          rw [mem_atlasHoloDom, ContinuousLinearEquiv.apply_symm_apply]
          exact A.chartBall_subset_chartBall2 j (A.chartSupport_subset_chartBall j y.2)⟩)⁻¹ := by
  have hz : (atlasHoloEquiv E hn).symm y.1 ∈ atlasHoloDom A hn j := by
    rw [mem_atlasHoloDom, ContinuousLinearEquiv.apply_symm_apply]
    exact A.chartBall_subset_chartBall2 j (A.chartSupport_subset_chartBall j y.2)
  dsimp only [invHermMatHolder]
  refine (HolderSpace.ofBoundedContinuousFunction_apply _ _ y).trans ?_
  change (extZero (hermMat (atlasPullbackForm A hn σ j)) ((atlasHoloEquiv E hn).symm y.1))⁻¹ = _
  rw [extZero_of_mem _ hz]

/-- The relative Hessian operator `u ↦ H_σ⁻¹ * wirtHess u` on `A.chartSupport j`. -/
def chartRelHessCLM {n : ℕ} (A : TauCeti.Manifold.ManifoldAtlas 𝓘(ℝ, E) M)
    (hn : Module.finrank ℂ E = n) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {α : ℝ≥0} (hα1 : α ≤ 1) (j : Fin A.count) :
    TauCeti.Manifold.ManifoldCkHolder 2 A α →L[ℝ]
      HolderSpace α (A.chartSupport j) (Matrix (Fin n) (Fin n) ℂ) :=
  ((matMulCLM n).compHolder₂ (invHermMatHolder A hn hσ hα1 j)).comp
    (chartWirtHessCLM A hn hα1 j)

@[simp]
theorem chartRelHessCLM_apply {n : ℕ} (A : TauCeti.Manifold.ManifoldAtlas 𝓘(ℝ, E) M)
    (hn : Module.finrank ℂ E = n) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {α : ℝ≥0} (hα1 : α ≤ 1) (j : Fin A.count)
    (u : TauCeti.Manifold.ManifoldCkHolder 2 A α) (y : A.chartSupport j) :
    chartRelHessCLM A hn hσ hα1 j u y =
      (hermMat (atlasPullbackForm A hn σ j)
        ⟨(atlasHoloEquiv E hn).symm y.1, by
          rw [mem_atlasHoloDom, ContinuousLinearEquiv.apply_symm_apply]
          exact A.chartBall_subset_chartBall2 j (A.chartSupport_subset_chartBall j y.2)⟩)⁻¹ *
      wirtHess (extZero (F := ℝ) (fun w : atlasHoloDom A hn j ↦ u (atlasHoloChart A hn j w)))
        ((atlasHoloEquiv E hn).symm y.1) := by
  dsimp only [chartRelHessCLM]
  have h1 : ((matMulCLM n).compHolder₂ (invHermMatHolder A hn hσ hα1 j))
      (chartWirtHessCLM A hn hα1 j u) y =
      matMulCLM n (invHermMatHolder A hn hσ hα1 j y) (chartWirtHessCLM A hn hα1 j u y) :=
    ContinuousLinearMap.compHolder₂_apply ..
  rw [ContinuousLinearMap.comp_apply, h1, matMulCLM_apply,
    invHermMatHolder_apply, chartWirtHessCLM_apply]

/-- Two `C²` functions on `E_d` with identical second Fréchet derivative at `y` have identical
Wirtinger Hessians after pullback along `atlasHoloEquiv E hn`. -/
theorem wirtHess_comp_atlasHoloEquiv_eq_of_sndFDeriv_eq {n : ℕ} (hn : Module.finrank ℂ E = n)
    {f g : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y)
    (hd2 : fderiv ℝ (fderiv ℝ f) y = fderiv ℝ (fderiv ℝ g) y) :
    wirtHess (f ∘ atlasHoloEquiv E hn) ((atlasHoloEquiv E hn).symm y) =
      wirtHess (g ∘ atlasHoloEquiv E hn) ((atlasHoloEquiv E hn).symm y) := by
  rw [← wirtHessOfMultilinearCLM_iteratedFDeriv_eq hn hf,
    ← wirtHessOfMultilinearCLM_iteratedFDeriv_eq hn hg]
  congr 1
  ext v
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, hd2]

/-- Pointwise convergence of second Fréchet derivatives on `E_d` implies convergence of Wirtinger
Hessians pulled back along `atlasHoloEquiv E hn`. -/
theorem tendsto_wirtHess_comp_atlasHoloEquiv {n : ℕ} (hn : Module.finrank ℂ E = n)
    {f : ℕ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    {g : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hf : ∀ k, ContDiffAt ℝ 2 (f k) y) (hg : ContDiffAt ℝ 2 g y)
    (htend : Tendsto (fun k ↦ iteratedFDeriv ℝ 2 (f k) y) atTop (𝓝 (iteratedFDeriv ℝ 2 g y))) :
    Tendsto (fun k ↦ wirtHess (f k ∘ atlasHoloEquiv E hn) ((atlasHoloEquiv E hn).symm y)) atTop
      (𝓝 (wirtHess (g ∘ atlasHoloEquiv E hn) ((atlasHoloEquiv E hn).symm y))) := by
  have h1 := ((wirtHessOfMultilinearCLM hn).continuous.tendsto _).comp htend
  rw [wirtHessOfMultilinearCLM_iteratedFDeriv_eq hn hg] at h1
  refine h1.congr fun k ↦ ?_
  exact wirtHessOfMultilinearCLM_iteratedFDeriv_eq hn (hf k)

end ChartRelHessian

end TauCeti

end
