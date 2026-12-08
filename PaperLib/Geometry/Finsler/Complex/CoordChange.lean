module

public import PaperLib.Geometry.Finsler.Complex.ChernConnection

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-!
# Holomorphic Coordinate Transformation Laws in Complex Finsler Geometry

Transformation formulas under holomorphic coordinate and basis changes for the coordinate squared
norm `G = F^2`, its fiber Wirtinger derivatives, the fundamental metric tensor `G_{i\overline{j}}`
and its inverse `G^{\overline{i}j}`, the Chern–Finsler nonlinear connection `N^i_k`, the
Chern–Finsler linear connection `Γ^i_{j;k}`, the horizontal torsion `Γ^i_{j;k} - Γ^i_{k;j}`, the
antiholomorphic horizontal derivative `δ_{\bar l}`, the Cartan torsion tensor `C^i_{jk}`, the
Chern–Finsler curvature tensor `R_{i\overline{j}k\overline{l}}`, and the holomorphic sectional
curvature `K_F`, together with pointwise single-chart/basis reduction criteria for complex Berwald,
strongly Kähler, Kähler, and weakly Kähler metrics.

## Main declarations

- **Holomorphic chart transitions**: `ComplexFinsler.chartTrans_contDiffAt`,
  `ComplexFinsler.chartTrans_deriv_inv`.
- **Squared norm & metric tensor transformation laws**: `ComplexFinsler.coordSqNorm_change`,
  `ComplexFinsler.coordSqNorm_eventuallyEq_change`, `ComplexFinsler.partialW_coordSqNorm_change`,
  `ComplexFinsler.partialWBar_coordSqNorm_change`, `ComplexFinsler.metricTensor_change`,
  `ComplexFinsler.invMetricTensor_change`, `ComplexFinsler.invMetricTensor_dot_change`.
- **Connection & torsion transformation laws**: `ComplexFinsler.nonlinearConn_change`,
  `ComplexFinsler.chernConnCoeff_change`, `ComplexFinsler.chernConnCoeff_sub_change`.
- **Horizontal derivative, Cartan torsion & curvature transformation laws**:
  `ComplexFinsler.horizontalZBar_change`, `ComplexFinsler.cartanCoeff_change`,
  `ComplexFinsler.curvatureCoeff_change`,
  `ComplexFinsler.holomorphicSectionalCurvatureCoord_change`.
- **Pointwise chart/basis reduction criteria**: `ComplexFinsler.isComplexBerwald_of_at_each_point`,
  `ComplexFinsler.isStronglyKahler_of_at_each_point`, `ComplexFinsler.isKahler_of_at_each_point`,
  `ComplexFinsler.isWeaklyKahler_of_at_each_point`.

## Source correspondence

- M. Abate and G. Patrizio, *Finsler Metrics — A Global Approach*, Lecture Notes in Math. 1591,
  Springer, 1994, Chapter 2 (Sections 2.3–2.5).
-/

public section

open Complex ComplexConjugate Filter Function Module Set Topology
open scoped ContDiff Manifold

namespace ComplexFinsler

/-! ### 1. Algebraic and Wirtinger Linearity Helpers -/

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem sum_ortho_prod {n₁ n₂ : ℕ}
    (A : Fin n₂ → Fin n₁ → ℂ) (B : Fin n₁ → Fin n₂ → ℂ)
    (hAB : ∀ α γ, ∑ b : Fin n₁, A α b * B b γ = if α = γ then 1 else 0)
    (X Y : Fin n₂ → ℂ) :
    (∑ b : Fin n₁, (∑ β : Fin n₂, A β b * X β) * (∑ α : Fin n₂, B b α * Y α)) =
      ∑ α : Fin n₂, X α * Y α := by
  calc ∑ b : Fin n₁, (∑ β : Fin n₂, A β b * X β) * (∑ α : Fin n₂, B b α * Y α)
    _ = ∑ β : Fin n₂, ∑ α : Fin n₂, (∑ b : Fin n₁, A β b * B b α) * (X β * Y α) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
        exact Finset.sum_congr rfl fun b _ ↦ by ring
    _ = ∑ α : Fin n₂, X α * Y α := by
        simp_rw [hAB, ite_mul, one_mul, zero_mul]; simp

private theorem sum_conj_ortho_prod {n₁ n₂ : ℕ}
    (A : Fin n₂ → Fin n₁ → ℂ) (B : Fin n₁ → Fin n₂ → ℂ)
    (hAB : ∀ α γ, ∑ b : Fin n₁, A α b * B b γ = if α = γ then 1 else 0)
    (X Y : Fin n₂ → ℂ) :
    (∑ b : Fin n₁, (∑ β : Fin n₂, conj (A β b) * X β) * (∑ α : Fin n₂, conj (B b α) * Y α)) =
      ∑ α : Fin n₂, X α * Y α := by
  calc ∑ b : Fin n₁, (∑ β : Fin n₂, conj (A β b) * X β) * (∑ α : Fin n₂, conj (B b α) * Y α)
    _ = ∑ β : Fin n₂, ∑ α : Fin n₂,
          (∑ b : Fin n₁, conj (A β b * B b α)) * (X β * Y α) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [map_mul]; ring
    _ = ∑ α : Fin n₂, X α * Y α := by
        have hc (β α : Fin n₂) :
            (∑ b : Fin n₁, conj (A β b * B b α)) = if β = α then 1 else 0 := by
          rw [← map_sum, hAB β α, apply_ite conj, map_one, map_zero]
        simp_rw [hc, ite_mul, one_mul, zero_mul]; simp

private theorem sum_repr_fderiv_apply {n₁ n₂ : ℕ}
    (b₁ : Module.Basis (Fin n₁) ℂ E) (b₂ : Module.Basis (Fin n₂) ℂ E)
    (T : E →L[ℂ] E) (u : E) (γ : Fin n₂) :
    ∑ c : Fin n₁, b₂.repr (T (b₁ c)) γ * b₁.repr u c = b₂.repr (T u) γ := by
  have hT : (∑ c : Fin n₁, b₁.repr u c • T (b₁ c)) = T u := by
    simp_rw [← map_smul, ← map_sum, b₁.sum_repr]
  have hr := congrArg (fun v ↦ b₂.repr v γ) hT
  simpa [map_sum, map_smul, mul_comm] using hr

private theorem wirtingerDeriv_const_mul {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] (c : ℂ) {g : V → ℂ} {x : V}
    (hg : DifferentiableAt ℝ g x) (v : V) :
    TauCeti.wirtingerDeriv (fun y ↦ c * g y) x v = c * TauCeti.wirtingerDeriv g x v := by
  simpa [smul_eq_mul] using TauCeti.wirtingerDeriv_smul_apply (differentiableAt_const c) hg v

private theorem conjWirtingerDeriv_const_mul {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] (c : ℂ) {g : V → ℂ} {x : V}
    (hg : DifferentiableAt ℝ g x) (v : V) :
    TauCeti.conjWirtingerDeriv (fun y ↦ c * g y) x v = c * TauCeti.conjWirtingerDeriv g x v := by
  simpa [smul_eq_mul] using TauCeti.conjWirtingerDeriv_smul_apply (differentiableAt_const c) hg v

private theorem conjWirtingerDeriv_holo_mul {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] {f g : V → ℂ} {x : V}
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℝ g x) (v : V) :
    TauCeti.conjWirtingerDeriv (fun y ↦ f y * g y) x v =
      f x * TauCeti.conjWirtingerDeriv g x v := by
  have h := TauCeti.conjWirtingerDeriv_smul_apply (hf.restrictScalars ℝ) hg v
  rw [hf.conjWirtingerDeriv_eq_zero] at h
  simp only [smul_eq_mul, zero_apply, zero_mul, add_zero] at h
  exact h

private theorem wirtingerDeriv_clm_apply {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] (ℓ : V →L[ℂ] ℂ) (x v : V) :
    TauCeti.wirtingerDeriv ℓ x v = ℓ v := by
  have hR : fderiv ℝ ℓ x = ℓ.restrictScalars ℝ := (ℓ.restrictScalars ℝ).fderiv
  rw [TauCeti.wirtingerDeriv_apply, hR]
  simp only [ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul]
  calc (2 : ℂ)⁻¹ * (ℓ v - I * (I * ℓ v))
    _ = (2 : ℂ)⁻¹ * (ℓ v - (I * I) * ℓ v) := by ring
    _ = ℓ v := by rw [I_mul_I]; ring

private theorem wirtingerDeriv_add_apply {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] {f g : V → ℂ} {x : V}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : V) :
    TauCeti.wirtingerDeriv (fun y ↦ f y + g y) x v =
      TauCeti.wirtingerDeriv f x v + TauCeti.wirtingerDeriv g x v := by
  rw [TauCeti.wirtingerDeriv_apply, show (fun y ↦ f y + g y) = f + g from rfl,
    fderiv_add hf hg]
  simp only [add_apply, TauCeti.wirtingerDeriv_apply, smul_eq_mul]
  ring

private theorem wirtingerDeriv_finset_sum {ι V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] (s : Finset ι) {f : ι → V → ℂ} {x : V}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (v : V) :
    TauCeti.wirtingerDeriv (fun y ↦ ∑ i ∈ s, f i y) x v =
      ∑ i ∈ s, TauCeti.wirtingerDeriv (f i) x v := by
  rw [TauCeti.wirtingerDeriv_apply, fderiv_fun_sum hf]
  simp only [sum_apply, Finset.smul_sum, ← Finset.sum_sub_distrib, TauCeti.wirtingerDeriv_apply]

private theorem conjWirtingerDeriv_add_apply {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] {f g : V → ℂ} {x : V}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : V) :
    TauCeti.conjWirtingerDeriv (fun y ↦ f y + g y) x v =
      TauCeti.conjWirtingerDeriv f x v + TauCeti.conjWirtingerDeriv g x v := by
  rw [TauCeti.conjWirtingerDeriv_apply, show (fun y ↦ f y + g y) = f + g from rfl,
    fderiv_add hf hg]
  simp only [add_apply, TauCeti.conjWirtingerDeriv_apply, smul_eq_mul]
  ring

private theorem conjWirtingerDeriv_finset_sum {ι V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] (s : Finset ι) {f : ι → V → ℂ} {x : V}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (v : V) :
    TauCeti.conjWirtingerDeriv (fun y ↦ ∑ i ∈ s, f i y) x v =
      ∑ i ∈ s, TauCeti.conjWirtingerDeriv (f i) x v := by
  rw [TauCeti.conjWirtingerDeriv_apply, fderiv_fun_sum hf]
  simp only [sum_apply, Finset.smul_sum, ← Finset.sum_add_distrib,
    TauCeti.conjWirtingerDeriv_apply]

private theorem partialZ_const_comp_diff {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (γ : Fin n)
    {f : E → E → ℂ} {z₀ : E} {L : V →L[ℂ] E} {w : V}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (z₀, L w)) :
    DifferentiableAt ℝ (fun w' ↦ partialZ b γ f z₀ (L w')) w := by
  have hd := (contDiffAt_partialZ b γ (m := 1) hf (by norm_num)).differentiableAt (by norm_num)
  exact hd.comp w ((differentiableAt_const z₀).prodMk (L.differentiableAt.restrictScalars ℝ))

private theorem partialW_const_comp_diff {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (γ : Fin n)
    {f : E → E → ℂ} {z₀ : E} {L : V →L[ℂ] E} {w : V}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (z₀, L w)) :
    DifferentiableAt ℝ (fun w' ↦ partialW b γ f z₀ (L w')) w := by
  have hd := (contDiffAt_partialW b γ (m := 1) hf (by norm_num)).differentiableAt (by norm_num)
  exact hd.comp w ((differentiableAt_const z₀).prodMk (L.differentiableAt.restrictScalars ℝ))

private theorem partialWBar_const_comp_diff {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (γ : Fin n)
    {f : E → E → ℂ} {z₀ : E} {L : V →L[ℂ] E} {w : V}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (z₀, L w)) :
    DifferentiableAt ℝ (fun w' ↦ partialWBar b γ f z₀ (L w')) w := by
  have hd := (contDiffAt_partialWBar b γ (m := 1) hf (by norm_num)).differentiableAt (by norm_num)
  exact hd.comp w ((differentiableAt_const z₀).prodMk (L.differentiableAt.restrictScalars ℝ))

end Helpers

/-! ### 2. Holomorphic Chart Transitions and Squared Norm Invariance -/

section ChartTransitionsAndSquaredNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- Holomorphic smoothness (`C^∞` over `ℂ`) of the transition map `e₂ ∘ e₁.symm` between two charts
in the holomorphic maximal atlas of `M`. -/
theorem chartTrans_contDiffAt
    (e₁ : OpenPartialHomeomorph M E) (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    (e₂ : OpenPartialHomeomorph M E) (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {z₁ : E} (hz₁ : z₁ ∈ e₁.target) (hz₂ : e₁.symm z₁ ∈ e₂.source) :
    ContDiffAt ℂ ∞ (e₂ ∘ e₁.symm) z₁ := by
  let U : Set E := e₁.target ∩ e₁.symm ⁻¹' e₂.source
  have hU : IsOpen U := e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target e₂.open_source
  have hmd : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (e₂ ∘ e₁.symm) U :=
    (contMDiffOn_of_mem_maximalAtlas he₂).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas he₁).mono inter_subset_left) inter_subset_right
  exact contMDiffAt_iff_contDiffAt.mp (hmd.contMDiffAt (hU.mem_nhds ⟨hz₁, hz₂⟩))

/-- The complex Fréchet derivatives of `e₂ ∘ e₁.symm` at `z₁` and `e₁ ∘ e₂.symm` at
`e₂ (e₁.symm z₁)` are mutually inverse continuous `ℂ`-linear maps. -/
theorem chartTrans_deriv_inv
    (e₁ : OpenPartialHomeomorph M E) (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    (e₂ : OpenPartialHomeomorph M E) (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {z₁ : E} (hz₁ : z₁ ∈ e₁.target) (hz₂ : e₁.symm z₁ ∈ e₂.source) :
    ((fderiv ℂ (e₁ ∘ e₂.symm) (e₂ (e₁.symm z₁))).comp (fderiv ℂ (e₂ ∘ e₁.symm) z₁) =
      ContinuousLinearMap.id ℂ E) ∧
    ((fderiv ℂ (e₂ ∘ e₁.symm) z₁).comp (fderiv ℂ (e₁ ∘ e₂.symm) (e₂ (e₁.symm z₁))) =
      ContinuousLinearMap.id ℂ E) := by
  let U₁ : Set E := e₁.target ∩ e₁.symm ⁻¹' e₂.source
  let U₂ : Set E := e₂.target ∩ e₂.symm ⁻¹' e₁.source
  have hU₁ : IsOpen U₁ := e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target e₂.open_source
  have hU₂ : IsOpen U₂ := e₂.continuousOn_symm.isOpen_inter_preimage e₂.open_target e₁.open_source
  have hz₂U : e₂ (e₁.symm z₁) ∈ U₂ :=
    ⟨e₂.map_source hz₂, by simp only [mem_preimage, e₂.left_inv hz₂]; exact e₁.map_target hz₁⟩
  have hev₁ : (e₁ ∘ e₂.symm) ∘ (e₂ ∘ e₁.symm) =ᶠ[𝓝 z₁] id :=
    Filter.eventuallyEq_of_mem (hU₁.mem_nhds ⟨hz₁, hz₂⟩)
      fun x hx ↦ by simp only [Function.comp_apply, id_eq, e₂.left_inv hx.2, e₁.right_inv hx.1]
  have hev₂ : (e₂ ∘ e₁.symm) ∘ (e₁ ∘ e₂.symm) =ᶠ[𝓝 (e₂ (e₁.symm z₁))] id :=
    Filter.eventuallyEq_of_mem (hU₂.mem_nhds hz₂U)
      fun y hy ↦ by simp only [Function.comp_apply, id_eq, e₁.left_inv hy.2, e₂.right_inv hy.1]
  have hd₁ := (chartTrans_contDiffAt e₁ he₁ e₂ he₂ hz₁ hz₂).differentiableAt (by simp)
  have hd₂ := (chartTrans_contDiffAt e₂ he₂ e₁ he₁ hz₂U.1 hz₂U.2).differentiableAt (by simp)
  have hz_eq : (e₁ ∘ e₂.symm) (e₂ (e₁.symm z₁)) = z₁ := by
    simp [e₂.left_inv hz₂, e₁.right_inv hz₁]
  refine ⟨?_, ?_⟩
  · have hc := fderiv_comp z₁ hd₂ hd₁
    rw [Function.comp_apply, hev₁.fderiv_eq, fderiv_id] at hc
    exact hc.symm
  · have hc := fderiv_comp (e₂ (e₁.symm z₁)) (hz_eq.symm ▸ hd₁) hd₂
    rw [hz_eq, hev₂.fderiv_eq, fderiv_id] at hc
    exact hc.symm

private theorem chartTrans_fderiv_ne_zero
    (e₁ : OpenPartialHomeomorph M E) (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    (e₂ : OpenPartialHomeomorph M E) (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {z₁ w₁ : E} (hz₁ : z₁ ∈ e₁.target) (hw₁ : w₁ ≠ 0) (hz₂ : e₁.symm z₁ ∈ e₂.source) :
    fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁ ≠ 0 := fun h0 ↦ hw₁ <| by
  have h := DFunLike.congr_fun (chartTrans_deriv_inv e₁ he₁ e₂ he₂ hz₁ hz₂).1 w₁
  rw [ContinuousLinearMap.comp_apply, h0, map_zero, ContinuousLinearMap.id_apply] at h
  exact h.symm

private theorem chartTrans_sum_mul_inv
    (e₁ : OpenPartialHomeomorph M E) (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₁ : ℕ} (b₁ : Module.Basis (Fin n₁) ℂ E)
    (e₂ : OpenPartialHomeomorph M E) (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₂ : ℕ} (b₂ : Module.Basis (Fin n₂) ℂ E)
    {z₁ : E} (hz₁ : z₁ ∈ e₁.target) (hz₂ : e₁.symm z₁ ∈ e₂.source) (α γ : Fin n₂) :
    ∑ b : Fin n₁, b₂.repr (fderiv ℂ (e₂ ∘ e₁.symm) z₁ (b₁ b)) α *
        b₁.repr (fderiv ℂ (e₁ ∘ e₂.symm) (e₂ (e₁.symm z₁)) (b₂ γ)) b =
      if α = γ then 1 else 0 := by
  have hinv := (chartTrans_deriv_inv e₁ he₁ e₂ he₂ hz₁ hz₂).2
  have hL : (∑ b : Fin n₁, b₁.repr (fderiv ℂ (e₁ ∘ e₂.symm) (e₂ (e₁.symm z₁)) (b₂ γ)) b •
      fderiv ℂ (e₂ ∘ e₁.symm) z₁ (b₁ b)) = b₂ γ := by
    simp_rw [← map_smul, ← map_sum, b₁.sum_repr]
    exact DFunLike.congr_fun hinv (b₂ γ)
  have hr := congrArg (fun u ↦ b₂.repr u α) hL
  simp only [map_sum, map_smul, Basis.repr_self, Finsupp.single_apply, eq_comm] at hr
  simpa [mul_comm] using hr.symm

private theorem chartTrans_sum_inv_mul
    (e₁ : OpenPartialHomeomorph M E) (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₁ : ℕ} (b₁ : Module.Basis (Fin n₁) ℂ E)
    (e₂ : OpenPartialHomeomorph M E) (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₂ : ℕ} (b₂ : Module.Basis (Fin n₂) ℂ E)
    {z₁ : E} (hz₁ : z₁ ∈ e₁.target) (hz₂ : e₁.symm z₁ ∈ e₂.source) (a d : Fin n₁) :
    ∑ α : Fin n₂, b₂.repr (fderiv ℂ (e₂ ∘ e₁.symm) z₁ (b₁ a)) α *
        b₁.repr (fderiv ℂ (e₁ ∘ e₂.symm) (e₂ (e₁.symm z₁)) (b₂ α)) d =
      if a = d then 1 else 0 := by
  have hinv := (chartTrans_deriv_inv e₁ he₁ e₂ he₂ hz₁ hz₂).1
  have hL : (∑ α : Fin n₂, b₂.repr (fderiv ℂ (e₂ ∘ e₁.symm) z₁ (b₁ a)) α •
      fderiv ℂ (e₁ ∘ e₂.symm) (e₂ (e₁.symm z₁)) (b₂ α)) = b₁ a := by
    simp_rw [← map_smul, ← map_sum, b₂.sum_repr]
    exact DFunLike.congr_fun hinv (b₁ a)
  have hr := congrArg (fun u ↦ b₁.repr u d) hL
  simp only [map_sum, map_smul, Basis.repr_self, Finsupp.single_apply, eq_comm] at hr
  simpa [mul_comm] using hr.symm

variable [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Coordinate transformation law for the squared Finsler norm `coordSqNorm` between holomorphic
charts. -/
theorem coordSqNorm_change (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e₁ : OpenPartialHomeomorph M E) (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    (e₂ : OpenPartialHomeomorph M E) (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {z₁ : E} (hz₁ : z₁ ∈ e₁.target) (w₁ : E) (hz₂ : e₁.symm z₁ ∈ e₂.source) :
    coordSqNorm F e₁ he₁ z₁ w₁ =
      coordSqNorm F e₂ he₂ (e₂ (e₁.symm z₁)) (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁) := by
  have he₁s_d : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) e₁.symm z₁ :=
    ((contMDiffOn_symm_of_mem_maximalAtlas he₁).contMDiffAt
      (e₁.open_target.mem_nhds hz₁)).mdifferentiableAt (by simp)
  have he₂_d : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) e₂ (e₁.symm z₁) :=
    ((contMDiffOn_of_mem_maximalAtlas he₂).contMDiffAt
      (e₂.open_source.mem_nhds hz₂)).mdifferentiableAt (by simp)
  have hmf : fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁ =
      mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e₂ (e₁.symm z₁) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e₁.symm z₁ w₁) :=
    DFunLike.congr_fun
      ((mfderiv_eq_fderiv (𝕜 := ℂ) (f := e₂ ∘ e₁.symm) (x := z₁)).symm.trans
        (mfderiv_comp z₁ he₂_d he₁s_d)) (w₁ : TangentSpace 𝓘(ℂ, E) z₁)
  let p : TangentBundle 𝓘(ℂ, E) M := (tangentHolomorphicChart e₁ he₁).symm (z₁, w₁)
  have hp₂ : p ∈ (tangentHolomorphicChart e₂ he₂).source := by
    simpa [p, tangentHolomorphicChart_source, tangentHolomorphicChart_symm_apply] using hz₂
  have hleft := (tangentHolomorphicChart e₂ he₂).left_inv hp₂
  have hp_apply : tangentHolomorphicChart e₂ he₂ p =
      (e₂ (e₁.symm z₁), fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁) := by
    simp only [p, tangentHolomorphicChart_apply, tangentHolomorphicChart_symm_apply, hmf]; rfl
  rw [hp_apply] at hleft
  rw [coordSqNorm_apply, coordSqNorm_apply, hleft]

/-- Local neighborhood form of `coordSqNorm_change` on `E × E`. -/
theorem coordSqNorm_eventuallyEq_change (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e₁ : OpenPartialHomeomorph M E) (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    (e₂ : OpenPartialHomeomorph M E) (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {z₁ : E} (hz₁ : z₁ ∈ e₁.target) (w₁ : E) (hz₂ : e₁.symm z₁ ∈ e₂.source) :
    (fun q : E × E ↦ coordSqNorm F e₁ he₁ q.1 q.2) =ᶠ[𝓝 (z₁, w₁)]
      fun q : E × E ↦
        coordSqNorm F e₂ he₂ (e₂ (e₁.symm q.1)) (fderiv ℂ (e₂ ∘ e₁.symm) q.1 q.2) := by
  let U : Set E := e₁.target ∩ e₁.symm ⁻¹' e₂.source
  have hU : IsOpen U := e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target e₂.open_source
  exact Filter.eventuallyEq_of_mem ((hU.prod isOpen_univ).mem_nhds ⟨⟨hz₁, hz₂⟩, mem_univ w₁⟩)
    fun r hr ↦ coordSqNorm_change F e₁ he₁ e₂ he₂ hr.1.1 r.2 hr.1.2

/-- Transformation law for the holomorphic fiber Wirtinger derivative `∂G / ∂w^i` under a
holomorphic chart and basis change. -/
theorem partialW_coordSqNorm_change {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (e₁ : OpenPartialHomeomorph M E) (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₁ : ℕ} (b₁ : Module.Basis (Fin n₁) ℂ E)
    (e₂ : OpenPartialHomeomorph M E) (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₂ : ℕ} (b₂ : Module.Basis (Fin n₂) ℂ E)
    {z₁ w₁ : E} (hz₁ : z₁ ∈ e₁.target) (hw₁ : w₁ ≠ 0) (hz₂ : e₁.symm z₁ ∈ e₂.source)
    (i : Fin n₁) :
    partialW b₁ i (coordSqNorm F e₁ he₁) z₁ w₁ =
      ∑ β : Fin n₂, b₂.repr (fderiv ℂ (e₂ ∘ e₁.symm) z₁ (b₁ i)) β *
        partialW b₂ β (coordSqNorm F e₂ he₂) (e₂ (e₁.symm z₁))
          (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁) := by
  have hLw₁ := chartTrans_fderiv_ne_zero e₁ he₁ e₂ he₂ hz₁ hw₁ hz₂
  have hdG₂ : DifferentiableAt ℝ (coordSqNorm F e₂ he₂ (e₂ (e₁.symm z₁)))
      (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁) :=
    (contDiffAt_coordSqNorm hF e₂ he₂ (e₂.map_source hz₂) hLw₁).differentiableAt (by simp) |>.comp _
      (differentiableAt_const _ |>.prodMk differentiableAt_id)
  have hG_w : (fun w' ↦ coordSqNorm F e₁ he₁ z₁ w') =
      fun w' ↦ coordSqNorm F e₂ he₂ (e₂ (e₁.symm z₁)) (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w') :=
    funext fun w' ↦ coordSqNorm_change F e₁ he₁ e₂ he₂ hz₁ w' hz₂
  rw [partialW_apply, hG_w, ← partialW_apply b₁ i
    (fun _ w' ↦ coordSqNorm F e₂ he₂ (e₂ (e₁.symm z₁)) (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w')) z₁ w₁]
  exact partialW_comp_holomorphic b₂ b₁ i (fun _ ↦ e₂ (e₁.symm z₁))
    (fun _ ↦ fderiv ℂ (e₂ ∘ e₁.symm) z₁) (coordSqNorm F e₂ he₂) z₁ w₁ hdG₂

/-- Transformation law for the antiholomorphic fiber Wirtinger derivative `∂G / ∂\bar w^i` under a
holomorphic chart and basis change. -/
theorem partialWBar_coordSqNorm_change {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (e₁ : OpenPartialHomeomorph M E) (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₁ : ℕ} (b₁ : Module.Basis (Fin n₁) ℂ E)
    (e₂ : OpenPartialHomeomorph M E) (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₂ : ℕ} (b₂ : Module.Basis (Fin n₂) ℂ E)
    {z₁ w₁ : E} (hz₁ : z₁ ∈ e₁.target) (hw₁ : w₁ ≠ 0) (hz₂ : e₁.symm z₁ ∈ e₂.source)
    (i : Fin n₁) :
    partialWBar b₁ i (coordSqNorm F e₁ he₁) z₁ w₁ =
      ∑ β : Fin n₂, conj (b₂.repr (fderiv ℂ (e₂ ∘ e₁.symm) z₁ (b₁ i)) β) *
        partialWBar b₂ β (coordSqNorm F e₂ he₂) (e₂ (e₁.symm z₁))
          (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁) := by
  have hLw₁ := chartTrans_fderiv_ne_zero e₁ he₁ e₂ he₂ hz₁ hw₁ hz₂
  have hdG₂ : DifferentiableAt ℝ (coordSqNorm F e₂ he₂ (e₂ (e₁.symm z₁)))
      (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁) :=
    (contDiffAt_coordSqNorm hF e₂ he₂ (e₂.map_source hz₂) hLw₁).differentiableAt (by simp) |>.comp _
      (differentiableAt_const _ |>.prodMk differentiableAt_id)
  have hG_w : (fun w' ↦ coordSqNorm F e₁ he₁ z₁ w') =
      fun w' ↦ coordSqNorm F e₂ he₂ (e₂ (e₁.symm z₁)) (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w') :=
    funext fun w' ↦ coordSqNorm_change F e₁ he₁ e₂ he₂ hz₁ w' hz₂
  rw [partialWBar_apply, hG_w, ← partialWBar_apply b₁ i
    (fun _ w' ↦ coordSqNorm F e₂ he₂ (e₂ (e₁.symm z₁)) (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w')) z₁ w₁]
  exact partialWBar_comp_holomorphic b₂ b₁ i (fun _ ↦ e₂ (e₁.symm z₁))
    (fun _ ↦ fderiv ℂ (e₂ ∘ e₁.symm) z₁) (coordSqNorm F e₂ he₂) z₁ w₁ hdG₂

end ChartTransitionsAndSquaredNorm

/-! ### 3. Transformation Laws for the Fundamental Metric Tensor and its Inverse -/

section MetricTensorChange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Transformation law for the fundamental metric tensor `G_{a\overline{b}}` under a holomorphic
chart and basis change. -/
theorem metricTensor_change {F : TangentBundle 𝓘(ℂ, E) M → ℝ} (hF : IsComplexFinslerMetric F)
    (e₁ : OpenPartialHomeomorph M E) (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₁ : ℕ} (b₁ : Module.Basis (Fin n₁) ℂ E)
    (e₂ : OpenPartialHomeomorph M E) (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₂ : ℕ} (b₂ : Module.Basis (Fin n₂) ℂ E)
    {z₁ w₁ : E} (hz₁ : z₁ ∈ e₁.target) (hw₁ : w₁ ≠ 0) (hz₂ : e₁.symm z₁ ∈ e₂.source)
    (a b : Fin n₁) :
    metricTensor F e₁ he₁ b₁ z₁ w₁ a b =
      ∑ γ : Fin n₂, ∑ δ : Fin n₂,
        b₂.repr (fderiv ℂ (e₂ ∘ e₁.symm) z₁ (b₁ a)) γ *
          conj (b₂.repr (fderiv ℂ (e₂ ∘ e₁.symm) z₁ (b₁ b)) δ) *
          metricTensor F e₂ he₂ b₂ (e₂ (e₁.symm z₁)) (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁) γ δ := by
  let φ := e₂ ∘ e₁.symm
  let L := fderiv ℂ φ
  let A : Fin n₂ → Fin n₁ → ℂ := fun γ k ↦ b₂.repr (L z₁ (b₁ k)) γ
  have hLw₁ := chartTrans_fderiv_ne_zero e₁ he₁ e₂ he₂ hz₁ hw₁ hz₂
  have hz₂T : e₂ (e₁.symm z₁) ∈ e₂.target := e₂.map_source hz₂
  have hwb_ev : (fun w' ↦ partialWBar b₁ b (coordSqNorm F e₁ he₁) z₁ w') =ᶠ[𝓝 w₁]
      fun w' ↦ ∑ δ : Fin n₂, conj (A δ b) *
        partialWBar b₂ δ (coordSqNorm F e₂ he₂) (e₂ (e₁.symm z₁)) (L z₁ w') := by
    filter_upwards [isOpen_ne.mem_nhds hw₁] with w' hw'
    exact partialWBar_coordSqNorm_change hF e₁ he₁ b₁ e₂ he₂ b₂ hz₁ hw' hz₂ b
  rw [metricTensor_apply, partialW_apply, hwb_ev.wirtingerDeriv_eq]
  have hdp_fn (δ : Fin n₂) :=
    partialWBar_const_comp_diff b₂ δ (L := L z₁)
      ((contDiffAt_coordSqNorm hF e₂ he₂ hz₂T hLw₁).of_le (by simp))
  rw [wirtingerDeriv_finset_sum Finset.univ fun δ _ ↦ (hdp_fn δ).const_mul (conj (A δ b))]
  have hterm (δ : Fin n₂) :
      TauCeti.wirtingerDeriv
        (fun w' ↦ conj (A δ b) *
          partialWBar b₂ δ (coordSqNorm F e₂ he₂) (e₂ (e₁.symm z₁)) (L z₁ w')) w₁ (b₁ a) =
      conj (A δ b) * ∑ γ : Fin n₂, A γ a *
        metricTensor F e₂ he₂ b₂ (e₂ (e₁.symm z₁)) (L z₁ w₁) γ δ := by
    rw [wirtingerDeriv_const_mul _ (hdp_fn δ)]; congr 1
    have hdp2 : DifferentiableAt ℝ (partialWBar b₂ δ (coordSqNorm F e₂ he₂) (e₂ (e₁.symm z₁)))
        (L z₁ w₁) :=
      (contDiffAt_partialWBar b₂ δ (m := ∞) (contDiffAt_coordSqNorm hF e₂ he₂ hz₂T hLw₁)
        (by simp)).differentiableAt (by simp) |>.comp (L z₁ w₁)
        (differentiableAt_const _ |>.prodMk differentiableAt_id)
    simpa [partialW_apply, metricTensor_apply, A, L, φ] using
      partialW_comp_holomorphic b₂ b₁ a (fun _ ↦ e₂ (e₁.symm z₁)) (fun _ ↦ L z₁)
        (partialWBar b₂ δ (coordSqNorm F e₂ he₂)) z₁ w₁ hdp2
  simp_rw [hterm, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ by dsimp [A, L, φ]; ring

/-- Entrywise transformation law for the inverse fundamental metric tensor `G^{\overline{b}d}` under
a holomorphic chart and basis change. -/
theorem invMetricTensor_change {F : TangentBundle 𝓘(ℂ, E) M → ℝ} (hF : IsComplexFinslerMetric F)
    (e₁ : OpenPartialHomeomorph M E) (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₁ : ℕ} (b₁ : Module.Basis (Fin n₁) ℂ E)
    (e₂ : OpenPartialHomeomorph M E) (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₂ : ℕ} (b₂ : Module.Basis (Fin n₂) ℂ E)
    {z₁ w₁ : E} (hz₁ : z₁ ∈ e₁.target) (hw₁ : w₁ ≠ 0) (hz₂ : e₁.symm z₁ ∈ e₂.source)
    (b d : Fin n₁) :
    invMetricTensor F e₁ he₁ b₁ z₁ w₁ b d =
      ∑ γ : Fin n₂, ∑ δ : Fin n₂,
        conj (b₁.repr (fderiv ℂ (e₁ ∘ e₂.symm) (e₂ (e₁.symm z₁)) (b₂ γ)) b) *
          b₁.repr (fderiv ℂ (e₁ ∘ e₂.symm) (e₂ (e₁.symm z₁)) (b₂ δ)) d *
          invMetricTensor F e₂ he₂ b₂ (e₂ (e₁.symm z₁)) (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁) γ δ := by
  let φ := e₂ ∘ e₁.symm
  let L := fderiv ℂ φ
  let Linv := fderiv ℂ (e₁ ∘ e₂.symm)
  let A : Fin n₂ → Fin n₁ → ℂ := fun α a ↦ b₂.repr (L z₁ (b₁ a)) α
  let B : Fin n₁ → Fin n₂ → ℂ := fun a α ↦ b₁.repr (Linv (e₂ (e₁.symm z₁)) (b₂ α)) a
  have hAB := chartTrans_sum_mul_inv e₁ he₁ b₁ e₂ he₂ b₂ hz₁ hz₂
  have hBA := chartTrans_sum_inv_mul e₁ he₁ b₁ e₂ he₂ b₂ hz₁ hz₂
  have hLw₁ := chartTrans_fderiv_ne_zero e₁ he₁ e₂ he₂ hz₁ hw₁ hz₂
  have hz₂T : e₂ (e₁.symm z₁) ∈ e₂.target := e₂.map_source hz₂
  let M₁ := metricTensor F e₁ he₁ b₁ z₁ w₁
  let M₂ := metricTensor F e₂ he₂ b₂ (e₂ (e₁.symm z₁)) (L z₁ w₁)
  let I₂ := invMetricTensor F e₂ he₂ b₂ (e₂ (e₁.symm z₁)) (L z₁ w₁)
  let Q : Matrix (Fin n₁) (Fin n₁) ℂ := Matrix.of fun b' d' ↦
    ∑ γ : Fin n₂, ∑ δ : Fin n₂, conj (B b' γ) * B d' δ * I₂ γ δ
  have hMQ : M₁ * Q = 1 := by
    ext a d'
    simp only [Matrix.mul_apply, Q, Matrix.of_apply, Matrix.one_apply]
    have hMI : M₂ * I₂ = 1 := metricTensor_mul_invMetricTensor hF e₂ he₂ b₂ hz₂T hLw₁
    have h1 (k : Fin n₁) :
        M₁ a k * (∑ γ : Fin n₂, ∑ δ : Fin n₂, conj (B k γ) * B d' δ * I₂ γ δ) =
        (∑ β : Fin n₂, conj (A β k) * (∑ α : Fin n₂, A α a * M₂ α β)) *
        (∑ γ : Fin n₂, conj (B k γ) * (∑ δ : Fin n₂, B d' δ * I₂ γ δ)) := by
      change metricTensor F e₁ he₁ b₁ z₁ w₁ a k * _ = _
      rw [metricTensor_change hF e₁ he₁ b₁ e₂ he₂ b₂ hz₁ hw₁ hz₂ a k]
      congr 1
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
        dsimp only [A, M₂, L, φ]; ring
      · refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun δ _ ↦ ?_
        dsimp only [B, I₂, Linv]; ring
    simp_rw [h1, sum_conj_ortho_prod A B hAB]
    have hMI_e (α δ : Fin n₂) : (∑ γ : Fin n₂, M₂ α γ * I₂ γ δ) = if α = δ then 1 else 0 :=
      congrArg (fun X : Matrix (Fin n₂) (Fin n₂) ℂ ↦ X α δ) hMI
    have h2 : (∑ γ : Fin n₂, (∑ α : Fin n₂, A α a * M₂ α γ) * (∑ δ : Fin n₂, B d' δ * I₂ γ δ)) =
        ∑ α : Fin n₂, A α a * (∑ δ : Fin n₂, (if α = δ then 1 else 0) * B d' δ) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun δ _ ↦ ?_
      have h3 (γ : Fin n₂) : A α a * M₂ α γ * (B d' δ * I₂ γ δ) =
          A α a * (M₂ α γ * I₂ γ δ) * B d' δ := by ring
      simp_rw [h3]
      rw [← Finset.sum_mul, ← Finset.mul_sum, hMI_e α δ, mul_assoc]
    rw [h2]; simp_rw [ite_mul, one_mul, zero_mul]
    simpa [A, B, L, Linv, φ] using hBA a d'
  have hIQ : invMetricTensor F e₁ he₁ b₁ z₁ w₁ = Q := by
    calc invMetricTensor F e₁ he₁ b₁ z₁ w₁
      _ = invMetricTensor F e₁ he₁ b₁ z₁ w₁ * 1 := (Matrix.mul_one _).symm
      _ = invMetricTensor F e₁ he₁ b₁ z₁ w₁ * (M₁ * Q) := by rw [hMQ]
      _ = (invMetricTensor F e₁ he₁ b₁ z₁ w₁ * M₁) * Q := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * Q := by rw [invMetricTensor_mul_metricTensor hF e₁ he₁ b₁ hz₁ hw₁]
      _ = Q := Matrix.one_mul Q
  exact congrArg (fun X : Matrix (Fin n₁) (Fin n₁) ℂ ↦ X b d) hIQ

/-- Contraction of the inverse fundamental metric tensor against an antiholomorphic covector
transforming by `X₁ b = ∑ δ, conj (A δ b) * X₂ δ`. -/
theorem invMetricTensor_dot_change {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (e₁ : OpenPartialHomeomorph M E) (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₁ : ℕ} (b₁ : Module.Basis (Fin n₁) ℂ E)
    (e₂ : OpenPartialHomeomorph M E) (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₂ : ℕ} (b₂ : Module.Basis (Fin n₂) ℂ E)
    {z₁ w₁ : E} (hz₁ : z₁ ∈ e₁.target) (hw₁ : w₁ ≠ 0) (hz₂ : e₁.symm z₁ ∈ e₂.source)
    (X₁ : Fin n₁ → ℂ) (X₂ : Fin n₂ → ℂ)
    (hX : ∀ b : Fin n₁, X₁ b =
      ∑ δ : Fin n₂, conj (b₂.repr (fderiv ℂ (e₂ ∘ e₁.symm) z₁ (b₁ b)) δ) * X₂ δ)
    (d : Fin n₁) :
    ∑ b : Fin n₁, invMetricTensor F e₁ he₁ b₁ z₁ w₁ b d * X₁ b =
      ∑ β : Fin n₂, b₁.repr (fderiv ℂ (e₁ ∘ e₂.symm) (e₂ (e₁.symm z₁)) (b₂ β)) d *
        ∑ α : Fin n₂,
          invMetricTensor F e₂ he₂ b₂ (e₂ (e₁.symm z₁)) (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁) α β *
            X₂ α := by
  let A : Fin n₂ → Fin n₁ → ℂ := fun α a ↦ b₂.repr (fderiv ℂ (e₂ ∘ e₁.symm) z₁ (b₁ a)) α
  let B : Fin n₁ → Fin n₂ → ℂ :=
    fun a α ↦ b₁.repr (fderiv ℂ (e₁ ∘ e₂.symm) (e₂ (e₁.symm z₁)) (b₂ α)) a
  let I₂ := invMetricTensor F e₂ he₂ b₂ (e₂ (e₁.symm z₁)) (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁)
  have hAB := chartTrans_sum_mul_inv e₁ he₁ b₁ e₂ he₂ b₂ hz₁ hz₂
  have hterm (b : Fin n₁) :
      invMetricTensor F e₁ he₁ b₁ z₁ w₁ b d * X₁ b =
      ∑ β : Fin n₂, B d β *
        ((∑ δ : Fin n₂, conj (A δ b) * X₂ δ) * (∑ α : Fin n₂, conj (B b α) * I₂ α β)) := by
    have hrhs (β : Fin n₂) :
        B d β * ((∑ δ : Fin n₂, conj (A δ b) * X₂ δ) * (∑ α : Fin n₂, conj (B b α) * I₂ α β)) =
        ∑ α : Fin n₂, ∑ δ : Fin n₂,
          B d β * (conj (A δ b) * X₂ δ) * (conj (B b α) * I₂ α β) := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun δ _ ↦ by ring
    simp_rw [hrhs]
    rw [Finset.sum_comm, invMetricTensor_change hF e₁ he₁ b₁ e₂ he₂ b₂ hz₁ hw₁ hz₂ b d, hX b,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun δ _ ↦ ?_
    dsimp [A, B, I₂]; ring
  simp_rw [hterm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [← Finset.mul_sum]; congr 1
  rw [sum_conj_ortho_prod A B hAB X₂ (fun α ↦ I₂ α β)]
  exact Finset.sum_congr rfl fun α _ ↦ mul_comm _ _

end MetricTensorChange

/-! ### 4. Transformation Laws for the Chern–Finsler Connections and Horizontal Torsion -/

section ConnectionChange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Transformation law for the Chern–Finsler nonlinear connection `N^d_c` under a holomorphic chart
and basis change. -/
theorem nonlinearConn_change {F : TangentBundle 𝓘(ℂ, E) M → ℝ} (hF : IsComplexFinslerMetric F)
    (e₁ : OpenPartialHomeomorph M E) (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₁ : ℕ} (b₁ : Module.Basis (Fin n₁) ℂ E)
    (e₂ : OpenPartialHomeomorph M E) (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₂ : ℕ} (b₂ : Module.Basis (Fin n₂) ℂ E)
    {z₁ w₁ : E} (hz₁ : z₁ ∈ e₁.target) (hw₁ : w₁ ≠ 0) (hz₂ : e₁.symm z₁ ∈ e₂.source)
    (d c : Fin n₁) :
    nonlinearConn F e₁ he₁ b₁ z₁ w₁ d c =
      ∑ β : Fin n₂, ∑ γ : Fin n₂,
        b₁.repr (fderiv ℂ (e₁ ∘ e₂.symm) (e₂ (e₁.symm z₁)) (b₂ β)) d *
          b₂.repr (fderiv ℂ (e₂ ∘ e₁.symm) z₁ (b₁ c)) γ *
          nonlinearConn F e₂ he₂ b₂ (e₂ (e₁.symm z₁)) (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁) β γ +
      ∑ β : Fin n₂,
        b₁.repr (fderiv ℂ (e₁ ∘ e₂.symm) (e₂ (e₁.symm z₁)) (b₂ β)) d *
          b₂.repr (fderiv ℂ (fderiv ℂ (e₂ ∘ e₁.symm)) z₁ (b₁ c) w₁) β := by
  let φ := e₂ ∘ e₁.symm
  let L := fderiv ℂ φ
  let Linv := fderiv ℂ (e₁ ∘ e₂.symm)
  have : FiniteDimensional ℂ E := b₁.finiteDimensional_of_finite
  have hφ_cd := chartTrans_contDiffAt e₁ he₁ e₂ he₂ hz₁ hz₂
  have hL_diff : DifferentiableAt ℂ L z₁ :=
    (hφ_cd.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hφ_diff : DifferentiableAt ℂ φ z₁ := hφ_cd.differentiableAt (by simp)
  let A : Fin n₂ → Fin n₁ → ℂ := fun α a ↦ b₂.repr (L z₁ (b₁ a)) α
  let B : Fin n₁ → Fin n₂ → ℂ := fun a α ↦ b₁.repr (Linv (e₂ (e₁.symm z₁)) (b₂ α)) a
  have hLw₁ := chartTrans_fderiv_ne_zero e₁ he₁ e₂ he₂ hz₁ hw₁ hz₂
  have hz₂T : e₂ (e₁.symm z₁) ∈ e₂.target := e₂.map_source hz₂
  have hz_ev : (fun w' ↦ partialZ b₁ c (coordSqNorm F e₁ he₁) z₁ w') =ᶠ[𝓝 w₁]
      fun w' ↦ ∑ γ : Fin n₂, A γ c * partialZ b₂ γ (coordSqNorm F e₂ he₂) (φ z₁) (L z₁ w') +
        ∑ γ : Fin n₂, b₂.repr (fderiv ℂ L z₁ (b₁ c) w') γ *
          partialW b₂ γ (coordSqNorm F e₂ he₂) (φ z₁) (L z₁ w') := by
    filter_upwards [isOpen_ne.mem_nhds hw₁] with w' hw'
    have hq_ev_z : (fun z' ↦ coordSqNorm F e₁ he₁ z' w') =ᶠ[𝓝 z₁]
        fun z' ↦ coordSqNorm F e₂ he₂ (φ z') (L z' w') :=
      (continuousAt_id.prodMk continuousAt_const).eventually
        (coordSqNorm_eventuallyEq_change F e₁ he₁ e₂ he₂ hz₁ w' hz₂)
    have hLw' := chartTrans_fderiv_ne_zero e₁ he₁ e₂ he₂ hz₁ hw' hz₂
    have hdG₂ := (contDiffAt_coordSqNorm hF e₂ he₂ hz₂T hLw').differentiableAt (by simp)
    rw [partialZ_apply, hq_ev_z.wirtingerDeriv_eq,
      ← partialZ_apply b₁ c (fun z' w'' ↦ coordSqNorm F e₂ he₂ (φ z') (L z' w'')) z₁ w']
    exact partialZ_comp_holomorphic b₂ b₁ c φ L (coordSqNorm F e₂ he₂) z₁ w' hdG₂ hφ_diff hL_diff
  have hwb_z (b : Fin n₁) :
      partialWBar b₁ b (partialZ b₁ c (coordSqNorm F e₁ he₁)) z₁ w₁ =
        ∑ δ : Fin n₂, conj (A δ b) *
          (∑ γ : Fin n₂, A γ c *
            partialWBar b₂ δ (partialZ b₂ γ (coordSqNorm F e₂ he₂)) (φ z₁) (L z₁ w₁) +
          ∑ γ : Fin n₂, b₂.repr (fderiv ℂ L z₁ (b₁ c) w₁) γ *
            metricTensor F e₂ he₂ b₂ (φ z₁) (L z₁ w₁) γ δ) := by
    rw [partialWBar_apply, hz_ev.conjWirtingerDeriv_eq]
    have hG2_cd : ContDiffAt ℝ 2 (Function.uncurry (coordSqNorm F e₂ he₂)) (φ z₁, L z₁ w₁) :=
      (contDiffAt_coordSqNorm hF e₂ he₂ hz₂T hLw₁).of_le (by norm_num)
    have hdpZ (γ : Fin n₂) := partialZ_const_comp_diff b₂ γ (L := L z₁) hG2_cd
    have hdpW (γ : Fin n₂) := partialW_const_comp_diff b₂ γ (L := L z₁) hG2_cd
    have hlinC (γ : Fin n₂) : DifferentiableAt ℂ
        (fun w' ↦ b₂.repr (fderiv ℂ L z₁ (b₁ c) w') γ) w₁ :=
      ContinuousLinearMap.differentiableAt
        ((b₂.coord γ).comp (fderiv ℂ L z₁ (b₁ c)).toLinearMap).toContinuousLinearMap
    have hd1 (γ : Fin n₂) := (hdpZ γ).const_mul (A γ c)
    have hd2 (γ : Fin n₂) := (hlinC γ).restrictScalars ℝ |>.fun_mul (hdpW γ)
    rw [conjWirtingerDeriv_add_apply (DifferentiableAt.fun_sum fun γ _ ↦ hd1 γ)
        (DifferentiableAt.fun_sum fun γ _ ↦ hd2 γ),
      conjWirtingerDeriv_finset_sum Finset.univ fun γ _ ↦ hd1 γ,
      conjWirtingerDeriv_finset_sum Finset.univ fun γ _ ↦ hd2 γ]
    have hterm1 (γ : Fin n₂) :
        TauCeti.conjWirtingerDeriv
          (fun w' ↦ A γ c * partialZ b₂ γ (coordSqNorm F e₂ he₂) (φ z₁) (L z₁ w')) w₁ (b₁ b) =
        ∑ δ : Fin n₂, conj (A δ b) * (A γ c *
          partialWBar b₂ δ (partialZ b₂ γ (coordSqNorm F e₂ he₂)) (φ z₁) (L z₁ w₁)) := by
      have hdp2 : DifferentiableAt ℝ (partialZ b₂ γ (coordSqNorm F e₂ he₂) (φ z₁)) (L z₁ w₁) :=
        (contDiffAt_partialZ b₂ γ (m := ∞) (contDiffAt_coordSqNorm hF e₂ he₂ hz₂T hLw₁)
          (by simp)).differentiableAt (by simp) |>.comp (L z₁ w₁)
          (differentiableAt_const (φ z₁) |>.prodMk differentiableAt_id)
      have hpc := partialWBar_comp_holomorphic b₂ b₁ b (fun _ ↦ φ z₁) (fun _ ↦ L z₁)
        (partialZ b₂ γ (coordSqNorm F e₂ he₂)) z₁ w₁ hdp2
      rw [conjWirtingerDeriv_const_mul _ (hdpZ γ)]
      change A γ c * partialWBar b₁ b
        (fun _ w' ↦ partialZ b₂ γ (coordSqNorm F e₂ he₂) (φ z₁) (L z₁ w')) z₁ w₁ = _
      rw [hpc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun δ _ ↦ by dsimp [A]; ring
    have hterm2 (γ : Fin n₂) :
        TauCeti.conjWirtingerDeriv
          (fun w' ↦ b₂.repr (fderiv ℂ L z₁ (b₁ c) w') γ *
            partialW b₂ γ (coordSqNorm F e₂ he₂) (φ z₁) (L z₁ w')) w₁ (b₁ b) =
        ∑ δ : Fin n₂, conj (A δ b) * (b₂.repr (fderiv ℂ L z₁ (b₁ c) w₁) γ *
          metricTensor F e₂ he₂ b₂ (φ z₁) (L z₁ w₁) γ δ) := by
      have hdp2 : DifferentiableAt ℝ (partialW b₂ γ (coordSqNorm F e₂ he₂) (φ z₁)) (L z₁ w₁) :=
        (contDiffAt_partialW b₂ γ (m := ∞) (contDiffAt_coordSqNorm hF e₂ he₂ hz₂T hLw₁)
          (by simp)).differentiableAt (by simp) |>.comp (L z₁ w₁)
          (differentiableAt_const (φ z₁) |>.prodMk differentiableAt_id)
      have hpc := partialWBar_comp_holomorphic b₂ b₁ b (fun _ ↦ φ z₁) (fun _ ↦ L z₁)
        (partialW b₂ γ (coordSqNorm F e₂ he₂)) z₁ w₁ hdp2
      rw [conjWirtingerDeriv_holo_mul (hlinC γ) (hdpW γ)]
      change b₂.repr (fderiv ℂ L z₁ (b₁ c) w₁) γ *
        partialWBar b₁ b (fun _ w' ↦ partialW b₂ γ (coordSqNorm F e₂ he₂) (φ z₁) (L z₁ w'))
          z₁ w₁ = _
      rw [hpc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun δ _ ↦ ?_
      rw [← partialW_partialWBar_comm b₂ γ δ hG2_cd, ← metricTensor_apply]
      dsimp [A]; ring
    simp_rw [hterm1, hterm2, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    simp_rw [← mul_add, ← Finset.mul_sum]
  let I₂ := invMetricTensor F e₂ he₂ b₂ (φ z₁) (L z₁ w₁)
  let M₂ := metricTensor F e₂ he₂ b₂ (φ z₁) (L z₁ w₁)
  have hM₂I₂ : M₂ * I₂ = 1 := metricTensor_mul_invMetricTensor hF e₂ he₂ b₂ hz₂T hLw₁
  have hMI_e (γ β : Fin n₂) : (∑ α : Fin n₂, M₂ γ α * I₂ α β) = if γ = β then 1 else 0 :=
    congrArg (fun X : Matrix (Fin n₂) (Fin n₂) ℂ ↦ X γ β) hM₂I₂
  rw [nonlinearConn_apply,
    invMetricTensor_dot_change hF e₁ he₁ b₁ e₂ he₂ b₂ hz₁ hw₁ hz₂ _ _ hwb_z d]
  conv_lhs => simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [nonlinearConn_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by dsimp [B, A, I₂, φ, L, Linv]; ring
  · refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.sum_comm]
    have h1 (γ : Fin n₂) :
        (∑ α : Fin n₂, B d β * (I₂ α β * (b₂.repr (fderiv ℂ L z₁ (b₁ c) w₁) γ * M₂ γ α))) =
        B d β * b₂.repr (fderiv ℂ L z₁ (b₁ c) w₁) γ * (if γ = β then 1 else 0) := by
      have hl :
          (∑ α : Fin n₂, B d β * (I₂ α β * (b₂.repr (fderiv ℂ L z₁ (b₁ c) w₁) γ * M₂ γ α))) =
          B d β * b₂.repr (fderiv ℂ L z₁ (b₁ c) w₁) γ * (∑ α : Fin n₂, M₂ γ α * I₂ α β) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ ↦ by dsimp [B, I₂, M₂]; ring
      rw [hl, hMI_e γ β]
    change (∑ γ : Fin n₂, ∑ α : Fin n₂,
        B d β * (I₂ α β * (b₂.repr (fderiv ℂ L z₁ (b₁ c) w₁) γ * M₂ γ α))) = _
    simp_rw [h1, mul_ite, mul_one, mul_zero]
    simp [B, Linv, L, φ]

/-- Transformation law for the Chern–Finsler linear connection coefficients `Γ^d_{j;c}` under a
holomorphic chart and basis change. -/
theorem chernConnCoeff_change {F : TangentBundle 𝓘(ℂ, E) M → ℝ} (hF : IsComplexFinslerMetric F)
    (e₁ : OpenPartialHomeomorph M E) (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₁ : ℕ} (b₁ : Module.Basis (Fin n₁) ℂ E)
    (e₂ : OpenPartialHomeomorph M E) (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₂ : ℕ} (b₂ : Module.Basis (Fin n₂) ℂ E)
    {z₁ w₁ : E} (hz₁ : z₁ ∈ e₁.target) (hw₁ : w₁ ≠ 0) (hz₂ : e₁.symm z₁ ∈ e₂.source)
    (d j c : Fin n₁) :
    chernConnCoeff F e₁ he₁ b₁ z₁ w₁ d j c =
      ∑ β : Fin n₂, ∑ α : Fin n₂, ∑ γ : Fin n₂,
        b₁.repr (fderiv ℂ (e₁ ∘ e₂.symm) (e₂ (e₁.symm z₁)) (b₂ β)) d *
          b₂.repr (fderiv ℂ (e₂ ∘ e₁.symm) z₁ (b₁ j)) α *
          b₂.repr (fderiv ℂ (e₂ ∘ e₁.symm) z₁ (b₁ c)) γ *
          chernConnCoeff F e₂ he₂ b₂ (e₂ (e₁.symm z₁)) (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁) β α γ +
      ∑ β : Fin n₂,
        b₁.repr (fderiv ℂ (e₁ ∘ e₂.symm) (e₂ (e₁.symm z₁)) (b₂ β)) d *
          b₂.repr (fderiv ℂ (fderiv ℂ (e₂ ∘ e₁.symm)) z₁ (b₁ c) (b₁ j)) β := by
  let φ := e₂ ∘ e₁.symm
  let L := fderiv ℂ φ
  let Linv := fderiv ℂ (e₁ ∘ e₂.symm)
  have : FiniteDimensional ℂ E := b₁.finiteDimensional_of_finite
  let A : Fin n₂ → Fin n₁ → ℂ := fun α a ↦ b₂.repr (L z₁ (b₁ a)) α
  let B : Fin n₁ → Fin n₂ → ℂ := fun a α ↦ b₁.repr (Linv (e₂ (e₁.symm z₁)) (b₂ α)) a
  have hLw₁ := chartTrans_fderiv_ne_zero e₁ he₁ e₂ he₂ hz₁ hw₁ hz₂
  have hz₂T : e₂ (e₁.symm z₁) ∈ e₂.target := e₂.map_source hz₂
  have hN_ev : (fun w' ↦ nonlinearConn F e₁ he₁ b₁ z₁ w' d c) =ᶠ[𝓝 w₁]
      fun w' ↦ (∑ β : Fin n₂, ∑ γ : Fin n₂, B d β * A γ c *
        nonlinearConn F e₂ he₂ b₂ (e₂ (e₁.symm z₁)) (L z₁ w') β γ) +
        ∑ β : Fin n₂, B d β * b₂.repr (fderiv ℂ L z₁ (b₁ c) w') β := by
    filter_upwards [isOpen_ne.mem_nhds hw₁] with w' hw'
    exact nonlinearConn_change hF e₁ he₁ b₁ e₂ he₂ b₂ hz₁ hw' hz₂ d c
  rw [chernConnCoeff_apply, partialW_apply, hN_ev.wirtingerDeriv_eq]
  have hN₂_diff (β γ : Fin n₂) : DifferentiableAt ℝ
      (fun w'' ↦ nonlinearConn F e₂ he₂ b₂ (e₂ (e₁.symm z₁)) w'' β γ) (L z₁ w₁) :=
    (contDiffAt_nonlinearConn_entry hF e₂ he₂ b₂ hz₂T hLw₁ β γ).differentiableAt (by simp) |>.comp
      (L z₁ w₁) (differentiableAt_const _ |>.prodMk differentiableAt_id)
  have hN₂_c (β γ : Fin n₂) : DifferentiableAt ℝ
      (fun w' ↦ nonlinearConn F e₂ he₂ b₂ (e₂ (e₁.symm z₁)) (L z₁ w') β γ) w₁ :=
    (hN₂_diff β γ).comp w₁ ((L z₁).differentiableAt.restrictScalars ℝ)
  have hN₂_comp_diff (β γ : Fin n₂) : DifferentiableAt ℝ
      (fun w' ↦ B d β * A γ c *
        nonlinearConn F e₂ he₂ b₂ (e₂ (e₁.symm z₁)) (L z₁ w') β γ) w₁ :=
    (hN₂_c β γ).const_mul _
  let ℓ : E →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    (∑ β : Fin n₂, B d β • (b₂.coord β).comp (fderiv ℂ L z₁ (b₁ c)).toLinearMap)
  have hℓ_eq (w' : E) : (∑ β : Fin n₂, B d β * b₂.repr (fderiv ℂ L z₁ (b₁ c) w') β) = ℓ w' := by
    simp [ℓ, Basis.coord_apply, smul_eq_mul]
  simp_rw [hℓ_eq]
  rw [wirtingerDeriv_add_apply
      (DifferentiableAt.fun_sum fun β _ ↦ DifferentiableAt.fun_sum fun γ _ ↦ hN₂_comp_diff β γ)
      (ℓ.differentiableAt.restrictScalars ℝ),
    wirtingerDeriv_clm_apply]
  congr 1
  · rw [wirtingerDeriv_finset_sum Finset.univ
      fun β _ ↦ DifferentiableAt.fun_sum fun γ _ ↦ hN₂_comp_diff β γ]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [wirtingerDeriv_finset_sum Finset.univ fun γ _ ↦ hN₂_comp_diff β γ]
    have hterm (γ : Fin n₂) :
        TauCeti.wirtingerDeriv
          (fun w' ↦ B d β * A γ c *
            nonlinearConn F e₂ he₂ b₂ (e₂ (e₁.symm z₁)) (L z₁ w') β γ) w₁ (b₁ j) =
        ∑ α : Fin n₂, B d β * A α j * A γ c *
          chernConnCoeff F e₂ he₂ b₂ (e₂ (e₁.symm z₁)) (L z₁ w₁) β α γ := by
      rw [wirtingerDeriv_const_mul _ (hN₂_c β γ)]
      have hpc := partialW_comp_holomorphic b₂ b₁ j (fun _ ↦ e₂ (e₁.symm z₁)) (fun _ ↦ L z₁)
        (fun z' w' ↦ nonlinearConn F e₂ he₂ b₂ z' w' β γ) z₁ w₁ (hN₂_diff β γ)
      rw [← partialW_apply b₁ j
        (fun _ w' ↦ nonlinearConn F e₂ he₂ b₂ (e₂ (e₁.symm z₁)) (L z₁ w') β γ) z₁ w₁,
        hpc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [← chernConnCoeff_apply]; dsimp [A, B, L, Linv, φ]; ring
    simp_rw [hterm]
    exact Finset.sum_comm
  · simp [ℓ, Basis.coord_apply, smul_eq_mul, B, Linv, L, φ]

/-- Tensorial transformation law for the horizontal torsion `Γ^d_{j;c} - Γ^d_{c;j}`: the
second-derivative inhomogeneous terms cancel by Schwarz symmetry of `fderiv ℂ (e₂ ∘ e₁.symm)`. -/
theorem chernConnCoeff_sub_change {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (e₁ : OpenPartialHomeomorph M E) (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₁ : ℕ} (b₁ : Module.Basis (Fin n₁) ℂ E)
    (e₂ : OpenPartialHomeomorph M E) (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₂ : ℕ} (b₂ : Module.Basis (Fin n₂) ℂ E)
    {z₁ w₁ : E} (hz₁ : z₁ ∈ e₁.target) (hw₁ : w₁ ≠ 0) (hz₂ : e₁.symm z₁ ∈ e₂.source)
    (d j c : Fin n₁) :
    chernConnCoeff F e₁ he₁ b₁ z₁ w₁ d j c - chernConnCoeff F e₁ he₁ b₁ z₁ w₁ d c j =
      ∑ β : Fin n₂, ∑ α : Fin n₂, ∑ γ : Fin n₂,
        b₁.repr (fderiv ℂ (e₁ ∘ e₂.symm) (e₂ (e₁.symm z₁)) (b₂ β)) d *
          b₂.repr (fderiv ℂ (e₂ ∘ e₁.symm) z₁ (b₁ j)) α *
          b₂.repr (fderiv ℂ (e₂ ∘ e₁.symm) z₁ (b₁ c)) γ *
          (chernConnCoeff F e₂ he₂ b₂ (e₂ (e₁.symm z₁))
              (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁) β α γ -
            chernConnCoeff F e₂ he₂ b₂ (e₂ (e₁.symm z₁))
              (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁) β γ α) := by
  have hsymm : fderiv ℂ (fderiv ℂ (e₂ ∘ e₁.symm)) z₁ (b₁ c) (b₁ j) =
      fderiv ℂ (fderiv ℂ (e₂ ∘ e₁.symm)) z₁ (b₁ j) (b₁ c) :=
    ((chartTrans_contDiffAt e₁ he₁ e₂ he₂ hz₁ hz₂).of_le
      (m := 2) (by simp)).isSymmSndFDerivAt (by simp) (b₁ c) (b₁ j)
  rw [chernConnCoeff_change hF e₁ he₁ b₁ e₂ he₂ b₂ hz₁ hw₁ hz₂ d j c,
    chernConnCoeff_change hF e₁ he₁ b₁ e₂ he₂ b₂ hz₁ hw₁ hz₂ d c j, hsymm,
    add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  nth_rw 2 [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun γ _ ↦ by ring

end ConnectionChange

/-! ### 5. Transformation Laws for Horizontal Derivatives, Cartan Torsion, and Curvature -/

section CurvatureChange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Tensorial chain rule for the antiholomorphic horizontal derivative `δ_{\bar l}` under a
holomorphic chart and basis change `(z, w) ↦ (φ z, Dφ_z w)`: the inhomogeneous second-derivative
terms in `∂_{\bar z^l}(f ∘ Φ)` and `N^s_l` cancel identically. -/
theorem horizontalZBar_change {F : TangentBundle 𝓘(ℂ, E) M → ℝ} (hF : IsComplexFinslerMetric F)
    (e₁ : OpenPartialHomeomorph M E) (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₁ : ℕ} (b₁ : Module.Basis (Fin n₁) ℂ E)
    (e₂ : OpenPartialHomeomorph M E) (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₂ : ℕ} (b₂ : Module.Basis (Fin n₂) ℂ E)
    {z₁ w₁ : E} (hz₁ : z₁ ∈ e₁.target) (hw₁ : w₁ ≠ 0) (hz₂ : e₁.symm z₁ ∈ e₂.source)
    (l : Fin n₁) (f : E → E → ℂ)
    (hf : DifferentiableAt ℝ (Function.uncurry f)
      (e₂ (e₁.symm z₁), fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁)) :
    horizontalZBar F e₁ he₁ b₁ l
        (fun z' w' ↦ f (e₂ (e₁.symm z')) (fderiv ℂ (e₂ ∘ e₁.symm) z' w')) z₁ w₁ =
      ∑ δ : Fin n₂, conj (b₂.repr (fderiv ℂ (e₂ ∘ e₁.symm) z₁ (b₁ l)) δ) *
        horizontalZBar F e₂ he₂ b₂ δ f (e₂ (e₁.symm z₁)) (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁) := by
  let φ := e₂ ∘ e₁.symm
  let L := fderiv ℂ φ
  let A : Fin n₂ → Fin n₁ → ℂ := fun α a ↦ b₂.repr (L z₁ (b₁ a)) α
  let B : Fin n₁ → Fin n₂ → ℂ := fun a α ↦ b₁.repr (fderiv ℂ (e₁ ∘ e₂.symm) (φ z₁) (b₂ α)) a
  have hφ_cd := chartTrans_contDiffAt e₁ he₁ e₂ he₂ hz₁ hz₂
  have hφ_d : DifferentiableAt ℂ φ z₁ := hφ_cd.differentiableAt (by simp)
  have hL_d : DifferentiableAt ℂ L z₁ :=
    (hφ_cd.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hfw : DifferentiableAt ℝ (f (φ z₁)) (L z₁ w₁) :=
    hf.comp (L z₁ w₁) ((differentiableAt_const (φ z₁)).prodMk differentiableAt_id)
  have hAB : ∀ α γ, ∑ b : Fin n₁, A α b * B b γ = if α = γ then 1 else 0 :=
    chartTrans_sum_mul_inv e₁ he₁ b₁ e₂ he₂ b₂ hz₁ hz₂
  have hN_contract (σ : Fin n₂) :
      ∑ s : Fin n₁, A σ s * nonlinearConn F e₁ he₁ b₁ z₁ w₁ s l =
        ∑ δ : Fin n₂, A δ l * nonlinearConn F e₂ he₂ b₂ (φ z₁) (L z₁ w₁) σ δ +
          b₂.repr (fderiv ℂ L z₁ (b₁ l) w₁) σ := by
    have hsum1 (Y : Fin n₂ → ℂ) : ∑ s : Fin n₁, A σ s * ∑ β : Fin n₂, B s β * Y β = Y σ := by
      simpa only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] using sum_ortho_prod A B hAB (fun α ↦ if α = σ then 1 else 0) Y
    have heq (s : Fin n₁) :
        A σ s * nonlinearConn F e₁ he₁ b₁ z₁ w₁ s l =
          A σ s * ∑ β : Fin n₂, B s β *
            (∑ γ : Fin n₂, A γ l * nonlinearConn F e₂ he₂ b₂ (φ z₁) (L z₁ w₁) β γ) +
          A σ s * ∑ β : Fin n₂, B s β * b₂.repr (fderiv ℂ L z₁ (b₁ l) w₁) β := by
      rw [nonlinearConn_change hF e₁ he₁ b₁ e₂ he₂ b₂ hz₁ hw₁ hz₂ s l, mul_add]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun γ _ ↦ by dsimp only [A, B, L, φ, Function.comp_apply]; ring
    simp_rw [heq, Finset.sum_add_distrib, hsum1]
  have hpZ := partialZBar_comp_holomorphic b₂ b₁ l φ L f z₁ w₁ hf hφ_d hL_d
  have hpw (s : Fin n₁) :
      partialWBar b₁ s (fun z' w' ↦ f (φ z') (L z' w')) z₁ w₁ =
        ∑ σ : Fin n₂, conj (A σ s) * partialWBar b₂ σ f (φ z₁) (L z₁ w₁) :=
    partialWBar_comp_holomorphic b₂ b₁ s φ L f z₁ w₁ hfw
  have hWsum :
      (∑ s : Fin n₁, conj (nonlinearConn F e₁ he₁ b₁ z₁ w₁ s l) *
          partialWBar b₁ s (fun z' w' ↦ f (φ z') (L z' w')) z₁ w₁) =
        ∑ σ : Fin n₂, conj (b₂.repr (fderiv ℂ L z₁ (b₁ l) w₁) σ) *
            partialWBar b₂ σ f (φ z₁) (L z₁ w₁) +
          ∑ δ : Fin n₂, conj (A δ l) *
            ∑ σ : Fin n₂, conj (nonlinearConn F e₂ he₂ b₂ (φ z₁) (L z₁ w₁) σ δ) *
              partialWBar b₂ σ f (φ z₁) (L z₁ w₁) := by
    simp_rw [hpw, Finset.mul_sum]; rw [Finset.sum_comm]
    have hstep (σ : Fin n₂) :
        (∑ s : Fin n₁, conj (nonlinearConn F e₁ he₁ b₁ z₁ w₁ s l) *
            (conj (A σ s) * partialWBar b₂ σ f (φ z₁) (L z₁ w₁))) =
          conj (b₂.repr (fderiv ℂ L z₁ (b₁ l) w₁) σ) * partialWBar b₂ σ f (φ z₁) (L z₁ w₁) +
            ∑ δ : Fin n₂, conj (A δ l) *
              (conj (nonlinearConn F e₂ he₂ b₂ (φ z₁) (L z₁ w₁) σ δ) *
                partialWBar b₂ σ f (φ z₁) (L z₁ w₁)) := by
      have hc := congrArg conj (hN_contract σ)
      simp only [map_add, map_sum, map_mul] at hc
      trans (∑ s : Fin n₁, conj (A σ s) * conj (nonlinearConn F e₁ he₁ b₁ z₁ w₁ s l)) *
          partialWBar b₂ σ f (φ z₁) (L z₁ w₁)
      · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ ↦ by ring
      · rw [hc, add_mul, Finset.sum_mul, add_comm]
        exact congrArg (_ + ·) (Finset.sum_congr rfl fun δ _ ↦ by ring)
    simp_rw [hstep, Finset.sum_add_distrib]
    congr 1; rw [Finset.sum_comm]
  rw [horizontalZBar_apply]
  change partialZBar b₁ l (fun z' w' ↦ f (φ z') (L z' w')) z₁ w₁ -
      (∑ s : Fin n₁, conj (nonlinearConn F e₁ he₁ b₁ z₁ w₁ s l) *
        partialWBar b₁ s (fun z' w' ↦ f (φ z') (L z' w')) z₁ w₁) = _
  rw [hpZ, hWsum]
  simp only [horizontalZBar_apply, mul_sub, Finset.sum_sub_distrib]
  dsimp only [A, L, φ, Function.comp_apply]; ring

/-- Tensorial transformation law for the Cartan torsion tensor `C^m_{ir}` under a holomorphic
chart and basis change. -/
theorem cartanCoeff_change {F : TangentBundle 𝓘(ℂ, E) M → ℝ} (hF : IsComplexFinslerMetric F)
    (e₁ : OpenPartialHomeomorph M E) (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₁ : ℕ} (b₁ : Module.Basis (Fin n₁) ℂ E)
    (e₂ : OpenPartialHomeomorph M E) (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₂ : ℕ} (b₂ : Module.Basis (Fin n₂) ℂ E)
    {z₁ w₁ : E} (hz₁ : z₁ ∈ e₁.target) (hw₁ : w₁ ≠ 0) (hz₂ : e₁.symm z₁ ∈ e₂.source)
    (m i r : Fin n₁) :
    cartanCoeff F e₁ he₁ b₁ z₁ w₁ m i r =
      ∑ μ : Fin n₂, ∑ α : Fin n₂, ∑ ρ : Fin n₂,
        b₁.repr (fderiv ℂ (e₁ ∘ e₂.symm) (e₂ (e₁.symm z₁)) (b₂ μ)) m *
          b₂.repr (fderiv ℂ (e₂ ∘ e₁.symm) z₁ (b₁ i)) α *
          b₂.repr (fderiv ℂ (e₂ ∘ e₁.symm) z₁ (b₁ r)) ρ *
          cartanCoeff F e₂ he₂ b₂ (e₂ (e₁.symm z₁))
            (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁) μ α ρ := by
  let φ := e₂ ∘ e₁.symm
  let L := fderiv ℂ φ z₁
  let A : Fin n₂ → Fin n₁ → ℂ := fun α a ↦ b₂.repr (L (b₁ a)) α
  let B : Fin n₁ → Fin n₂ → ℂ := fun a α ↦ b₁.repr (fderiv ℂ (e₁ ∘ e₂.symm) (φ z₁) (b₂ α)) a
  have hz₂T : φ z₁ ∈ e₂.target := e₂.map_source hz₂
  have hLw₁ := chartTrans_fderiv_ne_zero e₁ he₁ e₂ he₂ hz₁ hw₁ hz₂
  have hAB : ∀ α γ, ∑ b : Fin n₁, A α b * B b γ = if α = γ then 1 else 0 :=
    chartTrans_sum_mul_inv e₁ he₁ b₁ e₂ he₂ b₂ hz₁ hz₂
  have hdG (q : Fin n₁) :
      partialW b₁ r (fun z' w' ↦ metricTensor F e₁ he₁ b₁ z' w' i q) z₁ w₁ =
        ∑ β : Fin n₂, conj (A β q) *
          ∑ α : Fin n₂, ∑ ρ : Fin n₂, A α i * A ρ r *
            partialW b₂ ρ (fun z' w' ↦ metricTensor F e₂ he₂ b₂ z' w' α β) (φ z₁) (L w₁) := by
    have hev : (fun w' ↦ metricTensor F e₁ he₁ b₁ z₁ w' i q) =ᶠ[𝓝 w₁] fun w' ↦
        ∑ α : Fin n₂, ∑ β : Fin n₂, A α i * conj (A β q) *
          metricTensor F e₂ he₂ b₂ (φ z₁) (L w') α β := by
      filter_upwards [isOpen_ne.mem_nhds hw₁] with w' hw'
      exact metricTensor_change hF e₁ he₁ b₁ e₂ he₂ b₂ hz₁ hw' hz₂ i q
    have hdm (α β : Fin n₂) :
        DifferentiableAt ℝ (fun w' ↦ metricTensor F e₂ he₂ b₂ (φ z₁) (L w') α β) w₁ := by
      have hd := (contDiffAt_metricTensor_entry hF e₂ he₂ b₂ hz₂T hLw₁ α β).differentiableAt
        (by simp)
      exact hd.comp w₁
        ((differentiableAt_const (φ z₁)).prodMk (L.differentiableAt.restrictScalars ℝ))
    have hdm2 (α β : Fin n₂) :
        DifferentiableAt ℝ (fun w' ↦ metricTensor F e₂ he₂ b₂ (φ z₁) w' α β) (L w₁) := by
      have hd := (contDiffAt_metricTensor_entry hF e₂ he₂ b₂ hz₂T hLw₁ α β).differentiableAt
        (by simp)
      exact hd.comp (L w₁) ((differentiableAt_const (φ z₁)).prodMk differentiableAt_id)
    rw [partialW_apply, hev.wirtingerDeriv_eq,
      wirtingerDeriv_finset_sum Finset.univ fun α _ ↦
        DifferentiableAt.fun_sum fun β _ ↦ (hdm α β).const_mul _]
    have hstep (α : Fin n₂) :
        TauCeti.wirtingerDeriv (fun w' ↦ ∑ β : Fin n₂, A α i * conj (A β q) *
            metricTensor F e₂ he₂ b₂ (φ z₁) (L w') α β) w₁ (b₁ r) =
          ∑ β : Fin n₂, conj (A β q) * ∑ ρ : Fin n₂, A α i * A ρ r *
            partialW b₂ ρ (fun z' w' ↦ metricTensor F e₂ he₂ b₂ z' w' α β) (φ z₁) (L w₁) := by
      rw [wirtingerDeriv_finset_sum Finset.univ fun β _ ↦ (hdm α β).const_mul _]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [wirtingerDeriv_const_mul _ (hdm α β)]
      have hpc := partialW_comp_holomorphic b₂ b₁ r (fun _ ↦ φ z₁) (fun _ ↦ L)
        (fun z' w' ↦ metricTensor F e₂ he₂ b₂ z' w' α β) z₁ w₁ (hdm2 α β)
      change A α i * conj (A β q) * partialW b₁ r
        (fun _ w' ↦ metricTensor F e₂ he₂ b₂ (φ z₁) (L w') α β) z₁ w₁ = _
      rw [hpc, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ρ _ ↦ by dsimp only [A]; ring
    simp_rw [hstep]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ (Finset.mul_sum ..).symm
  rw [cartanCoeff_apply]
  have hterm (q : Fin n₁) :
      invMetricTensor F e₁ he₁ b₁ z₁ w₁ q m *
          partialW b₁ r (fun z' w' ↦ metricTensor F e₁ he₁ b₁ z' w' i q) z₁ w₁ =
        ∑ μ : Fin n₂, B m μ *
          ((∑ β : Fin n₂, conj (A β q) * ∑ α : Fin n₂, ∑ ρ : Fin n₂, A α i * A ρ r *
              partialW b₂ ρ (fun z' w' ↦ metricTensor F e₂ he₂ b₂ z' w' α β) (φ z₁) (L w₁)) *
            ∑ ν : Fin n₂, conj (B q ν) * invMetricTensor F e₂ he₂ b₂ (φ z₁) (L w₁) ν μ) := by
    rw [invMetricTensor_change hF e₁ he₁ b₁ e₂ he₂ b₂ hz₁ hw₁ hz₂ q m, hdG q]
    have hI : (∑ ν : Fin n₂, ∑ μ : Fin n₂, conj (B q ν) * B m μ *
          invMetricTensor F e₂ he₂ b₂ (φ z₁) (L w₁) ν μ) =
        ∑ μ : Fin n₂, B m μ *
          ∑ ν : Fin n₂, conj (B q ν) * invMetricTensor F e₂ he₂ b₂ (φ z₁) (L w₁) ν μ := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ ↦ by ring
    change (∑ ν : Fin n₂, ∑ μ : Fin n₂, conj (B q ν) * B m μ *
        invMetricTensor F e₂ he₂ b₂ (φ z₁) (L w₁) ν μ) * _ = _
    rw [hI, Finset.sum_mul]; exact Finset.sum_congr rfl fun μ _ ↦ by ring
  simp_rw [hterm]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [← Finset.mul_sum, sum_conj_ortho_prod A B hAB]
  trans ∑ α : Fin n₂, ∑ ρ : Fin n₂, B m μ * A α i * A ρ r *
      ∑ ν : Fin n₂, invMetricTensor F e₂ he₂ b₂ (φ z₁) (L w₁) ν μ *
        partialW b₂ ρ (fun z' w' ↦ metricTensor F e₂ he₂ b₂ z' w' α ν) (φ z₁) (L w₁)
  · rw [Finset.mul_sum]; simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    exact Finset.sum_congr rfl fun ν _ ↦ by ring
  · rfl

private theorem horizontalZBar_holo_sum_add {ι : Type*} (s : Finset ι)
    {F : TangentBundle 𝓘(ℂ, E) M → ℝ} (hF : IsComplexFinslerMetric F)
    (e₁ : OpenPartialHomeomorph M E) (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₁ : ℕ} (b₁ : Module.Basis (Fin n₁) ℂ E)
    (e₂ : OpenPartialHomeomorph M E) (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₂ : ℕ} (b₂ : Module.Basis (Fin n₂) ℂ E)
    {z₁ w₁ : E} (hz₁ : z₁ ∈ e₁.target) (hw₁ : w₁ ≠ 0) (hz₂ : e₁.symm z₁ ∈ e₂.source)
    (l : Fin n₁) (g : E → E → ℂ) (c : ι → E → ℂ) (f : ι → E → E → ℂ) (h : E → E → ℂ)
    (hev : Function.uncurry g =ᶠ[𝓝 (z₁, w₁)] fun q : E × E ↦
      ∑ a ∈ s, c a q.1 * f a (e₂ (e₁.symm q.1)) (fderiv ℂ (e₂ ∘ e₁.symm) q.1 q.2) + h q.1 q.2)
    (hc : ∀ a ∈ s, DifferentiableAt ℂ (c a) z₁)
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (Function.uncurry (f a))
      (e₂ (e₁.symm z₁), fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁))
    (hhz : DifferentiableAt ℂ (fun z' ↦ h z' w₁) z₁)
    (hhw : DifferentiableAt ℂ (fun w' ↦ h z₁ w') w₁) :
    horizontalZBar F e₁ he₁ b₁ l g z₁ w₁ =
      ∑ a ∈ s, c a z₁ * ∑ δ : Fin n₂,
        conj (b₂.repr (fderiv ℂ (e₂ ∘ e₁.symm) z₁ (b₁ l)) δ) *
          horizontalZBar F e₂ he₂ b₂ δ (f a) (e₂ (e₁.symm z₁))
            (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁) := by
  let φ := e₂ ∘ e₁.symm; let L := fderiv ℂ φ
  have hφ_cd := chartTrans_contDiffAt e₁ he₁ e₂ he₂ hz₁ hz₂
  have hφ_d : DifferentiableAt ℂ φ z₁ := hφ_cd.differentiableAt (by simp)
  have hL_d : DifferentiableAt ℂ L z₁ :=
    (hφ_cd.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hfz (a : ι) (ha : a ∈ s) : DifferentiableAt ℝ (fun z' ↦ f a (φ z') (L z' w₁)) z₁ :=
    DifferentiableAt.comp (g := Function.uncurry (f a)) z₁ (hf a ha)
      ((hφ_d.restrictScalars ℝ).prodMk
        (((ContinuousLinearMap.apply ℂ E w₁).differentiableAt.comp z₁ hL_d).restrictScalars ℝ))
  have hfw (a : ι) (ha : a ∈ s) : DifferentiableAt ℝ (fun w' ↦ f a (φ z₁) (L z₁ w')) w₁ :=
    DifferentiableAt.comp (g := Function.uncurry (f a)) w₁ (hf a ha)
      ((differentiableAt_const (φ z₁)).prodMk ((L z₁).differentiableAt.restrictScalars ℝ))
  have hevz : (fun z' ↦ g z' w₁) =ᶠ[𝓝 z₁] fun z' ↦
      ∑ a ∈ s, c a z' * f a (φ z') (L z' w₁) + h z' w₁ :=
    (continuousAt_id.prodMk continuousAt_const).eventually hev
  have hevw : (fun w' ↦ g z₁ w') =ᶠ[𝓝 w₁] fun w' ↦
      ∑ a ∈ s, c a z₁ * f a (φ z₁) (L z₁ w') + h z₁ w' :=
    (continuousAt_const.prodMk continuousAt_id).eventually hev
  have hpZ : partialZBar b₁ l g z₁ w₁ =
      ∑ a ∈ s, c a z₁ * partialZBar b₁ l (fun z' w' ↦ f a (φ z') (L z' w')) z₁ w₁ := by
    rw [partialZBar_apply, hevz.conjWirtingerDeriv_eq,
      conjWirtingerDeriv_add_apply
        (DifferentiableAt.fun_sum fun a ha ↦ ((hc a ha).restrictScalars ℝ).fun_mul (hfz a ha))
        (hhz.restrictScalars ℝ),
      hhz.conjWirtingerDeriv_eq_zero, zero_apply, add_zero,
      conjWirtingerDeriv_finset_sum s fun a ha ↦ ((hc a ha).restrictScalars ℝ).fun_mul (hfz a ha)]
    exact Finset.sum_congr rfl fun a ha ↦ conjWirtingerDeriv_holo_mul (hc a ha) (hfz a ha) (b₁ l)
  have hpW (r : Fin n₁) : partialWBar b₁ r g z₁ w₁ =
      ∑ a ∈ s, c a z₁ * partialWBar b₁ r (fun z' w' ↦ f a (φ z') (L z' w')) z₁ w₁ := by
    rw [partialWBar_apply, hevw.conjWirtingerDeriv_eq,
      conjWirtingerDeriv_add_apply
        (DifferentiableAt.fun_sum fun a ha ↦ (hfw a ha).const_mul (c a z₁))
        (hhw.restrictScalars ℝ),
      hhw.conjWirtingerDeriv_eq_zero, zero_apply, add_zero,
      conjWirtingerDeriv_finset_sum s fun a ha ↦ (hfw a ha).const_mul (c a z₁)]
    exact Finset.sum_congr rfl fun a ha ↦ conjWirtingerDeriv_const_mul (c a z₁) (hfw a ha) (b₁ r)
  rw [horizontalZBar_apply, hpZ]
  simp_rw [hpW, Finset.mul_sum]; rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [← Finset.mul_sum,
    ← horizontalZBar_change hF e₁ he₁ b₁ e₂ he₂ b₂ hz₁ hw₁ hz₂ l (f a) (hf a ha),
    horizontalZBar_apply, mul_sub, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun r _ ↦ by dsimp only [φ, L, Function.comp_apply]; ring

/-- Tensorial transformation law for the Chern–Finsler curvature tensor
`R_{i\overline{j}k\overline{l}}` under a holomorphic chart and basis change. -/
theorem curvatureCoeff_change {F : TangentBundle 𝓘(ℂ, E) M → ℝ} (hF : IsComplexFinslerMetric F)
    (e₁ : OpenPartialHomeomorph M E) (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₁ : ℕ} (b₁ : Module.Basis (Fin n₁) ℂ E)
    (e₂ : OpenPartialHomeomorph M E) (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₂ : ℕ} (b₂ : Module.Basis (Fin n₂) ℂ E)
    {z₁ w₁ : E} (hz₁ : z₁ ∈ e₁.target) (hw₁ : w₁ ≠ 0) (hz₂ : e₁.symm z₁ ∈ e₂.source)
    (i j k l : Fin n₁) :
    curvatureCoeff F e₁ he₁ b₁ z₁ w₁ i j k l =
      ∑ α : Fin n₂, ∑ β : Fin n₂, ∑ γ : Fin n₂, ∑ δ : Fin n₂,
        b₂.repr (fderiv ℂ (e₂ ∘ e₁.symm) z₁ (b₁ i)) α *
          conj (b₂.repr (fderiv ℂ (e₂ ∘ e₁.symm) z₁ (b₁ j)) β) *
          b₂.repr (fderiv ℂ (e₂ ∘ e₁.symm) z₁ (b₁ k)) γ *
          conj (b₂.repr (fderiv ℂ (e₂ ∘ e₁.symm) z₁ (b₁ l)) δ) *
          curvatureCoeff F e₂ he₂ b₂ (e₂ (e₁.symm z₁))
            (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁) α β γ δ := by
  have : FiniteDimensional ℂ E := b₁.finiteDimensional_of_finite
  let φ := e₂ ∘ e₁.symm; let L := fderiv ℂ φ; let Linv := fderiv ℂ (e₁ ∘ e₂.symm)
  let A : Fin n₂ → Fin n₁ → ℂ := fun α a ↦ b₂.repr (L z₁ (b₁ a)) α
  let B : Fin n₁ → Fin n₂ → ℂ := fun a α ↦ b₁.repr (Linv (φ z₁) (b₂ α)) a
  have hz₂T : φ z₁ ∈ e₂.target := e₂.map_source hz₂
  have hLw₁ := chartTrans_fderiv_ne_zero e₁ he₁ e₂ he₂ hz₁ hw₁ hz₂
  have hAB : ∀ α γ, ∑ b : Fin n₁, A α b * B b γ = if α = γ then 1 else 0 :=
    chartTrans_sum_mul_inv e₁ he₁ b₁ e₂ he₂ b₂ hz₁ hz₂
  have hφ_cd := chartTrans_contDiffAt e₁ he₁ e₂ he₂ hz₁ hz₂
  have hL_cd : ContDiffAt ℂ ∞ L z₁ := hφ_cd.fderiv_right (by simp)
  have hL2_cd : ContDiffAt ℂ ∞ (fderiv ℂ L) z₁ := hL_cd.fderiv_right (by simp)
  have hLinv_cd : ContDiffAt ℂ ∞ Linv (φ z₁) :=
    (chartTrans_contDiffAt e₂ he₂ e₁ he₁ hz₂T
      (by rw [show e₂.symm (φ z₁) = e₁.symm z₁ from e₂.left_inv hz₂]; exact e₁.map_target hz₁)
    ).fderiv_right (by simp)
  have hAd (α : Fin n₂) (a : Fin n₁) : DifferentiableAt ℂ (fun z' ↦ b₂.repr (L z' (b₁ a)) α) z₁ :=
    (b₂.coord α).toContinuousLinearMap.differentiableAt.comp z₁
      ((ContinuousLinearMap.apply ℂ E (b₁ a)).differentiableAt.comp z₁
        (hL_cd.differentiableAt (by simp)))
  have hBd (a : Fin n₁) (α : Fin n₂) :
      DifferentiableAt ℂ (fun z' ↦ b₁.repr (Linv (φ z') (b₂ α)) a) z₁ :=
    (b₁.coord a).toContinuousLinearMap.differentiableAt.comp z₁
      ((ContinuousLinearMap.apply ℂ E (b₂ α)).differentiableAt.comp z₁
        ((hLinv_cd.differentiableAt (by simp)).comp z₁ (hφ_cd.differentiableAt (by simp))))
  have hL2d (α : Fin n₂) (a : Fin n₁) (v : E) :
      DifferentiableAt ℂ (fun z' ↦ b₂.repr (fderiv ℂ L z' (b₁ a) v) α) z₁ :=
    (b₂.coord α).toContinuousLinearMap.differentiableAt.comp z₁
      ((ContinuousLinearMap.apply ℂ E v).differentiableAt.comp z₁
        ((ContinuousLinearMap.apply ℂ (E →L[ℂ] E) (b₁ a)).differentiableAt.comp z₁
          (hL2_cd.differentiableAt (by simp))))
  have hU : ((e₁.target ∩ e₁.symm ⁻¹' e₂.source) ×ˢ {w : E | w ≠ 0}) ∈ 𝓝 (z₁, w₁) :=
    ((e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target e₂.open_source).prod
      isOpen_ne).mem_nhds ⟨⟨hz₁, hz₂⟩, hw₁⟩
  have hδN (r : Fin n₁) :
      horizontalZBar F e₁ he₁ b₁ l (fun z' w' ↦ nonlinearConn F e₁ he₁ b₁ z' w' r k) z₁ w₁ =
        ∑ ρ : Fin n₂, ∑ γ : Fin n₂, ∑ δ : Fin n₂, B r ρ * A γ k * conj (A δ l) *
          horizontalZBar F e₂ he₂ b₂ δ (fun z' w' ↦ nonlinearConn F e₂ he₂ b₂ z' w' ρ γ)
            (φ z₁) (L z₁ w₁) := by
    have hev : Function.uncurry (fun z' w' ↦ nonlinearConn F e₁ he₁ b₁ z' w' r k) =ᶠ[𝓝 (z₁, w₁)]
        fun q : E × E ↦ ∑ p : Fin n₂ × Fin n₂,
          (b₁.repr (Linv (φ q.1) (b₂ p.1)) r * b₂.repr (L q.1 (b₁ k)) p.2) *
            nonlinearConn F e₂ he₂ b₂ (φ q.1) (L q.1 q.2) p.1 p.2 +
          ∑ β : Fin n₂, b₁.repr (Linv (φ q.1) (b₂ β)) r *
            b₂.repr (fderiv ℂ L q.1 (b₁ k) q.2) β := by
      filter_upwards [hU] with ⟨z', w'⟩ hq
      simpa only [Function.uncurry_apply_pair, Fintype.sum_prod_type, φ, L, Linv,
        Function.comp_apply] using
        nonlinearConn_change hF e₁ he₁ b₁ e₂ he₂ b₂ hq.1.1 hq.2 hq.1.2 r k
    have hres := horizontalZBar_holo_sum_add Finset.univ hF e₁ he₁ b₁ e₂ he₂ b₂ hz₁ hw₁ hz₂ l
      (fun z' w' ↦ nonlinearConn F e₁ he₁ b₁ z' w' r k)
      (fun p : Fin n₂ × Fin n₂ ↦ fun z' ↦
        b₁.repr (Linv (φ z') (b₂ p.1)) r * b₂.repr (L z' (b₁ k)) p.2)
      (fun p : Fin n₂ × Fin n₂ ↦ fun z' w' ↦ nonlinearConn F e₂ he₂ b₂ z' w' p.1 p.2)
      (fun z' w' ↦ ∑ β : Fin n₂, b₁.repr (Linv (φ z') (b₂ β)) r *
        b₂.repr (fderiv ℂ L z' (b₁ k) w') β) hev
      (fun p _ ↦ (hBd r p.1).mul (hAd p.2 k))
      (fun p _ ↦ (contDiffAt_nonlinearConn_entry hF e₂ he₂ b₂ hz₂T hLw₁ p.1 p.2).differentiableAt
        (by simp))
      (DifferentiableAt.fun_sum fun β _ ↦ (hBd r β).mul (hL2d β k w₁))
      (DifferentiableAt.fun_sum fun β _ ↦
        (((b₂.coord β).comp (fderiv ℂ L z₁ (b₁ k)).toLinearMap).toContinuousLinearMap
          |>.differentiableAt).const_mul _)
    rw [hres, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun δ _ ↦ by dsimp only [A, B, L, Linv, φ, Function.comp_apply]; ring
  have hδΓ (m : Fin n₁) :
      horizontalZBar F e₁ he₁ b₁ l (fun z' w' ↦ chernConnCoeff F e₁ he₁ b₁ z' w' m i k) z₁ w₁ =
        ∑ μ : Fin n₂, ∑ α : Fin n₂, ∑ γ : Fin n₂, ∑ δ : Fin n₂,
          B m μ * A α i * A γ k * conj (A δ l) *
          horizontalZBar F e₂ he₂ b₂ δ (fun z' w' ↦ chernConnCoeff F e₂ he₂ b₂ z' w' μ α γ)
            (φ z₁) (L z₁ w₁) := by
    have hev : Function.uncurry (fun z' w' ↦ chernConnCoeff F e₁ he₁ b₁ z' w' m i k) =ᶠ[𝓝 (z₁, w₁)]
        fun q : E × E ↦ ∑ p : Fin n₂ × Fin n₂ × Fin n₂,
          (b₁.repr (Linv (φ q.1) (b₂ p.1)) m * b₂.repr (L q.1 (b₁ i)) p.2.1 *
            b₂.repr (L q.1 (b₁ k)) p.2.2) *
            chernConnCoeff F e₂ he₂ b₂ (φ q.1) (L q.1 q.2) p.1 p.2.1 p.2.2 +
          ∑ β : Fin n₂, b₁.repr (Linv (φ q.1) (b₂ β)) m *
            b₂.repr (fderiv ℂ L q.1 (b₁ k) (b₁ i)) β := by
      filter_upwards [hU] with ⟨z', w'⟩ hq
      simpa only [Function.uncurry_apply_pair, Fintype.sum_prod_type, φ, L, Linv,
        Function.comp_apply] using
        chernConnCoeff_change hF e₁ he₁ b₁ e₂ he₂ b₂ hq.1.1 hq.2 hq.1.2 m i k
    have hres := horizontalZBar_holo_sum_add Finset.univ hF e₁ he₁ b₁ e₂ he₂ b₂ hz₁ hw₁ hz₂ l
      (fun z' w' ↦ chernConnCoeff F e₁ he₁ b₁ z' w' m i k)
      (fun p : Fin n₂ × Fin n₂ × Fin n₂ ↦ fun z' ↦
        b₁.repr (Linv (φ z') (b₂ p.1)) m * b₂.repr (L z' (b₁ i)) p.2.1 *
          b₂.repr (L z' (b₁ k)) p.2.2)
      (fun p : Fin n₂ × Fin n₂ × Fin n₂ ↦ fun z' w' ↦
        chernConnCoeff F e₂ he₂ b₂ z' w' p.1 p.2.1 p.2.2)
      (fun z' _ ↦ ∑ β : Fin n₂, b₁.repr (Linv (φ z') (b₂ β)) m *
        b₂.repr (fderiv ℂ L z' (b₁ k) (b₁ i)) β) hev
      (fun p _ ↦ ((hBd m p.1).mul (hAd p.2.1 i)).mul (hAd p.2.2 k))
      (fun p _ ↦ (contDiffAt_chernConnCoeff hF e₂ he₂ b₂ hz₂T hLw₁ p.1 p.2.1 p.2.2).differentiableAt
        (by simp))
      (DifferentiableAt.fun_sum fun β _ ↦ (hBd m β).mul (hL2d β k (b₁ i)))
      (differentiableAt_const _)
    rw [hres, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_; rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun δ _ ↦ by dsimp only [A, B, L, Linv, φ, Function.comp_apply]; ring
  have hCδN (m : Fin n₁) :
      ∑ r : Fin n₁, cartanCoeff F e₁ he₁ b₁ z₁ w₁ m i r *
          horizontalZBar F e₁ he₁ b₁ l (fun z' w' ↦ nonlinearConn F e₁ he₁ b₁ z' w' r k) z₁ w₁ =
        ∑ μ : Fin n₂, ∑ α : Fin n₂, ∑ γ : Fin n₂, ∑ δ : Fin n₂,
          B m μ * A α i * A γ k * conj (A δ l) *
          ∑ ρ : Fin n₂, cartanCoeff F e₂ he₂ b₂ (φ z₁) (L z₁ w₁) μ α ρ *
            horizontalZBar F e₂ he₂ b₂ δ (fun z' w' ↦ nonlinearConn F e₂ he₂ b₂ z' w' ρ γ)
              (φ z₁) (L z₁ w₁) := by
    have hsplit (r : Fin n₁) :
        cartanCoeff F e₁ he₁ b₁ z₁ w₁ m i r *
            horizontalZBar F e₁ he₁ b₁ l (fun z' w' ↦ nonlinearConn F e₁ he₁ b₁ z' w' r k) z₁ w₁ =
          ∑ μ : Fin n₂, ∑ α : Fin n₂, ∑ γ : Fin n₂, ∑ δ : Fin n₂,
            B m μ * A α i * A γ k * conj (A δ l) *
              ((∑ ρ' : Fin n₂, A ρ' r * cartanCoeff F e₂ he₂ b₂ (φ z₁) (L z₁ w₁) μ α ρ') *
                (∑ ρ : Fin n₂, B r ρ * horizontalZBar F e₂ he₂ b₂ δ
                  (fun z' w' ↦ nonlinearConn F e₂ he₂ b₂ z' w' ρ γ) (φ z₁) (L z₁ w₁))) := by
      rw [cartanCoeff_change hF e₁ he₁ b₁ e₂ he₂ b₂ hz₁ hw₁ hz₂ m i r, hδN r]
      have hL1 : (∑ μ : Fin n₂, ∑ α : Fin n₂, ∑ ρ' : Fin n₂, B m μ * A α i * A ρ' r *
            cartanCoeff F e₂ he₂ b₂ (φ z₁) (L z₁ w₁) μ α ρ') =
          ∑ μ : Fin n₂, ∑ α : Fin n₂, B m μ * A α i *
            ∑ ρ' : Fin n₂, A ρ' r * cartanCoeff F e₂ he₂ b₂ (φ z₁) (L z₁ w₁) μ α ρ' := by
        refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ρ' _ ↦ by ring
      have hR1 : (∑ ρ : Fin n₂, ∑ γ : Fin n₂, ∑ δ : Fin n₂, B r ρ * A γ k * conj (A δ l) *
            horizontalZBar F e₂ he₂ b₂ δ (fun z' w' ↦ nonlinearConn F e₂ he₂ b₂ z' w' ρ γ)
              (φ z₁) (L z₁ w₁)) =
          ∑ γ : Fin n₂, ∑ δ : Fin n₂, A γ k * conj (A δ l) *
            ∑ ρ : Fin n₂, B r ρ * horizontalZBar F e₂ he₂ b₂ δ
              (fun z' w' ↦ nonlinearConn F e₂ he₂ b₂ z' w' ρ γ) (φ z₁) (L z₁ w₁) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun δ _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ρ _ ↦ by ring
      change (∑ μ : Fin n₂, ∑ α : Fin n₂, ∑ ρ' : Fin n₂, B m μ * A α i * A ρ' r *
          cartanCoeff F e₂ he₂ b₂ (φ z₁) (L z₁ w₁) μ α ρ') * _ = _
      rw [hL1, hR1, Finset.sum_mul]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun δ _ ↦ by ring
    simp_rw [hsplit]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [← Finset.mul_sum, sum_ortho_prod A B hAB]
  let R2 : Fin n₂ → Fin n₂ → Fin n₂ → Fin n₂ → ℂ := fun μ α γ δ ↦
    - horizontalZBar F e₂ he₂ b₂ δ (fun z' w' ↦ chernConnCoeff F e₂ he₂ b₂ z' w' μ α γ)
        (φ z₁) (L z₁ w₁) -
      ∑ ρ : Fin n₂, cartanCoeff F e₂ he₂ b₂ (φ z₁) (L z₁ w₁) μ α ρ *
        horizontalZBar F e₂ he₂ b₂ δ (fun z' w' ↦ nonlinearConn F e₂ he₂ b₂ z' w' ρ γ)
          (φ z₁) (L z₁ w₁)
  have hcurv (m : Fin n₁) :
      metricTensor F e₁ he₁ b₁ z₁ w₁ m j *
          (- horizontalZBar F e₁ he₁ b₁ l (fun z' w' ↦ chernConnCoeff F e₁ he₁ b₁ z' w' m i k)
              z₁ w₁ -
            ∑ r : Fin n₁, cartanCoeff F e₁ he₁ b₁ z₁ w₁ m i r *
              horizontalZBar F e₁ he₁ b₁ l (fun z' w' ↦ nonlinearConn F e₁ he₁ b₁ z' w' r k)
                z₁ w₁) =
        ∑ α : Fin n₂, ∑ β : Fin n₂, ∑ γ : Fin n₂, ∑ δ : Fin n₂,
          A α i * conj (A β j) * A γ k * conj (A δ l) *
            ((∑ μ' : Fin n₂, A μ' m * metricTensor F e₂ he₂ b₂ (φ z₁) (L z₁ w₁) μ' β) *
              (∑ μ : Fin n₂, B m μ * R2 μ α γ δ)) := by
    rw [metricTensor_change hF e₁ he₁ b₁ e₂ he₂ b₂ hz₁ hw₁ hz₂ m j, hδΓ m, hCδN m]
    have hL1 : (∑ μ' : Fin n₂, ∑ β : Fin n₂, A μ' m * conj (A β j) *
          metricTensor F e₂ he₂ b₂ (φ z₁) (L z₁ w₁) μ' β) =
        ∑ β : Fin n₂, conj (A β j) *
          ∑ μ' : Fin n₂, A μ' m * metricTensor F e₂ he₂ b₂ (φ z₁) (L z₁ w₁) μ' β := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun μ' _ ↦ by ring
    have hR1 :
        (- ∑ μ : Fin n₂, ∑ α : Fin n₂, ∑ γ : Fin n₂, ∑ δ : Fin n₂,
            B m μ * A α i * A γ k * conj (A δ l) *
              horizontalZBar F e₂ he₂ b₂ δ (fun z' w' ↦ chernConnCoeff F e₂ he₂ b₂ z' w' μ α γ)
                (φ z₁) (L z₁ w₁) -
          ∑ μ : Fin n₂, ∑ α : Fin n₂, ∑ γ : Fin n₂, ∑ δ : Fin n₂,
            B m μ * A α i * A γ k * conj (A δ l) *
              ∑ ρ : Fin n₂, cartanCoeff F e₂ he₂ b₂ (φ z₁) (L z₁ w₁) μ α ρ *
                horizontalZBar F e₂ he₂ b₂ δ (fun z' w' ↦ nonlinearConn F e₂ he₂ b₂ z' w' ρ γ)
                  (φ z₁) (L z₁ w₁)) =
          ∑ α : Fin n₂, ∑ γ : Fin n₂, ∑ δ : Fin n₂, A α i * A γ k * conj (A δ l) *
            ∑ μ : Fin n₂, B m μ * R2 μ α γ δ := by
      simp_rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun δ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun μ _ ↦ by dsimp only [R2]; ring
    change (∑ μ' : Fin n₂, ∑ β : Fin n₂, A μ' m * conj (A β j) *
        metricTensor F e₂ he₂ b₂ (φ z₁) (L z₁ w₁) μ' β) * _ = _
    rw [hL1, hR1, Finset.sum_mul]
    have h1 (β : Fin n₂) :
        (conj (A β j) * ∑ μ' : Fin n₂, A μ' m * metricTensor F e₂ he₂ b₂ (φ z₁) (L z₁ w₁) μ' β) *
            (∑ α : Fin n₂, ∑ γ : Fin n₂, ∑ δ : Fin n₂, A α i * A γ k * conj (A δ l) *
              ∑ μ : Fin n₂, B m μ * R2 μ α γ δ) =
          ∑ α : Fin n₂, ∑ γ : Fin n₂, ∑ δ : Fin n₂, A α i * conj (A β j) * A γ k * conj (A δ l) *
            ((∑ μ' : Fin n₂, A μ' m * metricTensor F e₂ he₂ b₂ (φ z₁) (L z₁ w₁) μ' β) *
              (∑ μ : Fin n₂, B m μ * R2 μ α γ δ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun δ _ ↦ by ring
    simp_rw [h1]; rw [Finset.sum_comm]
  rw [curvatureCoeff_def]; simp_rw [hcurv]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun δ _ ↦ ?_
  rw [← Finset.mul_sum, sum_ortho_prod A B hAB]; rfl

/-- Chart and basis invariance of the coordinate holomorphic sectional curvature `K_F(z, w)`. -/
theorem holomorphicSectionalCurvatureCoord_change {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (e₁ : OpenPartialHomeomorph M E) (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₁ : ℕ} (b₁ : Module.Basis (Fin n₁) ℂ E)
    (e₂ : OpenPartialHomeomorph M E) (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₂ : ℕ} (b₂ : Module.Basis (Fin n₂) ℂ E)
    {z₁ w₁ : E} (hz₁ : z₁ ∈ e₁.target) (hw₁ : w₁ ≠ 0) (hz₂ : e₁.symm z₁ ∈ e₂.source) :
    holomorphicSectionalCurvatureCoord F e₁ he₁ b₁ z₁ w₁ =
      holomorphicSectionalCurvatureCoord F e₂ he₂ b₂ (e₂ (e₁.symm z₁))
        (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁) := by
  let L := fderiv ℂ (e₂ ∘ e₁.symm) z₁
  have hw₂ (α : Fin n₂) : ∑ i : Fin n₁, b₂.repr (L (b₁ i)) α * b₁.repr w₁ i =
      b₂.repr (L w₁) α := sum_repr_fderiv_apply b₁ b₂ L w₁ α
  have hw₂c (β : Fin n₂) : ∑ j : Fin n₁, conj (b₂.repr (L (b₁ j)) β) * conj (b₁.repr w₁ j) =
      conj (b₂.repr (L w₁) β) := by simpa only [map_sum, map_mul] using congrArg conj (hw₂ β)
  rw [holomorphicSectionalCurvatureCoord_def, holomorphicSectionalCurvatureCoord_def,
    coordSqNorm_change F e₁ he₁ e₂ he₂ hz₁ w₁ hz₂]
  congr 2
  have hsum4 (a b c d : Fin n₁ → ℂ) (C : ℂ) :
      (∑ i, ∑ j, ∑ k, ∑ l, a i * b j * c k * d l * C) =
        (∑ i, a i) * (∑ j, b j) * (∑ k, c k) * (∑ l, d l) * C := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
  trans ∑ α : Fin n₂, ∑ β : Fin n₂, ∑ γ : Fin n₂, ∑ δ : Fin n₂,
      (∑ i : Fin n₁, b₂.repr (L (b₁ i)) α * b₁.repr w₁ i) *
        (∑ j : Fin n₁, conj (b₂.repr (L (b₁ j)) β) * conj (b₁.repr w₁ j)) *
        (∑ k : Fin n₁, b₂.repr (L (b₁ k)) γ * b₁.repr w₁ k) *
        (∑ l : Fin n₁, conj (b₂.repr (L (b₁ l)) δ) * conj (b₁.repr w₁ l)) *
        curvatureCoeff F e₂ he₂ b₂ (e₂ (e₁.symm z₁)) (L w₁) α β γ δ
  · simp_rw [← hsum4, curvatureCoeff_change hF e₁ he₁ b₁ e₂ he₂ b₂ hz₁ hw₁ hz₂, Finset.mul_sum]
    let Q : Fin n₁ × Fin n₁ × Fin n₁ × Fin n₁ → Fin n₂ × Fin n₂ × Fin n₂ × Fin n₂ → ℂ :=
      fun p q ↦ (b₂.repr (L (b₁ p.1)) q.1 * b₁.repr w₁ p.1) *
        (conj (b₂.repr (L (b₁ p.2.1)) q.2.1) * conj (b₁.repr w₁ p.2.1)) *
        (b₂.repr (L (b₁ p.2.2.1)) q.2.2.1 * b₁.repr w₁ p.2.2.1) *
        (conj (b₂.repr (L (b₁ p.2.2.2)) q.2.2.2) * conj (b₁.repr w₁ p.2.2.2)) *
        curvatureCoeff F e₂ he₂ b₂ (e₂ (e₁.symm z₁)) (L w₁) q.1 q.2.1 q.2.2.1 q.2.2.2
    trans ∑ p : Fin n₁ × Fin n₁ × Fin n₁ × Fin n₁, ∑ q : Fin n₂ × Fin n₂ × Fin n₂ × Fin n₂, Q p q
    · simp only [Fintype.sum_prod_type, Q]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by dsimp only [L]; ring
    · rw [Finset.sum_comm]; simp only [Fintype.sum_prod_type, Q]
  · simp_rw [hw₂, hw₂c]; rfl

end CurvatureChange

/-! ### 6. Pointwise Chart and Basis Reduction Criteria for Special Finsler Classes -/

section PointwiseCriteria

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- **Pointwise single-chart/basis criterion for complex Berwald metrics.**
If at every point `x : M` there exist a holomorphic chart `(eₓ, heₓ)` around `x` and a basis `bₓ`
in which `Γ^i_{j;k}(eₓ x, w)` is independent of `w ≠ 0`, then `F` is globally complex Berwald across
all holomorphic charts and bases. -/
theorem isComplexBerwald_of_at_each_point {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (hpt : ∀ x : M, ∃ (eₓ : OpenPartialHomeomorph M E)
      (heₓ : eₓ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) (_ : x ∈ eₓ.source)
      (nₓ : ℕ) (bₓ : Module.Basis (Fin nₓ) ℂ E),
      ∀ {w₁ w₂ : E}, w₁ ≠ 0 → w₂ ≠ 0 → ∀ i j k : Fin nₓ,
        chernConnCoeff F eₓ heₓ bₓ (eₓ x) w₁ i j k =
          chernConnCoeff F eₓ heₓ bₓ (eₓ x) w₂ i j k) :
    IsComplexBerwald F := by
  rw [isComplexBerwald_iff]
  intro e he n b z w₁ w₂ hz hw₁ hw₂ d j c
  obtain ⟨eₓ, heₓ, hx, nₓ, bₓ, h₀⟩ := hpt (e.symm z)
  have hLw₁ := chartTrans_fderiv_ne_zero e he eₓ heₓ hz hw₁ hx
  have hLw₂ := chartTrans_fderiv_ne_zero e he eₓ heₓ hz hw₂ hx
  rw [chernConnCoeff_change hF e he b eₓ heₓ bₓ hz hw₁ hx d j c,
    chernConnCoeff_change hF e he b eₓ heₓ bₓ hz hw₂ hx d j c]
  congr 1
  refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦
    Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [h₀ hLw₁ hLw₂ β α γ]

/-- **Pointwise single-chart/basis criterion for strongly Kähler metrics.**
If at every point `x : M` there exist a holomorphic chart `(eₓ, heₓ)` around `x` and a basis `bₓ`
in which `Γ^i_{j;k}(eₓ x, w) - Γ^i_{k;j}(eₓ x, w) = 0` for all `w ≠ 0`, then `F` is globally
strongly Kähler across all holomorphic charts and bases. -/
theorem isStronglyKahler_of_at_each_point {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (hpt : ∀ x : M, ∃ (eₓ : OpenPartialHomeomorph M E)
      (heₓ : eₓ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) (_ : x ∈ eₓ.source)
      (nₓ : ℕ) (bₓ : Module.Basis (Fin nₓ) ℂ E),
      ∀ {w : E}, w ≠ 0 → ∀ i j k : Fin nₓ,
        chernConnCoeff F eₓ heₓ bₓ (eₓ x) w i j k -
          chernConnCoeff F eₓ heₓ bₓ (eₓ x) w i k j = 0) :
    IsStronglyKahler F := by
  rw [isStronglyKahler_iff]
  intro e he n b z w hz hw d j c
  obtain ⟨eₓ, heₓ, hx, nₓ, bₓ, h₀⟩ := hpt (e.symm z)
  have hLw := chartTrans_fderiv_ne_zero e he eₓ heₓ hz hw hx
  rw [chernConnCoeff_sub_change hF e he b eₓ heₓ bₓ hz hw hx d j c]
  refine Finset.sum_eq_zero fun β _ ↦ Finset.sum_eq_zero fun α _ ↦
    Finset.sum_eq_zero fun γ _ ↦ ?_
  rw [h₀ hLw β α γ, mul_zero]

private theorem sum_repr_mul_chernConnCoeff_sub_change {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (e₁ : OpenPartialHomeomorph M E) (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₁ : ℕ} (b₁ : Module.Basis (Fin n₁) ℂ E)
    (e₂ : OpenPartialHomeomorph M E) (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n₂ : ℕ} (b₂ : Module.Basis (Fin n₂) ℂ E)
    {z₁ w₁ : E} (hz₁ : z₁ ∈ e₁.target) (hw₁ : w₁ ≠ 0) (hz₂ : e₁.symm z₁ ∈ e₂.source)
    (i j : Fin n₁) :
    ∑ k : Fin n₁, b₁.repr w₁ k *
        (chernConnCoeff F e₁ he₁ b₁ z₁ w₁ i j k - chernConnCoeff F e₁ he₁ b₁ z₁ w₁ i k j) =
      ∑ β : Fin n₂, ∑ α : Fin n₂,
        b₁.repr (fderiv ℂ (e₁ ∘ e₂.symm) (e₂ (e₁.symm z₁)) (b₂ β)) i *
          b₂.repr (fderiv ℂ (e₂ ∘ e₁.symm) z₁ (b₁ j)) α *
          ∑ γ : Fin n₂, b₂.repr (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁) γ *
            (chernConnCoeff F e₂ he₂ b₂ (e₂ (e₁.symm z₁))
                (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁) β α γ -
              chernConnCoeff F e₂ he₂ b₂ (e₂ (e₁.symm z₁))
                (fderiv ℂ (e₂ ∘ e₁.symm) z₁ w₁) β γ α) := by
  let L₁ := fderiv ℂ (e₂ ∘ e₁.symm) z₁
  have hw₂ (γ : Fin n₂) : ∑ k : Fin n₁, b₂.repr (L₁ (b₁ k)) γ * b₁.repr w₁ k =
      b₂.repr (L₁ w₁) γ := sum_repr_fderiv_apply b₁ b₂ L₁ w₁ γ
  simp_rw [chernConnCoeff_sub_change hF e₁ he₁ b₁ e₂ he₂ b₂ hz₁ hw₁ hz₂ i j _, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [← hw₂ γ, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp [L₁]; ring

/-- **Pointwise single-chart/basis criterion for Kähler Finsler metrics.**
If at every point `x : M` there exist a holomorphic chart `(eₓ, heₓ)` around `x` and a basis `bₓ`
in which `∑ k, w^k (Γ^i_{j;k}(eₓ x, w) - Γ^i_{k;j}(eₓ x, w)) = 0` for all `w ≠ 0`, then `F` is
globally Kähler across all holomorphic charts and bases. -/
theorem isKahler_of_at_each_point {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (hpt : ∀ x : M, ∃ (eₓ : OpenPartialHomeomorph M E)
      (heₓ : eₓ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) (_ : x ∈ eₓ.source)
      (nₓ : ℕ) (bₓ : Module.Basis (Fin nₓ) ℂ E),
      ∀ {w : E}, w ≠ 0 → ∀ i j : Fin nₓ,
        ∑ k : Fin nₓ, bₓ.repr w k *
          (chernConnCoeff F eₓ heₓ bₓ (eₓ x) w i j k -
            chernConnCoeff F eₓ heₓ bₓ (eₓ x) w i k j) = 0) :
    IsKahler F := by
  rw [isKahler_iff]
  intro e he n b z w hz hw i j
  obtain ⟨eₓ, heₓ, hx, nₓ, bₓ, h₀⟩ := hpt (e.symm z)
  have hLw := chartTrans_fderiv_ne_zero e he eₓ heₓ hz hw hx
  rw [sum_repr_mul_chernConnCoeff_sub_change hF e he b eₓ heₓ bₓ hz hw hx i j]
  refine Finset.sum_eq_zero fun β _ ↦ Finset.sum_eq_zero fun α _ ↦ ?_
  rw [h₀ hLw β α, mul_zero]

/-- **Pointwise single-chart/basis criterion for weakly Kähler Finsler metrics.**
If at every point `x : M` there exist a holomorphic chart `(eₓ, heₓ)` around `x` and a basis `bₓ`
in which `∑ i k, w^k (Γ^i_{j;k}(eₓ x, w) - Γ^i_{k;j}(eₓ x, w)) (∂G / ∂w^i)(eₓ x, w) = 0` for all
`w ≠ 0`, then `F` is globally weakly Kähler across all holomorphic charts and bases. -/
theorem isWeaklyKahler_of_at_each_point {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (hpt : ∀ x : M, ∃ (eₓ : OpenPartialHomeomorph M E)
      (heₓ : eₓ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) (_ : x ∈ eₓ.source)
      (nₓ : ℕ) (bₓ : Module.Basis (Fin nₓ) ℂ E),
      ∀ {w : E}, w ≠ 0 → ∀ j : Fin nₓ,
        ∑ i : Fin nₓ, ∑ k : Fin nₓ, bₓ.repr w k *
          (chernConnCoeff F eₓ heₓ bₓ (eₓ x) w i j k -
            chernConnCoeff F eₓ heₓ bₓ (eₓ x) w i k j) *
          partialW bₓ i (coordSqNorm F eₓ heₓ) (eₓ x) w = 0) :
    IsWeaklyKahler F := by
  rw [isWeaklyKahler_iff]
  intro e he n b z w hz hw j
  obtain ⟨eₓ, heₓ, hx, nₓ, bₓ, h₀⟩ := hpt (e.symm z)
  have hLw := chartTrans_fderiv_ne_zero e he eₓ heₓ hz hw hx
  have hAB := chartTrans_sum_mul_inv e he b eₓ heₓ bₓ hz hx
  let A : Fin nₓ → Fin n → ℂ := fun α a ↦ bₓ.repr (fderiv ℂ (eₓ ∘ e.symm) z (b a)) α
  let B : Fin n → Fin nₓ → ℂ := fun a α ↦ b.repr (fderiv ℂ (e ∘ eₓ.symm) (eₓ (e.symm z)) (bₓ α)) a
  let S : Fin nₓ → Fin nₓ → ℂ := fun β α ↦
    ∑ γ : Fin nₓ, bₓ.repr (fderiv ℂ (eₓ ∘ e.symm) z w) γ *
      (chernConnCoeff F eₓ heₓ bₓ (eₓ (e.symm z)) (fderiv ℂ (eₓ ∘ e.symm) z w) β α γ -
        chernConnCoeff F eₓ heₓ bₓ (eₓ (e.symm z)) (fderiv ℂ (eₓ ∘ e.symm) z w) β γ α)
  let Gw₂ : Fin nₓ → ℂ := fun δ ↦
    partialW bₓ δ (coordSqNorm F eₓ heₓ) (eₓ (e.symm z)) (fderiv ℂ (eₓ ∘ e.symm) z w)
  have hstep (i : Fin n) :
      (∑ k : Fin n, b.repr w k *
        (chernConnCoeff F e he b z w i j k - chernConnCoeff F e he b z w i k j) *
        partialW b i (coordSqNorm F e he) z w) =
      ∑ α : Fin nₓ, A α j *
        ((∑ δ : Fin nₓ, A δ i * Gw₂ δ) * ∑ β : Fin nₓ, B i β * S β α) := by
    rw [← Finset.sum_mul,
      sum_repr_mul_chernConnCoeff_sub_change hF e he b eₓ heₓ bₓ hz hw hx i j,
      partialW_coordSqNorm_change hF e he b eₓ heₓ bₓ hz hw hx i]
    have hin : (∑ β : Fin nₓ, ∑ α : Fin nₓ, B i β * A α j * S β α) =
        ∑ α : Fin nₓ, A α j * ∑ β : Fin nₓ, B i β * S β α := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ by ring
    rw [hin, Finset.sum_mul]; exact Finset.sum_congr rfl fun α _ ↦ by ring
  simp_rw [hstep]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  rw [← Finset.mul_sum, sum_ortho_prod A B hAB Gw₂ (fun β ↦ S β α)]
  have h₀' : ∑ β : Fin nₓ, Gw₂ β * S β α = 0 := by
    simpa only [S, Gw₂, Finset.sum_mul, mul_comm (Gw₂ _)] using h₀ hLw α
  rw [h₀', mul_zero]

end PointwiseCriteria

end ComplexFinsler
