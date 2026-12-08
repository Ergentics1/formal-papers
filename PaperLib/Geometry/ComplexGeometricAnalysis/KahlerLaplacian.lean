/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerRicciFormula
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian

/-!
# Kähler Laplacian, `i∂∂̄` Maximum Principle, and Kähler–Einstein Uniqueness

Under standard Lean axioms, coordinate formulas for the Laplace–Beltrami operator of a Kähler
metric, the pointwise
wedge identity `(i∂∂̄ f) ∧ σ^{n-1} = ((2n)⁻¹ Δ_{g_σ} f) • σ^n`, the maximum principle for
`realIDelDelBar` and the Monge–Ampère volume ratio, and global uniqueness of Kähler–Einstein
metrics with Einstein constant `-1` on compact complex manifolds.

## Main declarations

- `TauCeti.SmoothTwoForm.IsKahler.kahlerLaplacian`:
  the Laplace–Beltrami operator of `hσ.toContMDiffRiemannianMetric` on `M`.
- `TauCeti.SmoothTwoForm.IsKahler.kahlerLaplacian_inChart`:
  `Δ_{g_σ} f = 4 ∑_{α, β} ((H_σ⁻¹)_{β α} ∂_α ∂_{\bar β} f_c).re` in any holomorphic chart.
- `TauCeti.SmoothTwoForm.IsKahler.kahlerLaplacian_eq_two_mul_trace`:
  `Δ_{g_σ} f = 2 ((H_σ⁻¹ * H_{i∂∂̄ f}).trace).re` for smooth `f`.
- `TauCeti.SmoothTwoForm.IsKahler.pairedWedge_realIDelDelBar_wedgePow`:
  `(i∂∂̄ f) ∧ σ^k = ((2(k+1))⁻¹ Δ_{g_σ} f) • σ^{k+1}`.
- `TauCeti.SmoothTwoForm.IsKahler.mongeAmpereRatio_le_one_of_isLocalMax`,
  `TauCeti.SmoothTwoForm.IsKahler.mongeAmpereRatio_ge_one_of_isLocalMin`:
  maximum/minimum principle bounds for `mongeAmpereRatio hσ (σ + i∂∂̄ u)`.
- `TauCeti.SmoothTwoForm.IsKahler.kahlerEinstein_neg_one_unique`:
  global uniqueness of Kähler–Einstein metrics with `Ric = -g` on compact `M`.
-/

public section
noncomputable section

open Bundle FiberBundle VectorField CovariantDerivative Manifold Module TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace Topology TauCeti.ComplexManifold Matrix
  ComplexOrder

namespace TauCeti
namespace SmoothTwoForm.IsKahler

/-! ### Part 1: Sesquilinear Levi form and Kähler Laplacian -/

section LeviForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The sesquilinear Levi form associated to a real bilinear form `B : E →L[ℝ] E →L[ℝ] ℝ`:
`leviForm B u v = (1/2)(B(u, v) + B(iu, iv)) + (i/2)(B(u, iv) - B(iu, v))`. -/
def leviForm (B : E →L[ℝ] E →L[ℝ] ℝ) (u v : E) : ℂ :=
  ((2⁻¹ * (B u v + B (Complex.I • u) (Complex.I • v)) : ℝ) : ℂ) +
    Complex.I * ((2⁻¹ * (B u (Complex.I • v) - B (Complex.I • u) v) : ℝ) : ℂ)

private lemma leviForm_add_left (B : E →L[ℝ] E →L[ℝ] ℝ) (u₁ u₂ v : E) :
    leviForm B (u₁ + u₂) v = leviForm B u₁ v + leviForm B u₂ v := by
  simp only [leviForm, smul_add, map_add, add_apply]; push_cast; ring

private lemma leviForm_add_right (B : E →L[ℝ] E →L[ℝ] ℝ) (u v₁ v₂ : E) :
    leviForm B u (v₁ + v₂) = leviForm B u v₁ + leviForm B u v₂ := by
  simp only [leviForm, smul_add, map_add]; push_cast; ring

private lemma leviForm_smul_left (B : E →L[ℝ] E →L[ℝ] ℝ) (c : ℂ) (u v : E) :
    leviForm B (c • u) v = c * leviForm B u v := by
  have hI (w : E) : leviForm B (Complex.I • w) v = Complex.I * leviForm B w v := by
    have hII : Complex.I • (Complex.I • w) = -w := by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    simp only [leviForm, hII, map_neg, neg_apply]
    push_cast; ring_nf; simp only [Complex.I_sq]; ring
  have hreal (r : ℝ) (w : E) : leviForm B (r • w) v = (r : ℂ) * leviForm B w v := by
    have hcomm : Complex.I • (r • w) = r • (Complex.I • w) := smul_comm _ _ _
    simp only [leviForm, hcomm, map_smul, smul_apply, smul_eq_mul]
    push_cast; ring
  have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
  have hsm : c • u = c.re • u + c.im • (Complex.I • u) := by
    conv_lhs => rw [hc]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  rw [hsm, leviForm_add_left, hreal, hreal, hI]
  conv_rhs => rw [hc]
  ring

private lemma leviForm_smul_right (B : E →L[ℝ] E →L[ℝ] ℝ) (c : ℂ) (u v : E) :
    leviForm B u (c • v) = star c * leviForm B u v := by
  have hI (w : E) : leviForm B u (Complex.I • w) = -Complex.I * leviForm B u w := by
    have hII : Complex.I • (Complex.I • w) = -w := by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    simp only [leviForm, hII, map_neg]
    push_cast; ring_nf; simp only [Complex.I_sq]; ring
  have hreal (r : ℝ) (w : E) : leviForm B u (r • w) = (r : ℂ) * leviForm B u w := by
    have hcomm : Complex.I • (r • w) = r • (Complex.I • w) := smul_comm _ _ _
    simp only [leviForm, hcomm, map_smul, smul_eq_mul]
    push_cast; ring
  have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
  have hsm : c • v = c.re • v + c.im • (Complex.I • v) := by
    conv_lhs => rw [hc]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  rw [hsm, leviForm_add_right, hreal, hreal, hI]
  conv_rhs => rw [hc]
  simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]; ring

theorem leviForm_eq_sum {ι : Type*} [Fintype ι] (b : Basis ι ℂ E)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (u v : E) :
    leviForm B u v = ∑ α : ι, ∑ β : ι, b.repr u α * star (b.repr v β) * leviForm B (b α) (b β) := by
  let Ll (w' : E) : E →ₗ[ℂ] ℂ :=
    { toFun := fun w ↦ leviForm B w w'
      map_add' := fun w₁ w₂ ↦ leviForm_add_left B w₁ w₂ w'
      map_smul' := fun c w ↦ leviForm_smul_left B c w w' }
  let Lr (w' : E) : E →ₛₗ[starRingEnd ℂ] ℂ :=
    { toFun := fun w ↦ leviForm B w' w
      map_add' := fun w₁ w₂ ↦ leviForm_add_right B w' w₁ w₂
      map_smul' := fun c w ↦ leviForm_smul_right B c w' w }
  have hl : leviForm B u v = ∑ α : ι, b.repr u α * leviForm B (b α) v := by
    change Ll v u = _
    conv_lhs => rw [← b.sum_repr u]
    rw [map_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [map_smul, smul_eq_mul]; rfl
  rw [hl]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hr : leviForm B (b α) v = ∑ β : ι, star (b.repr v β) * leviForm B (b α) (b β) := by
    change Lr (b α) v = _
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun β _ ↦ by rw [map_smulₛₗ, smul_eq_mul]; rfl
  rw [hr, Finset.mul_sum]
  exact Finset.sum_congr rfl fun β _ ↦ by ring

end LeviForm

section LeviAndLaplacian

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]

/-- The Laplace–Beltrami operator `Δ_{g_σ} f` of a Kähler form `σ` on `M`. -/
def kahlerLaplacian {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) (f : M → ℝ) (x : M) : ℝ :=
  let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let g := hσ.toContMDiffRiemannianMetric
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  laplaceBeltrami 𝓘(ℝ, E) f x

omit [T2Space M] in
/-- Definitional bridge equating `hσ.kahlerLaplacian` with `laplaceBeltrami` for the installed
Kähler metric `hσ.toContMDiffRiemannianMetric`. -/
theorem kahlerLaplacian_eq_laplaceBeltrami {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (f : M → ℝ) (x : M) :
    let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let g := hσ.toContMDiffRiemannianMetric
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := ⟨g.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      Bundle.instIsContMDiffRiemannianBundle g
    hσ.kahlerLaplacian f x = laplaceBeltrami 𝓘(ℝ, E) f x := by
  rfl

omit [T2Space M] in
/-- **Kähler Hessian cancellation**: for any `C²` function `f` and any vector `u : E`,
`Hess f(u, u) + Hess f(I • u, I • u) = D²f_c(u, u) + D²f_c(I • u, I • u)`. -/
private lemma hessian_add_I_smul_eq_fderiv_add
    [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (hg : ∀ x (u v : TangentSpace 𝓘(ℝ, E) x),
      inner ℝ u v = σ.eval₂ x u (SmoothAlmostComplexStructure.ofComplexManifold E M x v))
    (x₀ : M) {y : M} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source)
    {f : M → ℝ} (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f y) (u : E) :
    let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
    let fc := f ∘ (extChartAt 𝓘(ℝ, E) x₀).symm
    let z := extChartAt 𝓘(ℝ, E) x₀ y
    hessian 𝓘(ℝ, E) f y (e.symm y u) (e.symm y u) +
      hessian 𝓘(ℝ, E) f y (e.symm y (Complex.I • u)) (e.symm y (Complex.I • u)) =
      fderiv ℝ (fderiv ℝ fc) z u u +
        fderiv ℝ (fderiv ℝ fc) z (Complex.I • u) (Complex.I • u) := by
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
  let bℝ := Module.finBasis ℝ E
  let cov := leviCivitaConnection 𝓘(ℝ, E) M
  let hcov := cov.isCovariantDerivativeOn (s := e.baseSet)
  let Γ := christoffelMap bℝ hcov
  let fc := f ∘ (extChartAt 𝓘(ℝ, E) x₀).symm
  let z := extChartAt 𝓘(ℝ, E) x₀ y
  have hbase : y ∈ e.baseSet := by
    simpa [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hy
  have hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target := (extChartAt 𝓘(ℝ, E) x₀).map_source hy
  have hz_nhds : (extChartAt 𝓘(ℝ, E) x₀).target ∈ 𝓝 z :=
    (isOpen_extChartAt_target x₀).mem_nhds hz
  have hfc : ContDiffAt ℝ 2 fc z := by
    have hsymm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2 (extChartAt 𝓘(ℝ, E) x₀).symm z :=
      (contMDiffOn_extChartAt_symm (n := (2 : ℕ∞)) x₀).contMDiffAt hz_nhds
    have hfy : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f ((extChartAt 𝓘(ℝ, E) x₀).symm z) := by
      rwa [(extChartAt 𝓘(ℝ, E) x₀).left_inv hy]
    exact contMDiffAt_iff_contDiffAt.mp (hfy.comp z hsymm)
  have hhess (w : E) :
      hessian 𝓘(ℝ, E) f y (e.symm y w) (e.symm y w) =
        fderiv ℝ (fderiv ℝ fc) z w w - fderiv ℝ fc z (Γ y w w) := by
    have hW : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
        (fun y' ↦ TotalSpace.mk' E (E := TangentSpace 𝓘(ℝ, E)) y' (e.symm y' w)) y :=
      ((contMDiffOn_symm_baseSet (I := 𝓘(ℝ, E)) (e := e) (n := ∞) w).contMDiffAt
        (e.open_baseSet.mem_nhds hbase)).mdifferentiableAt (by simp)
    rw [hessian_apply_eq_mvfderiv_sub y hf (fun y' ↦ e.symm y' w) (fun y' ↦ e.symm y' w) hW,
      covariantDerivative_symm_apply_symm bℝ hcov hbase]
    have hf_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f y := hf.mdifferentiableAt (by simp)
    have h1 : mvfderiv 𝓘(ℝ, E) f y (e.symm y (Γ y w w)) = fderiv ℝ fc z (Γ y w w) :=
      mvfderiv_symm_eq_fderiv_comp_symm x₀ hy hf_mdiff (Γ y w w)
    have hloc : (fun y' ↦ mvfderiv 𝓘(ℝ, E) f y' (e.symm y' w)) =ᶠ[𝓝 y]
        fun y' ↦ fderiv ℝ fc (extChartAt 𝓘(ℝ, E) x₀ y') w := by
      have hcont_c : ContinuousAt (extChartAt 𝓘(ℝ, E) x₀) y :=
        (continuousOn_extChartAt x₀).continuousAt ((isOpen_extChartAt_source x₀).mem_nhds hy)
      filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hy,
        hcont_c.eventually (hfc.eventually (by simp : (2 : ℕ∞) ≠ ∞))] with y' hy' hfc'
      have hmdiff_y' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f y' := by
        have hcomp := (hfc'.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt.comp y'
          (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E)) (by simpa using hy')).hasMFDerivAt
        have heq_f : f =ᶠ[𝓝 y'] fc ∘ extChartAt 𝓘(ℝ, E) x₀ := by
          filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hy'] with y'' hy''
          simp only [fc, Function.comp_apply, (extChartAt 𝓘(ℝ, E) x₀).left_inv hy'']
        exact (hcomp.congr_of_eventuallyEq heq_f).mdifferentiableAt
      exact mvfderiv_symm_eq_fderiv_comp_symm x₀ hy' hmdiff_y' w
    have hdf_c1 : DifferentiableAt ℝ (fun w' ↦ fderiv ℝ fc w' w) z :=
      (ContinuousLinearMap.apply ℝ ℝ w).differentiableAt.comp z
        ((hfc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))
    have hmdiff_df : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ)
        (fun y' ↦ mvfderiv 𝓘(ℝ, E) f y' (e.symm y' w)) y :=
      ((hdf_c1.hasFDerivAt.hasMFDerivAt.comp y
        (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E)) (by simpa using hy)).hasMFDerivAt
        ).congr_of_eventuallyEq hloc).mdifferentiableAt
    have h2 : mvfderiv 𝓘(ℝ, E) (fun y' ↦ mvfderiv 𝓘(ℝ, E) f y' (e.symm y' w)) y (e.symm y w) =
        fderiv ℝ (fderiv ℝ fc) z w w := by
      rw [mvfderiv_symm_eq_fderiv_comp_symm x₀ hy hmdiff_df w]
      have hloc2 : ((fun y' ↦ mvfderiv 𝓘(ℝ, E) f y' (e.symm y' w)) ∘
          (extChartAt 𝓘(ℝ, E) x₀).symm) =ᶠ[𝓝 z] fun w' ↦ fderiv ℝ fc w' w := by
        have hcont : ContinuousAt (extChartAt 𝓘(ℝ, E) x₀).symm z :=
          (continuousOn_extChartAt_symm x₀).continuousAt hz_nhds
        filter_upwards [hz_nhds,
          hcont.eventually ((extChartAt 𝓘(ℝ, E) x₀).left_inv hy ▸ hloc)] with w' hw' hEq
        simp only [Function.comp_apply, (extChartAt 𝓘(ℝ, E) x₀).right_inv hw'] at hEq ⊢
        exact hEq
      rw [hloc2.fderiv_eq]
      have h := ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp z
        ((hfc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt).fderiv
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply] using congrArg (fun L : E →L[ℝ] ℝ ↦ L w) h
    rw [h1, h2]
  dsimp only
  rw [hhess u, hhess (Complex.I • u)]
  have hΓ_neg : Γ y (Complex.I • u) (Complex.I • u) = -(Γ y u u) := by
    rw [(christoffelMap_smul_I hσ hg bℝ x₀ hy u (Complex.I • u)).1,
      (christoffelMap_smul_I hσ hg bℝ x₀ hy u u).2, smul_smul, Complex.I_mul_I, neg_one_smul]
  rw [hΓ_neg, map_neg]
  ring

omit [T2Space M] in
/-- **Kähler Laplacian in holomorphic coordinates**: for any `C²` function `f` at `y`,
`Δ_{g_σ} f y = 4 ∑ α, ∑ β, ((H_σ(z)⁻¹)_{β α} * ∂_α ∂_{\bar β} f_c(z)).re`. -/
theorem kahlerLaplacian_inChart {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ E)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) (x₀ : M) {y : M}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source) {f : M → ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f y) :
    let z := extChartAt 𝓘(ℝ, E) x₀ y
    let fc := f ∘ (extChartAt 𝓘(ℝ, E) x₀).symm
    hσ.kahlerLaplacian f y =
      4 * ∑ α : ι, ∑ β : ι,
        ((chartHerm b σ x₀ z)⁻¹ β α *
          wirtingerDel b α (wirtingerDelBar b β (fun w ↦ (fc w : ℂ))) z).re := by
  let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let g := hσ.toContMDiffRiemannianMetric
  let _ : RiemannianBundle (fun y' : M ↦ TangentSpace 𝓘(ℝ, E) y') := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y' : M ↦ TangentSpace 𝓘(ℝ, E) y') :=
    Bundle.instIsContMDiffRiemannianBundle g
  have hg (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
      inner ℝ u v = σ.eval₂ x u (SmoothAlmostComplexStructure.ofComplexManifold E M x v) :=
    hσ.toContMDiffRiemannianMetric_inner x u v
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
  let z := extChartAt 𝓘(ℝ, E) x₀ y
  let fc := f ∘ (extChartAt 𝓘(ℝ, E) x₀).symm
  have hbase : y ∈ e.baseSet := by
    simpa [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hy
  have hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target := (extChartAt 𝓘(ℝ, E) x₀).map_source hy
  have hz_nhds : (extChartAt 𝓘(ℝ, E) x₀).target ∈ 𝓝 z :=
    (isOpen_extChartAt_target x₀).mem_nhds hz
  have hfc : ContDiffAt ℝ 2 fc z := by
    have hsymm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2 (extChartAt 𝓘(ℝ, E) x₀).symm z :=
      (contMDiffOn_extChartAt_symm (n := (2 : ℕ∞)) x₀).contMDiffAt hz_nhds
    have hfy : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f ((extChartAt 𝓘(ℝ, E) x₀).symm z) := by
      rwa [(extChartAt 𝓘(ℝ, E) x₀).left_inv hy]
    exact contMDiffAt_iff_contDiffAt.mp (hfy.comp z hsymm)
  obtain ⟨P, _, hP_unit, hP1, _⟩ := exists_simultaneous_diag
    (chartHerm_posDef b hσ x₀ hz) (chartHerm_posDef b hσ x₀ hz).isHermitian
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP_unit
  let A : E ≃ₗ[ℂ] E := LinearEquiv.ofLinearMap (Matrix.toLin b b P) (Matrix.toLin b b P⁻¹)
    (by rw [← Matrix.toLin_mul, Matrix.mul_nonsing_inv P hP_det, Matrix.toLin_one])
    (by rw [← Matrix.toLin_mul, Matrix.nonsing_inv_mul P hP_det, Matrix.toLin_one])
  let b' : Basis ι ℂ E := b.map A
  have hA_mat : LinearMap.toMatrix b b A.toLinearMap = P := by
    change LinearMap.toMatrix b b (Matrix.toLin b b P) = P
    exact LinearMap.toMatrix_toLin b b P
  have hb'_herm : chartHerm b' σ x₀ z = 1 := by
    have h := hermMatrixOfForm_compCLM b (inChartAt_invariant hσ.invariant x₀ hz)
      A.toLinearMap.toContinuousLinearMap
    have hcomp : hermMatrixOfForm b' (RoughForm.inChartAt (I := 𝓘(ℝ, E)) σ.1 x₀ z) =
        hermMatrixOfForm b ((RoughForm.inChartAt (I := 𝓘(ℝ, E)) σ.1 x₀ z).compContinuousLinearMap
          (A.toLinearMap.toContinuousLinearMap.restrictScalars ℝ)) := by
      have hv (u w : E) : (⇑A.toLinearMap ∘ ![u, w]) = ![A u, A w] := by ext k; fin_cases k <;> rfl
      ext i j
      simp only [hermMatrixOfForm_apply, b', Basis.map_apply,
        ContinuousAlternatingMap.compContinuousLinearMap_apply,
        ContinuousLinearMap.coe_restrictScalars', LinearMap.coe_toContinuousLinearMap',
        hv, map_smul]
    rw [chartHerm_def, hcomp, h]
    change (LinearMap.toMatrix b b A.toLinearMap)ᵀ *
        chartHerm b σ x₀ z * (LinearMap.toMatrix b b A.toLinearMap).map star = 1
    rw [hA_mat]
    exact hP1
  let b'ℝ := realBasisOfComplex b'
  have hon : Orthonormal ℝ (e.basisAt b'ℝ hbase) := by
    rw [orthonormal_iff_ite]
    intro ⟨α, i⟩ ⟨β, j⟩
    have hinner (u v : E) :
        inner ℝ (e.symm y u) (e.symm y v) =
          (ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ, E) M).chartMetric x₀ z u v := by
      rw [ContMDiffNondegenerateMetric.chartMetric_extChartAt_apply _ hy,
        ContMDiffNondegenerateMetric.ofRiemannianBundle_apply]
    rw [TauCeti.Manifold.basisAt_apply, TauCeti.Manifold.basisAt_apply,
      e.symmL_apply hbase, e.symmL_apply hbase, hinner]
    have hG_inv (u v : E) :
        (ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ, E) M).chartMetric x₀ z
            (Complex.I • u) (Complex.I • v) =
          (ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ, E) M).chartMetric x₀ z u v := by
      rw [chartMetric_eq_inChartAt_I hg x₀ hy, chartMetric_eq_inChartAt_I hg x₀ hy]
      exact inChartAt_invariant hσ.invariant x₀ hz u (Complex.I • v)
    have hcm := chartHerm_eq_chartMetric hg b' x₀ hz α β
    rw [hb'_herm] at hcm
    have hre := congrArg Complex.re hcm
    have him := congrArg Complex.im hcm
    simp only [Complex.add_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im,
      neg_zero, add_zero, Complex.add_im, Complex.I_mul_im, zero_add] at hre him
    match i, j with
    | 0, 0 =>
      simp only [b'ℝ, realBasisOfComplex_apply_zero]
      rw [← hre]; by_cases hαβ : α = β <;> simp [hαβ, Matrix.one_apply]
    | 0, 1 =>
      simp only [b'ℝ, realBasisOfComplex_apply_zero, realBasisOfComplex_apply_one]
      rw [← him]; by_cases hαβ : α = β <;> simp [hαβ, Matrix.one_apply]
    | 1, 0 =>
      simp only [b'ℝ, realBasisOfComplex_apply_zero, realBasisOfComplex_apply_one]
      have hswap : (ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ, E) M).chartMetric x₀ z
            (Complex.I • b' α) (b' β) =
          -((ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ, E) M).chartMetric x₀ z
            (b' α) (Complex.I • b' β)) := by
        have h := hG_inv (b' α) (Complex.I • b' β)
        rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg] at h
        linarith
      rw [hswap, ← him]; by_cases hαβ : α = β <;> simp [hαβ, Matrix.one_apply]
    | 1, 1 =>
      simp only [b'ℝ, realBasisOfComplex_apply_one]
      rw [hG_inv, ← hre]; by_cases hαβ : α = β <;> simp [hαβ, Matrix.one_apply]
  let ob : OrthonormalBasis (ι × Fin 2) ℝ (TangentSpace 𝓘(ℝ, E) y) :=
    OrthonormalBasis.mk hon (by rw [(e.basisAt b'ℝ hbase).span_eq])
  change laplaceBeltrami 𝓘(ℝ, E) f y = _
  rw [laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, E) f y ob, Fintype.sum_prod_type]
  have hsum_b' : ∑ α : ι, ∑ j : Fin 2, hessian 𝓘(ℝ, E) f y (ob (α, j)) (ob (α, j)) =
      4 * ∑ k : ι, (wirtingerDel b' k (wirtingerDelBar b' k (fun w ↦ (fc w : ℂ))) z).re := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fin.sum_univ_two]
    simp only [ob, OrthonormalBasis.coe_mk, TauCeti.Manifold.basisAt_apply, e.symmL_apply hbase,
      b'ℝ, realBasisOfComplex_apply_zero, realBasisOfComplex_apply_one]
    rw [hessian_add_I_smul_eq_fderiv_add hσ hg x₀ hy hf (b' k)]
    have hw := two_mul_wirtingerDel_wirtingerDelBar_ofReal b' k k hfc
    have hre := congrArg Complex.re hw
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
      Complex.ofReal_re, Complex.add_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, add_zero] at hre
    change fderiv ℝ (fderiv ℝ fc) z (b' k) (b' k) +
        fderiv ℝ (fderiv ℝ fc) z (Complex.I • b' k) (Complex.I • b' k) =
      4 * (wirtingerDel b' k (wirtingerDelBar b' k (fun w ↦ (fc w : ℂ))) z).re
    linarith
  rw [hsum_b']
  have hH_inv : (chartHerm b σ x₀ z)⁻¹ = P.map star * Pᵀ := by
    have hPt_unit : IsUnit Pᵀ.det := by rw [Matrix.det_transpose]; exact hP_det
    have h1 : chartHerm b σ x₀ z * (P.map star * Pᵀ) = 1 := by
      have hL : Pᵀ * (chartHerm b σ x₀ z * (P.map star * Pᵀ)) = Pᵀ := by
        calc Pᵀ * (chartHerm b σ x₀ z * (P.map star * Pᵀ))
            = (Pᵀ * chartHerm b σ x₀ z * P.map star) * Pᵀ := by simp [Matrix.mul_assoc]
          _ = Pᵀ := by rw [hP1, Matrix.one_mul]
      calc chartHerm b σ x₀ z * (P.map star * Pᵀ)
          = (Pᵀ)⁻¹ * (Pᵀ * (chartHerm b σ x₀ z * (P.map star * Pᵀ))) := by
            rw [← Matrix.mul_assoc (Pᵀ)⁻¹ Pᵀ, Matrix.nonsing_inv_mul _ hPt_unit, Matrix.one_mul]
        _ = (Pᵀ)⁻¹ * Pᵀ := by rw [hL]
        _ = 1 := Matrix.nonsing_inv_mul _ hPt_unit
    have hH_unit : IsUnit (chartHerm b σ x₀ z).det := by
      have hd := congrArg Matrix.det h1
      rw [Matrix.det_mul, Matrix.det_one] at hd
      exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hd)
    calc (chartHerm b σ x₀ z)⁻¹
        = (chartHerm b σ x₀ z)⁻¹ * (chartHerm b σ x₀ z * (P.map star * Pᵀ)) := by
            rw [h1, Matrix.mul_one]
      _ = ((chartHerm b σ x₀ z)⁻¹ * chartHerm b σ x₀ z) * (P.map star * Pᵀ) := by
            rw [Matrix.mul_assoc]
      _ = P.map star * Pᵀ := by rw [Matrix.nonsing_inv_mul _ hH_unit, Matrix.one_mul]
  have hb'_repr (k α : ι) : b.repr (b' k) α = P α k := by
    have h := congrArg (fun M : Matrix ι ι ℂ ↦ M α k) hA_mat
    simpa [LinearMap.toMatrix_apply, b'] using h
  have hsum_complex :
      ∑ k : ι, wirtingerDel b' k (wirtingerDelBar b' k (fun w ↦ (fc w : ℂ))) z =
        ∑ α : ι, ∑ β : ι, (chartHerm b σ x₀ z)⁻¹ β α *
          wirtingerDel b α (wirtingerDelBar b β (fun w ↦ (fc w : ℂ))) z := by
    have h2eq :
        2 * ∑ k : ι, wirtingerDel b' k (wirtingerDelBar b' k (fun w ↦ (fc w : ℂ))) z =
          2 * ∑ α : ι, ∑ β : ι, (chartHerm b σ x₀ z)⁻¹ β α *
            wirtingerDel b α (wirtingerDelBar b β (fun w ↦ (fc w : ℂ))) z := by
      rw [Finset.mul_sum, Finset.mul_sum]
      calc ∑ k : ι, 2 * wirtingerDel b' k (wirtingerDelBar b' k (fun w ↦ (fc w : ℂ))) z
          = ∑ k : ι, leviForm (fderiv ℝ (fderiv ℝ fc) z) (b' k) (b' k) :=
            Finset.sum_congr rfl fun k _ ↦ two_mul_wirtingerDel_wirtingerDelBar_ofReal b' k k hfc
        _ = ∑ k : ι, ∑ α : ι, ∑ β : ι,
              P α k * star (P β k) * leviForm (fderiv ℝ (fderiv ℝ fc) z) (b α) (b β) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [leviForm_eq_sum b]
            refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
            rw [hb'_repr, hb'_repr]
        _ = ∑ α : ι, ∑ β : ι, (∑ k : ι, star (P β k) * P α k) *
              leviForm (fderiv ℝ (fderiv ℝ fc) z) (b α) (b β) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ α : ι, 2 * ∑ β : ι, (chartHerm b σ x₀ z)⁻¹ β α *
              wirtingerDel b α (wirtingerDelBar b β (fun w ↦ (fc w : ℂ))) z := by
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            have hlev : leviForm (fderiv ℝ (fderiv ℝ fc) z) (b α) (b β) =
                2 * wirtingerDel b α (wirtingerDelBar b β (fun w ↦ (fc w : ℂ))) z :=
              (two_mul_wirtingerDel_wirtingerDelBar_ofReal b α β hfc).symm
            rw [hlev, hH_inv, Matrix.mul_apply]
            simp only [Matrix.map_apply, Matrix.transpose_apply]; ring
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2eq
  have hre := congrArg Complex.re hsum_complex
  simp only [Complex.re_sum] at hre
  rw [hre]

omit [T2Space M] in
/-- **Kähler Laplacian as Hermitian matrix trace**: for any smooth `f`,
`Δ_{g_σ} f x = 2 * ((H_σ⁻¹ * H_{i∂∂̄ f}).trace).re` in any chart at `x₀` with `x ∈ source`. -/
theorem kahlerLaplacian_eq_two_mul_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℂ E) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x₀ : M) {y : M}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source) :
    let z := extChartAt 𝓘(ℝ, E) x₀ y
    hσ.kahlerLaplacian f y =
      2 * (((chartHerm b σ x₀ z)⁻¹ * chartHerm b (realIDelDelBar E f) x₀ z).trace).re := by
  dsimp only
  let z := extChartAt 𝓘(ℝ, E) x₀ y
  have hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target := (extChartAt 𝓘(ℝ, E) x₀).map_source hy
  rw [kahlerLaplacian_inChart b hσ x₀ hy (f.contMDiff.contMDiffAt.of_le (by simp))]
  have htr : ((chartHerm b σ x₀ z)⁻¹ * chartHerm b (realIDelDelBar E f) x₀ z).trace =
      2 * ∑ α : ι, ∑ β : ι, (chartHerm b σ x₀ z)⁻¹ β α *
        wirtingerDel b α
          (wirtingerDelBar b β (fun w ↦ ((f ((extChartAt 𝓘(ℝ, E) x₀).symm w)) : ℂ))) z := by
    rw [Matrix.trace, Finset.mul_sum]
    simp only [Matrix.diag_apply, Matrix.mul_apply, chartHerm_realIDelDelBar b f x₀ hz]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ ↦ by ring
  change 4 * ∑ α : ι, ∑ β : ι,
      ((chartHerm b σ x₀ z)⁻¹ β α *
        wirtingerDel b α
          (wirtingerDelBar b β (fun w ↦ ((f ((extChartAt 𝓘(ℝ, E) x₀).symm w)) : ℂ))) z).re =
    2 * (((chartHerm b σ x₀ z)⁻¹ * chartHerm b (realIDelDelBar E f) x₀ z).trace).re
  rw [htr]
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, Complex.re_sum]
  ring

omit [T2Space M] in
/-- **Pointwise top-form identity for `σ^{n-1} ∧ i∂∂̄ f`**: for `n = finrank ℂ E` with `n = k + 1`,
`σ^k ∧ (i∂∂̄ f) = ((2 * (k + 1))⁻¹ * Δ_{g_σ} f) • σ^{k + 1}`. -/
theorem pairedWedge_realIDelDelBar_wedgePow {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {k : ℕ} (hn : finrank ℂ E = k + 1) (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    ((σ.wedgePow k).wedge (realIDelDelBar E f)).1 x =
      (((2 * (k + 1 : ℝ))⁻¹ * hσ.kahlerLaplacian f x)) • ((σ.wedgePow (k + 1)).1 x) := by
  let b := (Module.finBasis ℂ E).reindex (finCongr hn)
  have h1_tame (v : E) (hv : v ≠ 0) : 0 < (σ.1 x) ![v, Complex.I • v] := by
    let v' : TangentSpace 𝓘(ℝ, E) x := v
    have h := SmoothTwoForm.tames_iff.mp hσ.tames x v' hv
    have hL : σ.eval₂ x v' (SmoothAlmostComplexStructure.ofComplexManifold E M x v') =
        (σ.1 x) ![v, Complex.I • v] := by
      rw [SmoothBundleForm.eval₂_apply σ x]
      congr 1; ext i; fin_cases i
      · rfl
      · exact SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x v
    exact hL ▸ h
  let σx : E [⋀^Fin 2]→L[ℝ] ℝ := σ.1 x
  let ηx : E [⋀^Fin 2]→L[ℝ] ℝ := (realIDelDelBar E f).1 x
  have hpw := pairedWedge_wedgePow_eq_trace_smul b (eval_I_smul_eq_of_invariant hσ.invariant x)
    h1_tame (eval_I_smul_eq_of_invariant (invariant_realIDelDelBar f) x)
  have hw : (((σ.wedgePow k).wedge (realIDelDelBar E f)).1 x : E [⋀^Fin (2 * k + 2)]→L[ℝ] ℝ) =
      realWedge (E := E) (σx.wedgePow k) ηx := by
    refine ContinuousAlternatingMap.ext fun (v : Fin (2 * k + 2) → E) ↦ ?_
    let v' : Fin (2 * k + 2) → TangentSpace 𝓘(ℝ, E) x := v
    have hL : (((σ.wedgePow k).wedge (realIDelDelBar E f)).1 x) v' =
        (↑(2 * k).factorial * ↑(Nat.factorial 2) : ℝ)⁻¹ •
          ∑ p : Equiv.Perm (Fin (2 * k + 2)), Equiv.Perm.sign p •
            ((ContinuousLinearMap.mul ℝ ℝ) (((σ.wedgePow k).1 x) fun i ↦ v' (p (Fin.castAdd 2 i))))
              (((realIDelDelBar E f).1 x) fun j ↦ v' (p (Fin.natAdd (2 * k) j))) := by
      rw [SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply]
    have hpowk : ((σ.wedgePow k).1 x : E [⋀^Fin (2 * k)]→L[ℝ] ℝ) = σx.wedgePow k :=
      SmoothForm.wedgePow_apply σ k x
    change (((σ.wedgePow k).wedge (realIDelDelBar E f)).1 x) v' =
      (realWedge (E := E) (σx.wedgePow k) ηx) v
    rw [hL, realWedge_apply]
    congr 1; congr 1; ext p; congr 1; congr 1; congr 1
    exact congrArg
      (fun ωx : E [⋀^Fin (2 * k)]→L[ℝ] ℝ ↦ ωx (fun i ↦ v (p (Fin.castAdd 2 i)))) hpowk
  have hpos : (k + 1 : ℝ) ≠ 0 := by positivity
  have hdiv : realWedge (E := E) (σx.wedgePow k) ηx =
      (((k + 1 : ℝ))⁻¹ *
        (((hermMatrixOfForm b σx)⁻¹ * hermMatrixOfForm b ηx).trace).re) •
        σx.wedgePow (k + 1) := by
    have hmul := congrArg (fun ωx : E [⋀^Fin (2 * k + 2)]→L[ℝ] ℝ ↦ ((k + 1 : ℝ))⁻¹ • ωx) hpw
    simpa only [Nat.cast_add, Nat.cast_one, smul_smul, inv_mul_cancel₀ hpos, one_smul] using hmul
  change ((σ.wedgePow k).wedge (realIDelDelBar E f)).1 x =
    (((2 * (k + 1 : ℝ))⁻¹ * hσ.kahlerLaplacian f x)) • ((σ.wedgePow (k + 1)).1 x)
  rw [hw, hdiv]
  have hpow : ((σ.wedgePow (k + 1)).1 x : E [⋀^Fin (2 * (k + 1))]→L[ℝ] ℝ) = σx.wedgePow (k + 1) :=
    SmoothForm.wedgePow_apply σ (k + 1) x
  rw [hpow]
  have hlap := kahlerLaplacian_eq_two_mul_trace b hσ f x (mem_extChartAt_source x)
  dsimp only at hlap
  have hch (η : SmoothTwoForm 𝓘(ℝ, E) M) :
      chartHerm b η x (extChartAt 𝓘(ℝ, E) x x) = hermMatrixOfForm b (η.1 x) :=
    chartHerm_self b η x
  rw [hch σ, hch (realIDelDelBar E f)] at hlap
  congr 1
  rw [hlap]
  change (k + 1 : ℝ)⁻¹ * (((hermMatrixOfForm b σx)⁻¹ * hermMatrixOfForm b ηx).trace).re =
    (2 * (k + 1 : ℝ))⁻¹ * (2 * (((hermMatrixOfForm b σx)⁻¹ * hermMatrixOfForm b ηx).trace).re)
  field_simp [hpos]

end LeviAndLaplacian

/-! ### Part 2: `i∂∂̄` maximum principle and global Kähler–Einstein uniqueness -/

section MaximumPrincipleAndUniqueness

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]

/-- Second derivative test at a local maximum of a `C²` real function `g : ℝ → ℝ`. -/
private lemma deriv_deriv_nonpos_of_isLocalMax {g : ℝ → ℝ} (hmax : IsLocalMax g 0)
    (hg : ContDiffAt ℝ 2 g 0) :
    deriv (deriv g) 0 ≤ 0 := by
  by_contra hnot
  have hpos : 0 < deriv (deriv g) 0 := lt_of_not_ge hnot
  have hd0 : deriv g 0 = 0 := hmax.deriv_eq_zero
  have hg1 : ContDiffAt ℝ 1 (deriv g) 0 := by
    have hfun : deriv g = fun t ↦ fderiv ℝ g t 1 := funext fun t ↦ rfl
    rw [hfun]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0
      (hg.fderiv_right (m := 1) (by norm_num))
  have hdg : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 :=
    (hg1.differentiableAt (by simp)).hasDerivAt
  have hev_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < deriv g t := by
    filter_upwards [hdg.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hpos),
      self_mem_nhdsWithin] with t ht ht0
    simp only [Set.mem_Ioi, zero_add] at ht ht0
    have hmul : 0 < t * (t⁻¹ • (deriv g t - deriv g 0)) := mul_pos ht0 ht
    rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul, hd0, sub_zero] at hmul
    exact hmul
  have hg_diff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ g t :=
    (hg.eventually (by simp : (2 : ℕ∞) ≠ ∞)).mono fun t ht ↦ ht.differentiableAt (by simp)
  obtain ⟨δ₁, hδ₁, hpos_ball⟩ := Metric.mem_nhdsWithin_iff.mp hev_pos
  obtain ⟨δ₂, hδ₂, hmax_ball⟩ := Metric.eventually_nhds_iff.mp hmax
  obtain ⟨δ₃, hδ₃, hdiff_ball⟩ := Metric.eventually_nhds_iff.mp hg_diff
  set δ := min (min δ₁ δ₂) δ₃ / 2
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt1 : δ < δ₁ :=
    lt_of_lt_of_le (half_lt_self (by positivity)) ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_lt2 : δ < δ₂ :=
    lt_of_lt_of_le (half_lt_self (by positivity)) ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_lt3 : δ < δ₃ := lt_of_lt_of_le (half_lt_self (by positivity)) (min_le_right _ _)
  have hcont : ContinuousOn g (Set.Icc 0 δ) := fun t ht ↦
    (hdiff_ball (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact lt_of_le_of_lt ht.2 hδ_lt3)
      ).continuousAt.continuousWithinAt
  have hdiff_on : DifferentiableOn ℝ g (Set.Ioo 0 δ) := fun t ht ↦
    (hdiff_ball (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact lt_trans ht.2 hδ_lt3)
      ).differentiableWithinAt
  obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope g hδ_pos hcont hdiff_on
  have hcd_pos : 0 < deriv g c :=
    hpos_ball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc.1]; exact lt_trans hc.2 hδ_lt1,
      hc.1⟩
  have hle : g δ ≤ g 0 :=
    hmax_ball (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact hδ_lt2)
  have hslope_nonpos : (g δ - g 0) / (δ - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (by linarith)
  linarith

omit [FiniteDimensional ℂ E] in
/-- Directional second derivative at a local maximum of a `C²` function `fc : E → ℝ` is `≤ 0`. -/
private lemma sndFDeriv_nonpos_of_isLocalMax {fc : E → ℝ} {z : E}
    (hmax : IsLocalMax fc z) (hfc : ContDiffAt ℝ 2 fc z) (v : E) :
    fderiv ℝ (fderiv ℝ fc) z v v ≤ 0 := by
  let γ : ℝ → E := fun t ↦ z + t • v
  let g : ℝ → ℝ := fc ∘ γ
  have hγ_c2 : ContDiff ℝ 2 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hz0 : γ 0 = z := by simp [γ]
  have hg_c2 : ContDiffAt ℝ 2 g 0 := (hz0 ▸ hfc).comp 0 hγ_c2.contDiffAt
  have hmax_g : IsLocalMax g 0 :=
    (hγ_c2.continuous.continuousAt.eventually (hz0 ▸ hmax)).mono fun t ht ↦ by
      simpa [g, hz0] using ht
  have hγ_deriv (t : ℝ) : HasDerivAt γ v t := by
    simpa [γ] using ((hasDerivAt_id t).smul_const v).const_add z
  have hdg_eq : deriv g =ᶠ[𝓝 (0 : ℝ)] fun t ↦ fderiv ℝ fc (γ t) v := by
    have hdiff : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ fc w :=
      (hfc.eventually (by simp : (2 : ℕ∞) ≠ ∞)).mono fun w hw ↦ hw.differentiableAt (by simp)
    filter_upwards [hγ_c2.continuous.continuousAt.eventually (hz0 ▸ hdiff)] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)).deriv
  have hd2_eq : deriv (deriv g) 0 = fderiv ℝ (fderiv ℝ fc) z v v := by
    rw [hdg_eq.deriv_eq]
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ fc) z :=
      (hfc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    have h := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (γ 0)
      (hz0 ▸ hfd_diff).hasFDerivAt).comp_hasDerivAt 0 (hγ_deriv 0)
    have h' := h.deriv
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, hz0] using h'
  rw [← hd2_eq]
  exact deriv_deriv_nonpos_of_isLocalMax hmax_g hg_c2

omit [T2Space M] in
/-- Explicit second-order formula for `(realIDelDelBar E u).1 x ![v, I • v]` in the chart at `x`. -/
theorem realIDelDelBar_eval_I_eq_half_sndFDeriv (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (x : M) (v : E) :
    let fc := u ∘ (extChartAt 𝓘(ℝ, E) x).symm
    let z := extChartAt 𝓘(ℝ, E) x x
    ((realIDelDelBar E u).1 x) ![v, Complex.I • v] =
      2⁻¹ * (fderiv ℝ (fderiv ℝ fc) z v v +
        fderiv ℝ (fderiv ℝ fc) z (Complex.I • v) (Complex.I • v)) := by
  dsimp only
  let b := Module.finBasis ℂ E
  let z := extChartAt 𝓘(ℝ, E) x x
  have hz : z ∈ (extChartAt 𝓘(ℝ, E) x).target := mem_extChartAt_target x
  have hz_nhds : (extChartAt 𝓘(ℝ, E) x).target ∈ 𝓝 z := (isOpen_extChartAt_target x).mem_nhds hz
  let fc : E → ℝ := u ∘ (extChartAt 𝓘(ℝ, E) x).symm
  have hfc : ContDiffAt ℝ 2 fc z := by
    have hsymm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2 (extChartAt 𝓘(ℝ, E) x).symm z :=
      (contMDiffOn_extChartAt_symm (n := (2 : ℕ∞)) x).contMDiffAt hz_nhds
    have hux : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 u ((extChartAt 𝓘(ℝ, E) x).symm z) := by
      rw [(extChartAt 𝓘(ℝ, E) x).left_inv (mem_extChartAt_source x)]
      exact u.contMDiff.contMDiffAt.of_le (by simp)
    exact contMDiffAt_iff_contDiffAt.mp (hux.comp z hsymm)
  let η : E [⋀^Fin 2]→L[ℝ] ℝ := (realIDelDelBar E u).1 x
  have heval := hermForm_eval_eq_sum b
    (eval_I_smul_eq_of_invariant (invariant_realIDelDelBar u) x) v v
  have hre := congrArg Complex.re heval
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im,
    neg_zero, sub_zero] at hre
  change η ![v, Complex.I • v] =
    2⁻¹ * (fderiv ℝ (fderiv ℝ fc) z v v +
      fderiv ℝ (fderiv ℝ fc) z (Complex.I • v) (Complex.I • v))
  rw [show η ![v, Complex.I • v] = _ from hre]
  have hsum : ∑ α, ∑ β, b.repr v α * star (b.repr v β) *
        hermMatrixOfForm b η α β =
      leviForm (fderiv ℝ (fderiv ℝ fc) z) v v := by
    rw [leviForm_eq_sum b]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    have hch : hermMatrixOfForm b η α β =
        chartHerm b (realIDelDelBar E u) x z α β := by
      rw [chartHerm_self]
    rw [hch, chartHerm_realIDelDelBar b u x hz]
    exact congrArg (fun c : ℂ ↦ b.repr v α * star (b.repr v β) * c)
      (two_mul_wirtingerDel_wirtingerDelBar_ofReal b α β hfc)
  rw [hsum]
  simp [leviForm]

omit [T2Space M] in
/-- **Maximum principle for `i∂∂̄`**: at a local maximum `x` of a smooth function `u`,
`(realIDelDelBar E u).1 x ![v, I • v] ≤ 0` for every `v : E`. -/
theorem realIDelDelBar_eval_I_nonpos_of_isLocalMax (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    {x : M} (hmax : IsLocalMax u x) (v : E) :
    ((realIDelDelBar E u).1 x) ![v, Complex.I • v] ≤ 0 := by
  let z := extChartAt 𝓘(ℝ, E) x x
  have hz : z ∈ (extChartAt 𝓘(ℝ, E) x).target := mem_extChartAt_target x
  have hz_nhds : (extChartAt 𝓘(ℝ, E) x).target ∈ 𝓝 z := (isOpen_extChartAt_target x).mem_nhds hz
  let fc : E → ℝ := u ∘ (extChartAt 𝓘(ℝ, E) x).symm
  have hfc : ContDiffAt ℝ 2 fc z := by
    have hsymm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2 (extChartAt 𝓘(ℝ, E) x).symm z :=
      (contMDiffOn_extChartAt_symm (n := (2 : ℕ∞)) x).contMDiffAt hz_nhds
    have hux : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 u ((extChartAt 𝓘(ℝ, E) x).symm z) := by
      rw [(extChartAt 𝓘(ℝ, E) x).left_inv (mem_extChartAt_source x)]
      exact u.contMDiff.contMDiffAt.of_le (by simp)
    exact contMDiffAt_iff_contDiffAt.mp (hux.comp z hsymm)
  have hmax_fc : IsLocalMax fc z := by
    have hcont : ContinuousAt (extChartAt 𝓘(ℝ, E) x).symm z :=
      (continuousOn_extChartAt_symm x).continuousAt hz_nhds
    have hsymm_z : (extChartAt 𝓘(ℝ, E) x).symm z = x :=
      (extChartAt 𝓘(ℝ, E) x).left_inv (mem_extChartAt_source x)
    exact (hcont.eventually (hsymm_z ▸ hmax)).mono fun w hw ↦ by
      simpa [fc, hsymm_z] using hw
  rw [realIDelDelBar_eval_I_eq_half_sndFDeriv]
  have h1 := sndFDeriv_nonpos_of_isLocalMax hmax_fc hfc v
  have h2 := sndFDeriv_nonpos_of_isLocalMax hmax_fc hfc (Complex.I • v)
  linarith

omit [T2Space M] in
/-- **Minimum principle for `i∂∂̄`**: at a local minimum `x` of a smooth function `u`,
`0 ≤ (realIDelDelBar E u).1 x ![v, I • v]` for every `v : E`. -/
theorem realIDelDelBar_eval_I_nonneg_of_isLocalMin (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    {x : M} (hmin : IsLocalMin u x) (v : E) :
    0 ≤ ((realIDelDelBar E u).1 x) ![v, Complex.I • v] := by
  have hmax : IsLocalMax (-u) x := hmin.neg
  have h := realIDelDelBar_eval_I_nonpos_of_isLocalMax (-u) hmax v
  rw [map_neg (realIDelDelBar E) u, SmoothForm.neg_toRoughForm] at h
  change -((realIDelDelBar E u).1 x ![v, Complex.I • v]) ≤ 0 at h
  linarith

omit [T2Space M] in
/-- **Monge–Ampère maximum principle**: if `τ = σ + i∂∂̄ u` are Kähler and `u` attains a local
maximum at `x`, then `mongeAmpereRatio hσ hτ x ≤ 1`. -/
theorem mongeAmpereRatio_le_one_of_isLocalMax {σ τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahlerForm E) (hτ : τ.IsKahlerForm E) (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (hτ_eq : τ = σ + realIDelDelBar E u) {x : M} (hmax : IsLocalMax u x) :
    mongeAmpereRatio hσ hτ x ≤ 1 := by
  let b := Module.finBasis ℂ E
  have hz_x : extChartAt 𝓘(ℝ, E) x x ∈ (extChartAt 𝓘(ℝ, E) x).target := mem_extChartAt_target x
  obtain ⟨P, μ, hP_unit, hP1, hP2⟩ := exists_simultaneous_diag
    (chartHerm_posDef b hσ x hz_x) (chartHerm_posDef b hτ x hz_x).isHermitian
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP_unit
  let A : E ≃ₗ[ℂ] E := LinearEquiv.ofLinearMap (Matrix.toLin b b P) (Matrix.toLin b b P⁻¹)
    (by rw [← Matrix.toLin_mul, Matrix.mul_nonsing_inv P hP_det, Matrix.toLin_one])
    (by rw [← Matrix.toLin_mul, Matrix.nonsing_inv_mul P hP_det, Matrix.toLin_one])
  let b' : Basis (Fin (finrank ℂ E)) ℂ E := b.map A
  have hA_mat : LinearMap.toMatrix b b A.toLinearMap = P := by
    change LinearMap.toMatrix b b (Matrix.toLin b b P) = P
    exact LinearMap.toMatrix_toLin b b P
  have hb'_eq (η : SmoothTwoForm 𝓘(ℝ, E) M)
      (hinv : η.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M)) :
      chartHerm b' η x (extChartAt 𝓘(ℝ, E) x x) =
        Pᵀ * chartHerm b η x (extChartAt 𝓘(ℝ, E) x x) * P.map star := by
    let α : E [⋀^Fin 2]→L[ℝ] ℝ := η.1 x
    have hcomp : hermMatrixOfForm b' α =
        hermMatrixOfForm b (α.compContinuousLinearMap
          (A.toLinearMap.toContinuousLinearMap.restrictScalars ℝ)) := by
      have hv (u w : E) : (⇑A.toLinearMap ∘ ![u, w]) = ![A u, A w] := by ext k; fin_cases k <;> rfl
      ext i j
      simp only [hermMatrixOfForm_apply, b', Basis.map_apply,
        ContinuousAlternatingMap.compContinuousLinearMap_apply,
        ContinuousLinearMap.coe_restrictScalars', LinearMap.coe_toContinuousLinearMap',
        hv, map_smul]
    have h := hermMatrixOfForm_compCLM b (eval_I_smul_eq_of_invariant hinv x)
      A.toLinearMap.toContinuousLinearMap
    rw [chartHerm_self, chartHerm_self]
    change hermMatrixOfForm b' α = Pᵀ * hermMatrixOfForm b α * P.map star
    rw [hcomp, h]
    change (LinearMap.toMatrix b b A.toLinearMap)ᵀ *
        hermMatrixOfForm b α * (LinearMap.toMatrix b b A.toLinearMap).map star =
      Pᵀ * hermMatrixOfForm b α * P.map star
    rw [hA_mat]
  have hb'_σ : chartHerm b' σ x (extChartAt 𝓘(ℝ, E) x x) = 1 :=
    (hb'_eq σ hσ.invariant).trans hP1
  have hb'_τ : chartHerm b' τ x (extChartAt 𝓘(ℝ, E) x x) = Matrix.diagonal (fun i ↦ (μ i : ℂ)) :=
    (hb'_eq τ hτ.invariant).trans hP2
  have hratio := mongeAmpereRatio_inChart b' hσ hτ x (mem_extChartAt_target x)
  have h1inv : (1 : Matrix (Fin (finrank ℂ E)) (Fin (finrank ℂ E)) ℂ)⁻¹ = 1 := by
    rw [← Matrix.mul_one (1⁻¹), Matrix.nonsing_inv_mul _ (by simp)]
  rw [(extChartAt 𝓘(ℝ, E) x).left_inv (mem_extChartAt_source x), hb'_σ, hb'_τ,
    h1inv, Matrix.one_mul, Matrix.det_diagonal] at hratio
  have hprod : (∏ i, (μ i : ℂ)).re = ∏ i, μ i := by
    rw [← Complex.ofReal_prod, Complex.ofReal_re]
  rw [hratio, hprod]
  suffices h : 0 ≤ (∏ i, μ i) ∧ (∏ i, μ i) ≤ 1 from h.2
  refine Finset.prod_induction μ (fun r : ℝ ↦ 0 ≤ r ∧ r ≤ 1)
    (fun a b ha hb ↦ ⟨mul_nonneg ha.1 hb.1,
      (mul_le_mul_of_nonneg_right ha.2 hb.1).trans (by linarith)⟩)
    ⟨zero_le_one, le_rfl⟩ fun i _ ↦ ⟨?_, ?_⟩
  · have hμi : μ i = (τ.1 x) ![b' i, Complex.I • b' i] := by
      have hii := congrArg (fun M : Matrix _ _ ℂ ↦ (M i i).re) hb'_τ
      simp only [chartHerm_apply, RoughForm.inChartAt_extChartAt_self, Complex.sub_re,
        Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero, sub_zero,
        Matrix.diagonal_apply_eq] at hii
      exact hii.symm
    rw [hμi]
    have hne : b' i ≠ 0 := b'.ne_zero i
    let v' : TangentSpace 𝓘(ℝ, E) x := b' i
    have h := SmoothTwoForm.tames_iff.mp hτ.tames x v' hne
    have hL : τ.eval₂ x v' (SmoothAlmostComplexStructure.ofComplexManifold E M x v') =
        (τ.1 x) ![b' i, Complex.I • b' i] := by
      rw [SmoothBundleForm.eval₂_apply τ x]
      congr 1; ext j; fin_cases j
      · rfl
      · exact SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x (b' i)
    exact (hL ▸ h).le
  · have hμi : μ i = (τ.1 x) ![b' i, Complex.I • b' i] := by
      have hii := congrArg (fun M : Matrix _ _ ℂ ↦ (M i i).re) hb'_τ
      simp only [chartHerm_apply, RoughForm.inChartAt_extChartAt_self, Complex.sub_re,
        Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero, sub_zero,
        Matrix.diagonal_apply_eq] at hii
      exact hii.symm
    have h1i : (σ.1 x) ![b' i, Complex.I • b' i] = 1 := by
      have hii := congrArg (fun M : Matrix _ _ ℂ ↦ (M i i).re) hb'_σ
      simp only [chartHerm_apply, RoughForm.inChartAt_extChartAt_self, Complex.sub_re,
        Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero, sub_zero,
        Matrix.one_apply_eq, Complex.one_re] at hii
      exact hii
    rw [hμi, hτ_eq, SmoothForm.add_toRoughForm]
    change (σ.1 x) ![b' i, Complex.I • b' i] +
      ((realIDelDelBar E u).1 x) ![b' i, Complex.I • b' i] ≤ 1
    rw [h1i]
    linarith [realIDelDelBar_eval_I_nonpos_of_isLocalMax u hmax (b' i)]

omit [T2Space M] in
/-- **Monge–Ampère minimum principle**: if `τ = σ + i∂∂̄ u` are Kähler and `u` attains a local
minimum at `x`, then `1 ≤ mongeAmpereRatio hσ hτ x`. -/
theorem mongeAmpereRatio_ge_one_of_isLocalMin {σ τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahlerForm E) (hτ : τ.IsKahlerForm E) (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (hτ_eq : τ = σ + realIDelDelBar E u) {x : M} (hmin : IsLocalMin u x) :
    1 ≤ mongeAmpereRatio hσ hτ x := by
  have hσ_eq : σ = τ + realIDelDelBar E (-u) := by
    rw [hτ_eq, map_neg (realIDelDelBar E) u, add_neg_cancel_right]
  have hle := mongeAmpereRatio_le_one_of_isLocalMax hτ hσ (-u) hσ_eq hmin.neg
  have hmul : mongeAmpereRatio hσ hτ x * mongeAmpereRatio hτ hσ x = 1 := by
    let b := Module.finBasis ℂ E
    have h1 := mongeAmpereRatio_inChart b hσ hτ x (mem_extChartAt_target x)
    have h2 := mongeAmpereRatio_inChart b hτ hσ x (mem_extChartAt_target x)
    rw [(extChartAt 𝓘(ℝ, E) x).left_inv (mem_extChartAt_source x)] at h1 h2
    rw [h1, h2]
    have hσ_pos := Complex.pos_iff.mp (chartHerm_posDef b hσ x (mem_extChartAt_target x)).det_pos
    have hτ_pos := Complex.pos_iff.mp (chartHerm_posDef b hτ x (mem_extChartAt_target x)).det_pos
    have hσ_eq' : (chartHerm b σ x (extChartAt 𝓘(ℝ, E) x x)).det =
        ((chartHerm b σ x (extChartAt 𝓘(ℝ, E) x x)).det.re : ℂ) :=
      Complex.ext rfl (by rw [Complex.ofReal_im]; exact hσ_pos.2.symm)
    have hτ_eq' : (chartHerm b τ x (extChartAt 𝓘(ℝ, E) x x)).det =
        ((chartHerm b τ x (extChartAt 𝓘(ℝ, E) x x)).det.re : ℂ) :=
      Complex.ext rfl (by rw [Complex.ofReal_im]; exact hτ_pos.2.symm)
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv', hσ_eq', hτ_eq']
    have ha : ((chartHerm b σ x (extChartAt 𝓘(ℝ, E) x x)).det.re : ℂ)⁻¹ *
        ((chartHerm b τ x (extChartAt 𝓘(ℝ, E) x x)).det.re : ℂ) =
        (((chartHerm b σ x (extChartAt 𝓘(ℝ, E) x x)).det.re⁻¹ *
          (chartHerm b τ x (extChartAt 𝓘(ℝ, E) x x)).det.re : ℝ) : ℂ) := by push_cast; rfl
    have hb : ((chartHerm b τ x (extChartAt 𝓘(ℝ, E) x x)).det.re : ℂ)⁻¹ *
        ((chartHerm b σ x (extChartAt 𝓘(ℝ, E) x x)).det.re : ℂ) =
        (((chartHerm b τ x (extChartAt 𝓘(ℝ, E) x x)).det.re⁻¹ *
          (chartHerm b σ x (extChartAt 𝓘(ℝ, E) x x)).det.re : ℝ) : ℂ) := by push_cast; rfl
    rw [ha, hb, Complex.ofReal_re, Complex.ofReal_re]
    field_simp [hσ_pos.1.ne', hτ_pos.1.ne']
    exact div_self (mul_ne_zero hσ_pos.1.ne' hτ_pos.1.ne')
  have hpos := mongeAmpereRatio_pos hτ hσ x
  have hpos' := mongeAmpereRatio_pos hσ hτ x
  nlinarith

/-- **Global uniqueness of Kähler–Einstein metrics with `Ric = -g`** on a compact complex
manifold `M`: any two Kähler–Einstein forms with Einstein constant `-1` coincide. -/
theorem kahlerEinstein_neg_one_unique [CompactSpace M]
    {τ₁ τ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ₁ : τ₁.IsKahlerForm E) (hτ₂ : τ₂.IsKahlerForm E)
    (hKE₁ : PaperLib.Geometry.Complex.IsKahlerEinstein hτ₁ (-1))
    (hKE₂ : PaperLib.Geometry.Complex.IsKahlerEinstein hτ₂ (-1)) :
    τ₁ = τ₂ := by
  by_cases hne : Nonempty M
  · let u := logMongeAmpereRatio hτ₁ hτ₂
    have hdiff : τ₂ = τ₁ + realIDelDelBar E u := by
      have hric := ricciForm_sub_ricciForm hτ₁ hτ₂
      have h1 : hτ₁.ricciForm = -τ₁ := by simpa using hKE₁
      have h2 : hτ₂.ricciForm = -τ₂ := by simpa using hKE₂
      rw [h1, h2] at hric
      have hsub : τ₂ - τ₁ = realIDelDelBar E u := by
        have := congrArg Neg.neg hric
        simpa [neg_sub, sub_eq_add_neg, add_comm] using this
      rw [← hsub, add_sub_cancel]
    obtain ⟨x_max, -, hmax_on⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      u.contMDiff.continuous.continuousOn
    obtain ⟨x_min, -, hmin_on⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      u.contMDiff.continuous.continuousOn
    have hmax : IsLocalMax u x_max :=
      Filter.Eventually.of_forall fun y ↦ hmax_on (Set.mem_univ y)
    have hmin : IsLocalMin u x_min :=
      Filter.Eventually.of_forall fun y ↦ hmin_on (Set.mem_univ y)
    have hu_max : u x_max ≤ 0 := by
      rw [logMongeAmpereRatio_apply]
      exact Real.log_nonpos (mongeAmpereRatio_pos hτ₁ hτ₂ x_max).le
        (mongeAmpereRatio_le_one_of_isLocalMax hτ₁ hτ₂ u hdiff hmax)
    have hu_min : 0 ≤ u x_min := by
      rw [logMongeAmpereRatio_apply]
      exact Real.log_nonneg (mongeAmpereRatio_ge_one_of_isLocalMin hτ₁ hτ₂ u hdiff hmin)
    have hu_zero : u = 0 := by
      ext x
      have h1 : u x ≤ u x_max := hmax_on (Set.mem_univ x)
      have h2 : u x_min ≤ u x := hmin_on (Set.mem_univ x)
      change u x = 0
      linarith
    have hddbar0 : realIDelDelBar E u = 0 := by
      rw [hu_zero, map_zero]
    rw [hdiff, hddbar0, add_zero]
  · refine SmoothBundleForm.ext fun x _ ↦ (hne ⟨x⟩).elim

end MaximumPrincipleAndUniqueness

end SmoothTwoForm.IsKahler
end TauCeti
