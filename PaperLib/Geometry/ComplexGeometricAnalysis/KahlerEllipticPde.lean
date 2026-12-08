/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerLaplacian
public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Schrodinger

import TauCeti.Analysis.PDE.Regularity.HigherOrder
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.ContDiffRepresentative
import TauCeti.Analysis.Sobolev.Wkp.Leibniz
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Chart
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Function.LocalRepresentative

/-!
# Global Smooth Elliptic Regularity and Kähler Elliptic Solver

On a closed smooth Riemannian manifold, weak `H¹` solutions of `-Δ u + V u = f` with smooth
potential `V` and smooth right-hand side `f` have global smooth classical representatives.
Specializing to a compact Kähler manifold `(M, σ)` yields a maximum-principle `C⁰` bound and a
global smooth solver for the general elliptic equation `c Δ_{g_σ} u - V u = f` (`c > 0`, `V > 0`).
All results are proved under standard Lean axioms.

## Main declarations

- `PaperLib.Analysis.PDE.exists_contDiffOn_ae_eq_of_potential_contDiffOn`:
  interior smoothness for `-∂ᵢ(aⁱʲ ∂ⱼ u) + c u = f` with smooth `a, c, f`.
- `PaperLib.Geometry.Riemannian.exists_smooth_of_weak_elliptic`:
  smooth regularity for weak `H¹` solutions of `-Δ u + V u = f` on a closed smooth Riemannian
  manifold.
- `PaperLib.Geometry.Kahler.abs_le_of_kahlerLaplacian_sub_mul`,
  `PaperLib.Geometry.Kahler.abs_le_of_kahlerLaplacian_sub`:
  maximum-principle `C⁰` bounds for `c Δ_{g_σ} v - V v` (`c ≥ 0`, `V > 0` or `V ≥ m > 0`).
- `PaperLib.Geometry.Kahler.existsUnique_smooth_kahlerLaplacian_sub_eq`:
  global smooth solver for `c Δ_{g_σ} u - V u = f` (`c > 0`, `V > 0`).
-/

noncomputable section

open Bundle FiberBundle Filter Manifold MeasureTheory Metric Module Riemannian.Tensor Set
  TauCeti TauCeti.Manifold TauCeti.PDE TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold Matrix
  RealInnerProductSpace TauCeti.ComplexManifold Topology

namespace PaperLib.Analysis.PDE

/-! ### Part 1: Local interior smoothness with a smooth zeroth-order potential -/

section LocalPotentialSmoothness

/-- **Interior smoothness for `-∂ᵢ(aⁱʲ ∂ⱼ u) + c u = f` with smooth `a, c, f`.**
A weak `H¹(Ω)` solution `u` satisfying `a(u, v) = ∫_Ω (f - c u) v` for every `v ∈ H¹₀(Ω)`
agrees almost everywhere on `Ω` with a smooth function on `Ω`. -/
public theorem exists_contDiffOn_ae_eq_of_potential_contDiffOn
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {lam Lam : ℝ} (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) Omega)
    {c f : EuclideanSpace ℝ ι → ℝ} (hc_smooth : ContDiffOn ℝ ∞ c Omega)
    (hf_smooth : ContDiffOn ℝ ∞ f Omega) {u : W1p volume Omega 2}
    (hu : ∀ v : W1p0 volume Omega 2,
      energyFormH1 a 0 0 u (v : W1p volume Omega 2) =
        ∫ x in Omega, (f x - c x * W1p.value u x) * W1p.value (v : W1p volume Omega 2) x) :
    ∃ g : EuclideanSpace ℝ ι → ℝ, ContDiffOn ℝ ∞ g Omega ∧
      (W1p.value u : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume.restrict (Omega : Set _)] g := by
  refine exists_contDiffOn_ae_eq_of_locally fun x hx ↦ ?_
  obtain ⟨R, hR, hRΩ⟩ := nhds_basis_closedBall.mem_iff.1 (Omega.isOpen.mem_nhds hx)
  -- By induction on `m`, `u` lies in `W^{m,2}(ball x r)` for every `0 < r < R`.
  have hstep : ∀ m : ℕ, ∀ r : ℝ, 0 < r → r < R →
      ∃ U : Wkp volume ⟨ball x r, isOpen_ball⟩ 2 m,
        (Wkp.value m U : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume.restrict (ball x r)]
          W1p.value u := by
    intro m
    induction m with
    | zero =>
      intro r hr hrR
      let B : Opens (EuclideanSpace ℝ ι) := ⟨ball x r, isOpen_ball⟩
      have hBΩ : B ≤ Omega :=
        fun y hy ↦ hRΩ (ball_subset_closedBall (ball_subset_ball hrR.le hy))
      refine ⟨W1p.value (W1p.restrictL hBΩ u), ?_⟩
      simpa only [Wkp.value_zero, B, Opens.coe_mk] using W1p.value_restrictL_ae hBΩ u
    | succ m ih =>
      intro r hr hrR
      let r' : ℝ := (r + R) / 2
      have hr_lt : r < r' := by dsimp [r']; linarith
      have hr'_lt : r' < R := by dsimp [r']; linarith
      have hr'_pos : 0 < r' := hr.trans hr_lt
      let W : Opens (EuclideanSpace ℝ ι) := ⟨ball x r', isOpen_ball⟩
      let B : Opens (EuclideanSpace ℝ ι) := ⟨ball x r, isOpen_ball⟩
      have hWΩ : W ≤ Omega :=
        fun y hy ↦ hRΩ (ball_subset_closedBall (ball_subset_ball hr'_lt.le hy))
      have hWΩ' : (W : Set (EuclideanSpace ℝ ι)) ⊆ Omega := SetLike.coe_subset_coe.mpr hWΩ
      have hWcl : closure (W : Set (EuclideanSpace ℝ ι)) ⊆ closedBall x r' :=
        closure_ball_subset_closedBall
      have hWc : IsCompact (closure (W : Set (EuclideanSpace ℝ ι))) :=
        (isCompact_closedBall x r').of_isClosed_subset isClosed_closure hWcl
      have hWclΩ : closure (W : Set (EuclideanSpace ℝ ι)) ⊆ Omega :=
        hWcl.trans ((closedBall_subset_closedBall hr'_lt.le).trans hRΩ)
      obtain ⟨Um, hUm⟩ := ih r' hr'_pos hr'_lt
      obtain ⟨Fm, hFm⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
        (Omega := W) (p := 2) m Omega.isOpen (hf_smooth.of_le (by simp))
        (isCompact_closedBall x r') ball_subset_closedBall
        ((closedBall_subset_closedBall hr'_lt.le).trans hRΩ)
      obtain ⟨Cm, hCm⟩ := Wkp.exists_value_ae_eq_mul_of_contDiffOn Omega.isOpen.uniqueDiffOn
        hWc hWclΩ m hc_smooth Um
      let Gm : Wkp volume W 2 m := Fm - Cm
      have hGm : (Wkp.value m Gm : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume.restrict (W : Set _)]
          fun y ↦ f y - c y * W1p.value u y := by
        have hsub : Wkp.value m Gm = Wkp.value m Fm - Wkp.value m Cm := by
          simpa only [← Wkp.valueL_apply] using map_sub (Wkp.valueL m) Fm Cm
        filter_upwards [hsub ▸ Lp.coeFn_sub (Wkp.value m Fm) (Wkp.value m Cm),
          hFm, hCm, hUm] with y h1 h2 h3 h4
        rw [h1, Pi.sub_apply, h2, h3, h4]
      have huW : ∀ v : W1p0 volume W 2,
          energyFormH1 a 0 0 (W1p.restrictL hWΩ u) (v : W1p volume W 2) =
            ∫ y in W, Wkp.value m Gm y * W1p.value (v : W1p volume W 2) y := by
        intro v
        rw [energyFormH1_restrictL_eq_setIntegral hWΩ hu v]
        refine integral_congr_ae ?_
        filter_upwards [hGm] with y hy
        rw [hy]
      have hBcl : closure (B : Set (EuclideanSpace ℝ ι)) ⊆ closedBall x r :=
        closure_ball_subset_closedBall
      have hBW : closure (B : Set (EuclideanSpace ℝ ι)) ⊆ W :=
        hBcl.trans (closedBall_subset_ball hr_lt)
      obtain ⟨U', hU'⟩ := (ha.mono_set hWΩ').exists_value_eq_value_restrictL_of_contDiffOn
        (fun i j ↦ (ha_smooth i j).mono hWΩ') contDiffOn_const contDiffOn_const m huW
        ((isCompact_closedBall x r).of_isClosed_subset isClosed_closure hBcl) hBW
      refine ⟨Wkp.lowerOrder (m + 1) U', ?_⟩
      rw [← Wkp.value_succ, hU']
      exact (W1p.value_restrictL_ae _ _).trans (ae_restrict_of_ae_restrict_of_subset
        (subset_closure.trans hBW) (W1p.value_restrictL_ae hWΩ u))
  let B0 : Opens (EuclideanSpace ℝ ι) := ⟨ball x (R / 2), isOpen_ball⟩
  obtain ⟨g, hg, hug⟩ := exists_contDiffOn_ae_eq_of_forall_wkp (Omega := B0) fun m ↦
    hstep m (R / 2) (half_pos hR) (half_lt_self hR)
  exact ⟨B0, isOpen_ball.mem_nhds (mem_ball_self (half_pos hR)), g, hg, hug⟩

/-- Promotion from a weak equation tested against `𝓓(Ω, ℝ)` with bounded smooth potential `q`
and `L²` smooth forcing `g` to an interior smooth representative on `Ω`. -/
private lemma exists_contDiffOn_ae_eq_of_testFunction_potential
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (ha_ell : UniformlyEllipticOn (Ω : Set _) a lam Lam)
    (ha_cd : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) Ω)
    (ha_memLp : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤ (volume.restrict (Ω : Set _)))
    {q g : EuclideanSpace ℝ ι → ℝ}
    (hq : ContDiffOn ℝ ∞ q Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (hq_bdd : ∃ C : ℝ, ∀ x ∈ (Ω : Set _), ‖q x‖ ≤ C)
    (hg_memLp : MemLp g 2 (volume.restrict (Ω : Set _)))
    (u : W1p volume Ω 2)
    (htest : ∀ φ : 𝓓(Ω, ℝ),
      energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ x in Ω, (g x - q x * W1p.value u x) * φ x) :
    ∃ gp : EuclideanSpace ℝ ι → ℝ, ContDiffOn ℝ ∞ gp Ω ∧
      W1p.value u =ᵐ[volume.restrict (Ω : Set _)] gp := by
  have hRHS_memLp : MemLp (fun x ↦ g x - q x * W1p.value u x) 2
      (volume.restrict (Ω : Set _)) := by
    obtain ⟨C, hC⟩ := hq_bdd
    have hmeas : AEStronglyMeasurable (fun x ↦ q x * W1p.value u x)
        (volume.restrict (Ω : Set _)) :=
      (hq.continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet).mul
        (Lp.aestronglyMeasurable (W1p.value u))
    have h2 : MemLp (fun x ↦ q x * W1p.value u x) 2 (volume.restrict (Ω : Set _)) := by
      refine ((Lp.memLp (W1p.value u)).const_mul (max C 0)).mono hmeas ?_
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      have hle : ‖q x‖ ≤ max C 0 := (hC x hx).trans (le_max_left _ _)
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (le_max_right C 0)]
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    exact hg_memLp.sub h2
  have hweak : ∀ v : W1p0 volume Ω 2,
      energyFormH1 a 0 0 u (v : W1p volume Ω 2) =
        ∫ x in Ω, (g x - q x * W1p.value u x) * W1p.value (v : W1p volume Ω 2) x := by
    have h1 := (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction (b := 0) (c := 0)
      ha_memLp (hRHS_memLp.toLp _) u).2 fun φ ↦ by
      rw [htest φ]
      refine integral_congr_ae ?_
      filter_upwards [hRHS_memLp.coeFn_toLp] with x hx
      rw [hx]
    intro v
    rw [h1 v]
    refine integral_congr_ae ?_
    filter_upwards [hRHS_memLp.coeFn_toLp] with x hx
    rw [hx]
  exact exists_contDiffOn_ae_eq_of_potential_contDiffOn ha_ell ha_cd hq hg hweak

end LocalPotentialSmoothness

end PaperLib.Analysis.PDE

namespace PaperLib.Geometry.Riemannian

/-! ### Part 2: Global smooth regularity on closed smooth Riemannian manifolds -/

/-- Canonical continuous linear equivalence identifying `E` with `EuclideanSpace ℝ (Fin d)`
sending `Module.finBasis ℝ E` to `EuclideanSpace.basisFun`. -/
private def modelToEuclidean (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  ((Module.finBasis ℝ E).equiv (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis
    (Equiv.refl _)).toContinuousLinearEquiv

section GlobalRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma modelToEuclidean_finBasis (i : Fin (Module.finrank ℝ E)) :
    modelToEuclidean E (Module.finBasis ℝ E i) =
      EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i := by
  simp [modelToEuclidean]

private lemma modelToEuclidean_symm_basisFun (i : Fin (Module.finrank ℝ E)) :
    (modelToEuclidean E).symm (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i) =
      Module.finBasis ℝ E i := by
  simpa using (congrArg (modelToEuclidean E).symm (modelToEuclidean_finBasis (E := E) i)).symm

private lemma map_addHaar_modelToEuclidean [MeasurableSpace E] [BorelSpace E] :
    (Module.finBasis ℝ E).addHaar.map (modelToEuclidean E) = volume := by
  rw [← (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).addHaar_eq_volume]
  have hmap := (Module.finBasis ℝ E).map_addHaar (modelToEuclidean E)
  have hbasis : (Module.finBasis ℝ E).map (modelToEuclidean E).toLinearEquiv =
      (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis := by
    ext i
    simp [modelToEuclidean_finBasis]
  rw [hmap, hbasis]

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Coordinate expression of the Riemannian gradient inner product in the chart at `p` read
through `modelToEuclidean E`. -/
private lemma inner_mgradient_inChart (p : M) {y : M} (hy : y ∈ (extChartAt I p).source)
    (u v : C^∞⟮I, M; ℝ⟯) :
    let L := modelToEuclidean E
    let uc : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
      fun ξ ↦ u ((extChartAt I p).symm (L.symm ξ))
    let vc : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
      fun ξ ↦ v ((extChartAt I p).symm (L.symm ξ))
    let ξ := L (extChartAt I p y)
    inner ℝ (mgradient I u y) (mgradient I v y) =
      (∇ vc ξ).ofLp ⬝ᵥ ((chartInvGramMatrix (I := I) p y) *ᵥ (∇ uc ξ).ofLp) := by
  intro L uc vc ξ
  have hy_src : y ∈ (chartAt H p).source := by rwa [← extChartAt_source (I := I)]
  have hsymm_G : (chartInvGramMatrix (I := I) p y)ᵀ = chartInvGramMatrix (I := I) p y := by
    have hG_symm : (chartGramMatrix (I := I) p y)ᵀ = chartGramMatrix (I := I) p y := by
      ext i j
      simp only [Matrix.transpose_apply, chartGramMatrix_apply]
      exact real_inner_comm _ _
    rw [chartInvGramMatrix_def, Matrix.transpose_nonsing_inv, hG_symm]
  have hcoord (w : C^∞⟮I, M; ℝ⟯) (j : Fin (Module.finrank ℝ E)) :
      inner ℝ (chartLocalFrame (I := I) p j y) (mgradient I w y) =
        ∇ (fun ξ' ↦ w ((extChartAt I p).symm (L.symm ξ'))) ξ j := by
    rw [inner_mgradient_right,
      mvfderiv_chartLocalFrame p hy_src (w.contMDiff.mdifferentiable (by simp) y) j]
    have hwc : DifferentiableAt ℝ (w ∘ (extChartAt I p).symm) (extChartAt I p y) := by
      have hz : extChartAt I p y ∈ (extChartAt I p).target := (extChartAt I p).map_source hy
      have hcd : ContDiffAt ℝ 1 (w ∘ (extChartAt I p).symm) (extChartAt I p y) :=
        (contMDiffOn_iff_contDiffOn.1 ((w.contMDiff.of_le (by simp)).comp_contMDiffOn
          (contMDiffOn_extChartAt_symm p))).contDiffAt ((isOpen_extChartAt_target p).mem_nhds hz)
      exact hcd.differentiableAt one_ne_zero
    have hξeq : L.symm ξ = extChartAt I p y := L.symm_apply_apply _
    have hcomp := ((hξeq ▸ hwc.hasFDerivAt).comp ξ L.symm.hasFDerivAt).fderiv
    have hgrad : ∇ (fun ξ' ↦ w ((extChartAt I p).symm (L.symm ξ'))) ξ j =
        fderiv ℝ (fun ξ' ↦ w ((extChartAt I p).symm (L.symm ξ'))) ξ
          (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ j) := by
      have h1 : ⟪∇ (fun ξ' ↦ w ((extChartAt I p).symm (L.symm ξ'))) ξ,
          EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ j⟫_ℝ =
          ∇ (fun ξ' ↦ w ((extChartAt I p).symm (L.symm ξ'))) ξ j := by
        rw [real_inner_comm, EuclideanSpace.basisFun_inner]
      rw [← h1, gradient, InnerProductSpace.toDual_symm_apply]
    rw [hgrad]
    have hfun : (fun ξ' ↦ w ((extChartAt I p).symm (L.symm ξ'))) =
        (w ∘ (extChartAt I p).symm) ∘ L.symm := rfl
    rw [hfun, hcomp, ContinuousLinearMap.comp_apply, hξeq]
    exact congrArg _ (modelToEuclidean_symm_basisFun (E := E) j).symm
  have hexp := (sum_inner_chartDualFrame_smul (I := I) p hy_src (mgradient I u y)).2
  conv_lhs => rw [← hexp]
  rw [sum_inner]
  simp only [real_inner_smul_left, hcoord u, chartDualFrame_apply, sum_inner,
    real_inner_smul_left, hcoord v]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hsymm_entry :
      chartInvGramMatrix (I := I) p y j k = chartInvGramMatrix (I := I) p y k j := by
    have := congrFun (congrFun hsymm_G k) j
    simpa [Matrix.transpose_apply] using this
  rw [hsymm_entry]
  ring

/-- The coordinate divergence-form coefficient `ρ(ξ) • G(ξ)⁻¹` in `modelToEuclidean E` chart
coordinates around `p`. -/
private def chartDivCoeff (p : M) (ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  chartVolumeDensity (I := I) p ((extChartAt I p).symm ((modelToEuclidean E).symm ξ)) •
    chartInvGramMatrix (I := I) p ((extChartAt I p).symm ((modelToEuclidean E).symm ξ))

omit [I.Boundaryless] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- The coordinate divergence-form coefficient `a(ξ) = ρ(ξ) • G(ξ)⁻¹` is smooth and
uniformly elliptic on any ball compactly contained in the chart domain. -/
private lemma chartCoeff_smooth_and_elliptic (p : M)
    {ξ₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} {r : ℝ} (hr : 0 < r)
    (hcl : closedBall ξ₀ r ⊆ (modelToEuclidean E).symm ⁻¹' (extChartAt I p).target) :
    (∀ i j, ContDiffOn ℝ ∞ (fun ξ ↦ chartDivCoeff (I := I) p ξ i j) (closedBall ξ₀ r)) ∧
      ∃ lam Lam : ℝ, UniformlyEllipticOn (ball ξ₀ r) (chartDivCoeff (I := I) p) lam Lam := by
  let L := modelToEuclidean E
  let a := chartDivCoeff (I := I) p
  change (∀ i j, ContDiffOn ℝ ∞ (fun ξ ↦ a ξ i j) (closedBall ξ₀ r)) ∧
    ∃ lam Lam : ℝ, UniformlyEllipticOn (ball ξ₀ r) a lam Lam
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold I (∞ : ℕ∞ω) M)
  have hmem_base : ∀ ξ ∈ closedBall ξ₀ r,
      (extChartAt I p).symm (L.symm ξ) ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    intro ξ hξ
    have ht : L.symm ξ ∈ (extChartAt I p).target := hcl hξ
    have hs : (extChartAt I p).symm (L.symm ξ) ∈ (extChartAt I p).source :=
      (extChartAt I p).map_target ht
    simpa [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hs
  have hsymm_cd : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I ∞
      (fun ξ ↦ (extChartAt I p).symm (L.symm ξ)) (closedBall ξ₀ r) :=
    (contMDiffOn_extChartAt_symm p).comp L.symm.contDiff.contMDiff.contMDiffOn hcl
  have hρ_cd : ContDiffOn ℝ ∞
      (fun ξ ↦ chartVolumeDensity (I := I) p ((extChartAt I p).symm (L.symm ξ)))
      (closedBall ξ₀ r) :=
    contMDiffOn_iff_contDiffOn.1
      ((contMDiffOn_chartVolumeDensity (I := I) p).comp hsymm_cd hmem_base)
  have hGinv_cd (i j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞
      (fun ξ ↦ chartInvGramMatrix (I := I) p ((extChartAt I p).symm (L.symm ξ)) i j)
      (closedBall ξ₀ r) :=
    contMDiffOn_iff_contDiffOn.1
      ((contMDiffOn_chartInvGramMatrix_entry (I := I) p i j).comp hsymm_cd hmem_base)
  have ha_cd (i j : Fin (Module.finrank ℝ E)) :
      ContDiffOn ℝ ∞ (fun ξ ↦ a ξ i j) (closedBall ξ₀ r) :=
    hρ_cd.mul (hGinv_cd i j)
  refine ⟨ha_cd, ?_⟩
  -- Upper bound on `‖matrixBilinearForm (a ξ)‖` over compact `closedBall ξ₀ r`.
  have ha_cont : ContinuousOn a (closedBall ξ₀ r) :=
    continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ (ha_cd i j).continuousOn
  have hsum_cont : ContinuousOn (fun ξ ↦ ∑ i, ∑ j, |a ξ i j|) (closedBall ξ₀ r) :=
    continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
      continuous_abs.comp_continuousOn ((ha_cd i j).continuousOn)
  obtain ⟨M_up, hM_up⟩ :=
    ((isCompact_closedBall ξ₀ r).image_of_continuousOn hsum_cont).bddAbove
  have hM_bound (ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (hξ : ξ ∈ closedBall ξ₀ r) (η ζ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
      |η ⬝ᵥ (a ξ *ᵥ ζ)| ≤ max M_up 1 * ‖η‖ * ‖ζ‖ := by
    have hnorm := norm_matrixBilinearForm_le_sum_abs (a ξ)
    have hle : ∑ i, ∑ j, |a ξ i j| ≤ max M_up 1 :=
      (hM_up ⟨ξ, hξ, rfl⟩).trans (le_max_left _ _)
    have h2 := (matrixBilinearForm (a ξ)).le_opNorm₂ η ζ
    rw [matrixBilinearForm_apply, Real.norm_eq_abs] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hnorm.trans hle) (norm_nonneg η)) (norm_nonneg ζ))
  -- Lower ellipticity bound: separate `finrank = 0` from `finrank > 0`.
  by_cases hd : Module.finrank ℝ E = 0
  · refine ⟨1, max M_up 1, uniformlyEllipticOn_iff.mpr ⟨one_pos, le_max_right _ _,
      fun ξ hξ ↦ ⟨fun v ↦ ?_, hM_bound ξ (ball_subset_closedBall hξ)⟩⟩⟩
    have hv0 : v = 0 := by ext i; exact Fin.elim0 (hd ▸ i)
    simp [hv0]
  · have hpos_d : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hd
    let e0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
      EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ ⟨0, hpos_d⟩
    have he0_sphere :
        e0 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1 := by
      simp [e0]
    let K := closedBall ξ₀ r ×ˢ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1
    have hK_comp : IsCompact K := (isCompact_closedBall ξ₀ r).prod (isCompact_sphere 0 1)
    have hK_ne : K.Nonempty := ⟨(ξ₀, e0), mem_closedBall_self hr.le, he0_sphere⟩
    let Q : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ×
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
      fun p' ↦ (a p'.1).toQuadraticForm' p'.2
    have hQ_cont : ContinuousOn Q K := by
      have h1 : ContinuousOn (fun p' : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ×
          EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦
            matrixBilinearForm (a p'.1) p'.2 p'.2) K := by
        have hmat : ContinuousOn (fun p' : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ×
            EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦ matrixBilinearForm (a p'.1)) K :=
          continuous_matrixBilinearForm.comp_continuousOn
            (ha_cont.comp continuousOn_fst (fun _ h ↦ h.1))
        exact (hmat.clm_apply continuousOn_snd).clm_apply continuousOn_snd
      refine h1.congr fun p' _ ↦ ?_
      simp [Q, matrixBilinearForm_apply, Matrix.toQuadraticForm'_apply]
    obtain ⟨⟨ξ_min, v_min⟩, hmin_mem, hmin⟩ := hK_comp.exists_isMinOn hK_ne hQ_cont
    have hlam_pos : 0 < Q (ξ_min, v_min) := by
      have hρ_pos :
          0 < chartVolumeDensity (I := I) p ((extChartAt I p).symm (L.symm ξ_min)) :=
        chartVolumeDensity_pos p (hmem_base ξ_min hmin_mem.1)
      have hG_pd :
          (chartGramMatrix (I := I) p ((extChartAt I p).symm (L.symm ξ_min))).PosDef :=
        posDef_chartGramMatrix p (hmem_base ξ_min hmin_mem.1)
      have hGinv_pd :
          (chartInvGramMatrix (I := I) p ((extChartAt I p).symm (L.symm ξ_min))).PosDef := by
        rw [chartInvGramMatrix_def]
        exact hG_pd.inv
      have hv_ne : v_min ≠ 0 := by
        intro h0
        have := hmin_mem.2
        simp [h0] at this
      have hv_ne' : v_min.ofLp ≠ 0 := fun h0 ↦ hv_ne (WithLp.ofLp_injective 2 h0)
      have hquad : 0 < dotProduct (star v_min.ofLp)
          ((chartInvGramMatrix (I := I) p ((extChartAt I p).symm (L.symm ξ_min))) *ᵥ
            v_min.ofLp) :=
        hGinv_pd.dotProduct_mulVec_pos hv_ne'
      simp only [star_trivial] at hquad
      have hQeq : Q (ξ_min, v_min) =
          chartVolumeDensity (I := I) p ((extChartAt I p).symm (L.symm ξ_min)) *
            dotProduct v_min.ofLp
              ((chartInvGramMatrix (I := I) p ((extChartAt I p).symm (L.symm ξ_min))) *ᵥ
                v_min.ofLp) := by
        simp [Q, a, chartDivCoeff, L, Matrix.toQuadraticForm'_apply]
      rw [hQeq]
      exact mul_pos hρ_pos hquad
    let lam := min (Q (ξ_min, v_min)) 1
    have hlam : 0 < lam := lt_min hlam_pos one_pos
    refine ⟨lam, max M_up 1, uniformlyEllipticOn_iff.mpr
      ⟨hlam, (min_le_right _ _).trans (le_max_right _ _),
        fun ξ hξ ↦ ⟨fun v ↦ ?_, hM_bound ξ (ball_subset_closedBall hξ)⟩⟩⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u_unit : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := ‖v‖⁻¹ • v
      have hu_mem : (ξ, u_unit) ∈ K := ⟨ball_subset_closedBall hξ, by
        simp [u_unit, norm_smul, hvn.ne']⟩
      have hle_min : lam ≤ Q (ξ, u_unit) := (min_le_left _ _).trans (hmin hu_mem)
      have hscale : Q (ξ, u_unit) = (‖v‖ ^ 2)⁻¹ * (a ξ).toQuadraticForm' v := by
        simp only [Q, u_unit, Matrix.toQuadraticForm'_apply, WithLp.ofLp_smul, Matrix.mulVec_smul,
          dotProduct_smul, smul_dotProduct, smul_eq_mul]
        field_simp [hvn.ne']
      rw [hscale] at hle_min
      have hmul := mul_le_mul_of_nonneg_right hle_min (sq_nonneg ‖v‖)
      have hcancel :
          (‖v‖ ^ 2)⁻¹ * (a ξ).toQuadraticForm' v * ‖v‖ ^ 2 =
            (a ξ).toQuadraticForm' v := by
        field_simp [hvn.ne']
      linarith

/-- The manifold open set corresponding to an open set `B` in `modelToEuclidean E` coordinates
around `p`. -/
private def chartOpen (p : M) (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) : Set M :=
  (extChartAt I p).source ∩ (extChartAt I p) ⁻¹' ((modelToEuclidean E).symm '' (B : Set _))

omit [I.Boundaryless] [CompactSpace M] [T2Space M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Basic topological and image identities for `chartOpen p B`. -/
private lemma chartOpen_props (p : M)
    (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hB_target : ∀ ξ ∈ (B : Set _), (modelToEuclidean E).symm ξ ∈ (extChartAt I p).target) :
    IsOpen (chartOpen (I := I) p B) ∧ chartOpen (I := I) p B ⊆ (chartAt H p).source ∧
      extChartAt I p '' chartOpen (I := I) p B = (modelToEuclidean E).symm '' (B : Set _) ∧
      modelToEuclidean E ⁻¹' (B : Set _) = (modelToEuclidean E).symm '' (B : Set _) := by
  have hLB_open : IsOpen ((modelToEuclidean E).symm '' (B : Set _)) :=
    (modelToEuclidean E).symm.toHomeomorph.isOpenMap _ B.isOpen
  refine ⟨isOpen_extChartAt_preimage' p hLB_open, ?_, ?_, ?_⟩
  · rw [chartOpen, ← extChartAt_source (I := I)]
    exact inter_subset_left
  · rw [chartOpen, PartialEquiv.image_source_inter_eq',
      PartialEquiv.target_inter_inv_preimage_preimage, inter_eq_right.2]
    rintro _ ⟨ξ, hξ, rfl⟩
    exact hB_target ξ hξ
  · ext y; constructor
    · intro hy; exact ⟨modelToEuclidean E y, hy, (modelToEuclidean E).symm_apply_apply y⟩
    · rintro ⟨ξ, hξ, rfl⟩; simpa using hξ

omit [I.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Change-of-variables formula for integrating on `chartOpen p B`. -/
private lemma setIntegral_chartOpen_eq (p : M)
    (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hB_target : ∀ ξ ∈ (B : Set _), (modelToEuclidean E).symm ξ ∈ (extChartAt I p).target)
    (g : M → ℝ) :
    ∫ x in chartOpen (I := I) p B, g x ∂riemannianVolume I M =
      ∫ ξ in B,
        chartVolumeDensity (I := I) p ((extChartAt I p).symm ((modelToEuclidean E).symm ξ)) *
        g ((extChartAt I p).symm ((modelToEuclidean E).symm ξ)) := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  obtain ⟨hU_open, hU_src, hU_img, hL_preimg⟩ := chartOpen_props (I := I) p B hB_target
  rw [setIntegral_riemannianVolume_of_subset hU_src hU_open.measurableSet g, hU_img, ← hL_preimg]
  have hmeasL : MeasurableEmbedding (modelToEuclidean E) :=
    (modelToEuclidean E).toHomeomorph.measurableEmbedding
  have hchg := hmeasL.setIntegral_map (μ := (Module.finBasis ℝ E).addHaar)
    (fun ξ ↦
      chartVolumeDensity (I := I) p ((extChartAt I p).symm ((modelToEuclidean E).symm ξ)) *
      g ((extChartAt I p).symm ((modelToEuclidean E).symm ξ))) (B : Set _)
  rw [map_addHaar_modelToEuclidean (E := E)] at hchg
  rw [hchg]
  refine setIntegral_congr_fun
    (B.isOpen.measurableSet.preimage hmeasL.measurable) fun y _ ↦ ?_
  simp [smul_eq_mul]

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- On a chart ball `B`, the manifold Dirichlet form against a transplanted smooth test function
`Φ` equals the coordinate divergence-form energy `energyFormH1 a 0 0`. -/
private lemma chart_dirichletForm_eq (w : SobolevH1 I M) (p : M)
    (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hB_target : ∀ ξ ∈ (B : Set _), (modelToEuclidean E).symm ξ ∈ (extChartAt I p).target)
    (TB : SobolevH1 I M →L[ℝ] W1p volume B 2)
    (hTB_grad : ∀ u0 : C^∞⟮I, M; ℝ⟯,
      W1p.gradient (TB (SobolevH1.ofSmooth u0)) =ᵐ[volume.restrict (B : Set _)]
        ∇ (fun ξ ↦ u0 ((extChartAt I p).symm ((modelToEuclidean E).symm ξ))))
    (ha_memLp : MemLp (fun ξ ↦ energyIntegrand (chartDivCoeff (I := I) p ξ) 0 0)
      ⊤ (volume.restrict (B : Set _)))
    (φ : 𝓓(B, ℝ)) (Φ : C^∞⟮I, M; ℝ⟯)
    (hΦ_supp_U : tsupport Φ ⊆
      (extChartAt I p).source ∩ (extChartAt I p) ⁻¹' ((modelToEuclidean E).symm '' (B : Set _)))
    (hΦ_on_B : ∀ ξ ∈ (B : Set _), Φ ((extChartAt I p).symm ((modelToEuclidean E).symm ξ)) = φ ξ) :
    SobolevH1.dirichletForm w (SobolevH1.ofSmooth Φ) =
      energyFormH1 (chartDivCoeff (I := I) p) 0 0 (TB w) (W1p.ofTestFunctionₗ volume B 2 φ) := by
  let L := modelToEuclidean E
  let a := chartDivCoeff (I := I) p
  change SobolevH1.dirichletForm w (SobolevH1.ofSmooth Φ) =
    energyFormH1 a 0 0 (TB w) (W1p.ofTestFunctionₗ volume B 2 φ)
  let ρc : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
    fun ξ ↦ chartVolumeDensity (I := I) p ((extChartAt I p).symm (L.symm ξ))
  let U : Set M := chartOpen (I := I) p B
  have hint_U (g : M → ℝ) :
      ∫ x in U, g x ∂riemannianVolume I M =
        ∫ ξ in B, ρc ξ * g ((extChartAt I p).symm (L.symm ξ)) :=
    setIntegral_chartOpen_eq (I := I) p B hB_target g
  have hclosed : IsClosed {w' : SobolevH1 I M |
      SobolevH1.dirichletForm w' (SobolevH1.ofSmooth Φ) =
        energyFormH1L ha_memLp (TB w') (W1p.ofTestFunctionₗ volume B 2 φ)} :=
    isClosed_eq
      ((SobolevH1.dirichletForm.flip (SobolevH1.ofSmooth Φ)).continuous)
      (((energyFormH1L ha_memLp).flip
        (W1p.ofTestFunctionₗ volume B 2 φ)).comp TB).continuous
  have hmain : SobolevH1.dirichletForm w (SobolevH1.ofSmooth Φ) =
      energyFormH1L ha_memLp (TB w) (W1p.ofTestFunctionₗ volume B 2 φ) := by
    refine SobolevH1.induction_on
      (p := fun w' ↦ SobolevH1.dirichletForm w' (SobolevH1.ofSmooth Φ) =
        energyFormH1L ha_memLp (TB w') (W1p.ofTestFunctionₗ volume B 2 φ)) w hclosed ?_
    intro u0
    simp only [energyFormH1L_apply, SobolevH1.dirichletForm_ofSmooth]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun x hx ↦ ?_,
      hint_U, energyFormH1_def]
    · have hφ_grad :
          W1p.gradient (W1p.ofTestFunctionₗ volume B 2 φ) =ᵐ[volume.restrict (B : Set _)]
            ∇ (φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) := by
        rw [W1p.gradient_ofTestFunctionₗ]
        exact gradientTestFunctionLp_apply_ae (mu := volume) (Omega := B) 2 φ
      have hgrad_Φ : ∀ ξ ∈ (B : Set _),
          ∇ (fun ξ' ↦ Φ ((extChartAt I p).symm (L.symm ξ'))) ξ =
            ∇ (φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) ξ :=
        fun ξ hξ ↦ by
          have hev : (fun ξ' ↦ Φ ((extChartAt I p).symm (L.symm ξ'))) =ᶠ[𝓝 ξ]
              (φ : EuclideanSpace ℝ _ → ℝ) :=
            Filter.eventually_of_mem (B.isOpen.mem_nhds hξ) fun ξ' hξ' ↦ hΦ_on_B ξ' hξ'
          rw [gradient, gradient, hev.fderiv_eq]
      refine integral_congr_ae ?_
      filter_upwards [hTB_grad u0, hφ_grad, ae_restrict_mem B.isOpen.measurableSet] with
        ξ hgu hgφ hξB
      have ht : L.symm ξ ∈ (extChartAt I p).target := hB_target ξ hξB
      have hy_src : (extChartAt I p).symm (L.symm ξ) ∈ (extChartAt I p).source :=
        (extChartAt I p).map_target ht
      have hinner := inner_mgradient_inChart (I := I) p hy_src u0 Φ
      dsimp only at hinner
      rw [(extChartAt I p).right_inv ht, L.apply_symm_apply] at hinner
      conv_lhs => rw [hinner, hgrad_Φ ξ hξB]
      conv_rhs =>
        simp only [energyIntegrand_apply, jetField_apply, driftForm_apply, massForm_apply,
          Pi.zero_apply, inner_zero_left, zero_mul, add_zero, matrixBilinearForm_apply,
          hgu, hgφ]
      dsimp only [a, chartDivCoeff, ρc]
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    · have hnot : x ∉ tsupport Φ := fun h ↦ hx (hΦ_supp_U h)
      have hgrad0 : mgradient I Φ x = 0 := by
        rw [mgradient_eq_zero_iff]
        exact (notMem_tsupport_iff_eventuallyEq.1 hnot).mvfderiv_eq.trans mvfderiv_zero
      rw [hgrad0, inner_zero_right]
  rw [energyFormH1L_apply] at hmain
  exact hmain

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Transplanting a chart test function `φ : 𝓓(B, ℝ)` to `M` turns the global weak equation
into the coordinate divergence-form test identity on `B`. -/
private lemma chart_weak_test_eq (V f : C^∞⟮I, M; ℝ⟯) (w : SobolevH1 I M)
    (hw : ∀ v : SobolevH1 I M,
      SobolevH1.dirichletForm w v =
        ∫ x, (f x - V x * SobolevH1.toLp w x) * SobolevH1.toLp v x ∂riemannianVolume I M)
    (p : M) (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hB_target : ∀ ξ ∈ (B : Set _), (modelToEuclidean E).symm ξ ∈ (extChartAt I p).target)
    (TB : SobolevH1 I M →L[ℝ] W1p volume B 2)
    (hTB_grad : ∀ u0 : C^∞⟮I, M; ℝ⟯,
      W1p.gradient (TB (SobolevH1.ofSmooth u0)) =ᵐ[volume.restrict (B : Set _)]
        ∇ (fun ξ ↦ u0 ((extChartAt I p).symm ((modelToEuclidean E).symm ξ))))
    (hTB_val : W1p.value (TB w) =ᵐ[volume.restrict (B : Set _)]
      fun ξ ↦ SobolevH1.toLp w ((extChartAt I p).symm ((modelToEuclidean E).symm ξ)))
    (ha_memLp : MemLp (fun ξ ↦ energyIntegrand (chartDivCoeff (I := I) p ξ) 0 0)
      ⊤ (volume.restrict (B : Set _)))
    (φ : 𝓓(B, ℝ)) :
    let L := modelToEuclidean E
    let ρc : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
      fun ξ ↦ chartVolumeDensity (I := I) p ((extChartAt I p).symm (L.symm ξ))
    let Vc : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
      fun ξ ↦ V ((extChartAt I p).symm (L.symm ξ))
    let fc : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
      fun ξ ↦ f ((extChartAt I p).symm (L.symm ξ))
    energyFormH1 (chartDivCoeff (I := I) p) 0 0 (TB w) (W1p.ofTestFunctionₗ volume B 2 φ) =
      ∫ ξ in B, (ρc ξ * fc ξ - (ρc ξ * Vc ξ) * W1p.value (TB w) ξ) * φ ξ := by
  intro L ρc Vc fc
  let U : Set M := chartOpen (I := I) p B
  have hint_U (g : M → ℝ) :
      ∫ x in U, g x ∂riemannianVolume I M =
        ∫ ξ in B, ρc ξ * g ((extChartAt I p).symm (L.symm ξ)) :=
    setIntegral_chartOpen_eq (I := I) p B hB_target g
  let φE : E → ℝ := fun y ↦ φ (L y)
  have hφE_cd : ContDiff ℝ ∞ φE := φ.contDiff.comp L.contDiff
  have hφE_supp_eq :
      tsupport φE = L.symm '' tsupport (φ : EuclideanSpace ℝ _ → ℝ) := by
    have hsupp : Function.support φE =
        L.toHomeomorph ⁻¹' Function.support (φ : EuclideanSpace ℝ _ → ℝ) := rfl
    rw [tsupport, hsupp, ← L.toHomeomorph.preimage_closure]
    ext y; constructor
    · intro hy; exact ⟨L y, hy, L.symm_apply_apply y⟩
    · rintro ⟨ξ, hξ, rfl⟩; simpa [tsupport] using hξ
  have hφE_comp : HasCompactSupport φE := by
    rw [HasCompactSupport, hφE_supp_eq]
    exact φ.hasCompactSupport.isCompact.image L.symm.continuous
  have hφE_sub : tsupport φE ⊆ (extChartAt I p).target := by
    rw [hφE_supp_eq]
    rintro _ ⟨ξ, hξ, rfl⟩
    exact hB_target ξ (φ.tsupport_subset hξ)
  obtain ⟨Φfun, hΦ_cd, _, hΦ_supp, hΦ_eq⟩ :=
    Manifold.exists_contMDiff_comp_extChartAt_symm_eq hφE_cd hφE_comp hφE_sub
  let Φ : C^∞⟮I, M; ℝ⟯ := ⟨Φfun, hΦ_cd⟩
  have hΦ_supp_U : tsupport Φ ⊆ U := by
    refine hΦ_supp.trans ?_
    rw [hφE_supp_eq]
    rintro _ ⟨y, ⟨ξ, hξ, rfl⟩, rfl⟩
    have ht : L.symm ξ ∈ (extChartAt I p).target := hB_target ξ (φ.tsupport_subset hξ)
    refine ⟨(extChartAt I p).map_target ht, ?_⟩
    rw [mem_preimage, (extChartAt I p).right_inv ht]
    exact ⟨ξ, φ.tsupport_subset hξ, rfl⟩
  have hΦ_on_B : ∀ ξ ∈ (B : Set _),
      Φ ((extChartAt I p).symm (L.symm ξ)) = φ ξ := fun ξ hξ ↦ by
    simpa [Φ, φE] using hΦ_eq (L.symm ξ) (hB_target ξ hξ)
  have hdir_eq : SobolevH1.dirichletForm w (SobolevH1.ofSmooth Φ) =
      energyFormH1 (chartDivCoeff (I := I) p) 0 0 (TB w) (W1p.ofTestFunctionₗ volume B 2 φ) :=
    chart_dirichletForm_eq w p B hB_target TB hTB_grad ha_memLp φ Φ hΦ_supp_U hΦ_on_B
  have hrhs_eq :
      ∫ x, (f x - V x * SobolevH1.toLp w x) * SobolevH1.toLp (SobolevH1.ofSmooth Φ) x
        ∂riemannianVolume I M =
      ∫ ξ in B, (ρc ξ * fc ξ - (ρc ξ * Vc ξ) * W1p.value (TB w) ξ) * φ ξ := by
    calc ∫ x, (f x - V x * SobolevH1.toLp w x) * SobolevH1.toLp (SobolevH1.ofSmooth Φ) x
            ∂riemannianVolume I M
        = ∫ x, (f x - V x * SobolevH1.toLp w x) * Φ x ∂riemannianVolume I M :=
          integral_congr_ae ((SobolevH1.toLp_ofSmooth_ae_eq Φ).mono fun x hx ↦
            congrArg ((f x - V x * SobolevH1.toLp w x) * ·) hx)
      _ = ∫ x in U, (f x - V x * SobolevH1.toLp w x) * Φ x ∂riemannianVolume I M := by
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
          have h0 : Φ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hΦ_supp_U h)
          rw [h0, mul_zero]
      _ = ∫ ξ in B, ρc ξ *
            ((f ((extChartAt I p).symm (L.symm ξ)) -
              V ((extChartAt I p).symm (L.symm ξ)) *
                SobolevH1.toLp w ((extChartAt I p).symm (L.symm ξ))) *
              Φ ((extChartAt I p).symm (L.symm ξ))) :=
          hint_U (fun x ↦ (f x - V x * SobolevH1.toLp w x) * Φ x)
      _ = ∫ ξ in B, (ρc ξ * fc ξ - (ρc ξ * Vc ξ) * W1p.value (TB w) ξ) * φ ξ := by
          refine integral_congr_ae ?_
          filter_upwards [hTB_val, ae_restrict_mem B.isOpen.measurableSet] with ξ hξval hξB
          rw [hΦ_on_B ξ hξB, hξval]
          dsimp only [ρc, fc, Vc]
          ring
  rw [← hdir_eq, hw (SobolevH1.ofSmooth Φ), hrhs_eq]

/-- Local smooth representative around any point `p : M` for a weak `H¹` solution of
`-Δ u + V u = f`. -/
private lemma exists_local_smooth_of_weak_elliptic (V f : C^∞⟮I, M; ℝ⟯) (w : SobolevH1 I M)
    (hw : ∀ v : SobolevH1 I M,
      SobolevH1.dirichletForm w v =
        ∫ x, (f x - V x * SobolevH1.toLp w x) * SobolevH1.toLp v x ∂riemannianVolume I M)
    (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∃ up : M → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ up U ∧
        SobolevH1.toLp w =ᵐ[(riemannianVolume I M).restrict U] up := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let L := modelToEuclidean E
  obtain ⟨Ω, hpΩ, hΩt, T, hT_smooth, hT_val⟩ :=
    SobolevH1.exists_continuousLinearMap_w1p_extChartAt (I := I) (M := M) p L
  obtain ⟨r, hr, hclΩ⟩ := nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hpΩ)
  let ξ₀ := L (extChartAt I p p)
  let B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    ⟨ball ξ₀ r, isOpen_ball⟩
  have hBΩ : B ≤ Ω := fun ξ hξ ↦ hclΩ (ball_subset_closedBall hξ)
  have hcl_target : closedBall ξ₀ r ⊆ L.symm ⁻¹' (extChartAt I p).target :=
    fun ξ hξ ↦ hΩt (hclΩ hξ)
  let TB : SobolevH1 I M →L[ℝ] W1p volume B 2 := (W1p.restrictL hBΩ).comp T
  let a : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
      Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ := fun ξ ↦
    chartVolumeDensity (I := I) p ((extChartAt I p).symm (L.symm ξ)) •
      chartInvGramMatrix (I := I) p ((extChartAt I p).symm (L.symm ξ))
  obtain ⟨ha_cd, lam, Lam, ha_ell⟩ := chartCoeff_smooth_and_elliptic (I := I) p hr hcl_target
  have ha_cd_B : ∀ i j, ContDiffOn ℝ ∞ (fun ξ ↦ a ξ i j) B :=
    fun i j ↦ (ha_cd i j).mono ball_subset_closedBall
  have hBcl : closure (B : Set _) ⊆ closedBall ξ₀ r := closure_ball_subset_closedBall
  have ha_memLp :
      MemLp (fun ξ ↦ energyIntegrand (a ξ) 0 0) ⊤ (volume.restrict (B : Set _)) :=
    memLp_energyIntegrand_of_continuousOn
      ((isCompact_closedBall ξ₀ r).of_isClosed_subset isClosed_closure hBcl)
      ((continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦
        (ha_cd i j).continuousOn).mono hBcl)
      continuousOn_const continuousOn_const
  -- Smooth coefficient functions `ρc`, `Vc`, `fc` on `closedBall`.
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold I (∞ : ℕ∞ω) M)
  let ρc : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
    fun ξ ↦ chartVolumeDensity (I := I) p ((extChartAt I p).symm (L.symm ξ))
  let Vc : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
    fun ξ ↦ V ((extChartAt I p).symm (L.symm ξ))
  let fc : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
    fun ξ ↦ f ((extChartAt I p).symm (L.symm ξ))
  have hsymm_cd : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I ∞
      (fun ξ ↦ (extChartAt I p).symm (L.symm ξ)) (closedBall ξ₀ r) :=
    (contMDiffOn_extChartAt_symm p).comp L.symm.contDiff.contMDiff.contMDiffOn hcl_target
  have hρc_cd : ContDiffOn ℝ ∞ ρc (closedBall ξ₀ r) :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_chartVolumeDensity (I := I) p).comp hsymm_cd
      fun ξ hξ ↦ by
        have hs := (extChartAt I p).map_target (hcl_target hξ)
        simpa [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hs)
  have hVc_cd : ContDiffOn ℝ ∞ Vc (closedBall ξ₀ r) :=
    contMDiffOn_iff_contDiffOn.1 (V.contMDiff.comp_contMDiffOn hsymm_cd)
  have hfc_cd : ContDiffOn ℝ ∞ fc (closedBall ξ₀ r) :=
    contMDiffOn_iff_contDiffOn.1 (f.contMDiff.comp_contMDiffOn hsymm_cd)
  -- Chart preimage of `B` as an open neighborhood `U` of `p`.
  let U : Set M := chartOpen (I := I) p B
  obtain ⟨hU_open, hU_src, hU_img, hL_preimg⟩ :=
    chartOpen_props (I := I) p B (fun ξ hξ ↦ hcl_target (ball_subset_closedBall hξ))
  have hpU : p ∈ U :=
    ⟨mem_extChartAt_source p, ⟨ξ₀, mem_ball_self hr, L.symm_apply_apply _⟩⟩
  -- Value and smooth gradient of `TB` on `B`.
  have hTB_val : W1p.value (TB w) =ᵐ[volume.restrict (B : Set _)]
      fun ξ ↦ SobolevH1.toLp w ((extChartAt I p).symm (L.symm ξ)) :=
    (W1p.value_restrictL_ae hBΩ (T w)).trans
      (ae_restrict_of_ae_restrict_of_subset hBΩ (hT_val w))
  have hTB_grad (u0 : C^∞⟮I, M; ℝ⟯) :
      W1p.gradient (TB (SobolevH1.ofSmooth u0)) =ᵐ[volume.restrict (B : Set _)]
        ∇ (fun ξ ↦ u0 ((extChartAt I p).symm (L.symm ξ))) :=
    (W1p.gradient_restrictL_ae hBΩ (T (SobolevH1.ofSmooth u0))).trans
      (ae_restrict_of_ae_restrict_of_subset hBΩ (hT_smooth u0).2)
  have htest : ∀ φ : 𝓓(B, ℝ),
      energyFormH1 a 0 0 (TB w) (W1p.ofTestFunctionₗ volume B 2 φ) =
        ∫ ξ in B, (ρc ξ * fc ξ - (ρc ξ * Vc ξ) * W1p.value (TB w) ξ) * φ ξ :=
    fun φ ↦ chart_weak_test_eq V f w hw p B
      (fun ξ hξ ↦ hcl_target (ball_subset_closedBall hξ)) TB hTB_grad hTB_val ha_memLp φ
  -- Apply local smoothness on `B`!
  have hq_bdd : ∃ C : ℝ, ∀ ξ ∈ (B : Set _), ‖ρc ξ * Vc ξ‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall ξ₀ r).exists_bound_of_continuousOn
      (hρc_cd.continuousOn.mul hVc_cd.continuousOn)
    exact ⟨C, fun ξ hξ ↦ hC ξ (ball_subset_closedBall hξ)⟩
  have hg_memLp : MemLp (fun ξ ↦ ρc ξ * fc ξ) 2 (volume.restrict (B : Set _)) :=
    (hρc_cd.continuousOn.mul hfc_cd.continuousOn).memLp_restrict_of_subset_isCompact
      (isCompact_closedBall ξ₀ r) B.isOpen.measurableSet ball_subset_closedBall 2
  obtain ⟨gp, hgp_cd, hgp_ae⟩ :=
    PaperLib.Analysis.PDE.exists_contDiffOn_ae_eq_of_testFunction_potential ha_ell ha_cd_B ha_memLp
      ((hρc_cd.mul hVc_cd).mono ball_subset_closedBall)
      ((hρc_cd.mul hfc_cd).mono ball_subset_closedBall)
      hq_bdd hg_memLp (TB w) htest
  let up : M → ℝ := fun x ↦ gp (L (extChartAt I p x))
  have hup_cd : ContMDiffOn I 𝓘(ℝ) ∞ up U := by
    have hchart : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞
        (fun x ↦ L (extChartAt I p x)) U :=
      L.contDiff.contMDiff.comp_contMDiffOn ((contMDiffOn_extChartAt (I := I) (x := p)).mono hU_src)
    refine hgp_cd.contMDiffOn.comp hchart ?_
    intro x hx
    obtain ⟨ξ, hξ, hEq⟩ := hx.2
    change L (extChartAt I p x) ∈ (B : Set _)
    rw [← hEq, L.apply_symm_apply]
    exact hξ
  -- Transport the a.e. equality from `B` back to `U` via the Lebesgue integral.
  have hup_ae : SobolevH1.toLp w =ᵐ[(riemannianVolume I M).restrict U] up := by
    have hae_B : ∀ᵐ ξ ∂volume.restrict (B : Set _),
        |SobolevH1.toLp w ((extChartAt I p).symm (L.symm ξ)) - gp ξ| = 0 := by
      filter_upwards [hTB_val, hgp_ae] with ξ h1 h2
      rw [← h1, h2, sub_self, abs_zero]
    have hlint_zero :
        ∫⁻ x in U, ENNReal.ofReal |SobolevH1.toLp w x - up x|
          ∂riemannianVolume I M = 0 := by
      rw [setLIntegral_riemannianVolume_of_subset hU_src hU_open.measurableSet,
        hU_img, ← hL_preimg]
      have hmeasL : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
      have hchg :
          ∫⁻ ξ in (B : Set _),
            ENNReal.ofReal (ρc ξ) *
              ENNReal.ofReal |SobolevH1.toLp w ((extChartAt I p).symm (L.symm ξ)) -
                up ((extChartAt I p).symm (L.symm ξ))| ∂volume =
          ∫⁻ y in L ⁻¹' (B : Set _),
            ENNReal.ofReal (ρc (L y)) *
              ENNReal.ofReal |SobolevH1.toLp w ((extChartAt I p).symm (L.symm (L y))) -
                up ((extChartAt I p).symm (L.symm (L y)))| ∂(Module.finBasis ℝ E).addHaar := by
        rw [← map_addHaar_modelToEuclidean (E := E),
          Measure.restrict_map hmeasL.measurable B.isOpen.measurableSet,
          hmeasL.lintegral_map]
      have hcongr := setLIntegral_congr_fun (μ := (Module.finBasis ℝ E).addHaar)
        (B.isOpen.measurableSet.preimage hmeasL.measurable)
        (f := fun y ↦ ENNReal.ofReal (chartVolumeDensity (I := I) p ((extChartAt I p).symm y)) *
          ENNReal.ofReal |SobolevH1.toLp w ((extChartAt I p).symm y) -
            up ((extChartAt I p).symm y)|)
        (g := fun y ↦ ENNReal.ofReal (ρc (L y)) *
          ENNReal.ofReal |SobolevH1.toLp w ((extChartAt I p).symm (L.symm (L y))) -
            up ((extChartAt I p).symm (L.symm (L y)))|)
        fun y _ ↦ by simp [ρc]
      rw [hcongr, ← hchg]
      have hae0 : (fun ξ ↦ ENNReal.ofReal (ρc ξ) *
          ENNReal.ofReal |SobolevH1.toLp w ((extChartAt I p).symm (L.symm ξ)) -
            up ((extChartAt I p).symm (L.symm ξ))|) =ᵐ[volume.restrict (B : Set _)]
          fun _ ↦ 0 := by
        filter_upwards [hae_B, ae_restrict_mem B.isOpen.measurableSet] with ξ hξ hξB
        have ht : L.symm ξ ∈ (extChartAt I p).target :=
          hcl_target (ball_subset_closedBall hξB)
        have hup_eq : up ((extChartAt I p).symm (L.symm ξ)) = gp ξ := by
          dsimp only [up]
          rw [(extChartAt I p).right_inv ht, L.apply_symm_apply]
        rw [hup_eq, hξ, ENNReal.ofReal_zero, mul_zero]
      rw [lintegral_congr_ae hae0, lintegral_zero]
    have haemeas : AEMeasurable (fun x ↦ ENNReal.ofReal |SobolevH1.toLp w x - up x|)
        ((riemannianVolume I M).restrict U) := by
      have hw_am : AEMeasurable (fun x ↦ SobolevH1.toLp w x)
          ((riemannianVolume I M).restrict U) :=
        (Lp.aestronglyMeasurable (SobolevH1.toLp w)).aemeasurable.restrict
      have hup_am : AEMeasurable up ((riemannianVolume I M).restrict U) :=
        hup_cd.continuousOn.aemeasurable hU_open.measurableSet
      exact ((hw_am.sub hup_am).norm).ennreal_ofReal
    have hae0 := (lintegral_eq_zero_iff' haemeas).mp hlint_zero
    filter_upwards [hae0] with x hx
    have hle : |SobolevH1.toLp w x - up x| ≤ 0 := ENNReal.ofReal_eq_zero.mp hx
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
  exact ⟨U, hU_open, hpU, up, hup_cd, hup_ae⟩

/-- **Global smooth elliptic regularity on a closed smooth Riemannian manifold.**
If `w ∈ H¹(M)` solves `D(w, v) = ∫_M (f - V w) v dV` for all `v ∈ H¹(M)` with smooth `V, f`,
then `w` has a global smooth representative `u : C^∞⟮I, M; ℝ⟯` satisfying `-Δ u + V u = f`
classically at every point of `M`. -/
public theorem exists_smooth_of_weak_elliptic (V f : C^∞⟮I, M; ℝ⟯) (w : SobolevH1 I M)
    (hw : ∀ v : SobolevH1 I M,
      SobolevH1.dirichletForm w v =
        ∫ x, (f x - V x * SobolevH1.toLp w x) * SobolevH1.toLp v x ∂riemannianVolume I M) :
    ∃ u : C^∞⟮I, M; ℝ⟯,
      SobolevH1.toLp w =ᵐ[riemannianVolume I M] u ∧
        ∀ x : M, -laplaceBeltrami I u x + V x * u x = f x := by
  -- Step 1 & 2: Glue local smooth representatives globally.
  choose U hU_open hpU up hup_cd hup_ae using
    exists_local_smooth_of_weak_elliptic V f w hw
  have hagree : ∀ p q : M, ∀ x ∈ U p ∩ U q, up p x = up q x := by
    intro p q x hx
    have hV_open : IsOpen (U p ∩ U q) := (hU_open p).inter (hU_open q)
    have hae : up p =ᵐ[(riemannianVolume I M).restrict (U p ∩ U q)] up q := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left (hup_ae p),
        ae_restrict_of_ae_restrict_of_subset inter_subset_right (hup_ae q)] with y h1 h2
      exact h1.symm.trans h2
    by_contra hne
    have hcont : ContinuousOn (fun y ↦ |up p y - up q y|) (U p ∩ U q) :=
      continuous_abs.comp_continuousOn
        (((hup_cd p).continuousOn.mono inter_subset_left).sub
          ((hup_cd q).continuousOn.mono inter_subset_right))
    have hpos : 0 < |up p x - up q x| := abs_pos.mpr (sub_ne_zero.mpr hne)
    let W0 := (U p ∩ U q) ∩ (fun y ↦ |up p y - up q y|) ⁻¹' Ioi 0
    have hW0_open : IsOpen W0 := hcont.isOpen_inter_preimage hV_open isOpen_Ioi
    have hW0_ne : W0.Nonempty := ⟨x, hx, hpos⟩
    have hmeas_pos : 0 < riemannianVolume I M W0 := hW0_open.measure_pos _ hW0_ne
    have hae_W0 : ∀ᵐ y ∂(riemannianVolume I M).restrict W0, up p y = up q y :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left hae
    have hzero_W0 : riemannianVolume I M W0 = 0 := by
      have : ∀ᵐ y ∂(riemannianVolume I M).restrict W0, False := by
        filter_upwards [hae_W0, ae_restrict_mem hW0_open.measurableSet] with y hy hyW
        have hlt : 0 < |up p y - up q y| := hyW.2
        rw [hy, sub_self, abs_zero] at hlt
        exact lt_irrefl _ hlt
      rw [ae_iff] at this
      have hcompl : ({y : M | ¬False} : Set M) = univ := by ext y; simp
      rw [hcompl, Measure.restrict_apply_univ] at this
      exact this
    exact hmeas_pos.ne' hzero_W0
  let ufun : M → ℝ := fun x ↦ up x x
  have hufun_eq : ∀ p : M, ∀ x ∈ U p, ufun x = up p x :=
    fun p x hx ↦ hagree x p x ⟨hpU x, hx⟩
  have hu_cd : ContMDiff I 𝓘(ℝ) ∞ ufun := fun x ↦
    ((hup_cd x).contMDiffAt ((hU_open x).mem_nhds (hpU x))).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((hU_open x).mem_nhds (hpU x)) (hufun_eq x))
  let u : C^∞⟮I, M; ℝ⟯ := ⟨ufun, hu_cd⟩
  have hu_ae : SobolevH1.toLp w =ᵐ[riemannianVolume I M] u := by
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open
      fun x _ ↦ mem_iUnion.2 ⟨x, hpU x⟩
    have hpiece : ∀ p ∈ t,
        SobolevH1.toLp w =ᵐ[(riemannianVolume I M).restrict (U p)] u := fun p _ ↦ by
      filter_upwards [hup_ae p, ae_restrict_mem (hU_open p).measurableSet] with x hx hxU
      rw [hx, ← hufun_eq p x hxU]
      rfl
    have hmeas_zero : riemannianVolume I M {x | SobolevH1.toLp w x ≠ u x} = 0 := by
      have hsub : {x | SobolevH1.toLp w x ≠ u x} ⊆
          ⋃ p ∈ t, (U p ∩ {x | SobolevH1.toLp w x ≠ u x}) := by
        intro x hx
        obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (ht (mem_univ x))
        exact mem_iUnion₂.2 ⟨p, hp, hxp, hx⟩
      refine le_antisymm ((measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_))
        bot_le
      refine le_of_eq (Finset.sum_eq_zero fun p hp ↦ ?_)
      have h0 := ae_iff.1 (hpiece p hp)
      rw [Measure.restrict_apply' (hU_open p).measurableSet, inter_comm] at h0
      exact h0
    exact ae_iff.2 hmeas_zero
  -- Step 3: Classical PDE verification via Green's second identity.
  refine ⟨u, hu_ae, ?_⟩
  let rfun : M → ℝ := fun x ↦ -laplaceBeltrami I u x + V x * u x - f x
  have hr_cd : ContMDiff I 𝓘(ℝ) ∞ rfun := by
    have hΔu : ContMDiff I 𝓘(ℝ) ∞ (laplaceBeltrami I u) :=
      contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞)
        (by simp) (by simp) (u.contMDiff.of_le (by simp))
    exact (hΔu.neg.add (V.contMDiff.mul u.contMDiff)).sub f.contMDiff
  let rmap : C^∞⟮I, M; ℝ⟯ := ⟨rfun, hr_cd⟩
  have hint_zero :
      ∀ φ : C^∞⟮I, M; ℝ⟯, ∫ x, rfun x * φ x ∂riemannianVolume I M = 0 := by
    intro φ
    have h1 := hw (SobolevH1.ofSmooth φ)
    rw [SobolevH1.dirichletForm_ofSmooth_right] at h1
    have hL : ∫ x, SobolevH1.toLp w x * -laplaceBeltrami I φ x ∂riemannianVolume I M =
        ∫ x, (-laplaceBeltrami I u x) * φ x ∂riemannianVolume I M := by
      have hL1 : ∫ x, SobolevH1.toLp w x * -laplaceBeltrami I φ x ∂riemannianVolume I M =
          ∫ x, u x * -laplaceBeltrami I φ x ∂riemannianVolume I M :=
        integral_congr_ae (hu_ae.mono fun x hx ↦ by dsimp only; rw [hx])
      rw [hL1]
      simp_rw [mul_neg, neg_mul, integral_neg]
      congr 1
      exact integral_mul_laplaceBeltrami_right_eq_left (u.contMDiff.of_le (by simp))
        (HasCompactSupport.of_compactSpace _) (φ.contMDiff.of_le (by simp))
    have hR : ∫ x, (f x - V x * SobolevH1.toLp w x) * SobolevH1.toLp (SobolevH1.ofSmooth φ) x
          ∂riemannianVolume I M =
        ∫ x, (f x - V x * u x) * φ x ∂riemannianVolume I M := by
      refine integral_congr_ae ?_
      filter_upwards [hu_ae, SobolevH1.toLp_ofSmooth_ae_eq φ] with x hxw hxφ
      rw [hxw, hxφ]
    rw [hL, hR] at h1
    have hsub_eq : (fun x ↦ rfun x * φ x) =
        fun x ↦ (-laplaceBeltrami I u x) * φ x - (f x - V x * u x) * φ x := by
      funext x; dsimp [rfun]; ring
    have hintL : Integrable (fun x ↦ (-laplaceBeltrami I u x) * φ x)
        (riemannianVolume I M) := by
      have hcont : Continuous (fun x ↦ (-laplaceBeltrami I u x) * φ x) :=
        ((hr_cd.add (f.contMDiff.sub (V.contMDiff.mul u.contMDiff))).continuous.congr
          fun x ↦ by dsimp [rfun]; ring).mul (map_continuous φ)
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hintR : Integrable (fun x ↦ (f x - V x * u x) * φ x) (riemannianVolume I M) :=
      (((map_continuous f).sub ((map_continuous V).mul (map_continuous u))).mul
        (map_continuous φ)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [hsub_eq, integral_sub hintL hintR, h1, sub_self]
  have hr_sq : ∫ x, rfun x ^ 2 ∂riemannianVolume I M = 0 := by
    simpa only [sq, rmap, ContMDiffMap.coeFn_mk] using hint_zero rmap
  have hr_ae : (fun x ↦ rfun x ^ 2) =ᵐ[riemannianVolume I M] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _)
      ((hr_cd.continuous.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).mp hr_sq
  have hr_eq : (fun x ↦ rfun x ^ 2) = 0 :=
    ((hr_cd.continuous.pow 2).ae_eq_iff_eq _ continuous_zero).mp hr_ae
  intro x
  have h0 : rfun x = 0 := sq_eq_zero_iff.mp (congrFun hr_eq x)
  dsimp [rfun] at h0
  linarith

end GlobalRegularity

end PaperLib.Geometry.Riemannian

/-! ### Part 3: Maximum principle and smooth solver for `c Δ_{g_σ} u - V u = f` -/

namespace PaperLib.Geometry.Kahler

section KahlerSolvers

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M]

omit [T2Space M] in
/-- **Maximum-principle `C⁰` bound** for `c Δ_{g_σ} v - V v` with `V > 0`: if `0 ≤ c` and
`|c Δ_{g_σ} v x - V x * v x| ≤ K * V x` everywhere on compact `M`, then `|v x| ≤ K`. -/
public theorem abs_le_of_kahlerLaplacian_sub_mul {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahlerForm E) {c : ℝ} (hc : 0 ≤ c) {V : M → ℝ} (hV : ∀ x : M, 0 < V x)
    {v : M → ℝ} (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 v) {K : ℝ}
    (hK : ∀ x : M, |c * hσ.kahlerLaplacian v x - V x * v x| ≤ K * V x) (x : M) :
    |v x| ≤ K := by
  let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let g := hσ.toContMDiffRiemannianMetric
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
      (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have hΔ_eq (y : M) : hσ.kahlerLaplacian v y = laplaceBeltrami 𝓘(ℝ, E) v y :=
    hσ.kahlerLaplacian_eq_laplaceBeltrami v y
  obtain ⟨xmax, -, hxmax⟩ :=
    isCompact_univ.exists_isMaxOn ⟨x, mem_univ x⟩ hv.continuous.continuousOn
  obtain ⟨xmin, -, hxmin⟩ :=
    isCompact_univ.exists_isMinOn ⟨x, mem_univ x⟩ hv.continuous.continuousOn
  have hmax_Δ : laplaceBeltrami 𝓘(ℝ, E) v xmax ≤ 0 :=
    laplaceBeltrami_nonpos_of_isLocalMax hv.contMDiffAt (hxmax.isLocalMax univ_mem)
  have hmin_Δ : 0 ≤ laplaceBeltrami 𝓘(ℝ, E) v xmin :=
    laplaceBeltrami_nonneg_of_isLocalMin hv.contMDiffAt (hxmin.isLocalMin univ_mem)
  have hupper : v x ≤ K := by
    have h1 := (abs_le.mp (hK xmax)).1
    rw [hΔ_eq] at h1
    have hmul : V xmax * v xmax ≤ V xmax * K := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hc hmax_Δ]
    exact (hxmax (mem_univ x)).trans (le_of_mul_le_mul_left hmul (hV xmax))
  have hlower : -K ≤ v x := by
    have h1 := (abs_le.mp (hK xmin)).2
    rw [hΔ_eq] at h1
    have hmul : V xmin * (-K) ≤ V xmin * v xmin := by
      nlinarith [mul_nonneg hc hmin_Δ]
    exact (le_of_mul_le_mul_left hmul (hV xmin)).trans (hxmin (mem_univ x))
  exact abs_le.mpr ⟨hlower, hupper⟩

omit [T2Space M] in
/-- **Maximum-principle `C⁰` bound** for `c Δ_{g_σ} v - V v` with `0 < m ≤ V`: if `0 ≤ c` and
`|c Δ_{g_σ} v x - V x * v x| ≤ K` everywhere on compact `M`, then `|v x| ≤ K / m`. -/
public theorem abs_le_of_kahlerLaplacian_sub {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahlerForm E) {c : ℝ} (hc : 0 ≤ c) {V : M → ℝ} {m : ℝ} (hm : 0 < m)
    (hV : ∀ x : M, m ≤ V x) {v : M → ℝ} (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 v) {K : ℝ}
    (hK : ∀ x : M, |c * hσ.kahlerLaplacian v x - V x * v x| ≤ K) (x : M) :
    |v x| ≤ K / m := by
  refine abs_le_of_kahlerLaplacian_sub_mul hσ hc (fun y ↦ hm.trans_le (hV y)) hv (fun y ↦ ?_) x
  have hK_nonneg : 0 ≤ K := (abs_nonneg _).trans (hK y)
  calc |c * hσ.kahlerLaplacian v y - V y * v y|
      ≤ K := hK y
    _ = (K / m) * m := by field_simp [hm.ne']
    _ ≤ (K / m) * V y := mul_le_mul_of_nonneg_left (hV y) (div_nonneg hK_nonneg hm.le)

/-- **Global smooth solver for `c Δ_{g_σ} u - V u = f`** on a compact connected Kähler
manifold for any scalar `c > 0` and smooth positive potential `V > 0`. -/
public theorem existsUnique_smooth_kahlerLaplacian_sub_eq [ConnectedSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {c : ℝ} (hc : 0 < c) (V : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hV : ∀ x : M, 0 < V x)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    ∃! u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      ∀ x : M, c * hσ.kahlerLaplacian u x - V x * u x = f x := by
  let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  let g := hσ.toContMDiffRiemannianMetric
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
      (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  -- Solve `-Δ u + (c⁻¹ V) u = -c⁻¹ f` in `H¹(M)` via Lax–Milgram.
  let Vc : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun x ↦ c⁻¹ * V x, contMDiff_const.mul V.contMDiff⟩
  let fc : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun x ↦ (-c⁻¹) * f x, contMDiff_const.mul f.contMDiff⟩
  have hV_mem : MemLp (fun x : M ↦ Vc x) ∞ (riemannianVolume 𝓘(ℝ, E) M) := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      (map_continuous Vc).continuousOn
    exact memLp_top_of_bound (map_continuous Vc).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x ↦ hC x (mem_univ x))
  let Vlp : Lp ℝ ∞ (riemannianVolume 𝓘(ℝ, E) M) := hV_mem.toLp _
  have hV_ae : ∀ᵐ x ∂riemannianVolume 𝓘(ℝ, E) M, Vlp x = Vc x := hV_mem.coeFn_toLp
  have hV0 : ∀ᵐ x ∂riemannianVolume 𝓘(ℝ, E) M, 0 ≤ Vlp x :=
    hV_ae.mono fun x hx ↦ by
      rw [hx]
      exact mul_nonneg (inv_nonneg.mpr hc.le) (hV x).le
  have hvol_pos : 0 < (riemannianVolume 𝓘(ℝ, E) M).real univ := by
    have hpos : 0 < riemannianVolume 𝓘(ℝ, E) M univ :=
      isOpen_univ.measure_pos _ univ_nonempty
    exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ univ)
  have hV_int : 0 < ∫ x, Vlp x ∂riemannianVolume 𝓘(ℝ, E) M := by
    obtain ⟨xmin, -, hxmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty
      (map_continuous Vc).continuousOn
    have hmin_pos : 0 < Vc xmin := mul_pos (inv_pos.mpr hc) (hV xmin)
    have hconst_le : ∫ _ : M, Vc xmin ∂riemannianVolume 𝓘(ℝ, E) M ≤
        ∫ x, Vlp x ∂riemannianVolume 𝓘(ℝ, E) M := by
      refine integral_mono_ae (integrable_const (Vc xmin)) ((Lp.memLp Vlp).integrable le_top) ?_
      filter_upwards [hV_ae] with x hx
      rw [hx]
      exact hxmin (mem_univ x)
    have hconst_pos : 0 < ∫ _ : M, Vc xmin ∂riemannianVolume 𝓘(ℝ, E) M := by
      rw [integral_const, smul_eq_mul]
      exact mul_pos hvol_pos hmin_pos
    exact hconst_pos.trans_le hconst_le
  let flp : Lp ℝ 2 (riemannianVolume 𝓘(ℝ, E) M) :=
    ContinuousMap.toLp 2 (riemannianVolume 𝓘(ℝ, E) M) ℝ (fc : C(M, ℝ))
  have hflp_ae : flp =ᵐ[riemannianVolume 𝓘(ℝ, E) M] fc :=
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) _ _
  obtain ⟨w, hw, -⟩ :=
    SobolevH1.existsUnique_dirichletForm_add_potentialForm_eq
      (I := 𝓘(ℝ, E)) (M := M) hV0 hV_int flp
  have hw' : ∀ v : SobolevH1 𝓘(ℝ, E) M,
      SobolevH1.dirichletForm w v =
        ∫ x, (fc x - Vc x * SobolevH1.toLp w x) * SobolevH1.toLp v x
          ∂riemannianVolume 𝓘(ℝ, E) M := by
    intro v
    have hv := hw v
    rw [SobolevH1.potentialForm_apply] at hv
    have hint1 :
        Integrable (fun x ↦ flp x * SobolevH1.toLp v x) (riemannianVolume 𝓘(ℝ, E) M) := by
      simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
        L2.integrable_inner (𝕜 := ℝ) flp (SobolevH1.toLp v)
    have hint2 : Integrable (fun x ↦ Vlp x * SobolevH1.toLp w x * SobolevH1.toLp v x)
        (riemannianVolume 𝓘(ℝ, E) M) := by
      have hVw : MemLp (fun x ↦ Vlp x * SobolevH1.toLp w x) 2 (riemannianVolume 𝓘(ℝ, E) M) :=
        (Lp.memLp Vlp).fun_mul (Lp.memLp (SobolevH1.toLp w))
      have := L2.integrable_inner (𝕜 := ℝ) (hVw.toLp _) (SobolevH1.toLp v)
      refine this.congr ?_
      filter_upwards [hVw.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial]
      ring
    have hsub : SobolevH1.dirichletForm w v =
        ∫ x, (flp x * SobolevH1.toLp v x - Vlp x * SobolevH1.toLp w x * SobolevH1.toLp v x)
          ∂riemannianVolume 𝓘(ℝ, E) M := by
      rw [integral_sub hint1 hint2]
      linarith
    rw [hsub]
    refine integral_congr_ae ?_
    filter_upwards [hflp_ae, hV_ae] with x hfx hVx
    rw [hfx, hVx]
    ring
  obtain ⟨u, -, hu_eq⟩ :=
    PaperLib.Geometry.Riemannian.exists_smooth_of_weak_elliptic (I := 𝓘(ℝ, E)) Vc fc w hw'
  refine ⟨u, fun x ↦ ?_, fun u' hu' ↦ ?_⟩
  · have hx := hu_eq x
    rw [← hσ.kahlerLaplacian_eq_laplaceBeltrami u x] at hx
    dsimp only [Vc, fc, ContMDiffMap.coeFn_mk] at hx
    have hmul := congrArg (fun t ↦ -c * t) hx
    have hc_ne : c ≠ 0 := hc.ne'
    calc c * hσ.kahlerLaplacian u x - V x * u x
        = -c * (-hσ.kahlerLaplacian u x + c⁻¹ * V x * u x) := by
          field_simp [hc_ne]; ring
      _ = -c * (-c⁻¹ * f x) := hmul
      _ = f x := by field_simp [hc_ne]
  · ext x
    have hdiff : ∀ y : M,
        |c * hσ.kahlerLaplacian (fun z ↦ u' z - u z) y - V y * (u' y - u y)| ≤ 0 * V y := by
      intro y
      have hlin : hσ.kahlerLaplacian (fun z ↦ u' z - u z) y =
          hσ.kahlerLaplacian u' y - hσ.kahlerLaplacian u y := by
        rw [hσ.kahlerLaplacian_eq_laplaceBeltrami, hσ.kahlerLaplacian_eq_laplaceBeltrami,
          hσ.kahlerLaplacian_eq_laplaceBeltrami]
        exact laplaceBeltrami_sub 𝓘(ℝ, E)
          (u'.contMDiff.of_le (by simp)) (u.contMDiff.of_le (by simp)) y
      have h1 := hu' y
      have h2 := hu_eq y
      rw [← hσ.kahlerLaplacian_eq_laplaceBeltrami u y] at h2
      dsimp only [Vc, fc, ContMDiffMap.coeFn_mk] at h2
      have h2' : c * hσ.kahlerLaplacian u y - V y * u y = f y := by
        have hc_ne : c ≠ 0 := hc.ne'
        have hmul := congrArg (fun t ↦ -c * t) h2
        calc c * hσ.kahlerLaplacian u y - V y * u y
            = -c * (-hσ.kahlerLaplacian u y + c⁻¹ * V y * u y) := by
              field_simp [hc_ne]; ring
          _ = -c * (-c⁻¹ * f y) := hmul
          _ = f y := by field_simp [hc_ne]
      rw [hlin]
      have hzero : c * (hσ.kahlerLaplacian u' y - hσ.kahlerLaplacian u y) -
          V y * (u' y - u y) = 0 := by
        linarith
      rw [hzero, abs_zero, zero_mul]
    have h0 := abs_le_of_kahlerLaplacian_sub_mul hσ hc.le hV
      ((u'.contMDiff.sub u.contMDiff).of_le (by simp)) hdiff x
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

end KahlerSolvers

end PaperLib.Geometry.Kahler
