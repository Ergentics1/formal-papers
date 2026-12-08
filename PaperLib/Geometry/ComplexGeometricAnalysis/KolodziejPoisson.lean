/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejMeasure
public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejPotential
public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejWirtinger
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import PaperLib.Geometry.ComplexGeometricAnalysis.SlopeStability.HermitianEinstein
import TauCeti.Analysis.PDE.Ellipticity.Basic
import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.PDE.Regularity.Smooth
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.Riemannian.CriticalHessian
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Harmonic
import TauCeti.Geometry.Manifold.Riemannian.Poisson
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Chart
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame

/-! # Smooth Poisson Solvability and Kähler–Laplacian Bridge
Under standard Lean axioms, elliptic regularity and Kähler–Laplacian foundations for the
linearized complex Monge–Ampère operator on compact Kähler manifolds:
1. **Smooth Riemannian Poisson solvability** (`existsUnique_smooth_laplaceBeltrami_eq`): on a
   compact connected Hausdorff smooth boundaryless Riemannian manifold `(M, g)`, every smooth
   zero-mean function `f` admits a unique smooth zero-mean solution `u` of `Δ_g u = f`.
2. **Kähler Laplacian and Hermitian matrix bridge** (`kahlerLaplacian`, `kahlerHermMat`,
   `existsUnique_smooth_kahlerLaplacian_eq`, `kahlerLaplacian_eq_two_mul_trace_leviMat`): for any
   `C²` function `u` on a Kähler manifold `(M, τ)`, the Riemannian Laplace–Beltrami operator of
   `g_τ` satisfies `Δ_τ u(x) = 2 Re tr(H_τ(z)⁻¹ leviMat(u ∘ chart⁻¹ ∘ e)(z))` in every holomorphic
   chart, with zero first-order drift. -/

@[expose] public section
noncomputable section

open Bundle FiberBundle Filter MeasureTheory Metric Module Riemannian.Tensor Set
open TauCeti.Manifold TauCeti.PDE TauCeti.YauCalc TopologicalSpace VectorField
open scoped ComplexOrder ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold Matrix
  NNReal Topology TauCeti.ComplexManifold

namespace TauCeti

/-! ### Part 1: Coordinate identifications and smooth Riemannian Poisson solvability -/

section RiemannianPoisson
/-- Canonical real continuous linear equivalence from a finite-dimensional real normed space `E`
to `EuclideanSpace ℝ (Fin (Module.finrank ℝ E))` sending `Module.finBasis ℝ E i` to the `i`-th
standard basis vector. -/
def coordEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  ((Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv).trans
    (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm.toContinuousLinearEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
/-- Evaluating `(coordEquiv E).symm` on the `i`-th standard unit vector yields
`Module.finBasis ℝ E i`. -/
@[simp]
theorem coordEquiv_symm_single (i : Fin (Module.finrank ℝ E)) :
    (coordEquiv E).symm (EuclideanSpace.single i 1) = Module.finBasis ℝ E i := by
  classical
  change (Module.finBasis ℝ E).equivFun.symm (Pi.single i (1 : ℝ)) = Module.finBasis ℝ E i
  rw [Basis.equivFun_symm_apply]; simp [Pi.single_apply]
/-- Evaluating `coordEquiv E` on `Module.finBasis ℝ E i` yields the `i`-th standard unit vector. -/
@[simp]
theorem coordEquiv_finBasis (i : Fin (Module.finrank ℝ E)) :
    coordEquiv E (Module.finBasis ℝ E i) = EuclideanSpace.single i 1 := by
  rw [← coordEquiv_symm_single, ContinuousLinearEquiv.apply_symm_apply]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
/-- In a preferred chart, the inner product of two Riemannian gradients is given by the inverse
chart Gram matrix applied to their chart-frame directional derivatives. -/
theorem inner_mgradient_eq_chartInvGramMatrix [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (α : M) {y : M} (hy : y ∈ (chartAt H α).source) (u φ : M → ℝ) :
    inner ℝ (mgradient I u y) (mgradient I φ y) =
      ∑ i, ∑ j, chartInvGramMatrix (I := I) α y i j *
        mvfderiv I φ y (chartLocalFrame (I := I) α i y) *
        mvfderiv I u y (chartLocalFrame (I := I) α j y) := by
  have hsym : (chartInvGramMatrix (I := I) α y).IsSymm := by
    have hg : (chartGramMatrix (I := I) α y).IsSymm := by
      ext a b; simp [chartGramMatrix_apply, real_inner_comm]
    rw [chartInvGramMatrix_def, Matrix.IsSymm, Matrix.transpose_nonsing_inv, hg.eq]
  have hdual (i j : Fin (Module.finrank ℝ E)) :
      inner ℝ (chartDualFrame (I := I) α i y) (chartDualFrame (I := I) α j y) =
        chartInvGramMatrix (I := I) α y i j := by
    rw [chartDualFrame_apply (I := I) α j y, inner_sum]
    simp only [real_inner_smul_right, inner_chartDualFrame (I := I) α hy, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact hsym.apply i j
  conv_lhs => rw [← (sum_inner_chartDualFrame_smul (I := I) α hy (mgradient I u y)).2,
    ← (sum_inner_chartDualFrame_smul (I := I) α hy (mgradient I φ y)).2]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    inner_mgradient_right, hdual]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [hsym.apply i j]; ring

/-- Pushing forward a compactly supported test function on a coordinate open set `B` in
`EuclideanSpace ℝ (Fin d)` along `extChartAt I p` and `coordEquiv E` yields a smooth function
on `M`. -/
private def pushforwardTestFunction [T2Space M] [IsManifold I ∞ M]
    (p : M) (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hB : MapsTo (coordEquiv E).symm (B : Set _) (extChartAt I p).target)
    (ψ : 𝓓(B, ℝ)) : C^∞⟮I, M; ℝ⟯ := by
  refine ⟨(extChartAt I p).source.indicator
    (fun x ↦ ψ (coordEquiv E (extChartAt I p x))), fun x ↦ ?_⟩
  by_cases hx : x ∈ (extChartAt I p).source
  · have hx' : x ∈ (chartAt H p).source := by rwa [extChartAt_source] at hx
    exact (((ψ.contDiff.comp (coordEquiv E).contDiff).contMDiff.contMDiffAt).comp x
      (contMDiffAt_extChartAt' hx')).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isOpen_extChartAt_source p).mem_nhds hx)
          fun y hy ↦ indicator_of_mem hy _)
  · let K : Set M := (extChartAt I p).symm '' ((coordEquiv E).symm '' tsupport ψ)
    have hK_t : (coordEquiv E).symm '' tsupport ψ ⊆ (extChartAt I p).target :=
      (image_mono ψ.tsupport_subset).trans hB.image_subset
    have hK_c : IsCompact K := (ψ.hasCompactSupport.image
      (coordEquiv E).symm.continuous).image_of_continuousOn
      ((continuousOn_extChartAt_symm p).mono hK_t)
    have hK_s : K ⊆ (extChartAt I p).source := by
      rintro _ ⟨z, hz, rfl⟩; exact (extChartAt I p).map_target (hK_t hz)
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (Filter.eventually_of_mem
      (hK_c.isClosed.isOpen_compl.mem_nhds (fun h ↦ hx (hK_s h))) fun y hy ↦ ?_)
    by_cases hys : y ∈ (extChartAt I p).source
    · rw [indicator_of_mem hys]; by_contra hne
      exact hy ⟨extChartAt I p y, ⟨coordEquiv E (extChartAt I p y), subset_tsupport _ hne,
        (coordEquiv E).symm_apply_apply _⟩, (extChartAt I p).left_inv hys⟩
    · exact indicator_of_notMem hys _

private theorem pushforwardTestFunction_apply_mem [T2Space M] [IsManifold I ∞ M]
    (p : M) (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hB : MapsTo (coordEquiv E).symm (B : Set _) (extChartAt I p).target)
    (ψ : 𝓓(B, ℝ)) {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hz : z ∈ (B : Set _)) :
    pushforwardTestFunction p B hB ψ ((extChartAt I p).symm ((coordEquiv E).symm z)) = ψ z := by
  change (extChartAt I p).source.indicator (fun x ↦ ψ (coordEquiv E (extChartAt I p x))) _ = _
  rw [indicator_of_mem ((extChartAt I p).map_target (hB hz)), (extChartAt I p).right_inv (hB hz),
    (coordEquiv E).apply_symm_apply]
private theorem tsupport_pushforwardTestFunction_subset [T2Space M] [IsManifold I ∞ M]
    (p : M) (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hB : MapsTo (coordEquiv E).symm (B : Set _) (extChartAt I p).target) (ψ : 𝓓(B, ℝ)) :
    tsupport (pushforwardTestFunction p B hB ψ) ⊆
      (extChartAt I p).source ∩ extChartAt I p ⁻¹' ((coordEquiv E).symm '' (B : Set _)) := by
  let K : Set M := (extChartAt I p).symm '' ((coordEquiv E).symm '' tsupport ψ)
  have hKt : (coordEquiv E).symm '' tsupport ψ ⊆ (extChartAt I p).target :=
    (image_mono ψ.tsupport_subset).trans hB.image_subset
  have hKc : IsClosed K := ((ψ.hasCompactSupport.image
    (coordEquiv E).symm.continuous).image_of_continuousOn
    ((continuousOn_extChartAt_symm p).mono hKt)).isClosed
  have hsubK : Function.support (pushforwardTestFunction p B hB ψ) ⊆ K := fun y hy ↦ by
    change (extChartAt I p).source.indicator
      (fun x ↦ ψ (coordEquiv E (extChartAt I p x))) y ≠ 0 at hy
    have hys : y ∈ (extChartAt I p).source := by by_contra hns; exact hy (indicator_of_notMem hns _)
    rw [indicator_of_mem hys] at hy
    exact ⟨extChartAt I p y, ⟨coordEquiv E (extChartAt I p y), subset_tsupport _ hy,
      (coordEquiv E).symm_apply_apply _⟩, (extChartAt I p).left_inv hys⟩
  refine (closure_minimal hsubK hKc).trans ?_
  rintro _ ⟨w, ⟨z, hz, rfl⟩, rfl⟩
  exact ⟨(extChartAt I p).map_target (hB (ψ.tsupport_subset hz)), by
    rw [mem_preimage, (extChartAt I p).right_inv (hB (ψ.tsupport_subset hz))]
    exact ⟨z, ψ.tsupport_subset hz, rfl⟩⟩

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- Transport a chart Bochner integral over `(extChartAt I p).source ∩ extChartAt I p ⁻¹' (L⁻¹ B)`
to `volume` on `B ⊆ EuclideanSpace ℝ (Fin d)` up to the Haar proportionality constant `cH`. -/
private theorem mul_integral_riemannianVolume_eq_coord
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (p : M) (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hB : MapsTo (coordEquiv E).symm (B : Set _) (extChartAt I p).target)
    {cH : ℝ≥0}
    (hcH : (volume.map (coordEquiv E).symm : Measure E) = cH • (Module.finBasis ℝ E).addHaar)
    {g : M → ℝ} (hg_cont : Continuous g)
    (hg_supp : Function.support g ⊆
      (extChartAt I p).source ∩ extChartAt I p ⁻¹' ((coordEquiv E).symm '' (B : Set _))) :
    (cH : ℝ) * ∫ x, g x ∂riemannianVolume I M =
      ∫ z in (B : Set _),
        chartVolumeDensity (I := I) p ((extChartAt I p).symm ((coordEquiv E).symm z)) *
          g ((extChartAt I p).symm ((coordEquiv E).symm z)) ∂volume := by
  have : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using ‹IsManifold I ∞ M›
  let L := coordEquiv E
  let sM := (extChartAt I p).source ∩ extChartAt I p ⁻¹' (L.symm '' (B : Set _))
  have hsM_open : IsOpen sM := isOpen_extChartAt_preimage' p (L.symm.isOpenMap _ B.isOpen)
  have hsM_sub : sM ⊆ (chartAt H p).source := by
    rw [← extChartAt_source (I := I)]; exact inter_subset_left
  have hsM_img : extChartAt I p '' sM = L.symm '' (B : Set _) := by
    rw [PartialEquiv.image_source_inter_eq',
      PartialEquiv.target_inter_inv_preimage_preimage, inter_eq_right.mpr hB.image_subset]
  have hres : (volume.map L.symm).restrict (L.symm '' (B : Set _)) =
      (volume.restrict (B : Set _)).map L.symm := by
    rw [Measure.restrict_map L.symm.continuous.measurable
      (L.symm.isOpenMap _ B.isOpen).measurableSet, L.symm.injective.preimage_image]
  have hsm : (volume.map L.symm).restrict (L.symm '' (B : Set _)) =
      cH • ((Module.finBasis ℝ E).addHaar.restrict (L.symm '' (B : Set _))) := by
    rw [hcH, Measure.restrict_smul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := sM)
      (fun x hx ↦ by_contra fun h ↦ hx (hg_supp h)),
    setIntegral_riemannianVolume_of_subset hsM_sub hsM_open.measurableSet, hsM_img]
  have h_aesm : AEStronglyMeasurable
      (fun y ↦ chartVolumeDensity (I := I) p ((extChartAt I p).symm y) •
        g ((extChartAt I p).symm y)) ((volume.restrict (B : Set _)).map L.symm) := by
    rw [← hres]
    refine ContinuousOn.aestronglyMeasurable ?_ (L.symm.isOpenMap _ B.isOpen).measurableSet
    have hsub_b : MapsTo (extChartAt I p).symm (L.symm '' (B : Set _))
        (trivializationAt E (TangentSpace I) p).baseSet := fun z hz ↦ by
      rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)]
      exact (extChartAt I p).map_target (hB.image_subset hz)
    exact ((contMDiffOn_chartVolumeDensity (I := I) (n := (∞ : ℕ∞ω)) p).continuousOn.comp
      ((continuousOn_extChartAt_symm p).mono hB.image_subset) hsub_b).smul
      (hg_cont.continuousOn.comp ((continuousOn_extChartAt_symm p).mono hB.image_subset)
        (mapsTo_univ _ _))
  calc (cH : ℝ) * ∫ z in L.symm '' (B : Set _), _ ∂(Module.finBasis ℝ E).addHaar
      = ∫ z, _ ∂(cH • ((Module.finBasis ℝ E).addHaar.restrict (L.symm '' (B : Set _)))) := by
        rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
    _ = ∫ z, _ ∂((volume.restrict (B : Set _)).map L.symm) := by rw [← hsm, hres]
    _ = ∫ z in (B : Set _),
          chartVolumeDensity (I := I) p ((extChartAt I p).symm (L.symm z)) •
            g ((extChartAt I p).symm (L.symm z)) ∂volume :=
        integral_map L.symm.continuous.measurable.aemeasurable h_aesm
    _ = _ := by simp only [smul_eq_mul]; rfl

/-- Coordinate-chart elliptic coefficient matrix `ρ(z) • G(z)⁻¹` in `EuclideanSpace ℝ (Fin d)`. -/
private def chartCoeffMatrix [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (p : M) (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  chartVolumeDensity (I := I) p ((extChartAt I p).symm ((coordEquiv E).symm z)) •
    chartInvGramMatrix (I := I) p ((extChartAt I p).symm ((coordEquiv E).symm z))

/-- Any entrywise-continuous positive-definite matrix field on a compact set `K ⊆ ℝ^d` is
uniformly elliptic on `K`. -/
private theorem exists_uniformlyEllipticOn_of_continuousOn_posDef {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (ha_ij : ∀ i j, ContinuousOn (fun z ↦ a z i j) K)
    (hpd : ∀ z ∈ K, (a z).PosDef) :
    ∃ lam Lam : ℝ, UniformlyEllipticOn K a lam Lam := by
  have hsum_cont : ∀ (s : Finset (Fin d)) {t : Set (EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))} (F : Fin d → EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ i ∈ s, ContinuousOn (F i) t) → ContinuousOn (fun x ↦ ∑ i ∈ s, F i x) t := by
    intro s t F hF
    induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert x s hx ih =>
      have h1 := (hF x (Finset.mem_insert_self x s)).add
        (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
      exact h1.congr fun q _ ↦ by simp [Finset.sum_insert hx]
  by_cases hKne : K.Nonempty
  · by_cases hd : d = 0
    · refine ⟨1, 1, uniformlyEllipticOn_iff.mpr
        ⟨one_pos, le_rfl, fun _ _ ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩⟩
      · rw [show ξ = 0 by ext i; exact Fin.elim0 (hd ▸ i)]; simp
      · rw [show ξ = 0 by ext i; exact Fin.elim0 (hd ▸ i)]; simp
    · let S : Set (EuclideanSpace ℝ (Fin d)) := sphere 0 1
      have hSne : S.Nonempty := ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hd⟩ 1, by simp [S]⟩
      let Q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
        fun q ↦ ∑ i, ∑ j, q.2 i * (a q.1 i j * q.2 j)
      have hQ_eq (z ξ : EuclideanSpace ℝ (Fin d)) : (a z).toQuadraticForm' ξ = Q (z, ξ) := by
        simp only [Q, Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
      have hcont_q : ContinuousOn Q (K ×ˢ S) :=
        hsum_cont Finset.univ _ fun i _ ↦ hsum_cont Finset.univ _ fun j _ ↦
          (((EuclideanSpace.proj i).continuous.comp continuous_snd).continuousOn).mul
            (((ha_ij i j).comp continuousOn_fst
              (fun (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
                (hq : q ∈ K ×ˢ S) ↦ hq.1)).mul
              (((EuclideanSpace.proj j).continuous.comp continuous_snd).continuousOn))
      obtain ⟨⟨z₀, ξ₀⟩, ⟨hz₀, hξ₀⟩, hmin⟩ :=
        (hK.prod (isCompact_sphere 0 1)).exists_isMinOn (hKne.prod hSne) hcont_q
      let lam : ℝ := Q (z₀, ξ₀)
      have hlam : 0 < lam := by
        have hne : (ξ₀ : Fin d → ℝ) ≠ 0 := fun h0 ↦ by
          have hξ0' : ξ₀ = 0 := by ext i; exact congrFun h0 i
          rw [mem_sphere_zero_iff_norm, hξ0', norm_zero] at hξ₀; norm_num at hξ₀
        have hpos := (hpd z₀ hz₀).dotProduct_mulVec_pos hne
        dsimp only [lam]; rw [← hQ_eq z₀ ξ₀, Matrix.toQuadraticForm'_apply]; simpa using hpos
      choose M hM using fun i j ↦ hK.exists_bound_of_continuousOn (ha_ij i j)
      let Lam : ℝ := max lam (∑ i, ∑ j, max (M i j) 0)
      refine ⟨lam, Lam, uniformlyEllipticOn_iff.mpr
        ⟨hlam, le_max_left _ _, fun z hz ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩⟩
      · by_cases hξ0 : ξ = 0
        · simp [hξ0, Matrix.toQuadraticForm'_apply]
        · have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
          let u : EuclideanSpace ℝ (Fin d) := ‖ξ‖⁻¹ • ξ
          have huS : u ∈ S := by
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
              inv_mul_cancel₀ hn.ne']
          have hle : lam ≤ Q (z, u) := hmin ⟨hz, huS⟩
          have hscale : (a z).toQuadraticForm' ξ = ‖ξ‖ ^ 2 * Q (z, u) := by
            rw [← hQ_eq z u]
            simp only [Matrix.toQuadraticForm'_apply, u, WithLp.ofLp_smul, Matrix.mulVec_smul,
              dotProduct_smul, smul_dotProduct, smul_eq_mul]
            field_simp [hn.ne']
          rw [hscale]; nlinarith [sq_nonneg ‖ξ‖]
      · calc |(η : Fin d → ℝ) ⬝ᵥ (a z *ᵥ (ξ : Fin d → ℝ))|
            = |∑ i, ∑ j, η i * (a z i j * ξ j)| := by
              simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          _ ≤ ∑ i, ∑ j, |η i * (a z i j * ξ j)| := (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ i, ∑ j, ‖η‖ * (max (M i j) 0 * ‖ξ‖) :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
                rw [abs_mul, abs_mul]
                have hηi : |η i| ≤ ‖η‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le η i
                have hξj : |ξ j| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
                have haij : |a z i j| ≤ max (M i j) 0 :=
                  (show |a z i j| ≤ M i j by simpa [Real.norm_eq_abs] using hM i j z hz).trans
                    (le_max_left _ _)
                gcongr
          _ = (∑ i, ∑ j, max (M i j) 0) * ‖η‖ * ‖ξ‖ := by
              simp only [← Finset.mul_sum, ← Finset.sum_mul]; ring
          _ ≤ Lam * ‖η‖ * ‖ξ‖ := by gcongr; exact le_max_right _ _
  · rw [not_nonempty_iff_eq_empty] at hKne
    exact ⟨1, 1, uniformlyEllipticOn_iff.mpr ⟨one_pos, le_rfl, fun _ hx ↦ (hKne ▸ hx).elim⟩⟩

/-- Directional derivative along `chartLocalFrame p k` equals the `k`-th coordinate of the
Euclidean gradient in `coordEquiv E` coordinates. -/
private theorem mvfderiv_chartLocalFrame_eq_gradient_coord
    [I.Boundaryless] [IsManifold I ∞ M] (p : M)
    {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (ht : (coordEquiv E).symm z ∈ (extChartAt I p).target)
    (g : C^∞⟮I, M; ℝ⟯) (k : Fin (Module.finrank ℝ E)) :
    mvfderiv I g ((extChartAt I p).symm ((coordEquiv E).symm z))
      (chartLocalFrame (I := I) p k ((extChartAt I p).symm ((coordEquiv E).symm z))) =
      (∇ (fun w ↦ g ((extChartAt I p).symm ((coordEquiv E).symm w))) z) k := by
  let L := coordEquiv E
  have hxs : (extChartAt I p).symm (L.symm z) ∈ (chartAt H p).source := by
    rw [← extChartAt_source (I := I)]; exact (extChartAt I p).map_target ht
  rw [mvfderiv_chartLocalFrame p hxs (g.contMDiff.mdifferentiableAt (by simp)) k,
    (extChartAt I p).right_inv ht]
  have hd : DifferentiableAt ℝ (g ∘ (extChartAt I p).symm) (L.symm z) :=
    ((contMDiffOn_iff_contDiffOn.mp
      (g.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm p))).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds ht)).differentiableAt (by simp)
  rw [← show fderiv ℝ (fun w ↦ g ((extChartAt I p).symm (L.symm w))) z (EuclideanSpace.single k 1) =
      fderiv ℝ (g ∘ (extChartAt I p).symm) (L.symm z) (Module.finBasis ℝ E k) from by
    change fderiv ℝ ((g ∘ (extChartAt I p).symm) ∘ L.symm) z (EuclideanSpace.single k 1) = _
    rw [fderiv_comp z hd L.symm.differentiableAt, ContinuousLinearMap.comp_apply,
      L.symm.fderiv, ContinuousLinearEquiv.coe_coe, coordEquiv_symm_single]]
  rw [show (∇ (fun w ↦ g ((extChartAt I p).symm (L.symm w))) z) k =
      inner ℝ (∇ (fun w ↦ g ((extChartAt I p).symm (L.symm w))) z) (EuclideanSpace.single k 1) by
        rw [EuclideanSpace.inner_single_right]; simp,
    gradient, InnerProductSpace.toDual_symm_apply]

/-- Smooth case of the coordinate Dirichlet-form identity against a pushed-forward test function. -/
private theorem dirichletForm_ofSmooth_pushforwardTestFunction_eq
    [I.Boundaryless] [CompactSpace M] [T2Space M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (p : M) (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hBt : MapsTo (coordEquiv E).symm (B : Set _) (extChartAt I p).target)
    {cH : ℝ≥0}
    (hcH : (volume.map (coordEquiv E).symm : Measure E) = cH • (Module.finBasis ℝ E).addHaar)
    (TB : SobolevH1 I M →L[ℝ] W1p volume B 2)
    (hTB_grad : ∀ u : C^∞⟮I, M; ℝ⟯,
      (W1p.gradient (TB (SobolevH1.ofSmooth u)) :
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
          EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) =ᵐ[volume.restrict (B : Set _)]
        ∇ (fun z ↦ u ((extChartAt I p).symm ((coordEquiv E).symm z))))
    (ψ : 𝓓(B, ℝ)) (u : C^∞⟮I, M; ℝ⟯) :
    (cH : ℝ) * SobolevH1.dirichletForm (SobolevH1.ofSmooth u)
        (SobolevH1.ofSmooth (pushforwardTestFunction p B hBt ψ)) =
      energyFormH1 (chartCoeffMatrix (I := I) p) 0 0
        (TB (SobolevH1.ofSmooth u)) (W1p.ofTestFunctionₗ volume B 2 ψ) := by
  let L := coordEquiv E
  let φ := pushforwardTestFunction p B hBt ψ
  let sM : Set M := (extChartAt I p).source ∩ extChartAt I p ⁻¹' (L.symm '' (B : Set _))
  rw [SobolevH1.dirichletForm_ofSmooth, energyFormH1_zero_zero_eq_setIntegral]
  have hsupp_g : Function.support (fun x ↦ inner ℝ (mgradient I u x) (mgradient I φ x)) ⊆ sM := by
    intro x hx; by_contra hns; apply hx
    have hφ0 : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp
      (fun h ↦ hns (tsupport_pushforwardTestFunction_subset p B hBt ψ h))
    have h0 : mgradient I φ x = 0 := by rw [mgradient_eq_zero_iff, hφ0.mvfderiv_eq, mvfderiv_zero]
    dsimp only; rw [h0, inner_zero_right]
  rw [mul_integral_riemannianVolume_eq_coord p B hBt hcH
    (continuous_inner_mgradient (I := I) (u.contMDiff.of_le (by simp))
      (φ.contMDiff.of_le (by simp))) hsupp_g]
  refine integral_congr_ae ?_
  have hgradψ : (W1p.gradient (W1p.ofTestFunctionₗ volume B 2 ψ) :
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) =ᵐ[volume.restrict (B : Set _)]
      ∇ (ψ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) := by
    rw [W1p.gradient_ofTestFunctionₗ]; exact gradientTestFunctionLp_apply_ae (mu := volume) 2 ψ
  filter_upwards [ae_restrict_mem B.isOpen.measurableSet, hTB_grad u, hgradψ] with z hz hgu hgψ
  rw [hgu, hgψ, matrixBilinearForm_apply]
  have ht : L.symm z ∈ (extChartAt I p).target := hBt hz
  have hxs : (extChartAt I p).symm (L.symm z) ∈ (chartAt H p).source := by
    rw [← extChartAt_source (I := I)]; exact (extChartAt I p).map_target ht
  rw [inner_mgradient_eq_chartInvGramMatrix p hxs u φ]
  have hψ_eq : (fun w ↦ φ ((extChartAt I p).symm ((coordEquiv E).symm w))) =ᶠ[𝓝 z] ψ :=
    Filter.eventually_of_mem (B.isOpen.mem_nhds hz) fun w hw ↦
      pushforwardTestFunction_apply_mem p B hBt ψ hw
  have hderiv_φ (k : Fin (Module.finrank ℝ E)) :
      mvfderiv I φ ((extChartAt I p).symm ((coordEquiv E).symm z))
        (chartLocalFrame (I := I) p k ((extChartAt I p).symm ((coordEquiv E).symm z))) =
        (∇ (ψ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) z) k := by
    rw [mvfderiv_chartLocalFrame_eq_gradient_coord p ht φ k]; simp only [gradient, hψ_eq.fderiv_eq]
  change chartVolumeDensity (I := I) p ((extChartAt I p).symm ((coordEquiv E).symm z)) *
      ∑ i, ∑ j,
        chartInvGramMatrix (I := I) p ((extChartAt I p).symm ((coordEquiv E).symm z)) i j *
        mvfderiv I φ ((extChartAt I p).symm ((coordEquiv E).symm z))
          (chartLocalFrame (I := I) p i ((extChartAt I p).symm ((coordEquiv E).symm z))) *
        mvfderiv I u ((extChartAt I p).symm ((coordEquiv E).symm z))
          (chartLocalFrame (I := I) p j ((extChartAt I p).symm ((coordEquiv E).symm z))) = _
  simp_rw [mvfderiv_chartLocalFrame_eq_gradient_coord p ht u, hderiv_φ]
  simp only [chartCoeffMatrix, dotProduct, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Coordinate expression of the Dirichlet form paired against a pushed-forward test function. -/
private theorem dirichletForm_pushforwardTestFunction_eq
    [I.Boundaryless] [CompactSpace M] [T2Space M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (p : M) (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hBt : MapsTo (coordEquiv E).symm (B : Set _) (extChartAt I p).target)
    {cH : ℝ≥0}
    (hcH : (volume.map (coordEquiv E).symm : Measure E) = cH • (Module.finBasis ℝ E).addHaar)
    (TB : SobolevH1 I M →L[ℝ] W1p volume B 2)
    (hTB_grad : ∀ u : C^∞⟮I, M; ℝ⟯,
      (W1p.gradient (TB (SobolevH1.ofSmooth u)) :
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
          EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) =ᵐ[volume.restrict (B : Set _)]
        ∇ (fun z ↦ u ((extChartAt I p).symm ((coordEquiv E).symm z))))
    (hcoeff : MemLp (fun z ↦ energyIntegrand (chartCoeffMatrix (I := I) p z) 0 0) ⊤
      (volume.restrict (B : Set _)))
    (ψ : 𝓓(B, ℝ)) (v : SobolevH1 I M) :
    (cH : ℝ) * SobolevH1.dirichletForm v (SobolevH1.ofSmooth (pushforwardTestFunction p B hBt ψ)) =
      energyFormH1 (chartCoeffMatrix (I := I) p) 0 0 (TB v) (W1p.ofTestFunctionₗ volume B 2 ψ) := by
  refine SobolevH1.induction_on v ?_
    (dirichletForm_ofSmooth_pushforwardTestFunction_eq p B hBt hcH TB hTB_grad ψ)
  refine isClosed_eq (continuous_const.mul (SobolevH1.dirichletForm.continuous₂.comp
    (continuous_id.prodMk continuous_const))) ?_
  exact ((energyFormH1L hcoeff).continuous₂.comp
    (TB.continuous.prodMk continuous_const)).congr fun v ↦ energyFormH1L_apply hcoeff _ _

/-- Transporting an a.e. identity from a coordinate ball `B` back to the chart open set on `M`. -/
private theorem ae_eq_of_coord_ae_eq
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (p : M) (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hBt : MapsTo (coordEquiv E).symm (B : Set _) (extChartAt I p).target)
    {cH : ℝ≥0} (hcH_ne : cH ≠ 0)
    (hcH : (volume.map (coordEquiv E).symm : Measure E) = cH • (Module.finBasis ℝ E).addHaar)
    {wFun g : M → ℝ} {gB : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    (hw_asm : AEStronglyMeasurable wFun (riemannianVolume I M))
    (hg_cont : ContinuousOn g ((extChartAt I p).source ∩
      extChartAt I p ⁻¹' ((coordEquiv E).symm '' (B : Set _))))
    (hgB_cont : ContinuousOn gB (B : Set _))
    (hg_eq : ∀ z ∈ (B : Set _), g ((extChartAt I p).symm ((coordEquiv E).symm z)) = gB z)
    (hw_asmB : AEStronglyMeasurable
      (fun z ↦ wFun ((extChartAt I p).symm ((coordEquiv E).symm z))) (volume.restrict (B : Set _)))
    (hwB_ae : (fun z ↦ wFun ((extChartAt I p).symm ((coordEquiv E).symm z)))
      =ᵐ[volume.restrict (B : Set _)] gB) :
    wFun =ᵐ[(riemannianVolume I M).restrict ((extChartAt I p).source ∩
      extChartAt I p ⁻¹' ((coordEquiv E).symm '' (B : Set _)))] g := by
  have : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using ‹IsManifold I ∞ M›
  set L := coordEquiv E
  set μM := riemannianVolume I M
  set sM : Set M := (extChartAt I p).source ∩ extChartAt I p ⁻¹' (L.symm '' (B : Set _))
  have hsM_open : IsOpen sM := isOpen_extChartAt_preimage' p (L.symm.isOpenMap _ B.isOpen)
  have hdiff_aem : AEMeasurable (fun x ↦ ‖wFun x - g x‖ₑ) (μM.restrict sM) :=
    ((hw_asm.mono_measure Measure.restrict_le_self).sub
      (hg_cont.aestronglyMeasurable hsM_open.measurableSet)).eNorm
  have hres_map : (volume.map L.symm).restrict (L.symm '' (B : Set _)) =
      (volume.restrict (B : Set _)).map L.symm := by
    rw [Measure.restrict_map L.symm.continuous.measurable
      (L.symm.isOpenMap _ B.isOpen).measurableSet, L.symm.injective.preimage_image]
  have hsm_map : (volume.map L.symm).restrict (L.symm '' (B : Set _)) =
      cH • ((Module.finBasis ℝ E).addHaar.restrict (L.symm '' (B : Set _))) := by
    rw [hcH, Measure.restrict_smul]
  have hρ_aemB : AEMeasurable (fun z ↦ ENNReal.ofReal
      (chartVolumeDensity (I := I) p ((extChartAt I p).symm (L.symm z))))
      (volume.restrict (B : Set _)) := by
    have hmap : MapsTo (fun z ↦ (extChartAt I p).symm (L.symm z)) (B : Set _)
        (trivializationAt E (TangentSpace I) p).baseSet := fun z hz ↦ by
      rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)]
      exact (extChartAt I p).map_target (hBt hz)
    have hρc : ContinuousOn
        (fun z ↦ chartVolumeDensity (I := I) p ((extChartAt I p).symm (L.symm z))) (B : Set _) :=
      (contMDiffOn_chartVolumeDensity (I := I) (n := (∞ : ℕ∞ω)) p).continuousOn.comp
        ((continuousOn_extChartAt_symm p).comp L.symm.continuous.continuousOn hBt) hmap
    exact (ENNReal.continuous_ofReal.comp_continuousOn hρc).aemeasurable B.isOpen.measurableSet
  have hcomp_m : AEMeasurable (fun z ↦ ‖wFun ((extChartAt I p).symm (L.symm z)) -
      g ((extChartAt I p).symm (L.symm z))‖ₑ) (volume.restrict (B : Set _)) :=
    ((hw_asmB.sub (hgB_cont.aestronglyMeasurable B.isOpen.measurableSet)).eNorm).congr
      (Filter.EventuallyEq.symm (by
        filter_upwards [ae_restrict_mem B.isOpen.measurableSet] with z hz; rw [hg_eq z hz]; rfl))
  have hlint_zero : ∫⁻ x in sM, ‖wFun x - g x‖ₑ ∂μM = 0 := by
    have hmul : (cH : ℝ≥0∞) * ∫⁻ x in sM, ‖wFun x - g x‖ₑ ∂μM = 0 := by
      rw [setLIntegral_riemannianVolume_inter_preimage p (L.symm.isOpenMap _ B.isOpen)
          hBt.image_subset]
      calc (cH : ℝ≥0∞) * ∫⁻ y in L.symm '' (B : Set _), _ ∂(Module.finBasis ℝ E).addHaar
          = ∫⁻ y, _ ∂(cH • ((Module.finBasis ℝ E).addHaar.restrict (L.symm '' (B : Set _)))) := by
            rw [lintegral_smul_measure]; rfl
        _ = ∫⁻ y, _ ∂((volume.restrict (B : Set _)).map L.symm) := by rw [← hsm_map, hres_map]
        _ = ∫⁻ z in (B : Set _),
              ENNReal.ofReal (chartVolumeDensity (I := I) p ((extChartAt I p).symm (L.symm z))) *
                ‖wFun ((extChartAt I p).symm (L.symm z)) -
                  g ((extChartAt I p).symm (L.symm z))‖ₑ ∂volume := by
            let he := L.symm.toHomeomorph.toMeasurableEquiv
            change ∫⁻ y, _ ∂((volume.restrict (B : Set _)).map he) = _
            exact lintegral_map_equiv _ he
        _ = 0 := (lintegral_eq_zero_iff' (hρ_aemB.mul hcomp_m)).mpr (by
            filter_upwards [ae_restrict_mem B.isOpen.measurableSet, hwB_ae] with z hz hzg
            simp only [Pi.mul_apply, Pi.zero_apply, hg_eq z hz, hzg, sub_self, eNorm_zero,
              mul_zero])
    exact (mul_eq_zero.mp hmul).resolve_left (ENNReal.coe_ne_zero.mpr hcH_ne)
  filter_upwards [(lintegral_eq_zero_iff' hdiff_aem).mp hlint_zero] with x hx
  exact sub_eq_zero.mp (eNorm_eq_zero.mp hx)

/-- Extend a weak divergence-form PDE identity from `𝓓(B, ℝ)` to all of `W1p0 volume B 2`. -/
private theorem weak_eq_w1p0_of_test_eq {d : ℕ}
    (B : Opens (EuclideanSpace ℝ (Fin d)))
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcoeff : MemLp (fun z ↦ energyIntegrand (a z) 0 0) ⊤ (volume.restrict (B : Set _)))
    (hF_L2 : MemLp F 2 (volume.restrict (B : Set _)))
    (u : W1p volume B 2)
    (htest : ∀ ψ : 𝓓(B, ℝ),
      energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume B 2 ψ) =
        ∫ z in (B : Set _), F z * W1p.value (W1p.ofTestFunctionₗ volume B 2 ψ) z)
    (v : W1p0 volume B 2) :
    energyFormH1 a 0 0 u (v : W1p volume B 2) =
      ∫ z in (B : Set _), F z * W1p.value (v : W1p volume B 2) z := by
  have hS_closed : IsClosed
      {v : W1p volume B 2 | energyFormH1 a 0 0 u v = ∫ z in (B : Set _), F z * W1p.value v z} := by
    refine isClosed_eq
      (((energyFormH1L hcoeff u).continuous).congr fun v ↦ energyFormH1L_apply hcoeff u v)
      (((innerSL ℝ (hF_L2.toLp F)).continuous.comp W1p.valueL.continuous).congr fun v ↦ ?_)
    simp only [Function.comp_apply, innerSL_apply_apply, W1p.valueL_apply]
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hF_L2.coeFn_toLp] with z hz; simp [hz, mul_comm]
  exact w1p0Submodule_subset_of_isClosed hS_closed htest v.2

/-- Local smoothness of a weak Poisson solution `w ∈ H¹(M)` around any point `p : M`. -/
private theorem exists_local_smooth_ae_eq_of_dirichletForm_eq
    [I.Boundaryless] [CompactSpace M] [T2Space M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {f : C^∞⟮I, M; ℝ⟯} {w : SobolevH1 I M}
    (hw : ∀ v : SobolevH1 I M,
      SobolevH1.dirichletForm w v = ∫ x, (-f x) * SobolevH1.toLp v x ∂riemannianVolume I M)
    (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ g : M → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ g U ∧
      (SobolevH1.toLp w : M → ℝ) =ᵐ[(riemannianVolume I M).restrict U] g := by
  have : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using ‹IsManifold I ∞ M›
  let L := coordEquiv E; let μM := riemannianVolume I M
  obtain ⟨Ω, hpΩ, hΩt, T, hT_sm, hT_w⟩ :=
    SobolevH1.exists_continuousLinearMap_w1p_extChartAt (I := I) (M := M)
      (F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) p L
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.mp Ω.isOpen (L (extChartAt I p p)) hpΩ
  let c₀ := L (extChartAt I p p)
  let B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := ⟨ball c₀ (r / 2), isOpen_ball⟩
  have hclB : closedBall c₀ (r / 2) ⊆ (Ω : Set _) :=
    (closedBall_subset_ball (half_lt_self hr)).trans hrΩ
  have hBΩ : B ≤ Ω := fun _ hz ↦ hclB (ball_subset_closedBall hz)
  have hBt : MapsTo L.symm (B : Set _) (extChartAt I p).target := hΩt.mono_left hBΩ
  let TB : SobolevH1 I M →L[ℝ] W1p volume B 2 := (W1p.restrictL hBΩ).comp T
  let F : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ := fun z ↦
    chartVolumeDensity (I := I) p ((extChartAt I p).symm (L.symm z)) *
      (-f ((extChartAt I p).symm (L.symm z)))
  have hΩ_map : MapsTo (fun z ↦ (extChartAt I p).symm (L.symm z)) (Ω : Set _)
      (trivializationAt E (TangentSpace I) p).baseSet := fun z hz ↦ by
    rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)]
    exact (extChartAt I p).map_target (hΩt hz)
  have hcomp_cd : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I ∞
      (fun z ↦ (extChartAt I p).symm (L.symm z)) (Ω : Set _) :=
    (contMDiffOn_extChartAt_symm p).comp L.symm.contDiff.contMDiff.contMDiffOn hΩt
  have hρ_cd : ContDiffOn ℝ ∞
      (fun z ↦ chartVolumeDensity (I := I) p ((extChartAt I p).symm (L.symm z))) (Ω : Set _) :=
    contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_chartVolumeDensity (I := I) (n := ∞) p).comp hcomp_cd hΩ_map)
  have ha_cd : ∀ i j, ContDiffOn ℝ ∞ (fun z ↦ chartCoeffMatrix (I := I) p z i j) (Ω : Set _) :=
    fun i j ↦ hρ_cd.mul (contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_chartInvGramMatrix_entry (I := I) (n := ∞) p i j).comp hcomp_cd hΩ_map))
  have hF_cd : ContDiffOn ℝ ∞ F (Ω : Set _) :=
    hρ_cd.mul (contMDiffOn_iff_contDiffOn.mp (f.contMDiff.neg.comp_contMDiffOn hcomp_cd))
  have ha_pd : ∀ z ∈ closedBall c₀ (r / 2), (chartCoeffMatrix (I := I) p z).PosDef := fun z hz ↦ by
    have hxs := hΩ_map (hclB hz)
    have hGinv : (chartInvGramMatrix (I := I) p ((extChartAt I p).symm (L.symm z))).PosDef := by
      rw [chartInvGramMatrix_def]; exact (posDef_chartGramMatrix (I := I) p hxs).inv
    exact hGinv.smul (chartVolumeDensity_pos p hxs)
  obtain ⟨lam, Lam, hell_cl⟩ := exists_uniformlyEllipticOn_of_continuousOn_posDef
    (isCompact_closedBall c₀ (r / 2)) (fun i j ↦ (ha_cd i j).continuousOn.mono hclB) ha_pd
  have hell : UniformlyEllipticOn (B : Set _) (chartCoeffMatrix (I := I) p) lam Lam :=
    hell_cl.mono_set ball_subset_closedBall
  have hcoeff : MemLp (fun z ↦ energyIntegrand (chartCoeffMatrix (I := I) p z) 0 0) ⊤
      (volume.restrict (B : Set _)) :=
    memLp_energyIntegrand_of_continuousOn
      ((isCompact_closedBall c₀ (r / 2)).of_isClosed_subset isClosed_closure
        closure_ball_subset_closedBall)
      (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
        (ha_cd i j).continuousOn.mono (closure_ball_subset_closedBall.trans hclB))
      continuousOn_const continuousOn_const
  let _ : (volume.map L.symm).IsAddHaarMeasure :=
    L.symm.toAddEquiv.isAddHaarMeasure_map volume L.symm.continuous L.continuous
  let cH : ℝ≥0 := (volume.map L.symm).addHaarScalarFactor (Module.finBasis ℝ E).addHaar
  have hcH_eq : (volume.map L.symm : Measure E) = cH • (Module.finBasis ℝ E).addHaar :=
    Measure.isAddLeftInvariant_eq_smul (volume.map L.symm) (Module.finBasis ℝ E).addHaar
  have hcH_ne : cH ≠ 0 :=
    (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (volume.map L.symm)
      (Module.finBasis ℝ E).addHaar).ne'
  have htest : ∀ ψ : 𝓓(B, ℝ),
      energyFormH1 (chartCoeffMatrix (I := I) p) 0 0 (TB w) (W1p.ofTestFunctionₗ volume B 2 ψ) =
        ∫ z in (B : Set _), F z * W1p.value (W1p.ofTestFunctionₗ volume B 2 ψ) z := fun ψ ↦ by
    let φ := pushforwardTestFunction p B hBt ψ
    have hD := dirichletForm_pushforwardTestFunction_eq p B hBt hcH_eq TB
      (fun u ↦ (W1p.gradient_restrictL_ae hBΩ (T (SobolevH1.ofSmooth u))).trans
        (ae_restrict_of_ae_restrict_of_subset hBΩ (hT_sm u).2)) hcoeff ψ w
    have hR : (cH : ℝ) * ∫ x, (-f x) * SobolevH1.toLp (SobolevH1.ofSmooth φ) x ∂μM =
        ∫ z in (B : Set _), F z * W1p.value (W1p.ofTestFunctionₗ volume B 2 ψ) z := by
      rw [show ∫ x, (-f x) * SobolevH1.toLp (SobolevH1.ofSmooth φ) x ∂μM = ∫ x, (-f x) * φ x ∂μM
            from integral_congr_ae ((SobolevH1.toLp_ofSmooth_ae_eq φ).mono fun x hx ↦ by
              dsimp only; rw [hx]),
        mul_integral_riemannianVolume_eq_coord p B hBt hcH_eq (g := fun x ↦ -f x * φ x)
          (f.contMDiff.continuous.neg.mul φ.contMDiff.continuous)
          (fun x hx ↦ tsupport_pushforwardTestFunction_subset p B hBt ψ
            (subset_tsupport _ (right_ne_zero_of_mul hx)))]
      have hvalψ : (W1p.value (W1p.ofTestFunctionₗ volume B 2 ψ) :
          EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) =ᵐ[volume.restrict (B : Set _)] ψ := by
        rw [W1p.value_ofTestFunctionₗ]; exact testFunctionLp_apply_ae (mu := volume) 2 ψ
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem B.isOpen.measurableSet, hvalψ] with z hz hψv
      rw [hψv, pushforwardTestFunction_apply_mem p B hBt ψ hz]; simp only [F]; ring
    rw [← hD, hw (SobolevH1.ofSmooth φ), hR]
  have hweak := weak_eq_w1p0_of_test_eq B hcoeff
    ((hF_cd.continuousOn.mono hclB).memLp_restrict_of_subset_isCompact
      (isCompact_closedBall c₀ (r / 2)) B.isOpen.measurableSet ball_subset_closedBall 2)
    (TB w) htest
  have hF_wkp : ∀ x ∈ (B : Set _),
      ∃ V : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))), x ∈ V ∧
      ∀ k, ∃ Fk : Wkp volume V 2 k,
        (Wkp.value k Fk : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ)
          =ᵐ[volume.restrict (V : Set _)] F := fun x hx ↦
    ⟨B, hx, fun k ↦ Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact k Ω.isOpen
      (hF_cd.of_le (WithTop.coe_le_coe.mpr le_top)) (isCompact_closedBall c₀ (r / 2))
      ball_subset_closedBall hclB⟩
  obtain ⟨gB, hgB_cd, hgB_ae⟩ := hell.exists_contDiffOn_ae_eq_of_contDiffOn
    (fun i j ↦ (ha_cd i j).mono hBΩ) contDiffOn_const contDiffOn_const hF_wkp hweak
  let sM : Set M := (extChartAt I p).source ∩ extChartAt I p ⁻¹' (L.symm '' (B : Set _))
  let g : M → ℝ := fun x ↦ gB (L (extChartAt I p x))
  have hg_cd : ContMDiffOn I 𝓘(ℝ) ∞ g sM := by
    refine hgB_cd.contMDiffOn.comp
      (L.contDiff.contMDiff.comp_contMDiffOn ((contMDiffOn_extChartAt (I := I) (x := p)).mono
        (fun x hx ↦ by rw [← extChartAt_source (I := I)]; exact hx.1))) fun x hx ↦ ?_
    obtain ⟨z, hz, heq⟩ := hx.2; rw [mem_preimage, ← heq, L.apply_symm_apply]; exact hz
  have hwB_ae : (fun z ↦ SobolevH1.toLp w ((extChartAt I p).symm (L.symm z)))
      =ᵐ[volume.restrict (B : Set _)] gB :=
    ((W1p.value_restrictL_ae hBΩ (T w)).trans
      (ae_restrict_of_ae_restrict_of_subset hBΩ (hT_w w))).symm.trans hgB_ae
  refine ⟨sM, isOpen_extChartAt_preimage' p (L.symm.isOpenMap _ B.isOpen),
    ⟨mem_extChartAt_source p, ⟨c₀, mem_ball_self (half_pos hr), L.symm_apply_apply _⟩⟩, g, hg_cd,
    ae_eq_of_coord_ae_eq p B hBt hcH_ne hcH_eq (Lp.aestronglyMeasurable _) hg_cd.continuousOn
      hgB_cd.continuousOn
      (fun z hz ↦ by
        dsimp only [g]; rw [(extChartAt I p).right_inv (hBt hz), L.apply_symm_apply])
      ((Lp.aestronglyMeasurable (W1p.value (TB w))).congr
        ((W1p.value_restrictL_ae hBΩ (T w)).trans
          (ae_restrict_of_ae_restrict_of_subset hBΩ (hT_w w)))) hwB_ae⟩

/-- **Smooth Riemannian Poisson solvability.** On a compact connected Hausdorff smooth boundaryless
Riemannian manifold `(M, g)`, every smooth zero-mean function `f` admits a unique smooth zero-mean
solution `u` of `Δ_g u = f`. -/
theorem existsUnique_smooth_laplaceBeltrami_eq
    [I.Boundaryless] [CompactSpace M] [ConnectedSpace M] [T2Space M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (f : C^∞⟮I, M; ℝ⟯) (hf : ∫ x, f x ∂riemannianVolume I M = 0) :
    ∃! u : C^∞⟮I, M; ℝ⟯,
      ∫ x, u x ∂riemannianVolume I M = 0 ∧ ∀ x, laplaceBeltrami I u x = f x := by
  classical
  let μM := riemannianVolume I M
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let negf_L2 : Lp ℝ 2 μM := ContinuousMap.toLp 2 μM ℝ (-f : C(M, ℝ))
  have hnegf_ae : (negf_L2 : M → ℝ) =ᵐ[μM] fun x ↦ -f x :=
    ContinuousMap.coeFn_toLp (μ := μM) (p := 2) (-f : C(M, ℝ))
  obtain ⟨w, ⟨hw0, hw_eq⟩, -⟩ := SobolevH1.existsUnique_dirichletForm_eq negf_L2
    (by rw [integral_congr_ae hnegf_ae, integral_neg, hf, neg_zero])
  have hw (v : SobolevH1 I M) :
      SobolevH1.dirichletForm w v = ∫ x, (-f x) * SobolevH1.toLp v x ∂μM :=
    (hw_eq v).trans (integral_congr_ae (hnegf_ae.mono fun x hx ↦ by dsimp only; rw [hx]))
  choose U hU_open hmemU g hg_cd hg_ae using
    fun p : M ↦ exists_local_smooth_ae_eq_of_dirichletForm_eq hw p
  have hglue (p q : M) {x : M} (hxp : x ∈ U p) (hxq : x ∈ U q) : g p x = g q x := by
    let V := U p ∩ U q
    have hV_open : IsOpen V := (hU_open p).inter (hU_open q)
    have hpq_ae : g p =ᵐ[μM.restrict V] g q := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (s := V) inter_subset_left (hg_ae p),
        ae_restrict_of_ae_restrict_of_subset (s := V) inter_subset_right (hg_ae q)] with y hp hq
      exact hp.symm.trans hq
    have hcont : ContinuousOn (fun y ↦ g p y - g q y) V :=
      ((hg_cd p).continuousOn.mono inter_subset_left).sub
        ((hg_cd q).continuousOn.mono inter_subset_right)
    by_contra hne
    have hW_pos : 0 < μM (V ∩ {y | g p y - g q y ≠ 0}) :=
      (hcont.isOpen_inter_preimage hV_open isOpen_ne).measure_pos μM
        ⟨x, ⟨hxp, hxq⟩, sub_ne_zero.mpr hne⟩
    have h1 : μM.restrict V {y | g p y ≠ g q y} = 0 := by
      simpa [Filter.EventuallyEq, ae_iff] using hpq_ae
    rw [Measure.restrict_apply' hV_open.measurableSet] at h1
    exact hW_pos.ne' (measure_mono_null (show V ∩ {y | g p y - g q y ≠ 0} ⊆
      {y | g p y ≠ g q y} ∩ V from fun y hy ↦ ⟨sub_ne_zero.mp hy.2, hy.1⟩) h1)
  let uFun : M → ℝ := fun x ↦ g x x
  have hu_eq_g (p : M) : EqOn uFun (g p) (U p) := fun x hx ↦ hglue x p (hmemU x) hx
  have hu_cd : ContMDiff I 𝓘(ℝ) ∞ uFun := fun p ↦
    ((hg_cd p).contMDiffAt ((hU_open p).mem_nhds (hmemU p))).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((hU_open p).mem_nhds (hmemU p)) fun x hx ↦ hu_eq_g p hx)
  let u : C^∞⟮I, M; ℝ⟯ := ⟨uFun, hu_cd⟩
  have hu_ae : (SobolevH1.toLp w : M → ℝ) =ᵐ[μM] u := by
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open
      (fun x _ ↦ mem_iUnion.mpr ⟨x, hmemU x⟩)
    have hnull (p : M) : μM (U p ∩ {x | SobolevH1.toLp w x ≠ u x}) = 0 := by
      have h1 : (SobolevH1.toLp w : M → ℝ) =ᵐ[μM.restrict (U p)] u := (hg_ae p).trans (by
        filter_upwards [ae_restrict_mem (hU_open p).measurableSet] with x hx
        exact (hu_eq_g p hx).symm)
      rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' (hU_open p).measurableSet] at h1
      simpa [inter_comm] using h1
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_)
      ((measure_biUnion_null_iff t.countable_toSet).mpr fun p _ ↦ hnull p)
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (ht (mem_univ x))
    exact mem_iUnion₂.mpr ⟨p, hp, hxp, hx⟩
  have hw_eq_u : w = SobolevH1.ofSmooth u :=
    SobolevH1.toLp_injective (Lp.ext (hu_ae.trans (SobolevH1.toLp_ofSmooth_ae_eq u).symm))
  have hu_mean : ∫ x, u x ∂μM = 0 := by rw [← integral_congr_ae hu_ae, hw0]
  have hΔu_cd : ContMDiff I 𝓘(ℝ) ∞ (laplaceBeltrami I u) :=
    contMDiff_laplaceBeltrami (I := I) (n := ∞) (m := ∞) (k := ∞) le_rfl le_rfl u.contMDiff
  have hu_pde : ∀ x, laplaceBeltrami I u x = f x := by
    let φ : C^∞⟮I, M; ℝ⟯ := ⟨fun x ↦ f x - laplaceBeltrami I u x, f.contMDiff.sub hΔu_cd⟩
    have hgreen := integral_mul_laplaceBeltrami (I := I) (φ.contMDiff.of_le (by simp))
      (HasCompactSupport.of_compactSpace φ) (u.contMDiff.of_le (by simp))
    have hpair : ∫ x, φ x * (-laplaceBeltrami I u x) ∂μM = ∫ x, (-f x) * φ x ∂μM := by
      have h1 : ∫ x, φ x * (-laplaceBeltrami I u x) ∂μM =
          SobolevH1.dirichletForm (SobolevH1.ofSmooth u) (SobolevH1.ofSmooth φ) := by
        rw [SobolevH1.dirichletForm_ofSmooth, show ∫ x, φ x * (-laplaceBeltrami I u x) ∂μM =
          -(∫ x, φ x * laplaceBeltrami I u x ∂μM) by simp_rw [mul_neg]; exact integral_neg _,
          hgreen, neg_neg]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ real_inner_comm _ _)
      rw [h1, ← hw_eq_u, hw (SobolevH1.ofSmooth φ)]
      exact integral_congr_ae ((SobolevH1.toLp_ofSmooth_ae_eq φ).mono fun x hx ↦ by
        dsimp only; rw [hx])
    have hsq_zero : ∫ x, (f x - laplaceBeltrami I u x) ^ 2 ∂μM = 0 := by
      have hi1 : Integrable (fun x ↦ φ x * (-laplaceBeltrami I u x)) μM :=
        (φ.contMDiff.continuous.mul hΔu_cd.continuous.neg).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun x ↦ (-f x) * φ x) μM :=
        (f.contMDiff.continuous.neg.mul φ.contMDiff.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [show (fun x ↦ (f x - laplaceBeltrami I u x) ^ 2) =
          fun x ↦ φ x * (-laplaceBeltrami I u x) - (-f x) * φ x by
            funext x; simp only [φ, ContMDiffMap.coeFn_mk]; ring,
        integral_sub hi1 hi2, hpair, sub_self]
    have hcont : Continuous (fun x ↦ (f x - laplaceBeltrami I u x) ^ 2) :=
      (f.contMDiff.continuous.sub hΔu_cd.continuous).pow 2
    have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _)
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hsq_zero
    intro x
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp
      (congrFun ((hcont.ae_eq_iff_eq _ continuous_zero).mp hae) x))).symm
  refine ⟨u, ⟨hu_mean, hu_pde⟩, fun v ⟨hv_mean, hv_pde⟩ ↦ ?_⟩
  have hdiff_harm : ∀ x, laplaceBeltrami I (v - u) x = 0 := fun x ↦ by
    change laplaceBeltrami I (⇑v - ⇑u) x = 0
    rw [laplaceBeltrami_sub I (v.contMDiff.of_le (by simp)) (u.contMDiff.of_le (by simp)) x,
      hv_pde x, hu_pde x, sub_self]
  ext x
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ y, v y - u y = c :=
    ⟨v x - u x, fun y ↦ apply_eq_of_laplaceBeltrami_eq_zero
      ((v.contMDiff.sub u.contMDiff).of_le (by simp)) hdiff_harm y x⟩
  have hvol_pos : 0 < μM.real univ :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos μM Set.univ_nonempty).ne' (measure_ne_top μM univ)
  have hint_c : ∫ y, (v y - u y) ∂μM = 0 := by
    have hvi : Integrable v μM :=
      v.contMDiff.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hui : Integrable u μM :=
      u.contMDiff.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_sub hvi hui, hv_mean, hu_mean, sub_self]
  have hc0 : c = 0 := (mul_eq_zero.mp (by
    calc c * μM.real univ = ∫ _ : M, c ∂μM := by rw [integral_const, smul_eq_mul, mul_comm]
      _ = ∫ y, (v y - u y) ∂μM :=
          integral_congr_ae (Filter.Eventually.of_forall fun y ↦ (hc y).symm)
      _ = 0 := hint_c)).resolve_right hvol_pos.ne'
  exact sub_eq_zero.mp ((hc x).trans hc0)

end RiemannianPoisson

/-! ### Part 2: Kähler Hermitian matrices, `kahlerLaplacian`, and Kähler Poisson solvability -/

section KahlerLaplacian

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Hermitian matrix of a real alternating `2`-form `α` on `E` in a complex frame
`e : (Fin n → ℂ) ≃L[ℂ] E`: `H i j = (1/2) (α(e_i, I e_j) + I α(e_i, e_j))`. -/
def kahlerHermMat {n : ℕ} (e : (Fin n → ℂ) ≃L[ℂ] E) (α : E [⋀^Fin 2]→L[ℝ] ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j ↦ (2 : ℂ)⁻¹ *
    ((α ![e (eVec i), Complex.I • e (eVec j)] : ℂ) +
      Complex.I * (α ![e (eVec i), e (eVec j)] : ℂ))

omit [FiniteDimensional ℂ E] in
private lemma alt_swap (α : E [⋀^Fin 2]→L[ℝ] ℝ) (a b : E) : α ![b, a] = -α ![a, b] := by
  have h := α.toAlternatingMap.map_perm ![a, b] (Equiv.swap (0 : Fin 2) 1)
  rw [show ![a, b] ∘ (Equiv.swap (0 : Fin 2) 1) = ![b, a] by ext i; fin_cases i <;> rfl,
    Equiv.Perm.sign_swap (by decide)] at h; simpa using h
omit [FiniteDimensional ℂ E] in
private lemma alt_neg_right (α : E [⋀^Fin 2]→L[ℝ] ℝ) (a b : E) : α ![a, -b] = -α ![a, b] := by
  have h := α.map_update_smul ![a, b] 1 (-1 : ℝ) b
  rw [show Function.update ![a, b] 1 ((-1 : ℝ) • b) = ![a, -b] by ext i; fin_cases i <;> simp,
    show Function.update ![a, b] 1 b = ![a, b] by ext i; fin_cases i <;> rfl] at h; simpa using h
omit [FiniteDimensional ℂ E] in
private lemma alt_I_symm {α : E [⋀^Fin 2]→L[ℝ] ℝ}
    (hinv : ∀ v w : E, α ![Complex.I • v, Complex.I • w] = α ![v, w]) (v w : E) :
    α ![v, Complex.I • w] = α ![w, Complex.I • v] := by
  have h1 := hinv w (Complex.I • v)
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, alt_neg_right] at h1
  linarith [alt_swap α v (Complex.I • w)]
/-- The coordinate expression of a Kähler form in a holomorphic chart is `I`-invariant. -/
theorem inChartAt_kahler_invariant {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E) (x₀ : M)
    {z : E} (hz : z ∈ (extChartAt 𝓘(ℂ, E) x₀).target) (a b : E) :
    RoughForm.inChartAt τ.1 x₀ z ![Complex.I • a, Complex.I • b] =
      RoughForm.inChartAt τ.1 x₀ z ![a, b] := by
  rw [RoughForm.inChartAt_apply, RoughForm.inChartAt_apply]
  let x := (extChartAt 𝓘(ℝ, E) x₀).symm z
  let u : TangentSpace 𝓘(ℝ, E) x :=
    mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) z a
  let v : TangentSpace 𝓘(ℝ, E) x :=
    mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) z b
  have h1 : (fun i : Fin 2 ↦ mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
      (range 𝓘(ℝ, E)) z (![Complex.I • a, Complex.I • b] i)) =
      ![SmoothAlmostComplexStructure.ofComplexManifold E M x u,
        SmoothAlmostComplexStructure.ofComplexManifold E M x v] := by
    ext k; fin_cases k <;> exact (mfderivWithin_extChartAt_symm_smul (x := x₀) ℝ (𝕜' := ℂ)
      hz Complex.I _).trans (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x _).symm
  have h2 : (fun i : Fin 2 ↦ mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
      (range 𝓘(ℝ, E)) z (![a, b] i)) = ![u, v] := by ext k; fin_cases k <;> rfl
  change τ.1 x _ = τ.1 x _; rw [h1, h2]
  simpa [SmoothBundleForm.eval₂_apply] using SmoothTwoForm.invariant_iff.mp hτ.invariant x u v

omit [FiniteDimensional ℂ E] in
/-- The Hermitian matrix of a `J`-invariant `2`-form is Hermitian. -/
theorem kahlerHermMat_isHermitian {n : ℕ} (e : (Fin n → ℂ) ≃L[ℂ] E) {α : E [⋀^Fin 2]→L[ℝ] ℝ}
    (hinv : ∀ v w : E, α ![Complex.I • v, Complex.I • w] = α ![v, w]) :
    (kahlerHermMat e α).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, kahlerHermMat, star_mul', star_add, star_inv₀,
    star_ofNat, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  rw [alt_swap α (e (eVec i)) (e (eVec j)), alt_I_symm hinv (e (eVec j)) (e (eVec i)),
    Complex.ofReal_neg]; ring

omit [FiniteDimensional ℂ E] in
/-- Sesquilinear evaluation identity:
`2 * (star u ⬝ᵥ (kahlerHermMat e α *ᵥ v)) = α(e u, I e v) + I α(e u, e v)`. -/
theorem kahlerHermMat_eval {n : ℕ} (e : (Fin n → ℂ) ≃L[ℂ] E) {α : E [⋀^Fin 2]→L[ℝ] ℝ}
    (hinv : ∀ v w : E, α ![Complex.I • v, Complex.I • w] = α ![v, w]) (u v : Fin n → ℂ) :
    2 * (star u ⬝ᵥ (kahlerHermMat e α *ᵥ v)) =
      (α ![e u, Complex.I • e v] : ℂ) + Complex.I * (α ![e u, e v] : ℂ) := by
  have hexp (z : Fin n → ℂ) :
      e z = ∑ i : Fin n, ((z i).re • e (eVec i) + (z i).im • (Complex.I • e (eVec i))) := by
    have hz : z = ∑ i : Fin n, ((z i).re • eVec i + (z i).im • (Complex.I • eVec i)) := by
      ext k
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, eVec_def, Pi.single_apply,
        smul_eq_mul, Complex.real_smul, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
      simp [Complex.re_add_im]
    conv_lhs => rw [hz]
    rw [map_sum]
    have hsm (r : ℝ) (x : Fin n → ℂ) : e (r • x) = r • e x :=
      map_smul (e.toContinuousLinearMap.restrictScalars ℝ) r x
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_add, hsm, hsm, map_smul]
  have hbilinR (a : E) (z : Fin n → ℂ) :
      (α ![a, e z] : ℂ) = ∑ j : Fin n, (((z j).re : ℂ) * (α ![a, e (eVec j)] : ℂ) +
        ((z j).im : ℂ) * (α ![a, Complex.I • e (eVec j)] : ℂ)) := by
    rw [hexp z]
    let fR : E →ₗ[ℝ] ℝ :=
      { toFun := fun b ↦ α ![a, b]
        map_add' := fun b₁ b₂ ↦ by
          simpa only [show Function.update ![a, b₁] 1 (b₁ + b₂) = ![a, b₁ + b₂] by
              ext k; fin_cases k <;> rfl,
            show Function.update ![a, b₁] 1 b₁ = ![a, b₁] by ext k; fin_cases k <;> rfl,
            show Function.update ![a, b₁] 1 b₂ = ![a, b₂] by ext k; fin_cases k <;> rfl] using
            α.map_update_add ![a, b₁] 1 b₁ b₂
        map_smul' := fun r b ↦ by
          simpa only [RingHom.id_apply,
            show Function.update ![a, b] 1 (r • b) = ![a, r • b] by ext k; fin_cases k <;> rfl,
            show Function.update ![a, b] 1 b = ![a, b] by ext k; fin_cases k <;> rfl] using
            α.map_update_smul ![a, b] 1 r b }
    change (fR (∑ j : Fin n, ((z j).re • e (eVec j) + (z j).im • (Complex.I • e (eVec j)))) : ℂ) = _
    rw [map_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_add, fR.map_smul, fR.map_smul, smul_eq_mul, smul_eq_mul]; push_cast; rfl
  have hbilinC (a : E) (z : Fin n → ℂ) :
      (α ![a, Complex.I • e z] : ℂ) + Complex.I * (α ![a, e z] : ℂ) =
        ∑ j : Fin n, z j * ((α ![a, Complex.I • e (eVec j)] : ℂ) +
          Complex.I * (α ![a, e (eVec j)] : ℂ)) := by
    rw [← map_smul e Complex.I z, hbilinR a (Complex.I • z), hbilinR a z, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.mul_im, zero_mul, one_mul, zero_sub, zero_add]
    have hz := (Complex.re_add_im (z j)).symm
    push_cast; rw [hz]; ring_nf; simp [Complex.I_sq]; ring
  have hbilinL (z : Fin n → ℂ) (b : E) :
      (α ![e z, Complex.I • b] : ℂ) + Complex.I * (α ![e z, b] : ℂ) =
        ∑ i : Fin n, star (z i) * ((α ![e (eVec i), Complex.I • b] : ℂ) +
          Complex.I * (α ![e (eVec i), b] : ℂ)) := by
    rw [alt_I_symm hinv (e z) b, alt_swap α b (e z), Complex.ofReal_neg]
    have hconj := congrArg star (hbilinC b z)
    simp only [star_add, star_mul', star_sum, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I] at hconj
    rw [show (α ![b, Complex.I • e z] : ℂ) + Complex.I * -(α ![b, e z] : ℂ) =
      (α ![b, Complex.I • e z] : ℂ) + -Complex.I * (α ![b, e z] : ℂ) by ring]
    rw [show (α ![b, Complex.I • e z] : ℂ) + -Complex.I * (α ![b, e z] : ℂ) =
      ∑ i : Fin n, (starRingEnd ℂ) (z i) * ((α ![b, Complex.I • e (eVec i)] : ℂ) +
        -Complex.I * (α ![b, e (eVec i)] : ℂ)) by
      simpa only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I] using hconj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [alt_I_symm hinv b (e (eVec i)), alt_swap α (e (eVec i)) b, Complex.ofReal_neg,
      Complex.star_def]; ring
  rw [hbilinC (e u) v, Finset.sum_congr rfl fun j _ ↦ by rw [hbilinL u (e (eVec j))]]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, kahlerHermMat, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- For a Kähler form `τ`, `kahlerHermMat e (RoughForm.inChartAt τ.1 x₀ z)` is positive definite
on the chart target. -/
theorem kahlerHermMat_inChartAt_posDef {n : ℕ} (e : (Fin n → ℂ) ≃L[ℂ] E)
    {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E) (x₀ : M)
    {z : E} (hz : z ∈ (extChartAt 𝓘(ℂ, E) x₀).target) :
    (kahlerHermMat e (RoughForm.inChartAt τ.1 x₀ z)).PosDef := by
  have hinv := inChartAt_kahler_invariant hτ x₀ hz
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨kahlerHermMat_isHermitian e hinv, fun v hv ↦ ?_⟩
  have hev := kahlerHermMat_eval e hinv v v
  have halt : RoughForm.inChartAt τ.1 x₀ z ![e v, e v] = 0 :=
    (RoughForm.inChartAt τ.1 x₀ z).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  rw [halt, Complex.ofReal_zero, mul_zero, add_zero] at hev
  have hpos : 0 < RoughForm.inChartAt τ.1 x₀ z ![e v, Complex.I • e v] := by
    rw [RoughForm.inChartAt_apply]
    let x := (extChartAt 𝓘(ℝ, E) x₀).symm z
    let vT : TangentSpace 𝓘(ℝ, E) x :=
      mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) z (e v)
    have hvec : (fun i : Fin 2 ↦ mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
        (range 𝓘(ℝ, E)) z (![e v, Complex.I • e v] i)) =
        ![vT, SmoothAlmostComplexStructure.ofComplexManifold E M x vT] := by
      ext k; fin_cases k
      · rfl
      · exact (mfderivWithin_extChartAt_symm_smul (x := x₀) ℝ (𝕜' := ℂ) hz Complex.I (e v)).trans
          (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x vT).symm
    have hne : vT ≠ 0 := fun h0 ↦ by
      have hxs : x ∈ (chartAt E x₀).source := by
        rw [← extChartAt_source (I := 𝓘(ℝ, E))]; exact (extChartAt 𝓘(ℝ, E) x₀).map_target hz
      have hxb : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet := by
        rwa [TangentBundle.trivializationAt_baseSet]
      have hvT_eq : vT = (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ x (e v) := by
        rw [TangentBundle.symmL_trivializationAt hxs, (extChartAt 𝓘(ℝ, E) x₀).right_inv hz]; rfl
      have h2 := congrArg
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).continuousLinearMapAt ℝ x)
        (hvT_eq.symm.trans h0)
      rw [Trivialization.continuousLinearMapAt_symmL _ hxb, map_zero] at h2
      exact hv (e.injective (h2.trans (map_zero e).symm))
    change 0 < τ.1 x (fun i ↦ _); rw [hvec]
    simpa [SmoothBundleForm.eval₂_apply] using SmoothTwoForm.tames_iff.mp hτ.tames x vT hne
  have hre : (star v ⬝ᵥ (kahlerHermMat e (RoughForm.inChartAt τ.1 x₀ z) *ᵥ v)).re =
      (2 : ℝ)⁻¹ * RoughForm.inChartAt τ.1 x₀ z ![e v, Complex.I • e v] := by
    have h := congrArg Complex.re hev
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
      Complex.ofReal_re] at h; linarith
  have him : (star v ⬝ᵥ (kahlerHermMat e (RoughForm.inChartAt τ.1 x₀ z) *ᵥ v)).im = 0 := by
    have h := congrArg Complex.im hev
    simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero,
      Complex.ofReal_im] at h; linarith
  rw [Complex.lt_def]
  exact ⟨by rw [Complex.zero_re, hre]; positivity, by rw [Complex.zero_im, him]⟩

omit [FiniteDimensional ℂ E] in
/-- In any holomorphic preferred chart at `x₀`, `kahlerHermMat` of `realIDelDelBar E φ` equals
`leviMat (fun z ↦ φ ((extChartAt 𝓘(ℂ, E) x₀).symm (e z)))`. -/
theorem kahlerHermMat_inChartAt_realIDelDelBar {n : ℕ} (e : (Fin n → ℂ) ≃L[ℂ] E)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x₀ : M) {y : Fin n → ℂ}
    (hy : e y ∈ (extChartAt 𝓘(ℂ, E) x₀).target) :
    kahlerHermMat e (RoughForm.inChartAt (realIDelDelBar E φ).1 x₀ (e y)) =
      leviMat (fun z ↦ φ ((extChartAt 𝓘(ℂ, E) x₀).symm (e z))) y := by
  ext i j
  rw [kahlerHermMat, leviMat_def, realIDelDelBar_inChartAt_eval_I φ x₀ hy,
    realIDelDelBar_inChartAt_eval φ x₀ hy]
  have hsm : ContDiffAt ℝ 2 (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) (e y) :=
    ((contMDiffOn_iff_contDiffOn.mp
      (φ.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))).contDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hy)).of_le (by simp)
  have hL := leviForm_comp_apply hsm (e.toContinuousLinearMap.contDiff (n := 2)).contDiffAt
    (eVec i) (eVec j)
  rw [show (⇑e : (Fin n → ℂ) → E) = ⇑e.toContinuousLinearMap from rfl,
    ContinuousLinearMap.fderiv] at hL
  have hcomp : leviForm (fun z ↦ φ ((extChartAt 𝓘(ℂ, E) x₀).symm (e z))) y (eVec i) (eVec j) =
      leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) (e y) (e (eVec i)) (e (eVec j)) := hL
  rw [hcomp]; apply Complex.ext <;> simp

private abbrev kahlerRiem {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E) :
    RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
  ⟨hτ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
private abbrev kahlerSmooth {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E) :=
  Bundle.instIsContMDiffRiemannianBundle hτ.toContMDiffRiemannianMetric
omit [FiniteDimensional ℂ E] in
private lemma kahlerRiem_c1 [RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)] :
    IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
/-- The Riemannian Laplace–Beltrami operator `Δ_τ = div_{g_τ} ∘ grad_{g_τ}` associated to a
Kähler form `τ`. -/
def kahlerLaplacian {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E) (f : M → ℝ) (x : M) : ℝ :=
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hτ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ := Bundle.instIsContMDiffRiemannianBundle hτ.toContMDiffRiemannianMetric
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) f x
/-- The Kähler Laplacian of a constant function vanishes. -/
theorem kahlerLaplacian_const {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E)
    (c : ℝ) (x : M) :
    kahlerLaplacian hτ (fun _ ↦ c) x = 0 :=
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ := kahlerRiem hτ; let _ := kahlerSmooth hτ; let _ := kahlerRiem_c1 (E := E) (M := M)
  laplaceBeltrami_const 𝓘(ℝ, E) c x
/-- Additivity of `kahlerLaplacian` on `C²` functions. -/
theorem kahlerLaplacian_add {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E)
    {u v : M → ℝ} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u) (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 v) (x : M) :
    kahlerLaplacian hτ (u + v) x = kahlerLaplacian hτ u x + kahlerLaplacian hτ v x :=
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ := kahlerRiem hτ; let _ := kahlerSmooth hτ; let _ := kahlerRiem_c1 (E := E) (M := M)
  laplaceBeltrami_add 𝓘(ℝ, E) hu hv x
/-- Scaling linearity of `kahlerLaplacian` on `C²` functions. -/
theorem kahlerLaplacian_smul {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E)
    {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u) (c : ℝ) (x : M) :
    kahlerLaplacian hτ (c • u) x = c * kahlerLaplacian hτ u x :=
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ := kahlerRiem hτ; let _ := kahlerSmooth hτ; let _ := kahlerRiem_c1 (E := E) (M := M)
  laplaceBeltrami_smul 𝓘(ℝ, E) c hu x
/-- A `C²` function with vanishing `kahlerLaplacian` on a compact connected Hausdorff Kähler
manifold is constant. -/
theorem apply_eq_of_kahlerLaplacian_eq_zero [CompactSpace M] [ConnectedSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E)
    {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u) (hΔ : ∀ x, kahlerLaplacian hτ u x = 0)
    (x y : M) : u x = u y :=
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ := kahlerRiem hτ; let _ := kahlerSmooth hτ; let _ := kahlerRiem_c1 (E := E) (M := M)
  apply_eq_of_laplaceBeltrami_eq_zero (I := 𝓘(ℝ, E)) hu hΔ x y
/-- The integral of `kahlerLaplacian hτ u` against `hτ.kahlerVolMeasure` vanishes for every `C²`
function `u` on a compact Hausdorff Kähler manifold. -/
theorem integral_kahlerLaplacian_eq_zero [CompactSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E)
    {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u) :
    ∫ x, kahlerLaplacian hτ u x ∂hτ.kahlerVolMeasure = 0 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ := kahlerRiem hτ; let _ := kahlerSmooth hτ; let _ := kahlerRiem_c1 (E := E) (M := M)
  let _ : IsContinuousRiemannianBundle E (fun z : M ↦ TangentSpace 𝓘(ℝ, E) z) :=
    Bundle.instIsContinuousRiemannianBundle
      hτ.toContMDiffRiemannianMetric.toContinuousRiemannianMetric
  have hvol : hτ.kahlerVolMeasure = riemannianVolume 𝓘(ℝ, E) M :=
    hτ.kahlerVolMeasure_eq_riemannianVolume
  rw [hvol]
  exact integral_laplaceBeltrami_eq_zero (I := 𝓘(ℝ, E)) hu (HasCompactSupport.of_compactSpace u)
/-- **Smooth Kähler Poisson solvability.** On a compact connected Hausdorff Kähler manifold
`(M, τ)`, every smooth `τ`-zero-mean function `f` admits a unique smooth `τ`-zero-mean solution `u`
of `kahlerLaplacian hτ u = f`. -/
theorem existsUnique_smooth_kahlerLaplacian_eq [CompactSpace M] [ConnectedSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hf : ∫ x, f x ∂hτ.kahlerVolMeasure = 0) :
    ∃! u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      ∫ x, u x ∂hτ.kahlerVolMeasure = 0 ∧ ∀ x, kahlerLaplacian hτ u x = f x := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ := kahlerRiem hτ; let _ := kahlerSmooth hτ
  let _ : IsContinuousRiemannianBundle E (fun z : M ↦ TangentSpace 𝓘(ℝ, E) z) :=
    Bundle.instIsContinuousRiemannianBundle
      hτ.toContMDiffRiemannianMetric.toContinuousRiemannianMetric
  rw [hτ.kahlerVolMeasure_eq_riemannianVolume] at hf ⊢
  exact existsUnique_smooth_laplaceBeltrami_eq (I := 𝓘(ℝ, E)) f hf

/-! ### Part 3: Exact Kähler Laplacian = `2 Re tr(H_τ⁻¹ leviMat)` -/

/-- On a Kähler manifold, for any `C²` function `f` and tangent vector `u` at `x`,
`Hess_{g_τ} f(u, u) + Hess_{g_τ} f(J u, J u) = 4 Re (leviForm (f ∘ extChartAt⁻¹)(x)(u, u))`. -/
private theorem kahler_hessian_pair_eq_four_mul_re_leviForm {τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hτ : τ.IsKahlerForm E) {f : M → ℝ} {x : M} (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f x)
    (u : TangentSpace 𝓘(ℝ, E) x) :
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    let _ := kahlerRiem hτ; let _ := kahlerSmooth hτ; let _ := kahlerRiem_c1 (E := E) (M := M)
    hessian 𝓘(ℝ, E) f x u u +
        hessian 𝓘(ℝ, E) f x
          (SmoothAlmostComplexStructure.ofComplexManifold E M x u)
          (SmoothAlmostComplexStructure.ofComplexManifold E M x u) =
      4 * (leviForm (f ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x)
        (u : E) (u : E)).re := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : IsManifold 𝓘(ℝ, E) (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  let _ := kahlerRiem hτ; let _ := kahlerSmooth hτ; let _ := kahlerRiem_c1 (E := E) (M := M)
  dsimp only
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  let nab := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M
  have hHerm : J.IsRiemannianHermitian := fun y v w ↦ by
    change hτ.toContMDiffRiemannianMetric.inner y _ _ = hτ.toContMDiffRiemannianMetric.inner y v w
    simp only [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner]
    exact SmoothTwoForm.invariant_iff.mp hτ.invariant y v _
  have hK : J.IsKahlerStructure := by
    rw [SmoothAlmostComplexStructure.isKahlerStructure_ofComplexManifold_iff hHerm,
      show J.fundamentalTwoForm = τ from SmoothBundleForm.ext_eval₂ fun y v w ↦ by
        rw [hHerm.fundamentalTwoForm_eval₂_eq]
        change hτ.toContMDiffRiemannianMetric.inner y _ w = τ.eval₂ y v w
        rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner]
        exact SmoothTwoForm.invariant_iff.mp hτ.invariant y v w]
    exact hτ
  set X : (y : M) → TangentSpace 𝓘(ℝ, E) y := FiberBundle.extend E u
  set Y : (y : M) → TangentSpace 𝓘(ℝ, E) y := FiberBundle.extend E (J x u)
  have hchart_id : fderiv ℝ ((chartAt E x) ∘ (chartAt E x).symm) (chartAt E x x) =
      ContinuousLinearMap.id ℝ E := by
    have hev : ((chartAt E x) ∘ (chartAt E x).symm) =ᶠ[𝓝 (chartAt E x x)] id :=
      Filter.eventually_of_mem ((chartAt E x).open_target.mem_nhds
        ((chartAt E x).map_source (mem_chart_source E x))) fun w hw ↦ (chartAt E x).right_inv hw
    rw [hev.fderiv_eq, fderiv_id]
  have hExt (v : TangentSpace 𝓘(ℝ, E) x) : FiberBundle.extend E v =
      fun y ↦ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symm y v := by
    funext y
    change (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symm y
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x ⟨x, v⟩).2) = _
    simp [TangentBundle.trivializationAt_apply, hchart_id]; rfl
  have hY_eq_JX : Y =ᶠ[𝓝 x] fun y ↦ J y (X y) := by
    filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E)) x).mem_nhds
      (mem_extChartAt_source x)] with y hy
    have hy' : y ∈ (chartAt E x).source := by rwa [extChartAt_source] at hy
    have hyb : y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet := by
      rwa [TangentBundle.trivializationAt_baseSet]
    simp only [X, Y, hExt]
    let uE : E := u; let JuE : E := J x u
    have h1 : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symm y uE =
        (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL ℝ y uE :=
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL_apply hyb uE).symm
    have h2 : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symm y JuE =
        (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL ℝ y JuE :=
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL_apply hyb JuE).symm
    change (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symm y JuE =
      J y ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symm y uE)
    rw [h1, h2, TangentBundle.symmL_trivializationAt hy',
      show JuE = Complex.I • uE from
        SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x u]
    exact (mfderivWithin_extChartAt_symm_smul (x := x) ℝ (𝕜' := ℂ)
      ((extChartAt 𝓘(ℝ, E) x).map_source hy) Complex.I uE).trans
      (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) y _).symm
  have hX_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (T% X) x :=
    FiberBundle.mdifferentiableAt_extend 𝓘(ℝ, E) E u
  have hY_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (T% Y) x :=
    FiberBundle.mdifferentiableAt_extend 𝓘(ℝ, E) E (J x u)
  have hbr : mlieBracket 𝓘(ℝ, E) X Y x = 0 := by
    simp only [X, Y, hExt]
    exact mlieBracket_symm_trivializationAt (I := 𝓘(ℝ, E)) x (mem_extChartAt_source x) u (J x u)
  have hnabY (v : TangentSpace 𝓘(ℝ, E) x) : nab Y x v = J x (nab X x v) := by
    have h1 : nab Y x = nab (fun y ↦ J y (X y)) x :=
      nab.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hY_md
        (J.mdifferentiableAt_apply hX_md) univ_mem hY_eq_JX
    have hh := nab.hom_apply nab (J.toEndomorphism.contMDiff.mdifferentiableAt (by simp)) hX_md v
    rw [hK.leviCivita_hom_eq_zero x v (X x)] at hh
    rw [h1]; exact sub_eq_zero.mp hh.symm
  have htor : nab Y x u - nab X x (J x u) = 0 := by
    have ht : nab.IsTorsionFree :=
      (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero nab).mpr
        (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, E)).torsion
    simpa only [X, Y, FiberBundle.extend_apply_self, hbr] using
      (CovariantDerivative.isTorsionFree_iff nab).mp ht hX_md hY_md
  have hsum_zero : nab X x u + nab Y x (J x u) = 0 := by
    have h1 := congrArg (J.toEndomorphism x) htor
    rw [map_sub, map_zero] at h1
    change J x (nab Y x u) - J x (nab X x (J x u)) = 0 at h1
    rw [hnabY u, J.apply_apply, ← hnabY (J x u)] at h1
    exact neg_eq_zero.mp (by rw [← h1]; abel)
  rw [hessian_eq_criticalHessian_sub hf u u, hessian_eq_criticalHessian_sub hf (J x u) (J x u)]
  have hcorr : mvfderiv 𝓘(ℝ, E) f x (nab X x u) + mvfderiv 𝓘(ℝ, E) f x (nab Y x (J x u)) = 0 := by
    rw [← map_add, hsum_zero, map_zero]
  let uE : E := u
  have hcrit1 : criticalHessian 𝓘(ℝ, E) f x u u =
      fderiv ℝ (fderiv ℝ (f ∘ (chartAt E x).symm)) (chartAt E x x) uE uE :=
    (fderiv_fderiv_comp_chartAt_symm uE uE).symm
  have hcrit2 : criticalHessian 𝓘(ℝ, E) f x (J x u) (J x u) =
      fderiv ℝ (fderiv ℝ (f ∘ (chartAt E x).symm)) (chartAt E x x)
        (Complex.I • uE) (Complex.I • uE) := by
    rw [SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x u]
    exact (fderiv_fderiv_comp_chartAt_symm (Complex.I • uE) (Complex.I • uE)).symm
  have hre : (leviForm (f ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x) uE uE).re =
      (fderiv ℝ (fderiv ℝ (f ∘ (chartAt E x).symm)) (chartAt E x x) uE uE +
        fderiv ℝ (fderiv ℝ (f ∘ (chartAt E x).symm)) (chartAt E x x)
          (Complex.I • uE) (Complex.I • uE)) / 4 := re_leviForm_apply ..
  change criticalHessian 𝓘(ℝ, E) f x u u - mvfderiv 𝓘(ℝ, E) f x (nab X x u) +
      (criticalHessian 𝓘(ℝ, E) f x (J x u) (J x u) - mvfderiv 𝓘(ℝ, E) f x (nab Y x (J x u))) =
      4 * (leviForm (f ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x) uE uE).re
  rw [hcrit1, hcrit2, hre]; linarith

/-- **Exact Kähler Laplacian coordinate identity.** For any Kähler form `τ`, complex frame
`e : (Fin n → ℂ) ≃L[ℂ] E`, `C²` function `u : M → ℝ`, and chart `x₀`, at every point
`x = (extChartAt 𝓘(ℂ, E) x₀).symm (e y)` with `e y ∈ (extChartAt 𝓘(ℂ, E) x₀).target`:
`kahlerLaplacian hτ u x = 2 * ((H_τ(y))⁻¹ * leviMat (u ∘ chart⁻¹ ∘ e) y).trace.re`. -/
theorem kahlerLaplacian_eq_two_mul_trace_leviMat {n : ℕ} (e : (Fin n → ℂ) ≃L[ℂ] E)
    {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E) {u : M → ℝ}
    (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u) (x₀ : M) {y : Fin n → ℂ}
    (hy : e y ∈ (extChartAt 𝓘(ℂ, E) x₀).target) :
    kahlerLaplacian hτ u ((extChartAt 𝓘(ℂ, E) x₀).symm (e y)) =
      2 * ((kahlerHermMat e (RoughForm.inChartAt τ.1 x₀ (e y)))⁻¹ *
        leviMat (fun z ↦ u ((extChartAt 𝓘(ℂ, E) x₀).symm (e z))) y).trace.re := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ := kahlerRiem hτ; let _ := kahlerSmooth hτ; let _ := kahlerRiem_c1 (E := E) (M := M)
  set x : M := (extChartAt 𝓘(ℂ, E) x₀).symm (e y)
  set J := SmoothAlmostComplexStructure.ofComplexManifold E M
  let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hτ x
  let _ : FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangent_finiteDimensional hτ x
  have : IsScalarTower ℝ ℂ (TangentSpace 𝓘(ℝ, E) x) :=
    AlmostComplexStructure.complexInnerProductSpace_isScalarTower _ _
  have hnC : Module.finrank ℂ E = n := by
    simpa [Module.finrank_fin_fun] using e.toLinearEquiv.finrank_eq.symm
  have hfinC : Module.finrank ℂ (TangentSpace 𝓘(ℝ, E) x) = n := by
    have h2 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) =
        2 * Module.finrank ℂ (TangentSpace 𝓘(ℝ, E) x) := by
      simpa [Complex.finrank_real_complex] using
        (Module.finrank_mul_finrank ℝ ℂ (TangentSpace 𝓘(ℝ, E) x)).symm
    have h2' : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) = 2 * n :=
      (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hnC)
    omega
  let bC : OrthonormalBasis (Fin n) ℂ (TangentSpace 𝓘(ℝ, E) x) :=
    (stdOrthonormalBasis ℂ (TangentSpace 𝓘(ℝ, E) x)).reindex (finCongr hfinC)
  let vPair : Fin n × Fin 2 → TangentSpace 𝓘(ℝ, E) x := fun p ↦
    match p.2 with | 0 => bC p.1 | 1 => J x (bC p.1)
  have hinner_00 (i j : Fin n) : inner ℝ (bC i) (bC j) = if i = j then 1 else 0 := by
    change hτ.toContMDiffRiemannianMetric.inner x (bC i) (bC j) = _
    rw [← kahlerTangentInnerProductSpace_re_inner hτ x]
    by_cases h : i = j
    · subst h; rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, bC.orthonormal.1 i]; norm_num
    · rw [ite_eq_right h, bC.orthonormal.2 h]; simp
  have hinner_01 (i j : Fin n) : inner ℝ (bC i) (J x (bC j)) = 0 := by
    change hτ.toContMDiffRiemannianMetric.inner x (bC i) (J x (bC j)) = 0
    rw [← kahlerTangentInnerProductSpace_re_inner hτ x,
      ← kahlerTangentInnerProductSpace_I_smul hτ x, inner_smul_right]
    by_cases h : i = j
    · subst h; rw [inner_self_eq_norm_sq_to_K, bC.orthonormal.1 i]; norm_num
    · rw [bC.orthonormal.2 h]; simp
  have hinner_11 (i j : Fin n) : inner ℝ (J x (bC i)) (J x (bC j)) = if i = j then 1 else 0 := by
    change hτ.toContMDiffRiemannianMetric.inner x (J x (bC i)) (J x (bC j)) = _
    rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner hτ,
      SmoothTwoForm.invariant_iff.mp hτ.invariant x (bC i) _,
      ← SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner hτ]
    exact hinner_00 i j
  have horthPair : Orthonormal ℝ vPair := by
    rw [orthonormal_iff_ite]; rintro ⟨i, a⟩ ⟨j, b⟩
    fin_cases a <;> fin_cases b
    · simpa [vPair] using hinner_00 i j
    · simpa [vPair] using hinner_01 i j
    · simp only [Fin.mk_zero, Fin.mk_one, Fin.isValue, vPair, Prod.mk.injEq,
        Fin.zero_ne_one.symm, and_false, ↓reduceIte]
      rw [real_inner_comm]; exact hinner_01 j i
    · simpa [vPair] using hinner_11 i j
  have hcard : Fintype.card (Fin n × Fin 2) = Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) := by
    have hnR : Module.finrank ℝ E = 2 * n :=
      (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hnC)
    simp [hnR, mul_comm]
  let bPair : OrthonormalBasis (Fin n × Fin 2) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    (Module.Basis.mk horthPair.linearIndependent
      (Submodule.eq_top_of_finrank_eq
        ((finrank_span_eq_card horthPair.linearIndependent).trans hcard)).ge).toOrthonormalBasis
      (by simpa using horthPair)
  have hΔ_sum : kahlerLaplacian hτ u x = 4 * ∑ k : Fin n,
      (leviForm (u ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x)
        (bC k : E) (bC k : E)).re := by
    change laplaceBeltrami 𝓘(ℝ, E) u x = _
    rw [laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, E) u x bPair, Fintype.sum_prod_type]
    have hterm (k : Fin n) : hessian 𝓘(ℝ, E) u x (bPair (k, 0)) (bPair (k, 0)) +
        hessian 𝓘(ℝ, E) u x (bPair (k, 1)) (bPair (k, 1)) = 4 *
          (leviForm (u ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x)
            (bC k : E) (bC k : E)).re := by
      simp only [bPair, Module.Basis.coe_toOrthonormalBasis, Module.Basis.coe_mk, vPair]
      exact kahler_hessian_pair_eq_four_mul_re_leviForm hτ (hu x) (bC k)
    simp_rw [Fin.sum_univ_two, hterm]; rw [Finset.mul_sum]
  have hx_s0 : x ∈ (extChartAt 𝓘(ℂ, E) x₀).source := (extChartAt 𝓘(ℂ, E) x₀).map_target hy
  set dΦ : E →L[ℂ] E :=
    fderiv ℂ ((extChartAt 𝓘(ℂ, E) x₀) ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x)
  have hΦ_diff : ContDiffAt ℂ 2 ((extChartAt 𝓘(ℂ, E) x₀) ∘ (extChartAt 𝓘(ℂ, E) x).symm)
      (extChartAt 𝓘(ℂ, E) x x) := by
    have hx_c0 : x ∈ (chartAt E x₀).source := by rwa [extChartAt_source] at hx_s0
    have h1 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (extChartAt 𝓘(ℂ, E) x₀)
        ((extChartAt 𝓘(ℂ, E) x).symm (extChartAt 𝓘(ℂ, E) x x)) := by
      simpa [extChartAt_to_inv] using contMDiffAt_extChartAt' (I := 𝓘(ℂ, E)) hx_c0
    have h2 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (extChartAt 𝓘(ℂ, E) x).symm
        (extChartAt 𝓘(ℂ, E) x x) :=
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℂ, E)) x).contMDiffAt
        ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
    exact (contMDiffAt_iff_contDiffAt.mp (h1.comp (extChartAt 𝓘(ℂ, E) x x) h2)).of_le (by simp)
  set Q : Matrix (Fin n) (Fin n) ℂ := fun i k ↦ e.symm (dΦ (bC k : E)) i
  have hτ_inv_y := inChartAt_kahler_invariant hτ x₀ hy
  have hopen_x : IsOpen ((extChartAt 𝓘(ℂ, E) x).target ∩
      (extChartAt 𝓘(ℂ, E) x).symm ⁻¹' (extChartAt 𝓘(ℂ, E) x₀).source) :=
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x)
      (isOpen_extChartAt_source x₀)
  have hd_inv (v : E) :
      mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) (e y) (dΦ v) =
        v := by
    have hmd_symm : MDifferentiableWithinAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
        (range 𝓘(ℝ, E)) (e y) := mdifferentiableWithinAt_extChartAt_symm (I := 𝓘(ℝ, E)) (x := x₀) hy
    have hcomp_id : (((extChartAt 𝓘(ℝ, E) x) ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) ∘
        ((extChartAt 𝓘(ℝ, E) x₀) ∘ (extChartAt 𝓘(ℝ, E) x).symm)) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) x x)]
        id := Filter.eventually_of_mem (hopen_x.mem_nhds ⟨mem_extChartAt_target x,
          by simpa [mem_preimage] using hx_s0⟩) fun w hw ↦ by
      simp only [Function.comp_apply, id_eq]
      have h1 : (extChartAt 𝓘(ℝ, E) x₀).symm ((extChartAt 𝓘(ℝ, E) x₀)
          ((extChartAt 𝓘(ℝ, E) x).symm w)) = (extChartAt 𝓘(ℝ, E) x).symm w :=
        (extChartAt 𝓘(ℂ, E) x₀).left_inv hw.2
      rw [h1]; exact (extChartAt 𝓘(ℂ, E) x).right_inv hw.1
    have hval_pt : ((extChartAt 𝓘(ℝ, E) x₀) ∘ (extChartAt 𝓘(ℝ, E) x).symm)
        (extChartAt 𝓘(ℝ, E) x x) = e y := by
      simp only [Function.comp_apply, extChartAt_to_inv]
      exact (extChartAt 𝓘(ℂ, E) x₀).right_inv hy
    have hΨ_diff : DifferentiableAt ℝ ((extChartAt 𝓘(ℝ, E) x) ∘ (extChartAt 𝓘(ℝ, E) x₀).symm)
        (e y) := by
      have hopenΨ : IsOpen ((extChartAt 𝓘(ℝ, E) x₀).target ∩
          (extChartAt 𝓘(ℝ, E) x₀).symm ⁻¹' (extChartAt 𝓘(ℝ, E) x).source) :=
        (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀)
          (isOpen_extChartAt_source x)
      have hcmd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
          ((extChartAt 𝓘(ℝ, E) x) ∘ (extChartAt 𝓘(ℝ, E) x₀).symm)
          ((extChartAt 𝓘(ℝ, E) x₀).target ∩
            (extChartAt 𝓘(ℝ, E) x₀).symm ⁻¹' (extChartAt 𝓘(ℝ, E) x).source) :=
        (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := x)).comp
          ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) x₀).mono inter_subset_left)
          (fun _ hw ↦ by simpa [extChartAt_source] using hw.2)
      have hx_s : (extChartAt 𝓘(ℝ, E) x₀).symm (e y) ∈ (extChartAt 𝓘(ℝ, E) x).source :=
        mem_extChartAt_source x
      exact ((contMDiffOn_iff_contDiffOn.mp hcmd).contDiffAt
        (hopenΨ.mem_nhds ⟨hy, hx_s⟩)).differentiableAt (by simp)
    have hΦ_diffR : DifferentiableAt ℝ ((extChartAt 𝓘(ℝ, E) x₀) ∘ (extChartAt 𝓘(ℝ, E) x).symm)
        (extChartAt 𝓘(ℝ, E) x x) := (hΦ_diff.restrict_scalars ℝ).differentiableAt (by simp)
    have hfd_R : fderiv ℝ ((extChartAt 𝓘(ℝ, E) x₀) ∘ (extChartAt 𝓘(ℝ, E) x).symm)
        (extChartAt 𝓘(ℝ, E) x x) = dΦ.restrictScalars ℝ :=
      ((hΦ_diff.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ).fderiv
    have hch := fderiv_comp (extChartAt 𝓘(ℝ, E) x x) (hval_pt.symm ▸ hΨ_diff) hΦ_diffR
    rw [hcomp_id.fderiv_eq, fderiv_id, hval_pt, hfd_R] at hch
    have hpt : fderiv ℝ ((extChartAt 𝓘(ℝ, E) x) ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) (e y) (dΦ v) =
        v := by simpa using congrArg (fun L : E →L[ℝ] E ↦ L v) hch.symm
    have hmf : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) (e y) =
        fderiv ℝ ((extChartAt 𝓘(ℝ, E) x) ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) (e y) := by
      classical
      rw [mfderivWithin, ite_eq_left_iff.mpr (fun h ↦ (h hmd_symm).elim)]
      simp only [ModelWithCorners.Boundaryless.range_eq_univ, preimage_univ, univ_inter,
        fderivWithin_univ, writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        PartialEquiv.refl_symm, Function.comp_id, id_eq]; rfl
    exact congr($hmf (dΦ v)).trans hpt
  have hQHQ : Qᴴ * kahlerHermMat e (RoughForm.inChartAt τ.1 x₀ (e y)) * Q =
      (2 : ℂ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext j k
    have hmul : (Qᴴ * kahlerHermMat e (RoughForm.inChartAt τ.1 x₀ (e y)) * Q) j k =
        star (Q *ᵥ eVec j) ⬝ᵥ
          (kahlerHermMat e (RoughForm.inChartAt τ.1 x₀ (e y)) *ᵥ (Q *ᵥ eVec k)) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
        Pi.star_apply, eVec_def, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    have hQe (m : Fin n) : e (Q *ᵥ eVec m) = dΦ (bC m : E) := by
      rw [show Q *ᵥ eVec m = e.symm (dΦ (bC m : E)) by
        ext p; simp [Matrix.mulVec, dotProduct, Q, Pi.single_apply], e.apply_symm_apply]
    have hev := kahlerHermMat_eval e hτ_inv_y (Q *ᵥ eVec j) (Q *ᵥ eVec k)
    rw [hQe j, hQe k] at hev
    have hpull1 : RoughForm.inChartAt τ.1 x₀ (e y) ![dΦ (bC j : E), Complex.I • dΦ (bC k : E)] =
        τ.1 x ![bC j, J x (bC k)] := by
      rw [RoughForm.inChartAt_apply]; change τ.1 x (fun r ↦ _) = _
      congr 1; ext r; fin_cases r
      · exact hd_inv (bC j : E)
      · let bk : E := bC k
        rw [show dΦ (bC k : E) = dΦ bk from rfl, ← map_smul dΦ Complex.I bk]
        exact (hd_inv (Complex.I • bk)).trans
          (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x (bC k)).symm
    have hpull2 : RoughForm.inChartAt τ.1 x₀ (e y) ![dΦ (bC j : E), dΦ (bC k : E)] =
        τ.1 x ![bC j, bC k] := by
      rw [RoughForm.inChartAt_apply]; change τ.1 x (fun r ↦ _) = _
      congr 1; ext r; fin_cases r <;> exact hd_inv _
    have hτ1 : τ.1 x ![bC j, J x (bC k)] = if j = k then 1 else 0 := by
      rw [show τ.1 x ![bC j, J x (bC k)] = hτ.toContMDiffRiemannianMetric.inner x (bC j) (bC k) by
        rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner hτ,
          SmoothBundleForm.eval₂_apply]]; exact hinner_00 j k
    have hτ2 : τ.1 x ![bC j, bC k] = 0 := by
      rw [show τ.1 x ![bC j, bC k] = -hτ.toContMDiffRiemannianMetric.inner x (bC j) (J x (bC k)) by
        rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner hτ, J.apply_apply,
          SmoothBundleForm.eval₂_neg_right, neg_neg, SmoothBundleForm.eval₂_apply],
        show hτ.toContMDiffRiemannianMetric.inner x (bC j) (J x (bC k)) = 0 from hinner_01 j k,
        neg_zero]
    rw [hpull1, hpull2, hτ1, hτ2, Complex.ofReal_zero, mul_zero, add_zero] at hev
    rw [hmul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have h2 := congrArg ((2 : ℂ)⁻¹ * ·) hev
    simp only [← mul_assoc, inv_mul_cancel₀ (two_ne_zero (α := ℂ)), one_mul] at h2
    rw [h2]; split_ifs <;> simp
  have hH_inv : (kahlerHermMat e (RoughForm.inChartAt τ.1 x₀ (e y)))⁻¹ = (2 : ℂ) • (Q * Qᴴ) := by
    have hdetQ : Q.det ≠ 0 := fun h0 ↦ by
      have h1 := congrArg Matrix.det hQHQ
      simp only [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, h0,
        mul_zero] at h1
      exact (pow_ne_zero n (inv_ne_zero (two_ne_zero (α := ℂ)))) h1.symm
    have hQHu : IsUnit Qᴴ.det := by
      rw [Matrix.det_conjTranspose]; exact isUnit_iff_ne_zero.mpr (star_ne_zero.mpr hdetQ)
    refine Matrix.inv_eq_right_inv ?_
    have h1 : Qᴴ * (kahlerHermMat e (RoughForm.inChartAt τ.1 x₀ (e y)) * ((2 : ℂ) • (Q * Qᴴ))) =
        Qᴴ := by
      simp only [Matrix.mul_smul, ← Matrix.mul_assoc, hQHQ, Matrix.smul_mul, Matrix.one_mul,
        smul_smul, mul_inv_cancel₀ (two_ne_zero (α := ℂ)), one_smul]
    simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQHu] using congrArg ((Qᴴ)⁻¹ * ·) h1
  rw [hH_inv, Matrix.smul_mul, Matrix.trace_smul, Matrix.mul_assoc, Matrix.trace_mul_comm Q]
  set Lmat := leviMat (fun z ↦ u ((extChartAt 𝓘(ℂ, E) x₀).symm (e z))) y
  have hdiag (k : Fin n) : ((Qᴴ * Lmat * Q) k k).re =
      (leviForm (u ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x)
        (bC k : E) (bC k : E)).re := by
    have hu_c2 : ContDiffAt ℝ 2 (fun z ↦ u ((extChartAt 𝓘(ℂ, E) x₀).symm (e z))) y :=
      ((contMDiffOn_iff_contDiffOn.mp
        (hu.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))).contDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hy)).comp y
        ((e.toContinuousLinearMap.contDiff (n := 2)).restrict_scalars ℝ).contDiffAt
    have hcomp_eq : (u ∘ (extChartAt 𝓘(ℂ, E) x).symm) =ᶠ[𝓝 (extChartAt 𝓘(ℂ, E) x x)]
        (fun z ↦ u ((extChartAt 𝓘(ℂ, E) x₀).symm (e z))) ∘
          (e.symm ∘ ((extChartAt 𝓘(ℂ, E) x₀) ∘ (extChartAt 𝓘(ℂ, E) x).symm)) :=
      Filter.eventually_of_mem (hopen_x.mem_nhds ⟨mem_extChartAt_target x,
        by simpa [mem_preimage] using hx_s0⟩) fun w hw ↦ by
        simp only [Function.comp_apply, e.apply_symm_apply, (extChartAt 𝓘(ℂ, E) x₀).left_inv hw.2]
    have hpt_e : (e.symm ∘ ((extChartAt 𝓘(ℂ, E) x₀) ∘ (extChartAt 𝓘(ℂ, E) x).symm))
        (extChartAt 𝓘(ℂ, E) x x) = y := by
      simp only [Function.comp_apply, extChartAt_to_inv]
      rw [show (extChartAt 𝓘(ℂ, E) x₀) x = e y from (extChartAt 𝓘(ℂ, E) x₀).right_inv hy,
        e.symm_apply_apply]
    have hlevi_congr :
        leviForm (u ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x) (bC k : E) (bC k : E) =
        leviForm ((fun z ↦ u ((extChartAt 𝓘(ℂ, E) x₀).symm (e z))) ∘
          (e.symm ∘ ((extChartAt 𝓘(ℂ, E) x₀) ∘ (extChartAt 𝓘(ℂ, E) x).symm)))
          (extChartAt 𝓘(ℂ, E) x x) (bC k : E) (bC k : E) := by
      have hfd2 := (hcomp_eq.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ); simp only [leviForm_def, hfd2]
    have hmap_cd : ContDiffAt ℂ 2 (e.symm ∘ ((extChartAt 𝓘(ℂ, E) x₀) ∘ (extChartAt 𝓘(ℂ, E) x).symm))
        (extChartAt 𝓘(ℂ, E) x x) :=
      (e.symm.toContinuousLinearMap.contDiff (n := 2)).contDiffAt.comp _ hΦ_diff
    have hch := leviForm_comp_apply (hpt_e.symm ▸ hu_c2) hmap_cd (bC k : E) (bC k : E)
    have hfd_map : fderiv ℂ (e.symm ∘ ((extChartAt 𝓘(ℂ, E) x₀) ∘ (extChartAt 𝓘(ℂ, E) x).symm))
        (extChartAt 𝓘(ℂ, E) x x) (bC k : E) = Q *ᵥ eVec k := by
      let bk : E := bC k
      change fderiv ℂ (⇑e.symm.toContinuousLinearMap ∘
        ((extChartAt 𝓘(ℂ, E) x₀) ∘ (extChartAt 𝓘(ℂ, E) x).symm))
        (extChartAt 𝓘(ℂ, E) x x) bk = Q *ᵥ eVec k
      rw [fderiv_comp _ e.symm.toContinuousLinearMap.differentiableAt
        (hΦ_diff.differentiableAt (by simp)), ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.fderiv]
      ext p; simp [Matrix.mulVec, dotProduct, Q, dΦ, bk, Pi.single_apply]
    rw [hlevi_congr, hch, hpt_e, hfd_map]
    set v := Q *ᵥ eVec k
    have hquad : leviForm (fun z ↦ u ((extChartAt 𝓘(ℂ, E) x₀).symm (e z))) y v v =
        (Qᴴ * Lmat * Q) k k := by
      conv_lhs => rw [show v = ∑ i : Fin n, v i • eVec i by
        ext p; simp [Finset.sum_apply, eVec_def, Pi.single_apply]]
      simp only [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, starRingEnd_apply,
        RingHom.id_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply, Lmat,
        leviMat_def, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show v i = Q i k by simp [v], show v j = Q j k by simp [v]]; ring
    rw [hquad]
  rw [hΔ_sum]
  simp only [Matrix.trace, Matrix.diag, smul_eq_mul, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, sub_zero, Complex.re_sum]
  simp_rw [hdiag]; ring

end KahlerLaplacian

end TauCeti
