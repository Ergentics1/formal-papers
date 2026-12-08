/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerHessian

import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Complex Monge–Ampère Smooth Nonlinear Elliptic Bootstrap

This module builds canonical holomorphic charts on a `ManifoldAtlas` and upgrades any `C^{2,α}`
(`ManifoldCkHolder 2 A α`, `0 < α < 1`) solution of the complex Monge–Ampère equation to a smooth
(`C^∞`) Kähler potential:

- `complexCoordEquiv`, `atlasHoloEquiv`, `atlasHoloDom`, `atlasHoloChart`: canonical holomorphic
  coordinate charts `atlasHoloDom A hn j → M` covering a compact complex manifold `M`.
- `atlasHoloChart_isLocalDiffeomorph`: proves each `atlasHoloChart A hn j` is a smooth holomorphic
  local diffeomorphism.
- `contDiffOn_infty_of_mongeAmpere_local`: local `C^{2,α} → C^∞` bootstrap on an open subset
  `W ⊆ ℂ^n` via `TauCeti.PDE.contDiffOn_infty_of_nonlinear_elliptic`.
- `contMDiff_of_mongeAmpere_holder`: global `C^{2,α} → C^∞` bootstrap upgrading any
  `ManifoldCkHolder 2 A α` solution of `log det(H_σ + wirtHess u) - log det H_σ = g` in the
  holomorphic atlas charts to a smooth Kähler potential `φ ∈ C^∞(M, ℝ)` satisfying
  `(σ + i∂∂̄ φ)^n = e^g σ^n`.
-/

@[expose] public section
noncomputable section

open Bundle ContinuousLinearMap FiberBundle Filter Finset Matrix Metric Set TopologicalSpace
  Topology
open scoped ComplexOrder ContDiff Manifold Matrix Matrix.Norms.Elementwise NNReal
  TauCeti.ComplexManifold

namespace TauCeti

section HolomorphicAtlasAndBootstrap

/-- Fixed `ℂ`-linear equivalence `E ≃L[ℂ] (Fin n → ℂ)` induced by `Module.finBasis ℂ E`. -/
def complexCoordEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {n : ℕ} (hn : Module.finrank ℂ E = n) : E ≃L[ℂ] (Fin n → ℂ) :=
  ((Module.finBasis ℂ E).reindex (finCongr hn)).equivFun.toContinuousLinearEquiv

/-- Fixed `ℝ`-linear equivalence `(Fin n → ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E))`
intertwining `complexCoordEquiv` and `finBasisToEuclidean E`. -/
def atlasHoloEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E] {n : ℕ} (hn : Module.finrank ℂ E = n) :
    (Fin n → ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  let e : (Fin n → ℂ) ≃L[ℝ] E :=
    { toLinearEquiv := ((complexCoordEquiv E hn).symm.toLinearEquiv).restrictScalars ℝ
      continuous_toFun := (complexCoordEquiv E hn).symm.continuous
      continuous_invFun := (complexCoordEquiv E hn).continuous }
  e.trans (TauCeti.Manifold.finBasisToEuclidean E)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

@[simp]
theorem finBasisToEuclidean_symm_atlasHoloEquiv {n : ℕ} (hn : Module.finrank ℂ E = n)
    (w : Fin n → ℂ) :
    (TauCeti.Manifold.finBasisToEuclidean E).symm (atlasHoloEquiv E hn w) =
      (complexCoordEquiv E hn).symm w := by
  simp [atlasHoloEquiv]

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- If `A.partition j x ≠ 0`, then `x ∈ A.chartOpen j` and `A.chartCoord j x ∈ A.chartSupport j`. -/
theorem mem_chartOpen_and_chartSupport_of_partition_ne_zero
    (A : TauCeti.Manifold.ManifoldAtlas 𝓘(ℝ, E) M) {j : Fin A.count} {x : M}
    (hj : A.partition j x ≠ 0) :
    x ∈ A.chartOpen j ∧ A.chartCoord j x ∈ A.chartSupport j := by
  have hpush : A.pushforward j (A.loc (fun _ ↦ (1 : ℝ)) j) x = A.partition j x := by
    rw [A.pushforward_loc, mul_one]
  have hx3 : x ∈ A.chartOpen3 j := by
    by_contra hnot
    exact hj (hpush.symm.trans (A.pushforward_of_notMem j _ hnot))
  have hloc_ne : A.loc (fun _ ↦ (1 : ℝ)) j (A.chartCoord j x) ≠ 0 := by
    have hpm := A.pushforward_of_mem j (A.loc (fun _ ↦ (1 : ℝ)) j) hx3
    rw [← hpm, hpush]
    exact hj
  have hsupp : A.chartCoord j x ∈ A.chartSupport j := by
    by_contra hnot
    exact hloc_ne (A.loc_eq_zero_of_notMem _ j hnot)
  refine ⟨?_, hsupp⟩
  rw [A.chartOpen_eq_inter j]
  exact ⟨A.chartOpen3_subset_source j hx3, A.chartSupport_subset_chartBall j hsupp⟩

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- Every point of `M` lies in at least one base chart open set `A.chartOpen j` of a
`ManifoldAtlas`. -/
theorem exists_mem_chartOpen (A : TauCeti.Manifold.ManifoldAtlas 𝓘(ℝ, E) M) (x : M) :
    ∃ j : Fin A.count, x ∈ A.chartOpen j := by
  have hsum : ∑ j : Fin A.count, A.partition j x = 1 := A.partition_sum_eq_one x
  have hne : ∃ j : Fin A.count, A.partition j x ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ j : Fin A.count, A.partition j x = 0 :=
      Finset.sum_eq_zero fun j _ ↦ hall j
    linarith
  obtain ⟨j, hj⟩ := hne
  exact ⟨j, (mem_chartOpen_and_chartSupport_of_partition_ne_zero A hj).1⟩

/-- Open complex coordinate domain `L⁻¹(A.chartBall2 j) ⊆ ℂ^n` of the `j`-th atlas chart. -/
def atlasHoloDom (A : TauCeti.Manifold.ManifoldAtlas 𝓘(ℝ, E) M) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (j : Fin A.count) : Opens (Fin n → ℂ) :=
  ⟨atlasHoloEquiv E hn ⁻¹' A.chartBall2 j,
    (A.isOpen_chartBall2 j).preimage (atlasHoloEquiv E hn).continuous⟩

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
@[simp]
theorem mem_atlasHoloDom (A : TauCeti.Manifold.ManifoldAtlas 𝓘(ℝ, E) M) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (j : Fin A.count) (w : Fin n → ℂ) :
    w ∈ atlasHoloDom A hn j ↔ atlasHoloEquiv E hn w ∈ A.chartBall2 j :=
  Iff.rfl

/-- Canonical holomorphic parameterization `atlasHoloDom A hn j → M` of the `j`-th atlas chart. -/
def atlasHoloChart (A : TauCeti.Manifold.ManifoldAtlas 𝓘(ℝ, E) M) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (j : Fin A.count) (w : atlasHoloDom A hn j) : M :=
  TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center j) (atlasHoloEquiv E hn w.1)

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
@[simp]
theorem atlasHoloChart_apply (A : TauCeti.Manifold.ManifoldAtlas 𝓘(ℝ, E) M) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (j : Fin A.count) (w : atlasHoloDom A hn j) :
    atlasHoloChart A hn j w =
      TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center j) (atlasHoloEquiv E hn w.1) :=
  rfl

/-- Every `atlasHoloChart A hn j` is a smooth holomorphic local diffeomorphism. -/
theorem atlasHoloChart_isLocalDiffeomorph (A : TauCeti.Manifold.ManifoldAtlas 𝓘(ℝ, E) M)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (j : Fin A.count) :
    IsLocalDiffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, E) ∞ (atlasHoloChart A hn j) := by
  classical
  let e₀ := chartAt E (A.center j)
  let T : (Fin n → ℂ) ≃L[ℂ] E := (complexCoordEquiv E hn).symm
  have hmaps (w : atlasHoloDom A hn j) : T w.1 ∈ e₀.target := by
    have h1 := A.mapsTo_chartBall2 j w.2
    simpa [e₀, T, extChartAt_target] using h1
  have hchart_eq (w : atlasHoloDom A hn j) : atlasHoloChart A hn j w = e₀.symm (T w.1) := by
    rw [atlasHoloChart_apply, TauCeti.Manifold.chartInv_apply,
      finBasisToEuclidean_symm_atlasHoloEquiv]
    rfl
  have hchart_smooth : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, E) ∞ (atlasHoloChart A hn j) := fun z ↦ by
    have hz : T z.1 ∈ e₀.target := hmaps z
    have h1 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ e₀.symm (T z.1) :=
      (contMDiffOn_chart_symm (I := 𝓘(ℂ, E)) (x := A.center j) (T z.1) hz).contMDiffAt
        (e₀.open_target.mem_nhds hz)
    have h2 : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, E) ∞ (fun w : atlasHoloDom A hn j ↦ T w.1) z :=
      (T.contDiff.contMDiff z.1).comp z (contMDiff_subtype_val (U := atlasHoloDom A hn j) z)
    exact (h1.comp z h2).congr_of_eventuallyEq (Eventually.of_forall hchart_eq)
  let S : Set M := e₀.source ∩ e₀ ⁻¹' (T '' (atlasHoloDom A hn j : Set (Fin n → ℂ)))
  have hS_open : IsOpen S :=
    e₀.continuousOn.isOpen_inter_preimage e₀.open_source
      (T.toHomeomorph.isOpenMap _ (atlasHoloDom A hn j).isOpen)
  have hne : (atlasHoloDom A hn j : Set (Fin n → ℂ)).Nonempty :=
    ⟨(atlasHoloEquiv E hn).symm (A.chartOrigin j), by
      change atlasHoloEquiv E hn ((atlasHoloEquiv E hn).symm (A.chartOrigin j)) ∈ A.chartBall2 j
      rw [ContinuousLinearEquiv.apply_symm_apply, A.mem_chartBall2, dist_self]
      linarith [A.radius_pos j]⟩
  let z0 : atlasHoloDom A hn j := ⟨hne.some, hne.some_mem⟩
  let invF : M → atlasHoloDom A hn j := fun y ↦
    if hy : y ∈ S then ⟨T.symm (e₀ y), by
      obtain ⟨_, w, hw, hTw⟩ := hy
      change T.symm (e₀ y) ∈ (atlasHoloDom A hn j : Set (Fin n → ℂ))
      rw [← hTw, T.symm_apply_apply]; exact hw⟩
    else z0
  let Φ : PartialDiffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, E) (atlasHoloDom A hn j) M ∞ :=
    { toFun := atlasHoloChart A hn j
      invFun := invF
      source := univ
      target := S
      map_source' := fun z _ ↦ by
        rw [hchart_eq z]
        refine ⟨e₀.map_target (hmaps z), ?_⟩
        change e₀ (e₀.symm (T z.1)) ∈ T '' (atlasHoloDom A hn j : Set (Fin n → ℂ))
        rw [e₀.right_inv (hmaps z)]
        exact ⟨z.1, z.2, rfl⟩
      map_target' := fun _ _ ↦ mem_univ _
      left_inv' := fun z _ ↦ by
        have hmem : atlasHoloChart A hn j z ∈ S := by
          rw [hchart_eq z]
          refine ⟨e₀.map_target (hmaps z), ?_⟩
          change e₀ (e₀.symm (T z.1)) ∈ T '' (atlasHoloDom A hn j : Set (Fin n → ℂ))
          rw [e₀.right_inv (hmaps z)]
          exact ⟨z.1, z.2, rfl⟩
        simp only [invF, hmem, ↓reduceDIte]
        apply Subtype.ext
        dsimp only
        rw [hchart_eq z, e₀.right_inv (hmaps z), T.symm_apply_apply]
      right_inv' := fun y hy ↦ by
        simp only [invF, hy, ↓reduceDIte]
        rw [hchart_eq, T.apply_symm_apply]
        exact e₀.left_inv hy.1
      open_source := isOpen_univ
      open_target := hS_open
      contMDiffOn_toFun := hchart_smooth.contMDiffOn
      contMDiffOn_invFun := fun y hy ↦ by
        have hchart : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ e₀ y :=
          (contMDiffOn_chart (I := 𝓘(ℂ, E)) (x := A.center j) y hy.1).contMDiffAt
            (e₀.open_source.mem_nhds hy.1)
        have hcomp : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) ∞ (fun x ↦ T.symm (e₀ x)) y :=
          (T.symm.contDiff.contMDiff (e₀ y)).comp y hchart
        refine ((TauCeti.ContMDiffAt.subtypeVal_comp_iff
          (atlasHoloDom A hn j) _ y).mp ?_).contMDiffWithinAt
        refine hcomp.congr_of_eventuallyEq ?_
        filter_upwards [hS_open.mem_nhds hy] with x hx
        simp only [Function.comp_apply, invF, hx, ↓reduceDIte] }
  exact fun z ↦ Φ.isLocalDiffeomorphAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, E) ∞ (mem_univ z)

/-- Pullback of a smooth two-form to the `j`-th holomorphic atlas chart. -/
def atlasPullbackForm (A : TauCeti.Manifold.ManifoldAtlas 𝓘(ℝ, E) M) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (σ : SmoothTwoForm 𝓘(ℝ, E) M) (j : Fin A.count) :
    SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) (atlasHoloDom A hn j) :=
  SmoothForm.mpullback (atlasHoloChart A hn j)
    (by simpa using (atlasHoloChart_isLocalDiffeomorph A hn j).contMDiff.restrictScalars ℝ) σ

/-- Precomposing a locally `C^{m,α}` function on an open subset of Euclidean space with a continuous
linear equivalence preserves `LocallyContDiffHolderOn m α`. -/
private lemma locallyContDiffHolderOn_comp_cle {d₁ d₂ m : ℕ} {α : ℝ≥0}
    (L : EuclideanSpace ℝ (Fin d₁) ≃L[ℝ] EuclideanSpace ℝ (Fin d₂))
    {f : EuclideanSpace ℝ (Fin d₂) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d₂))}
    (hU : IsOpen U) (hf : TauCeti.PDE.LocallyContDiffHolderOn m α f U) :
    TauCeti.PDE.LocallyContDiffHolderOn m α (f ∘ L) (L ⁻¹' U) := by
  have hpre_open : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  refine ⟨hf.1.comp L.contDiff.contDiffOn (mapsTo_preimage _ _), fun S hS hSc ↦ ?_⟩
  obtain ⟨K, hK⟩ := hf.2 (L '' S) (image_subset_iff.mpr hS) (hSc.image L.continuous)
  have hcomp_eq (x : EuclideanSpace ℝ (Fin d₁)) (hx : x ∈ L ⁻¹' U) :
      iteratedFDeriv ℝ m (f ∘ L) x =
        (iteratedFDeriv ℝ m f (L x)).compContinuousLinearMap fun _ ↦ L.toContinuousLinearMap := by
    rw [← iteratedFDerivWithin_of_isOpen m hpre_open hx,
      ← iteratedFDerivWithin_of_isOpen m hU hx]
    exact L.iteratedFDerivWithin_comp_right f hU.uniqueDiffOn hx m
  refine ⟨‖(L : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂))‖₊ ^ m *
      K * ‖(L : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂))‖₊ ^ (α : ℝ),
    HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm, hcomp_eq x (hS hx), hcomp_eq y (hS hy)]
  have hsub : ((iteratedFDeriv ℝ m f (L x)).compContinuousLinearMap fun _ ↦
        L.toContinuousLinearMap) -
      ((iteratedFDeriv ℝ m f (L y)).compContinuousLinearMap fun _ ↦ L.toContinuousLinearMap) =
      (iteratedFDeriv ℝ m f (L x) - iteratedFDeriv ℝ m f (L y)).compContinuousLinearMap
        fun _ ↦ L.toContinuousLinearMap := by
    ext v; simp
  rw [hsub]
  have hnorm_comp :
      ‖(iteratedFDeriv ℝ m f (L x) - iteratedFDeriv ℝ m f (L y)).compContinuousLinearMap
          (fun _ ↦ L.toContinuousLinearMap)‖ ≤
        ‖iteratedFDeriv ℝ m f (L x) - iteratedFDeriv ℝ m f (L y)‖ *
          ‖(L : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂))‖ ^ m := by
    have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ m f (L x) - iteratedFDeriv ℝ m f (L y))
      (fun _ : Fin m ↦ L.toContinuousLinearMap)
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h1
  have hL_dist : dist (L x) (L y) ≤
      ‖(L : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂))‖ * dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact L.toContinuousLinearMap.le_opNorm (x - y)
  have hK_le := hK.dist_le (mem_image_of_mem L hx) (mem_image_of_mem L hy)
  rw [dist_eq_norm] at hK_le
  have hrpow : dist (L x) (L y) ^ (α : ℝ) ≤
      ‖(L : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂))‖ ^ (α : ℝ) *
        dist x y ^ (α : ℝ) := by
    calc dist (L x) (L y) ^ (α : ℝ)
        ≤ (‖(L : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂))‖ *
            dist x y) ^ (α : ℝ) :=
          Real.rpow_le_rpow dist_nonneg hL_dist (NNReal.coe_nonneg α)
      _ = ‖(L : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂))‖ ^ (α : ℝ) *
            dist x y ^ (α : ℝ) :=
          Real.mul_rpow (norm_nonneg _) dist_nonneg
  have hK_step : ‖iteratedFDeriv ℝ m f (L x) - iteratedFDeriv ℝ m f (L y)‖ ≤
      (K : ℝ) * (‖(L : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂))‖ ^ (α : ℝ) *
        dist x y ^ (α : ℝ)) :=
    hK_le.trans (mul_le_mul_of_nonneg_left hrpow (NNReal.coe_nonneg K))
  have hmul := mul_le_mul_of_nonneg_right hK_step
    (pow_nonneg (norm_nonneg (L : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂))) m)
  refine hnorm_comp.trans (hmul.trans_eq ?_)
  push_cast
  ring

/-- Local `C^{2,α} → C^∞` smooth elliptic bootstrap for the complex Monge–Ampère equation on an
open subset `W ⊆ ℂ^n`. -/
theorem contDiffOn_infty_of_mongeAmpere_local {n : ℕ} (hn_pos : 1 ≤ n) {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) {W : Opens (Fin n → ℂ)}
    {σW : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) W} (hσW : σW.IsKahlerForm (Fin n → ℂ))
    {g : W → ℝ} (hg : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ g)
    {u : (Fin n → ℂ) → ℝ}
    (hu : TauCeti.PDE.LocallyContDiffHolderOn 2 α (u ∘ euclidToComplex n)
      (euclidToComplex n ⁻¹' (W : Set (Fin n → ℂ))))
    (hpos : ∀ z : W, (hermMat σW z + wirtHess u z.1).PosDef)
    (hpde : ∀ z : W,
      Real.log ((hermMat σW z + wirtHess u z.1).det.re) - Real.log ((hermMat σW z).det.re) = g z) :
    ContDiffOn ℝ ∞ u (W : Set (Fin n → ℂ)) := by
  let E2 := EuclideanSpace ℝ (Fin (2 * n))
  let Mat := Fin (2 * n) → Fin (2 * n) → ℝ
  let Ω : Set E2 := euclidToComplex n ⁻¹' (W : Set (Fin n → ℂ))
  have hΩ : IsOpen Ω := W.isOpen.preimage (euclidToComplex n).continuous
  let Hσ : E2 → Matrix (Fin n) (Fin n) ℂ := fun x ↦
    extZero (hermMat σW) (euclidToComplex n x)
  have hHσ_cd : ContDiffOn ℝ ∞ Hσ Ω := by
    let matEquiv : (Fin n → Fin n → ℂ) ≃L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
      { toFun := fun f ↦ Matrix.of f
        invFun := fun M a b ↦ M a b
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_id
        continuous_invFun := continuous_id }
    have hpi : ContDiffOn ℝ ∞ (fun x : E2 ↦ fun a b : Fin n ↦ Hσ x a b) Ω := by
      rw [contDiffOn_pi]
      intro a
      rw [contDiffOn_pi]
      intro b x hx
      have h1 := contDiffAt_extZero_hermMat_entry σW ⟨euclidToComplex n x, hx⟩ a b
      exact (h1.comp x (euclidToComplex n).contDiff.contDiffAt).contDiffWithinAt
    exact matEquiv.contDiff.comp_contDiffOn hpi
  have hHσ_herm (x : E2) (hx : x ∈ Ω) : (Hσ x).IsHermitian := by
    dsimp only [Hσ]
    rw [extZero_of_mem _ hx]
    exact hermMat_isHermitian hσW.invariant ⟨euclidToComplex n x, hx⟩
  have hHσ_pos (x : E2) (hx : x ∈ Ω) : (Hσ x).PosDef := by
    dsimp only [Hσ]
    rw [extZero_of_mem _ hx]
    exact hermMat_posDef hσW ⟨euclidToComplex n x, hx⟩
  let U : Set (E2 × Mat) := {p | p.1 ∈ Ω ∧ (Hσ p.1 + hermOfRealHess p.2).PosDef}
  have hU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨x, M⟩ ⟨hx, hposM⟩
    obtain ⟨δ, hδ, hδ_pos⟩ := exists_posDef_of_norm_sub_lt hposM
    let F : E2 × Mat → Matrix (Fin n) (Fin n) ℂ := fun p ↦ Hσ p.1 + hermOfRealHessCLM n p.2
    have hcont : ContinuousAt F (x, M) :=
      ((hHσ_cd.contDiffAt (hΩ.mem_nhds hx)).continuousAt.comp continuousAt_fst).add
        ((hermOfRealHessCLM n).continuous.continuousAt.comp continuousAt_snd)
    have hnhds1 : {p : E2 × Mat | p.1 ∈ Ω} ∈ 𝓝 (x, M) :=
      (hΩ.preimage continuous_fst).mem_nhds hx
    have hnhds2 : F ⁻¹' Metric.ball (F (x, M)) δ ∈ 𝓝 (x, M) :=
      hcont.preimage_mem_nhds (Metric.ball_mem_nhds _ hδ)
    filter_upwards [hnhds1, hnhds2] with ⟨y, N⟩ hyΩ hball
    rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hball
    exact ⟨hyΩ, hδ_pos _ ((hHσ_herm y hyΩ).add (hermOfRealHess_isHermitian N)) hball⟩
  let G : E2 × Mat → ℝ := fun p ↦
    Real.log ((Hσ p.1 + hermOfRealHess p.2).det.re) - Real.log ((Hσ p.1).det.re)
  have hG : ContDiffOn ℝ ∞ G U := by
    intro ⟨x, M⟩ ⟨hx, hposM⟩
    have h1 : ContDiffAt ℝ ∞ (fun p : E2 × Mat ↦ (Hσ p.1 + hermOfRealHess p.2).det.re) (x, M) := by
      have hsum : ContDiffAt ℝ ∞ (fun p : E2 × Mat ↦ Hσ p.1 + hermOfRealHessCLM n p.2) (x, M) :=
        ((hHσ_cd.contDiffAt (hΩ.mem_nhds hx)).comp (x, M) contDiffAt_fst).add
          ((hermOfRealHessCLM n).contDiff.contDiffAt.comp (x, M) contDiffAt_snd)
      exact Complex.reCLM.contDiff.contDiffAt.comp _
        ((contDiff_matrix_det n).contDiffAt.comp _ hsum)
    have h2 : ContDiffAt ℝ ∞ (fun p : E2 × Mat ↦ (Hσ p.1).det.re) (x, M) :=
      Complex.reCLM.contDiff.contDiffAt.comp _
        ((contDiff_matrix_det n).contDiffAt.comp _
          ((hHσ_cd.contDiffAt (hΩ.mem_nhds hx)).comp (x, M) contDiffAt_fst))
    have hdet1 : (Hσ x + hermOfRealHess M).det.re ≠ 0 :=
      (RCLike.pos_iff.mp hposM.det_pos).1.ne'
    have hdet2 : (Hσ x).det.re ≠ 0 :=
      (RCLike.pos_iff.mp (hHσ_pos x hx).det_pos).1.ne'
    exact ((h1.log hdet1).sub (h2.log hdet2)).contDiffWithinAt
  let f : E2 → ℝ := fun x ↦ extZero (F := ℝ) g (euclidToComplex n x)
  have hf : ContDiffOn ℝ ∞ f Ω := fun x hx ↦ by
    have h1 := contDiffAt_extZero_of_contMDiffAt (k := ∞) (hg ⟨euclidToComplex n x, hx⟩)
    exact (h1.comp x (euclidToComplex n).contDiff.contDiffAt).contDiffWithinAt
  have hu_cd2 (x : E2) (hx : x ∈ Ω) : ContDiffAt ℝ 2 u (euclidToComplex n x) := by
    have h1 : ContDiffAt ℝ 2 (u ∘ euclidToComplex n)
        ((euclidToComplex n).symm (euclidToComplex n x)) := by
      simpa using hu.1.contDiffAt (hΩ.mem_nhds hx)
    have h2 := h1.comp (euclidToComplex n x) (euclidToComplex n).symm.contDiff.contDiffAt
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
    simp [Function.comp_apply]
  have hmaps (x : E2) (hx : x ∈ Ω) : (x, TauCeti.PDE.hessMat (u ∘ euclidToComplex n) x) ∈ U := by
    refine ⟨hx, ?_⟩
    rw [hermOfRealHess_hessMat_eq_wirtHess (hu_cd2 x hx)]
    dsimp only [Hσ]
    rw [extZero_of_mem _ hx]
    exact hpos ⟨euclidToComplex n x, hx⟩
  have hpde_euclid (x : E2) (hx : x ∈ Ω) :
      G (x, TauCeti.PDE.hessMat (u ∘ euclidToComplex n) x) = f x := by
    dsimp only [G, Hσ, f]
    rw [hermOfRealHess_hessMat_eq_wirtHess (hu_cd2 x hx), extZero_of_mem _ hx,
      extZero_of_mem _ hx]
    exact hpde ⟨euclidToComplex n x, hx⟩
  have hpos_lin (x : E2) (hx : x ∈ Ω) :
      (Matrix.of fun i j : Fin (2 * n) ↦
        fderiv ℝ G (x, TauCeti.PDE.hessMat (u ∘ euclidToComplex n) x)
          (0, Pi.single i (Pi.single j (1 : ℝ)))).PosDef := by
    let M₀ := TauCeti.PDE.hessMat (u ∘ euclidToComplex n) x
    let H := Hσ x + hermOfRealHess M₀
    have hH : H.PosDef := (hmaps x hx).2
    have hH_det_pos : 0 < H.det.re := (RCLike.pos_iff.mp hH.det_pos).1
    have hH_det_im : H.det.im = 0 := (RCLike.pos_iff.mp hH.det_pos).2
    have hH_unit : IsUnit H.det := isUnit_iff_ne_zero.mpr hH.det_pos.ne'
    have hentry (i j : Fin (2 * n)) :
        fderiv ℝ G (x, M₀) (0, Pi.single i (Pi.single j (1 : ℝ))) =
          (H⁻¹ * hermOfRealHess (Pi.single i (Pi.single j (1 : ℝ)))).trace.re := by
      let Eij : Mat := Pi.single i (Pi.single j (1 : ℝ))
      let B : Matrix (Fin n) (Fin n) ℂ := hermOfRealHess Eij
      have hG_diff : DifferentiableAt ℝ G (x, M₀) :=
        (hG.contDiffAt (hU.mem_nhds (hmaps x hx))).differentiableAt (by simp)
      have hline : HasDerivAt (fun t : ℝ ↦ (x, M₀ + t • Eij)) ((0 : E2), Eij) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ M₀ + t • Eij) Eij 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Eij).const_add M₀
        simpa using ((hasDerivAt_const (0 : ℝ) x).hasFDerivAt.prodMk h1.hasFDerivAt).hasDerivAt
      have hG' : HasFDerivAt G (fderiv ℝ G (x, M₀)) (x, M₀ + (0 : ℝ) • Eij) := by
        simpa using hG_diff.hasFDerivAt
      have hcomp := hG'.comp_hasDerivAt 0 hline
      have hfun_eq : (fun t : ℝ ↦ G (x, M₀ + t • Eij)) =
          fun t : ℝ ↦ Real.log ((H + (t : ℂ) • B).det.re) - Real.log ((Hσ x).det.re) :=
        funext fun t ↦ by
          dsimp only [G, H, B]
          have hlin : hermOfRealHess (M₀ + t • Eij) = hermOfRealHess M₀ + (t : ℂ) • B := by
            rw [← hermOfRealHessCLM_apply, map_add, map_smul, hermOfRealHessCLM_apply,
              hermOfRealHessCLM_apply]
            ext a b
            dsimp only [B]
            simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
          rw [hlin, add_assoc]
      have hdet_d : HasDerivAt (fun t : ℝ ↦ (H + (t : ℂ) • B).det) (H.det * (H⁻¹ * B).trace) 0 := by
        have hfac : (fun t : ℝ ↦ (H + (t : ℂ) • B).det) =
            fun t : ℝ ↦ H.det * (1 + (t : ℂ) • (H⁻¹ * B)).det := funext fun t ↦ by
          rw [← Matrix.det_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
            ← Matrix.mul_assoc, Matrix.mul_nonsing_inv H hH_unit, Matrix.one_mul]
        rw [hfac]
        exact (hasDerivAt_det_one_add_smul (H⁻¹ * B)).const_mul H.det
      have hre_d : HasDerivAt (fun t : ℝ ↦ (H + (t : ℂ) • B).det.re)
          (H.det.re * (H⁻¹ * B).trace.re) 0 := by
        have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hdet_d
        have hmul_re : (H.det * (H⁻¹ * B).trace).re = H.det.re * (H⁻¹ * B).trace.re := by
          rw [Complex.mul_re, hH_det_im]; ring
        simpa [Function.comp_def, hmul_re] using h1
      have hlog_d : HasDerivAt
          (fun t : ℝ ↦ Real.log ((H + (t : ℂ) • B).det.re) - Real.log ((Hσ x).det.re))
          ((H⁻¹ * B).trace.re) 0 := by
        have hlog0 : HasDerivAt Real.log (H.det.re)⁻¹
            ((fun t : ℝ ↦ (H + (t : ℂ) • B).det.re) 0) := by
          simpa [zero_smul, add_zero] using Real.hasDerivAt_log hH_det_pos.ne'
        have h1 := hlog0.comp (0 : ℝ) hre_d
        have hsimp : (H.det.re)⁻¹ * (H.det.re * (H⁻¹ * B).trace.re) = (H⁻¹ * B).trace.re :=
          inv_mul_cancel_left₀ hH_det_pos.ne' _
        simpa [Function.comp_def, hsimp] using h1.sub_const (Real.log ((Hσ x).det.re))
      have hcomp' : HasDerivAt (fun t : ℝ ↦ G (x, M₀ + t • Eij)) (fderiv ℝ G (x, M₀) (0, Eij)) 0 :=
        hcomp
      rw [hfun_eq] at hcomp'
      exact hcomp'.unique hlog_d
    have hmat_eq :
        (Matrix.of fun i j : Fin (2 * n) ↦
          fderiv ℝ G (x, M₀) (0, Pi.single i (Pi.single j (1 : ℝ)))) =
        Matrix.of fun i j : Fin (2 * n) ↦
          (H⁻¹ * hermOfRealHess (Pi.single i (Pi.single j (1 : ℝ)))).trace.re := by
      ext i j; exact hentry i j
    rw [hmat_eq]
    exact posDef_linearization_logDet hH
  have hboot := TauCeti.PDE.contDiffOn_infty_of_nonlinear_elliptic (d := 2 * n) (by omega)
    hα hα1 hΩ hU hG hf hu hmaps hpde_euclid hpos_lin
  have hcomp : ContDiffOn ℝ ∞ ((u ∘ euclidToComplex n) ∘ (euclidToComplex n).symm)
      (W : Set (Fin n → ℂ)) :=
    hboot.comp (euclidToComplex n).symm.contDiff.contDiffOn fun z hz ↦ by
      change euclidToComplex n ((euclidToComplex n).symm z) ∈ (W : Set (Fin n → ℂ))
      simpa using hz
  exact hcomp.congr fun z _ ↦ by simp [Function.comp_apply]

/-- **Global smooth nonlinear elliptic bootstrap for complex Monge–Ampère**: if
`u : ManifoldCkHolder 2 A α` (`0 < α < 1`) satisfies the complex Monge–Ampère equation and
strict positivity in every holomorphic atlas chart `atlasHoloChart A hn j`, then `u` is smooth
(`C^∞`), `σ.perturbedForm ⟨u, hu⟩` is Kähler, and `(σ + i∂∂̄ u)^n = e^g σ^n` globally on `M`. -/
theorem contMDiff_of_mongeAmpere_holder [T2Space M]
    {n : ℕ} (hn_pos : 1 ≤ n) (hn : Module.finrank ℂ E = n)
    (A : TauCeti.Manifold.ManifoldAtlas 𝓘(ℝ, E) M) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (u : TauCeti.Manifold.ManifoldCkHolder 2 A α)
    (hpos : ∀ (j : Fin A.count) (z : atlasHoloDom A hn j),
      (hermMat (atlasPullbackForm A hn σ j) z +
        wirtHess (extZero (F := ℝ) (fun w : atlasHoloDom A hn j ↦
          u (atlasHoloChart A hn j w))) z.1).PosDef)
    (hpde : ∀ (j : Fin A.count) (z : atlasHoloDom A hn j),
      Real.log ((hermMat (atlasPullbackForm A hn σ j) z +
          wirtHess (extZero (F := ℝ) (fun w : atlasHoloDom A hn j ↦
            u (atlasHoloChart A hn j w))) z.1).det.re) -
        Real.log ((hermMat (atlasPullbackForm A hn σ j) z).det.re) =
      g (atlasHoloChart A hn j z)) :
    ∃ (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (u : M → ℝ)),
      let φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨u, hu⟩
      (σ.perturbedForm φ).IsKahlerForm E ∧
      ∀ x : M, ((σ.perturbedForm φ).wedgePow n).1 x = Real.exp (g x) • (σ.wedgePow n).1 x := by
  have hu_smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (u : M → ℝ) := by
    intro x
    obtain ⟨j, hx_open⟩ := exists_mem_chartOpen A x
    have hx_open2 : x ∈ A.chartOpen2 j := A.chartOpen_subset_chartOpen2 j hx_open
    have hx_b2 : A.chartCoord j x ∈ A.chartBall2 j := A.chartCoord_mem_chartBall2 j hx_open2
    let w₀ : atlasHoloDom A hn j :=
      ⟨(atlasHoloEquiv E hn).symm (A.chartCoord j x), by
        rw [mem_atlasHoloDom, ContinuousLinearEquiv.apply_symm_apply]; exact hx_b2⟩
    have hψ_w₀ : atlasHoloChart A hn j w₀ = x := by
      rw [atlasHoloChart_apply, ContinuousLinearEquiv.apply_symm_apply]
      exact A.chartInv_chartCoord j (A.chartOpen2_subset_chartOpen3 j hx_open2)
    let L : EuclideanSpace ℝ (Fin (2 * n)) ≃L[ℝ]
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
      (euclidToComplex n).trans (atlasHoloEquiv E hn)
    let u_j : (Fin n → ℂ) → ℝ :=
      extZero (F := ℝ) (fun w : atlasHoloDom A hn j ↦ u (atlasHoloChart A hn j w))
    have hu_loc_A : TauCeti.PDE.LocallyContDiffHolderOn 2 α
        (u ∘ TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center j)) (A.chartBall2 j) :=
      u.locallyContDiffHolderOn_comp_chartInv hα1.le (A.center j) (A.isOpen_chartBall2 j)
        (A.mapsTo_chartBall2 j)
    have hu_loc_L : TauCeti.PDE.LocallyContDiffHolderOn 2 α (u_j ∘ euclidToComplex n)
        (euclidToComplex n ⁻¹' (atlasHoloDom A hn j : Set (Fin n → ℂ))) := by
      have hpre : euclidToComplex n ⁻¹' (atlasHoloDom A hn j : Set (Fin n → ℂ)) =
          L ⁻¹' A.chartBall2 j := rfl
      rw [hpre]
      have h1 := locallyContDiffHolderOn_comp_cle L (A.isOpen_chartBall2 j) hu_loc_A
      refine h1.congr_of_isOpen ((A.isOpen_chartBall2 j).preimage L.continuous) fun y hy ↦ ?_
      dsimp only [Function.comp_apply, u_j, L]
      rw [extZero_of_mem _ hy]
      rfl
    have hψ := atlasHoloChart_isLocalDiffeomorph A hn j
    have hσj : (atlasPullbackForm A hn σ j).IsKahlerForm (Fin n → ℂ) :=
      hσ.mpullback_of_isLocalDiffeomorph hψ
    have hgj : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞
        (fun w : atlasHoloDom A hn j ↦ g (atlasHoloChart A hn j w)) :=
      g.contMDiff.comp (by simpa using hψ.contMDiff.restrictScalars ℝ)
    have hu_cd := contDiffOn_infty_of_mongeAmpere_local hn_pos hα hα1 hσj hgj hu_loc_L
      (hpos j) (hpde j)
    have hcoord_md : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℂ) ∞
        (fun y : M ↦ (atlasHoloEquiv E hn).symm (A.chartCoord j y)) x :=
      ((atlasHoloEquiv E hn).symm.contDiff.contMDiff (A.chartCoord j x)).comp x
        (((A.contMDiffOn_chartCoord j).mono (A.chartOpen2_subset_chartOpen3 j) x
          hx_open2).contMDiffAt ((A.isOpen_chartOpen2 j).mem_nhds hx_open2))
    have hu_at : ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ u_j w₀.1 :=
      contMDiffAt_iff_contDiffAt.mpr
        (hu_cd.contDiffAt ((atlasHoloDom A hn j).isOpen.mem_nhds w₀.2))
    have hcomp_md : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
        (fun y : M ↦ u_j ((atlasHoloEquiv E hn).symm (A.chartCoord j y))) x :=
      hu_at.comp x hcoord_md
    refine hcomp_md.congr_of_eventuallyEq ?_
    filter_upwards [(A.isOpen_chartOpen2 j).mem_nhds hx_open2] with y hy
    have hy_b2 : A.chartCoord j y ∈ A.chartBall2 j := A.chartCoord_mem_chartBall2 j hy
    have hy_dom : (atlasHoloEquiv E hn).symm (A.chartCoord j y) ∈ atlasHoloDom A hn j := by
      rw [mem_atlasHoloDom, ContinuousLinearEquiv.apply_symm_apply]; exact hy_b2
    dsimp only [u_j]
    rw [extZero_of_mem _ hy_dom, atlasHoloChart_apply, ContinuousLinearEquiv.apply_symm_apply,
      A.chartInv_chartCoord j (A.chartOpen2_subset_chartOpen3 j hy)]
  let φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨u, hu_smooth⟩
  let τ := σ.perturbedForm φ
  have hτ_inv : τ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M) :=
    hσ.invariant.perturbedForm φ
  have hchart_herm (j : Fin A.count) (z : atlasHoloDom A hn j) :
      hermMat (atlasPullbackForm A hn τ j) z =
        hermMat (atlasPullbackForm A hn σ j) z +
          wirtHess (extZero (F := ℝ) (fun w : atlasHoloDom A hn j ↦
            u (atlasHoloChart A hn j w))) z.1 := by
    have hψ := atlasHoloChart_isLocalDiffeomorph A hn j
    have hψR : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) ∞ (atlasHoloChart A hn j) := by
      simpa using hψ.contMDiff.restrictScalars ℝ
    have hpull : atlasPullbackForm A hn τ j =
        atlasPullbackForm A hn σ j +
          realIDelDelBar (Fin n → ℂ) (φ.comp ⟨atlasHoloChart A hn j, hψR⟩) := by
      dsimp only [atlasPullbackForm, τ]
      rw [SmoothTwoForm.perturbedForm_def, map_add, mpullback_realIDelDelBar hψ.contMDiff φ]
    rw [hpull, hermMat_add, ← wirtHess_eq_hermMat_realIDelDelBar]
    rfl
  have hτ_kahler : τ.IsKahlerForm E := by
    rw [hσ.isKahler_perturbedForm_iff, SmoothTwoForm.mem_kahlerPotentials_iff,
      SmoothTwoForm.tames_iff]
    intro x v hv
    obtain ⟨j, hx_open⟩ := exists_mem_chartOpen A x
    have hx_open2 : x ∈ A.chartOpen2 j := A.chartOpen_subset_chartOpen2 j hx_open
    have hx_b2 : A.chartCoord j x ∈ A.chartBall2 j := A.chartCoord_mem_chartBall2 j hx_open2
    obtain ⟨w₀, hψ_w₀⟩ : ∃ w₀ : atlasHoloDom A hn j, atlasHoloChart A hn j w₀ = x :=
      ⟨⟨(atlasHoloEquiv E hn).symm (A.chartCoord j x), by
          rw [mem_atlasHoloDom, ContinuousLinearEquiv.apply_symm_apply]; exact hx_b2⟩, by
        rw [atlasHoloChart_apply, ContinuousLinearEquiv.apply_symm_apply]
        exact A.chartInv_chartCoord j (A.chartOpen2_subset_chartOpen3 j hx_open2)⟩
    subst hψ_w₀
    have hψ := atlasHoloChart_isLocalDiffeomorph A hn j
    have hψR : IsLocalDiffeomorph 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) ∞ (atlasHoloChart A hn j) :=
      hψ.restrictScalars ℝ
    obtain ⟨Dψ, hDψ⟩ := hψR.isInvertible_mfderiv (by simp) w₀
    obtain ⟨v₀, hv₀_eq⟩ := Dψ.surjective v
    have hmf_v₀ : mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) (atlasHoloChart A hn j) w₀ v₀ = v := by
      rw [← hDψ]; exact hv₀_eq
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0; subst h0
      exact hv (by rw [← hmf_v₀, map_zero])
    have hJ :=
      isPseudoholomorphic_ofComplexManifold_iff.mpr (hψ.contMDiff.mdifferentiable (by simp))
    have hpull_eval : (atlasPullbackForm A hn τ j).eval₂ w₀ v₀
        ((SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ)
          (atlasHoloDom A hn j)).toEndomorphism w₀ v₀) =
        τ.eval₂ (atlasHoloChart A hn j w₀) v
          ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism
            (atlasHoloChart A hn j w₀) v) := by
      dsimp only [atlasPullbackForm]
      rw [SmoothForm.eval₂_mpullback]
      have hcomm := (isPseudoholomorphic_iff.mp hJ w₀).mfderiv_apply_commute v₀
      change (τ.eval₂ (atlasHoloChart A hn j w₀)
        (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) (atlasHoloChart A hn j) w₀ v₀)
        (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) (atlasHoloChart A hn j) w₀
          ((SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ)
            (atlasHoloDom A hn j)).toEndomorphism w₀ v₀))) = _
      rw [hcomm, hmf_v₀]
    change 0 < τ.eval₂ (atlasHoloChart A hn j w₀) v
      ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism
        (atlasHoloChart A hn j w₀) v)
    let v₀' : Fin n → ℂ := v₀
    have hv₀'_ne : v₀' ≠ 0 := hv₀_ne
    have hJ_v₀ : ((SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ)
        (atlasHoloDom A hn j)).toEndomorphism w₀) v₀ = (Complex.I • v₀' : Fin n → ℂ) :=
      SmoothAlmostComplexStructure.ofComplexManifold_apply (E := Fin n → ℂ)
        (M := atlasHoloDom A hn j) w₀ v₀'
    rw [← hpull_eval, hJ_v₀]
    have hτj_inv : (atlasPullbackForm A hn τ j).Invariant
        (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) (atlasHoloDom A hn j)) := by
      rw [SmoothTwoForm.invariant_iff]
      intro y u₁ u₂
      dsimp only [atlasPullbackForm]
      rw [SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback,
        (isPseudoholomorphic_iff.mp hJ y).mfderiv_apply_commute,
        (isPseudoholomorphic_iff.mp hJ y).mfderiv_apply_commute]
      exact SmoothTwoForm.invariant_iff.mp hτ_inv (atlasHoloChart A hn j y) _ _
    have hdot := dotProduct_star_hermMat_mulVec hτj_inv w₀ v₀' v₀'
    rw [SmoothBundleForm.eval₂_self, Complex.ofReal_zero, mul_zero, add_zero] at hdot
    have hpos_j := hpos j w₀
    rw [← hchart_herm j w₀] at hpos_j
    have hre_pos := (RCLike.pos_iff.mp ((Matrix.posDef_iff_dotProduct_mulVec.mp hpos_j).2
      hv₀'_ne)).1
    rw [hdot] at hre_pos
    simpa [v₀'] using hre_pos
  refine ⟨hu_smooth, hτ_kahler, fun x ↦ ?_⟩
  obtain ⟨j, hx_open⟩ := exists_mem_chartOpen A x
  have hx_open2 : x ∈ A.chartOpen2 j := A.chartOpen_subset_chartOpen2 j hx_open
  have hx_b2 : A.chartCoord j x ∈ A.chartBall2 j := A.chartCoord_mem_chartBall2 j hx_open2
  obtain ⟨w₀, hψ_w₀⟩ : ∃ w₀ : atlasHoloDom A hn j, atlasHoloChart A hn j w₀ = x :=
    ⟨⟨(atlasHoloEquiv E hn).symm (A.chartCoord j x), by
        rw [mem_atlasHoloDom, ContinuousLinearEquiv.apply_symm_apply]; exact hx_b2⟩, by
      rw [atlasHoloChart_apply, ContinuousLinearEquiv.apply_symm_apply]
      exact A.chartInv_chartCoord j (A.chartOpen2_subset_chartOpen3 j hx_open2)⟩
  subst hψ_w₀
  have hψ := atlasHoloChart_isLocalDiffeomorph A hn j
  have hψR : IsLocalDiffeomorph 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) ∞ (atlasHoloChart A hn j) :=
    hψ.restrictScalars ℝ
  have hσj : (atlasPullbackForm A hn σ j).IsKahlerForm (Fin n → ℂ) :=
    hσ.mpullback_of_isLocalDiffeomorph hψ
  have hτj : (atlasPullbackForm A hn τ j).IsKahlerForm (Fin n → ℂ) :=
    hτ_kahler.mpullback_of_isLocalDiffeomorph hψ
  have hdet_eq : (hermMat (atlasPullbackForm A hn τ j) w₀).det.re =
      Real.exp (g (atlasHoloChart A hn j w₀)) *
        (hermMat (atlasPullbackForm A hn σ j) w₀).det.re := by
    have hlog := hpde j w₀
    rw [← hchart_herm j w₀] at hlog
    have hdet_σ : 0 < (hermMat (atlasPullbackForm A hn σ j) w₀).det.re :=
      (RCLike.pos_iff.mp (hermMat_posDef hσj w₀).det_pos).1
    have hdet_τ : 0 < (hermMat (atlasPullbackForm A hn τ j) w₀).det.re :=
      (RCLike.pos_iff.mp (hermMat_posDef hτj w₀).det_pos).1
    have hexp := congrArg Real.exp hlog
    rw [Real.exp_sub, Real.exp_log hdet_τ, Real.exp_log hdet_σ] at hexp
    exact (div_eq_iff hdet_σ.ne').mp hexp
  -- Two top-degree `(2n)`-forms at `x` agree iff their pullbacks along `ψ` agree on a basis.
  have hpull_eq : ((atlasPullbackForm A hn τ j).wedgePow n).1 w₀ (interleaveStd n) =
      Real.exp (g (atlasHoloChart A hn j w₀)) *
        ((atlasPullbackForm A hn σ j).wedgePow n).1 w₀ (interleaveStd n) := by
    rw [wedgePow_interleaveStd_eq_factorial_mul_det_re hτj.invariant w₀,
      wedgePow_interleaveStd_eq_factorial_mul_det_re hσj.invariant w₀, hdet_eq]
    ring
  obtain ⟨Dψ, hDψ⟩ := hψR.isInvertible_mfderiv (by simp) w₀
  let eIdx : Fin n × Fin 2 ≃ Fin (2 * n) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))
  let B₀ : Module.Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, Fin n → ℂ) w₀) :=
    (stdRealBasis n).reindex eIdx
  have hB₀ : (B₀ : Fin (2 * n) → TangentSpace 𝓘(ℝ, Fin n → ℂ) w₀) = interleaveStd n := by
    funext r
    change ((stdRealBasis n).reindex eIdx) r = interleave (stdRealBasis n) r
    rw [Module.Basis.reindex_apply]
    simp only [eIdx, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply, interleave_apply]
  let Bx : Module.Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) (atlasHoloChart A hn j w₀)) :=
    B₀.map Dψ.toLinearEquiv
  have hBx_apply (k : Fin (2 * n)) :
      Bx k = mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) (atlasHoloChart A hn j) w₀ (interleaveStd n k) := by
    simp only [Bx, Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv]
    rw [congrFun hB₀ k, ← hDψ]
    rfl
  have hwp_val (α : SmoothTwoForm 𝓘(ℝ, E) M) :
      ((atlasPullbackForm A hn α j).wedgePow n).1 w₀ (interleaveStd n) =
        (α.wedgePow n).1 (atlasHoloChart A hn j w₀) Bx := by
    let ivTS : Fin (2 * n) → TangentSpace 𝓘(ℝ, Fin n → ℂ) w₀ := interleaveStd n
    have h1 := congrArg (fun (η : SmoothForm 𝓘(ℝ, Fin n → ℂ) (atlasHoloDom A hn j) ℝ (2 * n)) ↦
        η.1 w₀ ivTS)
      (mpullback_wedgePow (atlasHoloChart A hn j) hψR.contMDiff α n)
    change ((atlasPullbackForm A hn α j).wedgePow n).1 w₀ ivTS = _
    dsimp only [atlasPullbackForm]
    rw [← h1, SmoothForm.coe_mpullback, TauCeti.mpullback_apply]
    congr 1; funext k; exact (hBx_apply k).symm
  rw [hwp_val τ, hwp_val σ] at hpull_eq
  ext v
  have h1 := congrArg
    (fun (f : AlternatingMap ℝ (TangentSpace 𝓘(ℝ, E) (atlasHoloChart A hn j w₀)) ℝ (Fin (2 * n))) ↦
      f v)
    (AlternatingMap.eq_smul_basis_det Bx
      ((τ.wedgePow n).1 (atlasHoloChart A hn j w₀)).toAlternatingMap)
  have h2 := congrArg
    (fun (f : AlternatingMap ℝ (TangentSpace 𝓘(ℝ, E) (atlasHoloChart A hn j w₀)) ℝ (Fin (2 * n))) ↦
      f v)
    (AlternatingMap.eq_smul_basis_det Bx
      ((σ.wedgePow n).1 (atlasHoloChart A hn j w₀)).toAlternatingMap)
  simp only [smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.coe_toAlternatingMap, ContinuousAlternatingMap.smul_apply] at h1 h2 ⊢
  rw [h1, h2, hpull_eq, mul_assoc]

end HolomorphicAtlasAndBootstrap

end TauCeti

end
