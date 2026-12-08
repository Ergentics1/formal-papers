/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.CharacteristicForm
public import TauCeti.Geometry.Manifold.DeRham.Harmonic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.Orientation.Pullback
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
public import TauCeti.Geometry.Manifold.ContMDiff.Parametrization
public import TauCeti.Geometry.Manifold.DeRham.DegreeZero

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Logic.Small.Defs
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

/-!
# Model and universe reduction for Hodge and Chern–Gauss–Bonnet

Reduces `TauCeti.atiyahSinger_hodge_gaussBonnet_chern` from an arbitrary boundaryless smooth
Riemannian manifold `(M : Type u)` over an arbitrary model `I : ModelWithCorners ℝ E H` to a
positive-dimensional compact oriented smooth Riemannian manifold `(M₀ : Type 0)` modelled on
`EuclideanSpace ℝ (Fin m)` (`𝓡 m`).
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter MeasureTheory Module Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold

namespace TauCeti

/-! ### 1. Isometry invariance of Hodge data, CGB density, and Riemannian volume -/

section IsometryInvariance

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- Pulling back a `k`-form along an orientation-preserving Riemannian isometry commutes with the
Hodge star. -/
theorem SmoothForm.mpullback_hodgeStar {m k l : ℕ}
    (Φ : RiemannianIsometry I J M N)
    (oM : Manifold.Orientation I M (Fin m)) (oN : Manifold.Orientation J N (Fin m))
    (ho : ∀ x, Manifold.Orientation.IsOrientationPreservingAt oM oN Φ x)
    (hkl : k + l = m) (α : SmoothForm J N ℝ k) :
    SmoothForm.mpullback Φ Φ.toDiffeomorph.contMDiff (SmoothForm.hodgeStar oN hkl α) =
      SmoothForm.hodgeStar oM hkl (SmoothForm.mpullback Φ Φ.toDiffeomorph.contMDiff α) := by
  ext x w
  rw [SmoothForm.mpullback_apply, SmoothForm.coe_hodgeStar, RoughForm.hodgeStar_apply,
    SmoothForm.coe_hodgeStar, RoughForm.hodgeStar_apply]
  obtain ⟨L, hL⟩ := Φ.isLocalRiemannianIsometry.exists_linearIsometryEquiv_eq_mfderiv x
  let hM : Fact (Module.finrank ℝ (TangentSpace I x) = m) := oM.fact_finrank_tangentSpace x
  let hN : Fact (Module.finrank ℝ (TangentSpace J (Φ x)) = m) :=
    oN.fact_finrank_tangentSpace (Φ x)
  let bM : OrthonormalBasis (Fin m) ℝ (TangentSpace I x) :=
    (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr hM.out)
  let bN : OrthonormalBasis (Fin m) ℝ (TangentSpace J (Φ x)) := bM.map L
  have horM : _root_.Orientation.map (Fin m) L.toLinearEquiv (oM.orientationAt x) =
      oN.orientationAt (Φ x) := by
    obtain ⟨D, hD, hmap⟩ :=
      (Manifold.Orientation.isOrientationPreservingAt_iff oM oN Φ x).mp (ho x)
    have hLD : L.toLinearEquiv = D.toLinearEquiv := by
      ext v
      have h1 : (L : TangentSpace I x →L[ℝ] TangentSpace J (Φ x)) v =
          (D : TangentSpace I x →L[ℝ] TangentSpace J (Φ x)) v := by
        rw [show (L : TangentSpace I x →L[ℝ] TangentSpace J (Φ x)) = mfderiv I J Φ x from by
          ext u; exact hL u, hD]
      exact h1
    rw [hLD]
    exact hmap
  have hvol_eq : (oN.orientationAt (Φ x)).volumeForm bN.toBasis =
      (oM.orientationAt x).volumeForm bM.toBasis := by
    have hmap_b : bN.toBasis = bM.toBasis.map L.toLinearEquiv := bM.toBasis_map L
    by_cases hpos : bM.toBasis.orientation = oM.orientationAt x
    · have hposN : bN.toBasis.orientation = oN.orientationAt (Φ x) := by
        rw [hmap_b, Module.Basis.orientation_map, hpos, horM]
      rw [Orientation.volumeForm_robust _ bN hposN, Orientation.volumeForm_robust _ bM hpos,
        Module.Basis.det_self, Module.Basis.det_self]
    · have hnegN : bN.toBasis.orientation ≠ oN.orientationAt (Φ x) := by
        intro hEq
        apply hpos
        rw [hmap_b, Module.Basis.orientation_map] at hEq
        exact (_root_.Orientation.map (Fin m) L.toLinearEquiv).injective (hEq.trans horM.symm)
      rw [Orientation.volumeForm_robust_neg _ bN hnegN,
        Orientation.volumeForm_robust_neg _ bM hpos]
      simp only [neg_apply, Module.Basis.det_self]
  have hgramM : Matrix.gram ℝ bM.toBasis = 1 := by
    ext i j
    simp [Matrix.gram_apply, Matrix.one_apply, OrthonormalBasis.coe_toBasis,
      orthonormal_iff_ite.mp bM.orthonormal]
  have hgramN : Matrix.gram ℝ bN.toBasis = 1 := by
    ext i j
    simp [Matrix.gram_apply, Matrix.one_apply, OrthonormalBasis.coe_toBasis,
      orthonormal_iff_ite.mp bN.orthonormal]
  rw [Orientation.formHodgeStar_apply_eq_volumeForm_mul_sum _ _ bN.toBasis,
    Orientation.formHodgeStar_apply_eq_volumeForm_mul_sum _ _ bM.toBasis,
    hvol_eq, hgramN, hgramM, inv_one]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hα : α.1 (Φ x) (bN.toBasis ∘ powersetCard.ofFinEmbEquiv.symm s) =
      (SmoothForm.mpullback Φ Φ.toDiffeomorph.contMDiff α).1 x
        (bM.toBasis ∘ powersetCard.ofFinEmbEquiv.symm s) := by
    rw [SmoothForm.mpullback_apply]
    congr 1
    funext i
    simp [bN, OrthonormalBasis.coe_toBasis, hL]
  rw [hα]
  congr 1
  have hdet : ∀ u : Fin m → TangentSpace I x, bN.toBasis.det (L ∘ u) = bM.toBasis.det u := by
    intro u
    rw [bM.toBasis_map L, Module.Basis.det_map]
    simp [Function.comp_def]
  rw [← hdet]
  congr 1
  funext j
  simp only [Function.comp_apply, Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  revert j
  intro j
  refine Fin.addCases (m := k) (n := l)
    (motive := fun t ↦
      Fin.append (fun i ↦ bN.toBasis (powersetCard.ofFinEmbEquiv.symm s i))
        (fun i ↦ mfderiv I J Φ x (w i)) t =
      L (Fin.append (fun i ↦ bM.toBasis (powersetCard.ofFinEmbEquiv.symm s i)) w t))
    (fun i ↦ by simp [Fin.append_left, bN, OrthonormalBasis.coe_toBasis])
    (fun i ↦ by simp [Fin.append_right, hL])
    (Fin.cast hkl.symm j)

/-- Pulling back along an orientation-preserving Riemannian isometry commutes with the
codifferential. -/
theorem SmoothForm.mpullback_codifferential {m k l : ℕ}
    (Φ : RiemannianIsometry I J M N)
    (oM : Manifold.Orientation I M (Fin m)) (oN : Manifold.Orientation J N (Fin m))
    (ho : ∀ x, Manifold.Orientation.IsOrientationPreservingAt oM oN Φ x)
    (hkl : k + 1 + l = m) (β : SmoothForm J N ℝ (k + 1)) :
    SmoothForm.mpullback Φ Φ.toDiffeomorph.contMDiff (SmoothForm.codifferential oN hkl β) =
      SmoothForm.codifferential oM hkl (SmoothForm.mpullback Φ Φ.toDiffeomorph.contMDiff β) := by
  have hlk : l + 1 + k = m := by omega
  rw [SmoothForm.codifferential_apply oN hkl hlk, SmoothForm.codifferential_apply oM hkl hlk,
    map_smul, SmoothForm.mpullback_hodgeStar Φ oM oN ho hlk,
    ← SmoothForm.mextDerivₗ_mpullback, SmoothForm.mpullback_hodgeStar Φ oM oN ho hkl]

/-- Pulling back along an orientation-preserving Riemannian isometry commutes with the Hodge
Laplacian. -/
theorem SmoothForm.mpullback_hodgeLaplacian {m k l : ℕ}
    (Φ : RiemannianIsometry I J M N)
    (oM : Manifold.Orientation I M (Fin m)) (oN : Manifold.Orientation J N (Fin m))
    (ho : ∀ x, Manifold.Orientation.IsOrientationPreservingAt oM oN Φ x)
    (hkl : k + l = m) (α : SmoothForm J N ℝ k) :
    SmoothForm.mpullback Φ Φ.toDiffeomorph.contMDiff (SmoothForm.hodgeLaplacian oN hkl α) =
      SmoothForm.hodgeLaplacian oM hkl (SmoothForm.mpullback Φ Φ.toDiffeomorph.contMDiff α) := by
  rcases k with _ | k <;> rcases l with _ | l
  · simp
  · rw [SmoothForm.hodgeLaplacian_zero_add_one oN hkl (by omega),
      SmoothForm.hodgeLaplacian_zero_add_one oM hkl (by omega),
      SmoothForm.mpullback_codifferential Φ oM oN ho, SmoothForm.mextDerivₗ_mpullback]
  · rw [SmoothForm.hodgeLaplacian_add_one_zero, SmoothForm.hodgeLaplacian_add_one_zero,
      ← SmoothForm.mextDerivₗ_mpullback, SmoothForm.mpullback_codifferential Φ oM oN ho]
  · rw [SmoothForm.hodgeLaplacian_add_one_add_one oN hkl (by omega),
      SmoothForm.hodgeLaplacian_add_one_add_one oM hkl (by omega),
      map_add, SmoothForm.mpullback_codifferential Φ oM oN ho,
      ← SmoothForm.mextDerivₗ_mpullback, ← SmoothForm.mextDerivₗ_mpullback,
      SmoothForm.mpullback_codifferential Φ oM oN ho]

/-- Orientation-preserving Riemannian isometries preserve the Hodge theorem conclusions. -/
theorem hodge_of_riemannianIsometry [CompactSpace M] [BoundarylessManifold I M] [T2Space M]
    [CompactSpace N] [BoundarylessManifold J N] [T2Space N]
    {m k l : ℕ} (Φ : RiemannianIsometry I J M N)
    (oM : Manifold.Orientation I M (Fin m)) (oN : Manifold.Orientation J N (Fin m))
    (ho : ∀ x, Manifold.Orientation.IsOrientationPreservingAt oM oN Φ x)
    (hkl : k + l = m)
    (hN : FiniteDimensional ℝ (harmonicForms oN hkl) ∧
      Function.Bijective (harmonicForms.toDeRhamCohomology oN hkl)) :
    FiniteDimensional ℝ (harmonicForms oM hkl) ∧
      Function.Bijective (harmonicForms.toDeRhamCohomology oM hkl) := by
  have ho_symm :
      ∀ y, Manifold.Orientation.IsOrientationPreservingAt oN oM Φ.symm y := fun y ↦ by
    simpa [RiemannianIsometry.coe_symm] using
      (ho (Φ.toDiffeomorph.symm y)).diffeomorph_symm (e := Φ.toDiffeomorph) (by simp)
  let eH : harmonicForms oN hkl ≃ₗ[ℝ] harmonicForms oM hkl :=
    { toFun := fun α ↦ ⟨SmoothForm.mpullback Φ Φ.toDiffeomorph.contMDiff α.1, by
        rw [mem_harmonicForms, ← SmoothForm.mpullback_hodgeLaplacian Φ oM oN ho hkl,
          (mem_harmonicForms oN hkl α.1).mp α.2, map_zero]⟩
      invFun := fun β ↦ ⟨SmoothForm.mpullback Φ.symm Φ.symm.toDiffeomorph.contMDiff β.1, by
        rw [mem_harmonicForms, ← SmoothForm.mpullback_hodgeLaplacian Φ.symm oN oM ho_symm hkl,
          (mem_harmonicForms oM hkl β.1).mp β.2, map_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _)
      left_inv := fun α ↦ Subtype.ext (by
        simpa [RiemannianIsometry.coe_symm] using
          SmoothForm.mpullback_symm_mpullback Φ.toDiffeomorph α.1)
      right_inv := fun β ↦ Subtype.ext (by
        simpa [RiemannianIsometry.coe_symm] using
          SmoothForm.mpullback_mpullback_symm Φ.toDiffeomorph β.1) }
  let _ : FiniteDimensional ℝ (harmonicForms oN hkl) := hN.1
  have hfin : FiniteDimensional ℝ (harmonicForms oM hkl) := eH.finiteDimensional
  refine ⟨hfin, ?_⟩
  let eC := deRhamCohomology.equivOfDiffeomorph Φ.toDiffeomorph k
  have hcomm : ∀ α : harmonicForms oN hkl,
      harmonicForms.toDeRhamCohomology oM hkl (eH α) =
        eC (harmonicForms.toDeRhamCohomology oN hkl α) := by
    intro α
    rw [harmonicForms.toDeRhamCohomology_apply, harmonicForms.toDeRhamCohomology_apply,
      deRhamCohomology.equivOfDiffeomorph_apply, deRhamCohomology.map_mk]
    congr 1
    apply Subtype.ext
    rw [closedForms.coe_mpullback]
    rfl
  have hcomp : harmonicForms.toDeRhamCohomology oM hkl ∘ eH =
      eC ∘ harmonicForms.toDeRhamCohomology oN hkl := funext hcomm
  have hbij_comp : Function.Bijective (harmonicForms.toDeRhamCohomology oM hkl ∘ eH) := by
    rw [hcomp]
    exact eC.bijective.comp hN.2
  refine ⟨fun a b h ↦ ?_, fun c ↦ ?_⟩
  · obtain ⟨a', rfl⟩ := eH.surjective a
    obtain ⟨b', rfl⟩ := eH.surjective b
    exact congrArg eH (hbij_comp.1 h)
  · obtain ⟨a', ha'⟩ := hbij_comp.2 c
    exact ⟨eH a', ha'⟩

/-- Smooth Riemannian isometries preserve the Chern–Gauss–Bonnet Euler density pointwise. -/
theorem chernGaussBonnetDensity_map_of_riemannianIsometry [T2Space M] [T2Space N]
    {r : ℕ} (hdimM : Module.finrank ℝ E = 2 * r) (hdimN : Module.finrank ℝ F = 2 * r)
    (Φ : RiemannianIsometry I J M N) (x : M) :
    chernGaussBonnetDensity J N r hdimN (Φ x) = chernGaussBonnetDensity I M r hdimM x := by
  obtain ⟨L, hL⟩ := Φ.isLocalRiemannianIsometry.exists_linearIsometryEquiv_eq_mfderiv x
  let eM : OrthonormalBasis (Fin (2 * r)) ℝ (TangentSpace I x) :=
    (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
      (finCongr ((TauCeti.finrank_tangentSpace (I := I) x).trans hdimM))
  let eN : OrthonormalBasis (Fin (2 * r)) ℝ (TangentSpace J (Φ x)) := eM.map L
  rw [chernGaussBonnetDensity_eq_of_orthonormalBasis J N r hdimN (Φ x) eN,
    chernGaussBonnetDensity_eq_of_orthonormalBasis I M r hdimM x eM]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  simp only [eN, OrthonormalBasis.map_apply, hL]
  exact Φ.isLocalRiemannianIsometry.inner_curvatureTensor_mfderiv x _ _ _ _

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- A smooth Riemannian isometry onto a manifold modelled on `EuclideanSpace ℝ (Fin m)` preserves
the Riemannian volume measure. -/
theorem RiemannianIsometry.measurePreserving_riemannianVolume_euclidean
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {m : ℕ} {N₀ : Type*} [TopologicalSpace N₀]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) N₀] [IsManifold (𝓡 m) ∞ N₀]
    [MeasurableSpace N₀] [BorelSpace N₀] [LindelofSpace N₀]
    [RiemannianBundle (fun y : N₀ ↦ TangentSpace (𝓡 m) y)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin m))
      (fun y : N₀ ↦ TangentSpace (𝓡 m) y)]
    (hdim : Module.finrank ℝ E = m)
    (Φ : RiemannianIsometry I (𝓡 m) M N₀) :
    MeasurePreserving Φ (riemannianVolume I M) (riemannianVolume (𝓡 m) N₀) := by
  let _ := hdim
  let F₀ := EuclideanSpace ℝ (Fin m)
  let b := Module.finBasis ℝ F₀
  refine ⟨Φ.toDiffeomorph.toHomeomorph.measurable, eq_riemannianVolume_iff.2 fun β ↦ ?_⟩
  set c := chartAt F₀ β
  let Ψ₀ : PartialDiffeomorph (𝓡 m) (𝓡 m) F₀ N₀ 1 :=
    { toPartialEquiv := c.symm.toPartialEquiv
      open_source := c.open_target
      open_target := c.open_source
      contMDiffOn_toFun := contMDiffOn_chart_symm (I := 𝓡 m) (x := β)
      contMDiffOn_invFun := contMDiffOn_chart (I := 𝓡 m) (x := β) }
  let pe : PartialEquiv F₀ M :=
    { toFun := Φ.symm ∘ c.symm
      invFun := c ∘ Φ
      source := c.target
      target := Φ ⁻¹' c.source
      map_source' := fun y hy ↦ by
        simp only [mem_preimage, Function.comp_apply, Φ.apply_symm_apply]
        exact c.map_target hy
      map_target' := fun x hx ↦ c.map_source hx
      left_inv' := fun y hy ↦ by
        simp only [Function.comp_apply, Φ.apply_symm_apply]
        exact c.right_inv hy
      right_inv' := fun x hx ↦ by
        simp only [Function.comp_apply, c.left_inv hx, Φ.symm_apply_apply] }
  let Ψ : PartialDiffeomorph (𝓡 m) I F₀ M 1 :=
    { toPartialEquiv := pe
      open_source := c.open_target
      open_target := c.open_source.preimage Φ.toDiffeomorph.toHomeomorph.continuous
      contMDiffOn_toFun :=
        (Φ.symm.toDiffeomorph.contMDiff.of_le (by simp)).comp_contMDiffOn
          (contMDiffOn_chart_symm (I := 𝓡 m) (x := β))
      contMDiffOn_invFun :=
        (contMDiffOn_chart (I := 𝓡 m) (x := β)).comp
          (Φ.toDiffeomorph.contMDiff.of_le (by simp)).contMDiffOn (fun _ hx ↦ hx) }
  have hjac : ∀ y ∈ c.target,
      riemannianJacobian (I := I) b Ψ y = riemannianJacobian (I := 𝓡 m) b Ψ₀ y := by
    intro y hy
    rw [riemannianJacobian_eq_sqrt_det_gram, riemannianJacobian_eq_sqrt_det_gram]
    congr 1; congr 1
    ext i j
    have hcs : MDifferentiableAt (𝓡 m) (𝓡 m) c.symm y :=
      ((contMDiffOn_chart_symm (I := 𝓡 m) (x := β)).contMDiffAt (c.open_target.mem_nhds hy))
        |>.mdifferentiableAt one_ne_zero
    have hΦs : MDifferentiableAt (𝓡 m) I Φ.symm (c.symm y) :=
      Φ.symm.mdifferentiableAt (c.symm y)
    have hcomp : mfderiv (𝓡 m) I (Φ.symm ∘ c.symm) y =
        (mfderiv (𝓡 m) I Φ.symm (c.symm y)).comp (mfderiv (𝓡 m) (𝓡 m) c.symm y) :=
      mfderiv_comp y hΦs hcs
    let vi : TangentSpace (𝓡 m) y := b i
    let vj : TangentSpace (𝓡 m) y := b j
    change ⟪mfderiv (𝓡 m) I (Φ.symm ∘ c.symm) y vi,
        mfderiv (𝓡 m) I (Φ.symm ∘ c.symm) y vj⟫_ℝ =
      ⟪mfderiv (𝓡 m) (𝓡 m) c.symm y vi, mfderiv (𝓡 m) (𝓡 m) c.symm y vj⟫_ℝ
    rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      Φ.symm.inner_mfderiv]
  have hwd : (b.addHaar.restrict c.target).withDensity
        (fun x ↦ ENNReal.ofReal (riemannianJacobian (I := I) b Ψ x)) =
      (b.addHaar.restrict c.target).withDensity
        (fun x ↦ ENNReal.ofReal (riemannianJacobian (I := 𝓡 m) b Ψ₀ x)) := by
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem c.open_target.measurableSet] with y hy
    rw [hjac y hy]
  have hmapM := Ψ.map_withDensity_riemannianJacobian one_ne_zero b
  have hmapN := Ψ₀.map_withDensity_riemannianJacobian one_ne_zero b
  have hΦ_meas : Measurable Φ := Φ.toDiffeomorph.toHomeomorph.measurable
  have hΨ_aem : AEMeasurable Ψ ((b.addHaar.restrict c.target).withDensity
      fun x ↦ ENNReal.ofReal (riemannianJacobian (I := I) b Ψ x)) :=
    (Ψ.contMDiffOn_toFun.continuousOn.aemeasurable c.open_target.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  rw [Measure.restrict_map hΦ_meas c.open_source.measurableSet]
  change Measure.map Φ ((riemannianVolume I M).restrict Ψ.target) = _
  rw [← hmapM, AEMeasurable.map_map_of_aemeasurable hΦ_meas.aemeasurable hΨ_aem]
  have hΦΨ : (Φ ∘ Ψ) = (Ψ₀ : F₀ → N₀) :=
    funext fun y ↦ Φ.apply_symm_apply (c.symm y)
  rw [hwd, hΦΨ]
  change Measure.map Ψ₀ ((b.addHaar.restrict Ψ₀.source).withDensity
      fun x ↦ ENNReal.ofReal (riemannianJacobian (I := 𝓡 m) b Ψ₀ x)) = _
  rw [hmapN]
  exact riemannianVolume_restrict_source β

end IsometryInvariance

/-! ### 3. Degenerate cases: empty manifold and zero-dimensional manifold -/

section DegenerateCases

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Hodge and Chern–Gauss–Bonnet hold trivially on an empty manifold. -/
theorem atiyahSinger_hodge_gaussBonnet_chern_of_isEmpty [IsEmpty M]
    {m : ℕ} (o : Manifold.Orientation I M (Fin m)) :
    (∀ (k l : ℕ) (hkl : k + l = m),
      FiniteDimensional ℝ (harmonicForms o hkl) ∧
        Function.Bijective (harmonicForms.toDeRhamCohomology o hkl)) ∧
    (∀ (r : ℕ) (hdim : Module.finrank ℝ E = 2 * r),
      ∫ x, chernGaussBonnetDensity I M r hdim x ∂riemannianVolume I M =
        (deRhamEulerChar I M : ℝ)) := by
  have hsub_form (k : ℕ) : Subsingleton (SmoothForm I M ℝ k) :=
    ⟨fun α β ↦ by ext x; exact isEmptyElim x⟩
  have hsub_cohom (k : ℕ) : Subsingleton (deRhamCohomology I M k) := by
    let _ := hsub_form k
    exact ⟨fun a b ↦ by
      obtain ⟨α, rfl⟩ := deRhamCohomology.mk_surjective I k a
      obtain ⟨β, rfl⟩ := deRhamCohomology.mk_surjective I k b
      congr 1; exact Subsingleton.elim α β⟩
  refine ⟨fun k l hkl ↦ ?_, fun r hdim ↦ ?_⟩
  · let _ := hsub_form k
    let _ := hsub_cohom k
    exact ⟨inferInstance,
      ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩⟩
  · rw [integral_of_isEmpty, deRhamEulerChar_def]
    have hzero : ∀ k ∈ Finset.range (Module.finrank ℝ E + 1),
        (-1 : ℤ) ^ k * (deRhamBetti I M k : ℤ) = 0 := fun k _ ↦ by
      let _ := hsub_cohom k
      simp [deRhamBetti_def, Module.finrank_zero_of_subsingleton]
    rw [Finset.sum_eq_zero hzero, Int.cast_zero]

/-- Hodge and Chern–Gauss–Bonnet hold on every zero-dimensional closed manifold. -/
theorem atiyahSinger_hodge_gaussBonnet_chern_zeroDim
    (o : Manifold.Orientation I M (Fin 0)) :
    (∀ (k l : ℕ) (hkl : k + l = 0),
      FiniteDimensional ℝ (harmonicForms o hkl) ∧
        Function.Bijective (harmonicForms.toDeRhamCohomology o hkl)) ∧
    (∀ (r : ℕ) (hdim : Module.finrank ℝ E = 2 * r),
      ∫ x, chernGaussBonnetDensity I M r hdim x ∂riemannianVolume I M =
        (deRhamEulerChar I M : ℝ)) := by
  classical
  have hdim0 : Module.finrank ℝ E = 0 := by simpa using o.card_eq.symm
  have hsubE : Subsingleton E := Module.finrank_zero_iff.mp hdim0
  have hdisc : DiscreteTopology M := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    obtain ⟨U, hxU, ⟨e⟩⟩ :=
      exists_opens_diffeomorph_euclideanSpace (I := I) (n := (⊤ : ℕ∞))
        (BoundarylessManifold.isInteriorPoint (I := I) (x := x))
    have hsubU : Subsingleton U := by
      have : Subsingleton (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := by
        rw [hdim0]; infer_instance
      exact e.toEquiv.subsingleton
    have hUx : (U : Set M) = {x} := by
      ext y
      refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ hxU⟩
      exact congrArg Subtype.val (@Subsingleton.elim U hsubU ⟨y, hy⟩ ⟨x, hxU⟩)
    rw [← hUx]
    exact U.isOpen
  have hfinM : Finite M := Set.finite_univ_iff.mp isCompact_univ.finite_of_discrete
  let _ : Fintype M := Fintype.ofFinite M
  refine ⟨fun k l hkl ↦ ?_, fun r hdim ↦ ?_⟩
  · obtain rfl : k = 0 := by omega
    obtain rfl : l = 0 := by omega
    have hharm_top : harmonicForms o hkl = ⊤ := by
      rw [eq_top_iff]; intro α _; rw [mem_harmonicForms, SmoothForm.hodgeLaplacian_zero_zero]
    let e0 : SmoothForm I M ℝ 0 ≃ₗ[ℝ] (M → ℝ) :=
      { toFun := fun α x ↦ α.1 x Fin.elim0
        invFun := fun f ↦ ⟨RoughForm.ofFunction I f,
          (isSmoothForm_ofFunction_iff.mpr
            (IsLocallyConstant.of_discrete f).contMDiff).mem_smoothBundleForms⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun α ↦ by
          ext x v
          have hv : v = Fin.elim0 := Subsingleton.elim v Fin.elim0
          subst hv
          exact RoughForm.ofFunction_apply _ x Fin.elim0
        right_inv := fun f ↦ by
          ext x
          exact RoughForm.ofFunction_apply f x Fin.elim0 }
    have hfinS : FiniteDimensional ℝ (SmoothForm I M ℝ 0) := e0.symm.finiteDimensional
    have hfinH : FiniteDimensional ℝ (harmonicForms o hkl) := inferInstance
    refine ⟨hfinH, harmonicForms.toDeRhamCohomology_injective o hkl, fun c ↦ ?_⟩
    obtain ⟨α, rfl⟩ := deRhamCohomology.mk_surjective I 0 c
    refine ⟨⟨α.1, hharm_top.symm ▸ Submodule.mem_top⟩, ?_⟩
    rw [harmonicForms.toDeRhamCohomology_apply]
  · obtain rfl : r = 0 := by omega
    have heul : deRhamEulerChar I M = (Fintype.card M : ℤ) := by
      rw [deRhamEulerChar_def, hdim0, Finset.sum_range_one, pow_zero, one_mul, deRhamBetti_def,
        finrank_deRhamCohomology_zero_of_discreteTopology, Nat.card_eq_fintype_card]
    rw [heul, Int.cast_natCast]
    have hdens : (fun x : M ↦ chernGaussBonnetDensity I M 0 hdim x) = fun _ ↦ (1 : ℝ) :=
      funext fun x ↦ chernGaussBonnetDensity_zero I M hdim x
    rw [hdens, integral_const, smul_eq_mul, mul_one, measureReal_def]
    have hpt : ∀ x : M, riemannianVolume I M {x} = 1 := fun x ↦ by
      have hx_sub : ({x} : Set M) ⊆ (chartAt H x).source :=
        Set.singleton_subset_iff.mpr (mem_chart_source H x)
      rw [riemannianVolume_apply_of_subset hx_sub]
      let _ : MeasurableSpace E := borel E
      let _ : BorelSpace E := ⟨rfl⟩
      rw [chartRiemannianVolume_apply x (measurableSet_singleton x)]
      have himg : extChartAt I x '' ({x} ∩ (extChartAt I x).source) = Set.univ := by
        ext y
        simp only [mem_image, mem_inter_iff, mem_singleton_iff, mem_univ, iff_true]
        exact ⟨x, ⟨rfl, mem_extChartAt_source x⟩, Subsingleton.elim _ _⟩
      rw [himg, setLIntegral_univ]
      have hconst : ∀ y : E,
          ENNReal.ofReal (chartVolumeDensity (I := I) x ((extChartAt I x).symm y)) = 1 :=
        fun y ↦ by
          have hgram :
              (Riemannian.Tensor.chartGramMatrix (I := I) x ((extChartAt I x).symm y)).det = 1 := by
            have : IsEmpty (Fin (Module.finrank ℝ E)) := by rw [hdim0]; infer_instance
            exact Matrix.det_isEmpty
          rw [chartVolumeDensity_def, hgram, Real.sqrt_one, ENNReal.ofReal_one]
      simp_rw [hconst]
      rw [lintegral_one]
      have : IsEmpty (Fin (Module.finrank ℝ E)) := by rw [hdim0]; infer_instance
      have hp : _root_.parallelepiped (Module.finBasis ℝ E) = Set.univ := by
        ext z; simp [parallelepiped_basis_eq]
      rw [← hp]
      exact (Module.finBasis ℝ E).addHaar_self
    have huniv : riemannianVolume I M Set.univ = (Fintype.card M : ℝ≥0∞) := by
      have huniv_eq : (Set.univ : Set M) = ⋃ x ∈ (Finset.univ : Finset M), ({x} : Set M) := by
        ext x; simp
      rw [huniv_eq, measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
        (fun x _ ↦ measurableSet_singleton x)]
      simp [hpt]
    rw [huniv, ENNReal.toReal_natCast]

end DegenerateCases

/-! ### 4. Full reduction to `M₀ : Type 0` modelled on `𝓡 m` (`m ≥ 1`) -/

section MainReduction

/-- Construct a `ContMDiffRiemannianMetric` from `[RiemannianBundle]` and
`[IsContMDiffRiemannianBundle]`. -/
private def contMDiffRiemannianMetricOfBundle
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [hsm : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) := by
  let g := hsm.exists_contMDiff.choose
  have hgs : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g x)) :=
    hsm.exists_contMDiff.choose_spec.1
  have hgeq : ∀ (x : M) (v w : TangentSpace I x), ⟪v, w⟫_ℝ = g x v w :=
    hsm.exists_contMDiff.choose_spec.2
  exact
    { inner := g
      symm := fun x v w ↦ by rw [← hgeq, ← hgeq, real_inner_comm]
      pos := fun x v hv ↦ by rw [← hgeq]; exact real_inner_self_pos.mpr hv
      isVonNBounded := fun x ↦ by
        have hball : {v : TangentSpace I x | g x v v < 1} = Metric.ball (0 : TangentSpace I x) 1 :=
          by
            ext v
            simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right, ← hgeq,
              real_inner_self_eq_norm_sq]
            exact ⟨fun h ↦ by nlinarith [norm_nonneg v],
              fun h ↦ by nlinarith [norm_nonneg v]⟩
        rw [hball]
        exact NormedSpace.isVonNBounded_ball ℝ (TangentSpace I x) 1
      contMDiff := hgs }

/-- **Main model and universe reduction**: to prove `TauCeti.atiyahSinger_hodge_gaussBonnet_chern`
for all closed oriented smooth Riemannian manifolds over arbitrary models with corners and
arbitrary universes, it suffices to prove Hodge (`m ≥ 1`) and Chern–Gauss–Bonnet (`r ≥ 1`)
for compact `T2` oriented smooth Riemannian manifolds `M₀ : Type 0` modelled on `𝓡 m`. -/
theorem atiyahSinger_hodge_gaussBonnet_chern_reduce
    (hodge_step : ∀ (m : ℕ) (_ : 1 ≤ m)
      (M₀ : Type) [TopologicalSpace M₀] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M₀]
      [CompactSpace M₀] [T2Space M₀] [MeasurableSpace M₀] [BorelSpace M₀]
      [IsManifold (𝓡 m) ∞ M₀]
      [RiemannianBundle (fun y : M₀ ↦ TangentSpace (𝓡 m) y)]
      [IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
        (fun y : M₀ ↦ TangentSpace (𝓡 m) y)]
      [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin m))
        (fun y : M₀ ↦ TangentSpace (𝓡 m) y)]
      (o₀ : Manifold.Orientation (𝓡 m) M₀ (Fin m))
      (k l : ℕ) (hkl : k + l = m),
      FiniteDimensional ℝ (harmonicForms o₀ hkl) ∧
        Function.Bijective (harmonicForms.toDeRhamCohomology o₀ hkl))
    (cgb_step : ∀ (r : ℕ) (_ : 1 ≤ r)
      (M₀ : Type) [TopologicalSpace M₀] [ChartedSpace (EuclideanSpace ℝ (Fin (2 * r))) M₀]
      [CompactSpace M₀] [T2Space M₀] [MeasurableSpace M₀] [BorelSpace M₀]
      [IsManifold (𝓡 (2 * r)) ∞ M₀]
      [RiemannianBundle (fun y : M₀ ↦ TangentSpace (𝓡 (2 * r)) y)]
      [IsContMDiffRiemannianBundle (𝓡 (2 * r)) ∞ (EuclideanSpace ℝ (Fin (2 * r)))
        (fun y : M₀ ↦ TangentSpace (𝓡 (2 * r)) y)]
      [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (2 * r)))
        (fun y : M₀ ↦ TangentSpace (𝓡 (2 * r)) y)]
      (_o₀ : Manifold.Orientation (𝓡 (2 * r)) M₀ (Fin (2 * r)))
      (hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * r))) = 2 * r),
      ∫ y, chernGaussBonnetDensity (𝓡 (2 * r)) M₀ r hdim y
          ∂riemannianVolume (𝓡 (2 * r)) M₀ =
        (deRhamEulerChar (𝓡 (2 * r)) M₀ : ℝ))
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {m : ℕ} (o : Manifold.Orientation I M (Fin m)) :
    (∀ (k l : ℕ) (hkl : k + l = m),
      FiniteDimensional ℝ (harmonicForms o hkl) ∧
        Function.Bijective (harmonicForms.toDeRhamCohomology o hkl)) ∧
    (∀ (r : ℕ) (hdim : Module.finrank ℝ E = 2 * r),
      ∫ x, chernGaussBonnetDensity I M r hdim x ∂riemannianVolume I M =
        (deRhamEulerChar I M : ℝ)) := by
  classical
  rcases isEmpty_or_nonempty M with hE | hNE
  · exact atiyahSinger_hodge_gaussBonnet_chern_of_isEmpty o
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact atiyahSinger_hodge_gaussBonnet_chern_zeroDim o
  have hm : Module.finrank ℝ E = m := by simpa using o.card_eq.symm
  let F₀ := EuclideanSpace ℝ (Fin m)
  let eDim : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃L[ℝ] F₀ :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hm)).toContinuousLinearEquiv
  -- Cover `M` by smooth Euclidean neighbourhoods `U x ≃ₘ⟮I, 𝓡 m⟯ F₀`.
  have hchart_ex : ∀ x : M, ∃ U : TopologicalSpace.Opens M, x ∈ U ∧
      Nonempty (U ≃ₘ⟮I, 𝓡 m⟯ F₀) := fun x ↦ by
    obtain ⟨U, hxU, ⟨e⟩⟩ :=
      exists_opens_diffeomorph_euclideanSpace (I := I) (n := (⊤ : ℕ∞))
        (BoundarylessManifold.isInteriorPoint (I := I) (x := x))
    exact ⟨U, hxU, ⟨e.trans eDim.toDiffeomorph⟩⟩
  let U : M → TopologicalSpace.Opens M := fun x ↦ (hchart_ex x).choose
  have hxU : ∀ x : M, x ∈ U x := fun x ↦ (hchart_ex x).choose_spec.1
  let ψ : ∀ x : M, U x ≃ₘ⟮I, 𝓡 m⟯ F₀ := fun x ↦ (hchart_ex x).choose_spec.2.some
  -- Compactness gives a finite subcover, hence `Small.{0} M`.
  have hcover : (Set.univ : Set M) ⊆ ⋃ x : M, (U x : Set M) := fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, hxU x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : M ↦ (U x : Set M))
    (fun x ↦ (U x).isOpen) hcover
  have hsmall : Small.{0} M := by
    have hsurj : Function.Surjective
        (fun p : (x : s) × F₀ ↦ ((ψ p.1.1).symm p.2 : M)) := fun y ↦ by
      obtain ⟨x, hxs, hyx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
      exact ⟨⟨⟨x, hxs⟩, ψ x ⟨y, hyx⟩⟩,
        congrArg Subtype.val ((ψ x).symm_apply_apply ⟨y, hyx⟩)⟩
    exact small_of_surjective hsurj
  let _ : Small.{0} M := hsmall
  let M₀ : Type := Shrink.{0} M
  let eqM : M ≃ M₀ := equivShrink M
  let _ : TopologicalSpace M₀ := TopologicalSpace.induced eqM.symm inferInstance
  let hHomeo : M ≃ₜ M₀ :=
    { toEquiv := eqM
      continuous_toFun := continuous_induced_rng.mpr (by
        have hcomp : eqM.symm ∘ eqM.toFun = id := funext eqM.symm_apply_apply
        rw [hcomp]
        exact continuous_id)
      continuous_invFun := continuous_induced_dom }
  let _ : CompactSpace M₀ := hHomeo.compactSpace
  let _ : T2Space M₀ := hHomeo.symm.isClosedEmbedding.t2Space
  let _ : MeasurableSpace M₀ := borel M₀
  let _ : BorelSpace M₀ := ⟨rfl⟩
  -- Build an `OpenPartialHomeomorph M₀ F₀` for each `x : M`.
  let c : M → OpenPartialHomeomorph M₀ F₀ := fun x ↦
    let _ : Nonempty (U x) := ⟨⟨x, hxU x⟩⟩
    let emb : OpenPartialHomeomorph (U x) M :=
      (U x).isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
    (hHomeo.symm.toOpenPartialHomeomorph.trans emb.symm).trans
      (ψ x).toHomeomorph.toOpenPartialHomeomorph
  have hc_src (x : M) : (c x).source = hHomeo.symm ⁻¹' (U x : Set M) := by
    ext y
    let _ : Nonempty (U x) := ⟨⟨x, hxU x⟩⟩
    simp [c]
  have hc_tgt (x : M) : (c x).target = Set.univ := by
    ext z
    let _ : Nonempty (U x) := ⟨⟨x, hxU x⟩⟩
    simp [c]
  have hc_apply (x : M) (y : M₀) (hy : hHomeo.symm y ∈ U x) :
      c x y = ψ x ⟨hHomeo.symm y, hy⟩ := by
    let _ : Nonempty (U x) := ⟨⟨x, hxU x⟩⟩
    simp only [c, OpenPartialHomeomorph.trans_apply, Homeomorph.toOpenPartialHomeomorph_apply,
      Diffeomorph.coe_toHomeomorph]
    congr 1
    apply Subtype.ext
    have hmem : hHomeo.symm y ∈ Set.range (Subtype.val : U x → M) :=
      ⟨(⟨hHomeo.symm y, hy⟩ : U x), rfl⟩
    simpa using Topology.IsOpenEmbedding.toOpenPartialHomeomorph_right_inv
      (Subtype.val : U x → M) (U x).isOpen.isOpenEmbedding_subtypeVal hmem
  have hc_symm_apply (x : M) (z : F₀) :
      (c x).symm z = hHomeo ((ψ x).symm z : M) := by
    let _ : Nonempty (U x) := ⟨⟨x, hxU x⟩⟩
    simp [c, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.trans_apply, Homeomorph.toOpenPartialHomeomorph_symm_apply]
  -- ChartedSpace and IsManifold on `M₀`.
  let _ : ChartedSpace F₀ M₀ :=
    { atlas := Set.range c
      chartAt := fun y ↦ c (hHomeo.symm y)
      mem_chart_source := fun y ↦ by rw [hc_src]; exact hxU (hHomeo.symm y)
      chart_mem_atlas := fun y ↦ ⟨hHomeo.symm y, rfl⟩ }
  have htrans_smooth (x₁ x₂ : M) :
      ContDiffOn ℝ ∞ ((c x₁).symm.trans (c x₂)) ((c x₁).symm.trans (c x₂)).source := by
    intro z hz
    have hopen : IsOpen ((c x₁).symm.trans (c x₂)).source :=
      ((c x₁).symm.trans (c x₂)).open_source
    let V : TopologicalSpace.Opens F₀ := ⟨((c x₁).symm.trans (c x₂)).source, hopen⟩
    have hsrc_mem : ∀ w ∈ V, ((ψ x₁).symm w : M) ∈ U x₂ := fun w hw ↦ by
      change w ∈ ((c x₁).symm.trans (c x₂)).source at hw
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, hc_tgt,
        Set.univ_inter, Set.mem_preimage, hc_symm_apply, hc_src, Set.mem_preimage,
        hHomeo.symm_apply_apply] at hw
      exact hw
    have h1 : ContMDiffAt (𝓡 m) I ∞ (fun w : F₀ ↦ ((ψ x₁).symm w : M)) z :=
      (contMDiff_subtype_val.comp (ψ x₁).symm.contMDiff) z
    let fLift : V → U x₂ := fun w ↦ ⟨((ψ x₁).symm w.1 : M), hsrc_mem w.1 w.2⟩
    have hlift : ContMDiffAt (𝓡 m) I ∞ fLift (⟨z, hz⟩ : V) :=
      (ContMDiffAt.subtypeVal_comp_iff (U x₂) fLift (⟨z, hz⟩ : V)).mp
        ((contMDiffAt_subtype_iff (U := V) (x := ⟨z, hz⟩)).mpr h1)
    have hcomp : ContMDiffAt (𝓡 m) (𝓡 m) ∞
        (fun w : V ↦ ψ x₂ (fLift w)) (⟨z, hz⟩ : V) :=
      (ψ x₂).contMDiff.contMDiffAt.comp (⟨z, hz⟩ : V) hlift
    have hsub_eq : (fun w : V ↦ c x₂ ((c x₁).symm w.1)) =
        (fun w : V ↦ ψ x₂ (fLift w)) := by
      funext w
      rw [hc_symm_apply, hc_apply x₂ _ (by simpa using hsrc_mem w.1 w.2)]
      simp [fLift]
    have hcont_at : ContMDiffAt (𝓡 m) (𝓡 m) ∞
        (fun w : F₀ ↦ c x₂ ((c x₁).symm w)) z :=
      contMDiffAt_subtype_iff (U := V) (x := ⟨z, hz⟩) |>.mp (hsub_eq ▸ hcomp)
    exact (contMDiffAt_iff_contDiffAt.mp hcont_at).contDiffWithinAt
  let _ : IsManifold (𝓡 m) ∞ M₀ :=
    { compatible := by
        rintro _ _ ⟨x₁, rfl⟩ ⟨x₂, rfl⟩
        simp only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid,
          modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
          Function.comp_id, Set.preimage_id, Set.range_id, Set.inter_univ]
        exact ⟨htrans_smooth x₁ x₂, htrans_smooth x₂ x₁⟩ }
  -- Prove `hHomeo` is a smooth diffeomorphism `Φ_diff : M ≃ₘ⟮I, 𝓡 m⟯ M₀`.
  have hΦ_smooth : ContMDiff I (𝓡 m) ∞ hHomeo := by
    intro x
    have hchart : ContMDiffAt I (𝓡 m) ∞ (c x ∘ hHomeo) x := by
      have hψ_at : ContMDiffAt I (𝓡 m) ∞ (ψ x) ⟨x, hxU x⟩ := (ψ x).contMDiff _
      have hsub_eq : (fun p : U x ↦ (c x ∘ hHomeo) p.1) = ψ x := by
        funext p
        simp only [Function.comp_apply, hc_apply x (hHomeo p.1) (by simp)]
        congr 1
        exact Subtype.ext (hHomeo.symm_apply_apply p.1)
      exact contMDiffAt_subtype_iff (U := U x) (x := ⟨x, hxU x⟩) |>.mp (hsub_eq ▸ hψ_at)
    have hch_eq : chartAt F₀ (hHomeo x) = c x := by
      change c (hHomeo.symm (hHomeo x)) = c x
      rw [hHomeo.symm_apply_apply]
    exact (contMDiffAt_iff_target (x := x)).mpr
      ⟨hHomeo.continuous.continuousAt, by
        have heq : (extChartAt (𝓡 m) (hHomeo x) ∘ hHomeo) = c x ∘ hHomeo := by
          funext y; simp [extChartAt, hch_eq]
        rw [heq]; exact hchart⟩
  have hΦ_symm_smooth : ContMDiff (𝓡 m) I ∞ hHomeo.symm := by
    intro y
    set x := hHomeo.symm y
    have hmem : y ∈ (c x).source := by rw [hc_src]; exact hxU x
    have h1 : ContMDiffAt (𝓡 m) I ∞ (hHomeo.symm ∘ (c x).symm) (c x y) := by
      have heq : hHomeo.symm ∘ (c x).symm = fun z : F₀ ↦ ((ψ x).symm z : M) := by
        funext z; simp [hc_symm_apply]
      rw [heq]
      exact (contMDiff_subtype_val.comp (ψ x).symm.contMDiff) _
    have h2 : ContMDiffAt (𝓡 m) (𝓡 m) ∞ (c x) y :=
      (contMDiffOn_chart (I := 𝓡 m) (x := y)).contMDiffAt ((c x).open_source.mem_nhds hmem)
    exact (h1.comp y h2).congr_of_eventuallyEq (by
      filter_upwards [(c x).open_source.mem_nhds hmem] with w hw
      simp only [Function.comp_apply, (c x).left_inv hw])
  let Φ_diff : M ≃ₘ⟮I, 𝓡 m⟯ M₀ :=
    { toEquiv := hHomeo.toEquiv
      contMDiff_toFun := hΦ_smooth
      contMDiff_invFun := hΦ_symm_smooth }
  -- Pull back the smooth Riemannian metric along `Φ_diff.symm : M₀ → M`.
  let gM : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
    contMDiffRiemannianMetricOfBundle
  let g₀ : ContMDiffRiemannianMetric (𝓡 m) ∞ F₀
      (fun y : M₀ ↦ TangentSpace (𝓡 m) y) :=
    gM.pullback Φ_diff.symm (by simpa using Φ_diff.symm.contMDiff)
      (fun y ↦ (Φ_diff.symm.isInvertible_mfderiv (x := y) (by simp)).bijective.1)
  let _ : RiemannianBundle (fun y : M₀ ↦ TangentSpace (𝓡 m) y) :=
    ⟨g₀.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ F₀
      (fun y : M₀ ↦ TangentSpace (𝓡 m) y) :=
    ⟨g₀.inner, g₀.contMDiff, fun _ _ _ ↦ rfl⟩
  let _ : IsContinuousRiemannianBundle F₀ (fun y : M₀ ↦ TangentSpace (𝓡 m) y) :=
    ⟨g₀.inner, g₀.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  -- Build the Riemannian isometry `Φ : RiemannianIsometry I (𝓡 m) M M₀`.
  let Φ : RiemannianIsometry I (𝓡 m) M M₀ :=
    { toDiffeomorph := Φ_diff
      inner_mfderiv' := fun x v w ↦ by
        have hinner0 : ∀ (y : M₀) (u₁ u₂ : TangentSpace (𝓡 m) y),
            ⟪u₁, u₂⟫_ℝ = ⟪mfderiv (𝓡 m) I Φ_diff.symm y u₁,
              mfderiv (𝓡 m) I Φ_diff.symm y u₂⟫_ℝ := fun y u₁ u₂ ↦ by
          change g₀.inner y u₁ u₂ = _
          rw [ContMDiffRiemannianMetric.pullback_inner]
          exact ((inferInstance : IsContMDiffRiemannianBundle I ∞ E
            (fun x : M ↦ TangentSpace I x)).exists_contMDiff.choose_spec.2 _ _ _).symm
        rw [hinner0 (Φ_diff x),
          Diffeomorph.mfderiv_symm_apply_mfderiv_apply Φ_diff (by simp) x v,
          Diffeomorph.mfderiv_symm_apply_mfderiv_apply Φ_diff (by simp) x w,
          Φ_diff.symm_apply_apply x] }
  -- Pull back the orientation along `Φ_diff.symm`.
  let o₀ : Manifold.Orientation (𝓡 m) M₀ (Fin m) :=
    o.pullback (Φ_diff.symm.contMDiff.of_le (by simp))
      (fun y ↦ Φ_diff.symm.isInvertible_mfderiv (x := y) (by simp))
      (by simp)
  have hoΦ : ∀ x : M, Manifold.Orientation.IsOrientationPreservingAt o o₀ Φ x := fun x ↦ by
    have hpull := Manifold.Orientation.isOrientationPreservingAt_pullback o
      (Φ_diff.symm.contMDiff.of_le (by simp))
      (fun y ↦ Φ_diff.symm.isInvertible_mfderiv (x := y) (by simp))
      (by simp) (Φ_diff x)
    have hsymm := hpull.diffeomorph_symm (e := Φ_diff.symm) (by simp)
    have hfun : (Φ_diff.symm.symm : M → M₀) = (Φ : M → M₀) := funext fun _ ↦ rfl
    rwa [hfun] at hsymm
  refine ⟨fun k l hkl ↦ ?_, fun r hdim ↦ ?_⟩
  · exact hodge_of_riemannianIsometry Φ o o₀ hoΦ hkl
      (hodge_step m hm_pos M₀ o₀ k l hkl)
  · have hr_pos : 1 ≤ r := by omega
    obtain rfl : m = 2 * r := by omega
    have hdim0 : Module.finrank ℝ F₀ = 2 * r := by simp [F₀]
    have hmp := Φ.measurePreserving_riemannianVolume_euclidean hm
    have hemb : MeasurableEmbedding Φ := Φ.toDiffeomorph.toHomeomorph.measurableEmbedding
    have hpt : (fun x : M ↦ chernGaussBonnetDensity I M r hdim x) =
        fun x ↦ chernGaussBonnetDensity (𝓡 (2 * r)) M₀ r hdim0 (Φ x) :=
      funext fun x ↦ (chernGaussBonnetDensity_map_of_riemannianIsometry hdim hdim0 Φ x).symm
    rw [hpt, hmp.integral_comp hemb, cgb_step r hr_pos M₀ o₀ hdim0,
      deRhamEulerChar_eq_of_diffeomorph I M Φ.toDiffeomorph]

end MainReduction

end TauCeti
