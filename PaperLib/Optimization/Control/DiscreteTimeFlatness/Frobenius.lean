/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.DiscreteTimeFlatness.Distributions
public import TauCeti.Geometry.Manifold.Distribution
public import TauCeti.Geometry.Manifold.Distribution.Kernel
public import TauCeti.Geometry.Manifold.Distribution.Transverse

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.LinearAlgebra.Projection.ProdEquiv

/-!
# Local Frobenius Straightening and Redundant-Input Elimination

Adapts the local Frobenius theorem in product coordinates
(`TauCeti.IsDistributionFrameOn.exists_openPartialHomeomorph_map_fderiv_eq_ker_snd`) and
differential-kernel involutivity (`ContMDiffOn.isInvolutiveDistributionOn_ker_mfderiv`) to the
Euclidean distribution framework of `Dynamics.DiscreteTime`.
-/

public section

namespace PaperLib.Dynamics.DiscreteTime

open _root_.Dynamics.DiscreteTime
open Filter Function Module Set Topology VectorField
open scoped ContDiff Manifold

/-! ### 1. Frames, Involutivity, and Projectable Lie Brackets -/

/-- Lift a smooth constant-rank distribution on an open subset of a normed space to a
`TauCeti.IsDistributionFrameOn`. -/
theorem IsSmoothDistributionOn.exists_isDistributionFrameOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {D : E → Submodule ℝ E} {d : ℕ}
    (hD : IsSmoothDistributionOn U D d) :
    ∃ X : Fin d → E → E, TauCeti.IsDistributionFrameOn 𝓘(ℝ, E) ∞ D X U := by
  obtain ⟨_, v, hv_cd, hv_span⟩ := (isSmoothDistributionOn_iff _ _ _).mp hD
  refine ⟨v, fun i ↦ contMDiffOn_vectorSpace_iff_contDiffOn.mpr (hv_cd i),
    fun hx ↦ (hv_span _ hx).1, fun hx ↦ (hv_span _ hx).2.symm⟩

/-- Smoothness of the Lie bracket of two smooth vector fields on an open set. -/
theorem contDiffOn_lieBracket {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {v w : E → E}
    (hv : ContDiffOn ℝ ∞ v U) (hw : ContDiffOn ℝ ∞ w U) :
    ContDiffOn ℝ ∞ (VectorField.lieBracket ℝ v w) U := by
  have hdv : ContDiffOn ℝ ∞ (fderiv ℝ v) U := by
    have h := hv.fderiv_of_isOpen hU (m := (∞ : WithTop ℕ∞)) (by simp)
    simpa using h
  have hdw : ContDiffOn ℝ ∞ (fderiv ℝ w) U := by
    have h := hw.fderiv_of_isOpen hU (m := (∞ : WithTop ℕ∞)) (by simp)
    simpa using h
  change ContDiffOn ℝ ∞ (fun p ↦ fderiv ℝ w p (v p) - fderiv ℝ v p (w p)) U
  exact (hdw.clm_apply hv).sub (hdv.clm_apply hw)

/-- Naturality of the Euclidean Lie bracket for `f`-related vector fields. -/
theorem fderiv_lieBracket_eq_of_fRelated {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {v₁ v₂ : E → E} {w₁ w₂ : F → F} {p : E}
    (hf : ContDiffAt ℝ ∞ f p)
    (hv₁ : DifferentiableAt ℝ v₁ p) (hv₂ : DifferentiableAt ℝ v₂ p)
    (hw₁ : DifferentiableAt ℝ w₁ (f p)) (hw₂ : DifferentiableAt ℝ w₂ (f p))
    (h1 : ∀ᶠ q in 𝓝 p, fderiv ℝ f q (v₁ q) = w₁ (f q))
    (h2 : ∀ᶠ q in 𝓝 p, fderiv ℝ f q (v₂ q) = w₂ (f q)) :
    fderiv ℝ f p (VectorField.lieBracket ℝ v₁ v₂ p) =
      VectorField.lieBracket ℝ w₁ w₂ (f p) := by
  have hfd : DifferentiableAt ℝ f p := hf.differentiableAt (by simp)
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiableAt (by simp)
  have hdiff_apply : ∀ (v : E → E) (w : F → F) (u : E),
      DifferentiableAt ℝ v p → DifferentiableAt ℝ w (f p) →
      (fun q ↦ fderiv ℝ f q (v q)) =ᶠ[𝓝 p] (fun q ↦ w (f q)) →
      fderiv ℝ f p (fderiv ℝ v p u) + fderiv ℝ (fderiv ℝ f) p u (v p) =
        fderiv ℝ w (f p) (fderiv ℝ f p u) := by
    intro v w u hv hw hev
    have hL : HasFDerivAt (fun q ↦ fderiv ℝ f q (v q))
        ((fderiv ℝ f p).comp (fderiv ℝ v p) + (fderiv ℝ (fderiv ℝ f) p).flip (v p)) p :=
      hdf.hasFDerivAt.clm_apply hv.hasFDerivAt
    have hR : HasFDerivAt (fun q ↦ w (f q)) ((fderiv ℝ w (f p)).comp (fderiv ℝ f p)) p :=
      hw.hasFDerivAt.comp p hfd.hasFDerivAt
    have heq := (hL.congr_of_eventuallyEq hev.symm).unique hR
    simpa [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply] using
      DFunLike.congr_fun heq u
  have eq1 := hdiff_apply v₂ w₂ (v₁ p) hv₂ hw₂ h2
  have eq2 := hdiff_apply v₁ w₁ (v₂ p) hv₁ hw₁ h1
  have hsymm : fderiv ℝ (fderiv ℝ f) p (v₁ p) (v₂ p) = fderiv ℝ (fderiv ℝ f) p (v₂ p) (v₁ p) :=
    (hf.isSymmSndFDerivAt (by simp)).eq (v₁ p) (v₂ p)
  have h1p : fderiv ℝ f p (v₁ p) = w₁ (f p) := h1.self_of_nhds
  have h2p : fderiv ℝ f p (v₂ p) = w₂ (f p) := h2.self_of_nhds
  rw [h1p] at eq1
  rw [h2p] at eq2
  change fderiv ℝ f p (fderiv ℝ v₂ p (v₁ p) - fderiv ℝ v₁ p (v₂ p)) =
    fderiv ℝ w₂ (f p) (w₁ (f p)) - fderiv ℝ w₁ (f p) (w₂ (f p))
  rw [map_sub]
  have hsub := congrArg₂ (· - ·) eq1 eq2
  rw [hsymm] at hsub
  simpa [add_sub_add_right_eq_sub] using hsub

/-- Frame criterion for involutivity on an open subset of a finite-dimensional real normed space:
if `X` is a `C^∞` frame of `D` on open `U` whose pairwise Lie brackets take values in `D`, then
`D` is involutive on `U`. -/
theorem isInvolutiveDistributionOn_of_frame_lieBracket {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) {d : ℕ} {D : E → Submodule ℝ E} {X : Fin d → E → E}
    (hX : TauCeti.IsDistributionFrameOn 𝓘(ℝ, E) ∞ D X U)
    (hbr : ∀ i j : Fin d, ∀ p ∈ U, VectorField.lieBracket ℝ (X i) (X j) p ∈ D p) :
    TauCeti.IsInvolutiveDistributionOn 𝓘(ℝ, E) D U := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let Φ : E → (Fin d → ℝ) →L[ℝ] E :=
    fun p ↦ ∑ i : Fin d, (ContinuousLinearMap.proj i).smulRight (X i p)
  have hΦ_apply : ∀ p c, Φ p c = ∑ i : Fin d, c i • X i p := fun p c ↦ by simp [Φ]
  have hΦ_cd : ContDiffOn ℝ ∞ Φ U :=
    ContDiffOn.sum fun i _ ↦ contDiffOn_const.smulRight
      (contMDiffOn_vectorSpace_iff_contDiffOn.1 (hX.contMDiffOn i))
  apply TauCeti.isInvolutiveDistributionOn_iff.mpr
  intro W hW hWU V₁ V₂ hV₁ hV₂ hV₁D hV₂D p₀ hp₀
  have hp₀U : p₀ ∈ U := hWU hp₀
  have hΦ_inj0 : Function.Injective (Φ p₀ : (Fin d → ℝ) →ₗ[ℝ] E) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hΦ_apply] at hc
    ext i
    exact Fintype.linearIndependent_iff.mp (hX.linearIndependent hp₀U) c hc i
  obtain ⟨L_lin, hL_inv⟩ := LinearMap.exists_leftInverse_of_injective
    (Φ p₀ : (Fin d → ℝ) →ₗ[ℝ] E) (LinearMap.ker_eq_bot.mpr hΦ_inj0)
  let L : E →L[ℝ] (Fin d → ℝ) := L_lin.toContinuousLinearMap
  let M : E → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := fun p ↦ L.comp (Φ p)
  have hM_cd : ContDiffAt ℝ ∞ M p₀ :=
    contDiffAt_const.clm_comp (hΦ_cd.contDiffAt (hU.mem_nhds hp₀U))
  have hM0 : M p₀ = (ContinuousLinearEquiv.refl ℝ (Fin d → ℝ) :
      (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) := by
    ext c i
    exact congrFun (LinearMap.congr_fun hL_inv c) i
  have hM_inv : ∀ᶠ p in 𝓝 p₀, ∃ e : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ),
      (e : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) = M p := by
    change M ⁻¹' { f' : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) |
      ∃ e : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ), (e : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) = f' } ∈ 𝓝 p₀
    exact hM_cd.continuousAt.preimage_mem_nhds
      (by rw [hM0]; exact (ContinuousLinearEquiv.refl ℝ (Fin d → ℝ)).nhds)
  have hMinv_diff : DifferentiableAt ℝ (fun p ↦ (M p).inverse) p₀ := by
    have hinv_at : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (M p₀) := by
      rw [hM0]
      exact contDiffAt_map_inverse (ContinuousLinearEquiv.refl ℝ (Fin d → ℝ))
    exact (hinv_at.comp p₀ hM_cd).differentiableAt (by simp)
  let coeff (V : E → E) (i : Fin d) (p : E) : ℝ := ((M p).inverse (L (V p))) i
  have hcoeff_eq : ∀ (V : E → E), (∀ p ∈ W, V p ∈ D p) →
      ∀ᶠ p in 𝓝 p₀, V p = (∑ i : Fin d, coeff V i • X i) p := by
    intro V hVD
    filter_upwards [hW.mem_nhds hp₀, hM_inv] with p hpW ⟨e, he⟩
    have hpU : p ∈ U := hWU hpW
    have hspan : Submodule.span ℝ (Set.range (X · p)) = D p := hX.span_eq hpU
    have hmem : V p ∈ Submodule.span ℝ (Set.range (X · p)) := by
      rw [hspan]; exact hVD p hpW
    obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hmem
    have hMc : M p c = L (V p) := by
      change L (Φ p c) = L (V p)
      rw [hΦ_apply, hc]
    have hc_eq : (M p).inverse (L (V p)) = c := by
      rw [← hMc, ← he, ContinuousLinearMap.inverse_equiv]
      exact e.symm_apply_apply c
    simp only [Finset.sum_apply, Pi.smul_apply', coeff, hc_eq]
    exact hc.symm
  have hcoeff_diff : ∀ (V : (x : E) → TangentSpace 𝓘(ℝ, E) x), MDiff[W] (T% V) →
      ∀ i : Fin d, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (coeff V i) p₀ := by
    intro V hV i
    have hVd : DifferentiableAt ℝ (V : E → E) p₀ :=
      (TauCeti.mdifferentiableOn_vectorSpace_iff_differentiableOn.mp hV).differentiableAt
        (hW.mem_nhds hp₀)
    have happ : DifferentiableAt ℝ (fun p ↦ (M p).inverse (L (V p))) p₀ :=
      hMinv_diff.clm_apply (L.differentiableAt.comp p₀ hVd)
    exact ((ContinuousLinearMap.proj i).differentiableAt.comp p₀ happ).mdifferentiableAt
  have hV₁_ev : (V₁ : E → E) =ᶠ[𝓝 p₀] (∑ i : Fin d, coeff V₁ i • X i) := hcoeff_eq V₁ hV₁D
  have hV₂_ev : (V₂ : E → E) =ᶠ[𝓝 p₀] (∑ j : Fin d, coeff V₂ j • X j) := hcoeff_eq V₂ hV₂D
  have hbr_eq : mlieBracket 𝓘(ℝ, E) V₁ V₂ p₀ =
      mlieBracket 𝓘(ℝ, E) (∑ i : Fin d, coeff V₁ i • (X i : (x : E) → TangentSpace 𝓘(ℝ, E) x))
        (∑ j : Fin d, coeff V₂ j • (X j : (x : E) → TangentSpace 𝓘(ℝ, E) x)) p₀ := by
    rw [mlieBracket_eq_lieBracket, mlieBracket_eq_lieBracket]
    change fderiv ℝ (V₂ : E → E) p₀ (V₁ p₀) - fderiv ℝ (V₁ : E → E) p₀ (V₂ p₀) = _
    rw [hV₁_ev.eq_of_nhds, hV₂_ev.eq_of_nhds, hV₁_ev.fderiv_eq, hV₂_ev.fderiv_eq]
    rfl
  rw [hbr_eq]
  refine TauCeti.mlieBracket_sum_smul_mem
    (fun i _ ↦ ((hX.contMDiffOn i).mdifferentiableOn (by simp)).mdifferentiableAt
      (hU.mem_nhds hp₀U))
    (fun i _ ↦ by
      have hspan : Submodule.span ℝ (Set.range (X · p₀)) = D p₀ := hX.span_eq hp₀U
      have hmem : X i p₀ ∈ D p₀ := by rw [← hspan]; exact Submodule.subset_span ⟨i, rfl⟩
      exact hmem)
    (fun i _ j _ ↦ by
      have hmem : VectorField.lieBracket ℝ (X i) (X j) p₀ ∈ D p₀ := hbr i j p₀ hp₀U
      have heq : mlieBracket 𝓘(ℝ, E)
          (X i : (x : E) → TangentSpace 𝓘(ℝ, E) x)
          (X j : (x : E) → TangentSpace 𝓘(ℝ, E) x) p₀ =
          VectorField.lieBracket ℝ (X i) (X j) p₀ :=
        congrFun mlieBracket_eq_lieBracket p₀
      rw [heq]; exact hmem)
    (fun i _ ↦ hcoeff_diff V₁ hV₁ i)
    (fun j _ ↦ hcoeff_diff V₂ hV₂ j)

/-- The Lie bracket of two smooth projectable vector fields under a smooth map `f` is projectable
and projects to the Lie bracket of their projections. -/
theorem ProjectableVectorFieldOn.lieBracket {n m : ℕ}
    {U : Set ((Fin n → ℝ) × (Fin m → ℝ))} {V : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    (hU : IsOpen U) (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f.uncurry U)
    {v₁ v₂ : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}
    (hv₁ : ProjectableVectorFieldOn U V f v₁) (hv₂ : ProjectableVectorFieldOn U V f v₂) :
    ProjectableVectorFieldOn U V f (VectorField.lieBracket ℝ v₁ v₂) := by
  obtain ⟨hv₁_cd, w₁, hw₁_cd, hw₁_eq⟩ := (projectableVectorFieldOn_iff _ _ _ _).mp hv₁
  obtain ⟨hv₂_cd, w₂, hw₂_cd, hw₂_eq⟩ := (projectableVectorFieldOn_iff _ _ _ _).mp hv₂
  rw [projectableVectorFieldOn_iff]
  refine ⟨contDiffOn_lieBracket hU hv₁_cd hv₂_cd, VectorField.lieBracket ℝ w₁ w₂,
    contDiffOn_lieBracket hV hw₁_cd hw₂_cd, fun p hp ↦ ⟨(hw₁_eq p hp).1, ?_⟩⟩
  exact fderiv_lieBracket_eq_of_fRelated
    (hf.contDiffAt (hU.mem_nhds hp))
    ((hv₁_cd.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp))
    ((hv₂_cd.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp))
    ((hw₁_cd.contDiffAt (hV.mem_nhds (hw₁_eq p hp).1)).differentiableAt (by simp))
    ((hw₂_cd.contDiffAt (hV.mem_nhds (hw₂_eq p hp).1)).differentiableAt (by simp))
    (Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq ↦ (hw₁_eq q hq).2)
    (Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq ↦ (hw₂_eq q hq).2)

/-- The largest projectable subdistribution `D₀ ⊆ E₀` of a smooth discrete-time system is
involutive on `U`. -/
theorem AlgorithmSequenceOn.isInvolutive_D0 {n m : ℕ}
    {U : Set ((Fin n → ℝ) × (Fin m → ℝ))} {V : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {seq : AlgorithmStep n m}
    (hf : ContDiffOn ℝ ∞ f.uncurry U)
    (hseq : AlgorithmSequenceOn U V f seq) :
    TauCeti.IsInvolutiveDistributionOn 𝓘(ℝ, (Fin n → ℝ) × (Fin m → ℝ)) (seq.D 0) U := by
  obtain ⟨hU, hV, _, _, hE0, hstep⟩ := (algorithmSequenceOn_iff _ _ _ _).mp hseq
  have hstep0 := hstep 0
  obtain ⟨hD0_proj, hD0_le, _⟩ := (isLargestProjectableSubdistOn_iff _ _ _ _ _ _).mp hstep0.1
  obtain ⟨_, _, b, hb_proj, hb_span⟩ := (projectableDistributionOn_iff _ _ _ _ _).mp hD0_proj
  have hX : TauCeti.IsDistributionFrameOn 𝓘(ℝ, (Fin n → ℝ) × (Fin m → ℝ)) ∞ (seq.D 0) b U :=
    ⟨fun i ↦ contMDiffOn_vectorSpace_iff_contDiffOn.mpr
        ((projectableVectorFieldOn_iff _ _ _ _).mp (hb_proj i)).1,
      fun hx ↦ (hb_span _ hx).1, fun hx ↦ (hb_span _ hx).2.symm⟩
  refine isInvolutiveDistributionOn_of_frame_lieBracket hU hX fun i j p hp ↦ ?_
  have hbr_proj := ProjectableVectorFieldOn.lieBracket hU hV hf (hb_proj i) (hb_proj j)
  have hbr_E0 : ∀ q ∈ U, VectorField.lieBracket ℝ (b i) (b j) q ∈ seq.E 0 q := by
    intro q hq
    have hE0_ker : ∀ r ∈ U, seq.E 0 r =
        LinearMap.ker (LinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)) := by
      intro r hr
      rw [hE0 r hr]
      apply le_antisymm
      · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; rfl
      · rintro ⟨dx, du⟩ hdx
        change dx = 0 at hdx
        subst hdx
        rw [Submodule.mem_span_range_iff_exists_fun]
        exact ⟨du, Prod.ext (by simp [Prod.fst_sum])
          (by ext k; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply])⟩
    have hconst := TauCeti.isInvolutiveDistribution_const
      (S := LinearMap.ker (LinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)))
      (Submodule.isClosed_of_finiteDimensional _)
    have hmem : mlieBracket 𝓘(ℝ, (Fin n → ℝ) × (Fin m → ℝ))
        (b i : (r : (Fin n → ℝ) × (Fin m → ℝ)) →
          TangentSpace 𝓘(ℝ, (Fin n → ℝ) × (Fin m → ℝ)) r)
        (b j : (r : (Fin n → ℝ) × (Fin m → ℝ)) →
          TangentSpace 𝓘(ℝ, (Fin n → ℝ) × (Fin m → ℝ)) r) q ∈
        LinearMap.ker (LinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)) :=
      hconst.mlieBracket_mem hU
        (contMDiffOn_vectorSpace_iff_contDiffOn.mpr
          ((projectableVectorFieldOn_iff _ _ _ _).mp (hb_proj i)).1 |>.mdifferentiableOn (by simp))
        (contMDiffOn_vectorSpace_iff_contDiffOn.mpr
          ((projectableVectorFieldOn_iff _ _ _ _).mp (hb_proj j)).1 |>.mdifferentiableOn (by simp))
        (fun r hr ↦ by
          have h : b i r ∈ LinearMap.ker (LinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)) := by
            rw [← hE0_ker r hr]
            exact hD0_le r hr (by rw [(hb_span r hr).2]; exact Submodule.subset_span ⟨i, rfl⟩)
          exact h)
        (fun r hr ↦ by
          have h : b j r ∈ LinearMap.ker (LinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)) := by
            rw [← hE0_ker r hr]
            exact hD0_le r hr (by rw [(hb_span r hr).2]; exact Submodule.subset_span ⟨j, rfl⟩)
          exact h)
        hq
    have heq : mlieBracket 𝓘(ℝ, (Fin n → ℝ) × (Fin m → ℝ))
        (b i : (r : (Fin n → ℝ) × (Fin m → ℝ)) →
          TangentSpace 𝓘(ℝ, (Fin n → ℝ) × (Fin m → ℝ)) r)
        (b j : (r : (Fin n → ℝ) × (Fin m → ℝ)) →
          TangentSpace 𝓘(ℝ, (Fin n → ℝ) × (Fin m → ℝ)) r) q =
        VectorField.lieBracket ℝ (b i) (b j) q :=
      congrFun mlieBracket_eq_lieBracket q
    rw [heq] at hmem
    rwa [hE0_ker q hq]
  exact hstep0.1.mem_of_projectable Subset.rfl hU Subset.rfl hV hbr_proj hbr_E0 hp

/-- The first pushforward distribution `Δ₁ = f_*(D₀)` is involutive on `V` when `∂_u f` has full
column rank `m` and `f(U) ⊇ V`. -/
theorem AlgorithmSequenceOn.isInvolutive_Δ1 {n m : ℕ}
    {U : Set ((Fin n → ℝ) × (Fin m → ℝ))} {V : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {seq : AlgorithmStep n m}
    (hf : ContDiffOn ℝ ∞ f.uncurry U)
    (hinjU : ∀ p ∈ U, Function.Injective (fderiv ℝ (fun u' ↦ f p.1 u') p.2))
    (hVf : ∀ z ∈ V, ∃ p ∈ U, f p.1 p.2 = z)
    (hseq : AlgorithmSequenceOn U V f seq) :
    TauCeti.IsInvolutiveDistributionOn 𝓘(ℝ, Fin n → ℝ) (seq.Δ 1) V := by
  obtain ⟨hU, hV, _, _, hE0, hstep⟩ := (algorithmSequenceOn_iff _ _ _ _).mp hseq
  have hstep0 := hstep 0
  obtain ⟨hD0_proj, hD0_le, _⟩ := (isLargestProjectableSubdistOn_iff _ _ _ _ _ _).mp hstep0.1
  obtain ⟨_, _, b, hb_proj, hb_span⟩ := (projectableDistributionOn_iff _ _ _ _ _).mp hD0_proj
  have hinvD0 := AlgorithmSequenceOn.isInvolutive_D0 hf hseq
  choose w hw_cd hw_eq using fun i ↦ ((projectableVectorFieldOn_iff _ _ _ _).mp (hb_proj i)).2
  have hdf_inj_E0 : ∀ p ∈ U, ∀ v ∈ seq.E 0 p, fderiv ℝ f.uncurry p v = 0 → v = 0 := by
    intro p hp v hv hfv
    rw [hE0 p hp, Submodule.mem_span_range_iff_exists_fun] at hv
    obtain ⟨c, rfl⟩ := hv
    have hv_eq : (∑ j : Fin m, c j • ((0 : Fin n → ℝ), Pi.single j (1 : ℝ))) = (0, c) :=
      Prod.ext (by simp [Prod.fst_sum])
        (by ext k; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply])
    rw [hv_eq] at hfv ⊢
    have hfd_u : HasFDerivAt (fun u' ↦ f p.1 u')
        ((fderiv ℝ f.uncurry p).comp
          ((0 : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)).prod
            (ContinuousLinearMap.id ℝ (Fin m → ℝ)))) p.2 := by
      have hd := (hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
      change HasFDerivAt (fun u' ↦ f.uncurry (p.1, id u')) _ p.2
      exact hd.hasFDerivAt.comp p.2
        ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id p.2))
    have hc0 : c = 0 := hinjU p hp (by
      simpa [hfd_u.fderiv, Prod.mk_zero_zero] using hfv)
    simp [hc0]
  have hw_frame : TauCeti.IsDistributionFrameOn 𝓘(ℝ, Fin n → ℝ) ∞ (seq.Δ 1) w V := by
    refine ⟨fun i ↦ contMDiffOn_vectorSpace_iff_contDiffOn.mpr (hw_cd i), ?_, ?_⟩
    · intro z hz
      obtain ⟨p, hp, rfl⟩ := hVf z hz
      change LinearIndependent ℝ (fun i ↦ w i (f p.1 p.2))
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsum : fderiv ℝ f.uncurry p (∑ i, c i • b i p) = 0 := by
        rw [map_sum]
        simpa [map_smul, (hw_eq _ p hp).2] using hc
      have hmemE0 : ∑ i, c i • b i p ∈ seq.E 0 p :=
        Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
          (hD0_le p hp (by rw [(hb_span p hp).2]; exact Submodule.subset_span ⟨i, rfl⟩))
      exact Fintype.linearIndependent_iff.mp (hb_span p hp).1 c (hdf_inj_E0 p hp _ hmemE0 hsum)
    · intro z hz
      obtain ⟨p, hp, rfl⟩ := hVf z hz
      change Submodule.span ℝ (Set.range fun i ↦ w i (f p.1 p.2)) = seq.Δ 1 (f p.1 p.2)
      rw [hstep0.2.2.1 p hp, (hb_span p hp).2, Submodule.map_span, ← Set.range_comp]
      congr 1
      ext v
      simp [Function.comp_def, (hw_eq _ p hp).2]
  refine isInvolutiveDistributionOn_of_frame_lieBracket hV hw_frame fun i j z hz ↦ ?_
  obtain ⟨p, hp, rfl⟩ := hVf z hz
  have hrel' : fderiv ℝ f.uncurry p (VectorField.lieBracket ℝ (b i) (b j) p) =
      VectorField.lieBracket ℝ (w i) (w j) (f p.1 p.2) :=
    fderiv_lieBracket_eq_of_fRelated
      (hf.contDiffAt (hU.mem_nhds hp))
      ((((projectableVectorFieldOn_iff _ _ _ _).mp (hb_proj i)).1.contDiffAt
        (hU.mem_nhds hp)).differentiableAt (by simp))
      ((((projectableVectorFieldOn_iff _ _ _ _).mp (hb_proj j)).1.contDiffAt
        (hU.mem_nhds hp)).differentiableAt (by simp))
      (((hw_cd i).contDiffAt (hV.mem_nhds (hw_eq i p hp).1)).differentiableAt (by simp))
      (((hw_cd j).contDiffAt (hV.mem_nhds (hw_eq j p hp).1)).differentiableAt (by simp))
      (Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq ↦ (hw_eq i q hq).2)
      (Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq ↦ (hw_eq j q hq).2)
  rw [← hrel', hstep0.2.2.1 p hp]
  refine Submodule.mem_map_of_mem ?_
  have hmem : mlieBracket 𝓘(ℝ, (Fin n → ℝ) × (Fin m → ℝ))
      (b i : (q : (Fin n → ℝ) × (Fin m → ℝ)) → TangentSpace 𝓘(ℝ, (Fin n → ℝ) × (Fin m → ℝ)) q)
      (b j : (q : (Fin n → ℝ) × (Fin m → ℝ)) → TangentSpace 𝓘(ℝ, (Fin n → ℝ) × (Fin m → ℝ)) q) p ∈
      seq.D 0 p :=
    hinvD0.mlieBracket_mem hU Subset.rfl
      (contMDiffOn_vectorSpace_iff_contDiffOn.mpr
        ((projectableVectorFieldOn_iff _ _ _ _).mp (hb_proj i)).1 |>.mdifferentiableOn (by simp))
      (contMDiffOn_vectorSpace_iff_contDiffOn.mpr
        ((projectableVectorFieldOn_iff _ _ _ _).mp (hb_proj j)).1 |>.mdifferentiableOn (by simp))
      (fun q hq ↦ by
        have h : b i q ∈ seq.D 0 q := by rw [(hb_span q hq).2]; exact Submodule.subset_span ⟨i, rfl⟩
        exact h)
      (fun q hq ↦ by
        have h : b j q ∈ seq.D 0 q := by rw [(hb_span q hq).2]; exact Submodule.subset_span ⟨j, rfl⟩
        exact h)
      hp
  have heq : mlieBracket 𝓘(ℝ, (Fin n → ℝ) × (Fin m → ℝ))
      (b i : (q : (Fin n → ℝ) × (Fin m → ℝ)) → TangentSpace 𝓘(ℝ, (Fin n → ℝ) × (Fin m → ℝ)) q)
      (b j : (q : (Fin n → ℝ) × (Fin m → ℝ)) → TangentSpace 𝓘(ℝ, (Fin n → ℝ) × (Fin m → ℝ)) q) p =
      VectorField.lieBracket ℝ (b i) (b j) p :=
    congrFun mlieBracket_eq_lieBracket p
  rwa [heq] at hmem

/-! ### 2. Local Frobenius Straightening (State Space and Fiberwise Input Space) -/

/-- Transport a smooth distribution frame and its involutivity along a continuous linear
equivalence `L : E ≃L[ℝ] E₁ × E₂` to `L '' U`, then apply `TauCeti`'s Frobenius theorem in product
coordinates. -/
theorem exists_local_straighten_of_cle {E E₁ E₂ : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {U : Set E} {D : E → Submodule ℝ E} {d : ℕ}
    (hD : IsSmoothDistributionOn U D d)
    (hinv : TauCeti.IsInvolutiveDistributionOn 𝓘(ℝ, E) D U)
    {p₀ : E} (hp₀ : p₀ ∈ U)
    (hdim : Module.finrank ℝ E₁ = d)
    (L : E ≃L[ℝ] E₁ × E₂)
    (hdisj : Disjoint ((D p₀).map L.toLinearMap) (LinearMap.ker (LinearMap.fst ℝ E₁ E₂))) :
    ∃ Φ : OpenPartialHomeomorph E (E₁ × E₂),
      p₀ ∈ Φ.source ∧ Φ.source ⊆ U ∧
      ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
      ∀ p ∈ Φ.source, (D p).map (fderiv ℝ Φ p : E →ₗ[ℝ] E₁ × E₂) =
        LinearMap.ker (LinearMap.snd ℝ E₁ E₂) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace E₁ := FiniteDimensional.completeSpace ℝ E₁
  have : CompleteSpace E₂ := FiniteDimensional.completeSpace ℝ E₂
  obtain ⟨hU, v, hv_cd, hv_span⟩ := (isSmoothDistributionOn_iff _ _ _).mp hD
  let U' : Set (E₁ × E₂) := L.symm ⁻¹' U
  have hU' : IsOpen U' := hU.preimage L.symm.continuous
  let D' : E₁ × E₂ → Submodule ℝ (E₁ × E₂) := fun q ↦ (D (L.symm q)).map L.toLinearMap
  let X' : Fin (Module.finrank ℝ E₁) → E₁ × E₂ → E₁ × E₂ :=
    fun i q ↦ L (v (Fin.cast hdim i) (L.symm q))
  have hX' : TauCeti.IsDistributionFrameOn 𝓘(ℝ, E₁ × E₂) (⊤ + 1 : ℕ∞) D' X' U' := by
    have htop : ((⊤ + 1 : ℕ∞) : ℕ∞ω) = (∞ : ℕ∞ω) := by simp
    rw [htop]
    refine ⟨fun i ↦ contMDiffOn_vectorSpace_iff_contDiffOn.mpr
        (L.contDiff.comp_contDiffOn ((hv_cd (Fin.cast hdim i)).comp L.symm.contDiff.contDiffOn
          (fun _ hq ↦ hq))),
      fun {q} hq ↦ ?_, fun {q} hq ↦ ?_⟩
    · have hli := (hv_span (L.symm q) hq).1
      have hli_cast : LinearIndependent ℝ (fun i : Fin (Module.finrank ℝ E₁) ↦
          v (Fin.cast hdim i) (L.symm q)) :=
        hli.comp (Fin.cast hdim) (Fin.cast_injective hdim)
      exact hli_cast.map' L.toLinearMap L.ker
    · rw [show D' q = (D (L.symm q)).map L.toLinearMap from rfl, (hv_span (L.symm q) hq).2,
        Submodule.map_span, ← Set.range_comp]
      congr 1
      ext y
      simp only [X']
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨Fin.cast hdim i, rfl⟩
      · rintro ⟨j, rfl⟩; exact ⟨Fin.cast hdim.symm j, by simp [Fin.cast_cast]; rfl⟩
  have hinv' : TauCeti.IsInvolutiveDistributionOn 𝓘(ℝ, E₁ × E₂) D' U' := by
    apply TauCeti.isInvolutiveDistributionOn_iff.mpr
    intro W hW hWU' V₁ V₂ hV₁ hV₂ hV₁D hV₂D q₀ hq₀
    let W₀ : Set E := L ⁻¹' W
    have hW₀ : IsOpen W₀ := hW.preimage L.continuous
    have hW₀U : W₀ ⊆ U := fun p hp ↦ by
      have : L p ∈ U' := hWU' hp
      simpa [U'] using this
    let V₁₀ : (p : E) → TangentSpace 𝓘(ℝ, E) p := fun p ↦ L.symm (V₁ (L p))
    let V₂₀ : (p : E) → TangentSpace 𝓘(ℝ, E) p := fun p ↦ L.symm (V₂ (L p))
    have hV₁₀ : MDiff[W₀] (T% V₁₀) :=
      TauCeti.mdifferentiableOn_vectorSpace_iff_differentiableOn.mpr
        (L.symm.differentiable.comp_differentiableOn
          ((TauCeti.mdifferentiableOn_vectorSpace_iff_differentiableOn.mp hV₁).comp
            L.differentiable.differentiableOn (fun _ hp ↦ hp)))
    have hV₂₀ : MDiff[W₀] (T% V₂₀) :=
      TauCeti.mdifferentiableOn_vectorSpace_iff_differentiableOn.mpr
        (L.symm.differentiable.comp_differentiableOn
          ((TauCeti.mdifferentiableOn_vectorSpace_iff_differentiableOn.mp hV₂).comp
            L.differentiable.differentiableOn (fun _ hp ↦ hp)))
    have hmem0 : mlieBracket 𝓘(ℝ, E) V₁₀ V₂₀ (L.symm q₀) ∈ D (L.symm q₀) :=
      hinv.mlieBracket_mem hW₀ hW₀U hV₁₀ hV₂₀
        (fun p hp ↦ by
          have h := hV₁D (L p) hp
          simp only [D', L.symm_apply_apply] at h
          obtain ⟨u, hu, hu_eq⟩ := h
          have hVeq : V₁₀ p = u := by
            change L.symm (V₁ (L p)) = u
            rw [← hu_eq]; exact L.symm_apply_apply u
          rw [hVeq]; exact hu)
        (fun p hp ↦ by
          have h := hV₂D (L p) hp
          simp only [D', L.symm_apply_apply] at h
          obtain ⟨u, hu, hu_eq⟩ := h
          have hVeq : V₂₀ p = u := by
            change L.symm (V₂ (L p)) = u
            rw [← hu_eq]; exact L.symm_apply_apply u
          rw [hVeq]; exact hu)
        (by simpa [W₀] using hq₀)
    have hrel' : L (VectorField.lieBracket ℝ (V₁₀ : E → E) (V₂₀ : E → E) (L.symm q₀)) =
        VectorField.lieBracket ℝ (V₁ : E₁ × E₂ → E₁ × E₂) (V₂ : E₁ × E₂ → E₁ × E₂) q₀ := by
      let Lc : E →L[ℝ] E₁ × E₂ := L
      have h := fderiv_lieBracket_eq_of_fRelated (f := Lc) (p := L.symm q₀)
        Lc.contDiff.contDiffAt
        ((TauCeti.mdifferentiableOn_vectorSpace_iff_differentiableOn.mp hV₁₀).differentiableAt
          (hW₀.mem_nhds (by simpa [W₀] using hq₀)))
        ((TauCeti.mdifferentiableOn_vectorSpace_iff_differentiableOn.mp hV₂₀).differentiableAt
          (hW₀.mem_nhds (by simpa [W₀] using hq₀)))
        ((TauCeti.mdifferentiableOn_vectorSpace_iff_differentiableOn.mp hV₁).differentiableAt
          (hW.mem_nhds (by simpa [Lc] using hq₀)))
        ((TauCeti.mdifferentiableOn_vectorSpace_iff_differentiableOn.mp hV₂).differentiableAt
          (hW.mem_nhds (by simpa [Lc] using hq₀)))
        (Filter.Eventually.of_forall fun p ↦ by
          rw [Lc.hasFDerivAt.fderiv]; exact L.apply_symm_apply _)
        (Filter.Eventually.of_forall fun p ↦ by
          rw [Lc.hasFDerivAt.fderiv]; exact L.apply_symm_apply _)
      rw [Lc.hasFDerivAt.fderiv] at h
      simpa [Lc] using h
    have heq0 : mlieBracket 𝓘(ℝ, E) V₁₀ V₂₀ (L.symm q₀) =
        VectorField.lieBracket ℝ (V₁₀ : E → E) (V₂₀ : E → E) (L.symm q₀) :=
      congrFun mlieBracket_eq_lieBracket (L.symm q₀)
    have heq1 : mlieBracket 𝓘(ℝ, E₁ × E₂) V₁ V₂ q₀ =
        VectorField.lieBracket ℝ (V₁ : E₁ × E₂ → E₁ × E₂) (V₂ : E₁ × E₂ → E₁ × E₂) q₀ :=
      congrFun mlieBracket_eq_lieBracket q₀
    rw [heq0] at hmem0
    have hmem1 : VectorField.lieBracket ℝ (V₁ : E₁ × E₂ → E₁ × E₂) (V₂ : E₁ × E₂ → E₁ × E₂) q₀ ∈
        D' q₀ := by
      rw [← hrel']
      exact Submodule.mem_map_of_mem hmem0
    rw [heq1]
    exact hmem1
  have hp₀U' : L p₀ ∈ U' := by simpa [U'] using hp₀
  have hdisj' : Disjoint (D' (L p₀)) (LinearMap.ker (LinearMap.fst ℝ E₁ E₂)) := by
    simpa [D'] using hdisj
  obtain ⟨φ, hsrc, _, hφ_cd, hφs_cd, hmap⟩ :=
    hX'.exists_openPartialHomeomorph_map_fderiv_eq_ker_snd hU' hinv' hp₀U' hdisj'
  have htop : (∞ + 1 : ℕ∞ω) = ∞ := by simp
  rw [htop] at hφ_cd hφs_cd
  let φ' := φ.restrOpen (φ.source ∩ U') (φ.open_source.inter hU')
  let Φ : OpenPartialHomeomorph E (E₁ × E₂) := L.toHomeomorph.toOpenPartialHomeomorph.trans φ'
  refine ⟨Φ, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨trivial, ?_⟩
    change L p₀ ∈ φ'.source
    rw [φ.restrOpen_source]
    exact ⟨hsrc, hsrc, hp₀U'⟩
  · intro p hp
    have hq : L p ∈ φ'.source := hp.2
    rw [φ.restrOpen_source] at hq
    simpa [U'] using hq.2.2
  · intro p hp
    have hq : L p ∈ φ.source := by
      have h := hp.2; rw [φ.restrOpen_source] at h; exact h.1
    have h1 := (hφ_cd.contDiffAt (φ.open_source.mem_nhds hq)).comp p L.contDiff.contDiffAt
    exact h1.contDiffWithinAt
  · intro q hq
    have hq' : q ∈ φ.target := by
      have hm := φ'.map_target hq.1
      rw [φ.restrOpen_source] at hm
      have := φ.map_source hm.1
      rwa [show φ (φ'.symm q) = q from by
        change φ' (φ'.symm q) = q; exact φ'.right_inv hq.1] at this
    have h1 := L.symm.contDiff.contDiffAt.comp q (hφs_cd.contDiffAt (φ.open_target.mem_nhds hq'))
    exact h1.contDiffWithinAt
  · intro p hp
    have hq : L p ∈ φ.source := by
      have h := hp.2; rw [φ.restrOpen_source] at h; exact h.1
    have hdφ : DifferentiableAt ℝ φ (L p) :=
      (hφ_cd.contDiffAt (φ.open_source.mem_nhds hq)).differentiableAt (by simp)
    have hfd : fderiv ℝ Φ p = (fderiv ℝ φ (L p)).comp (L : E →L[ℝ] E₁ × E₂) :=
      (hdφ.hasFDerivAt.comp p L.hasFDerivAt).fderiv
    rw [hfd]
    change (D p).map ((fderiv ℝ φ (L p)).toLinearMap.comp L.toLinearMap) = _
    rw [Submodule.map_comp]
    simpa [D'] using hmap (L p) hq

/-- Local Frobenius straightening on state space `ℝⁿ`: an involutive smooth rank-`d` distribution
`Δ` on open `V ⊆ ℝⁿ` (`d ≤ n`) can be straightened near `x₀ ∈ V` by a local `C^∞` diffeomorphism
`Φ_x : ℝⁿ → ℝ^{n-d} × ℝ^d` so that `dΦ_x(Δ) = {0} × ℝ^d`. -/
theorem exists_local_diffeo_straighten_state {n d : ℕ}
    {V : Set (Fin n → ℝ)} {Δ : (Fin n → ℝ) → Submodule ℝ (Fin n → ℝ)}
    (hΔ : IsSmoothDistributionOn V Δ d)
    (hinv : TauCeti.IsInvolutiveDistributionOn 𝓘(ℝ, Fin n → ℝ) Δ V)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ V) (hd : d ≤ n) :
    ∃ Φ : OpenPartialHomeomorph (Fin n → ℝ) ((Fin (n - d) → ℝ) × (Fin d → ℝ)),
      x₀ ∈ Φ.source ∧ Φ.source ⊆ V ∧
      ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
      ∀ x ∈ Φ.source, (Δ x).map (fderiv ℝ Φ x : _ →ₗ[ℝ] _) =
        LinearMap.ker (LinearMap.fst ℝ (Fin (n - d) → ℝ) (Fin d → ℝ)) := by
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl (Δ x₀)
  have hdimΔ : Module.finrank ℝ (Δ x₀) = d := hΔ.finrank_eq hx₀
  have hdimT : Module.finrank ℝ T = n - d := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hT
    rw [hdimΔ, Module.finrank_fin_fun] at hadd
    omega
  let e₁ : Δ x₀ ≃ₗ[ℝ] (Fin d → ℝ) :=
    LinearEquiv.ofFinrankEq (Δ x₀) (Fin d → ℝ) (by rw [hdimΔ, Module.finrank_fin_fun])
  let e₂ : T ≃ₗ[ℝ] (Fin (n - d) → ℝ) :=
    LinearEquiv.ofFinrankEq T (Fin (n - d) → ℝ) (by rw [hdimT, Module.finrank_fin_fun])
  let L_lin : (Fin n → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) × (Fin (n - d) → ℝ) :=
    (Submodule.prodEquivOfIsCompl (Δ x₀) T hT).symm.trans (e₁.prodCongr e₂)
  let L : (Fin n → ℝ) ≃L[ℝ] (Fin d → ℝ) × (Fin (n - d) → ℝ) := L_lin.toContinuousLinearEquiv
  have hdisj : Disjoint ((Δ x₀).map L.toLinearMap)
      (LinearMap.ker (LinearMap.fst ℝ (Fin d → ℝ) (Fin (n - d) → ℝ))) := by
    rw [Submodule.disjoint_def]
    rintro ⟨a, b⟩ hmem ha0
    change a = 0 at ha0
    obtain ⟨v, hv, hv_eq⟩ := hmem
    have hL : (L.toLinearMap : (Fin n → ℝ) → _) v = (e₁ ⟨v, hv⟩, 0) := by
      have h1 : (Submodule.prodEquivOfIsCompl (Δ x₀) T hT).symm v = (⟨v, hv⟩, 0) :=
        (Submodule.prodEquivOfIsCompl (Δ x₀) T hT).symm_apply_eq.mpr (by simp)
      change (e₁.prodCongr e₂) ((Submodule.prodEquivOfIsCompl (Δ x₀) T hT).symm v) = _
      rw [h1]; simp
    rw [hL] at hv_eq
    have hb0 : b = 0 := (congrArg Prod.snd hv_eq).symm
    exact Prod.ext ha0 hb0
  obtain ⟨Φ₀, hsrc, hsub, hcd, hcds, hmap⟩ :=
    exists_local_straighten_of_cle hΔ hinv hx₀ (Module.finrank_fin_fun ℝ) L hdisj
  let sw : ((Fin d → ℝ) × (Fin (n - d) → ℝ)) ≃L[ℝ] ((Fin (n - d) → ℝ) × (Fin d → ℝ)) :=
    ContinuousLinearEquiv.prodComm ℝ (Fin d → ℝ) (Fin (n - d) → ℝ)
  let Φ := Φ₀.trans sw.toHomeomorph.toOpenPartialHomeomorph
  refine ⟨Φ, ⟨hsrc, trivial⟩, fun x hx ↦ hsub hx.1, ?_, ?_, fun x hx ↦ ?_⟩
  · exact sw.contDiff.comp_contDiffOn (hcd.mono fun x hx ↦ hx.1)
  · intro q hq
    have hq' : sw.symm q ∈ Φ₀.target := by simpa [Φ] using hq.2
    exact ((hcds.contDiffAt (Φ₀.open_target.mem_nhds hq')).comp q
      sw.symm.contDiff.contDiffAt).contDiffWithinAt
  · have hd : DifferentiableAt ℝ Φ₀ x :=
      (hcd.contDiffAt (Φ₀.open_source.mem_nhds hx.1)).differentiableAt (by simp)
    have hfd : fderiv ℝ Φ x = (sw : _ →L[ℝ] _).comp (fderiv ℝ Φ₀ x) :=
      (sw.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
    rw [hfd]
    change (Δ x).map (sw.toLinearMap.comp (fderiv ℝ Φ₀ x : _ →ₗ[ℝ] _)) = _
    rw [Submodule.map_comp, hmap x hx.1]
    ext ⟨a, b⟩
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.fst_apply, LinearMap.snd_apply]
    constructor
    · rintro ⟨⟨x₁, x₂⟩, hx₂, hab⟩
      have : x₂ = a := congrArg Prod.fst hab
      rw [← this]
      exact hx₂
    · intro ha
      exact ⟨(b, 0), rfl, Prod.ext ha.symm rfl⟩

/-- Fiber-preserving local Frobenius straightening on `ℝⁿ × ℝᵐ`: a vertical involutive smooth
rank-`d` distribution `D ⊆ {0} × ℝᵐ` on open `U` (`d ≤ m`) can be straightened near `(x₀, u₀) ∈ U`
by a fiber-preserving local `C^∞` diffeomorphism `Φ(x, u) = (x, Φ_u(x, u))` into
`ℝⁿ × (ℝ^{m-d} × ℝ^d)` so that `dΦ(D) = {0} × ({0} × ℝ^d)`. -/
theorem exists_local_fiber_diffeo_straighten_input {n m d : ℕ}
    {U : Set ((Fin n → ℝ) × (Fin m → ℝ))}
    {D : (Fin n → ℝ) × (Fin m → ℝ) → Submodule ℝ ((Fin n → ℝ) × (Fin m → ℝ))}
    (hD : IsSmoothDistributionOn U D d)
    (hinv : TauCeti.IsInvolutiveDistributionOn 𝓘(ℝ, (Fin n → ℝ) × (Fin m → ℝ)) D U)
    (hvert : ∀ p ∈ U, D p ≤ LinearMap.ker (LinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)))
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} (hp₀ : (x₀, u₀) ∈ U) (hd : d ≤ m) :
    ∃ Φ : OpenPartialHomeomorph ((Fin n → ℝ) × (Fin m → ℝ))
        ((Fin n → ℝ) × ((Fin (m - d) → ℝ) × (Fin d → ℝ))),
      (x₀, u₀) ∈ Φ.source ∧ Φ.source ⊆ U ∧
      ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
      (∀ p ∈ Φ.source, (Φ p).1 = p.1) ∧
      (∀ q ∈ Φ.target, (Φ.symm q).1 = q.1) ∧
      ∀ p ∈ Φ.source, (D p).map (fderiv ℝ Φ p : _ →ₗ[ℝ] _) =
        Submodule.span ℝ (Set.range fun j : Fin d ↦
          ((0 : Fin n → ℝ), ((0 : Fin (m - d) → ℝ), Pi.single j (1 : ℝ)))) := by
  let p₀ : (Fin n → ℝ) × (Fin m → ℝ) := (x₀, u₀)
  -- Project `D p₀` to `ℝᵐ`, where it has the same dimension `d`.
  let S : Submodule ℝ (Fin m → ℝ) :=
    (D p₀).map (LinearMap.snd ℝ (Fin n → ℝ) (Fin m → ℝ))
  have hsnd_inj : Set.InjOn (LinearMap.snd ℝ (Fin n → ℝ) (Fin m → ℝ)) (D p₀) := by
    intro v hv w hw hvw
    have h1 : v.1 = 0 := hvert p₀ hp₀ hv
    have h2 : w.1 = 0 := hvert p₀ hp₀ hw
    exact Prod.ext (h1.trans h2.symm) hvw
  have hdimS : Module.finrank ℝ S = d := by
    have hker :
        LinearMap.ker ((LinearMap.snd ℝ (Fin n → ℝ) (Fin m → ℝ)).domRestrict (D p₀)) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro ⟨v, hv⟩ h0
      ext1
      exact hsnd_inj hv (D p₀).zero_mem h0
    have hrg :
        LinearMap.range ((LinearMap.snd ℝ (Fin n → ℝ) (Fin m → ℝ)).domRestrict (D p₀)) = S := by
      ext u; simp [S]
    have h := LinearMap.finrank_range_add_finrank_ker
      ((LinearMap.snd ℝ (Fin n → ℝ) (Fin m → ℝ)).domRestrict (D p₀))
    rw [hrg, hker, finrank_bot, add_zero, hD.finrank_eq hp₀] at h
    exact h
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl S
  have hdimT : Module.finrank ℝ T = m - d := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hT
    rw [hdimS, Module.finrank_fin_fun] at hadd
    omega
  let e₁ : S ≃ₗ[ℝ] (Fin d → ℝ) :=
    LinearEquiv.ofFinrankEq S (Fin d → ℝ) (by rw [hdimS, Module.finrank_fin_fun])
  let e₂ : T ≃ₗ[ℝ] (Fin (m - d) → ℝ) :=
    LinearEquiv.ofFinrankEq T (Fin (m - d) → ℝ) (by rw [hdimT, Module.finrank_fin_fun])
  let Lu : (Fin m → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) × (Fin (m - d) → ℝ) :=
    (Submodule.prodEquivOfIsCompl S T hT).symm.trans (e₁.prodCongr e₂)
  let L_lin : ((Fin n → ℝ) × (Fin m → ℝ)) ≃ₗ[ℝ]
      (Fin d → ℝ) × ((Fin n → ℝ) × (Fin (m - d) → ℝ)) :=
    { toFun := fun p ↦ ((Lu p.2).1, (p.1, (Lu p.2).2))
      invFun := fun q ↦ (q.2.1, Lu.symm (q.1, q.2.2))
      left_inv := fun ⟨x, u⟩ ↦ Prod.ext rfl (by simp)
      right_inv := fun ⟨a, x, b⟩ ↦ Prod.ext (by simp) (Prod.ext rfl (by simp))
      map_add' := fun p q ↦ by simp
      map_smul' := fun c p ↦ by simp }
  let L : ((Fin n → ℝ) × (Fin m → ℝ)) ≃L[ℝ]
      (Fin d → ℝ) × ((Fin n → ℝ) × (Fin (m - d) → ℝ)) := L_lin.toContinuousLinearEquiv
  have hdisj : Disjoint ((D p₀).map L.toLinearMap)
      (LinearMap.ker (LinearMap.fst ℝ (Fin d → ℝ) ((Fin n → ℝ) × (Fin (m - d) → ℝ)))) := by
    rw [Submodule.disjoint_def]
    rintro ⟨a, x, b⟩ hmem ha0
    change a = 0 at ha0
    obtain ⟨v, hv, hv_eq⟩ := hmem
    have hv1 : v.1 = 0 := hvert p₀ hp₀ hv
    have hv2 : v.2 ∈ S := ⟨v, hv, rfl⟩
    have hLu : Lu v.2 = (e₁ ⟨v.2, hv2⟩, 0) := by
      have h1 : (Submodule.prodEquivOfIsCompl S T hT).symm v.2 = (⟨v.2, hv2⟩, 0) :=
        (Submodule.prodEquivOfIsCompl S T hT).symm_apply_eq.mpr (by simp)
      change (e₁.prodCongr e₂) ((Submodule.prodEquivOfIsCompl S T hT).symm v.2) = _
      rw [h1]; simp
    have hL : (L.toLinearMap : _ → _) v = (e₁ ⟨v.2, hv2⟩, (0, 0)) := by
      change ((Lu v.2).1, (v.1, (Lu v.2).2)) = _
      rw [hLu, hv1]
    rw [hL] at hv_eq
    have hx0 : x = 0 := (congrArg (fun q ↦ q.2.1) hv_eq).symm
    have hb0 : b = 0 := (congrArg (fun q ↦ q.2.2) hv_eq).symm
    exact Prod.ext ha0 (Prod.ext hx0 hb0)
  obtain ⟨Φ₀, hsrc₀, hsub₀, hcd₀, hcds₀, hmap₀⟩ :=
    exists_local_straighten_of_cle hD hinv hp₀ (Module.finrank_fin_fun ℝ) L hdisj
  -- Extract `φ₁, φ₂` and build linear projection `P` so `g(x, u) = (x, (P (φ₂(x, u)), φ₁(x, u)))`.
  let F := (Fin n → ℝ) × (Fin (m - d) → ℝ)
  let φ₁ : (Fin n → ℝ) × (Fin m → ℝ) → (Fin d → ℝ) := fun p ↦ (Φ₀ p).1
  let φ₂ : (Fin n → ℝ) × (Fin m → ℝ) → F := fun p ↦ (Φ₀ p).2
  have hdΦ₀ : DifferentiableAt ℝ Φ₀ p₀ :=
    (hcd₀.contDiffAt (Φ₀.open_source.mem_nhds hsrc₀)).differentiableAt (by simp)
  have hdΦ₀s : DifferentiableAt ℝ Φ₀.symm (Φ₀ p₀) :=
    (hcds₀.contDiffAt (Φ₀.open_target.mem_nhds (Φ₀.map_source hsrc₀))).differentiableAt (by simp)
  have hΦ₀_inv : (fderiv ℝ Φ₀ p₀).comp (fderiv ℝ Φ₀.symm (Φ₀ p₀)) =
      ContinuousLinearMap.id ℝ ((Fin d → ℝ) × F) := by
    have h := Φ₀.fderiv_comp_fderiv_symm (Φ₀.map_source hsrc₀)
      (by rwa [Φ₀.left_inv hsrc₀]) hdΦ₀s
    rwa [Φ₀.left_inv hsrc₀] at h
  have hΦ₀_inj : Function.Injective (fderiv ℝ Φ₀ p₀) := by
    have hL := Φ₀.fderiv_symm_comp_fderiv (Φ₀.map_source hsrc₀)
      (by rwa [Φ₀.left_inv hsrc₀]) hdΦ₀s
    rw [Φ₀.left_inv hsrc₀] at hL
    intro v w hvw
    have h1 := DFunLike.congr_fun hL v
    have h2 := DFunLike.congr_fun hL w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, hvw, h2]
  have hdφ₂ : HasFDerivAt φ₂ ((ContinuousLinearMap.snd ℝ (Fin d → ℝ) F).comp (fderiv ℝ Φ₀ p₀)) p₀ :=
    (ContinuousLinearMap.snd ℝ (Fin d → ℝ) F).hasFDerivAt.comp p₀ hdΦ₀.hasFDerivAt
  have hker_φ₂ : LinearMap.ker (fderiv ℝ φ₂ p₀ : _ →ₗ[ℝ] F) = D p₀ := by
    ext v
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hdφ₂.fderiv,
      ContinuousLinearMap.comp_apply]
    change (fderiv ℝ Φ₀ p₀ v).2 = 0 ↔ v ∈ D p₀
    constructor
    · intro hv
      have hmem : fderiv ℝ Φ₀ p₀ v ∈ LinearMap.ker (LinearMap.snd ℝ (Fin d → ℝ) F) := hv
      rw [← hmap₀ p₀ hsrc₀] at hmem
      obtain ⟨w, hw, hw_eq⟩ := hmem
      have : w = v := hΦ₀_inj hw_eq
      rwa [← this]
    · intro hv
      have hmem : fderiv ℝ Φ₀ p₀ v ∈ (D p₀).map (fderiv ℝ Φ₀ p₀ : _ →ₗ[ℝ] _) :=
        Submodule.mem_map_of_mem hv
      rw [hmap₀ p₀ hsrc₀] at hmem
      exact hmem
  -- Right inverse of `fderiv ℝ φ₂ p₀`: `R y = fderiv ℝ Φ₀.symm (Φ₀ p₀) (0, y)`.
  let R : F →ₗ[ℝ] ((Fin n → ℝ) × (Fin m → ℝ)) :=
    (fderiv ℝ Φ₀.symm (Φ₀ p₀) : _ →ₗ[ℝ] _).comp (LinearMap.inr ℝ (Fin d → ℝ) F)
  have hφ₂_R : ∀ y : F, fderiv ℝ φ₂ p₀ (R y) = y := fun y ↦ by
    rw [hdφ₂.fderiv, ContinuousLinearMap.comp_apply]
    have h := DFunLike.congr_fun hΦ₀_inv (0, y)
    simpa [R] using congrArg Prod.snd h
  let A : F →ₗ[ℝ] (Fin n → ℝ) := (LinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)).comp R
  have hA_comp : ∀ v, A (fderiv ℝ φ₂ p₀ v) = v.1 := fun v ↦ by
    have hdiff : R (fderiv ℝ φ₂ p₀ v) - v ∈ LinearMap.ker (fderiv ℝ φ₂ p₀ : _ →ₗ[ℝ] F) := by
      rw [LinearMap.mem_ker, map_sub, ContinuousLinearMap.coe_coe, hφ₂_R, sub_self]
    rw [hker_φ₂] at hdiff
    have h0 : (R (fderiv ℝ φ₂ p₀ v) - v).1 = 0 := hvert p₀ hp₀ hdiff
    exact sub_eq_zero.mp h0
  have hA_surj : Function.Surjective A := fun x ↦
    ⟨fderiv ℝ φ₂ p₀ (x, 0), hA_comp (x, 0)⟩
  have hdim_kerA : Module.finrank ℝ (LinearMap.ker A) = m - d := by
    have h := LinearMap.finrank_range_add_finrank_ker A
    rw [LinearMap.range_eq_top.mpr hA_surj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun] at h
    omega
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker A)
  let eK : LinearMap.ker A ≃ₗ[ℝ] (Fin (m - d) → ℝ) :=
    LinearEquiv.ofFinrankEq (LinearMap.ker A) (Fin (m - d) → ℝ)
      (by rw [hdim_kerA, Module.finrank_fin_fun])
  let P_lin : F →ₗ[ℝ] (Fin (m - d) → ℝ) :=
    eK.toLinearMap.comp ((LinearMap.fst ℝ (LinearMap.ker A) C).comp
      (Submodule.prodEquivOfIsCompl (LinearMap.ker A) C hC).symm.toLinearMap)
  let P : F →L[ℝ] (Fin (m - d) → ℝ) := P_lin.toContinuousLinearMap
  have hAP_inj : ∀ y : F, A y = 0 → P y = 0 → y = 0 := by
    intro y hAy hPy
    have hyK : y ∈ LinearMap.ker A := hAy
    have h1 : (Submodule.prodEquivOfIsCompl (LinearMap.ker A) C hC).symm y = (⟨y, hyK⟩, 0) :=
      (Submodule.prodEquivOfIsCompl (LinearMap.ker A) C hC).symm_apply_eq.mpr (by simp)
    have h2 : eK ⟨y, hyK⟩ = 0 := by
      have hPl : P_lin y = 0 := hPy
      have h3 : P_lin y = eK ⟨y, hyK⟩ := by
        change eK ((Submodule.prodEquivOfIsCompl (LinearMap.ker A) C hC).symm y).1 = _
        rw [h1]
      rw [← h3]; exact hPl
    have h3 : (⟨y, hyK⟩ : LinearMap.ker A) = 0 := eK.injective (by simpa using h2)
    exact congrArg Subtype.val h3
  -- Define `g (x, u) = (x, (P (φ₂ (x, u)), φ₁ (x, u)))`.
  let g : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × ((Fin (m - d) → ℝ) × (Fin d → ℝ)) :=
    fun p ↦ (p.1, (P (φ₂ p), φ₁ p))
  have hg_cd : ContDiffOn ℝ ∞ g Φ₀.source :=
    contDiffOn_fst.prodMk
      ((P.contDiff.comp_contDiffOn (contDiff_snd.comp_contDiffOn hcd₀)).prodMk
        (contDiff_fst.comp_contDiffOn hcd₀))
  have hg_fderiv : ∀ p ∈ Φ₀.source, HasFDerivAt g
      ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)).prod
        ((P.comp ((ContinuousLinearMap.snd ℝ (Fin d → ℝ) F).comp (fderiv ℝ Φ₀ p))).prod
          ((ContinuousLinearMap.fst ℝ (Fin d → ℝ) F).comp (fderiv ℝ Φ₀ p)))) p := by
    intro p hp
    have hd := (hcd₀.contDiffAt (Φ₀.open_source.mem_nhds hp)).differentiableAt (by simp)
    exact (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)).hasFDerivAt.prodMk
      ((P.hasFDerivAt.comp p
          ((ContinuousLinearMap.snd ℝ (Fin d → ℝ) F).hasFDerivAt.comp p hd.hasFDerivAt)).prodMk
        ((ContinuousLinearMap.fst ℝ (Fin d → ℝ) F).hasFDerivAt.comp p hd.hasFDerivAt))
  have hdg0_inj : Function.Injective (fderiv ℝ g p₀).toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, (hg_fderiv p₀ hsrc₀).fderiv] at hv
    have hv1 : v.1 = 0 := congrArg Prod.fst hv
    have hP0 : P (fderiv ℝ φ₂ p₀ v) = 0 := by
      have h := congrArg (fun q ↦ q.2.1) hv
      simpa [hdφ₂.fderiv] using h
    have hφ₁0 : (fderiv ℝ Φ₀ p₀ v).1 = 0 := congrArg (fun q ↦ q.2.2) hv
    have hφ₂0 : fderiv ℝ φ₂ p₀ v = 0 := hAP_inj _ (by rw [hA_comp, hv1]) hP0
    have hΦ₀0 : fderiv ℝ Φ₀ p₀ v = 0 := Prod.ext hφ₁0 (by simpa [hdφ₂.fderiv] using hφ₂0)
    exact hΦ₀_inj (by rw [hΦ₀0, map_zero])
  have hdg0_surj : Function.Surjective (fderiv ℝ g p₀).toLinearMap := by
    have hfr : Module.finrank ℝ ((Fin n → ℝ) × (Fin m → ℝ)) =
        Module.finrank ℝ ((Fin n → ℝ) × ((Fin (m - d) → ℝ) × (Fin d → ℝ))) := by
      simp only [Module.finrank_prod, Module.finrank_fin_fun]; omega
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hdg0_inj
  let eg : ((Fin n → ℝ) × (Fin m → ℝ)) ≃L[ℝ]
      ((Fin n → ℝ) × ((Fin (m - d) → ℝ) × (Fin d → ℝ))) :=
    (LinearEquiv.ofBijective (fderiv ℝ g p₀).toLinearMap
      ⟨hdg0_inj, hdg0_surj⟩).toContinuousLinearEquiv
  obtain ⟨Φ, hΦ_eq, hsrc, hsub_src, hcds⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hg_cd Φ₀.open_source hsrc₀ (by simp)
      (e := eg) (ContinuousLinearMap.ext fun _ ↦ rfl)
  have hcd : ContDiffOn ℝ ∞ Φ Φ.source := hΦ_eq ▸ hg_cd.mono hsub_src
  refine ⟨Φ, hsrc, hsub_src.trans hsub₀, hcd, hcds,
    fun p _ ↦ by rw [hΦ_eq],
    fun q hq ↦ by
      have h := congrArg Prod.fst (Φ.right_inv hq)
      rw [hΦ_eq] at h
      exact h,
    fun p hp ↦ ?_⟩
  have hp₀' : p ∈ Φ₀.source := hsub_src hp
  have hpU : p ∈ U := hsub₀ hp₀'
  have hdΦ : DifferentiableAt ℝ Φ p :=
    (hcd.contDiffAt (Φ.open_source.mem_nhds hp)).differentiableAt (by simp)
  have hdΦs : DifferentiableAt ℝ Φ.symm (Φ p) :=
    (hcds.contDiffAt (Φ.open_target.mem_nhds (Φ.map_source hp))).differentiableAt (by simp)
  have hΦ_inj : Function.Injective (fderiv ℝ Φ p) := by
    have hL := Φ.fderiv_symm_comp_fderiv (Φ.map_source hp) (by rwa [Φ.left_inv hp]) hdΦs
    rw [Φ.left_inv hp] at hL
    intro v w hvw
    have h1 := DFunLike.congr_fun hL v
    have h2 := DFunLike.congr_fun hL w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, hvw, h2]
  have hle : (D p).map (fderiv ℝ Φ p : _ →ₗ[ℝ] _) ≤
      Submodule.span ℝ (Set.range fun j : Fin d ↦
        ((0 : Fin n → ℝ), ((0 : Fin (m - d) → ℝ), Pi.single j (1 : ℝ)))) := by
    rintro _ ⟨v, hv, rfl⟩
    rw [hΦ_eq, (hg_fderiv p hp₀').fderiv]
    have hv1 : v.1 = 0 := hvert p hpU hv
    have hφ₂v : (fderiv ℝ Φ₀ p v).2 = 0 := by
      have hmem : fderiv ℝ Φ₀ p v ∈ (D p).map (fderiv ℝ Φ₀ p : _ →ₗ[ℝ] _) :=
        Submodule.mem_map_of_mem hv
      rw [hmap₀ p hp₀'] at hmem
      exact hmem
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨(fderiv ℝ Φ₀ p v).1, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · simp [Prod.fst_sum, hv1]
    · simp [Prod.snd_sum, Prod.fst_sum, hφ₂v]
    · ext j; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  have hdim_lhs : Module.finrank ℝ ↥((D p).map (fderiv ℝ Φ p).toLinearMap) = d := by
    have hinj_res : Function.Injective ((fderiv ℝ Φ p).toLinearMap.domRestrict (D p)) :=
      fun a b hab ↦ Subtype.ext (hΦ_inj hab)
    have hrg : LinearMap.range ((fderiv ℝ Φ p).toLinearMap.domRestrict (D p)) =
        (D p).map (fderiv ℝ Φ p).toLinearMap := by ext y; simp
    rw [← hrg, ← (LinearEquiv.ofInjective _ hinj_res).finrank_eq, hD.finrank_eq hpU]
  have hdim_rhs : Module.finrank ℝ ↥(Submodule.span ℝ (Set.range fun j : Fin d ↦
      ((0 : Fin n → ℝ), ((0 : Fin (m - d) → ℝ), Pi.single j (1 : ℝ))))) = d := by
    have hli : LinearIndependent ℝ (fun j : Fin d ↦
        ((0 : Fin n → ℝ), ((0 : Fin (m - d) → ℝ), Pi.single j (1 : ℝ)))) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have h := congrFun (congrArg (fun q ↦ q.2.2) hc) j
      simpa [Prod.snd_sum, Finset.sum_apply, Pi.single_apply] using h
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim_lhs, hdim_rhs])

end PaperLib.Dynamics.DiscreteTime
