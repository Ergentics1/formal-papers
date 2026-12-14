/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.DiscreteTimeFlatness.Frobenius

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.LinearAlgebra.Projection.ProdEquiv

/-!
# Constant-Rank Redundant-Input Elimination

Eliminates redundant inputs from a decomposed discrete-time subsystem `x₁⁺ = f₁(x₁, x₂, u₁)`
when `∂_{u₁} f₁` has full column rank `m₁` and `ker(∂_{(x₂, u₁)} f₁)` has constant rank `μ`,
producing a local `C^∞` diffeomorphism `Ψ(x₁, x₂, u₁) = (x₁, z(x₁, x₂, u₁), Q x₂)` whose
eliminated redundant inputs `ỹ = Q x₂` are linear functions of the state `x₂` alone.
-/

public section

namespace PaperLib.Dynamics.DiscreteTime

open _root_.Dynamics.DiscreteTime
open Filter Function Module Set Topology
open scoped ContDiff Manifold

/-- Step 1 for `exists_local_redundant_input_elim`: proves `μ ≤ m₂`, constructs the state-only
linear map `Q : ℝ^{m₂} →L[ℝ] ℝ^μ` injective on `K(p₀)`, and straightens `K = ker(d(x₁, f₁))`
via Frobenius (`exists_local_straighten_of_cle`). -/
private lemma exists_redundant_kernel_frobenius {n₁ m₂ m₁ μ : ℕ}
    {U : Set ((Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ))}
    (hU : IsOpen U)
    {f₁ : (Fin n₁ → ℝ) → (Fin m₂ → ℝ) → (Fin m₁ → ℝ) → (Fin n₁ → ℝ)}
    (hf₁ : ContDiffOn ℝ ∞ (fun p : (Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ) ↦
      f₁ p.1 p.2.1 p.2.2) U)
    {x₁₀ : Fin n₁ → ℝ} {x₂₀ : Fin m₂ → ℝ} {u₁₀ : Fin m₁ → ℝ}
    (hp₀ : (x₁₀, x₂₀, u₁₀) ∈ U)
    (hinj_u₁ : ∀ p ∈ U, Function.Injective (fderiv ℝ (fun u₁' ↦ f₁ p.1 p.2.1 u₁') p.2.2))
    (hrank : ∀ p ∈ U, Module.finrank ℝ
      ↥(LinearMap.ker (fderiv ℝ (fun q : (Fin m₂ → ℝ) × (Fin m₁ → ℝ) ↦
        f₁ p.1 q.1 q.2) p.2 : ((Fin m₂ → ℝ) × (Fin m₁ → ℝ)) →ₗ[ℝ] (Fin n₁ → ℝ))) = μ) :
    μ ≤ m₂ ∧
    ∃ (Q : (Fin m₂ → ℝ) →L[ℝ] (Fin μ → ℝ))
      (Φ₀ : OpenPartialHomeomorph ((Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ))
        ((Fin μ → ℝ) × ((Fin n₁ → ℝ) × (Fin (m₂ + m₁ - μ) → ℝ)))),
      (∀ v : (Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ),
        v.1 = 0 → fderiv ℝ (fun p : (Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ) ↦
          f₁ p.1 p.2.1 p.2.2) (x₁₀, x₂₀, u₁₀) v = 0 → Q v.2.1 = 0 → v = 0) ∧
      (x₁₀, x₂₀, u₁₀) ∈ Φ₀.source ∧ Φ₀.source ⊆ U ∧
      ContDiffOn ℝ ∞ Φ₀ Φ₀.source ∧ ContDiffOn ℝ ∞ Φ₀.symm Φ₀.target ∧
      (∀ p ∈ Φ₀.source,
        (LinearMap.ker (fderiv ℝ (fun q : (Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ) ↦
          (q.1, f₁ q.1 q.2.1 q.2.2)) p :
            ((Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ)) →ₗ[ℝ]
              ((Fin n₁ → ℝ) × (Fin n₁ → ℝ)))).map
          (fderiv ℝ Φ₀ p : _ →ₗ[ℝ] _) =
        LinearMap.ker (LinearMap.snd ℝ (Fin μ → ℝ)
          ((Fin n₁ → ℝ) × (Fin (m₂ + m₁ - μ) → ℝ)))) := by
  let E := (Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ)
  let p₀ : E := (x₁₀, x₂₀, u₁₀)
  let F_aug : E → (Fin n₁ → ℝ) × (Fin n₁ → ℝ) := fun p ↦ (p.1, f₁ p.1 p.2.1 p.2.2)
  have hF_cd : ContDiffOn ℝ ∞ F_aug U := contDiffOn_fst.prodMk hf₁
  let K : E → Submodule ℝ E := fun p ↦
    LinearMap.ker (fderiv ℝ F_aug p : E →ₗ[ℝ] (Fin n₁ → ℝ) × (Fin n₁ → ℝ))
  have hF_fd : ∀ p ∈ U, fderiv ℝ F_aug p =
      (ContinuousLinearMap.fst ℝ (Fin n₁ → ℝ) ((Fin m₂ → ℝ) × (Fin m₁ → ℝ))).prod
        (fderiv ℝ (fun q : E ↦ f₁ q.1 q.2.1 q.2.2) p) := fun p hp ↦ by
    have hd := (hf₁.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    exact ((ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.prodMk hd.hasFDerivAt).fderiv
  have hK_mem : ∀ p ∈ U, ∀ v : E, v ∈ K p ↔
      v.1 = 0 ∧ fderiv ℝ (fun q : (Fin m₂ → ℝ) × (Fin m₁ → ℝ) ↦ f₁ p.1 q.1 q.2) p.2 v.2 = 0 := by
    intro p hp v
    have hd := (hf₁.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    have hfd_2 : HasFDerivAt (fun q : (Fin m₂ → ℝ) × (Fin m₁ → ℝ) ↦ f₁ p.1 q.1 q.2)
        ((fderiv ℝ (fun q : E ↦ f₁ q.1 q.2.1 q.2.2) p).comp
          ((0 : ((Fin m₂ → ℝ) × (Fin m₁ → ℝ)) →L[ℝ] (Fin n₁ → ℝ)).prod
            (ContinuousLinearMap.id ℝ ((Fin m₂ → ℝ) × (Fin m₁ → ℝ))))) p.2 := by
      change HasFDerivAt ((fun q : E ↦ f₁ q.1 q.2.1 q.2.2) ∘ fun q ↦ (p.1, id q)) _ p.2
      exact hd.hasFDerivAt.comp p.2
        ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id p.2))
    rw [show (v ∈ K p) ↔ fderiv ℝ F_aug p v = 0 from Iff.rfl, hF_fd p hp]
    change (v.1, fderiv ℝ (fun q : E ↦ f₁ q.1 q.2.1 q.2.2) p v) = 0 ↔ _
    rw [Prod.mk_eq_zero]
    constructor
    · rintro ⟨hv1, hv2⟩
      refine ⟨hv1, ?_⟩
      rw [hfd_2.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply]
      have : (0, v.2) = v := Prod.ext hv1.symm rfl
      simpa [this] using hv2
    · rintro ⟨hv1, hv2⟩
      refine ⟨hv1, ?_⟩
      rw [hfd_2.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply] at hv2
      have : (0, v.2) = v := Prod.ext hv1.symm rfl
      simpa [this] using hv2
  have hK_dim : ∀ p ∈ U, Module.finrank ℝ (K p) = μ := fun p hp ↦ by
    let eK : K p ≃ₗ[ℝ]
        LinearMap.ker (fderiv ℝ (fun q : (Fin m₂ → ℝ) × (Fin m₁ → ℝ) ↦ f₁ p.1 q.1 q.2) p.2 :
          ((Fin m₂ → ℝ) × (Fin m₁ → ℝ)) →ₗ[ℝ] (Fin n₁ → ℝ)) :=
      { toFun := fun v ↦ ⟨v.1.2, ((hK_mem p hp v.1).mp v.2).2⟩
        invFun := fun w ↦ ⟨(0, w.1), (hK_mem p hp (0, w.1)).mpr ⟨rfl, w.2⟩⟩
        left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext (Prod.ext (((hK_mem p hp v).mp hv).1).symm rfl)
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [eK.finrank_eq, hrank p hp]
  -- `π_{x₂}` is injective on `K p₀` because `∂_{u₁} f₁` is injective.
  let π₂ : E →ₗ[ℝ] (Fin m₂ → ℝ) :=
    (LinearMap.fst ℝ (Fin m₂ → ℝ) (Fin m₁ → ℝ)).comp
      (LinearMap.snd ℝ (Fin n₁ → ℝ) ((Fin m₂ → ℝ) × (Fin m₁ → ℝ)))
  have hπ₂_inj : ∀ v ∈ K p₀, π₂ v = 0 → v = 0 := by
    intro v hv hπ
    obtain ⟨hv1, hv2⟩ := (hK_mem p₀ hp₀ v).mp hv
    have hv21 : v.2.1 = 0 := hπ
    have hd := (hf₁.contDiffAt (hU.mem_nhds hp₀)).differentiableAt (by simp)
    have hfd_u₁ : HasFDerivAt (fun u₁' ↦ f₁ x₁₀ x₂₀ u₁')
        ((fderiv ℝ (fun q : (Fin m₂ → ℝ) × (Fin m₁ → ℝ) ↦ f₁ x₁₀ q.1 q.2) (x₂₀, u₁₀)).comp
          ((0 : (Fin m₁ → ℝ) →L[ℝ] (Fin m₂ → ℝ)).prod
            (ContinuousLinearMap.id ℝ (Fin m₁ → ℝ)))) u₁₀ := by
      have hd2 : DifferentiableAt ℝ (fun q : (Fin m₂ → ℝ) × (Fin m₁ → ℝ) ↦ f₁ x₁₀ q.1 q.2)
          (x₂₀, u₁₀) :=
        hd.comp (x₂₀, u₁₀) ((differentiableAt_const x₁₀).prodMk differentiableAt_id)
      exact hd2.hasFDerivAt.comp u₁₀
        ((hasFDerivAt_const (𝕜 := ℝ) x₂₀ u₁₀).prodMk (hasFDerivAt_id u₁₀))
    have hv22 : v.2.2 = 0 := hinj_u₁ p₀ hp₀ (by
      rw [hfd_u₁.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, map_zero]
      have : (0, v.2.2) = v.2 := Prod.ext hv21.symm rfl
      simpa [this] using hv2)
    exact Prod.ext hv1 (Prod.ext hv21 hv22)
  let S₂ : Submodule ℝ (Fin m₂ → ℝ) := (K p₀).map π₂
  have hdimS₂ : Module.finrank ℝ S₂ = μ := by
    have hker : LinearMap.ker (π₂.domRestrict (K p₀)) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro ⟨v, hv⟩ h0
      exact Subtype.ext (hπ₂_inj v hv h0)
    have hrg : LinearMap.range (π₂.domRestrict (K p₀)) = S₂ := by ext u; simp [S₂]
    have h := LinearMap.finrank_range_add_finrank_ker (π₂.domRestrict (K p₀))
    rw [hrg, hker, finrank_bot, add_zero, hK_dim p₀ hp₀] at h
    exact h
  have hμ_le : μ ≤ m₂ := by
    have h := Submodule.finrank_le S₂
    rw [hdimS₂, Module.finrank_fin_fun] at h
    exact h
  refine ⟨hμ_le, ?_⟩
  -- Build the linear state-only projection `Q : ℝ^{m₂} →L[ℝ] ℝ^μ` injective on `S₂`.
  obtain ⟨T₂, hT₂⟩ := Submodule.exists_isCompl S₂
  let eS₂ : S₂ ≃ₗ[ℝ] (Fin μ → ℝ) :=
    LinearEquiv.ofFinrankEq S₂ (Fin μ → ℝ) (by rw [hdimS₂, Module.finrank_fin_fun])
  let Q_lin : (Fin m₂ → ℝ) →ₗ[ℝ] (Fin μ → ℝ) :=
    eS₂.toLinearMap.comp ((LinearMap.fst ℝ S₂ T₂).comp
      (Submodule.prodEquivOfIsCompl S₂ T₂ hT₂).symm.toLinearMap)
  let Q : (Fin m₂ → ℝ) →L[ℝ] (Fin μ → ℝ) := Q_lin.toContinuousLinearMap
  have hQ_inj_K : ∀ v ∈ K p₀, Q v.2.1 = 0 → v = 0 := by
    intro v hv hQ0
    have hvS : v.2.1 ∈ S₂ := ⟨v, hv, rfl⟩
    have h1 : (Submodule.prodEquivOfIsCompl S₂ T₂ hT₂).symm v.2.1 = (⟨v.2.1, hvS⟩, 0) :=
      (Submodule.prodEquivOfIsCompl S₂ T₂ hT₂).symm_apply_eq.mpr (by simp)
    have h2 : eS₂ ⟨v.2.1, hvS⟩ = 0 := by
      have hQl : Q_lin v.2.1 = 0 := hQ0
      have h3 : Q_lin v.2.1 = eS₂ ⟨v.2.1, hvS⟩ := by
        change eS₂ ((Submodule.prodEquivOfIsCompl S₂ T₂ hT₂).symm v.2.1).1 = _
        rw [h1]
      rw [← h3]; exact hQl
    have h3 : (⟨v.2.1, hvS⟩ : S₂) = 0 := eS₂.injective (by simpa using h2)
    exact hπ₂_inj v hv (congrArg Subtype.val h3)
  -- Construct a smooth local frame of `K` on an open neighborhood `U₀ ⊆ U` of `p₀`.
  obtain ⟨S, hS⟩ := Submodule.exists_isCompl (K p₀)
  let T : E → E →L[ℝ] (Fin n₁ → ℝ) × (Fin n₁ → ℝ) := fun p ↦ fderiv ℝ F_aug p
  have hT_cd : ContDiffOn ℝ ∞ T U := by
    have h := hF_cd.fderiv_of_isOpen hU (m := (∞ : WithTop ℕ∞)) (by simp)
    simpa [T] using h
  have hTS_inj : Function.Injective (((T p₀).comp S.subtypeL : S →L[ℝ] _) :
      S →ₗ[ℝ] (Fin n₁ → ℝ) × (Fin n₁ → ℝ)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨v, hvS⟩ hv0
    have hvK : v ∈ K p₀ := hv0
    have hv_bot : v ∈ K p₀ ⊓ S := ⟨hvK, hvS⟩
    rw [hS.inf_eq_bot] at hv_bot
    exact Subtype.ext hv_bot
  obtain ⟨R_lin, hR_inv⟩ := LinearMap.exists_leftInverse_of_injective
    (((T p₀).comp S.subtypeL : S →L[ℝ] _) : S →ₗ[ℝ] (Fin n₁ → ℝ) × (Fin n₁ → ℝ))
    (LinearMap.ker_eq_bot.mpr hTS_inj)
  let R : ((Fin n₁ → ℝ) × (Fin n₁ → ℝ)) →L[ℝ] S := R_lin.toContinuousLinearMap
  let A_op : E → S →L[ℝ] S := fun p ↦ R.comp ((T p).comp S.subtypeL)
  have hA_cd : ContDiffOn ℝ ∞ A_op U :=
    contDiffOn_const.clm_comp (hT_cd.clm_comp contDiffOn_const)
  have hA0 : A_op p₀ = (ContinuousLinearEquiv.refl ℝ S : S →L[ℝ] S) :=
    ContinuousLinearMap.ext fun v ↦ LinearMap.congr_fun hR_inv v
  have hA_inv_nhds : ∀ᶠ p in 𝓝 p₀, p ∈ U ∧ ∃ e : S ≃L[ℝ] S, (e : S →L[ℝ] S) = A_op p := by
    have h2 : A_op ⁻¹' { f' : S →L[ℝ] S | ∃ e : S ≃L[ℝ] S, (e : S →L[ℝ] S) = f' } ∈ 𝓝 p₀ :=
      (hA_cd.contDiffAt (hU.mem_nhds hp₀)).continuousAt.preimage_mem_nhds
        (by rw [hA0]; exact (ContinuousLinearEquiv.refl ℝ S).nhds)
    exact Filter.inter_mem (hU.mem_nhds hp₀) h2
  obtain ⟨U₀, hU₀_sub, hU₀_open, hp₀_U₀⟩ := mem_nhds_iff.mp hA_inv_nhds
  let eK₀ : (Fin μ → ℝ) ≃ₗ[ℝ] K p₀ :=
    LinearEquiv.ofFinrankEq (Fin μ → ℝ) (K p₀) (by rw [Module.finrank_fin_fun, hK_dim p₀ hp₀])
  let X : Fin μ → E → E :=
    fun i p ↦ (eK₀ (Pi.single i 1) : E) -
      S.subtypeL ((A_op p).inverse (R (T p (eK₀ (Pi.single i 1)))))
  have hAinv_cd : ContDiffOn ℝ ∞ (fun p ↦ (A_op p).inverse) U₀ := fun p hp ↦ by
    obtain ⟨hpU, e, he⟩ := hU₀_sub hp
    have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (A_op p) := by
      rw [← he]; exact contDiffAt_map_inverse e
    exact (h1.comp p (hA_cd.contDiffAt (hU.mem_nhds hpU))).contDiffWithinAt
  have hK_smooth : IsSmoothDistributionOn U₀ K μ := by
    rw [isSmoothDistributionOn_iff]
    refine ⟨hU₀_open, X, fun i ↦ contDiffOn_const.sub
        (S.subtypeL.contDiff.comp_contDiffOn
          (hAinv_cd.clm_apply (R.contDiff.comp_contDiffOn
            ((hT_cd.mono fun p hp ↦ (hU₀_sub hp).1).clm_apply contDiffOn_const)))),
      fun p hp ↦ ?_⟩
    obtain ⟨hpU, e, he⟩ := hU₀_sub hp
    have hRT_surj : Function.Surjective ((R.comp (T p) : E →L[ℝ] S) : E →ₗ[ℝ] S) := fun s ↦ by
      refine ⟨S.subtypeL (e.symm s), ?_⟩
      change A_op p (e.symm s) = s
      rw [← he]; exact e.apply_symm_apply s
    have hker_eq : LinearMap.ker ((R.comp (T p) : E →L[ℝ] S) : E →ₗ[ℝ] S) = K p := by
      have hle : K p ≤ LinearMap.ker ((R.comp (T p) : E →L[ℝ] S) : E →ₗ[ℝ] S) := fun v hv ↦ by
        change R (T p v) = 0
        rw [show T p v = 0 from hv, map_zero]
      have hfr := LinearMap.finrank_range_add_finrank_ker ((R.comp (T p) : E →L[ℝ] S) : E →ₗ[ℝ] S)
      rw [LinearMap.range_eq_top.mpr hRT_surj, finrank_top] at hfr
      have hS_fr := Submodule.finrank_add_eq_of_isCompl hS
      rw [hK_dim p₀ hp₀] at hS_fr
      have hfr_ker :
          Module.finrank ℝ (LinearMap.ker ((R.comp (T p) : E →L[ℝ] S) : E →ₗ[ℝ] S)) = μ := by omega
      exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hK_dim p hpU, hfr_ker])).symm
    have hX_mem : ∀ i, X i p ∈ K p := fun i ↦ by
      rw [← hker_eq, LinearMap.mem_ker]
      change R (T p (X i p)) = 0
      simp only [X, map_sub]
      have hA_apply : R (T p (S.subtypeL ((A_op p).inverse (R (T p (eK₀ (Pi.single i 1))))))) =
          R (T p (eK₀ (Pi.single i 1))) := by
        change A_op p ((A_op p).inverse _) = _
        rw [← he, ContinuousLinearMap.inverse_equiv]
        exact e.apply_symm_apply _
      rw [hA_apply, sub_self]
    have hX_li : LinearIndependent ℝ (fun i ↦ X i p) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsum : (∑ i : Fin μ, c i • (eK₀ (Pi.single i 1) : E)) =
          ∑ i : Fin μ, c i • S.subtypeL ((A_op p).inverse (R (T p (eK₀ (Pi.single i 1))))) :=
        sub_eq_zero.mp (by simpa [X, smul_sub, Finset.sum_sub_distrib] using hc)
      have hmemK : (∑ i : Fin μ, c i • (eK₀ (Pi.single i 1) : E)) ∈ K p₀ :=
        Submodule.sum_mem _ fun i _ ↦ (K p₀).smul_mem _ (eK₀ (Pi.single i 1)).2
      have hmemS : (∑ i : Fin μ, c i • (eK₀ (Pi.single i 1) : E)) ∈ S := by
        rw [hsum]
        exact Submodule.sum_mem _ fun i _ ↦ S.smul_mem _ (Subtype.prop _)
      have h0 : (∑ i : Fin μ, c i • (eK₀ (Pi.single i 1) : E)) = 0 := by
        have hbot : (∑ i : Fin μ, c i • (eK₀ (Pi.single i 1) : E)) ∈ K p₀ ⊓ S := ⟨hmemK, hmemS⟩
        rwa [hS.inf_eq_bot] at hbot
      have h0' : eK₀ (∑ i : Fin μ, c i • Pi.single i (1 : ℝ)) = 0 := by
        apply Subtype.ext
        simpa [map_sum, map_smul] using h0
      have hc0 : (∑ i : Fin μ, c i • Pi.single i (1 : ℝ)) = 0 := eK₀.injective (by simpa using h0')
      intro i
      have hi := congrFun hc0 i
      simpa [Finset.sum_apply, Pi.single_apply] using hi
    refine ⟨hX_li, (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm⟩
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hX_mem i
    · rw [finrank_span_eq_card hX_li, Fintype.card_fin, hK_dim p hpU]
  -- `K` is involutive on `U₀` because `K = ker (dF_aug)`.
  have hK_inv : TauCeti.IsInvolutiveDistributionOn 𝓘(ℝ, E) K U₀ := by
    have h := (contMDiffOn_iff_contDiffOn.mpr
      (hF_cd.mono fun p hp ↦ (hU₀_sub hp).1)).isInvolutiveDistributionOn_ker_mfderiv
      (by simp : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω))
    have heq : (fun p : E ↦
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (Fin n₁ → ℝ) × (Fin n₁ → ℝ)) F_aug p).ker) = K := by
      funext p; ext v; simp [K, mfderiv_eq_fderiv]; rfl
    rwa [heq] at h
  -- Straighten `K` via `exists_local_straighten_of_cle`.
  let F := (Fin n₁ → ℝ) × (Fin (m₂ + m₁ - μ) → ℝ)
  have hdimS : Module.finrank ℝ S = n₁ + (m₂ + m₁ - μ) := by
    have h := Submodule.finrank_add_eq_of_isCompl hS
    rw [hK_dim p₀ hp₀] at h
    have hE : Module.finrank ℝ E = n₁ + (m₂ + m₁) := by
      simp [E, Module.finrank_prod]
    rw [hE] at h
    omega
  let eK_fin : K p₀ ≃ₗ[ℝ] (Fin μ → ℝ) := eK₀.symm
  let eS_fin : S ≃ₗ[ℝ] F :=
    LinearEquiv.ofFinrankEq S F (by rw [hdimS]; simp [F, Module.finrank_prod])
  let L_lin : E ≃ₗ[ℝ] (Fin μ → ℝ) × F :=
    (Submodule.prodEquivOfIsCompl (K p₀) S hS).symm.trans (eK_fin.prodCongr eS_fin)
  let L : E ≃L[ℝ] (Fin μ → ℝ) × F := L_lin.toContinuousLinearEquiv
  have hdisj : Disjoint ((K p₀).map L.toLinearMap)
      (LinearMap.ker (LinearMap.fst ℝ (Fin μ → ℝ) F)) := by
    rw [Submodule.disjoint_def]
    rintro ⟨a, b⟩ hmem ha0
    change a = 0 at ha0
    obtain ⟨v, hv, hv_eq⟩ := hmem
    have hL : (L.toLinearMap : E → _) v = (eK_fin ⟨v, hv⟩, 0) := by
      have h1 : (Submodule.prodEquivOfIsCompl (K p₀) S hS).symm v = (⟨v, hv⟩, 0) :=
        (Submodule.prodEquivOfIsCompl (K p₀) S hS).symm_apply_eq.mpr (by simp)
      change (eK_fin.prodCongr eS_fin) ((Submodule.prodEquivOfIsCompl (K p₀) S hS).symm v) = _
      rw [h1]; simp
    rw [hL] at hv_eq
    exact Prod.ext ha0 (congrArg Prod.snd hv_eq).symm
  obtain ⟨Φ₀, hsrc₀, hsub₀, hcd₀, hcds₀, hmap₀⟩ :=
    exists_local_straighten_of_cle hK_smooth hK_inv hp₀_U₀ (Module.finrank_fin_fun ℝ) L hdisj
  refine ⟨Q, Φ₀, fun v hv1 hfv hQv ↦ hQ_inj_K v ?_ hQv, hsrc₀,
    fun p hp ↦ (hU₀_sub (hsub₀ hp)).1, hcd₀, hcds₀, hmap₀⟩
  change fderiv ℝ F_aug p₀ v = 0
  rw [hF_fd p₀ hp₀]
  exact Prod.ext hv1 hfv

/-- Step 2 for `exists_local_redundant_input_elim`: constructs `Ψ(x₁, x₂, u₁) = (x₁, z, Q x₂)`
whose `(x₁, z)`-derivative kernel equals `ker(d(x₁, f₁))`. -/
private lemma exists_redundant_kernel_diffeo {n₁ m₂ m₁ μ : ℕ}
    {U : Set ((Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ))}
    (hU : IsOpen U)
    {f₁ : (Fin n₁ → ℝ) → (Fin m₂ → ℝ) → (Fin m₁ → ℝ) → (Fin n₁ → ℝ)}
    (hf₁ : ContDiffOn ℝ ∞ (fun p : (Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ) ↦
      f₁ p.1 p.2.1 p.2.2) U)
    {x₁₀ : Fin n₁ → ℝ} {x₂₀ : Fin m₂ → ℝ} {u₁₀ : Fin m₁ → ℝ}
    (hp₀ : (x₁₀, x₂₀, u₁₀) ∈ U)
    (hinj_u₁ : ∀ p ∈ U, Function.Injective (fderiv ℝ (fun u₁' ↦ f₁ p.1 p.2.1 u₁') p.2.2))
    (hrank : ∀ p ∈ U, Module.finrank ℝ
      ↥(LinearMap.ker (fderiv ℝ (fun q : (Fin m₂ → ℝ) × (Fin m₁ → ℝ) ↦
        f₁ p.1 q.1 q.2) p.2 : ((Fin m₂ → ℝ) × (Fin m₁ → ℝ)) →ₗ[ℝ] (Fin n₁ → ℝ))) = μ) :
    μ ≤ m₂ ∧
    ∃ (Q : (Fin m₂ → ℝ) →L[ℝ] (Fin μ → ℝ))
      (Ψ : OpenPartialHomeomorph ((Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ))
        ((Fin n₁ → ℝ) × (Fin (m₂ + m₁ - μ) → ℝ) × (Fin μ → ℝ))),
      (x₁₀, x₂₀, u₁₀) ∈ Ψ.source ∧ Ψ.source ⊆ U ∧
      ContDiffOn ℝ ∞ Ψ Ψ.source ∧ ContDiffOn ℝ ∞ Ψ.symm Ψ.target ∧
      (∀ p ∈ Ψ.source, (Ψ p).1 = p.1 ∧ (Ψ p).2.2 = Q p.2.1) ∧
      (∀ p ∈ Ψ.source, ∀ v : (Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ),
        ((fderiv ℝ Ψ p v).1 = 0 ∧ (fderiv ℝ Ψ p v).2.1 = 0) ↔
          (v.1 = 0 ∧ fderiv ℝ (fun q : (Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ) ↦
            f₁ q.1 q.2.1 q.2.2) p v = 0)) := by
  obtain ⟨hμ_le, Q, Φ₀, hQ_inj, hsrc₀, hsub₀U, hcd₀, hcds₀, hmap₀⟩ :=
    exists_redundant_kernel_frobenius hU hf₁ hp₀ hinj_u₁ hrank
  refine ⟨hμ_le, ?_⟩
  let E := (Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ)
  let p₀ : E := (x₁₀, x₂₀, u₁₀)
  let F := (Fin n₁ → ℝ) × (Fin (m₂ + m₁ - μ) → ℝ)
  let F_aug : E → (Fin n₁ → ℝ) × (Fin n₁ → ℝ) := fun p ↦ (p.1, f₁ p.1 p.2.1 p.2.2)
  let K : E → Submodule ℝ E := fun p ↦
    LinearMap.ker (fderiv ℝ F_aug p : E →ₗ[ℝ] (Fin n₁ → ℝ) × (Fin n₁ → ℝ))
  have hF_fd : ∀ p ∈ U, fderiv ℝ F_aug p =
      (ContinuousLinearMap.fst ℝ (Fin n₁ → ℝ) ((Fin m₂ → ℝ) × (Fin m₁ → ℝ))).prod
        (fderiv ℝ (fun q : E ↦ f₁ q.1 q.2.1 q.2.2) p) := fun p hp ↦ by
    have hd := (hf₁.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    exact ((ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.prodMk hd.hasFDerivAt).fderiv
  have hK_mem : ∀ p ∈ U, ∀ v : E, v ∈ K p ↔
      v.1 = 0 ∧ fderiv ℝ (fun q : (Fin m₂ → ℝ) × (Fin m₁ → ℝ) ↦ f₁ p.1 q.1 q.2) p.2 v.2 = 0 := by
    intro p hp v
    have hd := (hf₁.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    have h2 : HasFDerivAt (fun q : (Fin m₂ → ℝ) × (Fin m₁ → ℝ) ↦ f₁ p.1 q.1 q.2)
        ((fderiv ℝ (fun q : E ↦ f₁ q.1 q.2.1 q.2.2) p).comp
          ((0 : ((Fin m₂ → ℝ) × (Fin m₁ → ℝ)) →L[ℝ] (Fin n₁ → ℝ)).prod
            (ContinuousLinearMap.id ℝ _))) p.2 := by
      change HasFDerivAt ((fun q : E ↦ f₁ q.1 q.2.1 q.2.2) ∘ fun q ↦ (p.1, id q)) _ p.2
      exact hd.hasFDerivAt.comp p.2
        ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id p.2))
    change fderiv ℝ F_aug p v = 0 ↔ _
    rw [hF_fd p hp]
    change (v.1, fderiv ℝ (fun q : E ↦ f₁ q.1 q.2.1 q.2.2) p v) = 0 ↔ _
    rw [Prod.mk_eq_zero]
    constructor
    · rintro ⟨hv1, hfv⟩
      refine ⟨hv1, ?_⟩
      rw [h2.fderiv]
      change fderiv ℝ (fun q : E ↦ f₁ q.1 q.2.1 q.2.2) p (0, v.2) = 0
      have hv_eq : ((0 : Fin n₁ → ℝ), v.2) = v := Prod.ext hv1.symm rfl
      rw [hv_eq, hfv]
    · rintro ⟨hv1, hfv⟩
      refine ⟨hv1, ?_⟩
      rw [h2.fderiv] at hfv
      change fderiv ℝ (fun q : E ↦ f₁ q.1 q.2.1 q.2.2) p (0, v.2) = 0 at hfv
      have hv_eq : ((0 : Fin n₁ → ℝ), v.2) = v := Prod.ext hv1.symm rfl
      rwa [← hv_eq]
  have hK_dim : ∀ p ∈ U, Module.finrank ℝ ↥(K p) = μ := fun p hp ↦ by
    let e_in : ((Fin m₂ → ℝ) × (Fin m₁ → ℝ)) →ₗ[ℝ] E :=
      LinearMap.inr ℝ (Fin n₁ → ℝ) ((Fin m₂ → ℝ) × (Fin m₁ → ℝ))
    let K₂ := LinearMap.ker (fderiv ℝ (fun q : (Fin m₂ → ℝ) × (Fin m₁ → ℝ) ↦
      f₁ p.1 q.1 q.2) p.2 : ((Fin m₂ → ℝ) × (Fin m₁ → ℝ)) →ₗ[ℝ] (Fin n₁ → ℝ))
    have hK_eq : K p = K₂.map e_in := by
      ext v
      rw [hK_mem p hp, Submodule.mem_map]
      constructor
      · rintro ⟨hv1, hv2⟩
        exact ⟨v.2, hv2, Prod.ext hv1.symm rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨rfl, hq⟩
    have hinj : Function.Injective (e_in.domRestrict K₂) := fun a b hab ↦
      Subtype.ext (congrArg Prod.snd hab)
    have hrg : LinearMap.range (e_in.domRestrict K₂) = K p := by
      rw [hK_eq]; ext y; simp
    rw [← hrg, ← (LinearEquiv.ofInjective _ hinj).finrank_eq]
    exact hrank p hp
  have hQ_inj_K : ∀ v ∈ K p₀, Q v.2.1 = 0 → v = 0 := fun v hv hQv ↦ by
    have hF0 : fderiv ℝ F_aug p₀ v = 0 := hv
    rw [hF_fd p₀ hp₀] at hF0
    exact hQ_inj v (congrArg Prod.fst hF0) (congrArg Prod.snd hF0) hQv
  -- Build `P : F →L[ℝ] ℝ^{m₂ + m₁ - μ}` so `g(x₁, x₂, u₁) = (x₁, P (φ₂(x₁, x₂, u₁)), Q x₂)`.
  let φ₂ : E → F := fun p ↦ (Φ₀ p).2
  have hdΦ₀ : DifferentiableAt ℝ Φ₀ p₀ :=
    (hcd₀.contDiffAt (Φ₀.open_source.mem_nhds hsrc₀)).differentiableAt (by simp)
  have hdΦ₀s : DifferentiableAt ℝ Φ₀.symm (Φ₀ p₀) :=
    (hcds₀.contDiffAt (Φ₀.open_target.mem_nhds (Φ₀.map_source hsrc₀))).differentiableAt (by simp)
  have hΦ₀_inv : (fderiv ℝ Φ₀ p₀).comp (fderiv ℝ Φ₀.symm (Φ₀ p₀)) =
      ContinuousLinearMap.id ℝ ((Fin μ → ℝ) × F) := by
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
  have hdφ₂ : HasFDerivAt φ₂ ((ContinuousLinearMap.snd ℝ (Fin μ → ℝ) F).comp (fderiv ℝ Φ₀ p₀)) p₀ :=
    (ContinuousLinearMap.snd ℝ (Fin μ → ℝ) F).hasFDerivAt.comp p₀ hdΦ₀.hasFDerivAt
  have hker_φ₂ : LinearMap.ker (fderiv ℝ φ₂ p₀ : E →ₗ[ℝ] F) = K p₀ := by
    ext v
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hdφ₂.fderiv,
      ContinuousLinearMap.comp_apply]
    change (fderiv ℝ Φ₀ p₀ v).2 = 0 ↔ v ∈ K p₀
    constructor
    · intro hv
      have hmem : fderiv ℝ Φ₀ p₀ v ∈ LinearMap.ker (LinearMap.snd ℝ (Fin μ → ℝ) F) := hv
      rw [← hmap₀ p₀ hsrc₀] at hmem
      obtain ⟨w, hw, hw_eq⟩ := hmem
      rwa [← hΦ₀_inj hw_eq]
    · intro hv
      have hmem : fderiv ℝ Φ₀ p₀ v ∈ (K p₀).map (fderiv ℝ Φ₀ p₀ : _ →ₗ[ℝ] _) :=
        Submodule.mem_map_of_mem hv
      rw [hmap₀ p₀ hsrc₀] at hmem
      exact hmem
  let R₂ : F →ₗ[ℝ] E :=
    (fderiv ℝ Φ₀.symm (Φ₀ p₀) : _ →ₗ[ℝ] _).comp (LinearMap.inr ℝ (Fin μ → ℝ) F)
  have hφ₂_R₂ : ∀ y : F, fderiv ℝ φ₂ p₀ (R₂ y) = y := fun y ↦ by
    rw [hdφ₂.fderiv, ContinuousLinearMap.comp_apply]
    simpa [R₂] using congrArg Prod.snd (DFunLike.congr_fun hΦ₀_inv (0, y))
  let A₁ : F →ₗ[ℝ] (Fin n₁ → ℝ) :=
    (LinearMap.fst ℝ (Fin n₁ → ℝ) ((Fin m₂ → ℝ) × (Fin m₁ → ℝ))).comp R₂
  have hA₁_comp : ∀ v, A₁ (fderiv ℝ φ₂ p₀ v) = v.1 := fun v ↦ by
    have hdiff : R₂ (fderiv ℝ φ₂ p₀ v) - v ∈ LinearMap.ker (fderiv ℝ φ₂ p₀ : E →ₗ[ℝ] F) := by
      rw [LinearMap.mem_ker, map_sub, ContinuousLinearMap.coe_coe, hφ₂_R₂, sub_self]
    rw [hker_φ₂] at hdiff
    exact sub_eq_zero.mp ((hK_mem p₀ hp₀ _).mp hdiff).1
  have hA₁_surj : Function.Surjective A₁ := fun x ↦ ⟨fderiv ℝ φ₂ p₀ (x, 0, 0), hA₁_comp (x, 0, 0)⟩
  have hdim_kerA₁ : Module.finrank ℝ (LinearMap.ker A₁) = m₂ + m₁ - μ := by
    have h := LinearMap.finrank_range_add_finrank_ker A₁
    rw [LinearMap.range_eq_top.mpr hA₁_surj, finrank_top, Module.finrank_fin_fun] at h
    have hF : Module.finrank ℝ F = n₁ + (m₂ + m₁ - μ) := by
      simp [F, Module.finrank_prod]
    rw [hF] at h
    omega
  obtain ⟨C₁, hC₁⟩ := Submodule.exists_isCompl (LinearMap.ker A₁)
  let eKA₁ : LinearMap.ker A₁ ≃ₗ[ℝ] (Fin (m₂ + m₁ - μ) → ℝ) :=
    LinearEquiv.ofFinrankEq (LinearMap.ker A₁) (Fin (m₂ + m₁ - μ) → ℝ)
      (by rw [hdim_kerA₁, Module.finrank_fin_fun])
  let P_lin : F →ₗ[ℝ] (Fin (m₂ + m₁ - μ) → ℝ) :=
    eKA₁.toLinearMap.comp ((LinearMap.fst ℝ (LinearMap.ker A₁) C₁).comp
      (Submodule.prodEquivOfIsCompl (LinearMap.ker A₁) C₁ hC₁).symm.toLinearMap)
  let P : F →L[ℝ] (Fin (m₂ + m₁ - μ) → ℝ) := P_lin.toContinuousLinearMap
  have hAP_inj : ∀ y : F, A₁ y = 0 → P y = 0 → y = 0 := by
    intro y hAy hPy
    have hyK : y ∈ LinearMap.ker A₁ := hAy
    have h1 : (Submodule.prodEquivOfIsCompl (LinearMap.ker A₁) C₁ hC₁).symm y = (⟨y, hyK⟩, 0) :=
      (Submodule.prodEquivOfIsCompl (LinearMap.ker A₁) C₁ hC₁).symm_apply_eq.mpr (by simp)
    have h2 : eKA₁ ⟨y, hyK⟩ = 0 := by
      have hPl : P_lin y = 0 := hPy
      have h3 : P_lin y = eKA₁ ⟨y, hyK⟩ := by
        change eKA₁ ((Submodule.prodEquivOfIsCompl (LinearMap.ker A₁) C₁ hC₁).symm y).1 = _
        rw [h1]
      rw [← h3]; exact hPl
    have h3 : (⟨y, hyK⟩ : LinearMap.ker A₁) = 0 := eKA₁.injective (by simpa using h2)
    exact congrArg Subtype.val h3
  let g : E → (Fin n₁ → ℝ) × (Fin (m₂ + m₁ - μ) → ℝ) × (Fin μ → ℝ) :=
    fun p ↦ (p.1, P (φ₂ p), Q p.2.1)
  have hg_cd : ContDiffOn ℝ ∞ g Φ₀.source :=
    contDiffOn_fst.prodMk
      ((P.contDiff.comp_contDiffOn (contDiff_snd.comp_contDiffOn hcd₀)).prodMk
        (Q.contDiff.comp_contDiffOn (contDiff_fst.comp contDiff_snd).contDiffOn))
  have hg_fderiv : ∀ p ∈ Φ₀.source, HasFDerivAt g
      ((ContinuousLinearMap.fst ℝ (Fin n₁ → ℝ) ((Fin m₂ → ℝ) × (Fin m₁ → ℝ))).prod
        ((P.comp ((ContinuousLinearMap.snd ℝ (Fin μ → ℝ) F).comp (fderiv ℝ Φ₀ p))).prod
          (Q.comp ((ContinuousLinearMap.fst ℝ (Fin m₂ → ℝ) (Fin m₁ → ℝ)).comp
            (ContinuousLinearMap.snd ℝ (Fin n₁ → ℝ) ((Fin m₂ → ℝ) × (Fin m₁ → ℝ))))))) p := by
    intro p hp
    have hd := (hcd₀.contDiffAt (Φ₀.open_source.mem_nhds hp)).differentiableAt (by simp)
    exact (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.prodMk
      ((P.hasFDerivAt.comp p
          ((ContinuousLinearMap.snd ℝ (Fin μ → ℝ) F).hasFDerivAt.comp p hd.hasFDerivAt)).prodMk
        (Q.hasFDerivAt.comp p
          ((ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp p
            (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt)))
  have hdg0_inj : Function.Injective (fderiv ℝ g p₀).toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, (hg_fderiv p₀ hsrc₀).fderiv] at hv
    have hv1 : v.1 = 0 := congrArg Prod.fst hv
    have hP0 : P (fderiv ℝ φ₂ p₀ v) = 0 := by
      have h := congrArg (fun q ↦ q.2.1) hv
      simpa [hdφ₂.fderiv] using h
    have hQ0 : Q v.2.1 = 0 := congrArg (fun q ↦ q.2.2) hv
    have hφ₂0 : fderiv ℝ φ₂ p₀ v = 0 := hAP_inj _ (by rw [hA₁_comp, hv1]) hP0
    have hvK : v ∈ K p₀ := by rw [← hker_φ₂]; exact hφ₂0
    exact hQ_inj_K v hvK hQ0
  have hdg0_surj : Function.Surjective (fderiv ℝ g p₀).toLinearMap := by
    have hfr : Module.finrank ℝ E =
        Module.finrank ℝ ((Fin n₁ → ℝ) × (Fin (m₂ + m₁ - μ) → ℝ) × (Fin μ → ℝ)) := by
      simp only [E, Module.finrank_prod, Module.finrank_fin_fun]; omega
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hdg0_inj
  let eg : E ≃L[ℝ] ((Fin n₁ → ℝ) × (Fin (m₂ + m₁ - μ) → ℝ) × (Fin μ → ℝ)) :=
    (LinearEquiv.ofBijective (fderiv ℝ g p₀).toLinearMap
      ⟨hdg0_inj, hdg0_surj⟩).toContinuousLinearEquiv
  obtain ⟨Ψ, hΨ_eq, hsrc, hsub_src, hcds⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hg_cd Φ₀.open_source hsrc₀ (by simp)
      (e := eg) (ContinuousLinearMap.ext fun _ ↦ rfl)
  have hcd : ContDiffOn ℝ ∞ Ψ Ψ.source := hΨ_eq ▸ hg_cd.mono hsub_src
  have hsubU : Ψ.source ⊆ U := fun p hp ↦ hsub₀U (hsub_src hp)
  have hker_iff : ∀ p ∈ Ψ.source, ∀ v : E,
      ((fderiv ℝ Ψ p v).1 = 0 ∧ (fderiv ℝ Ψ p v).2.1 = 0) ↔
        (v.1 = 0 ∧ fderiv ℝ (fun q : E ↦ f₁ q.1 q.2.1 q.2.2) p v = 0) := by
    intro p hp v
    have hp₀' : p ∈ Φ₀.source := hsub_src hp
    have hpU : p ∈ U := hsubU hp
    have hΨd := (hcd.contDiffAt (Ψ.open_source.mem_nhds hp)).differentiableAt (by simp)
    have hΨs := (hcds.contDiffAt (Ψ.open_target.mem_nhds (Ψ.map_source hp))).differentiableAt
      (by simp)
    have hΨ_inj : Function.Injective (fderiv ℝ Ψ p) := by
      have hL := Ψ.fderiv_symm_comp_fderiv (Ψ.map_source hp)
        (by rwa [Ψ.left_inv hp]) hΨs
      intro a b hab
      have h1 := DFunLike.congr_fun hL a
      have h2 := DFunLike.congr_fun hL b
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        Ψ.left_inv hp] at h1 h2
      rw [← h1, hab, h2]
    let L_proj : ((Fin n₁ → ℝ) × (Fin (m₂ + m₁ - μ) → ℝ) × (Fin μ → ℝ)) →ₗ[ℝ]
        ((Fin n₁ → ℝ) × (Fin (m₂ + m₁ - μ) → ℝ)) :=
      { toFun := fun q ↦ (q.1, q.2.1)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hK_map : (K p).map (fderiv ℝ Ψ p).toLinearMap = LinearMap.ker L_proj := by
      have hle : (K p).map (fderiv ℝ Ψ p).toLinearMap ≤ LinearMap.ker L_proj := by
        rintro _ ⟨w, hw, rfl⟩
        rw [LinearMap.mem_ker]
        change ((fderiv ℝ Ψ p w).1, (fderiv ℝ Ψ p w).2.1) = (0, 0)
        rw [hΨ_eq, (hg_fderiv p hp₀').fderiv]
        have hw1 : w.1 = 0 := ((hK_mem p hpU w).mp hw).1
        have hφ₂w : (fderiv ℝ Φ₀ p w).2 = 0 := by
          have hm : fderiv ℝ Φ₀ p w ∈ (K p).map (fderiv ℝ Φ₀ p : _ →ₗ[ℝ] _) :=
            Submodule.mem_map_of_mem hw
          rw [hmap₀ p hp₀'] at hm; exact hm
        exact Prod.ext hw1 (by simp [hφ₂w])
      have hdim_l : Module.finrank ℝ ↥((K p).map (fderiv ℝ Ψ p).toLinearMap) = μ := by
        have hinj_res : Function.Injective ((fderiv ℝ Ψ p).toLinearMap.domRestrict (K p)) :=
          fun a b hab ↦ Subtype.ext (hΨ_inj hab)
        have hrg : LinearMap.range ((fderiv ℝ Ψ p).toLinearMap.domRestrict (K p)) =
            (K p).map (fderiv ℝ Ψ p).toLinearMap := by ext y; simp
        rw [← hrg, ← (LinearEquiv.ofInjective _ hinj_res).finrank_eq, hK_dim p hpU]
      have hdim_r : Module.finrank ℝ (LinearMap.ker L_proj) = μ := by
        have hsurj : Function.Surjective L_proj := fun q ↦ ⟨(q.1, q.2, 0), rfl⟩
        have hrg : LinearMap.range L_proj = ⊤ := LinearMap.range_eq_top.mpr hsurj
        have h := LinearMap.finrank_range_add_finrank_ker L_proj
        rw [hrg, finrank_top] at h
        simp only [Module.finrank_prod, Module.finrank_fin_fun] at h
        omega
      exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim_l, hdim_r])
    constructor
    · rintro ⟨h1, h2⟩
      have hmem : fderiv ℝ Ψ p v ∈ (K p).map (fderiv ℝ Ψ p).toLinearMap := by
        rw [hK_map, LinearMap.mem_ker]
        exact Prod.ext h1 h2
      obtain ⟨w, hw, hw_eq⟩ := hmem
      have hvK : v ∈ K p := (hΨ_inj hw_eq) ▸ hw
      have hF0 : fderiv ℝ F_aug p v = 0 := hvK
      rw [hF_fd p hpU] at hF0
      exact ⟨congrArg Prod.fst hF0, congrArg Prod.snd hF0⟩
    · rintro ⟨hv1, hfv⟩
      have hvK : v ∈ K p := by
        change fderiv ℝ F_aug p v = 0
        rw [hF_fd p hpU]
        exact Prod.ext hv1 hfv
      have hφ₂v : (fderiv ℝ Φ₀ p v).2 = 0 := by
        have hm : fderiv ℝ Φ₀ p v ∈ (K p).map (fderiv ℝ Φ₀ p : _ →ₗ[ℝ] _) :=
          Submodule.mem_map_of_mem hvK
        rw [hmap₀ p hp₀'] at hm; exact hm
      rw [hΨ_eq, (hg_fderiv p hp₀').fderiv]
      exact ⟨hv1, by simp [hφ₂v]⟩
  exact ⟨Q, Ψ, hsrc, hsubU, hcd, hcds, fun p _ ↦ by rw [hΨ_eq]; exact ⟨rfl, rfl⟩, hker_iff⟩

/-- Constant-rank redundant-input elimination for a decomposed subsystem
`x₁⁺ = f₁(x₁, x₂, u₁)`: if `∂_{u₁} f₁` has full column rank `m₁` and
`ker(∂_{(x₂, u₁)} f₁)` has constant rank `μ` on an open neighborhood `U` of `(x₁₀, x₂₀, u₁₀)`,
then `μ ≤ m₂` and there exists a local `C^∞` diffeomorphism
`Ψ(x₁, x₂, u₁) = (x₁, z(x₁, x₂, u₁), Q x₂)` preserving `x₁` with linear state-only eliminated
inputs `ỹ = Q x₂`, together with a `C^∞` reduced map `f_hat(x₁, z)` of full input rank
`m₂ + m₁ - μ` satisfying `f₁ ∘ Ψ⁻¹ (x₁, z, y) = f_hat(x₁, z)` on a product box around `Ψ(p₀)`. -/
theorem exists_local_redundant_input_elim {n₁ m₂ m₁ μ : ℕ}
    {U : Set ((Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ))}
    (hU : IsOpen U)
    {f₁ : (Fin n₁ → ℝ) → (Fin m₂ → ℝ) → (Fin m₁ → ℝ) → (Fin n₁ → ℝ)}
    (hf₁ : ContDiffOn ℝ ∞ (fun p : (Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ) ↦
      f₁ p.1 p.2.1 p.2.2) U)
    {x₁₀ : Fin n₁ → ℝ} {x₂₀ : Fin m₂ → ℝ} {u₁₀ : Fin m₁ → ℝ}
    (hp₀ : (x₁₀, x₂₀, u₁₀) ∈ U)
    (hinj_u₁ : ∀ p ∈ U, Function.Injective (fderiv ℝ (fun u₁' ↦ f₁ p.1 p.2.1 u₁') p.2.2))
    (hrank : ∀ p ∈ U, Module.finrank ℝ
      ↥(LinearMap.ker (fderiv ℝ (fun q : (Fin m₂ → ℝ) × (Fin m₁ → ℝ) ↦
        f₁ p.1 q.1 q.2) p.2 : ((Fin m₂ → ℝ) × (Fin m₁ → ℝ)) →ₗ[ℝ] (Fin n₁ → ℝ))) = μ) :
    μ ≤ m₂ ∧
    ∃ (Q : (Fin m₂ → ℝ) →L[ℝ] (Fin μ → ℝ))
      (Ψ : OpenPartialHomeomorph ((Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ))
        ((Fin n₁ → ℝ) × (Fin (m₂ + m₁ - μ) → ℝ) × (Fin μ → ℝ)))
      (W₁ : Set (Fin n₁ → ℝ)) (Wz : Set (Fin (m₂ + m₁ - μ) → ℝ)) (Wy : Set (Fin μ → ℝ))
      (f_hat : (Fin n₁ → ℝ) → (Fin (m₂ + m₁ - μ) → ℝ) → (Fin n₁ → ℝ)),
      (x₁₀, x₂₀, u₁₀) ∈ Ψ.source ∧ Ψ.source ⊆ U ∧
      ContDiffOn ℝ ∞ Ψ Ψ.source ∧ ContDiffOn ℝ ∞ Ψ.symm Ψ.target ∧
      (∀ p ∈ Ψ.source, (Ψ p).1 = p.1 ∧ (Ψ p).2.2 = Q p.2.1) ∧
      IsOpen W₁ ∧ IsOpen Wz ∧ IsOpen Wy ∧
      (Ψ (x₁₀, x₂₀, u₁₀)).1 ∈ W₁ ∧ (Ψ (x₁₀, x₂₀, u₁₀)).2.1 ∈ Wz ∧
      (Ψ (x₁₀, x₂₀, u₁₀)).2.2 ∈ Wy ∧
      W₁ ×ˢ (Wz ×ˢ Wy) ⊆ Ψ.target ∧
      ContDiffOn ℝ ∞ f_hat.uncurry (W₁ ×ˢ Wz) ∧
      (∀ x₁ ∈ W₁, ∀ z ∈ Wz, ∀ y ∈ Wy,
        let q := Ψ.symm (x₁, z, y)
        f₁ q.1 q.2.1 q.2.2 = f_hat x₁ z) ∧
      (∀ x₁ ∈ W₁, ∀ z ∈ Wz,
        Function.Injective (fderiv ℝ (fun z' ↦ f_hat x₁ z') z)) := by
  obtain ⟨hμ_le, Q, Ψ, hsrc, hsubU, hcd, hcds, hΨ_form, hker_iff⟩ :=
    exists_redundant_kernel_diffeo hU hf₁ hp₀ hinj_u₁ hrank
  refine ⟨hμ_le, ?_⟩
  let q₀ := Ψ (x₁₀, x₂₀, u₁₀)
  have hq₀_tgt : q₀ ∈ Ψ.target := Ψ.map_source hsrc
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp Ψ.open_target q₀ hq₀_tgt
  let W₁ : Set (Fin n₁ → ℝ) := Metric.ball q₀.1 r
  let Wz : Set (Fin (m₂ + m₁ - μ) → ℝ) := Metric.ball q₀.2.1 r
  let Wy : Set (Fin μ → ℝ) := Metric.ball q₀.2.2 r
  have hbox : W₁ ×ˢ (Wz ×ˢ Wy) ⊆ Ψ.target := by
    rintro ⟨a, b, c⟩ ⟨ha, hb, hc⟩
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
    exact max_lt (Metric.mem_ball.mp ha) (max_lt (Metric.mem_ball.mp hb) (Metric.mem_ball.mp hc))
  let f_hat : (Fin n₁ → ℝ) → (Fin (m₂ + m₁ - μ) → ℝ) → (Fin n₁ → ℝ) :=
    fun x₁ z ↦ let p := Ψ.symm (x₁, z, q₀.2.2); f₁ p.1 p.2.1 p.2.2
  have hf_hat_cd : ContDiffOn ℝ ∞ f_hat.uncurry (W₁ ×ˢ Wz) := by
    let emb : (Fin n₁ → ℝ) × (Fin (m₂ + m₁ - μ) → ℝ) →
        (Fin n₁ → ℝ) × (Fin (m₂ + m₁ - μ) → ℝ) × (Fin μ → ℝ) :=
      fun q ↦ (q.1, q.2, q₀.2.2)
    have hemb : ContDiffOn ℝ ∞ emb (W₁ ×ˢ Wz) :=
      contDiffOn_fst.prodMk (contDiffOn_snd.prodMk contDiffOn_const)
    have hemb_maps : Set.MapsTo emb (W₁ ×ˢ Wz) Ψ.target :=
      fun q hq ↦ hbox ⟨hq.1, hq.2, Metric.mem_ball_self hr⟩
    have hcomp : ContDiffOn ℝ ∞ (Ψ.symm ∘ emb) (W₁ ×ˢ Wz) := hcds.comp hemb hemb_maps
    have hmapsU : Set.MapsTo (Ψ.symm ∘ emb) (W₁ ×ˢ Wz) U :=
      fun q hq ↦ hsubU (Ψ.map_target (hemb_maps hq))
    exact hf₁.comp hcomp hmapsU
  have hconst_y : ∀ x₁ ∈ W₁, ∀ z ∈ Wz, ∀ y ∈ Wy,
      let q := Ψ.symm (x₁, z, y)
      f₁ q.1 q.2.1 q.2.2 = f_hat x₁ z := by
    intro x₁ hx₁ z hz y hy
    let γ : (Fin μ → ℝ) → (Fin n₁ → ℝ) :=
      fun y' ↦ let q := Ψ.symm (x₁, z, y'); f₁ q.1 q.2.1 q.2.2
    have hγ_diff : DifferentiableOn ℝ γ Wy := fun y' hy' ↦ by
      have hmem : (x₁, z, y') ∈ Ψ.target := hbox ⟨hx₁, hz, hy'⟩
      have hΨs := (hcds.contDiffAt (Ψ.open_target.mem_nhds hmem)).differentiableAt (by simp)
      have hf1 := (hf₁.contDiffAt (hU.mem_nhds (hsubU (Ψ.map_target hmem)))).differentiableAt
        (by simp)
      have hin : DifferentiableAt ℝ (fun t : Fin μ → ℝ ↦ (x₁, z, t)) y' :=
        (differentiableAt_const x₁).prodMk ((differentiableAt_const z).prodMk differentiableAt_id)
      exact (hf1.comp y' (hΨs.comp y' hin)).differentiableWithinAt
    have hγ_zero : ∀ y' ∈ Wy, fderivWithin ℝ γ Wy y' = 0 := by
      intro y' hy'
      have hmem : (x₁, z, y') ∈ Ψ.target := hbox ⟨hx₁, hz, hy'⟩
      have hp' : Ψ.symm (x₁, z, y') ∈ Ψ.source := Ψ.map_target hmem
      have hdγ : DifferentiableAt ℝ γ y' :=
        (hγ_diff y' hy').differentiableAt (Metric.isOpen_ball.mem_nhds hy')
      rw [hdγ.fderivWithin (Metric.isOpen_ball.uniqueDiffWithinAt hy')]
      have hΨs := (hcds.contDiffAt (Ψ.open_target.mem_nhds hmem)).differentiableAt (by simp)
      have hΨd := (hcd.contDiffAt (Ψ.open_source.mem_nhds hp')).differentiableAt (by simp)
      have hf1 := (hf₁.contDiffAt (hU.mem_nhds (hsubU hp'))).differentiableAt (by simp)
      have hin : HasFDerivAt (fun t : Fin μ → ℝ ↦ (x₁, z, t))
          ((0 : (Fin μ → ℝ) →L[ℝ] (Fin n₁ → ℝ)).prod
            ((0 : (Fin μ → ℝ) →L[ℝ] (Fin (m₂ + m₁ - μ) → ℝ)).prod
              (ContinuousLinearMap.id ℝ (Fin μ → ℝ)))) y' :=
        (hasFDerivAt_const (𝕜 := ℝ) x₁ y').prodMk
          ((hasFDerivAt_const (𝕜 := ℝ) z y').prodMk (hasFDerivAt_id y'))
      have hcomp := hf1.hasFDerivAt.comp y' (hΨs.hasFDerivAt.comp y' hin)
      ext dy i
      have hγ_fd : fderiv ℝ γ y' = _ := hcomp.fderiv
      rw [hγ_fd]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, zero_apply, Pi.zero_apply]
      let p' := Ψ.symm (x₁, z, y')
      let v := fderiv ℝ Ψ.symm (x₁, z, y') (0, 0, dy)
      have hΨv : fderiv ℝ Ψ p' v = (0, 0, dy) := by
        have hinv := Ψ.fderiv_comp_fderiv_symm hmem hΨd hΨs
        simpa [v, p', ← ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hinv (0, 0, dy)
      have hfv := ((hker_iff p' hp' v).mp ⟨congrArg Prod.fst hΨv,
        congrArg (fun q ↦ q.2.1) hΨv⟩).2
      exact congrFun hfv i
    exact (convex_ball q₀.2.2 r).is_const_of_fderivWithin_eq_zero hγ_diff hγ_zero hy
      (Metric.mem_ball_self hr)
  have hf_hat_inj : ∀ x₁ ∈ W₁, ∀ z ∈ Wz,
      Function.Injective (fderiv ℝ (fun z' ↦ f_hat x₁ z') z) := by
    intro x₁ hx₁ z hz
    change Function.Injective (fderiv ℝ (fun z' ↦ f_hat x₁ z') z).toLinearMap
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro dz hdz
    have hmem : (x₁, z, q₀.2.2) ∈ Ψ.target := hbox ⟨hx₁, hz, Metric.mem_ball_self hr⟩
    have hp' : Ψ.symm (x₁, z, q₀.2.2) ∈ Ψ.source := Ψ.map_target hmem
    have hΨs := (hcds.contDiffAt (Ψ.open_target.mem_nhds hmem)).differentiableAt (by simp)
    have hΨd := (hcd.contDiffAt (Ψ.open_source.mem_nhds hp')).differentiableAt (by simp)
    have hf1 := (hf₁.contDiffAt (hU.mem_nhds (hsubU hp'))).differentiableAt (by simp)
    have hin : HasFDerivAt (fun z' : Fin (m₂ + m₁ - μ) → ℝ ↦ (x₁, z', q₀.2.2))
        ((0 : (Fin (m₂ + m₁ - μ) → ℝ) →L[ℝ] (Fin n₁ → ℝ)).prod
          ((ContinuousLinearMap.id ℝ (Fin (m₂ + m₁ - μ) → ℝ)).prod
            (0 : (Fin (m₂ + m₁ - μ) → ℝ) →L[ℝ] (Fin μ → ℝ)))) z :=
      (hasFDerivAt_const (𝕜 := ℝ) x₁ z).prodMk
        ((hasFDerivAt_id z).prodMk (hasFDerivAt_const (𝕜 := ℝ) q₀.2.2 z))
    have hcomp := hf1.hasFDerivAt.comp z (hΨs.hasFDerivAt.comp z hin)
    let p' := Ψ.symm (x₁, z, q₀.2.2)
    let v := fderiv ℝ Ψ.symm (x₁, z, q₀.2.2) (0, dz, 0)
    have hfv : fderiv ℝ (fun q : (Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ) ↦
        f₁ q.1 q.2.1 q.2.2) p' v = 0 := by
      have hfd : fderiv ℝ (fun z' ↦ f_hat x₁ z') z = _ := hcomp.fderiv
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hfd] at hdz
      simpa [v, p'] using hdz
    have hΨv : fderiv ℝ Ψ p' v = (0, dz, 0) := by
      have hinv := Ψ.fderiv_comp_fderiv_symm hmem hΨd hΨs
      simpa [v, p', ← ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hinv (0, dz, 0)
    have hv1 : v.1 = 0 := by
      have hfst_eq : (fun q : (Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ) ↦ (Ψ q).1) =ᶠ[𝓝 p']
          (ContinuousLinearMap.fst ℝ (Fin n₁ → ℝ) ((Fin m₂ → ℝ) × (Fin m₁ → ℝ))) :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Ψ.source, Ψ.open_source.mem_nhds hp', fun q hq ↦ (hΨ_form q hq).1⟩
      have hfst_fd : HasFDerivAt (fun q ↦ (Ψ q).1)
          (ContinuousLinearMap.fst ℝ (Fin n₁ → ℝ) ((Fin m₂ → ℝ) × (Fin m₁ → ℝ))) p' :=
        (ContinuousLinearMap.fst ℝ (Fin n₁ → ℝ)
          ((Fin m₂ → ℝ) × (Fin m₁ → ℝ))).hasFDerivAt.congr_of_eventuallyEq hfst_eq
      have hfst_fd2 : HasFDerivAt (fun q ↦ (Ψ q).1)
          ((ContinuousLinearMap.fst ℝ (Fin n₁ → ℝ)
            ((Fin (m₂ + m₁ - μ) → ℝ) × (Fin μ → ℝ))).comp (fderiv ℝ Ψ p')) p' :=
        (ContinuousLinearMap.fst ℝ (Fin n₁ → ℝ)
          ((Fin (m₂ + m₁ - μ) → ℝ) × (Fin μ → ℝ))).hasFDerivAt.comp p' hΨd.hasFDerivAt
      have heq := hfst_fd.unique hfst_fd2
      have h := DFunLike.congr_fun heq v
      simpa [hΨv] using h
    have hdz0 : (fderiv ℝ Ψ p' v).2.1 = 0 := ((hker_iff p' hp' v).mpr ⟨hv1, hfv⟩).2
    simpa [hΨv] using hdz0
  exact ⟨Q, Ψ, W₁, Wz, Wy, f_hat, hsrc, hsubU, hcd, hcds, hΨ_form,
    Metric.isOpen_ball, Metric.isOpen_ball, Metric.isOpen_ball,
    Metric.mem_ball_self hr, Metric.mem_ball_self hr, Metric.mem_ball_self hr,
    hbox, hf_hat_cd, hconst_y, hf_hat_inj⟩

end PaperLib.Dynamics.DiscreteTime
