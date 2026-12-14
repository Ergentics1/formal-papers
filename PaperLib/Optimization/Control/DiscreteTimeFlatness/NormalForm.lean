/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.DiscreteTimeFlatness.AlgorithmPushforward
public import PaperLib.Optimization.Control.DiscreteTimeFlatness.DecomposedLift

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Normal-Form Coordinates and Frame Extraction for Quotient Descent

Provides local frame extraction (`exists_subframe_of_spanning`), top-distribution projectability
(`projectableDistributionOn_top_of_discretePlant`), restriction lemmas, and the product-normal-form
local `C^∞` diffeomorphism `exists_norm_diffeo` used by `AlgorithmDescent`.
-/

public section

namespace PaperLib.Dynamics.DiscreteTime

open _root_.Dynamics.DiscreteTime
open Filter Function Module Set Topology
open scoped ContDiff

/-- Given `r` continuous vector fields spanning a constant-rank-`d` distribution `D` on an open
neighborhood `U` of `p₀`, extracts an index selection `ι : Fin d → Fin r` and an open neighborhood
`U' ⊆ U` of `p₀` on which `fun i ↦ v (ι i)` is a linearly independent frame for `D`. -/
theorem exists_subframe_of_spanning {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set E} (hU : IsOpen U) {p₀ : E} (hp₀ : p₀ ∈ U)
    {D : E → Submodule ℝ E} {d r : ℕ}
    (hdim : ∀ p ∈ U, Module.finrank ℝ ↥(D p) = d)
    (v : Fin r → E → E) (hv_cont : ∀ i, ContinuousOn (v i) U)
    (hspan : ∀ p ∈ U, D p = Submodule.span ℝ (Set.range fun i ↦ v i p)) :
    ∃ (ι : Fin d → Fin r) (U' : Set E),
      IsOpen U' ∧ p₀ ∈ U' ∧ U' ⊆ U ∧
      ∀ p ∈ U', LinearIndependent ℝ (fun i ↦ v (ι i) p) ∧
        D p = Submodule.span ℝ (Set.range fun i ↦ v (ι i) p) := by
  classical
  obtain ⟨s, hs_sub, hs_sp, hs_li⟩ :=
    exists_linearIndependent ℝ (Set.range fun i : Fin r ↦ v i p₀)
  have hs_eq : Submodule.span ℝ s = D p₀ := by rw [hs_sp, ← hspan p₀ hp₀]
  have hs_fin : s.Finite := (Set.finite_range _).subset hs_sub
  let : Fintype s := hs_fin.fintype
  have hcard : Fintype.card s = d := by
    have hfr := finrank_span_eq_card hs_li
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_eq, hdim p₀ hp₀] at hfr
    exact hfr.symm
  let es : Fin d ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  have hchoose : ∀ i : Fin d, ∃ j : Fin r, v j p₀ = (es i : E) := fun i ↦ hs_sub (es i).2
  let ι : Fin d → Fin r := fun i ↦ (hchoose i).choose
  have hι_eq : ∀ i : Fin d, v (ι i) p₀ = (es i : E) := fun i ↦ (hchoose i).choose_spec
  have hli0 : LinearIndependent ℝ (fun i : Fin d ↦ v (ι i) p₀) := by
    have h : (fun i : Fin d ↦ v (ι i) p₀) = ((↑) : s → E) ∘ es := funext hι_eq
    rw [h]
    exact hs_li.comp es es.injective
  let proj (i : Fin d) : (Fin d → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) i
  let T : E → (Fin d → ℝ) →L[ℝ] E := fun p ↦ ∑ i : Fin d, (proj i).smulRight (v (ι i) p)
  have hT_inj0 : Function.Injective (T p₀).toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hc
    have hsum : ∑ i : Fin d, c i • v (ι i) p₀ = 0 := by
      simpa [T, proj, FunLike.coe_sum, Finset.sum_apply] using hc
    ext i
    exact Fintype.linearIndependent_iff.mp hli0 c hsum i
  obtain ⟨S, hS⟩ := Submodule.exists_isCompl (LinearMap.range (T p₀).toLinearMap)
  let e_dom : ((Fin d → ℝ) × S) ≃ₗ[ℝ] E :=
    ((LinearEquiv.ofInjective (T p₀).toLinearMap hT_inj0).prodCongr (LinearEquiv.refl ℝ S)).trans
      (Submodule.prodEquivOfIsCompl _ S hS)
  let G : E → ((Fin d → ℝ) × S) →L[ℝ] E := fun p ↦
    (T p).comp (ContinuousLinearMap.fst ℝ (Fin d → ℝ) S) +
      S.subtypeL.comp (ContinuousLinearMap.snd ℝ (Fin d → ℝ) S)
  have hG0 : G p₀ = e_dom.toContinuousLinearEquiv.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    rintro ⟨c, ⟨s, hs⟩⟩
    simp [G, e_dom, Submodule.prodEquivOfIsCompl, LinearEquiv.ofBijective]
  have hG_open :
      IsOpen {p ∈ U | ∃ e : ((Fin d → ℝ) × S) ≃L[ℝ] E, G p = e.toContinuousLinearMap} := by
    let Iset : Set (((Fin d → ℝ) × S) →L[ℝ] E) :=
      {L | ∃ e : ((Fin d → ℝ) × S) ≃L[ℝ] E, L = e.toContinuousLinearMap}
    have hI_open : IsOpen Iset := by
      convert (ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := (Fin d → ℝ) × S) (F := E)) using 1
      ext L; simp [Iset, Set.mem_range, eq_comm]
    have hT_on : ContinuousOn T U := by
      have hterm : ∀ i : Fin d, ContinuousOn (fun p ↦ (proj i).smulRight (v (ι i) p)) U :=
        fun i ↦
          (ContinuousLinearMap.smulRightL ℝ (Fin d → ℝ) E (proj i)).continuous.comp_continuousOn
            (hv_cont (ι i))
      have hsum : ∀ F : Finset (Fin d),
          ContinuousOn (fun p ↦ ∑ i ∈ F, (proj i).smulRight (v (ι i) p)) U := by
        intro F
        classical
        induction F using Finset.induction with
        | empty => simpa using continuousOn_const
        | insert a F ha ih =>
          have hadd : ContinuousOn
              (fun p ↦ (proj a).smulRight (v (ι a) p) + ∑ i ∈ F, (proj i).smulRight (v (ι i) p))
              U := (hterm a).add ih
          exact hadd.congr fun p _ ↦ Finset.sum_insert ha
      exact hsum Finset.univ
    have hG_on : ContinuousOn G U :=
      (((ContinuousLinearMap.compL ℝ ((Fin d → ℝ) × S) (Fin d → ℝ) E).flip
        (ContinuousLinearMap.fst ℝ (Fin d → ℝ) S)).continuous.comp_continuousOn hT_on).add
        continuousOn_const
    exact hG_on.isOpen_inter_preimage hU hI_open
  let U' := {p ∈ U | ∃ e : ((Fin d → ℝ) × S) ≃L[ℝ] E, G p = e.toContinuousLinearMap}
  refine ⟨ι, U', hG_open, ⟨hp₀, e_dom.toContinuousLinearEquiv, hG0⟩, fun _ hp ↦ hp.1, fun p hp ↦ ?_⟩
  obtain ⟨e, he⟩ := hp.2
  have hli : LinearIndependent ℝ (fun i : Fin d ↦ v (ι i) p) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hGp : G p (c, 0) = 0 := by
      simp only [G, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', map_zero, add_zero]
      simpa [T, proj, FunLike.coe_sum, Finset.sum_apply] using hc
    rw [he] at hGp
    have hc0 : (c, (0 : S)) = 0 := e.injective (by simpa using hGp)
    exact congrFun (congrArg Prod.fst hc0) i
  refine ⟨hli, ?_⟩
  have hle : Submodule.span ℝ (Set.range fun i : Fin d ↦ v (ι i) p) ≤ D p := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [hspan p hp.1]
    exact Submodule.subset_span ⟨ι i, rfl⟩
  exact (Submodule.eq_of_le_of_finrank_eq hle
    (by rw [finrank_span_eq_card hli, Fintype.card_fin, hdim p hp.1])).symm

/-- For any `DiscretePlant n m` at an equilibrium `(x₀, u₀)`, the top distribution `⊤` is
projectable of rank `n + m` on an open neighborhood `(U_top, V_top)` of `(x₀, u₀)`. -/
theorem projectableDistributionOn_top_of_discretePlant {n m : ℕ}
    (P : DiscretePlant n m) {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ}
    (heq : IsEquilibrium P x₀ u₀) :
    ∃ (U_top : Set ((Fin n → ℝ) × (Fin m → ℝ))) (V_top : Set (Fin n → ℝ)),
      IsOpen U_top ∧ IsOpen V_top ∧ (x₀, u₀) ∈ U_top ∧ U_top ⊆ P.domain ∧
      (∀ p ∈ U_top, P.f p.1 p.2 ∈ V_top ∧ p.1 ∈ V_top) ∧
      ProjectableDistributionOn U_top V_top P.f (fun _ ↦ ⊤) (n + m) := by
  have hdom : (x₀, u₀) ∈ P.domain := ((isEquilibrium_iff P x₀ u₀).mp heq).1
  obtain ⟨E, h0_E, hE_sub, hE_f⟩ := exists_extendedPlant_around P x₀ u₀ hdom
  let V_top : Set (Fin n → ℝ) := Set.univ
  let U_top : Set ((Fin n → ℝ) × (Fin m → ℝ)) := E.domain
  refine ⟨U_top, V_top, E.isOpen_domain, isOpen_univ, h0_E, hE_sub,
    fun _ _ ↦ ⟨trivial, trivial⟩, ?_⟩
  let G : ((Fin n → ℝ) × (Fin m → ℝ)) → ((Fin n → ℝ) × (Fin m → ℝ)) :=
    fun p ↦ (E.f p.1 p.2, E.g p.1 p.2)
  let Ψ : ((Fin n → ℝ) × (Fin m → ℝ)) → ((Fin n → ℝ) × (Fin m → ℝ)) :=
    fun q ↦ (E.ψx q.1 q.2, E.ψu q.1 q.2)
  have hΨ_cd : ContDiffOn ℝ ∞ Ψ E.codomain := E.contDiffOn_ψx.prodMk E.contDiffOn_ψu
  have hG_cd : ContDiffOn ℝ ∞ G E.domain := E.contDiffOn_f.prodMk E.contDiffOn_g
  have hΨ_fd_cd : ContDiffOn ℝ ∞ (fun p ↦ fderiv ℝ Ψ (G p)) E.domain := by
    have h1 : ContDiffOn ℝ ∞ (fderiv ℝ Ψ) E.codomain := by
      have h := hΨ_cd.fderivWithin E.isOpen_codomain.uniqueDiffOn (m := ∞) (by simp)
      exact h.congr fun q hq ↦
        (((hΨ_cd.contDiffAt (E.isOpen_codomain.mem_nhds hq)).differentiableAt
          (by simp)).fderivWithin (E.isOpen_codomain.uniqueDiffWithinAt hq)).symm
    exact h1.comp hG_cd (fun p hp ↦ E.maps_into p.1 p.2 hp)
  let e_vec : Fin (n + m) → ((Fin n → ℝ) × (Fin m → ℝ)) :=
    Fin.addCases (fun i ↦ (Pi.single i (1 : ℝ), 0)) (fun j ↦ (0, Pi.single j (1 : ℝ)))
  let v : Fin (n + m) → ((Fin n → ℝ) × (Fin m → ℝ)) → ((Fin n → ℝ) × (Fin m → ℝ)) :=
    fun k p ↦ fderiv ℝ Ψ (G p) (e_vec k)
  have hGΨ_id : ∀ p ∈ E.domain, (fderiv ℝ G p).comp (fderiv ℝ Ψ (G p)) =
      ContinuousLinearMap.id ℝ ((Fin n → ℝ) × (Fin m → ℝ)) := fun p hp ↦ by
    have hq : G p ∈ E.codomain := E.maps_into p.1 p.2 hp
    have hGd := (hG_cd.contDiffAt (E.isOpen_domain.mem_nhds hp)).differentiableAt (by simp)
    have hΨd := (hΨ_cd.contDiffAt (E.isOpen_codomain.mem_nhds hq)).differentiableAt (by simp)
    have h1 : HasFDerivAt (G ∘ Ψ) ((fderiv ℝ G p).comp (fderiv ℝ Ψ (G p))) (G p) :=
      (show HasFDerivAt G (fderiv ℝ G p) (Ψ (G p)) by
        have hleft : Ψ (G p) = p := Prod.ext (E.left_inv p.1 p.2 hp).1 (E.left_inv p.1 p.2 hp).2
        rw [hleft]; exact hGd.hasFDerivAt).comp (G p) hΨd.hasFDerivAt
    have hev : (G ∘ Ψ) =ᶠ[𝓝 (G p)] id :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨E.codomain, E.isOpen_codomain.mem_nhds hq,
          fun q hq' ↦ Prod.ext (E.right_inv q.1 q.2 hq').1 (E.right_inv q.1 q.2 hq').2⟩
    exact h1.unique ((hasFDerivAt_id (G p)).congr_of_eventuallyEq hev)
  rw [projectableDistributionOn_iff]
  refine ⟨E.isOpen_domain, isOpen_univ, v, fun k ↦ ?_, fun p hp ↦ ?_⟩
  · rw [projectableVectorFieldOn_iff]
    refine ⟨hΨ_fd_cd.clm_apply contDiffOn_const, fun _ ↦ (e_vec k).1, contDiffOn_const,
      fun p hp ↦ ⟨trivial, ?_⟩⟩
    have hGd := (hG_cd.contDiffAt (E.isOpen_domain.mem_nhds hp)).differentiableAt (by simp)
    have hEf_fd : HasFDerivAt P.f.uncurry
        ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)).comp (fderiv ℝ G p)) p := by
      have hfst : HasFDerivAt (Prod.fst ∘ G)
          ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)).comp (fderiv ℝ G p)) p :=
        (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)).hasFDerivAt.comp p hGd.hasFDerivAt
      simpa [G, Function.comp_def, Function.uncurry, hE_f] using hfst
    rw [hEf_fd.fderiv]
    have h := DFunLike.congr_fun (hGΨ_id p hp) (e_vec k)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h
    simp only [v, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', h]
  · have hΨ_inj : Function.Injective (fderiv ℝ Ψ (G p)) := by
      intro a b hab
      have h1 := DFunLike.congr_fun (hGΨ_id p hp) a
      have h2 := DFunLike.congr_fun (hGΨ_id p hp) b
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [← h1, hab, h2]
    have he_li : LinearIndependent ℝ e_vec := by
      rw [Fintype.linearIndependent_iff]
      intro c hc k
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · have h := congrFun (congrArg Prod.fst hc) i
        simpa [e_vec, Fin.sum_univ_add, Fin.addCases, Prod.fst_sum, Finset.sum_apply,
          Pi.single_apply] using h
      · have h := congrFun (congrArg Prod.snd hc) j
        simpa [e_vec, Fin.sum_univ_add, Fin.addCases, Prod.snd_sum, Finset.sum_apply,
          Pi.single_apply] using h
    have hv_li : LinearIndependent ℝ (fun k ↦ v k p) :=
      he_li.map' (fderiv ℝ Ψ (G p)).toLinearMap (LinearMap.ker_eq_bot.mpr hΨ_inj)
    refine ⟨hv_li, ?_⟩
    exact (Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card hv_li, Fintype.card_fin, Module.finrank_prod,
        Module.finrank_fin_fun, Module.finrank_fin_fun])).symm

/-- Restricting a smooth distribution to an open subset preserves `IsSmoothDistributionOn`. -/
theorem isSmoothDistributionOn_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U U' : Set E} {D : E → Submodule ℝ E} {d : ℕ}
    (hD : IsSmoothDistributionOn U D d) (hU' : IsOpen U') (hsub : U' ⊆ U) :
    IsSmoothDistributionOn U' D d := by
  rw [isSmoothDistributionOn_iff] at hD ⊢
  obtain ⟨_, v, hv_cd, hv_sp⟩ := hD
  exact ⟨hU', v, fun i ↦ (hv_cd i).mono hsub, fun p hp ↦ hv_sp p (hsub hp)⟩

/-- Restricting a projectable distribution to open subsets `(U', V')` with `f '' U' ⊆ V'`. -/
theorem projectableDistributionOn_mono {n m : ℕ}
    {U U' : Set ((Fin n → ℝ) × (Fin m → ℝ))} {V V' : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {D : (Fin n → ℝ) × (Fin m → ℝ) → Submodule ℝ ((Fin n → ℝ) × (Fin m → ℝ))} {d : ℕ}
    (hD : ProjectableDistributionOn U V f D d)
    (hU' : IsOpen U') (hV' : IsOpen V') (hsubU : U' ⊆ U) (hsubV : V' ⊆ V)
    (hmap : ∀ p ∈ U', f p.1 p.2 ∈ V') :
    ProjectableDistributionOn U' V' f D d := by
  obtain ⟨_, _, v, hv_proj, hv_sp⟩ := (projectableDistributionOn_iff U V f D d).mp hD
  rw [projectableDistributionOn_iff]
  refine ⟨hU', hV', v, fun i ↦ ?_, fun p hp ↦ hv_sp p (hsubU hp)⟩
  obtain ⟨hv_cd, w, hw_cd, hvw⟩ := (projectableVectorFieldOn_iff U V f (v i)).mp (hv_proj i)
  rw [projectableVectorFieldOn_iff]
  exact ⟨hv_cd.mono hsubU, w, hw_cd.mono hsubV,
    fun p hp ↦ ⟨hmap p hp, (hvw p (hsubU hp)).2⟩⟩

/-- Restricting a largest projectable subdistribution to open subsets `(U', V')`. -/
theorem isLargestProjectableSubdistOn_mono {n m : ℕ}
    {U U' : Set ((Fin n → ℝ) × (Fin m → ℝ))} {V V' : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {E D : (Fin n → ℝ) × (Fin m → ℝ) → Submodule ℝ ((Fin n → ℝ) × (Fin m → ℝ))} {d : ℕ}
    (h : IsLargestProjectableSubdistOn U V f E D d)
    (hU' : IsOpen U') (hV' : IsOpen V') (hsubU : U' ⊆ U) (hsubV : V' ⊆ V)
    (hmap : ∀ p ∈ U', f p.1 p.2 ∈ V') :
    IsLargestProjectableSubdistOn U' V' f E D d := by
  rw [isLargestProjectableSubdistOn_iff] at h ⊢
  exact ⟨projectableDistributionOn_mono h.1 hU' hV' hsubU hsubV hmap,
    fun p hp ↦ h.2.1 p (hsubU hp),
    fun U'' V'' D' d' hU'' hU''o hV'' hV''o hD' hle p hp ↦
      h.2.2 U'' V'' D' d' (hU''.trans hsubU) hU''o (hV''.trans hsubV) hV''o hD' hle p hp⟩

/-- Product-normal-form local `C^∞` diffeomorphism `Θ` straightening the decomposed plant `P_dec`
into `((x₁, z), (y, x₂⁺)) ↦ (P_hat.f x₁ z, x₂⁺)`. -/
theorem exists_norm_diffeo {n₁ m₂ m₁ μ : ℕ}
    (P_dec : DiscretePlant (n₁ + m₂) (m₁ + m₂))
    {x₁₀ : Fin n₁ → ℝ} {x₂₀ : Fin m₂ → ℝ} {u₁₀ : Fin m₁ → ℝ} {u₂₀ : Fin m₂ → ℝ}
    (heq : IsEquilibrium P_dec (Fin.append x₁₀ x₂₀) (Fin.append u₁₀ u₂₀))
    {U_dec : Set ((Fin (n₁ + m₂) → ℝ) × (Fin (m₁ + m₂) → ℝ))}
    {V_dec : Set (Fin (n₁ + m₂) → ℝ)}
    (hU_dec : IsOpen U_dec) (hV_dec : IsOpen V_dec)
    (hp₀_U : (Fin.append x₁₀ x₂₀, Fin.append u₁₀ u₂₀) ∈ U_dec)
    (hx₀_V : Fin.append x₁₀ x₂₀ ∈ V_dec)
    {U₁ : Set (Fin n₁ → ℝ)} {U₂ : Set (Fin m₂ → ℝ)}
    {V₁_in : Set (Fin m₁ → ℝ)} {V₂_in : Set (Fin m₂ → ℝ)}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hV₁_in : IsOpen V₁_in) (hV₂_in : IsOpen V₂_in)
    (hx₁₀ : x₁₀ ∈ U₁) (hx₂₀ : x₂₀ ∈ U₂) (hu₁₀ : u₁₀ ∈ V₁_in) (hu₂₀ : u₂₀ ∈ V₂_in)
    {f₁ : (Fin n₁ → ℝ) → (Fin m₂ → ℝ) → (Fin m₁ → ℝ) → (Fin n₁ → ℝ)}
    {f₂ : (Fin n₁ → ℝ) → (Fin m₂ → ℝ) → (Fin m₁ → ℝ) → (Fin m₂ → ℝ) → (Fin m₂ → ℝ)}
    (hf_dec : ∀ x₁ ∈ U₁, ∀ x₂ ∈ U₂, ∀ u₁ ∈ V₁_in, ∀ u₂ ∈ V₂_in,
      P_dec.f (Fin.append x₁ x₂) (Fin.append u₁ u₂) =
        Fin.append (f₁ x₁ x₂ u₁) (f₂ x₁ x₂ u₁ u₂))
    (hf₂_cd : ContDiffOn ℝ ∞
      (fun p : (Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ) × (Fin m₂ → ℝ) ↦
        f₂ p.1 p.2.1 p.2.2.1 p.2.2.2) (U₁ ×ˢ U₂ ×ˢ V₁_in ×ˢ V₂_in))
    (hf₂_inj : Function.Injective (fderiv ℝ (fun u₂' ↦ f₂ x₁₀ x₂₀ u₁₀ u₂') u₂₀))
    (Q : (Fin m₂ → ℝ) →L[ℝ] (Fin μ → ℝ))
    (Ψ : OpenPartialHomeomorph ((Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ))
      ((Fin n₁ → ℝ) × (Fin (m₂ + m₁ - μ) → ℝ) × (Fin μ → ℝ)))
    (hΨ_src : (x₁₀, x₂₀, u₁₀) ∈ Ψ.source)
    (hΨ_cd : ContDiffOn ℝ ∞ Ψ Ψ.source)
    (hΨ_cds : ContDiffOn ℝ ∞ Ψ.symm Ψ.target)
    (hΨ_form : ∀ p ∈ Ψ.source, (Ψ p).1 = p.1 ∧ (Ψ p).2.2 = Q p.2.1)
    {W₁ : Set (Fin n₁ → ℝ)} {Wz : Set (Fin (m₂ + m₁ - μ) → ℝ)} {Wy : Set (Fin μ → ℝ)}
    (hW₁ : IsOpen W₁) (hWz : IsOpen Wz) (hWy : IsOpen Wy)
    (hbox : W₁ ×ˢ (Wz ×ˢ Wy) ⊆ Ψ.target)
    (hΨ0 : Ψ (x₁₀, x₂₀, u₁₀) ∈ W₁ ×ˢ (Wz ×ˢ Wy))
    (P_hat : DiscretePlant n₁ (m₂ + m₁ - μ))
    (hPhat_dom : W₁ ×ˢ Wz ⊆ P_hat.domain)
    (hconst_y : ∀ x₁ ∈ W₁, ∀ z ∈ Wz, ∀ y ∈ Wy,
      f₁ (Ψ.symm (x₁, z, y)).1 (Ψ.symm (x₁, z, y)).2.1 (Ψ.symm (x₁, z, y)).2.2 =
        P_hat.f x₁ z) :
    ∃ (Θ : OpenPartialHomeomorph ((Fin (n₁ + m₂) → ℝ) × (Fin (m₁ + m₂) → ℝ))
        (((Fin n₁ → ℝ) × (Fin (m₂ + m₁ - μ) → ℝ)) × ((Fin μ → ℝ) × (Fin m₂ → ℝ))))
      (B₁ : Set (Fin n₁ → ℝ)) (Bz : Set (Fin (m₂ + m₁ - μ) → ℝ))
      (By : Set (Fin μ → ℝ)) (Bx₂p : Set (Fin m₂ → ℝ)),
      IsOpen B₁ ∧ IsOpen Bz ∧ IsOpen By ∧ IsOpen Bx₂p ∧
      x₁₀ ∈ B₁ ∧ (Ψ (x₁₀, x₂₀, u₁₀)).2.1 ∈ Bz ∧ (Ψ (x₁₀, x₂₀, u₁₀)).2.2 ∈ By ∧ x₂₀ ∈ Bx₂p ∧
      B₁ ⊆ W₁ ∧ Bz ⊆ Wz ∧ By ⊆ Wy ∧
      (B₁ ×ˢ Bz) ×ˢ (By ×ˢ Bx₂p) ⊆ Θ.target ∧
      ContDiffOn ℝ ∞ Θ Θ.source ∧ ContDiffOn ℝ ∞ Θ.symm Θ.target ∧
      (∀ q ∈ (B₁ ×ˢ Bz) ×ˢ (By ×ˢ Bx₂p),
        Θ.symm q ∈ U_dec ∧
        splitLeft (Θ.symm q).1 = q.1.1 ∧
        splitRight (Θ.symm q).1 ∈ Bx₂p ∧
        P_dec.f (Θ.symm q).1 (Θ.symm q).2 = Fin.append (P_hat.f q.1.1 q.1.2) q.2.2) ∧
      (∀ x₁ ∈ B₁, ∀ x₂ ∈ Bx₂p, Fin.append x₁ x₂ ∈ V_dec) ∧
      IsEquilibrium P_hat x₁₀ (Ψ (x₁₀, x₂₀, u₁₀)).2.1 := by
  let m_hat := m₂ + m₁ - μ
  let E_dec := (Fin (n₁ + m₂) → ℝ) × (Fin (m₁ + m₂) → ℝ)
  let E_quad := (Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ) × (Fin m₂ → ℝ)
  let E_tri := (Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ)
  let E_tri_out := (Fin n₁ → ℝ) × (Fin m_hat → ℝ) × (Fin μ → ℝ)
  let E_norm := ((Fin n₁ → ℝ) × (Fin m_hat → ℝ)) × ((Fin μ → ℝ) × (Fin m₂ → ℝ))
  let z₀ := (Ψ (x₁₀, x₂₀, u₁₀)).2.1
  let y₀ := (Ψ (x₁₀, x₂₀, u₁₀)).2.2
  have hΨ0_1 : (Ψ (x₁₀, x₂₀, u₁₀)).1 = x₁₀ := (hΨ_form _ hΨ_src).1
  have hx₁₀_W : x₁₀ ∈ W₁ := hΨ0_1 ▸ hΨ0.1
  have hz₀_W : z₀ ∈ Wz := hΨ0.2.1
  have hy₀_W : y₀ ∈ Wy := hΨ0.2.2
  have hf_eq0 : P_dec.f (Fin.append x₁₀ x₂₀) (Fin.append u₁₀ u₂₀) = Fin.append x₁₀ x₂₀ :=
    ((isEquilibrium_iff P_dec _ _).mp heq).2
  have hf_dec0 := hf_dec x₁₀ hx₁₀ x₂₀ hx₂₀ u₁₀ hu₁₀ u₂₀ hu₂₀
  have hf1_eq0 : f₁ x₁₀ x₂₀ u₁₀ = x₁₀ := by
    have h := congrArg splitLeft (hf_dec0.symm.trans hf_eq0)
    simpa [splitLeft_append] using h
  have hf2_eq0 : f₂ x₁₀ x₂₀ u₁₀ u₂₀ = x₂₀ := by
    have h := congrArg splitRight (hf_dec0.symm.trans hf_eq0)
    simpa [splitRight_append] using h
  have heq_hat : IsEquilibrium P_hat x₁₀ z₀ := by
    rw [isEquilibrium_iff]
    refine ⟨hPhat_dom ⟨hx₁₀_W, hz₀_W⟩, ?_⟩
    have hc := hconst_y x₁₀ hx₁₀_W z₀ hz₀_W y₀ hy₀_W
    have hinv : Ψ.symm (x₁₀, z₀, y₀) = (x₁₀, x₂₀, u₁₀) := by
      have htri : (x₁₀, z₀, y₀) = Ψ (x₁₀, x₂₀, u₁₀) := Prod.ext hΨ0_1.symm rfl
      rw [htri, Ψ.left_inv hΨ_src]
    rw [hinv] at hc
    exact hc.symm.trans hf1_eq0
  obtain ⟨Φ_H, hH_src, hH_sub, hH_eq, hH_cds⟩ :=
    exists_f2_solver hU₁ hU₂ hV₁_in hV₂_in hx₁₀ hx₂₀ hu₁₀ hu₂₀ hf₂_cd hf₂_inj
  have hH_cd : ContDiffOn ℝ ∞ Φ_H Φ_H.source := by
    have h1 : ContDiffOn ℝ ∞
        (fun p : E_quad ↦ (p.1, p.2.1, p.2.2.1, f₂ p.1 p.2.1 p.2.2.1 p.2.2.2))
        (U₁ ×ˢ U₂ ×ˢ V₁_in ×ˢ V₂_in) :=
      contDiff_fst.contDiffOn.prodMk
        ((contDiff_fst.comp contDiff_snd).contDiffOn.prodMk
          ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn.prodMk hf₂_cd))
    exact (h1.mono hH_sub).congr fun p _ ↦ hH_eq p
  have hcont_app : ∀ {a b : ℕ},
      Continuous (fun p : (Fin a → ℝ) × (Fin b → ℝ) ↦ Fin.append p.1 p.2) := by
    intro a b
    refine continuous_pi fun i ↦ Fin.addCases
      (fun j ↦ by simp only [Fin.append_left]; exact (continuous_apply j).comp continuous_fst)
      (fun j ↦ by simp only [Fin.append_right]; exact (continuous_apply j).comp continuous_snd) i
  let e₁ : E_dec ≃L[ℝ] E_quad :=
    { toFun := fun p ↦ (splitLeft p.1, splitRight p.1, splitLeft p.2, splitRight p.2)
      invFun := fun q ↦ (Fin.append q.1 q.2.1, Fin.append q.2.2.1 q.2.2.2)
      map_add' := fun p q ↦ Prod.ext (map_add _ _ _)
        (Prod.ext (map_add _ _ _) (Prod.ext (map_add _ _ _) (map_add _ _ _)))
      map_smul' := fun c p ↦ Prod.ext (map_smul _ _ _)
        (Prod.ext (map_smul _ _ _) (Prod.ext (map_smul _ _ _) (map_smul _ _ _)))
      left_inv := fun p ↦ Prod.ext (append_split p.1) (append_split p.2)
      right_inv := fun q ↦ by simp [splitLeft_append, splitRight_append]
      continuous_toFun :=
        (splitLeft.continuous.comp continuous_fst).prodMk
          ((splitRight.continuous.comp continuous_fst).prodMk
            ((splitLeft.continuous.comp continuous_snd).prodMk
              (splitRight.continuous.comp continuous_snd)))
      continuous_invFun :=
        (hcont_app.comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (hcont_app.comp
            ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
              (continuous_snd.comp (continuous_snd.comp continuous_snd)))) }
  let e₂ : E_quad ≃L[ℝ] (E_tri × (Fin m₂ → ℝ)) :=
    { toFun := fun q ↦ ((q.1, q.2.1, q.2.2.1), q.2.2.2)
      invFun := fun r ↦ (r.1.1, r.1.2.1, r.1.2.2, r.2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
          (continuous_fst.comp (continuous_snd.comp continuous_snd)))).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_snd))
      continuous_invFun :=
        (continuous_fst.comp continuous_fst).prodMk
          ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
            ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)) }
  let e₃ : (E_tri_out × (Fin m₂ → ℝ)) ≃L[ℝ] E_norm :=
    { toFun := fun r ↦ ((r.1.1, r.1.2.1), (r.1.2.2, r.2))
      invFun := fun s ↦ ((s.1.1, s.1.2, s.2.1), s.2.2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        ((continuous_fst.comp continuous_fst).prodMk
          (continuous_fst.comp (continuous_snd.comp continuous_fst))).prodMk
          ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)
      continuous_invFun :=
        ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).prodMk
            (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd) }
  let Ψ_prod : OpenPartialHomeomorph (E_tri × (Fin m₂ → ℝ)) (E_tri_out × (Fin m₂ → ℝ)) :=
    Ψ.prod (OpenPartialHomeomorph.refl (Fin m₂ → ℝ))
  let Θ : OpenPartialHomeomorph E_dec E_norm :=
    e₁.toHomeomorph.toOpenPartialHomeomorph.trans
      (Φ_H.trans (e₂.toHomeomorph.toOpenPartialHomeomorph.trans
        (Ψ_prod.trans e₃.toHomeomorph.toOpenPartialHomeomorph)))
  have hp₀_Θ : (Fin.append x₁₀ x₂₀, Fin.append u₁₀ u₂₀) ∈ Θ.source := by
    refine ⟨trivial, ?_⟩
    have he1 : e₁ (Fin.append x₁₀ x₂₀, Fin.append u₁₀ u₂₀) = (x₁₀, x₂₀, u₁₀, u₂₀) := by
      simp [e₁, splitLeft_append, splitRight_append]
    change e₁ (Fin.append x₁₀ x₂₀, Fin.append u₁₀ u₂₀) ∈ Φ_H.source ∧ _
    refine ⟨he1 ▸ hH_src, trivial, ?_, trivial⟩
    change e₂ (Φ_H (e₁ (Fin.append x₁₀ x₂₀, Fin.append u₁₀ u₂₀))) ∈ Ψ_prod.source
    rw [he1, hH_eq, hf2_eq0]
    exact ⟨hΨ_src, trivial⟩
  have hΘ_val0 : Θ (Fin.append x₁₀ x₂₀, Fin.append u₁₀ u₂₀) = ((x₁₀, z₀), (y₀, x₂₀)) := by
    have he1 : e₁ (Fin.append x₁₀ x₂₀, Fin.append u₁₀ u₂₀) = (x₁₀, x₂₀, u₁₀, u₂₀) := by
      simp [e₁, splitLeft_append, splitRight_append]
    change e₃ (Ψ_prod (e₂ (Φ_H (e₁ (Fin.append x₁₀ x₂₀, Fin.append u₁₀ u₂₀))))) = _
    rw [he1, hH_eq, hf2_eq0]
    change (((Ψ (x₁₀, x₂₀, u₁₀)).1, z₀), (y₀, x₂₀)) = ((x₁₀, z₀), (y₀, x₂₀))
    rw [hΨ0_1]
  have hq₀_tgt : ((x₁₀, z₀), (y₀, x₂₀)) ∈ Θ.target := by
    rw [← hΘ_val0]; exact Θ.map_source hp₀_Θ
  have hΘ_cd : ContDiffOn ℝ ∞ Θ Θ.source := by
    have hΨp_cd : ContDiffOn ℝ ∞ Ψ_prod (Ψ.source ×ˢ (Set.univ : Set (Fin m₂ → ℝ))) :=
      (hΨ_cd.comp (contDiff_fst (𝕜 := ℝ) (E := E_tri) (F := Fin m₂ → ℝ)).contDiffOn
        (fun r (hr : r ∈ Ψ.source ×ˢ Set.univ) ↦ hr.1)).prodMk contDiff_snd.contDiffOn
    have h1 : ContDiffOn ℝ ∞ (fun p ↦ Φ_H (e₁ p)) Θ.source :=
      hH_cd.comp e₁.contDiff.contDiffOn (fun p hp ↦ hp.2.1)
    have h2 : ContDiffOn ℝ ∞ (fun p ↦ Ψ_prod (e₂ (Φ_H (e₁ p)))) Θ.source :=
      hΨp_cd.comp (e₂.contDiff.comp_contDiffOn h1) (fun p hp ↦ hp.2.2.2.1)
    exact e₃.contDiff.comp_contDiffOn h2
  have hΘ_cds : ContDiffOn ℝ ∞ Θ.symm Θ.target := by
    have hΨp_cds : ContDiffOn ℝ ∞ Ψ_prod.symm (Ψ.target ×ˢ (Set.univ : Set (Fin m₂ → ℝ))) :=
      (hΨ_cds.comp (contDiff_fst (𝕜 := ℝ) (E := E_tri_out) (F := Fin m₂ → ℝ)).contDiffOn
        (fun r (hr : r ∈ Ψ.target ×ˢ Set.univ) ↦ hr.1)).prodMk contDiff_snd.contDiffOn
    have h1 : ContDiffOn ℝ ∞ (fun q ↦ Ψ_prod.symm (e₃.symm q)) Θ.target :=
      hΨp_cds.comp e₃.symm.contDiff.contDiffOn (fun q hq ↦ hq.1.1.1.2)
    have h2 : ContDiffOn ℝ ∞ (fun q ↦ Φ_H.symm (e₂.symm (Ψ_prod.symm (e₃.symm q)))) Θ.target :=
      hH_cds.comp (e₂.symm.contDiff.comp_contDiffOn h1) (fun q hq ↦ hq.1.2)
    exact e₁.symm.contDiff.comp_contDiffOn h2
  have hV_pre : IsOpen
      ((fun p : (Fin n₁ → ℝ) × (Fin m₂ → ℝ) ↦ Fin.append p.1 p.2) ⁻¹' V_dec) :=
    hV_dec.preimage hcont_app
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hV_pre (x₁₀, x₂₀) hx₀_V
  let Bx₂p : Set (Fin m₂ → ℝ) := Metric.ball x₂₀ r₀
  let G_tgt : Set E_norm :=
    (Θ.target ∩ Θ.symm ⁻¹' U_dec) ∩ ((W₁ ×ˢ Wz) ×ˢ (Wy ×ˢ Bx₂p))
  have hG_open : IsOpen G_tgt :=
    (Θ.continuousOn_symm.isOpen_inter_preimage Θ.open_target hU_dec).inter
      ((hW₁.prod hWz).prod (hWy.prod Metric.isOpen_ball))
  have hq₀_G : ((x₁₀, z₀), (y₀, x₂₀)) ∈ G_tgt := by
    refine ⟨⟨hq₀_tgt, ?_⟩, ⟨⟨hx₁₀_W, hz₀_W⟩, ⟨hy₀_W, Metric.mem_ball_self hr₀_pos⟩⟩⟩
    change Θ.symm ((x₁₀, z₀), (y₀, x₂₀)) ∈ U_dec
    rw [← hΘ_val0, Θ.left_inv hp₀_Θ]
    exact hp₀_U
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hG_open ((x₁₀, z₀), (y₀, x₂₀)) hq₀_G
  let r_x2 := min r₀ r₁
  have hr_x2_pos : 0 < r_x2 := lt_min hr₀_pos hr₁_pos
  let Bx₂p' : Set (Fin m₂ → ℝ) := Metric.ball x₂₀ r_x2
  let G_tri : Set E_tri_out :=
    (W₁ ×ˢ (Wz ×ˢ Wy)) ∩ (fun s ↦ (Ψ.symm s).2.1) ⁻¹' Bx₂p'
  have hG_tri_open : IsOpen G_tri := by
    have hcont : ContinuousOn (fun s ↦ (Ψ.symm s).2.1) (W₁ ×ˢ (Wz ×ˢ Wy)) :=
      (continuous_fst.comp continuous_snd).comp_continuousOn
        (Ψ.continuousOn_symm.mono hbox)
    exact hcont.isOpen_inter_preimage (hW₁.prod (hWz.prod hWy)) Metric.isOpen_ball
  have htri0_G : (x₁₀, z₀, y₀) ∈ G_tri := by
    refine ⟨⟨hx₁₀_W, hz₀_W, hy₀_W⟩, ?_⟩
    have hinv : Ψ.symm (x₁₀, z₀, y₀) = (x₁₀, x₂₀, u₁₀) := by
      have htri : (x₁₀, z₀, y₀) = Ψ (x₁₀, x₂₀, u₁₀) := Prod.ext hΨ0_1.symm rfl
      rw [htri, Ψ.left_inv hΨ_src]
    change (Ψ.symm (x₁₀, z₀, y₀)).2.1 ∈ Bx₂p'
    rw [hinv]
    exact Metric.mem_ball_self hr_x2_pos
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.isOpen_iff.mp hG_tri_open (x₁₀, z₀, y₀) htri0_G
  let r := min r_x2 r₂
  have hr_pos : 0 < r := lt_min hr_x2_pos hr₂_pos
  let B₁ : Set (Fin n₁ → ℝ) := Metric.ball x₁₀ r
  let Bz : Set (Fin m_hat → ℝ) := Metric.ball z₀ r
  let By : Set (Fin μ → ℝ) := Metric.ball y₀ r
  have hbox_G : (B₁ ×ˢ Bz) ×ˢ (By ×ˢ Bx₂p') ⊆ G_tgt := by
    intro q hq
    apply hr₁_sub
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, Prod.dist_eq,
      max_lt_iff, max_lt_iff]
    refine ⟨⟨lt_of_lt_of_le hq.1.1 ((min_le_left _ _).trans (min_le_right _ _)),
      lt_of_lt_of_le hq.1.2 ((min_le_left _ _).trans (min_le_right _ _))⟩,
      ⟨lt_of_lt_of_le hq.2.1 ((min_le_left _ _).trans (min_le_right _ _)),
      lt_of_lt_of_le hq.2.2 (min_le_right _ _)⟩⟩
  have htri_G : ∀ x₁ ∈ B₁, ∀ z ∈ Bz, ∀ y ∈ By, (x₁, z, y) ∈ G_tri := by
    intro x₁ hx₁ z hz y hy
    apply hr₂_sub
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
    exact ⟨lt_of_lt_of_le hx₁ (min_le_right _ _),
      lt_of_lt_of_le hz (min_le_right _ _), lt_of_lt_of_le hy (min_le_right _ _)⟩
  refine ⟨Θ, B₁, Bz, By, Bx₂p',
    Metric.isOpen_ball, Metric.isOpen_ball, Metric.isOpen_ball, Metric.isOpen_ball,
    Metric.mem_ball_self hr_pos, Metric.mem_ball_self hr_pos, Metric.mem_ball_self hr_pos,
    Metric.mem_ball_self hr_x2_pos,
    fun x₁ hx₁ ↦ (htri_G x₁ hx₁ z₀ (Metric.mem_ball_self hr_pos) y₀
      (Metric.mem_ball_self hr_pos)).1.1,
    fun z hz ↦ (htri_G x₁₀ (Metric.mem_ball_self hr_pos) z hz y₀
      (Metric.mem_ball_self hr_pos)).1.2.1,
    fun y hy ↦ (htri_G x₁₀ (Metric.mem_ball_self hr_pos) z₀ (Metric.mem_ball_self hr_pos)
      y hy).1.2.2,
    fun q hq ↦ (hbox_G hq).1.1, hΘ_cd, hΘ_cds, fun q hq ↦ ?_, fun x₁ hx₁ x₂ hx₂ ↦ ?_, heq_hat⟩
  · have hqG := hbox_G hq
    have htri := htri_G q.1.1 hq.1.1 q.1.2 hq.1.2 q.2.1 hq.2.1
    let p_tri := Ψ.symm (q.1.1, q.1.2, q.2.1)
    let p_quad := Φ_H.symm (p_tri.1, p_tri.2.1, p_tri.2.2, q.2.2)
    have hΘ_symm_eq : Θ.symm q = (Fin.append p_quad.1 p_quad.2.1,
        Fin.append p_quad.2.2.1 p_quad.2.2.2) := rfl
    have htri_tgt : (q.1.1, q.1.2, q.2.1) ∈ Ψ.target := hbox htri.1
    have htri_src : p_tri ∈ Ψ.source := Ψ.map_target htri_tgt
    have htri_1 : p_tri.1 = q.1.1 := by
      have h := (hΨ_form p_tri htri_src).1
      rw [Ψ.right_inv htri_tgt] at h
      exact h.symm
    have hquad_tgt : (p_tri.1, p_tri.2.1, p_tri.2.2, q.2.2) ∈ Φ_H.target := hqG.1.1.1.2
    have hquad_src : p_quad ∈ Φ_H.source := Φ_H.map_target hquad_tgt
    have hquad_eq : (p_quad.1, p_quad.2.1, p_quad.2.2.1,
        f₂ p_quad.1 p_quad.2.1 p_quad.2.2.1 p_quad.2.2.2) =
        (p_tri.1, p_tri.2.1, p_tri.2.2, q.2.2) := by
      rw [← hH_eq p_quad, Φ_H.right_inv hquad_tgt]
    have hq1 : p_quad.1 = p_tri.1 := congrArg Prod.fst hquad_eq
    have hq2 : p_quad.2.1 = p_tri.2.1 := congrArg (fun r ↦ r.2.1) hquad_eq
    have hq3 : p_quad.2.2.1 = p_tri.2.2 := congrArg (fun r ↦ r.2.2.1) hquad_eq
    have hq4 : f₂ p_quad.1 p_quad.2.1 p_quad.2.2.1 p_quad.2.2.2 = q.2.2 :=
      congrArg (fun r ↦ r.2.2.2) hquad_eq
    have hquad_U := hH_sub hquad_src
    refine ⟨hqG.1.2, ?_, ?_, ?_⟩
    · rw [hΘ_symm_eq, splitLeft_append, hq1, htri_1]
    · rw [hΘ_symm_eq, splitRight_append, hq2]
      exact htri.2
    · rw [hΘ_symm_eq, hf_dec _ hquad_U.1 _ hquad_U.2.1 _ hquad_U.2.2.1 _ hquad_U.2.2.2,
        hq4, hq1, hq2, hq3, hconst_y q.1.1 htri.1.1 q.1.2 htri.1.2.1 q.2.1 htri.1.2.2]
  · exact hr₀_sub (a := (x₁, x₂)) (by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hx₁) ((min_le_left _ _).trans (min_le_left _ _)),
        lt_of_lt_of_le (Metric.mem_ball.mp hx₂) (min_le_left _ _)⟩)

/-- Every `DiscretePlant` has surjective Fréchet derivative `fderiv ℝ P.f.uncurry p` on its
domain. -/
theorem surjective_fderiv_of_discretePlant {n m : ℕ} (P : DiscretePlant n m)
    {p : (Fin n → ℝ) × (Fin m → ℝ)} (hp : p ∈ P.domain) :
    Function.Surjective (fderiv ℝ P.f.uncurry p).toLinearMap := by
  obtain ⟨E, hp_E, _, hEf⟩ := exists_extendedPlant_around P p.1 p.2 hp
  let G : ((Fin n → ℝ) × (Fin m → ℝ)) → ((Fin n → ℝ) × (Fin m → ℝ)) :=
    fun r ↦ (E.f r.1 r.2, E.g r.1 r.2)
  let Ψ : ((Fin n → ℝ) × (Fin m → ℝ)) → ((Fin n → ℝ) × (Fin m → ℝ)) :=
    fun s ↦ (E.ψx s.1 s.2, E.ψu s.1 s.2)
  have hG_cd : ContDiffOn ℝ ∞ G E.domain := E.contDiffOn_f.prodMk E.contDiffOn_g
  have hΨ_cd : ContDiffOn ℝ ∞ Ψ E.codomain := E.contDiffOn_ψx.prodMk E.contDiffOn_ψu
  have hq : G p ∈ E.codomain := E.maps_into p.1 p.2 hp_E
  have hGd := (hG_cd.contDiffAt (E.isOpen_domain.mem_nhds hp_E)).differentiableAt (by simp)
  have hΨd := (hΨ_cd.contDiffAt (E.isOpen_codomain.mem_nhds hq)).differentiableAt (by simp)
  have h1 : HasFDerivAt (G ∘ Ψ) ((fderiv ℝ G p).comp (fderiv ℝ Ψ (G p))) (G p) :=
    (show HasFDerivAt G (fderiv ℝ G p) (Ψ (G p)) by
      have hL : Ψ (G p) = p := Prod.ext (E.left_inv p.1 p.2 hp_E).1 (E.left_inv p.1 p.2 hp_E).2
      rw [hL]; exact hGd.hasFDerivAt).comp (G p) hΨd.hasFDerivAt
  have hev : (G ∘ Ψ) =ᶠ[𝓝 (G p)] id := Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨E.codomain, E.isOpen_codomain.mem_nhds hq,
      fun s hs ↦ Prod.ext (E.right_inv s.1 s.2 hs).1 (E.right_inv s.1 s.2 hs).2⟩
  have hid := h1.unique ((hasFDerivAt_id (G p)).congr_of_eventuallyEq hev)
  have hfst : HasFDerivAt P.f.uncurry
      ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)).comp (fderiv ℝ G p)) p := by
    have h := (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)).hasFDerivAt.comp p hGd.hasFDerivAt
    simpa [G, Function.comp_def, Function.uncurry, hEf] using h
  intro y
  refine ⟨fderiv ℝ Ψ (G p) (y, 0), ?_⟩
  change fderiv ℝ P.f.uncurry p (fderiv ℝ Ψ (G p) (y, 0)) = y
  rw [hfst.fderiv]
  have h := DFunLike.congr_fun hid (y, 0)
  simp only [ContinuousLinearMap.comp_apply] at h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', h]
  rfl

/-- Linear equivalence splitting `Fin (a + b) → ℝ` into `(Fin a → ℝ) × (Fin b → ℝ)`. -/
@[expose] noncomputable def splitEquiv (a b : ℕ) :
    (Fin (a + b) → ℝ) ≃L[ℝ] ((Fin a → ℝ) × (Fin b → ℝ)) where
  toFun x := (splitLeft x, splitRight x)
  invFun p := Fin.append p.1 p.2
  map_add' _ _ := Prod.ext (map_add _ _ _) (map_add _ _ _)
  map_smul' _ _ := Prod.ext (map_smul _ _ _) (map_smul _ _ _)
  left_inv := append_split
  right_inv p := Prod.ext (splitLeft_append p.1 p.2) (splitRight_append p.1 p.2)
  continuous_toFun := splitLeft.continuous.prodMk splitRight.continuous
  continuous_invFun := continuous_pi fun i ↦ Fin.addCases
    (fun k ↦ by simp only [Fin.append_left]; exact (continuous_apply k).comp continuous_fst)
    (fun k ↦ by simp only [Fin.append_right]; exact (continuous_apply k).comp continuous_snd) i

/-- Pullback of a normal-form projectable vector field along `Θ` to `P_dec`. -/
theorem pull_proj_norm {n₁ m₂ m₁ μ : ℕ}
    {P_dec : DiscretePlant (n₁ + m₂) (m₁ + m₂)} {P_hat : DiscretePlant n₁ (m₂ + m₁ - μ)}
    {Θ : OpenPartialHomeomorph ((Fin (n₁ + m₂) → ℝ) × (Fin (m₁ + m₂) → ℝ))
      (((Fin n₁ → ℝ) × (Fin (m₂ + m₁ - μ) → ℝ)) × ((Fin μ → ℝ) × (Fin m₂ → ℝ)))}
    {Box : Set (((Fin n₁ → ℝ) × (Fin (m₂ + m₁ - μ) → ℝ)) × ((Fin μ → ℝ) × (Fin m₂ → ℝ)))}
    (hΘ_cd : ContDiffOn ℝ ∞ Θ Θ.source) (hΘ_cds : ContDiffOn ℝ ∞ Θ.symm Θ.target)
    (hΘ_P : ∀ q ∈ Box,
      P_dec.f (Θ.symm q).1 (Θ.symm q).2 = Fin.append (P_hat.f q.1.1 q.1.2) q.2.2)
    (hfd_F : ∀ q ∈ Box, ∀ v,
      fderiv ℝ P_dec.f.uncurry (Θ.symm q) (fderiv ℝ Θ.symm q v) =
        Fin.append (fderiv ℝ P_hat.f.uncurry q.1 v.1) v.2.2)
    {N : Set (((Fin n₁ → ℝ) × (Fin (m₂ + m₁ - μ) → ℝ)) × ((Fin μ → ℝ) × (Fin m₂ → ℝ)))}
    {V_N : Set (Fin (n₁ + m₂) → ℝ)} (hN_sub : N ⊆ Box)
    {v_n : (((Fin n₁ → ℝ) × (Fin (m₂ + m₁ - μ) → ℝ)) × ((Fin μ → ℝ) × (Fin m₂ → ℝ))) →
      (((Fin n₁ → ℝ) × (Fin (m₂ + m₁ - μ) → ℝ)) × ((Fin μ → ℝ) × (Fin m₂ → ℝ)))}
    {w_dec : (Fin (n₁ + m₂) → ℝ) → (Fin (n₁ + m₂) → ℝ)}
    (hv_cd : ContDiffOn ℝ ∞ v_n N) (hw_cd : ContDiffOn ℝ ∞ w_dec V_N)
    (hvw : ∀ q ∈ N, Fin.append (P_hat.f q.1.1 q.1.2) q.2.2 ∈ V_N ∧
      Fin.append (fderiv ℝ P_hat.f.uncurry q.1 (v_n q).1) (v_n q).2.2 =
        w_dec (Fin.append (P_hat.f q.1.1 q.1.2) q.2.2)) :
    ProjectableVectorFieldOn (Θ.source ∩ Θ ⁻¹' N) V_N P_dec.f
      (fun p ↦ fderiv ℝ Θ.symm (Θ p) (v_n (Θ p))) := by
  rw [projectableVectorFieldOn_iff]
  have hfd_cd : ContDiffOn ℝ ∞ (fun p ↦ fderiv ℝ Θ.symm (Θ p)) (Θ.source ∩ Θ ⁻¹' N) := by
    have h1 : ContDiffOn ℝ ∞ (fderiv ℝ Θ.symm) Θ.target := by
      have h := hΘ_cds.fderivWithin Θ.open_target.uniqueDiffOn (m := ∞) (by simp)
      exact h.congr fun q hq ↦
        (((hΘ_cds.contDiffAt (Θ.open_target.mem_nhds hq)).differentiableAt
          (by simp)).fderivWithin (Θ.open_target.uniqueDiffWithinAt hq)).symm
    exact h1.comp (hΘ_cd.mono Set.inter_subset_left) (fun p hp ↦ Θ.map_source hp.1)
  refine ⟨hfd_cd.clm_apply (hv_cd.comp (hΘ_cd.mono Set.inter_subset_left) (fun p hp ↦ hp.2)),
    w_dec, hw_cd, fun p hp ↦ ?_⟩
  have hq_box : Θ p ∈ Box := hN_sub hp.2
  have hleft : Θ.symm (Θ p) = p := Θ.left_inv hp.1
  have hP_eq : P_dec.f p.1 p.2 = Fin.append (P_hat.f (Θ p).1.1 (Θ p).1.2) (Θ p).2.2 := by
    have h := hΘ_P (Θ p) hq_box; rwa [hleft] at h
  rw [hP_eq]
  refine ⟨(hvw (Θ p) hp.2).1, ?_⟩
  have h := hfd_F (Θ p) hq_box (v_n (Θ p))
  rw [hleft] at h
  exact h.trans (hvw (Θ p) hp.2).2

/-- Transfers constant rank `μ` of `ker(df) ⊓ E₁` on a decomposed plant `P_dec` to constant rank
`μ` of `ker(∂_{(x₂, u₁)} f₁)`. -/
theorem ker_rank_f1_eq {n₁ m₂ m₁ μ : ℕ}
    (P_dec : DiscretePlant (n₁ + m₂) (m₁ + m₂))
    {U_dec : Set ((Fin (n₁ + m₂) → ℝ) × (Fin (m₁ + m₂) → ℝ))} {V_dec : Set (Fin (n₁ + m₂) → ℝ)}
    {seq_dec : AlgorithmStep (n₁ + m₂) (m₁ + m₂)}
    (hseq_dec : AlgorithmSequenceOn U_dec V_dec P_dec.f seq_dec)
    (hU_dec_dom : U_dec ⊆ P_dec.domain)
    (hΔ1_flat : ∀ x ∈ V_dec,
      seq_dec.Δ 1 x = LinearMap.ker (splitLeft (a := n₁) (b := m₂)).toLinearMap)
    (hμ_ker : ∀ q ∈ U_dec, Module.finrank ℝ
      ↥(LinearMap.ker (fderiv ℝ P_dec.f.uncurry q).toLinearMap ⊓ seq_dec.E 1 q) = μ)
    {x₁₀ : Fin n₁ → ℝ} {x₂₀ : Fin m₂ → ℝ} {u₁₀ : Fin m₁ → ℝ} {u₂₀ : Fin m₂ → ℝ}
    {r : ℝ} (hr : 0 < r)
    (hbox_U : ∀ x₁ ∈ Metric.ball x₁₀ r, ∀ x₂ ∈ Metric.ball x₂₀ r,
      ∀ u₁ ∈ Metric.ball u₁₀ r, ∀ u₂ ∈ Metric.ball u₂₀ r,
      (Fin.append x₁ x₂, Fin.append u₁ u₂) ∈ U_dec)
    {f₁ : (Fin n₁ → ℝ) → (Fin m₂ → ℝ) → (Fin m₁ → ℝ) → (Fin n₁ → ℝ)}
    {f₂ : (Fin n₁ → ℝ) → (Fin m₂ → ℝ) → (Fin m₁ → ℝ) → (Fin m₂ → ℝ) → (Fin m₂ → ℝ)}
    (hf_dec_eq : ∀ x₁ ∈ Metric.ball x₁₀ r, ∀ x₂ ∈ Metric.ball x₂₀ r,
      ∀ u₁ ∈ Metric.ball u₁₀ r, ∀ u₂ ∈ Metric.ball u₂₀ r,
      P_dec.f (Fin.append x₁ x₂) (Fin.append u₁ u₂) = Fin.append (f₁ x₁ x₂ u₁) (f₂ x₁ x₂ u₁ u₂))
    (hf₁_cd : ContDiffOn ℝ ∞
      (fun s : (Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ) ↦ f₁ s.1 s.2.1 s.2.2)
      (Metric.ball x₁₀ r ×ˢ Metric.ball x₂₀ r ×ˢ Metric.ball u₁₀ r))
    (hf₂_cd : ContDiffOn ℝ ∞
      (fun s : (Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ) × (Fin m₂ → ℝ) ↦
        f₂ s.1 s.2.1 s.2.2.1 s.2.2.2)
      (Metric.ball x₁₀ r ×ˢ Metric.ball x₂₀ r ×ˢ Metric.ball u₁₀ r ×ˢ Metric.ball u₂₀ r))
    (hf₂_inj_all : ∀ x₁ ∈ Metric.ball x₁₀ r, ∀ x₂ ∈ Metric.ball x₂₀ r,
      ∀ u₁ ∈ Metric.ball u₁₀ r, ∀ u₂ ∈ Metric.ball u₂₀ r,
      Function.Injective (fderiv ℝ (fun u₂' ↦ f₂ x₁ x₂ u₁ u₂') u₂)) :
    ∀ p ∈ Metric.ball x₁₀ r ×ˢ Metric.ball x₂₀ r ×ˢ Metric.ball u₁₀ r, Module.finrank ℝ
      ↥(LinearMap.ker (fderiv ℝ (fun s : (Fin m₂ → ℝ) × (Fin m₁ → ℝ) ↦
        f₁ p.1 s.1 s.2) p.2 : ((Fin m₂ → ℝ) × (Fin m₁ → ℝ)) →ₗ[ℝ] (Fin n₁ → ℝ))) = μ := by
  rintro ⟨x₁, x₂, u₁⟩ ⟨hx₁, hx₂, hu₁⟩
  have hu₂₀ : u₂₀ ∈ Metric.ball u₂₀ r := Metric.mem_ball_self hr
  have hq := hbox_U x₁ hx₁ x₂ hx₂ u₁ hu₁ u₂₀ hu₂₀
  let q := (Fin.append x₁ x₂, Fin.append u₁ u₂₀)
  have hUV_dec := ((algorithmSequenceOn_iff _ _ _ _).mp hseq_dec).2.2.1
  have hE1_q : seq_dec.E 1 q =
      LinearMap.ker (splitLeft.comp (ContinuousLinearMap.fst ℝ _ _)).toLinearMap := by
    have hE1 := (((algorithmSequenceOn_iff _ _ _ _).mp hseq_dec).2.2.2.2.2 0).2.2.2.2 q hq
    rw [hE1, hΔ1_flat q.1 (hUV_dec q hq).2]; rfl
  have hd := (P_dec.contDiffOn_f.contDiffAt
    (P_dec.isOpen_domain.mem_nhds (hU_dec_dom hq))).differentiableAt (by simp)
  let L_f2_u2 : (Fin m₂ → ℝ) ≃ₗ[ℝ] (Fin m₂ → ℝ) :=
    LinearEquiv.ofBijective (fderiv ℝ (fun u₂' ↦ f₂ x₁ x₂ u₁ u₂') u₂₀).toLinearMap
      ⟨hf₂_inj_all x₁ hx₁ x₂ hx₂ u₁ hu₁ u₂₀ hu₂₀,
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp
          (hf₂_inj_all x₁ hx₁ x₂ hx₂ u₁ hu₁ u₂₀ hu₂₀)⟩
  have hfd_decomp : ∀ (dx₂ : Fin m₂ → ℝ) (du₁ : Fin m₁ → ℝ) (du₂ : Fin m₂ → ℝ),
      fderiv ℝ P_dec.f.uncurry q (Fin.append 0 dx₂, Fin.append du₁ du₂) =
        Fin.append (fderiv ℝ (fun s : (Fin m₂ → ℝ) × (Fin m₁ → ℝ) ↦ f₁ x₁ s.1 s.2) (x₂, u₁)
          (dx₂, du₁))
          (fderiv ℝ (fun s : (Fin m₂ → ℝ) × (Fin m₁ → ℝ) ↦ f₂ x₁ s.1 s.2 u₂₀) (x₂, u₁)
            (dx₂, du₁) + L_f2_u2 du₂) := fun dx₂ du₁ du₂ ↦ by
    let j_in : ((Fin m₂ → ℝ) × (Fin m₁ → ℝ)) × (Fin m₂ → ℝ) →
        (Fin (n₁ + m₂) → ℝ) × (Fin (m₁ + m₂) → ℝ) :=
      fun s ↦ (Fin.append x₁ s.1.1, Fin.append s.1.2 s.2)
    let dj_in : (((Fin m₂ → ℝ) × (Fin m₁ → ℝ)) × (Fin m₂ → ℝ)) →L[ℝ]
        (Fin (n₁ + m₂) → ℝ) × (Fin (m₁ + m₂) → ℝ) :=
      ((splitEquiv n₁ m₂).symm.toContinuousLinearMap.comp
        ((0 : _ →L[ℝ] (Fin n₁ → ℝ)).prod
          ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)))).prod
        ((splitEquiv m₁ m₂).symm.toContinuousLinearMap.comp
          (((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
            (ContinuousLinearMap.snd ℝ _ _)))
    have hj_eq : j_in = fun s ↦ (Fin.append x₁ 0, 0) + dj_in s := by
      ext s i
      · simp only [j_in, dj_in, Prod.fst_add, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.comp_apply, zero_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Pi.add_apply]
        change Fin.append x₁ s.1.1 i = Fin.append x₁ 0 i + Fin.append 0 s.1.1 i
        refine Fin.addCases (fun a ↦ by simp) (fun b ↦ by simp) i
      · simp only [j_in, dj_in, Prod.snd_add, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', zero_add]
        rfl
    have hj_fd : HasFDerivAt j_in dj_in ((x₂, u₁), u₂₀) := by
      rw [hj_eq]; exact dj_in.hasFDerivAt.const_add _
    have h1 : HasFDerivAt (P_dec.f.uncurry ∘ j_in)
        ((fderiv ℝ P_dec.f.uncurry q).comp dj_in) ((x₂, u₁), u₂₀) :=
      hd.hasFDerivAt.comp ((x₂, u₁), u₂₀) hj_fd
    have hf1_d : DifferentiableAt ℝ (fun s : (Fin m₂ → ℝ) × (Fin m₁ → ℝ) ↦ f₁ x₁ s.1 s.2)
        (x₂, u₁) := by
      change DifferentiableAt ℝ ((fun s : (Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ) ↦
        f₁ s.1 s.2.1 s.2.2) ∘ fun s ↦ (x₁, s)) (x₂, u₁)
      exact ((hf₁_cd.contDiffAt ((Metric.isOpen_ball.prod (Metric.isOpen_ball.prod
        Metric.isOpen_ball)).mem_nhds ⟨hx₁, hx₂, hu₁⟩)).differentiableAt (by simp)).comp (x₂, u₁)
        ((differentiableAt_const x₁).prodMk differentiableAt_id)
    have hf2_d : DifferentiableAt ℝ (fun s : ((Fin m₂ → ℝ) × (Fin m₁ → ℝ)) × (Fin m₂ → ℝ) ↦
        f₂ x₁ s.1.1 s.1.2 s.2) ((x₂, u₁), u₂₀) := by
      change DifferentiableAt ℝ ((fun s : (Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ) ×
        (Fin m₂ → ℝ) ↦ f₂ s.1 s.2.1 s.2.2.1 s.2.2.2) ∘
        fun s ↦ (x₁, s.1.1, s.1.2, s.2)) ((x₂, u₁), u₂₀)
      exact ((hf₂_cd.contDiffAt ((Metric.isOpen_ball.prod (Metric.isOpen_ball.prod
        (Metric.isOpen_ball.prod Metric.isOpen_ball))).mem_nhds
        ⟨hx₁, hx₂, hu₁, hu₂₀⟩)).differentiableAt (by simp)).comp _
        ((differentiableAt_const x₁).prodMk
          ((differentiableAt_fst.comp _ differentiableAt_fst).prodMk
            ((differentiableAt_snd.comp _ differentiableAt_fst).prodMk differentiableAt_snd)))
    have h2 : HasFDerivAt (fun s : ((Fin m₂ → ℝ) × (Fin m₁ → ℝ)) × (Fin m₂ → ℝ) ↦
        Fin.append (f₁ x₁ s.1.1 s.1.2) (f₂ x₁ s.1.1 s.1.2 s.2))
        ((splitEquiv n₁ m₂).symm.toContinuousLinearMap.comp
          (((fderiv ℝ (fun s : (Fin m₂ → ℝ) × (Fin m₁ → ℝ) ↦ f₁ x₁ s.1 s.2) (x₂, u₁)).comp
            (ContinuousLinearMap.fst ℝ _ _)).prod
            (fderiv ℝ (fun s : ((Fin m₂ → ℝ) × (Fin m₁ → ℝ)) × (Fin m₂ → ℝ) ↦
              f₂ x₁ s.1.1 s.1.2 s.2) ((x₂, u₁), u₂₀)))) ((x₂, u₁), u₂₀) := by
      have hf1_comp : HasFDerivAt (fun s : ((Fin m₂ → ℝ) × (Fin m₁ → ℝ)) × (Fin m₂ → ℝ) ↦
          f₁ x₁ s.1.1 s.1.2)
          ((fderiv ℝ (fun s : (Fin m₂ → ℝ) × (Fin m₁ → ℝ) ↦ f₁ x₁ s.1 s.2) (x₂, u₁)).comp
            (ContinuousLinearMap.fst ℝ _ _)) ((x₂, u₁), u₂₀) := by
        change HasFDerivAt ((fun t : (Fin m₂ → ℝ) × (Fin m₁ → ℝ) ↦ f₁ x₁ t.1 t.2) ∘ Prod.fst) _ _
        exact hf1_d.hasFDerivAt.comp ((x₂, u₁), u₂₀) hasFDerivAt_fst
      exact (splitEquiv n₁ m₂).symm.hasFDerivAt.comp ((x₂, u₁), u₂₀)
        (hf1_comp.prodMk hf2_d.hasFDerivAt)
    have hev : (P_dec.f.uncurry ∘ j_in) =ᶠ[𝓝 ((x₂, u₁), u₂₀)]
        (fun s ↦ Fin.append (f₁ x₁ s.1.1 s.1.2) (f₂ x₁ s.1.1 s.1.2 s.2)) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨(Metric.ball x₂₀ r ×ˢ Metric.ball u₁₀ r) ×ˢ Metric.ball u₂₀ r,
          ((Metric.isOpen_ball.prod Metric.isOpen_ball).prod Metric.isOpen_ball).mem_nhds
            ⟨⟨hx₂, hu₁⟩, hu₂₀⟩,
          fun s hs ↦ hf_dec_eq x₁ hx₁ s.1.1 hs.1.1 s.1.2 hs.1.2 s.2 hs.2⟩
    have heq_fd :=
      DFunLike.congr_fun ((h1.congr_of_eventuallyEq hev.symm).unique h2) ((dx₂, du₁), du₂)
    have hsplit_f2 : fderiv ℝ (fun s : ((Fin m₂ → ℝ) × (Fin m₁ → ℝ)) × (Fin m₂ → ℝ) ↦
        f₂ x₁ s.1.1 s.1.2 s.2) ((x₂, u₁), u₂₀) ((dx₂, du₁), du₂) =
        fderiv ℝ (fun s : (Fin m₂ → ℝ) × (Fin m₁ → ℝ) ↦ f₂ x₁ s.1 s.2 u₂₀) (x₂, u₁) (dx₂, du₁) +
        L_f2_u2 du₂ := by
      have hA : HasFDerivAt (fun s : (Fin m₂ → ℝ) × (Fin m₁ → ℝ) ↦ f₂ x₁ s.1 s.2 u₂₀)
          ((fderiv ℝ (fun s : ((Fin m₂ → ℝ) × (Fin m₁ → ℝ)) × (Fin m₂ → ℝ) ↦
            f₂ x₁ s.1.1 s.1.2 s.2) ((x₂, u₁), u₂₀)).comp
            ((ContinuousLinearMap.id ℝ _).prod (0 : _ →L[ℝ] (Fin m₂ → ℝ)))) (x₂, u₁) := by
        change HasFDerivAt ((fun s : ((Fin m₂ → ℝ) × (Fin m₁ → ℝ)) × (Fin m₂ → ℝ) ↦
          f₂ x₁ s.1.1 s.1.2 s.2) ∘ fun s ↦ (s, u₂₀)) _ (x₂, u₁)
        exact hf2_d.hasFDerivAt.comp (x₂, u₁) ((hasFDerivAt_id _).prodMk (hasFDerivAt_const u₂₀ _))
      have hB : HasFDerivAt (fun u₂' ↦ f₂ x₁ x₂ u₁ u₂')
          ((fderiv ℝ (fun s : ((Fin m₂ → ℝ) × (Fin m₁ → ℝ)) × (Fin m₂ → ℝ) ↦
            f₂ x₁ s.1.1 s.1.2 s.2) ((x₂, u₁), u₂₀)).comp
            ((0 : (Fin m₂ → ℝ) →L[ℝ] _).prod (ContinuousLinearMap.id ℝ _))) u₂₀ := by
        change HasFDerivAt ((fun s : ((Fin m₂ → ℝ) × (Fin m₁ → ℝ)) × (Fin m₂ → ℝ) ↦
          f₂ x₁ s.1.1 s.1.2 s.2) ∘ fun u₂' ↦ ((x₂, u₁), u₂')) _ u₂₀
        exact hf2_d.hasFDerivAt.comp u₂₀ ((hasFDerivAt_const (x₂, u₁) _).prodMk (hasFDerivAt_id _))
      have hsum : ((dx₂, du₁), du₂) = ((dx₂, du₁), (0 : Fin m₂ → ℝ)) + ((0, 0), du₂) := by simp
      rw [hsum, map_add, hA.fderiv]
      change _ = _ + fderiv ℝ (fun u₂' ↦ f₂ x₁ x₂ u₁ u₂') u₂₀ du₂
      rw [hB.fderiv]; rfl
    have hdj : dj_in ((dx₂, du₁), du₂) = (Fin.append 0 dx₂, Fin.append du₁ du₂) := rfl
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', hdj, hsplit_f2] at heq_fd
    exact heq_fd
  let K_big := LinearMap.ker (fderiv ℝ P_dec.f.uncurry q).toLinearMap ⊓ seq_dec.E 1 q
  let K_sm := LinearMap.ker (fderiv ℝ (fun s : (Fin m₂ → ℝ) × (Fin m₁ → ℝ) ↦
    f₁ x₁ s.1 s.2) (x₂, u₁) : ((Fin m₂ → ℝ) × (Fin m₁ → ℝ)) →ₗ[ℝ] (Fin n₁ → ℝ))
  let e_ker : ↥K_big ≃ₗ[ℝ] ↥K_sm :=
    { toFun := fun v ↦ ⟨(splitRight v.1.1, splitLeft v.1.2), by
        have hv1 : splitLeft v.1.1 = 0 := by have hm := v.2.2; rw [hE1_q] at hm; exact hm
        have hv_eq : v.1 = (Fin.append 0 (splitRight v.1.1),
            Fin.append (splitLeft v.1.2) (splitRight v.1.2)) :=
          Prod.ext (by rw [← hv1, append_split]) (append_split _).symm
        have hker0 : fderiv ℝ P_dec.f.uncurry q v.1 = 0 := v.2.1
        rw [hv_eq, hfd_decomp] at hker0
        simpa [K_sm, LinearMap.mem_ker, splitLeft_append] using congrArg splitLeft hker0⟩
      invFun := fun w ↦
        let du₂ := L_f2_u2.symm (- fderiv ℝ (fun s : (Fin m₂ → ℝ) × (Fin m₁ → ℝ) ↦
          f₂ x₁ s.1 s.2 u₂₀) (x₂, u₁) w.1)
        ⟨(Fin.append 0 w.1.1, Fin.append w.1.2 du₂), ⟨by
          change fderiv ℝ P_dec.f.uncurry q _ = 0
          rw [hfd_decomp, show fderiv ℝ (fun s : (Fin m₂ → ℝ) × (Fin m₁ → ℝ) ↦
            f₁ x₁ s.1 s.2) (x₂, u₁) w.1 = 0 from w.2]
          simp only [du₂, LinearEquiv.apply_symm_apply, add_neg_cancel]
          ext i; refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i,
          by rw [hE1_q]; change splitLeft (Fin.append 0 w.1.1) = 0; exact splitLeft_append _ _⟩⟩
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp
      left_inv := fun v ↦ by
        have hv1 : splitLeft v.1.1 = 0 := by have hm := v.2.2; rw [hE1_q] at hm; exact hm
        have hv_eq : v.1 = (Fin.append 0 (splitRight v.1.1),
            Fin.append (splitLeft v.1.2) (splitRight v.1.2)) :=
          Prod.ext (by rw [← hv1, append_split]) (append_split _).symm
        have hker0 : fderiv ℝ P_dec.f.uncurry q v.1 = 0 := v.2.1
        rw [hv_eq, hfd_decomp] at hker0
        have hR := congrArg splitRight hker0
        simp only [splitRight_append, map_zero] at hR
        have hdu2 : L_f2_u2.symm (- fderiv ℝ (fun s : (Fin m₂ → ℝ) × (Fin m₁ → ℝ) ↦
            f₂ x₁ s.1 s.2 u₂₀) (x₂, u₁) (splitRight v.1.1, splitLeft v.1.2)) =
            splitRight v.1.2 :=
          L_f2_u2.symm_apply_eq.mpr (eq_neg_of_add_eq_zero_right hR).symm
        apply Subtype.ext
        exact Prod.ext (by dsimp only; rw [← hv1, append_split])
          (by dsimp only; rw [hdu2, append_split])
      right_inv := fun w ↦ by
        apply Subtype.ext; exact Prod.ext (splitRight_append _ _) (splitLeft_append _ _) }
  rw [← e_ker.finrank_eq]; exact hμ_ker q hq

end PaperLib.Dynamics.DiscreteTime
