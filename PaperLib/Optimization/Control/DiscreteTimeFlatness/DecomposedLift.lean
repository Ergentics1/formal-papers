/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.DiscreteTimeFlatness.StateFlatLift

import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Lifting State-Only Forward-Flatness Across Decomposition Steps

Lifts a `StateForwardFlat` representation of a reduced subsystem `x₁⁺ = f_hat(x₁, z)` back across:
1. Redundant-input elimination `Ψ(x₁, x₂, u₁) = (x₁, z, Q x₂)` with linear state-only `ỹ = Q x₂`,
2. Endogenous dynamic feedback `x₂⁺ = f₂(x₁, x₂, u₁, u₂)` with invertible `∂_{u₂} f₂`.
-/

public section

namespace PaperLib.Dynamics.DiscreteTime

open _root_.Dynamics.DiscreteTime
open Filter Function Set Topology
open scoped ContDiff

/-- Local `C^∞` diffeomorphism `Φ_H(x₁, x₂, u₁, u₂) = (x₁, x₂, u₁, f₂ x₁ x₂ u₁ u₂)` solving
`x₂⁺ = f₂(x₁, x₂, u₁, u₂)` smoothly and uniquely for `u₂` near `(x₁₀, x₂₀, u₁₀, u₂₀)`. -/
theorem exists_f2_solver {n₁ m₂ m₁ : ℕ}
    {U₁ : Set (Fin n₁ → ℝ)} {U₂ : Set (Fin m₂ → ℝ)}
    {V₁ : Set (Fin m₁ → ℝ)} {V₂ : Set (Fin m₂ → ℝ)}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    {x₁₀ : Fin n₁ → ℝ} {x₂₀ : Fin m₂ → ℝ} {u₁₀ : Fin m₁ → ℝ} {u₂₀ : Fin m₂ → ℝ}
    (hx₁₀ : x₁₀ ∈ U₁) (hx₂₀ : x₂₀ ∈ U₂) (hu₁₀ : u₁₀ ∈ V₁) (hu₂₀ : u₂₀ ∈ V₂)
    {f₂ : (Fin n₁ → ℝ) → (Fin m₂ → ℝ) → (Fin m₁ → ℝ) → (Fin m₂ → ℝ) → (Fin m₂ → ℝ)}
    (hf₂_cd : ContDiffOn ℝ ∞
      (fun p : (Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ) × (Fin m₂ → ℝ) ↦
        f₂ p.1 p.2.1 p.2.2.1 p.2.2.2) (U₁ ×ˢ U₂ ×ˢ V₁ ×ˢ V₂))
    (hf₂_inj : Function.Injective (fderiv ℝ (fun u₂' ↦ f₂ x₁₀ x₂₀ u₁₀ u₂') u₂₀)) :
    ∃ Φ_H : OpenPartialHomeomorph
        ((Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ) × (Fin m₂ → ℝ))
        ((Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ) × (Fin m₂ → ℝ)),
      (x₁₀, x₂₀, u₁₀, u₂₀) ∈ Φ_H.source ∧
      Φ_H.source ⊆ U₁ ×ˢ U₂ ×ˢ V₁ ×ˢ V₂ ∧
      (∀ p, Φ_H p = (p.1, p.2.1, p.2.2.1, f₂ p.1 p.2.1 p.2.2.1 p.2.2.2)) ∧
      ContDiffOn ℝ ∞ Φ_H.symm Φ_H.target := by
  let E := (Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ) × (Fin m₂ → ℝ)
  let p₀ : E := (x₁₀, x₂₀, u₁₀, u₂₀)
  let S : Set E := U₁ ×ˢ U₂ ×ˢ V₁ ×ˢ V₂
  have hS_open : IsOpen S := hU₁.prod (hU₂.prod (hV₁.prod hV₂))
  have hp₀_S : p₀ ∈ S := ⟨hx₁₀, hx₂₀, hu₁₀, hu₂₀⟩
  let H : E → E := fun p ↦ (p.1, p.2.1, p.2.2.1, f₂ p.1 p.2.1 p.2.2.1 p.2.2.2)
  have hH_cd : ContDiffOn ℝ ∞ H S :=
    contDiff_fst.contDiffOn.prodMk
      ((contDiff_fst.comp contDiff_snd).contDiffOn.prodMk
        ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn.prodMk hf₂_cd))
  have hdf₂ : DifferentiableAt ℝ
      (fun p : E ↦ f₂ p.1 p.2.1 p.2.2.1 p.2.2.2) p₀ :=
    (hf₂_cd.contDiffAt (hS_open.mem_nhds hp₀_S)).differentiableAt (by simp)
  have hH_fd : HasFDerivAt H
      ((ContinuousLinearMap.fst ℝ (Fin n₁ → ℝ) _).prod
        (((ContinuousLinearMap.fst ℝ (Fin m₂ → ℝ) _).comp
          (ContinuousLinearMap.snd ℝ (Fin n₁ → ℝ) _)).prod
          (((ContinuousLinearMap.fst ℝ (Fin m₁ → ℝ) _).comp
            ((ContinuousLinearMap.snd ℝ (Fin m₂ → ℝ) _).comp
              (ContinuousLinearMap.snd ℝ (Fin n₁ → ℝ) _))).prod
            (fderiv ℝ (fun p : E ↦ f₂ p.1 p.2.1 p.2.2.1 p.2.2.2) p₀)))) p₀ :=
    (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.prodMk
      (((ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp p₀
        (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt).prodMk
        (((ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp p₀
          ((ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.comp p₀
            (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt)).prodMk hdf₂.hasFDerivAt))
  have hdu₂_eq : HasFDerivAt (fun u₂' ↦ f₂ x₁₀ x₂₀ u₁₀ u₂')
      ((fderiv ℝ (fun p : E ↦ f₂ p.1 p.2.1 p.2.2.1 p.2.2.2) p₀).comp
        ((0 : (Fin m₂ → ℝ) →L[ℝ] (Fin n₁ → ℝ)).prod
          ((0 : (Fin m₂ → ℝ) →L[ℝ] (Fin m₂ → ℝ)).prod
            ((0 : (Fin m₂ → ℝ) →L[ℝ] (Fin m₁ → ℝ)).prod
              (ContinuousLinearMap.id ℝ (Fin m₂ → ℝ)))))) u₂₀ := by
    change HasFDerivAt ((fun p : E ↦ f₂ p.1 p.2.1 p.2.2.1 p.2.2.2) ∘
      fun u₂' ↦ (x₁₀, x₂₀, u₁₀, id u₂')) _ u₂₀
    exact hdf₂.hasFDerivAt.comp u₂₀
      ((hasFDerivAt_const (𝕜 := ℝ) x₁₀ u₂₀).prodMk
        ((hasFDerivAt_const (𝕜 := ℝ) x₂₀ u₂₀).prodMk
          ((hasFDerivAt_const (𝕜 := ℝ) u₁₀ u₂₀).prodMk (hasFDerivAt_id u₂₀))))
  have hdH_inj : Function.Injective (fderiv ℝ H p₀).toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hH_fd.fderiv] at hv
    have hv1 : v.1 = 0 := congrArg Prod.fst hv
    have hv2 : v.2.1 = 0 := congrArg (fun q ↦ q.2.1) hv
    have hv3 : v.2.2.1 = 0 := congrArg (fun q ↦ q.2.2.1) hv
    have hvf : fderiv ℝ (fun p : E ↦ f₂ p.1 p.2.1 p.2.2.1 p.2.2.2) p₀ v = 0 :=
      congrArg (fun q ↦ q.2.2.2) hv
    have hv_eq : v = (0, 0, 0, v.2.2.2) :=
      Prod.ext hv1 (Prod.ext hv2 (Prod.ext hv3 rfl))
    have hdu₂ : fderiv ℝ (fun u₂' ↦ f₂ x₁₀ x₂₀ u₁₀ u₂') u₂₀ v.2.2.2 = 0 := by
      rw [hdu₂_eq.fderiv]
      change fderiv ℝ (fun p : E ↦ f₂ p.1 p.2.1 p.2.2.1 p.2.2.2) p₀ (0, 0, 0, v.2.2.2) = 0
      rw [← hv_eq, hvf]
    have hv4 : v.2.2.2 = 0 := hf₂_inj (by rw [hdu₂, map_zero])
    exact Prod.ext hv1 (Prod.ext hv2 (Prod.ext hv3 hv4))
  have hdH_surj : Function.Surjective (fderiv ℝ H p₀).toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hdH_inj
  let eH : E ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (fderiv ℝ H p₀).toLinearMap
      ⟨hdH_inj, hdH_surj⟩).toContinuousLinearEquiv
  obtain ⟨Φ_H, hΦ_eq, hsrc, hsub, hcds⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hH_cd hS_open hp₀_S (by simp)
      (e := eH) (ContinuousLinearMap.ext fun _ ↦ rfl)
  exact ⟨Φ_H, hsrc, hsub, fun p ↦ congrFun hΦ_eq p, hcds⟩

/-- Splits a `Fin (a + b) → ℝ` vector into its left `Fin a → ℝ` block. -/
noncomputable def splitLeft {a b : ℕ} : (Fin (a + b) → ℝ) →L[ℝ] (Fin a → ℝ) where
  toFun x i := x (Fin.castAdd b i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun i ↦ continuous_apply (Fin.castAdd b i)

/-- Splits a `Fin (a + b) → ℝ` vector into its right `Fin b → ℝ` block. -/
noncomputable def splitRight {a b : ℕ} : (Fin (a + b) → ℝ) →L[ℝ] (Fin b → ℝ) where
  toFun x j := x (Fin.natAdd a j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun j ↦ continuous_apply (Fin.natAdd a j)

/-- Concatenates `Fin a → ℝ` and `Fin b → ℝ` into `Fin (a + b) → ℝ` as a continuous linear map. -/
noncomputable def appendCLM {a b : ℕ} :
    ((Fin a → ℝ) × (Fin b → ℝ)) →L[ℝ] (Fin (a + b) → ℝ) where
  toFun p := Fin.append p.1 p.2
  map_add' p q := by
    ext i; refine Fin.addCases (fun j ↦ by simp) (fun j ↦ by simp) i
  map_smul' c p := by
    ext i; refine Fin.addCases (fun j ↦ by simp) (fun j ↦ by simp) i
  cont := continuous_pi fun i ↦
    Fin.addCases (fun j ↦ by
        simp only [Fin.append_left]
        exact (continuous_apply j).comp continuous_fst)
      (fun j ↦ by
        simp only [Fin.append_right]
        exact (continuous_apply j).comp continuous_snd) i

theorem append_split {a b : ℕ} (x : Fin (a + b) → ℝ) :
    Fin.append (splitLeft x) (splitRight x) = x := by
  ext i; refine Fin.addCases (fun j ↦ by simp [splitLeft]) (fun j ↦ by simp [splitRight]) i

theorem splitLeft_append {a b : ℕ} (x₁ : Fin a → ℝ) (x₂ : Fin b → ℝ) :
    splitLeft (Fin.append x₁ x₂) = x₁ := by
  ext i; simp [splitLeft]

theorem splitRight_append {a b : ℕ} (x₁ : Fin a → ℝ) (x₂ : Fin b → ℝ) :
    splitRight (Fin.append x₁ x₂) = x₂ := by
  ext j; simp [splitRight]

/-- Lifts a `StateForwardFlat` representation of the reduced plant `P_hat` (`x₁⁺ = f_hat(x₁, z)`)
back to the decomposed plant `P` (`x₁⁺ = f₁(x₁, x₂, u₁)`, `x₂⁺ = f₂(x₁, x₂, u₁, u₂)`) across
redundant-input elimination `Ψ(x₁, x₂, u₁) = (x₁, z, Q x₂)` and endogenous dynamic feedback. -/
theorem StateForwardFlat.lift_decomposed {n₁ m₂ m₁ μ : ℕ}
    (hm₂ : 0 < m₂) (hμ : μ ≤ m₂)
    (P : DiscretePlant (n₁ + m₂) (m₁ + m₂))
    {x₁₀ : Fin n₁ → ℝ} {x₂₀ : Fin m₂ → ℝ} {u₁₀ : Fin m₁ → ℝ} {u₂₀ : Fin m₂ → ℝ}
    (heq : IsEquilibrium P (Fin.append x₁₀ x₂₀) (Fin.append u₁₀ u₂₀))
    {U₁ : Set (Fin n₁ → ℝ)} {U₂ : Set (Fin m₂ → ℝ)}
    {V₁ : Set (Fin m₁ → ℝ)} {V₂ : Set (Fin m₂ → ℝ)}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    (hx₁₀ : x₁₀ ∈ U₁) (hx₂₀ : x₂₀ ∈ U₂) (hu₁₀ : u₁₀ ∈ V₁) (hu₂₀ : u₂₀ ∈ V₂)
    (hdom : ∀ x₁ ∈ U₁, ∀ x₂ ∈ U₂, ∀ u₁ ∈ V₁, ∀ u₂ ∈ V₂,
      (Fin.append x₁ x₂, Fin.append u₁ u₂) ∈ P.domain)
    {f₁ : (Fin n₁ → ℝ) → (Fin m₂ → ℝ) → (Fin m₁ → ℝ) → (Fin n₁ → ℝ)}
    {f₂ : (Fin n₁ → ℝ) → (Fin m₂ → ℝ) → (Fin m₁ → ℝ) → (Fin m₂ → ℝ) → (Fin m₂ → ℝ)}
    (hf_dec : ∀ x₁ ∈ U₁, ∀ x₂ ∈ U₂, ∀ u₁ ∈ V₁, ∀ u₂ ∈ V₂,
      P.f (Fin.append x₁ x₂) (Fin.append u₁ u₂) =
        Fin.append (f₁ x₁ x₂ u₁) (f₂ x₁ x₂ u₁ u₂))
    (hf₂_cd : ContDiffOn ℝ ∞
      (fun p : (Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ) × (Fin m₂ → ℝ) ↦
        f₂ p.1 p.2.1 p.2.2.1 p.2.2.2) (U₁ ×ˢ U₂ ×ˢ V₁ ×ˢ V₂))
    (hf₂_inj : Function.Injective (fderiv ℝ (fun u₂' ↦ f₂ x₁₀ x₂₀ u₁₀ u₂') u₂₀))
    (Q : (Fin m₂ → ℝ) →L[ℝ] (Fin μ → ℝ))
    (Ψ : OpenPartialHomeomorph ((Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ))
      ((Fin n₁ → ℝ) × (Fin (m₂ + m₁ - μ) → ℝ) × (Fin μ → ℝ)))
    (hΨ_src : (x₁₀, x₂₀, u₁₀) ∈ Ψ.source)
    (_hΨ_sub : Ψ.source ⊆ U₁ ×ˢ U₂ ×ˢ V₁)
    (hΨ_cds : ContDiffOn ℝ ∞ Ψ.symm Ψ.target)
    (hΨ_form : ∀ p ∈ Ψ.source, (Ψ p).1 = p.1 ∧ (Ψ p).2.2 = Q p.2.1)
    {W₁ : Set (Fin n₁ → ℝ)} {Wz : Set (Fin (m₂ + m₁ - μ) → ℝ)} {Wy : Set (Fin μ → ℝ)}
    (hW₁ : IsOpen W₁) (hWz : IsOpen Wz) (hWy : IsOpen Wy)
    (hW₁₀ : (Ψ (x₁₀, x₂₀, u₁₀)).1 ∈ W₁)
    (hWz₀ : (Ψ (x₁₀, x₂₀, u₁₀)).2.1 ∈ Wz)
    (hWy₀ : (Ψ (x₁₀, x₂₀, u₁₀)).2.2 ∈ Wy)
    (_hbox : W₁ ×ˢ (Wz ×ˢ Wy) ⊆ Ψ.target)
    (P_hat : DiscretePlant n₁ (m₂ + m₁ - μ))
    (hPhat_dom : W₁ ×ˢ Wz ⊆ P_hat.domain)
    (hconst_y : ∀ x₁ ∈ W₁, ∀ z ∈ Wz, ∀ y ∈ Wy,
      let q := Ψ.symm (x₁, z, y)
      f₁ q.1 q.2.1 q.2.2 = P_hat.f x₁ z)
    {R₂_hat : Fin (m₂ + m₁ - μ) → ℕ}
    (F_hat : StateForwardFlat P_hat x₁₀ (Ψ (x₁₀, x₂₀, u₁₀)).2.1 R₂_hat) :
    ∃ R₂ : Fin (m₁ + m₂) → ℕ,
      Nonempty (StateForwardFlat P (Fin.append x₁₀ x₂₀) (Fin.append u₁₀ u₂₀) R₂) := by
  let m_hat := m₂ + m₁ - μ
  have hm_eq : m_hat + μ = m₁ + m₂ := by omega
  let e_m : Fin (m_hat + μ) ≃ Fin (m₁ + m₂) := finCongr hm_eq
  let z₀ : Fin m_hat → ℝ := (Ψ (x₁₀, x₂₀, u₁₀)).2.1
  let y_tilde₀ : Fin μ → ℝ := Q x₂₀
  have hΨ₀_1 : (Ψ (x₁₀, x₂₀, u₁₀)).1 = x₁₀ := (hΨ_form _ hΨ_src).1
  have hΨ₀_22 : (Ψ (x₁₀, x₂₀, u₁₀)).2.2 = y_tilde₀ := (hΨ_form _ hΨ_src).2
  have hf₂₀ : f₂ x₁₀ x₂₀ u₁₀ u₂₀ = x₂₀ := by
    have h := ((isEquilibrium_iff P _ _).mp heq).2
    rw [hf_dec x₁₀ hx₁₀ x₂₀ hx₂₀ u₁₀ hu₁₀ u₂₀ hu₂₀] at h
    simpa [splitRight_append] using congrArg splitRight h
  -- Obtain the local `C^∞` diffeomorphism `Φ_H(x₁, x₂, u₁, u₂) = (x₁, x₂, u₁, f₂(x₁, x₂, u₁, u₂))`.
  obtain ⟨Φ_H, hH_src, hH_sub, hH_eq, hH_cds⟩ :=
    exists_f2_solver hU₁ hU₂ hV₁ hV₂ hx₁₀ hx₂₀ hu₁₀ hu₂₀ hf₂_cd hf₂_inj
  -- Define shifted orders `R₂ : Fin (m₁ + m₂) → ℕ`: `R₂_hat + 1` on `y_hat`, `1` on `y_tilde`.
  let R₂_aux : Fin (m_hat + μ) → ℕ :=
    Fin.addCases (fun j ↦ R₂_hat j + 1) (fun _ ↦ 1)
  let R₂ : Fin (m₁ + m₂) → ℕ := fun k ↦ R₂_aux (e_m.symm k)
  have hR₂_hat_eq : ∀ j : Fin m_hat, R₂ (e_m (Fin.castAdd μ j)) = R₂_hat j + 1 := fun j ↦ by
    simp [R₂, R₂_aux]
  have hR₂_tilde_eq : ∀ j : Fin μ, R₂ (e_m (Fin.natAdd m_hat j)) = 1 := fun j ↦ by
    simp [R₂, R₂_aux]
  -- Continuous linear projections from `ShiftJet (m₁ + m₂) 0 (R₂ - 1)` to `y_hat` and `y_tilde`.
  let proj_hat_u : ShiftJet (m₁ + m₂) (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ) - 1) →L[ℝ]
      ShiftJet m_hat (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂_hat j : ℤ)) :=
    { toFun := fun w idx ↦ w ⟨e_m (Fin.castAdd μ idx.1), idx.2.1,
        ⟨idx.2.2.1, by
          dsimp only; rw [hR₂_hat_eq]
          have h2 : idx.2.1 ≤ (R₂_hat idx.1 : ℤ) := idx.2.2.2
          push_cast; omega⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_pi fun idx ↦ continuous_apply _ }
  let proj_hat_x : ShiftJet (m₁ + m₂) (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ) - 1) →L[ℝ]
      ShiftJet m_hat (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂_hat j : ℤ) - 1) :=
    (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega)).comp proj_hat_u
  let proj_tilde_0 : ShiftJet (m₁ + m₂) (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ) - 1) →L[ℝ]
      (Fin μ → ℝ) :=
    { toFun := fun w j ↦ w ⟨e_m (Fin.natAdd m_hat j), 0,
        ⟨le_rfl, by dsimp only; rw [hR₂_tilde_eq]; norm_num⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_pi fun j ↦ continuous_apply _ }
  let proj_fx := shiftJetProj (m := m₁ + m₂) (A := fun _ ↦ (0 : ℤ)) (B := fun k ↦ (R₂ k : ℤ))
    (A' := fun _ ↦ (0 : ℤ)) (B' := fun k ↦ (R₂ k : ℤ) - 1) (fun _ ↦ le_rfl) (fun k ↦ by omega)
  let step_fx := (shiftJetStep (m := m₁ + m₂) (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ) - 1)).comp
    (shiftJetProj (m := m₁ + m₂) (A := fun _ ↦ (0 : ℤ)) (B := fun k ↦ (R₂ k : ℤ))
      (A' := fun _ ↦ (0 : ℤ)) (B' := fun k ↦ ((R₂ k : ℤ) - 1) + 1)
      (fun _ ↦ le_rfl) (fun k ↦ by omega))
  -- Shrink state/input neighborhoods around `(x₁₀, x₂₀, u₁₀, u₂₀)` so everything stays inside
  -- `Φ_H.source`, `Ψ.source`, `W₁ ×ˢ Wz ×ˢ Wy`, `F_hat.stateNbhd ×ˢ F_hat.inputNbhd`.
  let G_xu : Set ((Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ) × (Fin m₂ → ℝ)) :=
    Φ_H.source ∩
      (fun p ↦ (p.1, p.2.1, p.2.2.1)) ⁻¹'
        (Ψ.source ∩ Ψ ⁻¹' ((W₁ ∩ F_hat.stateNbhd) ×ˢ ((Wz ∩ F_hat.inputNbhd) ×ˢ Wy)))
  have hG_open : IsOpen G_xu := by
    have h1 : IsOpen (Ψ.source ∩
        Ψ ⁻¹' ((W₁ ∩ F_hat.stateNbhd) ×ˢ ((Wz ∩ F_hat.inputNbhd) ×ˢ Wy))) :=
      Ψ.continuousOn_toFun.isOpen_inter_preimage Ψ.open_source
        ((hW₁.inter F_hat.isOpen_stateNbhd).prod
          ((hWz.inter F_hat.isOpen_inputNbhd).prod hWy))
    have hproj_cont : Continuous
        (fun p : (Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ) × (Fin m₂ → ℝ) ↦
          (p.1, p.2.1, p.2.2.1)) :=
      continuous_fst.prodMk
        ((continuous_fst.comp continuous_snd).prodMk
          (continuous_fst.comp (continuous_snd.comp continuous_snd)))
    exact Φ_H.open_source.inter (h1.preimage hproj_cont)
  have hG_mem : (x₁₀, x₂₀, u₁₀, u₂₀) ∈ G_xu := by
    refine ⟨hH_src, hΨ_src, ?_, ?_, hWy₀⟩
    · exact ⟨hW₁₀, hΨ₀_1.symm ▸ F_hat.x₀_mem_stateNbhd⟩
    · exact ⟨hWz₀, F_hat.u₀_mem_inputNbhd⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hG_open (x₁₀, x₂₀, u₁₀, u₂₀) hG_mem
  let B₁ := Metric.ball x₁₀ r
  let B₂ := Metric.ball x₂₀ r
  let B_u₁ := Metric.ball u₁₀ r
  let B_u₂ := Metric.ball u₂₀ r
  have hB_sub : ∀ a ∈ B₁, ∀ b ∈ B₂, ∀ c ∈ B_u₁, ∀ d ∈ B_u₂, (a, b, c, d) ∈ G_xu :=
    fun a ha b hb c hc d hd ↦ hball (by
      rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
      exact max_lt (Metric.mem_ball.mp ha)
        (max_lt (Metric.mem_ball.mp hb) (max_lt (Metric.mem_ball.mp hc) (Metric.mem_ball.mp hd))))
  let stateNbhd : Set (Fin (n₁ + m₂) → ℝ) :=
    splitLeft ⁻¹' B₁ ∩ splitRight ⁻¹' B₂
  let inputNbhd : Set (Fin (m₁ + m₂) → ℝ) :=
    splitLeft ⁻¹' B_u₁ ∩ splitRight ⁻¹' B_u₂
  have hstate_open : IsOpen stateNbhd :=
    (Metric.isOpen_ball.preimage splitLeft.continuous).inter
      (Metric.isOpen_ball.preimage splitRight.continuous)
  have hinput_open : IsOpen inputNbhd :=
    (Metric.isOpen_ball.preimage splitLeft.continuous).inter
      (Metric.isOpen_ball.preimage splitRight.continuous)
  -- Define `triple w = (F_hat.Fx (proj_hat_x w), F_hat.Fu (proj_hat_u w), proj_tilde_0 w)`.
  let triple : ShiftJet (m₁ + m₂) (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ) - 1) →
      (Fin n₁ → ℝ) × (Fin m_hat → ℝ) × (Fin μ → ℝ) :=
    fun w ↦ (F_hat.Fx (proj_hat_x w), F_hat.Fu (proj_hat_u w), proj_tilde_0 w)
  let Z_good : Set ((Fin n₁ → ℝ) × (Fin m_hat → ℝ) × (Fin μ → ℝ)) :=
    (W₁ ×ˢ (Wz ×ˢ Wy)) ∩ (Ψ.target ∩ Ψ.symm ⁻¹' (B₁ ×ˢ B₂ ×ˢ B_u₁))
  have hZ_open : IsOpen Z_good :=
    (hW₁.prod (hWz.prod hWy)).inter
      (Ψ.continuousOn_invFun.isOpen_inter_preimage Ψ.open_target
        (Metric.isOpen_ball.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)))
  let fxNbhd : Set (ShiftJet (m₁ + m₂) (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ) - 1)) :=
    proj_hat_u ⁻¹' F_hat.flatNbhd ∩ triple ⁻¹' Z_good
  have htriple_cont : ContinuousOn triple (proj_hat_u ⁻¹' F_hat.flatNbhd) :=
    ((F_hat.contDiffOn_Fx.continuousOn.comp proj_hat_x.continuous.continuousOn
      (fun w hw ↦ (F_hat.flatNbhd_compat _ hw).1)).prodMk
      ((F_hat.contDiffOn_Fu.continuousOn.comp proj_hat_u.continuous.continuousOn
        (fun _ hw ↦ hw)).prodMk proj_tilde_0.continuous.continuousOn))
  have hfx_open : IsOpen fxNbhd :=
    htriple_cont.isOpen_inter_preimage
      (F_hat.isOpen_flatNbhd.preimage proj_hat_u.continuous) hZ_open
  let q_fx : ShiftJet (m₁ + m₂) (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ) - 1) →
      (Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ) :=
    fun w ↦ Ψ.symm (triple w)
  let H_arg : ShiftJet (m₁ + m₂) (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ)) →
      (Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ) × (Fin m₂ → ℝ) :=
    fun w ↦
      let q := q_fx (proj_fx w)
      let q_next := q_fx (step_fx w)
      (q.1, q.2.1, q.2.2, q_next.2.1)
  let H_good : Set ((Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ) × (Fin m₂ → ℝ)) :=
    Φ_H.target ∩ Φ_H.symm ⁻¹' (B₁ ×ˢ B₂ ×ˢ B_u₁ ×ˢ B_u₂)
  have hH_good_open : IsOpen H_good :=
    Φ_H.continuousOn_invFun.isOpen_inter_preimage Φ_H.open_target
      (Metric.isOpen_ball.prod (Metric.isOpen_ball.prod
        (Metric.isOpen_ball.prod Metric.isOpen_ball)))
  let flatNbhd : Set (ShiftJet (m₁ + m₂) (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ))) :=
    (proj_fx ⁻¹' fxNbhd ∩ step_fx ⁻¹' fxNbhd) ∩ H_arg ⁻¹' H_good
  have hq_fx_cd : ContDiffOn ℝ ∞ q_fx fxNbhd := by
    have htr_cd : ContDiffOn ℝ ∞ triple fxNbhd :=
      ((F_hat.contDiffOn_Fx.comp proj_hat_x.contDiff.contDiffOn
        (fun w (hw : w ∈ fxNbhd) ↦ (F_hat.flatNbhd_compat _ hw.1).1)).prodMk
        ((F_hat.contDiffOn_Fu.comp proj_hat_u.contDiff.contDiffOn
          (fun _ (hw : _ ∈ fxNbhd) ↦ hw.1)).prodMk proj_tilde_0.contDiff.contDiffOn))
    exact hΨ_cds.comp htr_cd (fun w (hw : w ∈ fxNbhd) ↦ hw.2.2.1)
  have hH_arg_cd : ContDiffOn ℝ ∞ H_arg (proj_fx ⁻¹' fxNbhd ∩ step_fx ⁻¹' fxNbhd) := by
    have hq1 : ContDiffOn ℝ ∞ (fun w ↦ q_fx (proj_fx w))
        (proj_fx ⁻¹' fxNbhd ∩ step_fx ⁻¹' fxNbhd) :=
      hq_fx_cd.comp proj_fx.contDiff.contDiffOn (fun _ hw ↦ hw.1)
    have hq2 : ContDiffOn ℝ ∞ (fun w ↦ q_fx (step_fx w))
        (proj_fx ⁻¹' fxNbhd ∩ step_fx ⁻¹' fxNbhd) :=
      hq_fx_cd.comp step_fx.contDiff.contDiffOn (fun _ hw ↦ hw.2)
    exact (contDiff_fst.comp_contDiffOn hq1).prodMk
      (((contDiff_fst.comp contDiff_snd).comp_contDiffOn hq1).prodMk
        (((contDiff_snd.comp contDiff_snd).comp_contDiffOn hq1).prodMk
          ((contDiff_fst.comp contDiff_snd).comp_contDiffOn hq2)))
  have hflat_open : IsOpen flatNbhd :=
    hH_arg_cd.continuousOn.isOpen_inter_preimage
      ((hfx_open.preimage proj_fx.continuous).inter (hfx_open.preimage step_fx.continuous))
      hH_good_open
  -- Define `φ`, `Fx`, `Fu`.
  let φ : (Fin (n₁ + m₂) → ℝ) → (Fin (m₁ + m₂) → ℝ) :=
    fun x k ↦ Fin.append (F_hat.φ (splitLeft x)) (Q (splitRight x)) (e_m.symm k)
  let Fx : ShiftJet (m₁ + m₂) (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ) - 1) →
      (Fin (n₁ + m₂) → ℝ) :=
    fun w ↦ Fin.append (q_fx w).1 (q_fx w).2.1
  let Fu : ShiftJet (m₁ + m₂) (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ)) →
      (Fin (m₁ + m₂) → ℝ) :=
    fun w ↦ Fin.append (q_fx (proj_fx w)).2.2 (Φ_H.symm (H_arg w)).2.2.2
  -- Verify `ContDiffOn` for `φ`, `Fx`, `Fu`.
  have hcd_φ : ContDiffOn ℝ ∞ φ stateNbhd := by
    let e_m_clm : (Fin (m_hat + μ) → ℝ) →L[ℝ] (Fin (m₁ + m₂) → ℝ) :=
      { toFun := fun v k ↦ v (e_m.symm k)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := continuous_pi fun k ↦ continuous_apply (e_m.symm k) }
    have h1 : ContDiffOn ℝ ∞ (fun x ↦ F_hat.φ (splitLeft x)) stateNbhd :=
      F_hat.contDiffOn_φ.comp splitLeft.contDiff.contDiffOn (fun x (hx : x ∈ stateNbhd) ↦ by
        have hm := hB_sub (splitLeft x) hx.1 x₂₀ (Metric.mem_ball_self hr) u₁₀
          (Metric.mem_ball_self hr) u₂₀ (Metric.mem_ball_self hr)
        have h1 : (Ψ (splitLeft x, x₂₀, u₁₀)).1 = splitLeft x := (hΨ_form _ hm.2.1).1
        rw [← h1]; exact hm.2.2.1.2)
    have h2 : ContDiffOn ℝ ∞ (fun x ↦ Q (splitRight x)) stateNbhd :=
      (Q.comp splitRight).contDiff.contDiffOn
    exact (e_m_clm.comp appendCLM).contDiff.comp_contDiffOn (h1.prodMk h2)
  have hcd_Fx : ContDiffOn ℝ ∞ Fx fxNbhd :=
    appendCLM.contDiff.comp_contDiffOn
      ((contDiff_fst.comp_contDiffOn hq_fx_cd).prodMk
        ((contDiff_fst.comp contDiff_snd).comp_contDiffOn hq_fx_cd))
  have hcd_Fu : ContDiffOn ℝ ∞ Fu flatNbhd := by
    have hu1_cd : ContDiffOn ℝ ∞ (fun w ↦ (q_fx (proj_fx w)).2.2) flatNbhd :=
      (contDiff_snd.comp contDiff_snd).comp_contDiffOn
        (hq_fx_cd.comp proj_fx.contDiff.contDiffOn (fun _ (hw : _ ∈ flatNbhd) ↦ hw.1.1))
    have hu2_cd : ContDiffOn ℝ ∞ (fun w ↦ (Φ_H.symm (H_arg w)).2.2.2) flatNbhd :=
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).comp_contDiffOn
        (hH_cds.comp (hH_arg_cd.mono Set.inter_subset_left) (fun _ (hw : _ ∈ flatNbhd) ↦ hw.2.1))
    exact appendCLM.contDiff.comp_contDiffOn (hu1_cd.prodMk hu2_cd)
  -- Helper lemmas relating `proj_hat_u`, `proj_hat_x`, `proj_tilde_0` on `trajJet`.
  have hproj_hat_u_traj : ∀ (y : ℤ → Fin (m₁ + m₂) → ℝ) (t : ℤ),
      proj_hat_u (trajJet y (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ) - 1) t) =
        trajJet (fun s j ↦ y s (e_m (Fin.castAdd μ j)))
          (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂_hat j : ℤ)) t := fun _ _ ↦ by
    ext idx; simp [proj_hat_u, trajJet_apply]
  have hproj_hat_x_traj : ∀ (y : ℤ → Fin (m₁ + m₂) → ℝ) (t : ℤ),
      proj_hat_x (trajJet y (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ) - 1) t) =
        trajJet (fun s j ↦ y s (e_m (Fin.castAdd μ j)))
          (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂_hat j : ℤ) - 1) t := fun _ _ ↦ by
    ext ⟨j, s, hs⟩; simp [proj_hat_x, proj_hat_u, trajJet_apply]
  have hproj_tilde_traj : ∀ (y : ℤ → Fin (m₁ + m₂) → ℝ) (t : ℤ),
      proj_tilde_0 (trajJet y (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ) - 1) t) =
        fun j ↦ y t (e_m (Fin.natAdd m_hat j)) := fun y t ↦ by
    ext j; simp [proj_tilde_0, trajJet_apply]
  have hsup_le : ((Finset.univ.sup R₂_hat : ℕ) : ℤ) ≤ ((Finset.univ.sup R₂ : ℕ) : ℤ) - 1 := by
    have h1 : 1 ≤ Finset.univ.sup R₂ := by
      let k₀ : Fin (m₁ + m₂) := ⟨0, by omega⟩
      have hk : 1 ≤ R₂ k₀ := by
        dsimp only [R₂]
        refine Fin.addCases (motive := fun k ↦ 1 ≤ R₂_aux k)
          (fun _ ↦ by simp [R₂_aux]) (fun _ ↦ by simp [R₂_aux]) (e_m.symm k₀)
      exact le_trans hk (Finset.le_sup (f := R₂) (Finset.mem_univ k₀))
    have h2 : Finset.univ.sup R₂_hat + 1 ≤ Finset.univ.sup R₂ := by
      by_cases h0 : m_hat = 0
      · have : Finset.univ.sup R₂_hat = 0 :=
          Nat.eq_zero_of_le_zero (Finset.sup_le fun j _ ↦ False.elim (by have := j.isLt; omega))
        omega
      · have hne : (Finset.univ : Finset (Fin m_hat)).Nonempty :=
          ⟨⟨0, Nat.pos_of_ne_zero h0⟩, Finset.mem_univ _⟩
        obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup _ hne R₂_hat
        rw [hj₀, ← hR₂_hat_eq j₀]
        exact Finset.le_sup (f := R₂) (Finset.mem_univ _)
    omega
  refine ⟨R₂, ⟨{
    stateNbhd := stateNbhd
    inputNbhd := inputNbhd
    fxNbhd := fxNbhd
    flatNbhd := flatNbhd
    isOpen_stateNbhd := hstate_open
    isOpen_inputNbhd := hinput_open
    isOpen_fxNbhd := hfx_open
    isOpen_flatNbhd := hflat_open
    x₀_mem_stateNbhd := ⟨by simp [splitLeft_append, B₁, hr], by simp [splitRight_append, B₂, hr]⟩
    u₀_mem_inputNbhd :=
      ⟨by simp [splitLeft_append, B_u₁, hr], by simp [splitRight_append, B_u₂, hr]⟩
    nbhd_subset_domain := fun p hp ↦ by
      have hm := hB_sub (splitLeft p.1) hp.1.1 (splitRight p.1) hp.1.2
        (splitLeft p.2) hp.2.1 (splitRight p.2) hp.2.2
      have hsub := hH_sub hm.1
      have h := hdom _ hsub.1 _ hsub.2.1 _ hsub.2.2.1 _ hsub.2.2.2
      rwa [append_split, append_split] at h
    φ := φ
    Fx := Fx
    Fu := Fu
    contDiffOn_φ := hcd_φ
    contDiffOn_Fx := hcd_Fx
    contDiffOn_Fu := hcd_Fu
    flatNbhd_compat := fun w hw ↦ ⟨hw.1.1, by
      refine ⟨?_, ?_⟩
      · change splitLeft (Fu w) ∈ B_u₁
        simp only [Fu, splitLeft_append]; exact hw.1.1.2.2.2.2.2
      · change splitRight (Fu w) ∈ B_u₂
        simp only [Fu, splitRight_append]; exact hw.2.2.2.2.2⟩
    Fx_mem_stateNbhd := fun w hw ↦ by
      refine ⟨?_, ?_⟩
      · change splitLeft (Fx w) ∈ B₁
        simp only [Fx, splitLeft_append]; exact hw.2.2.2.1
      · change splitRight (Fx w) ∈ B₂
        simp only [Fx, splitRight_append]; exact hw.2.2.2.2.1
    eq_consistent := by
      obtain ⟨hjet, hFx0, hFu0⟩ := F_hat.eq_consistent
      let y₀ := φ (Fin.append x₁₀ x₂₀)
      let y₀_jet := trajJet (fun _ ↦ y₀) (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ)) 0
      have hy0_hat : (fun _ : ℤ ↦ fun j : Fin m_hat ↦ y₀ (e_m (Fin.castAdd μ j))) =
          fun _ ↦ F_hat.φ x₁₀ := by
        ext t j; dsimp only [y₀, φ]; rw [e_m.symm_apply_apply, Fin.append_left, splitLeft_append]
      have hy0_tilde : (fun j : Fin μ ↦ y₀ (e_m (Fin.natAdd m_hat j))) = y_tilde₀ := by
        ext j; dsimp only [y₀, φ, y_tilde₀]
        rw [e_m.symm_apply_apply, Fin.append_right, splitRight_append]
      have hproj_eq : proj_fx y₀_jet =
          trajJet (fun _ ↦ y₀) (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ) - 1) 0 :=
        shiftJetProj_trajJet _ _ _ 0
      have hstep_eq : step_fx y₀_jet =
          trajJet (fun _ ↦ y₀) (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ) - 1) 0 := by
        dsimp only [step_fx]
        rw [ContinuousLinearMap.comp_apply, shiftJetProj_trajJet, shiftJetStep_trajJet]
        exact trajJet_const_eq y₀ _ _ 1 0
      have htr0 : triple (proj_fx y₀_jet) = Ψ (x₁₀, x₂₀, u₁₀) := by
        dsimp only [triple]
        rw [hproj_eq, hproj_hat_u_traj, hproj_hat_x_traj, hproj_tilde_traj,
          hy0_hat, hy0_tilde]
        have hFx0' : F_hat.Fx (trajJet (fun _ ↦ F_hat.φ x₁₀)
            (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂_hat j : ℤ) - 1) 0) = x₁₀ := by
          simpa [shiftJetProj_trajJet] using hFx0
        rw [hFx0', hFu0]
        exact Prod.ext hΨ₀_1.symm (Prod.ext rfl hΨ₀_22.symm)
      have hq0 : q_fx (proj_fx y₀_jet) = (x₁₀, x₂₀, u₁₀) := by
        dsimp only [q_fx]; rw [htr0, Ψ.left_inv hΨ_src]
      have hfx0 : proj_fx y₀_jet ∈ fxNbhd := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · change proj_hat_u (proj_fx y₀_jet) ∈ F_hat.flatNbhd
          rw [hproj_eq, hproj_hat_u_traj, hy0_hat]; exact hjet
        · rw [htr0]; exact ⟨hW₁₀, hWz₀, hWy₀⟩
        · rw [htr0]; exact Ψ.map_source hΨ_src
        · change q_fx (proj_fx y₀_jet) ∈ B₁ ×ˢ B₂ ×ˢ B_u₁
          rw [hq0]
          exact ⟨Metric.mem_ball_self hr, Metric.mem_ball_self hr, Metric.mem_ball_self hr⟩
      have hHarg0 : H_arg y₀_jet = Φ_H (x₁₀, x₂₀, u₁₀, u₂₀) := by
        dsimp only [H_arg]
        rw [hstep_eq, ← hproj_eq, hq0, hH_eq, hf₂₀]
      have hfx0_step : step_fx y₀_jet ∈ fxNbhd := by
        rw [hstep_eq, ← hproj_eq]; exact hfx0
      refine ⟨⟨⟨hfx0, hfx0_step⟩, ?_, ?_⟩, ?_, ?_⟩
      · rw [hHarg0]; exact Φ_H.map_source hH_src
      · rw [Set.mem_preimage, hHarg0, Φ_H.left_inv hH_src]
        exact ⟨Metric.mem_ball_self hr, Metric.mem_ball_self hr,
          Metric.mem_ball_self hr, Metric.mem_ball_self hr⟩
      · change Fin.append (q_fx (proj_fx y₀_jet)).1 (q_fx (proj_fx y₀_jet)).2.1 =
          Fin.append x₁₀ x₂₀
        rw [hq0]
      · change Fin.append (q_fx (proj_fx y₀_jet)).2.2 (Φ_H.symm (H_arg y₀_jet)).2.2.2 =
          Fin.append u₁₀ u₂₀
        rw [hq0, hHarg0, Φ_H.left_inv hH_src]
    traj_to_flat_Fx := fun t₀ x u htraj _ hnbhd ↦ by
      let x₁ : ℤ → Fin n₁ → ℝ := fun t ↦ splitLeft (x t)
      let x₂ : ℤ → Fin m₂ → ℝ := fun t ↦ splitRight (x t)
      let u₁ : ℤ → Fin m₁ → ℝ := fun t ↦ splitLeft (u t)
      let u₂ : ℤ → Fin m₂ → ℝ := fun t ↦ splitRight (u t)
      let z : ℤ → Fin m_hat → ℝ := fun t ↦ (Ψ (x₁ t, x₂ t, u₁ t)).2.1
      have htraj_hat : ∀ t : ℤ, t₀ ≤ t → t ≤ t₀ + ((Finset.univ.sup R₂_hat : ℕ) : ℤ) →
          (x₁ t, z t) ∈ P_hat.domain ∧ x₁ (t + 1) = P_hat.f (x₁ t) (z t) := fun t ht1 ht2 ↦ by
        have ht2' : t ≤ t₀ + (((Finset.univ.sup R₂ : ℕ) : ℤ) - 1) := by omega
        have hm := hB_sub (x₁ t) (hnbhd t ht1 ht2').1.1 (x₂ t) (hnbhd t ht1 ht2').1.2
          (u₁ t) (hnbhd t ht1 ht2').2.1 (u₂ t) (hnbhd t ht1 ht2').2.2
        have hΨ_t : (x₁ t, x₂ t, u₁ t) ∈ Ψ.source := hm.2.1
        have hΨ_1 : (Ψ (x₁ t, x₂ t, u₁ t)).1 = x₁ t := (hΨ_form _ hΨ_t).1
        have hW : x₁ t ∈ W₁ ∧ z t ∈ Wz ∧ (Ψ (x₁ t, x₂ t, u₁ t)).2.2 ∈ Wy :=
          ⟨hΨ_1 ▸ hm.2.2.1.1, hm.2.2.2.1.1, hm.2.2.2.2⟩
        refine ⟨hPhat_dom ⟨hW.1, hW.2.1⟩, ?_⟩
        have hsub := hH_sub hm.1
        have hdyn := (htraj t ht1 ht2').2
        rw [← append_split (x t), ← append_split (u t),
          hf_dec _ hsub.1 _ hsub.2.1 _ hsub.2.2.1 _ hsub.2.2.2] at hdyn
        have hx1_next : x₁ (t + 1) = f₁ (x₁ t) (x₂ t) (u₁ t) := by
          dsimp only [x₁]; rw [hdyn, splitLeft_append]
        rw [hx1_next]
        have hc := hconst_y (x₁ t) hW.1 (z t) hW.2.1 (Ψ (x₁ t, x₂ t, u₁ t)).2.2 hW.2.2
        have hinv : Ψ.symm (x₁ t, z t, (Ψ (x₁ t, x₂ t, u₁ t)).2.2) = (x₁ t, x₂ t, u₁ t) := by
          have heqΨ : (x₁ t, z t, (Ψ (x₁ t, x₂ t, u₁ t)).2.2) = Ψ (x₁ t, x₂ t, u₁ t) :=
            Prod.ext hΨ_1.symm rfl
          rw [heqΨ, Ψ.left_inv hΨ_t]
        simpa [hinv] using hc
      have hnbhd_hat : ∀ t : ℤ, t₀ ≤ t → t ≤ t₀ + ((Finset.univ.sup R₂_hat : ℕ) : ℤ) →
          x₁ t ∈ F_hat.stateNbhd ∧ z t ∈ F_hat.inputNbhd := fun t ht1 ht2 ↦ by
        have ht2' : t ≤ t₀ + (((Finset.univ.sup R₂ : ℕ) : ℤ) - 1) := by omega
        have hm := hB_sub (x₁ t) (hnbhd t ht1 ht2').1.1 (x₂ t) (hnbhd t ht1 ht2').1.2
          (u₁ t) (hnbhd t ht1 ht2').2.1 (u₂ t) (hnbhd t ht1 ht2').2.2
        have hΨ_1 : (Ψ (x₁ t, x₂ t, u₁ t)).1 = x₁ t := (hΨ_form _ hm.2.1).1
        exact ⟨hΨ_1 ▸ hm.2.2.1.2, hm.2.2.2.1.2⟩
      obtain ⟨hflat_hat, hFx_hat, hFu_hat⟩ := F_hat.traj_to_flat t₀ x₁ z htraj_hat hnbhd_hat
      have h0 := hnbhd t₀ le_rfl (by omega)
      have hm0 := hB_sub (x₁ t₀) h0.1.1 (x₂ t₀) h0.1.2 (u₁ t₀) h0.2.1 (u₂ t₀) h0.2.2
      have hΨ0 := hm0.2.1
      have hy_hat_eq : (fun s j ↦ φ (x s) (e_m (Fin.castAdd μ j))) = fun s ↦ F_hat.φ (x₁ s) := by
        ext s j; dsimp only [φ, x₁]; rw [e_m.symm_apply_apply, Fin.append_left]
      have hy_tilde_eq : (fun j ↦ φ (x t₀) (e_m (Fin.natAdd m_hat j))) = Q (x₂ t₀) := by
        ext j; dsimp only [φ, x₂]; rw [e_m.symm_apply_apply, Fin.append_right]
      have htr : triple (trajJet (fun t ↦ φ (x t)) (fun _ ↦ (0 : ℤ))
          (fun k ↦ (R₂ k : ℤ) - 1) t₀) = Ψ (x₁ t₀, x₂ t₀, u₁ t₀) := by
        dsimp only [triple]
        rw [hproj_hat_u_traj, hproj_hat_x_traj, hproj_tilde_traj, hy_hat_eq, hy_tilde_eq,
          hFx_hat, hFu_hat]
        exact Prod.ext (hΨ_form _ hΨ0).1.symm (Prod.ext rfl (hΨ_form _ hΨ0).2.symm)
      have hq : q_fx (trajJet (fun t ↦ φ (x t)) (fun _ ↦ (0 : ℤ))
          (fun k ↦ (R₂ k : ℤ) - 1) t₀) = (x₁ t₀, x₂ t₀, u₁ t₀) := by
        dsimp only [q_fx]; rw [htr, Ψ.left_inv hΨ0]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [Set.mem_preimage, hproj_hat_u_traj, hy_hat_eq]; exact hflat_hat
      · rw [htr]; exact ⟨hm0.2.2.1.1, hm0.2.2.2.1.1, hm0.2.2.2.2⟩
      · rw [htr]; exact Ψ.map_source hΨ0
      · change q_fx _ ∈ B₁ ×ˢ B₂ ×ˢ B_u₁
        rw [hq]; exact ⟨h0.1.1, h0.1.2, h0.2.1⟩
      · change Fin.append (q_fx _).1 (q_fx _).2.1 = x t₀
        rw [hq]; exact append_split (x t₀)
    traj_to_flat := fun t₀ x u htraj hnbhd ↦ by
      -- Apply `traj_to_flat_Fx` logic at both `t₀` and `t₀ + 1`!
      have hfx_at : ∀ s : ℤ, (s = t₀ ∨ s = t₀ + 1) →
          let w_fx := trajJet (fun t ↦ φ (x t)) (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ) - 1) s
          w_fx ∈ fxNbhd ∧ q_fx w_fx = (splitLeft (x s), splitRight (x s), splitLeft (u s)) := by
        intro s hs
        let x₁ : ℤ → Fin n₁ → ℝ := fun t ↦ splitLeft (x t)
        let x₂ : ℤ → Fin m₂ → ℝ := fun t ↦ splitRight (x t)
        let u₁ : ℤ → Fin m₁ → ℝ := fun t ↦ splitLeft (u t)
        let z : ℤ → Fin m_hat → ℝ := fun t ↦ (Ψ (x₁ t, x₂ t, u₁ t)).2.1
        have htraj_hat : ∀ t : ℤ, s ≤ t → t ≤ s + ((Finset.univ.sup R₂_hat : ℕ) : ℤ) →
            (x₁ t, z t) ∈ P_hat.domain ∧ x₁ (t + 1) = P_hat.f (x₁ t) (z t) := fun t ht1 ht2 ↦ by
          have ht1' : t₀ ≤ t := by rcases hs with rfl | rfl <;> omega
          have ht2' : t ≤ t₀ + ((Finset.univ.sup R₂ : ℕ) : ℤ) := by
            rcases hs with rfl | rfl <;> omega
          have hm := hB_sub (x₁ t) (hnbhd t ht1' ht2').1.1 (x₂ t) (hnbhd t ht1' ht2').1.2
            (u₁ t) (hnbhd t ht1' ht2').2.1 (splitRight (u t)) (hnbhd t ht1' ht2').2.2
          have hΨ_t : (x₁ t, x₂ t, u₁ t) ∈ Ψ.source := hm.2.1
          have hΨ_1 : (Ψ (x₁ t, x₂ t, u₁ t)).1 = x₁ t := (hΨ_form _ hΨ_t).1
          have hW : x₁ t ∈ W₁ ∧ z t ∈ Wz ∧ (Ψ (x₁ t, x₂ t, u₁ t)).2.2 ∈ Wy :=
            ⟨hΨ_1 ▸ hm.2.2.1.1, hm.2.2.2.1.1, hm.2.2.2.2⟩
          refine ⟨hPhat_dom ⟨hW.1, hW.2.1⟩, ?_⟩
          have hsub := hH_sub hm.1
          have hdyn := (htraj t ht1' ht2').2
          rw [← append_split (x t), ← append_split (u t),
            hf_dec _ hsub.1 _ hsub.2.1 _ hsub.2.2.1 _ hsub.2.2.2] at hdyn
          have hx1_next : x₁ (t + 1) = f₁ (x₁ t) (x₂ t) (u₁ t) := by
            dsimp only [x₁]; rw [hdyn, splitLeft_append]
          rw [hx1_next]
          have hc := hconst_y (x₁ t) hW.1 (z t) hW.2.1 (Ψ (x₁ t, x₂ t, u₁ t)).2.2 hW.2.2
          have hinv : Ψ.symm (x₁ t, z t, (Ψ (x₁ t, x₂ t, u₁ t)).2.2) = (x₁ t, x₂ t, u₁ t) := by
            have heqΨ : (x₁ t, z t, (Ψ (x₁ t, x₂ t, u₁ t)).2.2) = Ψ (x₁ t, x₂ t, u₁ t) :=
              Prod.ext hΨ_1.symm rfl
            rw [heqΨ, Ψ.left_inv hΨ_t]
          simpa [hinv] using hc
        have hnbhd_hat : ∀ t : ℤ, s ≤ t → t ≤ s + ((Finset.univ.sup R₂_hat : ℕ) : ℤ) →
            x₁ t ∈ F_hat.stateNbhd ∧ z t ∈ F_hat.inputNbhd := fun t ht1 ht2 ↦ by
          have ht1' : t₀ ≤ t := by rcases hs with rfl | rfl <;> omega
          have ht2' : t ≤ t₀ + ((Finset.univ.sup R₂ : ℕ) : ℤ) := by
            rcases hs with rfl | rfl <;> omega
          have hm := hB_sub (x₁ t) (hnbhd t ht1' ht2').1.1 (x₂ t) (hnbhd t ht1' ht2').1.2
            (u₁ t) (hnbhd t ht1' ht2').2.1 (splitRight (u t)) (hnbhd t ht1' ht2').2.2
          have hΨ_1 : (Ψ (x₁ t, x₂ t, u₁ t)).1 = x₁ t := (hΨ_form _ hm.2.1).1
          exact ⟨hΨ_1 ▸ hm.2.2.1.2, hm.2.2.2.1.2⟩
        obtain ⟨hflat_hat, hFx_hat, hFu_hat⟩ := F_hat.traj_to_flat s x₁ z htraj_hat hnbhd_hat
        have hs_in : t₀ ≤ s ∧ s ≤ t₀ + ((Finset.univ.sup R₂ : ℕ) : ℤ) := by
          rcases hs with rfl | rfl <;> omega
        have h0 := hnbhd s hs_in.1 hs_in.2
        have hm0 := hB_sub (x₁ s) h0.1.1 (x₂ s) h0.1.2 (u₁ s) h0.2.1 (splitRight (u s)) h0.2.2
        have hΨ0 := hm0.2.1
        have hy_hat_eq : (fun t j ↦ φ (x t) (e_m (Fin.castAdd μ j))) =
            fun t ↦ F_hat.φ (x₁ t) := by
          ext t j; dsimp only [φ, x₁]; rw [e_m.symm_apply_apply, Fin.append_left]
        have hy_tilde_eq : (fun j ↦ φ (x s) (e_m (Fin.natAdd m_hat j))) = Q (x₂ s) := by
          ext j; dsimp only [φ, x₂]; rw [e_m.symm_apply_apply, Fin.append_right]
        have htr : triple (trajJet (fun t ↦ φ (x t)) (fun _ ↦ (0 : ℤ))
            (fun k ↦ (R₂ k : ℤ) - 1) s) = Ψ (x₁ s, x₂ s, u₁ s) := by
          dsimp only [triple]
          rw [hproj_hat_u_traj, hproj_hat_x_traj, hproj_tilde_traj, hy_hat_eq, hy_tilde_eq,
            hFx_hat, hFu_hat]
          exact Prod.ext (hΨ_form _ hΨ0).1.symm (Prod.ext rfl (hΨ_form _ hΨ0).2.symm)
        have hq : q_fx (trajJet (fun t ↦ φ (x t)) (fun _ ↦ (0 : ℤ))
            (fun k ↦ (R₂ k : ℤ) - 1) s) = (x₁ s, x₂ s, u₁ s) := by
          dsimp only [q_fx]; rw [htr, Ψ.left_inv hΨ0]
        refine ⟨⟨?_, ?_, ?_, ?_⟩, hq⟩
        · rw [Set.mem_preimage, hproj_hat_u_traj, hy_hat_eq]; exact hflat_hat
        · rw [htr]; exact ⟨hm0.2.2.1.1, hm0.2.2.2.1.1, hm0.2.2.2.2⟩
        · rw [htr]; exact Ψ.map_source hΨ0
        · change q_fx _ ∈ B₁ ×ˢ B₂ ×ˢ B_u₁
          rw [hq]; exact ⟨h0.1.1, h0.1.2, h0.2.1⟩
      obtain ⟨hfx0, hq0⟩ := hfx_at t₀ (Or.inl rfl)
      obtain ⟨hfx1, hq1⟩ := hfx_at (t₀ + 1) (Or.inr rfl)
      have hproj_eq : proj_fx (trajJet (fun t ↦ φ (x t)) (fun _ ↦ (0 : ℤ))
          (fun k ↦ (R₂ k : ℤ)) t₀) =
          trajJet (fun t ↦ φ (x t)) (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ) - 1) t₀ :=
        shiftJetProj_trajJet _ _ _ t₀
      have hstep_eq : step_fx (trajJet (fun t ↦ φ (x t)) (fun _ ↦ (0 : ℤ))
          (fun k ↦ (R₂ k : ℤ)) t₀) =
          trajJet (fun t ↦ φ (x t)) (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ) - 1) (t₀ + 1) := by
        dsimp only [step_fx]
        rw [ContinuousLinearMap.comp_apply, shiftJetProj_trajJet, shiftJetStep_trajJet]
      have h0 := hnbhd t₀ le_rfl (by omega)
      have hm0 := hB_sub (splitLeft (x t₀)) h0.1.1 (splitRight (x t₀)) h0.1.2
        (splitLeft (u t₀)) h0.2.1 (splitRight (u t₀)) h0.2.2
      have hsub0 := hH_sub hm0.1
      have hx2_next : splitRight (x (t₀ + 1)) =
          f₂ (splitLeft (x t₀)) (splitRight (x t₀)) (splitLeft (u t₀)) (splitRight (u t₀)) := by
        have hdyn := (htraj t₀ le_rfl (by omega)).2
        rw [← append_split (x t₀), ← append_split (u t₀),
          hf_dec _ hsub0.1 _ hsub0.2.1 _ hsub0.2.2.1 _ hsub0.2.2.2] at hdyn
        rw [hdyn, splitRight_append]
      have hHarg_eq : H_arg (trajJet (fun t ↦ φ (x t)) (fun _ ↦ (0 : ℤ))
          (fun k ↦ (R₂ k : ℤ)) t₀) =
          Φ_H (splitLeft (x t₀), splitRight (x t₀), splitLeft (u t₀), splitRight (u t₀)) := by
        dsimp only [H_arg]
        rw [hproj_eq, hstep_eq, hq0, hq1, hx2_next, hH_eq]
      have hfx0' : proj_fx (trajJet (fun t ↦ φ (x t)) (fun _ ↦ (0 : ℤ))
          (fun k ↦ (R₂ k : ℤ)) t₀) ∈ fxNbhd := by rw [hproj_eq]; exact hfx0
      have hfx1' : step_fx (trajJet (fun t ↦ φ (x t)) (fun _ ↦ (0 : ℤ))
          (fun k ↦ (R₂ k : ℤ)) t₀) ∈ fxNbhd := by rw [hstep_eq]; exact hfx1
      refine ⟨⟨⟨hfx0', hfx1'⟩, ?_, ?_⟩, ?_, ?_⟩
      · rw [hHarg_eq]; exact Φ_H.map_source hm0.1
      · rw [Set.mem_preimage, hHarg_eq, Φ_H.left_inv hm0.1]
        exact ⟨h0.1.1, h0.1.2, h0.2.1, h0.2.2⟩
      · change Fin.append (q_fx _).1 (q_fx _).2.1 = x t₀
        rw [hq0]; exact append_split (x t₀)
      · change Fin.append (q_fx (proj_fx _)).2.2 (Φ_H.symm (H_arg _)).2.2.2 = u t₀
        rw [hproj_eq, hq0, hHarg_eq, Φ_H.left_inv hm0.1]
        exact append_split (u t₀)
    flat_to_step := fun t₀ y hw _ ↦ by
      have hproj_eq : proj_fx (trajJet y (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ)) t₀) =
          trajJet y (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ) - 1) t₀ :=
        shiftJetProj_trajJet _ _ _ t₀
      have hstep_eq : step_fx (trajJet y (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ)) t₀) =
          trajJet y (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ) - 1) (t₀ + 1) := by
        dsimp only [step_fx]
        rw [ContinuousLinearMap.comp_apply, shiftJetProj_trajJet, shiftJetStep_trajJet]
      have hfx0 : trajJet y (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ) - 1) t₀ ∈ fxNbhd :=
        hproj_eq ▸ hw.1.1
      have hfx1 : trajJet y (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ) - 1) (t₀ + 1) ∈ fxNbhd :=
        hstep_eq ▸ hw.1.2
      have hH_tgt : H_arg (trajJet y (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ)) t₀) ∈ Φ_H.target :=
        hw.2.1
      have hH_inv := hw.2.2
      have hH_src' : Φ_H.symm (H_arg (trajJet y (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ)) t₀)) ∈
          Φ_H.source := Φ_H.map_target hH_tgt
      have hH_right := Φ_H.right_inv hH_tgt
      rw [hH_eq] at hH_right
      let q0 := q_fx (trajJet y (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ) - 1) t₀)
      let q1 := q_fx (trajJet y (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ) - 1) (t₀ + 1))
      let u2 := (Φ_H.symm (H_arg (trajJet y (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ)) t₀))).2.2.2
      have hH_arg_val : H_arg (trajJet y (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ)) t₀) =
          (q0.1, q0.2.1, q0.2.2, q1.2.1) := by
        dsimp only [H_arg, q0, q1]; rw [hproj_eq, hstep_eq]
      let p_sol := Φ_H.symm (H_arg (trajJet y (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ)) t₀))
      have hp_eq_val : (p_sol.1, p_sol.2.1, p_sol.2.2.1,
          f₂ p_sol.1 p_sol.2.1 p_sol.2.2.1 p_sol.2.2.2) = (q0.1, q0.2.1, q0.2.2, q1.2.1) := by
        simpa only [p_sol, hH_arg_val] using hH_right
      have hΦs_1 : p_sol.1 = q0.1 := congrArg Prod.fst hp_eq_val
      have hΦs_2 : p_sol.2.1 = q0.2.1 := congrArg (fun p ↦ p.2.1) hp_eq_val
      have hΦs_3 : p_sol.2.2.1 = q0.2.2 := congrArg (fun p ↦ p.2.2.1) hp_eq_val
      have hf2_eq : f₂ q0.1 q0.2.1 q0.2.2 u2 = q1.2.1 := by
        have h := congrArg (fun p ↦ p.2.2.2) hp_eq_val
        simpa [hΦs_1, hΦs_2, hΦs_3, u2, p_sol] using h
      have hq0_mem : (q0.1, q0.2.1, q0.2.2, u2) ∈ B₁ ×ˢ B₂ ×ˢ B_u₁ ×ˢ B_u₂ := by
        have h : p_sol ∈ B₁ ×ˢ B₂ ×ˢ B_u₁ ×ˢ B_u₂ := hH_inv
        exact ⟨hΦs_1 ▸ h.1, hΦs_2 ▸ h.2.1, hΦs_3 ▸ h.2.2.1, h.2.2.2⟩
      have hq0_sub := hH_sub (hB_sub q0.1 hq0_mem.1 q0.2.1 hq0_mem.2.1
        q0.2.2 hq0_mem.2.2.1 u2 hq0_mem.2.2.2).1
      -- Use `F_hat.flat_to_step` to get `q1.1 = f₁ q0.1 q0.2.1 q0.2.2`.
      let y_hat : ℤ → Fin m_hat → ℝ := fun s j ↦ y s (e_m (Fin.castAdd μ j))
      have hhat_flat : trajJet y_hat (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂_hat j : ℤ)) t₀ ∈
          F_hat.flatNbhd := by
        simpa [hproj_hat_u_traj] using hfx0.1
      have hhat_next : (shiftJetStep (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂_hat j : ℤ) - 1))
          (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega)
            (trajJet y_hat (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂_hat j : ℤ)) t₀)) ∈ F_hat.fxNbhd := by
        rw [shiftJetProj_trajJet, shiftJetStep_trajJet]
        have h1 := (F_hat.flatNbhd_compat _ (by simpa [hproj_hat_u_traj] using hfx1.1)).1
        rwa [shiftJetProj_trajJet] at h1
      have hstep_hat := F_hat.flat_to_step t₀ y_hat hhat_flat hhat_next
      have hq_fst : ∀ (w_fx : ShiftJet (m₁ + m₂) (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ) - 1)),
          w_fx ∈ fxNbhd → (q_fx w_fx).1 = F_hat.Fx (proj_hat_x w_fx) := fun w_fx hw_fx ↦ by
        have hsrc' : q_fx w_fx ∈ Ψ.source := Ψ.map_target hw_fx.2.2.1
        have h1 := (hΨ_form _ hsrc').1
        rw [Ψ.right_inv hw_fx.2.2.1] at h1
        exact h1.symm
      have hf1_eq : q1.1 = f₁ q0.1 q0.2.1 q0.2.2 := by
        have h1 : q1.1 = F_hat.Fx (trajJet y_hat (fun _ ↦ (0 : ℤ))
            (fun j ↦ (R₂_hat j : ℤ) - 1) (t₀ + 1)) := by
          simpa [q1, hproj_hat_x_traj] using hq_fst _ hfx1
        have h0' : q0.1 = F_hat.Fx (trajJet y_hat (fun _ ↦ (0 : ℤ))
            (fun j ↦ (R₂_hat j : ℤ) - 1) t₀) := by
          simpa [q0, hproj_hat_x_traj] using hq_fst _ hfx0
        dsimp only at hstep_hat
        rw [h1, hstep_hat.2.1]
        have hc := hconst_y (triple (trajJet y (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ) - 1) t₀)).1
          hfx0.2.1.1 (triple (trajJet y (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ) - 1) t₀)).2.1
          hfx0.2.1.2.1 (triple (trajJet y (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ) - 1) t₀)).2.2
          hfx0.2.1.2.2
        simpa [q0, q_fx, triple, hproj_hat_x_traj, hproj_hat_u_traj, y_hat] using hc.symm
      have hFu_val : Fu (trajJet y (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ)) t₀) =
          Fin.append q0.2.2 u2 := by
        dsimp only [Fu, q0, u2]; rw [hproj_eq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hFu_val]; exact hdom _ hq0_sub.1 _ hq0_sub.2.1 _ hq0_sub.2.2.1 _ hq0_sub.2.2.2
      · change Fin.append q1.1 q1.2.1 = P.f (Fin.append q0.1 q0.2.1) (Fu _)
        rw [hFu_val, hf_dec _ hq0_sub.1 _ hq0_sub.2.1 _ hq0_sub.2.2.1 _ hq0_sub.2.2.2,
          hf1_eq, hf2_eq]
      · exact ⟨by simp [Fx, splitLeft_append, q0, hq0_mem.1],
          by simp [Fx, splitRight_append, q0, hq0_mem.2.1]⟩
      · rw [hFu_val]
        exact ⟨by simp [splitLeft_append, hq0_mem.2.2.1],
          by simp [splitRight_append, hq0_mem.2.2.2]⟩
    flat_to_output := fun t₀ y hw ↦ by
      have hproj_eq : proj_fx (trajJet y (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ)) t₀) =
          trajJet y (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ) - 1) t₀ :=
        shiftJetProj_trajJet _ _ _ t₀
      have hfx0 : trajJet y (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ) - 1) t₀ ∈ fxNbhd :=
        hproj_eq ▸ hw.1.1
      let y_hat : ℤ → Fin m_hat → ℝ := fun s j ↦ y s (e_m (Fin.castAdd μ j))
      have hhat_flat : trajJet y_hat (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂_hat j : ℤ)) t₀ ∈
          F_hat.flatNbhd := by
        simpa [hproj_hat_u_traj] using hfx0.1
      have hq_src : q_fx (trajJet y (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ) - 1) t₀) ∈ Ψ.source :=
        Ψ.map_target hfx0.2.2.1
      have hform := hΨ_form _ hq_src
      rw [Ψ.right_inv hfx0.2.2.1] at hform
      have hhat_out := F_hat.flat_to_output t₀ y_hat hhat_flat
      ext k
      dsimp only [φ, Fx]
      rw [splitLeft_append, splitRight_append]
      have h1 : (q_fx (trajJet y (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ) - 1) t₀)).1 =
          F_hat.Fx (trajJet y_hat (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂_hat j : ℤ) - 1) t₀) := by
        simpa [triple, hproj_hat_x_traj, y_hat] using hform.1.symm
      have h2 : Q (q_fx (trajJet y (fun _ ↦ (0 : ℤ)) (fun k ↦ (R₂ k : ℤ) - 1) t₀)).2.1 =
          fun j ↦ y t₀ (e_m (Fin.natAdd m_hat j)) := by
        simpa [triple, hproj_tilde_traj] using hform.2.symm
      rw [h1, hhat_out, h2]
      have hk : e_m (e_m.symm k) = k := e_m.apply_symm_apply k
      generalize hidx : e_m.symm k = idx
      rw [hidx] at hk
      revert hk
      refine Fin.addCases (fun j hj ↦ ?_) (fun j hj ↦ ?_) idx
      · rw [Fin.append_left]; simp [y_hat, hj]
      · rw [Fin.append_right]; simp [hj]
  }⟩⟩

end PaperLib.Dynamics.DiscreteTime
