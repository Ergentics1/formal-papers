/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.DiscreteTimeFlatness.NormalForm

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.Calculus.FDeriv.Equiv

/-!
# Quotient Descent of Algorithm 1 Distribution Sequences

Descends an `AlgorithmSequenceOn` and its constant-rank kernel intersection condition from a
decomposed discrete-time plant `P_dec` (`x₁⁺ = f₁(x₁, x₂, u₁)`, `x₂⁺ = f₂(x₁, x₂, u₁, u₂)` with
invertible `∂_{u₂} f₂`) to the reduced plant `P_hat` (`x₁⁺ = f_hat(x₁, z)`) obtained by
constant-rank redundant-input elimination `Ψ(x₁, x₂, u₁) = (x₁, z, Q x₂)`.
-/

public section

namespace PaperLib.Dynamics.DiscreteTime

open _root_.Dynamics.DiscreteTime
open Filter Function Module Set Topology
open scoped ContDiff

/-- First half of one descent step: descends `D_{j+1}` to `D_hat_j`, proves `D_norm = D_hat_j × ⊤`,
maximality, and kernel rank drop by `μ`. -/
private lemma descend_D_step {n₁ m₂ m₁ μ : ℕ}
    (P_dec : DiscretePlant (n₁ + m₂) (m₁ + m₂))
    {U_dec : Set ((Fin (n₁ + m₂) → ℝ) × (Fin (m₁ + m₂) → ℝ))} {V_dec : Set (Fin (n₁ + m₂) → ℝ)}
    {seq_dec : AlgorithmStep (n₁ + m₂) (m₁ + m₂)} {j : ℕ} (hV_dec_open : IsOpen V_dec)
    (hD_max : IsLargestProjectableSubdistOn U_dec V_dec P_dec.f
      (seq_dec.E (j + 1)) (seq_dec.D (j + 1)) (seq_dec.dimD (j + 1)))
    (P_hat : DiscretePlant n₁ (m₂ + m₁ - μ))
    {x₁₀ : Fin n₁ → ℝ} {z₀ : Fin (m₂ + m₁ - μ) → ℝ} {y₀ : Fin μ → ℝ} {x₂₀ : Fin m₂ → ℝ}
    (Θ : OpenPartialHomeomorph ((Fin (n₁ + m₂) → ℝ) × (Fin (m₁ + m₂) → ℝ))
      (((Fin n₁ → ℝ) × (Fin (m₂ + m₁ - μ) → ℝ)) × ((Fin μ → ℝ) × (Fin m₂ → ℝ))))
    {B₁ : Set (Fin n₁ → ℝ)} {Bz : Set (Fin (m₂ + m₁ - μ) → ℝ)}
    {By : Set (Fin μ → ℝ)} {Bx₂p : Set (Fin m₂ → ℝ)}
    (hBy : IsOpen By) (hBx₂p : IsOpen Bx₂p) (hy₀ : y₀ ∈ By) (hx₂₀ : x₂₀ ∈ Bx₂p)
    (hΘ_tgt : (B₁ ×ˢ Bz) ×ˢ (By ×ˢ Bx₂p) ⊆ Θ.target)
    (hΘ_cd : ContDiffOn ℝ ∞ Θ Θ.source) (hΘ_cds : ContDiffOn ℝ ∞ Θ.symm Θ.target)
    (hΘ_props : ∀ q ∈ (B₁ ×ˢ Bz) ×ˢ (By ×ˢ Bx₂p), Θ.symm q ∈ U_dec ∧
      splitLeft (Θ.symm q).1 = q.1.1 ∧ splitRight (Θ.symm q).1 ∈ Bx₂p ∧
      P_dec.f (Θ.symm q).1 (Θ.symm q).2 = Fin.append (P_hat.f q.1.1 q.1.2) q.2.2)
    (hV_box : ∀ x₁ ∈ B₁, ∀ x₂ ∈ Bx₂p, Fin.append x₁ x₂ ∈ V_dec)
    (hΘ_fd_L : ∀ q ∈ (B₁ ×ˢ Bz) ×ˢ (By ×ˢ Bx₂p),
      (fderiv ℝ Θ (Θ.symm q)).comp (fderiv ℝ Θ.symm q) = ContinuousLinearMap.id ℝ _)
    (hΘ_fd_R : ∀ q ∈ (B₁ ×ˢ Bz) ×ˢ (By ×ˢ Bx₂p),
      (fderiv ℝ Θ.symm q).comp (fderiv ℝ Θ (Θ.symm q)) = ContinuousLinearMap.id ℝ _)
    (hfd_F : ∀ q ∈ (B₁ ×ˢ Bz) ×ˢ (By ×ˢ Bx₂p), ∀ v,
      fderiv ℝ P_dec.f.uncurry (Θ.symm q) (fderiv ℝ Θ.symm q v) =
        Fin.append (fderiv ℝ P_hat.f.uncurry q.1 v.1) v.2.2)
    {U_hat : Set ((Fin n₁ → ℝ) × (Fin (m₂ + m₁ - μ) → ℝ))} {V₁ : Set (Fin n₁ → ℝ)}
    (hU_hat : IsOpen U_hat) (hV₁ : IsOpen V₁) (hp₀_hat : (x₁₀, z₀) ∈ U_hat)
    (hU_sub : U_hat ⊆ B₁ ×ˢ Bz) (hV_sub : V₁ ⊆ B₁)
    (hUV_hat : ∀ p ∈ U_hat, P_hat.f p.1 p.2 ∈ V₁ ∧ p.1 ∈ V₁)
    (E_hat_j : ((Fin n₁ → ℝ) × (Fin (m₂ + m₁ - μ) → ℝ)) →
      Submodule ℝ ((Fin n₁ → ℝ) × (Fin (m₂ + m₁ - μ) → ℝ)))
    (hE_j : ∀ q ∈ U_hat ×ˢ (By ×ˢ Bx₂p),
      (seq_dec.E (j + 1) (Θ.symm q)).map (fderiv ℝ Θ (Θ.symm q)).toLinearMap =
        (E_hat_j q.1).prod ⊤) :
    ∃ (U_hat_1 : Set ((Fin n₁ → ℝ) × (Fin (m₂ + m₁ - μ) → ℝ)))
      (D_hat_j : ((Fin n₁ → ℝ) × (Fin (m₂ + m₁ - μ) → ℝ)) →
        Submodule ℝ ((Fin n₁ → ℝ) × (Fin (m₂ + m₁ - μ) → ℝ)))
      (v_frame : Fin (seq_dec.dimD (j + 1) - (μ + m₂)) →
        ((Fin n₁ → ℝ) × (Fin (m₂ + m₁ - μ) → ℝ)) → ((Fin n₁ → ℝ) × (Fin (m₂ + m₁ - μ) → ℝ)))
      (w_frame : Fin (seq_dec.dimD (j + 1) - (μ + m₂)) → (Fin n₁ → ℝ) → (Fin n₁ → ℝ)),
      IsOpen U_hat_1 ∧ (x₁₀, z₀) ∈ U_hat_1 ∧ U_hat_1 ⊆ U_hat ∧
      μ + m₂ ≤ seq_dec.dimD (j + 1) ∧
      (∀ q ∈ U_hat ×ˢ (By ×ˢ Bx₂p),
        (seq_dec.D (j + 1) (Θ.symm q)).map (fderiv ℝ Θ (Θ.symm q)).toLinearMap =
          (D_hat_j q.1).prod ⊤) ∧
      IsLargestProjectableSubdistOn U_hat_1 V₁ P_hat.f E_hat_j D_hat_j
        (seq_dec.dimD (j + 1) - (μ + m₂)) ∧
      (∀ a, ContDiffOn ℝ ∞ (w_frame a) V₁) ∧
      (∀ p ∈ U_hat_1, LinearIndependent ℝ (fun a ↦ v_frame a p) ∧
        D_hat_j p = Submodule.span ℝ (Set.range fun a ↦ v_frame a p) ∧
        ∀ a, fderiv ℝ P_hat.f.uncurry p (v_frame a p) = w_frame a (P_hat.f p.1 p.2)) ∧
      (∀ d_ker, (∀ p ∈ U_dec, Module.finrank ℝ
          ↥(LinearMap.ker (fderiv ℝ P_dec.f.uncurry p).toLinearMap ⊓ seq_dec.E (j + 1) p) = d_ker) →
        ∀ p ∈ U_hat_1, Module.finrank ℝ
          ↥(LinearMap.ker (fderiv ℝ P_hat.f.uncurry p).toLinearMap ⊓ E_hat_j p) = d_ker - μ) := by
  let m_hat := m₂ + m₁ - μ
  let E_dec := (Fin (n₁ + m₂) → ℝ) × (Fin (m₁ + m₂) → ℝ)
  let E_hat := (Fin n₁ → ℝ) × (Fin m_hat → ℝ)
  let E_aux := (Fin μ → ℝ) × (Fin m₂ → ℝ)
  let E_norm := E_hat × E_aux
  let Box : Set E_norm := (B₁ ×ˢ Bz) ×ˢ (By ×ˢ Bx₂p)
  let U_norm : Set E_norm := U_hat ×ˢ (By ×ˢ Bx₂p)
  have hU_norm_open : IsOpen U_norm := hU_hat.prod (hBy.prod hBx₂p)
  have hU_norm_sub : U_norm ⊆ Box := fun _ hq ↦ ⟨hU_sub hq.1, hq.2⟩
  let p_aux₀ : E_aux := (y₀, x₂₀)
  have hp_aux₀ : p_aux₀ ∈ By ×ˢ Bx₂p := ⟨hy₀, hx₂₀⟩
  have hΘ_inj : ∀ q ∈ Box, Function.Injective (fderiv ℝ Θ (Θ.symm q)) := fun q hq a b hab ↦ by
    have ha : fderiv ℝ Θ.symm q (fderiv ℝ Θ (Θ.symm q) a) = a :=
      DFunLike.congr_fun (hΘ_fd_R q hq) a
    have hb : fderiv ℝ Θ.symm q (fderiv ℝ Θ (Θ.symm q) b) = b :=
      DFunLike.congr_fun (hΘ_fd_R q hq) b
    rw [← ha, hab, hb]
  have hΘs_inj : ∀ q ∈ Box, Function.Injective (fderiv ℝ Θ.symm q) := fun q hq a b hab ↦ by
    have ha : fderiv ℝ Θ (Θ.symm q) (fderiv ℝ Θ.symm q a) = a :=
      DFunLike.congr_fun (hΘ_fd_L q hq) a
    have hb : fderiv ℝ Θ (Θ.symm q) (fderiv ℝ Θ.symm q b) = b :=
      DFunLike.congr_fun (hΘ_fd_L q hq) b
    rw [← ha, hab, hb]
  have hΘ_P : ∀ q ∈ Box,
      P_dec.f (Θ.symm q).1 (Θ.symm q).2 = Fin.append (P_hat.f q.1.1 q.1.2) q.2.2 :=
    fun q hq ↦ (hΘ_props q hq).2.2.2
  let D_norm : E_norm → Submodule ℝ E_norm :=
    fun q ↦ (seq_dec.D (j + 1) (Θ.symm q)).map (fderiv ℝ Θ (Θ.symm q)).toLinearMap
  have hmem_Dnorm : ∀ q ∈ Box, ∀ v : E_norm,
      v ∈ D_norm q ↔ fderiv ℝ Θ.symm q v ∈ seq_dec.D (j + 1) (Θ.symm q) := fun q hq v ↦ by
    simp only [D_norm, Submodule.mem_map, ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have h : fderiv ℝ Θ.symm q (fderiv ℝ Θ (Θ.symm q) u) = u :=
        DFunLike.congr_fun (hΘ_fd_R q hq) u
      rw [h]; exact hu
    · intro hv
      exact ⟨fderiv ℝ Θ.symm q v, hv, DFunLike.congr_fun (hΘ_fd_L q hq) v⟩
  obtain ⟨hD_proj, hD_le_E, hD_maximality⟩ :=
    (isLargestProjectableSubdistOn_iff _ _ _ _ _ _).mp hD_max
  -- Step 1: `{0} × ⊤ ≤ D_norm q` on `U_norm`.
  have haux_le_Dnorm : ∀ q ∈ U_norm, ∀ v_aux : E_aux, (0, v_aux) ∈ D_norm q := by
    let e_aux : Fin (μ + m₂) → E_norm :=
      Fin.addCases (fun a ↦ (0, (Pi.single a 1, 0))) (fun b ↦ (0, (0, Pi.single b 1)))
    have he_fst : ∀ idx, (e_aux idx).1 = 0 := fun idx ↦
      Fin.addCases (motive := fun idx ↦ (e_aux idx).1 = 0)
        (fun _ ↦ by simp [e_aux]) (fun _ ↦ by simp [e_aux]) idx
    have he_li : LinearIndependent ℝ e_aux := by
      rw [Fintype.linearIndependent_iff]
      intro c hc idx
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) idx
      · have h := congrFun (congrArg (fun r : E_norm ↦ r.2.1) hc) a
        simp only [Fin.sum_univ_add, e_aux, Fin.addCases_left, Fin.addCases_right] at h
        dsimp only [E_norm, E_hat, E_aux] at h
        simpa [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, Pi.single_apply] using h
      · have h := congrFun (congrArg (fun r : E_norm ↦ r.2.2) hc) b
        simp only [Fin.sum_univ_add, e_aux, Fin.addCases_left, Fin.addCases_right] at h
        dsimp only [E_norm, E_hat, E_aux] at h
        simpa [Prod.snd_sum, Finset.sum_apply, Pi.single_apply] using h
    let U'_dec := Θ.source ∩ Θ ⁻¹' U_norm
    have hU'_open : IsOpen U'_dec :=
      Θ.continuousOn.isOpen_inter_preimage Θ.open_source hU_norm_open
    have hU'_sub : U'_dec ⊆ U_dec := fun p hp ↦ by
      have h := (hΘ_props (Θ p) (hU_norm_sub hp.2)).1; rwa [Θ.left_inv hp.1] at h
    let v_aux_dec : Fin (μ + m₂) → E_dec → E_dec :=
      fun idx p ↦ fderiv ℝ Θ.symm (Θ p) (e_aux idx)
    let D'_aux : E_dec → Submodule ℝ E_dec :=
      fun p ↦ Submodule.span ℝ (Set.range fun idx ↦ v_aux_dec idx p)
    have hD'_proj : ProjectableDistributionOn U'_dec V_dec P_dec.f D'_aux (μ + m₂) := by
      rw [projectableDistributionOn_iff]
      refine ⟨hU'_open, hV_dec_open, v_aux_dec, fun idx ↦ ?_, fun p hp ↦ ⟨?_, rfl⟩⟩
      · exact pull_proj_norm hΘ_cd hΘ_cds hΘ_P hfd_F hU_norm_sub contDiffOn_const
          (w_dec := fun _ ↦ Fin.append (0 : Fin n₁ → ℝ) (e_aux idx).2.2) contDiffOn_const
          (fun q hq ↦ ⟨hV_box _ (hV_sub (hUV_hat q.1 hq.1).1) _ hq.2.2, by
            rw [he_fst idx, map_zero]⟩)
      · exact he_li.map' (fderiv ℝ Θ.symm (Θ p)).toLinearMap
          (LinearMap.ker_eq_bot.mpr (hΘs_inj (Θ p) (hU_norm_sub hp.2)))
    have hD'_le_E : ∀ p ∈ U'_dec, D'_aux p ≤ seq_dec.E (j + 1) p := fun p hp ↦ by
      rw [Submodule.span_le]
      rintro _ ⟨idx, rfl⟩
      have hq_box := hU_norm_sub hp.2
      have hE_eq := hE_j (Θ p) hp.2
      rw [Θ.left_inv hp.1] at hE_eq
      have hmem : e_aux idx ∈ (seq_dec.E (j + 1) p).map (fderiv ℝ Θ p).toLinearMap := by
        rw [hE_eq]
        exact ⟨(he_fst idx).symm ▸ Submodule.zero_mem _, trivial⟩
      rcases Submodule.mem_map.mp hmem with ⟨u, hu, hu_eq⟩
      have h : fderiv ℝ Θ.symm (Θ p) (e_aux idx) = u := by
        rw [← hu_eq]
        have hr := DFunLike.congr_fun (hΘ_fd_R (Θ p) hq_box) u
        rw [Θ.left_inv hp.1] at hr; exact hr
      change fderiv ℝ Θ.symm (Θ p) (e_aux idx) ∈ seq_dec.E (j + 1) p
      rw [h]; exact hu
    intro q hq v_aux
    have hq_box := hU_norm_sub hq
    have hp_U' : Θ.symm q ∈ U'_dec := ⟨Θ.map_target (hΘ_tgt hq_box), by
      change Θ (Θ.symm q) ∈ U_norm; rw [Θ.right_inv (hΘ_tgt hq_box)]; exact hq⟩
    have hle := hD_maximality U'_dec V_dec D'_aux (μ + m₂) hU'_sub hU'_open Subset.rfl hV_dec_open
      hD'_proj hD'_le_E (Θ.symm q) hp_U'
    rw [hmem_Dnorm q hq_box]
    apply hle
    have hdecomp : (0, v_aux) = ∑ a : Fin μ, v_aux.1 a • e_aux (Fin.castAdd m₂ a) +
        ∑ b : Fin m₂, v_aux.2 b • e_aux (Fin.natAdd μ b) := by
      simp only [e_aux, Fin.addCases_left, Fin.addCases_right]
      dsimp only [E_norm, E_hat, E_aux]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [Prod.fst_sum]
      · ext a
        simp [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · ext b
        simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [hdecomp, map_add, map_sum, map_sum]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun a _ ↦ ?_)
      (Submodule.sum_mem _ fun b _ ↦ ?_)
    · rw [map_smul]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.castAdd m₂ a, ?_⟩)
      simp only [v_aux_dec, Θ.right_inv (hΘ_tgt hq_box)]
    · rw [map_smul]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.natAdd μ b, ?_⟩)
      simp only [v_aux_dec, Θ.right_inv (hΘ_tgt hq_box)]
  -- Step 2: Frame of `seq_dec.D (j + 1)` and horizontal independence lemma.
  obtain ⟨_, _, v_dec, hv_dec_proj, hv_dec_sp⟩ :=
    (projectableDistributionOn_iff _ _ _ _ _).mp hD_proj
  let w_dec : Fin (seq_dec.dimD (j + 1)) → (Fin (n₁ + m₂) → ℝ) → (Fin (n₁ + m₂) → ℝ) :=
    fun i ↦ ((projectableVectorFieldOn_iff _ _ _ _).mp (hv_dec_proj i)).2.choose
  have hw_dec_spec : ∀ i, ContDiffOn ℝ ∞ (w_dec i) V_dec ∧
      ∀ p ∈ U_dec, P_dec.f p.1 p.2 ∈ V_dec ∧
        fderiv ℝ P_dec.f.uncurry p (v_dec i p) = w_dec i (P_dec.f p.1 p.2) :=
    fun i ↦ ((projectableVectorFieldOn_iff _ _ _ _).mp (hv_dec_proj i)).2.choose_spec
  have hv_dec_cd : ∀ i, ContDiffOn ℝ ∞ (v_dec i) U_dec :=
    fun i ↦ ((projectableVectorFieldOn_iff _ _ _ _).mp (hv_dec_proj i)).1
  let v_norm : Fin (seq_dec.dimD (j + 1)) → E_norm → E_norm :=
    fun i q ↦ fderiv ℝ Θ (Θ.symm q) (v_dec i (Θ.symm q))
  have hv_norm_cd : ∀ i, ContDiffOn ℝ ∞ (v_norm i) U_norm := fun i ↦ by
    have hfd : ContDiffOn ℝ ∞ (fun q ↦ fderiv ℝ Θ (Θ.symm q)) U_norm := by
      have h1 : ContDiffOn ℝ ∞ (fderiv ℝ Θ) Θ.source := by
        have h := hΘ_cd.fderivWithin Θ.open_source.uniqueDiffOn (m := ∞) (by simp)
        exact h.congr fun p hp ↦
          (((hΘ_cd.contDiffAt (Θ.open_source.mem_nhds hp)).differentiableAt
            (by simp)).fderivWithin (Θ.open_source.uniqueDiffWithinAt hp)).symm
      exact h1.comp (hΘ_cds.mono (hU_norm_sub.trans hΘ_tgt))
        (fun q hq ↦ Θ.map_target (hΘ_tgt (hU_norm_sub hq)))
    exact hfd.clm_apply ((hv_dec_cd i).comp (hΘ_cds.mono (hU_norm_sub.trans hΘ_tgt))
      (fun q hq ↦ (hΘ_props q (hU_norm_sub hq)).1))
  have hv_norm_sp : ∀ q ∈ U_norm,
      D_norm q = Submodule.span ℝ (Set.range fun i ↦ v_norm i q) := fun q hq ↦ by
    have hp_U := (hΘ_props q (hU_norm_sub hq)).1
    simp only [D_norm, (hv_dec_sp (Θ.symm q) hp_U).2, Submodule.map_span, ← Set.range_comp]
    rfl
  have hpush_hat : ∀ i, ∀ q ∈ U_norm,
      fderiv ℝ P_hat.f.uncurry q.1 (v_norm i q).1 =
        splitLeft (w_dec i (Fin.append (P_hat.f q.1.1 q.1.2) q.2.2)) := fun i q hq ↦ by
    have hq_box := hU_norm_sub hq
    have h1 := hfd_F q hq_box (v_norm i q)
    have hr : fderiv ℝ Θ.symm q (v_norm i q) = v_dec i (Θ.symm q) :=
      DFunLike.congr_fun (hΘ_fd_R q hq_box) (v_dec i (Θ.symm q))
    rw [hr] at h1
    have h2 := (hw_dec_spec i).2 (Θ.symm q) (hΘ_props q hq_box).1 |>.2
    rw [(hΘ_props q hq_box).2.2.2] at h2
    have h3 := congrArg splitLeft (h1.symm.trans h2)
    simpa [splitLeft_append] using h3
  have hv_tilde_mem : ∀ i, ∀ p_hat ∈ U_hat, ∀ p_aux ∈ By ×ˢ Bx₂p, ∀ q_aux' ∈ By ×ˢ Bx₂p,
      ((v_norm i (p_hat, q_aux')).1, (0 : E_aux)) ∈ D_norm (p_hat, p_aux) := by
    intro i p_hat hp_hat p_aux hp_aux q_aux' hq_aux'
    let v_t : E_norm → E_norm := fun q ↦ ((v_norm i (q.1, q_aux')).1, 0)
    by_cases h0 : v_t (p_hat, p_aux) = 0
    · change v_t (p_hat, p_aux) ∈ D_norm (p_hat, p_aux)
      rw [h0]; exact Submodule.zero_mem _
    · have hv_t_cd : ContDiffOn ℝ ∞ v_t U_norm := by
        have hcomp : ContDiffOn ℝ ∞ (fun q : E_norm ↦ (q.1, q_aux')) U_norm :=
          contDiff_fst.contDiffOn.prodMk contDiffOn_const
        have h1 := (hv_norm_cd i).comp hcomp (fun q hq ↦ ⟨hq.1, hq_aux'⟩)
        exact (contDiff_fst.comp_contDiffOn h1).prodMk contDiffOn_const
      let N : Set E_norm := {q ∈ U_norm | v_t q ≠ 0}
      have hN_open : IsOpen N :=
        hv_t_cd.continuousOn.isOpen_inter_preimage hU_norm_open isOpen_ne
      have hq_N : (p_hat, p_aux) ∈ N := ⟨⟨hp_hat, hp_aux⟩, h0⟩
      let V_N : Set (Fin (n₁ + m₂) → ℝ) := {x ∈ V_dec | splitLeft x ∈ V₁}
      have hVN_open : IsOpen V_N := hV_dec_open.inter (hV₁.preimage splitLeft.continuous)
      let w_t : (Fin (n₁ + m₂) → ℝ) → (Fin (n₁ + m₂) → ℝ) :=
        fun x ↦ Fin.append (splitLeft (w_dec i (Fin.append (splitLeft x) q_aux'.2))) 0
      have hw_t_cd : ContDiffOn ℝ ∞ w_t V_N := by
        have h_in : ContDiffOn ℝ ∞ (fun x : Fin (n₁ + m₂) → ℝ ↦
            Fin.append (splitLeft x) q_aux'.2) V_N :=
          (splitEquiv n₁ m₂).symm.contDiff.comp_contDiffOn
            ((splitLeft.contDiff.contDiffOn).prodMk contDiffOn_const)
        have hw1 : ContDiffOn ℝ ∞
            (fun x ↦ splitLeft (w_dec i (Fin.append (splitLeft x) q_aux'.2))) V_N :=
          splitLeft.contDiff.comp_contDiffOn
            ((hw_dec_spec i).1.comp h_in (fun x hx ↦ hV_box _ (hV_sub hx.2) _ hq_aux'.2))
        exact (splitEquiv n₁ m₂).symm.contDiff.comp_contDiffOn (hw1.prodMk contDiffOn_const)
      let U'_dec := Θ.source ∩ Θ ⁻¹' N
      have hU'_open : IsOpen U'_dec :=
        Θ.continuousOn.isOpen_inter_preimage Θ.open_source hN_open
      have hU'_sub : U'_dec ⊆ U_dec := fun p hp ↦ by
        have h := (hΘ_props (Θ p) (hU_norm_sub hp.2.1)).1; rwa [Θ.left_inv hp.1] at h
      let v_dec_1 : Fin 1 → E_dec → E_dec := fun _ p ↦ fderiv ℝ Θ.symm (Θ p) (v_t (Θ p))
      let D'_1 : E_dec → Submodule ℝ E_dec :=
        fun p ↦ Submodule.span ℝ (Set.range fun a ↦ v_dec_1 a p)
      have hD'_proj : ProjectableDistributionOn U'_dec V_N P_dec.f D'_1 1 := by
        rw [projectableDistributionOn_iff]
        refine ⟨hU'_open, hVN_open, v_dec_1, fun _ ↦ ?_, fun p hp ↦ ⟨?_, rfl⟩⟩
        · exact pull_proj_norm hΘ_cd hΘ_cds hΘ_P hfd_F
            (fun q (hq : q ∈ N) ↦ hU_norm_sub hq.1)
            (hv_t_cd.mono fun _ hq ↦ hq.1) hw_t_cd (fun q hq ↦ by
              refine ⟨⟨hV_box _ (hV_sub (hUV_hat q.1 hq.1.1).1) _ hq.1.2.2, ?_⟩, ?_⟩
              · rw [splitLeft_append]; exact (hUV_hat q.1 hq.1.1).1
              · simp only [w_t, v_t, splitLeft_append]
                rw [hpush_hat i (q.1, q_aux') ⟨hq.1.1, hq_aux'⟩]; rfl)
        · rw [Fintype.linearIndependent_iff]
          intro c hc a
          have h1 : c 0 • v_dec_1 0 p = 0 := by simpa using hc
          rcases smul_eq_zero.mp h1 with hc0 | hv0
          · fin_cases a; exact hc0
          · exfalso
            exact hp.2.2 (hΘs_inj (Θ p) (hU_norm_sub hp.2.1) (by simpa [v_dec_1] using hv0))
      have hD'_le_E : ∀ p ∈ U'_dec, D'_1 p ≤ seq_dec.E (j + 1) p := fun p hp ↦ by
        rw [Submodule.span_le]
        rintro _ ⟨_, rfl⟩
        have hq := hp.2.1
        have hq_box := hU_norm_sub hq
        have hq'_box : ((Θ p).1, q_aux') ∈ Box := ⟨hU_sub hq.1, hq_aux'⟩
        have hmem_E' : v_norm i ((Θ p).1, q_aux') ∈ (E_hat_j (Θ p).1).prod ⊤ := by
          rw [← hE_j ((Θ p).1, q_aux') ⟨hq.1, hq_aux'⟩]
          have hD_le := hD_le_E (Θ.symm ((Θ p).1, q_aux')) (hΘ_props _ hq'_box).1
          have hv_in : v_dec i (Θ.symm ((Θ p).1, q_aux')) ∈
              seq_dec.D (j + 1) (Θ.symm ((Θ p).1, q_aux')) := by
            rw [(hv_dec_sp _ (hΘ_props _ hq'_box).1).2]
            exact Submodule.subset_span ⟨i, rfl⟩
          exact Submodule.mem_map_of_mem (hD_le hv_in)
        have hvt_in : v_t (Θ p) ∈ (seq_dec.E (j + 1) p).map (fderiv ℝ Θ p).toLinearMap := by
          have hE_eq := hE_j (Θ p) hq
          rw [Θ.left_inv hp.1] at hE_eq
          rw [hE_eq]; exact ⟨hmem_E'.1, trivial⟩
        rcases Submodule.mem_map.mp hvt_in with ⟨u, hu, hu_eq⟩
        have h : fderiv ℝ Θ.symm (Θ p) (v_t (Θ p)) = u := by
          rw [← hu_eq]
          have hr := DFunLike.congr_fun (hΘ_fd_R (Θ p) hq_box) u
          rw [Θ.left_inv hp.1] at hr; exact hr
        change fderiv ℝ Θ.symm (Θ p) (v_t (Θ p)) ∈ seq_dec.E (j + 1) p
        rw [h]; exact hu
      have hq_box : (p_hat, p_aux) ∈ Box := ⟨hU_sub hp_hat, hp_aux⟩
      have hp_U' : Θ.symm (p_hat, p_aux) ∈ U'_dec :=
        ⟨Θ.map_target (hΘ_tgt hq_box), by
          change Θ (Θ.symm (p_hat, p_aux)) ∈ N
          rw [Θ.right_inv (hΘ_tgt hq_box)]; exact hq_N⟩
      have hle := hD_maximality U'_dec V_N D'_1 1 hU'_sub hU'_open (fun _ hx ↦ hx.1) hVN_open
        hD'_proj hD'_le_E (Θ.symm (p_hat, p_aux)) hp_U'
      rw [hmem_Dnorm (p_hat, p_aux) hq_box]
      apply hle
      refine Submodule.subset_span ⟨0, ?_⟩
      simp only [v_dec_1, Θ.right_inv (hΘ_tgt hq_box)]; rfl
  -- Step 3: Define `D_hat_j`, prove `D_norm q = (D_hat_j q.1).prod ⊤`, extract frame & maximality.
  let D_hat_j : E_hat → Submodule ℝ E_hat :=
    fun p_hat ↦ (D_norm (p_hat, p_aux₀)).comap (LinearMap.inl ℝ E_hat E_aux)
  have hDnorm_prod : ∀ q ∈ U_norm, D_norm q = (D_hat_j q.1).prod ⊤ := fun q hq ↦ by
    ext ⟨vh, va⟩
    constructor
    · intro hmem
      refine ⟨?_, trivial⟩
      change (vh, (0 : E_aux)) ∈ D_norm (q.1, p_aux₀)
      rw [hv_norm_sp q hq, Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hvh : (vh, (0 : E_aux)) = ∑ i, c i • ((v_norm i q).1, (0 : E_aux)) := by
        dsimp only [E_norm, E_hat, E_aux] at hc ⊢
        refine Prod.ext ?_ (by simp [Prod.snd_sum])
        have h1 := congrArg Prod.fst hc
        simpa [Prod.fst_sum, Prod.smul_fst] using h1.symm
      rw [hvh]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (hv_tilde_mem i q.1 hq.1 p_aux₀ hp_aux₀ q.2 hq.2)
    · rintro ⟨hmem, _⟩
      change (vh, (0 : E_aux)) ∈ D_norm (q.1, p_aux₀) at hmem
      rw [hv_norm_sp (q.1, p_aux₀) ⟨hq.1, hp_aux₀⟩,
        Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hvh : (vh, (0 : E_aux)) = ∑ i, c i • ((v_norm i (q.1, p_aux₀)).1, (0 : E_aux)) := by
        dsimp only [E_norm, E_hat, E_aux] at hc ⊢
        refine Prod.ext ?_ (by simp [Prod.snd_sum])
        have h1 := congrArg Prod.fst hc
        simpa [Prod.fst_sum, Prod.smul_fst] using h1.symm
      have h1 : (vh, (0 : E_aux)) ∈ D_norm q := by
        rw [hvh]
        exact Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (hv_tilde_mem i q.1 hq.1 q.2 hq.2 p_aux₀ hp_aux₀)
      have h2 : ((0 : E_hat), va) ∈ D_norm q := haux_le_Dnorm q hq va
      have hsum : (vh, va) = (vh, (0 : E_aux)) + ((0 : E_hat), va) := by ext <;> simp
      rw [hsum]
      exact Submodule.add_mem _ h1 h2
  have hDnorm_dim : ∀ q ∈ U_norm, Module.finrank ℝ ↥(D_norm q) = seq_dec.dimD (j + 1) :=
    fun q hq ↦ by
      have hp_U := (hΘ_props q (hU_norm_sub hq)).1
      obtain ⟨hli, _⟩ := hv_dec_sp (Θ.symm q) hp_U
      have hli' : LinearIndependent ℝ (fun i ↦ v_norm i q) :=
        hli.map' (fderiv ℝ Θ (Θ.symm q)).toLinearMap
          (LinearMap.ker_eq_bot.mpr (hΘ_inj q (hU_norm_sub hq)))
      rw [hv_norm_sp q hq, finrank_span_eq_card hli', Fintype.card_fin]
  have hDhat_dim_add : ∀ p_hat ∈ U_hat,
      Module.finrank ℝ ↥(D_hat_j p_hat) + (μ + m₂) = seq_dec.dimD (j + 1) := fun p_hat hp_hat ↦ by
    have h1 := hDnorm_dim (p_hat, p_aux₀) ⟨hp_hat, hp_aux₀⟩
    rw [hDnorm_prod (p_hat, p_aux₀) ⟨hp_hat, hp_aux₀⟩] at h1
    have hprod := LinearEquiv.finrank_eq
      (Submodule.prodEquiv (D_hat_j p_hat) (⊤ : Submodule ℝ E_aux))
    rw [Module.finrank_prod, finrank_top, Module.finrank_prod,
      Module.finrank_fin_fun, Module.finrank_fin_fun] at hprod
    rw [← hprod, h1]
  have hμm₂_le : μ + m₂ ≤ seq_dec.dimD (j + 1) := by
    have := hDhat_dim_add (x₁₀, z₀) hp₀_hat; omega
  let d_hat := seq_dec.dimD (j + 1) - (μ + m₂)
  have hDhat_dim : ∀ p_hat ∈ U_hat, Module.finrank ℝ ↥(D_hat_j p_hat) = d_hat :=
    fun p_hat hp_hat ↦ by have := hDhat_dim_add p_hat hp_hat; omega
  let v_hat_gen : Fin (seq_dec.dimD (j + 1)) → E_hat → E_hat :=
    fun i p_hat ↦ (v_norm i (p_hat, p_aux₀)).1
  have hv_hat_cd : ∀ i, ContDiffOn ℝ ∞ (v_hat_gen i) U_hat := fun i ↦
    contDiff_fst.comp_contDiffOn
      ((hv_norm_cd i).comp (contDiff_id.contDiffOn.prodMk contDiffOn_const)
        (fun p hp ↦ ⟨hp, hp_aux₀⟩))
  have hv_hat_sp : ∀ p_hat ∈ U_hat,
      D_hat_j p_hat = Submodule.span ℝ (Set.range fun i ↦ v_hat_gen i p_hat) :=
    fun p_hat hp_hat ↦ by
    apply le_antisymm
    · intro vh hvh
      change (vh, (0 : E_aux)) ∈ D_norm (p_hat, p_aux₀) at hvh
      rw [hv_norm_sp (p_hat, p_aux₀) ⟨hp_hat, hp_aux₀⟩,
        Submodule.mem_span_range_iff_exists_fun] at hvh
      obtain ⟨c, hc⟩ := hvh
      rw [Submodule.mem_span_range_iff_exists_fun]
      exact ⟨c, by simpa [v_hat_gen, Prod.fst_sum] using congrArg Prod.fst hc⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hv_tilde_mem i p_hat hp_hat p_aux₀ hp_aux₀ p_aux₀ hp_aux₀
  obtain ⟨ι_D, U_hat_1, hU1_open, hp₀_U1, hU1_sub, hιD_sp⟩ :=
    exists_subframe_of_spanning hU_hat hp₀_hat hDhat_dim v_hat_gen
      (fun i ↦ (hv_hat_cd i).continuousOn) hv_hat_sp
  let w_hat_gen : Fin (seq_dec.dimD (j + 1)) → (Fin n₁ → ℝ) → (Fin n₁ → ℝ) :=
    fun i x₁ ↦ splitLeft (w_dec i (Fin.append x₁ x₂₀))
  have hw_hat_cd : ∀ i, ContDiffOn ℝ ∞ (w_hat_gen i) V₁ := fun i ↦
    splitLeft.contDiff.comp_contDiffOn
      ((hw_dec_spec i).1.comp ((splitEquiv n₁ m₂).symm.contDiff.comp_contDiffOn
        (contDiff_id.contDiffOn.prodMk contDiffOn_const))
        (fun x₁ hx₁ ↦ hV_box x₁ (hV_sub hx₁) x₂₀ hx₂₀))
  have hDhat_proj : ProjectableDistributionOn U_hat_1 V₁ P_hat.f D_hat_j d_hat := by
    rw [projectableDistributionOn_iff]
    refine ⟨hU1_open, hV₁, fun a ↦ v_hat_gen (ι_D a), fun a ↦ ?_, hιD_sp⟩
    rw [projectableVectorFieldOn_iff]
    refine ⟨(hv_hat_cd (ι_D a)).mono hU1_sub, w_hat_gen (ι_D a), hw_hat_cd (ι_D a),
      fun p hp ↦ ⟨(hUV_hat p (hU1_sub hp)).1, ?_⟩⟩
    exact hpush_hat (ι_D a) (p, p_aux₀) ⟨hU1_sub hp, hp_aux₀⟩
  have hDhat_max : IsLargestProjectableSubdistOn U_hat_1 V₁ P_hat.f E_hat_j D_hat_j d_hat := by
    rw [isLargestProjectableSubdistOn_iff]
    refine ⟨hDhat_proj, fun p hp ↦ ?_, fun U' V' D' d' hU' hU'o hV' hV'o hD' hle p hp ↦ ?_⟩
    · intro vh hvh
      have hmem : (vh, (0 : E_aux)) ∈ (E_hat_j p).prod ⊤ := by
        rw [← hE_j (p, p_aux₀) ⟨hU1_sub hp, hp_aux₀⟩]
        have hq_box : (p, p_aux₀) ∈ Box := ⟨hU_sub (hU1_sub hp), hp_aux₀⟩
        have h1 : fderiv ℝ Θ.symm (p, p_aux₀) (vh, (0 : E_aux)) ∈
            seq_dec.D (j + 1) (Θ.symm (p, p_aux₀)) :=
          (hmem_Dnorm (p, p_aux₀) hq_box _).mp hvh
        have h2 := hD_le_E _ (hΘ_props _ hq_box).1 h1
        exact Submodule.mem_map.mpr ⟨_, h2, DFunLike.congr_fun (hΘ_fd_L (p, p_aux₀) hq_box) _⟩
      exact hmem.1
    · obtain ⟨_, _, v', hv'_proj, hv'_sp⟩ := (projectableDistributionOn_iff _ _ _ _ _).mp hD'
      let N' : Set E_norm := U' ×ˢ (By ×ˢ Bx₂p)
      have hN'_open : IsOpen N' := hU'o.prod (hBy.prod hBx₂p)
      have hN'_sub : N' ⊆ U_norm := fun _ hq ↦ ⟨hU1_sub (hU' hq.1), hq.2⟩
      let V_N' : Set (Fin (n₁ + m₂) → ℝ) := {x ∈ V_dec | splitLeft x ∈ V'}
      have hVN'_open : IsOpen V_N' := hV_dec_open.inter (hV'o.preimage splitLeft.continuous)
      let U'_dec := Θ.source ∩ Θ ⁻¹' N'
      have hU'_dec_open : IsOpen U'_dec :=
        Θ.continuousOn.isOpen_inter_preimage Θ.open_source hN'_open
      have hU'_dec_sub : U'_dec ⊆ U_dec := fun r hr ↦ by
        have h := (hΘ_props (Θ r) (hU_norm_sub (hN'_sub hr.2))).1; rwa [Θ.left_inv hr.1] at h
      let v'_dec : Fin d' → E_dec → E_dec :=
        fun a r ↦ fderiv ℝ Θ.symm (Θ r) (v' a (Θ r).1, 0)
      let D'_dec : E_dec → Submodule ℝ E_dec :=
        fun r ↦ Submodule.span ℝ (Set.range fun a ↦ v'_dec a r)
      have hD'_dec_proj : ProjectableDistributionOn U'_dec V_N' P_dec.f D'_dec d' := by
        rw [projectableDistributionOn_iff]
        refine ⟨hU'_dec_open, hVN'_open, v'_dec, fun a ↦ ?_, fun r hr ↦ ⟨?_, rfl⟩⟩
        · obtain ⟨hva_cd, wa, hwa_cd, hvwa⟩ :=
            (projectableVectorFieldOn_iff _ _ _ _).mp (hv'_proj a)
          have hvn_cd : ContDiffOn ℝ ∞ (fun q : E_norm ↦ (v' a q.1, (0 : E_aux))) N' :=
            (hva_cd.comp (contDiff_fst (𝕜 := ℝ) (E := E_hat) (F := E_aux)).contDiffOn
              (fun q (hq : q ∈ N') ↦ hq.1)).prodMk contDiffOn_const
          have hwn_cd : ContDiffOn ℝ ∞
              (fun x : Fin (n₁ + m₂) → ℝ ↦ Fin.append (wa (splitLeft x)) 0) V_N' :=
            (splitEquiv n₁ m₂).symm.contDiff.comp_contDiffOn
              ((hwa_cd.comp splitLeft.contDiff.contDiffOn (fun x (hx : x ∈ V_N') ↦ hx.2)).prodMk
                contDiffOn_const)
          exact pull_proj_norm hΘ_cd hΘ_cds hΘ_P hfd_F (hN'_sub.trans hU_norm_sub) hvn_cd hwn_cd
            (fun q hq ↦ by
              obtain ⟨hmap, hfd_a⟩ := hvwa q.1 hq.1
              refine ⟨⟨hV_box _ (hV_sub (hV' hmap)) _ hq.2.2, ?_⟩, ?_⟩
              · rw [splitLeft_append]; exact hmap
              · simp only [splitLeft_append]; rw [hfd_a]; rfl)
        · have hli_n : LinearIndependent ℝ (fun a ↦ (v' a (Θ r).1, (0 : E_aux))) :=
            (hv'_sp (Θ r).1 hr.2.1).1.map' (LinearMap.inl ℝ E_hat E_aux)
              (LinearMap.ker_eq_bot.mpr fun _ _ h ↦ congrArg Prod.fst h)
          exact hli_n.map' (fderiv ℝ Θ.symm (Θ r)).toLinearMap
            (LinearMap.ker_eq_bot.mpr (hΘs_inj (Θ r) (hU_norm_sub (hN'_sub hr.2))))
      have hD'_dec_le : ∀ r ∈ U'_dec, D'_dec r ≤ seq_dec.E (j + 1) r := fun r hr ↦ by
        rw [Submodule.span_le]
        rintro _ ⟨a, rfl⟩
        have hq_box := hU_norm_sub (hN'_sub hr.2)
        have hmem_E : (v' a (Θ r).1, (0 : E_aux)) ∈
            (seq_dec.E (j + 1) r).map (fderiv ℝ Θ r).toLinearMap := by
          have hE_eq := hE_j (Θ r) (hN'_sub hr.2)
          rw [Θ.left_inv hr.1] at hE_eq
          rw [hE_eq]
          refine ⟨hle (Θ r).1 hr.2.1 ?_, trivial⟩
          rw [(hv'_sp (Θ r).1 hr.2.1).2]
          exact Submodule.subset_span ⟨a, rfl⟩
        rcases Submodule.mem_map.mp hmem_E with ⟨u, hu, hu_eq⟩
        have h : fderiv ℝ Θ.symm (Θ r) (v' a (Θ r).1, 0) = u := by
          rw [← hu_eq]
          have hrr := DFunLike.congr_fun (hΘ_fd_R (Θ r) hq_box) u
          rw [Θ.left_inv hr.1] at hrr; exact hrr
        change fderiv ℝ Θ.symm (Θ r) (v' a (Θ r).1, 0) ∈ seq_dec.E (j + 1) r
        rw [h]; exact hu
      have hq_box : (p, p_aux₀) ∈ Box := ⟨hU_sub (hU1_sub (hU' hp)), hp_aux₀⟩
      have hr0_U' : Θ.symm (p, p_aux₀) ∈ U'_dec :=
        ⟨Θ.map_target (hΘ_tgt hq_box), by
          change Θ (Θ.symm (p, p_aux₀)) ∈ N'
          rw [Θ.right_inv (hΘ_tgt hq_box)]; exact ⟨hp, hp_aux₀⟩⟩
      have hmax := hD_maximality U'_dec V_N' D'_dec d' hU'_dec_sub hU'_dec_open (fun _ hx ↦ hx.1)
        hVN'_open hD'_dec_proj hD'_dec_le (Θ.symm (p, p_aux₀)) hr0_U'
      rw [(hv'_sp p hp).2, Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      change (v' a p, (0 : E_aux)) ∈ D_norm (p, p_aux₀)
      rw [hmem_Dnorm (p, p_aux₀) hq_box]
      apply hmax
      refine Submodule.subset_span ⟨a, ?_⟩
      simp only [v'_dec, Θ.right_inv (hΘ_tgt hq_box)]
  -- Step 4: Kernel intersection rank drops by `μ`.
  have hker_desc : ∀ d_ker, (∀ p ∈ U_dec, Module.finrank ℝ
      ↥(LinearMap.ker (fderiv ℝ P_dec.f.uncurry p).toLinearMap ⊓ seq_dec.E (j + 1) p) = d_ker) →
      ∀ p ∈ U_hat_1, Module.finrank ℝ
        ↥(LinearMap.ker (fderiv ℝ P_hat.f.uncurry p).toLinearMap ⊓ E_hat_j p) = d_ker - μ := by
    intro d_ker hker p hp
    let q : E_norm := (p, p_aux₀)
    have hq_norm : q ∈ U_norm := ⟨hU1_sub hp, hp_aux₀⟩
    have hq_box : q ∈ Box := ⟨hU_sub (hU1_sub hp), hp_aux₀⟩
    have hp_dec : Θ.symm q ∈ U_dec := (hΘ_props q hq_box).1
    let e_Θ : E_dec ≃ₗ[ℝ] E_norm :=
      LinearEquiv.ofLinearMap (fderiv ℝ Θ (Θ.symm q)).toLinearMap (fderiv ℝ Θ.symm q).toLinearMap
        (LinearMap.ext fun v ↦ DFunLike.congr_fun (hΘ_fd_L q hq_box) v)
        (LinearMap.ext fun u ↦ DFunLike.congr_fun (hΘ_fd_R q hq_box) u)
    have hmap_eq : (LinearMap.ker (fderiv ℝ P_dec.f.uncurry (Θ.symm q)).toLinearMap ⊓
        seq_dec.E (j + 1) (Θ.symm q)).map e_Θ.toLinearMap =
        (LinearMap.ker (fderiv ℝ P_hat.f.uncurry p).toLinearMap ⊓ E_hat_j p).prod
          ((⊤ : Submodule ℝ (Fin μ → ℝ)).prod (⊥ : Submodule ℝ (Fin m₂ → ℝ))) := by
      ext v
      simp only [Submodule.mem_map, Submodule.mem_inf, LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe]
      constructor
      · rintro ⟨u, ⟨hu_ker, hu_E⟩, rfl⟩
        have hv_E : e_Θ u ∈ (E_hat_j p).prod ⊤ := by
          rw [← hE_j q hq_norm]; exact Submodule.mem_map_of_mem hu_E
        have hfu := hfd_F q hq_box (e_Θ u)
        have hru : fderiv ℝ Θ.symm q (e_Θ u) = u := DFunLike.congr_fun (hΘ_fd_R q hq_box) u
        rw [hru, hu_ker] at hfu
        have h1 : fderiv ℝ P_hat.f.uncurry p (e_Θ u).1 = 0 := by
          have := congrArg splitLeft hfu.symm; simpa [splitLeft_append] using this
        have h2 : (e_Θ u).2.2 = 0 := by
          have := congrArg splitRight hfu.symm; simpa [splitRight_append] using this
        exact ⟨⟨h1, hv_E.1⟩, trivial, h2⟩
      · rintro ⟨⟨hv_ker, hv_E⟩, _, hv2⟩
        change fderiv ℝ P_hat.f.uncurry p v.1 = 0 at hv_ker
        refine ⟨e_Θ.symm v, ⟨?_, ?_⟩, e_Θ.apply_symm_apply v⟩
        · have hfu := hfd_F q hq_box v
          change fderiv ℝ P_dec.f.uncurry (Θ.symm q) (fderiv ℝ Θ.symm q v) = 0
          rw [hfu]
          change Fin.append (fderiv ℝ P_hat.f.uncurry p v.1) v.2.2 = 0
          rw [hv_ker, hv2]
          ext i; refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i
        · have hv_mem :
              v ∈ (seq_dec.E (j + 1) (Θ.symm q)).map (fderiv ℝ Θ (Θ.symm q)).toLinearMap := by
            rw [hE_j q hq_norm]; exact ⟨hv_E, trivial⟩
          rcases Submodule.mem_map.mp hv_mem with ⟨u, hu, hu_eq⟩
          have h : e_Θ.symm v = u := by
            rw [← hu_eq]; exact DFunLike.congr_fun (hΘ_fd_R q hq_box) u
          exact h ▸ hu
    have hfr1 := LinearEquiv.finrank_eq
      (e_Θ.submoduleMap (LinearMap.ker (fderiv ℝ P_dec.f.uncurry (Θ.symm q)).toLinearMap ⊓
        seq_dec.E (j + 1) (Θ.symm q)))
    rw [hker (Θ.symm q) hp_dec] at hfr1
    have hfr2 : Module.finrank ℝ
        ↥((LinearMap.ker (fderiv ℝ P_hat.f.uncurry p).toLinearMap ⊓ E_hat_j p).prod
          ((⊤ : Submodule ℝ (Fin μ → ℝ)).prod (⊥ : Submodule ℝ (Fin m₂ → ℝ)))) =
        Module.finrank ℝ ↥(LinearMap.ker (fderiv ℝ P_hat.f.uncurry p).toLinearMap ⊓ E_hat_j p) +
          μ := by
      have hp1 := LinearEquiv.finrank_eq (Submodule.prodEquiv
        (LinearMap.ker (fderiv ℝ P_hat.f.uncurry p).toLinearMap ⊓ E_hat_j p)
        ((⊤ : Submodule ℝ (Fin μ → ℝ)).prod (⊥ : Submodule ℝ (Fin m₂ → ℝ))))
      have hp2 := LinearEquiv.finrank_eq (Submodule.prodEquiv
        (⊤ : Submodule ℝ (Fin μ → ℝ)) (⊥ : Submodule ℝ (Fin m₂ → ℝ)))
      rw [Module.finrank_prod] at hp1 hp2
      rw [finrank_top, finrank_bot, Module.finrank_fin_fun, add_zero] at hp2
      omega
    have hfr_eq : Module.finrank ℝ
        ↥((LinearMap.ker (fderiv ℝ P_dec.f.uncurry (Θ.symm q)).toLinearMap ⊓
          seq_dec.E (j + 1) (Θ.symm q)).map e_Θ.toLinearMap) = d_ker := hfr1.symm
    rw [hmap_eq, hfr2] at hfr_eq
    omega
  exact ⟨U_hat_1, D_hat_j, fun a ↦ v_hat_gen (ι_D a), fun a ↦ w_hat_gen (ι_D a),
    hU1_open, hp₀_U1, hU1_sub, hμm₂_le, hDnorm_prod, hDhat_max,
    fun a ↦ hw_hat_cd (ι_D a),
    fun p hp ↦ ⟨(hιD_sp p hp).1, (hιD_sp p hp).2,
      fun a ↦ hpush_hat (ι_D a) (p, p_aux₀) ⟨hU1_sub hp, hp_aux₀⟩⟩,
    hker_desc⟩

/-- Second half of one descent step: descends `Δ_{j+2}` and `E_{j+2}` to `Δ_hat_next` and
`E_hat_next` via a local right inverse of `P_hat.f`. -/
private lemma descend_Δ_step {n₁ m₂ m₁ μ : ℕ}
    (P_dec : DiscretePlant (n₁ + m₂) (m₁ + m₂))
    {U_dec : Set ((Fin (n₁ + m₂) → ℝ) × (Fin (m₁ + m₂) → ℝ))} {V_dec : Set (Fin (n₁ + m₂) → ℝ)}
    {seq_dec : AlgorithmStep (n₁ + m₂) (m₁ + m₂)} {j : ℕ}
    (hΔ_sm : IsSmoothDistributionOn V_dec (seq_dec.Δ (j + 2)) (seq_dec.dimΔ (j + 2)))
    (hΔ_eq : ∀ p ∈ U_dec, seq_dec.Δ (j + 2) (P_dec.f p.1 p.2) =
      (seq_dec.D (j + 1) p).map (fderiv ℝ P_dec.f.uncurry p).toLinearMap)
    (hE2_eq : ∀ p ∈ U_dec, seq_dec.E (j + 2) p =
      (seq_dec.Δ (j + 2) p.1).comap
        (ContinuousLinearMap.fst ℝ (Fin (n₁ + m₂) → ℝ) (Fin (m₁ + m₂) → ℝ)).toLinearMap)
    (P_hat : DiscretePlant n₁ (m₂ + m₁ - μ))
    {x₁₀ : Fin n₁ → ℝ} {z₀ : Fin (m₂ + m₁ - μ) → ℝ} {y₀ : Fin μ → ℝ} {x₂₀ : Fin m₂ → ℝ}
    (heq_hat : IsEquilibrium P_hat x₁₀ z₀)
    (Θ : OpenPartialHomeomorph ((Fin (n₁ + m₂) → ℝ) × (Fin (m₁ + m₂) → ℝ))
      (((Fin n₁ → ℝ) × (Fin (m₂ + m₁ - μ) → ℝ)) × ((Fin μ → ℝ) × (Fin m₂ → ℝ))))
    {B₁ : Set (Fin n₁ → ℝ)} {Bz : Set (Fin (m₂ + m₁ - μ) → ℝ)}
    {By : Set (Fin μ → ℝ)} {Bx₂p : Set (Fin m₂ → ℝ)}
    (hy₀ : y₀ ∈ By) (hx₂₀ : x₂₀ ∈ Bx₂p) (hPhat_box : B₁ ×ˢ Bz ⊆ P_hat.domain)
    (hΘ_props : ∀ q ∈ (B₁ ×ˢ Bz) ×ˢ (By ×ˢ Bx₂p), Θ.symm q ∈ U_dec ∧
      splitLeft (Θ.symm q).1 = q.1.1 ∧ splitRight (Θ.symm q).1 ∈ Bx₂p ∧
      P_dec.f (Θ.symm q).1 (Θ.symm q).2 = Fin.append (P_hat.f q.1.1 q.1.2) q.2.2)
    (hV_box : ∀ x₁ ∈ B₁, ∀ x₂ ∈ Bx₂p, Fin.append x₁ x₂ ∈ V_dec)
    (hΘ_fd_L : ∀ q ∈ (B₁ ×ˢ Bz) ×ˢ (By ×ˢ Bx₂p),
      (fderiv ℝ Θ (Θ.symm q)).comp (fderiv ℝ Θ.symm q) = ContinuousLinearMap.id ℝ _)
    (hΘ_fd_R : ∀ q ∈ (B₁ ×ˢ Bz) ×ˢ (By ×ˢ Bx₂p),
      (fderiv ℝ Θ.symm q).comp (fderiv ℝ Θ (Θ.symm q)) = ContinuousLinearMap.id ℝ _)
    (hfd_F : ∀ q ∈ (B₁ ×ˢ Bz) ×ˢ (By ×ˢ Bx₂p), ∀ v,
      fderiv ℝ P_dec.f.uncurry (Θ.symm q) (fderiv ℝ Θ.symm q v) =
        Fin.append (fderiv ℝ P_hat.f.uncurry q.1 v.1) v.2.2)
    (hfd_x1 : ∀ q ∈ (B₁ ×ˢ Bz) ×ˢ (By ×ˢ Bx₂p), ∀ v, splitLeft (fderiv ℝ Θ.symm q v).1 = v.1.1)
    {U_hat U_hat_1 : Set ((Fin n₁ → ℝ) × (Fin (m₂ + m₁ - μ) → ℝ))} {V₁ : Set (Fin n₁ → ℝ)}
    (hU1_open : IsOpen U_hat_1) (hV₁ : IsOpen V₁)
    (hp₀_U1 : (x₁₀, z₀) ∈ U_hat_1) (hx₁₀_V : x₁₀ ∈ V₁)
    (hU1_sub : U_hat_1 ⊆ U_hat) (hU_sub : U_hat ⊆ B₁ ×ˢ Bz) (hV_sub : V₁ ⊆ B₁)
    {D_hat_j : ((Fin n₁ → ℝ) × (Fin (m₂ + m₁ - μ) → ℝ)) →
      Submodule ℝ ((Fin n₁ → ℝ) × (Fin (m₂ + m₁ - μ) → ℝ))}
    (hDnorm_prod : ∀ q ∈ U_hat ×ˢ (By ×ˢ Bx₂p),
      (seq_dec.D (j + 1) (Θ.symm q)).map (fderiv ℝ Θ (Θ.symm q)).toLinearMap =
        (D_hat_j q.1).prod ⊤)
    {d_hat : ℕ}
    (v_frame : Fin d_hat → ((Fin n₁ → ℝ) × (Fin (m₂ + m₁ - μ) → ℝ)) →
      ((Fin n₁ → ℝ) × (Fin (m₂ + m₁ - μ) → ℝ)))
    (w_frame : Fin d_hat → (Fin n₁ → ℝ) → (Fin n₁ → ℝ))
    (hw_cd : ∀ a, ContDiffOn ℝ ∞ (w_frame a) V₁)
    (hframe_sp : ∀ p ∈ U_hat_1, D_hat_j p = Submodule.span ℝ (Set.range fun a ↦ v_frame a p) ∧
      ∀ a, fderiv ℝ P_hat.f.uncurry p (v_frame a p) = w_frame a (P_hat.f p.1 p.2)) :
    ∃ (U_hat' : Set ((Fin n₁ → ℝ) × (Fin (m₂ + m₁ - μ) → ℝ))) (V₁' : Set (Fin n₁ → ℝ))
      (Δ_hat_next : (Fin n₁ → ℝ) → Submodule ℝ (Fin n₁ → ℝ))
      (E_hat_next : ((Fin n₁ → ℝ) × (Fin (m₂ + m₁ - μ) → ℝ)) →
        Submodule ℝ ((Fin n₁ → ℝ) × (Fin (m₂ + m₁ - μ) → ℝ))),
      IsOpen U_hat' ∧ IsOpen V₁' ∧ (x₁₀, z₀) ∈ U_hat' ∧ x₁₀ ∈ V₁' ∧
      U_hat' ⊆ U_hat_1 ∧ V₁' ⊆ V₁ ∧
      (∀ p ∈ U_hat', P_hat.f p.1 p.2 ∈ V₁' ∧ p.1 ∈ V₁') ∧
      m₂ ≤ seq_dec.dimΔ (j + 2) ∧
      IsSmoothDistributionOn V₁' Δ_hat_next (seq_dec.dimΔ (j + 2) - m₂) ∧
      (∀ p ∈ U_hat', Δ_hat_next (P_hat.f p.1 p.2) =
        (D_hat_j p).map (fderiv ℝ P_hat.f.uncurry p).toLinearMap) ∧
      (∀ p ∈ U_hat', E_hat_next p =
        (Δ_hat_next p.1).comap
          (ContinuousLinearMap.fst ℝ (Fin n₁ → ℝ) (Fin (m₂ + m₁ - μ) → ℝ)).toLinearMap) ∧
      (∀ q ∈ U_hat' ×ˢ (By ×ˢ Bx₂p),
        (seq_dec.E (j + 2) (Θ.symm q)).map (fderiv ℝ Θ (Θ.symm q)).toLinearMap =
          (E_hat_next q.1).prod ⊤) := by
  let m_hat := m₂ + m₁ - μ
  let E_hat := (Fin n₁ → ℝ) × (Fin m_hat → ℝ)
  let E_aux := (Fin μ → ℝ) × (Fin m₂ → ℝ)
  let E_norm := E_hat × E_aux
  let Box : Set E_norm := (B₁ ×ˢ Bz) ×ˢ (By ×ˢ Bx₂p)
  let e_x := splitEquiv n₁ m₂
  have hΔ_dim : ∀ x ∈ V_dec, Module.finrank ℝ ↥(seq_dec.Δ (j + 2) x) = seq_dec.dimΔ (j + 2) := by
    obtain ⟨_, w, _, hw⟩ := (isSmoothDistributionOn_iff _ _ _).mp hΔ_sm
    intro x hx; obtain ⟨hli, hsp⟩ := hw x hx
    rw [hsp, finrank_span_eq_card hli, Fintype.card_fin]
  obtain ⟨Ext_hat, h0_Ext, _, hExt_f⟩ :=
    exists_extendedPlant_around P_hat x₁₀ z₀ ((isEquilibrium_iff P_hat x₁₀ z₀).mp heq_hat).1
  let g₀ := Ext_hat.g x₁₀ z₀
  let sec_hat : (Fin n₁ → ℝ) → E_hat := fun x₁ ↦ (Ext_hat.ψx x₁ g₀, Ext_hat.ψu x₁ g₀)
  have hsec_cd : ContinuousOn sec_hat {x₁ | (x₁, g₀) ∈ Ext_hat.codomain} :=
    (Ext_hat.contDiffOn_ψx.continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hx ↦ hx)).prodMk
      (Ext_hat.contDiffOn_ψu.continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn (fun _ hx ↦ hx))
  let V₁_sec : Set (Fin n₁ → ℝ) :=
    {x₁ ∈ V₁ | (x₁, g₀) ∈ Ext_hat.codomain ∧ sec_hat x₁ ∈ U_hat_1}
  have hV1_sec_open : IsOpen V₁_sec := by
    let S_cod : Set (Fin n₁ → ℝ) := (fun x₁ ↦ (x₁, g₀)) ⁻¹' Ext_hat.codomain
    have hS_cod : IsOpen S_cod :=
      Ext_hat.isOpen_codomain.preimage (continuous_id.prodMk continuous_const)
    have h1 : IsOpen (S_cod ∩ sec_hat ⁻¹' U_hat_1) :=
      hsec_cd.isOpen_inter_preimage hS_cod hU1_open
    convert hV₁.inter h1 using 1
    ext x₁; simp only [V₁_sec, S_cod, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
  have hx₁₀_sec : x₁₀ ∈ V₁_sec := by
    have hf0 : P_hat.f x₁₀ z₀ = x₁₀ := ((isEquilibrium_iff P_hat x₁₀ z₀).mp heq_hat).2
    have hcod0 : (x₁₀, g₀) ∈ Ext_hat.codomain := by
      have h := Ext_hat.maps_into x₁₀ z₀ h0_Ext; rwa [hExt_f, hf0] at h
    have hsec0 : sec_hat x₁₀ = (x₁₀, z₀) := by
      have hL := Ext_hat.left_inv x₁₀ z₀ h0_Ext; rw [hExt_f, hf0] at hL; exact Prod.ext hL.1 hL.2
    exact ⟨hx₁₀_V, hcod0, hsec0 ▸ hp₀_U1⟩
  have hsec_rinv : ∀ x₁ ∈ V₁_sec, P_hat.f (sec_hat x₁).1 (sec_hat x₁).2 = x₁ := fun x₁ hx₁ ↦ by
    have hR := (Ext_hat.right_inv x₁ g₀ hx₁.2.1).1; simpa [sec_hat, hExt_f] using hR
  let Δ_norm : ((Fin n₁ → ℝ) × (Fin m₂ → ℝ)) → Submodule ℝ ((Fin n₁ → ℝ) × (Fin m₂ → ℝ)) :=
    fun x ↦ (seq_dec.Δ (j + 2) (Fin.append x.1 x.2)).map e_x.toLinearMap
  have hΔ_push : ∀ p_hat ∈ U_hat, ∀ x₂ ∈ Bx₂p,
      Δ_norm (P_hat.f p_hat.1 p_hat.2, x₂) =
        ((D_hat_j p_hat).map (fderiv ℝ P_hat.f.uncurry p_hat).toLinearMap).prod ⊤ := by
    intro p_hat hp_hat x₂ hx₂
    let q : E_norm := (p_hat, (y₀, x₂))
    have hq_box : q ∈ Box := ⟨hU_sub hp_hat, hy₀, hx₂⟩
    have hp_U := (hΘ_props q hq_box).1
    have hΔ1 := hΔ_eq (Θ.symm q) hp_U
    rw [(hΘ_props q hq_box).2.2.2] at hΔ1
    ext ⟨dx₁, dx₂⟩
    simp only [Δ_norm, Submodule.mem_map, ContinuousLinearMap.coe_coe, Submodule.mem_prod,
      Submodule.mem_top, and_true]
    constructor
    · rintro ⟨w, hw, hw_eq⟩
      rw [hΔ1] at hw
      rcases Submodule.mem_map.mp hw with ⟨u, hu, rfl⟩
      have hv_mem : fderiv ℝ Θ (Θ.symm q) u ∈ (D_hat_j p_hat).prod ⊤ := by
        rw [← hDnorm_prod q ⟨hp_hat, hy₀, hx₂⟩]; exact Submodule.mem_map_of_mem hu
      have hfu := hfd_F q hq_box (fderiv ℝ Θ (Θ.symm q) u)
      have hru : fderiv ℝ Θ.symm q (fderiv ℝ Θ (Θ.symm q) u) = u :=
        DFunLike.congr_fun (hΘ_fd_R q hq_box) u
      rw [hru] at hfu
      have hdx1 : fderiv ℝ P_hat.f.uncurry p_hat (fderiv ℝ Θ (Θ.symm q) u).1 = dx₁ := by
        have h := congrArg Prod.fst hw_eq
        change splitLeft (fderiv ℝ P_dec.f.uncurry (Θ.symm q) u) = dx₁ at h
        rw [hfu, splitLeft_append] at h; exact h
      exact ⟨(fderiv ℝ Θ (Θ.symm q) u).1, hv_mem.1, hdx1⟩
    · rintro ⟨vh, hvh, rfl⟩
      have hv_mem : (vh, ((0 : Fin μ → ℝ), dx₂)) ∈
          (seq_dec.D (j + 1) (Θ.symm q)).map (fderiv ℝ Θ (Θ.symm q)).toLinearMap := by
        rw [hDnorm_prod q ⟨hp_hat, hy₀, hx₂⟩]; exact ⟨hvh, trivial⟩
      rcases Submodule.mem_map.mp hv_mem with ⟨u, hu, hu_eq⟩
      have hru : fderiv ℝ Θ.symm q (vh, ((0 : Fin μ → ℝ), dx₂)) = u := by
        rw [← hu_eq]; exact DFunLike.congr_fun (hΘ_fd_R q hq_box) u
      refine ⟨fderiv ℝ P_dec.f.uncurry (Θ.symm q) (fderiv ℝ Θ.symm q (vh, (0, dx₂))),
        hΔ1 ▸ Submodule.mem_map_of_mem (hru.symm ▸ hu), ?_⟩
      rw [hfd_F q hq_box (vh, (0, dx₂))]
      exact Prod.ext (splitLeft_append _ _) (splitRight_append _ _)
  let Δ_hat_next : (Fin n₁ → ℝ) → Submodule ℝ (Fin n₁ → ℝ) :=
    fun x₁ ↦ (Δ_norm (x₁, x₂₀)).comap (LinearMap.inl ℝ (Fin n₁ → ℝ) (Fin m₂ → ℝ))
  have hΔnorm_prod : ∀ x₁ ∈ V₁_sec, ∀ x₂ ∈ Bx₂p,
      Δ_norm (x₁, x₂) = (Δ_hat_next x₁).prod ⊤ := fun x₁ hx₁ x₂ hx₂ ↦ by
    have h1 := hΔ_push (sec_hat x₁) (hU1_sub hx₁.2.2) x₂ hx₂
    have h2 := hΔ_push (sec_hat x₁) (hU1_sub hx₁.2.2) x₂₀ hx₂₀
    rw [hsec_rinv x₁ hx₁] at h1 h2
    have hΔ_eq_push : Δ_hat_next x₁ =
        (D_hat_j (sec_hat x₁)).map (fderiv ℝ P_hat.f.uncurry (sec_hat x₁)).toLinearMap := by
      ext v
      simp only [Δ_hat_next, Submodule.mem_comap, LinearMap.inl_apply, h2, Submodule.mem_prod,
        Submodule.mem_top, and_true]
    rw [hΔ_eq_push, h1]
  have hΔhat_push : ∀ p_hat ∈ U_hat, P_hat.f p_hat.1 p_hat.2 ∈ V₁_sec →
      Δ_hat_next (P_hat.f p_hat.1 p_hat.2) =
        (D_hat_j p_hat).map (fderiv ℝ P_hat.f.uncurry p_hat).toLinearMap := fun p_hat hp_hat _ ↦ by
    have h := hΔ_push p_hat hp_hat x₂₀ hx₂₀
    ext v
    simp only [Δ_hat_next, Submodule.mem_comap, LinearMap.inl_apply, h, Submodule.mem_prod,
      Submodule.mem_top, and_true]
  have hΔhat_dim_add : ∀ x₁ ∈ V₁_sec,
      Module.finrank ℝ ↥(Δ_hat_next x₁) + m₂ = seq_dec.dimΔ (j + 2) := fun x₁ hx₁ ↦ by
    have h1 : Module.finrank ℝ ↥(Δ_norm (x₁, x₂₀)) = seq_dec.dimΔ (j + 2) := by
      have heq_fr := LinearEquiv.finrank_eq
        (e_x.toLinearEquiv.submoduleMap (seq_dec.Δ (j + 2) (Fin.append x₁ x₂₀)))
      rw [← heq_fr, hΔ_dim _ (hV_box x₁ (hV_sub hx₁.1) x₂₀ hx₂₀)]
    rw [hΔnorm_prod x₁ hx₁ x₂₀ hx₂₀] at h1
    have hprod := LinearEquiv.finrank_eq
      (Submodule.prodEquiv (Δ_hat_next x₁) (⊤ : Submodule ℝ (Fin m₂ → ℝ)))
    rw [Module.finrank_prod, finrank_top, Module.finrank_fin_fun] at hprod
    rw [← hprod, h1]
  have hm₂_le : m₂ ≤ seq_dec.dimΔ (j + 2) := by
    have := hΔhat_dim_add x₁₀ hx₁₀_sec; omega
  let d_Δ := seq_dec.dimΔ (j + 2) - m₂
  have hΔhat_dim : ∀ x₁ ∈ V₁_sec, Module.finrank ℝ ↥(Δ_hat_next x₁) = d_Δ :=
    fun x₁ hx₁ ↦ by have := hΔhat_dim_add x₁ hx₁; omega
  have hw_hat_sp : ∀ x₁ ∈ V₁_sec,
      Δ_hat_next x₁ = Submodule.span ℝ (Set.range fun a : Fin d_hat ↦ w_frame a x₁) := by
    intro x₁ hx₁
    have h1 := hΔhat_push (sec_hat x₁) (hU1_sub hx₁.2.2) (by rwa [hsec_rinv x₁ hx₁])
    rw [hsec_rinv x₁ hx₁] at h1
    rw [h1, (hframe_sp (sec_hat x₁) hx₁.2.2).1, Submodule.map_span, ← Set.range_comp]
    congr 1; apply congrArg Set.range; funext a
    simp only [Function.comp_apply, ContinuousLinearMap.coe_coe]
    have h := (hframe_sp (sec_hat x₁) hx₁.2.2).2 a
    rwa [hsec_rinv x₁ hx₁] at h
  obtain ⟨ι_Δ, V₁', hV1'_open, hx₁₀_V1', hV1'_sub, hιΔ_sp⟩ :=
    exists_subframe_of_spanning hV1_sec_open hx₁₀_sec hΔhat_dim w_frame
      (fun a ↦ (hw_cd a).continuousOn.mono fun _ hx ↦ hx.1) hw_hat_sp
  have hΔhat_smooth : IsSmoothDistributionOn V₁' Δ_hat_next d_Δ := by
    rw [isSmoothDistributionOn_iff]
    exact ⟨hV1'_open, fun b ↦ w_frame (ι_Δ b),
      fun b ↦ (hw_cd (ι_Δ b)).mono (hV1'_sub.trans fun _ hx ↦ hx.1), hιΔ_sp⟩
  let U_hat' : Set E_hat := {p ∈ U_hat_1 | P_hat.f p.1 p.2 ∈ V₁' ∧ p.1 ∈ V₁'}
  have hU'_open : IsOpen U_hat' := by
    have h1 : IsOpen (U_hat_1 ∩ P_hat.f.uncurry ⁻¹' V₁') :=
      (P_hat.contDiffOn_f.continuousOn.mono
        (hU1_sub.trans (hU_sub.trans hPhat_box))).isOpen_inter_preimage hU1_open hV1'_open
    have h2 : IsOpen (Prod.fst ⁻¹' V₁' : Set E_hat) := hV1'_open.preimage continuous_fst
    convert h1.inter h2 using 1
    ext p; simp only [U_hat', Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      Function.uncurry]; tauto
  have hp₀_U' : (x₁₀, z₀) ∈ U_hat' := by
    have hf0 : P_hat.f x₁₀ z₀ = x₁₀ := ((isEquilibrium_iff P_hat x₁₀ z₀).mp heq_hat).2
    exact ⟨hp₀_U1, by change P_hat.f x₁₀ z₀ ∈ V₁'; rw [hf0]; exact hx₁₀_V1', hx₁₀_V1'⟩
  let E_hat_next : E_hat → Submodule ℝ E_hat :=
    fun p ↦ (Δ_hat_next p.1).comap
      (ContinuousLinearMap.fst ℝ (Fin n₁ → ℝ) (Fin m_hat → ℝ)).toLinearMap
  have hE_next : ∀ q ∈ U_hat' ×ˢ (By ×ˢ Bx₂p),
      (seq_dec.E (j + 2) (Θ.symm q)).map (fderiv ℝ Θ (Θ.symm q)).toLinearMap =
        (E_hat_next q.1).prod ⊤ := by
    intro q hq
    have hq_box : q ∈ Box := ⟨hU_sub (hU1_sub hq.1.1), hq.2⟩
    have hp_U := (hΘ_props q hq_box).1
    have hx1_eq : splitLeft (Θ.symm q).1 = q.1.1 := (hΘ_props q hq_box).2.1
    have hx2_mem : splitRight (Θ.symm q).1 ∈ Bx₂p := (hΘ_props q hq_box).2.2.1
    ext v
    simp only [Submodule.mem_map, ContinuousLinearMap.coe_coe, Submodule.mem_prod,
      Submodule.mem_top, and_true, E_hat_next, Submodule.mem_comap]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [hE2_eq (Θ.symm q) hp_U, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.coe_fst'] at hu
      have hΔm : e_x u.1 ∈ Δ_norm (splitLeft (Θ.symm q).1, splitRight (Θ.symm q).1) := by
        simp only [Δ_norm, append_split]; exact Submodule.mem_map_of_mem hu
      rw [hx1_eq, hΔnorm_prod q.1.1 (hV1'_sub hq.1.2.2) _ hx2_mem] at hΔm
      have hfd1 := hfd_x1 q hq_box (fderiv ℝ Θ (Θ.symm q) u)
      have hru : fderiv ℝ Θ.symm q (fderiv ℝ Θ (Θ.symm q) u) = u :=
        DFunLike.congr_fun (hΘ_fd_R q hq_box) u
      rw [hru] at hfd1
      change ((fderiv ℝ Θ (Θ.symm q) u).1).1 ∈ Δ_hat_next q.1.1
      rw [← hfd1]; exact hΔm.1
    · intro hv
      change v.1.1 ∈ Δ_hat_next q.1.1 at hv
      refine ⟨fderiv ℝ Θ.symm q v, ?_, DFunLike.congr_fun (hΘ_fd_L q hq_box) v⟩
      rw [hE2_eq (Θ.symm q) hp_U, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.coe_fst']
      have hΔm : e_x (fderiv ℝ Θ.symm q v).1 ∈
          Δ_norm (splitLeft (Θ.symm q).1, splitRight (Θ.symm q).1) := by
        rw [hx1_eq, hΔnorm_prod q.1.1 (hV1'_sub hq.1.2.2) _ hx2_mem]
        exact ⟨by simpa [e_x, splitEquiv, hfd_x1 q hq_box v] using hv, trivial⟩
      simp only [Δ_norm, append_split, Submodule.mem_map] at hΔm
      rcases hΔm with ⟨w, hw, hw_eq⟩
      exact (e_x.injective hw_eq) ▸ hw
  exact ⟨U_hat', V₁', Δ_hat_next, E_hat_next, hU'_open, hV1'_open, hp₀_U', hx₁₀_V1',
    fun _ hp ↦ hp.1, hV1'_sub.trans fun _ hx ↦ hx.1, fun _ hp ↦ hp.2, hm₂_le, hΔhat_smooth,
    fun p hp ↦ hΔhat_push p (hU1_sub hp.1) (hV1'_sub hp.2.1), fun _ _ ↦ rfl, hE_next⟩

/-- Quotient descent of an `AlgorithmSequenceOn` and its constant-rank kernel intersection
condition from a decomposed plant `P_dec` to the reduced plant `P_hat`. -/
theorem algorithmSequenceOn_descend_decomposed {n₁ m₂ m₁ μ : ℕ}
    (P_dec : DiscretePlant (n₁ + m₂) (m₁ + m₂))
    {x₁₀ : Fin n₁ → ℝ} {x₂₀ : Fin m₂ → ℝ} {u₁₀ : Fin m₁ → ℝ} {u₂₀ : Fin m₂ → ℝ}
    (heq : IsEquilibrium P_dec (Fin.append x₁₀ x₂₀) (Fin.append u₁₀ u₂₀))
    {U_dec : Set ((Fin (n₁ + m₂) → ℝ) × (Fin (m₁ + m₂) → ℝ))}
    {V_dec : Set (Fin (n₁ + m₂) → ℝ)}
    {seq_dec : AlgorithmStep (n₁ + m₂) (m₁ + m₂)}
    (hseq_dec : AlgorithmSequenceOn U_dec V_dec P_dec.f seq_dec)
    (hp₀_U : (Fin.append x₁₀ x₂₀, Fin.append u₁₀ u₂₀) ∈ U_dec)
    (hU_dec_dom : U_dec ⊆ P_dec.domain)
    (hΔ1_flat : ∀ x ∈ V_dec,
      seq_dec.Δ 1 x = LinearMap.ker (splitLeft (a := n₁) (b := m₂)).toLinearMap)
    (hker_dec : ∀ k : ℕ, ∃ d : ℕ, ∀ p ∈ U_dec, Module.finrank ℝ
      ↥(LinearMap.ker (fderiv ℝ P_dec.f.uncurry p).toLinearMap ⊓ seq_dec.E k p) = d)
    {kbar : ℕ} (hkbar : 2 ≤ kbar)
    (hdimE_full : seq_dec.dimE (kbar - 1) = (n₁ + m₂) + (m₁ + m₂))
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
    ∃ (U_hat : Set ((Fin n₁ → ℝ) × (Fin (m₂ + m₁ - μ) → ℝ))) (V_hat : Set (Fin n₁ → ℝ))
      (seq_hat : AlgorithmStep n₁ (m₂ + m₁ - μ)),
      (x₁₀, (Ψ (x₁₀, x₂₀, u₁₀)).2.1) ∈ U_hat ∧
      U_hat ⊆ P_hat.domain ∧
      IsEquilibrium P_hat x₁₀ (Ψ (x₁₀, x₂₀, u₁₀)).2.1 ∧
      AlgorithmSequenceOn U_hat V_hat P_hat.f seq_hat ∧
      (∀ k : ℕ, ∃ d : ℕ, ∀ p ∈ U_hat, Module.finrank ℝ
        ↥(LinearMap.ker (fderiv ℝ P_hat.f.uncurry p).toLinearMap ⊓ seq_hat.E k p) = d) ∧
      seq_hat.dimE (kbar - 2) = n₁ + (m₂ + m₁ - μ) := by
  let m_hat := m₂ + m₁ - μ
  let E_hat := (Fin n₁ → ℝ) × (Fin m_hat → ℝ)
  let E_aux := (Fin μ → ℝ) × (Fin m₂ → ℝ)
  let E_norm := E_hat × E_aux
  let z₀ := (Ψ (x₁₀, x₂₀, u₁₀)).2.1
  let y₀ := (Ψ (x₁₀, x₂₀, u₁₀)).2.2
  obtain ⟨hU_dec_open, hV_dec_open, hUV_dec, _, _, hsteps_dec⟩ :=
    (algorithmSequenceOn_iff _ _ _ _).mp hseq_dec
  have hx₀_V : Fin.append x₁₀ x₂₀ ∈ V_dec := (hUV_dec _ hp₀_U).2
  obtain ⟨Θ, B₁, Bz, By, Bx₂p, hB₁, hBz, hBy, hBx₂p, hx₁₀_B, hz₀_B, hy₀_B, hx₂₀_B,
      hB₁_W, hBz_W, _, hΘ_tgt, hΘ_cd, hΘ_cds, hΘ_props, hV_box, heq_hat⟩ :=
    exists_norm_diffeo P_dec heq hU_dec_open hV_dec_open hp₀_U hx₀_V
      hU₁ hU₂ hV₁_in hV₂_in hx₁₀ hx₂₀ hu₁₀ hu₂₀ hf_dec hf₂_cd hf₂_inj
      Q Ψ hΨ_src hΨ_cd hΨ_cds hΨ_form hW₁ hWz hWy hbox hΨ0 P_hat hPhat_dom hconst_y
  have hPhat_box : B₁ ×ˢ Bz ⊆ P_hat.domain := fun p hp ↦ hPhat_dom ⟨hB₁_W hp.1, hBz_W hp.2⟩
  let Box : Set E_norm := (B₁ ×ˢ Bz) ×ˢ (By ×ˢ Bx₂p)
  have hBox_open : IsOpen Box := (hB₁.prod hBz).prod (hBy.prod hBx₂p)
  have hΘ_fd_L : ∀ q ∈ Box,
      (fderiv ℝ Θ (Θ.symm q)).comp (fderiv ℝ Θ.symm q) = ContinuousLinearMap.id ℝ E_norm :=
    fun q hq ↦ by
      have hqt := hΘ_tgt hq
      exact Θ.fderiv_comp_fderiv_symm hqt
        ((hΘ_cd.contDiffAt (Θ.open_source.mem_nhds (Θ.map_target hqt))).differentiableAt (by simp))
        ((hΘ_cds.contDiffAt (Θ.open_target.mem_nhds hqt)).differentiableAt (by simp))
  have hΘ_fd_R : ∀ q ∈ Box,
      (fderiv ℝ Θ.symm q).comp (fderiv ℝ Θ (Θ.symm q)) = ContinuousLinearMap.id ℝ _ :=
    fun q hq ↦ by
      have hqt := hΘ_tgt hq
      exact Θ.fderiv_symm_comp_fderiv hqt
        ((hΘ_cd.contDiffAt (Θ.open_source.mem_nhds (Θ.map_target hqt))).differentiableAt (by simp))
        ((hΘ_cds.contDiffAt (Θ.open_target.mem_nhds hqt)).differentiableAt (by simp))
  have hfd_F : ∀ q ∈ Box, ∀ v : E_norm,
      fderiv ℝ P_dec.f.uncurry (Θ.symm q) (fderiv ℝ Θ.symm q v) =
        Fin.append (fderiv ℝ P_hat.f.uncurry q.1 v.1) v.2.2 := fun q hq v ↦ by
    have hqt := hΘ_tgt hq
    have hPdec_d := (P_dec.contDiffOn_f.contDiffAt
      (P_dec.isOpen_domain.mem_nhds (hU_dec_dom (hΘ_props q hq).1))).differentiableAt (by simp)
    have hΘs_d := (hΘ_cds.contDiffAt (Θ.open_target.mem_nhds hqt)).differentiableAt (by simp)
    have hPhat_d := (P_hat.contDiffOn_f.contDiffAt
      (P_hat.isOpen_domain.mem_nhds (hPhat_box hq.1))).differentiableAt (by simp)
    have h1 : HasFDerivAt (P_dec.f.uncurry ∘ Θ.symm)
        ((fderiv ℝ P_dec.f.uncurry (Θ.symm q)).comp (fderiv ℝ Θ.symm q)) q :=
      hPdec_d.hasFDerivAt.comp q hΘs_d.hasFDerivAt
    have h2 : HasFDerivAt (fun r : E_norm ↦ Fin.append (P_hat.f r.1.1 r.1.2) r.2.2)
        ((splitEquiv n₁ m₂).symm.toContinuousLinearMap.comp ((fderiv ℝ P_hat.f.uncurry q.1).comp
          (ContinuousLinearMap.fst ℝ E_hat E_aux) |>.prod
          ((ContinuousLinearMap.snd ℝ (Fin μ → ℝ) (Fin m₂ → ℝ)).comp
            (ContinuousLinearMap.snd ℝ E_hat E_aux)))) q := by
      have h_app : (fun r : E_norm ↦ Fin.append (P_hat.f r.1.1 r.1.2) r.2.2) =
          (splitEquiv n₁ m₂).symm ∘ fun r : E_norm ↦ (P_hat.f.uncurry r.1, r.2.2) := rfl
      rw [h_app]
      exact (splitEquiv n₁ m₂).symm.toContinuousLinearMap.hasFDerivAt.comp q
        ((hPhat_d.hasFDerivAt.comp q (ContinuousLinearMap.fst ℝ E_hat E_aux).hasFDerivAt).prodMk
          ((ContinuousLinearMap.snd ℝ (Fin μ → ℝ) (Fin m₂ → ℝ)).hasFDerivAt.comp q
            (ContinuousLinearMap.snd ℝ E_hat E_aux).hasFDerivAt))
    have hev : (P_dec.f.uncurry ∘ Θ.symm) =ᶠ[𝓝 q]
        (fun r : E_norm ↦ Fin.append (P_hat.f r.1.1 r.1.2) r.2.2) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Box, hBox_open.mem_nhds hq, fun r hr ↦ (hΘ_props r hr).2.2.2⟩
    exact DFunLike.congr_fun (h1.unique (h2.congr_of_eventuallyEq hev)) v
  have hfd_x1 : ∀ q ∈ Box, ∀ v : E_norm, splitLeft (fderiv ℝ Θ.symm q v).1 = v.1.1 :=
    fun q hq v ↦ by
      have hqt := hΘ_tgt hq
      have hΘs_d := (hΘ_cds.contDiffAt (Θ.open_target.mem_nhds hqt)).differentiableAt (by simp)
      have h1 : HasFDerivAt (fun r : E_norm ↦ splitLeft (Θ.symm r).1)
          (splitLeft.comp ((ContinuousLinearMap.fst ℝ (Fin (n₁ + m₂) → ℝ)
            (Fin (m₁ + m₂) → ℝ)).comp (fderiv ℝ Θ.symm q))) q := by
        change HasFDerivAt
          ((splitLeft : (Fin (n₁ + m₂) → ℝ) →L[ℝ] (Fin n₁ → ℝ)) ∘
            ((ContinuousLinearMap.fst ℝ (Fin (n₁ + m₂) → ℝ) (Fin (m₁ + m₂) → ℝ)) ∘ Θ.symm)) _ q
        exact splitLeft.hasFDerivAt.comp q
          ((ContinuousLinearMap.fst ℝ (Fin (n₁ + m₂) → ℝ)
            (Fin (m₁ + m₂) → ℝ)).hasFDerivAt.comp q hΘs_d.hasFDerivAt)
      have h2 : HasFDerivAt (fun r : E_norm ↦ r.1.1)
          ((ContinuousLinearMap.fst ℝ (Fin n₁ → ℝ) (Fin m_hat → ℝ)).comp
            (ContinuousLinearMap.fst ℝ E_hat E_aux)) q := by
        change HasFDerivAt
          ((ContinuousLinearMap.fst ℝ (Fin n₁ → ℝ) (Fin m_hat → ℝ)) ∘
            (ContinuousLinearMap.fst ℝ E_hat E_aux)) _ q
        exact (ContinuousLinearMap.fst ℝ (Fin n₁ → ℝ) (Fin m_hat → ℝ)).hasFDerivAt.comp q
          (ContinuousLinearMap.fst ℝ E_hat E_aux).hasFDerivAt
      have hev : (fun r : E_norm ↦ splitLeft (Θ.symm r).1) =ᶠ[𝓝 q] (fun r : E_norm ↦ r.1.1) :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Box, hBox_open.mem_nhds hq, fun r hr ↦ (hΘ_props r hr).2.1⟩
      exact DFunLike.congr_fun (h1.unique (h2.congr_of_eventuallyEq hev)) v
  let E_hat_0 : E_hat → Submodule ℝ E_hat :=
    fun _ ↦ Submodule.span ℝ (Set.range fun j : Fin m_hat ↦ ((0 : Fin n₁ → ℝ), Pi.single j 1))
  have hE0_iff : ∀ p : E_hat, ∀ v : E_hat, v ∈ E_hat_0 p ↔ v.1 = 0 := fun _ v ↦ by
    dsimp only [E_hat, E_hat_0]
    constructor
    · intro hv
      rw [Submodule.mem_span_range_iff_exists_fun] at hv
      obtain ⟨c, rfl⟩ := hv
      simp [Prod.fst_sum]
    · intro hv1
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨v.2, Prod.ext ?_ ?_⟩
      · simp [Prod.fst_sum, hv1]
      · ext j; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  -- Finite induction for `r` steps (`r = 0, ..., kbar - 2`).
  have hfin_ind : ∀ r : ℕ,
      ∃ (U_r : Set E_hat) (V_r : Set (Fin n₁ → ℝ))
        (E_r D_r : ℕ → E_hat → Submodule ℝ E_hat)
        (Δ_r : ℕ → (Fin n₁ → ℝ) → Submodule ℝ (Fin n₁ → ℝ))
        (dimE_r dimD_r dimΔ_r : ℕ → ℕ),
        IsOpen U_r ∧ IsOpen V_r ∧ (x₁₀, z₀) ∈ U_r ∧ x₁₀ ∈ V_r ∧
        U_r ⊆ B₁ ×ˢ Bz ∧ V_r ⊆ B₁ ∧ (∀ p ∈ U_r, P_hat.f p.1 p.2 ∈ V_r ∧ p.1 ∈ V_r) ∧
        dimE_r 0 = m_hat ∧ (∀ p ∈ U_r, E_r 0 p = E_hat_0 p) ∧
        (∀ q ∈ U_r ×ˢ (By ×ˢ Bx₂p),
          (seq_dec.E (r + 1) (Θ.symm q)).map (fderiv ℝ Θ (Θ.symm q)).toLinearMap =
            (E_r r q.1).prod ⊤) ∧
        (∀ j < r,
          IsLargestProjectableSubdistOn U_r V_r P_hat.f (E_r j) (D_r j) (dimD_r j) ∧
          IsSmoothDistributionOn V_r (Δ_r (j + 1)) (dimΔ_r (j + 1)) ∧
          (∀ p ∈ U_r, Δ_r (j + 1) (P_hat.f p.1 p.2) =
            (D_r j p).map (fderiv ℝ P_hat.f.uncurry p).toLinearMap) ∧
          dimE_r (j + 1) = dimΔ_r (j + 1) + m_hat ∧
          (∀ p ∈ U_r, E_r (j + 1) p =
            (Δ_r (j + 1) p.1).comap
              (ContinuousLinearMap.fst ℝ (Fin n₁ → ℝ) (Fin m_hat → ℝ)).toLinearMap) ∧
          (∃ d : ℕ, ∀ p ∈ U_r, Module.finrank ℝ
            ↥(LinearMap.ker (fderiv ℝ P_hat.f.uncurry p).toLinearMap ⊓ E_r j p) = d)) := by
    intro r
    induction r with
    | zero =>
      let U_0 : Set E_hat := (B₁ ×ˢ Bz) ∩ P_hat.f.uncurry ⁻¹' B₁
      have hU0_open : IsOpen U_0 :=
        (P_hat.contDiffOn_f.continuousOn.mono hPhat_box).isOpen_inter_preimage
          (hB₁.prod hBz) hB₁
      have hp0_U0 : (x₁₀, z₀) ∈ U_0 := by
        have hf0 : P_hat.f x₁₀ z₀ = x₁₀ := ((isEquilibrium_iff P_hat x₁₀ z₀).mp heq_hat).2
        exact ⟨⟨hx₁₀_B, hz₀_B⟩, by change P_hat.f x₁₀ z₀ ∈ B₁; rw [hf0]; exact hx₁₀_B⟩
      refine ⟨U_0, B₁, fun _ ↦ E_hat_0, fun _ _ ↦ ⊥, fun _ _ ↦ ⊥, fun _ ↦ m_hat,
        fun _ ↦ 0, fun _ ↦ 0, hU0_open, hB₁, hp0_U0, hx₁₀_B, Set.inter_subset_left, Subset.rfl,
        fun p hp ↦ ⟨hp.2, hp.1.1⟩, rfl, fun _ _ ↦ rfl, fun q hq ↦ ?_, fun j hj ↦ by omega⟩
      have hq_box : q ∈ Box := ⟨hq.1.1, hq.2⟩
      have hp_U : Θ.symm q ∈ U_dec := (hΘ_props q hq_box).1
      have hE1_eq := (hsteps_dec 0).2.2.2.2 (Θ.symm q) hp_U
      ext v
      simp only [Submodule.mem_map, ContinuousLinearMap.coe_coe, Submodule.mem_prod,
        Submodule.mem_top, and_true, hE0_iff]
      constructor
      · rintro ⟨u, hu, rfl⟩
        rw [hE1_eq, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
          ContinuousLinearMap.coe_fst', hΔ1_flat _ (hUV_dec _ hp_U).2,
          LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hu
        have h1 := hfd_x1 q hq_box (fderiv ℝ Θ (Θ.symm q) u)
        have hru : fderiv ℝ Θ.symm q (fderiv ℝ Θ (Θ.symm q) u) = u :=
          DFunLike.congr_fun (hΘ_fd_R q hq_box) u
        rw [hru, hu] at h1; exact h1.symm
      · intro hv1
        refine ⟨fderiv ℝ Θ.symm q v, ?_, DFunLike.congr_fun (hΘ_fd_L q hq_box) v⟩
        rw [hE1_eq, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
          ContinuousLinearMap.coe_fst', hΔ1_flat _ (hUV_dec _ hp_U).2,
          LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hfd_x1 q hq_box v, hv1]
    | succ r ih =>
      obtain ⟨U_r, V_r, E_r, D_r, Δ_r, dimE_r, dimD_r, dimΔ_r, hUr, hVr, hp0_r, hx0_r,
        hUr_sub, hVr_sub, hUV_r, hdim0, hE0, hEr_norm, hlt_r⟩ := ih
      obtain ⟨hD_r, hΔ_sm_r, hΔ_eq_r, _, hE2_eq_r⟩ := hsteps_dec (r + 1)
      obtain ⟨U_1, D_s, vf, wf, hU1, hp0_1, hU1_sub, _, hDnorm_s, hD_s, hwf_cd, hfr_sp, hker_s⟩ :=
        descend_D_step P_dec hV_dec_open hD_r P_hat Θ hBy hBx₂p hy₀_B hx₂₀_B hΘ_tgt hΘ_cd hΘ_cds
          hΘ_props hV_box hΘ_fd_L hΘ_fd_R hfd_F hUr hVr hp0_r hUr_sub hVr_sub hUV_r
          (E_r r) hEr_norm
      obtain ⟨U_s, V_s, Δ_s, E_s, hUs, hVs, hp0_s, hx0_s, hUs_1, hVs_sub, hUV_s, _, hΔ_s,
        hΔ_push_s, hE_next_s, hEs_norm⟩ :=
        descend_Δ_step P_dec hΔ_sm_r hΔ_eq_r hE2_eq_r P_hat heq_hat Θ hy₀_B hx₂₀_B hPhat_box
          hΘ_props hV_box hΘ_fd_L hΘ_fd_R hfd_F hfd_x1 hU1 hVr hp0_1 hx0_r hU1_sub hUr_sub
          hVr_sub hDnorm_s vf wf hwf_cd (fun p hp ↦ ⟨(hfr_sp p hp).2.1, (hfr_sp p hp).2.2⟩)
      have hUs_sub : U_s ⊆ U_r := hUs_1.trans hU1_sub
      let E_r' : ℕ → E_hat → Submodule ℝ E_hat := fun k ↦ if k = r + 1 then E_s else E_r k
      let D_r' : ℕ → E_hat → Submodule ℝ E_hat := fun k ↦ if k = r then D_s else D_r k
      let Δ_r' : ℕ → (Fin n₁ → ℝ) → Submodule ℝ (Fin n₁ → ℝ) :=
        fun k ↦ if k = r + 1 then Δ_s else Δ_r k
      let dimD_r' : ℕ → ℕ := fun k ↦ if k = r then seq_dec.dimD (r + 1) - (μ + m₂) else dimD_r k
      let dimΔ_r' : ℕ → ℕ := fun k ↦ if k = r + 1 then seq_dec.dimΔ (r + 2) - m₂ else dimΔ_r k
      let dimE_r' : ℕ → ℕ :=
        fun k ↦ if k = r + 1 then (seq_dec.dimΔ (r + 2) - m₂) + m_hat else dimE_r k
      refine ⟨U_s, V_s, E_r', D_r', Δ_r', dimE_r', dimD_r', dimΔ_r',
        hUs, hVs, hp0_s, hx0_s, hUs_sub.trans hUr_sub, hVs_sub.trans hVr_sub, hUV_s,
        by simp [dimE_r', hdim0], fun p hp ↦ by simp [E_r', hE0 p (hUs_sub hp)],
        fun q hq ↦ by simpa [E_r'] using hEs_norm q hq, fun j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | hj_eq
      · obtain ⟨hDj, hΔj, hpushj, hdimEj, hEj, hkerj⟩ := hlt_r j hjlt
        have hne1 : j ≠ r := by omega
        have hne2 : j ≠ r + 1 := by omega
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [E_r', D_r', dimD_r', hne1, hne2] using
            isLargestProjectableSubdistOn_mono hDj hUs hVs hUs_sub hVs_sub
              (fun p hp ↦ (hUV_s p hp).1)
        · simpa [Δ_r', dimΔ_r', hne1] using isSmoothDistributionOn_mono hΔj hVs hVs_sub
        · intro p hp; simpa [Δ_r', D_r', hne1] using hpushj p (hUs_sub hp)
        · simpa [dimE_r', dimΔ_r', hne1] using hdimEj
        · intro p hp; simpa [E_r', Δ_r', hne1] using hEj p (hUs_sub hp)
        · obtain ⟨d, hd⟩ := hkerj
          refine ⟨d, fun p hp ↦ ?_⟩
          have hEq : E_r' j p = E_r j p := by simp [E_r', hne2]
          rw [hEq]; exact hd p (hUs_sub hp)
      · subst hj_eq
        obtain ⟨d_ker, hd_ker⟩ := hker_dec (j + 1)
        refine ⟨?_, by simpa [Δ_r', dimΔ_r'] using hΔ_s,
          fun p hp ↦ by simpa [Δ_r', D_r'] using hΔ_push_s p hp,
          by simp [dimE_r', dimΔ_r'],
          fun p hp ↦ by simpa [E_r', Δ_r'] using hE_next_s p hp,
          ⟨d_ker - μ, fun p hp ↦ by
            have hEq : E_r' j p = E_r j p := by simp [E_r']
            rw [hEq]; exact hker_s d_ker hd_ker p (hUs_1 hp)⟩⟩
        simpa [E_r', D_r', dimD_r'] using
          isLargestProjectableSubdistOn_mono hD_s hUs hVs hUs_1 hVs_sub (fun p hp ↦ (hUV_s p hp).1)
  -- Run finite induction for `K := kbar - 2` steps and patch the `⊤`-tail for `k ≥ K`.
  let K := kbar - 2
  obtain ⟨U_K, V_K, E_K, D_K, Δ_K, dimE_K, dimD_K, dimΔ_K, hUK, hVK, hp0_K, hx0_K,
    hUK_sub, _, hUV_K, hdim0_K, hE0_K, hEK_norm, hlt_K⟩ := hfin_ind K
  have hEK_top : ∀ p ∈ U_K, E_K K p = ⊤ := fun p hp ↦ by
    have hK1 : K + 1 = kbar - 1 := by omega
    have hq_box : (p, (y₀, x₂₀)) ∈ Box := ⟨hUK_sub hp, hy₀_B, hx₂₀_B⟩
    have hp_U : Θ.symm (p, (y₀, x₂₀)) ∈ U_dec := (hΘ_props _ hq_box).1
    have hsm_E := hseq_dec.isSmoothDistributionOn_E (kbar - 1)
    obtain ⟨_, v, _, hv⟩ := (isSmoothDistributionOn_iff _ _ _).mp hsm_E
    obtain ⟨hli, hsp⟩ := hv (Θ.symm (p, (y₀, x₂₀))) hp_U
    have hE_top : seq_dec.E (kbar - 1) (Θ.symm (p, (y₀, x₂₀))) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        rw [hsp, finrank_span_eq_card hli, Fintype.card_fin, hdimE_full,
          Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun])
    have hnorm := hEK_norm (p, (y₀, x₂₀)) ⟨hp, hy₀_B, hx₂₀_B⟩
    rw [hK1, hE_top] at hnorm
    ext vh
    simp only [Submodule.mem_top, iff_true]
    have hmem : (vh, (0 : E_aux)) ∈ (⊤ : Submodule ℝ _).map
        (fderiv ℝ Θ (Θ.symm (p, (y₀, x₂₀)))).toLinearMap :=
      Submodule.mem_map.mpr ⟨fderiv ℝ Θ.symm (p, (y₀, x₂₀)) (vh, 0), trivial,
        DFunLike.congr_fun (hΘ_fd_L (p, (y₀, x₂₀)) hq_box) (vh, 0)⟩
    rw [hnorm] at hmem; exact hmem.1
  obtain ⟨U_top, V_top, hU_top, hV_top, hp0_top, _, hUV_top, hproj_top⟩ :=
    projectableDistributionOn_top_of_discretePlant P_hat heq_hat
  let U_fin : Set E_hat := U_K ∩ U_top
  let V_fin : Set (Fin n₁ → ℝ) := V_K ∩ V_top
  have hU_fin : IsOpen U_fin := hUK.inter hU_top
  have hV_fin : IsOpen V_fin := hVK.inter hV_top
  have hp0_fin : (x₁₀, z₀) ∈ U_fin := ⟨hp0_K, hp0_top⟩
  have hU_fin_dom : U_fin ⊆ P_hat.domain := Set.inter_subset_left.trans (hUK_sub.trans hPhat_box)
  have hUV_fin : ∀ p ∈ U_fin, P_hat.f p.1 p.2 ∈ V_fin ∧ p.1 ∈ V_fin :=
    fun p hp ↦ ⟨⟨(hUV_K p hp.1).1, (hUV_top p hp.2).1⟩, ⟨(hUV_K p hp.1).2, (hUV_top p hp.2).2⟩⟩
  let seq_hat : AlgorithmStep n₁ m_hat :=
    { E := fun k ↦ if k < K then E_K k else fun _ ↦ ⊤
      D := fun k ↦ if k < K then D_K k else fun _ ↦ ⊤
      Δ := fun k ↦ if k ≤ K then Δ_K k else fun _ ↦ ⊤
      dimE := fun k ↦ if k < K then dimE_K k else n₁ + m_hat
      dimD := fun k ↦ if k < K then dimD_K k else n₁ + m_hat
      dimΔ := fun k ↦ if k ≤ K then dimΔ_K k else n₁ }
  have hE_eq_EK : ∀ k ≤ K, ∀ p ∈ U_fin, seq_hat.E k p = E_K k p := fun k hk p hp ↦ by
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · simp [seq_hat, hlt]
    · simp [seq_hat, hEK_top p hp.1]
  have hdim_top_if0 : K = 0 → n₁ = 0 := fun hK0 ↦ by
    have h0 := hEK_top (x₁₀, z₀) hp0_K
    rw [hK0, hE0_K (x₁₀, z₀) hp0_K] at h0
    have hfr : Module.finrank ℝ ↥(E_hat_0 (x₁₀, z₀)) = n₁ + m_hat := by
      rw [h0, finrank_top, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
    have hfr0 : Module.finrank ℝ ↥(E_hat_0 (x₁₀, z₀)) = m_hat := by
      have hli : LinearIndependent ℝ
          (fun j : Fin m_hat ↦ ((0 : Fin n₁ → ℝ), Pi.single j (1 : ℝ))) :=
        (Pi.linearIndependent_single_one (Fin m_hat) ℝ).map'
          (LinearMap.inr ℝ (Fin n₁ → ℝ) (Fin m_hat → ℝ)) (by ext x; simp)
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    omega
  refine ⟨U_fin, V_fin, seq_hat, hp0_fin, hU_fin_dom, heq_hat, ?_, ?_, by simp [seq_hat, K, m_hat]⟩
  · rw [algorithmSequenceOn_iff]
    refine ⟨hU_fin, hV_fin, hUV_fin, ?_, ?_, fun k ↦ ?_⟩
    · by_cases h0 : 0 < K
      · simp [seq_hat, h0, hdim0_K, m_hat]
      · have hK0 : K = 0 := by omega
        have hn1 : n₁ = 0 := hdim_top_if0 hK0
        simp [seq_hat, hK0, hn1, m_hat]
    · intro p hp
      rw [hE_eq_EK 0 (Nat.zero_le K) p hp, hE0_K p hp.1]
    · by_cases hk : k < K
      · obtain ⟨hDk, hΔk, hpushk, hdimEk, hEk, _⟩ := hlt_K k hk
        have hk1_le : k + 1 ≤ K := hk
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simpa [seq_hat, hk] using
            isLargestProjectableSubdistOn_mono hDk hU_fin hV_fin Set.inter_subset_left
              Set.inter_subset_left (fun p hp ↦ (hUV_fin p hp).1)
        · simpa [seq_hat, hk1_le] using
            isSmoothDistributionOn_mono hΔk hV_fin Set.inter_subset_left
        · intro p hp; simpa [seq_hat, hk, hk1_le] using hpushk p hp.1
        · by_cases hk1 : k + 1 < K
          · simp [seq_hat, hk1, hk1_le, hdimEk, m_hat]
          · have hk1_eq : k + 1 = K := by omega
            have hEK_fin : Module.finrank ℝ ↥(E_K K (x₁₀, z₀)) = n₁ + m_hat := by
              rw [hEK_top (x₁₀, z₀) hp0_K, finrank_top, Module.finrank_prod,
                Module.finrank_fin_fun, Module.finrank_fin_fun]
            have hΔK_fin : Module.finrank ℝ ↥(Δ_K K x₁₀) = dimΔ_K K := by
              obtain ⟨_, w, _, hw⟩ := (isSmoothDistributionOn_iff _ _ _).mp hΔk
              obtain ⟨hli, hsp⟩ := hw x₁₀ hx0_K
              rw [← hk1_eq, hsp, finrank_span_eq_card hli, Fintype.card_fin]
            have hE_comap := hEk (x₁₀, z₀) hp0_K
            rw [hk1_eq] at hE_comap
            have hfr_comap : Module.finrank ℝ ↥(E_K K (x₁₀, z₀)) = dimΔ_K K + m_hat := by
              let e_c : ↥(E_K K (x₁₀, z₀)) ≃ₗ[ℝ] (↥(Δ_K K x₁₀) × (Fin m_hat → ℝ)) :=
                { toFun := fun v ↦ (⟨v.1.1, (SetLike.ext_iff.mp hE_comap v.1).mp v.2⟩, v.1.2)
                  invFun := fun w ↦ ⟨(w.1.1, w.2), (SetLike.ext_iff.mp hE_comap _).mpr w.1.2⟩
                  map_add' := fun _ _ ↦ rfl
                  map_smul' := fun _ _ ↦ rfl
                  left_inv := fun _ ↦ rfl
                  right_inv := fun _ ↦ rfl }
              rw [LinearEquiv.finrank_eq e_c, Module.finrank_prod, hΔK_fin, Module.finrank_fin_fun]
            simp only [seq_hat, hk1, ↓reduceIte, hk1_le]
            rw [hk1_eq]; omega
        · intro p hp
          rw [hE_eq_EK (k + 1) hk1_le p hp]
          simpa [seq_hat, hk1_le] using hEk p hp.1
      · have hnot1 : ¬(k + 1 < K) := by omega
        have hnot2 : ¬(k + 1 ≤ K) := by omega
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp only [seq_hat, hk, ↓reduceIte]
          rw [isLargestProjectableSubdistOn_iff]
          exact ⟨projectableDistributionOn_mono hproj_top hU_fin hV_fin Set.inter_subset_right
            Set.inter_subset_right (fun p hp ↦ (hUV_fin p hp).1),
            fun _ _ ↦ le_top, fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ le_top⟩
        · simp only [seq_hat, hnot2, ↓reduceIte]
          rw [isSmoothDistributionOn_iff]
          refine ⟨hV_fin, fun i _ ↦ Pi.single i (1 : ℝ), fun _ ↦ contDiffOn_const, fun _ _ ↦ ?_⟩
          have hli := Pi.linearIndependent_single_one (Fin n₁) ℝ
          exact ⟨hli, (Submodule.eq_top_of_finrank_eq
            (by rw [finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_fin_fun])).symm⟩
        · intro p hp
          simp only [seq_hat, hk, hnot2, ↓reduceIte]
          exact (LinearMap.range_eq_top.mpr (surjective_fderiv_of_discretePlant P_hat
            (hU_fin_dom hp))).symm.trans (Submodule.map_top _).symm
        · simp [seq_hat, hnot1, hnot2, m_hat]
        · intro p _
          simp [seq_hat, hnot1, hnot2]
  · intro k
    by_cases hk : k < K
    · obtain ⟨d, hd⟩ := (hlt_K k hk).2.2.2.2.2
      refine ⟨d, fun p hp ↦ ?_⟩
      have hEq : seq_hat.E k p = E_K k p := by simp [seq_hat, hk]
      rw [hEq]; exact hd p hp.1
    · refine ⟨m_hat, fun p hp ↦ ?_⟩
      have hEq : seq_hat.E k p = ⊤ := by simp [seq_hat, hk]
      rw [hEq, inf_top_eq]
      have hrn := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ P_hat.f.uncurry p).toLinearMap
      rw [LinearMap.range_eq_top.mpr (surjective_fderiv_of_discretePlant P_hat (hU_fin_dom hp)),
        finrank_top, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
      omega

end PaperLib.Dynamics.DiscreteTime
