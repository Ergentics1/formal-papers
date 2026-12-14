/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.DiscreteTimeFlatness.Basic
public import PaperLib.Optimization.Control.DiscreteTimeFlatness.RedundantInput

import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# State-Only Forward-Flatness and Lifting Across Decomposition Steps

Defines `StateForwardFlat` (a simplified state-only forward-flat representation for a
`DiscretePlant`, avoiding extension coordinates) together with:
- `StateForwardFlat.toFlatRepresentation`: converts `StateForwardFlat` into a `FlatRepresentation`
  with `Q₁ = Q₂ = R₁ = 0` and state-only flat output `φ(x)`.
- `exists_stateForwardFlat_zero`: base case `n = 0`.
- `StateForwardFlat.pullback_diffeo`: invariance under local `C^∞` state/fiberwise-input
  diffeomorphisms.
- `StateForwardFlat.lift_decomposed`: lifts a state-only forward-flat representation of a reduced
  subsystem `x₁⁺ = f_hat(x₁, z)` back across redundant-input elimination
  `Ψ(x₁, x₂, u₁) = (x₁, z, Q x₂)` and endogenous dynamic feedback `x₂⁺ = f₂(x₁, x₂, u₁, u₂)`.
-/

public section

namespace PaperLib.Dynamics.DiscreteTime

open _root_.Dynamics.DiscreteTime
open Filter Function Set Topology
open scoped ContDiff

/-- State-only forward-flat representation (`Q₁ = Q₂ = R₁ = 0`) of a discrete-time plant `P`
around `(x₀, u₀)` with flat output `y = φ(x)` depending solely on the state `x`. -/
structure StateForwardFlat {n m : ℕ} (P : DiscretePlant n m)
    (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ) (R₂ : Fin m → ℕ) where
  /-- Open neighborhood of the equilibrium state `x₀`. -/
  stateNbhd : Set (Fin n → ℝ)
  /-- Open neighborhood of the equilibrium input `u₀`. -/
  inputNbhd : Set (Fin m → ℝ)
  /-- Open neighborhood of the flat-output jet for the state parameterization `Fx`. -/
  fxNbhd : Set (ShiftJet m (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1))
  /-- Open neighborhood of the flat-output jet for the input parameterization `Fu`. -/
  flatNbhd : Set (ShiftJet m (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ)))
  isOpen_stateNbhd : IsOpen stateNbhd
  isOpen_inputNbhd : IsOpen inputNbhd
  isOpen_fxNbhd : IsOpen fxNbhd
  isOpen_flatNbhd : IsOpen flatNbhd
  x₀_mem_stateNbhd : x₀ ∈ stateNbhd
  u₀_mem_inputNbhd : u₀ ∈ inputNbhd
  nbhd_subset_domain : stateNbhd ×ˢ inputNbhd ⊆ P.domain
  /-- Smooth state-only flat-output map `y = φ(x)`. -/
  φ : (Fin n → ℝ) → (Fin m → ℝ)
  /-- Smooth state parameterization `x(k) = Fx(y_{[0, R₂ - 1]}(k))`. -/
  Fx : ShiftJet m (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) → (Fin n → ℝ)
  /-- Smooth input parameterization `u(k) = Fu(y_{[0, R₂]}(k))`. -/
  Fu : ShiftJet m (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ)) → (Fin m → ℝ)
  contDiffOn_φ : ContDiffOn ℝ ∞ φ stateNbhd
  contDiffOn_Fx : ContDiffOn ℝ ∞ Fx fxNbhd
  contDiffOn_Fu : ContDiffOn ℝ ∞ Fu flatNbhd
  flatNbhd_compat : ∀ w ∈ flatNbhd,
    shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega) w ∈ fxNbhd ∧ Fu w ∈ inputNbhd
  Fx_mem_stateNbhd : ∀ w ∈ fxNbhd, Fx w ∈ stateNbhd
  eq_consistent :
    let y₀ := φ x₀
    let y₀_jet := trajJet (fun _ ↦ y₀) (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ)) 0
    y₀_jet ∈ flatNbhd ∧
      Fx (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega) y₀_jet) = x₀ ∧ Fu y₀_jet = u₀
  traj_to_flat_Fx : ∀ (t₀ : ℤ) (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ),
    (∀ t : ℤ, t₀ ≤ t → t ≤ t₀ + (((Finset.univ.sup R₂ : ℕ) : ℤ) - 1) →
      (x t, u t) ∈ P.domain ∧ x (t + 1) = P.f (x t) (u t)) →
    x t₀ ∈ stateNbhd →
    (∀ t : ℤ, t₀ ≤ t → t ≤ t₀ + (((Finset.univ.sup R₂ : ℕ) : ℤ) - 1) →
      x t ∈ stateNbhd ∧ u t ∈ inputNbhd) →
    let y := fun t ↦ φ (x t)
    trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) t₀ ∈ fxNbhd ∧
      Fx (trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) t₀) = x t₀
  traj_to_flat : ∀ (t₀ : ℤ) (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ),
    (∀ t : ℤ, t₀ ≤ t → t ≤ t₀ + ((Finset.univ.sup R₂ : ℕ) : ℤ) →
      (x t, u t) ∈ P.domain ∧ x (t + 1) = P.f (x t) (u t)) →
    (∀ t : ℤ, t₀ ≤ t → t ≤ t₀ + ((Finset.univ.sup R₂ : ℕ) : ℤ) →
      x t ∈ stateNbhd ∧ u t ∈ inputNbhd) →
    let y := fun t ↦ φ (x t)
    trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ)) t₀ ∈ flatNbhd ∧
      Fx (trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) t₀) = x t₀ ∧
      Fu (trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ)) t₀) = u t₀
  flat_to_step : ∀ (t₀ : ℤ) (y : ℤ → Fin m → ℝ),
    let w := trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ)) t₀
    w ∈ flatNbhd →
    (shiftJetStep (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1))
      (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega) w) ∈ fxNbhd →
    let x := fun t ↦ Fx (trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) t)
    let u := Fu w
    (x t₀, u) ∈ P.domain ∧ x (t₀ + 1) = P.f (x t₀) u ∧
      x t₀ ∈ stateNbhd ∧ u ∈ inputNbhd
  flat_to_output : ∀ (t₀ : ℤ) (y : ℤ → Fin m → ℝ),
    trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ)) t₀ ∈ flatNbhd →
    φ (Fx (trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) t₀)) = y t₀

/-- Converts a `StateForwardFlat` representation of `E.toDiscretePlant` into a
`FlatRepresentation E x₀ u₀ 0 0 0 R₂` whose flat output depends only on the state `x`. -/
noncomputable def StateForwardFlat.toFlatRepresentation {n m : ℕ}
    {E : ExtendedPlant n m} {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {R₂ : Fin m → ℕ}
    (F : StateForwardFlat E.toDiscretePlant x₀ u₀ R₂) :
    FlatRepresentation E x₀ u₀ 0 0 0 R₂ where
  stateNbhd := F.stateNbhd
  inputNbhd := F.inputNbhd
  extNbhd := Set.univ
  fxNbhd := F.fxNbhd
  flatNbhd := F.flatNbhd
  isOpen_stateNbhd := F.isOpen_stateNbhd
  isOpen_inputNbhd := F.isOpen_inputNbhd
  isOpen_extNbhd := isOpen_univ
  isOpen_fxNbhd := F.isOpen_fxNbhd
  isOpen_flatNbhd := F.isOpen_flatNbhd
  x₀_mem_stateNbhd := F.x₀_mem_stateNbhd
  u₀_mem_inputNbhd := F.u₀_mem_inputNbhd
  g_mem_extNbhd := trivial
  nbhd_subset_domain := F.nbhd_subset_domain
  φ := fun _ x _ _ ↦ F.φ x
  Fx := F.Fx
  Fu := F.Fu
  contDiffOn_φ := F.contDiffOn_φ.comp
    (contDiff_fst.comp (contDiff_fst.comp contDiff_snd)).contDiffOn
    (fun _ h ↦ h.2.1.1)
  contDiffOn_Fx := F.contDiffOn_Fx
  contDiffOn_Fu := F.contDiffOn_Fu
  flatNbhd_compat := F.flatNbhd_compat
  Fx_mem_stateNbhd := F.Fx_mem_stateNbhd
  eq_consistent := F.eq_consistent
  traj_to_flat_Fx := fun t₀ x u ζ htraj hx₀ hnbhd ↦ by
    have hsup0 : Finset.univ.sup (0 : Fin m → ℕ) = 0 := by simp
    refine F.traj_to_flat_Fx t₀ x u (fun t ht1 ht2 ↦ ?_) hx₀ (fun t ht1 ht2 ↦ ?_)
    · have ht := (isExtendedTrajectoryOn_iff E _ _ x u ζ).mp htraj t
        (by simpa [hsup0] using ht1) (by simpa [hsup0] using ht2)
      exact ⟨ht.1, ht.2.1⟩
    · have hn := hnbhd t (by simpa [hsup0] using ht1) (by simpa [hsup0] using ht2)
      exact ⟨hn.1, hn.2.1⟩
  traj_to_flat := fun t₀ x u ζ htraj hnbhd ↦ by
    have hsup0 : Finset.univ.sup (0 : Fin m → ℕ) = 0 := by simp
    refine F.traj_to_flat t₀ x u (fun t ht1 ht2 ↦ ?_) (fun t ht1 ht2 ↦ ?_)
    · have ht := (isExtendedTrajectoryOn_iff E _ _ x u ζ).mp htraj t
        (by simpa [hsup0] using ht1) (by simpa [hsup0] using ht2)
      exact ⟨ht.1, ht.2.1⟩
    · have hn := hnbhd t (by simpa [hsup0] using ht1) (by simpa [hsup0] using ht2)
      exact ⟨hn.1, hn.2.1⟩
  flat_to_step := fun t₀ y hw hw_next ↦ by
    obtain ⟨hdom, hdyn, hx, hu⟩ := F.flat_to_step t₀ y hw hw_next
    exact ⟨hdom, hdyn, hx, hu, trivial⟩
  flat_to_output := fun t₀ y hw ↦ by
    have hsup0 : Finset.univ.sup (0 : Fin m → ℕ) = 0 := by simp
    exact F.flat_to_output t₀ y (hw t₀ (by simp [hsup0]) (by simp [hsup0]))

/-- The flat-output map of `F.toFlatRepresentation` depends only on the state `x`. -/
@[simp]
theorem StateForwardFlat.toFlatRepresentation_φ {n m : ℕ}
    {E : ExtendedPlant n m} {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {R₂ : Fin m → ℕ}
    (F : StateForwardFlat E.toDiscretePlant x₀ u₀ R₂) (ζ_jet x u u_jet) :
    F.toFlatRepresentation.φ ζ_jet x u u_jet = F.φ x := by rfl

/-- Base case `n = 0`: every `0`-state discrete plant has `m = 0` and admits a trivial
`StateForwardFlat` representation. -/
theorem exists_stateForwardFlat_zero {m : ℕ} (P : DiscretePlant 0 m)
    (x₀ : Fin 0 → ℝ) (u₀ : Fin m → ℝ) (heq : IsEquilibrium P x₀ u₀) :
    ∃ (R₂ : Fin m → ℕ), Nonempty (StateForwardFlat P x₀ u₀ R₂) := by
  have hm0 : m = 0 := by
    have hdom : (x₀, u₀) ∈ P.domain := ((isEquilibrium_iff P x₀ u₀).mp heq).1
    have hfu_diff : DifferentiableAt ℝ (fun u' ↦ P.f x₀ u') u₀ :=
      ((P.contDiffOn_f.contDiffAt (P.isOpen_domain.mem_nhds hdom)).differentiableAt (by simp)).comp
        u₀ ((differentiableAt_const x₀).prodMk differentiableAt_id)
    have hinj := (rank_jacU_eq_m_iff_injective hfu_diff).mp (P.rank_jacU x₀ u₀ hdom)
    have hle := LinearMap.finrank_le_finrank_of_injective
      (f := (fderiv ℝ (fun u' ↦ P.f x₀ u') u₀).toLinearMap) hinj
    simp only [Module.finrank_fin_fun] at hle
    omega
  subst hm0
  have hdom : (x₀, u₀) ∈ P.domain := ((isEquilibrium_iff P x₀ u₀).mp heq).1
  refine ⟨0, ⟨{
    stateNbhd := Set.univ
    inputNbhd := Set.univ
    fxNbhd := Set.univ
    flatNbhd := Set.univ
    isOpen_stateNbhd := isOpen_univ
    isOpen_inputNbhd := isOpen_univ
    isOpen_fxNbhd := isOpen_univ
    isOpen_flatNbhd := isOpen_univ
    x₀_mem_stateNbhd := trivial
    u₀_mem_inputNbhd := trivial
    nbhd_subset_domain := fun p _ ↦ by
      have : p = (x₀, u₀) := Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      rwa [this]
    φ := fun _ ↦ 0
    Fx := fun _ ↦ x₀
    Fu := fun _ ↦ u₀
    contDiffOn_φ := contDiffOn_const
    contDiffOn_Fx := contDiffOn_const
    contDiffOn_Fu := contDiffOn_const
    flatNbhd_compat := fun _ _ ↦ ⟨trivial, trivial⟩
    Fx_mem_stateNbhd := fun _ _ ↦ trivial
    eq_consistent := ⟨trivial, rfl, rfl⟩
    traj_to_flat_Fx := fun _ _ _ _ _ _ ↦ ⟨trivial, Subsingleton.elim _ _⟩
    traj_to_flat := fun _ _ _ _ _ ↦ ⟨trivial, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    flat_to_step := fun _ _ _ _ ↦
      ⟨hdom, Subsingleton.elim _ _, trivial, trivial⟩
    flat_to_output := fun _ _ _ ↦ Subsingleton.elim _ _
  }⟩⟩

/-- Pulls back a `StateForwardFlat` representation along a local `C^∞` state diffeomorphism `Φ_x`
and fiberwise state-input diffeomorphism `Φ_xu` conjugating `P` to `P'`. -/
theorem StateForwardFlat.pullback_diffeo {n m : ℕ}
    {P P' : DiscretePlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {x₀' : Fin n → ℝ} {u₀' : Fin m → ℝ}
    {R₂ : Fin m → ℕ}
    (Φ_x : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ))
    (Φ_xu : OpenPartialHomeomorph ((Fin n → ℝ) × (Fin m → ℝ)) ((Fin n → ℝ) × (Fin m → ℝ)))
    (hx₀_src : x₀ ∈ Φ_x.source) (hΦ_x0 : Φ_x x₀ = x₀')
    (hΦ_x_cd : ContDiffOn ℝ ∞ Φ_x Φ_x.source)
    (hΦ_x_cds : ContDiffOn ℝ ∞ Φ_x.symm Φ_x.target)
    (hxu₀_src : (x₀, u₀) ∈ Φ_xu.source) (hΦ_xu0 : Φ_xu (x₀, u₀) = (x₀', u₀'))
    (hΦ_xu_sub : Φ_xu.source ⊆ P.domain)
    (hΦ_xu_sub' : Φ_xu.target ⊆ P'.domain)
    (hΦ_xu_cds : ContDiffOn ℝ ∞ Φ_xu.symm Φ_xu.target)
    (hΦ_fiber : ∀ p ∈ Φ_xu.source, (Φ_xu p).1 = Φ_x p.1)
    (hΦ_conj : ∀ p ∈ Φ_xu.source, Φ_x (P.f p.1 p.2) = P'.f (Φ_xu p).1 (Φ_xu p).2)
    (hPf₀ : P.f x₀ u₀ ∈ Φ_x.source)
    (F' : StateForwardFlat P' x₀' u₀' R₂) :
    Nonempty (StateForwardFlat P x₀ u₀ R₂) := by
  -- Build a product neighborhood `U_x ×ˢ U_u ⊆ Φ_xu.source` mapping into
  -- `F'.stateNbhd ×ˢ F'.inputNbhd` with `P.f` landing in `Φ_x.source`.
  let W_xu : Set ((Fin n → ℝ) × (Fin m → ℝ)) :=
    (Φ_xu.source ∩ Φ_xu ⁻¹' (F'.stateNbhd ×ˢ F'.inputNbhd)) ∩
      (Φ_x.source ×ˢ Set.univ) ∩ (P.domain ∩ P.f.uncurry ⁻¹' Φ_x.source)
  have hW_open : IsOpen W_xu := by
    have h1 : IsOpen (Φ_xu.source ∩ Φ_xu ⁻¹' (F'.stateNbhd ×ˢ F'.inputNbhd)) :=
      Φ_xu.continuousOn_toFun.isOpen_inter_preimage Φ_xu.open_source
        (F'.isOpen_stateNbhd.prod F'.isOpen_inputNbhd)
    have h2 : IsOpen (P.domain ∩ P.f.uncurry ⁻¹' Φ_x.source) :=
      P.contDiffOn_f.continuousOn.isOpen_inter_preimage P.isOpen_domain Φ_x.open_source
    exact (h1.inter (Φ_x.open_source.prod isOpen_univ)).inter h2
  have hW_mem : (x₀, u₀) ∈ W_xu := by
    refine ⟨⟨⟨hxu₀_src, ?_⟩, hx₀_src, trivial⟩, hΦ_xu_sub hxu₀_src, hPf₀⟩
    rw [Set.mem_preimage, hΦ_xu0]
    exact ⟨F'.x₀_mem_stateNbhd, F'.u₀_mem_inputNbhd⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW_open (x₀, u₀) hW_mem
  let U_x : Set (Fin n → ℝ) := Metric.ball x₀ r
  let U_u : Set (Fin m → ℝ) := Metric.ball u₀ r
  have hbox : ∀ x ∈ U_x, ∀ u ∈ U_u, (x, u) ∈ W_xu := fun x hx u hu ↦
    hball (by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (Metric.mem_ball.mp hx) (Metric.mem_ball.mp hu))
  have hUx_sub : U_x ⊆ Φ_x.source := fun x hx ↦
    (hbox x hx u₀ (Metric.mem_ball_self hr)).1.2.1
  have hUx_maps : Set.MapsTo Φ_x U_x F'.stateNbhd := fun x hx ↦ by
    have hm := hbox x hx u₀ (Metric.mem_ball_self hr)
    have hf := hΦ_fiber (x, u₀) hm.1.1.1
    rw [← hf]
    exact hm.1.1.2.1
  -- Pull back `fxNbhd` and `flatNbhd`.
  let Ux' : Set (Fin n → ℝ) := Φ_x.target ∩ Φ_x.symm ⁻¹' U_x
  have hUx'_open : IsOpen Ux' :=
    Φ_x.continuousOn_invFun.isOpen_inter_preimage Φ_x.open_target Metric.isOpen_ball
  let Uxu' : Set ((Fin n → ℝ) × (Fin m → ℝ)) := Φ_xu.target ∩ Φ_xu.symm ⁻¹' (U_x ×ˢ U_u)
  have hUxu'_open : IsOpen Uxu' :=
    Φ_xu.continuousOn_invFun.isOpen_inter_preimage Φ_xu.open_target
      (Metric.isOpen_ball.prod Metric.isOpen_ball)
  let fxNbhd : Set (ShiftJet m (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1)) :=
    F'.fxNbhd ∩ F'.Fx ⁻¹' Ux'
  have hfx_open : IsOpen fxNbhd :=
    F'.contDiffOn_Fx.continuousOn.isOpen_inter_preimage F'.isOpen_fxNbhd hUx'_open
  let proj := shiftJetProj (m := m) (A := fun _ ↦ (0 : ℤ)) (B := fun j ↦ (R₂ j : ℤ))
    (A' := fun _ ↦ (0 : ℤ)) (B' := fun j ↦ (R₂ j : ℤ) - 1) (fun _ ↦ le_rfl) (fun j ↦ by omega)
  let flatNbhd : Set (ShiftJet m (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ))) :=
    F'.flatNbhd ∩ proj ⁻¹' fxNbhd ∩
      (fun w ↦ (F'.Fx (proj w), F'.Fu w)) ⁻¹' Uxu'
  have hflat_open : IsOpen flatNbhd := by
    have h1 : IsOpen (F'.flatNbhd ∩ proj ⁻¹' fxNbhd) :=
      F'.isOpen_flatNbhd.inter (hfx_open.preimage proj.continuous)
    have hpair_cont : ContinuousOn (fun w ↦ (F'.Fx (proj w), F'.Fu w))
        (F'.flatNbhd ∩ proj ⁻¹' fxNbhd) :=
      (F'.contDiffOn_Fx.continuousOn.comp proj.continuous.continuousOn
        (fun w (hw : w ∈ F'.flatNbhd ∩ proj ⁻¹' fxNbhd) ↦ hw.2.1)).prodMk
        (F'.contDiffOn_Fu.continuousOn.mono Set.inter_subset_left)
    exact hpair_cont.isOpen_inter_preimage h1 hUxu'_open
  let φ : (Fin n → ℝ) → (Fin m → ℝ) := fun x ↦ F'.φ (Φ_x x)
  let Fx : ShiftJet m (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) → (Fin n → ℝ) :=
    fun w ↦ Φ_x.symm (F'.Fx w)
  let Fu : ShiftJet m (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ)) → (Fin m → ℝ) :=
    fun w ↦ (Φ_xu.symm (F'.Fx (proj w), F'.Fu w)).2
  have hcd_φ : ContDiffOn ℝ ∞ φ U_x :=
    F'.contDiffOn_φ.comp (hΦ_x_cd.mono hUx_sub) hUx_maps
  have hcd_Fx : ContDiffOn ℝ ∞ Fx fxNbhd :=
    hΦ_x_cds.comp (F'.contDiffOn_Fx.mono Set.inter_subset_left)
      (fun w (hw : w ∈ fxNbhd) ↦ hw.2.1)
  have hcd_Fu : ContDiffOn ℝ ∞ Fu flatNbhd := by
    have hpair_cd : ContDiffOn ℝ ∞ (fun w ↦ (F'.Fx (proj w), F'.Fu w)) flatNbhd :=
      ((F'.contDiffOn_Fx.comp proj.contDiff.contDiffOn
        (fun w (hw : w ∈ flatNbhd) ↦ hw.1.2.1)).prodMk
        (F'.contDiffOn_Fu.mono (fun w (hw : w ∈ flatNbhd) ↦ hw.1.1)))
    exact contDiff_snd.comp_contDiffOn
      (hΦ_xu_cds.comp hpair_cd (fun w (hw : w ∈ flatNbhd) ↦ hw.2.1))
  refine ⟨{
    stateNbhd := U_x
    inputNbhd := U_u
    fxNbhd := fxNbhd
    flatNbhd := flatNbhd
    isOpen_stateNbhd := Metric.isOpen_ball
    isOpen_inputNbhd := Metric.isOpen_ball
    isOpen_fxNbhd := hfx_open
    isOpen_flatNbhd := hflat_open
    x₀_mem_stateNbhd := Metric.mem_ball_self hr
    u₀_mem_inputNbhd := Metric.mem_ball_self hr
    nbhd_subset_domain := fun p hp ↦ hΦ_xu_sub (hbox p.1 hp.1 p.2 hp.2).1.1.1
    φ := φ
    Fx := Fx
    Fu := Fu
    contDiffOn_φ := hcd_φ
    contDiffOn_Fx := hcd_Fx
    contDiffOn_Fu := hcd_Fu
    flatNbhd_compat := fun w hw ↦ ⟨hw.1.2, hw.2.2.2⟩
    Fx_mem_stateNbhd := fun w hw ↦ hw.2.2
    eq_consistent := by
      obtain ⟨hjet, hFx0, hFu0⟩ := F'.eq_consistent
      have hy0 : φ x₀ = F'.φ x₀' := by simp only [φ, hΦ_x0]
      have hfx0 : shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega)
          (trajJet (fun _ ↦ φ x₀) (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ)) 0) ∈ fxNbhd := by
        refine ⟨(F'.flatNbhd_compat _ (hy0 ▸ hjet)).1, ?_, ?_⟩
        · rw [hy0, hFx0, ← hΦ_x0]; exact Φ_x.map_source hx₀_src
        · rw [Set.mem_preimage, hy0, hFx0, ← hΦ_x0, Φ_x.left_inv hx₀_src]
          exact Metric.mem_ball_self hr
      refine ⟨⟨⟨hy0 ▸ hjet, hfx0⟩, ?_, ?_⟩, ?_, ?_⟩
      · change (F'.Fx (proj _), F'.Fu _) ∈ Φ_xu.target
        rw [hy0, hFx0, hFu0, ← hΦ_xu0]
        exact Φ_xu.map_source hxu₀_src
      · change Φ_xu.symm (F'.Fx (proj _), F'.Fu _) ∈ U_x ×ˢ U_u
        rw [hy0, hFx0, hFu0, ← hΦ_xu0, Φ_xu.left_inv hxu₀_src]
        exact ⟨Metric.mem_ball_self hr, Metric.mem_ball_self hr⟩
      · change Φ_x.symm (F'.Fx _) = x₀
        rw [hy0, hFx0, ← hΦ_x0, Φ_x.left_inv hx₀_src]
      · change (Φ_xu.symm (F'.Fx (proj _), F'.Fu _)).2 = u₀
        rw [hy0, hFx0, hFu0, ← hΦ_xu0, Φ_xu.left_inv hxu₀_src]
    traj_to_flat_Fx := fun t₀ x u htraj hx₀ hnbhd ↦ by
      let x' : ℤ → Fin n → ℝ := fun t ↦ Φ_x (x t)
      let u' : ℤ → Fin m → ℝ := fun t ↦ (Φ_xu (x t, u t)).2
      have htraj' : ∀ t : ℤ, t₀ ≤ t → t ≤ t₀ + (((Finset.univ.sup R₂ : ℕ) : ℤ) - 1) →
          (x' t, u' t) ∈ P'.domain ∧ x' (t + 1) = P'.f (x' t) (u' t) := fun t ht1 ht2 ↦ by
        have hm := hbox (x t) (hnbhd t ht1 ht2).1 (u t) (hnbhd t ht1 ht2).2
        have hpair : (x' t, u' t) = Φ_xu (x t, u t) :=
          Prod.ext (hΦ_fiber (x t, u t) hm.1.1.1).symm rfl
        refine ⟨hpair ▸ hΦ_xu_sub' (Φ_xu.map_source hm.1.1.1), ?_⟩
        dsimp only [x']
        rw [(htraj t ht1 ht2).2, hΦ_conj (x t, u t) hm.1.1.1, ← hpair]
      have hnbhd' : ∀ t : ℤ, t₀ ≤ t → t ≤ t₀ + (((Finset.univ.sup R₂ : ℕ) : ℤ) - 1) →
          x' t ∈ F'.stateNbhd ∧ u' t ∈ F'.inputNbhd := fun t ht1 ht2 ↦ by
        have hm := hbox (x t) (hnbhd t ht1 ht2).1 (u t) (hnbhd t ht1 ht2).2
        have hpair : (x' t, u' t) = Φ_xu (x t, u t) :=
          Prod.ext (hΦ_fiber (x t, u t) hm.1.1.1).symm rfl
        have hmem : (x' t, u' t) ∈ F'.stateNbhd ×ˢ F'.inputNbhd := hpair.symm ▸ hm.1.1.2
        exact hmem
      obtain ⟨hmem', hrec'⟩ := F'.traj_to_flat_Fx t₀ x' u' htraj' (hUx_maps hx₀) hnbhd'
      refine ⟨⟨hmem', ?_, ?_⟩, ?_⟩
      · rw [hrec']; exact Φ_x.map_source (hUx_sub hx₀)
      · rw [Set.mem_preimage, hrec', Φ_x.left_inv (hUx_sub hx₀)]; exact hx₀
      · change Φ_x.symm (F'.Fx _) = x t₀
        rw [hrec', Φ_x.left_inv (hUx_sub hx₀)]
    traj_to_flat := fun t₀ x u htraj hnbhd ↦ by
      let x' : ℤ → Fin n → ℝ := fun t ↦ Φ_x (x t)
      let u' : ℤ → Fin m → ℝ := fun t ↦ (Φ_xu (x t, u t)).2
      have htraj' : ∀ t : ℤ, t₀ ≤ t → t ≤ t₀ + ((Finset.univ.sup R₂ : ℕ) : ℤ) →
          (x' t, u' t) ∈ P'.domain ∧ x' (t + 1) = P'.f (x' t) (u' t) := fun t ht1 ht2 ↦ by
        have hm := hbox (x t) (hnbhd t ht1 ht2).1 (u t) (hnbhd t ht1 ht2).2
        have hpair : (x' t, u' t) = Φ_xu (x t, u t) :=
          Prod.ext (hΦ_fiber (x t, u t) hm.1.1.1).symm rfl
        refine ⟨hpair ▸ hΦ_xu_sub' (Φ_xu.map_source hm.1.1.1), ?_⟩
        dsimp only [x']
        rw [(htraj t ht1 ht2).2, hΦ_conj (x t, u t) hm.1.1.1, ← hpair]
      have hnbhd' : ∀ t : ℤ, t₀ ≤ t → t ≤ t₀ + ((Finset.univ.sup R₂ : ℕ) : ℤ) →
          x' t ∈ F'.stateNbhd ∧ u' t ∈ F'.inputNbhd := fun t ht1 ht2 ↦ by
        have hm := hbox (x t) (hnbhd t ht1 ht2).1 (u t) (hnbhd t ht1 ht2).2
        have hpair : (x' t, u' t) = Φ_xu (x t, u t) :=
          Prod.ext (hΦ_fiber (x t, u t) hm.1.1.1).symm rfl
        have hmem : (x' t, u' t) ∈ F'.stateNbhd ×ˢ F'.inputNbhd := hpair.symm ▸ hm.1.1.2
        exact hmem
      obtain ⟨hmem', hFx', hFu'⟩ := F'.traj_to_flat t₀ x' u' htraj' hnbhd'
      have h0 : x t₀ ∈ U_x ∧ u t₀ ∈ U_u := hnbhd t₀ le_rfl (by omega)
      have hm0 := hbox (x t₀) h0.1 (u t₀) h0.2
      have hpair0 : (x' t₀, u' t₀) = Φ_xu (x t₀, u t₀) :=
        Prod.ext (hΦ_fiber (x t₀, u t₀) hm0.1.1.1).symm rfl
      have hproj_eq : proj (trajJet (fun t ↦ φ (x t)) (fun _ ↦ (0 : ℤ))
          (fun j ↦ (R₂ j : ℤ)) t₀) =
          trajJet (fun t ↦ F'.φ (x' t)) (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) t₀ :=
        shiftJetProj_trajJet (fun t ↦ φ (x t)) _ _ t₀
      have hfx_mem : proj (trajJet (fun t ↦ φ (x t)) (fun _ ↦ (0 : ℤ))
          (fun j ↦ (R₂ j : ℤ)) t₀) ∈ fxNbhd := by
        refine ⟨(F'.flatNbhd_compat _ hmem').1, ?_, ?_⟩
        · rw [hproj_eq, hFx']; exact Φ_x.map_source (hUx_sub h0.1)
        · rw [Set.mem_preimage, hproj_eq, hFx', Φ_x.left_inv (hUx_sub h0.1)]; exact h0.1
      refine ⟨⟨⟨hmem', hfx_mem⟩, ?_, ?_⟩, ?_, ?_⟩
      · change (F'.Fx (proj _), F'.Fu _) ∈ Φ_xu.target
        rw [hproj_eq, hFx', hFu', hpair0]; exact Φ_xu.map_source hm0.1.1.1
      · change Φ_xu.symm (F'.Fx (proj _), F'.Fu _) ∈ U_x ×ˢ U_u
        rw [hproj_eq, hFx', hFu', hpair0, Φ_xu.left_inv hm0.1.1.1]; exact h0
      · change Φ_x.symm (F'.Fx _) = x t₀
        rw [hFx', Φ_x.left_inv (hUx_sub h0.1)]
      · change (Φ_xu.symm (F'.Fx (proj _), F'.Fu _)).2 = u t₀
        rw [hproj_eq, hFx', hFu', hpair0, Φ_xu.left_inv hm0.1.1.1]
    flat_to_step := fun t₀ y hw hw_next ↦ by
      have hstep' := F'.flat_to_step t₀ y hw.1.1 hw_next.1
      have hproj_eq : proj (trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ)) t₀) =
          trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) t₀ :=
        shiftJetProj_trajJet y _ _ t₀
      have hq_tgt : (F'.Fx (trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) t₀),
          F'.Fu (trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ)) t₀)) ∈ Φ_xu.target := by
        rw [← hproj_eq]; exact hw.2.1
      have hq_inv : Φ_xu.symm (F'.Fx (trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) t₀),
          F'.Fu (trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ)) t₀)) ∈ U_x ×ˢ U_u := by
        rw [← hproj_eq]; exact hw.2.2
      have hp_src : Φ_xu.symm (F'.Fx (trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) t₀),
          F'.Fu (trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ)) t₀)) ∈ Φ_xu.source :=
        Φ_xu.map_target hq_tgt
      have hx_eq : (Φ_xu.symm (F'.Fx (trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) t₀),
          F'.Fu (trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ)) t₀))).1 =
          Fx (trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) t₀) := by
        have hfib := hΦ_fiber _ hp_src
        rw [Φ_xu.right_inv hq_tgt] at hfib
        have hx_src : (Φ_xu.symm _).1 ∈ Φ_x.source := hUx_sub hq_inv.1
        calc (Φ_xu.symm _).1 = Φ_x.symm (Φ_x (Φ_xu.symm _).1) := (Φ_x.left_inv hx_src).symm
          _ = Φ_x.symm (F'.Fx _) := by rw [← hfib]
      have hp_eq : (Fx (trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) t₀),
          Fu (trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ)) t₀)) =
          Φ_xu.symm (F'.Fx (trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) t₀),
            F'.Fu (trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ)) t₀)) :=
        Prod.ext hx_eq.symm (by simp only [Fu, hproj_eq])
      refine ⟨hp_eq ▸ hΦ_xu_sub hp_src, ?_, ?_, ?_⟩
      · have hu_eq : (Φ_xu.symm (F'.Fx (trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) t₀),
            F'.Fu (trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ)) t₀))).2 =
            Fu (trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ)) t₀) := by
          simp only [Fu, hproj_eq]
        have hconj := hΦ_conj _ hp_src
        rw [Φ_xu.right_inv hq_tgt, hx_eq, hu_eq] at hconj
        have hPf_src : P.f (Fx (trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) t₀))
            (Fu (trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ)) t₀)) ∈ Φ_x.source := by
          have hmem : (Fx (trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) t₀),
              Fu (trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ)) t₀)) ∈ U_x ×ˢ U_u :=
            hp_eq ▸ hq_inv
          exact (hbox _ hmem.1 _ hmem.2).2.2
        calc Fx (trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) (t₀ + 1))
            = Φ_x.symm (F'.Fx (trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) (t₀ + 1))) :=
              rfl
          _ = Φ_x.symm (P'.f (F'.Fx (trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) t₀))
              (F'.Fu (trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ)) t₀))) :=
                congrArg Φ_x.symm hstep'.2.1
          _ = Φ_x.symm (Φ_x (P.f (Fx (trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) t₀))
              (Fu (trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ)) t₀)))) := by rw [← hconj]
          _ = P.f (Fx (trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) t₀))
              (Fu (trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ)) t₀)) := Φ_x.left_inv hPf_src
      · dsimp only; rw [← hx_eq]; exact hq_inv.1
      · change (Φ_xu.symm (F'.Fx (proj _), F'.Fu _)).2 ∈ U_u
        rw [hproj_eq]; exact hq_inv.2
    flat_to_output := fun t₀ y hw ↦ by
      have hproj_eq : proj (trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ)) t₀) =
          trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) t₀ :=
        shiftJetProj_trajJet y _ _ t₀
      have hfx_tgt : F'.Fx (trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) t₀) ∈
          Φ_x.target := by
        rw [← hproj_eq]; exact hw.1.2.2.1
      change F'.φ (Φ_x (Φ_x.symm
          (F'.Fx (trajJet y (fun _ ↦ (0 : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) t₀)))) = y t₀
      rw [Φ_x.right_inv hfx_tgt]
      exact F'.flat_to_output t₀ y hw.1.1
  }⟩

end PaperLib.Dynamics.DiscreteTime
