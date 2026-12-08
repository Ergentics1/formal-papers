module

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Analysis.Convex.FenchelRockafellar
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Szulkin Nonsmooth Critical Point Slope

This module develops nonsmooth critical point calculus for Szulkin functionals
$\mathcal{F} = \varphi + \psi$ on a real normed space $X$, where $\varphi \colon X \to \mathbb{R}$
is $C^1$ and $\psi \colon X \to [-\infty, +\infty]$ is a proper convex perturbation:

1. **Szulkin action, directional variation, and critical points** (`TauCeti.szulkinAction`,
   `TauCeti.szulkinVariation`, `TauCeti.IsSzulkinCriticalPt`,
   `TauCeti.IsSzulkinCriticalPointAt`).
2. **Norm subdifferential and Szulkin slope**
   (`TauCeti.subdifferential_topDualPairing_mul_norm_sub_self`, `TauCeti.szulkinSlope`,
   `TauCeti.szulkinSlope_le_ofReal_iff`, `TauCeti.szulkinSlope_eq_iSup`,
   `TauCeti.szulkinCriticalPoint_tfae`).
3. **Szulkin Palais--Smale sequences** (`TauCeti.IsSzulkinPalaisSmaleSeqAt` and slope
   characterizations).

## Main declarations

- `TauCeti.szulkinAction`, `TauCeti.szulkinVariation`, `TauCeti.IsSzulkinCriticalPt`,
  `TauCeti.IsSzulkinCriticalPointAt`: Szulkin action, directional variation, and critical points.
- `TauCeti.subdifferential_topDualPairing_mul_norm_sub_self`, `TauCeti.szulkinSlope`,
  `TauCeti.szulkinSlope_le_ofReal_iff`, `TauCeti.szulkinSlope_eq_iSup`,
  `TauCeti.szulkinCriticalPoint_tfae`: norm subdifferential, Szulkin slope duality, and criticality
  equivalences.
- `TauCeti.IsSzulkinPalaisSmaleSeqAt`,
  `TauCeti.isSzulkinPalaisSmaleSeqAt_iff_exists_pos_tendsto_zero`,
  `TauCeti.isSzulkinPalaisSmaleSeqAt_iff_tendsto_szulkinSlope_zero`,
  `TauCeti.exists_shift_isSzulkinPalaisSmaleSeqAt_of_tendsto_szulkinSlope_zero`: Szulkin
  Palais--Smale sequences and slope characterizations.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped BigOperators

namespace TauCeti

/-! ### Total Szulkin action -/
section SzulkinAction
variable {X : Type*}

/-- The total Szulkin action functional `φ + ψ : X → EReal`. -/
def szulkinAction (φ : X → ℝ) (ψ : X → EReal) (u : X) : EReal := (φ u : EReal) + ψ u

/-- Definitional equality for `TauCeti.szulkinAction`. -/
theorem szulkinAction_def (φ : X → ℝ) (ψ : X → EReal) :
    szulkinAction φ ψ = fun u ↦ (φ u : EReal) + ψ u := rfl

/-- Pointwise evaluation of `TauCeti.szulkinAction`. -/
@[simp, grind =]
theorem szulkinAction_apply (φ : X → ℝ) (ψ : X → EReal) (u : X) :
    szulkinAction φ ψ u = (φ u : EReal) + ψ u := rfl

/-- If `ψ u ≠ ⊥`, then `szulkinAction φ ψ u ≠ ⊥`. -/
theorem szulkinAction_ne_bot {φ : X → ℝ} {ψ : X → EReal} {u : X} (hbot : ψ u ≠ ⊥) :
    szulkinAction φ ψ u ≠ ⊥ := by
  rw [szulkinAction_apply, EReal.add_ne_bot_iff]; exact ⟨EReal.coe_ne_bot (φ u), hbot⟩

/-- When `ψ u ≠ ⊥`, `szulkinAction φ ψ u = ⊤` if and only if `ψ u = ⊤`. -/
theorem szulkinAction_eq_top_iff {φ : X → ℝ} {ψ : X → EReal} {u : X} (hbot : ψ u ≠ ⊥) :
    szulkinAction φ ψ u = ⊤ ↔ ψ u = ⊤ := by
  rw [szulkinAction_apply]
  induction h : ψ u with
  | bot => exact (hbot h).elim
  | coe r => simp [← EReal.coe_add]
  | top => simp

/-- When `ψ u ≠ ⊥`, `szulkinAction φ ψ u ≠ ⊤` if and only if `ψ u ≠ ⊤`. -/
theorem szulkinAction_ne_top_iff {φ : X → ℝ} {ψ : X → EReal} {u : X} (hbot : ψ u ≠ ⊥) :
    szulkinAction φ ψ u ≠ ⊤ ↔ ψ u ≠ ⊤ := not_congr (szulkinAction_eq_top_iff hbot)

/-- When `ψ u` is finite, `szulkinAction φ ψ u = ((φ u + (ψ u).toReal : ℝ) : EReal)`. -/
theorem szulkinAction_eq_coe {φ : X → ℝ} {ψ : X → EReal} {u : X}
    (htop : ψ u ≠ ⊤) (hbot : ψ u ≠ ⊥) :
    szulkinAction φ ψ u = ((φ u + (ψ u).toReal : ℝ) : EReal) := by
  rw [szulkinAction_apply, EReal.coe_add, EReal.coe_toReal htop hbot]

/-- Real representative of `szulkinAction φ ψ u` when `ψ u` is finite. -/
theorem toReal_szulkinAction {φ : X → ℝ} {ψ : X → EReal} {u : X}
    (htop : ψ u ≠ ⊤) (hbot : ψ u ≠ ⊥) :
    (szulkinAction φ ψ u).toReal = φ u + (ψ u).toReal := by
  rw [szulkinAction_eq_coe htop hbot, EReal.toReal_coe]
end SzulkinAction

/-! ### Szulkin directional variation and critical points -/
section SzulkinVariation
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The Szulkin directional variation `𝒟(u; v) = ⟨fderiv ℝ φ u, v - u⟩ + ψ(v) - ψ(u)` in `EReal`,
using the convention `𝒟(u; v) = ⊥` when `ψ u = ⊤` and `ψ v ≠ ⊤`, and `⊤` when both are `⊤`. -/
def szulkinVariation (φ : X → ℝ) (ψ : X → EReal) (u v : X) : EReal :=
  if ψ u = ⊤ then (if ψ v = ⊤ then ⊤ else ⊥)
  else ((fderiv ℝ φ u (v - u) : ℝ) : EReal) + ψ v - ψ u

/-- Definitional equality for `TauCeti.szulkinVariation`. -/
theorem szulkinVariation_def (φ : X → ℝ) (ψ : X → EReal) (u v : X) :
    szulkinVariation φ ψ u v =
      if ψ u = ⊤ then (if ψ v = ⊤ then ⊤ else ⊥)
      else ((fderiv ℝ φ u (v - u) : ℝ) : EReal) + ψ v - ψ u := rfl

/-- At a finite-domain point `u`, the directional variation at `v = u` is `0`. -/
theorem szulkinVariation_self {φ : X → ℝ} {ψ : X → EReal} {u : X}
    (htop : ψ u ≠ ⊤) (hbot : ψ u ≠ ⊥) : szulkinVariation φ ψ u u = 0 := by
  rw [szulkinVariation_def, ite_eq_right_iff.2 (fun h ↦ (htop h).elim), sub_self, map_zero,
    EReal.coe_zero, zero_add, ← EReal.coe_toReal htop hbot, ← EReal.coe_sub, sub_self,
    EReal.coe_zero]

/-- Real-valued formula for `szulkinVariation φ ψ u v` when both `ψ u` and `ψ v` are finite. -/
theorem szulkinVariation_of_ne_top {φ : X → ℝ} {ψ : X → EReal} {u v : X}
    (hu_top : ψ u ≠ ⊤) (hu_bot : ψ u ≠ ⊥) (hv_top : ψ v ≠ ⊤) (hv_bot : ψ v ≠ ⊥) :
    szulkinVariation φ ψ u v =
      ((fderiv ℝ φ u (v - u) + (ψ v).toReal - (ψ u).toReal : ℝ) : EReal) := by
  rw [szulkinVariation_def, ite_eq_right_iff.2 (fun h ↦ (hu_top h).elim),
    EReal.coe_sub, EReal.coe_add, EReal.coe_toReal hv_top hv_bot, EReal.coe_toReal hu_top hu_bot]

/-- When `ψ u ≠ ⊥` and `ψ v = ⊤`, `szulkinVariation φ ψ u v = ⊤`. -/
theorem szulkinVariation_eq_top_of_right {φ : X → ℝ} {ψ : X → EReal} {u v : X}
    (hu_bot : ψ u ≠ ⊥) (hv_top : ψ v = ⊤) : szulkinVariation φ ψ u v = ⊤ := by
  rw [szulkinVariation_def]
  by_cases hu_top : ψ u = ⊤
  · simp [hu_top, hv_top]
  · rw [ite_eq_right_iff.2 (fun h ↦ (hu_top h).elim), hv_top, EReal.coe_add_top,
      ← EReal.coe_toReal hu_top hu_bot, EReal.top_sub_coe]

/-- When `ψ u = ⊤` and `ψ v ≠ ⊤`, `szulkinVariation φ ψ u v = ⊥`. -/
theorem szulkinVariation_eq_bot_of_left {φ : X → ℝ} {ψ : X → EReal} {u v : X}
    (hu_top : ψ u = ⊤) (hv_top : ψ v ≠ ⊤) : szulkinVariation φ ψ u v = ⊥ := by
  simp [szulkinVariation_def, hu_top, hv_top]

/-- Equivalence between a real lower bound on `szulkinVariation φ ψ u v` and a subgradient-style
inequality on `ψ` when `ψ u` is finite and `ψ v ≠ ⊥`. -/
theorem coe_le_szulkinVariation_iff {φ : X → ℝ} {ψ : X → EReal} {u v : X}
    (hu_top : ψ u ≠ ⊤) (hu_bot : ψ u ≠ ⊥) (hv_bot : ψ v ≠ ⊥) (a : ℝ) :
    (a : EReal) ≤ szulkinVariation φ ψ u v ↔
      ψ u + ((a - fderiv ℝ φ u (v - u) : ℝ) : EReal) ≤ ψ v := by
  rcases eq_or_ne (ψ v) ⊤ with hv_top | hv_top
  · rw [szulkinVariation_eq_top_of_right hu_bot hv_top, hv_top]; simp
  · rw [szulkinVariation_of_ne_top hu_top hu_bot hv_top hv_bot, EReal.coe_le_coe_iff]
    set ru := (ψ u).toReal; set rv := (ψ v).toReal
    have h1 : ψ u = (ru : EReal) := (EReal.coe_toReal hu_top hu_bot).symm
    have h2 : ψ v = (rv : EReal) := (EReal.coe_toReal hv_top hv_bot).symm
    rw [h1, h2, ← EReal.coe_add, EReal.coe_le_coe_iff]; constructor <;> intro h <;> linarith

/-- A point `u : X` is a *Szulkin critical point* of `(φ, ψ)` if `ψ u` is finite and
`0 ≤ szulkinVariation φ ψ u v` for every `v : X`. -/
def IsSzulkinCriticalPt (φ : X → ℝ) (ψ : X → EReal) (u : X) : Prop :=
  ψ u ≠ ⊥ ∧ ψ u ≠ ⊤ ∧ ∀ v : X, (0 : EReal) ≤ szulkinVariation φ ψ u v

/-- Definitional equality for `TauCeti.IsSzulkinCriticalPt`. -/
theorem isSzulkinCriticalPt_def (φ : X → ℝ) (ψ : X → EReal) (u : X) :
    IsSzulkinCriticalPt φ ψ u =
      (ψ u ≠ ⊥ ∧ ψ u ≠ ⊤ ∧ ∀ v : X, (0 : EReal) ≤ szulkinVariation φ ψ u v) := rfl

/-- Unfolding equivalence for `TauCeti.IsSzulkinCriticalPt`. -/
@[simp, grind =]
theorem isSzulkinCriticalPt_iff {φ : X → ℝ} {ψ : X → EReal} {u : X} :
    IsSzulkinCriticalPt φ ψ u ↔
      ψ u ≠ ⊥ ∧ ψ u ≠ ⊤ ∧ ∀ v : X, (0 : EReal) ≤ szulkinVariation φ ψ u v := Iff.rfl

/-- A point `u : X` is a *Szulkin critical point at level `c : ℝ`* if it is a Szulkin critical
point of `(φ, ψ)` with `szulkinAction φ ψ u = c`. -/
def IsSzulkinCriticalPointAt (φ : X → ℝ) (ψ : X → EReal) (c : ℝ) (u : X) : Prop :=
  IsSzulkinCriticalPt φ ψ u ∧ szulkinAction φ ψ u = (c : EReal)

/-- Definitional equality for `TauCeti.IsSzulkinCriticalPointAt`. -/
theorem isSzulkinCriticalPointAt_def (φ : X → ℝ) (ψ : X → EReal) (c : ℝ) (u : X) :
    IsSzulkinCriticalPointAt φ ψ c u =
      (IsSzulkinCriticalPt φ ψ u ∧ szulkinAction φ ψ u = (c : EReal)) := rfl

/-- Unfolding equivalence for `TauCeti.IsSzulkinCriticalPointAt`. -/
@[simp, grind =]
theorem isSzulkinCriticalPointAt_iff {φ : X → ℝ} {ψ : X → EReal} {c : ℝ} {u : X} :
    IsSzulkinCriticalPointAt φ ψ c u ↔
      IsSzulkinCriticalPt φ ψ u ∧ szulkinAction φ ψ u = (c : EReal) := Iff.rfl

/-- Real-valued variational inequality characterization of `IsSzulkinCriticalPt` when `ψ` never
takes `⊥`. -/
theorem isSzulkinCriticalPoint_iff_forall_toReal {φ : X → ℝ} {ψ : X → EReal}
    (hbot : ∀ v, ψ v ≠ ⊥) (u : X) :
    IsSzulkinCriticalPt φ ψ u ↔
      ψ u ≠ ⊤ ∧ ∀ v : X, ψ v ≠ ⊤ →
        0 ≤ fderiv ℝ φ u (v - u) + (ψ v).toReal - (ψ u).toReal := by
  rw [isSzulkinCriticalPt_iff]
  refine ⟨fun ⟨hu_bot, hu_top, hvar⟩ ↦ ⟨hu_top, fun v hv_top ↦ ?_⟩,
    fun ⟨hu_top, hvar⟩ ↦ ⟨hbot u, hu_top, fun v ↦ ?_⟩⟩
  · have hv := hvar v
    rw [szulkinVariation_of_ne_top hu_top hu_bot hv_top (hbot v)] at hv
    exact EReal.coe_le_coe_iff.1 hv
  · rcases eq_or_ne (ψ v) ⊤ with hv_top | hv_top
    · rw [szulkinVariation_eq_top_of_right (hbot u) hv_top]; exact le_top
    · rw [szulkinVariation_of_ne_top hu_top (hbot u) hv_top (hbot v)]
      exact EReal.coe_le_coe_iff.2 (hvar v hv_top)

/-- Unconditional subdifferential characterization of Szulkin critical points: `u` is a Szulkin
critical point of `(φ, ψ)` if and only if `-fderiv ℝ φ u ∈ ∂ψ(u)`. -/
theorem isSzulkinCriticalPoint_iff_neg_fderiv_mem_subdifferential
    (φ : X → ℝ) (ψ : X → EReal) (u : X) :
    IsSzulkinCriticalPt φ ψ u ↔
      -fderiv ℝ φ u ∈ subdifferential (topDualPairing ℝ X).flip ψ u := by
  rw [isSzulkinCriticalPt_iff, mem_subdifferential_iff]
  refine and_congr_right fun hu_bot ↦ and_congr_right fun hu_top ↦ forall_congr' fun v ↦ ?_
  simp only [LinearMap.flip_apply, topDualPairing_apply, neg_apply]
  rcases eq_or_ne (ψ v) ⊥ with hv_bot | hv_bot
  · rw [szulkinVariation_def, ite_eq_right_iff.2 (fun h ↦ (hu_top h).elim), hv_bot,
      EReal.add_bot, ← EReal.coe_toReal hu_top hu_bot, sub_eq_add_neg, EReal.bot_add,
      le_bot_iff, le_bot_iff, EReal.add_eq_bot_iff]
    exact ⟨fun h ↦ (EReal.coe_ne_bot 0 h).elim,
      fun h ↦ (h.elim (EReal.coe_ne_bot _) (EReal.coe_ne_bot _)).elim⟩
  · simpa only [EReal.coe_zero, zero_sub] using
      coe_le_szulkinVariation_iff (φ := φ) hu_top hu_bot hv_bot 0
end SzulkinVariation

/-! ### Norm subdifferential and Szulkin subdifferential slope -/
section SzulkinSlope
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- For `s ≥ 0` and `u : X`, the subdifferential of `v ↦ (s * ‖v - u‖ : EReal)` at `u` under
`(topDualPairing ℝ X).flip` is `Metric.closedBall (0 : StrongDual ℝ X) s`. -/
theorem subdifferential_topDualPairing_mul_norm_sub_self {s : ℝ} (hs : 0 ≤ s) (u : X) :
    subdifferential (topDualPairing ℝ X).flip (fun v : X ↦ ((s * ‖v - u‖ : ℝ) : EReal)) u =
      Metric.closedBall (0 : StrongDual ℝ X) s := by
  ext ξ; rw [mem_subdifferential_coe_iff, mem_closedBall_zero_iff]
  simp only [sub_self, norm_zero, mul_zero, zero_add, LinearMap.flip_apply, topDualPairing_apply]
  constructor
  · intro hξ; refine ContinuousLinearMap.opNorm_le_bound ξ hs fun w ↦ ?_
    have h1 := hξ (u + w); have h2 := hξ (u - w)
    simp only [add_sub_cancel_left, sub_sub_cancel_left, map_neg, norm_neg] at h1 h2
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, h1⟩
  · intro hξ v
    exact (le_abs_self _).trans <| (Real.norm_eq_abs _).symm ▸
      (ξ.le_opNorm (v - u)).trans (mul_le_mul_of_nonneg_right hξ (norm_nonneg _))

/-- The Szulkin subdifferential slope `λ_ℱ(u) = inf_{ξ ∈ ∂ψ(u)} ‖fderiv ℝ φ u + ξ‖` in `ENNReal`,
taking `⊤` when `∂ψ(u) = ∅`. -/
def szulkinSlope (φ : X → ℝ) (ψ : X → EReal) (u : X) : ENNReal :=
  ⨅ ξ ∈ subdifferential (topDualPairing ℝ X).flip ψ u, ENNReal.ofReal ‖fderiv ℝ φ u + ξ‖

/-- Definitional equality for `TauCeti.szulkinSlope`. -/
theorem szulkinSlope_def (φ : X → ℝ) (ψ : X → EReal) (u : X) :
    szulkinSlope φ ψ u =
      ⨅ ξ ∈ subdifferential (topDualPairing ℝ X).flip ψ u,
        ENNReal.ofReal ‖fderiv ℝ φ u + ξ‖ := rfl

/-- Every subgradient `ξ ∈ ∂ψ(u)` bounds `szulkinSlope φ ψ u ≤ ‖φ'(u) + ξ‖`. -/
theorem szulkinSlope_le_of_mem_subdifferential {φ : X → ℝ} {ψ : X → EReal} {u : X}
    {ξ : StrongDual ℝ X} (hξ : ξ ∈ subdifferential (topDualPairing ℝ X).flip ψ u) :
    szulkinSlope φ ψ u ≤ ENNReal.ofReal ‖fderiv ℝ φ u + ξ‖ :=
  biInf_le (fun η ↦ ENNReal.ofReal ‖fderiv ℝ φ u + η‖) hξ

/-- If `∂ψ(u) = ∅`, then `szulkinSlope φ ψ u = ⊤`. -/
theorem szulkinSlope_eq_top_of_subdifferential_eq_empty {φ : X → ℝ} {ψ : X → EReal} {u : X}
    (h : subdifferential (topDualPairing ℝ X).flip ψ u = ∅) :
    szulkinSlope φ ψ u = ⊤ := by rw [szulkinSlope_def, h]; simp

/-- Outside the effective domain (`ψ u = ⊤`), `szulkinSlope φ ψ u = ⊤`. -/
theorem szulkinSlope_eq_top_of_eq_top {φ : X → ℝ} {ψ : X → EReal} {u : X} (h : ψ u = ⊤) :
    szulkinSlope φ ψ u = ⊤ :=
  szulkinSlope_eq_top_of_subdifferential_eq_empty
    (subdifferential_eq_empty_of_eq_top (topDualPairing ℝ X).flip h)

/-- Any subgradient `ξ ∈ ∂ψ(u)` gives `-‖φ'(u) + ξ‖ * ‖v - u‖ ≤ szulkinVariation φ ψ u v`. -/
theorem neg_norm_add_mul_norm_le_szulkinVariation {φ : X → ℝ} {ψ : X → EReal} {u : X}
    {ξ : StrongDual ℝ X} (hξ : ξ ∈ subdifferential (topDualPairing ℝ X).flip ψ u) (v : X) :
    ((-(‖fderiv ℝ φ u + ξ‖ * ‖v - u‖) : ℝ) : EReal) ≤ szulkinVariation φ ψ u v := by
  rw [coe_le_szulkinVariation_iff (ne_top_of_mem_subdifferential (topDualPairing ℝ X).flip hξ)
    (ne_bot_of_mem_subdifferential (topDualPairing ℝ X).flip hξ)
    (apply_ne_bot_of_mem_subdifferential (topDualPairing ℝ X).flip hξ v)]
  have hsub := add_le_of_mem_subdifferential (topDualPairing ℝ X).flip hξ v
  simp only [LinearMap.flip_apply, topDualPairing_apply] at hsub
  refine le_trans (add_le_add_right ?_ (ψ u)) hsub; rw [EReal.coe_le_coe_iff]
  have hlow := (abs_le.1 (Real.norm_eq_abs _ ▸ (fderiv ℝ φ u + ξ).le_opNorm (v - u))).1
  simp only [add_apply] at hlow; linarith

/-- If `szulkinSlope φ ψ u ≤ ENNReal.ofReal μ` (`0 ≤ μ`), then
`-(μ * ‖v - u‖) ≤ szulkinVariation φ ψ u v` for all `v : X`. -/
theorem neg_mul_norm_le_szulkinVariation_of_szulkinSlope_le {φ : X → ℝ} {ψ : X → EReal} {u : X}
    {μ : ℝ} (hμ : 0 ≤ μ) (hslope : szulkinSlope φ ψ u ≤ ENNReal.ofReal μ) (v : X) :
    ((-(μ * ‖v - u‖) : ℝ) : EReal) ≤ szulkinVariation φ ψ u v := by
  have hlt_eps : ∀ ε > 0, (((-((μ + ε) * ‖v - u‖) : ℝ) : EReal)) ≤ szulkinVariation φ ψ u v := by
    intro ε hε
    have hlt : szulkinSlope φ ψ u < ENNReal.ofReal (μ + ε) :=
      lt_of_le_of_lt hslope ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
    rw [szulkinSlope_def, iInf_lt_iff] at hlt
    obtain ⟨ξ, hlt⟩ := hlt; rw [iInf_lt_iff] at hlt; obtain ⟨hξ, hξ_lt⟩ := hlt
    have hnorm_lt : ‖fderiv ℝ φ u + ξ‖ < μ + ε :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 hξ_lt
    refine le_trans ?_ (neg_norm_add_mul_norm_le_szulkinVariation (φ := φ) hξ v)
    rw [EReal.coe_le_coe_iff]; nlinarith [norm_nonneg (v - u)]
  have hne_bot : szulkinVariation φ ψ u v ≠ ⊥ := fun hbot ↦ by
    have h1 := hlt_eps 1 zero_lt_one; rw [hbot, le_bot_iff] at h1; exact EReal.coe_ne_bot _ h1
  rcases eq_or_ne (szulkinVariation φ ψ u v) ⊤ with htop | htop
  · rw [htop]; exact le_top
  · rw [← EReal.coe_toReal htop hne_bot, EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    by_cases hv : v = u
    · subst hv; have h1 := hlt_eps 1 zero_lt_one
      rw [← EReal.coe_toReal htop hne_bot, EReal.coe_le_coe_iff] at h1
      simp only [sub_self, norm_zero, mul_zero, neg_zero] at h1 ⊢; linarith
    · have hnv : 0 < ‖v - u‖ := norm_pos_iff.2 (sub_ne_zero.2 hv)
      have h1 := hlt_eps (δ / ‖v - u‖) (div_pos hδ hnv)
      rw [← EReal.coe_toReal htop hne_bot, EReal.coe_le_coe_iff] at h1
      have hmul : (μ + δ / ‖v - u‖) * ‖v - u‖ = μ * ‖v - u‖ + δ := by
        rw [add_mul, div_mul_cancel₀ δ hnv.ne']
      linarith

/-- Unconditional directional variation lower bound: for finite `ψ u` and every `v : X`,
`-(szulkinSlope φ ψ u : EReal) * ‖v - u‖ ≤ szulkinVariation φ ψ u v`. -/
theorem neg_szulkinSlope_mul_norm_le_szulkinVariation {φ : X → ℝ} {ψ : X → EReal} {u : X}
    (hu_top : ψ u ≠ ⊤) (hu_bot : ψ u ≠ ⊥) (v : X) :
    -(szulkinSlope φ ψ u : EReal) * ((‖v - u‖ : ℝ) : EReal) ≤ szulkinVariation φ ψ u v := by
  by_cases htop : szulkinSlope φ ψ u = ⊤
  · rw [htop, EReal.coe_ennreal_top, EReal.neg_top]
    by_cases hv : v = u
    · subst hv
      rw [sub_self, norm_zero, EReal.coe_zero, mul_zero, szulkinVariation_self hu_top hu_bot]
    · rw [EReal.bot_mul_of_pos (EReal.coe_pos.2 (norm_pos_iff.2 (sub_ne_zero.2 hv)))]; exact bot_le
  · have hstep := neg_mul_norm_le_szulkinVariation_of_szulkinSlope_le ENNReal.toReal_nonneg
      (by rw [ENNReal.ofReal_toReal htop] : szulkinSlope φ ψ u ≤ _) v
    rw [← EReal.coe_ennreal_toReal htop, ← EReal.coe_neg, ← EReal.coe_mul, neg_mul]; exact hstep

/-- Moreau--Rockafellar slope upper bound: under convex epigraph and `∀ v, ψ v ≠ ⊥`, at finite
`ψ u`, `∀ v, -(μ * ‖v - u‖) ≤ szulkinVariation φ ψ u v` (`0 ≤ μ`) implies
`szulkinSlope φ ψ u ≤ ENNReal.ofReal μ`. -/
theorem szulkinSlope_le_ofReal_of_forall_le_szulkinVariation {φ : X → ℝ} {ψ : X → EReal}
    (hconv : Convex ℝ {p : X × ℝ | ψ p.1 ≤ p.2}) (hbot : ∀ v, ψ v ≠ ⊥)
    {u : X} (hu_top : ψ u ≠ ⊤) {μ : ℝ} (hμ : 0 ≤ μ)
    (hvar : ∀ v : X, ((-(μ * ‖v - u‖) : ℝ) : EReal) ≤ szulkinVariation φ ψ u v) :
    szulkinSlope φ ψ u ≤ ENNReal.ofReal μ := by
  let g : X → ℝ := fun v ↦ fderiv ℝ φ u (v - u) + μ * ‖v - u‖
  have hsub_comb : ∀ (x y : X) (a b : ℝ), a + b = 1 →
      a • x + b • y - u = a • (x - u) + b • (y - u) := fun x y a b hab ↦ by
    calc
      a • x + b • y - u = a • x + b • y - (a + b) • u := by rw [hab, one_smul]
      _ = a • (x - u) + b • (y - u) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hg_conv : ConvexOn ℝ univ g :=
    ConvexOn.add ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ by
        simp only [hsub_comb x y a b hab, map_add, map_smul, smul_eq_mul, le_rfl]⟩
      ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
        simp only [hsub_comb x y a b hab, smul_eq_mul]
        calc
          μ * ‖a • (x - u) + b • (y - u)‖
              ≤ μ * (‖a • (x - u)‖ + ‖b • (y - u)‖) :=
                mul_le_mul_of_nonneg_left (norm_add_le _ _) hμ
          _ = a * (μ * ‖x - u‖) + b * (μ * ‖y - u‖) := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]; ring⟩
  have hg_cont : Continuous g :=
    ((fderiv ℝ φ u).continuous.comp (continuous_id.sub continuous_const)).add
      (continuous_const.mul (continuous_id.sub continuous_const).norm)
  have hzero_mem : (0 : StrongDual ℝ X) ∈
      subdifferential (topDualPairing ℝ X).flip (fun v ↦ ψ v + (g v : EReal)) u := by
    rw [mem_subdifferential_iff]
    refine ⟨EReal.add_ne_bot_iff.2 ⟨hbot u, EReal.coe_ne_bot _⟩,
      EReal.add_ne_top hu_top (EReal.coe_ne_top _), fun v ↦ ?_⟩
    simp only [g, sub_self, map_zero, norm_zero, mul_zero, add_zero, EReal.coe_zero]
    have hv := (coe_le_szulkinVariation_iff hu_top (hbot u) (hbot v) (-(μ * ‖v - u‖))).1 (hvar v)
    rcases eq_or_ne (ψ v) ⊤ with hv_top | hv_top
    · rw [hv_top, EReal.top_add_coe]; exact le_top
    · set ru := (ψ u).toReal; set rv := (ψ v).toReal
      have hu_eq : ψ u = (ru : EReal) := (EReal.coe_toReal hu_top (hbot u)).symm
      have hv_eq : ψ v = (rv : EReal) := (EReal.coe_toReal hv_top (hbot v)).symm
      rw [hu_eq, hv_eq, ← EReal.coe_add, EReal.coe_le_coe_iff] at hv
      rw [hu_eq, hv_eq, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
  rw [subdifferential_add_coe_of_continuousAt hconv hbot hu_top hg_conv hg_cont.continuousAt u,
    Set.mem_add] at hzero_mem
  obtain ⟨ξ, hξ, η, hη, hξη⟩ := hzero_mem
  have hg_eq : (fun v : X ↦ (g v : EReal)) =
      fun v : X ↦ ((μ * ‖v - u‖ : ℝ) : EReal) +
        ((((topDualPairing ℝ X).flip v (fderiv ℝ φ u) + (-fderiv ℝ φ u u) : ℝ) : EReal)) := by
    ext v; simp only [g, LinearMap.flip_apply, topDualPairing_apply, map_sub, ← EReal.coe_add]
    congr 1; ring
  rw [hg_eq, mem_subdifferential_add_affine_iff,
    subdifferential_topDualPairing_mul_norm_sub_self hμ u, mem_closedBall_zero_iff] at hη
  have hneg_eq : η - fderiv ℝ φ u = -(fderiv ℝ φ u + ξ) := by
    rw [eq_neg_of_add_eq_zero_right hξη]; abel
  rw [hneg_eq, norm_neg] at hη
  exact (szulkinSlope_le_of_mem_subdifferential hξ).trans (ENNReal.ofReal_le_ofReal hη)

/-- **Szulkin slope bound equivalence**: under convex epigraph and `∀ v, ψ v ≠ ⊥`, at finite `ψ u`
and `μ ≥ 0`, `szulkinSlope φ ψ u ≤ ENNReal.ofReal μ ↔ ∀ v, -(μ * ‖v - u‖) ≤ 𝒟(u; v)`. -/
theorem szulkinSlope_le_ofReal_iff {φ : X → ℝ} {ψ : X → EReal}
    (hconv : Convex ℝ {p : X × ℝ | ψ p.1 ≤ p.2}) (hbot : ∀ v, ψ v ≠ ⊥)
    {u : X} (hu_top : ψ u ≠ ⊤) {μ : ℝ} (hμ : 0 ≤ μ) :
    szulkinSlope φ ψ u ≤ ENNReal.ofReal μ ↔
      ∀ v : X, ((-(μ * ‖v - u‖) : ℝ) : EReal) ≤ szulkinVariation φ ψ u v :=
  ⟨neg_mul_norm_le_szulkinVariation_of_szulkinSlope_le hμ,
    szulkinSlope_le_ofReal_of_forall_le_szulkinVariation hconv hbot hu_top hμ⟩

/-- **Moreau--Rockafellar slope duality identity**: under convex epigraph and `∀ v, ψ v ≠ ⊥`, at
finite `ψ u`, `szulkinSlope φ ψ u = ⨆ v ≠ u, (-𝒟(u; v)).toENNReal / ENNReal.ofReal ‖v - u‖`. -/
theorem szulkinSlope_eq_iSup {φ : X → ℝ} {ψ : X → EReal}
    (hconv : Convex ℝ {p : X × ℝ | ψ p.1 ≤ p.2}) (hbot : ∀ v, ψ v ≠ ⊥)
    {u : X} (hu_top : ψ u ≠ ⊤) :
    szulkinSlope φ ψ u =
      ⨆ (v : X) (_ : v ≠ u),
        (-szulkinVariation φ ψ u v).toENNReal / ENNReal.ofReal ‖v - u‖ := by
  set S : ENNReal :=
    ⨆ (v : X) (_ : v ≠ u), (-szulkinVariation φ ψ u v).toENNReal / ENNReal.ofReal ‖v - u‖
  have hiff : ∀ μ : ℝ, 0 ≤ μ → (szulkinSlope φ ψ u ≤ ENNReal.ofReal μ ↔ S ≤ ENNReal.ofReal μ) := by
    intro μ hμ; rw [szulkinSlope_le_ofReal_iff hconv hbot hu_top hμ]; simp only [S, iSup_le_iff]
    constructor
    · intro hvar v hvu
      have hpos : 0 < ‖v - u‖ := norm_pos_iff.2 (sub_ne_zero.2 hvu)
      rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.2 hpos).ne')
        (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hμ]
      have hv := hvar v
      generalize hz : szulkinVariation φ ψ u v = z at hv ⊢
      induction z with
      | bot => rw [le_bot_iff] at hv; exact (EReal.coe_ne_bot _ hv).elim
      | top => simp
      | coe r =>
        rw [EReal.coe_le_coe_iff] at hv
        rw [← EReal.coe_neg, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    · intro hsup v
      by_cases hvu : v = u
      · rw [hvu, sub_self, norm_zero, mul_zero, neg_zero, EReal.coe_zero,
          szulkinVariation_self hu_top (hbot u)]
      · have hpos : 0 < ‖v - u‖ := norm_pos_iff.2 (sub_ne_zero.2 hvu)
        have hstep := hsup v hvu
        rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.2 hpos).ne')
          (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hμ] at hstep
        have hv_ne_bot : szulkinVariation φ ψ u v ≠ ⊥ := fun hvb ↦ by
          rw [hvb, EReal.neg_bot, EReal.toENNReal_top, top_le_iff] at hstep
          exact ENNReal.ofReal_ne_top hstep
        rcases eq_or_ne (szulkinVariation φ ψ u v) ⊤ with hvt | hvt
        · rw [hvt]; exact le_top
        · set rv := (szulkinVariation φ ψ u v).toReal
          have heq : szulkinVariation φ ψ u v = (rv : EReal) :=
            (EReal.coe_toReal hvt hv_ne_bot).symm
          rw [heq] at hstep ⊢
          rw [← EReal.coe_neg, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _),
            EReal.toReal_coe] at hstep
          have hle : -rv ≤ μ * ‖v - u‖ := by
            by_cases hsign : -rv ≤ 0
            · exact hsign.trans (mul_nonneg hμ (norm_nonneg _))
            · exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hμ (norm_nonneg _))).1 hstep
          exact EReal.coe_le_coe_iff.2 (by linarith)
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne S ⊤ with hS | hS
    · rw [hS]; exact le_top
    · have hle := (hiff S.toReal ENNReal.toReal_nonneg).2 (by rw [ENNReal.ofReal_toReal hS])
      rwa [ENNReal.ofReal_toReal hS] at hle
  · rcases eq_or_ne (szulkinSlope φ ψ u) ⊤ with hL | hL
    · rw [hL]; exact le_top
    · have hle := (hiff (szulkinSlope φ ψ u).toReal ENNReal.toReal_nonneg).1
        (by rw [ENNReal.ofReal_toReal hL])
      rwa [ENNReal.ofReal_toReal hL] at hle

/-- `szulkinSlope φ ψ u = 0 ↔ -fderiv ℝ φ u ∈ ∂ψ(u)` (unconditionally on `ψ`). -/
theorem szulkinSlope_eq_zero_iff_neg_fderiv_mem_subdifferential
    (φ : X → ℝ) (ψ : X → EReal) (u : X) :
    szulkinSlope φ ψ u = 0 ↔
      -fderiv ℝ φ u ∈ subdifferential (topDualPairing ℝ X).flip ψ u := by
  constructor
  · intro hzero
    have hclosed : IsClosed (subdifferential (topDualPairing ℝ X).flip ψ u) :=
      isClosed_subdifferential (topDualPairing ℝ X).flip
        (fun x ↦ (ContinuousLinearMap.apply ℝ ℝ x).continuous) ψ u
    rw [← hclosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    have hlt : szulkinSlope φ ψ u < ENNReal.ofReal ε := by rw [hzero]; exact ENNReal.ofReal_pos.2 hε
    rw [szulkinSlope_def, iInf_lt_iff] at hlt
    obtain ⟨ξ, hlt⟩ := hlt; rw [iInf_lt_iff] at hlt; obtain ⟨hξ, hξ_lt⟩ := hlt
    refine ⟨ξ, hξ, ?_⟩
    rw [dist_eq_norm, show -fderiv ℝ φ u - ξ = -(fderiv ℝ φ u + ξ) by abel, norm_neg]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).1 hξ_lt
  · intro hmem
    have hle := szulkinSlope_le_of_mem_subdifferential (φ := φ) hmem
    simpa only [add_neg_cancel, norm_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero] using hle

/-- `szulkinSlope φ ψ u = 0 ↔ IsSzulkinCriticalPt φ ψ u`. -/
theorem szulkinSlope_eq_zero_iff_isSzulkinCriticalPoint
    (φ : X → ℝ) (ψ : X → EReal) (u : X) :
    szulkinSlope φ ψ u = 0 ↔ IsSzulkinCriticalPt φ ψ u := by
  rw [szulkinSlope_eq_zero_iff_neg_fderiv_mem_subdifferential,
    isSzulkinCriticalPoint_iff_neg_fderiv_mem_subdifferential]

/-- **Four-way characterization of Szulkin critical points** at finite `ψ u`. -/
theorem szulkinCriticalPoint_tfae {φ : X → ℝ} {ψ : X → EReal} {u : X}
    (hu_top : ψ u ≠ ⊤) (hu_bot : ψ u ≠ ⊥) :
    List.TFAE [
      IsSzulkinCriticalPt φ ψ u,
      ∀ v : X, (0 : EReal) ≤ szulkinVariation φ ψ u v,
      -fderiv ℝ φ u ∈ subdifferential (topDualPairing ℝ X).flip ψ u,
      szulkinSlope φ ψ u = 0
    ] := by
  tfae_have 1 ↔ 2 := by simp [isSzulkinCriticalPt_iff, hu_bot, hu_top]
  tfae_have 1 ↔ 3 := isSzulkinCriticalPoint_iff_neg_fderiv_mem_subdifferential φ ψ u
  tfae_have 4 ↔ 3 := szulkinSlope_eq_zero_iff_neg_fderiv_mem_subdifferential φ ψ u
  tfae_finish
end SzulkinSlope

/-! ### Szulkin Palais--Smale sequences -/
section SzulkinPalaisSmale
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A sequence `u : ℕ → X` is a *Szulkin Palais--Smale sequence at level `c : ℝ`* if every
`ψ (u n)` is finite, `(szulkinAction φ ψ (u n)).toReal → c`, and some nonincreasing positive
sequence `ε → 0` satisfies `-(ε n * ‖v - u n‖) ≤ szulkinVariation φ ψ (u n) v` for all `n, v`. -/
def IsSzulkinPalaisSmaleSeqAt (φ : X → ℝ) (ψ : X → EReal) (c : ℝ) (u : ℕ → X) : Prop :=
  (∀ n, ψ (u n) ≠ ⊥ ∧ ψ (u n) ≠ ⊤) ∧
    Tendsto (fun n ↦ (szulkinAction φ ψ (u n)).toReal) atTop (nhds c) ∧
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ Antitone ε ∧ Tendsto ε atTop (nhds 0) ∧
      ∀ n (v : X), ((-(ε n * ‖v - u n‖) : ℝ) : EReal) ≤ szulkinVariation φ ψ (u n) v

/-- Definitional equality for `TauCeti.IsSzulkinPalaisSmaleSeqAt`. -/
theorem isSzulkinPalaisSmaleSeqAt_def (φ : X → ℝ) (ψ : X → EReal) (c : ℝ) (u : ℕ → X) :
    IsSzulkinPalaisSmaleSeqAt φ ψ c u =
      ((∀ n, ψ (u n) ≠ ⊥ ∧ ψ (u n) ≠ ⊤) ∧
        Tendsto (fun n ↦ (szulkinAction φ ψ (u n)).toReal) atTop (nhds c) ∧
        ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ Antitone ε ∧ Tendsto ε atTop (nhds 0) ∧
          ∀ n (v : X), ((-(ε n * ‖v - u n‖) : ℝ) : EReal) ≤ szulkinVariation φ ψ (u n) v) := rfl

/-- Unfolding equivalence for `TauCeti.IsSzulkinPalaisSmaleSeqAt`. -/
@[simp, grind =]
theorem isSzulkinPalaisSmaleSeqAt_iff {φ : X → ℝ} {ψ : X → EReal} {c : ℝ} {u : ℕ → X} :
    IsSzulkinPalaisSmaleSeqAt φ ψ c u ↔
      (∀ n, ψ (u n) ≠ ⊥ ∧ ψ (u n) ≠ ⊤) ∧
        Tendsto (fun n ↦ (szulkinAction φ ψ (u n)).toReal) atTop (nhds c) ∧
        ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ Antitone ε ∧ Tendsto ε atTop (nhds 0) ∧
          ∀ n (v : X), ((-(ε n * ‖v - u n‖) : ℝ) : EReal) ≤ szulkinVariation φ ψ (u n) v :=
  Iff.rfl

private theorem exists_antitone_majorant_tendsto_zero {ε : ℕ → ℝ} (hpos : ∀ n, 0 < ε n)
    (htend : Tendsto ε atTop (nhds 0)) :
    ∃ δ : ℕ → ℝ, (∀ n, ε n ≤ δ n) ∧ (∀ n, 0 < δ n) ∧ Antitone δ ∧ Tendsto δ atTop (nhds 0) := by
  have hbdd : BddAbove (Set.range ε) := htend.bddAbove_range
  let δ : ℕ → ℝ := fun n ↦ sSup (ε '' Set.Ici n)
  have hbdd_n (n : ℕ) : BddAbove (ε '' Set.Ici n) := hbdd.mono (Set.image_subset_range _ _)
  have hne_n (n : ℕ) : (ε '' Set.Ici n).Nonempty := ⟨ε n, n, le_refl n, rfl⟩
  have hle (n : ℕ) : ε n ≤ δ n := le_csSup (hbdd_n n) ⟨n, le_refl n, rfl⟩
  refine ⟨δ, hle, fun n ↦ lt_of_lt_of_le (hpos n) (hle n),
    fun m n hmn ↦ csSup_le_csSup (hbdd_n m) (hne_n n) (Set.image_mono (Set.Ici_subset_Ici.2 hmn)),
    Metric.tendsto_atTop.2 fun r hr ↦ ?_⟩
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 htend) (r / 2) (half_pos hr)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hδ_le : δ n ≤ r / 2 := csSup_le (hne_n n) <| by
    rintro _ ⟨k, hk, rfl⟩
    have hkd := hN k (hn.trans hk)
    rw [Real.dist_eq, sub_zero, abs_of_pos (hpos k)] at hkd; exact hkd.le
  rw [Real.dist_eq, sub_zero, abs_of_pos (lt_of_lt_of_le (hpos n) (hle n))]; linarith

/-- Dropping monotonicity of `ε` gives an equivalent formulation of `IsSzulkinPalaisSmaleSeqAt`. -/
theorem isSzulkinPalaisSmaleSeqAt_iff_exists_pos_tendsto_zero
    (φ : X → ℝ) (ψ : X → EReal) (c : ℝ) (u : ℕ → X) :
    IsSzulkinPalaisSmaleSeqAt φ ψ c u ↔
      (∀ n, ψ (u n) ≠ ⊥ ∧ ψ (u n) ≠ ⊤) ∧
        Tendsto (fun n ↦ (szulkinAction φ ψ (u n)).toReal) atTop (nhds c) ∧
        ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ Tendsto ε atTop (nhds 0) ∧
          ∀ n (v : X), ((-(ε n * ‖v - u n‖) : ℝ) : EReal) ≤ szulkinVariation φ ψ (u n) v := by
  rw [isSzulkinPalaisSmaleSeqAt_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun ⟨ε, hp, _, ht, hv⟩ ↦ ⟨ε, hp, ht, hv⟩,
    fun ⟨ε, hp, ht, hv⟩ ↦ ?_⟩
  obtain ⟨δ, hle, hδ_pos, hδ_anti, hδ_tend⟩ := exists_antitone_majorant_tendsto_zero hp ht
  refine ⟨δ, hδ_pos, hδ_anti, hδ_tend, fun n v ↦ le_trans ?_ (hv n v)⟩
  rw [EReal.coe_le_coe_iff]; nlinarith [hle n, norm_nonneg (v - u n)]

/-- **Slope characterization of Szulkin Palais--Smale sequences** under convex epigraph and
`∀ v, ψ v ≠ ⊥`. -/
theorem isSzulkinPalaisSmaleSeqAt_iff_tendsto_szulkinSlope_zero {φ : X → ℝ} {ψ : X → EReal}
    (hconv : Convex ℝ {p : X × ℝ | ψ p.1 ≤ p.2}) (hbot : ∀ v, ψ v ≠ ⊥)
    (c : ℝ) (u : ℕ → X) :
    IsSzulkinPalaisSmaleSeqAt φ ψ c u ↔
      (∀ n, ψ (u n) ≠ ⊤) ∧ (∀ n, szulkinSlope φ ψ (u n) ≠ ⊤) ∧
        Tendsto (fun n ↦ (szulkinAction φ ψ (u n)).toReal) atTop (nhds c) ∧
        Tendsto (fun n ↦ szulkinSlope φ ψ (u n)) atTop (nhds 0) := by
  rw [isSzulkinPalaisSmaleSeqAt_iff_exists_pos_tendsto_zero]
  constructor
  · rintro ⟨hdom, hact, ε, hpos, hε_tend, hvar⟩
    have hslope_le (n : ℕ) : szulkinSlope φ ψ (u n) ≤ ENNReal.ofReal (ε n) :=
      (szulkinSlope_le_ofReal_iff hconv hbot (hdom n).2 (hpos n).le).2 (hvar n)
    refine ⟨fun n ↦ (hdom n).2,
      fun n ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hslope_le n), hact, ?_⟩
    have hofReal : Tendsto (fun n ↦ ENNReal.ofReal (ε n)) atTop (nhds 0) := by
      have h1 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hε_tend
      rw [ENNReal.ofReal_zero] at h1; exact h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hofReal
      (fun _ ↦ zero_le) hslope_le
  · rintro ⟨hdom, hfin, hact, hslope_tend⟩
    refine ⟨fun n ↦ ⟨hbot (u n), hdom n⟩, hact, ?_⟩
    let ε : ℕ → ℝ := fun n ↦ (szulkinSlope φ ψ (u n)).toReal + 1 / (n + 1 : ℝ)
    have hε_pos (n : ℕ) : 0 < ε n :=
      add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (by positivity)
    have htoReal_tend : Tendsto (fun n ↦ (szulkinSlope φ ψ (u n)).toReal) atTop (nhds 0) := by
      have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hslope_tend
      rw [ENNReal.toReal_zero] at h1; exact h1
    have hε_tend : Tendsto ε atTop (nhds 0) := by
      simpa [ε] using htoReal_tend.add tendsto_one_div_add_atTop_nhds_zero_nat
    refine ⟨ε, hε_pos, hε_tend, fun n v ↦ ?_⟩
    have hle : szulkinSlope φ ψ (u n) ≤ ENNReal.ofReal (ε n) := by
      rw [← ENNReal.ofReal_toReal (hfin n)]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))
    exact neg_mul_norm_le_szulkinVariation_of_szulkinSlope_le (hε_pos n).le hle v

/-- Tail-shift version of slope vanishing: `szulkinSlope φ ψ (u n) → 0` and
`(szulkinAction φ ψ (u n)).toReal → c` along `u : ℕ → X` with `ψ (u n) ≠ ⊤` yield `N : ℕ`
whose shifted tail `fun n ↦ u (n + N)` is a Szulkin Palais--Smale sequence at level `c`. -/
theorem exists_shift_isSzulkinPalaisSmaleSeqAt_of_tendsto_szulkinSlope_zero
    {φ : X → ℝ} {ψ : X → EReal}
    (hconv : Convex ℝ {p : X × ℝ | ψ p.1 ≤ p.2}) (hbot : ∀ v, ψ v ≠ ⊥)
    {c : ℝ} {u : ℕ → X} (hdom : ∀ n, ψ (u n) ≠ ⊤)
    (hact : Tendsto (fun n ↦ (szulkinAction φ ψ (u n)).toReal) atTop (nhds c))
    (hslope : Tendsto (fun n ↦ szulkinSlope φ ψ (u n)) atTop (nhds 0)) :
    ∃ N : ℕ, IsSzulkinPalaisSmaleSeqAt φ ψ c (fun n ↦ u (n + N)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hslope.eventually (Iio_mem_nhds ENNReal.zero_lt_top))
  refine ⟨N, (isSzulkinPalaisSmaleSeqAt_iff_tendsto_szulkinSlope_zero hconv hbot c _).2 ?_⟩
  exact ⟨fun n ↦ hdom (n + N), fun n ↦ (hN (n + N) (Nat.le_add_left N n)).ne,
    hact.comp (tendsto_add_atTop_nat N), hslope.comp (tendsto_add_atTop_nat N)⟩
end SzulkinPalaisSmale

end TauCeti

end
