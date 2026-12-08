/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.PlanarEquilibrium

import PaperLib.Analysis.ODE.FirstInstability

/-!
# Global Lyapunov Stability and Local Exponential Stability

This module develops three reusable pillars for nonlinear autonomous ordinary differential equations
$\dot{x} = f(x)$ on real normed, proper Banach, and finite-dimensional spaces, together with
positive and hypothesis-sharpness witnesses:

1. **Cobounded coercivity (`Tendsto V (cobounded E) atTop`)**: radially unbounded behavior
   `V(x) → +∞` as `‖x‖ → +∞` (`ODE.tendsto_cobounded_atTop_iff`), sublevel boundedness and
   compactness on proper spaces (`ODE.isBounded_sublevel_of_tendsto_cobounded_atTop`,
   `ODE.isCompact_sublevel_of_tendsto_cobounded_atTop`), and a general finite-product sum
   constructor `ODE.tendsto_cobounded_atTop_pi_sum` with `Fin 2` and `Fin 3` specializations.
2. **Local exponential stability (`ODE.IsLocallyExpStable`)**: equilibrium local exponential decay
   for global forward ODE solutions, bridging directly from the Poincaré–Lyapunov linearization
   theorems in `PaperLib.Analysis.ODE.LocalStability`.
3. **Lyapunov's Global Asymptotic Stability Theorem**: on a proper real normed (hence Banach) space,
   a radially unbounded (`Tendsto V (cobounded E) atTop`) Fréchet-differentiable positive-definite
   Lyapunov function with continuous strictly negative orbital derivative yields unique global
   forward solutions, Lyapunov stability, and global asymptotic stability in `Set.univ`.

For Lyapunov's First Instability Theorem, see `PaperLib.Analysis.ODE.FirstInstability`.

## Main declarations

* `ODE.tendsto_cobounded_atTop_iff`, `ODE.isBounded_sublevel_of_tendsto_cobounded_atTop`,
  `ODE.isCompact_sublevel_of_tendsto_cobounded_atTop`, `ODE.tendsto_cobounded_atTop_pi_sum`,
  `ODE.tendsto_cobounded_atTop_finTwo_add`, `ODE.tendsto_cobounded_atTop_finThree_add`.
* `ODE.IsLocallyExpStable`, `ODE.isLocallyExpStable_def`, `ODE.isLocallyExpStable_iff`,
  `ODE.isLocallyExpStable_of_hasFDerivAt_isHurwitzStable`,
  `ODE.isLocallyExpStable_of_hasFDerivAt_matrix_isHurwitzStable`.
* `ODE.existsUnique_globalForwardODESol_of_strictLyapunov`,
  `ODE.isLyapunovStable_of_strictLyapunov`,
  `ODE.isGloballyAsymptoticallyStableIn_univ_of_strictLyapunov`.
* `ODE.isGloballyAsymptoticallyStableIn_nonlinearDamped_finTwo_witness`,
  `ODE.not_isLyapunovStable_nonlinearUnstable_finThree_witness`,
  `ODE.not_isGloballyAsymptoticallyStableIn_without_cobounded_witness`,
  `ODE.not_isGloballyAsymptoticallyStableIn_zero_without_strictDissipation_witness`.
-/

@[expose] public section

open Bornology Filter Matrix Metric Polynomial Set Topology
open scoped NNReal

namespace ODE

/-! ### 1. Cobounded Coercivity (Radial Unboundedness) and Compact Sublevels -/

section RadialUnboundedness

variable {E : Type*} [NormedAddCommGroup E]

/-- Explicit `∀ M, ∃ R` characterization of radial unboundedness `Tendsto V (cobounded E) atTop`
(`V x → +∞` as `‖x‖ → +∞`). -/
theorem tendsto_cobounded_atTop_iff {V : E → ℝ} :
    Tendsto V (cobounded E) atTop ↔ ∀ M : ℝ, ∃ R : ℝ, ∀ x : E, R ≤ ‖x‖ → M ≤ V x := by
  rw [← comap_norm_atTop]
  simp only [Filter.tendsto_atTop, eventually_comap, eventually_atTop]
  refine forall_congr' fun M ↦ ⟨fun ⟨R, hR⟩ ↦ ⟨R, fun x hx ↦ hR ‖x‖ hx x rfl⟩,
    fun ⟨R, hR⟩ ↦ ⟨R, fun b hb x hx ↦ hR x (hx ▸ hb)⟩⟩

/-- Every sublevel set `{x | V x ≤ c}` of a radially unbounded function
`Tendsto V (cobounded E) atTop` is bounded. -/
theorem isBounded_sublevel_of_tendsto_cobounded_atTop {V : E → ℝ}
    (hV : Tendsto V (cobounded E) atTop) (c : ℝ) :
    IsBounded {x : E | V x ≤ c} := by
  obtain ⟨R, hR⟩ := tendsto_cobounded_atTop_iff.mp hV (c + 1)
  refine isBounded_iff_forall_norm_le.mpr ⟨R, fun x hx ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  have hle : c + 1 ≤ V x := hR x hgt.le
  have hxc : V x ≤ c := hx
  linarith

/-- On a proper normed space, every sublevel set `{x | V x ≤ c}` of a continuous radially unbounded
function `Tendsto V (cobounded E) atTop` is compact. -/
theorem isCompact_sublevel_of_tendsto_cobounded_atTop [ProperSpace E] {V : E → ℝ}
    (hV : Tendsto V (cobounded E) atTop) (hV_cont : Continuous V) (c : ℝ) :
    IsCompact {x : E | V x ≤ c} :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_le hV_cont continuous_const)
    (isBounded_sublevel_of_tendsto_cobounded_atTop hV c)

/-- **Finite-product sum criterion for radial unboundedness**: if each coordinate term `f i : ℝ → ℝ`
is bounded below on `ℝ` and diverges to `+∞` as `|t| → +∞`, then `x ↦ ∑ i, f i (x i)` tends to
`+∞` along `cobounded (ι → ℝ)` for any finite index type `ι`. -/
theorem tendsto_cobounded_atTop_pi_sum {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ}
    (hlow : ∀ i : ι, ∃ m : ℝ, ∀ t : ℝ, m ≤ f i t)
    (hcoerc : ∀ i : ι, ∀ M : ℝ, ∃ R : ℝ, ∀ t : ℝ, R ≤ |t| → M ≤ f i t) :
    Tendsto (fun x : ι → ℝ ↦ ∑ i : ι, f i (x i)) (cobounded (ι → ℝ)) atTop := by
  classical
  rw [tendsto_cobounded_atTop_iff]
  intro M
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · refine ⟨1, fun x hx ↦ ?_⟩
    have hx0 : x = 0 := Subsingleton.elim x 0
    rw [hx0, norm_zero] at hx
    linarith
  · choose m hm using hlow
    let B : ℝ := ∑ i : ι, min (m i) 0
    have hB_le : ∀ (i : ι) (x : ι → ℝ), B ≤ ∑ j ∈ Finset.univ.erase i, f j (x j) := fun i x ↦ by
      calc B = ∑ j ∈ Finset.univ, min (m j) 0 := rfl
        _ = min (m i) 0 + ∑ j ∈ Finset.univ.erase i, min (m j) 0 :=
            (Finset.add_sum_erase Finset.univ (fun j ↦ min (m j) 0) (Finset.mem_univ i)).symm
        _ ≤ 0 + ∑ j ∈ Finset.univ.erase i, min (m j) 0 :=
            add_le_add_left (min_le_right _ _) _
        _ = ∑ j ∈ Finset.univ.erase i, min (m j) 0 := zero_add _
        _ ≤ ∑ j ∈ Finset.univ.erase i, f j (x j) :=
            Finset.sum_le_sum fun j _ ↦ (min_le_left _ _).trans (hm j (x j))
    choose R hR using fun i : ι ↦ hcoerc i (M - B)
    let Rmax : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty R)
    refine ⟨Rmax, fun x hx ↦ ?_⟩
    have hex : ∃ i : ι, ‖x‖ = ‖x i‖ := by
      have hsup := Pi.norm_def x
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : ι ↦ ‖x j‖₊)
      refine ⟨i, ?_⟩
      rw [hsup, ← Finset.sup'_eq_sup Finset.univ_nonempty, hi]
      rfl
    obtain ⟨i, hi⟩ := hex
    have hRi : R i ≤ |x i| := by
      have hle : R i ≤ Rmax :=
        (Finset.le_sup' R (Finset.mem_univ i)).trans (le_max_right _ _)
      have hxi : ‖x‖ = |x i| := by rw [hi, Real.norm_eq_abs]
      linarith
    have hfi : M - B ≤ f i (x i) := hR i (x i) hRi
    have hsum : ∑ j : ι, f j (x j) = f i (x i) + ∑ j ∈ Finset.univ.erase i, f j (x j) :=
      (Finset.add_sum_erase Finset.univ (fun j ↦ f j (x j)) (Finset.mem_univ i)).symm
    linarith [hB_le i x]

/-- Two-dimensional specialization of `ODE.tendsto_cobounded_atTop_pi_sum`: if `f₀, f₁ : ℝ → ℝ` are
bounded below and diverge as `|t| → +∞`, then `x ↦ f₀ (x 0) + f₁ (x 1)` tends to `+∞` along
`cobounded (Fin 2 → ℝ)`. -/
theorem tendsto_cobounded_atTop_finTwo_add {f₀ f₁ : ℝ → ℝ}
    (hlow₀ : ∃ m : ℝ, ∀ t : ℝ, m ≤ f₀ t) (hlow₁ : ∃ m : ℝ, ∀ t : ℝ, m ≤ f₁ t)
    (hcoerc₀ : ∀ M : ℝ, ∃ R : ℝ, ∀ t : ℝ, R ≤ |t| → M ≤ f₀ t)
    (hcoerc₁ : ∀ M : ℝ, ∃ R : ℝ, ∀ t : ℝ, R ≤ |t| → M ≤ f₁ t) :
    Tendsto (fun x : Fin 2 → ℝ ↦ f₀ (x 0) + f₁ (x 1)) (cobounded (Fin 2 → ℝ)) atTop := by
  have h := tendsto_cobounded_atTop_pi_sum (ι := Fin 2) (f := ![f₀, f₁])
    (fun i ↦ by fin_cases i <;> assumption)
    (fun i ↦ by fin_cases i <;> assumption)
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using h

/-- Three-dimensional specialization of `ODE.tendsto_cobounded_atTop_pi_sum`: if
`f₀, f₁, f₂ : ℝ → ℝ` are bounded below and diverge as `|t| → +∞`, then
`x ↦ f₀ (x 0) + f₁ (x 1) + f₂ (x 2)` tends to `+∞` along `cobounded (Fin 3 → ℝ)`. -/
theorem tendsto_cobounded_atTop_finThree_add {f₀ f₁ f₂ : ℝ → ℝ}
    (hlow₀ : ∃ m : ℝ, ∀ t : ℝ, m ≤ f₀ t) (hlow₁ : ∃ m : ℝ, ∀ t : ℝ, m ≤ f₁ t)
    (hlow₂ : ∃ m : ℝ, ∀ t : ℝ, m ≤ f₂ t)
    (hcoerc₀ : ∀ M : ℝ, ∃ R : ℝ, ∀ t : ℝ, R ≤ |t| → M ≤ f₀ t)
    (hcoerc₁ : ∀ M : ℝ, ∃ R : ℝ, ∀ t : ℝ, R ≤ |t| → M ≤ f₁ t)
    (hcoerc₂ : ∀ M : ℝ, ∃ R : ℝ, ∀ t : ℝ, R ≤ |t| → M ≤ f₂ t) :
    Tendsto (fun x : Fin 3 → ℝ ↦ f₀ (x 0) + f₁ (x 1) + f₂ (x 2)) (cobounded (Fin 3 → ℝ)) atTop := by
  have h := tendsto_cobounded_atTop_pi_sum (ι := Fin 3) (f := ![f₀, f₁, f₂])
    (fun i ↦ by fin_cases i <;> assumption)
    (fun i ↦ by fin_cases i <;> assumption)
  simpa only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] using h

end RadialUnboundedness

/-! ### 2. Local Exponential Stability -/

section LocalExpStability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An equilibrium `x₀ : E` (`f x₀ = 0`) of an autonomous vector field `f : E → E` is **locally
exponentially stable** if there exist `δ > 0`, `K ≥ 1`, and `α > 0` such that every global forward
ODE solution starting within `δ` of `x₀` decays exponentially:
`‖x t - x₀‖ ≤ K * Real.exp (-α * t) * ‖x 0 - x₀‖` for all `t ≥ 0`. -/
def IsLocallyExpStable (f : E → E) (x₀ : E) : Prop :=
  f x₀ = 0 ∧ ∃ δ > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
    ∀ x : ℝ → E, IsGlobalForwardODESol f Set.univ (x 0) x → ‖x 0 - x₀‖ < δ →
      ∀ t ≥ (0 : ℝ), ‖x t - x₀‖ ≤ K * Real.exp (-α * t) * ‖x 0 - x₀‖

/-- Definitional expansion of `ODE.IsLocallyExpStable`. -/
theorem isLocallyExpStable_def (f : E → E) (x₀ : E) :
    IsLocallyExpStable f x₀ =
      (f x₀ = 0 ∧ ∃ δ > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
        ∀ x : ℝ → E, IsGlobalForwardODESol f Set.univ (x 0) x → ‖x 0 - x₀‖ < δ →
          ∀ t ≥ (0 : ℝ), ‖x t - x₀‖ ≤ K * Real.exp (-α * t) * ‖x 0 - x₀‖) := rfl

/-- Characterization of `ODE.IsLocallyExpStable`. -/
@[grind =]
theorem isLocallyExpStable_iff {f : E → E} {x₀ : E} :
    IsLocallyExpStable f x₀ ↔
      f x₀ = 0 ∧ ∃ δ > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
        ∀ x : ℝ → E, IsGlobalForwardODESol f Set.univ (x 0) x → ‖x 0 - x₀‖ < δ →
          ∀ t ≥ (0 : ℝ), ‖x t - x₀‖ ≤ K * Real.exp (-α * t) * ‖x 0 - x₀‖ := Iff.rfl

/-- **Poincaré–Lyapunov local exponential stability**: if `f : E → E` on a finite-dimensional real
normed space satisfies `f x₀ = 0` and has Hurwitz-stable Fréchet derivative `A` at `x₀`, then `x₀`
is locally exponentially stable. -/
theorem isLocallyExpStable_of_hasFDerivAt_isHurwitzStable [FiniteDimensional ℝ E]
    {f : E → E} {x₀ : E} {A : E →L[ℝ] E}
    (hf0 : f x₀ = 0) (hfderiv : HasFDerivAt f A x₀) (hA : A.IsHurwitzStable) :
    IsLocallyExpStable f x₀ := by
  obtain ⟨δ, hδ, K, hK, α, hα, hdec⟩ :=
    exists_localExpDecay_of_hasFDerivAt_isHurwitzStable hf0 hfderiv hA
  exact ⟨hf0, δ, hδ, K, hK, α, hα, fun x hx h0 t ht ↦
    hdec x hx.continuousOn (fun s hs ↦ hx.hasDerivWithinAt hs) h0 t ht⟩

/-- **Matrix-Jacobian local exponential stability on `ι → ℝ`**: if `f : (ι → ℝ) → (ι → ℝ)` satisfies
`f x₀ = 0` and has Hurwitz-stable Jacobian matrix `J` at `x₀`, then `x₀` is locally exponentially
stable. -/
theorem isLocallyExpStable_of_hasFDerivAt_matrix_isHurwitzStable
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} {x₀ : ι → ℝ} {J : Matrix ι ι ℝ}
    (hf0 : f x₀ = 0)
    (hfderiv : HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) x₀)
    (hJ : J.IsHurwitzStable) :
    IsLocallyExpStable f x₀ := by
  obtain ⟨δ, hδ, K, hK, α, hα, hdec⟩ :=
    exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable one_pos hf0 hfderiv hJ
  exact ⟨hf0, δ, hδ.1, K, hK, α, hα, fun x hx h0 t ht ↦
    (hdec x hx.continuousOn (fun s hs ↦ hx.hasDerivWithinAt hs) h0 t ht).2⟩

end LocalExpStability

/-! ### 3. Lyapunov's Global Asymptotic Stability Theorem -/

section GlobalLyapunovGAS

private lemma strictLyapunov_nonpos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {x₀ : E} {V' : E → E →L[ℝ] ℝ}
    (hf0 : f x₀ = 0) (hVdot : ∀ x, x ≠ x₀ → V' x (f x) < 0) (x : E) :
    V' x (f x) ≤ 0 := by
  by_cases hx : x = x₀
  · subst hx; rw [hf0, map_zero]
  · exact (hVdot x hx).le

/-- **Global existence and uniqueness under a strict radially unbounded Lyapunov function**: on a
proper real normed (hence Banach) space `E`, if `f` is locally Lipschitz on `Set.univ` with
`f x₀ = 0` and `V` is radially unbounded (`Tendsto V (cobounded E) atTop`) and Fréchet
differentiable with `V' x (f x) < 0` for `x ≠ x₀`, then every initial state `y₀ : E` admits a
unique global forward solution `x` on `[0, ∞)` satisfying `V (x t) ≤ V y₀` for all `t ≥ 0`. -/
theorem existsUnique_globalForwardODESol_of_strictLyapunov
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : E → E} {x₀ : E} {V : E → ℝ} {V' : E → E →L[ℝ] ℝ}
    (hf_lip : LocallyLipschitzOn Set.univ f) (hf0 : f x₀ = 0)
    (hVrad : Tendsto V (cobounded E) atTop) (hV' : ∀ x, HasFDerivAt V (V' x) x)
    (hVdot : ∀ x, x ≠ x₀ → V' x (f x) < 0) (y₀ : E) :
    ∃ x : ℝ → E, IsGlobalForwardODESol f Set.univ y₀ x ∧
      (∀ t ≥ (0 : ℝ), V (x t) ≤ V y₀) ∧
      ∀ y : ℝ → E, IsGlobalForwardODESol f Set.univ y₀ y → EqOn y x (Ici 0) := by
  have hV_cont : Continuous V := continuous_iff_continuousAt.mpr fun x ↦ (hV' x).continuousAt
  have hK : IsCompact {z : E | V z ≤ V y₀} :=
    isCompact_sublevel_of_tendsto_cobounded_atTop hVrad hV_cont (V y₀)
  obtain ⟨x, hx, _, hVle, huniq⟩ := exists_globalForwardODESol_of_lyapunov_hasFDerivAt
    isOpen_univ hf_lip hK (subset_univ _) (mem_univ y₀)
    (fun z hz ↦ hz.2) (fun z _ ↦ hV' z) (fun z _ ↦ strictLyapunov_nonpos hf0 hVdot z)
  exact ⟨x, hx, fun t ht ↦ hVle t ht, huniq⟩

/-- **Lyapunov stability from a strict Lyapunov function**: on a proper real normed space `E`, if
`f x₀ = 0` and `V` is Fréchet differentiable everywhere with `V x₀ = 0`, `V x > 0` for `x ≠ x₀`,
and `V' x (f x) < 0` for `x ≠ x₀`, then `x₀` is Lyapunov stable. -/
theorem isLyapunovStable_of_strictLyapunov
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : E → E} {x₀ : E} {V : E → ℝ} {V' : E → E →L[ℝ] ℝ}
    (hf0 : f x₀ = 0) (hV0 : V x₀ = 0) (hVpos : ∀ x, x ≠ x₀ → 0 < V x)
    (hV' : ∀ x, HasFDerivAt V (V' x) x) (hVdot : ∀ x, x ≠ x₀ → V' x (f x) < 0) :
    IsLyapunovStable f x₀ := by
  have hV_cont : Continuous V := continuous_iff_continuousAt.mpr fun x ↦ (hV' x).continuousAt
  refine ⟨hf0, fun ε hε ↦ ?_⟩
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · exact ⟨1, one_pos, fun T _ x _ _ t _ ↦ by
      rw [Subsingleton.elim (x t - x₀) 0, norm_zero]; exact hε⟩
  · let S : Set E := sphere x₀ ε
    have hS_comp : IsCompact S := isCompact_sphere x₀ ε
    have hS_ne : S.Nonempty := by
      obtain ⟨v, hv⟩ := exists_ne (0 : E)
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      refine ⟨x₀ + (ε / ‖v‖) • v, ?_⟩
      simp only [S, mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos hε hv_pos), div_mul_cancel₀ ε hv_pos.ne']
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hS_comp.exists_isMinOn hS_ne hV_cont.continuousOn
    have hz₀_ne : z₀ ≠ x₀ := fun h ↦ by
      have : dist z₀ x₀ = ε := mem_sphere.mp hz₀_mem
      rw [h, dist_self] at this
      linarith
    have hm_pos : 0 < V z₀ := hVpos z₀ hz₀_ne
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp (hV' x₀).continuousAt (V z₀) hm_pos
    refine ⟨min δ₀ ε, lt_min hδ₀_pos hε, fun T hT x hx h0 t ht ↦ ?_⟩
    have hVx0 : V (x 0) < V z₀ := by
      have hdist : dist (x 0) x₀ < δ₀ := by
        rw [dist_eq_norm]; exact h0.trans_le (min_le_left _ _)
      have hlt := hδ₀ hdist
      rw [Real.dist_eq, hV0, sub_zero] at hlt
      exact (le_abs_self _).trans_lt hlt
    have hVle : ∀ s ∈ Icc 0 T, V (x s) ≤ V (x 0) := fun s hs ↦ by
      simpa only [zero_mul, neg_zero, Real.exp_zero, mul_one, Function.comp_apply] using
        le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := V ∘ x)
          (V' := fun r ↦ V' (x r) (f (x r))) (lam := 0)
          (hV_cont.comp_continuousOn hx.continuousOn)
          (fun r hr ↦ (hV' (x r)).comp_hasDerivWithinAt r (hx.hasDerivWithinAt_Ici hr))
          (fun r _ ↦ by simpa using strictLyapunov_nonpos hf0 hVdot (x r)) hs
    by_contra hnot
    push Not at hnot
    have hφ_cont : ContinuousOn (fun s ↦ ‖x s - x₀‖) (Icc 0 t) :=
      ((hx.continuousOn.mono (Icc_subset_Icc_right ht.2)).sub continuousOn_const).norm
    have hmem_range : ε ∈ (fun s ↦ ‖x s - x₀‖) '' Icc 0 t :=
      intermediate_value_Icc ht.1 hφ_cont ⟨(h0.trans_le (min_le_right _ _)).le, hnot⟩
    obtain ⟨s, hs, hs_eq⟩ := hmem_range
    have hs_sphere : x s ∈ S := by rw [mem_sphere_iff_norm]; exact hs_eq
    have hmin_le : V z₀ ≤ V (x s) := hz₀_min hs_sphere
    have hs_le : V (x s) ≤ V (x 0) := hVle s ⟨hs.1, hs.2.trans ht.2⟩
    linarith

/-- **Lyapunov's Global Asymptotic Stability Theorem**: on a proper real normed (hence Banach)
space `E`, if `f : E → E` is locally Lipschitz on `Set.univ` with `f x₀ = 0`, and `V : E → ℝ` is
radially unbounded (`Tendsto V (cobounded E) atTop`) and Fréchet differentiable with `V x₀ = 0`,
`V x > 0` for `x ≠ x₀`, `x ↦ V' x (f x)` continuous, and `V' x (f x) < 0` for `x ≠ x₀`, then `x₀`
is globally asymptotically stable in `Set.univ`. -/
theorem isGloballyAsymptoticallyStableIn_univ_of_strictLyapunov
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : E → E} {x₀ : E} {V : E → ℝ} {V' : E → E →L[ℝ] ℝ}
    (hf_lip : LocallyLipschitzOn Set.univ f) (hf0 : f x₀ = 0)
    (hV0 : V x₀ = 0) (hVpos : ∀ x, x ≠ x₀ → 0 < V x) (hVrad : Tendsto V (cobounded E) atTop)
    (hV' : ∀ x, HasFDerivAt V (V' x) x) (hW_cont : Continuous fun x ↦ V' x (f x))
    (hVdot : ∀ x, x ≠ x₀ → V' x (f x) < 0) :
    IsGloballyAsymptoticallyStableIn f Set.univ x₀ := by
  have hf_cont : Continuous f := continuousOn_univ.mp hf_lip.continuousOn
  have hV_cont : Continuous V := continuous_iff_continuousAt.mpr fun x ↦ (hV' x).continuousAt
  refine ⟨mem_univ x₀, isLyapunovStable_of_strictLyapunov hf0 hV0 hVpos hV' hVdot, fun x hx _ ↦ ?_⟩
  let y : ℝ → E := fun t ↦ x (t + 1)
  have hy_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt y (f (y t)) t := fun t ht ↦ by
    have hpos : 0 < t + 1 := by linarith
    simpa only [Function.comp_def, one_smul, y] using
      (hx.hasDerivAt hpos).scomp t ((hasDerivAt_id' t).add_const (1 : ℝ))
  let W : E → ℝ := fun z ↦ -(V' z (f z))
  have hW_nonneg : ∀ z : E, 0 ≤ W z := fun z ↦ neg_nonneg.mpr (strictLyapunov_nonpos hf0 hVdot z)
  have hy_lim : Tendsto y atTop (𝓝 x₀) :=
    tendsto_of_lasalle (W := W) (vd := fun t ↦ V' (y t) (f (y t))) hf_cont hy_deriv hV_cont
      (isCompact_sublevel_of_tendsto_cobounded_atTop hVrad hV_cont (V (y 0))) hW_cont.neg hW_nonneg
      (fun t ht ↦ ((hV' (y t)).comp_hasDerivAt t (hy_deriv t ht)).hasDerivWithinAt)
      (fun t _ ↦ by simp [W])
      (fun z _ hz t ht ↦ by
        by_contra hne
        have hlt := hVdot (z t) hne
        have heq : -(V' (z t) (f (z t))) = 0 := (hz t ht).2
        linarith)
  have hshift := hy_lim.comp (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)
  simpa only [Function.comp_def, y, id_eq, neg_add_cancel_right] using hshift

end GlobalLyapunovGAS

/-! ### 4. Positive and Sharpness Witnesses -/

section Witnesses

private lemma sq_coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ t : ℝ, R ≤ |t| → M ≤ t ^ 2 := fun M ↦
  ⟨max M 1, fun t ht ↦ by
    have h1 : 1 ≤ |t| := (le_max_right M 1).trans ht
    have hM : M ≤ |t| := (le_max_left M 1).trans ht
    nlinarith [sq_abs t]⟩

/-- **Positive 2D nonlinear global attractor witness**: for
`f(x₀, x₁) = (-x₀ - x₀³ - x₁, x₀ - x₁ - x₁³)` on `Fin 2 → ℝ`, the quadratic Lyapunov function
`V(x₀, x₁) = x₀² + x₁²` certifies that `0` is globally asymptotically stable in `Set.univ`. -/
theorem isGloballyAsymptoticallyStableIn_nonlinearDamped_finTwo_witness :
    IsGloballyAsymptoticallyStableIn
      (fun x : Fin 2 → ℝ ↦ ![-(x 0) - (x 0) ^ 3 - x 1, x 0 - x 1 - (x 1) ^ 3]) Set.univ 0 := by
  let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
    fun x ↦ ![-(x 0) - (x 0) ^ 3 - x 1, x 0 - x 1 - (x 1) ^ 3]
  let V : (Fin 2 → ℝ) → ℝ := fun x ↦ (x 0) ^ 2 + (x 1) ^ 2
  let V' : (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] ℝ :=
    fun x ↦ (2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) +
      (2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  have hf_c1 : ContDiff ℝ 1 f := by
    refine contDiff_pi.mpr fun i ↦ ?_
    fin_cases i
    · change ContDiff ℝ 1 fun x : Fin 2 → ℝ ↦ -(x 0) - (x 0) ^ 3 - x 1
      fun_prop
    · change ContDiff ℝ 1 fun x : Fin 2 → ℝ ↦ x 0 - x 1 - (x 1) ^ 3
      fun_prop
  have hf_lip : LocallyLipschitzOn Set.univ f := fun x _ ↦ by
    obtain ⟨K, U, hU, hK⟩ := (hf_c1.contDiffAt (x := x)).exists_lipschitzOnWith
    exact ⟨K, U, mem_nhdsWithin_of_mem_nhds hU, hK⟩
  have hf0 : f 0 = 0 := by ext i; fin_cases i <;> simp [f]
  have hV0 : V 0 = 0 := by simp [V]
  have hVpos : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < V x := fun x hx ↦ by
    by_contra hle; push Not at hle; apply hx; ext i; fin_cases i
    · exact sq_eq_zero_iff.mp (show (x 0) ^ 2 = 0 by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
    · exact sq_eq_zero_iff.mp (show (x 1) ^ 2 = 0 by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
  have hVrad : Tendsto V (cobounded (Fin 2 → ℝ)) atTop :=
    tendsto_cobounded_atTop_finTwo_add ⟨0, fun t ↦ sq_nonneg t⟩ ⟨0, fun t ↦ sq_nonneg t⟩
      sq_coercive sq_coercive
  have hV' : ∀ x : Fin 2 → ℝ, HasFDerivAt V (V' x) x := fun x ↦ by
    have h0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ (y 0) ^ 2)
        ((2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) x := by
      have hd := (hasDerivAt_pow 2 (x 0)).comp_hasFDerivAt x
        (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).hasFDerivAt
      simpa only [Function.comp_def, ContinuousLinearMap.proj_apply, Nat.cast_ofNat,
        Nat.add_one_sub_one, pow_one] using hd
    have h1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ (y 1) ^ 2)
        ((2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) x := by
      have hd := (hasDerivAt_pow 2 (x 1)).comp_hasFDerivAt x
        (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).hasFDerivAt
      simpa only [Function.comp_def, ContinuousLinearMap.proj_apply, Nat.cast_ofNat,
        Nat.add_one_sub_one, pow_one] using hd
    exact h0.add h1
  have hVdot_eq : ∀ x : Fin 2 → ℝ,
      V' x (f x) = -2 * ((x 0) ^ 2 + (x 1) ^ 2 + (x 0) ^ 4 + (x 1) ^ 4) := fun x ↦ by
    simp only [V', f, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  have hW_cont : Continuous fun x : Fin 2 → ℝ ↦ V' x (f x) := by
    simp_rw [hVdot_eq]; fun_prop
  have hVdot : ∀ x : Fin 2 → ℝ, x ≠ 0 → V' x (f x) < 0 := fun x hx ↦ by
    rw [hVdot_eq]
    have hpos := hVpos x hx
    dsimp [V] at hpos
    nlinarith [sq_nonneg ((x 0) ^ 2), sq_nonneg ((x 1) ^ 2)]
  exact isGloballyAsymptoticallyStableIn_univ_of_strictLyapunov
    hf_lip hf0 hV0 hVpos hVrad hV' hW_cont hVdot

/-- **Positive 3D nonlinear instability witness**: for
`f(x₀, x₁, x₂) = (x₀ + x₁², -x₁ + x₂², -2 x₂ - x₀²)` on `Fin 3 → ℝ`, the Jacobian at `0` is
`diag(1, -1, -2)` with positive eigenvalue `1`, so `0` is not Lyapunov stable. -/
theorem not_isLyapunovStable_nonlinearUnstable_finThree_witness :
    ¬ IsLyapunovStable
      (fun x : Fin 3 → ℝ ↦ ![x 0 + (x 1) ^ 2, -(x 1) + (x 2) ^ 2, -2 * x 2 - (x 0) ^ 2]) 0 := by
  let f : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun x ↦ ![x 0 + (x 1) ^ 2, -(x 1) + (x 2) ^ 2, -2 * x 2 - (x 0) ^ 2]
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, -1, -2]
  have hf0 : f 0 = 0 := by ext i; fin_cases i <;> simp [f]
  have hf_c1 : ContDiffAt ℝ 1 f 0 := by
    refine (contDiff_pi.mpr fun i ↦ ?_).contDiffAt
    fin_cases i
    · change ContDiff ℝ 1 fun x : Fin 3 → ℝ ↦ x 0 + (x 1) ^ 2; fun_prop
    · change ContDiff ℝ 1 fun x : Fin 3 → ℝ ↦ -(x 1) + (x 2) ^ 2; fun_prop
    · change ContDiff ℝ 1 fun x : Fin 3 → ℝ ↦ -2 * x 2 - (x 0) ^ 2; fun_prop
  have hf' : HasFDerivAt f (LinearMap.toContinuousLinearMap M.mulVecLin) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : Fin 3 → ℝ) hε] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    have hdiff : f h - f 0 - (LinearMap.toContinuousLinearMap M.mulVecLin) h =
        ![(h 1) ^ 2, (h 2) ^ 2, -((h 0) ^ 2)] := by
      ext i; fin_cases i <;> simp [f, M, Matrix.mulVec_diagonal]; ring
    rw [zero_add, hdiff, pi_norm_le_iff_of_nonneg (mul_nonneg hε.le (norm_nonneg h))]
    intro i
    have hcoord : ∀ j : Fin 3, |h j| ^ 2 ≤ ε * ‖h‖ := fun j ↦ by
      have hj : |h j| ≤ ‖h‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm h j
      calc |h j| ^ 2 = |h j| * |h j| := sq _
        _ ≤ ‖h‖ * ‖h‖ := mul_le_mul hj hj (abs_nonneg _) (norm_nonneg _)
        _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hh.le (norm_nonneg _)
    fin_cases i
    · simpa only [Fin.zero_eta, Matrix.cons_val_zero, Real.norm_eq_abs, abs_pow] using hcoord 1
    · simpa only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Real.norm_eq_abs,
        abs_pow] using hcoord 2
    · simpa only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Real.norm_eq_abs, abs_neg, abs_pow] using hcoord 0
  have hpos : ∃ z : ℂ, aeval z M.charpoly = 0 ∧ 0 < z.re := by
    refine ⟨1, ?_, by norm_num⟩
    have hpoly : (M.map (algebraMap ℝ ℂ)).charpoly.eval (1 : ℂ) = 0 := by
      rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨![1, 0, 0], fun h ↦ by simpa using congrFun h 0, ?_⟩
      ext i; fin_cases i <;>
        simp [M, Matrix.scalar_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rwa [Matrix.charpoly_map, Polynomial.eval_map_algebraMap] at hpoly
  exact PaperLib.ODE.not_isLyapunovStable_of_contDiffAt_matrix_exists_re_pos hf0 hf_c1 hf' hpos

/-- **Sharpness witness (necessity of radial unboundedness)**: on `Fin 2 → ℝ`, for the smooth
vector field
`f(x₀, x₁) = (-x₀ + x₀² x₁, -x₀³ / (1 + x₀²)² - (1 - x₀⁴ / (2 (1 + x₀²)²)) x₁)`
and Lyapunov function `V(x₀, x₁) = x₀² / (1 + x₀²) + x₁²`, every hypothesis of
`ODE.isGloballyAsymptoticallyStableIn_univ_of_strictLyapunov` holds except radial unboundedness:
`f` is locally Lipschitz on `Set.univ` with `f 0 = 0`, `V 0 = 0`, `V x > 0` for `x ≠ 0`, `V` is
Fréchet differentiable everywhere with continuous strictly negative orbital derivative
`V' x (f x) < 0` for `x ≠ 0`, and `0` is locally exponentially stable; yet `V` does not tend to
`+∞` along `cobounded (Fin 2 → ℝ)` and `0` is not globally asymptotically stable in `Set.univ`
(witnessed by the escaping global forward solution `t ↦ (eᵗ, 2 e⁻ᵗ)`). -/
theorem not_isGloballyAsymptoticallyStableIn_without_cobounded_witness :
    let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦
      ![-(x 0) + (x 0) ^ 2 * x 1,
        -((x 0) ^ 3 / (1 + (x 0) ^ 2) ^ 2) -
          (1 - (x 0) ^ 4 / (2 * (1 + (x 0) ^ 2) ^ 2)) * x 1]
    let V : (Fin 2 → ℝ) → ℝ := fun x ↦ (x 0) ^ 2 / (1 + (x 0) ^ 2) + (x 1) ^ 2
    LocallyLipschitzOn Set.univ f ∧
    f 0 = 0 ∧
    V 0 = 0 ∧
    (∀ x, x ≠ 0 → 0 < V x) ∧
    (∃ V' : (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] ℝ,
      (∀ x, HasFDerivAt V (V' x) x) ∧
      (Continuous fun x ↦ V' x (f x)) ∧
      (∀ x, x ≠ 0 → V' x (f x) < 0)) ∧
    ¬ Tendsto V (cobounded (Fin 2 → ℝ)) atTop ∧
    IsLocallyExpStable f 0 ∧
    ¬ IsGloballyAsymptoticallyStableIn f Set.univ 0 := by
  intro f V
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  have hf_c1 : ContDiff ℝ 1 f := by
    refine contDiff_pi.mpr fun i ↦ ?_
    fin_cases i
    · change ContDiff ℝ 1 fun x : Fin 2 → ℝ ↦ -(x 0) + (x 0) ^ 2 * x 1
      fun_prop
    · change ContDiff ℝ 1 fun x : Fin 2 → ℝ ↦
        -((x 0) ^ 3 / (1 + (x 0) ^ 2) ^ 2) -
          (1 - (x 0) ^ 4 / (2 * (1 + (x 0) ^ 2) ^ 2)) * x 1
      have hden : ∀ x : Fin 2 → ℝ, (1 + (x 0) ^ 2) ^ 2 ≠ 0 := fun _ ↦ by positivity
      have hden2 : ∀ x : Fin 2 → ℝ, 2 * (1 + (x 0) ^ 2) ^ 2 ≠ 0 := fun _ ↦ by positivity
      have hc0 : ContDiff ℝ 1 (fun x : Fin 2 → ℝ ↦ x 0) := p0.contDiff
      have hc1 : ContDiff ℝ 1 (fun x : Fin 2 → ℝ ↦ x 1) := p1.contDiff
      have hq : ContDiff ℝ 1 (fun x : Fin 2 → ℝ ↦ (1 + (x 0) ^ 2) ^ 2) :=
        (contDiff_const.add (hc0.pow 2)).pow 2
      exact (((hc0.pow 3).div hq hden).neg).sub
        ((contDiff_const.sub ((hc0.pow 4).div (contDiff_const.mul hq) hden2)).mul hc1)
  have hf_lip : LocallyLipschitzOn Set.univ f := fun x _ ↦ by
    obtain ⟨K, U, hU, hK⟩ := (hf_c1.contDiffAt (x := x)).exists_lipschitzOnWith
    exact ⟨K, U, mem_nhdsWithin_of_mem_nhds hU, hK⟩
  have hf0 : f 0 = 0 := by ext i; fin_cases i <;> simp [f]
  have hV0 : V 0 = 0 := by simp [V]
  have hVpos : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < V x := fun x hx ↦ by
    have h0_nn : 0 ≤ (x 0) ^ 2 / (1 + (x 0) ^ 2) := by positivity
    have h1_nn : 0 ≤ (x 1) ^ 2 := sq_nonneg (x 1)
    by_contra hle
    push Not at hle
    have h0_eq : (x 0) ^ 2 / (1 + (x 0) ^ 2) = 0 := by dsimp [V] at hle; linarith
    have h1_eq : (x 1) ^ 2 = 0 := by dsimp [V] at hle; linarith
    have hden : 1 + (x 0) ^ 2 ≠ 0 := by positivity
    have hx0 : x 0 = 0 := sq_eq_zero_iff.mp ((div_eq_zero_iff.mp h0_eq).resolve_right hden)
    have hx1 : x 1 = 0 := sq_eq_zero_iff.mp h1_eq
    apply hx
    ext i
    fin_cases i <;> simp [hx0, hx1]
  let V' : (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] ℝ := fun x ↦
    (2 * x 0 / (1 + (x 0) ^ 2) ^ 2) • p0 + (2 * x 1) • p1
  have hV' : ∀ x : Fin 2 → ℝ, HasFDerivAt V (V' x) x := fun x ↦ by
    have hrat : HasDerivAt (fun u : ℝ ↦ u ^ 2 / (1 + u ^ 2))
        (2 * x 0 / (1 + (x 0) ^ 2) ^ 2) (x 0) := by
      have hnum : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * x 0) (x 0) := by
        simpa using hasDerivAt_pow 2 (x 0)
      have hden : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * x 0) (x 0) := by
        simpa using hnum.const_add (1 : ℝ)
      have hne : 1 + (x 0) ^ 2 ≠ 0 := by positivity
      exact (hnum.div hden hne).congr_deriv (by ring)
    have h0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ (y 0) ^ 2 / (1 + (y 0) ^ 2))
        ((2 * x 0 / (1 + (x 0) ^ 2) ^ 2) • p0) x := by
      simpa only [Function.comp_def, ContinuousLinearMap.proj_apply, p0] using
        hrat.comp_hasFDerivAt x p0.hasFDerivAt
    have h1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ (y 1) ^ 2) ((2 * x 1) • p1) x := by
      have hd := (hasDerivAt_pow 2 (x 1)).comp_hasFDerivAt x p1.hasFDerivAt
      simpa only [Function.comp_def, ContinuousLinearMap.proj_apply, Nat.cast_ofNat,
        Nat.add_one_sub_one, pow_one, p1] using hd
    exact h0.add h1
  have hVdot_eq : ∀ x : Fin 2 → ℝ,
      V' x (f x) =
        -(2 * (x 0) ^ 2 + (2 + 4 * (x 0) ^ 2 + (x 0) ^ 4) * (x 1) ^ 2) /
          (1 + (x 0) ^ 2) ^ 2 := fun x ↦ by
    have hne : 1 + (x 0) ^ 2 ≠ 0 := by positivity
    simp only [V', f, p0, p1, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hne]
    ring
  have hW_cont : Continuous fun x : Fin 2 → ℝ ↦ V' x (f x) := by
    simp_rw [hVdot_eq]
    refine Continuous.div ?_ ?_ (fun _ ↦ by positivity)
    · fun_prop
    · fun_prop
  have hVdot : ∀ x : Fin 2 → ℝ, x ≠ 0 → V' x (f x) < 0 := fun x hx ↦ by
    rw [hVdot_eq]
    have hden : 0 < (1 + (x 0) ^ 2) ^ 2 := by positivity
    have hsq_pos : 0 < (x 0) ^ 2 + (x 1) ^ 2 := by
      by_contra hle
      push Not at hle
      have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
      have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
      apply hx
      ext i
      fin_cases i <;> simp [hx0, hx1]
    have hnum : 0 < 2 * (x 0) ^ 2 + (2 + 4 * (x 0) ^ 2 + (x 0) ^ 4) * (x 1) ^ 2 := by
      have h4 : 0 ≤ (4 * (x 0) ^ 2 + (x 0) ^ 4) * (x 1) ^ 2 := by positivity
      linarith
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden
  have hnot_rad : ¬ Tendsto V (cobounded (Fin 2 → ℝ)) atTop := by
    intro hrad
    obtain ⟨R, hR⟩ := tendsto_cobounded_atTop_iff.mp hrad 2
    let z : Fin 2 → ℝ := ![max R 0, 0]
    have hz_norm : R ≤ ‖z‖ := by
      have h0 : ‖z 0‖ ≤ ‖z‖ := norm_le_pi_norm z 0
      have hmax : R ≤ ‖z 0‖ := by
        simp only [z, Matrix.cons_val_zero, Real.norm_eq_abs, abs_of_nonneg (le_max_right R 0)]
        exact le_max_left R 0
      exact hmax.trans h0
    have hge : 2 ≤ V z := hR z hz_norm
    have hpos : 0 < 1 + (max R 0) ^ 2 := by positivity
    have hlt : V z < 1 := by
      simp only [V, z, Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
      exact (div_lt_one hpos).mpr (by linarith)
    linarith
  have hloc : IsLocallyExpStable f 0 := by
    have hf' : HasFDerivAt f (-(ContinuousLinearMap.id ℝ (Fin 2 → ℝ))) 0 := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro ε hε
      filter_upwards [Metric.ball_mem_nhds (0 : Fin 2 → ℝ) (lt_min (half_pos hε) one_pos)] with h hh
      rw [Metric.mem_ball, dist_zero_right] at hh
      have hh_eps : ‖h‖ < ε / 2 := hh.trans_le (min_le_left _ _)
      have hh_one : ‖h‖ < 1 := hh.trans_le (min_le_right _ _)
      rw [zero_add, hf0, sub_zero, neg_apply, ContinuousLinearMap.id_apply,
        sub_neg_eq_add, pi_norm_le_iff_of_nonneg (mul_nonneg hε.le (norm_nonneg h))]
      intro i
      have h0 : |h 0| ≤ ‖h‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm h 0
      have h1 : |h 1| ≤ ‖h‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm h 1
      have hnn : 0 ≤ ‖h‖ := norm_nonneg h
      have hsq : ‖h‖ ^ 2 ≤ ε / 2 * ‖h‖ := by nlinarith
      have hcub : ‖h‖ ^ 3 ≤ ε / 2 * ‖h‖ := by nlinarith
      fin_cases i
      · have hval : (f h + h) 0 = (h 0) ^ 2 * h 1 := by
          simp only [Pi.add_apply, f, Matrix.cons_val_zero]; ring
        rw [show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, hval, Real.norm_eq_abs, abs_mul, abs_pow]
        have habs : |h 0| ^ 2 * |h 1| ≤ ‖h‖ ^ 3 := by
          calc |h 0| ^ 2 * |h 1| ≤ ‖h‖ ^ 2 * ‖h‖ :=
                mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h0 2) h1 (abs_nonneg _) (by positivity)
            _ = ‖h‖ ^ 3 := by ring
        nlinarith
      · have hden_ge : (1 : ℝ) ≤ (1 + (h 0) ^ 2) ^ 2 := by nlinarith [sq_nonneg (h 0)]
        have hden_pos : (0 : ℝ) < (1 + (h 0) ^ 2) ^ 2 := by linarith
        have hval : (f h + h) 1 =
            -((h 0) ^ 3 / (1 + (h 0) ^ 2) ^ 2) +
              (h 0) ^ 4 * h 1 / (2 * (1 + (h 0) ^ 2) ^ 2) := by
          simp only [Pi.add_apply, f, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
        rw [show (⟨1, by omega⟩ : Fin 2) = 1 from rfl, hval, Real.norm_eq_abs]
        have ht1 : |-((h 0) ^ 3 / (1 + (h 0) ^ 2) ^ 2)| ≤ ‖h‖ ^ 3 := by
          rw [abs_neg, abs_div, abs_of_pos hden_pos, abs_pow]
          exact (div_le_self (by positivity) hden_ge).trans (pow_le_pow_left₀ (abs_nonneg _) h0 3)
        have ht2 : |(h 0) ^ 4 * h 1 / (2 * (1 + (h 0) ^ 2) ^ 2)| ≤ ‖h‖ ^ 5 := by
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (1 + (h 0) ^ 2) ^ 2),
            abs_mul, abs_pow]
          have h2ge : (1 : ℝ) ≤ 2 * (1 + (h 0) ^ 2) ^ 2 := by linarith
          calc |h 0| ^ 4 * |h 1| / (2 * (1 + (h 0) ^ 2) ^ 2)
              ≤ |h 0| ^ 4 * |h 1| := div_le_self (by positivity) h2ge
            _ ≤ ‖h‖ ^ 4 * ‖h‖ :=
                mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h0 4) h1 (abs_nonneg _) (by positivity)
            _ = ‖h‖ ^ 5 := by ring
        have h5 : ‖h‖ ^ 5 ≤ ‖h‖ ^ 3 := pow_le_pow_of_le_one hnn hh_one.le (by norm_num)
        linarith [abs_add_le (-((h 0) ^ 3 / (1 + (h 0) ^ 2) ^ 2))
          ((h 0) ^ 4 * h 1 / (2 * (1 + (h 0) ^ 2) ^ 2))]
    exact isLocallyExpStable_of_hasFDerivAt_isHurwitzStable hf0 hf'
      ContinuousLinearMap.isHurwitzStable_neg_id
  have hnot_gas : ¬ IsGloballyAsymptoticallyStableIn f Set.univ 0 := by
    intro hgas
    let γ : ℝ → Fin 2 → ℝ := fun t ↦ ![Real.exp t, 2 * Real.exp (-t)]
    have hγ_sol : IsGlobalForwardODESol f Set.univ (γ 0) γ := by
      refine ⟨rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
      refine HasDerivAt.hasDerivWithinAt ?_
      rw [hasDerivAt_iff_hasFDerivAt]
      have hsmul : ContinuousLinearMap.toSpanSingleton ℝ (f (γ t)) =
          ContinuousLinearMap.pi fun i : Fin 2 ↦
            ContinuousLinearMap.toSpanSingleton ℝ (f (γ t) i) := by
        ext i
        simp
      rw [hsmul, hasFDerivAt_pi]
      intro i
      rw [← hasDerivAt_iff_hasFDerivAt]
      fin_cases i
      · have hval : f (γ t) 0 = Real.exp t := by
          simp only [f, γ, Matrix.cons_val_zero, Matrix.cons_val_one, Real.exp_neg]
          have hexp : Real.exp t ≠ 0 := Real.exp_ne_zero t
          field_simp [hexp]
          ring
        simpa only [Fin.zero_eta, γ, Matrix.cons_val_zero, hval] using Real.hasDerivAt_exp t
      · have hval : f (γ t) 1 = -(2 * Real.exp (-t)) := by
          simp only [f, γ, Matrix.cons_val_zero, Matrix.cons_val_one, Real.exp_neg]
          have hexp : Real.exp t ≠ 0 := Real.exp_ne_zero t
          have hden : 1 + (Real.exp t) ^ 2 ≠ 0 := by positivity
          field_simp [hexp, hden]
          ring
        have hd : HasDerivAt (fun s : ℝ ↦ 2 * Real.exp (-s)) (-(2 * Real.exp (-t))) t := by
          have hneg : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
            simpa using (hasDerivAt_id' t).neg.exp
          simpa [mul_neg] using hneg.const_mul 2
        simpa only [Fin.mk_one, γ, Matrix.cons_val_one, Matrix.cons_val_zero, hval] using hd
    have hlim : Tendsto γ atTop (𝓝 0) := hgas.2.2 γ hγ_sol (mem_univ _)
    have hlim0 : Tendsto (fun t : ℝ ↦ Real.exp t) atTop (𝓝 (0 : ℝ)) := by
      simpa only [Function.comp_def, γ, Matrix.cons_val_zero, Pi.zero_apply] using
        ((continuous_apply (0 : Fin 2)).tendsto 0).comp hlim
    have hev : ∀ᶠ t : ℝ in atTop, Real.exp t < 1 :=
      hlim0.eventually (Iio_mem_nhds one_pos)
    obtain ⟨T, hT⟩ := eventually_atTop.mp hev
    have hge1 : 1 ≤ Real.exp (max T 0) := Real.one_le_exp (le_max_right T 0)
    have hlt1 : Real.exp (max T 0) < 1 := hT (max T 0) (le_max_left T 0)
    linarith
  exact ⟨hf_lip, hf0, hV0, hVpos, ⟨V', hV', hW_cont, hVdot⟩, hnot_rad, hloc, hnot_gas⟩

/-- **Sharpness witness (necessity of strict dissipation)**: for the zero vector field `f ≡ 0` on
`ℝ`, `V(x) = x²` tends to `+∞` along `cobounded ℝ` and is positive definite with
`V'(x) f(x) = 0 ≤ 0`, yet `0` is not globally asymptotically stable in `Set.univ`. -/
theorem not_isGloballyAsymptoticallyStableIn_zero_without_strictDissipation_witness :
    Tendsto (fun x : ℝ ↦ x ^ 2) (cobounded ℝ) atTop ∧
      (∀ x : ℝ, x ≠ 0 → 0 < x ^ 2) ∧
      ¬ IsGloballyAsymptoticallyStableIn (fun _ : ℝ ↦ (0 : ℝ)) Set.univ 0 := by
  refine ⟨tendsto_cobounded_atTop_iff.mpr fun M ↦ sq_coercive M,
    fun x hx ↦ sq_pos_of_ne_zero hx, fun hgas ↦ ?_⟩
  have hconst : IsGlobalForwardODESol (fun _ : ℝ ↦ (0 : ℝ)) Set.univ (1 : ℝ) (fun _ ↦ (1 : ℝ)) :=
    ⟨rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt⟩
  have hlim : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    hgas.2.2 (fun _ ↦ 1) hconst (mem_univ 1)
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  norm_num at h10

end Witnesses

end ODE
