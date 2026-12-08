/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Semigroups.Duhamel
public import Mathlib.Analysis.Convex.Cone.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Semilinear Mild Well-Posedness, Finite-Time Blow-Up, and Cone-Positivity Propagation

Domain-agnostic analytical foundations for semilinear abstract Cauchy problems
`u'(t) = A u(t) + F(u(t))` driven by a strongly continuous semigroup `S` on a real Banach space,
finite-time blow-up via Levine's concavity and Kaplan's eigenfunction methods, and closed convex
cone propagation for linear nonautonomous Duhamel equations.

## Main declarations

* `FractionalEvolution.IsSemilinearMildSolutionOn`: mild solution predicate on `[0, T]` with
  `_def`, `_iff`, `continuousOn`, `eq_integral`, `apply_zero`, `eqOn_duhamel`, `congr`, and `mono`.
* `FractionalEvolution.exists_semilinear_mild_solution_local`: Pazy local mild solution existence
  via the Banach fixed-point theorem on `C([0, T], X)`.
* `FractionalEvolution.unique_semilinear_mild_solution`: uniqueness of semilinear mild solutions
  on `[0, T]` under local Lipschitz continuity on closed balls.
* `FractionalEvolution.exists_semilinearMildSolutionOn_and_not_const`: concrete positive and
  negative witnesses on `ℝ` for `F(x) = x ^ 2`.
* `FractionalEvolution.levine_concavity_bound_Icc`,
  `FractionalEvolution.levine_concavity_blowup_Icc`,
  `FractionalEvolution.levine_concavity_blowup_Ico`: scalar Levine concavity bounds.
* `FractionalEvolution.levine_hilbert_blowup`, `FractionalEvolution.levine_hilbert_no_global`:
  Hilbert-space Levine virial blow-up and non-existence of global solutions.
* `FractionalEvolution.kaplan_ode_ge_initial`, `FractionalEvolution.kaplan_ode_blowup`,
  `FractionalEvolution.kaplan_jensen_rpow`, `FractionalEvolution.kaplan_eigenfunction_blowup`:
  Kaplan scalar ODI initial lower bound and finite-time blow-up bound, probability-space `L^p`
  Jensen inequality, and weighted eigenfunction blow-up.
* `FractionalEvolution.cone_positivity_of_linear_duhamel`,
  `FractionalEvolution.nonneg_of_hasDerivAt_ge_neg_mul`: Ferreira–de Pablo closed convex cone
  propagation via Picard iteration and scalar differential-inequality nonnegativity.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped NNReal Topology

namespace FractionalEvolution

/-! ### Semilinear mild solutions: definition, local existence, and uniqueness -/

section SemilinearMild

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A mild solution on `[0, T]` of `u' = A u + F(u)`, `u(0) = u₀`, driven by a strongly continuous
semigroup `S`: `u` is continuous on `[0, T]` and satisfies Duhamel's integral equation
`u t = S.realOperator t u₀ + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (F (u s))` on `[0, T]`. -/
def IsSemilinearMildSolutionOn (S : StronglyContinuousSemigroup X) (F : X → X) (u₀ : X)
    (T : ℝ) (u : ℝ → X) : Prop :=
  ContinuousOn u (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T,
      u t = S.realOperator t u₀ + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (F (u s))

/-- Equational unfolding of `IsSemilinearMildSolutionOn`. -/
theorem isSemilinearMildSolutionOn_def (S : StronglyContinuousSemigroup X) (F : X → X) (u₀ : X)
    (T : ℝ) (u : ℝ → X) :
    IsSemilinearMildSolutionOn S F u₀ T u =
      (ContinuousOn u (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T,
          u t = S.realOperator t u₀ + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (F (u s))) := by
  rw [IsSemilinearMildSolutionOn]

/-- Logical unfolding of `IsSemilinearMildSolutionOn`. -/
@[simp, grind =]
theorem isSemilinearMildSolutionOn_iff {S : StronglyContinuousSemigroup X} {F : X → X} {u₀ : X}
    {T : ℝ} {u : ℝ → X} :
    IsSemilinearMildSolutionOn S F u₀ T u ↔
      ContinuousOn u (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T,
          u t = S.realOperator t u₀ + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (F (u s)) :=
  Iff.rfl

/-- Continuity on `[0, T]` of a semilinear mild solution. -/
theorem IsSemilinearMildSolutionOn.continuousOn {S : StronglyContinuousSemigroup X} {F : X → X}
    {u₀ : X} {T : ℝ} {u : ℝ → X} (hu : IsSemilinearMildSolutionOn S F u₀ T u) :
    ContinuousOn u (Icc 0 T) :=
  hu.1

/-- Duhamel integral identity of a semilinear mild solution at `t ∈ [0, T]`. -/
theorem IsSemilinearMildSolutionOn.eq_integral {S : StronglyContinuousSemigroup X} {F : X → X}
    {u₀ : X} {T : ℝ} {u : ℝ → X} (hu : IsSemilinearMildSolutionOn S F u₀ T u)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    u t = S.realOperator t u₀ + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (F (u s)) :=
  hu.2 t ht

/-- A semilinear mild solution on `[0, T]` with `0 ≤ T` satisfies `u 0 = u₀`. -/
theorem IsSemilinearMildSolutionOn.apply_zero {S : StronglyContinuousSemigroup X} {F : X → X}
    {u₀ : X} {T : ℝ} {u : ℝ → X} (hu : IsSemilinearMildSolutionOn S F u₀ T u) (hT : 0 ≤ T) :
    u 0 = u₀ := by
  simpa only [S.realOperator_zero_apply, intervalIntegral.integral_same, add_zero] using
    hu.eq_integral (left_mem_Icc.mpr hT)

/-- Bridge to `StronglyContinuousSemigroup.duhamelFlow`: every semilinear mild solution on `[0, T]`
agrees with `S.duhamelFlow (F ∘ u) u₀` on `[0, T]`. -/
theorem IsSemilinearMildSolutionOn.eqOn_duhamel {S : StronglyContinuousSemigroup X} {F : X → X}
    {u₀ : X} {T : ℝ} {u : ℝ → X} (hu : IsSemilinearMildSolutionOn S F u₀ T u) :
    EqOn u (S.duhamelFlow (F ∘ u) u₀) (Icc 0 T) := fun t ht ↦ by
  rw [hu.eq_integral ht, S.duhamel_eq_add_intervalIntegral (F ∘ u) u₀ ht.1]; rfl

/-- Congruence of `IsSemilinearMildSolutionOn` under agreement on `[0, T]`. -/
theorem IsSemilinearMildSolutionOn.congr {S : StronglyContinuousSemigroup X} {F : X → X}
    {u₀ : X} {T : ℝ} {u v : ℝ → X} (hu : IsSemilinearMildSolutionOn S F u₀ T u)
    (huv : EqOn u v (Icc 0 T)) :
    IsSemilinearMildSolutionOn S F u₀ T v := by
  refine ⟨hu.continuousOn.congr huv.symm, fun t ht ↦ ?_⟩
  rw [← huv ht, hu.eq_integral ht]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs
  rw [huv ⟨hs.1, hs.2.trans ht.2⟩]

/-- Restricting a semilinear mild solution from `[0, T]` to `[0, T']` for `T' ≤ T`. -/
theorem IsSemilinearMildSolutionOn.mono {S : StronglyContinuousSemigroup X} {F : X → X}
    {u₀ : X} {T T' : ℝ} {u : ℝ → X} (hu : IsSemilinearMildSolutionOn S F u₀ T u)
    (hTT' : T' ≤ T) :
    IsSemilinearMildSolutionOn S F u₀ T' u :=
  ⟨hu.continuousOn.mono (Icc_subset_Icc_right hTT'),
    fun _ ht ↦ hu.eq_integral (Icc_subset_Icc_right hTT' ht)⟩

omit [NormedSpace ℝ X] in
private lemma continuousOn_comp_lipschitz_ball {F : X → X} {r L : ℝ} (hL : 0 ≤ L)
    (hFlip : ∀ x y : X, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖F x - F y‖ ≤ L * ‖x - y‖)
    {s : Set ℝ} {u : ℝ → X} (hu : ContinuousOn u s) (hbd : ∀ t ∈ s, ‖u t‖ ≤ r) :
    ContinuousOn (fun t ↦ F (u t)) s := by
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hu t₀ ht₀ (ε / (L + 1))
    (div_pos hε (by positivity))
  refine ⟨δ, hδ, fun t ht hdt ↦ ?_⟩
  rw [dist_eq_norm]
  have hlt : ‖u t - u t₀‖ < ε / (L + 1) := by simpa only [dist_eq_norm] using hball t ht hdt
  calc ‖F (u t) - F (u t₀)‖
      ≤ L * ‖u t - u t₀‖ := hFlip _ _ (hbd t ht) (hbd t₀ ht₀)
    _ ≤ (L + 1) * ‖u t - u t₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hlt (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

end SemilinearMild

section PazyLocalWellPosedness

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma integrableOn_Ioc_convolution {S : StronglyContinuousSemigroup X} {f : ℝ → X}
    {T t : ℝ} (hf : ContinuousOn f (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    IntegrableOn (fun s ↦ S.realOperator (t - s) (f s)) (Ioc 0 t) volume :=
  ((S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
    (hf.mono (Icc_subset_Icc_right ht.2))).integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self

private lemma eq_zero_of_le_mul_setIntegral_Ioc {T K : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Icc 0 T)) (hφ_nn : ∀ t ∈ Icc 0 T, 0 ≤ φ t)
    (hgron : ∀ t ∈ Icc 0 T, φ t ≤ K * ∫ s in Ioc 0 t, φ s) :
    ∀ t ∈ Icc 0 T, φ t = 0 := by
  set lam : ℝ := 2 * K + 1
  have hlam : 0 < lam := by positivity
  let ψ : ℝ → ℝ := fun t ↦ Real.exp (-lam * t) * φ t
  have hψ_cont : ContinuousOn ψ (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hφ_cont
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hψ_cont
  have hM_nn : 0 ≤ ψ t₀ := mul_nonneg (Real.exp_nonneg _) (hφ_nn t₀ ht₀)
  have hφ_int : IntegrableOn φ (Ioc 0 t₀) volume :=
    ((hφ_cont.mono (Icc_subset_Icc_right ht₀.2)).integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hexp_int : IntegrableOn (fun s ↦ Real.exp (lam * s) * ψ t₀) (Ioc 0 t₀) volume :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const
      |>.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hpt : ∀ s ∈ Ioc 0 t₀, φ s ≤ Real.exp (lam * s) * ψ t₀ := fun s hs ↦ by
    have hmul := mul_le_mul_of_nonneg_left (hmax ⟨hs.1.le, hs.2.trans ht₀.2⟩)
      (Real.exp_nonneg (lam * s))
    have hcancel : Real.exp (lam * s) * ψ s = φ s := by
      dsimp only [ψ]; rw [← mul_assoc, ← Real.exp_add]
      have : lam * s + -lam * s = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    rwa [hcancel] at hmul
  have hint_exp : ∫ s in Ioc 0 t₀, Real.exp (lam * s) * ψ t₀ =
      (Real.exp (lam * t₀) - 1) / lam * ψ t₀ := by
    rw [integral_mul_const, ← intervalIntegral.integral_of_le ht₀.1]
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) t₀,
        HasDerivAt (fun r ↦ Real.exp (lam * r) / lam) (Real.exp (lam * s)) s := fun s _ ↦ by
      have hd := (((hasDerivAt_id s).const_mul lam).exp).div_const lam
      refine hd.congr_deriv ?_; simp only [id_eq]; field_simp [hlam.ne']
    have hcont : ContinuousOn (fun s ↦ Real.exp (lam * s)) (uIcc 0 t₀) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
      mul_zero, Real.exp_zero, sub_div]
  have hle_t₀ : φ t₀ ≤ K * ((Real.exp (lam * t₀) - 1) / lam * ψ t₀) :=
    (hgron t₀ ht₀).trans ((mul_le_mul_of_nonneg_left
      (setIntegral_mono_on hφ_int hexp_int measurableSet_Ioc hpt) hK).trans_eq (by rw [hint_exp]))
  have hψ_le : ψ t₀ ≤ (K / lam) * ψ t₀ := by
    have hmul := mul_le_mul_of_nonneg_left hle_t₀ (Real.exp_nonneg (-lam * t₀))
    have hcancel : Real.exp (-lam * t₀) * (Real.exp (lam * t₀) - 1) ≤ 1 := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      have : -lam * t₀ + lam * t₀ = 0 := by ring
      rw [this, Real.exp_zero]; linarith [Real.exp_pos (-lam * t₀)]
    have hstep : (K / lam) * (Real.exp (-lam * t₀) * (Real.exp (lam * t₀) - 1)) * ψ t₀ ≤
        (K / lam) * 1 * ψ t₀ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcancel (div_nonneg hK hlam.le)) hM_nn
    have hrhs : Real.exp (-lam * t₀) * (K * ((Real.exp (lam * t₀) - 1) / lam * ψ t₀)) =
        (K / lam) * (Real.exp (-lam * t₀) * (Real.exp (lam * t₀) - 1)) * ψ t₀ := by ring
    dsimp only [ψ]; linarith
  have hK_div : K / lam ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hlam two_pos]; dsimp only [lam]; linarith
  have hM0 : ψ t₀ = 0 := le_antisymm (by nlinarith) hM_nn
  intro t ht
  exact le_antisymm
    (nonpos_of_mul_nonpos_right ((hmax ht).trans_eq hM0) (Real.exp_pos (-lam * t))) (hφ_nn t ht)

/-- **Pazy local mild solution existence**: if `S` is a strongly continuous semigroup on a real
Banach space `X` satisfying `‖S.realOperator t‖ ≤ M * exp (ω * t)` (`0 < M`, `0 ≤ ω`) for `t ≥ 0`,
and `F : X → X` is locally Lipschitz on closed balls, then for every `u₀ : X` there exist `T > 0`
and `u : ℝ → X` satisfying `IsSemilinearMildSolutionOn S F u₀ T u`. -/
theorem exists_semilinear_mild_solution_local (S : StronglyContinuousSemigroup X) {F : X → X}
    {M ω : ℝ} (hM : 0 < M) (hω : 0 ≤ ω)
    (hS : ∀ t : ℝ, 0 ≤ t → ‖S.realOperator t‖ ≤ M * Real.exp (ω * t))
    (hF : ∀ r : ℝ, 0 ≤ r → ∃ L : ℝ, 0 ≤ L ∧
      ∀ x y : X, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖F x - F y‖ ≤ L * ‖x - y‖)
    (u₀ : X) :
    ∃ T : ℝ, 0 < T ∧ ∃ u : ℝ → X, IsSemilinearMildSolutionOn S F u₀ T u := by
  classical
  let M₁ : ℝ := M * Real.exp ω
  have hM₁ : 0 < M₁ := mul_pos hM (Real.exp_pos ω)
  have hS_unit : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖S.realOperator t‖ ≤ M₁ := fun t ht0 ht1 ↦
    (hS t ht0).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hM.le)
  let r : ℝ := M₁ * ‖u₀‖ + 1
  have hr : 0 ≤ r := by positivity
  obtain ⟨L, hL, hFlip⟩ := hF r hr
  let K : ℝ := L * r + ‖F 0‖
  have hK : 0 ≤ K := by positivity
  have hF_bound : ∀ x : X, ‖x‖ ≤ r → ‖F x‖ ≤ K := fun x hx ↦ by
    have h1 := hFlip x 0 hx (by simpa only [norm_zero] using hr)
    rw [sub_zero] at h1
    have h2 : ‖F x‖ ≤ ‖F 0‖ + ‖F x - F 0‖ := norm_le_insert' (F x) (F 0)
    have h3 : L * ‖x‖ ≤ L * r := mul_le_mul_of_nonneg_left hx hL
    dsimp only [K]; linarith
  let D : ℝ := M₁ * (K + 2 * L) + 1
  have hD : 1 ≤ D := by
    have : 0 ≤ M₁ * (K + 2 * L) := by positivity
    dsimp only [D]
    linarith
  have hD_pos : 0 < D := zero_lt_one.trans_le hD
  let T : ℝ := 1 / D
  have hT_pos : 0 < T := one_div_pos.mpr hD_pos
  have hT_le_one : T ≤ 1 := div_le_one_of_le₀ hD hD_pos.le
  have hMKT : M₁ * K * T ≤ 1 := by
    dsimp only [T]; rw [mul_one_div, div_le_one hD_pos]; dsimp only [D]
    nlinarith [mul_nonneg hM₁.le hL]
  have hMLT : M₁ * L * T ≤ 1 / 2 := by
    dsimp only [T]; rw [mul_one_div, div_le_div_iff₀ hD_pos two_pos]; dsimp only [D]
    nlinarith [mul_nonneg hM₁.le hK]
  let clamp : ℝ → Icc (0 : ℝ) T := fun s ↦
    ⟨min (max s 0) T, ⟨le_min (le_max_right s 0) hT_pos.le, min_le_right _ _⟩⟩
  have hclamp_cont : Continuous clamp :=
    ((continuous_id.max continuous_const).min continuous_const).subtype_mk _
  let B : Set C(Icc (0 : ℝ) T, X) :=
    {g | ∀ t : Icc (0 : ℝ) T, ‖g t - S.realOperator t.1 u₀‖ ≤ 1}
  have hB_closed : IsClosed B := by
    rw [show B = ⋂ t : Icc (0 : ℝ) T,
      {g : C(Icc (0 : ℝ) T, X) | ‖g t - S.realOperator t.1 u₀‖ ≤ 1} by ext g; simp [B]]
    refine isClosed_iInter fun t ↦ isClosed_le ?_ continuous_const
    have hev : Continuous (fun g : C(Icc (0 : ℝ) T, X) ↦ g t) :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun g₁ g₂ ↦ by
        simpa only [NNReal.coe_one, one_mul] using ContinuousMap.dist_apply_le_dist t).continuous
    exact (hev.sub continuous_const).norm
  let g₀ : C(Icc (0 : ℝ) T, X) :=
    ⟨fun t ↦ S.realOperator t.1 u₀,
      (S.continuous_realOperator_apply u₀).comp continuous_subtype_val⟩
  have hg₀_mem : g₀ ∈ B := fun t ↦ by simp [g₀]
  have hnorm_le_r : ∀ g ∈ B, ∀ t : Icc (0 : ℝ) T, ‖g t‖ ≤ r := fun g hg t ↦ by
    have h1 : ‖S.realOperator t.1 u₀‖ ≤ M₁ * ‖u₀‖ :=
      ((S.realOperator t.1).le_opNorm u₀).trans
        (mul_le_mul_of_nonneg_right (hS_unit t.1 t.2.1 (t.2.2.trans hT_le_one)) (norm_nonneg u₀))
    have h2 : ‖g t‖ ≤ ‖S.realOperator t.1 u₀‖ + ‖g t - S.realOperator t.1 u₀‖ :=
      norm_le_insert' (g t) (S.realOperator t.1 u₀)
    have h3 := hg t; dsimp only [r]; linarith
  have hF_comp_cont : ∀ g ∈ B, ContinuousOn (fun s : ℝ ↦ F (g (clamp s))) (Ici 0) := fun g hg ↦
    continuousOn_comp_lipschitz_ball hL hFlip (g.continuous.comp hclamp_cont).continuousOn
      fun s _ ↦ hnorm_le_r g hg (clamp s)
  let Φ : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X) := fun g ↦
    if hg : g ∈ B then
      ⟨fun t ↦ S.duhamelFlow (fun s ↦ F (g (clamp s))) u₀ t.1,
        ((S.continuousOn_duhamel (hF_comp_cont g hg) u₀).mono Icc_subset_Ici_self).comp_continuous
          continuous_subtype_val fun t ↦ t.2⟩
    else g₀
  have hΦ_apply : ∀ g ∈ B, ∀ t : Icc (0 : ℝ) T,
      Φ g t = S.duhamelFlow (fun s ↦ F (g (clamp s))) u₀ t.1 := fun g hg t ↦ by
    simp only [Φ, hg, ↓reduceDIte, ContinuousMap.coe_mk]
  have hΦ_maps : MapsTo Φ B B := fun g hg t ↦ by
    rw [hΦ_apply g hg t, S.duhamel_apply, add_sub_cancel_left]
    have hpt : ∀ s ∈ Ioc 0 t.1, ‖S.realOperator (t.1 - s) (F (g (clamp s)))‖ ≤ M₁ * K :=
      fun s hs ↦ ((S.realOperator _).le_opNorm _).trans
        (mul_le_mul (hS_unit _ (sub_nonneg.mpr hs.2) (by linarith [hs.1, t.2.2, hT_le_one]))
          (hF_bound _ (hnorm_le_r g hg (clamp s))) (norm_nonneg _) hM₁.le)
    have hbd := norm_setIntegral_le_of_norm_le_const (measure_Ioc_lt_top (μ := volume)) hpt
    rw [Real.volume_real_Ioc_of_le t.2.1, sub_zero] at hbd
    exact hbd.trans ((mul_le_mul_of_nonneg_left t.2.2 (mul_nonneg hM₁.le hK)).trans hMKT)
  have hΦ_contr : ContractingWith (1 / 2 : ℝ≥0) (hΦ_maps.restrict Φ B B) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_⟩
    change dist (Φ g₁.1) (Φ g₂.1) ≤ (1 / 2 : ℝ) * dist g₁.1 g₂.1
    rw [ContinuousMap.dist_le (by positivity)]
    intro t
    rw [dist_eq_norm, hΦ_apply g₁.1 g₁.2 t, hΦ_apply g₂.1 g₂.2 t,
      S.duhamel_apply, S.duhamel_apply, add_sub_add_left_eq_sub,
      ← integral_sub (integrableOn_Ioc_convolution ((hF_comp_cont g₁.1 g₁.2).mono
        Icc_subset_Ici_self) t.2) (integrableOn_Ioc_convolution ((hF_comp_cont g₂.1 g₂.2).mono
          Icc_subset_Ici_self) t.2),
      setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ (map_sub _ _ _).symm]
    have hpt : ∀ s ∈ Ioc 0 t.1,
        ‖S.realOperator (t.1 - s) (F (g₁.1 (clamp s)) - F (g₂.1 (clamp s)))‖ ≤
          M₁ * L * dist g₁.1 g₂.1 := fun s hs ↦ by
      have hdist : ‖g₁.1 (clamp s) - g₂.1 (clamp s)‖ ≤ dist g₁.1 g₂.1 := by
        rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist (clamp s)
      calc ‖S.realOperator (t.1 - s) (F (g₁.1 (clamp s)) - F (g₂.1 (clamp s)))‖
          ≤ ‖S.realOperator (t.1 - s)‖ * ‖F (g₁.1 (clamp s)) - F (g₂.1 (clamp s))‖ :=
            (S.realOperator _).le_opNorm _
        _ ≤ M₁ * (L * ‖g₁.1 (clamp s) - g₂.1 (clamp s)‖) :=
            mul_le_mul (hS_unit _ (sub_nonneg.mpr hs.2) (by linarith [hs.1, t.2.2, hT_le_one]))
              (hFlip _ _ (hnorm_le_r g₁.1 g₁.2 (clamp s)) (hnorm_le_r g₂.1 g₂.2 (clamp s)))
              (norm_nonneg _) hM₁.le
        _ ≤ M₁ * (L * dist g₁.1 g₂.1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist hL) hM₁.le
        _ = M₁ * L * dist g₁.1 g₂.1 := (mul_assoc _ _ _).symm
    have hbd := norm_setIntegral_le_of_norm_le_const (measure_Ioc_lt_top (μ := volume)) hpt
    rw [Real.volume_real_Ioc_of_le t.2.1, sub_zero] at hbd
    calc ‖∫ s in Ioc 0 t.1,
            S.realOperator (t.1 - s) (F (g₁.1 (clamp s)) - F (g₂.1 (clamp s)))‖
        ≤ M₁ * L * t.1 * dist g₁.1 g₂.1 := hbd.trans_eq (by ring)
      _ ≤ M₁ * L * T * dist g₁.1 g₂.1 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left t.2.2 (mul_nonneg hM₁.le hL)) dist_nonneg
      _ ≤ (1 / 2) * dist g₁.1 g₂.1 := mul_le_mul_of_nonneg_right hMLT dist_nonneg
  obtain ⟨g_fix, hg_mem, hg_fix, _, _⟩ :=
    hΦ_contr.exists_fixedPoint' hB_closed.isComplete hΦ_maps hg₀_mem (edist_ne_top g₀ (Φ g₀))
  refine ⟨T, hT_pos, fun s ↦ g_fix (clamp s), (g_fix.continuous.comp hclamp_cont).continuousOn,
    fun t ht ↦ ?_⟩
  have hcl : clamp t = ⟨t, ht⟩ :=
    Subtype.ext (by simp only [clamp, max_eq_left ht.1, min_eq_left ht.2])
  have hpt : g_fix ⟨t, ht⟩ = Φ g_fix ⟨t, ht⟩ := by rw [hg_fix.eq]
  dsimp only
  rw [hcl, hpt, hΦ_apply g_fix hg_mem ⟨t, ht⟩, S.duhamel_eq_add_intervalIntegral _ u₀ ht.1]

/-- **Uniqueness of semilinear mild solutions**: if `u` and `v` are both semilinear mild solutions
on `[0, T]` (`0 ≤ T`) for a strongly continuous semigroup `S` on a real Banach space `X` and a
locally Lipschitz nonlinearity `F : X → X`, then `u` and `v` coincide on `[0, T]`. -/
theorem unique_semilinear_mild_solution {S : StronglyContinuousSemigroup X} {F : X → X} {u₀ : X}
    {T : ℝ} (hT : 0 ≤ T)
    (hF : ∀ r : ℝ, 0 ≤ r → ∃ L : ℝ, 0 ≤ L ∧
      ∀ x y : X, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖F x - F y‖ ≤ L * ‖x - y‖)
    {u v : ℝ → X}
    (hu : IsSemilinearMildSolutionOn S F u₀ T u)
    (hv : IsSemilinearMildSolutionOn S F u₀ T v) :
    EqOn u v (Icc 0 T) := by
  obtain ⟨r₁, hr₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.continuousOn
  obtain ⟨r₂, hr₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hv.continuousOn
  let r : ℝ := max (max r₁ r₂) 0
  have hu_le : ∀ s ∈ Icc 0 T, ‖u s‖ ≤ r := fun s hs ↦
    (hr₁ s hs).trans ((le_max_left r₁ r₂).trans (le_max_left _ _))
  have hv_le : ∀ s ∈ Icc 0 T, ‖v s‖ ≤ r := fun s hs ↦
    (hr₂ s hs).trans ((le_max_right r₁ r₂).trans (le_max_left _ _))
  obtain ⟨L, hL, hFlip⟩ := hF r (le_max_right _ _)
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  let C : ℝ := M * Real.exp (max ω 0 * T)
  have hC : 0 ≤ C := mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _)
  have hFu_cont : ContinuousOn (fun s ↦ F (u s)) (Icc 0 T) :=
    continuousOn_comp_lipschitz_ball hL hFlip hu.continuousOn hu_le
  have hFv_cont : ContinuousOn (fun s ↦ F (v s)) (Icc 0 T) :=
    continuousOn_comp_lipschitz_ball hL hFlip hv.continuousOn hv_le
  have hzero := eq_zero_of_le_mul_setIntegral_Ioc hT (mul_nonneg hC hL)
    (hu.continuousOn.sub hv.continuousOn).norm (fun _ _ ↦ norm_nonneg _) fun t ht ↦ by
    have hdiff : u t - v t =
        ∫ s in Ioc 0 t, S.realOperator (t - s) (F (u s) - F (v s)) := by
      rw [hu.eq_integral ht, hv.eq_integral ht, add_sub_add_left_eq_sub,
        intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
        ← integral_sub (integrableOn_Ioc_convolution hFu_cont ht)
          (integrableOn_Ioc_convolution hFv_cont ht)]
      exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ (map_sub _ _ _).symm
    simp only [Pi.sub_apply]
    rw [hdiff]
    have hint_l : IntegrableOn (fun s ↦ ‖S.realOperator (t - s) (F (u s) - F (v s))‖)
        (Ioc 0 t) volume :=
      (integrableOn_Ioc_convolution (S := S) (hFu_cont.sub hFv_cont) ht).norm
    have hint_r : IntegrableOn (fun s ↦ C * L * ‖u s - v s‖) (Ioc 0 t) volume :=
      ((((hu.continuousOn.sub hv.continuousOn).norm.mono
        (Icc_subset_Icc_right ht.2)).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self).const_mul (C * L)
    calc ‖∫ s in Ioc 0 t, S.realOperator (t - s) (F (u s) - F (v s))‖
        ≤ ∫ s in Ioc 0 t, ‖S.realOperator (t - s) (F (u s) - F (v s))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ioc 0 t, C * L * ‖u s - v s‖ := by
          refine setIntegral_mono_on hint_l hint_r measurableSet_Ioc fun s hs ↦ ?_
          have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
          have hS_le : ‖S.realOperator (t - s)‖ ≤ C :=
            hb.norm_le_mul_exp_max_zero_mul_of_le (sub_nonneg.mpr hs.2) (by linarith [hs.1, ht.2])
          exact ((S.realOperator _).le_opNorm _).trans
            ((mul_le_mul hS_le (hFlip _ _ (hu_le s hsT) (hv_le s hsT)) (norm_nonneg _) hC).trans_eq
              (mul_assoc _ _ _).symm)
      _ = C * L * ∫ s in Ioc 0 t, ‖u s - v s‖ := integral_const_mul _ _
  exact fun t ht ↦ sub_eq_zero.mp (norm_eq_zero.mp (hzero t ht))

/-- Non-vacuous positive and negative witnesses for `IsSemilinearMildSolutionOn` on `ℝ`: for the
identity semigroup and quadratic nonlinearity `F(x) = x ^ 2` with `u₀ = 1` on `[0, 1 / 2]`,
`t ↦ (1 - t)⁻¹` is a semilinear mild solution whereas the constant trajectory `t ↦ 1` is not. -/
theorem exists_semilinearMildSolutionOn_and_not_const :
    IsSemilinearMildSolutionOn (StronglyContinuousSemigroup.id ℝ) (fun x : ℝ ↦ x ^ 2) 1 (1 / 2)
        (fun t ↦ (1 - t)⁻¹) ∧
      ¬ IsSemilinearMildSolutionOn (StronglyContinuousSemigroup.id ℝ) (fun x : ℝ ↦ x ^ 2) 1 (1 / 2)
        (fun _ ↦ (1 : ℝ)) := by
  have hid : ∀ r : ℝ, (StronglyContinuousSemigroup.id ℝ).realOperator r =
      ContinuousLinearMap.id ℝ ℝ := fun r ↦ by
    rw [StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.id_apply]
  refine ⟨⟨fun s hs ↦ ((continuousAt_const.sub continuousAt_id).inv₀
      (by simp only [Pi.sub_apply, id_eq]; linarith [hs.2])).continuousWithinAt,
    fun t ht ↦ ?_⟩, fun hbad ↦ ?_⟩
  · simp only [hid, ContinuousLinearMap.id_apply]
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun r : ℝ ↦ (1 - r)⁻¹) (((1 - s)⁻¹) ^ 2) s := fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs
      have hne : 1 - s ≠ 0 := by linarith [hs.2, ht.2]
      refine (((hasDerivAt_id s).const_sub (1 : ℝ)).inv hne).congr_deriv ?_
      simp only [id_eq]; field_simp [hne]
    have hcont : ContinuousOn (fun s : ℝ ↦ ((1 - s)⁻¹) ^ 2) (uIcc 0 t) := by
      rw [uIcc_of_le ht.1]
      exact fun s hs ↦ (((continuousAt_const.sub continuousAt_id).inv₀
        (by simp only [Pi.sub_apply, id_eq]; linarith [hs.2, ht.2])).pow 2).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    norm_num
  · have hhalf := hbad.eq_integral (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) by norm_num)
    simp only [hid, ContinuousLinearMap.id_apply, one_pow, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_one] at hhalf
    norm_num at hhalf

end PazyLocalWellPosedness

/-! ### Levine's concavity blow-up method -/

section LevineConcavity

/-- Tangent-line concavity upper bound for `I(t) ^ (-α₀)` on `[0, T]` (`0 ≤ T`, `α₀ > 0`):
if `I` and `I'` are continuous on `[0, T]`, `I > 0` on `[0, T]`, `I` is twice differentiable on
`(0, T)`, and `I t * I'' t - (1 + α₀) * (I' t) ^ 2 ≥ 0` on `(0, T)`, then
`(I t) ^ (-α₀) ≤ (I 0) ^ (-α₀) - α₀ * (I 0) ^ (-α₀ - 1) * I' 0 * t` for all `t ∈ [0, T]`. -/
theorem levine_concavity_bound_Icc {I I' I'' : ℝ → ℝ} {T α₀ : ℝ} (hT : 0 ≤ T) (hα : 0 < α₀)
    (hI_cont : ContinuousOn I (Icc 0 T)) (hI'_cont : ContinuousOn I' (Icc 0 T))
    (hI_pos : ∀ t ∈ Icc 0 T, 0 < I t)
    (hI_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt I (I' t) t)
    (hI'_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt I' (I'' t) t)
    (hconc : ∀ t ∈ Ioo 0 T, 0 ≤ I t * I'' t - (1 + α₀) * (I' t) ^ 2) :
    ∀ t ∈ Icc 0 T,
      (I t) ^ (-α₀) ≤ (I 0) ^ (-α₀) - α₀ * (I 0) ^ (-α₀ - 1) * I' 0 * t := by
  let g : ℝ → ℝ := fun t ↦ (I t) ^ (-α₀)
  let g' : ℝ → ℝ := fun t ↦ -α₀ * ((I t) ^ (-α₀ - 1) * I' t)
  let g'' : ℝ → ℝ := fun t ↦
    -α₀ * (I t) ^ (-α₀ - 2) * (I t * I'' t - (1 + α₀) * (I' t) ^ 2)
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    hI_cont.rpow_const fun t ht ↦ Or.inl (hI_pos t ht).ne'
  have hg'_cont : ContinuousOn g' (Icc 0 T) :=
    continuousOn_const.mul ((hI_cont.rpow_const fun t ht ↦ Or.inl (hI_pos t ht).ne').mul hI'_cont)
  have hg_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hpos : 0 < I t := hI_pos t (Ioo_subset_Icc_self ht)
    refine ((Real.hasDerivAt_rpow_const (p := -α₀) (Or.inl hpos.ne')).comp t
      (hI_deriv t ht)).congr_deriv ?_
    dsimp only [g']; ring
  have hg'_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt g' (g'' t) t := fun t ht ↦ by
    have hpos : 0 < I t := hI_pos t (Ioo_subset_Icc_self ht)
    have hmul := (((Real.hasDerivAt_rpow_const (p := -α₀ - 1) (Or.inl hpos.ne')).comp t
      (hI_deriv t ht)).mul (hI'_deriv t ht)).const_mul (-α₀)
    have hexp : (I t) ^ (-α₀ - 1) = (I t) ^ (-α₀ - 2) * I t := by
      have h1 := (Real.rpow_add hpos (-α₀ - 2) 1).symm
      rw [Real.rpow_one, show -α₀ - 2 + 1 = -α₀ - 1 by ring] at h1; exact h1.symm
    refine hmul.congr_deriv ?_
    simp only [g'', Function.comp_apply]
    rw [show -α₀ - 1 - 1 = -α₀ - 2 by ring, hexp]; ring
  have hg'_anti : AntitoneOn g' (Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hg'_cont
      (fun t ht ↦ by rw [interior_Icc] at ht; exact (hg'_deriv t ht).hasDerivWithinAt)
      fun t ht ↦ by
        rw [interior_Icc] at ht
        have hpos := hI_pos t (Ioo_subset_Icc_self ht)
        have hfac : 0 ≤ α₀ * (I t) ^ (-α₀ - 2) * (I t * I'' t - (1 + α₀) * (I' t) ^ 2) :=
          mul_nonneg (mul_nonneg hα.le (Real.rpow_pos_of_pos hpos _).le) (hconc t ht)
        dsimp only [g'']; linarith
  let h : ℝ → ℝ := fun t ↦ g t - (g 0 + g' 0 * t)
  have hh_anti : AntitoneOn h (Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (hg_cont.sub (continuousOn_const.add (continuousOn_const.mul continuousOn_id)))
      (f' := fun t ↦ g' t - g' 0)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (((hg_deriv t ht).sub ((hasDerivAt_const t (g 0)).add
          ((hasDerivAt_id t).const_mul (g' 0)))).congr_deriv (by ring)).hasDerivWithinAt)
      fun t ht ↦ by
        rw [interior_Icc] at ht
        exact sub_nonpos.mpr (hg'_anti (left_mem_Icc.mpr hT) (Ioo_subset_Icc_self ht) ht.1.le)
  intro t ht
  have hle := hh_anti (left_mem_Icc.mpr hT) ht ht.1
  dsimp only [h, g, g'] at hle
  linarith

/-- **Levine concavity blow-up on `[0, T]`**: under `I t * I'' t - (1 + α₀) * (I' t) ^ 2 ≥ 0`
(`α₀ > 0`) on `(0, T)` with `I > 0` on `[0, T]` and `0 < I' 0`, we have
`T < I 0 / (α₀ * I' 0)`. -/
theorem levine_concavity_blowup_Icc {I I' I'' : ℝ → ℝ} {T α₀ : ℝ} (hT : 0 ≤ T) (hα : 0 < α₀)
    (hI_cont : ContinuousOn I (Icc 0 T)) (hI'_cont : ContinuousOn I' (Icc 0 T))
    (hI_pos : ∀ t ∈ Icc 0 T, 0 < I t)
    (hI_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt I (I' t) t)
    (hI'_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt I' (I'' t) t)
    (hI'0 : 0 < I' 0)
    (hconc : ∀ t ∈ Ioo 0 T, 0 ≤ I t * I'' t - (1 + α₀) * (I' t) ^ 2) :
    T < I 0 / (α₀ * I' 0) := by
  have hbound := levine_concavity_bound_Icc hT hα hI_cont hI'_cont hI_pos hI_deriv hI'_deriv
    hconc T (right_mem_Icc.mpr hT)
  have hI0 : 0 < I 0 := hI_pos 0 (left_mem_Icc.mpr hT)
  have hIT : 0 < (I T) ^ (-α₀) := Real.rpow_pos_of_pos (hI_pos T (right_mem_Icc.mpr hT)) _
  have hfac : (I 0) ^ (-α₀) = (I 0) ^ (-α₀ - 1) * I 0 := by
    have h1 := (Real.rpow_add hI0 (-α₀ - 1) 1).symm
    rw [Real.rpow_one, sub_add_cancel] at h1; exact h1.symm
  have hsub_pos : 0 < I 0 - α₀ * I' 0 * T :=
    pos_of_mul_pos_right (by linarith [hfac]) (Real.rpow_pos_of_pos hI0 _).le
  rw [lt_div_iff₀ (mul_pos hα hI'0)]; linarith

/-- **Levine concavity blow-up on `[0, T)`**: if `0 < T`, `0 < α₀`, `0 < I' 0`, and on `[0, T)`
we have `0 < I t`, `HasDerivAt I (I' t) t`, `HasDerivAt I' (I'' t) t`, and
`I t * I'' t - (1 + α₀) * (I' t) ^ 2 ≥ 0`, then `T ≤ I 0 / (α₀ * I' 0)`. -/
theorem levine_concavity_blowup_Ico {I I' I'' : ℝ → ℝ} {T α₀ : ℝ} (hT : 0 < T) (hα : 0 < α₀)
    (hI_pos : ∀ t ∈ Ico 0 T, 0 < I t)
    (hI_deriv : ∀ t ∈ Ico 0 T, HasDerivAt I (I' t) t)
    (hI'_deriv : ∀ t ∈ Ico 0 T, HasDerivAt I' (I'' t) t)
    (hI'0 : 0 < I' 0)
    (hconc : ∀ t ∈ Ico 0 T, 0 ≤ I t * I'' t - (1 + α₀) * (I' t) ^ 2) :
    T ≤ I 0 / (α₀ * I' 0) := by
  by_contra hnot; push Not at hnot
  set t₀ : ℝ := I 0 / (α₀ * I' 0)
  have ht₀_nn : 0 ≤ t₀ := div_nonneg (hI_pos 0 (left_mem_Ico.mpr hT)).le (mul_pos hα hI'0).le
  have hsub : Icc 0 t₀ ⊆ Ico 0 T := Icc_subset_Ico_right hnot
  exact lt_irrefl t₀ <| levine_concavity_blowup_Icc ht₀_nn hα
    (fun s hs ↦ (hI_deriv s (hsub hs)).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hI'_deriv s (hsub hs)).continuousAt.continuousWithinAt)
    (fun s hs ↦ hI_pos s (hsub hs))
    (fun s hs ↦ hI_deriv s (hsub (Ioo_subset_Icc_self hs)))
    (fun s hs ↦ hI'_deriv s (hsub (Ioo_subset_Icc_self hs)))
    hI'0 (fun s hs ↦ hconc s (hsub (Ioo_subset_Icc_self hs)))

end LevineConcavity

section LevineHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma integral_inner_sq_le_mul {u v : ℝ → H} {t : ℝ} (ht : 0 ≤ t)
    (hu : ContinuousOn u (Icc 0 t)) (hv : ContinuousOn v (Icc 0 t)) :
    (∫ s in (0 : ℝ)..t, inner ℝ (u s) (v s)) ^ 2 ≤
      (∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2) * (∫ s in (0 : ℝ)..t, ‖v s‖ ^ 2) := by
  set A : ℝ := ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2
  set B : ℝ := ∫ s in (0 : ℝ)..t, ‖v s‖ ^ 2
  set C : ℝ := ∫ s in (0 : ℝ)..t, inner ℝ (u s) (v s)
  have hiu : IntervalIntegrable (fun s ↦ ‖u s‖ ^ 2) volume 0 t :=
    (uIcc_of_le ht ▸ hu.norm.pow 2).intervalIntegrable
  have hiv : IntervalIntegrable (fun s ↦ ‖v s‖ ^ 2) volume 0 t :=
    (uIcc_of_le ht ▸ hv.norm.pow 2).intervalIntegrable
  have hiuv : IntervalIntegrable (fun s ↦ inner ℝ (u s) (v s)) volume 0 t :=
    (uIcc_of_le ht ▸ hu.inner hv).intervalIntegrable
  have hquad : ∀ lam : ℝ, 0 ≤ lam ^ 2 * A + 2 * lam * C + B := fun lam ↦ by
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, ‖lam • u s + v s‖ ^ 2 :=
      intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _
    have hexpand : ∀ s : ℝ, ‖lam • u s + v s‖ ^ 2 =
        lam ^ 2 * ‖u s‖ ^ 2 + (2 * lam * inner ℝ (u s) (v s) + ‖v s‖ ^ 2) := fun s ↦ by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left]
      ring
    have heq : (∫ s in (0 : ℝ)..t, ‖lam • u s + v s‖ ^ 2) = lam ^ 2 * A + 2 * lam * C + B := by
      simp_rw [hexpand]
      rw [intervalIntegral.integral_add (hiu.const_mul _) ((hiuv.const_mul _).add hiv),
        intervalIntegral.integral_add (hiuv.const_mul _) hiv,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
    linarith
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _
  rcases hA_nn.eq_or_lt with hA0 | hA_pos
  · have hC0 : C = 0 := by
      by_contra hCne
      have hq := hquad (-(B + 1) / (2 * C))
      rw [← hA0, mul_zero, zero_add] at hq
      have : 2 * (-(B + 1) / (2 * C)) * C = -(B + 1) := by field_simp [hCne]
      linarith
    rw [hC0, ← hA0]; norm_num
  · have hq := hquad (-C / A)
    have hsimp : (-C / A) ^ 2 * A + 2 * (-C / A) * C + B = (A * B - C ^ 2) / A := by
      field_simp [hA_pos.ne']; ring
    rw [hsimp, le_div_iff₀ hA_pos, zero_mul] at hq; linarith

private lemma cauchy_schwarz_shift {A B C β x : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hβ : 0 ≤ β)
    (hCS : C ^ 2 ≤ A * B) :
    (C + β * x) ^ 2 ≤ (A + β * x ^ 2) * (B + β) := by
  have hmid : 0 ≤ A + x ^ 2 * B - 2 * x * C := by
    rcases hA.eq_or_lt with rfl | hA_pos
    · have hC0 : C = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg C))
      rw [hC0]; nlinarith
    · exact nonneg_of_mul_nonneg_right (by
        have : A * (A + x ^ 2 * B - 2 * x * C) = (A - x * C) ^ 2 + x ^ 2 * (A * B - C ^ 2) := by
          ring
        rw [this]; nlinarith [sq_nonneg (A - x * C), sq_nonneg x]) hA_pos
  have : (A + β * x ^ 2) * (B + β) - (C + β * x) ^ 2 =
      (A * B - C ^ 2) + β * (A + x ^ 2 * B - 2 * x * C) := by ring
  nlinarith

/-- **Hilbert-space Levine virial blow-up theorem**: let `u, u' : ℝ → H` and `E : ℝ → ℝ` on a real
inner product space `H` satisfy on `[0, T]` (`0 < T`, `1 < p`): `u'` is continuous,
`HasDerivAt u (u' t) t`, `HasDerivAt E (-‖u' t‖ ^ 2) t`, `E 0 < 0`, and
`inner ℝ (u t) (u' t) ≥ -(p + 1) * E t`. Then
`T < 4 * p * ‖u 0‖ ^ 2 / ((p - 1) ^ 2 * (p + 1) * (-E 0))`. -/
theorem levine_hilbert_blowup {p T : ℝ} (hp : 1 < p) (hT : 0 < T)
    {u u' : ℝ → H} {E : ℝ → ℝ}
    (hu'_cont : ContinuousOn u' (Icc 0 T))
    (hu_deriv : ∀ t ∈ Icc 0 T, HasDerivAt u (u' t) t)
    (hE_deriv : ∀ t ∈ Icc 0 T, HasDerivAt E (-‖u' t‖ ^ 2) t)
    (hE0 : E 0 < 0)
    (hvirial : ∀ t ∈ Icc 0 T, -(p + 1) * E t ≤ inner ℝ (u t) (u' t)) :
    T < 4 * p * ‖u 0‖ ^ 2 / ((p - 1) ^ 2 * (p + 1) * (-E 0)) := by
  have hu_cont : ContinuousOn u (Icc 0 T) := fun t ht ↦
    (hu_deriv t ht).continuousAt.continuousWithinAt
  have hu0_sq_pos : 0 < ‖u 0‖ ^ 2 := sq_pos_of_pos <| norm_pos_iff.mpr fun h0 ↦ by
    have hv0 := hvirial 0 (left_mem_Icc.mpr hT.le); rw [h0, inner_zero_left] at hv0; nlinarith
  let β : ℝ := -(p + 1) * E 0 / p
  have hβ_pos : 0 < β := div_pos (by nlinarith) (by linarith)
  let τ : ℝ := 2 * ‖u 0‖ ^ 2 / ((p - 1) * β)
  have hτ_pos : 0 < τ := div_pos (by positivity) (mul_pos (by linarith) hβ_pos)
  let F : ℝ → ℝ := fun t ↦
    (∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2) + (T - t) * ‖u 0‖ ^ 2 + β * (t + τ) ^ 2
  let F' : ℝ → ℝ := fun t ↦ ‖u t‖ ^ 2 - ‖u 0‖ ^ 2 + 2 * β * (t + τ)
  let F'' : ℝ → ℝ := fun t ↦ 2 * inner ℝ (u t) (u' t) + 2 * β
  have hnorm_sq_deriv : ∀ t ∈ Icc 0 T,
      HasDerivAt (fun s ↦ ‖u s‖ ^ 2) (2 * inner ℝ (u t) (u' t)) t := fun t ht ↦ by
    have hd := (hu_deriv t ht).inner ℝ (hu_deriv t ht)
    rw [show (fun s ↦ inner ℝ (u s) (u s)) = fun s ↦ ‖u s‖ ^ 2 from
      funext fun s ↦ real_inner_self_eq_norm_sq (u s)] at hd
    refine hd.congr_deriv ?_; rw [real_inner_comm (u' t) (u t)]; ring
  have hF_cont : ContinuousOn F (Icc 0 T) := by
    have hi : IntegrableOn (fun s ↦ ‖u s‖ ^ 2) (uIcc 0 T) volume :=
      (uIcc_of_le hT.le ▸ hu_cont.norm.pow 2).integrableOn_compact isCompact_uIcc
    exact ((uIcc_of_le hT.le ▸ intervalIntegral.continuousOn_primitive_interval hi).add
      ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)).add
        (continuousOn_const.mul ((continuousOn_id.add continuousOn_const).pow 2))
  have hF'_cont : ContinuousOn F' (Icc 0 T) :=
    ((hu_cont.norm.pow 2).sub continuousOn_const).add
      (continuousOn_const.mul (continuousOn_id.add continuousOn_const))
  have hF_pos : ∀ t ∈ Icc 0 T, 0 < F t := fun t ht ↦ by
    have hA : 0 ≤ ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2 :=
      intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _
    have hTsub : 0 ≤ (T - t) * ‖u 0‖ ^ 2 := mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg _)
    have hβt : 0 < β * (t + τ) ^ 2 := mul_pos hβ_pos (sq_pos_of_pos (by linarith [ht.1]))
    dsimp only [F]; linarith
  have hF_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt F (F' t) t := fun t ht ↦ by
    have hint_d : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, ‖u s‖ ^ 2) (‖u t‖ ^ 2) t :=
      intervalIntegral.integral_hasDerivAt_right
        ((uIcc_of_le ht.1.le ▸
          (hu_cont.mono (Icc_subset_Icc_right ht.2.le)).norm.pow 2).intervalIntegrable)
        (((hu_cont.norm.pow 2).mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter
          isOpen_Ioo t ht)
        ((hu_cont.norm.pow 2 t (Ioo_subset_Icc_self ht)).continuousAt (Icc_mem_nhds ht.1 ht.2))
    have hlin : HasDerivAt (fun r ↦ (T - r) * ‖u 0‖ ^ 2) (-‖u 0‖ ^ 2) t :=
      (((hasDerivAt_id t).const_sub T).mul_const (‖u 0‖ ^ 2)).congr_deriv (by ring)
    have hquad : HasDerivAt (fun r ↦ β * (r + τ) ^ 2) (2 * β * (t + τ)) t :=
      ((((hasDerivAt_id t).add_const τ).pow 2).const_mul β).congr_deriv
        (by simp only [id_eq]; ring)
    exact ((hint_d.add hlin).add hquad).congr_deriv (by dsimp only [F']; ring)
  have hF'_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt F' (F'' t) t := fun t ht ↦
    (((hnorm_sq_deriv t (Ioo_subset_Icc_self ht)).sub_const (‖u 0‖ ^ 2)).add
      (((hasDerivAt_id t).add_const τ).const_mul (2 * β))).congr_deriv (by dsimp only [F'']; ring)
  have hconc : ∀ t ∈ Ioo 0 T, 0 ≤ F t * F'' t - (1 + (p - 1) / 2) * (F' t) ^ 2 := fun t ht ↦ by
    have ht_cc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2.le
    set A : ℝ := ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2
    set B : ℝ := ∫ s in (0 : ℝ)..t, ‖u' s‖ ^ 2
    set C : ℝ := ∫ s in (0 : ℝ)..t, inner ℝ (u s) (u' s)
    have hF'_eq : F' t = 2 * (C + β * (t + τ)) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hnorm_sq_deriv s (hsub (uIcc_of_le ht.1.le ▸ hs)))
        ((uIcc_of_le ht.1.le ▸ continuousOn_const.mul ((hu_cont.mono hsub).inner
          (hu'_cont.mono hsub))).intervalIntegrable)
      rw [intervalIntegral.integral_const_mul] at hftc; dsimp only [F', C]; linarith
    have hE_eq : -E t = -E 0 + B := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hE_deriv s (hsub (uIcc_of_le ht.1.le ▸ hs)))
        ((uIcc_of_le ht.1.le ▸ ((hu'_cont.mono hsub).norm.pow 2).neg).intervalIntegrable)
      rw [intervalIntegral.integral_neg] at hftc; dsimp only [B]; linarith
    have hF''_ge : 2 * (p + 1) * (B + β) ≤ F'' t := by
      have hv := hvirial t ht_cc
      have hβ_eq : (p + 1) * (-E 0) = p * β := by
        dsimp only [β]; field_simp [show p ≠ 0 by linarith]
      dsimp only [F'']; nlinarith
    have hF_ge : A + β * (t + τ) ^ 2 ≤ F t := by
      have : 0 ≤ (T - t) * ‖u 0‖ ^ 2 := mul_nonneg (sub_nonneg.mpr ht.2.le) (sq_nonneg _)
      dsimp only [F, A]; linarith
    have hB_nn : 0 ≤ B := intervalIntegral.integral_nonneg ht.1.le fun _ _ ↦ sq_nonneg _
    have hshift := cauchy_schwarz_shift (x := t + τ)
      (intervalIntegral.integral_nonneg ht.1.le fun _ _ ↦ sq_nonneg _) hB_nn hβ_pos.le
      (integral_inner_sq_le_mul ht.1.le (hu_cont.mono hsub) (hu'_cont.mono hsub))
    have hmul : (A + β * (t + τ) ^ 2) * (2 * (p + 1) * (B + β)) ≤ F t * F'' t :=
      mul_le_mul hF_ge hF''_ge (mul_nonneg (by linarith) (add_nonneg hB_nn hβ_pos.le))
        (hF_pos t ht_cc).le
    rw [show 1 + (p - 1) / 2 = (p + 1) / 2 by ring, hF'_eq]; nlinarith
  have hF'0_pos : 0 < F' 0 := by
    rw [show F' 0 = 2 * β * τ by simp [F']]; positivity
  have hT_lt := levine_concavity_blowup_Icc hT.le (show 0 < (p - 1) / 2 by linarith)
    hF_cont hF'_cont hF_pos hF_deriv hF'_deriv hF'0_pos hconc
  rw [show F 0 = T * ‖u 0‖ ^ 2 + β * τ ^ 2 by simp [F],
    show F' 0 = 2 * β * τ by simp [F'], lt_div_iff₀ (by positivity)] at hT_lt
  have hτ_cancel : (p - 1) * β * τ = 2 * ‖u 0‖ ^ 2 := by
    dsimp only [τ]; field_simp [show p - 1 ≠ 0 by linarith, hβ_pos.ne']
  have hT_half : T * ‖u 0‖ ^ 2 < β * τ ^ 2 := by nlinarith
  have hfinal_den : 0 < (p - 1) ^ 2 * (p + 1) * (-E 0) :=
    mul_pos (mul_pos (sq_pos_of_pos (by linarith)) (by linarith)) (by linarith)
  have hβ_τ_sq : β * τ ^ 2 = 4 * p * (‖u 0‖ ^ 2) ^ 2 / ((p - 1) ^ 2 * (p + 1) * (-E 0)) := by
    dsimp only [τ, β]
    field_simp [show p ≠ 0 by linarith, show p - 1 ≠ 0 by linarith,
      show p + 1 ≠ 0 by linarith, show -E 0 ≠ 0 by linarith]; ring
  rw [hβ_τ_sq, lt_div_iff₀ hfinal_den] at hT_half
  rw [lt_div_iff₀ hfinal_den]
  exact lt_of_mul_lt_mul_right (by nlinarith :
    (T * ((p - 1) ^ 2 * (p + 1) * (-E 0))) * ‖u 0‖ ^ 2 < (4 * p * ‖u 0‖ ^ 2) * ‖u 0‖ ^ 2)
      hu0_sq_pos.le

/-- **Non-existence of global solutions under Levine's negative-energy virial condition**:
no differentiable trajectory `u : ℝ → H` with continuous derivative `u'` and energy `E` on
`[0, ∞)` satisfies `E' = -‖u'‖²`, `E 0 < 0`, and `⟨u, u'⟩ ≥ -(p + 1) E` for `p > 1`. -/
theorem levine_hilbert_no_global {p : ℝ} (hp : 1 < p)
    {u u' : ℝ → H} {E : ℝ → ℝ}
    (hu'_cont : ContinuousOn u' (Ici 0))
    (hu_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt u (u' t) t)
    (hE_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt E (-‖u' t‖ ^ 2) t)
    (hE0 : E 0 < 0)
    (hvirial : ∀ t : ℝ, 0 ≤ t → -(p + 1) * E t ≤ inner ℝ (u t) (u' t)) :
    False := by
  let T : ℝ := 4 * p * ‖u 0‖ ^ 2 / ((p - 1) ^ 2 * (p + 1) * (-E 0)) + 1
  have hT_pos : 0 < T := by
    have hden : 0 < (p - 1) ^ 2 * (p + 1) * (-E 0) :=
      mul_pos (mul_pos (sq_pos_of_pos (by linarith)) (by linarith)) (by linarith)
    have hnn : 0 ≤ 4 * p * ‖u 0‖ ^ 2 / ((p - 1) ^ 2 * (p + 1) * (-E 0)) :=
      div_nonneg (by positivity) hden.le
    dsimp only [T]; linarith
  have hlt := levine_hilbert_blowup hp hT_pos (hu'_cont.mono Icc_subset_Ici_self)
    (fun t ht ↦ hu_deriv t ht.1) (fun t ht ↦ hE_deriv t ht.1) hE0 (fun t ht ↦ hvirial t ht.1)
  dsimp only [T] at hlt; linarith

end LevineHilbert

/-! ### Kaplan's eigenfunction blow-up method -/

section KaplanBlowUp

private lemma exists_lt_gt_of_hasDerivAt_pos {y : ℝ → ℝ} {a d : ℝ}
    (hd : HasDerivAt y d a) (hd_pos : 0 < d) :
    (∀ b : ℝ, a < b → ∃ s ∈ Ioo a b, y a < y s) ∧
      (∀ b : ℝ, b < a → ∃ s ∈ Ioo b a, y s < y a) := by
  have hslope : Tendsto (fun s ↦ (y s - y a) / (s - a)) (𝓝[≠] a) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).congr fun _ ↦ slope_def_field _ _ _
  have hev : ∀ᶠ s in 𝓝[≠] a, 0 < (y s - y a) / (s - a) := hslope.eventually (Ioi_mem_nhds hd_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  refine ⟨fun b hab ↦ ?_, fun b hba ↦ ?_⟩
  · let s : ℝ := a + min (δ / 2) ((b - a) / 2)
    have hmin_pos : 0 < min (δ / 2) ((b - a) / 2) :=
      lt_min (half_pos hδ_pos) (half_pos (by linarith))
    have hsa : a < s := by dsimp only [s]; linarith
    have hsb : s < b := by dsimp only [s]; linarith [min_le_right (δ / 2) ((b - a) / 2)]
    have hdist : dist s a < δ := by
      rw [Real.dist_eq, show s - a = min (δ / 2) ((b - a) / 2) by dsimp only [s]; ring,
        abs_of_pos hmin_pos]
      linarith [min_le_left (δ / 2) ((b - a) / 2)]
    have hq := hδ hdist hsa.ne'
    exact ⟨s, ⟨hsa, hsb⟩, by linarith [(div_pos_iff_of_pos_right (sub_pos.mpr hsa)).mp hq]⟩
  · let s : ℝ := a - min (δ / 2) ((a - b) / 2)
    have hmin_pos : 0 < min (δ / 2) ((a - b) / 2) :=
      lt_min (half_pos hδ_pos) (half_pos (by linarith))
    have hsa : s < a := by dsimp only [s]; linarith
    have hsb : b < s := by dsimp only [s]; linarith [min_le_right (δ / 2) ((a - b) / 2)]
    have hdist : dist s a < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hsa),
        show -(s - a) = min (δ / 2) ((a - b) / 2) by dsimp only [s]; ring]
      linarith [min_le_left (δ / 2) ((a - b) / 2)]
    have hq := hδ hdist hsa.ne
    have hneg : y s - y a < 0 := by
      by_contra hnot; push Not at hnot
      linarith [div_nonpos_of_nonneg_of_nonpos hnot (sub_neg.mpr hsa).le]
    exact ⟨s, ⟨hsb, hsa⟩, by linarith⟩

private lemma exists_lt_of_hasDerivWithinAt_Ico_pos {y : ℝ → ℝ} {a b T d : ℝ}
    (hab : a < b) (hbT : b ≤ T) (hd : HasDerivWithinAt y d (Ico a T) a) (hd_pos : 0 < d) :
    ∃ s ∈ Ioo a b, y a < y s := by
  have hslope : Tendsto (fun s ↦ (y s - y a) / (s - a)) (𝓝[Ico a T \ {a}] a) (𝓝 d) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd).congr fun _ ↦ slope_def_field _ _ _
  have hev : ∀ᶠ s in 𝓝[Ico a T \ {a}] a, 0 < (y s - y a) / (s - a) :=
    hslope.eventually (Ioi_mem_nhds hd_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  let s : ℝ := a + min (δ / 2) ((b - a) / 2)
  have hmin_pos : 0 < min (δ / 2) ((b - a) / 2) :=
    lt_min (half_pos hδ_pos) (half_pos (by linarith))
  have hsa : a < s := by dsimp only [s]; linarith
  have hsb : s < b := by dsimp only [s]; linarith [min_le_right (δ / 2) ((b - a) / 2)]
  have hdist : dist s a < δ := by
    rw [Real.dist_eq, show s - a = min (δ / 2) ((b - a) / 2) by dsimp only [s]; ring,
      abs_of_pos hmin_pos]
    linarith [min_le_left (δ / 2) ((b - a) / 2)]
  have hq := hδ hdist ⟨⟨hsa.le, hsb.trans_le hbT⟩, hsa.ne'⟩
  exact ⟨s, ⟨hsa, hsb⟩, by linarith [(div_pos_iff_of_pos_right (sub_pos.mpr hsa)).mp hq]⟩

/-- **Kaplan scalar superlinear ODI lower bound**: if `T > 0`, `y 0 > 0`,
`c * (y 0) ^ (p - 1) > lam`, and for all `t ∈ [0, T)`, `HasDerivWithinAt y (y' t) (Ico 0 T) t`
and `y' t ≥ c * (y t) ^ p - lam * y t`, then `y 0 ≤ y t` for all `t ∈ [0, T)`. -/
theorem kaplan_ode_ge_initial {p c lam T : ℝ} (hT : 0 < T)
    {y y' : ℝ → ℝ} (hy0 : 0 < y 0) (hcrit : lam < c * (y 0) ^ (p - 1))
    (hy_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (y' t) (Ico 0 T) t)
    (hodi : ∀ t ∈ Ico 0 T, c * (y t) ^ p - lam * y t ≤ y' t) :
    ∀ t ∈ Ico 0 T, y 0 ≤ y t := by
  have hd_pos_at_y0 : ∀ s ∈ Ico 0 T, y s = y 0 → 0 < y' s := fun s hs hys ↦ by
    have hpow : (y 0) ^ p = (y 0) ^ (p - 1) * y 0 := by
      have h1 := (Real.rpow_add hy0 (p - 1) 1).symm
      rw [Real.rpow_one, sub_add_cancel] at h1; exact h1.symm
    have hle := hodi s hs; rw [hys, hpow] at hle
    linarith [mul_pos (sub_pos.mpr hcrit) hy0]
  intro t₁ ht₁
  by_contra hlt; push Not at hlt
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁.1 fun h ↦ by rw [← h] at hlt; exact lt_irrefl _ hlt
  obtain ⟨ε, ⟨hε_pos, hε_lt_t₁⟩, hε_gt⟩ :=
    exists_lt_of_hasDerivWithinAt_Ico_pos ht₁_pos ht₁.2.le
      (hy_deriv 0 (left_mem_Ico.mpr hT)) (hd_pos_at_y0 0 (left_mem_Ico.mpr hT) rfl)
  let A : Set ℝ := Icc ε t₁ ∩ y ⁻¹' Iic (y 0)
  have hsub : Icc ε t₁ ⊆ Ico 0 T := fun _ hs ↦ ⟨hε_pos.le.trans hs.1, hs.2.trans_lt ht₁.2⟩
  have hy_cont : ContinuousOn y (Icc ε t₁) := fun s hs ↦
    (hy_deriv s (hsub hs)).continuousWithinAt.mono hsub
  have hA_closed : IsClosed A := hy_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hA_bdd : BddBelow A := ⟨ε, fun _ hs ↦ hs.1.1⟩
  let s₀ : ℝ := sInf A
  have hs₀_mem : s₀ ∈ A := hA_closed.csInf_mem ⟨t₁, ⟨hε_lt_t₁.le, le_rfl⟩, hlt.le⟩ hA_bdd
  have hε_lt_s₀ : ε < s₀ := lt_of_le_of_ne hs₀_mem.1.1 fun h ↦ by
    have : y ε ≤ y 0 := h ▸ hs₀_mem.2; linarith
  have hgt_left : ∀ s ∈ Ico ε s₀, y 0 < y s := fun s hs ↦ by
    by_contra hnot
    exact hs.2.not_ge (csInf_le hA_bdd ⟨⟨hs.1, hs.2.le.trans hs₀_mem.1.2⟩, not_lt.mp hnot⟩)
  have hs₀_ge : y 0 ≤ y s₀ := by
    have hne : (𝓝[Ico ε s₀] s₀).NeBot := right_nhdsWithin_Ico_neBot hε_lt_s₀
    have htend : Tendsto y (𝓝[Ico ε s₀] s₀) (𝓝 (y s₀)) :=
      (hy_cont s₀ hs₀_mem.1).mono_left (nhdsWithin_mono s₀ fun s hs ↦
        ⟨hs.1, hs.2.le.trans hs₀_mem.1.2⟩)
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun s hs ↦ (hgt_left s hs).le)
  have hs₀_Ico : s₀ ∈ Ico 0 T := hsub hs₀_mem.1
  have hs₀_hasDerivAt : HasDerivAt y (y' s₀) s₀ :=
    (hy_deriv s₀ hs₀_Ico).hasDerivAt
      (Ico_mem_nhds (hε_pos.trans hε_lt_s₀) (hs₀_mem.1.2.trans_lt ht₁.2))
  obtain ⟨s₁, ⟨hs₁_gt, hs₁_lt⟩, hys₁_lt⟩ :=
    (exists_lt_gt_of_hasDerivAt_pos hs₀_hasDerivAt
      (hd_pos_at_y0 s₀ hs₀_Ico (le_antisymm hs₀_mem.2 hs₀_ge))).2 ε hε_lt_s₀
  linarith [hgt_left s₁ ⟨hs₁_gt.le, hs₁_lt⟩, le_antisymm hs₀_mem.2 hs₀_ge]

/-- **Kaplan scalar superlinear ODE blow-up bound**: if `p > 1`, `lam ≥ 0`, `T > 0`, `y 0 > 0`,
`c * (y 0) ^ (p - 1) > lam`, and for all `t ∈ [0, T)`, `HasDerivWithinAt y (y' t) (Ico 0 T) t`
and `y' t ≥ c * (y t) ^ p - lam * y t`, then
`T ≤ (y 0) ^ (1 - p) / ((p - 1) * (c - lam * (y 0) ^ (1 - p)))`.
See `kaplan_ode_ge_initial` for the companion lower bound `∀ t ∈ Ico 0 T, y 0 ≤ y t`. -/
theorem kaplan_ode_blowup {p c lam T : ℝ} (hp : 1 < p) (hlam : 0 ≤ lam) (hT : 0 < T)
    {y y' : ℝ → ℝ} (hy0 : 0 < y 0) (hcrit : lam < c * (y 0) ^ (p - 1))
    (hy_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (y' t) (Ico 0 T) t)
    (hodi : ∀ t ∈ Ico 0 T, c * (y t) ^ p - lam * y t ≤ y' t) :
    T ≤ (y 0) ^ (1 - p) / ((p - 1) * (c - lam * (y 0) ^ (1 - p))) := by
  have hy_ge : ∀ t ∈ Ico 0 T, y 0 ≤ y t := kaplan_ode_ge_initial hT hy0 hcrit hy_deriv hodi
  set γ : ℝ := c - lam * (y 0) ^ (1 - p)
  have hγ_pos : 0 < γ := by
    have hmul : γ * (y 0) ^ (p - 1) = c * (y 0) ^ (p - 1) - lam := by
      dsimp only [γ]; rw [sub_mul, mul_assoc, ← Real.rpow_add hy0,
        show 1 - p + (p - 1) = 0 by ring, Real.rpow_zero, mul_one]
    exact pos_of_mul_pos_left (by linarith) (Real.rpow_pos_of_pos hy0 (p - 1)).le
  have hode_γ : ∀ t ∈ Ico 0 T, γ * (y t) ^ p ≤ y' t := fun t ht ↦ by
    have hyt_pos : 0 < y t := hy0.trans_le (hy_ge t ht)
    have hinv_le : (y t) ^ (1 - p) ≤ (y 0) ^ (1 - p) := by
      rw [show (y t) ^ (1 - p) = ((y t) ^ (p - 1))⁻¹ by
            rw [← Real.rpow_neg hyt_pos.le]; congr 1; ring,
        show (y 0) ^ (1 - p) = ((y 0) ^ (p - 1))⁻¹ by
            rw [← Real.rpow_neg hy0.le]; congr 1; ring]
      exact (inv_le_inv₀ (Real.rpow_pos_of_pos hyt_pos _) (Real.rpow_pos_of_pos hy0 _)).mpr
        (Real.rpow_le_rpow hy0.le (hy_ge t ht) (by linarith))
    have hfac : c * (y t) ^ p - lam * y t = (c - lam * (y t) ^ (1 - p)) * (y t) ^ p := by
      rw [sub_mul, mul_assoc, ← Real.rpow_add hyt_pos, show 1 - p + p = 1 by ring, Real.rpow_one]
    have hγ_le : γ ≤ c - lam * (y t) ^ (1 - p) := by
      dsimp only [γ]; linarith [mul_le_mul_of_nonneg_left hinv_le hlam]
    linarith [hodi t ht, hfac, mul_le_mul_of_nonneg_right hγ_le (Real.rpow_pos_of_pos hyt_pos p).le]
  let h : ℝ → ℝ := fun t ↦ (y t) ^ (1 - p) + (p - 1) * γ * t
  have ht_lt : ∀ t ∈ Ico 0 T, t < (y 0) ^ (1 - p) / ((p - 1) * γ) := fun t ht ↦ by
    have hsub : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right ht.2
    have hy_cont_t : ContinuousOn y (Icc 0 t) := fun s hs ↦
      (hy_deriv s (hsub hs)).continuousWithinAt.mono hsub
    have hh_anti : AntitoneOn h (Icc 0 t) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
        ((hy_cont_t.rpow_const fun s hs ↦ Or.inl (hy0.trans_le (hy_ge s (hsub hs))).ne').add
          (continuousOn_const.mul continuousOn_id))
        (f' := fun s ↦ (1 - p) * (y s) ^ (-p) * y' s + (p - 1) * γ)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          have hsIco : s ∈ Ico 0 T := hsub (Ioo_subset_Icc_self hs)
          have hys : 0 < y s := hy0.trans_le (hy_ge s hsIco)
          have hy_s : HasDerivAt y (y' s) s :=
            (hy_deriv s hsIco).hasDerivAt (Ico_mem_nhds hs.1 (lt_trans hs.2 ht.2))
          refine ((((Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl hys.ne')).comp s
            hy_s).add ((hasDerivAt_id s).const_mul ((p - 1) * γ))).congr_deriv ?_).hasDerivWithinAt
          rw [show 1 - p - 1 = -p by ring]; ring)
        fun s hs ↦ by
          rw [interior_Icc] at hs
          have hsIco : s ∈ Ico 0 T := hsub (Ioo_subset_Icc_self hs)
          have hys : 0 < y s := hy0.trans_le (hy_ge s hsIco)
          have hprod := mul_le_mul_of_nonneg_left (hode_γ s hsIco)
            (mul_nonneg (show 0 ≤ p - 1 by linarith) (Real.rpow_pos_of_pos hys (-p)).le)
          have hcancel : (p - 1) * (y s) ^ (-p) * (γ * (y s) ^ p) = (p - 1) * γ := by
            calc (p - 1) * (y s) ^ (-p) * (γ * (y s) ^ p)
                = (p - 1) * γ * ((y s) ^ (-p) * (y s) ^ p) := by ring
              _ = (p - 1) * γ := by
                  rw [← Real.rpow_add hys, neg_add_cancel, Real.rpow_zero, mul_one]
          linarith
    have hle := hh_anti (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
    have hyt_pow_pos : 0 < (y t) ^ (1 - p) := Real.rpow_pos_of_pos (hy0.trans_le (hy_ge t ht)) _
    dsimp only [h] at hle; rw [mul_zero, add_zero] at hle
    rw [lt_div_iff₀ (mul_pos (by linarith) hγ_pos)]; linarith
  by_contra hnot; push Not at hnot
  set t₀ : ℝ := (y 0) ^ (1 - p) / ((p - 1) * γ)
  exact lt_irrefl t₀ (ht_lt t₀ ⟨div_nonneg (Real.rpow_pos_of_pos hy0 _).le
    (mul_pos (by linarith) hγ_pos).le, hnot⟩)

/-- **Probability-space `L^p` Jensen inequality**: for a probability measure `μ`, `1 ≤ p`, and an
a.e. nonnegative integrable `u : Ω → ℝ` with integrable `p`-th power,
`(∫ x, u x ∂μ) ^ p ≤ ∫ x, (u x) ^ p ∂μ`. -/
theorem kaplan_jensen_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℝ} (hp : 1 ≤ p) {u : Ω → ℝ}
    (hu_nn : 0 ≤ᵐ[μ] u) (hu_int : Integrable u μ)
    (hup_int : Integrable (fun x ↦ (u x) ^ p) μ) :
    (∫ x, u x ∂μ) ^ p ≤ ∫ x, (u x) ^ p ∂μ :=
  (convexOn_rpow hp).map_integral_le (Real.continuous_rpow_const (by linarith)).continuousOn
    isClosed_Ici hu_nn hu_int hup_int

/-- **Kaplan weighted eigenfunction blow-up theorem**: let `(Ω, μ)` be a probability space,
`p > 1`, `c ≥ 0`, `lam ≥ 0`, `T > 0`, and let `u : ℝ → Ω → ℝ` satisfy on `[0, T)`:
`0 ≤ᵐ[μ] u t`, `u t` and `(u t) ^ p` are `μ`-integrable, `y t = ∫ x, u t x ∂μ` has within-`[0, T)`
derivative `y' t ≥ c * ∫ x, (u t x) ^ p ∂μ - lam * y t`, `y 0 > 0`, and
`c * (y 0) ^ (p - 1) > lam`. Then
`T ≤ (y 0) ^ (1 - p) / ((p - 1) * (c - lam * (y 0) ^ (1 - p)))`. -/
theorem kaplan_eigenfunction_blowup {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p c lam T : ℝ} (hp : 1 < p) (hc : 0 ≤ c) (hlam : 0 ≤ lam)
    (hT : 0 < T) {u : ℝ → Ω → ℝ} {y' : ℝ → ℝ}
    (hu_nn : ∀ t ∈ Ico 0 T, 0 ≤ᵐ[μ] u t)
    (hu_int : ∀ t ∈ Ico 0 T, Integrable (u t) μ)
    (hup_int : ∀ t ∈ Ico 0 T, Integrable (fun x ↦ (u t x) ^ p) μ)
    (hy0 : 0 < ∫ x, u 0 x ∂μ)
    (hcrit : lam < c * (∫ x, u 0 x ∂μ) ^ (p - 1))
    (hy_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun s ↦ ∫ x, u s x ∂μ) (y' t) (Ico 0 T) t)
    (hodi : ∀ t ∈ Ico 0 T, c * (∫ x, (u t x) ^ p ∂μ) - lam * (∫ x, u t x ∂μ) ≤ y' t) :
    T ≤ (∫ x, u 0 x ∂μ) ^ (1 - p) / ((p - 1) * (c - lam * (∫ x, u 0 x ∂μ) ^ (1 - p))) :=
  kaplan_ode_blowup hp hlam hT hy0 hcrit hy_deriv fun t ht ↦ by
    linarith [mul_le_mul_of_nonneg_left
      (kaplan_jensen_rpow hp.le (hu_nn t ht) (hu_int t ht) (hup_int t ht)) hc, hodi t ht]

end KaplanBlowUp

/-! ### Ferreira–de Pablo time-monotonicity propagation -/

section TimeMonotonicity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma setIntegral_Ioc_mem_closed_convexCone {K : ConvexCone ℝ X}
    (hKc : IsClosed (K : Set X)) (hKne : (K : Set X).Nonempty) {f : ℝ → X} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hfK : ∀ s ∈ Icc a b, f s ∈ K) :
    (∫ s in Ioc a b, f s) ∈ K := by
  by_contra hnot
  obtain ⟨φ, u, hφK, hu_lt⟩ := geometric_hahn_banach_closed_point K.convex hKc hnot
  have hu_pos : 0 < u := by
    simpa only [map_zero] using hφK 0 (ConvexCone.Pointed.of_nonempty_of_isClosed hKne hKc)
  have hφ_nonpos : ∀ z ∈ K, φ z ≤ 0 := fun z hz ↦ by
    by_contra hpos; push Not at hpos
    have hcz := hφK (((|u| + 1) / φ z) • z) (K.smul_mem (div_pos (by positivity) hpos) hz)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hcz; linarith [le_abs_self u]
  have hf_int : IntegrableOn f (Ioc a b) volume :=
    (hf.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hae : ∀ᵐ s ∂volume.restrict (Ioc a b), φ (f s) ≤ (0 : ℝ → ℝ) s :=
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
      hφ_nonpos (f s) (hfK s (Ioc_subset_Icc_self hs))
  have hint_le : (∫ s in Ioc a b, φ (f s)) ≤ 0 :=
    (integral_mono_ae (φ.integrable_comp hf_int.integrable) (integrable_zero ℝ ℝ _) hae).trans_eq
      (by simp only [Pi.zero_apply, integral_zero])
  have hcomm : φ (∫ s in Ioc a b, f s) = ∫ s in Ioc a b, φ (f s) :=
    (φ.integral_comp_comm hf_int.integrable).symm
  linarith

omit [CompleteSpace X] in
private lemma continuousOn_strong_apply {T C : ℝ} {M : ℝ → X →L[ℝ] X}
    (hM_cont : ∀ x : X, ContinuousOn (fun s ↦ M s x) (Icc 0 T))
    (hM_bdd : ∀ s ∈ Icc 0 T, ‖M s‖ ≤ C)
    {w : ℝ → X} (hw : ContinuousOn w (Icc 0 T)) :
    ContinuousOn (fun s ↦ M s (w s)) (Icc 0 T) := by
  rw [Metric.continuousOn_iff]
  intro s₀ hs₀ ε hε
  let B : ℝ := max C 0 + 1
  have hB : 0 < B := by dsimp only [B]; linarith [le_max_right C 0]
  obtain ⟨δ₁, hδ₁, hw_ball⟩ := Metric.continuousOn_iff.mp hw s₀ hs₀ (ε / (2 * B))
    (div_pos hε (by positivity))
  obtain ⟨δ₂, hδ₂, hM_ball⟩ := Metric.continuousOn_iff.mp (hM_cont (w s₀)) s₀ hs₀ (ε / 2)
    (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hds ↦ ?_⟩
  rw [dist_eq_norm, show M s (w s) - M s₀ (w s₀) =
    M s (w s - w s₀) + (M s (w s₀) - M s₀ (w s₀)) by rw [map_sub]; abel]
  have h1 : ‖M s (w s - w s₀)‖ < ε / 2 := by
    have hw_lt : ‖w s - w s₀‖ < ε / (2 * B) := by
      simpa only [dist_eq_norm] using hw_ball s hs (hds.trans_le (min_le_left _ _))
    have hC_le : ‖M s‖ ≤ B :=
      (hM_bdd s hs).trans ((le_max_left C 0).trans (by dsimp only [B]; linarith))
    calc ‖M s (w s - w s₀)‖
        ≤ ‖M s‖ * ‖w s - w s₀‖ := (M s).le_opNorm _
      _ ≤ B * ‖w s - w s₀‖ := mul_le_mul_of_nonneg_right hC_le (norm_nonneg _)
      _ < B * (ε / (2 * B)) := mul_lt_mul_of_pos_left hw_lt hB
      _ = ε / 2 := by field_simp [hB.ne']
  have h2 : ‖M s (w s₀) - M s₀ (w s₀)‖ < ε / 2 := by
    simpa only [dist_eq_norm] using hM_ball s hs (hds.trans_le (min_le_right _ _))
  linarith [norm_add_le (M s (w s - w s₀)) (M s (w s₀) - M s₀ (w s₀))]

/-- **Ferreira–de Pablo closed convex cone propagation for linear Duhamel equations**:
if `v : ℝ → X` is continuous on `[0, T]` and solves
`v t = S.realOperator t v₀ + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (M s (v s))`, where `K`
is a closed convex cone preserved by `S.realOperator τ` and `M s` on `[0, T]`, `M` is strongly
continuous and uniformly operator-norm bounded on `[0, T]`, and `v₀ ∈ K`, then `v t ∈ K` for all
`t ∈ [0, T]`. Proved via Picard iteration on `[0, T]`. -/
theorem cone_positivity_of_linear_duhamel {S : StronglyContinuousSemigroup X}
    {K : ConvexCone ℝ X} (hKc : IsClosed (K : Set X))
    {T C_M : ℝ} {M : ℝ → X →L[ℝ] X}
    (hM_cont : ∀ x : X, ContinuousOn (fun s ↦ M s x) (Icc 0 T))
    (hM_bdd : ∀ s ∈ Icc 0 T, ‖M s‖ ≤ C_M)
    (hM_cone : ∀ s ∈ Icc 0 T, MapsTo (M s) K K)
    (hS_cone : ∀ τ ∈ Icc 0 T, MapsTo (S.realOperator τ) K K)
    {v₀ : X} (hv₀ : v₀ ∈ K)
    {v : ℝ → X} (hv_cont : ContinuousOn v (Icc 0 T))
    (hv_eq : ∀ t ∈ Icc 0 T,
      v t = S.realOperator t v₀ + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (M s (v s))) :
    ∀ t ∈ Icc 0 T, v t ∈ K := by
  intro t_target ht_target
  have hT : 0 ≤ T := ht_target.1.trans ht_target.2
  obtain ⟨ω, M_S, hb⟩ := S.existsGrowthBound
  let C_S : ℝ := M_S * Real.exp (max ω 0 * T)
  have hC_S : 0 ≤ C_S := mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _)
  let C_M' : ℝ := max C_M 0
  have hC_M' : 0 ≤ C_M' := le_max_right _ _
  let B : ℝ := C_S * C_M'
  let clamp : ℝ → ℝ := fun s ↦ min (max s 0) T
  have hclamp_cont : Continuous clamp := (continuous_id.max continuous_const).min continuous_const
  have hclamp_mem : ∀ s : ℝ, clamp s ∈ Icc 0 T := fun s ↦
    ⟨le_min (le_max_right s 0) hT, min_le_right _ _⟩
  have hclamp_eq : ∀ s ∈ Icc 0 T, clamp s = s := fun s hs ↦ by
    simp only [clamp, max_eq_left hs.1, min_eq_left hs.2]
  let step : (ℝ → X) → (ℝ → X) := fun w ↦
    S.duhamelFlow (fun s ↦ M (clamp s) (w (clamp s))) v₀
  let w : ℕ → ℝ → X := fun n ↦ step^[n] (fun t ↦ S.realOperator t v₀)
  have hw_cont_mem : ∀ n : ℕ, ContinuousOn (w n) (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, w n t ∈ K := by
    intro n
    induction n with
    | zero => exact ⟨(S.realOperator_continuousOn_Ici v₀).mono Icc_subset_Ici_self,
        fun t ht ↦ hS_cone t ht hv₀⟩
    | succ n ih =>
      have hMw_cont : ContinuousOn (fun s ↦ M (clamp s) (w n (clamp s))) (Ici 0) :=
        (continuousOn_strong_apply hM_cont hM_bdd ih.1).comp hclamp_cont.continuousOn
          fun s _ ↦ hclamp_mem s
      rw [show w (n + 1) = step (w n) from Function.iterate_succ_apply' step n _]
      refine ⟨(S.continuousOn_duhamel hMw_cont v₀).mono Icc_subset_Ici_self, fun t ht ↦ ?_⟩
      dsimp only [step]; rw [S.duhamel_apply]
      refine K.add_mem (hS_cone t ht hv₀) (setIntegral_Ioc_mem_closed_convexCone hKc ⟨v₀, hv₀⟩
        (S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
          (hMw_cont.mono Icc_subset_Ici_self)) fun s hs ↦ ?_)
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      rw [hclamp_eq s hsT]
      exact hS_cone (t - s) ⟨sub_nonneg.mpr hs.2, by linarith [hs.1, ht.2]⟩
        (hM_cone s hsT (ih.2 s hsT))
  obtain ⟨D₀, hD₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hv_cont.sub ((S.realOperator_continuousOn_Ici v₀).mono Icc_subset_Ici_self))
  let D : ℝ := max D₀ 0
  have hbound : ∀ n : ℕ, ∀ t ∈ Icc 0 T, ‖v t - w n t‖ ≤ D * (B * t) ^ n / (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero => intro t ht
              simp only [w, Function.iterate_zero, id_eq, pow_zero, mul_one, Nat.factorial_zero,
                Nat.cast_one, div_one]
              exact (hD₀ t ht).trans (le_max_left _ _)
    | succ n ih =>
      intro t ht
      have hwn1_eq : w (n + 1) t =
          S.realOperator t v₀ + ∫ s in Ioc 0 t, S.realOperator (t - s) (M s (w n s)) := by
        rw [show w (n + 1) = step (w n) from Function.iterate_succ_apply' step n _]
        dsimp only [step]; rw [S.duhamel_apply]; congr 1
        exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
          rw [hclamp_eq s ⟨hs.1.le, hs.2.trans ht.2⟩]
      have hdiff : v t - w (n + 1) t =
          ∫ s in Ioc 0 t, S.realOperator (t - s) (M s (v s - w n s)) := by
        rw [hv_eq t ht, hwn1_eq, intervalIntegral.integral_of_le ht.1, add_sub_add_left_eq_sub,
          ← integral_sub (integrableOn_Ioc_convolution (continuousOn_strong_apply hM_cont hM_bdd
            hv_cont) ht) (integrableOn_Ioc_convolution (continuousOn_strong_apply hM_cont hM_bdd
            (hw_cont_mem n).1) ht)]
        exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by rw [← map_sub, ← map_sub]
      rw [hdiff]
      have hint_l : IntegrableOn (fun s ↦ ‖S.realOperator (t - s) (M s (v s - w n s))‖)
          (Ioc 0 t) volume :=
        (integrableOn_Ioc_convolution (S := S) (continuousOn_strong_apply hM_cont hM_bdd
          (hv_cont.sub (hw_cont_mem n).1)) ht).norm
      have hint_r : IntegrableOn (fun s ↦ (B * D * B ^ n / (n.factorial : ℝ)) * s ^ n)
          (Ioc 0 t) volume :=
        ((continuousOn_const.mul (continuousOn_id.pow n)).integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hmono : ∫ s in Ioc 0 t, ‖S.realOperator (t - s) (M s (v s - w n s))‖ ≤
          ∫ s in Ioc 0 t, (B * D * B ^ n / (n.factorial : ℝ)) * s ^ n := by
        refine setIntegral_mono_on hint_l hint_r measurableSet_Ioc fun s hs ↦ ?_
        have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
        have hS_le : ‖S.realOperator (t - s)‖ ≤ C_S :=
          hb.norm_le_mul_exp_max_zero_mul_of_le (sub_nonneg.mpr hs.2) (by linarith [hs.1, ht.2])
        calc ‖S.realOperator (t - s) (M s (v s - w n s))‖
            ≤ ‖S.realOperator (t - s)‖ * (‖M s‖ * ‖v s - w n s‖) :=
              ((S.realOperator _).le_opNorm _).trans
                (mul_le_mul_of_nonneg_left ((M s).le_opNorm _) (norm_nonneg _))
          _ ≤ C_S * (C_M' * (D * (B * s) ^ n / (n.factorial : ℝ))) :=
              mul_le_mul hS_le (mul_le_mul ((hM_bdd s hsT).trans (le_max_left _ _)) (ih s hsT)
                (norm_nonneg _) hC_M') (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hC_S
          _ = (B * D * B ^ n / (n.factorial : ℝ)) * s ^ n := by dsimp only [B]; rw [mul_pow]; ring
      have hpow_int : ∫ s in Ioc 0 t, (B * D * B ^ n / (n.factorial : ℝ)) * s ^ n =
          D * (B * t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le ht.1, integral_pow,
          zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
          Nat.cast_one, mul_pow]
        have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hfac_ne, hn1_ne]
        dsimp only [B]; ring
      exact (norm_integral_le_integral_norm _).trans (hmono.trans_eq hpow_int)
  have htend : Tendsto (fun n : ℕ ↦ w n t_target) atTop (𝓝 (v t_target)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0_lim : Tendsto (fun n : ℕ ↦ D * (B * t_target) ^ n / (n.factorial : ℝ)) atTop (𝓝 0) := by
      simpa only [mul_div_assoc, mul_zero] using
        ((Real.summable_pow_div_factorial (B * t_target)).tendsto_atTop_zero).const_mul D
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by rw [norm_sub_rev]; exact hbound n t_target ht_target) h0_lim
  exact hKc.mem_of_tendsto htend (Eventually.of_forall fun n ↦ (hw_cont_mem n).2 t_target ht_target)

/-- **Scalar Grönwall nonnegativity**: if `v : ℝ → ℝ` is continuous on `[0, T]` with `0 ≤ v 0`
and satisfies `v' t ≥ -a * v t` on `(0, T)`, then `0 ≤ v t` for all `t ∈ [0, T]`. -/
theorem nonneg_of_hasDerivAt_ge_neg_mul {a T : ℝ} {v v' : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Icc 0 T)) (hv0 : 0 ≤ v 0)
    (hv_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt v (v' t) t)
    (hineq : ∀ t ∈ Ioo 0 T, -a * v t ≤ v' t) :
    ∀ t ∈ Icc 0 T, 0 ≤ v t := by
  let w : ℝ → ℝ := fun t ↦ Real.exp (a * t) * v t
  have hw_mono : MonotoneOn w (Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hv_cont)
      (f' := fun t ↦ Real.exp (a * t) * (v' t + a * v t))
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        have hexp_d : HasDerivAt (fun s ↦ Real.exp (a * s)) (Real.exp (a * t) * a) t := by
          simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul a).exp
        exact ((hexp_d.mul (hv_deriv t ht)).congr_deriv (by ring)).hasDerivWithinAt)
      fun t ht ↦ by
        rw [interior_Icc] at ht
        exact mul_nonneg (Real.exp_pos _).le (by linarith [hineq t ht])
  intro t ht
  have hle := hw_mono (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  dsimp only [w] at hle; rw [mul_zero, Real.exp_zero, one_mul] at hle
  exact nonneg_of_mul_nonneg_right (hv0.trans hle) (Real.exp_pos _)

end TimeMonotonicity

end FractionalEvolution
