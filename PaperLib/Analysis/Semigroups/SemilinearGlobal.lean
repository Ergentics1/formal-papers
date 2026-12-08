/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FractionalEvolution.SemilinearBlowUp
public import PaperLib.Dynamics.Semigroup.Defs
public import TauCeti.Analysis.Semigroups.Generation.Yosida.Basic

import PaperLib.Analysis.Semigroups.Approximation
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Analysis.Semigroups.Generator.IteratedDomain
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Global Semilinear Semigroup Well-Posedness, Yosida Approximation, and A Priori Semiflows

This module develops global mild well-posedness, Yosida $C^1$ ODE approximation, and global
continuous dynamical semiflows for autonomous semilinear abstract Cauchy problems
`u'(t) = A u(t) + F(u(t))`, `u(0) = u₀` driven by a strongly continuous semigroup `S` with
generator `A` on a real Banach space `X`:

1. **Radial retraction truncation (`radialRetract`, `truncateLipschitz`)**:
   the `2`-Lipschitz radial retraction onto `Metric.closedBall 0 R` (`R ≥ 0`) and the resulting
   globally `2 * L`-Lipschitz, uniformly bounded truncation `F ∘ radialRetract R` of a locally
   Lipschitz map `F`.
2. **Global mild well-posedness and continuous dynamical semiflow (`semilinearMildFlow`)**:
   Grönwall continuous dependence on `[0, T]`, global existence and uniqueness on `[0, T]` via an
   iterated Picard contraction on `C([0, T], X)`, the globally defined mild flow
   `semilinearMildFlow`, its cocycle law, time continuity, Lipschitz continuous dependence on
   initial data, and its `PaperLib.Dynamics.Semigroup.IsContinuousSemigroup` structure.
3. **Yosida $C^1$ ODE approximation and uniform convergence on `[0, T]`**:
   every bounded-generator semilinear mild flow `semilinearMildFlow (.ofBounded B) F hF` is a
   $C^1$ classical ODE solution; for an arbitrary $C_0$-semigroup `S` and globally Lipschitz `F`,
   the Yosida ODE solutions `u_μ` and normalized resolvents `μ • R(μ, A) (u_μ)` converge uniformly
   on `[0, T]` to `u` as `μ → +∞`; and on real inner product spaces the Yosida approximation
   obeys `⟪A_μ x, x⟫ ≤ ⟪A(μ R(μ, A) x), μ R(μ, A) x⟫`.
4. **Global existence and continuous semiflow from a priori bounds (`semilinearLocalBoundedFlow`)**:
   for a locally Lipschitz nonlinearity `F`, uniform a priori closed-ball bounds on truncated
   trajectories upgrade to global mild solutions (`exists_global_semilinearMildSolution_of_bounded`)
   and define a continuous dynamical semigroup (`isContinuousSemigroup_of_apriori_bound`).
5. **Concrete witnesses on `ℝ`**:
   the globally Lipschitz linear witness `F(x) = -x` yielding `exp (-t)`, the non-globally
   Lipschitz cubic dissipating flow `F(x) = -x ^ 3` instantiating
   `isContinuousSemigroup_of_apriori_bound`, and the finite-time blow-up sharpness witness
   `F(x) = x ^ 2` failing to admit a mild solution on `[0, 1]`.

## Main declarations

* `TauCeti.Semigroups.radialRetract`, `TauCeti.Semigroups.norm_radialRetract_sub_le`,
  `TauCeti.Semigroups.truncateLipschitz`, `TauCeti.Semigroups.norm_truncateLipschitz_sub_le`,
  `TauCeti.Semigroups.norm_truncateLipschitz_le`.
* `TauCeti.Semigroups.norm_semilinearMildSolutionOn_sub_le`,
  `TauCeti.Semigroups.exists_unique_semilinearMildSolutionOn_of_lipschitz`,
  `TauCeti.Semigroups.semilinearMildFlow`,
  `TauCeti.Semigroups.isSemilinearMildSolutionOn_semilinearMildFlow`,
  `TauCeti.Semigroups.isContinuousSemigroup_semilinearMildFlow`.
* `TauCeti.Semigroups.hasDerivWithinAt_semilinearMildFlow_ofBounded`,
  `TauCeti.Semigroups.tendstoUniformlyOn_yosida_semilinearMildFlow`,
  `TauCeti.Semigroups.tendstoUniformlyOn_smul_resolvent_yosida_semilinearMildFlow`,
  `TauCeti.Semigroups.hasDerivWithinAt_yosida_semilinearMildFlow`,
  `TauCeti.Semigroups.inner_yosidaApproximation_self_le`.
* `TauCeti.Semigroups.exists_global_semilinearMildSolution_of_bounded`,
  `TauCeti.Semigroups.semilinearLocalBoundedFlow`,
  `TauCeti.Semigroups.isContinuousSemigroup_of_apriori_bound`.
* `TauCeti.Semigroups.semilinearMildFlow_id_neg_one`,
  `TauCeti.Semigroups.exists_isContinuousSemigroup_neg_cube`,
  `TauCeti.Semigroups.not_exists_isSemilinearMildSolutionOn_sq_one`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace TauCeti.Semigroups

/-! ### 1. Radial retraction truncation -/

section RadialTruncation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Radial retraction onto the closed ball of radius `R` centered at `0` in a real normed space:
fixes vectors with `‖x‖ ≤ R` and projects exterior vectors radially onto the sphere of radius
`R`. -/
def radialRetract (R : ℝ) (x : X) : X :=
  if ‖x‖ ≤ R then x else (R / ‖x‖) • x

/-- Definitional unfolding of `radialRetract`. -/
theorem radialRetract_def (R : ℝ) (x : X) :
    radialRetract R x = if ‖x‖ ≤ R then x else (R / ‖x‖) • x := by
  rw [radialRetract]

private lemma radialRetract_eq_radialRetraction (R : ℝ) (x : X) :
    radialRetract R x = TauCeti.radialRetraction R x := by
  rw [radialRetract_def]
  split_ifs with hx
  · exact (TauCeti.radialRetraction_of_norm_le hx).symm
  · exact (TauCeti.radialRetraction_of_le_norm (not_le.mp hx).le).symm

/-- `radialRetract R` fixes every vector inside the closed ball of radius `R`. -/
@[simp, grind =]
theorem radialRetract_of_norm_le {R : ℝ} {x : X} (hx : ‖x‖ ≤ R) :
    radialRetract R x = x := by
  simp only [radialRetract_def, hx, ↓reduceIte]

/-- For `R ≥ 0`, every image of `radialRetract R` has norm at most `R`. -/
theorem norm_radialRetract_le {R : ℝ} (hR : 0 ≤ R) (x : X) :
    ‖radialRetract R x‖ ≤ R := by
  rw [radialRetract_eq_radialRetraction R, TauCeti.norm_radialRetraction hR]
  exact min_le_right _ _

/-- For `R ≥ 0`, `radialRetract R` is globally `2`-Lipschitz on `X`. -/
theorem norm_radialRetract_sub_le {R : ℝ} (hR : 0 ≤ R) (x y : X) :
    ‖radialRetract R x - radialRetract R y‖ ≤ 2 * ‖x - y‖ := by
  simp_rw [radialRetract_eq_radialRetraction R, ← dist_eq_norm]
  simpa only [NNReal.coe_ofNat] using (TauCeti.lipschitzWith_radialRetraction hR).dist_le_mul x y

/-- Radial truncation `truncateLipschitz F R x = F (radialRetract R x)` of a map `F : X → X`
at radius `R`. -/
def truncateLipschitz (F : X → X) (R : ℝ) (x : X) : X :=
  F (radialRetract R x)

/-- Definitional unfolding of `truncateLipschitz`. -/
theorem truncateLipschitz_def (F : X → X) (R : ℝ) (x : X) :
    truncateLipschitz F R x = F (radialRetract R x) := by
  rw [truncateLipschitz]

/-- Inside the closed ball of radius `R`, `truncateLipschitz F R` agrees with `F`. -/
@[simp, grind =]
theorem truncateLipschitz_eq_of_norm_le (F : X → X) {R : ℝ} {x : X} (hx : ‖x‖ ≤ R) :
    truncateLipschitz F R x = F x := by
  rw [truncateLipschitz_def, radialRetract_of_norm_le hx]

/-- If `R ≥ 0` and `F` is `L`-Lipschitz (`L ≥ 0`) on `Metric.closedBall 0 R`, then
`truncateLipschitz F R` is globally `2 * L`-Lipschitz on `X`. -/
theorem norm_truncateLipschitz_sub_le {F : X → X} {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hF : ∀ x ∈ Metric.closedBall (0 : X) R, ∀ y ∈ Metric.closedBall (0 : X) R,
      ‖F x - F y‖ ≤ L * ‖x - y‖)
    (x y : X) :
    ‖truncateLipschitz F R x - truncateLipschitz F R y‖ ≤ 2 * L * ‖x - y‖ := by
  have hx : radialRetract R x ∈ Metric.closedBall (0 : X) R :=
    mem_closedBall_zero_iff.mpr (norm_radialRetract_le hR x)
  have hy : radialRetract R y ∈ Metric.closedBall (0 : X) R :=
    mem_closedBall_zero_iff.mpr (norm_radialRetract_le hR y)
  calc ‖truncateLipschitz F R x - truncateLipschitz F R y‖
      = ‖F (radialRetract R x) - F (radialRetract R y)‖ := rfl
    _ ≤ L * ‖radialRetract R x - radialRetract R y‖ := hF _ hx _ hy
    _ ≤ L * (2 * ‖x - y‖) := mul_le_mul_of_nonneg_left (norm_radialRetract_sub_le hR x y) hL
    _ = 2 * L * ‖x - y‖ := by ring

/-- If `R ≥ 0` and `F` is `L`-Lipschitz (`L ≥ 0`) on `Metric.closedBall 0 R`, then
`truncateLipschitz F R` is uniformly bounded in norm by `L * R + ‖F 0‖`. -/
theorem norm_truncateLipschitz_le {F : X → X} {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hF : ∀ x ∈ Metric.closedBall (0 : X) R, ∀ y ∈ Metric.closedBall (0 : X) R,
      ‖F x - F y‖ ≤ L * ‖x - y‖)
    (x : X) :
    ‖truncateLipschitz F R x‖ ≤ L * R + ‖F 0‖ := by
  have hx : radialRetract R x ∈ Metric.closedBall (0 : X) R :=
    mem_closedBall_zero_iff.mpr (norm_radialRetract_le hR x)
  have h0 : (0 : X) ∈ Metric.closedBall (0 : X) R :=
    mem_closedBall_zero_iff.mpr (by simpa only [norm_zero] using hR)
  have hdiff : ‖F (radialRetract R x) - F 0‖ ≤ L * R := by
    refine (hF _ hx _ h0).trans ?_
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left (norm_radialRetract_le hR x) hL
  have htri : ‖F (radialRetract R x)‖ ≤ ‖F 0‖ + ‖F (radialRetract R x) - F 0‖ :=
    norm_le_insert' _ _
  rw [truncateLipschitz_def]
  linarith

end RadialTruncation

/-! ### 2. Global mild well-posedness, Grönwall dependence, and semiflow -/

section Helpers

private lemma continuousOn_Ici_of_forall_Icc {Y : Type*} [TopologicalSpace Y] {u : ℝ → Y}
    (hu : ∀ T : ℝ, 0 ≤ T → ContinuousOn u (Icc 0 T)) : ContinuousOn u (Ici 0) := by
  intro t₀ ht₀
  have hsub : Icc 0 (t₀ + 1) ∈ 𝓝[Ici 0] t₀ :=
    mem_nhdsWithin.mpr ⟨Iio (t₀ + 1), isOpen_Iio, show t₀ < t₀ + 1 by linarith,
      fun s ⟨hs1, hs0⟩ ↦ ⟨hs0, hs1.le⟩⟩
  exact (hu (t₀ + 1) (by linarith [mem_Ici.mp ht₀]) t₀
    ⟨mem_Ici.mp ht₀, by linarith⟩).mono_of_mem_nhdsWithin hsub

end Helpers

section GlobalLipschitzFlow

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] [NormedSpace ℝ X] in
private lemma continuous_of_norm_sub_le {F : X → X} {L : ℝ} (hL : 0 ≤ L)
    (hF : ∀ x y : X, ‖F x - F y‖ ≤ L * ‖x - y‖) : Continuous F :=
  (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]; exact hF x y).continuous

private lemma integrableOn_Ioc_realOperator_comp {S : StronglyContinuousSemigroup X}
    {f : ℝ → X} {T t : ℝ} (hf : ContinuousOn f (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    IntegrableOn (fun s ↦ S.realOperator (t - s) (f s)) (Ioc 0 t) volume :=
  ((S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
    (hf.mono (Icc_subset_Icc_right ht.2))).integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self

/-- **Grönwall continuous dependence** for mild solutions of `u' = A u + F(u)` on `[0, T]`:
if `S` has growth bound `(ω, M)` and `F` is globally `L`-Lipschitz (`L ≥ 0`), then any two mild
solutions `u, v` starting from `u₀, v₀` satisfy
`‖u t - v t‖ ≤ M * exp (max ω 0 * T + M * exp (max ω 0 * T) * L * t) * ‖u₀ - v₀‖` on `[0, T]`. -/
theorem norm_semilinearMildSolutionOn_sub_le {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) {F : X → X} {L : ℝ} (hL : 0 ≤ L)
    (hF : ∀ x y : X, ‖F x - F y‖ ≤ L * ‖x - y‖) {u₀ v₀ : X} {T : ℝ} {u v : ℝ → X}
    (hu : FractionalEvolution.IsSemilinearMildSolutionOn S F u₀ T u)
    (hv : FractionalEvolution.IsSemilinearMildSolutionOn S F v₀ T v) :
    ∀ t ∈ Set.Icc 0 T,
      ‖u t - v t‖ ≤
        M * Real.exp (max ω 0 * T + M * Real.exp (max ω 0 * T) * L * t) * ‖u₀ - v₀‖ := by
  intro t_target ht_target
  have hF_cont : Continuous F := continuous_of_norm_sub_le hL hF
  have hFu_cont : ContinuousOn (fun s ↦ F (u s)) (Icc 0 T) :=
    hF_cont.comp_continuousOn hu.continuousOn
  have hFv_cont : ContinuousOn (fun s ↦ F (v s)) (Icc 0 T) :=
    hF_cont.comp_continuousOn hv.continuousOn
  let M_T : ℝ := M * Real.exp (max ω 0 * T)
  have hM_T : 0 ≤ M_T := mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _)
  let φ : ℝ → ℝ := fun s ↦ ‖u s - v s‖
  have hφ_cont : ContinuousOn φ (Icc 0 T) := (hu.continuousOn.sub hv.continuousOn).norm
  have hgron : ∀ t ∈ Icc 0 T, φ t ≤ M_T * ‖u₀ - v₀‖ + M_T * L * ∫ s in (0 : ℝ)..t, φ s := by
    intro t ht
    have hdiff : u t - v t = S.realOperator t (u₀ - v₀) +
        ∫ s in Ioc 0 t, S.realOperator (t - s) (F (u s) - F (v s)) := by
      rw [hu.eq_integral ht, hv.eq_integral ht, add_sub_add_comm, map_sub,
        intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
        ← integral_sub (integrableOn_Ioc_realOperator_comp hFu_cont ht)
          (integrableOn_Ioc_realOperator_comp hFv_cont ht)]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ (map_sub _ _ _).symm
    have h1 : ‖S.realOperator t (u₀ - v₀)‖ ≤ M_T * ‖u₀ - v₀‖ :=
      ((S.realOperator t).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hb.norm_le_mul_exp_max_zero_mul_of_le ht.1 ht.2)
          (norm_nonneg _))
    have hint_l : IntegrableOn (fun s ↦ ‖S.realOperator (t - s) (F (u s) - F (v s))‖)
        (Ioc 0 t) volume :=
      (integrableOn_Ioc_realOperator_comp (hFu_cont.sub hFv_cont) ht).norm
    have hint_r : IntegrableOn (fun s ↦ M_T * L * φ s) (Ioc 0 t) volume :=
      ((hφ_cont.mono (Icc_subset_Icc_right ht.2)).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self |>.const_mul (M_T * L)
    have h2 : ‖∫ s in Ioc 0 t, S.realOperator (t - s) (F (u s) - F (v s))‖ ≤
        M_T * L * ∫ s in (0 : ℝ)..t, φ s := by
      rw [intervalIntegral.integral_of_le ht.1]
      calc ‖∫ s in Ioc 0 t, S.realOperator (t - s) (F (u s) - F (v s))‖
          ≤ ∫ s in Ioc 0 t, ‖S.realOperator (t - s) (F (u s) - F (v s))‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ s in Ioc 0 t, M_T * L * φ s := by
            refine setIntegral_mono_on hint_l hint_r measurableSet_Ioc fun s hs ↦ ?_
            have hS_le : ‖S.realOperator (t - s)‖ ≤ M_T :=
              hb.norm_le_mul_exp_max_zero_mul_of_le (sub_nonneg.mpr hs.2)
                (by linarith [hs.1, ht.2])
            exact ((S.realOperator _).le_opNorm _).trans
              ((mul_le_mul hS_le (hF (u s) (v s)) (norm_nonneg _) hM_T).trans_eq
                (mul_assoc _ _ _).symm)
        _ = M_T * L * ∫ s in Ioc 0 t, φ s := integral_const_mul _ _
    calc φ t = ‖S.realOperator t (u₀ - v₀) +
            ∫ s in Ioc 0 t, S.realOperator (t - s) (F (u s) - F (v s))‖ := by
          dsimp only [φ]; rw [hdiff]
      _ ≤ ‖S.realOperator t (u₀ - v₀)‖ +
            ‖∫ s in Ioc 0 t, S.realOperator (t - s) (F (u s) - F (v s))‖ := norm_add_le _ _
      _ ≤ M_T * ‖u₀ - v₀‖ + M_T * L * ∫ s in (0 : ℝ)..t, φ s := add_le_add h1 h2
  have hbound := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont (mul_nonneg hM_T hL) hgron
    t_target ht_target
  rw [sub_zero] at hbound
  refine hbound.trans_eq ?_
  dsimp only [M_T]
  rw [mul_assoc M (Real.exp (max ω 0 * T)) ‖u₀ - v₀‖, mul_comm (Real.exp (max ω 0 * T)) ‖u₀ - v₀‖,
    ← mul_assoc M ‖u₀ - v₀‖, mul_assoc (M * ‖u₀ - v₀‖), ← Real.exp_add]
  ring

private lemma picard_iterate_bound (S : StronglyContinuousSemigroup X) {F : X → X}
    {ω M L T : ℝ} (hb : S.HasGrowthBound ω M) (hL : 0 ≤ L)
    (hF : ∀ x y : X, ‖F x - F y‖ ≤ L * ‖x - y‖) (hT : 0 ≤ T) (u₀ : X) :
    let clamp : ℝ → Icc (0 : ℝ) T := fun s ↦
      ⟨min (max s 0) T, ⟨le_min (le_max_right s 0) hT, min_le_right _ _⟩⟩
    have hclamp_cont : Continuous clamp :=
      ((continuous_id.max continuous_const).min continuous_const).subtype_mk _
    let Φ : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X) := fun g ↦
      ⟨fun t ↦ S.duhamelFlow (fun s ↦ F (g (clamp s))) u₀ t.1,
        ((S.continuousOn_duhamel ((continuous_of_norm_sub_le hL hF).comp
          (g.continuous.comp hclamp_cont)).continuousOn u₀).mono
          Icc_subset_Ici_self).comp_continuous continuous_subtype_val fun t ↦ t.2⟩
    ∀ (k : ℕ) (g₁ g₂ : C(Icc (0 : ℝ) T, X)) (t : Icc (0 : ℝ) T),
      ‖(Φ^[k] g₁) t - (Φ^[k] g₂) t‖ ≤
        (M * Real.exp (max ω 0 * T) * L * t.1) ^ k / (k.factorial : ℝ) * dist g₁ g₂ := by
  intro clamp hclamp_cont Φ k
  have hF_cont : Continuous F := continuous_of_norm_sub_le hL hF
  let M_T : ℝ := M * Real.exp (max ω 0 * T)
  have hM_T : 0 ≤ M_T := mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _)
  induction k with
  | zero =>
    intro g₁ g₂ t
    simp only [Function.iterate_zero, id_eq, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, one_mul]
    rw [← dist_eq_norm]
    exact ContinuousMap.dist_apply_le_dist t
  | succ k ih =>
    intro g₁ g₂ t
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change ‖S.duhamelFlow (fun s ↦ F ((Φ^[k] g₁) (clamp s))) u₀ t.1 -
        S.duhamelFlow (fun s ↦ F ((Φ^[k] g₂) (clamp s))) u₀ t.1‖ ≤ _
    rw [S.duhamel_apply, S.duhamel_apply, add_sub_add_left_eq_sub]
    have hg1_cont : ContinuousOn (fun s ↦ F ((Φ^[k] g₁) (clamp s))) (Icc 0 T) :=
      (hF_cont.comp ((Φ^[k] g₁).continuous.comp hclamp_cont)).continuousOn
    have hg2_cont : ContinuousOn (fun s ↦ F ((Φ^[k] g₂) (clamp s))) (Icc 0 T) :=
      (hF_cont.comp ((Φ^[k] g₂).continuous.comp hclamp_cont)).continuousOn
    have hsub_int :
        (∫ s in Ioc 0 t.1, S.realOperator (t.1 - s) (F ((Φ^[k] g₁) (clamp s)))) -
          (∫ s in Ioc 0 t.1, S.realOperator (t.1 - s) (F ((Φ^[k] g₂) (clamp s)))) =
        ∫ s in Ioc 0 t.1, S.realOperator (t.1 - s)
          (F ((Φ^[k] g₁) (clamp s)) - F ((Φ^[k] g₂) (clamp s))) := by
      rw [← integral_sub (integrableOn_Ioc_realOperator_comp hg1_cont t.2)
        (integrableOn_Ioc_realOperator_comp hg2_cont t.2)]
      exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ (map_sub _ _ _).symm
    rw [hsub_int]
    have hint_l : IntegrableOn
        (fun s ↦ ‖S.realOperator (t.1 - s)
          (F ((Φ^[k] g₁) (clamp s)) - F ((Φ^[k] g₂) (clamp s)))‖)
        (Ioc 0 t.1) volume :=
      (integrableOn_Ioc_realOperator_comp (hg1_cont.sub hg2_cont) t.2).norm
    let C : ℝ := (M_T * L) ^ (k + 1) / (k.factorial : ℝ) * dist g₁ g₂
    have hint_r : IntegrableOn (fun s ↦ C * s ^ k) (Ioc 0 t.1) volume :=
      ((continuousOn_const.mul (continuousOn_id.pow k)).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hmono : ∫ s in Ioc 0 t.1, ‖S.realOperator (t.1 - s)
          (F ((Φ^[k] g₁) (clamp s)) - F ((Φ^[k] g₂) (clamp s)))‖ ≤
        ∫ s in Ioc 0 t.1, C * s ^ k := by
      refine setIntegral_mono_on hint_l hint_r measurableSet_Ioc fun s hs ↦ ?_
      have hs_mem : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans t.2.2⟩
      have hcl : clamp s = ⟨s, hs_mem⟩ := Subtype.ext
        (by simp only [clamp, max_eq_left hs_mem.1, min_eq_left hs_mem.2])
      have hS_le : ‖S.realOperator (t.1 - s)‖ ≤ M_T :=
        hb.norm_le_mul_exp_max_zero_mul_of_le (sub_nonneg.mpr hs.2)
          (by linarith [hs.1, t.2.2])
      calc ‖S.realOperator (t.1 - s)
              (F ((Φ^[k] g₁) (clamp s)) - F ((Φ^[k] g₂) (clamp s)))‖
          ≤ ‖S.realOperator (t.1 - s)‖ *
              ‖F ((Φ^[k] g₁) (clamp s)) - F ((Φ^[k] g₂) (clamp s))‖ :=
            (S.realOperator _).le_opNorm _
        _ ≤ M_T * (L * ‖(Φ^[k] g₁) (clamp s) - (Φ^[k] g₂) (clamp s)‖) :=
            mul_le_mul hS_le (hF _ _) (norm_nonneg _) hM_T
        _ ≤ M_T * (L * ((M_T * L * s) ^ k / (k.factorial : ℝ) * dist g₁ g₂)) := by
            rw [hcl]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (ih g₁ g₂ ⟨s, hs_mem⟩) hL) hM_T
        _ = C * s ^ k := by dsimp only [C]; rw [mul_pow, pow_succ']; ring
    have hpow_int : ∫ s in Ioc 0 t.1, C * s ^ k =
        (M_T * L * t.1) ^ (k + 1) / ((k + 1).factorial : ℝ) * dist g₁ g₂ := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le t.2.1, integral_pow,
        zero_pow (Nat.succ_ne_zero k), sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one]
      have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [C]; rw [mul_pow]; field_simp [hfac_ne, hk1_ne]; ring
    exact (norm_integral_le_integral_norm _).trans (hmono.trans_eq hpow_int)

/-- **Global existence and uniqueness on `[0, T]` for globally Lipschitz nonlinearities**: for
every strongly continuous semigroup `S` on a real Banach space `X`, globally `L`-Lipschitz
`F : X → X` (`L ≥ 0`), initial vector `u₀ : X`, and `T ≥ 0`, there exists a unique mild solution on
`[0, T]`. -/
theorem exists_unique_semilinearMildSolutionOn_of_lipschitz
    (S : StronglyContinuousSemigroup X) {F : X → X} {L : ℝ} (hL : 0 ≤ L)
    (hF : ∀ x y : X, ‖F x - F y‖ ≤ L * ‖x - y‖) (u₀ : X) {T : ℝ} (hT : 0 ≤ T) :
    ∃ u : ℝ → X, FractionalEvolution.IsSemilinearMildSolutionOn S F u₀ T u ∧
      ∀ v : ℝ → X, FractionalEvolution.IsSemilinearMildSolutionOn S F u₀ T v →
        Set.EqOn v u (Set.Icc 0 T) := by
  have hF_cont : Continuous F := continuous_of_norm_sub_le hL hF
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  let M_T : ℝ := M * Real.exp (max ω 0 * T)
  have hM_T : 0 ≤ M_T := mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _)
  let clamp : ℝ → Icc (0 : ℝ) T := fun s ↦
    ⟨min (max s 0) T, ⟨le_min (le_max_right s 0) hT, min_le_right _ _⟩⟩
  have hclamp_cont : Continuous clamp :=
    ((continuous_id.max continuous_const).min continuous_const).subtype_mk _
  let Φ : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X) := fun g ↦
    ⟨fun t ↦ S.duhamelFlow (fun s ↦ F (g (clamp s))) u₀ t.1,
      ((S.continuousOn_duhamel (hF_cont.comp (g.continuous.comp hclamp_cont)).continuousOn u₀).mono
        Icc_subset_Ici_self).comp_continuous continuous_subtype_val fun t ↦ t.2⟩
  have hiter := picard_iterate_bound S hb hL hF hT u₀
  have htend : Tendsto (fun k : ℕ ↦ (M_T * L * T) ^ k / (k.factorial : ℝ)) atTop (𝓝 0) :=
    (Real.summable_pow_div_factorial (M_T * L * T)).tendsto_atTop_zero
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num)
  let n : ℕ := max N 1
  have hhalf : (M_T * L * T) ^ n / (n.factorial : ℝ) ≤ 1 / 2 := by
    have hlt := hN n (le_max_left N 1)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (pow_nonneg (by positivity) n) (Nat.cast_nonneg _))] at hlt
    exact hlt.le
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) (Φ^[n]) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_⟩
    change dist (Φ^[n] g₁) (Φ^[n] g₂) ≤ (1 / 2 : ℝ) * dist g₁ g₂
    rw [ContinuousMap.dist_le (by positivity)]
    intro t
    rw [dist_eq_norm]
    refine (hiter n g₁ g₂ t).trans ?_
    have hpow_le : (M_T * L * t.1) ^ n ≤ (M_T * L * T) ^ n :=
      pow_le_pow_left₀ (mul_nonneg (mul_nonneg hM_T hL) t.2.1)
        (mul_le_mul_of_nonneg_left t.2.2 (mul_nonneg hM_T hL)) n
    have hfac_le : (M_T * L * t.1) ^ n / (n.factorial : ℝ) ≤ 1 / 2 :=
      (div_le_div_of_nonneg_right hpow_le (Nat.cast_nonneg _)).trans hhalf
    exact mul_le_mul_of_nonneg_right hfac_le dist_nonneg
  have hcomp_Icc : CompactSpace (Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let g₀ : C(Icc (0 : ℝ) T, X) := ContinuousMap.const _ u₀
  obtain ⟨g_fix, hg_fix, -, -⟩ := hcontr.exists_fixedPoint g₀ (edist_ne_top g₀ (Φ^[n] g₀))
  have hΦg_fix : Φ^[n] (Φ g_fix) = Φ g_fix := by
    rw [← Function.iterate_succ_apply Φ n g_fix, Function.iterate_succ_apply' Φ n g_fix, hg_fix.eq]
  have hΦg : Φ g_fix = g_fix := by
    have hdist_le : dist (Φ g_fix) g_fix ≤ (1 / 2 : ℝ) * dist (Φ g_fix) g_fix := by
      calc dist (Φ g_fix) g_fix
          = dist (Φ^[n] (Φ g_fix)) (Φ^[n] g_fix) := by rw [hΦg_fix, hg_fix.eq]
        _ ≤ (1 / 2 : ℝ) * dist (Φ g_fix) g_fix := by
            simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
              hcontr.2.dist_le_mul (Φ g_fix) g_fix
    exact dist_le_zero.mp (by linarith)
  have hsol_u : FractionalEvolution.IsSemilinearMildSolutionOn S F u₀ T
      (fun s ↦ g_fix (clamp s)) := by
    rw [FractionalEvolution.isSemilinearMildSolutionOn_iff]
    refine ⟨(g_fix.continuous.comp hclamp_cont).continuousOn, fun t ht ↦ ?_⟩
    have hcl : clamp t = ⟨t, ht⟩ := Subtype.ext
      (by simp only [clamp, max_eq_left ht.1, min_eq_left ht.2])
    have hpt : g_fix ⟨t, ht⟩ = Φ g_fix ⟨t, ht⟩ := by rw [hΦg]
    rw [hcl, hpt]
    exact S.duhamel_eq_add_intervalIntegral _ u₀ ht.1
  refine ⟨fun s ↦ g_fix (clamp s), hsol_u, fun v hv t ht ↦ ?_⟩
  have hsub := norm_semilinearMildSolutionOn_sub_le hb hL hF hv hsol_u t ht
  rw [sub_self, norm_zero, mul_zero] at hsub
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hsub (norm_nonneg _)))

/-- Global mild semiflow generated by `u' = A u + F(u)` for a strongly continuous semigroup `S`
and a globally Lipschitz nonlinearity `F` on a real Banach space: equals the unique mild solution
at `t ≥ 0` and stays at `u₀` for `t ≤ 0`. -/
def semilinearMildFlow (S : StronglyContinuousSemigroup X) (F : X → X)
    (hF : ∃ L ≥ 0, ∀ x y : X, ‖F x - F y‖ ≤ L * ‖x - y‖) (t : ℝ) (u₀ : X) : X :=
  if ht : 0 ≤ t then
    (exists_unique_semilinearMildSolutionOn_of_lipschitz S
      hF.choose_spec.1 hF.choose_spec.2 u₀ ht).choose t
  else u₀

/-- Definitional unfolding of `semilinearMildFlow`. -/
theorem semilinearMildFlow_def (S : StronglyContinuousSemigroup X) (F : X → X)
    (hF : ∃ L ≥ 0, ∀ x y : X, ‖F x - F y‖ ≤ L * ‖x - y‖) (t : ℝ) (u₀ : X) :
    semilinearMildFlow S F hF t u₀ =
      if ht : 0 ≤ t then
        (exists_unique_semilinearMildSolutionOn_of_lipschitz S
          hF.choose_spec.1 hF.choose_spec.2 u₀ ht).choose t
      else u₀ := by
  rw [semilinearMildFlow]

/-- For nonpositive times `t ≤ 0`, `semilinearMildFlow` evaluates to `u₀`. -/
theorem semilinearMildFlow_of_nonpos (S : StronglyContinuousSemigroup X) (F : X → X)
    (hF : ∃ L ≥ 0, ∀ x y : X, ‖F x - F y‖ ≤ L * ‖x - y‖) {t : ℝ} (ht : t ≤ 0) (u₀ : X) :
    semilinearMildFlow S F hF t u₀ = u₀ := by
  rw [semilinearMildFlow_def]
  split_ifs with h0
  · have htz : t = 0 := le_antisymm ht h0
    subst htz
    exact (exists_unique_semilinearMildSolutionOn_of_lipschitz S
      hF.choose_spec.1 hF.choose_spec.2 u₀ h0).choose_spec.1.apply_zero le_rfl
  · rfl

/-- At time `t = 0`, `semilinearMildFlow` acts as the identity. -/
@[simp, grind =]
theorem semilinearMildFlow_zero (S : StronglyContinuousSemigroup X) (F : X → X)
    (hF : ∃ L ≥ 0, ∀ x y : X, ‖F x - F y‖ ≤ L * ‖x - y‖) (u₀ : X) :
    semilinearMildFlow S F hF 0 u₀ = u₀ :=
  semilinearMildFlow_of_nonpos S F hF le_rfl u₀

/-- Any semilinear mild solution on `[0, T]` agrees with `semilinearMildFlow` on `[0, T]`. -/
theorem semilinearMildFlow_eq_of_isSemilinearMildSolutionOn
    {S : StronglyContinuousSemigroup X} {F : X → X}
    (hF : ∃ L ≥ 0, ∀ x y : X, ‖F x - F y‖ ≤ L * ‖x - y‖) {u₀ : X} {T : ℝ} {u : ℝ → X}
    (hu : FractionalEvolution.IsSemilinearMildSolutionOn S F u₀ T u)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    semilinearMildFlow S F hF t u₀ = u t := by
  rw [semilinearMildFlow_def, dite_eq_left ht.1]
  have huniq := (exists_unique_semilinearMildSolutionOn_of_lipschitz S
    hF.choose_spec.1 hF.choose_spec.2 u₀ ht.1).choose_spec.2
  exact (huniq u (hu.mono ht.2) (right_mem_Icc.mpr ht.1)).symm

/-- For every `T ≥ 0` and `u₀ : X`, `t ↦ semilinearMildFlow S F hF t u₀` is a semilinear mild
solution on `[0, T]`. -/
theorem isSemilinearMildSolutionOn_semilinearMildFlow
    (S : StronglyContinuousSemigroup X) (F : X → X)
    (hF : ∃ L ≥ 0, ∀ x y : X, ‖F x - F y‖ ≤ L * ‖x - y‖) (u₀ : X) {T : ℝ} (hT : 0 ≤ T) :
    FractionalEvolution.IsSemilinearMildSolutionOn S F u₀ T
      (fun t ↦ semilinearMildFlow S F hF t u₀) := by
  have hex := exists_unique_semilinearMildSolutionOn_of_lipschitz S
    hF.choose_spec.1 hF.choose_spec.2 u₀ hT
  exact hex.choose_spec.1.congr fun t ht ↦
    (semilinearMildFlow_eq_of_isSemilinearMildSolutionOn hF hex.choose_spec.1 ht).symm

/-- Every trajectory of `semilinearMildFlow` is continuous in time on `[0, ∞)`. -/
theorem continuousOn_semilinearMildFlow_time (S : StronglyContinuousSemigroup X) (F : X → X)
    (hF : ∃ L ≥ 0, ∀ x y : X, ‖F x - F y‖ ≤ L * ‖x - y‖) (u₀ : X) :
    ContinuousOn (fun t ↦ semilinearMildFlow S F hF t u₀) (Set.Ici 0) :=
  continuousOn_Ici_of_forall_Icc fun _ hT ↦
    (isSemilinearMildSolutionOn_semilinearMildFlow S F hF u₀ hT).continuousOn

/-- Every trajectory of `semilinearMildFlow` is continuous on all of `ℝ`. -/
theorem continuous_semilinearMildFlow_time (S : StronglyContinuousSemigroup X) (F : X → X)
    (hF : ∃ L ≥ 0, ∀ x y : X, ‖F x - F y‖ ≤ L * ‖x - y‖) (u₀ : X) :
    Continuous (fun t ↦ semilinearMildFlow S F hF t u₀) := by
  have hneg : ContinuousOn (fun t ↦ semilinearMildFlow S F hF t u₀) (Iic 0) :=
    continuousOn_const.congr fun t ht ↦ semilinearMildFlow_of_nonpos S F hF ht u₀
  exact continuousOn_univ.mp <| by
    simpa only [Iic_union_Ici] using
      hneg.union_of_isClosed (continuousOn_semilinearMildFlow_time S F hF u₀)
        isClosed_Iic isClosed_Ici

/-- **Cocycle (semiflow) identity** for `semilinearMildFlow` at nonnegative times `0 ≤ s`,
`0 ≤ t`. -/
theorem semilinearMildFlow_add (S : StronglyContinuousSemigroup X) (F : X → X)
    (hF : ∃ L ≥ 0, ∀ x y : X, ‖F x - F y‖ ≤ L * ‖x - y‖) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (u₀ : X) :
    semilinearMildFlow S F hF (s + t) u₀ =
      semilinearMildFlow S F hF s (semilinearMildFlow S F hF t u₀) := by
  obtain ⟨L, hL, hFL⟩ := hF
  let u : ℝ → X := fun r ↦ semilinearMildFlow S F ⟨L, hL, hFL⟩ r u₀
  have hu_cont : ContinuousOn u (Ici 0) := continuousOn_semilinearMildFlow_time S F ⟨L, hL, hFL⟩ u₀
  have hFu_cont : ContinuousOn (F ∘ u) (Ici 0) :=
    (continuous_of_norm_sub_le hL hFL).comp_continuousOn hu_cont
  have hsol_ts := isSemilinearMildSolutionOn_semilinearMildFlow S F ⟨L, hL, hFL⟩ u₀
    (add_nonneg ht hs)
  have hshift_sol : FractionalEvolution.IsSemilinearMildSolutionOn S F (u t) s
      (fun r ↦ u (t + r)) := by
    rw [FractionalEvolution.isSemilinearMildSolutionOn_iff]
    refine ⟨hu_cont.comp (continuous_const.add continuous_id).continuousOn
      fun r hr ↦ add_nonneg ht hr.1, fun r hr ↦ ?_⟩
    have hut : u t = S.duhamelFlow (F ∘ u) u₀ t :=
      hsol_ts.eqOn_duhamel ⟨ht, le_add_of_nonneg_right hs⟩
    have hutr : u (t + r) = S.duhamelFlow (F ∘ u) u₀ (t + r) :=
      hsol_ts.eqOn_duhamel ⟨add_nonneg ht hr.1, by linarith [hr.2]⟩
    rw [hutr, S.duhamel_add_right hFu_cont u₀ ht hr.1, ← hut, intervalIntegral.integral_of_le hr.1]
    rfl
  rw [add_comm s t]
  exact (semilinearMildFlow_eq_of_isSemilinearMildSolutionOn ⟨L, hL, hFL⟩ hshift_sol
    (right_mem_Icc.mpr hs)).symm

/-- Grönwall Lipschitz bound for `semilinearMildFlow` in the initial condition at `t ≥ 0`. -/
theorem norm_semilinearMildFlow_sub_le {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) {F : X → X} {L : ℝ} (hL : 0 ≤ L)
    (hFL : ∀ x y : X, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hF : ∃ L' ≥ 0, ∀ x y : X, ‖F x - F y‖ ≤ L' * ‖x - y‖)
    {t : ℝ} (ht : 0 ≤ t) (u₀ v₀ : X) :
    ‖semilinearMildFlow S F hF t u₀ - semilinearMildFlow S F hF t v₀‖ ≤
      M * Real.exp (max ω 0 * t + M * Real.exp (max ω 0 * t) * L * t) * ‖u₀ - v₀‖ :=
  norm_semilinearMildSolutionOn_sub_le hb hL hFL
    (isSemilinearMildSolutionOn_semilinearMildFlow S F hF u₀ ht)
    (isSemilinearMildSolutionOn_semilinearMildFlow S F hF v₀ ht)
    t (right_mem_Icc.mpr ht)

/-- For every strongly continuous semigroup `S` on a real Banach space and globally Lipschitz
`F : X → X`, `semilinearMildFlow S F hF` is a continuous dynamical semigroup in the sense of
`PaperLib.Dynamics.Semigroup.IsContinuousSemigroup`. -/
theorem isContinuousSemigroup_semilinearMildFlow
    (S : StronglyContinuousSemigroup X) (F : X → X)
    (hF : ∃ L ≥ 0, ∀ x y : X, ‖F x - F y‖ ≤ L * ‖x - y‖) :
    PaperLib.Dynamics.Semigroup.IsContinuousSemigroup (semilinearMildFlow S F hF) := by
  refine ⟨semilinearMildFlow_zero S F hF,
    fun _ _ ht hs u₀ ↦ semilinearMildFlow_add S F hF ht hs u₀, fun t ht ↦ ?_⟩
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  obtain ⟨L, hL, hFL⟩ := hF
  let C : ℝ := M * Real.exp (max ω 0 * t + M * Real.exp (max ω 0 * t) * L * t)
  have hC : 0 ≤ C := mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _)
  exact (LipschitzWith.of_dist_le_mul (K := ⟨C, hC⟩) fun u₀ v₀ ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_semilinearMildFlow_sub_le hb hL hFL ⟨L, hL, hFL⟩ ht u₀ v₀).continuous

end GlobalLipschitzFlow

/-! ### 3. Yosida C¹ ODE approximation and uniform convergence on `[0, T]` -/

section YosidaApproximation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- For a bounded generator `B : X →L[ℝ] X` and globally Lipschitz `F`, `semilinearMildFlow` is
a $C^1$ classical solution of `u'(t) = B u(t) + F(u(t))` within `[0, ∞)`. -/
theorem hasDerivWithinAt_semilinearMildFlow_ofBounded (B : X →L[ℝ] X) {F : X → X}
    (hF : ∃ L ≥ 0, ∀ x y : X, ‖F x - F y‖ ≤ L * ‖x - y‖) (u₀ : X) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s ↦ semilinearMildFlow (StronglyContinuousSemigroup.ofBounded B) F hF s u₀)
      (B (semilinearMildFlow (StronglyContinuousSemigroup.ofBounded B) F hF t u₀) +
        F (semilinearMildFlow (StronglyContinuousSemigroup.ofBounded B) F hF t u₀))
      (Set.Ici 0) t := by
  obtain ⟨L, hL, hFL⟩ := hF
  let S := StronglyContinuousSemigroup.ofBounded B
  let u : ℝ → X := fun s ↦ semilinearMildFlow S F ⟨L, hL, hFL⟩ s u₀
  let f : ℝ → X := fun s ↦ F (u s)
  have hu_cont : ContinuousOn u (Ici 0) :=
    continuousOn_semilinearMildFlow_time S F ⟨L, hL, hFL⟩ u₀
  have hf_cont : ContinuousOn f (Ici 0) :=
    (continuous_of_norm_sub_le hL hFL).comp_continuousOn hu_cont
  have hcl := S.isInhomogeneousClassicalSolution_duhamel
    (StronglyContinuousSemigroup.mem_ofBounded_domain B u₀) hf_cont
    ⟨fun s ↦ B (f s), B.continuous.comp_continuousOn hf_cont, fun s _ ↦
      ⟨StronglyContinuousSemigroup.mem_ofBounded_domain B (f s), by
        rw [LinearPMap.congr_fun (StronglyContinuousSemigroup.ofBounded_generator B) _
          Submodule.mem_top]
        rfl⟩⟩
  have heq : EqOn (S.duhamelFlow f u₀) u (Ici 0) := fun s hs ↦
    ((isSemilinearMildSolutionOn_semilinearMildFlow S F ⟨L, hL, hFL⟩ u₀ hs).eqOn_duhamel
      (right_mem_Icc.mpr hs)).symm
  have hd := (hcl.congr (eqOn_refl f _) heq).hasDerivWithinAt ht
  rwa [LinearPMap.congr_fun (StronglyContinuousSemigroup.ofBounded_generator B) _
    Submodule.mem_top] at hd

/-- For a bounded generator `B : X →L[ℝ] X` and globally Lipschitz `F`, `semilinearMildFlow` has
two-sided derivative `B (u t) + F (u t)` at every `t > 0`. -/
theorem hasDerivAt_semilinearMildFlow_ofBounded (B : X →L[ℝ] X) {F : X → X}
    (hF : ∃ L ≥ 0, ∀ x y : X, ‖F x - F y‖ ≤ L * ‖x - y‖) (u₀ : X) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s ↦ semilinearMildFlow (StronglyContinuousSemigroup.ofBounded B) F hF s u₀)
      (B (semilinearMildFlow (StronglyContinuousSemigroup.ofBounded B) F hF t u₀) +
        F (semilinearMildFlow (StronglyContinuousSemigroup.ofBounded B) F hF t u₀)) t :=
  (hasDerivWithinAt_semilinearMildFlow_ofBounded B hF u₀ ht.le).hasDerivAt (Ici_mem_nhds ht)

omit [CompleteSpace X] in
private lemma tendstoUniformlyOn_clm_prod_of_isCompact {ι Z : Type*} {p : Filter ι}
    {f : ι → Z → X →L[ℝ] X} {g : Z → X →L[ℝ] X} {s : Set Z} {K : Set X} {C : ℝ}
    (hK : IsCompact K) (hf : ∀ᶠ i in p, ∀ z ∈ s, ‖f i z‖ ≤ C)
    (hg : ∀ z ∈ s, ‖g z‖ ≤ C)
    (hconv : ∀ y ∈ K, TendstoUniformlyOn (fun i z ↦ f i z y) (fun z ↦ g z y) p s) :
    TendstoUniformlyOn (fun i (q : Z × X) ↦ f i q.1 q.2) (fun (q : Z × X) ↦ g q.1 q.2)
      p (s ×ˢ K) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let B : ℝ := 2 * |C| + 1
  have hB : 0 < B := by positivity
  let δ : ℝ := ε / (2 * B)
  have hδ : 0 < δ := div_pos hε (mul_pos zero_lt_two hB)
  obtain ⟨F, hFK, hFfin, hcov⟩ := hK.elim_finite_subcover_image
    (fun y _ ↦ Metric.isOpen_ball (x := y) (ε := δ))
    (fun y hy ↦ mem_biUnion hy (Metric.mem_ball_self hδ))
  have hFconv : ∀ᶠ i in p, ∀ y ∈ F, ∀ z ∈ s, ‖f i z y - g z y‖ < ε / 2 :=
    (eventually_all_finite hFfin).mpr fun y hy ↦ by
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hconv y (hFK hy))) (ε / 2)
        (half_pos hε)] with i hi z hz
      simpa only [dist_eq_norm, norm_sub_rev] using hi z hz
  filter_upwards [hf, hFconv] with i hfi hFi q hq
  obtain ⟨y, hyF, hxy⟩ := mem_iUnion₂.mp (hcov hq.2)
  rw [Metric.mem_ball, dist_eq_norm] at hxy
  rw [dist_eq_norm, norm_sub_rev]
  have hstep := ContinuousLinearMap.norm_sub_apply_le_of_norm_le
    ((hfi q.1 hq.1).trans (le_abs_self C)) ((hg q.1 hq.1).trans (le_abs_self C)) q.2 y
  have htail : (|C| + |C|) * ‖q.2 - y‖ < B * δ :=
    (mul_le_mul_of_nonneg_right (by dsimp only [B]; linarith) (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left hxy hB)
  have hBδ : B * δ = ε / 2 := by dsimp only [δ]; field_simp
  linarith [hFi y hyF q.1 hq.1]

private lemma yosida_semilinearMildFlow_gronwall_bound (S : StronglyContinuousSemigroup X)
    {F : X → X} {L K_T T η : ℝ} (hL : 0 ≤ L) (hK_T : 0 ≤ K_T) (hT : 0 ≤ T) (hη : 0 ≤ η)
    (hFL : ∀ x y : X, ‖F x - F y‖ ≤ L * ‖x - y‖) (u₀ : X) {μ : ℝ}
    (hμ_bdd : ∀ r ∈ Icc 0 T,
      ‖(StronglyContinuousSemigroup.ofBounded
        (LinearPMap.yosidaApproximation S.generator μ)).realOperator r‖ ≤ K_T)
    (hμ_u₀ : ∀ t ∈ Icc 0 T,
      ‖(StronglyContinuousSemigroup.ofBounded
        (LinearPMap.yosidaApproximation S.generator μ)).realOperator t u₀ -
        S.realOperator t u₀‖ ≤ η)
    (hμ_K : ∀ t ∈ Icc 0 T, ∀ s ∈ Ioc 0 t,
      ‖(StronglyContinuousSemigroup.ofBounded
        (LinearPMap.yosidaApproximation S.generator μ)).realOperator (t - s)
          (F (semilinearMildFlow S F ⟨L, hL, hFL⟩ s u₀)) -
        S.realOperator (t - s) (F (semilinearMildFlow S F ⟨L, hL, hFL⟩ s u₀))‖ ≤ η) :
    ∀ t ∈ Icc 0 T,
      ‖semilinearMildFlow
          (StronglyContinuousSemigroup.ofBounded (LinearPMap.yosidaApproximation S.generator μ))
          F ⟨L, hL, hFL⟩ t u₀ -
        semilinearMildFlow S F ⟨L, hL, hFL⟩ t u₀‖ ≤
      (1 + T) * η * Real.exp (K_T * L * T) := by
  let S_mu := StronglyContinuousSemigroup.ofBounded (LinearPMap.yosidaApproximation S.generator μ)
  let u : ℝ → X := fun t ↦ semilinearMildFlow S F ⟨L, hL, hFL⟩ t u₀
  let u_mu : ℝ → X := fun t ↦ semilinearMildFlow S_mu F ⟨L, hL, hFL⟩ t u₀
  have hu_sol := isSemilinearMildSolutionOn_semilinearMildFlow S F ⟨L, hL, hFL⟩ u₀ hT
  have hμ_sol := isSemilinearMildSolutionOn_semilinearMildFlow S_mu F ⟨L, hL, hFL⟩ u₀ hT
  have hFu_cont : ContinuousOn (fun s ↦ F (u s)) (Icc 0 T) :=
    (continuous_of_norm_sub_le hL hFL).comp_continuousOn hu_sol.continuousOn
  have hFu_mu_cont : ContinuousOn (fun s ↦ F (u_mu s)) (Icc 0 T) :=
    (continuous_of_norm_sub_le hL hFL).comp_continuousOn hμ_sol.continuousOn
  let φ : ℝ → ℝ := fun t ↦ ‖u_mu t - u t‖
  have hφ_cont : ContinuousOn φ (Icc 0 T) := (hμ_sol.continuousOn.sub hu_sol.continuousOn).norm
  have hgron : ∀ t ∈ Icc 0 T, φ t ≤ (1 + T) * η + K_T * L * ∫ s in (0 : ℝ)..t, φ s := by
    intro t ht
    have hi1 : IntegrableOn (fun s ↦ S_mu.realOperator (t - s) (F (u_mu s)))
        (Ioc 0 t) volume := integrableOn_Ioc_realOperator_comp hFu_mu_cont ht
    have hi2 : IntegrableOn (fun s ↦ S_mu.realOperator (t - s) (F (u s)))
        (Ioc 0 t) volume := integrableOn_Ioc_realOperator_comp hFu_cont ht
    have hi3 : IntegrableOn (fun s ↦ S.realOperator (t - s) (F (u s)))
        (Ioc 0 t) volume := integrableOn_Ioc_realOperator_comp hFu_cont ht
    have hsub1 : (∫ s in Ioc 0 t, S_mu.realOperator (t - s) (F (u_mu s))) -
        (∫ s in Ioc 0 t, S_mu.realOperator (t - s) (F (u s))) =
        ∫ s in Ioc 0 t, S_mu.realOperator (t - s) (F (u_mu s) - F (u s)) := by
      rw [← integral_sub hi1 hi2]
      exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ (map_sub _ _ _).symm
    have hsub2 : (∫ s in Ioc 0 t, S_mu.realOperator (t - s) (F (u s))) -
        (∫ s in Ioc 0 t, S.realOperator (t - s) (F (u s))) =
        ∫ s in Ioc 0 t, (S_mu.realOperator (t - s) (F (u s)) -
          S.realOperator (t - s) (F (u s))) := (integral_sub hi2 hi3).symm
    have hdiff : u_mu t - u t = (S_mu.realOperator t u₀ - S.realOperator t u₀) +
        (∫ s in Ioc 0 t, S_mu.realOperator (t - s) (F (u_mu s) - F (u s))) +
        (∫ s in Ioc 0 t, (S_mu.realOperator (t - s) (F (u s)) -
          S.realOperator (t - s) (F (u s)))) := by
      have heq1 : u_mu t = S_mu.realOperator t u₀ +
          ∫ s in Ioc 0 t, S_mu.realOperator (t - s) (F (u_mu s)) := by
        dsimp only [u_mu]; rw [hμ_sol.eq_integral ht, intervalIntegral.integral_of_le ht.1]
      have heq2 : u t = S.realOperator t u₀ +
          ∫ s in Ioc 0 t, S.realOperator (t - s) (F (u s)) := by
        dsimp only [u]; rw [hu_sol.eq_integral ht, intervalIntegral.integral_of_le ht.1]
      rw [heq1, heq2, ← hsub1, ← hsub2]; abel
    have hint_lip_l : IntegrableOn
        (fun s ↦ ‖S_mu.realOperator (t - s) (F (u_mu s) - F (u s))‖) (Ioc 0 t) volume :=
      (integrableOn_Ioc_realOperator_comp (S := S_mu) (hFu_mu_cont.sub hFu_cont) ht).norm
    have hint_lip_r : IntegrableOn (fun s ↦ K_T * L * φ s) (Ioc 0 t) volume :=
      (((hφ_cont.mono (Icc_subset_Icc_right ht.2)).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self).const_mul (K_T * L)
    have hterm2 : ‖∫ s in Ioc 0 t, S_mu.realOperator (t - s) (F (u_mu s) - F (u s))‖ ≤
        K_T * L * ∫ s in (0 : ℝ)..t, φ s := by
      rw [intervalIntegral.integral_of_le ht.1]
      calc ‖∫ s in Ioc 0 t, S_mu.realOperator (t - s) (F (u_mu s) - F (u s))‖
          ≤ ∫ s in Ioc 0 t, ‖S_mu.realOperator (t - s) (F (u_mu s) - F (u s))‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ s in Ioc 0 t, K_T * L * φ s := by
            refine setIntegral_mono_on hint_lip_l hint_lip_r measurableSet_Ioc fun s hs ↦ ?_
            have hS_le : ‖S_mu.realOperator (t - s)‖ ≤ K_T :=
              hμ_bdd _ ⟨sub_nonneg.mpr hs.2, by linarith [hs.1, ht.2]⟩
            exact ((S_mu.realOperator _).le_opNorm _).trans
              ((mul_le_mul hS_le (hFL _ _) (norm_nonneg _) hK_T).trans_eq
                (mul_assoc _ _ _).symm)
        _ = K_T * L * ∫ s in Ioc 0 t, φ s := integral_const_mul _ _
    have hterm3 : ‖∫ s in Ioc 0 t, (S_mu.realOperator (t - s) (F (u s)) -
          S.realOperator (t - s) (F (u s)))‖ ≤ T * η := by
      have hbd := norm_setIntegral_le_of_norm_le_const (measure_Ioc_lt_top (μ := volume))
        (hμ_K t ht)
      rw [Real.volume_real_Ioc_of_le ht.1, sub_zero] at hbd
      exact hbd.trans ((mul_le_mul_of_nonneg_right ht.2 hη).trans_eq' (mul_comm _ _))
    have htri : ‖u_mu t - u t‖ ≤
        ‖S_mu.realOperator t u₀ - S.realOperator t u₀‖ +
        ‖∫ s in Ioc 0 t, S_mu.realOperator (t - s) (F (u_mu s) - F (u s))‖ +
        ‖∫ s in Ioc 0 t,
          (S_mu.realOperator (t - s) (F (u s)) - S.realOperator (t - s) (F (u s)))‖ := by
      rw [hdiff]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have h1 := hμ_u₀ t ht
    dsimp only [φ]
    linarith
  have hle := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont (mul_nonneg hK_T hL) hgron
  intro t ht
  have h1 := hle t ht
  rw [sub_zero] at h1
  have hexp_le : Real.exp (K_T * L * t) ≤ Real.exp (K_T * L * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hK_T hL))
  exact h1.trans (mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (by linarith) hη))

/-- **Uniform convergence of Yosida $C^1$ ODE approximations on `[0, T]`**: for any
$C_0$-semigroup `S` on a real Banach space `X` and globally Lipschitz `F : X → X`, the mild
solutions `u_μ` driven by the bounded Yosida approximations `LinearPMap.yosidaApproximation
S.generator μ` converge uniformly on `Set.Icc 0 T` as `μ → +∞` to
`semilinearMildFlow S F hF · u₀`. -/
theorem tendstoUniformlyOn_yosida_semilinearMildFlow (S : StronglyContinuousSemigroup X)
    {F : X → X} (hF : ∃ L ≥ 0, ∀ x y : X, ‖F x - F y‖ ≤ L * ‖x - y‖) (u₀ : X) (T : ℝ) :
    TendstoUniformlyOn
      (fun μ t ↦ semilinearMildFlow
        (StronglyContinuousSemigroup.ofBounded (LinearPMap.yosidaApproximation S.generator μ))
        F hF t u₀)
      (fun t ↦ semilinearMildFlow S F hF t u₀) atTop (Set.Icc 0 T) := by
  rcases lt_or_ge T 0 with hT | hT
  · rw [Icc_eq_empty (not_le.mpr hT)]; exact tendstoUniformlyOn_empty
  obtain ⟨L, hL, hFL⟩ := hF
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  let K_T : ℝ := M * Real.exp (2 * max ω 0 * T)
  have hK_T : 0 ≤ K_T := mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _)
  let u : ℝ → X := fun t ↦ semilinearMildFlow S F ⟨L, hL, hFL⟩ t u₀
  have hu_sol := isSemilinearMildSolutionOn_semilinearMildFlow S F ⟨L, hL, hFL⟩ u₀ hT
  let K : Set X := (fun s ↦ F (u s)) '' Icc 0 T
  have hK_comp : IsCompact K := isCompact_Icc.image_of_continuousOn
    ((continuous_of_norm_sub_le hL hFL).comp_continuousOn hu_sol.continuousOn)
  have hS_mu_bdd : ∀ᶠ μ : ℝ in atTop, ∀ r ∈ Icc 0 T,
      ‖(StronglyContinuousSemigroup.ofBounded
        (LinearPMap.yosidaApproximation S.generator μ)).realOperator r‖ ≤ K_T := by
    filter_upwards [eventually_ge_atTop (2 * max ω 0 + 1)] with μ hμ r hr
    rw [StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg _ hr.1]
    exact (norm_exp_smul_yosidaApproximation_generator_le_of_ge hb hμ hr.1).trans
      (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 (by positivity)))
        (zero_le_one.trans hb.one_le))
  have hS_bdd : ∀ r ∈ Icc 0 T, ‖S.realOperator r‖ ≤ K_T := fun r hr ↦
    (hb.norm_le_mul_exp_max_zero_mul_of_le hr.1 hr.2).trans
      (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [le_max_right ω 0, hr.1, hr.2]))
        (zero_le_one.trans hb.one_le))
  have hunif_K : TendstoUniformlyOn
      (fun μ (q : ℝ × X) ↦ (StronglyContinuousSemigroup.ofBounded
        (LinearPMap.yosidaApproximation S.generator μ)).realOperator q.1 q.2)
      (fun (q : ℝ × X) ↦ S.realOperator q.1 q.2) atTop (Icc 0 T ×ˢ K) := by
    refine tendstoUniformlyOn_clm_prod_of_isCompact hK_comp hS_mu_bdd hS_bdd fun y _ ↦ ?_
    exact (S.tendstoUniformlyOn_exp_yosidaApproximation_generator y T).congr
      (Eventually.of_forall fun μ r hr ↦ by
        dsimp only; rw [StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg _ hr.1])
  have hunif_u₀ : TendstoUniformlyOn
      (fun μ r ↦ (StronglyContinuousSemigroup.ofBounded
        (LinearPMap.yosidaApproximation S.generator μ)).realOperator r u₀)
      (fun r ↦ S.realOperator r u₀) atTop (Icc 0 T) :=
    (S.tendstoUniformlyOn_exp_yosidaApproximation_generator u₀ T).congr
      (Eventually.of_forall fun μ r hr ↦ by
        dsimp only; rw [StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg _ hr.1])
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let C_exp : ℝ := Real.exp (K_T * L * T)
  have hC_exp : 0 < C_exp := Real.exp_pos _
  let η : ℝ := ε / (2 * (1 + T) * C_exp)
  have hη : 0 < η := div_pos hε (by positivity)
  filter_upwards [hS_mu_bdd,
    (Metric.tendstoUniformlyOn_iff.mp hunif_u₀) η hη,
    (Metric.tendstoUniformlyOn_iff.mp hunif_K) η hη] with μ hμ_bdd hμ_u₀ hμ_K t ht
  have hbd := yosida_semilinearMildFlow_gronwall_bound S hL hK_T hT hη.le hFL u₀ hμ_bdd
    (fun r hr ↦ by simpa only [dist_eq_norm, norm_sub_rev] using (hμ_u₀ r hr).le)
    (fun r hr s hs ↦ by
      have hq : ((r - s, F (u s)) : ℝ × X) ∈ Icc 0 T ×ˢ K :=
        ⟨⟨sub_nonneg.mpr hs.2, by linarith [hs.1, hr.2]⟩,
          ⟨s, ⟨hs.1.le, hs.2.trans hr.2⟩, rfl⟩⟩
      simpa only [dist_eq_norm, norm_sub_rev] using (hμ_K (r - s, F (u s)) hq).le) t ht
  rw [dist_eq_norm, norm_sub_rev]
  have heq : (1 + T) * η * C_exp = ε / 2 := by
    dsimp only [η]; field_simp [show (1 + T) ≠ 0 by linarith, hC_exp.ne']
  linarith [hbd]

/-- Uniform convergence of normalized resolvents along the Yosida approximation trajectories:
`μ • R(μ, A) (u_μ t) → u t` uniformly on `Set.Icc 0 T` as `μ → +∞`. -/
theorem tendstoUniformlyOn_smul_resolvent_yosida_semilinearMildFlow
    (S : StronglyContinuousSemigroup X) {F : X → X}
    (hF : ∃ L ≥ 0, ∀ x y : X, ‖F x - F y‖ ≤ L * ‖x - y‖) (u₀ : X) (T : ℝ) :
    TendstoUniformlyOn
      (fun μ t ↦ μ • LinearPMap.resolvent S.generator μ
        (semilinearMildFlow
          (StronglyContinuousSemigroup.ofBounded (LinearPMap.yosidaApproximation S.generator μ))
          F hF t u₀))
      (fun t ↦ semilinearMildFlow S F hF t u₀) atTop (Set.Icc 0 T) := by
  rcases lt_or_ge T 0 with hT | hT
  · rw [Icc_eq_empty (not_le.mpr hT)]; exact tendstoUniformlyOn_empty
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  have hM_nn : 0 ≤ M := zero_le_one.trans hb.one_le
  let u : ℝ → X := fun t ↦ semilinearMildFlow S F hF t u₀
  let u_mu : ℝ → ℝ → X := fun μ t ↦ semilinearMildFlow
    (StronglyContinuousSemigroup.ofBounded (LinearPMap.yosidaApproximation S.generator μ))
    F hF t u₀
  have hu_sol := isSemilinearMildSolutionOn_semilinearMildFlow S F hF u₀ hT
  let K : Set X := u '' Icc 0 T
  have hK_comp : IsCompact K := isCompact_Icc.image_of_continuousOn hu_sol.continuousOn
  have hR_bdd : ∀ᶠ μ : ℝ in atTop, ∀ _ : Unit,
      ‖μ • LinearPMap.resolvent S.generator μ‖ ≤ 2 * M := by
    filter_upwards [eventually_ge_atTop (2 * |ω| + 1)] with μ hμ _
    have hμ0 : 0 < μ := by linarith [abs_nonneg ω]
    have hμω : ω < μ := by linarith [le_abs_self ω, abs_nonneg ω]
    have hd : 0 < μ - ω := sub_pos.mpr hμω
    have hhalf : μ ≤ 2 * (μ - ω) := by linarith [le_abs_self ω, abs_nonneg ω]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hμ0]
    calc μ * ‖LinearPMap.resolvent S.generator μ‖
        ≤ μ * (M / (μ - ω)) := by gcongr; exact S.norm_generator_resolvent_le hb hμω
      _ ≤ 2 * M := by
          rw [mul_div_assoc', div_le_iff₀ hd]
          nlinarith [mul_le_mul_of_nonneg_right hhalf hM_nn]
  have hid_bdd : ∀ _ : Unit, ‖(1 : X →L[ℝ] X)‖ ≤ 2 * M := fun _ ↦
    ContinuousLinearMap.norm_id_le.trans (by linarith [hb.one_le])
  have hunif_R : TendstoUniformlyOn
      (fun μ (q : Unit × X) ↦ (μ • LinearPMap.resolvent S.generator μ) q.2)
      (fun (q : Unit × X) ↦ (1 : X →L[ℝ] X) q.2) atTop (univ ×ˢ K) := by
    refine tendstoUniformlyOn_clm_prod_of_isCompact (s := (univ : Set Unit))
      hK_comp (by filter_upwards [hR_bdd] with μ hμ z _; exact hμ z)
      (fun z _ ↦ hid_bdd z) fun y _ ↦ ?_
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [eventually_gt_atTop ω,
      Metric.tendsto_nhds.mp (S.tendsto_smul_resolventFun_apply hb y) ε hε] with μ hμ hclose _ _
    simpa only [dist_eq_norm, norm_sub_rev, S.generator_resolvent_eq hb hμ,
      S.resolventFun_of_lt hb hμ, smul_apply, one_apply_eq_self] using hclose
  have hunif_u := tendstoUniformlyOn_yosida_semilinearMildFlow S hF u₀ T
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hM_pos : 0 < 2 * M := by linarith [hb.one_le]
  filter_upwards [hR_bdd,
    (Metric.tendstoUniformlyOn_iff.mp hunif_u) (ε / (4 * M)) (div_pos hε (by linarith [hb.one_le])),
    (Metric.tendstoUniformlyOn_iff.mp hunif_R) (ε / 2) (half_pos hε)] with
      μ hμ_bdd hμ_u hμ_R t ht
  have h1 : ‖μ • LinearPMap.resolvent S.generator μ (u_mu μ t - u t)‖ < ε / 2 := by
    have hu_lt : ‖u_mu μ t - u t‖ < ε / (4 * M) := by
      simpa only [dist_eq_norm, norm_sub_rev] using hμ_u t ht
    calc ‖μ • LinearPMap.resolvent S.generator μ (u_mu μ t - u t)‖
        ≤ ‖μ • LinearPMap.resolvent S.generator μ‖ * ‖u_mu μ t - u t‖ :=
          (μ • LinearPMap.resolvent S.generator μ).le_opNorm _
      _ ≤ (2 * M) * ‖u_mu μ t - u t‖ :=
          mul_le_mul_of_nonneg_right (hμ_bdd ()) (norm_nonneg _)
      _ < (2 * M) * (ε / (4 * M)) := mul_lt_mul_of_pos_left hu_lt hM_pos
      _ = ε / 2 := by field_simp [show M ≠ 0 by linarith [hb.one_le]]; norm_num
  have h2 : ‖μ • LinearPMap.resolvent S.generator μ (u t) - u t‖ < ε / 2 := by
    simpa only [dist_eq_norm, norm_sub_rev, smul_apply, one_apply_eq_self] using
      hμ_R ((), u t) ⟨trivial, ⟨t, ht, rfl⟩⟩
  have hsplit : u t - μ • LinearPMap.resolvent S.generator μ (u_mu μ t) =
      -(μ • LinearPMap.resolvent S.generator μ (u_mu μ t - u t)) +
        (u t - μ • LinearPMap.resolvent S.generator μ (u t)) := by
    rw [map_sub, smul_sub]; abel
  rw [dist_eq_norm, hsplit]
  calc ‖-(μ • LinearPMap.resolvent S.generator μ (u_mu μ t - u t)) +
          (u t - μ • LinearPMap.resolvent S.generator μ (u t))‖
      ≤ ‖-(μ • LinearPMap.resolvent S.generator μ (u_mu μ t - u t))‖ +
          ‖u t - μ • LinearPMap.resolvent S.generator μ (u t)‖ := norm_add_le _ _
    _ = ‖μ • LinearPMap.resolvent S.generator μ (u_mu μ t - u t)‖ +
          ‖μ • LinearPMap.resolvent S.generator μ (u t) - u t‖ := by
        rw [norm_neg, norm_sub_rev]
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- For `μ > max ω 0` and `t ≥ 0`, `μ • R(μ, A) (u_μ t)` belongs to `S.generator.domain` and
`u_μ` solves `u_μ'(t) = A (μ R(μ, A) u_μ(t)) + F(u_μ(t))` within `[0, ∞)`. -/
theorem hasDerivWithinAt_yosida_semilinearMildFlow {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) {F : X → X}
    (hF : ∃ L ≥ 0, ∀ x y : X, ‖F x - F y‖ ≤ L * ‖x - y‖) (u₀ : X) {μ t : ℝ}
    (hμ : max ω 0 < μ) (ht : 0 ≤ t) :
    ∃ hmem : μ • LinearPMap.resolvent S.generator μ
        (semilinearMildFlow
          (StronglyContinuousSemigroup.ofBounded (LinearPMap.yosidaApproximation S.generator μ))
          F hF t u₀) ∈ S.generator.domain,
      HasDerivWithinAt
        (fun s ↦ semilinearMildFlow
          (StronglyContinuousSemigroup.ofBounded (LinearPMap.yosidaApproximation S.generator μ))
          F hF s u₀)
        (S.generator ⟨μ • LinearPMap.resolvent S.generator μ
          (semilinearMildFlow
            (StronglyContinuousSemigroup.ofBounded (LinearPMap.yosidaApproximation S.generator μ))
            F hF t u₀), hmem⟩ +
          F (semilinearMildFlow
            (StronglyContinuousSemigroup.ofBounded (LinearPMap.yosidaApproximation S.generator μ))
            F hF t u₀))
        (Set.Ici 0) t := by
  have hres : μ ∈ LinearPMap.resolventSet S.generator :=
    S.mem_resolventSet_generator hb ((le_max_left ω 0).trans_lt hμ)
  let u_mu : ℝ → X := fun s ↦ semilinearMildFlow
    (StronglyContinuousSemigroup.ofBounded (LinearPMap.yosidaApproximation S.generator μ))
    F hF s u₀
  have hdom0 : LinearPMap.resolvent S.generator μ (u_mu t) ∈ S.generator.domain :=
    LinearPMap.resolvent_mem_domain hres (u_mu t)
  have hmem : μ • LinearPMap.resolvent S.generator μ (u_mu t) ∈ S.generator.domain :=
    S.generator.domain.smul_mem μ hdom0
  refine ⟨hmem, ?_⟩
  have hderiv := hasDerivWithinAt_semilinearMildFlow_ofBounded
    (LinearPMap.yosidaApproximation S.generator μ) hF u₀ ht
  have heq : LinearPMap.yosidaApproximation S.generator μ (u_mu t) =
      S.generator ⟨μ • LinearPMap.resolvent S.generator μ (u_mu t), hmem⟩ := by
    rw [LinearPMap.yosidaApproximation_apply_eq_smul_apply_resolvent hres (u_mu t)]
    have hsmul : (⟨μ • LinearPMap.resolvent S.generator μ (u_mu t), hmem⟩ :
        S.generator.domain) = μ • ⟨LinearPMap.resolvent S.generator μ (u_mu t), hdom0⟩ :=
      Subtype.ext rfl
    rw [hsmul, S.generator.map_smul]
  rwa [← heq]

end YosidaApproximation

section YosidaHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Hilbert-space Yosida dissipativity comparison**: on a real inner product space, for any
unbounded operator `A : H →ₗ.[ℝ] H` and `0 < μ` in `A.resolventSet`,
`⟪A_μ x, x⟫_ℝ ≤ ⟪A (μ R(μ, A) x), μ R(μ, A) x⟫_ℝ`. -/
theorem inner_yosidaApproximation_self_le {A : H →ₗ.[ℝ] H} {μ : ℝ} (hμ0 : 0 < μ)
    (hμ : μ ∈ A.resolventSet) (x : H) :
    ⟪LinearPMap.yosidaApproximation A μ x, x⟫_ℝ ≤
      ⟪A ⟨μ • A.resolvent μ x,
        A.domain.smul_mem μ (LinearPMap.resolvent_mem_domain hμ x)⟩,
        μ • A.resolvent μ x⟫_ℝ := by
  have hdom0 : A.resolvent μ x ∈ A.domain := LinearPMap.resolvent_mem_domain hμ x
  have hmem : μ • A.resolvent μ x ∈ A.domain := A.domain.smul_mem μ hdom0
  have hAeq : A ⟨μ • A.resolvent μ x, hmem⟩ = LinearPMap.yosidaApproximation A μ x := by
    have hsmul : (⟨μ • A.resolvent μ x, hmem⟩ : A.domain) = μ • ⟨A.resolvent μ x, hdom0⟩ :=
      Subtype.ext rfl
    rw [hsmul, A.map_smul, LinearPMap.yosidaApproximation_apply_eq_smul_apply_resolvent hμ x]
  have hYos : LinearPMap.yosidaApproximation A μ x = μ • (μ • A.resolvent μ x - x) := by
    rw [LinearPMap.yosidaApproximation_apply_eq_smul_apply_resolvent hμ x,
      LinearPMap.apply_resolvent hμ x]
  have hdiff : ⟪A ⟨μ • A.resolvent μ x, hmem⟩, μ • A.resolvent μ x⟫_ℝ -
      ⟪LinearPMap.yosidaApproximation A μ x, x⟫_ℝ = μ * ‖μ • A.resolvent μ x - x‖ ^ 2 := by
    rw [hAeq, ← inner_sub_right, hYos, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hnn : 0 ≤ μ * ‖μ • A.resolvent μ x - x‖ ^ 2 := mul_nonneg hμ0.le (sq_nonneg _)
  linarith

end YosidaHilbert

/-! ### 4. Global existence and continuous semiflow from a priori bounds -/

section LocallyLipschitzApriori

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] [NormedSpace ℝ X] in
private lemma locallyLipschitz_norm_of_closedBall {F : X → X}
    (hF : ∀ r : ℝ, 0 ≤ r → ∃ L : ℝ, 0 ≤ L ∧
      ∀ x ∈ Metric.closedBall (0 : X) r, ∀ y ∈ Metric.closedBall (0 : X) r,
        ‖F x - F y‖ ≤ L * ‖x - y‖) :
    ∀ r : ℝ, 0 ≤ r → ∃ L : ℝ, 0 ≤ L ∧
      ∀ x y : X, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖F x - F y‖ ≤ L * ‖x - y‖ := fun r hr ↦ by
  obtain ⟨L, hL, hFr⟩ := hF r hr
  exact ⟨L, hL, fun x y hx hy ↦
    hFr x (mem_closedBall_zero_iff.mpr hx) y (mem_closedBall_zero_iff.mpr hy)⟩

omit [CompleteSpace X] [NormedSpace ℝ X] in
private lemma continuous_of_locallyLipschitz {F : X → X}
    (hF : ∀ r : ℝ, 0 ≤ r → ∃ L : ℝ, 0 ≤ L ∧
      ∀ x ∈ Metric.closedBall (0 : X) r, ∀ y ∈ Metric.closedBall (0 : X) r,
        ‖F x - F y‖ ≤ L * ‖x - y‖) :
    Continuous F := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨L, hL, hFlip⟩ := hF (‖x₀‖ + 1) (by positivity)
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min 1 (ε / (L + 1)), lt_min one_pos (div_pos hε (by positivity)), fun x hx ↦ ?_⟩
  rw [dist_eq_norm] at hx ⊢
  have hx₀_mem : x₀ ∈ Metric.closedBall (0 : X) (‖x₀‖ + 1) :=
    mem_closedBall_zero_iff.mpr (by linarith)
  have hx_mem : x ∈ Metric.closedBall (0 : X) (‖x₀‖ + 1) := by
    rw [mem_closedBall_zero_iff]
    have htri : ‖x‖ ≤ ‖x₀‖ + ‖x - x₀‖ := norm_le_insert' x x₀
    linarith [hx.trans_le (min_le_left _ _)]
  calc ‖F x - F x₀‖ ≤ L * ‖x - x₀‖ := hFlip x hx_mem x₀ hx₀_mem
    _ ≤ (L + 1) * ‖x - x₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (L + 1) * (ε / (L + 1)) :=
        mul_lt_mul_of_pos_left (hx.trans_le (min_le_right _ _)) (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

omit [CompleteSpace X] in
/-- Local Lipschitz continuity on closed balls implies global Lipschitz continuity of the radial
truncation `truncateLipschitz F R` for `R ≥ 0`. -/
theorem exists_lipschitz_truncateLipschitz {F : X → X}
    (hF : ∀ r : ℝ, 0 ≤ r → ∃ L : ℝ, 0 ≤ L ∧
      ∀ x ∈ Metric.closedBall (0 : X) r, ∀ y ∈ Metric.closedBall (0 : X) r,
        ‖F x - F y‖ ≤ L * ‖x - y‖)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ L' ≥ 0, ∀ x y : X, ‖truncateLipschitz F R x - truncateLipschitz F R y‖ ≤ L' * ‖x - y‖ := by
  obtain ⟨L, hL, hFR⟩ := hF R hR
  exact ⟨2 * L, by positivity, norm_truncateLipschitz_sub_le hR hL hFR⟩

private lemma isSemilinearMildSolutionOn_of_truncated_mem {S : StronglyContinuousSemigroup X}
    {F : X → X} {u₀ : X} {T R : ℝ} (hT : 0 ≤ T)
    (hTR : ∃ L' ≥ 0,
      ∀ x y : X, ‖truncateLipschitz F R x - truncateLipschitz F R y‖ ≤ L' * ‖x - y‖)
    (hmem : ∀ t ∈ Set.Icc 0 T,
      semilinearMildFlow S (truncateLipschitz F R) hTR t u₀ ∈ Metric.closedBall 0 R) :
    FractionalEvolution.IsSemilinearMildSolutionOn S F u₀ T
      (fun t ↦ semilinearMildFlow S (truncateLipschitz F R) hTR t u₀) := by
  have hsol := isSemilinearMildSolutionOn_semilinearMildFlow S (truncateLipschitz F R) hTR u₀ hT
  rw [FractionalEvolution.isSemilinearMildSolutionOn_iff]
  refine ⟨hsol.continuousOn, fun t ht ↦ ?_⟩
  rw [hsol.eq_integral ht]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs
  have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  rw [truncateLipschitz_eq_of_norm_le F (mem_closedBall_zero_iff.mp (hmem s hsT))]

/-- **Global mild well-posedness from an a priori bound**: if `F : X → X` is locally Lipschitz on
closed balls, and for a given initial datum `u₀ : X` there exists `B : ℝ → ℝ` (`0 ≤ B T`) such
that every truncated flow `semilinearMildFlow S (truncateLipschitz F R) ... · u₀` with `R ≥ B T`
remains in `Metric.closedBall 0 (B T)` on `[0, T]`, then `F` admits a unique global mild solution
on `[0, ∞)`. -/
theorem exists_global_semilinearMildSolution_of_bounded
    (S : StronglyContinuousSemigroup X) {F : X → X}
    (hF : ∀ r : ℝ, 0 ≤ r → ∃ L : ℝ, 0 ≤ L ∧
      ∀ x ∈ Metric.closedBall (0 : X) r, ∀ y ∈ Metric.closedBall (0 : X) r,
        ‖F x - F y‖ ≤ L * ‖x - y‖)
    (u₀ : X) (B : ℝ → ℝ)
    (hbound : ∀ T : ℝ, 0 ≤ T → 0 ≤ B T ∧
      ∀ R : ℝ, B T ≤ R → ∀ hTR : ∃ L' ≥ 0,
        ∀ x y : X, ‖truncateLipschitz F R x - truncateLipschitz F R y‖ ≤ L' * ‖x - y‖,
        ∀ t ∈ Set.Icc 0 T,
          semilinearMildFlow S (truncateLipschitz F R) hTR t u₀ ∈ Metric.closedBall 0 (B T)) :
    ∃ u : ℝ → X,
      (∀ T : ℝ, 0 ≤ T → FractionalEvolution.IsSemilinearMildSolutionOn S F u₀ T u) ∧
      ∀ T : ℝ, 0 ≤ T → ∀ v : ℝ → X,
        FractionalEvolution.IsSemilinearMildSolutionOn S F u₀ T v → Set.EqOn v u (Set.Icc 0 T) := by
  have hF_norm := locallyLipschitz_norm_of_closedBall hF
  let u : ℝ → X := fun t ↦
    if ht : 0 ≤ t then
      semilinearMildFlow S (truncateLipschitz F (B t))
        (exists_lipschitz_truncateLipschitz hF (hbound t ht).1) t u₀
    else u₀
  have hsol_T : ∀ T : ℝ, 0 ≤ T → FractionalEvolution.IsSemilinearMildSolutionOn S F u₀ T u := by
    intro T hT
    obtain ⟨hBT, hbd⟩ := hbound T hT
    let hTR := exists_lipschitz_truncateLipschitz hF hBT
    have hu_T := isSemilinearMildSolutionOn_of_truncated_mem hT hTR (hbd (B T) le_rfl hTR)
    refine hu_T.congr fun t ht ↦ ?_
    dsimp only [u]
    rw [dite_eq_left ht.1]
    obtain ⟨hBt, hbdt⟩ := hbound t ht.1
    let hTt := exists_lipschitz_truncateLipschitz hF hBt
    have hu_t := isSemilinearMildSolutionOn_of_truncated_mem ht.1 hTt (hbdt (B t) le_rfl hTt)
    exact FractionalEvolution.unique_semilinear_mild_solution ht.1 hF_norm (hu_T.mono ht.2) hu_t
      (right_mem_Icc.mpr ht.1)
  refine ⟨u, hsol_T, fun T hT v hv ↦
    FractionalEvolution.unique_semilinear_mild_solution hT hF_norm hv (hsol_T T hT)⟩

section LocalBoundedFlow

variable (S : StronglyContinuousSemigroup X) (F : X → X)
variable (hF : ∀ r : ℝ, 0 ≤ r → ∃ L : ℝ, 0 ≤ L ∧
  ∀ x ∈ Metric.closedBall (0 : X) r, ∀ y ∈ Metric.closedBall (0 : X) r,
    ‖F x - F y‖ ≤ L * ‖x - y‖)
variable (hB : ∀ r T : ℝ, 0 ≤ r → 0 ≤ T → ∃ B : ℝ, 0 ≤ B ∧
  ∀ R : ℝ, B ≤ R → ∀ hTR : ∃ L' ≥ 0,
    ∀ x y : X, ‖truncateLipschitz F R x - truncateLipschitz F R y‖ ≤ L' * ‖x - y‖,
    ∀ u₀ : X, ‖u₀‖ ≤ r → ∀ t ∈ Set.Icc 0 T,
      semilinearMildFlow S (truncateLipschitz F R) hTR t u₀ ∈ Metric.closedBall 0 B)

/-- Global semiflow for a locally Lipschitz nonlinearity `F` satisfying uniform a priori closed-ball
bounds on truncated trajectories: equals the unique global mild solution for `t ≥ 0` and stays at
`u₀` for `t ≤ 0`. -/
def semilinearLocalBoundedFlow (t : ℝ) (u₀ : X) : X :=
  if ht : 0 ≤ t then
    semilinearMildFlow S
      (truncateLipschitz F (hB ‖u₀‖ t (norm_nonneg u₀) ht).choose)
      (exists_lipschitz_truncateLipschitz hF
        (hB ‖u₀‖ t (norm_nonneg u₀) ht).choose_spec.1)
      t u₀
  else u₀

/-- Definitional unfolding of `semilinearLocalBoundedFlow`. -/
theorem semilinearLocalBoundedFlow_def (t : ℝ) (u₀ : X) :
    semilinearLocalBoundedFlow S F hF hB t u₀ =
      if ht : 0 ≤ t then
        semilinearMildFlow S
          (truncateLipschitz F (hB ‖u₀‖ t (norm_nonneg u₀) ht).choose)
          (exists_lipschitz_truncateLipschitz hF
            (hB ‖u₀‖ t (norm_nonneg u₀) ht).choose_spec.1)
          t u₀
      else u₀ := by
  rw [semilinearLocalBoundedFlow]

/-- For nonpositive times `t ≤ 0`, `semilinearLocalBoundedFlow` evaluates to `u₀`. -/
theorem semilinearLocalBoundedFlow_of_nonpos {t : ℝ} (ht : t ≤ 0) (u₀ : X) :
    semilinearLocalBoundedFlow S F hF hB t u₀ = u₀ := by
  rw [semilinearLocalBoundedFlow_def]
  split_ifs with h0
  · have htz : t = 0 := le_antisymm ht h0
    subst htz
    exact semilinearMildFlow_zero _ _ _ u₀
  · rfl

/-- At time `t = 0`, `semilinearLocalBoundedFlow` acts as the identity. -/
@[simp, grind =]
theorem semilinearLocalBoundedFlow_zero (u₀ : X) :
    semilinearLocalBoundedFlow S F hF hB 0 u₀ = u₀ :=
  semilinearLocalBoundedFlow_of_nonpos S F hF hB le_rfl u₀

/-- Every trajectory of `semilinearLocalBoundedFlow` is a semilinear mild solution on `[0, T]`
for every `T ≥ 0`. -/
theorem isSemilinearMildSolutionOn_semilinearLocalBoundedFlow (u₀ : X) {T : ℝ} (hT : 0 ≤ T) :
    FractionalEvolution.IsSemilinearMildSolutionOn S F u₀ T
      (fun t ↦ semilinearLocalBoundedFlow S F hF hB t u₀) := by
  let B₀ : ℝ → ℝ := fun t ↦ (hB ‖u₀‖ (max t 0) (norm_nonneg u₀) (le_max_right t 0)).choose
  have hbound : ∀ T' : ℝ, 0 ≤ T' → 0 ≤ B₀ T' ∧
      ∀ R : ℝ, B₀ T' ≤ R → ∀ hTR : ∃ L' ≥ 0,
        ∀ x y : X, ‖truncateLipschitz F R x - truncateLipschitz F R y‖ ≤ L' * ‖x - y‖,
        ∀ t ∈ Set.Icc 0 T',
          semilinearMildFlow S (truncateLipschitz F R) hTR t u₀ ∈ Metric.closedBall 0 (B₀ T') := by
    intro T' hT'
    have hsp := (hB ‖u₀‖ (max T' 0) (norm_nonneg u₀) (le_max_right T' 0)).choose_spec
    refine ⟨hsp.1, fun R hR hTR t ht ↦ hsp.2 R hR hTR u₀ le_rfl t ?_⟩
    simpa only [max_eq_left hT'] using ht
  obtain ⟨u, hu_sol, hu_uniq⟩ := exists_global_semilinearMildSolution_of_bounded S hF u₀ B₀ hbound
  refine (hu_sol T hT).congr fun t ht ↦ ?_
  rw [semilinearLocalBoundedFlow_def, dite_eq_left ht.1]
  have hsp := (hB ‖u₀‖ t (norm_nonneg u₀) ht.1).choose_spec
  let hTR := exists_lipschitz_truncateLipschitz hF hsp.1
  have hv_sol := isSemilinearMildSolutionOn_of_truncated_mem ht.1 hTR (hsp.2 _ le_rfl hTR u₀ le_rfl)
  exact (hu_uniq t ht.1 _ hv_sol (right_mem_Icc.mpr ht.1)).symm

/-- Every trajectory of `semilinearLocalBoundedFlow` is continuous in time on `[0, ∞)`. -/
theorem continuousOn_semilinearLocalBoundedFlow_time (u₀ : X) :
    ContinuousOn (fun t ↦ semilinearLocalBoundedFlow S F hF hB t u₀) (Set.Ici 0) :=
  continuousOn_Ici_of_forall_Icc fun _ hT ↦
    (isSemilinearMildSolutionOn_semilinearLocalBoundedFlow S F hF hB u₀ hT).continuousOn

/-- Cocycle identity for `semilinearLocalBoundedFlow` at nonnegative times `0 ≤ s`, `0 ≤ t`. -/
theorem semilinearLocalBoundedFlow_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (u₀ : X) :
    semilinearLocalBoundedFlow S F hF hB (s + t) u₀ =
      semilinearLocalBoundedFlow S F hF hB s
        (semilinearLocalBoundedFlow S F hF hB t u₀) := by
  let u : ℝ → X := fun r ↦ semilinearLocalBoundedFlow S F hF hB r u₀
  have hu_cont : ContinuousOn u (Ici 0) :=
    continuousOn_semilinearLocalBoundedFlow_time S F hF hB u₀
  have hFu_cont : ContinuousOn (F ∘ u) (Ici 0) :=
    (continuous_of_locallyLipschitz hF).comp_continuousOn hu_cont
  have hsol_ts := isSemilinearMildSolutionOn_semilinearLocalBoundedFlow S F hF hB u₀
    (add_nonneg ht hs)
  have hshift_sol : FractionalEvolution.IsSemilinearMildSolutionOn S F (u t) s
      (fun r ↦ u (t + r)) := by
    rw [FractionalEvolution.isSemilinearMildSolutionOn_iff]
    refine ⟨hu_cont.comp (continuous_const.add continuous_id).continuousOn
      fun r hr ↦ add_nonneg ht hr.1, fun r hr ↦ ?_⟩
    have hut : u t = S.duhamelFlow (F ∘ u) u₀ t :=
      hsol_ts.eqOn_duhamel ⟨ht, le_add_of_nonneg_right hs⟩
    have hutr : u (t + r) = S.duhamelFlow (F ∘ u) u₀ (t + r) :=
      hsol_ts.eqOn_duhamel ⟨add_nonneg ht hr.1, by linarith [hr.2]⟩
    rw [hutr, S.duhamel_add_right hFu_cont u₀ ht hr.1, ← hut, intervalIntegral.integral_of_le hr.1]
    rfl
  rw [add_comm s t]
  exact FractionalEvolution.unique_semilinear_mild_solution hs
    (locallyLipschitz_norm_of_closedBall hF) hshift_sol
    (isSemilinearMildSolutionOn_semilinearLocalBoundedFlow S F hF hB (u t) hs)
    (right_mem_Icc.mpr hs)

/-- Continuous dependence of `semilinearLocalBoundedFlow S F hF hB t` on the initial state at
every nonnegative time `t ≥ 0`. -/
theorem continuous_semilinearLocalBoundedFlow {t : ℝ} (ht : 0 ≤ t) :
    Continuous (semilinearLocalBoundedFlow S F hF hB t) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  let r : ℝ := ‖u₀‖ + 1
  obtain ⟨B, hB0, hB_bd⟩ := hB r t (by positivity) ht
  let hTR := exists_lipschitz_truncateLipschitz hF hB0
  have htrunc_cont : Continuous (fun v₀ : X ↦
      semilinearMildFlow S (truncateLipschitz F B) hTR t v₀) :=
    (isContinuousSemigroup_semilinearMildFlow S (truncateLipschitz F B) hTR).continuous_map ht
  have hev : (fun v₀ ↦ semilinearLocalBoundedFlow S F hF hB t v₀) =ᶠ[𝓝 u₀]
      fun v₀ ↦ semilinearMildFlow S (truncateLipschitz F B) hTR t v₀ := by
    filter_upwards [Metric.ball_mem_nhds u₀ one_pos] with v₀ hv₀
    rw [Metric.mem_ball, dist_eq_norm] at hv₀
    have hv₀_le : ‖v₀‖ ≤ r := by
      have htri : ‖v₀‖ ≤ ‖u₀‖ + ‖v₀ - u₀‖ := norm_le_insert' v₀ u₀
      dsimp only [r]; linarith
    have hsol1 := isSemilinearMildSolutionOn_semilinearLocalBoundedFlow S F hF hB v₀ ht
    have hsol2 := isSemilinearMildSolutionOn_of_truncated_mem ht hTR
      (hB_bd B le_rfl hTR v₀ hv₀_le)
    exact FractionalEvolution.unique_semilinear_mild_solution ht
      (locallyLipschitz_norm_of_closedBall hF) hsol1 hsol2 (right_mem_Icc.mpr ht)
  exact (htrunc_cont.continuousAt (x := u₀)).congr_of_eventuallyEq hev

/-- Under uniform a priori bounds on truncated trajectories, `semilinearLocalBoundedFlow` is a
continuous dynamical semigroup in `PaperLib.Dynamics.Semigroup.IsContinuousSemigroup`. -/
theorem isContinuousSemigroup_semilinearLocalBoundedFlow :
    PaperLib.Dynamics.Semigroup.IsContinuousSemigroup (semilinearLocalBoundedFlow S F hF hB) :=
  ⟨semilinearLocalBoundedFlow_zero S F hF hB,
    fun _ _ ht hs u₀ ↦ semilinearLocalBoundedFlow_add S F hF hB ht hs u₀,
    fun _ ht ↦ continuous_semilinearLocalBoundedFlow S F hF hB ht⟩

end LocalBoundedFlow

/-- **Existence of a global continuous dynamical semiflow from a priori bounds**: if `F : X → X`
is locally Lipschitz on closed balls and for every initial radius `r ≥ 0` and horizon `T ≥ 0`
all truncated mild trajectories starting in `closedBall 0 r` satisfy a uniform closed-ball bound
`B r T`, then the unique global mild solutions assemble into a continuous dynamical semigroup
`S_nl` solving `IsSemilinearMildSolutionOn S F u₀ T (fun t ↦ S_nl t u₀)` for all `u₀ : X` and
`T ≥ 0`. -/
theorem isContinuousSemigroup_of_apriori_bound (S : StronglyContinuousSemigroup X) {F : X → X}
    (hF : ∀ r : ℝ, 0 ≤ r → ∃ L : ℝ, 0 ≤ L ∧
      ∀ x ∈ Metric.closedBall (0 : X) r, ∀ y ∈ Metric.closedBall (0 : X) r,
        ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hB : ∀ r T : ℝ, 0 ≤ r → 0 ≤ T → ∃ B : ℝ, 0 ≤ B ∧
      ∀ R : ℝ, B ≤ R → ∀ hTR : ∃ L' ≥ 0,
        ∀ x y : X, ‖truncateLipschitz F R x - truncateLipschitz F R y‖ ≤ L' * ‖x - y‖,
        ∀ u₀ : X, ‖u₀‖ ≤ r → ∀ t ∈ Set.Icc 0 T,
          semilinearMildFlow S (truncateLipschitz F R) hTR t u₀ ∈ Metric.closedBall 0 B) :
    ∃ S_nl : ℝ → X → X,
      PaperLib.Dynamics.Semigroup.IsContinuousSemigroup S_nl ∧
      (∀ (t : ℝ) (u₀ : X), t ≤ 0 → S_nl t u₀ = u₀) ∧
      ∀ (u₀ : X) (T : ℝ), 0 ≤ T →
        FractionalEvolution.IsSemilinearMildSolutionOn S F u₀ T (fun t ↦ S_nl t u₀) :=
  ⟨semilinearLocalBoundedFlow S F hF hB,
    isContinuousSemigroup_semilinearLocalBoundedFlow S F hF hB,
    fun _ u₀ ht ↦ semilinearLocalBoundedFlow_of_nonpos S F hF hB ht u₀,
    fun u₀ _ hT ↦ isSemilinearMildSolutionOn_semilinearLocalBoundedFlow S F hF hB u₀ hT⟩

end LocallyLipschitzApriori

/-! ### 5. Concrete positive and negative witnesses on `ℝ` -/

section Witnesses

/-- Positive witness on `ℝ`: for the identity semigroup and globally Lipschitz linear drift
`F(x) = -x` with initial state `u₀ = 1`, `semilinearMildFlow` recovers `Real.exp (-t)` for all
`t ≥ 0`. -/
theorem semilinearMildFlow_id_neg_one
    (hF : ∃ L ≥ 0, ∀ x y : ℝ, ‖(-x) - (-y)‖ ≤ L * ‖x - y‖)
    {t : ℝ} (ht : 0 ≤ t) :
    semilinearMildFlow (StronglyContinuousSemigroup.id ℝ) (fun x : ℝ ↦ -x) hF t 1 =
      Real.exp (-t) := by
  have hid : ∀ r : ℝ, (StronglyContinuousSemigroup.id ℝ).realOperator r =
      ContinuousLinearMap.id ℝ ℝ := fun r ↦ by
    rw [StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.id_apply]
  have hsol : FractionalEvolution.IsSemilinearMildSolutionOn
      (StronglyContinuousSemigroup.id ℝ) (fun x : ℝ ↦ -x) 1 t (fun s ↦ Real.exp (-s)) := by
    rw [FractionalEvolution.isSemilinearMildSolutionOn_iff]
    refine ⟨(Real.continuous_exp.comp continuous_neg).continuousOn, fun r hr ↦ ?_⟩
    simp only [hid, ContinuousLinearMap.id_apply]
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) r,
        HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-s)) s := fun s _ ↦
      ((hasDerivAt_id s).neg.exp).congr_deriv (by simp only [Pi.neg_apply, id_eq]; ring)
    have hcont : ContinuousOn (fun s : ℝ ↦ -Real.exp (-s)) (uIcc 0 r) :=
      (Real.continuous_exp.comp continuous_neg).neg.continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
      neg_zero, Real.exp_zero]
    ring
  exact semilinearMildFlow_eq_of_isSemilinearMildSolutionOn hF hsol (right_mem_Icc.mpr ht)

/-- Non-globally-Lipschitz positive witness on `ℝ`: the cubic dissipating drift `F(x) = -x ^ 3`
(which is locally Lipschitz on closed balls, not globally Lipschitz on `ℝ`) generates a global
continuous dynamical semigroup solving `IsSemilinearMildSolutionOn` on `[0, T]` for every `T ≥ 0`
and initial datum `u₀ : ℝ`, via `isContinuousSemigroup_of_apriori_bound`. -/
theorem exists_isContinuousSemigroup_neg_cube :
    ∃ S_nl : ℝ → ℝ → ℝ,
      PaperLib.Dynamics.Semigroup.IsContinuousSemigroup S_nl ∧
      (∀ (t u₀ : ℝ), t ≤ 0 → S_nl t u₀ = u₀) ∧
      (∀ (u₀ T : ℝ), 0 ≤ T →
        FractionalEvolution.IsSemilinearMildSolutionOn
          (StronglyContinuousSemigroup.id ℝ) (fun x : ℝ ↦ -x ^ 3) u₀ T (fun t ↦ S_nl t u₀)) := by
  let F : ℝ → ℝ := fun x ↦ -x ^ 3
  have hF : ∀ r : ℝ, 0 ≤ r → ∃ L : ℝ, 0 ≤ L ∧
      ∀ x ∈ Metric.closedBall (0 : ℝ) r, ∀ y ∈ Metric.closedBall (0 : ℝ) r,
        ‖F x - F y‖ ≤ L * ‖x - y‖ := fun r hr ↦ by
    refine ⟨3 * r ^ 2, by positivity, fun x hx y hy ↦ ?_⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hx hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      show F x - F y = -(x ^ 2 + x * y + y ^ 2) * (x - y) by dsimp only [F]; ring, abs_mul,
      abs_neg]
    have htri : |x ^ 2 + x * y + y ^ 2| ≤ 3 * r ^ 2 := by
      have h1 : |x * y| ≤ r ^ 2 := by
        rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y]
      have h2 : |x ^ 2| ≤ r ^ 2 := by rw [abs_pow]; nlinarith [abs_nonneg x]
      have h3 : |y ^ 2| ≤ r ^ 2 := by rw [abs_pow]; nlinarith [abs_nonneg y]
      have ha := (abs_add_le (x ^ 2 + x * y) (y ^ 2)).trans (add_le_add (abs_add_le _ _) le_rfl)
      linarith
    exact mul_le_mul_of_nonneg_right htri (abs_nonneg _)
  have hB : ∀ r T : ℝ, 0 ≤ r → 0 ≤ T → ∃ B : ℝ, 0 ≤ B ∧
      ∀ R : ℝ, B ≤ R → ∀ hTR : ∃ L' ≥ 0,
        ∀ x y : ℝ, ‖truncateLipschitz F R x - truncateLipschitz F R y‖ ≤ L' * ‖x - y‖,
        ∀ u₀ : ℝ, ‖u₀‖ ≤ r → ∀ t ∈ Set.Icc 0 T,
          semilinearMildFlow (StronglyContinuousSemigroup.id ℝ)
            (truncateLipschitz F R) hTR t u₀ ∈ Metric.closedBall 0 B := by
    intro r T hr hT
    refine ⟨r, hr, fun R hR hTR u₀ hu₀ t ht ↦ ?_⟩
    have hid_eq : StronglyContinuousSemigroup.id ℝ = StronglyContinuousSemigroup.ofBounded 0 :=
      (StronglyContinuousSemigroup.eq_id_of_generator_eq_zero (X := ℝ)
        (by rw [StronglyContinuousSemigroup.ofBounded_generator]; rfl)).symm
    let u : ℝ → ℝ := fun s ↦
      semilinearMildFlow (StronglyContinuousSemigroup.ofBounded 0) (truncateLipschitz F R) hTR s u₀
    have hR0 : 0 ≤ R := hr.trans hR
    have hderiv : ∀ s ∈ Icc 0 T, HasDerivWithinAt u (truncateLipschitz F R (u s)) (Ici 0) s :=
      fun s hs ↦ by
        simpa only [zero_apply, zero_add] using
          hasDerivWithinAt_semilinearMildFlow_ofBounded (0 : ℝ →L[ℝ] ℝ) hTR u₀ hs.1
    have hsq_anti : AntitoneOn (fun s ↦ (u s) ^ 2) (Icc 0 T) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
        ((continuousOn_semilinearMildFlow_time _ _ hTR u₀).mono Icc_subset_Ici_self |>.pow 2)
        (f' := fun s ↦ 2 * u s * truncateLipschitz F R (u s)) ?_ ?_
      · intro s hs
        rw [interior_Icc] at hs
        exact (((hderiv s (Ioo_subset_Icc_self hs)).pow 2).congr_deriv (by ring)).mono
          (interior_subset.trans Icc_subset_Ici_self)
      · intro s hs
        rw [interior_Icc] at hs
        rw [truncateLipschitz_def, radialRetract_def]
        split_ifs with hle
        · dsimp only [F]
          nlinarith [sq_nonneg (u s)]
        · have hpos : 0 < ‖u s‖ := lt_of_le_of_lt hR0 (not_le.mp hle)
          have hdiv_nn : 0 ≤ R / ‖u s‖ := div_nonneg hR0 hpos.le
          dsimp only [F]
          have hfac : 2 * u s * -(((R / ‖u s‖) • u s) ^ 3) =
              -2 * (R / ‖u s‖) ^ 3 * (u s ^ 2) ^ 2 := by
            rw [smul_eq_mul]; ring
          rw [hfac]
          nlinarith [pow_nonneg hdiv_nn 3, sq_nonneg (u s ^ 2)]
    have hle := hsq_anti (left_mem_Icc.mpr hT) ht ht.1
    dsimp only at hle
    have hu_sq : (u t) ^ 2 ≤ r ^ 2 := by
      have hu0 : u 0 = u₀ := semilinearMildFlow_zero _ _ hTR u₀
      rw [hu0] at hle
      rw [Real.norm_eq_abs] at hu₀
      exact hle.trans (sq_le_sq.mpr (by rw [abs_of_nonneg hr]; exact hu₀))
    have hu_abs : |u t| ≤ r := by
      rw [← abs_of_nonneg hr]
      exact sq_le_sq.mp hu_sq
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    simpa only [u, ← hid_eq] using hu_abs
  exact isContinuousSemigroup_of_apriori_bound (StronglyContinuousSemigroup.id ℝ) hF hB

/-- Negative sharpness witness on `ℝ`: the locally Lipschitz superlinear nonlinearity `F(x) = x ^ 2`
with initial value `u₀ = 1` blows up before `t = 1` and admits no semilinear mild solution on
`[0, 1]`. -/
theorem not_exists_isSemilinearMildSolutionOn_sq_one :
    ¬ ∃ u : ℝ → ℝ, FractionalEvolution.IsSemilinearMildSolutionOn
      (StronglyContinuousSemigroup.id ℝ) (fun x : ℝ ↦ x ^ 2) 1 1 u := by
  rintro ⟨u, hu⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.continuousOn
  let M : ℝ := max C 0 + 2
  have hM_ge : 2 ≤ M := by dsimp only [M]; linarith [le_max_right C 0]
  let T : ℝ := 1 - 1 / M
  have h1T_pos : 0 < 1 / M := div_pos one_pos (by linarith)
  have h1T_le : 1 / M ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one two_pos hM_ge
  have hT_nn : 0 ≤ T := by dsimp only [T]; linarith
  have hT_lt : T < 1 := by dsimp only [T]; linarith
  have hid : ∀ r : ℝ, (StronglyContinuousSemigroup.id ℝ).realOperator r =
      ContinuousLinearMap.id ℝ ℝ := fun r ↦ by
    rw [StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.id_apply]
  have hv : FractionalEvolution.IsSemilinearMildSolutionOn
      (StronglyContinuousSemigroup.id ℝ) (fun x : ℝ ↦ x ^ 2) 1 T (fun s ↦ (1 - s)⁻¹) := by
    rw [FractionalEvolution.isSemilinearMildSolutionOn_iff]
    refine ⟨fun s hs ↦ ((continuousAt_const.sub continuousAt_id).inv₀
        (by simp only [Pi.sub_apply, id_eq]; linarith [hs.2, hT_lt])).continuousWithinAt,
      fun t ht ↦ ?_⟩
    simp only [hid, ContinuousLinearMap.id_apply]
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun r : ℝ ↦ (1 - r)⁻¹) (((1 - s)⁻¹) ^ 2) s := fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs
      have hne : 1 - s ≠ 0 := by linarith [hs.2, ht.2, hT_lt]
      refine (((hasDerivAt_id s).const_sub (1 : ℝ)).inv hne).congr_deriv ?_
      simp only [id_eq]; field_simp [hne]
    have hcont : ContinuousOn (fun s : ℝ ↦ ((1 - s)⁻¹) ^ 2) (uIcc 0 t) := by
      rw [uIcc_of_le ht.1]
      exact fun s hs ↦ (((continuousAt_const.sub continuousAt_id).inv₀
        (by simp only [Pi.sub_apply, id_eq]; linarith [hs.2, ht.2, hT_lt])).pow
          2).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    norm_num
  have hF_loc : ∀ r : ℝ, 0 ≤ r → ∃ L : ℝ, 0 ≤ L ∧
      ∀ x y : ℝ, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖x ^ 2 - y ^ 2‖ ≤ L * ‖x - y‖ := fun r hr ↦ by
    refine ⟨2 * r, by positivity, fun x y hx hy ↦ ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      show x ^ 2 - y ^ 2 = (x + y) * (x - y) by ring, abs_mul]
    rw [Real.norm_eq_abs] at hx hy
    have hxy : |x + y| ≤ 2 * r := (abs_add_le x y).trans (by linarith)
    exact mul_le_mul_of_nonneg_right hxy (abs_nonneg _)
  have heq := FractionalEvolution.unique_semilinear_mild_solution hT_nn hF_loc
    (hu.mono hT_lt.le) hv (right_mem_Icc.mpr hT_nn)
  have hval : (1 - T)⁻¹ = M := by
    dsimp only [T]
    rw [sub_sub_cancel, one_div, inv_inv]
  have hbd := hC T ⟨hT_nn, hT_lt.le⟩
  rw [heq, hval, Real.norm_eq_abs, abs_of_pos (by linarith)] at hbd
  dsimp only [M] at hbd
  linarith [le_max_left C 0]

end Witnesses

end TauCeti.Semigroups

end
