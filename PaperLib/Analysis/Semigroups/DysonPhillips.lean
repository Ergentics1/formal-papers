module

public import PaperLib.Analysis.Semigroups.Duhamel
public import TauCeti.Analysis.Semigroups.Generation.BoundedPerturbation
public import TauCeti.Analysis.Semigroups.Group.Generator
public import TauCeti.Analysis.Semigroups.Resolvent.Identity

import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Semigroups.Generator.Neg
import TauCeti.Analysis.Semigroups.Group.InverseSemigroups

/-!
# Dyson–Phillips Perturbation Series, Cone Invariance, and Group Perturbations

For a strongly continuous semigroup `S₀` on a real Banach space `X` with generator `A` and a
bounded perturbation `H : X →L[ℝ] X`, this module constructs the Dyson–Phillips iterated
strong-integral operators `S₀.dysonPhillipsTerm H n t : X →L[ℝ] X` via `X`-valued Bochner
integrals (avoiding operator-space integration for merely strongly continuous semigroups), proves
their continuity on `[0, ∞)` and factorial operator-norm bounds, establishes operator-norm
convergence `∑' n, S₀.dysonPhillipsTerm H n t = S.realOperator t` whenever `S` has generator
`H + A` together with the Hille–Phillips truncation remainder estimates (and sharpness of the
`‖x‖` factor), proves Hahn–Banach preservation of closed convex cones and closed submodules under
Bochner integrals and Dyson–Phillips series, constructs bounded perturbations of `C₀`-groups
`U.perturb H` with two-sided growth bounds, and records spectral-shift resolvent identities.

## Main declarations

* `StronglyContinuousSemigroup.dysonPhillipsTerm`, `continuousOn_dysonPhillipsTerm_apply`,
  `StronglyContinuousSemigroup.norm_dysonPhillipsTerm_le`,
  `ContractionSemigroup.norm_dysonPhillipsTerm_le`: recursive strong Bochner-integral
  Dyson–Phillips terms, continuity on `[0, ∞)`, and factorial operator-norm bounds.
* `StronglyContinuousSemigroup.summable_dysonPhillipsTerm`,
  `StronglyContinuousSemigroup.hasSum_dysonPhillipsTerm_of_generator_eq_vadd`,
  `StronglyContinuousSemigroup.realOperator_eq_tsum_dysonPhillipsTerm`,
  `StronglyContinuousSemigroup.norm_realOperator_sub_sum_dysonPhillipsTerm_le`,
  `ContractionSemigroup.norm_realOperator_sub_sum_dysonPhillipsTerm_le`,
  `ContractionSemigroup.norm_realOperator_apply_sub_sum_dysonPhillipsTerm_le`: operator-norm
  series convergence and Hille–Phillips truncation remainder bounds.
* `MeasureTheory.mem_closed_convexCone_of_integrable`,
  `StronglyContinuousSemigroup.dysonPhillipsTerm_mapsTo_closed_convexCone`,
  `StronglyContinuousSemigroup.mapsTo_closed_convexCone_of_generator_eq_vadd`,
  `StronglyContinuousSemigroup.dysonPhillipsTerm_mapsTo_closed_submodule`,
  `StronglyContinuousSemigroup.mapsTo_closed_submodule_of_generator_eq_vadd`: closed convex cone
  and closed subspace invariance under Bochner integrals and Dyson–Phillips sums.
* `StronglyContinuousGroup.exists_generator_eq_vadd`, `StronglyContinuousGroup.perturb`,
  `StronglyContinuousGroup.HasGrowthBound.perturb`,
  `StronglyContinuousGroup.perturb_hasGrowthBound_of_norm_le_one`,
  `StronglyContinuousGroup.norm_perturb_le_exp_of_norm_le_one`: bounded perturbation theorem and
  two-sided growth bounds for `C₀`-groups.
* `StronglyContinuousSemigroup.generator_expShift_resolvent_eq`,
  `StronglyContinuousSemigroup.resolvent_expShift_eq`,
  `StronglyContinuousSemigroup.resolventFun_expShift_eq`: exponential-shift resolvent identities.
* `OperatorSemigroup.dysonPhillipsTerm_id_eq`,
  `OperatorSemigroup.not_norm_realOperator_apply_sub_sum_dysonPhillipsTerm_le_without_norm`:
  exact factorial witness on `ℝ` and concrete sharpness counterexample omitting `‖x‖`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology

open TauCeti.Semigroups

private lemma setIntegral_pow_Ioc (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in Ioc (0 : ℝ) t, s ^ n = t ^ (n + 1) / (n + 1 : ℝ) := by
  have hne : (n + 1 : ℝ) ≠ 0 := Nat.cast_add_one_ne_zero n
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun r : ℝ ↦ r ^ (n + 1) / (n + 1 : ℝ)) (s ^ n) s := fun s _ ↦ by
    have hd := (hasDerivAt_pow (n + 1) s).div_const (n + 1 : ℝ)
    push_cast at hd; rwa [mul_div_cancel_left₀ _ hne] at hd
  have hiiv := (continuous_pow n).intervalIntegrable (μ := volume) (0 : ℝ) t
  rw [← intervalIntegral.integral_of_le ht, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    hiiv, zero_pow (Nat.succ_ne_zero n), zero_div, sub_zero]

private lemma hasSum_pow_div_factorial (u : ℝ) :
    HasSum (fun j : ℕ ↦ u ^ j / (j.factorial : ℝ)) (Real.exp u) := by
  refine (Real.exp_eq_exp_ℝ ▸ NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) u).congr_fun fun j ↦ ?_
  rw [smul_eq_mul, div_eq_inv_mul]

private lemma integrableOn_Ioc_of_continuousOn_Icc {X : Type*} [NormedAddCommGroup X]
    {φ : ℝ → X} (t : ℝ) (hφ : ContinuousOn φ (Icc 0 t)) : IntegrableOn φ (Ioc 0 t) volume :=
  (hφ.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

/-! ### 1. Dyson–Phillips iterated strong-integral terms and factorial bounds -/

section DysonPhillipsTerms

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma continuousOn_conv_step (S₀ : StronglyContinuousSemigroup X) (H : X →L[ℝ] X)
    {g : ℝ → X} (hg : ContinuousOn g (Ici 0)) (t : ℝ) :
    ContinuousOn (fun s ↦ S₀.realOperator (t - s) (H (g s))) (Icc 0 t) :=
  S₀.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
    ((H.continuous.comp_continuousOn hg).mono Icc_subset_Ici_self)

private lemma norm_setIntegral_conv_step_le (S₀ : StronglyContinuousSemigroup X)
    {ω M C : ℝ} (hb : S₀.HasGrowthBound ω M) (H : X →L[ℝ] X) {n : ℕ}
    {g : ℝ → X} (hg_cont : ContinuousOn g (Ici 0))
    (hg_bound : ∀ s : ℝ, 0 ≤ s → ‖g s‖ ≤ C * s ^ n / (n.factorial : ℝ) * Real.exp (ω * s))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖∫ s in Ioc 0 t, S₀.realOperator (t - s) (H (g s))‖ ≤
      M * ‖H‖ * C * t ^ (n + 1) / ((n + 1).factorial : ℝ) * Real.exp (ω * t) := by
  have hM0 : 0 ≤ M := zero_le_one.trans hb.one_le
  have hfn_int := integrableOn_Ioc_of_continuousOn_Icc t
    (continuousOn_conv_step S₀ H hg_cont t).norm
  let K : ℝ := M * ‖H‖ * C / (n.factorial : ℝ) * Real.exp (ω * t)
  have hrhs_int : IntegrableOn (fun s : ℝ ↦ K * s ^ n) (Ioc 0 t) volume :=
    integrableOn_Ioc_of_continuousOn_Icc t (continuousOn_const.mul (continuous_pow n).continuousOn)
  have hpt : ∀ s ∈ Ioc 0 t, ‖S₀.realOperator (t - s) (H (g s))‖ ≤ K * s ^ n := fun s hs ↦ by
    have hexp : Real.exp (ω * (t - s)) * Real.exp (ω * s) = Real.exp (ω * t) := by
      rw [← Real.exp_add]; congr 1; ring
    calc ‖S₀.realOperator (t - s) (H (g s))‖
        ≤ ‖S₀.realOperator (t - s)‖ * (‖H‖ * ‖g s‖) :=
          ((S₀.realOperator (t - s)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (H.le_opNorm _) (norm_nonneg _))
      _ ≤ (M * Real.exp (ω * (t - s))) *
            (‖H‖ * (C * s ^ n / (n.factorial : ℝ) * Real.exp (ω * s))) :=
          mul_le_mul (hb.bound (t - s) (sub_nonneg.mpr hs.2))
            (mul_le_mul_of_nonneg_left (hg_bound s hs.1.le) (norm_nonneg H))
            (by positivity) (by positivity)
      _ = M * ‖H‖ * C / (n.factorial : ℝ) *
            (Real.exp (ω * (t - s)) * Real.exp (ω * s)) * s ^ n := by ring
      _ = K * s ^ n := by rw [hexp]
  calc ‖∫ s in Ioc 0 t, S₀.realOperator (t - s) (H (g s))‖
      ≤ ∫ s in Ioc 0 t, ‖S₀.realOperator (t - s) (H (g s))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ s in Ioc 0 t, K * s ^ n := setIntegral_mono_on hfn_int hrhs_int measurableSet_Ioc hpt
    _ = K * (t ^ (n + 1) / (n + 1 : ℝ)) := by rw [integral_const_mul, setIntegral_pow_Ioc n ht]
    _ = M * ‖H‖ * C * t ^ (n + 1) / ((n + 1).factorial : ℝ) * Real.exp (ω * t) := by
        dsimp only [K]; rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        simp only [div_eq_mul_inv, mul_inv]; ring

private lemma norm_op_conv_step_le (S₀ : StronglyContinuousSemigroup X) {ω M : ℝ}
    (hb : S₀.HasGrowthBound ω M) (H : X →L[ℝ] X) {n : ℕ} {op : ℝ → X →L[ℝ] X}
    (hcont : ∀ x : X, ContinuousOn (fun s ↦ op s x) (Ici 0))
    (hbound : ∀ {s : ℝ}, 0 ≤ s →
      ‖op s‖ ≤ M ^ (n + 1) * ‖H‖ ^ n * s ^ n / (n.factorial : ℝ) * Real.exp (ω * s))
    {t : ℝ} (ht : 0 ≤ t) (x : X) :
    ‖∫ s in Ioc 0 t, S₀.realOperator (t - s) (H (op s x))‖ ≤
      M ^ (n + 2) * ‖H‖ ^ (n + 1) * t ^ (n + 1) / ((n + 1).factorial : ℝ) *
        Real.exp (ω * t) * ‖x‖ :=
  (norm_setIntegral_conv_step_le S₀ hb (C := M ^ (n + 1) * ‖H‖ ^ n * ‖x‖) H (hcont x)
    (fun s hs ↦ (((op s).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hbound hs) (norm_nonneg x))).trans_eq (by ring))
    ht).trans_eq (by ring)

private def dysonPhillipsAux (S₀ : StronglyContinuousSemigroup X) (H : X →L[ℝ] X) :
    ∀ n : ℕ, {op : ℝ → X →L[ℝ] X //
      (∀ x : X, ContinuousOn (fun t ↦ op t x) (Ici 0)) ∧
      (∀ {ω M : ℝ}, S₀.HasGrowthBound ω M → ∀ {t : ℝ}, 0 ≤ t →
        ‖op t‖ ≤ M ^ (n + 1) * ‖H‖ ^ n * t ^ n / (n.factorial : ℝ) * Real.exp (ω * t))}
  | 0 => ⟨fun t ↦ S₀.realOperator t, ⟨fun x ↦ S₀.realOperator_continuousOn_Ici x, fun hb _ ht ↦ by
      simpa only [zero_add, pow_one, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
        using hb.bound _ ht⟩⟩
  | n + 1 =>
    let prev := dysonPhillipsAux S₀ H n
    let ω₀ := S₀.existsGrowthBound.choose
    let M₀ := S₀.existsGrowthBound.choose_spec.choose
    let hb₀ : S₀.HasGrowthBound ω₀ M₀ := S₀.existsGrowthBound.choose_spec.choose_spec
    let nextOp : ℝ → X →L[ℝ] X := fun t ↦
      if ht : t ≤ 0 then 0
      else LinearMap.mkContinuous
        { toFun := fun x ↦ ∫ s in Ioc 0 t, S₀.realOperator (t - s) (H (prev.1 s x))
          map_add' := fun x y ↦ by
            have hx := integrableOn_Ioc_of_continuousOn_Icc t
              (continuousOn_conv_step S₀ H (prev.2.1 x) t)
            have hy := integrableOn_Ioc_of_continuousOn_Icc t
              (continuousOn_conv_step S₀ H (prev.2.1 y) t)
            simpa only [map_add] using integral_add hx hy
          map_smul' := fun c x ↦ by
            simp only [RingHom.id_apply, map_smul]
            exact integral_smul c fun s ↦ S₀.realOperator (t - s) (H (prev.1 s x)) }
        (M₀ ^ (n + 2) * ‖H‖ ^ (n + 1) * t ^ (n + 1) / ((n + 1).factorial : ℝ) * Real.exp (ω₀ * t))
        (norm_op_conv_step_le S₀ hb₀ H prev.2.1 (prev.2.2 hb₀) (not_le.mp ht).le)
    ⟨nextOp, ⟨fun x ↦ by
        refine (S₀.continuousOn_duhamel
          (H.continuous.comp_continuousOn (prev.2.1 x)) 0).congr fun t ht ↦ ?_
        rw [S₀.duhamel_apply, ContinuousLinearMap.map_zero, zero_add]
        dsimp only [nextOp]; split_ifs with hle
        · obtain rfl : t = 0 := le_antisymm hle ht; simp
        · rfl,
      fun {ω M} hb {t} ht ↦ by
        have hM : 0 ≤ M := zero_le_one.trans hb.one_le
        dsimp only [nextOp]; split_ifs with hle
        · rw [norm_zero]; positivity
        · exact ContinuousLinearMap.opNorm_le_bound _ (by positivity)
            (norm_op_conv_step_le S₀ hb H prev.2.1 (prev.2.2 hb) ht)⟩⟩

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

/-- The `n`-th **Dyson–Phillips iterated strong-integral operator** `S_n(t) : X →L[ℝ] X` associated
with `S₀` and `H`, defined by `n = 0 ↦ S₀.realOperator t`, `0` for `t ≤ 0` when `n ≥ 1`, and the
`X`-valued Bochner integral `∫ s in (0, t], S₀.realOperator (t - s) (H (S_n(s) x))` for `t > 0`. -/
def dysonPhillipsTerm (S₀ : StronglyContinuousSemigroup X) (H : X →L[ℝ] X)
    (n : ℕ) (t : ℝ) : X →L[ℝ] X := (dysonPhillipsAux S₀ H n).1 t

/-- Recursive pointwise characterization of `StronglyContinuousSemigroup.dysonPhillipsTerm`. -/
theorem dysonPhillipsTerm_def (S₀ : StronglyContinuousSemigroup X) (H : X →L[ℝ] X)
    (n : ℕ) (t : ℝ) (x : X) :
    S₀.dysonPhillipsTerm H n t x =
      match n with
      | 0 => S₀.realOperator t x
      | n + 1 => if t ≤ 0 then 0
          else ∫ s in Set.Ioc 0 t, S₀.realOperator (t - s) (H (S₀.dysonPhillipsTerm H n s x)) := by
  cases n with
  | zero => rfl
  | succ n => simp only [dysonPhillipsTerm, dysonPhillipsAux]; split_ifs <;> rfl

/-- At index `0`, the Dyson–Phillips term coincides with `S₀.realOperator t`. -/
@[simp, grind =]
theorem dysonPhillipsTerm_zero (S₀ : StronglyContinuousSemigroup X) (H : X →L[ℝ] X) (t : ℝ) :
    S₀.dysonPhillipsTerm H 0 t = S₀.realOperator t := by rw [dysonPhillipsTerm, dysonPhillipsAux]

/-- Pointwise evaluation of the zeroth Dyson–Phillips term. -/
theorem dysonPhillipsTerm_zero_apply (S₀ : StronglyContinuousSemigroup X) (H : X →L[ℝ] X)
    (t : ℝ) (x : X) : S₀.dysonPhillipsTerm H 0 t x = S₀.realOperator t x := by
  rw [dysonPhillipsTerm_zero]

/-- For nonpositive time `t ≤ 0`, all positive-index Dyson–Phillips terms vanish. -/
theorem dysonPhillipsTerm_succ_of_nonpos (S₀ : StronglyContinuousSemigroup X) (H : X →L[ℝ] X)
    (n : ℕ) {t : ℝ} (ht : t ≤ 0) : S₀.dysonPhillipsTerm H (n + 1) t = 0 := by
  rw [dysonPhillipsTerm, dysonPhillipsAux]; exact dite_eq_left ht

/-- At `t = 0`, every positive-index Dyson–Phillips term vanishes. -/
@[simp]
theorem dysonPhillipsTerm_succ_zero_right (S₀ : StronglyContinuousSemigroup X) (H : X →L[ℝ] X)
    (n : ℕ) : S₀.dysonPhillipsTerm H (n + 1) 0 = 0 :=
  S₀.dysonPhillipsTerm_succ_of_nonpos H n le_rfl

/-- At nonnegative time `0 ≤ t`, `(S₀.dysonPhillipsTerm H (n + 1) t) x` is the `X`-valued Bochner
integral of `s ↦ S₀.realOperator (t - s) (H (S₀.dysonPhillipsTerm H n s x))` over `(0, t]`. -/
theorem dysonPhillipsTerm_succ_apply (S₀ : StronglyContinuousSemigroup X) (H : X →L[ℝ] X)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    S₀.dysonPhillipsTerm H (n + 1) t x =
      ∫ s in Set.Ioc 0 t, S₀.realOperator (t - s) (H (S₀.dysonPhillipsTerm H n s x)) := by
  rw [dysonPhillipsTerm_def]; split_ifs with hle
  · obtain rfl : t = 0 := le_antisymm hle ht; simp
  · rfl

/-- Zero-initial-data Duhamel form of `dysonPhillipsTerm_succ_apply` for `0 ≤ t`. -/
theorem dysonPhillipsTerm_succ_apply_eq_duhamel (S₀ : StronglyContinuousSemigroup X)
    (H : X →L[ℝ] X) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    S₀.dysonPhillipsTerm H (n + 1) t x =
      S₀.duhamelFlow (fun s ↦ H (S₀.dysonPhillipsTerm H n s x)) 0 t := by
  rw [S₀.dysonPhillipsTerm_succ_apply H n ht x, S₀.duhamel_apply, ContinuousLinearMap.map_zero,
    zero_add]

/-- When the perturbation is zero, all positive-index Dyson–Phillips terms vanish identically. -/
@[simp]
theorem dysonPhillipsTerm_zero_perturbation_succ (S₀ : StronglyContinuousSemigroup X)
    (n : ℕ) (t : ℝ) : S₀.dysonPhillipsTerm 0 (n + 1) t = 0 := by
  rcases le_or_gt t 0 with ht | ht
  · exact S₀.dysonPhillipsTerm_succ_of_nonpos 0 n ht
  · ext x; simp [S₀.dysonPhillipsTerm_succ_apply 0 n ht.le x]

/-- Strong continuity of `t ↦ S₀.dysonPhillipsTerm H n t x` on `[0, ∞)`. -/
theorem continuousOn_dysonPhillipsTerm_apply (S₀ : StronglyContinuousSemigroup X)
    (H : X →L[ℝ] X) (n : ℕ) (x : X) :
    ContinuousOn (fun t ↦ S₀.dysonPhillipsTerm H n t x) (Set.Ici 0) :=
  (dysonPhillipsAux S₀ H n).2.1 x

/-- Bochner integrability of the Dyson–Phillips convolution integrand on `(0, t]`. -/
theorem integrableOn_dysonPhillipsTerm_convolution (S₀ : StronglyContinuousSemigroup X)
    (H : X →L[ℝ] X) (n : ℕ) (t : ℝ) (x : X) :
    IntegrableOn (fun s ↦ S₀.realOperator (t - s) (H (S₀.dysonPhillipsTerm H n s x)))
      (Set.Ioc 0 t) volume :=
  integrableOn_Ioc_of_continuousOn_Icc t
    (continuousOn_conv_step S₀ H (S₀.continuousOn_dysonPhillipsTerm_apply H n x) t)

/-- Factorial operator-norm bound under `S₀.HasGrowthBound ω M` and `0 ≤ t`. -/
theorem norm_dysonPhillipsTerm_le (S₀ : StronglyContinuousSemigroup X) {ω M : ℝ}
    (hb : S₀.HasGrowthBound ω M) (H : X →L[ℝ] X) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖S₀.dysonPhillipsTerm H n t‖ ≤
      M ^ (n + 1) * ‖H‖ ^ n * t ^ n / (n.factorial : ℝ) * Real.exp (ω * t) :=
  (dysonPhillipsAux S₀ H n).2.2 hb ht

/-- Factorial vector-norm bound under `S₀.HasGrowthBound ω M` and `0 ≤ t`. -/
theorem norm_dysonPhillipsTerm_apply_le (S₀ : StronglyContinuousSemigroup X) {ω M : ℝ}
    (hb : S₀.HasGrowthBound ω M) (H : X →L[ℝ] X) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    ‖S₀.dysonPhillipsTerm H n t x‖ ≤
      M ^ (n + 1) * ‖H‖ ^ n * t ^ n / (n.factorial : ℝ) * Real.exp (ω * t) * ‖x‖ :=
  ((S₀.dysonPhillipsTerm H n t).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (S₀.norm_dysonPhillipsTerm_le hb H n ht) (norm_nonneg x))

/-- Contraction specialization `(ω = 0, M = 1)` of `norm_dysonPhillipsTerm_le`. -/
theorem norm_dysonPhillipsTerm_le_of_hasGrowthBound_zero_one
    (S₀ : StronglyContinuousSemigroup X) (hb : S₀.HasGrowthBound 0 1)
    (H : X →L[ℝ] X) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖S₀.dysonPhillipsTerm H n t‖ ≤ ‖H‖ ^ n * t ^ n / (n.factorial : ℝ) := by
  simpa using S₀.norm_dysonPhillipsTerm_le hb H n ht

/-- Contraction specialization `(ω = 0, M = 1)` of `norm_dysonPhillipsTerm_apply_le`. -/
theorem norm_dysonPhillipsTerm_apply_le_of_hasGrowthBound_zero_one
    (S₀ : StronglyContinuousSemigroup X) (hb : S₀.HasGrowthBound 0 1)
    (H : X →L[ℝ] X) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    ‖S₀.dysonPhillipsTerm H n t x‖ ≤ ‖H‖ ^ n * t ^ n / (n.factorial : ℝ) * ‖x‖ := by
  simpa using S₀.norm_dysonPhillipsTerm_apply_le hb H n ht x

end TauCeti.Semigroups.StronglyContinuousSemigroup

namespace TauCeti.Semigroups.ContractionSemigroup

/-- Factorial operator-norm bound `‖S₀.dysonPhillipsTerm H n t‖ ≤ ‖H‖ ^ n * t ^ n / n!` for a
contraction semigroup `S₀` and `0 ≤ t`. -/
theorem norm_dysonPhillipsTerm_le (S₀ : ContractionSemigroup X)
    (H : X →L[ℝ] X) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖S₀.toStronglyContinuousSemigroup.dysonPhillipsTerm H n t‖ ≤
      ‖H‖ ^ n * t ^ n / (n.factorial : ℝ) :=
  S₀.toStronglyContinuousSemigroup.norm_dysonPhillipsTerm_le_of_hasGrowthBound_zero_one
    S₀.hasGrowthBound H n ht

/-- Pointwise vector-norm factorial bound for a contraction semigroup at `0 ≤ t`. -/
theorem norm_dysonPhillipsTerm_apply_le (S₀ : ContractionSemigroup X)
    (H : X →L[ℝ] X) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    ‖S₀.toStronglyContinuousSemigroup.dysonPhillipsTerm H n t x‖ ≤
      ‖H‖ ^ n * t ^ n / (n.factorial : ℝ) * ‖x‖ :=
  S₀.toStronglyContinuousSemigroup.norm_dysonPhillipsTerm_apply_le_of_hasGrowthBound_zero_one
    S₀.hasGrowthBound H n ht x

end TauCeti.Semigroups.ContractionSemigroup

end DysonPhillipsTerms

/-! ### 2. Dyson–Phillips series convergence and Hille–Phillips remainder bounds -/

section SeriesConvergence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private def iteratedDuhamelRemainder (S₀ S : StronglyContinuousSemigroup X)
    (H : X →L[ℝ] X) (x : X) : ℕ → ℝ → X
  | 0, t => S.realOperator t x
  | k + 1, t => ∫ s in Ioc 0 t, S₀.realOperator (t - s) (H (iteratedDuhamelRemainder S₀ S H x k s))

private lemma continuousOn_iteratedDuhamelRemainder (S₀ S : StronglyContinuousSemigroup X)
    (H : X →L[ℝ] X) (x : X) : ∀ k : ℕ, ContinuousOn (iteratedDuhamelRemainder S₀ S H x k) (Ici 0)
  | 0 => S.realOperator_continuousOn_Ici x
  | k + 1 => by
    have ih := continuousOn_iteratedDuhamelRemainder S₀ S H x k
    refine (S₀.continuousOn_duhamel (H.continuous.comp_continuousOn ih) 0).congr fun t _ ↦ ?_
    rw [S₀.duhamel_apply, ContinuousLinearMap.map_zero, zero_add]; rfl

private lemma iteratedDuhamelRemainder_step {S₀ S : StronglyContinuousSemigroup X}
    {H : X →L[ℝ] X} (hgen : S.generator = (H : X →ₗ[ℝ] X) +ᵥ S₀.generator) (x : X) :
    ∀ (k : ℕ) {t : ℝ}, 0 ≤ t → iteratedDuhamelRemainder S₀ S H x k t =
        S₀.dysonPhillipsTerm H k t x + iteratedDuhamelRemainder S₀ S H x (k + 1) t
  | 0, t, ht => by
    have hdu := StronglyContinuousSemigroup.realOperator_eq_duhamel_of_generator_eq_vadd hgen x ht
    rwa [S₀.duhamel_apply] at hdu
  | k + 1, t, ht => by
    have ih : ∀ {s : ℝ}, 0 ≤ s → iteratedDuhamelRemainder S₀ S H x k s =
        S₀.dysonPhillipsTerm H k s x + iteratedDuhamelRemainder S₀ S H x (k + 1) s :=
      fun hs ↦ iteratedDuhamelRemainder_step hgen x k hs
    have h1 := S₀.integrableOn_dysonPhillipsTerm_convolution H k t x
    have h2 := integrableOn_Ioc_of_continuousOn_Icc t (continuousOn_conv_step S₀ H
      (continuousOn_iteratedDuhamelRemainder S₀ S H x (k + 1)) t)
    have hcongr : ∫ s in Ioc 0 t,
        S₀.realOperator (t - s) (H (iteratedDuhamelRemainder S₀ S H x k s)) =
      ∫ s in Ioc 0 t, (S₀.realOperator (t - s) (H (S₀.dysonPhillipsTerm H k s x)) +
        S₀.realOperator (t - s) (H (iteratedDuhamelRemainder S₀ S H x (k + 1) s))) :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [ih hs.1.le, map_add, map_add]
    change ∫ s in Ioc 0 t, S₀.realOperator (t - s) (H (iteratedDuhamelRemainder S₀ S H x k s)) = _
    rw [hcongr, integral_add h1 h2, ← S₀.dysonPhillipsTerm_succ_apply H k ht x]; rfl

private lemma realOperator_eq_sum_add_remainder {S₀ S : StronglyContinuousSemigroup X}
    {H : X →L[ℝ] X} (hgen : S.generator = (H : X →ₗ[ℝ] X) +ᵥ S₀.generator) (x : X)
    {t : ℝ} (ht : 0 ≤ t) : ∀ N : ℕ, S.realOperator t x =
      (∑ k ∈ Finset.range N, S₀.dysonPhillipsTerm H k t x) + iteratedDuhamelRemainder S₀ S H x N t
  | 0 => by simp [iteratedDuhamelRemainder]
  | N + 1 => by
    rw [realOperator_eq_sum_add_remainder hgen x ht N,
      iteratedDuhamelRemainder_step hgen x N ht, Finset.sum_range_succ, add_assoc]

private lemma norm_iteratedDuhamelRemainder_le (S₀ S : StronglyContinuousSemigroup X)
    {γ M₀ M₁ : ℝ} (hb₀ : S₀.HasGrowthBound γ M₀) (hb₁ : S.HasGrowthBound γ M₁)
    (H : X →L[ℝ] X) (x : X) : ∀ (k : ℕ) {t : ℝ}, 0 ≤ t →
      ‖iteratedDuhamelRemainder S₀ S H x k t‖ ≤
        M₁ * M₀ ^ k * ‖H‖ ^ k * t ^ k / (k.factorial : ℝ) * Real.exp (γ * t) * ‖x‖
  | 0, t, ht => by
    simpa [iteratedDuhamelRemainder] using
      ((S.realOperator t).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (hb₁.bound t ht) (norm_nonneg x))
  | k + 1, t, ht =>
    (norm_setIntegral_conv_step_le S₀ hb₀ (C := M₁ * M₀ ^ k * ‖H‖ ^ k * ‖x‖) H
      (continuousOn_iteratedDuhamelRemainder S₀ S H x k)
      (fun s hs ↦ (norm_iteratedDuhamelRemainder_le S₀ S hb₀ hb₁ H x k hs).trans_eq (by ring))
      ht).trans_eq (by ring)

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

/-- Operator-norm summability of `fun n ↦ S₀.dysonPhillipsTerm H n t` in `X →L[ℝ] X`. -/
theorem summable_dysonPhillipsTerm (S₀ : StronglyContinuousSemigroup X)
    (H : X →L[ℝ] X) (t : ℝ) : Summable (fun n ↦ S₀.dysonPhillipsTerm H n t) := by
  rcases lt_or_ge t 0 with ht | ht
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    rcases n with _ | n
    · exact absurd (Finset.mem_singleton_self 0) hn
    · exact S₀.dysonPhillipsTerm_succ_of_nonpos H n ht.le
  · obtain ⟨ω, M, hb⟩ := S₀.existsGrowthBound
    refine Summable.of_norm_bounded (((hasSum_pow_div_factorial (M * ‖H‖ * t)).mul_left
      (M * Real.exp (ω * t))).summable) fun n ↦ ?_
    exact (S₀.norm_dysonPhillipsTerm_le hb H n ht).trans_eq (by ring)

/-- Pointwise vector-norm summability of `fun n ↦ S₀.dysonPhillipsTerm H n t x` in `X`. -/
theorem summable_dysonPhillipsTerm_apply (S₀ : StronglyContinuousSemigroup X)
    (H : X →L[ℝ] X) (t : ℝ) (x : X) : Summable (fun n ↦ S₀.dysonPhillipsTerm H n t x) :=
  (ContinuousLinearMap.apply ℝ X x).summable (S₀.summable_dysonPhillipsTerm H t)

/-- **Dyson–Phillips series convergence in operator norm**: if
`S.generator = (H : X →ₗ[ℝ] X) +ᵥ S₀.generator`, then at every `0 ≤ t`,
`fun n ↦ S₀.dysonPhillipsTerm H n t` has sum `S.realOperator t` in `X →L[ℝ] X`. -/
theorem hasSum_dysonPhillipsTerm_of_generator_eq_vadd {S₀ S : StronglyContinuousSemigroup X}
    {H : X →L[ℝ] X} (hgen : S.generator = (H : X →ₗ[ℝ] X) +ᵥ S₀.generator) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun n ↦ S₀.dysonPhillipsTerm H n t) (S.realOperator t) := by
  have hsum := (S₀.summable_dysonPhillipsTerm H t).hasSum
  suffices heq : (∑' n, S₀.dysonPhillipsTerm H n t) = S.realOperator t by rwa [← heq]
  ext x
  have hsum_x := hsum.mapL (ContinuousLinearMap.apply ℝ X x)
  obtain ⟨ω₀, M₀, hb₀⟩ := S₀.existsGrowthBound
  obtain ⟨ω₁, M₁, hb₁⟩ := S.existsGrowthBound
  let γ : ℝ := max ω₀ ω₁
  have hb₀' : S₀.HasGrowthBound γ M₀ := hb₀.mono_omega (le_max_left ω₀ ω₁)
  have hb₁' : S.HasGrowthBound γ M₁ := hb₁.mono_omega (le_max_right ω₀ ω₁)
  have hrem_zero : Tendsto (fun N ↦ iteratedDuhamelRemainder S₀ S H x N t) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      ((((hasSum_pow_div_factorial (M₀ * ‖H‖ * t)).mul_left
        (M₁ * Real.exp (γ * t) * ‖x‖)).summable).tendsto_atTop_zero)
    exact (norm_iteratedDuhamelRemainder_le S₀ S hb₀' hb₁' H x N ht).trans_eq (by ring)
  have hpart : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, S₀.dysonPhillipsTerm H k t x)
      atTop (𝓝 (S.realOperator t x)) := by
    have hsub : (fun N ↦ ∑ k ∈ Finset.range N, S₀.dysonPhillipsTerm H k t x) =
        fun N ↦ S.realOperator t x - iteratedDuhamelRemainder S₀ S H x N t :=
      funext fun N ↦ eq_sub_of_add_eq (realOperator_eq_sum_add_remainder hgen x ht N).symm
    rw [hsub]; simpa only [sub_zero] using tendsto_const_nhds.sub hrem_zero
  exact tendsto_nhds_unique hsum_x.tendsto_sum_nat hpart

/-- Pointwise vector-norm `HasSum` convergence of the Dyson–Phillips series for `0 ≤ t`. -/
theorem hasSum_dysonPhillipsTerm_apply_of_generator_eq_vadd
    {S₀ S : StronglyContinuousSemigroup X} {H : X →L[ℝ] X}
    (hgen : S.generator = (H : X →ₗ[ℝ] X) +ᵥ S₀.generator) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    HasSum (fun n ↦ S₀.dysonPhillipsTerm H n t x) (S.realOperator t x) :=
  (hasSum_dysonPhillipsTerm_of_generator_eq_vadd hgen ht).mapL (ContinuousLinearMap.apply ℝ X x)

/-- Operator-level `tsum` Dyson–Phillips representation of `S.realOperator t` for `0 ≤ t`. -/
theorem realOperator_eq_tsum_dysonPhillipsTerm {S₀ S : StronglyContinuousSemigroup X}
    {H : X →L[ℝ] X} (hgen : S.generator = (H : X →ₗ[ℝ] X) +ᵥ S₀.generator) {t : ℝ} (ht : 0 ≤ t) :
    S.realOperator t = ∑' n, S₀.dysonPhillipsTerm H n t :=
  (hasSum_dysonPhillipsTerm_of_generator_eq_vadd hgen ht).tsum_eq.symm

/-- Pointwise `tsum` Dyson–Phillips representation of `S.realOperator t x` for `0 ≤ t`. -/
theorem realOperator_apply_eq_tsum_dysonPhillipsTerm {S₀ S : StronglyContinuousSemigroup X}
    {H : X →L[ℝ] X} (hgen : S.generator = (H : X →ₗ[ℝ] X) +ᵥ S₀.generator) {t : ℝ} (ht : 0 ≤ t)
    (x : X) : S.realOperator t x = ∑' n, S₀.dysonPhillipsTerm H n t x :=
  (hasSum_dysonPhillipsTerm_apply_of_generator_eq_vadd hgen ht x).tsum_eq.symm

/-- **Hille–Phillips operator-norm truncation remainder bound** under `S₀.HasGrowthBound ω M` and
`0 ≤ t`. -/
theorem norm_realOperator_sub_sum_dysonPhillipsTerm_le
    {S₀ S : StronglyContinuousSemigroup X} {H : X →L[ℝ] X}
    (hgen : S.generator = (H : X →ₗ[ℝ] X) +ᵥ S₀.generator) {ω M : ℝ}
    (hb : S₀.HasGrowthBound ω M) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖S.realOperator t - ∑ k ∈ Finset.range (n + 1), S₀.dysonPhillipsTerm H k t‖ ≤
      M ^ (n + 2) * ‖H‖ ^ (n + 1) * t ^ (n + 1) * Real.exp ((ω + M * ‖H‖) * t) /
        ((n + 1).factorial : ℝ) := by
  have hM : 0 ≤ M := zero_le_one.trans hb.one_le
  have htail := (hasSum_nat_add_iff' (n + 1)).mpr
    (hasSum_dysonPhillipsTerm_of_generator_eq_vadd hgen ht)
  let C : ℝ := M ^ (n + 2) * ‖H‖ ^ (n + 1) * t ^ (n + 1) * Real.exp (ω * t) /
    ((n + 1).factorial : ℝ)
  let u : ℝ := M * ‖H‖ * t
  have hmaj : HasSum (fun j : ℕ ↦ C * (u ^ j / (j.factorial : ℝ))) (C * Real.exp u) :=
    (hasSum_pow_div_factorial u).mul_left C
  have hterm : ∀ j : ℕ,
      ‖S₀.dysonPhillipsTerm H (j + (n + 1)) t‖ ≤ C * (u ^ j / (j.factorial : ℝ)) := fun j ↦ by
    have hfac : (j.factorial : ℝ) * ((n + 1).factorial : ℝ) ≤ ((j + (n + 1)).factorial : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
        (Nat.factorial_mul_factorial_dvd_factorial_add j (n + 1))
    have hpos_prod : 0 < (j.factorial : ℝ) * ((n + 1).factorial : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
    calc ‖S₀.dysonPhillipsTerm H (j + (n + 1)) t‖
        ≤ M ^ (j + (n + 1) + 1) * ‖H‖ ^ (j + (n + 1)) * t ^ (j + (n + 1)) /
            ((j + (n + 1)).factorial : ℝ) * Real.exp (ω * t) :=
          S₀.norm_dysonPhillipsTerm_le hb H (j + (n + 1)) ht
      _ = (M ^ (n + 2) * ‖H‖ ^ (n + 1) * t ^ (n + 1) * Real.exp (ω * t) * u ^ j) /
            ((j + (n + 1)).factorial : ℝ) := by dsimp only [u]; ring
      _ ≤ (M ^ (n + 2) * ‖H‖ ^ (n + 1) * t ^ (n + 1) * Real.exp (ω * t) * u ^ j) /
            ((j.factorial : ℝ) * ((n + 1).factorial : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) hpos_prod hfac
      _ = C * (u ^ j / (j.factorial : ℝ)) := by dsimp only [C]; ring
  have hle : ‖S.realOperator t - ∑ k ∈ Finset.range (n + 1), S₀.dysonPhillipsTerm H k t‖ ≤
      C * Real.exp u :=
    le_of_tendsto_of_tendsto htail.tendsto_sum_nat.norm hmaj.tendsto_sum_nat <|
      Eventually.of_forall fun N ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm j)
  refine hle.trans_eq ?_; dsimp only [C, u]
  have hexp : Real.exp (ω * t) * Real.exp (M * ‖H‖ * t) = Real.exp ((ω + M * ‖H‖) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  calc M ^ (n + 2) * ‖H‖ ^ (n + 1) * t ^ (n + 1) * Real.exp (ω * t) /
        ((n + 1).factorial : ℝ) * Real.exp (M * ‖H‖ * t)
      = M ^ (n + 2) * ‖H‖ ^ (n + 1) * t ^ (n + 1) *
          (Real.exp (ω * t) * Real.exp (M * ‖H‖ * t)) / ((n + 1).factorial : ℝ) := by ring
    _ = M ^ (n + 2) * ‖H‖ ^ (n + 1) * t ^ (n + 1) * Real.exp ((ω + M * ‖H‖) * t) /
          ((n + 1).factorial : ℝ) := by rw [hexp]

/-- Vector-norm truncation remainder bound under growth bound `(ω, M)` and `0 ≤ t`. -/
theorem norm_realOperator_apply_sub_sum_dysonPhillipsTerm_le
    {S₀ S : StronglyContinuousSemigroup X} {H : X →L[ℝ] X}
    (hgen : S.generator = (H : X →ₗ[ℝ] X) +ᵥ S₀.generator) {ω M : ℝ}
    (hb : S₀.HasGrowthBound ω M) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    ‖S.realOperator t x - ∑ k ∈ Finset.range (n + 1), S₀.dysonPhillipsTerm H k t x‖ ≤
      M ^ (n + 2) * ‖H‖ ^ (n + 1) * t ^ (n + 1) * Real.exp ((ω + M * ‖H‖) * t) /
        ((n + 1).factorial : ℝ) * ‖x‖ := by
  have happ : S.realOperator t x - ∑ k ∈ Finset.range (n + 1), S₀.dysonPhillipsTerm H k t x =
      (S.realOperator t - ∑ k ∈ Finset.range (n + 1), S₀.dysonPhillipsTerm H k t) x := by
    rw [sub_apply, FunLike.coe_sum, Finset.sum_apply]
  rw [happ]
  exact ((S.realOperator t - ∑ k ∈ Finset.range (n + 1), S₀.dysonPhillipsTerm H k t).le_opNorm x)
    |>.trans (mul_le_mul_of_nonneg_right
      (norm_realOperator_sub_sum_dysonPhillipsTerm_le hgen hb n ht) (norm_nonneg x))

/-- Contraction specialization (`hb : S₀.HasGrowthBound 0 1`) of the operator-norm remainder. -/
theorem norm_realOperator_sub_sum_dysonPhillipsTerm_le_of_zero_one
    {S₀ S : StronglyContinuousSemigroup X} {H : X →L[ℝ] X}
    (hgen : S.generator = (H : X →ₗ[ℝ] X) +ᵥ S₀.generator)
    (hb : S₀.HasGrowthBound 0 1) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖S.realOperator t - ∑ k ∈ Finset.range (n + 1), S₀.dysonPhillipsTerm H k t‖ ≤
      ‖H‖ ^ (n + 1) * t ^ (n + 1) * Real.exp (t * ‖H‖) / ((n + 1).factorial : ℝ) := by
  simpa [mul_comm ‖H‖ t] using norm_realOperator_sub_sum_dysonPhillipsTerm_le hgen hb n ht

/-- Contraction specialization (`hb : S₀.HasGrowthBound 0 1`) of the vector-norm remainder. -/
theorem norm_realOperator_apply_sub_sum_dysonPhillipsTerm_le_of_zero_one
    {S₀ S : StronglyContinuousSemigroup X} {H : X →L[ℝ] X}
    (hgen : S.generator = (H : X →ₗ[ℝ] X) +ᵥ S₀.generator)
    (hb : S₀.HasGrowthBound 0 1) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    ‖S.realOperator t x - ∑ k ∈ Finset.range (n + 1), S₀.dysonPhillipsTerm H k t x‖ ≤
      ‖H‖ ^ (n + 1) * t ^ (n + 1) * Real.exp (t * ‖H‖) / ((n + 1).factorial : ℝ) * ‖x‖ := by
  simpa [mul_comm ‖H‖ t] using norm_realOperator_apply_sub_sum_dysonPhillipsTerm_le hgen hb n ht x

end TauCeti.Semigroups.StronglyContinuousSemigroup

namespace TauCeti.Semigroups.ContractionSemigroup

/-- Hille–Phillips operator-norm truncation remainder bound for a contraction semigroup `S₀`. -/
theorem norm_realOperator_sub_sum_dysonPhillipsTerm_le
    (S₀ : ContractionSemigroup X) {S : StronglyContinuousSemigroup X} {H : X →L[ℝ] X}
    (hgen : S.generator = (H : X →ₗ[ℝ] X) +ᵥ S₀.toStronglyContinuousSemigroup.generator)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖S.realOperator t -
        ∑ k ∈ Finset.range (n + 1), S₀.toStronglyContinuousSemigroup.dysonPhillipsTerm H k t‖ ≤
      ‖H‖ ^ (n + 1) * t ^ (n + 1) * Real.exp (t * ‖H‖) / ((n + 1).factorial : ℝ) :=
  StronglyContinuousSemigroup.norm_realOperator_sub_sum_dysonPhillipsTerm_le_of_zero_one
    hgen S₀.hasGrowthBound n ht

/-- Hille–Phillips vector-norm truncation remainder bound for a contraction semigroup `S₀`,
multiplying by `‖x‖`. -/
theorem norm_realOperator_apply_sub_sum_dysonPhillipsTerm_le
    (S₀ : ContractionSemigroup X) {S : StronglyContinuousSemigroup X} {H : X →L[ℝ] X}
    (hgen : S.generator = (H : X →ₗ[ℝ] X) +ᵥ S₀.toStronglyContinuousSemigroup.generator)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    ‖S.realOperator t x -
        ∑ k ∈ Finset.range (n + 1), S₀.toStronglyContinuousSemigroup.dysonPhillipsTerm H k t x‖ ≤
      ‖H‖ ^ (n + 1) * t ^ (n + 1) * Real.exp (t * ‖H‖) / ((n + 1).factorial : ℝ) * ‖x‖ :=
  StronglyContinuousSemigroup.norm_realOperator_apply_sub_sum_dysonPhillipsTerm_le_of_zero_one
    hgen S₀.hasGrowthBound n ht x

end TauCeti.Semigroups.ContractionSemigroup

end SeriesConvergence

/-! ### 3. Closed convex cone and closed submodule invariance -/

section ConeInvariance

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

namespace MeasureTheory

/-- **Hahn–Banach Bochner-integral preservation for closed convex cones**: if `K : Set X` is closed,
convex, contains `0`, and is closed under positive real scalar multiplication, then for every
integrable `φ : Ω → X` taking values in `K` `μ`-almost everywhere, `(∫ s, φ s ∂μ) ∈ K`. -/
theorem mem_closed_convexCone_of_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {K : Set X} (hKc : IsClosed K) (hKconv : Convex ℝ K) (hK0 : (0 : X) ∈ K)
    (hKsmul : ∀ r : ℝ, 0 < r → ∀ w ∈ K, r • w ∈ K) {φ : Ω → X}
    (hφ : Integrable φ μ) (hmem : ∀ᵐ s ∂μ, φ s ∈ K) : (∫ s, φ s ∂μ) ∈ K := by
  by_contra hnot
  obtain ⟨f, u, hfK, hu_int⟩ := geometric_hahn_banach_closed_point hKconv hKc hnot
  have hu_pos : 0 < u := by simpa only [map_zero] using hfK 0 hK0
  have hf_nonpos : ∀ w ∈ K, f w ≤ 0 := fun w hw ↦ by
    by_contra hfw; push Not at hfw
    have hscale := hfK (((|u| + 1) / f w) • w) (hKsmul _ (div_pos (by positivity) hfw) w hw)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hfw.ne'] at hscale
    linarith [le_abs_self u]
  have hint_le : (∫ s, f (φ s) ∂μ) ≤ 0 := by
    simpa only [Pi.zero_apply, integral_zero] using
      integral_mono_ae (f.integrable_comp hφ) (integrable_zero _ _ _)
        (hmem.mono fun s hs ↦ hf_nonpos (φ s) hs)
  rw [f.integral_comp_comm hφ] at hint_le; linarith

end MeasureTheory

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

/-- Closed convex cone invariance of every Dyson–Phillips term `S₀.dysonPhillipsTerm H n t`. -/
theorem dysonPhillipsTerm_mapsTo_closed_convexCone (S₀ : StronglyContinuousSemigroup X)
    (H : X →L[ℝ] X) {K : Set X} (hKc : IsClosed K) (hKconv : Convex ℝ K) (hK0 : (0 : X) ∈ K)
    (hKsmul : ∀ r : ℝ, 0 < r → ∀ w ∈ K, r • w ∈ K)
    (hS₀ : ∀ t : ℝ, 0 ≤ t → MapsTo (S₀.realOperator t) K K) (hH : MapsTo H K K)
    (n : ℕ) (t : ℝ) : MapsTo (S₀.dysonPhillipsTerm H n t) K K := by
  induction n generalizing t with
  | zero =>
    intro x hx; rcases le_or_gt 0 t with ht | ht
    · exact hS₀ t ht hx
    · simpa only [dysonPhillipsTerm_zero, S₀.realOperator_of_nonpos_apply ht.le] using hx
  | succ n ih =>
    intro x hx; rcases le_or_gt t 0 with ht | ht
    · simpa only [S₀.dysonPhillipsTerm_succ_of_nonpos H n ht, zero_apply] using hK0
    · rw [S₀.dysonPhillipsTerm_succ_apply H n ht.le x]
      refine mem_closed_convexCone_of_integrable hKc hKconv hK0 hKsmul
        (S₀.integrableOn_dysonPhillipsTerm_convolution H n t x).integrable ?_
      exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
        hS₀ (t - s) (sub_nonneg.mpr hs.2) (hH (ih s hx))

/-- Closed convex cone invariance of the perturbed semigroup `S.realOperator t` for `0 ≤ t`. -/
theorem mapsTo_closed_convexCone_of_generator_eq_vadd {S₀ S : StronglyContinuousSemigroup X}
    {H : X →L[ℝ] X} (hgen : S.generator = (H : X →ₗ[ℝ] X) +ᵥ S₀.generator)
    {K : Set X} (hKc : IsClosed K) (hKconv : Convex ℝ K) (hK0 : (0 : X) ∈ K)
    (hKsmul : ∀ r : ℝ, 0 < r → ∀ w ∈ K, r • w ∈ K)
    (hS₀ : ∀ t : ℝ, 0 ≤ t → MapsTo (S₀.realOperator t) K K) (hH : MapsTo H K K)
    {t : ℝ} (ht : 0 ≤ t) : MapsTo (S.realOperator t) K K := by
  have hadd : ∀ u ∈ K, ∀ v ∈ K, u + v ∈ K := fun u hu v hv ↦ by
    have hmid := hKconv hu hv (a := (2⁻¹ : ℝ)) (b := (2⁻¹ : ℝ)) (by positivity) (by positivity)
      (by norm_num)
    simpa only [smul_add, smul_smul, mul_inv_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul] using
      hKsmul 2 zero_lt_two _ hmid
  have hsum_mem : ∀ x ∈ K, ∀ N : ℕ,
      (∑ k ∈ Finset.range N, S₀.dysonPhillipsTerm H k t x) ∈ K := fun x hx N ↦ by
    induction N with
    | zero => simpa using hK0
    | succ N ih =>
      rw [Finset.sum_range_succ]
      exact hadd _ ih _
        (S₀.dysonPhillipsTerm_mapsTo_closed_convexCone H hKc hKconv hK0 hKsmul hS₀ hH N t hx)
  exact fun x hx ↦ hKc.mem_of_tendsto
    (hasSum_dysonPhillipsTerm_apply_of_generator_eq_vadd hgen ht x).tendsto_sum_nat
    (Eventually.of_forall (hsum_mem x hx))

/-- Closed-subspace specialization of `dysonPhillipsTerm_mapsTo_closed_convexCone`. -/
theorem dysonPhillipsTerm_mapsTo_closed_submodule (S₀ : StronglyContinuousSemigroup X)
    (H : X →L[ℝ] X) {W : Submodule ℝ X} (hWc : IsClosed (W : Set X))
    (hS₀ : ∀ t : ℝ, 0 ≤ t → MapsTo (S₀.realOperator t) W W) (hH : MapsTo H W W)
    (n : ℕ) (t : ℝ) : MapsTo (S₀.dysonPhillipsTerm H n t) W W :=
  S₀.dysonPhillipsTerm_mapsTo_closed_convexCone H hWc W.convex W.zero_mem
    (fun r _ _ hw ↦ W.smul_mem r hw) hS₀ hH n t

/-- Closed-subspace specialization of `mapsTo_closed_convexCone_of_generator_eq_vadd`. -/
theorem mapsTo_closed_submodule_of_generator_eq_vadd {S₀ S : StronglyContinuousSemigroup X}
    {H : X →L[ℝ] X} (hgen : S.generator = (H : X →ₗ[ℝ] X) +ᵥ S₀.generator)
    {W : Submodule ℝ X} (hWc : IsClosed (W : Set X))
    (hS₀ : ∀ t : ℝ, 0 ≤ t → MapsTo (S₀.realOperator t) W W) (hH : MapsTo H W W)
    {t : ℝ} (ht : 0 ≤ t) : MapsTo (S.realOperator t) W W :=
  mapsTo_closed_convexCone_of_generator_eq_vadd hgen hWc W.convex W.zero_mem
    (fun r _ _ hw ↦ W.smul_mem r hw) hS₀ hH ht

end TauCeti.Semigroups.StronglyContinuousSemigroup

end ConeInvariance

/-! ### 4. Bounded perturbations of `C₀`-groups and semigroup resolvent shifts -/

section GroupPerturbationAndResolventShift

private lemma neg_vadd_neg_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {H : X →L[ℝ] X} {A : X →ₗ.[ℝ] X} :
    ((-H : X →L[ℝ] X) : X →ₗ[ℝ] X) +ᵥ (-A) = -((H : X →ₗ[ℝ] X) +ᵥ A) := by
  refine LinearPMap.ext rfl fun x hx hy ↦ ?_
  rw [LinearPMap.vadd_apply, LinearPMap.neg_apply, LinearPMap.neg_apply, LinearPMap.vadd_apply,
    ContinuousLinearMap.toLinearMap_neg, LinearMap.neg_apply]; abel

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

namespace TauCeti.Semigroups.StronglyContinuousGroup

/-- **Bounded perturbation theorem for `C₀`-groups**: if `U` has two-sided growth bound `(ω, M)`
and `H : X →L[ℝ] X` is bounded, then `(H : X →ₗ[ℝ] X) +ᵥ U.generator` generates a `C₀`-group `V`
with two-sided growth bound `(ω + M * ‖H‖, M)`. -/
theorem exists_generator_eq_vadd (U : StronglyContinuousGroup X) {ω M : ℝ}
    (hb : U.HasGrowthBound ω M) (H : X →L[ℝ] X) :
    ∃ V : StronglyContinuousGroup X,
      V.generator = (H : X →ₗ[ℝ] X) +ᵥ U.generator ∧ V.HasGrowthBound (ω + M * ‖H‖) M := by
  obtain ⟨S₁, hS₁_gen, hS₁_b⟩ := U.toSemigroup.exists_generator_eq_vadd hb.toSemigroup H
  obtain ⟨S₂, hS₂_gen, hS₂_b⟩ :=
    U.reflect.toSemigroup.exists_generator_eq_vadd hb.reflect.toSemigroup (-H)
  rw [norm_neg] at hS₂_b
  have hneg : S₂.generator = -S₁.generator := by
    rw [hS₂_gen, ← U.reflect.generator_def, U.reflect_generator, U.generator_def,
      neg_vadd_neg_eq, hS₁_gen]
  have hST := StronglyContinuousSemigroup.comp_eq_id_of_generator_eq_neg hneg
  have hTS := StronglyContinuousSemigroup.comp_eq_id_of_generator_eq_neg' hneg
  refine ⟨S₁.toGroupOfInverse S₂ hST hTS, ?_, hasGrowthBound_of_bound hb.one_le fun t ↦ ?_⟩
  · rw [generator_def, StronglyContinuousSemigroup.toGroupOfInverse_toSemigroup, hS₁_gen,
      ← U.generator_def]
  · rcases le_or_gt 0 t with ht | ht
    · rw [StronglyContinuousSemigroup.toGroupOfInverse_apply_of_nonneg _ _ _ _ ht, abs_of_nonneg ht]
      exact hS₁_b.bound t ht
    · rw [StronglyContinuousSemigroup.toGroupOfInverse_apply_of_nonpos _ _ _ _ ht.le, abs_of_neg ht]
      exact hS₂_b.bound (-t) (by linarith)

/-- The unique `C₀`-group on `X` generated by `(H : X →ₗ[ℝ] X) +ᵥ U.generator`. -/
def perturb (U : StronglyContinuousGroup X) (H : X →L[ℝ] X) : StronglyContinuousGroup X :=
  (U.exists_generator_eq_vadd U.existsGrowthBound.choose_spec.choose_spec H).choose

/-- The generator of `U.perturb H` is `(H : X →ₗ[ℝ] X) +ᵥ U.generator`. -/
@[simp]
theorem perturb_generator (U : StronglyContinuousGroup X) (H : X →L[ℝ] X) :
    (U.perturb H).generator = (H : X →ₗ[ℝ] X) +ᵥ U.generator :=
  (U.exists_generator_eq_vadd U.existsGrowthBound.choose_spec.choose_spec H).choose_spec.1

/-- The generator of `(U.perturb H).toSemigroup` is `(H : X →ₗ[ℝ] X) +ᵥ U.toSemigroup.generator`. -/
theorem perturb_toSemigroup_generator (U : StronglyContinuousGroup X) (H : X →L[ℝ] X) :
    (U.perturb H).toSemigroup.generator = (H : X →ₗ[ℝ] X) +ᵥ U.toSemigroup.generator := by
  rw [← (U.perturb H).generator_def, perturb_generator, U.generator_def]

/-- Bounded perturbation leaves the generator domain of a `C₀`-group unchanged. -/
@[simp]
theorem perturb_domain (U : StronglyContinuousGroup X) (H : X →L[ℝ] X) :
    (U.perturb H).domain = U.domain := by
  rw [← (U.perturb H).generator_domain, perturb_generator, LinearPMap.vadd_domain,
    U.generator_domain]

/-- Uniqueness characterization of `U.perturb H` from its generator. -/
theorem eq_perturb_of_generator_eq {U V : StronglyContinuousGroup X} {H : X →L[ℝ] X}
    (h : V.generator = (H : X →ₗ[ℝ] X) +ᵥ U.generator) : V = U.perturb H :=
  eq_of_generator_eq (h.trans (U.perturb_generator H).symm)

/-- Time reversal of `U.perturb H` is the perturbation of `U.reflect` by `-H`. -/
@[simp]
theorem perturb_reflect (U : StronglyContinuousGroup X) (H : X →L[ℝ] X) :
    (U.perturb H).reflect = U.reflect.perturb (-H) :=
  eq_perturb_of_generator_eq (by
    rw [reflect_generator, perturb_generator, reflect_generator, neg_vadd_neg_eq])

/-- At `0 ≤ t`, `(U.perturb H) t` equals the Dyson–Phillips series of `(U.toSemigroup, H)`. -/
theorem perturb_apply_of_nonneg (U : StronglyContinuousGroup X) (H : X →L[ℝ] X)
    {t : ℝ} (ht : 0 ≤ t) : (U.perturb H) t = ∑' n, U.toSemigroup.dysonPhillipsTerm H n t := by
  rw [← (U.perturb H).toSemigroup_realOperator_of_nonneg ht]
  exact StronglyContinuousSemigroup.realOperator_eq_tsum_dysonPhillipsTerm
    (U.perturb_toSemigroup_generator H) ht

/-- At `t ≤ 0`, `(U.perturb H) t` equals the Dyson–Phillips series of `(U.reflect.toSemigroup, -H)`
at `-t`. -/
theorem perturb_apply_of_nonpos (U : StronglyContinuousGroup X) (H : X →L[ℝ] X)
    {t : ℝ} (ht : t ≤ 0) :
    (U.perturb H) t = ∑' n, U.reflect.toSemigroup.dysonPhillipsTerm (-H) n (-t) := by
  calc (U.perturb H) t = (U.perturb H).reflect (-t) := by rw [reflect_apply, neg_neg]
    _ = (U.reflect.perturb (-H)) (-t) := by rw [perturb_reflect]
    _ = ∑' n, U.reflect.toSemigroup.dysonPhillipsTerm (-H) n (-t) :=
        U.reflect.perturb_apply_of_nonneg (-H) (neg_nonneg.mpr ht)

/-- Explicit two-sided Dyson–Phillips series formula for `(U.perturb H) t` across all `t : ℝ`. -/
theorem perturb_def (U : StronglyContinuousGroup X) (H : X →L[ℝ] X) (t : ℝ) :
    (U.perturb H) t =
      if 0 ≤ t then ∑' n, U.toSemigroup.dysonPhillipsTerm H n t
      else ∑' n, U.reflect.toSemigroup.dysonPhillipsTerm (-H) n (-t) := by
  split_ifs with ht
  · exact U.perturb_apply_of_nonneg H ht
  · exact U.perturb_apply_of_nonpos H (not_le.mp ht).le

/-- Two-sided growth bound for `U.perturb H` from a two-sided growth bound `(ω, M)` of `U`. -/
theorem HasGrowthBound.perturb {U : StronglyContinuousGroup X} {ω M : ℝ}
    (hb : U.HasGrowthBound ω M) (H : X →L[ℝ] X) :
    (U.perturb H).HasGrowthBound (ω + M * ‖H‖) M := by
  obtain ⟨V, hVgen, hVb⟩ := U.exists_generator_eq_vadd hb H
  rwa [eq_perturb_of_generator_eq hVgen] at hVb

/-- If `‖U s‖ ≤ 1` for all `s : ℝ`, then `U.perturb H` has two-sided growth bound `(‖H‖, 1)`. -/
theorem perturb_hasGrowthBound_of_norm_le_one (U : StronglyContinuousGroup X)
    (H : X →L[ℝ] X) (hU : ∀ s : ℝ, ‖U s‖ ≤ 1) : (U.perturb H).HasGrowthBound ‖H‖ 1 := by
  simpa using ((U.hasGrowthBound_zero_one_iff.mpr hU).perturb H)

/-- Exponential operator-norm bound `‖(U.perturb H) t‖ ≤ exp (t * ‖H‖)` for `0 ≤ t` when
`‖U s‖ ≤ 1` for all `s : ℝ`. -/
theorem norm_perturb_le_exp_of_norm_le_one (U : StronglyContinuousGroup X)
    (H : X →L[ℝ] X) (hU : ∀ s : ℝ, ‖U s‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖(U.perturb H) t‖ ≤ Real.exp (t * ‖H‖) := by
  simpa [abs_of_nonneg ht, mul_comm] using (U.perturb_hasGrowthBound_of_norm_le_one H hU).bound t

/-- Pointwise vector-norm bound `‖(U.perturb H) t x‖ ≤ exp (t * ‖H‖) * ‖x‖` for `0 ≤ t` when
`‖U s‖ ≤ 1` for all `s : ℝ`. -/
theorem norm_perturb_apply_le_exp_of_norm_le_one (U : StronglyContinuousGroup X)
    (H : X →L[ℝ] X) (hU : ∀ s : ℝ, ‖U s‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    ‖(U.perturb H) t x‖ ≤ Real.exp (t * ‖H‖) * ‖x‖ :=
  (((U.perturb H) t).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (U.norm_perturb_le_exp_of_norm_le_one H hU ht) (norm_nonneg x))

end TauCeti.Semigroups.StronglyContinuousGroup

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

/-- Generator resolvent shift identity for `S.expShift c` when `ω < lam + c`. -/
theorem generator_expShift_resolvent_eq (S : StronglyContinuousSemigroup X) {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (c : ℝ) {lam : ℝ} (hlam : ω < lam + c) :
    LinearPMap.resolvent (S.expShift c).generator lam =
      LinearPMap.resolvent S.generator (lam + c) := by
  rw [S.generator_expShift c]
  exact TauCeti.LinearPMap.resolvent_subScalar (S.mem_resolventSet_generator hb hlam)

/-- Laplace-transform resolvent shift identity for `S.expShift c` when `ω' < lam` and
`ω < lam + c`. -/
theorem resolvent_expShift_eq (S : StronglyContinuousSemigroup X) {ω M ω' M' : ℝ}
    (hb : S.HasGrowthBound ω M) {c : ℝ} (hb' : (S.expShift c).HasGrowthBound ω' M')
    {lam : ℝ} (hlam' : ω' < lam) (hlam : ω < lam + c) :
    (S.expShift c).resolvent hb' lam hlam' = S.resolvent hb (lam + c) hlam := by
  rw [← (S.expShift c).generator_resolvent_eq hb' hlam', ← S.generator_resolvent_eq hb hlam]
  exact S.generator_expShift_resolvent_eq hb c hlam

/-- Totalized spectral-parameter resolvent shift identity for all `lam : ℝ`. -/
theorem resolventFun_expShift_eq (S : StronglyContinuousSemigroup X) {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (c lam : ℝ) :
    (S.expShift c).resolventFun (hb.expShift (lambda := c)) lam =
      S.resolventFun hb (lam + c) := by
  rcases lt_or_ge (ω - c) lam with hlt | hle
  · have hlt' : ω < lam + c := by linarith
    rw [(S.expShift c).resolventFun_of_lt _ hlt, S.resolventFun_of_lt hb hlt']
    exact S.resolvent_expShift_eq hb _ hlt hlt'
  · have hle' : lam + c ≤ ω := by linarith
    rw [(S.expShift c).resolventFun_of_le _ hle, S.resolventFun_of_le hb hle']

/-- Spectral-parameter resolvent shift identity for `resolventFun` under an arbitrary `hb'`. -/
theorem resolventFun_expShift_eq_of_lt (S : StronglyContinuousSemigroup X) {ω M ω' M' : ℝ}
    (hb : S.HasGrowthBound ω M) {c : ℝ} (hb' : (S.expShift c).HasGrowthBound ω' M')
    {lam : ℝ} (hlam' : ω' < lam) (hlam : ω < lam + c) :
    (S.expShift c).resolventFun hb' lam = S.resolventFun hb (lam + c) := by
  rw [(S.expShift c).resolventFun_of_lt hb' hlam', S.resolventFun_of_lt hb hlam]
  exact S.resolvent_expShift_eq hb hb' hlam' hlam

end TauCeti.Semigroups.StronglyContinuousSemigroup

end GroupPerturbationAndResolventShift

/-! ### 5. Non-vacuity and sharpness witnesses on `ℝ` -/

namespace OperatorSemigroup

private lemma id_realOperator_eq_id (r : ℝ) :
    (StronglyContinuousSemigroup.id ℝ).realOperator r = ContinuousLinearMap.id ℝ ℝ := by
  rw [StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.id_apply]

/-- Exact evaluation of the Dyson–Phillips terms on `ℝ` for `S₀ = StronglyContinuousSemigroup.id ℝ`
and `H = ContinuousLinearMap.id ℝ ℝ`: `S_n(t) x = (t ^ n / n!) * x` for `0 ≤ t`. -/
theorem dysonPhillipsTerm_id_apply (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    (StronglyContinuousSemigroup.id ℝ).dysonPhillipsTerm (ContinuousLinearMap.id ℝ ℝ) n t x =
      t ^ n / (n.factorial : ℝ) * x := by
  induction n generalizing t with
  | zero => simp [id_realOperator_eq_id]
  | succ n ih =>
    rw [(StronglyContinuousSemigroup.id ℝ).dysonPhillipsTerm_succ_apply
      (ContinuousLinearMap.id ℝ ℝ) n ht x]
    have hcongr : ∫ s in Ioc 0 t,
        (StronglyContinuousSemigroup.id ℝ).realOperator (t - s)
          (ContinuousLinearMap.id ℝ ℝ
            ((StronglyContinuousSemigroup.id ℝ).dysonPhillipsTerm
              (ContinuousLinearMap.id ℝ ℝ) n s x)) =
      ∫ s in Ioc 0 t, (x / (n.factorial : ℝ)) * s ^ n :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        rw [id_realOperator_eq_id, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
          ih hs.1.le]; ring
    rw [hcongr, integral_const_mul, setIntegral_pow_Ioc n ht,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    simp only [div_eq_mul_inv, mul_inv]; ring

/-- Operator-level exact Dyson–Phillips terms `(t ^ n / n!) • id` on `ℝ` for `0 ≤ t`. -/
theorem dysonPhillipsTerm_id_eq (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (StronglyContinuousSemigroup.id ℝ).dysonPhillipsTerm (ContinuousLinearMap.id ℝ ℝ) n t =
      (t ^ n / (n.factorial : ℝ)) • ContinuousLinearMap.id ℝ ℝ := by
  ext; simp [dysonPhillipsTerm_id_apply n ht]

/-- Exact operator-norm attainment `‖S_n(t)‖ = t ^ n / n!` for `S₀ = id` and `H = id` on `ℝ` at
`0 ≤ t`, confirming sharpness of `ContractionSemigroup.norm_dysonPhillipsTerm_le`. -/
theorem norm_dysonPhillipsTerm_id (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖(StronglyContinuousSemigroup.id ℝ).dysonPhillipsTerm (ContinuousLinearMap.id ℝ ℝ) n t‖ =
      t ^ n / (n.factorial : ℝ) := by
  have hnn : 0 ≤ t ^ n / (n.factorial : ℝ) := by positivity
  rw [dysonPhillipsTerm_id_eq n ht, norm_smul, Real.norm_eq_abs, abs_of_nonneg hnn,
    ContinuousLinearMap.norm_id, mul_one]

/-- **Sharpness of the `‖x‖` factor in the vector-norm Dyson–Phillips remainder bound**: on `ℝ`,
for `S₀ = StronglyContinuousSemigroup.id ℝ` (`HasGrowthBound 0 1`), perturbation `H = id`, and
`S = StronglyContinuousSemigroup.ofBounded H` (`S.generator = H +ᵥ S₀.generator`), at `n = 0`,
`t = 1`, and `x = 2 : ℝ`, `‖S(1) x - S₀(1) x‖ = 2 * (e - 1)` strictly exceeds the unscaled bound
`‖H‖ ^ 1 * 1 ^ 1 * exp (1 * ‖H‖) / 1! = e`. -/
theorem not_norm_realOperator_apply_sub_sum_dysonPhillipsTerm_le_without_norm :
    let S₀ := StronglyContinuousSemigroup.id ℝ
    let H := ContinuousLinearMap.id ℝ ℝ
    let S := StronglyContinuousSemigroup.ofBounded H
    S₀.HasGrowthBound 0 1 ∧ S.generator = (H : ℝ →ₗ[ℝ] ℝ) +ᵥ S₀.generator ∧
      ¬ (‖S.realOperator 1 (2 : ℝ) -
            ∑ k ∈ Finset.range (0 + 1), S₀.dysonPhillipsTerm H k 1 (2 : ℝ)‖ ≤
          ‖H‖ ^ (0 + 1) * (1 : ℝ) ^ (0 + 1) * Real.exp (1 * ‖H‖) /
            ((0 + 1).factorial : ℝ)) := by
  dsimp only
  let S₀ := StronglyContinuousSemigroup.id ℝ
  let H := ContinuousLinearMap.id ℝ ℝ
  let S := StronglyContinuousSemigroup.ofBounded H
  have hgen : S.generator = (H : ℝ →ₗ[ℝ] ℝ) +ᵥ S₀.generator := by
    rw [StronglyContinuousSemigroup.ofBounded_generator,
      StronglyContinuousSemigroup.id_generator_eq_zero]
    refine LinearPMap.ext rfl fun x _ _ ↦ ?_
    simp only [LinearPMap.vadd_apply, LinearPMap.zero_apply, add_zero]; rfl
  refine ⟨StronglyContinuousSemigroup.id_hasGrowthBound, hgen, ?_⟩
  have hS1 : S.realOperator 1 (2 : ℝ) = Real.exp 1 * 2 := by
    have hs1 := StronglyContinuousSemigroup.hasSum_dysonPhillipsTerm_apply_of_generator_eq_vadd
      hgen (zero_le_one : (0 : ℝ) ≤ 1) (2 : ℝ)
    have hs2 : HasSum (fun k : ℕ ↦ S₀.dysonPhillipsTerm H k 1 (2 : ℝ)) (Real.exp 1 * 2) := by
      refine ((hasSum_pow_div_factorial 1).mul_right 2).congr_fun fun k ↦ ?_
      simpa only [S₀, H] using dysonPhillipsTerm_id_apply k zero_le_one (2 : ℝ)
    exact hs1.unique hs2
  have hsum0 : (∑ k ∈ Finset.range (0 + 1), S₀.dysonPhillipsTerm H k 1 (2 : ℝ)) = 2 := by
    simp [S₀, H, id_realOperator_eq_id]
  have hnormH : ‖H‖ = 1 := ContinuousLinearMap.norm_id
  have hexp_gt_two : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  rw [hS1, hsum0, hnormH, Real.norm_eq_abs, abs_of_pos (by linarith)]
  norm_num; linarith

end OperatorSemigroup

