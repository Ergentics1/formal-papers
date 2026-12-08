module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Matrix.Block
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Data.Matrix.Mul
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Slack-Variable Augmented Lagrangian Formulation and $C^1 \setminus C^2$ Elimination

This module develops the mathematical foundations of slack-variable Augmented Lagrangian
formulations for box- and inequality-constrained nonlinear programs on coordinate spaces
`ι → ℝ`:

1. **Box clamping projection**: `AugmentedLagrangian.clampBox` onto `Set.Icc l b`, its
   coordinatewise `clampBox_def` / `clampBox_apply` / `clampBox_mem_Icc` / `clampBox_eq_self`
   API, Euclidean variational inequality characterization `eq_clampBox_iff`, and minimum squared
   distance characterization `isMinOn_dotProduct_sub_sq_iff`.
2. **Slack-equality NLP reformulation**: exact feasibility, global optimality (`IsMinOn`), and
   local optimality (`IsLocalMinOn`) equivalence between two-sided inequality-constrained NLPs
   `u ∈ Set.Icc uMin uMax ∧ c u ∈ Set.Icc sMin sMax` and slack-equality NLPs
   `u ∈ Set.Icc uMin uMax ∧ s ∈ Set.Icc sMin sMax ∧ c u - s = 0`, together with the asymmetric
   upper-bound equivalence under `0 ≤ h u` on `Set.Icc uMin uMax` and a `Fin 2` witness showing
   strict inclusion when `h` takes negative values.
3. **Augmented Lagrangian and Rockafellar–Bertsekas $C^1 \setminus C^2$ elimination**:
   `AugmentedLagrangian.augLagObjective`, $C^n$ regularity, unique closed-form slack minimizer
   `AugmentedLagrangian.optimalSlack`, eliminated objective `AugmentedLagrangian.eliminatedAugLag`,
   and a concrete `Fin 1 → ℝ` $C^1 \setminus C^2$ sharpness witness.
4. **First- and second-order callbacks and positive diagonal scaling**: exact joint first and
   second Fréchet derivatives of `augLagObjective` in `(u, s)`, coordinate Jacobian and Hessian
   matrices, exact `2 × 2` block Hessian `AugmentedLagrangian.augLagBlockHessian` proved equal
   to the true second Fréchet derivative matrix of `augLagObjective`, Schwarz symmetry, the
   distinct Gauss–Newton approximation `AugmentedLagrangian.gaussNewtonBlockHessian`, exact
   curvature gap, quadratic form, coincidence under affine constraints or vanishing shifted
   multipliers, separation witness, and positive diagonal scaling invariance.

## Main declarations

- `AugmentedLagrangian.clampBox`, `AugmentedLagrangian.clampBox_def`,
  `AugmentedLagrangian.clampBox_apply`, `AugmentedLagrangian.clampBox_mem_Icc`,
  `AugmentedLagrangian.clampBox_eq_self`, `AugmentedLagrangian.eq_clampBox_iff`,
  `AugmentedLagrangian.isMinOn_dotProduct_sub_sq_iff`.
- `AugmentedLagrangian.twoSidedFeasibleSet`, `AugmentedLagrangian.slackFeasibleSet`,
  `AugmentedLagrangian.image_fst_slackFeasibleSet`,
  `AugmentedLagrangian.isMinOn_twoSidedFeasibleSet_iff`,
  `AugmentedLagrangian.isLocalMinOn_twoSidedFeasibleSet_iff`,
  `AugmentedLagrangian.mem_asymIneq_iff_exists_nonneg_slack`,
  `AugmentedLagrangian.exists_strict_ssubset_nonneg_slack_fin2`.
- `AugmentedLagrangian.augLagObjective`, `AugmentedLagrangian.augLagObjective_def`,
  `AugmentedLagrangian.augLagObjective_of_eq`, `AugmentedLagrangian.contDiff_augLagObjective`,
  `AugmentedLagrangian.optimalSlack`, `AugmentedLagrangian.isMinOn_augLagObjective_iff`,
  `AugmentedLagrangian.eliminatedAugLag`,
  `AugmentedLagrangian.exists_contDiff_one_not_differentiableAt_fderiv_eliminatedAugLag`.
- `AugmentedLagrangian.hasFDerivAt_augLagObjective`,
  `AugmentedLagrangian.jacobianMatrix`, `AugmentedLagrangian.hessianMatrix`,
  `AugmentedLagrangian.primalLagrangianHessian`,
  `AugmentedLagrangian.hasFDerivAt_fderiv_augLagObjective`,
  `AugmentedLagrangian.fderiv_fderiv_augLagObjective_apply`,
  `AugmentedLagrangian.augLagBlockHessian`,
  `AugmentedLagrangian.fderiv_fderiv_augLagObjective_eq_mulVec`,
  `AugmentedLagrangian.augLagBlockHessian_eq_fromBlocks`,
  `AugmentedLagrangian.isSymm_augLagBlockHessian`,
  `AugmentedLagrangian.gaussNewtonBlockHessian`,
  `AugmentedLagrangian.isSymm_gaussNewtonBlockHessian`,
  `AugmentedLagrangian.gaussNewtonBlockHessian_quadForm`,
  `AugmentedLagrangian.augLagBlockHessian_sub_gaussNewtonBlockHessian`,
  `AugmentedLagrangian.augLagBlockHessian_eq_gaussNewtonBlockHessian`,
  `AugmentedLagrangian.augLagBlockHessian_eq_gaussNewtonBlockHessian_of_affine`,
  `AugmentedLagrangian.augLagBlockHessian_eq_gaussNewtonBlockHessian_of_feasible_zero_dual`,
  `AugmentedLagrangian.exists_augLagBlockHessian_ne_gaussNewtonBlockHessian`,
  `AugmentedLagrangian.scaledFeasibleSet_eq`,
  `AugmentedLagrangian.isMinOn_scaled_iff`,
  `AugmentedLagrangian.isLocalMinOn_scaled_iff`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Matrix Topology

namespace AugmentedLagrangian

/-! ### 1. Box Clamping Projection and Euclidean Variational Characterization -/

section BoxClamping

/-- Coordinatewise projection (clamping) of `x : ι → ℝ` onto the box `Set.Icc l b`. -/
def clampBox {ι : Type*} (l b x : ι → ℝ) : ι → ℝ :=
  fun i ↦ max (l i) (min (b i) (x i))

lemma clampBox_def {ι : Type*} (l b x : ι → ℝ) :
    clampBox l b x = fun i ↦ max (l i) (min (b i) (x i)) :=
  rfl

@[simp, grind =] lemma clampBox_apply {ι : Type*} (l b x : ι → ℝ) (i : ι) :
    clampBox l b x i = max (l i) (min (b i) (x i)) :=
  rfl

/-- Whenever `l ≤ b`, `clampBox l b x` belongs to `Set.Icc l b`. -/
theorem clampBox_mem_Icc {ι : Type*} {l b : ι → ℝ} (hlb : l ≤ b) (x : ι → ℝ) :
    clampBox l b x ∈ Set.Icc l b :=
  ⟨fun i ↦ le_max_left (l i) _, fun i ↦ max_le (hlb i) (min_le_left (b i) _)⟩

/-- Every point `x ∈ Set.Icc l b` is fixed by `clampBox l b`. -/
@[simp] theorem clampBox_eq_self {ι : Type*} {l b x : ι → ℝ} (hx : x ∈ Set.Icc l b) :
    clampBox l b x = x := by
  ext i
  rw [clampBox_apply, min_eq_right (hx.2 i), max_eq_right (hx.1 i)]

/-- On a closed interval `l ≤ b`, `y = clampBox l b x` if and only if `y ∈ Set.Icc l b` and
`0 ≤ (y - x) ⬝ᵥ (q - y)` for all `q ∈ Set.Icc l b`. -/
theorem eq_clampBox_iff {ι : Type*} [Fintype ι] {l b : ι → ℝ} (hlb : l ≤ b)
    (x p : ι → ℝ) :
    p = clampBox l b x ↔ p ∈ Set.Icc l b ∧ ∀ q ∈ Set.Icc l b, 0 ≤ (p - x) ⬝ᵥ (q - p) := by
  classical
  constructor
  · rintro rfl
    refine ⟨clampBox_mem_Icc hlb x, fun q hq ↦ Finset.sum_nonneg fun i _ ↦ ?_⟩
    rw [Pi.sub_apply, Pi.sub_apply, clampBox_apply]
    rcases le_total (x i) (l i) with hxl | hxl
    · have hmin : min (b i) (x i) = x i := min_eq_right (hxl.trans (hlb i))
      rw [hmin, max_eq_left hxl]
      nlinarith [hq.1 i]
    · rcases le_total (b i) (x i) with hbx | hxb
      · rw [min_eq_left hbx, max_eq_right (hlb i)]
        nlinarith [hq.2 i]
      · rw [min_eq_right hxb, max_eq_right hxl, sub_self, zero_mul]
  · rintro ⟨hp, hvar⟩
    ext i
    rw [clampBox_apply]
    have htest : ∀ t : ℝ, l i ≤ t → t ≤ b i → 0 ≤ (p i - x i) * (t - p i) := by
      intro t ht1 ht2
      let q : ι → ℝ := Function.update p i t
      have hq : q ∈ Set.Icc l b :=
        ⟨fun j ↦ by
          by_cases hj : j = i
          · subst hj; simpa [q] using ht1
          · simpa [q, hj] using hp.1 j,
         fun j ↦ by
          by_cases hj : j = i
          · subst hj; simpa [q] using ht2
          · simpa [q, hj] using hp.2 j⟩
      have hdot := hvar q hq
      have hsum : (p - x) ⬝ᵥ (q - p) = (p i - x i) * (t - p i) := by
        rw [dotProduct, Finset.sum_eq_single i]
        · simp [q]
        · intro j _ hji
          simp [q, hji]
        · intro hi_abs
          exact (hi_abs (Finset.mem_univ i)).elim
      rwa [hsum] at hdot
    rcases lt_trichotomy (x i) (p i) with hxp | hxp | hxp
    · have hp_eq : p i = l i := by
        have hmul := htest (l i) le_rfl (hlb i)
        have : l i - p i ≥ 0 := nonneg_of_mul_nonneg_right hmul (sub_pos.mpr hxp)
        exact le_antisymm (by linarith) (hp.1 i)
      rw [hp_eq] at hxp ⊢
      rw [min_eq_right (hxp.le.trans (hlb i)), max_eq_left hxp.le]
    · rw [hxp, min_eq_right (hp.2 i), max_eq_right (hp.1 i)]
    · have hp_eq : p i = b i := by
        have hmul := htest (b i) (hlb i) le_rfl
        have : p i - b i ≥ 0 := by nlinarith
        exact le_antisymm (hp.2 i) (by linarith)
      rw [hp_eq] at hxp ⊢
      rw [min_eq_left hxp.le, max_eq_right (hlb i)]

/-- `p = clampBox l b x` if and only if `p ∈ Set.Icc l b` and `p` minimizes squared Euclidean
distance `q ↦ (q - x) ⬝ᵥ (q - x)` over `Set.Icc l b`. -/
theorem isMinOn_dotProduct_sub_sq_iff {ι : Type*} [Fintype ι] {l b : ι → ℝ} (hlb : l ≤ b)
    (x p : ι → ℝ) :
    (p ∈ Set.Icc l b ∧ IsMinOn (fun q ↦ (q - x) ⬝ᵥ (q - x)) (Set.Icc l b) p) ↔
      p = clampBox l b x := by
  constructor
  · rintro ⟨hp, hmin⟩
    rw [eq_clampBox_iff hlb]
    refine ⟨hp, fun q hq ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    let t : ℝ := min 1 (-((p - x) ⬝ᵥ (q - p)) / ((q - p) ⬝ᵥ (q - p)))
    have hq_ne : 0 < (q - p) ⬝ᵥ (q - p) := by
      have hnonneg : 0 ≤ (q - p) ⬝ᵥ (q - p) :=
        Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (q i - p i)
      refine lt_of_le_of_ne hnonneg ?_
      intro hzero
      have hqp : q - p = 0 := by
        ext i
        have hi : (q i - p i) * (q i - p i) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg (q j - p j))).mp
            hzero.symm i (Finset.mem_univ i)
        exact mul_self_eq_zero.mp hi
      rw [hqp, dotProduct_zero] at hlt
      exact hlt.false
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hlt) hq_ne)
    have ht_le : t ≤ 1 := min_le_left 1 _
    let r : ι → ℝ := (1 - t) • p + t • q
    have hr_mem : r ∈ Set.Icc l b := by
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · have h1 := mul_le_mul_of_nonneg_left (hp.1 i) (sub_nonneg.mpr ht_le)
        have h2 := mul_le_mul_of_nonneg_left (hq.1 i) ht_pos.le
        simp only [r, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      · have h1 := mul_le_mul_of_nonneg_left (hp.2 i) (sub_nonneg.mpr ht_le)
        have h2 := mul_le_mul_of_nonneg_left (hq.2 i) ht_pos.le
        simp only [r, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
    have hdiff : r - x = (p - x) + t • (q - p) := by
      ext i
      simp only [r, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hexpand : (r - x) ⬝ᵥ (r - x) =
        (p - x) ⬝ᵥ (p - x) + 2 * t * ((p - x) ⬝ᵥ (q - p)) +
          t ^ 2 * ((q - p) ⬝ᵥ (q - p)) := by
      rw [hdiff, dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_smul,
        smul_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, dotProduct_comm (q - p) (p - x)]
      ring
    have ht_bound : t * ((q - p) ⬝ᵥ (q - p)) ≤ -((p - x) ⬝ᵥ (q - p)) := by
      have hle : t ≤ -((p - x) ⬝ᵥ (q - p)) / ((q - p) ⬝ᵥ (q - p)) := min_le_right 1 _
      exact (le_div_iff₀ hq_ne).mp hle
    have hstrict : (r - x) ⬝ᵥ (r - x) < (p - x) ⬝ᵥ (p - x) := by
      rw [hexpand]
      nlinarith
    have hmin_r : (p - x) ⬝ᵥ (p - x) ≤ (r - x) ⬝ᵥ (r - x) := hmin hr_mem
    linarith
  · intro hp_eq
    obtain ⟨hp, hvar⟩ := (eq_clampBox_iff hlb x p).mp hp_eq
    refine ⟨hp, fun q hq ↦ ?_⟩
    have hdiff : q - x = (p - x) + (q - p) := by ext i; simp
    have hexpand : (q - x) ⬝ᵥ (q - x) =
        (p - x) ⬝ᵥ (p - x) + 2 * ((p - x) ⬝ᵥ (q - p)) + (q - p) ⬝ᵥ (q - p) := by
      rw [hdiff, dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_comm (q - p) (p - x)]
      ring
    have h1 : 0 ≤ (p - x) ⬝ᵥ (q - p) := hvar q hq
    have h2 : 0 ≤ (q - p) ⬝ᵥ (q - p) := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (q i - p i)
    have hle : (p - x) ⬝ᵥ (p - x) ≤ (q - x) ⬝ᵥ (q - x) := by
      rw [hexpand]
      linarith
    exact hle

end BoxClamping

/-! ### 2. Slack-Equality Reformulation of Inequality-Constrained NLPs -/

section SlackReformulation

/-- Feasible set for two-sided inequality constraints: `u ∈ [uMin, uMax]` and
`c u ∈ [sMin, sMax]`. -/
def twoSidedFeasibleSet {UIdx MIdx : Type*}
    (c : (UIdx → ℝ) → (MIdx → ℝ)) (uMin uMax : UIdx → ℝ) (sMin sMax : MIdx → ℝ) :
    Set (UIdx → ℝ) :=
  {u | u ∈ Set.Icc uMin uMax ∧ c u ∈ Set.Icc sMin sMax}

@[simp, grind =] lemma mem_twoSidedFeasibleSet_iff {UIdx MIdx : Type*}
    {c : (UIdx → ℝ) → (MIdx → ℝ)} {uMin uMax : UIdx → ℝ} {sMin sMax : MIdx → ℝ} {u : UIdx → ℝ} :
    u ∈ twoSidedFeasibleSet c uMin uMax sMin sMax ↔
      u ∈ Set.Icc uMin uMax ∧ c u ∈ Set.Icc sMin sMax :=
  Iff.rfl

/-- Feasible set for the slack-equality reformulation: `(u, s)` with `u ∈ [uMin, uMax]`,
`s ∈ [sMin, sMax]`, and `c u - s = 0`. -/
def slackFeasibleSet {UIdx MIdx : Type*}
    (c : (UIdx → ℝ) → (MIdx → ℝ)) (uMin uMax : UIdx → ℝ) (sMin sMax : MIdx → ℝ) :
    Set ((UIdx → ℝ) × (MIdx → ℝ)) :=
  {p | p.1 ∈ Set.Icc uMin uMax ∧ p.2 ∈ Set.Icc sMin sMax ∧ c p.1 - p.2 = 0}

@[simp, grind =] lemma mem_slackFeasibleSet_iff {UIdx MIdx : Type*}
    {c : (UIdx → ℝ) → (MIdx → ℝ)} {uMin uMax : UIdx → ℝ} {sMin sMax : MIdx → ℝ}
    {p : (UIdx → ℝ) × (MIdx → ℝ)} :
    p ∈ slackFeasibleSet c uMin uMax sMin sMax ↔
      p.1 ∈ Set.Icc uMin uMax ∧ p.2 ∈ Set.Icc sMin sMax ∧ c p.1 - p.2 = 0 :=
  Iff.rfl

/-- The first-coordinate projection of `slackFeasibleSet` equals `twoSidedFeasibleSet`. -/
@[simp] theorem image_fst_slackFeasibleSet {UIdx MIdx : Type*}
    (c : (UIdx → ℝ) → (MIdx → ℝ)) (uMin uMax : UIdx → ℝ) (sMin sMax : MIdx → ℝ) :
    Prod.fst '' slackFeasibleSet c uMin uMax sMin sMax =
      twoSidedFeasibleSet c uMin uMax sMin sMax := by
  ext u
  constructor
  · rintro ⟨⟨u', s⟩, ⟨hu', hs, hcs⟩, rfl⟩
    have hs_eq : s = c u' := (sub_eq_zero.mp hcs).symm
    exact ⟨hu', hs_eq ▸ hs⟩
  · rintro ⟨hu, hc⟩
    exact ⟨(u, c u), ⟨hu, hc, sub_self (c u)⟩, rfl⟩

/-- Global optimality equivalence between the two-sided inequality NLP and the slack-equality
NLP: `u` minimizes `f` on `twoSidedFeasibleSet` if and only if `(u, c u)` minimizes `(u, s) ↦ f u`
on `slackFeasibleSet`. -/
theorem isMinOn_twoSidedFeasibleSet_iff {UIdx MIdx : Type*}
    (f : (UIdx → ℝ) → ℝ) (c : (UIdx → ℝ) → (MIdx → ℝ))
    (uMin uMax : UIdx → ℝ) (sMin sMax : MIdx → ℝ) {u : UIdx → ℝ} :
    IsMinOn f (twoSidedFeasibleSet c uMin uMax sMin sMax) u ↔
      IsMinOn (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ f p.1)
        (slackFeasibleSet c uMin uMax sMin sMax) (u, c u) := by
  constructor
  · intro hmin ⟨v, s⟩ ⟨hv, hs, hcs⟩
    have hs_eq : s = c v := (sub_eq_zero.mp hcs).symm
    exact hmin ⟨hv, hs_eq ▸ hs⟩
  · intro hmin v ⟨hv, hcv⟩
    exact hmin (a := (v, c v)) ⟨hv, hcv, sub_self (c v)⟩

/-- Local optimality equivalence between the two-sided inequality NLP and the slack-equality NLP
when `c` is continuous at `u`. -/
theorem isLocalMinOn_twoSidedFeasibleSet_iff {UIdx MIdx : Type*}
    (f : (UIdx → ℝ) → ℝ) {c : (UIdx → ℝ) → (MIdx → ℝ)}
    (uMin uMax : UIdx → ℝ) (sMin sMax : MIdx → ℝ) {u : UIdx → ℝ} (hc : ContinuousAt c u) :
    IsLocalMinOn f (twoSidedFeasibleSet c uMin uMax sMin sMax) u ↔
      IsLocalMinOn (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ f p.1)
        (slackFeasibleSet c uMin uMax sMin sMax) (u, c u) := by
  constructor
  · intro hloc
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hloc ⊢
    rcases (Filter.eventually_iff_exists_mem).mp hloc with ⟨U, hU, hle⟩
    refine Filter.eventually_iff_exists_mem.mpr ⟨U ×ˢ Set.univ,
      prod_mem_nhds hU Filter.univ_mem, ?_⟩
    rintro ⟨v, s⟩ ⟨hvU, _⟩ ⟨hv, hs, hcs⟩
    have hs_eq : s = c v := (sub_eq_zero.mp hcs).symm
    exact hle v hvU ⟨hv, hs_eq ▸ hs⟩
  · intro hloc
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hloc ⊢
    have hcont : ContinuousAt (fun v ↦ (v, c v)) u := continuousAt_id.prodMk hc
    have hpull := hcont.tendsto.eventually hloc
    filter_upwards [hpull] with v hv ⟨hv_box, hcv_box⟩
    exact hv ⟨hv_box, hcv_box, sub_self (c v)⟩

/-- When `h u ≥ 0` on the control box `Set.Icc uMin uMax`, replacing the one-sided inequality
`h u ≤ hMax` by `∃ s ∈ Set.Icc 0 hMax, h u = s` is exact. -/
theorem mem_asymIneq_iff_exists_nonneg_slack {UIdx HIdx : Type*}
    {h : (UIdx → ℝ) → (HIdx → ℝ)} {uMin uMax : UIdx → ℝ} {hMax : HIdx → ℝ}
    (hh : ∀ u ∈ Set.Icc uMin uMax, 0 ≤ h u) {u : UIdx → ℝ} :
    (u ∈ Set.Icc uMin uMax ∧ h u ≤ hMax) ↔
      (u ∈ Set.Icc uMin uMax ∧ ∃ s ∈ Set.Icc (0 : HIdx → ℝ) hMax, h u = s) := by
  constructor
  · rintro ⟨hu, hle⟩
    exact ⟨hu, h u, ⟨hh u hu, hle⟩, rfl⟩
  · rintro ⟨hu, s, hs, rfl⟩
    exact ⟨hu, hs.2⟩

/-- Sharpness witness for asymmetric upper-bound slack reformulation: on `Fin 2`, when a
constraint `h` takes a strictly negative value on `Set.Icc uMin uMax`, imposing `0 ≤ s` makes
the slack-feasible projection a strict subset (`⊂`) of `{u ∈ Set.Icc uMin uMax | h u ≤ hMax}`. -/
theorem exists_strict_ssubset_nonneg_slack_fin2 :
    ∃ (h : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (uMin uMax hMax : Fin 2 → ℝ),
      uMin ≤ uMax ∧ (0 : Fin 2 → ℝ) ≤ hMax ∧
      {u ∈ Set.Icc uMin uMax | ∃ s ∈ Set.Icc (0 : Fin 2 → ℝ) hMax, h u = s} ⊂
        {u ∈ Set.Icc uMin uMax | h u ≤ hMax} := by
  refine ⟨fun u ↦ u, fun _ ↦ -1, fun _ ↦ 1, fun _ ↦ 1,
    fun _ ↦ by norm_num, fun _ ↦ zero_le_one, ?_⟩
  rw [Set.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · rintro u ⟨hu, s, hs, rfl⟩
    exact ⟨hu, hs.2⟩
  · intro heq
    have hmem : (fun _ : Fin 2 ↦ (-1 : ℝ)) ∈
        {u ∈ Set.Icc (fun _ : Fin 2 ↦ (-1 : ℝ)) (fun _ ↦ 1) | u ≤ fun _ ↦ 1} :=
      ⟨⟨fun _ ↦ le_rfl, fun _ ↦ by norm_num⟩, fun _ ↦ by norm_num⟩
    rw [← heq] at hmem
    rcases hmem with ⟨_, s, hs, hs_eq⟩
    have h0 := congr_fun hs_eq 0
    have hs0 : (0 : ℝ) ≤ s 0 := hs.1 0
    linarith

end SlackReformulation

/-! ### 3. Slack-Explicit Augmented Lagrangian and $C^1 \setminus C^2$ Elimination -/

section AugmentedLagrangianAndElimination

/-- Slack-explicit Augmented Lagrangian objective:
$L_\rho(u, s; y) = f(u) + y^\top (c(u) - s) + \frac{\rho}{2} (c(u) - s) \cdot (c(u) - s)$. -/
def augLagObjective {UIdx MIdx : Type*} [Fintype MIdx]
    (f : (UIdx → ℝ) → ℝ) (c : (UIdx → ℝ) → (MIdx → ℝ))
    (y : MIdx → ℝ) (ρ : ℝ) (u : UIdx → ℝ) (s : MIdx → ℝ) : ℝ :=
  f u + y ⬝ᵥ (c u - s) + (ρ / 2) * ((c u - s) ⬝ᵥ (c u - s))

lemma augLagObjective_def {UIdx MIdx : Type*} [Fintype MIdx]
    (f : (UIdx → ℝ) → ℝ) (c : (UIdx → ℝ) → (MIdx → ℝ))
    (y : MIdx → ℝ) (ρ : ℝ) (u : UIdx → ℝ) (s : MIdx → ℝ) :
    augLagObjective f c y ρ u s =
      f u + y ⬝ᵥ (c u - s) + (ρ / 2) * ((c u - s) ⬝ᵥ (c u - s)) :=
  rfl

/-- On the constraint manifold `c u = s`, `augLagObjective` collapses to `f u`. -/
@[simp] theorem augLagObjective_of_eq {UIdx MIdx : Type*} [Fintype MIdx]
    (f : (UIdx → ℝ) → ℝ) (c : (UIdx → ℝ) → (MIdx → ℝ))
    (y : MIdx → ℝ) (ρ : ℝ) {u : UIdx → ℝ} {s : MIdx → ℝ} (hcs : c u = s) :
    augLagObjective f c y ρ u s = f u := by
  simp [augLagObjective_def, hcs]

/-- Joint `C^n` smoothness of `(u, s) ↦ augLagObjective f c y ρ u s` when `f` and `c` are `C^n`
and `UIdx`, `MIdx` are finite. -/
theorem contDiff_augLagObjective {UIdx MIdx : Type*} [Fintype UIdx] [Fintype MIdx]
    {n : WithTop ℕ∞} {f : (UIdx → ℝ) → ℝ} {c : (UIdx → ℝ) → (MIdx → ℝ)}
    (hf : ContDiff ℝ n f) (hc : ContDiff ℝ n c) (y : MIdx → ℝ) (ρ : ℝ) :
    ContDiff ℝ n (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ augLagObjective f c y ρ p.1 p.2) := by
  have hc_fst : ContDiff ℝ n (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ c p.1) := hc.comp contDiff_fst
  have hdiff : ContDiff ℝ n (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ c p.1 - p.2) :=
    hc_fst.sub contDiff_snd
  have hcoord : ∀ i : MIdx, ContDiff ℝ n (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ c p.1 i - p.2 i) :=
    fun i ↦ (contDiff_pi.mp hdiff i)
  have hlin : ContDiff ℝ n (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ y ⬝ᵥ (c p.1 - p.2)) :=
    ContDiff.sum fun i _ ↦ contDiff_const.mul (hcoord i)
  have hquad : ContDiff ℝ n
      (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ (ρ / 2) * ((c p.1 - p.2) ⬝ᵥ (c p.1 - p.2))) :=
    contDiff_const.mul (ContDiff.sum fun i _ ↦ (hcoord i).mul (hcoord i))
  exact ((hf.comp contDiff_fst).add hlin).add hquad

/-- Closed-form Rockafellar–Bertsekas optimal bounded slack vector
`s*(u) = clampBox sMin sMax (c u + ρ⁻¹ • y)`. -/
def optimalSlack {UIdx MIdx : Type*}
    (c : (UIdx → ℝ) → (MIdx → ℝ)) (y : MIdx → ℝ) (ρ : ℝ)
    (sMin sMax : MIdx → ℝ) (u : UIdx → ℝ) : MIdx → ℝ :=
  clampBox sMin sMax (c u + ρ⁻¹ • y)

lemma optimalSlack_def {UIdx MIdx : Type*}
    (c : (UIdx → ℝ) → (MIdx → ℝ)) (y : MIdx → ℝ) (ρ : ℝ)
    (sMin sMax : MIdx → ℝ) (u : UIdx → ℝ) :
    optimalSlack c y ρ sMin sMax u = clampBox sMin sMax (c u + ρ⁻¹ • y) :=
  rfl

@[simp, grind =] lemma optimalSlack_apply {UIdx MIdx : Type*}
    (c : (UIdx → ℝ) → (MIdx → ℝ)) (y : MIdx → ℝ) (ρ : ℝ)
    (sMin sMax : MIdx → ℝ) (u : UIdx → ℝ) (i : MIdx) :
    optimalSlack c y ρ sMin sMax u i = max (sMin i) (min (sMax i) (c u i + ρ⁻¹ * y i)) :=
  rfl

private lemma augLagObjective_eq_sq_add {UIdx MIdx : Type*} [Fintype MIdx]
    (f : (UIdx → ℝ) → ℝ) (c : (UIdx → ℝ) → (MIdx → ℝ)) (y : MIdx → ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (s : MIdx → ℝ) (u0 : UIdx → ℝ) :
    augLagObjective f c y ρ u0 s =
      (ρ / 2) * ((s - (c u0 + ρ⁻¹ • y)) ⬝ᵥ (s - (c u0 + ρ⁻¹ • y))) +
        (f u0 - (2 * ρ)⁻¹ * (y ⬝ᵥ y)) := by
  simp only [augLagObjective_def, dotProduct, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  have hsum :
      (∑ x : MIdx, y x * (c u0 x - s x)) +
        (∑ i : MIdx, ρ / 2 * ((c u0 i - s i) * (c u0 i - s i))) =
      (∑ i : MIdx, ρ / 2 * ((s i - (c u0 i + ρ⁻¹ * y i)) * (s i - (c u0 i + ρ⁻¹ * y i)))) -
        (∑ i : MIdx, (2 * ρ)⁻¹ * (y i * y i)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hρ]
    ring
  linarith

/-- For `0 < ρ` and `sMin ≤ sMax`, `optimalSlack c y ρ sMin sMax u` is the unique minimizer of
`s ↦ augLagObjective f c y ρ u s` over `Set.Icc sMin sMax`. -/
theorem isMinOn_augLagObjective_iff {UIdx MIdx : Type*} [Fintype MIdx]
    (f : (UIdx → ℝ) → ℝ) (c : (UIdx → ℝ) → (MIdx → ℝ)) (y : MIdx → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    {sMin sMax : MIdx → ℝ} (hs : sMin ≤ sMax) (u : UIdx → ℝ) (s : MIdx → ℝ) :
    (s ∈ Set.Icc sMin sMax ∧
      IsMinOn (fun w ↦ augLagObjective f c y ρ u w) (Set.Icc sMin sMax) s) ↔
      s = optimalSlack c y ρ sMin sMax u := by
  rw [optimalSlack_def, ← isMinOn_dotProduct_sub_sq_iff hs (c u + ρ⁻¹ • y) s]
  have hρ2 : 0 < ρ / 2 := half_pos hρ
  constructor <;> rintro ⟨hs_mem, hmin⟩ <;> refine ⟨hs_mem, fun w hw ↦ ?_⟩
  · have hle : augLagObjective f c y ρ u s ≤ augLagObjective f c y ρ u w := hmin hw
    rw [augLagObjective_eq_sq_add f c y hρ.ne' w u,
      augLagObjective_eq_sq_add f c y hρ.ne' s u] at hle
    exact (mul_le_mul_iff_right₀ hρ2).mp (by linarith)
  · have hle : (s - (c u + ρ⁻¹ • y)) ⬝ᵥ (s - (c u + ρ⁻¹ • y)) ≤
        (w - (c u + ρ⁻¹ • y)) ⬝ᵥ (w - (c u + ρ⁻¹ • y)) := hmin hw
    have hmul := mul_le_mul_of_nonneg_left hle hρ2.le
    change augLagObjective f c y ρ u s ≤ augLagObjective f c y ρ u w
    rw [augLagObjective_eq_sq_add f c y hρ.ne' w u,
      augLagObjective_eq_sq_add f c y hρ.ne' s u]
    linarith

/-- Rockafellar–Bertsekas slack-eliminated Augmented Lagrangian objective:
`eliminatedAugLag f c y ρ sMin sMax u :=
  augLagObjective f c y ρ u (optimalSlack c y ρ sMin sMax u)`. -/
def eliminatedAugLag {UIdx MIdx : Type*} [Fintype MIdx]
    (f : (UIdx → ℝ) → ℝ) (c : (UIdx → ℝ) → (MIdx → ℝ)) (y : MIdx → ℝ) (ρ : ℝ)
    (sMin sMax : MIdx → ℝ) (u : UIdx → ℝ) : ℝ :=
  augLagObjective f c y ρ u (optimalSlack c y ρ sMin sMax u)

lemma eliminatedAugLag_def {UIdx MIdx : Type*} [Fintype MIdx]
    (f : (UIdx → ℝ) → ℝ) (c : (UIdx → ℝ) → (MIdx → ℝ)) (y : MIdx → ℝ) (ρ : ℝ)
    (sMin sMax : MIdx → ℝ) (u : UIdx → ℝ) :
    eliminatedAugLag f c y ρ sMin sMax u =
      augLagObjective f c y ρ u (optimalSlack c y ρ sMin sMax u) :=
  rfl

private def scalarUpperZeroSq (t : ℝ) : ℝ :=
  if t ≤ -1 then (1 / 2 : ℝ) * (t + 1) ^ 2
  else if t ≤ 0 then 0
  else (1 / 2 : ℝ) * t ^ 2

private def scalarUpperZeroSqDeriv (t : ℝ) : ℝ :=
  if t ≤ -1 then t + 1 else if t ≤ 0 then 0 else t

private lemma hasDerivAt_scalarPiecewisePos (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ if s ≤ 0 then (0 : ℝ) else (1 / 2) * s ^ 2)
      (if t ≤ 0 then 0 else t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h0 : (fun s : ℝ ↦ if s ≤ 0 then (0 : ℝ) else (1 / 2) * s ^ 2) =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [eventually_le_nhds ht] with s hs
      simp [hs]
    simp only [ht.le, ↓reduceIte]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h0
  · simp only [le_rfl, ↓reduceIte, hasDerivAt_iff_tendsto_slope]
    have hslope :
        (fun s : ℝ ↦ slope (fun x ↦ if x ≤ 0 then (0 : ℝ) else (1 / 2) * x ^ 2) 0 s) =ᶠ[𝓝[≠] 0]
          fun s : ℝ ↦ if s ≤ 0 then 0 else (1 / 2 : ℝ) * s := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      by_cases hle : s ≤ 0
      · simp [slope, hle]
      · simp only [slope, hle, ↓reduceIte, le_rfl, sub_zero, vsub_eq_sub, smul_eq_mul]
        field_simp [hs]
    refine Filter.Tendsto.congr' hslope.symm ?_
    have hlim : Filter.Tendsto (fun s : ℝ ↦ if s ≤ 0 then (0 : ℝ) else (1 / 2) * s)
        (𝓝 0) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with s hs
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
      rw [Real.dist_eq, sub_zero]
      split_ifs
      · simpa using hε
      · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith [(abs_lt.mp hs).1, (abs_lt.mp hs).2]
    exact hlim.mono_left nhdsWithin_le_nhds
  · have hpos : (fun s : ℝ ↦ if s ≤ 0 then (0 : ℝ) else (1 / 2) * s ^ 2) =ᶠ[𝓝 t]
        fun s : ℝ ↦ (1 / 2) * s ^ 2 := by
      filter_upwards [eventually_gt_nhds ht] with s hs
      simp [not_le.mpr hs]
    simp only [not_le.mpr ht, ↓reduceIte]
    have hd : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) t t := by
      convert (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ) using 1
      ring
    exact hd.congr_of_eventuallyEq hpos

private lemma hasDerivAt_scalarUpperZeroSq (t : ℝ) :
    HasDerivAt scalarUpperZeroSq (scalarUpperZeroSqDeriv t) t := by
  by_cases ht : (-1 : ℝ) < t
  · have hev : (fun s : ℝ ↦ if s ≤ 0 then (0 : ℝ) else (1 / 2) * s ^ 2) =ᶠ[𝓝 t]
        scalarUpperZeroSq := by
      filter_upwards [eventually_gt_nhds ht] with s hs
      simp only [scalarUpperZeroSq, not_le.mpr hs, ↓reduceIte]
    simpa [scalarUpperZeroSqDeriv, not_le.mpr ht] using
      (hasDerivAt_scalarPiecewisePos t).congr_of_eventuallyEq hev.symm
  · have ht1 : t ≤ -1 := le_of_not_gt ht
    have hlt0 : t < 0 := lt_of_le_of_lt ht1 (by norm_num)
    have hev : (fun s : ℝ ↦ if -(s + 1) ≤ 0 then (0 : ℝ) else (1 / 2) * (-(s + 1)) ^ 2) =ᶠ[𝓝 t]
        scalarUpperZeroSq := by
      filter_upwards [eventually_lt_nhds hlt0] with s hs
      by_cases hs1 : s ≤ -1
      · rcases eq_or_lt_of_le hs1 with rfl | hlt1
        · norm_num [scalarUpperZeroSq]
        · have hpos : ¬ -(s + 1) ≤ 0 := by linarith
          simp only [scalarUpperZeroSq, hs1, ↓reduceIte, hpos]
          ring
      · have hle0 : -(s + 1) ≤ 0 := by linarith
        simp only [scalarUpperZeroSq, hs1, ↓reduceIte, hs.le, hle0]
    have hinner : HasDerivAt (fun s : ℝ ↦ -(s + 1)) (-1) t :=
      ((hasDerivAt_id t).add_const 1).neg
    have hcomp : HasDerivAt
        ((fun s : ℝ ↦ if s ≤ 0 then (0 : ℝ) else (1 / 2) * s ^ 2) ∘ fun s : ℝ ↦ -(s + 1))
        ((if -(t + 1) ≤ 0 then (0 : ℝ) else -(t + 1)) * -1) t :=
      (hasDerivAt_scalarPiecewisePos (-(t + 1))).comp t hinner
    have hd : HasDerivAt
        (fun s : ℝ ↦ if -(s + 1) ≤ 0 then (0 : ℝ) else (1 / 2) * (-(s + 1)) ^ 2)
        ((if -(t + 1) ≤ 0 then (0 : ℝ) else -(t + 1)) * -1) t := hcomp
    have hval : (if -(t + 1) ≤ 0 then (0 : ℝ) else -(t + 1)) * -1 = scalarUpperZeroSqDeriv t := by
      rcases eq_or_lt_of_le ht1 with rfl | hlt
      · norm_num [scalarUpperZeroSqDeriv]
      · have h1 : ¬ -(t + 1) ≤ 0 := by linarith
        simp only [scalarUpperZeroSqDeriv, hlt.le, ↓reduceIte, h1]
        ring
    rw [hval] at hd
    exact hd.congr_of_eventuallyEq hev.symm

private lemma continuous_scalarUpperZeroSqDeriv : Continuous scalarUpperZeroSqDeriv := by
  have heq : scalarUpperZeroSqDeriv = fun t : ℝ ↦ min (t + 1) 0 + max t 0 := by
    ext t
    simp only [scalarUpperZeroSqDeriv]
    split_ifs with h1 h2
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [min_eq_right (by linarith), max_eq_right h2, zero_add]
    · rw [min_eq_right (by linarith), max_eq_left (le_of_not_ge h2), zero_add]
  rw [heq]
  exact ((continuous_id.add continuous_const).min continuous_const).add
    (continuous_id.max continuous_const)

/-- Rockafellar–Bertsekas $C^1 \setminus C^2$ regularity sharpness theorem: for `c u = u` on
`Fin 1 → ℝ`, `f = 0`, `y = 0`, `ρ = 1`, and slack box `[-1, 0]`, the slack-explicit
`augLagObjective` is `C^∞`, and `eliminatedAugLag` is `C^1` (`ContDiff ℝ 1`), yet its Fréchet
derivative `fderiv ℝ (eliminatedAugLag ...)` is not differentiable at `0`. -/
theorem exists_contDiff_one_not_differentiableAt_fderiv_eliminatedAugLag :
    let f : (Fin 1 → ℝ) → ℝ := fun _ ↦ 0
    let c : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun u ↦ u
    let y : Fin 1 → ℝ := 0
    let sMin : Fin 1 → ℝ := fun _ ↦ -1
    let sMax : Fin 1 → ℝ := 0
    ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ augLagObjective f c y 1 p.1 p.2) ∧
    ContDiff ℝ 1 (eliminatedAugLag f c y 1 sMin sMax) ∧
    ¬ DifferentiableAt ℝ (fderiv ℝ (eliminatedAugLag f c y 1 sMin sMax)) 0 := by
  dsimp only
  have hCinf : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
        augLagObjective (fun _ : Fin 1 → ℝ ↦ 0) (fun u ↦ u) 0 1 p.1 p.2) :=
    contDiff_augLagObjective contDiff_const contDiff_id 0 1
  let p0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  have heq : eliminatedAugLag (fun _ : Fin 1 → ℝ ↦ 0) (fun u ↦ u) 0 1 (fun _ ↦ -1) 0 =
      scalarUpperZeroSq ∘ p0 := by
    ext u
    simp only [eliminatedAugLag_def, augLagObjective_def, optimalSlack_apply, Function.comp_apply,
      p0, ContinuousLinearMap.proj_apply, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Pi.sub_apply, Pi.zero_apply, mul_zero, zero_add, add_zero,
      scalarUpperZeroSq]
    change (0 : ℝ) * (u 0 - max (-1 : ℝ) (min (0 : ℝ) (u 0))) +
        1 / 2 * ((u 0 - max (-1 : ℝ) (min (0 : ℝ) (u 0))) *
          (u 0 - max (-1 : ℝ) (min (0 : ℝ) (u 0)))) =
      if u 0 ≤ -1 then 1 / 2 * (u 0 + 1) ^ 2 else if u 0 ≤ 0 then 0 else 1 / 2 * u 0 ^ 2
    by_cases h1 : u 0 ≤ -1
    · rw [min_eq_right (by linarith : u 0 ≤ 0), max_eq_left h1]
      simp only [h1, ↓reduceIte]; ring
    · by_cases h0 : u 0 ≤ 0
      · rw [min_eq_right h0, max_eq_right (le_of_not_ge h1)]
        simp only [h1, ↓reduceIte, h0]; ring
      · rw [min_eq_left (le_of_not_ge h0), max_eq_right (by norm_num : (-1 : ℝ) ≤ 0)]
        simp only [h1, ↓reduceIte, h0]; ring
  have hC1_scalar : ContDiff ℝ 1 scalarUpperZeroSq := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun t ↦ (hasDerivAt_scalarUpperZeroSq t).differentiableAt, ?_⟩
    have hfderiv_eq : fderiv ℝ scalarUpperZeroSq =
        fun t ↦ ContinuousLinearMap.toSpanSingleton ℝ (scalarUpperZeroSqDeriv t) := by
      ext t
      rw [(hasDerivAt_scalarUpperZeroSq t).hasFDerivAt.fderiv]
    rw [hfderiv_eq]
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp
      continuous_scalarUpperZeroSqDeriv
  have hC1 : ContDiff ℝ 1
      (eliminatedAugLag (fun _ : Fin 1 → ℝ ↦ 0) (fun u ↦ u) 0 1 (fun _ ↦ -1) 0) :=
    heq ▸ hC1_scalar.comp p0.contDiff
  refine ⟨hCinf, hC1, fun hdiff2 ↦ ?_⟩
  let e : ℝ →L[ℝ] (Fin 1 → ℝ) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (fun _ : Fin 1 ↦ (1 : ℝ))
  let g := eliminatedAugLag (fun _ : Fin 1 → ℝ ↦ 0) (fun u ↦ u) 0 1 (fun _ ↦ -1) 0
  have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ (fderiv ℝ g (e t)) (e 1)) 0 := by
    have hdiff2' : DifferentiableAt ℝ (fun x ↦ fderiv ℝ g x) (e 0) :=
      (map_zero e).symm ▸ hdiff2
    exact (ContinuousLinearMap.apply ℝ ℝ (e 1)).differentiableAt.comp _
      (hdiff2'.comp 0 e.differentiableAt)
  have hfun_eq : (fun t : ℝ ↦ (fderiv ℝ g (e t)) (e 1)) = scalarUpperZeroSqDeriv := by
    ext t
    change (fderiv ℝ (eliminatedAugLag (fun _ : Fin 1 → ℝ ↦ 0) (fun u ↦ u) 0 1 (fun _ ↦ -1) 0)
      (e t)) (e 1) = scalarUpperZeroSqDeriv t
    rw [heq]
    have hp0_et : p0 (e t) = t := by simp [p0, e]
    have hsc' : HasDerivAt scalarUpperZeroSq (scalarUpperZeroSqDeriv t) (p0 (e t)) := by
      simpa [hp0_et] using hasDerivAt_scalarUpperZeroSq t
    rw [(hsc'.hasFDerivAt.comp (e t) p0.hasFDerivAt).fderiv]
    simp [p0, e]
  rw [hfun_eq] at hcomp
  have hleft : HasDerivWithinAt scalarUpperZeroSqDeriv 0 (Set.Icc (-1 / 2 : ℝ) 0) 0 := by
    refine (hasDerivWithinAt_const (0 : ℝ) (Set.Icc (-1 / 2 : ℝ) 0) (0 : ℝ)).congr
      (fun x hx ↦ ?_) (by simp [scalarUpperZeroSqDeriv])
    have hx1 : ¬ x ≤ -1 := by linarith [hx.1]
    simp [scalarUpperZeroSqDeriv, hx1, hx.2]
  have hright : HasDerivWithinAt scalarUpperZeroSqDeriv 1 (Set.Ici (0 : ℝ)) 0 := by
    refine (hasDerivWithinAt_id (0 : ℝ) (Set.Ici (0 : ℝ))).congr (fun x hx ↦ ?_)
      (by simp [scalarUpperZeroSqDeriv])
    have hx1 : ¬ x ≤ -1 := by linarith [Set.mem_Ici.mp hx]
    by_cases hx0 : x ≤ 0
    · simp [le_antisymm hx0 hx, scalarUpperZeroSqDeriv]
    · simp [scalarUpperZeroSqDeriv, hx1, hx0]
  have huL : UniqueDiffWithinAt ℝ (Set.Icc (-1 / 2 : ℝ) 0) 0 :=
    (uniqueDiffOn_Icc (by norm_num : (-1 / 2 : ℝ) < 0)) 0 ⟨by norm_num, le_rfl⟩
  have huR : UniqueDiffWithinAt ℝ (Set.Ici (0 : ℝ)) 0 := uniqueDiffWithinAt_Ici 0
  have hdL := (hcomp.hasDerivAt.hasDerivWithinAt.derivWithin huL).symm.trans
    (hleft.derivWithin huL)
  have hdR := (hcomp.hasDerivAt.hasDerivWithinAt.derivWithin huR).symm.trans
    (hright.derivWithin huR)
  linarith

end AugmentedLagrangianAndElimination

/-! ### 4. First- and Second-Order Callbacks and Positive Diagonal Scaling -/

section CallbacksAndScaling

/-- Exact joint Fréchet derivative of `(u, s) ↦ augLagObjective f c y ρ u s` in `(u, s)`. -/
theorem hasFDerivAt_augLagObjective {UIdx MIdx : Type*} [Finite UIdx] [Fintype MIdx]
    {f : (UIdx → ℝ) → ℝ} {c : (UIdx → ℝ) → (MIdx → ℝ)}
    {df : (UIdx → ℝ) →L[ℝ] ℝ} {dc : (UIdx → ℝ) →L[ℝ] (MIdx → ℝ)}
    (y : MIdx → ℝ) (ρ : ℝ) {u : UIdx → ℝ} (s : MIdx → ℝ)
    (hf : HasFDerivAt f df u) (hc : HasFDerivAt c dc u) :
    let _ : Fintype UIdx := Fintype.ofFinite UIdx
    HasFDerivAt (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ augLagObjective f c y ρ p.1 p.2)
      (df.comp (ContinuousLinearMap.fst ℝ (UIdx → ℝ) (MIdx → ℝ)) +
        ∑ i : MIdx, (y i + ρ * (c u i - s i)) •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : MIdx ↦ ℝ) i).comp
            (dc.comp (ContinuousLinearMap.fst ℝ (UIdx → ℝ) (MIdx → ℝ)) -
              ContinuousLinearMap.snd ℝ (UIdx → ℝ) (MIdx → ℝ))))
      (u, s) := by
  let _ : Fintype UIdx := Fintype.ofFinite UIdx
  let fstL := ContinuousLinearMap.fst ℝ (UIdx → ℝ) (MIdx → ℝ)
  let sndL := ContinuousLinearMap.snd ℝ (UIdx → ℝ) (MIdx → ℝ)
  let projI (i : MIdx) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : MIdx ↦ ℝ) i
  have hdiff : HasFDerivAt (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ c p.1 - p.2)
      (dc.comp fstL - sndL) (u, s) :=
    (hc.comp (u, s) fstL.hasFDerivAt).sub sndL.hasFDerivAt
  have hcoord : ∀ i : MIdx, HasFDerivAt (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ c p.1 i - p.2 i)
      ((projI i).comp (dc.comp fstL - sndL)) (u, s) :=
    fun i ↦ (projI i).hasFDerivAt.comp (u, s) hdiff
  have hlin : HasFDerivAt (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ y ⬝ᵥ (c p.1 - p.2))
      (∑ i : MIdx, y i • ((projI i).comp (dc.comp fstL - sndL))) (u, s) :=
    HasFDerivAt.fun_sum fun i _ ↦ (hcoord i).const_smul (y i)
  have hsq : HasFDerivAt
      (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ (ρ / 2) * ((c p.1 - p.2) ⬝ᵥ (c p.1 - p.2)))
      (∑ i : MIdx, (ρ * (c u i - s i)) • ((projI i).comp (dc.comp fstL - sndL))) (u, s) := by
    have hsum : HasFDerivAt (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ (c p.1 - p.2) ⬝ᵥ (c p.1 - p.2))
        (∑ i : MIdx, (2 * (c u i - s i)) • ((projI i).comp (dc.comp fstL - sndL))) (u, s) := by
      refine HasFDerivAt.fun_sum fun i _ ↦ ?_
      have hmul :
          (c u i - s i) • ((projI i).comp (dc.comp fstL - sndL)) +
            (c u i - s i) • ((projI i).comp (dc.comp fstL - sndL)) =
            (2 * (c u i - s i)) • ((projI i).comp (dc.comp fstL - sndL)) := by
        rw [← add_smul, two_mul]
      exact hmul ▸ (hcoord i).mul (hcoord i)
    have hsmul :
        (ρ / 2) • ∑ i : MIdx, (2 * (c u i - s i)) • ((projI i).comp (dc.comp fstL - sndL)) =
          ∑ i : MIdx, (ρ * (c u i - s i)) • ((projI i).comp (dc.comp fstL - sndL)) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul]
      congr 1
      ring
    exact hsmul ▸ hsum.const_smul (ρ / 2)
  have hcomb :
      (df.comp fstL + ∑ i : MIdx, y i • ((projI i).comp (dc.comp fstL - sndL))) +
        ∑ i : MIdx, (ρ * (c u i - s i)) • ((projI i).comp (dc.comp fstL - sndL)) =
      df.comp fstL +
        ∑ i : MIdx, (y i + ρ * (c u i - s i)) • ((projI i).comp (dc.comp fstL - sndL)) := by
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← add_smul]
  exact hcomb ▸ ((hf.comp (u, s) fstL.hasFDerivAt).add hlin).add hsq

private lemma pi_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ) :
    v = ∑ i : ι, v i • Pi.single i (1 : ℝ) := by
  ext j
  simp [Pi.single_apply]

private lemma prod_eq_sum_basis {UIdx MIdx : Type*} [Fintype UIdx] [DecidableEq UIdx]
    [Fintype MIdx] [DecidableEq MIdx] (δu : UIdx → ℝ) (δs : MIdx → ℝ) :
    (δu, δs) =
      ∑ a : UIdx ⊕ MIdx,
        Sum.elim δu δs a •
          Sum.elim (fun i ↦ (Pi.single i (1 : ℝ), (0 : MIdx → ℝ)))
            (fun k ↦ ((0 : UIdx → ℝ), Pi.single k (1 : ℝ))) a := by
  rw [Fintype.sum_sum_type]
  refine Prod.ext (by ext i; simp [Prod.fst_sum, Pi.single_apply])
    (by ext k; simp [Prod.snd_sum, Pi.single_apply])

/-- Coordinate Jacobian matrix `(J_c)_{k, j} = (D c(u) e_j)_k` of `c` at `u` from
`fderiv ℝ c u`. -/
def jacobianMatrix {UIdx MIdx : Type*} [DecidableEq UIdx]
    (c : (UIdx → ℝ) → (MIdx → ℝ)) (u : UIdx → ℝ) : Matrix MIdx UIdx ℝ :=
  fun k j ↦ fderiv ℝ c u (Pi.single j 1) k

@[simp, grind =] lemma jacobianMatrix_apply {UIdx MIdx : Type*} [DecidableEq UIdx]
    (c : (UIdx → ℝ) → (MIdx → ℝ)) (u : UIdx → ℝ) (k : MIdx) (j : UIdx) :
    jacobianMatrix c u k j = fderiv ℝ c u (Pi.single j 1) k :=
  rfl

/-- Applying `fderiv ℝ c u` to `v` equals matrix-vector multiplication by `jacobianMatrix c u`. -/
lemma fderiv_eq_jacobianMatrix_mulVec {UIdx MIdx : Type*} [Fintype UIdx] [DecidableEq UIdx]
    (c : (UIdx → ℝ) → (MIdx → ℝ)) (u v : UIdx → ℝ) :
    fderiv ℝ c u v = (jacobianMatrix c u).mulVec v := by
  conv_lhs => rw [pi_eq_sum_single v]
  ext k
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, jacobianMatrix_apply]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Coordinate Hessian matrix `(H_f)_{i, j} = (D² f(u))(e_i, e_j)` of `f` at `u` from the
iterated Fréchet derivative `fderiv ℝ (fderiv ℝ f) u`. -/
def hessianMatrix {UIdx : Type*} [DecidableEq UIdx]
    (f : (UIdx → ℝ) → ℝ) (u : UIdx → ℝ) : Matrix UIdx UIdx ℝ :=
  fun i j ↦ fderiv ℝ (fderiv ℝ f) u (Pi.single i 1) (Pi.single j 1)

@[simp, grind =] lemma hessianMatrix_apply {UIdx : Type*} [DecidableEq UIdx]
    (f : (UIdx → ℝ) → ℝ) (u : UIdx → ℝ) (i j : UIdx) :
    hessianMatrix f u i j = fderiv ℝ (fderiv ℝ f) u (Pi.single i 1) (Pi.single j 1) :=
  rfl

/-- Primal Lagrangian Hessian matrix
`∇²_uu f(u) + ∑ k, (y k + ρ * (c u k - s k)) • ∇²_uu c_k(u)` at `(u, s)` with shifted multiplier
`y + ρ • (c u - s)`. -/
def primalLagrangianHessian {UIdx MIdx : Type*} [DecidableEq UIdx] [Fintype MIdx]
    (f : (UIdx → ℝ) → ℝ) (c : (UIdx → ℝ) → (MIdx → ℝ))
    (y : MIdx → ℝ) (ρ : ℝ) (u : UIdx → ℝ) (s : MIdx → ℝ) : Matrix UIdx UIdx ℝ :=
  hessianMatrix f u +
    ∑ k : MIdx, (y k + ρ * (c u k - s k)) • hessianMatrix (fun v ↦ c v k) u

lemma primalLagrangianHessian_def {UIdx MIdx : Type*} [DecidableEq UIdx]
    [Fintype MIdx] (f : (UIdx → ℝ) → ℝ) (c : (UIdx → ℝ) → (MIdx → ℝ))
    (y : MIdx → ℝ) (ρ : ℝ) (u : UIdx → ℝ) (s : MIdx → ℝ) :
    primalLagrangianHessian f c y ρ u s =
      hessianMatrix f u +
        ∑ k : MIdx, (y k + ρ * (c u k - s k)) • hessianMatrix (fun v ↦ c v k) u :=
  rfl

private lemma hasFDerivAt_fderiv_coord {UIdx MIdx : Type*} [Finite UIdx] [Finite MIdx]
    {c : (UIdx → ℝ) → (MIdx → ℝ)} {d2c : (UIdx → ℝ) →L[ℝ] ((UIdx → ℝ) →L[ℝ] (MIdx → ℝ))}
    {u : UIdx → ℝ} (hc_diff : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ c v)
    (hc2 : HasFDerivAt (fderiv ℝ c) d2c u) (k : MIdx) :
    HasFDerivAt (fderiv ℝ (fun v ↦ c v k))
      ((ContinuousLinearMap.compL ℝ (UIdx → ℝ) (MIdx → ℝ) ℝ
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : MIdx ↦ ℝ) k)).comp d2c) u := by
  let _ : Fintype UIdx := Fintype.ofFinite UIdx
  let _ : Fintype MIdx := Fintype.ofFinite MIdx
  let projK := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : MIdx ↦ ℝ) k
  have hev : fderiv ℝ (fun v ↦ c v k) =ᶠ[𝓝 u]
      fun v ↦ (ContinuousLinearMap.compL ℝ (UIdx → ℝ) (MIdx → ℝ) ℝ projK) (fderiv ℝ c v) := by
    filter_upwards [hc_diff] with v hv
    exact (projK.hasFDerivAt.comp v hv.hasFDerivAt).fderiv
  have hd : HasFDerivAt
      (fun v ↦ (ContinuousLinearMap.compL ℝ (UIdx → ℝ) (MIdx → ℝ) ℝ projK) (fderiv ℝ c v))
      ((ContinuousLinearMap.compL ℝ (UIdx → ℝ) (MIdx → ℝ) ℝ projK).comp d2c) u :=
    (ContinuousLinearMap.compL ℝ (UIdx → ℝ) (MIdx → ℝ) ℝ projK).hasFDerivAt.comp u hc2
  exact hd.congr_of_eventuallyEq hev

private lemma fderiv_fderiv_coord_apply {UIdx MIdx : Type*} [Finite UIdx] [Finite MIdx]
    {c : (UIdx → ℝ) → (MIdx → ℝ)} {u : UIdx → ℝ}
    (hc_diff : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ c v)
    (hc2 : DifferentiableAt ℝ (fderiv ℝ c) u) (k : MIdx) (δu Δu : UIdx → ℝ) :
    fderiv ℝ (fderiv ℝ (fun v ↦ c v k)) u δu Δu = fderiv ℝ (fderiv ℝ c) u δu Δu k := by
  let _ : Fintype UIdx := Fintype.ofFinite UIdx
  let _ : Fintype MIdx := Fintype.ofFinite MIdx
  rw [(hasFDerivAt_fderiv_coord hc_diff hc2.hasFDerivAt k).fderiv]
  rfl

/-- Exact joint second Fréchet derivative of `(u, s) ↦ augLagObjective f c y ρ u s` at `(u, s)`. -/
theorem hasFDerivAt_fderiv_augLagObjective {UIdx MIdx : Type*} [Finite UIdx] [Fintype MIdx]
    {f : (UIdx → ℝ) → ℝ} {c : (UIdx → ℝ) → (MIdx → ℝ)}
    {d2f : (UIdx → ℝ) →L[ℝ] ((UIdx → ℝ) →L[ℝ] ℝ)}
    {d2c : (UIdx → ℝ) →L[ℝ] ((UIdx → ℝ) →L[ℝ] (MIdx → ℝ))}
    (y : MIdx → ℝ) (ρ : ℝ) {u : UIdx → ℝ} (s : MIdx → ℝ)
    (hf_diff : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ f v)
    (hf2 : HasFDerivAt (fderiv ℝ f) d2f u)
    (hc_diff : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ c v)
    (hc2 : HasFDerivAt (fderiv ℝ c) d2c u) :
    let _ : Fintype UIdx := Fintype.ofFinite UIdx
    let fstL := ContinuousLinearMap.fst ℝ (UIdx → ℝ) (MIdx → ℝ)
    let sndL := ContinuousLinearMap.snd ℝ (UIdx → ℝ) (MIdx → ℝ)
    let projI (i : MIdx) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : MIdx ↦ ℝ) i
    let compFstR :=
      (ContinuousLinearMap.compL ℝ ((UIdx → ℝ) × (MIdx → ℝ)) (UIdx → ℝ) ℝ).flip fstL
    HasFDerivAt
      (fderiv ℝ (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ augLagObjective f c y ρ p.1 p.2))
      (compFstR.comp (d2f.comp fstL) +
        ∑ i : MIdx,
          ((y i + ρ * (c u i - s i)) •
              (compFstR.comp
                ((ContinuousLinearMap.compL ℝ (UIdx → ℝ) (MIdx → ℝ) ℝ (projI i)).comp
                  (d2c.comp fstL))) +
            (ρ • ((projI i).comp ((fderiv ℝ c u).comp fstL - sndL))).smulRight
              ((projI i).comp ((fderiv ℝ c u).comp fstL - sndL))))
      (u, s) := by
  let _ : Fintype UIdx := Fintype.ofFinite UIdx
  let fstL := ContinuousLinearMap.fst ℝ (UIdx → ℝ) (MIdx → ℝ)
  let sndL := ContinuousLinearMap.snd ℝ (UIdx → ℝ) (MIdx → ℝ)
  let projI (i : MIdx) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : MIdx ↦ ℝ) i
  let compFstR :=
    (ContinuousLinearMap.compL ℝ ((UIdx → ℝ) × (MIdx → ℝ)) (UIdx → ℝ) ℝ).flip fstL
  have hf_ev : ∀ᶠ p : (UIdx → ℝ) × (MIdx → ℝ) in 𝓝 (u, s), DifferentiableAt ℝ f p.1 :=
    continuous_fst.continuousAt.eventually hf_diff
  have hc_ev : ∀ᶠ p : (UIdx → ℝ) × (MIdx → ℝ) in 𝓝 (u, s), DifferentiableAt ℝ c p.1 :=
    continuous_fst.continuousAt.eventually hc_diff
  have hev :
      fderiv ℝ (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ augLagObjective f c y ρ p.1 p.2) =ᶠ[𝓝 (u, s)]
        fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦
          (fderiv ℝ f p.1).comp fstL +
            ∑ i : MIdx, (y i + ρ * (c p.1 i - p.2 i)) •
              ((projI i).comp ((fderiv ℝ c p.1).comp fstL - sndL)) := by
    filter_upwards [hf_ev, hc_ev] with p hfp hcp
    exact (hasFDerivAt_augLagObjective y ρ p.2 hfp.hasFDerivAt hcp.hasFDerivAt).fderiv
  have hterm1 : HasFDerivAt (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ (fderiv ℝ f p.1).comp fstL)
      (compFstR.comp (d2f.comp fstL)) (u, s) :=
    compFstR.hasFDerivAt.comp (u, s) (hf2.comp (u, s) fstL.hasFDerivAt)
  have hc_u : HasFDerivAt c (fderiv ℝ c u) u := hc_diff.self_of_nhds.hasFDerivAt
  have hdiff : HasFDerivAt (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ c p.1 - p.2)
      ((fderiv ℝ c u).comp fstL - sndL) (u, s) :=
    (hc_u.comp (u, s) fstL.hasFDerivAt).sub sndL.hasFDerivAt
  have hterm2 : HasFDerivAt
      (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦
        ∑ i : MIdx, (y i + ρ * (c p.1 i - p.2 i)) •
          ((projI i).comp ((fderiv ℝ c p.1).comp fstL - sndL)))
      (∑ i : MIdx,
        ((y i + ρ * (c u i - s i)) •
            (compFstR.comp
              ((ContinuousLinearMap.compL ℝ (UIdx → ℝ) (MIdx → ℝ) ℝ (projI i)).comp
                (d2c.comp fstL))) +
          (ρ • ((projI i).comp ((fderiv ℝ c u).comp fstL - sndL))).smulRight
            ((projI i).comp ((fderiv ℝ c u).comp fstL - sndL))))
      (u, s) := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have ha : HasFDerivAt (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ y i + ρ * (c p.1 i - p.2 i))
        (ρ • ((projI i).comp ((fderiv ℝ c u).comp fstL - sndL))) (u, s) :=
      (((projI i).hasFDerivAt.comp (u, s) hdiff).const_mul ρ).const_add (y i)
    have hb_eq :
        (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦
          (projI i).comp ((fderiv ℝ c p.1).comp fstL - sndL)) =
        fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦
          compFstR ((ContinuousLinearMap.compL ℝ (UIdx → ℝ) (MIdx → ℝ) ℝ (projI i))
            (fderiv ℝ c p.1)) - (projI i).comp sndL := by
      funext p
      exact ContinuousLinearMap.ext fun q ↦ by simp [compFstR, fstL, sndL, projI]
    have hb : HasFDerivAt
        (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦
          (projI i).comp ((fderiv ℝ c p.1).comp fstL - sndL))
        (compFstR.comp
          ((ContinuousLinearMap.compL ℝ (UIdx → ℝ) (MIdx → ℝ) ℝ (projI i)).comp
            (d2c.comp fstL)))
        (u, s) := by
      rw [hb_eq]
      exact (compFstR.hasFDerivAt.comp (u, s)
        ((ContinuousLinearMap.compL ℝ (UIdx → ℝ) (MIdx → ℝ) ℝ (projI i)).hasFDerivAt.comp (u, s)
          (hc2.comp (u, s) fstL.hasFDerivAt))).sub_const ((projI i).comp sndL)
    exact ha.fun_smul hb
  exact (hterm1.add hterm2).congr_of_eventuallyEq hev

/-- Bilinear evaluation formula for the exact second Fréchet derivative of `augLagObjective` in
`(u, s)`. -/
theorem fderiv_fderiv_augLagObjective_apply {UIdx MIdx : Type*} [Finite UIdx] [Fintype MIdx]
    {f : (UIdx → ℝ) → ℝ} {c : (UIdx → ℝ) → (MIdx → ℝ)}
    (y : MIdx → ℝ) (ρ : ℝ) {u : UIdx → ℝ} (s : MIdx → ℝ)
    (hf_diff : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ f v)
    (hf2 : DifferentiableAt ℝ (fderiv ℝ f) u)
    (hc_diff : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ c v)
    (hc2 : DifferentiableAt ℝ (fderiv ℝ c) u)
    (δu Δu : UIdx → ℝ) (δs Δs : MIdx → ℝ) :
    fderiv ℝ (fderiv ℝ (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ augLagObjective f c y ρ p.1 p.2))
        (u, s) (δu, δs) (Δu, Δs) =
      fderiv ℝ (fderiv ℝ f) u δu Δu +
        ∑ i : MIdx, (y i + ρ * (c u i - s i)) * fderiv ℝ (fderiv ℝ c) u δu Δu i +
        ρ * ∑ i : MIdx, (fderiv ℝ c u δu i - δs i) * (fderiv ℝ c u Δu i - Δs i) := by
  let _ : Fintype UIdx := Fintype.ofFinite UIdx
  have hfst : ∀ a b, ContinuousLinearMap.fst ℝ (UIdx → ℝ) (MIdx → ℝ) (a, b) = a := fun _ _ ↦ rfl
  have hsnd : ∀ a b, ContinuousLinearMap.snd ℝ (UIdx → ℝ) (MIdx → ℝ) (a, b) = b := fun _ _ ↦ rfl
  rw [(hasFDerivAt_fderiv_augLagObjective y ρ s hf_diff hf2.hasFDerivAt
    hc_diff hc2.hasFDerivAt).fderiv]
  simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.proj_apply,
    hfst, hsnd, sub_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
  rw [add_assoc]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Exact `2 × 2` block Hessian matrix of `(u, s) ↦ augLagObjective f c y ρ u s` at `(u, s)` in
the standard product basis of `(UIdx → ℝ) × (MIdx → ℝ)`. -/
def augLagBlockHessian {UIdx MIdx : Type*} [DecidableEq UIdx]
    [Fintype MIdx] [DecidableEq MIdx]
    (f : (UIdx → ℝ) → ℝ) (c : (UIdx → ℝ) → (MIdx → ℝ))
    (y : MIdx → ℝ) (ρ : ℝ) (u : UIdx → ℝ) (s : MIdx → ℝ) :
    Matrix (UIdx ⊕ MIdx) (UIdx ⊕ MIdx) ℝ :=
  fun a b ↦
    fderiv ℝ (fderiv ℝ (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ augLagObjective f c y ρ p.1 p.2))
      (u, s)
      (Sum.elim (fun i ↦ (Pi.single i 1, 0)) (fun k ↦ (0, Pi.single k 1)) a)
      (Sum.elim (fun j ↦ (Pi.single j 1, 0)) (fun l ↦ (0, Pi.single l 1)) b)

lemma augLagBlockHessian_def {UIdx MIdx : Type*} [DecidableEq UIdx]
    [Fintype MIdx] [DecidableEq MIdx]
    (f : (UIdx → ℝ) → ℝ) (c : (UIdx → ℝ) → (MIdx → ℝ))
    (y : MIdx → ℝ) (ρ : ℝ) (u : UIdx → ℝ) (s : MIdx → ℝ) :
    augLagBlockHessian f c y ρ u s =
      fun a b ↦
        fderiv ℝ (fderiv ℝ (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ augLagObjective f c y ρ p.1 p.2))
          (u, s)
          (Sum.elim (fun i ↦ (Pi.single i 1, 0)) (fun k ↦ (0, Pi.single k 1)) a)
          (Sum.elim (fun j ↦ (Pi.single j 1, 0)) (fun l ↦ (0, Pi.single l 1)) b) :=
  rfl

/-- The second Fréchet derivative bilinear form of `augLagObjective` equals the matrix bilinear
form of `augLagBlockHessian`. -/
theorem fderiv_fderiv_augLagObjective_eq_mulVec {UIdx MIdx : Type*} [Fintype UIdx]
    [DecidableEq UIdx] [Fintype MIdx] [DecidableEq MIdx]
    (f : (UIdx → ℝ) → ℝ) (c : (UIdx → ℝ) → (MIdx → ℝ))
    (y : MIdx → ℝ) (ρ : ℝ) (u : UIdx → ℝ) (s : MIdx → ℝ)
    (δu Δu : UIdx → ℝ) (δs Δs : MIdx → ℝ) :
    fderiv ℝ (fderiv ℝ (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ augLagObjective f c y ρ p.1 p.2))
        (u, s) (δu, δs) (Δu, Δs) =
      Sum.elim δu δs ⬝ᵥ (augLagBlockHessian f c y ρ u s).mulVec (Sum.elim Δu Δs) := by
  conv_lhs => rw [prod_eq_sum_basis δu δs, prod_eq_sum_basis Δu Δs]
  simp only [map_sum, map_smul, sum_apply, smul_apply,
    smul_eq_mul, dotProduct, Matrix.mulVec, augLagBlockHessian_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- Block-matrix formula for the exact second derivative `augLagBlockHessian`:
`[[H_lag + ρ J_cᵀ J_c, -ρ J_cᵀ], [-ρ J_c, ρ I]]`, where `H_lag = primalLagrangianHessian` and
`J_c = jacobianMatrix c u`. -/
theorem augLagBlockHessian_eq_fromBlocks {UIdx MIdx : Type*} [Finite UIdx] [DecidableEq UIdx]
    [Fintype MIdx] [DecidableEq MIdx]
    {f : (UIdx → ℝ) → ℝ} {c : (UIdx → ℝ) → (MIdx → ℝ)}
    (y : MIdx → ℝ) (ρ : ℝ) {u : UIdx → ℝ} (s : MIdx → ℝ)
    (hf_diff : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ f v) (hf2 : DifferentiableAt ℝ (fderiv ℝ f) u)
    (hc_diff : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ c v) (hc2 : DifferentiableAt ℝ (fderiv ℝ c) u) :
    augLagBlockHessian f c y ρ u s =
      Matrix.fromBlocks
        (primalLagrangianHessian f c y ρ u s +
          ρ • ((jacobianMatrix c u)ᵀ * jacobianMatrix c u))
        (-(ρ • (jacobianMatrix c u)ᵀ)) (-(ρ • jacobianMatrix c u)) (ρ • 1) := by
  ext (i | k) (j | l)
  · simp only [augLagBlockHessian_def, Sum.elim_inl, Matrix.fromBlocks_apply₁₁,
      Matrix.add_apply, primalLagrangianHessian_def, hessianMatrix_apply, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, jacobianMatrix_apply,
      smul_eq_mul]
    rw [fderiv_fderiv_augLagObjective_apply y ρ s hf_diff hf2 hc_diff hc2]
    simp only [Pi.zero_apply, sub_zero, fderiv_fderiv_coord_apply hc_diff hc2]
  · simp only [augLagBlockHessian_def, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₂,
      Matrix.neg_apply, Matrix.smul_apply, Matrix.transpose_apply, jacobianMatrix_apply,
      smul_eq_mul]
    rw [fderiv_fderiv_augLagObjective_apply y ρ s hf_diff hf2 hc_diff hc2]
    simp only [map_zero, Pi.zero_apply, sub_zero, zero_sub,
      mul_zero, Finset.sum_const_zero, add_zero, zero_add, Pi.single_apply, mul_neg]
    rw [Finset.sum_eq_single l]
    · simp
    · intro r _ hrl; simp [hrl]
    · intro hl; exact (hl (Finset.mem_univ l)).elim
  · simp only [augLagBlockHessian_def, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₂₁,
      Matrix.neg_apply, Matrix.smul_apply, jacobianMatrix_apply, smul_eq_mul]
    rw [fderiv_fderiv_augLagObjective_apply y ρ s hf_diff hf2 hc_diff hc2]
    simp only [map_zero, zero_apply, Pi.zero_apply, sub_zero, zero_sub,
      mul_zero, Finset.sum_const_zero, add_zero, zero_add, Pi.single_apply, neg_mul]
    rw [Finset.sum_eq_single k]
    · simp
    · intro r _ hrk; simp [hrk]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  · simp only [augLagBlockHessian_def, Sum.elim_inr, Matrix.fromBlocks_apply₂₂,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [fderiv_fderiv_augLagObjective_apply y ρ s hf_diff hf2 hc_diff hc2]
    simp only [map_zero, Pi.zero_apply, zero_sub,
      mul_zero, Finset.sum_const_zero, add_zero, zero_add, Pi.single_apply, neg_mul_neg]
    rw [Finset.sum_eq_single k]
    · by_cases hkl : k = l
      · subst hkl; simp
      · simp [hkl]
    · intro r _ hrk; simp [hrk]
    · intro hk; exact (hk (Finset.mem_univ k)).elim

theorem augLagBlockHessian_inl_inl {UIdx MIdx : Type*} [Finite UIdx] [DecidableEq UIdx]
    [Fintype MIdx] [DecidableEq MIdx] {f : (UIdx → ℝ) → ℝ} {c : (UIdx → ℝ) → (MIdx → ℝ)}
    (y : MIdx → ℝ) (ρ : ℝ) {u : UIdx → ℝ} (s : MIdx → ℝ)
    (hf_diff : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ f v) (hf2 : DifferentiableAt ℝ (fderiv ℝ f) u)
    (hc_diff : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ c v) (hc2 : DifferentiableAt ℝ (fderiv ℝ c) u)
    (i j : UIdx) :
    augLagBlockHessian f c y ρ u s (.inl i) (.inl j) =
      (primalLagrangianHessian f c y ρ u s +
        ρ • ((jacobianMatrix c u)ᵀ * jacobianMatrix c u)) i j := by
  rw [augLagBlockHessian_eq_fromBlocks y ρ s hf_diff hf2 hc_diff hc2]; rfl

theorem augLagBlockHessian_inl_inr {UIdx MIdx : Type*} [Finite UIdx] [DecidableEq UIdx]
    [Fintype MIdx] [DecidableEq MIdx] {f : (UIdx → ℝ) → ℝ} {c : (UIdx → ℝ) → (MIdx → ℝ)}
    (y : MIdx → ℝ) (ρ : ℝ) {u : UIdx → ℝ} (s : MIdx → ℝ)
    (hf_diff : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ f v) (hf2 : DifferentiableAt ℝ (fderiv ℝ f) u)
    (hc_diff : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ c v) (hc2 : DifferentiableAt ℝ (fderiv ℝ c) u)
    (i : UIdx) (k : MIdx) :
    augLagBlockHessian f c y ρ u s (.inl i) (.inr k) = -(ρ * jacobianMatrix c u k i) := by
  rw [augLagBlockHessian_eq_fromBlocks y ρ s hf_diff hf2 hc_diff hc2]; rfl

theorem augLagBlockHessian_inr_inl {UIdx MIdx : Type*} [Finite UIdx] [DecidableEq UIdx]
    [Fintype MIdx] [DecidableEq MIdx] {f : (UIdx → ℝ) → ℝ} {c : (UIdx → ℝ) → (MIdx → ℝ)}
    (y : MIdx → ℝ) (ρ : ℝ) {u : UIdx → ℝ} (s : MIdx → ℝ)
    (hf_diff : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ f v) (hf2 : DifferentiableAt ℝ (fderiv ℝ f) u)
    (hc_diff : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ c v) (hc2 : DifferentiableAt ℝ (fderiv ℝ c) u)
    (k : MIdx) (j : UIdx) :
    augLagBlockHessian f c y ρ u s (.inr k) (.inl j) = -(ρ * jacobianMatrix c u k j) := by
  rw [augLagBlockHessian_eq_fromBlocks y ρ s hf_diff hf2 hc_diff hc2]; rfl

theorem augLagBlockHessian_inr_inr {UIdx MIdx : Type*} [Finite UIdx] [DecidableEq UIdx]
    [Fintype MIdx] [DecidableEq MIdx] {f : (UIdx → ℝ) → ℝ} {c : (UIdx → ℝ) → (MIdx → ℝ)}
    (y : MIdx → ℝ) (ρ : ℝ) {u : UIdx → ℝ} (s : MIdx → ℝ)
    (hf_diff : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ f v) (hf2 : DifferentiableAt ℝ (fderiv ℝ f) u)
    (hc_diff : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ c v) (hc2 : DifferentiableAt ℝ (fderiv ℝ c) u)
    (k l : MIdx) :
    augLagBlockHessian f c y ρ u s (.inr k) (.inr l) =
      (ρ • (1 : Matrix MIdx MIdx ℝ)) k l := by
  rw [augLagBlockHessian_eq_fromBlocks y ρ s hf_diff hf2 hc_diff hc2]; rfl

/-- Symmetry of the exact Augmented Lagrangian Hessian `augLagBlockHessian f c y ρ u s`, proved
directly by Schwarz's theorem (`second_derivative_symmetric_of_eventually_of_real`). -/
theorem isSymm_augLagBlockHessian {UIdx MIdx : Type*} [Finite UIdx] [DecidableEq UIdx]
    [Fintype MIdx] [DecidableEq MIdx]
    {f : (UIdx → ℝ) → ℝ} {c : (UIdx → ℝ) → (MIdx → ℝ)}
    (y : MIdx → ℝ) (ρ : ℝ) {u : UIdx → ℝ} (s : MIdx → ℝ)
    (hf_diff : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ f v)
    (hf2 : DifferentiableAt ℝ (fderiv ℝ f) u)
    (hc_diff : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ c v)
    (hc2 : DifferentiableAt ℝ (fderiv ℝ c) u) :
    (augLagBlockHessian f c y ρ u s)ᵀ = augLagBlockHessian f c y ρ u s := by
  let _ : Fintype UIdx := Fintype.ofFinite UIdx
  have hf_ev : ∀ᶠ p : (UIdx → ℝ) × (MIdx → ℝ) in 𝓝 (u, s), DifferentiableAt ℝ f p.1 :=
    continuous_fst.continuousAt.eventually hf_diff
  have hc_ev : ∀ᶠ p : (UIdx → ℝ) × (MIdx → ℝ) in 𝓝 (u, s), DifferentiableAt ℝ c p.1 :=
    continuous_fst.continuousAt.eventually hc_diff
  have hL_ev :
      ∀ᶠ p : (UIdx → ℝ) × (MIdx → ℝ) in 𝓝 (u, s),
        HasFDerivAt (fun q : (UIdx → ℝ) × (MIdx → ℝ) ↦ augLagObjective f c y ρ q.1 q.2)
          (fderiv ℝ (fun q : (UIdx → ℝ) × (MIdx → ℝ) ↦ augLagObjective f c y ρ q.1 q.2) p) p := by
    filter_upwards [hf_ev, hc_ev] with p hfp hcp
    exact (hasFDerivAt_augLagObjective y ρ p.2 hfp.hasFDerivAt hcp.hasFDerivAt).differentiableAt
      |>.hasFDerivAt
  have hL2 := hasFDerivAt_fderiv_augLagObjective y ρ s hf_diff hf2.hasFDerivAt
    hc_diff hc2.hasFDerivAt
  ext a b
  simp only [augLagBlockHessian_def]
  rw [hL2.fderiv]
  exact second_derivative_symmetric_of_eventually_of_real hL_ev hL2 _ _

/-- Gauss–Newton `2 × 2` block Hessian approximation of `augLagObjective` at `u`, retaining the
objective Hessian `hessianMatrix f u` and constraint Jacobian `jacobianMatrix c u` while dropping
the second-order constraint curvature terms `∑ k, (y k + ρ * (c u k - s k)) • ∇² c_k(u)`. -/
def gaussNewtonBlockHessian {UIdx MIdx : Type*} [DecidableEq UIdx]
    [Fintype MIdx] [DecidableEq MIdx]
    (f : (UIdx → ℝ) → ℝ) (c : (UIdx → ℝ) → (MIdx → ℝ))
    (ρ : ℝ) (u : UIdx → ℝ) :
    Matrix (UIdx ⊕ MIdx) (UIdx ⊕ MIdx) ℝ :=
  Matrix.fromBlocks
    (hessianMatrix f u + ρ • ((jacobianMatrix c u)ᵀ * jacobianMatrix c u))
    (-(ρ • (jacobianMatrix c u)ᵀ))
    (-(ρ • jacobianMatrix c u))
    (ρ • 1)

lemma gaussNewtonBlockHessian_def {UIdx MIdx : Type*} [DecidableEq UIdx]
    [Fintype MIdx] [DecidableEq MIdx]
    (f : (UIdx → ℝ) → ℝ) (c : (UIdx → ℝ) → (MIdx → ℝ))
    (ρ : ℝ) (u : UIdx → ℝ) :
    gaussNewtonBlockHessian f c ρ u =
      Matrix.fromBlocks
        (hessianMatrix f u + ρ • ((jacobianMatrix c u)ᵀ * jacobianMatrix c u))
        (-(ρ • (jacobianMatrix c u)ᵀ))
        (-(ρ • jacobianMatrix c u))
        (ρ • 1) :=
  rfl

/-- Symmetry of `gaussNewtonBlockHessian f c ρ u` whenever `f` is twice differentiable at `u`
(by Schwarz's theorem for `hessianMatrix f u` and block transpose symmetry). -/
theorem isSymm_gaussNewtonBlockHessian {UIdx MIdx : Type*} [Finite UIdx] [DecidableEq UIdx]
    [Fintype MIdx] [DecidableEq MIdx]
    {f : (UIdx → ℝ) → ℝ} (c : (UIdx → ℝ) → (MIdx → ℝ)) (ρ : ℝ) {u : UIdx → ℝ}
    (hf_diff : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ f v)
    (hf2 : DifferentiableAt ℝ (fderiv ℝ f) u) :
    (gaussNewtonBlockHessian f c ρ u)ᵀ = gaussNewtonBlockHessian f c ρ u := by
  let _ : Fintype UIdx := Fintype.ofFinite UIdx
  have hf_ev : ∀ᶠ v in 𝓝 u, HasFDerivAt f (fderiv ℝ f v) v := by
    filter_upwards [hf_diff] with v hv using hv.hasFDerivAt
  ext (i | k) (j | l)
  · simp only [Matrix.transpose_apply, gaussNewtonBlockHessian_def, Matrix.fromBlocks_apply₁₁,
      Matrix.add_apply, hessianMatrix_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    have hsymm : fderiv ℝ (fderiv ℝ f) u (Pi.single j 1) (Pi.single i 1) =
        fderiv ℝ (fderiv ℝ f) u (Pi.single i 1) (Pi.single j 1) :=
      second_derivative_symmetric_of_eventually_of_real hf_ev hf2.hasFDerivAt _ _
    rw [hsymm]
    congr 2
    refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  · simp [gaussNewtonBlockHessian_def]
  · simp [gaussNewtonBlockHessian_def]
  · simp [gaussNewtonBlockHessian_def, Matrix.one_apply, eq_comm]

/-- Quadratic-form decomposition of `gaussNewtonBlockHessian`:
`[δu; δs]ᵀ H_GN [δu; δs] = δuᵀ H_f δu + ρ ‖J_c δu - δs‖₂²`.
In particular, `gaussNewtonBlockHessian f c ρ u` is positive semidefinite whenever
`hessianMatrix f u` is positive semidefinite and `0 ≤ ρ`. -/
theorem gaussNewtonBlockHessian_quadForm {UIdx MIdx : Type*} [Fintype UIdx] [DecidableEq UIdx]
    [Fintype MIdx] [DecidableEq MIdx]
    (f : (UIdx → ℝ) → ℝ) (c : (UIdx → ℝ) → (MIdx → ℝ)) (ρ : ℝ) (u : UIdx → ℝ)
    (δu : UIdx → ℝ) (δs : MIdx → ℝ) :
    Sum.elim δu δs ⬝ᵥ (gaussNewtonBlockHessian f c ρ u).mulVec (Sum.elim δu δs) =
      δu ⬝ᵥ (hessianMatrix f u).mulVec δu +
        ρ * (((jacobianMatrix c u).mulVec δu - δs) ⬝ᵥ ((jacobianMatrix c u).mulVec δu - δs)) := by
  have h1 : (Sum.elim δu δs) ∘ Sum.inl = δu := rfl
  have h2 : (Sum.elim δu δs) ∘ Sum.inr = δs := rfl
  have hdot : ∀ (a c' : UIdx → ℝ) (b d : MIdx → ℝ),
      Sum.elim a b ⬝ᵥ Sum.elim c' d = a ⬝ᵥ c' + b ⬝ᵥ d := fun a c' b d ↦ by
    simp [dotProduct, Fintype.sum_sum_type]
  rw [gaussNewtonBlockHessian_def, Matrix.fromBlocks_mulVec, h1, h2, hdot,
    dotProduct_sub, sub_dotProduct, sub_dotProduct]
  simp only [Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec, dotProduct_add, dotProduct_neg, dotProduct_smul, smul_eq_mul,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  ring

/-- Exact curvature gap between the true Augmented Lagrangian Hessian `augLagBlockHessian` and
the Gauss–Newton approximation `gaussNewtonBlockHessian`: they differ solely in the `(u, u)`
block by the weighted sum of constraint Hessians
`∑ k, (y k + ρ * (c u k - s k)) • hessianMatrix (fun v ↦ c v k) u`. -/
theorem augLagBlockHessian_sub_gaussNewtonBlockHessian {UIdx MIdx : Type*} [Finite UIdx]
    [DecidableEq UIdx] [Fintype MIdx] [DecidableEq MIdx]
    {f : (UIdx → ℝ) → ℝ} {c : (UIdx → ℝ) → (MIdx → ℝ)}
    (y : MIdx → ℝ) (ρ : ℝ) {u : UIdx → ℝ} (s : MIdx → ℝ)
    (hf_diff : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ f v)
    (hf2 : DifferentiableAt ℝ (fderiv ℝ f) u)
    (hc_diff : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ c v)
    (hc2 : DifferentiableAt ℝ (fderiv ℝ c) u) :
    augLagBlockHessian f c y ρ u s - gaussNewtonBlockHessian f c ρ u =
      Matrix.fromBlocks
        (∑ k : MIdx, (y k + ρ * (c u k - s k)) • hessianMatrix (fun v ↦ c v k) u)
        0 0 0 := by
  rw [augLagBlockHessian_eq_fromBlocks y ρ s hf_diff hf2 hc_diff hc2, gaussNewtonBlockHessian_def]
  ext (i | k) (j | l)
  · simp [primalLagrangianHessian_def]
  · simp
  · simp
  · simp

/-- Exact coincidence of `augLagBlockHessian` and `gaussNewtonBlockHessian`: the true second
Fréchet derivative matrix of `augLagObjective` coincides with the Gauss–Newton block Hessian
whenever every constraint `k` either has vanishing shifted multiplier `y k + ρ * (c u k - s k) = 0`
or vanishing second derivative `fderiv ℝ (fderiv ℝ (fun v ↦ c v k)) u = 0`. -/
theorem augLagBlockHessian_eq_gaussNewtonBlockHessian {UIdx MIdx : Type*} [Finite UIdx]
    [DecidableEq UIdx] [Fintype MIdx] [DecidableEq MIdx]
    {f : (UIdx → ℝ) → ℝ} {c : (UIdx → ℝ) → (MIdx → ℝ)}
    (y : MIdx → ℝ) (ρ : ℝ) {u : UIdx → ℝ} (s : MIdx → ℝ)
    (hf_diff : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ f v)
    (hf2 : DifferentiableAt ℝ (fderiv ℝ f) u)
    (hc_diff : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ c v)
    (hc2 : DifferentiableAt ℝ (fderiv ℝ c) u)
    (hcurv : ∀ k : MIdx,
      y k + ρ * (c u k - s k) = 0 ∨ fderiv ℝ (fderiv ℝ (fun v ↦ c v k)) u = 0) :
    augLagBlockHessian f c y ρ u s = gaussNewtonBlockHessian f c ρ u := by
  rw [← sub_eq_zero, augLagBlockHessian_sub_gaussNewtonBlockHessian y ρ s hf_diff hf2 hc_diff hc2]
  have hsum :
      (∑ k : MIdx, (y k + ρ * (c u k - s k)) • hessianMatrix (fun v ↦ c v k) u) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases hcurv k with hmul | hhess
    · rw [hmul, zero_smul]
    · ext i j
      simp [hessianMatrix_apply, hhess]
  rw [hsum]
  ext (i | k) (j | l) <;> simp

/-- For affine constraints `c v = A.mulVec v + b`, the exact second derivative
`augLagBlockHessian` coincides identically with `gaussNewtonBlockHessian` for every `(y, ρ, u, s)`.
-/
theorem augLagBlockHessian_eq_gaussNewtonBlockHessian_of_affine {UIdx MIdx : Type*} [Fintype UIdx]
    [DecidableEq UIdx] [Fintype MIdx] [DecidableEq MIdx]
    {f : (UIdx → ℝ) → ℝ} (A : Matrix MIdx UIdx ℝ) (b : MIdx → ℝ)
    (y : MIdx → ℝ) (ρ : ℝ) {u : UIdx → ℝ} (s : MIdx → ℝ)
    (hf_diff : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ f v)
    (hf2 : DifferentiableAt ℝ (fderiv ℝ f) u) :
    augLagBlockHessian f (fun v ↦ A.mulVec v + b) y ρ u s =
      gaussNewtonBlockHessian f (fun v ↦ A.mulVec v + b) ρ u := by
  let L_A : (UIdx → ℝ) →L[ℝ] (MIdx → ℝ) :=
    ContinuousLinearMap.pi fun k ↦
      ∑ j : UIdx, A k j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : UIdx ↦ ℝ) j
  have hLA : ∀ w : UIdx → ℝ, L_A w = A.mulVec w := fun w ↦ by
    ext k
    simp [L_A, Matrix.mulVec, dotProduct]
  have haff : ∀ v : UIdx → ℝ, HasFDerivAt (fun w ↦ A.mulVec w + b) L_A v := fun v ↦ by
    have hfun : (fun w ↦ A.mulVec w + b) = fun w ↦ L_A w + b := funext fun w ↦ by rw [hLA]
    rw [hfun]
    exact L_A.hasFDerivAt.add_const b
  have hc_diff : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ (fun w ↦ A.mulVec w + b) v :=
    Filter.Eventually.of_forall fun v ↦ (haff v).differentiableAt
  have hfderiv_c : fderiv ℝ (fun w ↦ A.mulVec w + b) = fun _ ↦ L_A := by
    ext v w k
    rw [(haff v).fderiv]
  have hc2_has :
      HasFDerivAt (fderiv ℝ (fun w ↦ A.mulVec w + b))
        (0 : (UIdx → ℝ) →L[ℝ] ((UIdx → ℝ) →L[ℝ] (MIdx → ℝ))) u := by
    rw [hfderiv_c]
    exact hasFDerivAt_const L_A u
  refine augLagBlockHessian_eq_gaussNewtonBlockHessian y ρ s hf_diff hf2 hc_diff
    hc2_has.differentiableAt fun k ↦ Or.inr ?_
  have hk := hasFDerivAt_fderiv_coord hc_diff hc2_has k
  rw [ContinuousLinearMap.comp_zero] at hk
  exact hk.fderiv

/-- On the constraint manifold `c u = s` with zero dual multiplier `y = 0`, the exact second
derivative `augLagBlockHessian` coincides with `gaussNewtonBlockHessian` even for nonlinear
constraints `c`. -/
theorem augLagBlockHessian_eq_gaussNewtonBlockHessian_of_feasible_zero_dual {UIdx MIdx : Type*}
    [Finite UIdx] [DecidableEq UIdx] [Fintype MIdx] [DecidableEq MIdx]
    {f : (UIdx → ℝ) → ℝ} {c : (UIdx → ℝ) → (MIdx → ℝ)}
    {y : MIdx → ℝ} (ρ : ℝ) {u : UIdx → ℝ} {s : MIdx → ℝ}
    (hf_diff : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ f v)
    (hf2 : DifferentiableAt ℝ (fderiv ℝ f) u)
    (hc_diff : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ c v)
    (hc2 : DifferentiableAt ℝ (fderiv ℝ c) u)
    (hy : y = 0) (hcs : c u = s) :
    augLagBlockHessian f c y ρ u s = gaussNewtonBlockHessian f c ρ u := by
  refine augLagBlockHessian_eq_gaussNewtonBlockHessian y ρ s hf_diff hf2 hc_diff hc2 fun k ↦
    Or.inl ?_
  simp [hy, hcs]

/-- Separation witness showing that `augLagBlockHessian` and `gaussNewtonBlockHessian` are
genuinely distinct: on `Fin 1`, for `f = 0`, quadratic constraint `c u = (u 0)^2`, `y = 1`,
`ρ = 1`, `u = 0`, `s = 0`, the `(u, u)` block entry of `augLagBlockHessian` is `2` while that of
`gaussNewtonBlockHessian` is `0`. -/
theorem exists_augLagBlockHessian_ne_gaussNewtonBlockHessian :
    ∃ (f : (Fin 1 → ℝ) → ℝ) (c : (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (y : Fin 1 → ℝ) (ρ : ℝ) (u s : Fin 1 → ℝ),
      augLagBlockHessian f c y ρ u s ≠ gaussNewtonBlockHessian f c ρ u := by
  let f : (Fin 1 → ℝ) → ℝ := fun _ ↦ 0
  let c : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun v _ ↦ (v 0) ^ 2
  let y : Fin 1 → ℝ := fun _ ↦ 1
  refine ⟨f, c, y, 1, 0, 0, ?_⟩
  let p0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  let e1 : Fin 1 → ℝ := fun _ ↦ 1
  have hf_diff : ∀ᶠ v in 𝓝 (0 : Fin 1 → ℝ), DifferentiableAt ℝ f v :=
    Filter.Eventually.of_forall fun _ ↦ differentiableAt_const 0
  have hf_deriv : fderiv ℝ f = fun _ ↦ 0 := by
    ext v w
    simp [f]
  have hf2 : DifferentiableAt ℝ (fderiv ℝ f) (0 : Fin 1 → ℝ) := by
    rw [hf_deriv]
    exact differentiableAt_const 0
  have hc_has : ∀ v : Fin 1 → ℝ,
      HasFDerivAt c ((2 * v 0) • (p0.smulRight e1)) v := fun v ↦ by
    have hsq : HasFDerivAt (fun w : Fin 1 → ℝ ↦ (w 0) ^ 2) ((2 * v 0) • p0) v := by
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * v 0) (v 0) := by
        simpa [pow_one] using hasDerivAt_pow 2 (v 0)
      exact hp.comp_hasFDerivAt v p0.hasFDerivAt
    have hfun : c = fun w : Fin 1 → ℝ ↦ ((w 0) ^ 2) • e1 := by
      ext w k
      simp [c, e1]
    rw [hfun]
    have hsm := hsq.smul_const e1
    convert hsm using 1
    ext w k
    simp [p0, e1]
  have hc_diff : ∀ᶠ v in 𝓝 (0 : Fin 1 → ℝ), DifferentiableAt ℝ c v :=
    Filter.Eventually.of_forall fun v ↦ (hc_has v).differentiableAt
  have hc_deriv : fderiv ℝ c = fun v : Fin 1 → ℝ ↦ (2 * v 0) • (p0.smulRight e1) := by
    ext v w k
    rw [(hc_has v).fderiv]
  have hc2_has : HasFDerivAt (fderiv ℝ c)
      (((2 : ℝ) • p0).smulRight (p0.smulRight e1)) (0 : Fin 1 → ℝ) := by
    rw [hc_deriv]
    have hlin : HasFDerivAt (fun v : Fin 1 → ℝ ↦ 2 * v 0) ((2 : ℝ) • p0) (0 : Fin 1 → ℝ) :=
      p0.hasFDerivAt.const_mul 2
    exact hlin.smul_const (p0.smulRight e1)
  intro heq
  have hsub := augLagBlockHessian_sub_gaussNewtonBlockHessian y 1 (0 : Fin 1 → ℝ)
    hf_diff hf2 hc_diff hc2_has.differentiableAt
  rw [heq, sub_self] at hsub
  have h00 := congr_fun (congr_fun hsub (.inl 0)) (.inl 0)
  simp only [Matrix.zero_apply, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, smul_eq_mul,
    hessianMatrix_apply, fderiv_fderiv_coord_apply hc_diff hc2_has.differentiableAt,
    hc2_has.fderiv] at h00
  simp only [y, c, Pi.zero_apply, zero_pow two_ne_zero, sub_self, mul_zero, add_zero, one_mul,
    ContinuousLinearMap.smulRight_apply, smul_apply, p0, e1,
    ContinuousLinearMap.proj_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h00
  norm_num at h00

/-- Positive diagonal scaling preserves the slack-equality feasible set when the slack bounds are
scaled coordinatewise by `fun i ↦ β i * sMin i` and `fun i ↦ β i * sMax i`. -/
theorem scaledFeasibleSet_eq {UIdx MIdx : Type*}
    (c : (UIdx → ℝ) → (MIdx → ℝ)) (uMin uMax : UIdx → ℝ) (sMin sMax : MIdx → ℝ)
    {β : MIdx → ℝ} (hβ : ∀ i, 0 < β i) :
    slackFeasibleSet (fun u i ↦ β i * c u i) uMin uMax
        (fun i ↦ β i * sMin i) (fun i ↦ β i * sMax i) =
      Prod.map id (fun s i ↦ β i * s i) '' slackFeasibleSet c uMin uMax sMin sMax := by
  ext ⟨u, s'⟩
  constructor
  · rintro ⟨hu, hs', hcs⟩
    let s : MIdx → ℝ := fun i ↦ (β i)⁻¹ * s' i
    refine ⟨(u, s), ⟨hu, ⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩, ?_⟩
    · have hle := mul_le_mul_of_nonneg_left (hs'.1 i) (inv_pos.mpr (hβ i)).le
      simpa [s, (hβ i).ne'] using hle
    · have hle := mul_le_mul_of_nonneg_left (hs'.2 i) (inv_pos.mpr (hβ i)).le
      simpa [s, (hβ i).ne'] using hle
    · ext i
      have hi := congr_fun hcs i
      simp only [Pi.sub_apply, Pi.zero_apply] at hi ⊢
      have hmul : c u i - (β i)⁻¹ * s' i = (β i)⁻¹ * (β i * c u i - s' i) := by
        field_simp [(hβ i).ne']
      rw [hmul, hi, mul_zero]
    · ext <;> simp [s, (hβ _).ne']
  · rintro ⟨⟨u', s⟩, ⟨hu, hs, hcs⟩, hpair⟩
    have hu_eq : u' = u := congrArg Prod.fst hpair
    have hs_eq : (fun i ↦ β i * s i) = s' := congrArg Prod.snd hpair
    subst hu_eq
    subst hs_eq
    refine ⟨hu, ⟨fun i ↦ mul_le_mul_of_nonneg_left (hs.1 i) (hβ i).le,
      fun i ↦ mul_le_mul_of_nonneg_left (hs.2 i) (hβ i).le⟩, ?_⟩
    ext i
    have hi := sub_eq_zero.mp (congr_fun hcs i)
    simp [hi]

/-- Global minimizer invariance under positive objective scaling `α > 0` and positive diagonal
constraint scaling `∀ i, 0 < β i`. -/
theorem isMinOn_scaled_iff {UIdx MIdx : Type*}
    (f : (UIdx → ℝ) → ℝ) (c : (UIdx → ℝ) → (MIdx → ℝ))
    (uMin uMax : UIdx → ℝ) (sMin sMax : MIdx → ℝ)
    {α : ℝ} (hα : 0 < α) {β : MIdx → ℝ} (hβ : ∀ i, 0 < β i) (u : UIdx → ℝ) (s : MIdx → ℝ) :
    IsMinOn (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ α * f p.1)
        (slackFeasibleSet (fun v i ↦ β i * c v i) uMin uMax
          (fun i ↦ β i * sMin i) (fun i ↦ β i * sMax i))
        (u, fun i ↦ β i * s i) ↔
      IsMinOn (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ f p.1)
        (slackFeasibleSet c uMin uMax sMin sMax) (u, s) := by
  rw [scaledFeasibleSet_eq c uMin uMax sMin sMax hβ]
  constructor
  · intro hmin ⟨v, t⟩ hvt
    have hle := hmin ⟨(v, t), hvt, rfl⟩
    exact (mul_le_mul_iff_right₀ hα).mp hle
  · rintro hmin ⟨v, t'⟩ ⟨⟨v', t⟩, hvt, hpair⟩
    have hv : v' = v := congrArg Prod.fst hpair
    subst hv
    have hle := hmin (a := (v', t)) hvt
    exact mul_le_mul_of_nonneg_left hle hα.le

/-- Local minimizer invariance under positive objective scaling `α > 0` and positive diagonal
constraint scaling `∀ i, 0 < β i`. -/
theorem isLocalMinOn_scaled_iff {UIdx MIdx : Type*}
    (f : (UIdx → ℝ) → ℝ) (c : (UIdx → ℝ) → (MIdx → ℝ))
    (uMin uMax : UIdx → ℝ) (sMin sMax : MIdx → ℝ)
    {α : ℝ} (hα : 0 < α) {β : MIdx → ℝ} (hβ : ∀ i, 0 < β i) (u : UIdx → ℝ) (s : MIdx → ℝ) :
    IsLocalMinOn (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ α * f p.1)
        (slackFeasibleSet (fun v i ↦ β i * c v i) uMin uMax
          (fun i ↦ β i * sMin i) (fun i ↦ β i * sMax i))
        (u, fun i ↦ β i * s i) ↔
      IsLocalMinOn (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ f p.1)
        (slackFeasibleSet c uMin uMax sMin sMax) (u, s) := by
  rw [scaledFeasibleSet_eq c uMin uMax sMin sMax hβ]
  let φ : (UIdx → ℝ) × (MIdx → ℝ) → (UIdx → ℝ) × (MIdx → ℝ) :=
    Prod.map id (fun t i ↦ β i * t i)
  let ψ : (UIdx → ℝ) × (MIdx → ℝ) → (UIdx → ℝ) × (MIdx → ℝ) :=
    Prod.map id (fun t i ↦ (β i)⁻¹ * t i)
  have hφ_cont : Continuous φ :=
    continuous_fst.prodMk
      (continuous_pi fun i ↦ continuous_const.mul ((continuous_apply i).comp continuous_snd))
  have hψ_cont : Continuous ψ :=
    continuous_fst.prodMk
      (continuous_pi fun i ↦ continuous_const.mul ((continuous_apply i).comp continuous_snd))
  have hψφ : ∀ p, ψ (φ p) = p := fun ⟨v, t⟩ ↦ by
    ext <;> simp [φ, ψ, (hβ _).ne']
  constructor
  · intro hloc
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hloc ⊢
    have hpull := (hφ_cont.continuousAt (x := (u, s))).tendsto.eventually hloc
    filter_upwards [hpull] with ⟨v, t⟩ hvt hmem
    have hle := hvt ⟨(v, t), hmem, rfl⟩
    exact (mul_le_mul_iff_right₀ hα).mp hle
  · intro hloc
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hloc ⊢
    have hten : Filter.Tendsto ψ (𝓝 (u, fun i ↦ β i * s i)) (𝓝 (u, s)) := by
      have hct := hψ_cont.continuousAt (x := (u, fun i ↦ β i * s i)).tendsto
      rwa [show ψ (u, fun i ↦ β i * s i) = (u, s) from hψφ (u, s)] at hct
    have hpull := hten.eventually hloc
    filter_upwards [hpull] with ⟨v, t'⟩ hvt' ⟨⟨v', t⟩, hmem, hpair⟩
    have hmem_ψ : ψ (v, t') ∈ slackFeasibleSet c uMin uMax sMin sMax := by
      have : φ (v', t) = (v, t') := hpair
      rw [← this, hψφ]
      exact hmem
    have hv' : v' = v := congrArg Prod.fst hpair
    subst hv'
    exact mul_le_mul_of_nonneg_left (hvt' hmem_ψ) hα.le

end CallbacksAndScaling

end AugmentedLagrangian
