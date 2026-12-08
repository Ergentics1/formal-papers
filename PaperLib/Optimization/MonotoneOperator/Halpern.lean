module

public import PaperLib.Optimization.MonotoneOperator.Perturbation
public import PaperLib.Optimization.MonotoneOperator.PreconditionedProximalPoint
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Halpern Iteration, Lieder's Rate, and Seminorm Restarted Schemes

Hilbert and real inner-product-space theory for reflected operators, classical and reflected
Halpern iterations, positive semidefinite (`ContinuousLinearMap.IsPositive`) operator seminorms,
Lieder's exact $O(1/(k+1))$ fixed-point residual rate, and adaptive $e^{-1}$-decay restarted
reflected Halpern schemes with linear convergence under local metric sharpness.

## Main declarations

- Reflected & Halpern: `reflectedOp`, `sub_reflectedOp`, `norm_sub_reflectedOp`,
  `isFixedPt_reflectedOp_iff`, `fixedPoints_reflectedOp`,
  `isFirmlyNonexpansive_iff_lipschitzWith_one_reflectedOp`, `liederHalpernIter`,
  `halpernIter_eq_of_isFixedPt`, `reflectedHalpernIter`.
- PSD seminorms & firm nonexpansiveness: `metricNorm_id`, `metricInfDist_id`,
  `metricNorm_sq_of_isPositive`, `inner_symm_of_isPositive`, `inner_comm_of_isPositive`,
  `abs_inner_le_metricNorm_of_isPositive`, `metricNorm_eq_zero_iff_of_isPositive`,
  `metricNorm_sub_sq_of_isPositive`, `metricNorm_add_sq_of_isPositive`,
  `metricNorm_add_le_of_isPositive`, `metricNorm_sub_le_of_isPositive`,
  `metricInfDist_triangle_of_isPositive`, `metricNorm_eq_of_apply_sub_eq_zero`,
  `IsMetricNonexpansive`, `isMetricNonexpansive_id_iff`,
  `isMetricFirmlyNonexpansive_id_iff`, `isMetricFirmlyNonexpansive_iff_add_sq_le`,
  `isMetricFirmlyNonexpansive_sub_id_iff`,
  `isMetricFirmlyNonexpansive_iff_isMetricNonexpansive_reflectedOp`,
  `IsMetricFirmlyNonexpansive.isMetricNonexpansive`, `IsMetricNonexpansive.apply_sub_eq_zero`,
  `isMetricFirmlyNonexpansive_of_precond_mem`, `fixedPoints_subset_zeroSet_of_precond_mem`.
- Lieder's $O(1/(k+1))$ rate & anchor-ball invariance: `metricNorm_sub_halpernIter_le`,
  `metricNorm_sub_halpernIter_le_div_metricInfDist`, `norm_sub_halpernIter_le`,
  `norm_sub_halpernIter_le_div_infDist`, `metricNorm_sub_reflectedHalpernIter_le`,
  `metricNorm_sub_reflectedHalpernIter_le_div_metricInfDist`, `norm_sub_reflectedHalpernIter_le`,
  `metricNorm_halpernIter_sub_le`, `metricInfDist_halpernIter_le`,
  `metricNorm_apply_sub_le_of_isFixedPt`, `metricInfDist_apply_le`.
- Restarted reflected Halpern: `IsAdaptiveHalpernRestart`, `adaptiveRestartNextStep`,
  `adaptiveRestartAnchor`, `adaptiveRestartStep`, `adaptiveRestartIter`,
  `adaptiveRestartAnchor_metricInfDist_le_init`, `adaptiveRestartIter_metricInfDist_le_init`,
  `exists_isAdaptiveHalpernRestart_le_ceil`, `isAdaptiveHalpernRestart_adaptiveRestartStep`,
  `adaptiveRestartStep_min`, `one_le_adaptiveRestartStep`, `adaptiveRestartStep_le_ceil`,
  `adaptiveRestartAnchor_one_residual_le`, `adaptiveRestartAnchor_succ_residual_le`,
  `adaptiveRestartAnchor_residual_le`, `adaptiveRestartAnchor_metricInfDist_le`.
- Witnesses: `exists_degenerate_isPositive_isMetricFirmlyNonexpansive_not_lipschitzWith_one`,
  `exists_halpernIter_lieder_rate_tight`, `not_isMetricFirmlyNonexpansive_id_neg`.
-/

@[expose] public section

open Set
open scoped InnerProductSpace NNReal

namespace MonotoneOperator

/-! ### Reflected Operator and Classical / Reflected Halpern Iteration -/

section ReflectedAndHalpern

section VectorSpace
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The reflected operator $R_T(x) := 2 T(x) - x$ associated with $T : E \to E$. -/
def reflectedOp (T : E → E) (x : E) : E := (2 : ℝ) • T x - x

theorem reflectedOp_def (T : E → E) : reflectedOp T = fun x ↦ (2 : ℝ) • T x - x := rfl

@[simp, grind =] theorem reflectedOp_apply (T : E → E) (x : E) :
    reflectedOp T x = (2 : ℝ) • T x - x := rfl

/-- Residual identity $x - (2T(x) - x) = 2(x - T(x))$ for `reflectedOp`. -/
theorem sub_reflectedOp (T : E → E) (x : E) : x - reflectedOp T x = (2 : ℝ) • (x - T x) := by
  rw [reflectedOp_apply, smul_sub, two_smul, two_smul]; abel

/-- Fixed-point equivalence between $2T - I$ and $T$. -/
theorem isFixedPt_reflectedOp_iff {T : E → E} {x : E} :
    Function.IsFixedPt (reflectedOp T) x ↔ Function.IsFixedPt T x := by
  simp only [Function.IsFixedPt, reflectedOp_apply]
  refine ⟨fun h ↦ smul_right_injective E (by norm_num : (2 : ℝ) ≠ 0) ?_,
    fun h ↦ by rw [h, two_smul, add_sub_cancel_right]⟩
  change (2 : ℝ) • T x = (2 : ℝ) • x; rw [sub_eq_iff_eq_add.mp h, ← two_smul ℝ x]

/-- The fixed-point set of $2T - I$ coincides with the fixed-point set of $T$. -/
@[simp] theorem fixedPoints_reflectedOp (T : E → E) :
    Function.fixedPoints (reflectedOp T) = Function.fixedPoints T :=
  Set.ext fun _ ↦ isFixedPt_reflectedOp_iff

/-- Classical Halpern iteration with step weights $1/(k+2)$ and anchor $z_0 \in E$. -/
noncomputable def liederHalpernIter (N : E → E) (z₀ : E) : ℕ → E
  | 0 => z₀
  | k + 1 =>
      ((k + 1 : ℝ) / (k + 2 : ℝ)) • N (liederHalpernIter N z₀ k) + (1 / (k + 2 : ℝ)) • z₀

theorem liederHalpernIter_def (N : E → E) (z₀ : E) :
    ∀ k : ℕ, liederHalpernIter N z₀ k =
      match k with
      | 0 => z₀
      | m + 1 =>
          ((m + 1 : ℝ) / (m + 2 : ℝ)) • N (liederHalpernIter N z₀ m) + (1 / (m + 2 : ℝ)) • z₀
  | 0 => rfl
  | _ + 1 => rfl

@[simp, grind =] theorem liederHalpernIter_zero (N : E → E) (z₀ : E) :
    liederHalpernIter N z₀ 0 = z₀ := rfl

@[simp, grind =] theorem liederHalpernIter_succ (N : E → E) (z₀ : E) (k : ℕ) :
    liederHalpernIter N z₀ (k + 1) =
      ((k + 1 : ℝ) / (k + 2 : ℝ)) • N (liederHalpernIter N z₀ k) + (1 / (k + 2 : ℝ)) • z₀ := rfl

/-- Stationarity of `liederHalpernIter` when the anchor $z_0$ is a fixed point of $N$. -/
theorem halpernIter_eq_of_isFixedPt {N : E → E} {z₀ : E} (h : Function.IsFixedPt N z₀) (k : ℕ) :
    liederHalpernIter N z₀ k = z₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hpos : (k + 2 : ℝ) ≠ 0 := by positivity
    rw [liederHalpernIter_succ, ih, h, ← add_smul,
      show (k + 1 : ℝ) / (k + 2 : ℝ) + 1 / (k + 2 : ℝ) = 1 by field_simp [hpos]; ring, one_smul]

/-- Reflected Halpern iteration applying `liederHalpernIter` to `reflectedOp T`. -/
noncomputable def reflectedHalpernIter (T : E → E) (z₀ : E) : ℕ → E :=
  liederHalpernIter (reflectedOp T) z₀

theorem reflectedHalpernIter_def (T : E → E) (z₀ : E) :
    reflectedHalpernIter T z₀ = liederHalpernIter (reflectedOp T) z₀ := rfl

@[simp, grind =] theorem reflectedHalpernIter_zero (T : E → E) (z₀ : E) :
    reflectedHalpernIter T z₀ 0 = z₀ := rfl

@[simp, grind =] theorem reflectedHalpernIter_succ (T : E → E) (z₀ : E) (k : ℕ) :
    reflectedHalpernIter T z₀ (k + 1) =
      ((k + 1 : ℝ) / (k + 2 : ℝ)) •
          ((2 : ℝ) • T (reflectedHalpernIter T z₀ k) - reflectedHalpernIter T z₀ k) +
        (1 / (k + 2 : ℝ)) • z₀ := rfl
end VectorSpace

section NormedAndInner
/-- Norm identity $\|x - (2T(x) - x)\| = 2 \|x - T(x)\|$ for `reflectedOp`. -/
theorem norm_sub_reflectedOp {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E → E) (x : E) : ‖x - reflectedOp T x‖ = 2 * ‖x - T x‖ := by
  rw [sub_reflectedOp, norm_smul, Real.norm_ofNat]

/-- $T : E \to E$ is firmly nonexpansive if and only if `reflectedOp T` is $1$-Lipschitz. -/
theorem isFirmlyNonexpansive_iff_lipschitzWith_one_reflectedOp {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {T : E → E} :
    IsFirmlyNonexpansive T ↔ LipschitzWith 1 (reflectedOp T) :=
  isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id
end NormedAndInner

end ReflectedAndHalpern

/-! ### Positive Semidefinite Operator Seminorms and Firm Nonexpansiveness -/

section PositiveSeminorm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The weighted seminorm induced by the identity operator is the standard norm. -/
@[simp] theorem metricNorm_id (x : E) : metricNorm (ContinuousLinearMap.id ℝ E) x = ‖x‖ := by
  rw [metricNorm_def, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg x)]

/-- The weighted infimal distance induced by `id` is `Metric.infDist`. -/
@[simp] theorem metricInfDist_id (x : E) (S : Set E) :
    metricInfDist (ContinuousLinearMap.id ℝ E) x S = Metric.infDist x S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [metricInfDist_def]
  · refine le_antisymm ((Metric.le_infDist hS).mpr fun y hy ↦ ?_)
      (le_metricInfDist (ContinuousLinearMap.id ℝ E) hS fun y hy ↦ ?_)
    · rw [dist_eq_norm, ← metricNorm_id (x - y)]
      exact metricInfDist_le_metricNorm (ContinuousLinearMap.id ℝ E) hy
    · rw [metricNorm_id, ← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hy

section PositiveOp
variable {P : E →L[ℝ] E} (hP : P.IsPositive)
include hP

/-- Square of a PSD operator seminorm: $\|x\|_P^2 = \langle x, P x \rangle$. -/
theorem metricNorm_sq_of_isPositive (x : E) : metricNorm P x ^ 2 = ⟪x, P x⟫_ℝ :=
  Real.sq_sqrt (hP.inner_nonneg_right x)

/-- Symmetry $\langle P x, y \rangle = \langle x, P y \rangle$ for $P \succeq 0$. -/
theorem inner_symm_of_isPositive (x y : E) : ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ :=
  hP.inner_left_eq_inner_right x y

/-- Commutativity $\langle y, P x \rangle = \langle x, P y \rangle$ for $P \succeq 0$. -/
theorem inner_comm_of_isPositive (x y : E) : ⟪y, P x⟫_ℝ = ⟪x, P y⟫_ℝ := by
  rw [real_inner_comm, inner_symm_of_isPositive hP]

/-- Polarization identity for $\|a - b\|_P^2$ under $P \succeq 0$. -/
theorem metricNorm_sub_sq_of_isPositive (a b : E) :
    metricNorm P (a - b) ^ 2 = metricNorm P a ^ 2 - 2 * ⟪a, P b⟫_ℝ + metricNorm P b ^ 2 := by
  rw [metricNorm_sq_of_isPositive hP, metricNorm_sq_of_isPositive hP,
    metricNorm_sq_of_isPositive hP, map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_comm_of_isPositive hP a b]; ring

/-- Polarization identity for $\|a + b\|_P^2$ under $P \succeq 0$. -/
theorem metricNorm_add_sq_of_isPositive (a b : E) :
    metricNorm P (a + b) ^ 2 = metricNorm P a ^ 2 + 2 * ⟪a, P b⟫_ℝ + metricNorm P b ^ 2 := by
  rw [metricNorm_sq_of_isPositive hP, metricNorm_sq_of_isPositive hP,
    metricNorm_sq_of_isPositive hP, map_add, inner_add_left, inner_add_right, inner_add_right,
    inner_comm_of_isPositive hP a b]; ring

/-- Degenerate Cauchy–Schwarz inequality $|\langle x, P y \rangle| \le \|x\|_P \|y\|_P$ for
$P \succeq 0$. -/
theorem abs_inner_le_metricNorm_of_isPositive (x y : E) :
    |⟪x, P y⟫_ℝ| ≤ metricNorm P x * metricNorm P y := by
  have hquad : ∀ t : ℝ,
      0 ≤ metricNorm P x ^ 2 + 2 * t * ⟪x, P y⟫_ℝ + t ^ 2 * metricNorm P y ^ 2 := fun t ↦ by
    have h0 := hP.inner_nonneg_right (x + t • y)
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      inner_comm_of_isPositive hP x y, ← metricNorm_sq_of_isPositive hP x,
      ← metricNorm_sq_of_isPositive hP y] at h0; linarith
  have hdisc : ⟪x, P y⟫_ℝ ^ 2 ≤ metricNorm P x ^ 2 * metricNorm P y ^ 2 := by
    by_cases hy : metricNorm P y = 0
    · have hlin : ∀ t : ℝ, 0 ≤ metricNorm P x ^ 2 + 2 * t * ⟪x, P y⟫_ℝ := fun t ↦ by
        have ht := hquad t; rw [hy] at ht; linarith
      have hzero : ⟪x, P y⟫_ℝ = 0 := by
        by_contra hne
        have ht := hlin (-(metricNorm P x ^ 2 + 1) / (2 * ⟪x, P y⟫_ℝ))
        have hcalc : metricNorm P x ^ 2 +
            2 * (-(metricNorm P x ^ 2 + 1) / (2 * ⟪x, P y⟫_ℝ)) * ⟪x, P y⟫_ℝ = -1 := by
          field_simp [mul_ne_zero two_ne_zero hne]; ring
        linarith
      rw [hzero, hy]; norm_num
    · have hy2 : 0 < metricNorm P y ^ 2 := sq_pos_of_ne_zero hy
      have hmul := mul_nonneg (hquad (-⟪x, P y⟫_ℝ / metricNorm P y ^ 2)) hy2.le
      have hcalc :
          (metricNorm P x ^ 2 + 2 * (-⟪x, P y⟫_ℝ / metricNorm P y ^ 2) * ⟪x, P y⟫_ℝ +
              (-⟪x, P y⟫_ℝ / metricNorm P y ^ 2) ^ 2 * metricNorm P y ^ 2) *
            metricNorm P y ^ 2 =
          metricNorm P x ^ 2 * metricNorm P y ^ 2 - ⟪x, P y⟫_ℝ ^ 2 := by field_simp [hy2.ne']; ring
      linarith
  rw [← Real.sqrt_sq_eq_abs,
    ← Real.sqrt_sq (mul_nonneg (metricNorm_nonneg P x) (metricNorm_nonneg P y)), mul_pow]
  exact Real.sqrt_le_sqrt hdisc

/-- Kernel characterization of a PSD operator seminorm: $\|x\|_P = 0 \iff P x = 0$. -/
theorem metricNorm_eq_zero_iff_of_isPositive {x : E} : metricNorm P x = 0 ↔ P x = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [metricNorm_def, h0, inner_zero_right, Real.sqrt_zero]⟩
  have hcs := abs_inner_le_metricNorm_of_isPositive hP (P x) x
  rw [h0, mul_zero, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at hcs
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _)))

/-- Triangle inequality $\|x + y\|_P \le \|x\|_P + \|y\|_P$ for a PSD operator seminorm. -/
theorem metricNorm_add_le_of_isPositive (x y : E) :
    metricNorm P (x + y) ≤ metricNorm P x + metricNorm P y := by
  have hsq : metricNorm P (x + y) ^ 2 ≤ (metricNorm P x + metricNorm P y) ^ 2 := by
    rw [metricNorm_add_sq_of_isPositive hP x y]
    linarith [(le_abs_self _).trans (abs_inner_le_metricNorm_of_isPositive hP x y)]
  nlinarith [metricNorm_nonneg P (x + y), metricNorm_nonneg P x, metricNorm_nonneg P y]

/-- Subtraction triangle inequality $\|x - y\|_P \le \|x\|_P + \|y\|_P$ for $P \succeq 0$. -/
theorem metricNorm_sub_le_of_isPositive (x y : E) :
    metricNorm P (x - y) ≤ metricNorm P x + metricNorm P y := by
  simpa [sub_eq_add_neg, metricNorm_neg] using metricNorm_add_le_of_isPositive hP x (-y)

/-- Triangle inequality for `metricInfDist P` on nonempty sets under $P \succeq 0$. -/
theorem metricInfDist_triangle_of_isPositive {S : Set E} (hS : S.Nonempty) (x y : E) :
    metricInfDist P x S ≤ metricNorm P (x - y) + metricInfDist P y S := by
  have hle : metricInfDist P x S - metricNorm P (x - y) ≤ metricInfDist P y S :=
    le_metricInfDist P hS fun z hz ↦ by
      have h2 : metricNorm P (x - z) ≤ metricNorm P (x - y) + metricNorm P (y - z) := by
        simpa [sub_add_sub_cancel] using metricNorm_add_le_of_isPositive hP (x - y) (y - z)
      linarith [metricInfDist_le_metricNorm P (x := x) hz]
  linarith

/-- Kernel-shift invariance of the PSD seminorm: if $P(u - v) = 0$, then $\|u\|_P = \|v\|_P$. -/
theorem metricNorm_eq_of_apply_sub_eq_zero {u v : E} (huv : P (u - v) = 0) :
    metricNorm P u = metricNorm P v := by
  have h0 : metricNorm P (u - v) = 0 := (metricNorm_eq_zero_iff_of_isPositive hP).mpr huv
  have hvu : metricNorm P (v - u) = 0 := by rw [← neg_sub u v, metricNorm_neg, h0]
  exact le_antisymm
    (by simpa [sub_add_cancel, h0] using metricNorm_add_le_of_isPositive hP (u - v) v)
    (by simpa [sub_add_cancel, hvu] using metricNorm_add_le_of_isPositive hP (v - u) u)
end PositiveOp

/-- A map $N : E \to E$ is *$P$-nonexpansive* if $\|N(x) - N(y)\|_P \le \|x - y\|_P$. -/
def IsMetricNonexpansive (P : E →L[ℝ] E) (N : E → E) : Prop :=
  ∀ x y : E, metricNorm P (N x - N y) ≤ metricNorm P (x - y)

theorem isMetricNonexpansive_def (P : E →L[ℝ] E) (N : E → E) :
    IsMetricNonexpansive P N = (∀ x y : E, metricNorm P (N x - N y) ≤ metricNorm P (x - y)) := rfl

@[simp, grind =] theorem isMetricNonexpansive_iff {P : E →L[ℝ] E} {N : E → E} :
    IsMetricNonexpansive P N ↔ ∀ x y : E, metricNorm P (N x - N y) ≤ metricNorm P (x - y) :=
  Iff.rfl

/-- Under $P = I$, $P$-nonexpansiveness coincides with $1$-Lipschitz continuity. -/
theorem isMetricNonexpansive_id_iff {N : E → E} :
    IsMetricNonexpansive (ContinuousLinearMap.id ℝ E) N ↔ LipschitzWith 1 N := by
  rw [isMetricNonexpansive_iff, lipschitzWith_iff_dist_le_mul]; simp [dist_eq_norm]

/-- Under $P = I$, $P$-firm nonexpansiveness coincides with `IsFirmlyNonexpansive`. -/
theorem isMetricFirmlyNonexpansive_id_iff {T : E → E} :
    IsMetricFirmlyNonexpansive (ContinuousLinearMap.id ℝ E) T ↔ IsFirmlyNonexpansive T := by
  rw [isFirmlyNonexpansive_iff_isCocoercive_one, isMetricFirmlyNonexpansive_iff, isCocoercive_iff]
  simp

section MetricFirmEquivalences
variable {P : E →L[ℝ] E} (hP : P.IsPositive)
include hP

/-- Quadratic-sum characterization of $P$-firm nonexpansiveness under $P \succeq 0$. -/
theorem isMetricFirmlyNonexpansive_iff_add_sq_le {T : E → E} :
    IsMetricFirmlyNonexpansive P T ↔
      ∀ x y : E, metricNorm P (T x - T y) ^ 2 + metricNorm P ((x - T x) - (y - T y)) ^ 2 ≤
        metricNorm P (x - y) ^ 2 := by
  simp only [isMetricFirmlyNonexpansive_iff]; refine forall₂_congr fun x y ↦ ?_
  rw [show (x - T x) - (y - T y) = (x - y) - (T x - T y) by abel,
    metricNorm_sub_sq_of_isPositive hP (x - y) (T x - T y),
    metricNorm_sq_of_isPositive hP (T x - T y),
    inner_comm_of_isPositive hP (x - y) (T x - T y)]
  constructor <;> intro h <;> linarith

/-- $I - T$ is $P$-firmly nonexpansive if and only if $T$ is $P$-firmly nonexpansive. -/
theorem isMetricFirmlyNonexpansive_sub_id_iff {T : E → E} :
    IsMetricFirmlyNonexpansive P (fun x ↦ x - T x) ↔ IsMetricFirmlyNonexpansive P T := by
  rw [isMetricFirmlyNonexpansive_iff_add_sq_le hP, isMetricFirmlyNonexpansive_iff_add_sq_le hP]
  refine forall₂_congr fun x y ↦ ?_; rw [sub_sub_cancel x (T x), sub_sub_cancel y (T y), add_comm]

/-- $T$ is $P$-firmly nonexpansive if and only if `reflectedOp T` is $P$-nonexpansive. -/
theorem isMetricFirmlyNonexpansive_iff_isMetricNonexpansive_reflectedOp {T : E → E} :
    IsMetricFirmlyNonexpansive P T ↔ IsMetricNonexpansive P (reflectedOp T) := by
  simp only [isMetricFirmlyNonexpansive_iff, isMetricNonexpansive_iff, reflectedOp_apply]
  refine forall₂_congr fun x y ↦ ?_
  have hsub : ((2 : ℝ) • T x - x) - ((2 : ℝ) • T y - y) = (2 : ℝ) • (T x - T y) - (x - y) := by
    rw [smul_sub]; abel
  have hexp : metricNorm P ((2 : ℝ) • (T x - T y) - (x - y)) ^ 2 =
      4 * ⟪T x - T y, P (T x - T y)⟫_ℝ - 4 * ⟪T x - T y, P (x - y)⟫_ℝ +
        metricNorm P (x - y) ^ 2 := by
    rw [metricNorm_sub_sq_of_isPositive hP ((2 : ℝ) • (T x - T y)) (x - y),
      metricNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_pow,
      metricNorm_sq_of_isPositive hP (T x - T y), real_inner_smul_left]; ring
  have hsq : metricNorm P ((2 : ℝ) • (T x - T y) - (x - y)) ≤ metricNorm P (x - y) ↔
      metricNorm P ((2 : ℝ) • (T x - T y) - (x - y)) ^ 2 ≤ metricNorm P (x - y) ^ 2 :=
    ⟨fun h ↦ pow_le_pow_left₀ (metricNorm_nonneg P _) h 2, fun h ↦ by
      nlinarith [metricNorm_nonneg P ((2 : ℝ) • (T x - T y) - (x - y)),
        metricNorm_nonneg P (x - y)]⟩
  rw [hsub, hsq, hexp]; constructor <;> intro h <;> linarith

/-- Every $P$-firmly nonexpansive operator is $P$-nonexpansive. -/
theorem IsMetricFirmlyNonexpansive.isMetricNonexpansive {T : E → E}
    (hT : IsMetricFirmlyNonexpansive P T) : IsMetricNonexpansive P T := fun x y ↦ by
  have hadd := (isMetricFirmlyNonexpansive_iff_add_sq_le hP).mp hT x y
  nlinarith [sq_nonneg (metricNorm P ((x - T x) - (y - T y))),
    metricNorm_nonneg P (T x - T y), metricNorm_nonneg P (x - y)]

/-- Kernel invariance of $P$-nonexpansive maps: $P(x - y) = 0 \implies P(N(x) - N(y)) = 0$. -/
theorem IsMetricNonexpansive.apply_sub_eq_zero {N : E → E} (hN : IsMetricNonexpansive P N)
    {x y : E} (hxy : P (x - y) = 0) : P (N x - N y) = 0 := by
  refine (metricNorm_eq_zero_iff_of_isPositive hP).mp (le_antisymm ?_ (metricNorm_nonneg P _))
  simpa [(metricNorm_eq_zero_iff_of_isPositive hP).mpr hxy] using hN x y

/-- Bridge from $P$-preconditioned monotone inclusions: if $F : E \to \mathcal{P}(E)$ is monotone
and $P(z - T(z)) \in F(T(z))$ for all $z \in E$, then $T$ is $P$-firmly nonexpansive. -/
theorem isMetricFirmlyNonexpansive_of_precond_mem {F : E → Set E} (hF : IsSetMonotone F)
    {T : E → E} (hT : ∀ z : E, P (z - T z) ∈ F (T z)) : IsMetricFirmlyNonexpansive P T :=
  fun x y ↦ by
    have hmono := hF (hT x) (hT y)
    rw [show P (x - T x) - P (y - T y) = P (x - y) - P (T x - T y) by
      rw [← map_sub, ← map_sub]; congr 1; abel, inner_sub_right] at hmono
    have _ := hP
    linarith
end MetricFirmEquivalences

/-- If $P(z - T(z)) \in F(T(z))$ for all $z$, then $\mathrm{Fix}(T) \subseteq \mathrm{zer}(F)$. -/
theorem fixedPoints_subset_zeroSet_of_precond_mem {P : E →L[ℝ] E} {F : E → Set E} {T : E → E}
    (hT : ∀ z : E, P (z - T z) ∈ F (T z)) : Function.fixedPoints T ⊆ zeroSet F := fun z hz ↦ by
  have hz' : T z = z := hz; simpa [hz'] using hT z

end PositiveSeminorm

/-! ### Lieder's Exact $O(1/(k+1))$ Rate and Anchor-Ball Invariance -/

section LiederRate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section PositiveLieder
variable {P : E →L[ℝ] E} (hP : P.IsPositive)
include hP

private lemma lieder_potential_nonpos {N : E → E} (hN : IsMetricNonexpansive P N) (z₀ : E) :
    ∀ k : ℕ, ((k : ℝ) * ((k : ℝ) + 1) / 2) *
        metricNorm P (liederHalpernIter N z₀ k - N (liederHalpernIter N z₀ k)) ^ 2 +
      ((k : ℝ) + 1) *
        ⟪liederHalpernIter N z₀ k - N (liederHalpernIter N z₀ k),
          P (liederHalpernIter N z₀ k - z₀)⟫_ℝ ≤ 0 := by
  intro k; induction k with
  | zero => simp
  | succ k ih =>
    set z := liederHalpernIter N z₀ k; set z' := liederHalpernIter N z₀ (k + 1)
    set a := z - N z; set b := z' - N z'; set s := z' - z; set n : ℝ := (k : ℝ) + 1
    have hn1_pos : (0 : ℝ) < n + 1 := by positivity
    have hns : (n + 1) • s = -(n • a) - (z - z₀) := by
      have hz' : z' = (n / (n + 1)) • N z + (1 / (n + 1)) • z₀ := by
        dsimp only [z', z, n]; rw [liederHalpernIter_succ]; ring_nf
      calc (n + 1) • s = (n + 1) • ((n / (n + 1)) • N z + (1 / (n + 1)) • z₀ - z) := by
            dsimp only [s]; rw [hz']
        _ = ((n + 1) * (n / (n + 1))) • N z + ((n + 1) * (1 / (n + 1))) • z₀ -
              (n + 1) • z := by rw [smul_sub, smul_add, smul_smul, smul_smul]
        _ = n • N z + (1 : ℝ) • z₀ - (n + 1) • z := by
            rw [mul_div_cancel₀ _ hn1_pos.ne', mul_div_cancel₀ _ hn1_pos.ne']
        _ = -(n • a) - (z - z₀) := by
            rw [one_smul, show (n + 1) • z = n • z + z by rw [add_smul, one_smul],
              smul_sub n z (N z)]; abel
    have hdz : z - z₀ = -((n + 1) • s) - n • a := by
      have h := congrArg (fun v ↦ v - (n + 1) • s + (z - z₀)) hns
      calc z - z₀ = (n + 1) • s - (n + 1) • s + (z - z₀) := by abel
        _ = (-(n • a) - (z - z₀)) - (n + 1) • s + (z - z₀) := h
        _ = -((n + 1) • s) - n • a := by abel
    have hdz' : z' - z₀ = -(n • (s + a)) := by
      calc z' - z₀ = (z - z₀) + s := by dsimp only [s]; abel
        _ = -((n + 1) • s) - n • a + s := by rw [hdz]
        _ = -(n • (s + a)) := by rw [add_smul, one_smul, smul_add]; abel
    have hMk : ((k : ℝ) * ((k : ℝ) + 1) / 2) * metricNorm P a ^ 2 +
        ((k : ℝ) + 1) * ⟪a, P (z - z₀)⟫_ℝ =
      -(n * (n + 1) / 2) * (metricNorm P a ^ 2 + 2 * ⟪a, P s⟫_ℝ) := by
      rw [hdz, map_sub, map_neg, map_smul, map_smul, inner_sub_right, inner_neg_right,
        real_inner_smul_right, real_inner_smul_right, ← metricNorm_sq_of_isPositive hP a,
        show (k : ℝ) = n - 1 by dsimp only [n]; ring]; ring
    have hMk1 : (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) / 2) * metricNorm P b ^ 2 +
        (((k + 1 : ℕ) : ℝ) + 1) * ⟪b, P (z' - z₀)⟫_ℝ =
      (n * (n + 1) / 2) * (metricNorm P b ^ 2 - 2 * ⟪b, P (s + a)⟫_ℝ) := by
      rw [show ((k + 1 : ℕ) : ℝ) = n by dsimp only [n]; push_cast; ring, hdz', map_neg, map_smul,
        inner_neg_right, real_inner_smul_right]; ring
    have hdiff_id :
        (n * (n + 1) / 2) * (metricNorm P b ^ 2 - 2 * ⟪b, P (s + a)⟫_ℝ) -
          (-(n * (n + 1) / 2) * (metricNorm P a ^ 2 + 2 * ⟪a, P s⟫_ℝ)) =
        (n * (n + 1) / 2) * (metricNorm P (N z' - N z) ^ 2 - metricNorm P s ^ 2) := by
      rw [show N z' - N z = (s + a) - b by dsimp only [s, a, b]; abel,
        metricNorm_sub_sq_of_isPositive hP (s + a) b,
        metricNorm_add_sq_of_isPositive hP s a, inner_comm_of_isPositive hP (s + a) b,
        inner_comm_of_isPositive hP s a]; ring
    have hstep_le :
        (n * (n + 1) / 2) * (metricNorm P (N z' - N z) ^ 2 - metricNorm P s ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by
        have hsq := pow_le_pow_left₀ (metricNorm_nonneg P _) (hN z' z) 2; linarith)
    have ih' : -(n * (n + 1) / 2) * (metricNorm P a ^ 2 + 2 * ⟪a, P s⟫_ℝ) ≤ 0 := by
      have ih0 : ((k : ℝ) * ((k : ℝ) + 1) / 2) * metricNorm P a ^ 2 +
          ((k : ℝ) + 1) * ⟪a, P (z - z₀)⟫_ℝ ≤ 0 := ih
      rwa [hMk] at ih0
    change (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) / 2) * metricNorm P b ^ 2 +
        (((k + 1 : ℕ) : ℝ) + 1) * ⟪b, P (z' - z₀)⟫_ℝ ≤ 0
    rw [hMk1]; linarith [hdiff_id, hstep_le, ih']

/-- **Lieder's exact $O(1/(k+1))$ rate** in a PSD operator seminorm: for any $P$-nonexpansive
map $N : E \to E$ and fixed point $z^\star \in \mathrm{Fix}(N)$,
$\|z_k - N(z_k)\|_P \le \frac{2 \|z_0 - z^\star\|_P}{k + 1}$. -/
theorem metricNorm_sub_halpernIter_le {N : E → E} (hN : IsMetricNonexpansive P N)
    {zStar : E} (hzStar : zStar ∈ Function.fixedPoints N) (z₀ : E) (k : ℕ) :
    metricNorm P (liederHalpernIter N z₀ k - N (liederHalpernIter N z₀ k)) ≤
      2 * metricNorm P (z₀ - zStar) / (k + 1 : ℝ) := by
  set z := liederHalpernIter N z₀ k; set u := z - N z
  have hMk : ((k : ℝ) * ((k : ℝ) + 1) / 2) * metricNorm P u ^ 2 +
      ((k : ℝ) + 1) * ⟪u, P (z - z₀)⟫_ℝ ≤ 0 := lieder_potential_nonpos hP hN z₀ k
  have hfix_sq : metricNorm P (N z - zStar) ^ 2 ≤ metricNorm P (z - zStar) ^ 2 :=
    pow_le_pow_left₀ (metricNorm_nonneg P _) (by simpa [hzStar.eq] using hN z zStar) 2
  rw [show N z - zStar = (z - zStar) - u by dsimp only [u]; abel,
    metricNorm_sub_sq_of_isPositive hP (z - zStar) u,
    inner_comm_of_isPositive hP u (z - zStar)] at hfix_sq
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hfix_scaled : (((k : ℝ) + 1) / 2) * metricNorm P u ^ 2 +
      ((k : ℝ) + 1) * ⟪u, P (zStar - z)⟫_ℝ ≤ 0 := by
    rw [show ⟪u, P (zStar - z)⟫_ℝ = -⟪u, P (z - zStar)⟫_ℝ by
      rw [← neg_sub z zStar, map_neg, inner_neg_right]]; nlinarith [hfix_sq]
  have hsum : (((k : ℝ) + 1) ^ 2 / 2) * metricNorm P u ^ 2 ≤
      ((k : ℝ) + 1) * ⟪u, P (z₀ - zStar)⟫_ℝ := by
    have hinner : ⟪u, P (z - z₀)⟫_ℝ + ⟪u, P (zStar - z)⟫_ℝ = -⟪u, P (z₀ - zStar)⟫_ℝ := by
      rw [← inner_add_right, ← map_add, show (z - z₀) + (zStar - z) = -(z₀ - zStar) by abel,
        map_neg, inner_neg_right]
    nlinarith [hMk, hfix_scaled, hinner]
  have hquad : (((k : ℝ) + 1) ^ 2 / 2) * metricNorm P u ^ 2 ≤
      ((k : ℝ) + 1) * (metricNorm P u * metricNorm P (z₀ - zStar)) :=
    hsum.trans (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (abs_inner_le_metricNorm_of_isPositive hP u (z₀ - zStar))) hk1.le)
  by_cases hu : metricNorm P u = 0
  · rw [hu]; exact div_nonneg (mul_nonneg zero_le_two (metricNorm_nonneg P _)) hk1.le
  · have hu_pos : 0 < metricNorm P u := lt_of_le_of_ne (metricNorm_nonneg P u) (Ne.symm hu)
    rw [le_div_iff₀ hk1]
    have hfac : ((k : ℝ) + 1) * metricNorm P u * (((k : ℝ) + 1) * metricNorm P u) ≤
        ((k : ℝ) + 1) * metricNorm P u * (2 * metricNorm P (z₀ - zStar)) := by nlinarith
    linarith [le_of_mul_le_mul_left hfac (mul_pos hk1 hu_pos)]

/-- Infimal-distance form of Lieder's $O(1/(k+1))$ rate for Halpern iterates in a PSD seminorm. -/
theorem metricNorm_sub_halpernIter_le_div_metricInfDist {N : E → E}
    (hN : IsMetricNonexpansive P N) (hFix : (Function.fixedPoints N).Nonempty)
    (z₀ : E) (k : ℕ) :
    metricNorm P (liederHalpernIter N z₀ k - N (liederHalpernIter N z₀ k)) ≤
      2 * metricInfDist P z₀ (Function.fixedPoints N) / (k + 1 : ℝ) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [le_div_iff₀ hk1]
  have hle :
      metricNorm P (liederHalpernIter N z₀ k - N (liederHalpernIter N z₀ k)) * ((k : ℝ) + 1) / 2 ≤
      metricInfDist P z₀ (Function.fixedPoints N) :=
    le_metricInfDist P hFix fun _ hzStar ↦ by
      linarith [(le_div_iff₀ hk1).mp (metricNorm_sub_halpernIter_le hP hN hzStar z₀ k)]
  linarith

/-- **Reflected Halpern $O(1/(k+1))$ rate** in a PSD operator seminorm: for any $P$-firmly
nonexpansive map $T : E \to E$ and fixed point $z^\star \in \mathrm{Fix}(T)$,
$\|z_k - T(z_k)\|_P \le \frac{\|z_0 - z^\star\|_P}{k + 1}$. -/
theorem metricNorm_sub_reflectedHalpernIter_le {T : E → E}
    (hT : IsMetricFirmlyNonexpansive P T) {zStar : E} (hzStar : zStar ∈ Function.fixedPoints T)
    (z₀ : E) (k : ℕ) :
    metricNorm P (reflectedHalpernIter T z₀ k - T (reflectedHalpernIter T z₀ k)) ≤
      metricNorm P (z₀ - zStar) / (k + 1 : ℝ) := by
  have hN := (isMetricFirmlyNonexpansive_iff_isMetricNonexpansive_reflectedOp hP).mp hT
  have hzStar' : zStar ∈ Function.fixedPoints (reflectedOp T) := by rwa [fixedPoints_reflectedOp]
  have hrate := metricNorm_sub_halpernIter_le hP hN hzStar' z₀ k
  rw [← reflectedHalpernIter_def, sub_reflectedOp, metricNorm_smul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_div_assoc] at hrate
  linarith

/-- Infimal-distance form of the reflected Halpern $O(1/(k+1))$ rate in a PSD seminorm. -/
theorem metricNorm_sub_reflectedHalpernIter_le_div_metricInfDist {T : E → E}
    (hT : IsMetricFirmlyNonexpansive P T) (hFix : (Function.fixedPoints T).Nonempty)
    (z₀ : E) (k : ℕ) :
    metricNorm P (reflectedHalpernIter T z₀ k - T (reflectedHalpernIter T z₀ k)) ≤
      metricInfDist P z₀ (Function.fixedPoints T) / (k + 1 : ℝ) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [le_div_iff₀ hk1]
  exact le_metricInfDist P hFix fun _ hzStar ↦
    (le_div_iff₀ hk1).mp (metricNorm_sub_reflectedHalpernIter_le hP hT hzStar z₀ k)

/-- Anchor-ball invariance $\|z_k - z^\star\|_P \le \|z_0 - z^\star\|_P$ for Halpern iterates. -/
theorem metricNorm_halpernIter_sub_le {N : E → E} (hN : IsMetricNonexpansive P N)
    {zStar : E} (hzStar : zStar ∈ Function.fixedPoints N) (z₀ : E) (k : ℕ) :
    metricNorm P (liederHalpernIter N z₀ k - zStar) ≤ metricNorm P (z₀ - zStar) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have h1 : (0 : ℝ) ≤ ((k : ℝ) + 1) / ((k : ℝ) + 2) := by positivity
    have h2 : (0 : ℝ) ≤ 1 / ((k : ℝ) + 2) := by positivity
    have hsum : ((k : ℝ) + 1) / ((k : ℝ) + 2) + 1 / ((k : ℝ) + 2) = 1 := by
      field_simp [hpos.ne']; ring
    have hz1 : (((k : ℝ) + 1) / ((k : ℝ) + 2)) • zStar + (1 / ((k : ℝ) + 2)) • zStar = zStar :=
      by rw [← add_smul, hsum, one_smul]
    have hsplit : liederHalpernIter N z₀ (k + 1) - zStar =
        (((k : ℝ) + 1) / ((k : ℝ) + 2)) • (N (liederHalpernIter N z₀ k) - N zStar) +
          (1 / ((k : ℝ) + 2)) • (z₀ - zStar) := by
      rw [liederHalpernIter_succ, hzStar.eq, smul_sub, smul_sub]
      calc (((k : ℝ) + 1) / ((k : ℝ) + 2)) • N (liederHalpernIter N z₀ k) +
              (1 / ((k : ℝ) + 2)) • z₀ - zStar
          = (((k : ℝ) + 1) / ((k : ℝ) + 2)) • N (liederHalpernIter N z₀ k) +
              (1 / ((k : ℝ) + 2)) • z₀ -
              ((((k : ℝ) + 1) / ((k : ℝ) + 2)) • zStar + (1 / ((k : ℝ) + 2)) • zStar) := by
            rw [hz1]
        _ = _ := by abel
    calc metricNorm P (liederHalpernIter N z₀ (k + 1) - zStar)
        ≤ metricNorm P
            ((((k : ℝ) + 1) / ((k : ℝ) + 2)) • (N (liederHalpernIter N z₀ k) - N zStar)) +
            metricNorm P ((1 / ((k : ℝ) + 2)) • (z₀ - zStar)) := by
          rw [hsplit]; exact metricNorm_add_le_of_isPositive hP _ _
      _ = (((k : ℝ) + 1) / ((k : ℝ) + 2)) *
            metricNorm P (N (liederHalpernIter N z₀ k) - N zStar) +
            (1 / ((k : ℝ) + 2)) * metricNorm P (z₀ - zStar) := by
          rw [metricNorm_smul, metricNorm_smul, abs_of_nonneg h1, abs_of_nonneg h2]
      _ ≤ (((k : ℝ) + 1) / ((k : ℝ) + 2)) * metricNorm P (liederHalpernIter N z₀ k - zStar) +
            (1 / ((k : ℝ) + 2)) * metricNorm P (z₀ - zStar) := by
          gcongr; exact hN (liederHalpernIter N z₀ k) zStar
      _ ≤ (((k : ℝ) + 1) / ((k : ℝ) + 2)) * metricNorm P (z₀ - zStar) +
            (1 / ((k : ℝ) + 2)) * metricNorm P (z₀ - zStar) := by gcongr
      _ = metricNorm P (z₀ - zStar) := by rw [← add_mul, hsum, one_mul]

/-- Anchor-ball invariance in infimal distance for Halpern iterates of a $P$-nonexpansive map. -/
theorem metricInfDist_halpernIter_le {N : E → E} (hN : IsMetricNonexpansive P N)
    (hFix : (Function.fixedPoints N).Nonempty) (z₀ : E) (k : ℕ) :
    metricInfDist P (liederHalpernIter N z₀ k) (Function.fixedPoints N) ≤
      metricInfDist P z₀ (Function.fixedPoints N) :=
  le_metricInfDist P hFix fun _ hzStar ↦
    (metricInfDist_le_metricNorm P hzStar).trans (metricNorm_halpernIter_sub_le hP hN hzStar z₀ k)
end PositiveLieder

/-- Single-step fixed-point distance contraction $\|N(z) - z^\star\|_P \le \|z - z^\star\|_P$. -/
theorem metricNorm_apply_sub_le_of_isFixedPt {P : E →L[ℝ] E} {N : E → E}
    (hN : IsMetricNonexpansive P N) {zStar : E} (hzStar : zStar ∈ Function.fixedPoints N) (z : E) :
    metricNorm P (N z - zStar) ≤ metricNorm P (z - zStar) := by simpa [hzStar.eq] using hN z zStar

/-- Single-step infimal-distance contraction for a $P$-nonexpansive map. -/
theorem metricInfDist_apply_le {P : E →L[ℝ] E} {T : E → E}
    (hT : IsMetricNonexpansive P T) (hFix : (Function.fixedPoints T).Nonempty) (z : E) :
    metricInfDist P (T z) (Function.fixedPoints T) ≤ metricInfDist P z (Function.fixedPoints T) :=
  le_metricInfDist P hFix fun _ hzStar ↦
    (metricInfDist_le_metricNorm P hzStar).trans (metricNorm_apply_sub_le_of_isFixedPt hT hzStar z)

/-- **Lieder's exact $O(1/(k+1))$ rate** in the standard Hilbert norm for a $1$-Lipschitz map. -/
theorem norm_sub_halpernIter_le {N : E → E} (hN : LipschitzWith 1 N)
    {zStar : E} (hzStar : zStar ∈ Function.fixedPoints N) (z₀ : E) (k : ℕ) :
    ‖liederHalpernIter N z₀ k - N (liederHalpernIter N z₀ k)‖ ≤
      2 * ‖z₀ - zStar‖ / (k + 1 : ℝ) := by
  simpa only [metricNorm_id] using metricNorm_sub_halpernIter_le ContinuousLinearMap.isPositive_id
    (isMetricNonexpansive_id_iff.mpr hN) hzStar z₀ k

/-- Infimal-distance form of Lieder's exact $O(1/(k+1))$ rate in the standard Hilbert norm. -/
theorem norm_sub_halpernIter_le_div_infDist {N : E → E} (hN : LipschitzWith 1 N)
    (hFix : (Function.fixedPoints N).Nonempty) (z₀ : E) (k : ℕ) :
    ‖liederHalpernIter N z₀ k - N (liederHalpernIter N z₀ k)‖ ≤
      2 * Metric.infDist z₀ (Function.fixedPoints N) / (k + 1 : ℝ) := by
  simpa only [metricNorm_id, metricInfDist_id] using
    metricNorm_sub_halpernIter_le_div_metricInfDist ContinuousLinearMap.isPositive_id
      (isMetricNonexpansive_id_iff.mpr hN) hFix z₀ k

/-- Reflected Halpern $O(1/(k+1))$ rate in the standard Hilbert norm for firmly nonexpansive $T$. -/
theorem norm_sub_reflectedHalpernIter_le {T : E → E} (hT : IsFirmlyNonexpansive T)
    {zStar : E} (hzStar : zStar ∈ Function.fixedPoints T) (z₀ : E) (k : ℕ) :
    ‖reflectedHalpernIter T z₀ k - T (reflectedHalpernIter T z₀ k)‖ ≤
      ‖z₀ - zStar‖ / (k + 1 : ℝ) := by
  simpa only [metricNorm_id] using
    metricNorm_sub_reflectedHalpernIter_le ContinuousLinearMap.isPositive_id
      (isMetricFirmlyNonexpansive_id_iff.mpr hT) hzStar z₀ k

end LiederRate

/-! ### Adaptive $e^{-1}$-Decay Restarted Reflected Halpern Scheme -/

section AdaptiveRestart
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Adaptive $e^{-1}$-decay restart trigger for a reflected Halpern window anchored at `zAnchor`:
$1 \le k$ and $\|z_k - T(z_k)\|_P \le e^{-1} \|z_{\mathrm{anchor}} - T(z_{\mathrm{anchor}})\|_P$. -/
def IsAdaptiveHalpernRestart (P : E →L[ℝ] E) (T : E → E) (zAnchor : E) (k : ℕ) : Prop :=
  1 ≤ k ∧ metricNorm P (reflectedHalpernIter T zAnchor k - T (reflectedHalpernIter T zAnchor k)) ≤
    Real.exp (-1) * metricNorm P (zAnchor - T zAnchor)

theorem isAdaptiveHalpernRestart_def (P : E →L[ℝ] E) (T : E → E) (zAnchor : E) (k : ℕ) :
    IsAdaptiveHalpernRestart P T zAnchor k =
      (1 ≤ k ∧
        metricNorm P (reflectedHalpernIter T zAnchor k - T (reflectedHalpernIter T zAnchor k)) ≤
          Real.exp (-1) * metricNorm P (zAnchor - T zAnchor)) := rfl

@[simp, grind =] theorem isAdaptiveHalpernRestart_iff {P : E →L[ℝ] E} {T : E → E} {zAnchor : E}
    {k : ℕ} : IsAdaptiveHalpernRestart P T zAnchor k ↔
      1 ≤ k ∧
        metricNorm P (reflectedHalpernIter T zAnchor k - T (reflectedHalpernIter T zAnchor k)) ≤
          Real.exp (-1) * metricNorm P (zAnchor - T zAnchor) := Iff.rfl

/-- Minimal inner iteration index $k \ge 1$ triggering `IsAdaptiveHalpernRestart` from `anchor`. -/
noncomputable def adaptiveRestartNextStep (P : E →L[ℝ] E) (T : E → E) (anchor : E) : ℕ := by
  classical exact if h : ∃ k, IsAdaptiveHalpernRestart P T anchor k then Nat.find h else 1

theorem adaptiveRestartNextStep_def (P : E →L[ℝ] E) (T : E → E) (anchor : E) :
    adaptiveRestartNextStep P T anchor =
      (by classical
          exact if h : ∃ k, IsAdaptiveHalpernRestart P T anchor k then Nat.find h else 1) := rfl

/-- Window anchors $z^{n,0}$ for the adaptive $e^{-1}$-decay restarted reflected Halpern scheme. -/
noncomputable def adaptiveRestartAnchor (P : E →L[ℝ] E) (T : E → E) (z₀₀ : E) (k₀ : ℕ) : ℕ → E
  | 0 => z₀₀
  | 1 => T (reflectedHalpernIter T z₀₀ k₀)
  | n + 2 =>
    let a := adaptiveRestartAnchor P T z₀₀ k₀ (n + 1)
    T (reflectedHalpernIter T a (adaptiveRestartNextStep P T a))

/-- Window lengths $k_n$ for the adaptive restarted reflected Halpern scheme. -/
noncomputable def adaptiveRestartStep (P : E →L[ℝ] E) (T : E → E) (z₀₀ : E) (k₀ : ℕ) : ℕ → ℕ
  | 0 => k₀
  | n + 1 => adaptiveRestartNextStep P T (adaptiveRestartAnchor P T z₀₀ k₀ (n + 1))

theorem adaptiveRestartAnchor_def (P : E →L[ℝ] E) (T : E → E) (z₀₀ : E) (k₀ : ℕ) :
    ∀ n : ℕ, adaptiveRestartAnchor P T z₀₀ k₀ n =
      match n with
      | 0 => z₀₀
      | m + 1 => T (reflectedHalpernIter T (adaptiveRestartAnchor P T z₀₀ k₀ m)
          (adaptiveRestartStep P T z₀₀ k₀ m))
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

@[simp, grind =] theorem adaptiveRestartAnchor_zero (P : E →L[ℝ] E) (T : E → E) (z₀₀ : E)
    (k₀ : ℕ) : adaptiveRestartAnchor P T z₀₀ k₀ 0 = z₀₀ := rfl

@[simp, grind =] theorem adaptiveRestartAnchor_succ (P : E →L[ℝ] E) (T : E → E) (z₀₀ : E)
    (k₀ n : ℕ) : adaptiveRestartAnchor P T z₀₀ k₀ (n + 1) =
      T (reflectedHalpernIter T (adaptiveRestartAnchor P T z₀₀ k₀ n)
        (adaptiveRestartStep P T z₀₀ k₀ n)) := by cases n <;> rfl

theorem adaptiveRestartStep_def (P : E →L[ℝ] E) (T : E → E) (z₀₀ : E) (k₀ : ℕ) :
    ∀ n : ℕ, adaptiveRestartStep P T z₀₀ k₀ n =
      match n with
      | 0 => k₀
      | m + 1 => adaptiveRestartNextStep P T (adaptiveRestartAnchor P T z₀₀ k₀ (m + 1))
  | 0 => rfl
  | _ + 1 => rfl

@[simp, grind =] theorem adaptiveRestartStep_zero (P : E →L[ℝ] E) (T : E → E) (z₀₀ : E) (k₀ : ℕ) :
    adaptiveRestartStep P T z₀₀ k₀ 0 = k₀ := rfl

@[grind =] theorem adaptiveRestartStep_succ (P : E →L[ℝ] E) (T : E → E) (z₀₀ : E) (k₀ n : ℕ) :
    adaptiveRestartStep P T z₀₀ k₀ (n + 1) =
      adaptiveRestartNextStep P T (adaptiveRestartAnchor P T z₀₀ k₀ (n + 1)) := rfl

/-- Inner reflected Halpern iterate $z^{n, k}$ in restart window $n$ at inner step $k$. -/
noncomputable def adaptiveRestartIter (P : E →L[ℝ] E) (T : E → E) (z₀₀ : E) (k₀ n k : ℕ) : E :=
  reflectedHalpernIter T (adaptiveRestartAnchor P T z₀₀ k₀ n) k

theorem adaptiveRestartIter_def (P : E →L[ℝ] E) (T : E → E) (z₀₀ : E) (k₀ n k : ℕ) :
    adaptiveRestartIter P T z₀₀ k₀ n k =
      reflectedHalpernIter T (adaptiveRestartAnchor P T z₀₀ k₀ n) k := rfl

@[simp, grind =] theorem adaptiveRestartIter_zero (P : E →L[ℝ] E) (T : E → E) (z₀₀ : E)
    (k₀ n : ℕ) : adaptiveRestartIter P T z₀₀ k₀ n 0 = adaptiveRestartAnchor P T z₀₀ k₀ n := rfl

@[simp, grind =] theorem adaptiveRestartIter_succ (P : E →L[ℝ] E) (T : E → E) (z₀₀ : E)
    (k₀ n k : ℕ) : adaptiveRestartIter P T z₀₀ k₀ n (k + 1) =
      ((k + 1 : ℝ) / (k + 2 : ℝ)) •
          ((2 : ℝ) • T (adaptiveRestartIter P T z₀₀ k₀ n k) -
            adaptiveRestartIter P T z₀₀ k₀ n k) +
        (1 / (k + 2 : ℝ)) • adaptiveRestartAnchor P T z₀₀ k₀ n := rfl

section RestartConvergence
variable {P : E →L[ℝ] E} (hP : P.IsPositive) {T : E → E}
  (hT : IsMetricFirmlyNonexpansive P T) (hFix : (Function.fixedPoints T).Nonempty)
include hP hT hFix

/-- Every restart anchor stays inside the initial $P$-distance sublevel ball around
$\mathrm{Fix}(T)$. -/
theorem adaptiveRestartAnchor_metricInfDist_le_init (z₀₀ : E) (k₀ n : ℕ) :
    metricInfDist P (adaptiveRestartAnchor P T z₀₀ k₀ n) (Function.fixedPoints T) ≤
      metricInfDist P z₀₀ (Function.fixedPoints T) := by
  have hN := (isMetricFirmlyNonexpansive_iff_isMetricNonexpansive_reflectedOp hP).mp hT
  have hFixR : (Function.fixedPoints (reflectedOp T)).Nonempty := by rwa [fixedPoints_reflectedOp]
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [adaptiveRestartAnchor_succ]
    refine (metricInfDist_apply_le (hT.isMetricNonexpansive hP) hFix _).trans
      ((?_ : metricInfDist P _ _ ≤
        metricInfDist P (adaptiveRestartAnchor P T z₀₀ k₀ n) _).trans ih)
    simpa only [reflectedHalpernIter_def, fixedPoints_reflectedOp] using
      metricInfDist_halpernIter_le hP hN hFixR (adaptiveRestartAnchor P T z₀₀ k₀ n)
        (adaptiveRestartStep P T z₀₀ k₀ n)

/-- Every inner iterate $z^{n, k}$ stays inside the initial $P$-distance sublevel ball around
$\mathrm{Fix}(T)$. -/
theorem adaptiveRestartIter_metricInfDist_le_init (z₀₀ : E) (k₀ n k : ℕ) :
    metricInfDist P (adaptiveRestartIter P T z₀₀ k₀ n k) (Function.fixedPoints T) ≤
      metricInfDist P z₀₀ (Function.fixedPoints T) := by
  have hN := (isMetricFirmlyNonexpansive_iff_isMetricNonexpansive_reflectedOp hP).mp hT
  have hFixR : (Function.fixedPoints (reflectedOp T)).Nonempty := by rwa [fixedPoints_reflectedOp]
  refine (?_ : metricInfDist P _ _ ≤
      metricInfDist P (adaptiveRestartAnchor P T z₀₀ k₀ n) _).trans
    (adaptiveRestartAnchor_metricInfDist_le_init hP hT hFix z₀₀ k₀ n)
  simpa only [adaptiveRestartIter_def, reflectedHalpernIter_def, fixedPoints_reflectedOp] using
    metricInfDist_halpernIter_le hP hN hFixR (adaptiveRestartAnchor P T z₀₀ k₀ n) k

/-- Under metric sharpness $\alpha\,\mathrm{dist}_P(z, \mathrm{Fix}(T)) \le \|z - T(z)\|_P$ at
`zAnchor`, the adaptive $e^{-1}$-decay restart condition holds at $k = \lceil e / \alpha \rceil$. -/
theorem exists_isAdaptiveHalpernRestart_le_ceil {α : ℝ} (hα : 0 < α) {zAnchor : E}
    (hsharp : α * metricInfDist P zAnchor (Function.fixedPoints T) ≤
      metricNorm P (zAnchor - T zAnchor)) :
    ∃ k : ℕ, IsAdaptiveHalpernRestart P T zAnchor k ∧ k ≤ ⌈Real.exp 1 / α⌉₊ := by
  set K : ℕ := ⌈Real.exp 1 / α⌉₊
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hinv_le : 1 / (α * ((K : ℝ) + 1)) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos 1)
      (by nlinarith [(div_le_iff₀' hα).mp (Nat.le_ceil (Real.exp 1 / α))])
  refine ⟨K, ⟨Nat.ceil_pos.mpr (div_pos (Real.exp_pos 1) hα), ?_⟩, le_rfl⟩
  calc metricNorm P (reflectedHalpernIter T zAnchor K - T (reflectedHalpernIter T zAnchor K))
      ≤ metricInfDist P zAnchor (Function.fixedPoints T) / ((K : ℝ) + 1) :=
        metricNorm_sub_reflectedHalpernIter_le_div_metricInfDist hP hT hFix zAnchor K
    _ ≤ (metricNorm P (zAnchor - T zAnchor) / α) / ((K : ℝ) + 1) := by
        gcongr; exact (le_div_iff₀' hα).mpr hsharp
    _ = (1 / (α * ((K : ℝ) + 1))) * metricNorm P (zAnchor - T zAnchor) := by
        field_simp [hα.ne', hK1_pos.ne']
    _ ≤ Real.exp (-1) * metricNorm P (zAnchor - T zAnchor) :=
        mul_le_mul_of_nonneg_right hinv_le (metricNorm_nonneg P _)

/-- Fixed-point residual bound after the initial restart window $n = 0$:
$\|z^{1,0} - T(z^{1,0})\|_P \le \frac{\mathrm{dist}_P(z_{0,0}, \mathrm{Fix}(T))}{k_0 + 1}$. -/
theorem adaptiveRestartAnchor_one_residual_le (z₀₀ : E) (k₀ : ℕ) :
    metricNorm P
        (adaptiveRestartAnchor P T z₀₀ k₀ 1 - T (adaptiveRestartAnchor P T z₀₀ k₀ 1)) ≤
      metricInfDist P z₀₀ (Function.fixedPoints T) / (k₀ + 1 : ℝ) := by
  rw [adaptiveRestartAnchor_succ, adaptiveRestartAnchor_zero, adaptiveRestartStep_zero]
  exact (hT.isMetricNonexpansive hP _ _).trans
    (metricNorm_sub_reflectedHalpernIter_le_div_metricInfDist hP hT hFix z₀₀ k₀)

section SharpBall
variable {α : ℝ} (hα : 0 < α) {z₀₀ : E} {k₀ : ℕ}
  (hsharp : ∀ z : E,
    metricInfDist P z (Function.fixedPoints T) ≤ metricInfDist P z₀₀ (Function.fixedPoints T) →
    α * metricInfDist P z (Function.fixedPoints T) ≤ metricNorm P (z - T z))
include hα hsharp

private lemma exists_restart_at_anchor (n : ℕ) :
    ∃ k : ℕ, IsAdaptiveHalpernRestart P T (adaptiveRestartAnchor P T z₀₀ k₀ n) k ∧
      k ≤ ⌈Real.exp 1 / α⌉₊ :=
  exists_isAdaptiveHalpernRestart_le_ceil hP hT hFix hα
    (hsharp _ (adaptiveRestartAnchor_metricInfDist_le_init hP hT hFix z₀₀ k₀ n))

/-- For every window $n \ge 1$, the adaptive step length $k_n$ satisfies `IsAdaptiveHalpernRestart`.
-/
theorem isAdaptiveHalpernRestart_adaptiveRestartStep {n : ℕ} (hn : 1 ≤ n) :
    IsAdaptiveHalpernRestart P T (adaptiveRestartAnchor P T z₀₀ k₀ n)
      (adaptiveRestartStep P T z₀₀ k₀ n) := by
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨k, hk, -⟩ := exists_restart_at_anchor hP hT hFix hα hsharp (k₀ := k₀) (m + 1)
    have hex : ∃ j, IsAdaptiveHalpernRestart P T (adaptiveRestartAnchor P T z₀₀ k₀ (m + 1)) j :=
      ⟨k, hk⟩
    classical
    rw [adaptiveRestartStep_succ, adaptiveRestartNextStep_def,
      dite_eq_left_of_eq_true (eq_true hex)]; exact Nat.find_spec hex

/-- Minimality of the adaptive restart step $k_n$ for every window $n \ge 1$. -/
theorem adaptiveRestartStep_min {n m : ℕ} (hn : 1 ≤ n)
    (hm : m < adaptiveRestartStep P T z₀₀ k₀ n) :
    ¬ IsAdaptiveHalpernRestart P T (adaptiveRestartAnchor P T z₀₀ k₀ n) m := by
  cases n with
  | zero => omega
  | succ r =>
    obtain ⟨k, hk, -⟩ := exists_restart_at_anchor hP hT hFix hα hsharp (k₀ := k₀) (r + 1)
    have hex : ∃ j, IsAdaptiveHalpernRestart P T (adaptiveRestartAnchor P T z₀₀ k₀ (r + 1)) j :=
      ⟨k, hk⟩
    classical
    rw [adaptiveRestartStep_succ, adaptiveRestartNextStep_def,
      dite_eq_left_of_eq_true (eq_true hex)] at hm; exact Nat.find_min hex hm

/-- Every adaptive restart window $n \ge 1$ executes at least one inner step ($1 \le k_n$). -/
theorem one_le_adaptiveRestartStep {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ adaptiveRestartStep P T z₀₀ k₀ n :=
  (isAdaptiveHalpernRestart_adaptiveRestartStep hP hT hFix hα hsharp hn).1

/-- Upper bound $k_n \le \lceil e / \alpha \rceil$ on each adaptive restart window $n \ge 1$. -/
theorem adaptiveRestartStep_le_ceil {n : ℕ} (hn : 1 ≤ n) :
    adaptiveRestartStep P T z₀₀ k₀ n ≤ ⌈Real.exp 1 / α⌉₊ := by
  cases n with
  | zero => omega
  | succ r =>
    obtain ⟨k, hk, hk_le⟩ := exists_restart_at_anchor hP hT hFix hα hsharp (k₀ := k₀) (r + 1)
    have hex : ∃ j, IsAdaptiveHalpernRestart P T (adaptiveRestartAnchor P T z₀₀ k₀ (r + 1)) j :=
      ⟨k, hk⟩
    classical
    rw [adaptiveRestartStep_succ, adaptiveRestartNextStep_def,
      dite_eq_left_of_eq_true (eq_true hex)]; exact (Nat.find_min' hex hk).trans hk_le

/-- Per-window $e^{-1}$-contraction of the anchor fixed-point residual for every window $n \ge 1$.
-/
theorem adaptiveRestartAnchor_succ_residual_le {n : ℕ} (hn : 1 ≤ n) :
    metricNorm P
        (adaptiveRestartAnchor P T z₀₀ k₀ (n + 1) -
          T (adaptiveRestartAnchor P T z₀₀ k₀ (n + 1))) ≤
      Real.exp (-1) *
        metricNorm P
          (adaptiveRestartAnchor P T z₀₀ k₀ n - T (adaptiveRestartAnchor P T z₀₀ k₀ n)) := by
  rw [adaptiveRestartAnchor_succ]
  exact (hT.isMetricNonexpansive hP _ _).trans
    (isAdaptiveHalpernRestart_adaptiveRestartStep hP hT hFix hα hsharp hn).2

/-- Exponential decay of anchor fixed-point residuals across restart windows $n \ge 1$. -/
theorem adaptiveRestartAnchor_residual_le {n : ℕ} (hn : 1 ≤ n) :
    metricNorm P
        (adaptiveRestartAnchor P T z₀₀ k₀ n - T (adaptiveRestartAnchor P T z₀₀ k₀ n)) ≤
      Real.exp (-((n : ℝ) - 1)) *
        (metricInfDist P z₀₀ (Function.fixedPoints T) / (k₀ + 1 : ℝ)) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simpa using adaptiveRestartAnchor_one_residual_le hP hT hFix z₀₀ k₀
    | succ r =>
      have hm : 1 ≤ r + 1 := Nat.succ_le_succ (Nat.zero_le r)
      calc metricNorm P
              (adaptiveRestartAnchor P T z₀₀ k₀ (r + 2) -
                T (adaptiveRestartAnchor P T z₀₀ k₀ (r + 2)))
          ≤ Real.exp (-1) *
              metricNorm P
                (adaptiveRestartAnchor P T z₀₀ k₀ (r + 1) -
                  T (adaptiveRestartAnchor P T z₀₀ k₀ (r + 1))) :=
            adaptiveRestartAnchor_succ_residual_le hP hT hFix hα hsharp hm
        _ ≤ Real.exp (-1) *
              (Real.exp (-(((r + 1 : ℕ) : ℝ) - 1)) *
                (metricInfDist P z₀₀ (Function.fixedPoints T) / (k₀ + 1 : ℝ))) :=
            mul_le_mul_of_nonneg_left (ih hm) (Real.exp_pos _).le
        _ = Real.exp (-(((r + 2 : ℕ) : ℝ) - 1)) *
              (metricInfDist P z₀₀ (Function.fixedPoints T) / (k₀ + 1 : ℝ)) := by
            rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring

/-- **Linear convergence of adaptive $e^{-1}$-decay restarted reflected Halpern anchors**:
for every window $n \ge 1$, $\mathrm{dist}_P(z^{n,0}, \mathrm{Fix}(T)) \le
\frac{e^{-(n-1)}}{\alpha(k_0 + 1)} \mathrm{dist}_P(z_{0,0}, \mathrm{Fix}(T))$. -/
theorem adaptiveRestartAnchor_metricInfDist_le {n : ℕ} (hn : 1 ≤ n) :
    metricInfDist P (adaptiveRestartAnchor P T z₀₀ k₀ n) (Function.fixedPoints T) ≤
      Real.exp (-((n : ℝ) - 1)) / (α * (k₀ + 1 : ℝ)) *
        metricInfDist P z₀₀ (Function.fixedPoints T) := by
  have hcomb := (hsharp _ (adaptiveRestartAnchor_metricInfDist_le_init hP hT hFix z₀₀ k₀ n)).trans
    (adaptiveRestartAnchor_residual_le hP hT hFix hα hsharp hn)
  have hk0 : (0 : ℝ) < (k₀ : ℝ) + 1 := by positivity
  calc metricInfDist P (adaptiveRestartAnchor P T z₀₀ k₀ n) (Function.fixedPoints T)
      ≤ (Real.exp (-((n : ℝ) - 1)) *
          (metricInfDist P z₀₀ (Function.fixedPoints T) / (k₀ + 1 : ℝ))) / α :=
        (le_div_iff₀' hα).mpr hcomb
    _ = Real.exp (-((n : ℝ) - 1)) / (α * (k₀ + 1 : ℝ)) *
          metricInfDist P z₀₀ (Function.fixedPoints T) := by field_simp [hα.ne', hk0.ne']
end SharpBall

end RestartConvergence

end AdaptiveRestart

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]

/-- Degenerate PSD seminorm witness on `WithLp 2 (E × E)`: $P(x, y) = (x, 0)$ is positive
semidefinite with a nontrivial kernel, and $T(x, y) = (0, 2 y)$ is $P$-firmly nonexpansive while
failing $1$-Lipschitz continuity. -/
theorem exists_degenerate_isPositive_isMetricFirmlyNonexpansive_not_lipschitzWith_one :
    ∃ (P : WithLp 2 (E × E) →L[ℝ] WithLp 2 (E × E)) (T : WithLp 2 (E × E) → WithLp 2 (E × E)),
      P.IsPositive ∧ (∃ v : WithLp 2 (E × E), v ≠ 0 ∧ P v = 0) ∧
        IsMetricFirmlyNonexpansive P T ∧ ¬ LipschitzWith 1 T := by
  let P : WithLp 2 (E × E) →L[ℝ] WithLp 2 (E × E) := prodMetricOp (ContinuousLinearMap.id ℝ E) 0
  let T : WithLp 2 (E × E) → WithLp 2 (E × E) :=
    fun z ↦ WithLp.toLp 2 ((0 : E), (2 : ℝ) • z.ofLp.2)
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  refine ⟨P, T, (ContinuousLinearMap.isPositive_iff P).mpr ⟨fun u v ↦ ?_, fun u ↦ ?_⟩,
    ⟨WithLp.toLp 2 (0, e), fun h0 ↦ he (congrArg (fun z : WithLp 2 (E × E) ↦ z.ofLp.2) h0),
      by apply WithLp.ofLp_injective; apply Prod.ext <;> simp [P]⟩, fun u w ↦ ?_, fun hlip ↦ ?_⟩
  · simp [P, WithLp.prod_inner_apply]
  · simp [P, WithLp.prod_inner_apply]
  · have hP0 : P (T u - T w) = 0 := by apply WithLp.ofLp_injective; apply Prod.ext <;> simp [P, T]
    rw [hP0, inner_zero_right,
      show ⟪T u - T w, P (u - w)⟫_ℝ = 0 by simp [P, T, WithLp.prod_inner_apply]]
  · let v : WithLp 2 (E × E) := WithLp.toLp 2 (0, e)
    have hdist := hlip.dist_le_mul v 0
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, sub_zero] at hdist
    have hT0 : T 0 = 0 := by apply WithLp.ofLp_injective; apply Prod.ext <;> simp [T]
    have hTv : ‖T v‖ = 2 * ‖e‖ := by
      have hsq : ‖T v‖ ^ 2 = (2 * ‖e‖) ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp [T, v, norm_smul]
      nlinarith [norm_nonneg (T v), norm_nonneg e]
    have hv : ‖v‖ = ‖e‖ := by
      have hsq : ‖v‖ ^ 2 = ‖e‖ ^ 2 := by rw [WithLp.prod_norm_sq_eq_of_L2]; simp [v]
      nlinarith [norm_nonneg v, norm_nonneg e]
    rw [hT0, sub_zero, hTv, hv] at hdist; linarith [norm_pos_iff.mpr he]

/-- Sharpness witness for Lieder's constant $2$ at $k = 0$: for $N(x) = -x$ and $z_0 \neq 0$,
$\|z_0 - N(z_0)\| = 2 \|z_0 - 0\| / (0 + 1) > 0$. -/
theorem exists_halpernIter_lieder_rate_tight :
    ∃ (N : E → E) (z₀ zStar : E),
      LipschitzWith 1 N ∧ zStar ∈ Function.fixedPoints N ∧ 0 < ‖z₀ - zStar‖ ∧
        ‖liederHalpernIter N z₀ 0 - N (liederHalpernIter N z₀ 0)‖ =
          2 * ‖z₀ - zStar‖ / (0 + 1 : ℝ) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun x ↦ -x, v, 0, lipschitzWith_one_neg_id, by simp [Function.IsFixedPt],
    by simpa using norm_pos_iff.mpr hv, by simp [sub_neg_eq_add, ← two_smul ℝ v, norm_smul]⟩

/-- Negative witness: negation $x \mapsto -x$ is not $I$-firmly nonexpansive on nontrivial $E$. -/
theorem not_isMetricFirmlyNonexpansive_id_neg :
    ¬ IsMetricFirmlyNonexpansive (ContinuousLinearMap.id ℝ E) (fun x : E ↦ -x) := by
  rw [isMetricFirmlyNonexpansive_id_iff]; exact not_isFirmlyNonexpansive_neg_id
end Witnesses

end MonotoneOperator
