module

public import PaperLib.Analysis.Normed.OrderUnitSpace.Basic
public import Mathlib.Algebra.Module.Submodule.Order

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs

/-!
# Normed Orthogonalities, Absolute Order-Unit Spaces, and Order Ideals

Normed $1$- and $\infty$-orthogonalities (`PaperLib.OrderUnitSpace.IsOneOrthogonal` `⊥₁`,
`PaperLib.OrderUnitSpace.IsInftyOrthogonal` `⊥∞`), absolute $\infty$-orthogonality
(`PaperLib.OrderUnitSpace.AbsInftyOrthogonal` `⊥∞ᵃ`), absolute order-unit spaces
(`PaperLib.OrderUnitSpace.IsAbsoluteOrderUnitSpace`), the $\mathrm{C}^*$-algebraic equivalence
`a ⊥∞ᵃ b ↔ a * b = 0`, the order unit property (`PaperLib.OrderUnitSpace.HasOrderUnitProperty`),
and principal order ideals (`PaperLib.OrderUnitSpace.orderIdeal`).

## Main definitions

- `PaperLib.OrderUnitSpace.IsOneOrthogonal`, `PaperLib.OrderUnitSpace.IsInftyOrthogonal`,
  `PaperLib.OrderUnitSpace.AbsInftyOrthogonal`: normed $1$- and $\infty$-orthogonality and
  absolute $\infty$-orthogonality on positive cones.
- `PaperLib.OrderUnitSpace.IsAbsoluteOrderUnitSpace`: absolute order-unit space typeclass.
- `PaperLib.OrderUnitSpace.HasOrderUnitProperty`, `PaperLib.OrderUnitSpace.orderIdeal`: order
  unit property and principal order ideals $V_u$.

## Main results

- `PaperLib.OrderUnitSpace.isOneOrthogonal_def`, `PaperLib.OrderUnitSpace.isOneOrthogonal_iff`,
  `PaperLib.OrderUnitSpace.isInftyOrthogonal_def`, `PaperLib.OrderUnitSpace.isInftyOrthogonal_iff`:
  normed $1$- and $\infty$-orthogonality characterizations, scaling/negation/symmetry invariance,
  and sum/difference norm formulas.
- `PaperLib.OrderUnitSpace.absInftyOrthogonal_def`,
  `PaperLib.OrderUnitSpace.absInftyOrthogonal_iff`: absolute $\infty$-orthogonality symmetry,
  scaling, downward monotonicity, and `u ⊥∞ᵃ v → u ⊥∞ v`.
- `PaperLib.OrderUnitSpace.instIsAbsoluteOrderUnitSpaceReal`,
  `PaperLib.OrderUnitSpace.instIsAbsoluteOrderUnitSpaceSelfAdjoint`: canonical absolute
  order-unit space instances on `ℝ` and `selfAdjoint A`.
- `PaperLib.OrderUnitSpace.cstar_mul_eq_zero_of_absInftyOrthogonal`,
  `PaperLib.OrderUnitSpace.cstar_absInftyOrthogonal_of_mul_eq_zero`,
  `PaperLib.OrderUnitSpace.cstar_absInftyOrthogonal_iff_mul_eq_zero`: characterization
  `a ⊥∞ᵃ b ↔ a * b = 0` for positive elements in non-unital and unital $\mathrm{C}^*$-algebras.
- `PaperLib.OrderUnitSpace.isClosed_orderIdeal`,
  `PaperLib.OrderUnitSpace.instIsOrderUnitSpaceOrderIdeal`: closed order-unit subspace structure
  on principal order ideals $V_u$.

## References

- E. M. Alfsen and F. W. Shultz, *State Spaces of Operator Algebras*, Birkhäuser, 2001,
  DOI `10.1007/978-1-4612-0147-2`.
- E. M. Alfsen and F. W. Shultz, *Geometry of State Spaces of Operator Algebras*, Birkhäuser, 2003,
  DOI `10.1007/978-1-4612-0019-2`.
- A. K. Karn, *Orthogonality in $\ell_p$-spaces and its bearing on ordered Banach spaces*,
  Positivity **18** (2014), no. 2, 223–234, DOI `10.1007/s11117-013-0242-8`.
- A. K. Karn and A. Kumar, *Isometries of absolute order unit spaces*, Positivity **24** (2020),
  no. 5, 1263–1277, DOI `10.1007/s11117-019-00731-y`.
- A. K. Karn and A. Kumar, *Partial isometries in an absolute order unit space*, Banach J. Math.
  Anal. **15** (2021), no. 1, DOI `10.1007/s43037-020-00105-7`.
- G. J. Murphy, *$C^*$-Algebras and Operator Theory*, Academic Press, 1990,
  DOI `10.1016/c2009-0-22289-6`.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped CStarAlgebra ENNReal NNReal

namespace PaperLib.OrderUnitSpace

/-! ### Normed $1$-Orthogonality and $\infty$-Orthogonality -/

/-- Normed $1$-orthogonality: `x ⊥₁ y` when `‖x + k • y‖ = ‖x‖ + ‖k • y‖` for all `k : ℝ`. -/
@[expose] def IsOneOrthogonal {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X]
    (x y : X) : Prop :=
  ∀ k : ℝ, ‖x + k • y‖ = ‖x‖ + ‖k • y‖

@[inherit_doc] scoped infix:50 " ⊥₁ " => IsOneOrthogonal

/-- Equational unfolding of `IsOneOrthogonal`. -/
theorem isOneOrthogonal_def {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X] (x y : X) :
    (x ⊥₁ y) ↔ ∀ k : ℝ, ‖x + k • y‖ = ‖x‖ + ‖k • y‖ := Iff.rfl

/-- Norm-product characterization of `IsOneOrthogonal`. -/
theorem isOneOrthogonal_iff {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] (x y : X) :
    (x ⊥₁ y) ↔ ∀ k : ℝ, ‖x + k • y‖ = ‖x‖ + |k| * ‖y‖ := by
  simp only [isOneOrthogonal_def, norm_smul, Real.norm_eq_abs]

/-- Zero is $1$-orthogonal on the left to any vector. -/
@[simp] theorem isOneOrthogonal_zero_left {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X]
    (y : X) : (0 : X) ⊥₁ y := fun _ ↦ by simp

/-- Any vector is $1$-orthogonal on the right to zero. -/
@[simp] theorem isOneOrthogonal_zero_right {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X]
    (x : X) : x ⊥₁ (0 : X) := fun _ ↦ by simp

/-- Negating the left argument preserves $1$-orthogonality. -/
@[simp] theorem isOneOrthogonal_neg_left {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X]
    (x y : X) : (-x ⊥₁ y) ↔ (x ⊥₁ y) :=
  ⟨fun h k ↦ by
    have hk := h (-k)
    rw [← norm_neg (-x + (-k) • y), neg_add, neg_neg, ← neg_smul, neg_neg, norm_neg] at hk
    simpa [neg_smul] using hk,
   fun h k ↦ by
    rw [← norm_neg (-x + k • y), neg_add_rev, neg_neg, ← neg_smul, add_comm]
    simpa [neg_smul] using h (-k)⟩

/-- Negating the left argument preserves `IsOneOrthogonal`. -/
theorem IsOneOrthogonal.neg_left {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X] {x y : X}
    (h : x ⊥₁ y) : (-x) ⊥₁ y := (isOneOrthogonal_neg_left x y).mpr h

/-- Negating the right argument preserves $1$-orthogonality. -/
@[simp] theorem isOneOrthogonal_neg_right {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X]
    (x y : X) : (x ⊥₁ -y) ↔ (x ⊥₁ y) := ⟨fun h k ↦ by simpa [smul_neg, neg_smul] using h (-k),
  fun h k ↦ by simpa [smul_neg, neg_smul] using h (-k)⟩

/-- Negating the right argument preserves `IsOneOrthogonal`. -/
theorem IsOneOrthogonal.neg_right {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X] {x y : X}
    (h : x ⊥₁ y) : x ⊥₁ (-y) := (isOneOrthogonal_neg_right x y).mpr h

private theorem isOneOrthogonal_of_norm_eq_zero_left {X : Type*} [SeminormedAddCommGroup X]
    [Module ℝ X] {x : X} (hx : ‖x‖ = 0) (y : X) : x ⊥₁ y := fun k ↦ by
  rw [hx, zero_add]
  exact le_antisymm ((norm_add_le x (k • y)).trans_eq (by rw [hx, zero_add]))
    (by simpa [hx] using norm_sub_le (x + k • y) x)

/-- Symmetry of normed $1$-orthogonality. -/
@[symm] theorem IsOneOrthogonal.symm {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {x y : X} (h : x ⊥₁ y) : y ⊥₁ x := fun m ↦ by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [show y + m • x = m • (x + m⁻¹ • y) from by
        rw [smul_add, smul_smul, mul_inv_cancel₀ hm, one_smul, add_comm],
      norm_smul, h m⁻¹, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv,
      mul_add, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hm), one_mul, add_comm]

/-- Commutativity equivalence for normed $1$-orthogonality. -/
theorem isOneOrthogonal_comm {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] (x y : X) :
    (x ⊥₁ y) ↔ (y ⊥₁ x) := ⟨IsOneOrthogonal.symm, IsOneOrthogonal.symm⟩

/-- Scaling the left argument preserves `IsOneOrthogonal`. -/
theorem IsOneOrthogonal.smul_left {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {x y : X} (h : x ⊥₁ y) (c : ℝ) : (c • x) ⊥₁ y := fun k ↦ by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [show c • x + k • y = c • (x + (c⁻¹ * k) • y) from by
        rw [smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul],
      norm_smul, h (c⁻¹ * k), mul_add, ← norm_smul, ← norm_smul, smul_smul c (c⁻¹ * k) y,
      ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

/-- Scaling the right argument preserves `IsOneOrthogonal`. -/
theorem IsOneOrthogonal.smul_right {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X] {x y : X}
    (h : x ⊥₁ y) (c : ℝ) : x ⊥₁ (c • y) := fun k ↦ by simpa [smul_smul] using h (k * c)

/-- Nonzero left scalar multiplication equivalence for `IsOneOrthogonal`. -/
theorem isOneOrthogonal_smul_left_iff {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {c : ℝ} (hc : c ≠ 0) (x y : X) : ((c • x) ⊥₁ y) ↔ (x ⊥₁ y) :=
  ⟨fun h ↦ by simpa [smul_smul, inv_mul_cancel₀ hc] using h.smul_left c⁻¹, fun h ↦ h.smul_left c⟩

/-- Nonzero right scalar multiplication equivalence for `IsOneOrthogonal`. -/
theorem isOneOrthogonal_smul_right_iff {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X]
    {c : ℝ} (hc : c ≠ 0) (x y : X) : (x ⊥₁ (c • y)) ↔ (x ⊥₁ y) :=
  ⟨fun h ↦ by simpa [smul_smul, inv_mul_cancel₀ hc] using h.smul_right c⁻¹,
    fun h ↦ h.smul_right c⟩

/-- Normalization invariance of `IsOneOrthogonal`. -/
theorem isOneOrthogonal_inv_norm_smul_iff {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] (x y : X) : ((‖x‖⁻¹ • x) ⊥₁ (‖y‖⁻¹ • y)) ↔ (x ⊥₁ y) := by
  by_cases hx : ‖x‖ = 0
  · exact ⟨fun _ ↦ isOneOrthogonal_of_norm_eq_zero_left hx y,
      fun _ ↦ isOneOrthogonal_of_norm_eq_zero_left (by rw [norm_smul, hx, mul_zero]) _⟩
  · by_cases hy : ‖y‖ = 0
    · exact ⟨fun _ ↦ (isOneOrthogonal_of_norm_eq_zero_left hy x).symm,
        fun _ ↦ (isOneOrthogonal_of_norm_eq_zero_left (by rw [norm_smul, hy, mul_zero]) _).symm⟩
    · rw [isOneOrthogonal_smul_left_iff (inv_ne_zero hx),
        isOneOrthogonal_smul_right_iff (inv_ne_zero hy)]

/-- Self-$1$-orthogonality holds if and only if the vector is zero. -/
@[simp] theorem isOneOrthogonal_self_iff {X : Type*} [NormedAddCommGroup X] [Module ℝ X] {x : X} :
    (x ⊥₁ x) ↔ x = 0 := ⟨fun h ↦ norm_eq_zero.mp (by linarith [norm_nonneg x,
    (by simpa [neg_one_smul] using h (-1) : 0 = ‖x‖ + ‖x‖)]),
  fun h ↦ h ▸ isOneOrthogonal_zero_left 0⟩

/-- Additive norm equality from $1$-orthogonality. -/
theorem IsOneOrthogonal.norm_add_eq {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X] {x y : X}
    (h : x ⊥₁ y) : ‖x + y‖ = ‖x‖ + ‖y‖ := by simpa only [one_smul] using h 1

/-- Subtractive norm equality from $1$-orthogonality. -/
theorem IsOneOrthogonal.norm_sub_eq {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X] {x y : X}
    (h : x ⊥₁ y) : ‖x - y‖ = ‖x‖ + ‖y‖ := by simpa [sub_eq_add_neg, norm_neg] using h (-1)

/-- Normed $\infty$-orthogonality: `x ⊥∞ y` when `‖x + k • y‖ = max ‖x‖ ‖k • y‖` for all `k : ℝ`. -/
@[expose] def IsInftyOrthogonal {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X]
    (x y : X) : Prop :=
  ∀ k : ℝ, ‖x + k • y‖ = max ‖x‖ ‖k • y‖

@[inherit_doc] scoped infix:50 " ⊥∞ " => IsInftyOrthogonal

/-- Equational unfolding of `IsInftyOrthogonal`. -/
theorem isInftyOrthogonal_def {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X] (x y : X) :
    (x ⊥∞ y) ↔ ∀ k : ℝ, ‖x + k • y‖ = max ‖x‖ ‖k • y‖ := Iff.rfl

/-- Norm-product characterization of `IsInftyOrthogonal`. -/
theorem isInftyOrthogonal_iff {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] (x y : X) :
    (x ⊥∞ y) ↔ ∀ k : ℝ, ‖x + k • y‖ = max ‖x‖ (|k| * ‖y‖) := by
  simp only [isInftyOrthogonal_def, norm_smul, Real.norm_eq_abs]

/-- Zero is $\infty$-orthogonal on the left to any vector. -/
@[simp] theorem isInftyOrthogonal_zero_left {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X]
    (y : X) : (0 : X) ⊥∞ y := fun _ ↦ by simp

/-- Any vector is $\infty$-orthogonal on the right to zero. -/
@[simp] theorem isInftyOrthogonal_zero_right {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X]
    (x : X) : x ⊥∞ (0 : X) := fun _ ↦ by simp

/-- Negating the left argument preserves $\infty$-orthogonality. -/
@[simp] theorem isInftyOrthogonal_neg_left {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X]
    (x y : X) : (-x ⊥∞ y) ↔ (x ⊥∞ y) :=
  ⟨fun h k ↦ by
    have hk := h (-k)
    rw [← norm_neg (-x + (-k) • y), neg_add, neg_neg, ← neg_smul, neg_neg, norm_neg] at hk
    simpa [neg_smul] using hk,
   fun h k ↦ by
    rw [← norm_neg (-x + k • y), neg_add_rev, neg_neg, ← neg_smul, add_comm]
    simpa [neg_smul] using h (-k)⟩

/-- Negating the left argument preserves `IsInftyOrthogonal`. -/
theorem IsInftyOrthogonal.neg_left {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X] {x y : X}
    (h : x ⊥∞ y) : (-x) ⊥∞ y := (isInftyOrthogonal_neg_left x y).mpr h

/-- Negating the right argument preserves $\infty$-orthogonality. -/
@[simp] theorem isInftyOrthogonal_neg_right {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X]
    (x y : X) : (x ⊥∞ -y) ↔ (x ⊥∞ y) := ⟨fun h k ↦ by simpa [smul_neg, neg_smul] using h (-k),
  fun h k ↦ by simpa [smul_neg, neg_smul] using h (-k)⟩

/-- Negating the right argument preserves `IsInftyOrthogonal`. -/
theorem IsInftyOrthogonal.neg_right {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X] {x y : X}
    (h : x ⊥∞ y) : x ⊥∞ (-y) := (isInftyOrthogonal_neg_right x y).mpr h

private theorem isInftyOrthogonal_of_norm_eq_zero_left {X : Type*} [SeminormedAddCommGroup X]
    [Module ℝ X] {x : X} (hx : ‖x‖ = 0) (y : X) : x ⊥∞ y := fun k ↦ by
  rw [hx, max_eq_right (norm_nonneg _)]
  exact le_antisymm ((norm_add_le x (k • y)).trans_eq (by rw [hx, zero_add]))
    (by simpa [hx] using norm_sub_le (x + k • y) x)

/-- Symmetry of normed $\infty$-orthogonality. -/
@[symm] theorem IsInftyOrthogonal.symm {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {x y : X} (h : x ⊥∞ y) : y ⊥∞ x := fun m ↦ by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [show y + m • x = m • (x + m⁻¹ • y) from by
        rw [smul_add, smul_smul, mul_inv_cancel₀ hm, one_smul, add_comm],
      norm_smul, h m⁻¹, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv,
      mul_max_of_nonneg _ _ (abs_nonneg m), ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hm),
      one_mul, max_comm]

/-- Commutativity equivalence for normed $\infty$-orthogonality. -/
theorem isInftyOrthogonal_comm {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] (x y : X) :
    (x ⊥∞ y) ↔ (y ⊥∞ x) := ⟨IsInftyOrthogonal.symm, IsInftyOrthogonal.symm⟩

/-- Scaling the left argument preserves `IsInftyOrthogonal`. -/
theorem IsInftyOrthogonal.smul_left {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {x y : X} (h : x ⊥∞ y) (c : ℝ) : (c • x) ⊥∞ y := fun k ↦ by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [show c • x + k • y = c • (x + (c⁻¹ * k) • y) from by
        rw [smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul],
      norm_smul, h (c⁻¹ * k), Real.norm_eq_abs, mul_max_of_nonneg _ _ (abs_nonneg c),
      ← Real.norm_eq_abs, ← norm_smul, ← norm_smul, smul_smul c (c⁻¹ * k) y,
      ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

/-- Scaling the right argument preserves `IsInftyOrthogonal`. -/
theorem IsInftyOrthogonal.smul_right {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X]
    {x y : X} (h : x ⊥∞ y) (c : ℝ) : x ⊥∞ (c • y) := fun k ↦ by simpa [smul_smul] using h (k * c)

/-- Nonzero left scalar multiplication equivalence for `IsInftyOrthogonal`. -/
theorem isInftyOrthogonal_smul_left_iff {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {c : ℝ} (hc : c ≠ 0) (x y : X) : ((c • x) ⊥∞ y) ↔ (x ⊥∞ y) :=
  ⟨fun h ↦ by simpa [smul_smul, inv_mul_cancel₀ hc] using h.smul_left c⁻¹, fun h ↦ h.smul_left c⟩

/-- Nonzero right scalar multiplication equivalence for `IsInftyOrthogonal`. -/
theorem isInftyOrthogonal_smul_right_iff {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X]
    {c : ℝ} (hc : c ≠ 0) (x y : X) : (x ⊥∞ (c • y)) ↔ (x ⊥∞ y) :=
  ⟨fun h ↦ by simpa [smul_smul, inv_mul_cancel₀ hc] using h.smul_right c⁻¹,
    fun h ↦ h.smul_right c⟩

/-- Norm of sum equality `‖x + y‖ = max ‖x‖ ‖y‖` from `IsInftyOrthogonal`. -/
theorem IsInftyOrthogonal.norm_add_eq_max {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X]
    {x y : X} (h : x ⊥∞ y) : ‖x + y‖ = max ‖x‖ ‖y‖ := by simpa only [one_smul] using h 1

/-- Norm of difference equality `‖x - y‖ = max ‖x‖ ‖y‖` from `IsInftyOrthogonal`. -/
theorem IsInftyOrthogonal.norm_sub_eq_max {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X]
    {x y : X} (h : x ⊥∞ y) : ‖x - y‖ = max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg, norm_neg] using h (-1)

/-- Normalization invariance of `IsInftyOrthogonal`. -/
theorem isInftyOrthogonal_inv_norm_smul_iff {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] (x y : X) : ((‖x‖⁻¹ • x) ⊥∞ (‖y‖⁻¹ • y)) ↔ (x ⊥∞ y) := by
  by_cases hx : ‖x‖ = 0
  · exact ⟨fun _ ↦ isInftyOrthogonal_of_norm_eq_zero_left hx y,
      fun _ ↦ isInftyOrthogonal_of_norm_eq_zero_left (by rw [norm_smul, hx, mul_zero]) _⟩
  · by_cases hy : ‖y‖ = 0
    · exact ⟨fun _ ↦ (isInftyOrthogonal_of_norm_eq_zero_left hy x).symm,
        fun _ ↦ (isInftyOrthogonal_of_norm_eq_zero_left (by rw [norm_smul, hy, mul_zero]) _).symm⟩
    · rw [isInftyOrthogonal_smul_left_iff (inv_ne_zero hx),
        isInftyOrthogonal_smul_right_iff (inv_ne_zero hy)]

/-- Self-$\infty$-orthogonality holds if and only if the vector is zero. -/
@[simp] theorem isInftyOrthogonal_self_iff {X : Type*} [NormedAddCommGroup X] [Module ℝ X] {x : X} :
    (x ⊥∞ x) ↔ x = 0 :=
  ⟨fun h ↦ norm_eq_zero.mp (by simpa [neg_one_smul] using (h (-1)).symm),
   fun h ↦ h ▸ isInftyOrthogonal_zero_left 0⟩

/-! ### Absolute $\infty$-Orthogonality, Absolute Order-Unit Spaces, and $\mathrm{C}^*$-Algebras -/

/-- Absolute $\infty$-orthogonality: `u ⊥∞ᵃ v` when `x ⊥∞ y` for all `x ∈ [0, u], y ∈ [0, v]`. -/
@[expose] def AbsInftyOrthogonal {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] (u v : V) : Prop :=
  ∀ x ∈ Set.Icc 0 u, ∀ y ∈ Set.Icc 0 v, x ⊥∞ y

@[inherit_doc] scoped infix:50 " ⊥∞ᵃ " => AbsInftyOrthogonal

/-- Equational unfolding of `AbsInftyOrthogonal`. -/
theorem absInftyOrthogonal_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PartialOrder V]
    (u v : V) : (u ⊥∞ᵃ v) ↔ ∀ x ∈ Set.Icc 0 u, ∀ y ∈ Set.Icc 0 v, x ⊥∞ y := Iff.rfl

/-- Logical equivalence unfolding `AbsInftyOrthogonal`. -/
theorem absInftyOrthogonal_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PartialOrder V]
    (u v : V) : (u ⊥∞ᵃ v) ↔ ∀ ⦃x y : V⦄, 0 ≤ x → x ≤ u → 0 ≤ y → y ≤ v → x ⊥∞ y :=
  ⟨fun h x y h1 h2 h3 h4 ↦ h x ⟨h1, h2⟩ y ⟨h3, h4⟩, fun h _ hx _ hy ↦ h hx.1 hx.2 hy.1 hy.2⟩

/-- Symmetry of absolute $\infty$-orthogonality. -/
@[symm] theorem AbsInftyOrthogonal.symm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] {u v : V} (h : u ⊥∞ᵃ v) : v ⊥∞ᵃ u := fun y hy x hx ↦ (h x hx y hy).symm

/-- Commutativity equivalence for absolute $\infty$-orthogonality. -/
theorem absInftyOrthogonal_comm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] (u v : V) :
    (u ⊥∞ᵃ v) ↔ (v ⊥∞ᵃ u) := ⟨AbsInftyOrthogonal.symm, AbsInftyOrthogonal.symm⟩

/-- Zero is absolutely $\infty$-orthogonal on the left to any element. -/
@[simp] theorem absInftyOrthogonal_zero_left {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] (v : V) : (0 : V) ⊥∞ᵃ v := fun x hx y _ ↦ by
  rw [Set.Icc_self, Set.mem_singleton_iff] at hx; rw [hx]; exact isInftyOrthogonal_zero_left y

/-- Any element is absolutely $\infty$-orthogonal on the right to zero. -/
@[simp] theorem absInftyOrthogonal_zero_right {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] (u : V) : u ⊥∞ᵃ (0 : V) := (absInftyOrthogonal_zero_left u).symm

/-- Nonnegative left scalar multiplication preserves `AbsInftyOrthogonal`. -/
theorem AbsInftyOrthogonal.smul_left {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] [PosSMulMono ℝ V] {u v : V} (h : u ⊥∞ᵃ v) {c : ℝ} (hc : 0 ≤ c) :
    (c • u) ⊥∞ᵃ v := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simpa only [zero_smul] using absInftyOrthogonal_zero_left v
  · exact fun x hx y hy ↦ by
      have hx' : c⁻¹ • x ∈ Set.Icc 0 u := ⟨smul_nonneg (inv_pos.mpr hcpos).le hx.1,
        (smul_le_smul_of_nonneg_left hx.2 (inv_pos.mpr hcpos).le).trans_eq
          (by rw [smul_smul, inv_mul_cancel₀ hcpos.ne', one_smul])⟩
      simpa only [smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul] using
        (h (c⁻¹ • x) hx' y hy).smul_left c

/-- Nonnegative right scalar multiplication preserves `AbsInftyOrthogonal`. -/
theorem AbsInftyOrthogonal.smul_right {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] [PosSMulMono ℝ V] {u v : V} (h : u ⊥∞ᵃ v) {c : ℝ} (hc : 0 ≤ c) :
    u ⊥∞ᵃ (c • v) := (h.symm.smul_left hc).symm

/-- Downward order monotonicity of `AbsInftyOrthogonal` on the positive cone. -/
theorem AbsInftyOrthogonal.mono {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] {u₁ u₂ v₁ v₂ : V} (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) (h : u₂ ⊥∞ᵃ v₂) :
    u₁ ⊥∞ᵃ v₁ :=
  fun _ hx _ hy ↦ h _ (Set.Icc_subset_Icc_right hu hx) _ (Set.Icc_subset_Icc_right hv hy)

/-- `AbsInftyOrthogonal` implies `IsInftyOrthogonal` for nonnegative elements. -/
theorem AbsInftyOrthogonal.isInftyOrthogonal {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] {u v : V} (h : u ⊥∞ᵃ v) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u ⊥∞ v := h u ⟨hu, le_rfl⟩ v ⟨hv, le_rfl⟩

/-- An *absolute order-unit space* (Karn–Kumar) is an order-unit space `(V, e)` equipped with an
absolute value operation `abs : V → V` fixing `V⁺`, satisfying `-abs v ≤ v ≤ abs v`,
`abs (c • v) = |c| • abs v`, `(abs v + v) ⊥∞ᵃ (abs v - v)`, and preserving absolute
$\infty$-orthogonality under both `u₁ + u₂` and `abs (u₁ - u₂)` for nonnegative elements. -/
class IsAbsoluteOrderUnitSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] (e : V)
    extends IsOrderUnitSpace V e where
  /-- The absolute value map on `V`. -/
  abs : V → V
  /-- Nonnegative elements are fixed by `abs`. -/
  abs_of_nonneg : ∀ {v : V}, 0 ≤ v → abs v = v
  /-- Lower bound `-(abs v) ≤ v`. -/
  neg_abs_le : ∀ v : V, -(abs v) ≤ v
  /-- Upper bound `v ≤ abs v`. -/
  le_abs : ∀ v : V, v ≤ abs v
  /-- Absolute homogeneity of `abs`: `abs (c • v) = |c| • abs v`. -/
  abs_smul : ∀ (c : ℝ) (v : V), abs (c • v) = |c| • abs v
  /-- Absolute $\infty$-orthogonality of the positive and negative parts:
  `(abs v + v) ⊥∞ᵃ (abs v - v)`. -/
  absInftyOrthogonal_add_sub : ∀ v : V, AbsInftyOrthogonal (abs v + v) (abs v - v)
  /-- Stability of `AbsInftyOrthogonal` under addition `u₁ + u₂` in `V⁺`. -/
  absInftyOrthogonal_add : ∀ {u₁ u₂ w : V}, 0 ≤ u₁ → 0 ≤ u₂ → 0 ≤ w →
    AbsInftyOrthogonal u₁ w → AbsInftyOrthogonal u₂ w → AbsInftyOrthogonal (u₁ + u₂) w
  /-- Stability of `AbsInftyOrthogonal` under `abs (u₁ - u₂)` in `V⁺`. -/
  absInftyOrthogonal_abs_sub : ∀ {u₁ u₂ w : V}, 0 ≤ u₁ → 0 ≤ u₂ → 0 ≤ w →
    AbsInftyOrthogonal u₁ w → AbsInftyOrthogonal u₂ w → AbsInftyOrthogonal (abs (u₁ - u₂)) w

/-- Nonnegativity of `IsAbsoluteOrderUnitSpace.abs e v` for every `v : V`. -/
theorem abs_nonneg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PartialOrder V]
    [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] {e : V} [IsAbsoluteOrderUnitSpace V e]
    (v : V) : 0 ≤ IsAbsoluteOrderUnitSpace.abs e v := by
  have hle := (IsAbsoluteOrderUnitSpace.neg_abs_le (e := e) v).trans
    (IsAbsoluteOrderUnitSpace.le_abs (e := e) v)
  rw [← sub_nonneg, sub_neg_eq_add, ← two_smul ℝ] at hle
  calc (0 : V) = (2 : ℝ)⁻¹ • (0 : V) := (smul_zero _).symm
    _ ≤ (2 : ℝ)⁻¹ • ((2 : ℝ) • IsAbsoluteOrderUnitSpace.abs e v) :=
      smul_le_smul_of_nonneg_left hle (by positivity)
    _ = IsAbsoluteOrderUnitSpace.abs e v := by
      rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- `IsAbsoluteOrderUnitSpace.abs e 0 = 0`. -/
@[simp] theorem abs_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PartialOrder V]
    [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] (e : V) [IsAbsoluteOrderUnitSpace V e] :
    IsAbsoluteOrderUnitSpace.abs e (0 : V) = 0 := IsAbsoluteOrderUnitSpace.abs_of_nonneg le_rfl

/-- `IsAbsoluteOrderUnitSpace.abs e e = e`. -/
@[simp] theorem abs_unit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PartialOrder V]
    [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] (e : V) [IsAbsoluteOrderUnitSpace V e] :
    IsAbsoluteOrderUnitSpace.abs e e = e :=
  IsAbsoluteOrderUnitSpace.abs_of_nonneg (IsOrderUnitSpace.unit_nonneg (e := e))

/-- `IsAbsoluteOrderUnitSpace.abs e (-v) = IsAbsoluteOrderUnitSpace.abs e v`. -/
@[simp] theorem IsAbsoluteOrderUnitSpace.abs_neg {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] {e : V}
    [IsAbsoluteOrderUnitSpace V e] (v : V) :
    IsAbsoluteOrderUnitSpace.abs e (-v) = IsAbsoluteOrderUnitSpace.abs e v := by
  simpa [neg_one_smul] using IsAbsoluteOrderUnitSpace.abs_smul (e := e) (-1 : ℝ) v

/-- Idempotence of `abs`: `abs (abs v) = abs v`. -/
@[simp] theorem IsAbsoluteOrderUnitSpace.abs_abs {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] {e : V}
    [IsAbsoluteOrderUnitSpace V e] (v : V) :
    IsAbsoluteOrderUnitSpace.abs e (IsAbsoluteOrderUnitSpace.abs e v) =
      IsAbsoluteOrderUnitSpace.abs e v :=
  IsAbsoluteOrderUnitSpace.abs_of_nonneg (abs_nonneg (e := e) v)

/-- Isometry of `abs`: `‖IsAbsoluteOrderUnitSpace.abs e v‖ = ‖v‖`, deduced from
`(abs v + v) ⊥∞ᵃ (abs v - v)`. -/
theorem IsAbsoluteOrderUnitSpace.norm_abs {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] {e : V}
    [IsAbsoluteOrderUnitSpace V e] (v : V) :
    ‖IsAbsoluteOrderUnitSpace.abs e v‖ = ‖v‖ := by
  set a : V := IsAbsoluteOrderUnitSpace.abs e v
  have hp : 0 ≤ a + v := by
    have h := IsAbsoluteOrderUnitSpace.neg_abs_le (e := e) v
    rwa [← sub_nonneg, sub_neg_eq_add, add_comm] at h
  have hq : 0 ≤ a - v := sub_nonneg.mpr (IsAbsoluteOrderUnitSpace.le_abs (e := e) v)
  have horth : (a + v) ⊥∞ (a - v) :=
    (IsAbsoluteOrderUnitSpace.absInftyOrthogonal_add_sub (e := e) v).isInftyOrthogonal hp hq
  have h2 : ‖(2 : ℝ) • a‖ = ‖(2 : ℝ) • v‖ := by
    calc ‖(2 : ℝ) • a‖ = ‖(a + v) + (a - v)‖ := by rw [two_smul]; congr 1; abel
      _ = max ‖a + v‖ ‖a - v‖ := horth.norm_add_eq_max
      _ = ‖(a + v) - (a - v)‖ := horth.norm_sub_eq_max.symm
      _ = ‖(2 : ℝ) • v‖ := by rw [two_smul]; congr 1; abel
  rw [norm_smul, norm_smul, Real.norm_of_nonneg zero_le_two] at h2
  exact mul_left_cancel₀ two_ne_zero h2

/-- `‖IsAbsoluteOrderUnitSpace.abs e v‖ = ‖v‖`. -/
@[simp] theorem norm_abs_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PartialOrder V]
    [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] (e : V) [IsAbsoluteOrderUnitSpace V e] (v : V) :
    ‖IsAbsoluteOrderUnitSpace.abs e v‖ = ‖v‖ := IsAbsoluteOrderUnitSpace.norm_abs v

private lemma real_mul_eq_zero_of_absInftyOrthogonal {u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w)
    (h : u ⊥∞ᵃ w) : u * w = 0 := by
  have h0 := (h.isInftyOrthogonal hu hw) 1
  rw [one_smul, Real.norm_of_nonneg (add_nonneg hu hw), Real.norm_of_nonneg hu,
    Real.norm_of_nonneg hw] at h0
  rcases le_total u w with hle | hle
  · rw [max_eq_right hle] at h0; exact mul_eq_zero_of_left (by linarith) w
  · rw [max_eq_left hle] at h0; exact mul_eq_zero_of_right u (by linarith)

/-- Absolute order-unit space structure on `ℝ` with order unit `1` and standard `abs`. -/
instance instIsAbsoluteOrderUnitSpaceReal : IsAbsoluteOrderUnitSpace ℝ (1 : ℝ) where
  toIsOrderUnitSpace := instIsOrderUnitSpaceReal
  abs := _root_.abs
  abs_of_nonneg hv := abs_of_nonneg hv
  neg_abs_le v := neg_abs_le v
  le_abs v := le_abs_self v
  abs_smul c v := abs_mul c v
  absInftyOrthogonal_add_sub v := by
    rcases le_total 0 v with hv | hv
    · rw [abs_of_nonneg hv, sub_self]; exact absInftyOrthogonal_zero_right _
    · rw [abs_of_nonpos hv, neg_add_cancel]; exact absInftyOrthogonal_zero_left _
  absInftyOrthogonal_add {u₁ u₂ w} hu₁ _ hw h1 h2 := fun x hx y hy ↦ by
    rcases mul_eq_zero.mp (real_mul_eq_zero_of_absInftyOrthogonal hu₁ hw h1) with rfl | rfl
    · rw [zero_add] at hx; exact h2 x hx y hy
    · rw [Set.Icc_self, Set.mem_singleton_iff] at hy; rw [hy]
      exact isInftyOrthogonal_zero_right x
  absInftyOrthogonal_abs_sub {u₁ u₂ w} hu₁ hu₂ hw h1 h2 := fun x hx y hy ↦ by
    rcases mul_eq_zero.mp (real_mul_eq_zero_of_absInftyOrthogonal hu₁ hw h1) with rfl | rfl
    · rw [zero_sub, _root_.abs_neg, _root_.abs_of_nonneg hu₂] at hx; exact h2 x hx y hy
    · rw [Set.Icc_self, Set.mem_singleton_iff] at hy; rw [hy]
      exact isInftyOrthogonal_zero_right x

private lemma cstar_mul_eq_zero_of_le_left {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {a b u : A} (hu : 0 ≤ u) (hua : u ≤ a)
    (hb : 0 ≤ b) (hab : a * b = 0) : u * b = 0 := by
  have hba : b * a = 0 := by
    simpa [star_mul, (hua.trans' hu).star_eq, hb.star_eq] using congrArg star hab
  obtain ⟨s, hs_def⟩ : ∃ s : A, s = CFC.sqrt u := ⟨_, rfl⟩
  have hs_star : star s = s := hs_def ▸ (CFC.sqrt_nonneg u).isSelfAdjoint.star_eq
  have hss : s * s = u := hs_def ▸ CFC.sqrt_mul_sqrt_self u hu
  have hu_sq : u * u ≤ ‖u‖ • a :=
    (by rw [hs_star, ← hss]; simp only [mul_assoc] : u * u = star s * u * s).trans_le
      ((CStarAlgebra.star_left_conjugate_le_norm_smul s u hu.isSelfAdjoint).trans_eq
        (by rw [hs_star, hss]) |>.trans (smul_le_smul_of_nonneg_left hua (norm_nonneg u)))
  have hconj : star (u * b) * (u * b) ≤ ‖u‖ • (b * a * b) :=
    (by simp only [star_mul, hu.star_eq, hb.star_eq, mul_assoc] :
        star (u * b) * (u * b) = b * (u * u) * b).trans_le
      ((hb.isSelfAdjoint.conjugate_le_conjugate hu_sq).trans_eq
        (by rw [mul_smul_comm, smul_mul_assoc]))
  rw [hba, zero_mul, smul_zero] at hconj
  exact norm_eq_zero.mp (mul_self_eq_zero.mp (by
    rw [← CStarRing.norm_star_mul_self, le_antisymm hconj (star_mul_self_nonneg _), norm_zero]))

private lemma cstar_mul_eq_zero_of_le_of_le {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {a b u v : A} (hu : 0 ≤ u) (hua : u ≤ a)
    (hv : 0 ≤ v) (hvb : v ≤ b) (hab : a * b = 0) : u * v = 0 := by
  have hub : u * b = 0 := cstar_mul_eq_zero_of_le_left hu hua (hvb.trans' hv) hab
  simpa [star_mul, hu.star_eq, hv.star_eq] using congrArg star (cstar_mul_eq_zero_of_le_left
    hv hvb hu (by simpa [star_mul, hu.star_eq, (hvb.trans' hv).star_eq] using congrArg star hub))

private lemma cstar_norm_add_eq_max_of_mul_eq_zero {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {p q : A} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p * q = 0) : ‖p + q‖ = max ‖p‖ ‖q‖ := by
  have hqp : q * p = 0 := by simpa [star_mul, hp.star_eq, hq.star_eq] using congrArg star hpq
  have hlow : max ‖p‖ ‖q‖ ≤ ‖p + q‖ :=
    max_le (CStarAlgebra.norm_le_norm_of_le_of_nonneg (le_add_of_nonneg_right hq) hp)
      (CStarAlgebra.norm_le_norm_of_le_of_nonneg (le_add_of_nonneg_left hp) hq)
  set m : ℝ := max ‖p‖ ‖q‖
  rcases (le_max_iff.mpr (Or.inl (norm_nonneg p)) : 0 ≤ m).eq_or_lt with hm0 | hmpos
  · have hp0 : p = 0 := norm_eq_zero.mp (le_antisymm (hm0 ▸ le_max_left _ _) (norm_nonneg p))
    have hq0 : q = 0 := norm_eq_zero.mp (le_antisymm (hm0 ▸ le_max_right _ _) (norm_nonneg q))
    dsimp only [m]; rw [hp0, hq0, add_zero, norm_zero, max_self]
  · have h_inr : ‖((p + q : A) : A⁺¹)‖ ≤ m := by
      let c : A⁺¹ := algebraMap ℝ A⁺¹ m - (p : A⁺¹)
      let d : A⁺¹ := algebraMap ℝ A⁺¹ m - (q : A⁺¹)
      have hc0 : 0 ≤ c := sub_nonneg.mpr ((IsSelfAdjoint.le_algebraMap_norm_self (p : A⁺¹)).trans
        (by rw [Unitization.norm_inr, Algebra.algebraMap_eq_smul_one,
              Algebra.algebraMap_eq_smul_one]
            exact smul_le_smul_of_nonneg_right (le_max_left _ _) zero_le_one))
      have hd0 : 0 ≤ d := sub_nonneg.mpr ((IsSelfAdjoint.le_algebraMap_norm_self (q : A⁺¹)).trans
        (by rw [Unitization.norm_inr, Algebra.algebraMap_eq_smul_one,
              Algebra.algebraMap_eq_smul_one]
            exact smul_le_smul_of_nonneg_right (le_max_right _ _) zero_le_one))
      have hcomm : Commute c d := by
        dsimp only [c, d]
        exact ((Commute.refl _).sub_left (Algebra.commute_algebraMap_right m (p : A⁺¹))).sub_right
          ((Algebra.commute_algebraMap_left m (q : A⁺¹)).sub_left (by
            rw [Commute, SemiconjBy, ← Unitization.inr_mul, ← Unitization.inr_mul, hpq, hqp]))
      obtain ⟨s, hs_def⟩ : ∃ s : A⁺¹, s = CFC.sqrt d := ⟨_, rfl⟩
      have hcs : Commute c s := hs_def ▸ (hcomm.symm.cfcₙ_nnreal NNReal.sqrt).symm
      have hcd0 : 0 ≤ c * d := by
        calc (0 : A⁺¹) ≤ star s * c * s := star_left_conjugate_nonneg hc0 s
          _ = s * c * s := by rw [hs_def, (CFC.sqrt_nonneg d).isSelfAdjoint.star_eq]
          _ = c * (s * s) := by rw [← hcs.eq, mul_assoc]
          _ = c * d := by rw [hs_def, CFC.sqrt_mul_sqrt_self d hd0]
      have hcd_eq : c * d = algebraMap ℝ A⁺¹ (m * m) - m • ((p : A⁺¹) + (q : A⁺¹)) := by
        dsimp only [c, d]
        rw [sub_mul, mul_sub, mul_sub, ← map_mul,
          show (p : A⁺¹) * algebraMap ℝ A⁺¹ m = m • (p : A⁺¹) from by
            rw [(Algebra.commute_algebraMap_right m (p : A⁺¹)).eq, ← Algebra.smul_def],
          (Algebra.smul_def m (q : A⁺¹)).symm,
          show (p : A⁺¹) * (q : A⁺¹) = 0 from by
            rw [← Unitization.inr_mul, hpq, Unitization.inr_zero],
          sub_zero, smul_add]; abel
      rw [hcd_eq, sub_nonneg] at hcd0
      have hle_alg : ((p + q : A) : A⁺¹) ≤ algebraMap ℝ A⁺¹ m := by
        rw [Unitization.inr_add]
        exact (smul_le_smul_of_nonneg_left hcd0 (inv_nonneg.mpr hmpos.le)).trans_eq'
          (by rw [smul_smul, inv_mul_cancel₀ hmpos.ne', one_smul]) |>.trans_eq
          (by rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul,
            ← mul_assoc, inv_mul_cancel₀ hmpos.ne', one_mul])
      exact (CStarAlgebra.norm_le_iff_le_algebraMap _ hmpos.le
        (Unitization.inr_nonneg_iff.mpr (add_nonneg hp hq))).mpr hle_alg
    rw [Unitization.norm_inr] at h_inr; exact le_antisymm h_inr hlow

/-- In any non-unital or unital C⋆-algebra, `a * b = 0` implies `a ⊥∞ᵃ b`. -/
theorem cstar_absInftyOrthogonal_of_mul_eq_zero {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {a b : A} (hab : a * b = 0) : a ⊥∞ᵃ b := by
  intro x hx y hy
  have hxy : x * y = 0 := cstar_mul_eq_zero_of_le_of_le hx.1 hx.2 hy.1 hy.2 hab
  have hx_sa : IsSelfAdjoint x := hx.1.isSelfAdjoint
  have hy_sa : IsSelfAdjoint y := hy.1.isSelfAdjoint
  have hyx : y * x = 0 := by simpa [star_mul, hx_sa.star_eq, hy_sa.star_eq] using congrArg star hxy
  intro k
  set v : A := k • y
  have hv_sa : IsSelfAdjoint v := IsSelfAdjoint.smul (star_trivial k) hy_sa
  have huv : x * v = 0 := by dsimp only [v]; rw [mul_smul_comm, hxy, smul_zero]
  have hvu : v * x = 0 := by dsimp only [v]; rw [smul_mul_assoc, hyx, smul_zero]
  have hpq : (x * x) * (v * v) = 0 := by
    rw [mul_assoc x x (v * v), ← mul_assoc x v v, huv, zero_mul, mul_zero]
  have hmax : ‖x * x + v * v‖ = max ‖x * x‖ ‖v * v‖ := cstar_norm_add_eq_max_of_mul_eq_zero
    (by simpa [hx_sa.star_eq] using star_mul_self_nonneg x)
    (by simpa [hv_sa.star_eq] using star_mul_self_nonneg v) hpq
  have hmax_sq : (max ‖x‖ ‖v‖) ^ 2 = max (‖x‖ ^ 2) (‖v‖ ^ 2) := by
    rcases le_total ‖x‖ ‖v‖ with hxv | hxv
    · rw [max_eq_right hxv, max_eq_right (by nlinarith [norm_nonneg x] : ‖x‖ ^ 2 ≤ ‖v‖ ^ 2)]
    · rw [max_eq_left hxv, max_eq_left (by nlinarith [norm_nonneg v] : ‖v‖ ^ 2 ≤ ‖x‖ ^ 2)]
  have hsq : ‖x + v‖ ^ 2 = (max ‖x‖ ‖v‖) ^ 2 := by
    calc ‖x + v‖ ^ 2 = ‖star (x + v) * (x + v)‖ := by rw [CStarRing.norm_star_mul_self, sq]
      _ = ‖x * x + v * v‖ := by
          rw [star_add, hx_sa.star_eq, hv_sa.star_eq,
            show (x + v) * (x + v) = x * x + v * v from by
              rw [add_mul, mul_add, mul_add, huv, hvu, add_zero, zero_add]]
      _ = max (‖x‖ ^ 2) (‖v‖ ^ 2) := by
          rw [hmax,
            show ‖x * x‖ = ‖x‖ ^ 2 from
              by simpa [hx_sa.star_eq, sq] using CStarRing.norm_star_mul_self (x := x),
            show ‖v * v‖ = ‖v‖ ^ 2 from
              by simpa [hv_sa.star_eq, sq] using CStarRing.norm_star_mul_self (x := v)]
      _ = (max ‖x‖ ‖v‖) ^ 2 := hmax_sq.symm
  exact (sq_eq_sq₀ (norm_nonneg _) (le_max_iff.mpr (Or.inl (norm_nonneg x)))).mp hsq

private lemma cstar_cutoff_mul_eq_zero {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b) (hb_norm : ‖b‖ = 1)
    (hab : a ⊥∞ᵃ b) {δ : ℝ} (hδ : 0 < δ) :
    cfcₙ (fun s : ℝ ↦ max 0 (min 1 ((s - δ) / δ))) a * b = 0 := by
  let g : ℝ → ℝ := fun s ↦ max 0 (min 1 (s / δ))
  let f : ℝ → ℝ := fun s ↦ max 0 (min 1 ((s - δ) / δ))
  have hg0 : g 0 = 0 := by dsimp only [g]; rw [zero_div, min_eq_right zero_le_one, max_self]
  have hf0 : f 0 = 0 := by
    dsimp only [f]
    have hneg : (0 - δ) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    rw [min_eq_right (hneg.trans zero_le_one), max_eq_left hneg]
  have hg_cont : Continuous g :=
    continuous_const.max (continuous_const.min (continuous_id.div_const δ))
  have hf_cont : Continuous f :=
    continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const δ))
  obtain ⟨p, hp_def⟩ : ∃ p : A, p = cfcₙ g a := ⟨_, rfl⟩
  obtain ⟨q, hq_def⟩ : ∃ q : A, q = cfcₙ f a := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := hp_def ▸ cfcₙ_nonneg (fun _ _ ↦ le_max_left 0 _)
  have hq0 : 0 ≤ q := hq_def ▸ cfcₙ_nonneg (fun _ _ ↦ le_max_left 0 _)
  have hp_norm : ‖p‖ ≤ 1 := hp_def ▸ norm_cfcₙ_le (fun t _ ↦ by
    rw [Real.norm_of_nonneg (le_max_left 0 _)]; exact max_le zero_le_one (min_le_left 1 _))
  have hpq : p * q = q := by
    rw [hp_def, hq_def, ← cfcₙ_mul g f a hg_cont.continuousOn hg0 hf_cont.continuousOn hf0]
    refine cfcₙ_congr (fun t _ ↦ ?_)
    dsimp only [g, f]
    rcases le_total t δ with htδ | htδ
    · have hle : (t - δ) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr htδ) hδ.le
      rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle, mul_zero]
    · rw [min_eq_left ((one_le_div hδ).mpr htδ), max_eq_right zero_le_one, one_mul]
  have hp_le_a : p ≤ δ⁻¹ • a := by
    rw [hp_def, ← cfcₙ_const_mul_id δ⁻¹ a]
    refine cfcₙ_mono (fun t ht ↦ ?_) hg_cont.continuousOn
      (continuous_const.mul continuous_id).continuousOn hg0 (by simp)
    have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg a ha t ht
    dsimp only [g]
    rcases le_total t δ with htδ | htδ
    · rw [min_eq_right ((div_le_one hδ).mpr htδ), max_eq_right (div_nonneg ht0 hδ.le),
        div_eq_inv_mul]
    · exact (max_le zero_le_one (min_le_left 1 _)).trans_eq
        (inv_mul_cancel₀ hδ.ne').symm |>.trans
        (mul_le_mul_of_nonneg_left htδ (inv_nonneg.mpr hδ.le))
  have hp_mem : δ • p ∈ Set.Icc 0 a := ⟨smul_nonneg hδ.le hp0,
    (smul_le_smul_of_nonneg_left hp_le_a hδ.le).trans_eq
      (by rw [smul_smul, mul_inv_cancel₀ hδ.ne', one_smul])⟩
  have hpb_orth : p ⊥∞ b := by
    have h1 := (hab (δ • p) hp_mem b ⟨hb, le_rfl⟩).smul_left δ⁻¹
    rwa [smul_smul, inv_mul_cancel₀ hδ.ne', one_smul] at h1
  have hpb_le_one : (p : A⁺¹) + (b : A⁺¹) ≤ 1 := by
    have hpb_norm : ‖((p + b : A) : A⁺¹)‖ ≤ 1 := by
      rw [Unitization.norm_inr, ← one_smul ℝ b, hpb_orth 1, one_smul, hb_norm]
      exact max_le hp_norm le_rfl
    have h1 := (CStarAlgebra.norm_le_iff_le_algebraMap ((p + b : A) : A⁺¹) zero_le_one
      (Unitization.inr_nonneg_iff.mpr (add_nonneg hp0 hb))).mp hpb_norm
    rwa [Unitization.inr_add, map_one] at h1
  have hqbq_eq : q * b * q = 0 := by
    have hqbq_le : q * b * q ≤ 0 := by
      have hconj :=
        (Unitization.inr_nonneg_iff.mpr hq0).isSelfAdjoint.conjugate_le_conjugate hpb_le_one
      rw [mul_add, add_mul, mul_assoc,
        show (p : A⁺¹) * (q : A⁺¹) = (q : A⁺¹) from by rw [← Unitization.inr_mul, hpq],
        mul_one] at hconj
      exact sub_nonneg.mp (Unitization.inr_nonneg_iff.mp (by
        rw [Unitization.inr_sub, Unitization.inr_zero, Unitization.inr_mul, Unitization.inr_mul,
          sub_nonneg]
        exact le_of_add_le_add_left (by simpa only [add_zero] using hconj)))
    exact le_antisymm hqbq_le (hq0.isSelfAdjoint.conjugate_nonneg hb)
  obtain ⟨s, hs_def⟩ : ∃ s : A, s = CFC.sqrt b := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs_def ▸ CFC.sqrt_nonneg b
  have hss : s * s = b := hs_def ▸ CFC.sqrt_mul_sqrt_self b hb
  have hsq0 : s * q = 0 := norm_eq_zero.mp (mul_self_eq_zero.mp (by
    rw [← CStarRing.norm_star_mul_self,
      (by simp only [star_mul, hs0.star_eq, hq0.star_eq, mul_assoc] :
        star (s * q) * (s * q) = q * (s * s) * q),
      hss, hqbq_eq, norm_zero]))
  have hqb : q * b = 0 := by
    simpa [star_mul, hb.star_eq, hq0.star_eq] using
      congrArg star (by rw [← hss, mul_assoc, hsq0, mul_zero] : b * q = 0)
  rwa [hq_def] at hqb

/-- In any non-unital or unital C⋆-algebra, `a ⊥∞ᵃ b` implies `a * b = 0` for `0 ≤ a, 0 ≤ b`. -/
theorem cstar_mul_eq_zero_of_absInftyOrthogonal {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a ⊥∞ᵃ b) : a * b = 0 := by
  by_cases hb0 : b = 0
  · rw [hb0, mul_zero]
  · set b₀ : A := ‖b‖⁻¹ • b
    have hb₀ : 0 ≤ b₀ := smul_nonneg (inv_nonneg.mpr (norm_nonneg b)) hb
    have hb₀_norm : ‖b₀‖ = 1 := norm_smul_inv_norm hb0
    have hab₀ : a ⊥∞ᵃ b₀ := hab.smul_right (inv_nonneg.mpr (norm_nonneg b))
    have ha_b₀ : a * b₀ = 0 := by
      refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _))
      rw [zero_add]
      set δ : ℝ := ε / 2
      have hδ : 0 < δ := by positivity
      let f : ℝ → ℝ := fun s ↦ max 0 (min 1 ((s - δ) / δ))
      have hf0 : f 0 = 0 := by
        dsimp only [f]
        have hneg : (0 - δ) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
        rw [min_eq_right (hneg.trans zero_le_one), max_eq_left hneg]
      have hf_cont : Continuous f := continuous_const.max
        (continuous_const.min ((continuous_id.sub continuous_const).div_const δ))
      have hab_eq : a * b₀ = (a - a * cfcₙ f a) * b₀ := by
        rw [sub_mul, mul_assoc, cstar_cutoff_mul_eq_zero ha hb₀ hb₀_norm hab₀ hδ, mul_zero,
          sub_zero]
      have hrem_norm : ‖a - a * cfcₙ f a‖ ≤ 2 * δ := by
        rw [show a - a * cfcₙ f a = cfcₙ (fun s : ℝ ↦ s - s * f s) a from by
          rw [cfcₙ_sub _ _ a, cfcₙ_mul _ _ a, cfcₙ_id' ℝ a ha.isSelfAdjoint]]
        refine norm_cfcₙ_le (fun s hs ↦ ?_)
        have hs0 : 0 ≤ s := quasispectrum_nonneg_of_nonneg a ha s hs
        have hf_ge0 : 0 ≤ f s := le_max_left 0 _
        have hf_le1 : f s ≤ 1 := max_le zero_le_one (min_le_left 1 _)
        rw [Real.norm_of_nonneg (by nlinarith : 0 ≤ s - s * f s)]
        rcases le_total s (2 * δ) with hs2 | hs2
        · nlinarith
        · have hf_eq1 : f s = 1 := by
            dsimp only [f]
            rw [min_eq_left ((one_le_div hδ).mpr (by linarith)), max_eq_right zero_le_one]
          rw [hf_eq1, mul_one, sub_self]; positivity
      exact (hab_eq ▸ norm_mul_le (a - a * cfcₙ f a) b₀).trans
        ((mul_le_mul hrem_norm hb₀_norm.le (norm_nonneg _) (by positivity)).trans_eq
          (by dsimp only [δ]; ring))
    rw [show a * b = a * (‖b‖ • b₀) from by
        dsimp only [b₀]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hb0), one_smul],
      mul_smul_comm, ha_b₀, smul_zero]

/-- Characterization `a ⊥∞ᵃ b ↔ a * b = 0` for nonnegative elements in a C⋆-algebra. -/
theorem cstar_absInftyOrthogonal_iff_mul_eq_zero {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a ⊥∞ᵃ b) ↔ a * b = 0 :=
  ⟨cstar_mul_eq_zero_of_absInftyOrthogonal ha hb, cstar_absInftyOrthogonal_of_mul_eq_zero⟩

private lemma selfAdjoint_absInftyOrthogonal_iff {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (u v : selfAdjoint A) : (u ⊥∞ᵃ v) ↔ ((u : A) ⊥∞ᵃ (v : A)) :=
  ⟨fun h _ hx _ hy ↦ h ⟨_, hx.1.isSelfAdjoint⟩ ⟨hx.1, hx.2⟩ ⟨_, hy.1.isSelfAdjoint⟩ ⟨hy.1, hy.2⟩,
   fun h x hx y hy ↦ h (x : A) ⟨hx.1, hx.2⟩ (y : A) ⟨hy.1, hy.2⟩⟩

open scoped PaperLib.OrderUnitSpace in
/-- Canonical absolute order-unit space structure on `selfAdjoint A` with `abs a = a⁺ + a⁻`. -/
instance instIsAbsoluteOrderUnitSpaceSelfAdjoint {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] :
    IsAbsoluteOrderUnitSpace (selfAdjoint A) (1 : selfAdjoint A) where
  toIsOrderUnitSpace := instIsOrderUnitSpaceSelfAdjoint
  abs a := ⟨(a : A)⁺ + (a : A)⁻,
    (CFC.posPart_nonneg (a : A)).isSelfAdjoint.add (CFC.negPart_nonneg (a : A)).isSelfAdjoint⟩
  abs_of_nonneg {a} ha := Subtype.ext (by
    change (a : A)⁺ + (a : A)⁻ = (a : A)
    rw [CFC.posPart_add_negPart (a : A) a.2, CFC.abs_of_nonneg (a : A) ha])
  neg_abs_le a := (by abel : -((a : A)⁺ + (a : A)⁻) =
      (a : A)⁺ - (a : A)⁻ - ((a : A)⁺ + (a : A)⁺)).trans_le
    ((sub_le_self _ (add_nonneg (CFC.posPart_nonneg _) (CFC.posPart_nonneg _))).trans_eq
      (CFC.posPart_sub_negPart (a : A) a.2))
  le_abs a := (by rw [← sub_eq_add_neg]; exact (CFC.posPart_sub_negPart (a : A) a.2).symm :
      (a : A) = (a : A)⁺ + -((a : A)⁻)).trans_le
    (add_le_add_right (neg_le_self (CFC.negPart_nonneg _)) _)
  abs_smul c a := Subtype.ext (by
    change (c • (a : A))⁺ + (c • (a : A))⁻ = |c| • ((a : A)⁺ + (a : A)⁻)
    rw [CFC.posPart_add_negPart (c • (a : A)) (IsSelfAdjoint.smul (star_trivial c) a.2),
      CFC.posPart_add_negPart (a : A) a.2, CFC.abs_smul (𝕜 := ℝ) c (a : A), Real.norm_eq_abs])
  absInftyOrthogonal_add_sub a := by
    refine (selfAdjoint_absInftyOrthogonal_iff _ _).mpr
      (cstar_absInftyOrthogonal_of_mul_eq_zero ?_)
    have hadd : ((a : A)⁺ + (a : A)⁻) + (a : A) = (a : A)⁺ + (a : A)⁺ := by
      conv_lhs => rhs; rw [← CFC.posPart_sub_negPart (a : A) a.2]
      abel
    have hsub : ((a : A)⁺ + (a : A)⁻) - (a : A) = (a : A)⁻ + (a : A)⁻ := by
      conv_lhs => rhs; rw [← CFC.posPart_sub_negPart (a : A) a.2]
      abel
    change (((a : A)⁺ + (a : A)⁻) + (a : A)) * (((a : A)⁺ + (a : A)⁻) - (a : A)) = 0
    rw [hadd, hsub, add_mul, mul_add, CFC.posPart_mul_negPart (a : A), add_zero, add_zero]
  absInftyOrthogonal_add {u₁ u₂ w} hu₁ hu₂ hw h1 h2 := by
    have hmul1 : (u₁ : A) * (w : A) = 0 := (cstar_absInftyOrthogonal_iff_mul_eq_zero hu₁ hw).mp
      ((selfAdjoint_absInftyOrthogonal_iff u₁ w).mp h1)
    have hmul2 : (u₂ : A) * (w : A) = 0 := (cstar_absInftyOrthogonal_iff_mul_eq_zero hu₂ hw).mp
      ((selfAdjoint_absInftyOrthogonal_iff u₂ w).mp h2)
    refine (selfAdjoint_absInftyOrthogonal_iff _ w).mpr
      ((cstar_absInftyOrthogonal_iff_mul_eq_zero (add_nonneg hu₁ hu₂) hw).mpr ?_)
    change ((u₁ : A) + (u₂ : A)) * (w : A) = 0
    rw [add_mul, hmul1, hmul2, add_zero]
  absInftyOrthogonal_abs_sub {u₁ u₂ w} hu₁ hu₂ hw h1 h2 := by
    have hmul1 : (u₁ : A) * (w : A) = 0 := (cstar_absInftyOrthogonal_iff_mul_eq_zero hu₁ hw).mp
      ((selfAdjoint_absInftyOrthogonal_iff u₁ w).mp h1)
    have hmul2 : (u₂ : A) * (w : A) = 0 := (cstar_absInftyOrthogonal_iff_mul_eq_zero hu₂ hw).mp
      ((selfAdjoint_absInftyOrthogonal_iff u₂ w).mp h2)
    set d : A := (u₁ : A) - (u₂ : A)
    have habs_w : (d⁺ + d⁻ : A) * (w : A) = 0 := by
      rw [CFC.posPart_add_negPart d (u₁.2.sub u₂.2)]
      exact norm_eq_zero.mp (mul_self_eq_zero.mp (by
        rw [← CStarRing.norm_star_mul_self,
          show star (CFC.abs d * (w : A)) * (CFC.abs d * (w : A)) = 0 from by
            simp only [star_mul, (show (0 : A) ≤ w from hw).star_eq,
              (CFC.abs_nonneg d).star_eq, mul_assoc]
            rw [← mul_assoc (CFC.abs d) (CFC.abs d) _, CFC.abs_mul_abs d,
              (u₁.2.sub u₂.2).star_eq, mul_assoc _ d (w : A),
              show d * (w : A) = 0 from by dsimp only [d]; rw [sub_mul, hmul1, hmul2, sub_zero],
              mul_zero, mul_zero], norm_zero]))
    exact (selfAdjoint_absInftyOrthogonal_iff _ w).mpr ((cstar_absInftyOrthogonal_iff_mul_eq_zero
      (add_nonneg (CFC.posPart_nonneg d) (CFC.negPart_nonneg d)) hw).mpr habs_w)

/-! ### Order Unit Property and Principal Order Ideals -/

private lemma inv_smul_mem_Icc {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] [PosSMulMono ℝ V] {r : ℝ} (hr : 0 < r) {u v : V}
    (hlo : -(r • u) ≤ v) (hhi : v ≤ r • u) : r⁻¹ • v ∈ Set.Icc (-u) u :=
  ⟨(by rw [smul_neg, smul_smul, inv_mul_cancel₀ hr.ne', one_smul] :
        -u = r⁻¹ • (-(r • u))).trans_le (smul_le_smul_of_nonneg_left hlo (inv_pos.mpr hr).le),
    (smul_le_smul_of_nonneg_left hhi (inv_pos.mpr hr).le).trans_eq
      (by rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul])⟩

/-- Order unit property: `0 ≤ u` and `-(r • u) ≤ v ≤ r • u` implies `-(‖v‖ • u) ≤ v ≤ ‖v‖ • u`. -/
@[expose] def HasOrderUnitProperty (V : Type*) [NormedAddCommGroup V] [SMul ℝ V] [LE V]
    (u : V) : Prop :=
  0 ≤ u ∧ ∀ (v : V) (r : ℝ), -(r • u) ≤ v → v ≤ r • u → -(‖v‖ • u) ≤ v ∧ v ≤ ‖v‖ • u

/-- Equational unfolding of `HasOrderUnitProperty`. -/
theorem hasOrderUnitProperty_def (V : Type*) [NormedAddCommGroup V] [SMul ℝ V] [LE V] (u : V) :
    HasOrderUnitProperty V u ↔ 0 ≤ u ∧ ∀ (v : V) (r : ℝ), -(r • u) ≤ v → v ≤ r • u →
      -(‖v‖ • u) ≤ v ∧ v ≤ ‖v‖ • u := Iff.rfl

/-- Positive-scalar characterization of `HasOrderUnitProperty`. -/
theorem hasOrderUnitProperty_iff_exists_pos (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] (u : V) :
    HasOrderUnitProperty V u ↔ 0 ≤ u ∧ ∀ v : V,
      (∃ r : ℝ, 0 < r ∧ -(r • u) ≤ v ∧ v ≤ r • u) → -(‖v‖ • u) ≤ v ∧ v ≤ ‖v‖ • u :=
  ⟨fun ⟨hu, h⟩ ↦ ⟨hu, fun v ⟨r, _, h1, h2⟩ ↦ h v r h1 h2⟩, fun ⟨hu, h⟩ ↦ ⟨hu, fun v r h1 h2 ↦ by
    rcases lt_or_ge 0 r with hr | hr
    · exact h v ⟨r, hr, h1, h2⟩
    · have hru : r • u ≤ 0 := smul_nonpos_of_nonpos_of_nonneg hr hu
      have hv0 : v = 0 := le_antisymm (h2.trans hru) ((neg_nonneg.mpr hru).trans h1)
      rw [hv0, norm_zero, zero_smul, neg_zero]; exact ⟨le_rfl, le_rfl⟩⟩⟩

/-- Order-interval `[-u, u]` characterization of `HasOrderUnitProperty`. -/
theorem hasOrderUnitProperty_iff_mem_Icc (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] (u : V) :
    HasOrderUnitProperty V u ↔
      0 ≤ u ∧ ∀ v : V, v ∈ Set.Icc (-u) u → v ∈ Set.Icc (-(‖v‖ • u)) (‖v‖ • u) := by
  rw [hasOrderUnitProperty_iff_exists_pos]
  refine and_congr_right fun _ ↦ ⟨fun h v hv ↦ h v ⟨1, zero_lt_one, by simpa using hv⟩,
    fun h v ⟨r, hr, h1, h2⟩ ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := h (r⁻¹ • v) (inv_smul_mem_Icc hr h1 h2)
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le] at hlo hhi
  exact ⟨(by rw [smul_neg, smul_smul, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] :
        -(‖v‖ • u) = r • (-((r⁻¹ * ‖v‖) • u))).trans_le
      ((smul_le_smul_of_nonneg_left hlo hr.le).trans_eq
        (by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul])),
    (by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul] : v = r • (r⁻¹ • v)).trans_le
      ((smul_le_smul_of_nonneg_left hhi hr.le).trans_eq
        (by rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]))⟩

/-- The order unit `e` of any order-unit space has the order unit property. -/
theorem hasOrderUnitProperty_unit (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] (e : V)
    [IsOrderUnitSpace V e] : HasOrderUnitProperty V e := ⟨IsOrderUnitSpace.unit_nonneg (e := e),
  fun v _ _ _ ↦ ⟨neg_norm_smul_unit_le (e := e) v, le_norm_smul_unit (e := e) v⟩⟩

/-- Any nonzero element with the order unit property in an order-unit space has norm `≥ 1`. -/
theorem HasOrderUnitProperty.one_le_norm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] {u : V}
    (hu : HasOrderUnitProperty V u) (hu0 : u ≠ 0) : 1 ≤ ‖u‖ := by
  by_contra! hlt
  have huu : u ≤ ‖u‖ • u :=
    (hu.2 u 1 (by simpa using (neg_nonpos.mpr hu.1).trans hu.1) (by simp)).2
  have hle : (1 - ‖u‖) • u ≤ 0 := by rwa [sub_smul, one_smul, sub_nonpos]
  have hpos : 0 < 1 - ‖u‖ := sub_pos.mpr hlt
  exact hu0 (le_antisymm ((smul_le_smul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)).trans_eq'
    (by rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]) |>.trans_eq (smul_zero _)) hu.1)

/-- Principal order ideal `{v : V | ∃ r > 0, -(r • u) ≤ v ∧ v ≤ r • u}` generated by `u ≥ 0`. -/
@[expose] def orderIdeal (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [PartialOrder V]
    [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] {u : V} (hu : 0 ≤ u) : Submodule ℝ V where
  carrier := {v : V | ∃ r : ℝ, 0 < r ∧ -(r • u) ≤ v ∧ v ≤ r • u}
  zero_mem' :=
    ⟨1, zero_lt_one, by simpa [one_smul] using neg_nonpos.mpr hu, by simpa [one_smul] using hu⟩
  add_mem' := fun ⟨r₁, hr₁, hlo₁, hhi₁⟩ ⟨r₂, hr₂, hlo₂, hhi₂⟩ ↦ ⟨r₁ + r₂, add_pos hr₁ hr₂,
    by rw [add_smul, neg_add]; exact add_le_add hlo₁ hlo₂,
    by rw [add_smul]; exact add_le_add hhi₁ hhi₂⟩
  smul_mem' := by
    rintro c v ⟨r, hr, hlo, hhi⟩
    have h2 : |c| • (r • u) ≤ ((|c| + 1) * r) • u := by
      rw [← smul_smul]
      exact smul_le_smul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (smul_nonneg hr.le hu)
    refine ⟨(|c| + 1) * r, mul_pos (by positivity) hr, (neg_le_neg h2).trans ?_, le_trans ?_ h2⟩
    · rcases le_total 0 c with hc | hc
      · rw [abs_of_nonneg hc, ← smul_neg]; exact smul_le_smul_of_nonneg_left hlo hc
      · rw [abs_of_nonpos hc]
        exact (neg_le_neg (smul_le_smul_of_nonneg_left hhi (neg_nonneg.mpr hc))).trans_eq
          (by rw [neg_smul, neg_neg])
    · rcases le_total 0 c with hc | hc
      · rw [abs_of_nonneg hc]; exact smul_le_smul_of_nonneg_left hhi hc
      · rw [abs_of_nonpos hc]
        exact (by rw [neg_smul, neg_neg] : c • v = -((-c) • v)).trans_le
          ((neg_le_neg (smul_le_smul_of_nonneg_left hlo (neg_nonneg.mpr hc))).trans_eq
            (by rw [smul_neg, neg_neg]))

/-- Membership characterization for `orderIdeal`. -/
@[grind =] theorem mem_orderIdeal_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] {u : V} (hu : 0 ≤ u) {v : V} :
    v ∈ orderIdeal V hu ↔ ∃ r : ℝ, 0 < r ∧ -(r • u) ≤ v ∧ v ≤ r • u := Iff.rfl

/-- Norm-interval membership characterization of `orderIdeal` when `u` has the OUP. -/
theorem mem_orderIdeal_iff_norm_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] {u : V}
    (hu : HasOrderUnitProperty V u) {v : V} :
    v ∈ orderIdeal V hu.1 ↔ -(‖v‖ • u) ≤ v ∧ v ≤ ‖v‖ • u :=
  ⟨fun ⟨r, _, h1, h2⟩ ↦ hu.2 v r h1 h2, fun ⟨h1, h2⟩ ↦ ⟨‖v‖ + 1, by positivity [norm_nonneg v],
    (neg_le_neg (smul_le_smul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hu.1)).trans h1,
    h2.trans (smul_le_smul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hu.1)⟩⟩

/-- The generator `u` belongs to `orderIdeal V hu`. -/
theorem self_mem_orderIdeal {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PartialOrder V]
    [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] {u : V} (hu : 0 ≤ u) : u ∈ orderIdeal V hu :=
  ⟨1, zero_lt_one, by simpa using (neg_nonpos.mpr hu).trans hu, by simp⟩

/-- Order convexity of `orderIdeal V hu`: if `a ≤ w ≤ b` with `a, b ∈ V_u`, then `w ∈ V_u`. -/
theorem mem_orderIdeal_of_le_of_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] {u : V} (hu : 0 ≤ u)
    {a w b : V} (ha : a ∈ orderIdeal V hu) (hb : b ∈ orderIdeal V hu) (haw : a ≤ w)
    (hwb : w ≤ b) : w ∈ orderIdeal V hu := by
  obtain ⟨r₁, hr₁, hlo₁, _⟩ := (mem_orderIdeal_iff hu).mp ha
  obtain ⟨r₂, _, _, hhi₂⟩ := (mem_orderIdeal_iff hu).mp hb
  exact ⟨max r₁ r₂, lt_max_of_lt_left hr₁,
    (neg_le_neg (smul_le_smul_of_nonneg_right (le_max_left _ _) hu)).trans (hlo₁.trans haw),
    hwb.trans (hhi₂.trans (smul_le_smul_of_nonneg_right (le_max_right _ _) hu))⟩

/-- Closedness of `orderIdeal V hu.1` when `u` has the order unit property. -/
theorem isClosed_orderIdeal {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PartialOrder V]
    [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] {e u : V} [IsOrderUnitSpace V e]
    (hu : HasOrderUnitProperty V u) : IsClosed (orderIdeal V hu.1 : Set V) := by
  have hclosed : OrderClosedTopology V := orderClosedTopology (e := e)
  rw [show (orderIdeal V hu.1 : Set V) = {v : V | -(‖v‖ • u) ≤ v} ∩ {v : V | v ≤ ‖v‖ • u} from by
    ext v; simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_ofPred_eq,
      mem_orderIdeal_iff_norm_le hu]]
  exact (isClosed_le (continuous_norm.smul continuous_const).neg continuous_id).inter
    (isClosed_le continuous_id (continuous_norm.smul continuous_const))

/-- Positive scalar monotonicity on `orderIdeal V hu`. -/
instance instPosSMulMonoOrderIdeal {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] {u : V} (hu : 0 ≤ u) :
    PosSMulMono ℝ (orderIdeal V hu) where
  smul_le_smul_of_nonneg_left _ hr x _ hxy := smul_le_smul_of_nonneg_left (b₁ := (x : V)) hxy hr

/-- Right scalar monotonicity on `orderIdeal V hu`. -/
instance instSMulPosMonoOrderIdeal {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] {u : V} (hu : 0 ≤ u) :
    SMulPosMono ℝ (orderIdeal V hu) where
  smul_le_smul_of_nonneg_right x hx _ _ hab :=
    smul_le_smul_of_nonneg_right hab (show (0 : V) ≤ x from hx)

/-- Ordered real module structure on `orderIdeal V hu`. -/
instance instIsOrderedModuleOrderIdeal {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] {u : V}
    (hu : 0 ≤ u) : IsOrderedModule ℝ (orderIdeal V hu) where
  toPosSMulMono := instPosSMulMonoOrderIdeal hu
  toSMulPosMono := instSMulPosMonoOrderIdeal hu

/-- Order-unit space structure on `(orderIdeal V hu.1, u)` when `u ≤ e` has the OUP. -/
theorem instIsOrderUnitSpaceOrderIdeal {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] {e u : V}
    [IsOrderUnitSpace V e] (hu : HasOrderUnitProperty V u) (hue : u ≤ e) :
    IsOrderUnitSpace (orderIdeal V hu.1) ⟨u, self_mem_orderIdeal hu.1⟩ where
  unit_nonneg := hu.1
  norm_le_iff v {r} hr := by
    change ‖(v : V)‖ ≤ r ↔ -(r • u) ≤ (v : V) ∧ (v : V) ≤ r • u
    refine ⟨fun hvr ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
    · obtain ⟨h1, h2⟩ := (mem_orderIdeal_iff_norm_le hu).mp v.2
      have hru : ‖(v : V)‖ • u ≤ r • u := smul_le_smul_of_nonneg_right hvr hu.1
      exact ⟨(neg_le_neg hru).trans h1, h2.trans hru⟩
    · have hre : r • u ≤ r • e := smul_le_smul_of_nonneg_left hue hr
      exact (IsOrderUnitSpace.norm_le_iff (e := e) (v : V) hr).mpr
        ⟨(neg_le_neg hre).trans hlo, hhi.trans hre⟩

end PaperLib.OrderUnitSpace
