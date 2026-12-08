module

public import PaperLib.Optimization.LinearProgramming.StandardForm
public import PaperLib.Optimization.LinearProgramming.UnrestrictedDual

import PaperLib.Optimization.IntegerProgramming.Farkas
import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Canonical Linear Programming: Strong Duality, Complementary Slackness, and Trichotomy

This module provides a unified, universe-polymorphic API for linear programming in both
**standard form**
\[
  \min \{ c^\top x : A x = b,\; x \ge 0 \}
  \quad \longleftrightarrow \quad
  \max \{ b^\top y : A^\top y \le c \}
\]
and **inequality form**
\[
  \min \{ c^\top x : A x \ge b \}
  \quad \longleftrightarrow \quad
  \max \{ b^\top y : A^\top y = c,\; y \ge 0 \}
\]
over any linearly ordered field `F` (`[Field F] [LinearOrder F] [IsStrictOrderedRing F]`, covering
`ℚ` and `ℝ` simultaneously), bridging directly to `LinearProgramming` predicates.

## Main declarations

- `Optimization.CanonicalLP.StandardLP`: bundled standard-form linear program `(A, b, c)` with
  primal/dual objectives, feasibility, optimality, dual slack, and unboundedness predicates.
- `Optimization.CanonicalLP.InequalityLP`: bundled inequality-form linear program `(A, b, c)` with
  sign-unrestricted primal variables and nonnegative dual multipliers.
- `Optimization.CanonicalLP.farkas_cone_separation`,
  `Optimization.CanonicalLP.farkas_cone_alternative`,
  `Optimization.CanonicalLP.farkas_inequality_separation`,
  `Optimization.CanonicalLP.farkas_unrestricted_separation`: polyhedral cone separation theorems
  (Farkas lemmas) over linearly ordered fields.
- `Optimization.CanonicalLP.lp_weak_duality`, `Optimization.CanonicalLP.lp_duality_gap_eq`,
  `Optimization.CanonicalLP.lp_complementary_slackness_gap_iff`,
  `Optimization.CanonicalLP.lp_complementary_slackness_iff`,
  `Optimization.CanonicalLP.lp_complementary_slackness_or_iff`: standard-form weak duality and
  complementary slackness.
- `Optimization.CanonicalLP.lp_strong_duality`,
  `Optimization.CanonicalLP.lp_strong_duality_of_bddBelow`,
  `Optimization.CanonicalLP.lp_strong_duality_sInf_eq_sSup`,
  `Optimization.CanonicalLP.lp_trichotomy`,
  `Optimization.CanonicalLP.lp_trichotomy_xor`,
  `Optimization.CanonicalLP.lp_dual_trichotomy`,
  `Optimization.CanonicalLP.lp_primal_dual_classification`: unconditional standard-form strong
  duality, primal/dual trichotomy, and the four-case primal–dual classification.
- `Optimization.CanonicalLP.ineqLP_weak_duality`,
  `Optimization.CanonicalLP.ineqLP_complementary_slackness_iff`,
  `Optimization.CanonicalLP.ineqLP_strong_duality`,
  `Optimization.CanonicalLP.ineqLP_trichotomy`,
  `Optimization.CanonicalLP.ineqLP_dual_trichotomy`: inequality-form weak duality, complementary
  slackness, strong duality, and trichotomy.
-/

public section

open scoped Matrix

namespace Optimization.CanonicalLP

/-! ### 1. Standard-form linear programs -/

/-- A standard-form linear program $\min \{c^\top x : A x = b,\; x \ge 0\}$ together with its
associated dual $\max \{b^\top y : A^\top y \le c\}$. -/
@[ext]
structure StandardLP (m n F : Type*) where
  /-- Constraint matrix `A` for the equality constraints `A *ᵥ x = b`. -/
  A : Matrix m n F
  /-- Right-hand side vector `b` for the equality constraints `A *ᵥ x = b`. -/
  b : m → F
  /-- Cost vector `c` for the primal objective `c ⬝ᵥ x`. -/
  c : n → F

namespace StandardLP

section Objectives
variable {m n F : Type*}

/-- Primal objective value `P.c ⬝ᵥ x` of a standard-form linear program. -/
def primalObj [Fintype n] [Mul F] [AddCommMonoid F] (P : StandardLP m n F) (x : n → F) : F :=
  P.c ⬝ᵥ x

lemma primalObj_def [Fintype n] [Mul F] [AddCommMonoid F] (P : StandardLP m n F) (x : n → F) :
    P.primalObj x = P.c ⬝ᵥ x := by rfl

@[simp, grind =] lemma primalObj_eq [Fintype n] [Mul F] [AddCommMonoid F]
    (P : StandardLP m n F) (x : n → F) : P.primalObj x = P.c ⬝ᵥ x := by rfl

/-- Dual objective value `P.b ⬝ᵥ y` of a standard-form linear program. -/
def dualObj [Fintype m] [Mul F] [AddCommMonoid F] (P : StandardLP m n F) (y : m → F) : F :=
  P.b ⬝ᵥ y

lemma dualObj_def [Fintype m] [Mul F] [AddCommMonoid F] (P : StandardLP m n F) (y : m → F) :
    P.dualObj y = P.b ⬝ᵥ y := by rfl

@[simp, grind =] lemma dualObj_eq [Fintype m] [Mul F] [AddCommMonoid F]
    (P : StandardLP m n F) (y : m → F) : P.dualObj y = P.b ⬝ᵥ y := by rfl

/-- Dual slack vector `P.c - P.Aᵀ *ᵥ y` of a standard-form linear program. -/
def dualSlack [Fintype m] [CommRing F] (P : StandardLP m n F) (y : m → F) : n → F :=
  LinearProgramming.dualSlack P.A P.c y

lemma dualSlack_def [Fintype m] [CommRing F] (P : StandardLP m n F) (y : m → F) :
    P.dualSlack y = P.c - P.Aᵀ *ᵥ y := by rfl

@[simp, grind =] lemma dualSlack_apply [Fintype m] [CommRing F]
    (P : StandardLP m n F) (y : m → F) (j : n) :
    P.dualSlack y j = P.c j - (P.Aᵀ *ᵥ y) j := by rfl

end Objectives

section PrimalPreds
variable {m n F : Type*} [Fintype n] [CommSemiring F] [PartialOrder F]

/-- Primal feasibility for a standard-form LP: `P.A *ᵥ x = P.b` and `0 ≤ x j` for all `j`. -/
def IsPrimalFeasible (P : StandardLP m n F) (x : n → F) : Prop :=
  LinearProgramming.IsPrimalFeasible P.A P.b x

lemma isPrimalFeasible_def (P : StandardLP m n F) (x : n → F) :
    P.IsPrimalFeasible x = LinearProgramming.IsPrimalFeasible P.A P.b x := by rfl

@[simp, grind =] lemma isPrimalFeasible_iff {P : StandardLP m n F} {x : n → F} :
    P.IsPrimalFeasible x ↔ P.A *ᵥ x = P.b ∧ ∀ j, 0 ≤ x j := .rfl

/-- Bridge between `StandardLP.IsPrimalFeasible` and `LinearProgramming.IsPrimalFeasible`. -/
theorem isPrimalFeasible_iff_linearProgramming {P : StandardLP m n F} {x : n → F} :
    P.IsPrimalFeasible x ↔ LinearProgramming.IsPrimalFeasible P.A P.b x := .rfl

/-- A primal feasible vector satisfies the equality constraints `P.A *ᵥ x = P.b`. -/
theorem IsPrimalFeasible.mulVec_eq {P : StandardLP m n F} {x : n → F}
    (hx : P.IsPrimalFeasible x) : P.A *ᵥ x = P.b := hx.1

/-- Every coordinate of a primal feasible vector is nonnegative. -/
theorem IsPrimalFeasible.nonneg {P : StandardLP m n F} {x : n → F}
    (hx : P.IsPrimalFeasible x) (j : n) : 0 ≤ x j := hx.2 j

/-- A primal feasible vector is coordinatewise nonnegative (`0 ≤ x`). -/
theorem IsPrimalFeasible.zero_le {P : StandardLP m n F} {x : n → F}
    (hx : P.IsPrimalFeasible x) : 0 ≤ x := hx.2

/-- Primal optimality for a standard-form LP: `x` is primal feasible and minimizes `P.primalObj`. -/
def IsPrimalOptimal (P : StandardLP m n F) (x : n → F) : Prop :=
  LinearProgramming.IsPrimalOptimal P.A P.b P.c x

lemma isPrimalOptimal_def (P : StandardLP m n F) (x : n → F) :
    P.IsPrimalOptimal x = LinearProgramming.IsPrimalOptimal P.A P.b P.c x := by rfl

@[simp, grind =] lemma isPrimalOptimal_iff {P : StandardLP m n F} {x : n → F} :
    P.IsPrimalOptimal x ↔
      P.IsPrimalFeasible x ∧ ∀ x', P.IsPrimalFeasible x' → P.primalObj x ≤ P.primalObj x' := .rfl

/-- Bridge between `StandardLP.IsPrimalOptimal` and `LinearProgramming.IsPrimalOptimal`. -/
theorem isPrimalOptimal_iff_linearProgramming {P : StandardLP m n F} {x : n → F} :
    P.IsPrimalOptimal x ↔ LinearProgramming.IsPrimalOptimal P.A P.b P.c x := .rfl

/-- Every primal optimal solution is primal feasible. -/
theorem IsPrimalOptimal.isPrimalFeasible {P : StandardLP m n F} {x : n → F}
    (hx : P.IsPrimalOptimal x) : P.IsPrimalFeasible x := hx.1

/-- A primal optimal solution minimizes `P.primalObj` over all primal feasible points. -/
theorem IsPrimalOptimal.le_primalObj {P : StandardLP m n F} {x x' : n → F}
    (hx : P.IsPrimalOptimal x) (hx' : P.IsPrimalFeasible x') :
    P.primalObj x ≤ P.primalObj x' := hx.2 x' hx'

/-- Primal unboundedness (below) for a standard-form LP: for every threshold `M : F`, there exists
a primal feasible `x` with `P.primalObj x < M`. -/
def IsPrimalUnbounded (P : StandardLP m n F) : Prop :=
  ∀ M : F, ∃ x : n → F, P.IsPrimalFeasible x ∧ P.primalObj x < M

lemma isPrimalUnbounded_def (P : StandardLP m n F) :
    P.IsPrimalUnbounded = ∀ M : F, ∃ x : n → F, P.IsPrimalFeasible x ∧ P.primalObj x < M := by
  rfl

@[simp, grind =] lemma isPrimalUnbounded_iff {P : StandardLP m n F} :
    P.IsPrimalUnbounded ↔ ∀ M : F, ∃ x : n → F, P.IsPrimalFeasible x ∧ P.primalObj x < M := .rfl

end PrimalPreds

section DualPreds
variable {m n F : Type*} [Fintype m] [CommSemiring F] [PartialOrder F]

/-- Dual feasibility for a standard-form LP: `(P.Aᵀ *ᵥ y) j ≤ P.c j` for all `j`. -/
def IsDualFeasible (P : StandardLP m n F) (y : m → F) : Prop :=
  LinearProgramming.IsDualFeasible P.A P.c y

lemma isDualFeasible_def (P : StandardLP m n F) (y : m → F) :
    P.IsDualFeasible y = LinearProgramming.IsDualFeasible P.A P.c y := by rfl

@[simp, grind =] lemma isDualFeasible_iff {P : StandardLP m n F} {y : m → F} :
    P.IsDualFeasible y ↔ ∀ j, (P.Aᵀ *ᵥ y) j ≤ P.c j := .rfl

/-- Bridge between `StandardLP.IsDualFeasible` and `LinearProgramming.IsDualFeasible`. -/
theorem isDualFeasible_iff_linearProgramming {P : StandardLP m n F} {y : m → F} :
    P.IsDualFeasible y ↔ LinearProgramming.IsDualFeasible P.A P.c y := .rfl

/-- Coordinatewise inequality for a dual feasible vector. -/
theorem IsDualFeasible.le {P : StandardLP m n F} {y : m → F}
    (hy : P.IsDualFeasible y) (j : n) : (P.Aᵀ *ᵥ y) j ≤ P.c j := hy j

/-- Dual optimality for a standard-form LP: `y` is dual feasible and maximizes `P.dualObj`. -/
def IsDualOptimal (P : StandardLP m n F) (y : m → F) : Prop :=
  LinearProgramming.IsDualOptimal P.A P.b P.c y

lemma isDualOptimal_def (P : StandardLP m n F) (y : m → F) :
    P.IsDualOptimal y = LinearProgramming.IsDualOptimal P.A P.b P.c y := by rfl

@[simp, grind =] lemma isDualOptimal_iff {P : StandardLP m n F} {y : m → F} :
    P.IsDualOptimal y ↔
      P.IsDualFeasible y ∧ ∀ y', P.IsDualFeasible y' → P.dualObj y' ≤ P.dualObj y := .rfl

/-- Bridge between `StandardLP.IsDualOptimal` and `LinearProgramming.IsDualOptimal`. -/
theorem isDualOptimal_iff_linearProgramming {P : StandardLP m n F} {y : m → F} :
    P.IsDualOptimal y ↔ LinearProgramming.IsDualOptimal P.A P.b P.c y := .rfl

/-- Every dual optimal solution is dual feasible. -/
theorem IsDualOptimal.isDualFeasible {P : StandardLP m n F} {y : m → F}
    (hy : P.IsDualOptimal y) : P.IsDualFeasible y := hy.1

/-- A dual optimal solution maximizes `P.dualObj` over all dual feasible points. -/
theorem IsDualOptimal.dualObj_le {P : StandardLP m n F} {y y' : m → F}
    (hy : P.IsDualOptimal y) (hy' : P.IsDualFeasible y') :
    P.dualObj y' ≤ P.dualObj y := hy.2 y' hy'

/-- Dual unboundedness (above) for a standard-form LP: for every threshold `M : F`, there exists
a dual feasible `y` with `M < P.dualObj y`. -/
def IsDualUnbounded (P : StandardLP m n F) : Prop :=
  ∀ M : F, ∃ y : m → F, P.IsDualFeasible y ∧ M < P.dualObj y

lemma isDualUnbounded_def (P : StandardLP m n F) :
    P.IsDualUnbounded = ∀ M : F, ∃ y : m → F, P.IsDualFeasible y ∧ M < P.dualObj y := by rfl

@[simp, grind =] lemma isDualUnbounded_iff {P : StandardLP m n F} :
    P.IsDualUnbounded ↔ ∀ M : F, ∃ y : m → F, P.IsDualFeasible y ∧ M < P.dualObj y := .rfl

end DualPreds

section DualSlackNonneg
variable {m n F : Type*} [Fintype m] [CommRing F] [PartialOrder F] [IsOrderedRing F]

/-- Every coordinate of `P.dualSlack y` is nonnegative for dual feasible `y`. -/
theorem IsDualFeasible.dualSlack_nonneg {P : StandardLP m n F} {y : m → F}
    (hy : P.IsDualFeasible y) (j : n) : 0 ≤ P.dualSlack y j :=
  sub_nonneg.mpr (hy.le j)

end DualSlackNonneg

end StandardLP

/-! ### 2. Inequality-form linear programs -/

/-- An inequality-form linear program $\min \{c^\top x : A x \ge b\}$ with sign-unrestricted primal
variables `x`, paired with its dual $\max \{b^\top y : A^\top y = c,\; y \ge 0\}$. -/
@[ext]
structure InequalityLP (m n F : Type*) where
  /-- Constraint matrix `A` for the inequality constraints `A *ᵥ x ≥ b`. -/
  A : Matrix m n F
  /-- Right-hand side vector `b` for `A *ᵥ x ≥ b`. -/
  b : m → F
  /-- Cost vector `c` for the primal objective `c ⬝ᵥ x`. -/
  c : n → F

namespace InequalityLP

section Objectives
variable {m n F : Type*}

/-- Primal objective value `P.c ⬝ᵥ x` of an inequality-form linear program. -/
def primalObj [Fintype n] [Mul F] [AddCommMonoid F] (P : InequalityLP m n F) (x : n → F) : F :=
  P.c ⬝ᵥ x

lemma primalObj_def [Fintype n] [Mul F] [AddCommMonoid F] (P : InequalityLP m n F) (x : n → F) :
    P.primalObj x = P.c ⬝ᵥ x := by rfl

@[simp, grind =] lemma primalObj_eq [Fintype n] [Mul F] [AddCommMonoid F]
    (P : InequalityLP m n F) (x : n → F) : P.primalObj x = P.c ⬝ᵥ x := by rfl

/-- Dual objective value `P.b ⬝ᵥ y` of an inequality-form linear program. -/
def dualObj [Fintype m] [Mul F] [AddCommMonoid F] (P : InequalityLP m n F) (y : m → F) : F :=
  P.b ⬝ᵥ y

lemma dualObj_def [Fintype m] [Mul F] [AddCommMonoid F] (P : InequalityLP m n F) (y : m → F) :
    P.dualObj y = P.b ⬝ᵥ y := by rfl

@[simp, grind =] lemma dualObj_eq [Fintype m] [Mul F] [AddCommMonoid F]
    (P : InequalityLP m n F) (y : m → F) : P.dualObj y = P.b ⬝ᵥ y := by rfl

/-- Primal slack vector `P.A *ᵥ x - P.b` of an inequality-form linear program. -/
def primalSlack [Fintype n] [CommRing F] (P : InequalityLP m n F) (x : n → F) : m → F :=
  P.A *ᵥ x - P.b

lemma primalSlack_def [Fintype n] [CommRing F] (P : InequalityLP m n F) (x : n → F) :
    P.primalSlack x = P.A *ᵥ x - P.b := by rfl

@[simp, grind =] lemma primalSlack_apply [Fintype n] [CommRing F]
    (P : InequalityLP m n F) (x : n → F) (i : m) :
    P.primalSlack x i = (P.A *ᵥ x) i - P.b i := by rfl

end Objectives

section PrimalPreds
variable {m n F : Type*} [Fintype n] [CommSemiring F] [PartialOrder F]

/-- Primal feasibility for an inequality-form LP: `P.b i ≤ (P.A *ᵥ x) i` for all `i`. -/
def IsPrimalFeasible (P : InequalityLP m n F) (x : n → F) : Prop :=
  LinearProgramming.IsUnrestrictedIneqPrimalFeasible P.A P.b x

lemma isPrimalFeasible_def (P : InequalityLP m n F) (x : n → F) :
    P.IsPrimalFeasible x = LinearProgramming.IsUnrestrictedIneqPrimalFeasible P.A P.b x := by rfl

@[simp, grind =] lemma isPrimalFeasible_iff {P : InequalityLP m n F} {x : n → F} :
    P.IsPrimalFeasible x ↔ ∀ i, P.b i ≤ (P.A *ᵥ x) i := .rfl

/-- Coordinatewise inequality for an inequality-form primal feasible vector. -/
theorem IsPrimalFeasible.le_mulVec {P : InequalityLP m n F} {x : n → F}
    (hx : P.IsPrimalFeasible x) (i : m) : P.b i ≤ (P.A *ᵥ x) i := hx i

/-- Primal optimality for an inequality-form LP. -/
def IsPrimalOptimal (P : InequalityLP m n F) (x : n → F) : Prop :=
  LinearProgramming.IsUnrestrictedIneqPrimalOptimal P.A P.b P.c x

lemma isPrimalOptimal_def (P : InequalityLP m n F) (x : n → F) :
    P.IsPrimalOptimal x = LinearProgramming.IsUnrestrictedIneqPrimalOptimal P.A P.b P.c x := by rfl

@[simp, grind =] lemma isPrimalOptimal_iff {P : InequalityLP m n F} {x : n → F} :
    P.IsPrimalOptimal x ↔
      P.IsPrimalFeasible x ∧ ∀ x', P.IsPrimalFeasible x' → P.primalObj x ≤ P.primalObj x' := .rfl

/-- Every primal optimal solution of an inequality-form LP is primal feasible. -/
theorem IsPrimalOptimal.isPrimalFeasible {P : InequalityLP m n F} {x : n → F}
    (hx : P.IsPrimalOptimal x) : P.IsPrimalFeasible x := hx.1

/-- A primal optimal solution minimizes `P.primalObj` over all primal feasible points. -/
theorem IsPrimalOptimal.le_primalObj {P : InequalityLP m n F} {x x' : n → F}
    (hx : P.IsPrimalOptimal x) (hx' : P.IsPrimalFeasible x') :
    P.primalObj x ≤ P.primalObj x' := hx.2 x' hx'

/-- Primal unboundedness (below) for an inequality-form LP. -/
def IsPrimalUnbounded (P : InequalityLP m n F) : Prop :=
  ∀ M : F, ∃ x : n → F, P.IsPrimalFeasible x ∧ P.primalObj x < M

lemma isPrimalUnbounded_def (P : InequalityLP m n F) :
    P.IsPrimalUnbounded = ∀ M : F, ∃ x : n → F, P.IsPrimalFeasible x ∧ P.primalObj x < M := by
  rfl

@[simp, grind =] lemma isPrimalUnbounded_iff {P : InequalityLP m n F} :
    P.IsPrimalUnbounded ↔ ∀ M : F, ∃ x : n → F, P.IsPrimalFeasible x ∧ P.primalObj x < M := .rfl

end PrimalPreds

section DualPreds
variable {m n F : Type*} [Fintype m] [CommSemiring F] [PartialOrder F]

/-- Dual feasibility for an inequality-form LP: `P.Aᵀ *ᵥ y = P.c` and `0 ≤ y i` for all `i`. -/
def IsDualFeasible (P : InequalityLP m n F) (y : m → F) : Prop :=
  LinearProgramming.IsUnrestrictedIneqDualFeasible P.A P.c y

lemma isDualFeasible_def (P : InequalityLP m n F) (y : m → F) :
    P.IsDualFeasible y = LinearProgramming.IsUnrestrictedIneqDualFeasible P.A P.c y := by rfl

@[simp, grind =] lemma isDualFeasible_iff {P : InequalityLP m n F} {y : m → F} :
    P.IsDualFeasible y ↔ P.Aᵀ *ᵥ y = P.c ∧ ∀ i, 0 ≤ y i := .rfl

/-- A dual feasible multiplier satisfies `P.Aᵀ *ᵥ y = P.c`. -/
theorem IsDualFeasible.transpose_mulVec_eq {P : InequalityLP m n F} {y : m → F}
    (hy : P.IsDualFeasible y) : P.Aᵀ *ᵥ y = P.c := hy.1

/-- Every coordinate of a dual feasible multiplier is nonnegative. -/
theorem IsDualFeasible.nonneg {P : InequalityLP m n F} {y : m → F}
    (hy : P.IsDualFeasible y) (i : m) : 0 ≤ y i := hy.2 i

/-- Dual optimality for an inequality-form LP. -/
def IsDualOptimal (P : InequalityLP m n F) (y : m → F) : Prop :=
  LinearProgramming.IsUnrestrictedIneqDualOptimal P.A P.b P.c y

lemma isDualOptimal_def (P : InequalityLP m n F) (y : m → F) :
    P.IsDualOptimal y = LinearProgramming.IsUnrestrictedIneqDualOptimal P.A P.b P.c y := by rfl

@[simp, grind =] lemma isDualOptimal_iff {P : InequalityLP m n F} {y : m → F} :
    P.IsDualOptimal y ↔
      P.IsDualFeasible y ∧ ∀ y', P.IsDualFeasible y' → P.dualObj y' ≤ P.dualObj y := .rfl

/-- Every dual optimal solution of an inequality-form LP is dual feasible. -/
theorem IsDualOptimal.isDualFeasible {P : InequalityLP m n F} {y : m → F}
    (hy : P.IsDualOptimal y) : P.IsDualFeasible y := hy.1

/-- A dual optimal solution maximizes `P.dualObj` over all dual feasible multipliers. -/
theorem IsDualOptimal.dualObj_le {P : InequalityLP m n F} {y y' : m → F}
    (hy : P.IsDualOptimal y) (hy' : P.IsDualFeasible y') :
    P.dualObj y' ≤ P.dualObj y := hy.2 y' hy'

/-- Dual unboundedness (above) for an inequality-form LP. -/
def IsDualUnbounded (P : InequalityLP m n F) : Prop :=
  ∀ M : F, ∃ y : m → F, P.IsDualFeasible y ∧ M < P.dualObj y

lemma isDualUnbounded_def (P : InequalityLP m n F) :
    P.IsDualUnbounded = ∀ M : F, ∃ y : m → F, P.IsDualFeasible y ∧ M < P.dualObj y := by rfl

@[simp, grind =] lemma isDualUnbounded_iff {P : InequalityLP m n F} :
    P.IsDualUnbounded ↔ ∀ M : F, ∃ y : m → F, P.IsDualFeasible y ∧ M < P.dualObj y := .rfl

end DualPreds

section PrimalSlackNonneg
variable {m n F : Type*} [Fintype n] [CommRing F] [PartialOrder F] [IsOrderedRing F]

/-- Every coordinate of `P.primalSlack x` is nonnegative for primal feasible `x`. -/
theorem IsPrimalFeasible.primalSlack_nonneg {P : InequalityLP m n F} {x : n → F}
    (hx : P.IsPrimalFeasible x) (i : m) : 0 ≤ P.primalSlack x i :=
  sub_nonneg.mpr (hx.le_mulVec i)

end PrimalSlackNonneg

end InequalityLP

/-! ### 3. Farkas's polyhedral cone separation over linearly ordered fields -/

section Farkas
variable {m n F : Type*} [Fintype m] [Fintype n] [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- **Farkas's polyhedral cone separation theorem**: over any linearly ordered field `F`, a vector
`b` lies in the finitely generated polyhedral cone `{A *ᵥ x | 0 ≤ x}` if and only if every linear
functional `y` nonnegative on the columns of `A` (`0 ≤ Aᵀ *ᵥ y`) satisfies `0 ≤ b ⬝ᵥ y`. -/
theorem farkas_cone_separation (A : Matrix m n F) (b : m → F) :
    (∃ x : n → F, 0 ≤ x ∧ A *ᵥ x = b) ↔ ∀ y : m → F, 0 ≤ Aᵀ *ᵥ y → 0 ≤ b ⬝ᵥ y := by
  rw [Matrix.exists_nonneg_mulVec_eq_iff A b]
  simp only [← Matrix.mulVec_transpose, dotProduct_comm _ b]

/-- **Farkas's strict alternative for polyhedral cones**: over any linearly ordered field `F`,
exactly one of the following holds: either `b = A *ᵥ x` for some `x ≥ 0`, or there exists a
strictly separating hyperplane normal `y` with `0 ≤ Aᵀ *ᵥ y` and `b ⬝ᵥ y < 0`. -/
theorem farkas_cone_alternative (A : Matrix m n F) (b : m → F) :
    Xor (∃ x : n → F, 0 ≤ x ∧ A *ᵥ x = b) (∃ y : m → F, 0 ≤ Aᵀ *ᵥ y ∧ b ⬝ᵥ y < 0) :=
  Matrix.xor_exists_nonneg_mulVec_eq A b

/-- **Nonnegative inequality Farkas separation**: over any linearly ordered field `F`, the system
`A *ᵥ x ≤ b, 0 ≤ x` is feasible if and only if `0 ≤ b ⬝ᵥ y` whenever `0 ≤ y` and `0 ≤ Aᵀ *ᵥ y`. -/
theorem farkas_inequality_separation (A : Matrix m n F) (b : m → F) :
    (∃ x : n → F, 0 ≤ x ∧ A *ᵥ x ≤ b) ↔
      ∀ y : m → F, 0 ≤ y → 0 ≤ Aᵀ *ᵥ y → 0 ≤ b ⬝ᵥ y :=
  Matrix.exists_nonneg_mulVec_le_iff A b

/-- **Unrestricted inequality Farkas separation**: over any linearly ordered field `F`, the system
`A *ᵥ x ≤ b` is feasible if and only if `0 ≤ b ⬝ᵥ y` whenever `0 ≤ y` and `Aᵀ *ᵥ y = 0`. -/
theorem farkas_unrestricted_separation (A : Matrix m n F) (b : m → F) :
    (∃ x : n → F, A *ᵥ x ≤ b) ↔ ∀ y : m → F, 0 ≤ y → Aᵀ *ᵥ y = 0 → 0 ≤ b ⬝ᵥ y := by
  rw [Matrix.exists_mulVec_le_iff_not_exists_dual]
  push Not
  refine ⟨fun h y hy hAy ↦ ?_, fun h y hy hAy ↦ ?_⟩
  · simpa only [dotProduct_comm] using h y hy hAy
  · simpa only [dotProduct_comm] using h y hy hAy

end Farkas

/-! ### 4. Standard-form weak duality, complementary slackness, strong duality, and trichotomy -/

section StandardWeakDuality
variable {m n F : Type*} [Fintype m] [Fintype n] [CommSemiring F] [PartialOrder F] [IsOrderedRing F]

/-- **Weak LP duality** for standard-form linear programs over any ordered commutative semiring:
for every primal feasible `x` and dual feasible `y`, `P.dualObj y ≤ P.primalObj x`. -/
theorem lp_weak_duality {P : StandardLP m n F} {x : n → F} {y : m → F}
    (hx : P.IsPrimalFeasible x) (hy : P.IsDualFeasible y) :
    P.dualObj y ≤ P.primalObj x :=
  LinearProgramming.weak_duality hx hy

end StandardWeakDuality

section StandardGap
variable {m n F : Type*} [Fintype m] [Fintype n] [CommRing F] [PartialOrder F]

/-- Exact duality gap identity for standard-form LPs: for any primal feasible `x` and any `y`,
`P.primalObj x - P.dualObj y = P.dualSlack y ⬝ᵥ x`. -/
theorem lp_duality_gap_eq {P : StandardLP m n F} {x : n → F} (y : m → F)
    (hx : P.IsPrimalFeasible x) :
    P.primalObj x - P.dualObj y = P.dualSlack y ⬝ᵥ x :=
  LinearProgramming.primalObj_sub_dualObj_eq y hx

variable [IsOrderedRing F]

/-- **Complementary slackness (zero-gap form)** over any ordered commutative ring: for primal
feasible `x` and dual feasible `y`, `P.primalObj x = P.dualObj y` holds if and only if
`P.dualSlack y j * x j = 0` for every coordinate `j`. -/
theorem lp_complementary_slackness_gap_iff {P : StandardLP m n F} {x : n → F} {y : m → F}
    (hx : P.IsPrimalFeasible x) (hy : P.IsDualFeasible y) :
    P.primalObj x = P.dualObj y ↔ ∀ j, P.dualSlack y j * x j = 0 :=
  LinearProgramming.complementary_slackness_iff hx hy

end StandardGap

section StandardStrongDuality
variable {m n F : Type*} [Fintype m] [Fintype n] [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- **Strong LP duality (standard form)** over any linearly ordered field `F`: whenever a
standard-form LP is both primal feasible and dual feasible, there exist primal optimal `x` and
dual optimal `y` attaining equal finite optimal values `P.primalObj x = P.dualObj y`. -/
theorem lp_strong_duality {P : StandardLP m n F}
    (hP : ∃ x, P.IsPrimalFeasible x) (hD : ∃ y, P.IsDualFeasible y) :
    ∃ x y, P.IsPrimalOptimal x ∧ P.IsDualOptimal y ∧ P.primalObj x = P.dualObj y :=
  LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_of_feasible hP hD

/-- **Strong LP duality from primal boundedness below** over any linearly ordered field `F`: if a
standard-form LP is primal feasible and its primal objective is bounded below, then both primal and
dual attain optimal solutions with equal objective value. -/
theorem lp_strong_duality_of_bddBelow {P : StandardLP m n F}
    (hP : ∃ x, P.IsPrimalFeasible x)
    (hbdd : BddBelow (P.primalObj '' {x | P.IsPrimalFeasible x})) :
    ∃ x y, P.IsPrimalOptimal x ∧ P.IsDualOptimal y ∧ P.primalObj x = P.dualObj y :=
  LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_eq_of_bddBelow hP hbdd

/-- **Complementary slackness theorem (optimality equivalence)** over any linearly ordered field
`F`: for primal feasible `x` and dual feasible `y`, the pair `(x, y)` is jointly primal–dual
optimal if and only if `P.dualSlack y j * x j = 0` for every coordinate `j`. -/
theorem lp_complementary_slackness_iff {P : StandardLP m n F} {x : n → F} {y : m → F}
    (hx : P.IsPrimalFeasible x) (hy : P.IsDualFeasible y) :
    (P.IsPrimalOptimal x ∧ P.IsDualOptimal y) ↔ ∀ j, P.dualSlack y j * x j = 0 := by
  rw [← lp_complementary_slackness_gap_iff hx hy]
  constructor
  · rintro ⟨hxOpt, hyOpt⟩
    obtain ⟨y', hy'Opt, hEq⟩ := LinearProgramming.exists_isDualOptimal_of_isPrimalOptimal hxOpt
    have hyy' : P.dualObj y = P.dualObj y' :=
      le_antisymm (hy'Opt.dotProduct_le hy) (hyOpt.dualObj_le hy'Opt.isDualFeasible)
    exact hEq.symm.trans hyy'.symm
  · intro hEq
    exact ⟨⟨hx, fun _ hx' ↦ hEq.trans_le (lp_weak_duality hx' hy)⟩,
      ⟨hy, fun _ hy' ↦ (lp_weak_duality hx hy').trans_eq hEq⟩⟩

/-- **Disjunctive complementary slackness** over any linearly ordered field `F`: for primal feasible
`x` and dual feasible `y`, `(x, y)` is jointly optimal if and only if at every coordinate `j`,
either the dual constraint is tight (`(P.Aᵀ *ᵥ y) j = P.c j`) or `x j = 0`. -/
theorem lp_complementary_slackness_or_iff {P : StandardLP m n F} {x : n → F} {y : m → F}
    (hx : P.IsPrimalFeasible x) (hy : P.IsDualFeasible y) :
    (P.IsPrimalOptimal x ∧ P.IsDualOptimal y) ↔ ∀ j, (P.Aᵀ *ᵥ y) j = P.c j ∨ x j = 0 := by
  rw [lp_complementary_slackness_iff hx hy]
  refine forall_congr' fun j ↦ ?_
  rw [StandardLP.dualSlack_apply, mul_eq_zero, sub_eq_zero, eq_comm]

/-- **Standard-form LP primal trichotomy** over any linearly ordered field `F`: if a standard-form
LP is primal feasible, then either primal and dual both attain equal optimal values, or the primal
is unbounded below and the dual is infeasible. -/
theorem lp_trichotomy {P : StandardLP m n F} (hP : ∃ x, P.IsPrimalFeasible x) :
    (∃ x y, P.IsPrimalOptimal x ∧ P.IsDualOptimal y ∧ P.primalObj x = P.dualObj y) ∨
      (P.IsPrimalUnbounded ∧ ¬ ∃ y, P.IsDualFeasible y) := by
  by_cases hD : ∃ y, P.IsDualFeasible y
  · exact Or.inl (lp_strong_duality hP hD)
  · refine Or.inr ⟨fun M ↦ ?_, hD⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨y, hy, -⟩ :=
      LinearProgramming.exists_isDualFeasible_le_dotProduct_of_forall_le hP hnot
    exact hD ⟨y, hy⟩

/-- **Exclusive standard-form LP primal trichotomy**: when primal feasible, exactly one of finite
optimal attainment or primal unboundedness with dual infeasibility occurs. -/
theorem lp_trichotomy_xor {P : StandardLP m n F} (hP : ∃ x, P.IsPrimalFeasible x) :
    Xor (∃ x y, P.IsPrimalOptimal x ∧ P.IsDualOptimal y ∧ P.primalObj x = P.dualObj y)
      (P.IsPrimalUnbounded ∧ ¬ ∃ y, P.IsDualFeasible y) := by
  rcases lp_trichotomy hP with hOpt | hUnb
  · exact Or.inl ⟨hOpt, fun ⟨_, hNoD⟩ ↦ let ⟨_, y, _, hy, _⟩ := hOpt; hNoD ⟨y, hy.isDualFeasible⟩⟩
  · exact Or.inr ⟨hUnb, fun ⟨_, y, _, hy, _⟩ ↦ hUnb.2 ⟨y, hy.isDualFeasible⟩⟩

/-- **Standard-form LP dual trichotomy** over any linearly ordered field `F`: if a standard-form LP
is dual feasible, then either primal and dual both attain equal optimal values, or the dual is
unbounded above and the primal is infeasible. -/
theorem lp_dual_trichotomy {P : StandardLP m n F} (hD : ∃ y, P.IsDualFeasible y) :
    (∃ x y, P.IsPrimalOptimal x ∧ P.IsDualOptimal y ∧ P.primalObj x = P.dualObj y) ∨
      (P.IsDualUnbounded ∧ ¬ ∃ x, P.IsPrimalFeasible x) := by
  by_cases hP : ∃ x, P.IsPrimalFeasible x
  · exact Or.inl (lp_strong_duality hP hD)
  · refine Or.inr ⟨fun M ↦ ?_, hP⟩
    by_contra hnot
    push Not at hnot
    have hD' : ∃ y : m → F, P.Aᵀ *ᵥ y ≤ P.c := hD
    have hbound : ∀ y : m → F, P.Aᵀ *ᵥ y ≤ P.c → P.b ⬝ᵥ y ≤ M := fun y hy ↦ hnot y hy
    obtain ⟨x, hx0, hAx, -⟩ := (Matrix.farkas_affine hD' P.b M).mp hbound
    rw [Matrix.transpose_transpose] at hAx
    exact hP ⟨x, hAx, hx0⟩

/-- **Four-case primal–dual classification** for standard-form LPs over any linearly ordered field
`F`: every standard-form LP falls into one of four outcomes: (1) both primal and dual attain equal
optimal values; (2) primal is unbounded below and dual is infeasible; (3) dual is unbounded above
and primal is infeasible; or (4) both primal and dual are infeasible. -/
theorem lp_primal_dual_classification (P : StandardLP m n F) :
    (∃ x y, P.IsPrimalOptimal x ∧ P.IsDualOptimal y ∧ P.primalObj x = P.dualObj y) ∨
      (P.IsPrimalUnbounded ∧ ¬ ∃ y, P.IsDualFeasible y) ∨
      (P.IsDualUnbounded ∧ ¬ ∃ x, P.IsPrimalFeasible x) ∨
      ((¬ ∃ x, P.IsPrimalFeasible x) ∧ ¬ ∃ y, P.IsDualFeasible y) := by
  by_cases hP : ∃ x, P.IsPrimalFeasible x
  · rcases lp_trichotomy hP with hOpt | hUnb
    · exact Or.inl hOpt
    · exact Or.inr (Or.inl hUnb)
  · by_cases hD : ∃ y, P.IsDualFeasible y
    · rcases lp_dual_trichotomy hD with hOpt | hUnb
      · exact Or.inl hOpt
      · exact Or.inr (Or.inr (Or.inl hUnb))
    · exact Or.inr (Or.inr (Or.inr ⟨hP, hD⟩))

end StandardStrongDuality

section StandardRealSupInf
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Over `ℝ`, for a standard-form LP that is both primal and dual feasible, the infimal primal
objective equals the supremal dual objective. -/
theorem lp_strong_duality_sInf_eq_sSup {P : StandardLP m n ℝ}
    (hP : ∃ x, P.IsPrimalFeasible x) (hD : ∃ y, P.IsDualFeasible y) :
    sInf (P.primalObj '' {x | P.IsPrimalFeasible x}) =
      sSup (P.dualObj '' {y | P.IsDualFeasible y}) :=
  LinearProgramming.sInf_primalObj_eq_sSup_dualObj_of_feasible hP hD

end StandardRealSupInf

/-! ### 5. Inequality-form weak duality, complementary slackness, strong duality, and trichotomy -/

section IneqWeakDuality
variable {m n F : Type*} [Fintype m] [Fintype n] [CommSemiring F] [PartialOrder F] [IsOrderedRing F]

/-- **Weak LP duality** for inequality-form linear programs over any ordered commutative semiring:
for every primal feasible `x` (`A *ᵥ x ≥ b`) and dual feasible `y` (`Aᵀ *ᵥ y = c, y ≥ 0`),
`P.dualObj y ≤ P.primalObj x`. -/
theorem ineqLP_weak_duality {P : InequalityLP m n F} {x : n → F} {y : m → F}
    (hx : P.IsPrimalFeasible x) (hy : P.IsDualFeasible y) :
    P.dualObj y ≤ P.primalObj x :=
  LinearProgramming.unrestrictedIneq_weak_duality hx hy

end IneqWeakDuality

section IneqGap
variable {m n F : Type*} [Fintype m] [Fintype n] [CommRing F] [PartialOrder F]

/-- Exact duality gap identity for inequality-form LPs: whenever `y` is dual feasible,
`P.primalObj x - P.dualObj y = P.primalSlack x ⬝ᵥ y`. -/
theorem ineqLP_duality_gap_eq {P : InequalityLP m n F} (x : n → F) {y : m → F}
    (hy : P.IsDualFeasible y) :
    P.primalObj x - P.dualObj y = P.primalSlack x ⬝ᵥ y :=
  LinearProgramming.IsUnrestrictedIneqDualFeasible.primalObj_sub_dualObj_eq hy P.b x

variable [IsOrderedRing F]

/-- **Complementary slackness (zero-gap form)** for inequality-form LPs over any ordered
commutative ring: for primal feasible `x` and dual feasible `y`, `P.primalObj x = P.dualObj y` if
and only if `P.primalSlack x i * y i = 0` for every constraint index `i`. -/
theorem ineqLP_complementary_slackness_gap_iff {P : InequalityLP m n F} {x : n → F} {y : m → F}
    (hx : P.IsPrimalFeasible x) (hy : P.IsDualFeasible y) :
    P.primalObj x = P.dualObj y ↔ ∀ i, P.primalSlack x i * y i = 0 :=
  LinearProgramming.unrestrictedIneq_complementary_slackness_iff hx hy

end IneqGap

section IneqStrongDuality
variable {m n F : Type*} [Fintype m] [Fintype n] [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- **Strong LP duality (inequality form)** over any linearly ordered field `F`: whenever an
inequality-form LP is both primal feasible and dual feasible, there exist primal optimal `x` and
dual optimal `y` attaining equal optimal values `P.primalObj x = P.dualObj y`. -/
theorem ineqLP_strong_duality {P : InequalityLP m n F}
    (hP : ∃ x, P.IsPrimalFeasible x) (hD : ∃ y, P.IsDualFeasible y) :
    ∃ x y, P.IsPrimalOptimal x ∧ P.IsDualOptimal y ∧ P.primalObj x = P.dualObj y :=
  LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_feasible hP hD

/-- **Strong LP duality (inequality form) from primal boundedness below** over any linearly ordered
field `F`. -/
theorem ineqLP_strong_duality_of_bddBelow {P : InequalityLP m n F}
    (hP : ∃ x, P.IsPrimalFeasible x)
    (hbdd : BddBelow (P.primalObj '' {x | P.IsPrimalFeasible x})) :
    ∃ x y, P.IsPrimalOptimal x ∧ P.IsDualOptimal y ∧ P.primalObj x = P.dualObj y :=
  LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_bddBelow hP hbdd

/-- **Complementary slackness theorem (optimality equivalence, inequality form)** over any linearly
ordered field `F`: for primal feasible `x` and dual feasible `y`, `(x, y)` is jointly primal–dual
optimal if and only if `P.primalSlack x i * y i = 0` for every constraint index `i`. -/
theorem ineqLP_complementary_slackness_iff {P : InequalityLP m n F} {x : n → F} {y : m → F}
    (hx : P.IsPrimalFeasible x) (hy : P.IsDualFeasible y) :
    (P.IsPrimalOptimal x ∧ P.IsDualOptimal y) ↔ ∀ i, P.primalSlack x i * y i = 0 := by
  rw [← ineqLP_complementary_slackness_gap_iff hx hy]
  constructor
  · rintro ⟨hxOpt, hyOpt⟩
    obtain ⟨y', hy'Opt, hEq⟩ :=
      LinearProgramming.exists_isUnrestrictedIneqDualOptimal_of_isUnrestrictedIneqPrimalOptimal
        hxOpt
    have hyy' : P.dualObj y = P.dualObj y' :=
      le_antisymm (hy'Opt.dotProduct_le hy) (hyOpt.dualObj_le hy'Opt.isUnrestrictedIneqDualFeasible)
    exact hEq.symm.trans hyy'.symm
  · intro hEq
    exact ⟨⟨hx, fun _ hx' ↦ hEq.trans_le (ineqLP_weak_duality hx' hy)⟩,
      ⟨hy, fun _ hy' ↦ (ineqLP_weak_duality hx hy').trans_eq hEq⟩⟩

/-- **Inequality-form LP primal trichotomy** over any linearly ordered field `F`: if an
inequality-form LP is primal feasible, then either primal and dual both attain equal optimal
values, or the primal is unbounded below and the dual is infeasible. -/
theorem ineqLP_trichotomy {P : InequalityLP m n F} (hP : ∃ x, P.IsPrimalFeasible x) :
    (∃ x y, P.IsPrimalOptimal x ∧ P.IsDualOptimal y ∧ P.primalObj x = P.dualObj y) ∨
      (P.IsPrimalUnbounded ∧ ¬ ∃ y, P.IsDualFeasible y) := by
  by_cases hD : ∃ y, P.IsDualFeasible y
  · exact Or.inl (ineqLP_strong_duality hP hD)
  · refine Or.inr ⟨fun M ↦ ?_, hD⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨y, hy, -⟩ :=
      LinearProgramming.exists_isUnrestrictedIneqDualFeasible_le_dotProduct_of_forall_le hP hnot
    exact hD ⟨y, hy⟩

/-- **Inequality-form LP dual trichotomy** over any linearly ordered field `F`: if an
inequality-form LP is dual feasible, then either primal and dual both attain equal optimal
values, or the dual is unbounded above and the primal is infeasible. -/
theorem ineqLP_dual_trichotomy {P : InequalityLP m n F} (hD : ∃ y, P.IsDualFeasible y) :
    (∃ x y, P.IsPrimalOptimal x ∧ P.IsDualOptimal y ∧ P.primalObj x = P.dualObj y) ∨
      (P.IsDualUnbounded ∧ ¬ ∃ x, P.IsPrimalFeasible x) := by
  by_cases hP : ∃ x, P.IsPrimalFeasible x
  · exact Or.inl (ineqLP_strong_duality hP hD)
  · refine Or.inr ⟨fun M ↦ ?_, hP⟩
    by_contra hnot
    push Not at hnot
    let Pstd : StandardLP n m F := ⟨P.Aᵀ, P.c, -P.b⟩
    have hPstd : ∃ y, Pstd.IsPrimalFeasible y := hD
    have hbound : ∀ y, Pstd.IsPrimalFeasible y → -M ≤ Pstd.primalObj y := fun y hy ↦ by
      rw [StandardLP.primalObj_eq, neg_dotProduct]
      exact neg_le_neg (hnot y hy)
    obtain ⟨z, hz, -⟩ :=
      LinearProgramming.exists_isDualFeasible_le_dotProduct_of_forall_le hPstd hbound
    refine hP ⟨-z, fun i ↦ ?_⟩
    have hi := hz i
    dsimp only [Pstd] at hi
    rw [Matrix.transpose_transpose, Pi.neg_apply] at hi
    rw [Matrix.mulVec_neg, Pi.neg_apply]
    exact le_neg.mp hi

end IneqStrongDuality

/-! ### 6. Concrete non-vacuity and separation witnesses over `ℚ` and `ℝ` -/

section Witnesses

/-- Non-degenerate `Fin 2 × Fin 3` standard-form LP over any linearly ordered field `F`:
minimize `x₀ + 2 x₁ + 3 x₂` subject to `x₀ + x₁ = 2`, `x₁ + x₂ = 1`, `x ≥ 0`.
Its optimal solution is `x = (1, 1, 0)` with dual optimal `y = (1, 1)` and optimal value `3`. -/
def sampleStandardLP (F : Type*) [Zero F] [One F] [OfNat F 2] [OfNat F 3] :
    StandardLP (Fin 2) (Fin 3) F where
  A := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 1
    | 0, 2 => 0
    | 1, 0 => 0
    | 1, 1 => 1
    | 1, 2 => 1
  b := fun i ↦ match i with | 0 => 2 | 1 => 1
  c := fun j ↦ match j with | 0 => 1 | 1 => 2 | 2 => 3

lemma sampleStandardLP_def (F : Type*) [Zero F] [One F] [OfNat F 2] [OfNat F 3] :
    sampleStandardLP F =
      { A := Matrix.of fun i j ↦
          match i, j with
          | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 0
          | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1
        b := fun i ↦ match i with | 0 => 2 | 1 => 1
        c := fun j ↦ match j with | 0 => 1 | 1 => 2 | 2 => 3 } := by
  rfl

@[simp, grind =] lemma sampleStandardLP_A_apply (F : Type*) [Zero F] [One F] [OfNat F 2] [OfNat F 3]
    (i : Fin 2) (j : Fin 3) :
    (sampleStandardLP F).A i j =
      match i, j with
      | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 0
      | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1 := by
  rfl

@[simp, grind =] lemma sampleStandardLP_b_apply (F : Type*) [Zero F] [One F] [OfNat F 2] [OfNat F 3]
    (i : Fin 2) :
    (sampleStandardLP F).b i = match i with | 0 => 2 | 1 => 1 := by
  rfl

@[simp, grind =] lemma sampleStandardLP_c_apply (F : Type*) [Zero F] [One F] [OfNat F 2] [OfNat F 3]
    (j : Fin 3) :
    (sampleStandardLP F).c j = match j with | 0 => 1 | 1 => 2 | 2 => 3 := by
  rfl

/-- Non-vacuity witness for `StandardLP`, `lp_strong_duality`, and `lp_complementary_slackness_iff`
simultaneously over `ℚ` and `ℝ` (indeed any linearly ordered field `F`). -/
theorem exists_sampleStandardLP_optimal_pair {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] :
    ∃ (x : Fin 3 → F) (y : Fin 2 → F),
      (sampleStandardLP F).IsPrimalOptimal x ∧
      (sampleStandardLP F).IsDualOptimal y ∧
      (sampleStandardLP F).primalObj x = 3 ∧
      (sampleStandardLP F).dualObj y = 3 ∧
      ∀ j, (sampleStandardLP F).dualSlack y j * x j = 0 := by
  let x : Fin 3 → F := fun j ↦ match j with | 0 => 1 | 1 => 1 | 2 => 0
  let y : Fin 2 → F := fun _ ↦ 1
  have hx : (sampleStandardLP F).IsPrimalFeasible x := by
    refine ⟨funext fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i
      · simp [sampleStandardLP, x, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        norm_num
      · simp [sampleStandardLP, x, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · fin_cases j <;> simp [x]
  have hy : (sampleStandardLP F).IsDualFeasible y := by
    intro j
    fin_cases j
    · simp [sampleStandardLP, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [sampleStandardLP, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
    · simp [sampleStandardLP, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hcs : ∀ j, (sampleStandardLP F).dualSlack y j * x j = 0 := by
    intro j
    fin_cases j
    · simp [sampleStandardLP, x, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [sampleStandardLP, x, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
    · simp [sampleStandardLP, x, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hopt := (lp_complementary_slackness_iff hx hy).mpr hcs
  refine ⟨x, y, hopt.1, hopt.2, ?_, ?_, hcs⟩
  · simp [sampleStandardLP, x, dotProduct, Fin.sum_univ_three]
    norm_num
  · simp [sampleStandardLP, y, dotProduct, Fin.sum_univ_two]
    norm_num

/-- Concrete witness over `ℚ` and `ℝ` for the unbounded branch of `lp_trichotomy`: minimizing
`-x₀ - x₁` subject to `x₀ - x₁ = 0, x ≥ 0` is primal feasible, primal unbounded below, and dual
infeasible. -/
theorem exists_unbounded_standardLP_witness {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] :
    ∃ P : StandardLP (Fin 1) (Fin 2) F,
      (∃ x, P.IsPrimalFeasible x) ∧ P.IsPrimalUnbounded ∧ ¬ ∃ y, P.IsDualFeasible y := by
  let P : StandardLP (Fin 1) (Fin 2) F :=
    ⟨Matrix.of fun _ j ↦ match j with | 0 => 1 | 1 => -1, fun _ ↦ 0, fun _ ↦ -1⟩
  have hfeas : ∃ x, P.IsPrimalFeasible x :=
    ⟨0, ⟨by ext i; simp [P], fun _ ↦ le_rfl⟩⟩
  have hnoD : ¬ ∃ y, P.IsDualFeasible y := by
    rintro ⟨y, hy⟩
    have h0 := hy 0
    have h1 := hy 1
    simp only [P, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_one, one_mul, neg_mul] at h0 h1
    linarith
  rcases lp_trichotomy hfeas with ⟨_, y, _, hy, _⟩ | ⟨hunb, _⟩
  · exact False.elim (hnoD ⟨y, hy.isDualFeasible⟩)
  · exact ⟨P, hfeas, hunb, hnoD⟩

/-- Concrete non-vacuity witness for `InequalityLP`, `ineqLP_strong_duality`, and
`ineqLP_complementary_slackness_iff` with a strictly negative optimal primal coordinate over any
linearly ordered field `F` (e.g. `ℚ` and `ℝ`). -/
theorem exists_ineqLP_optimal_pair_neg_coord {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] :
    ∃ (P : InequalityLP (Fin 2) (Fin 2) F) (x y : Fin 2 → F),
      P.IsPrimalOptimal x ∧ P.IsDualOptimal y ∧ P.primalObj x = P.dualObj y ∧ x 0 < 0 := by
  let P : InequalityLP (Fin 2) (Fin 2) F :=
    ⟨1, fun i ↦ if i = 0 then -1 else 1, fun _ ↦ 1⟩
  let x : Fin 2 → F := fun j ↦ if j = 0 then -1 else 1
  let y : Fin 2 → F := fun _ ↦ 1
  have hx : P.IsPrimalFeasible x := fun i ↦ by
    fin_cases i <;> simp [P, x]
  have hy : P.IsDualFeasible y := by
    refine ⟨funext fun j ↦ ?_, fun _ ↦ zero_le_one⟩
    fin_cases j <;> simp [P, y]
  have hcs : ∀ i, P.primalSlack x i * y i = 0 := fun i ↦ by
    fin_cases i <;> simp [P, x, y]
  have hopt := (ineqLP_complementary_slackness_iff hx hy).mpr hcs
  have hEq := (ineqLP_complementary_slackness_gap_iff hx hy).mpr hcs
  exact ⟨P, x, y, hopt.1, hopt.2, hEq, by simp [x]⟩

end Witnesses

end Optimization.CanonicalLP
