module

public import PaperLib.Analysis.VonNeumannAlgebra.ProjectionComparison
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.LinearAlgebra.Trace

/-!
# Murray–von Neumann Dimension Functions and Factor Types

Building on `PaperLib.Analysis.VonNeumannAlgebra.ProjectionComparison`, this module develops
projection-centrality, $[0, \infty]$-valued Murray–von Neumann dimension functions, the five factor
types ($\mathrm{I}_n$, $\mathrm{I}_\infty$, $\mathrm{II}_1$, $\mathrm{II}_\infty$, $\mathrm{III}$),
monotonicity, finite cancellation, pairwise disjointness, and Type $\mathrm{I}_n$ and
$\mathrm{I}_\infty$ operator realizations.

## Main declarations

- `StarProjection.IsProjectionCentral`, `StarProjection.IsDimensionFunction`,
  `StarProjection.dimensionRange`, `StarProjection.typeInRange`, `StarProjection.typeIInftyRange`,
  `StarProjection.typeII1Range`, `StarProjection.typeIIInftyRange`, `StarProjection.typeIIIRange`:
  projection-centrality, $[0, \infty]$-valued dimension functions, and canonical factor-type ranges.
- `StarProjection.IsTypeInFactor`, `StarProjection.IsTypeIInftyFactor`,
  `StarProjection.IsTypeII1Factor`, `StarProjection.IsTypeIIInftyFactor`,
  `StarProjection.IsTypeIIIFactor`: the five Murray–von Neumann factor types, with subtraction,
  monotonicity, finite cancellation, and pairwise disjointness.
- `Submodule.extendedDim`, `Matrix.traceDimension`, `Matrix.isTypeInFactor_traceDimension`,
  `lp.rightShift`, `ContinuousLinearMap.isInfiniteProjection_one_lp_two`,
  `ContinuousLinearMap.rangeDimension`,
  `ContinuousLinearMap.isTypeIInftyFactor_rangeDimension_lp_two`: extended subspace dimension, Type
  $\mathrm{I}_n$ and Type $\mathrm{I}_\infty$ operator realizations, and `[Nontrivial]` witnesses.
-/

@[expose] public section

open scoped ENNReal InnerProductSpace

namespace StarProjection

/-! ### Dimension Functions and the Five Murray–von Neumann Factor Types -/

section DimensionFunctionsAndFactorTypes

variable {M : Type*}

/-- A unital multiplicative $*$-type with zero is projection-central if $1_M \ne 0$ and every
central $*$-projection $z \in M$ satisfies $z = 0$ or $z = 1_M$. -/
def IsProjectionCentral (M : Type*) [Mul M] [Star M] [Zero M] [One M] : Prop :=
  (1 : M) ≠ 0 ∧ ∀ z : M, IsCentralStarProjection z → z = 0 ∨ z = 1

/-- Definitional unfolding of `StarProjection.IsProjectionCentral`. -/
lemma isProjectionCentral_def (M : Type*) [Mul M] [Star M] [Zero M] [One M] :
    IsProjectionCentral M =
      ((1 : M) ≠ 0 ∧ ∀ z : M, IsCentralStarProjection z → z = 0 ∨ z = 1) := rfl

/-- Defining equivalence for `StarProjection.IsProjectionCentral`. -/
@[grind =]
lemma isProjectionCentral_iff [Mul M] [Star M] [Zero M] [One M] :
    IsProjectionCentral M ↔ (1 : M) ≠ 0 ∧ ∀ z : M, IsCentralStarProjection z → z = 0 ∨ z = 1 :=
  Iff.rfl

/-- In a projection-central structure, $1 \ne 0$. -/
lemma IsProjectionCentral.one_ne_zero [Mul M] [Star M] [Zero M] [One M]
    (h : IsProjectionCentral M) : (1 : M) ≠ 0 := h.1

/-- Every central $*$-projection in a projection-central structure equals $0$ or $1$. -/
lemma IsProjectionCentral.eq_zero_or_eq_one [Mul M] [Star M] [Zero M] [One M]
    (h : IsProjectionCentral M) {z : M} (hz : IsCentralStarProjection z) : z = 0 ∨ z = 1 := h.2 z hz

/-- A map $D \colon M \to [0, \infty]$ is a Murray–von Neumann dimension function on $M$ if
$D(0) = 0$, $D(p) > 0$ for every nonzero $p \in \mathcal{P}(M)$, $D(p + q) = D(p) + D(q)$ whenever
$p, q \in \mathcal{P}(M)$ satisfy $p q = 0$, $D(p) = D(q)$ whenever $p, q \in \mathcal{P}(M)$
satisfy $p \sim_M q$, and $D(p) < \infty$ for every Murray–von Neumann finite projection
$p \in \mathcal{P}(M)$. -/
def IsDimensionFunction [Add M] [Mul M] [Star M] [Zero M] (D : M → ℝ≥0∞) : Prop :=
  D 0 = 0 ∧
    (∀ p : M, IsStarProjection p → p ≠ 0 → 0 < D p) ∧
    (∀ p q : M, IsStarProjection p → IsStarProjection q → p * q = 0 → D (p + q) = D p + D q) ∧
    (∀ p q : M, IsStarProjection p → IsStarProjection q → MurrayVonNeumannEquiv p q → D p = D q) ∧
    (∀ p : M, IsFiniteProjection p → D p < ⊤)

/-- Definitional unfolding of `StarProjection.IsDimensionFunction`. -/
lemma isDimensionFunction_def [Add M] [Mul M] [Star M] [Zero M] (D : M → ℝ≥0∞) :
    IsDimensionFunction D = (D 0 = 0 ∧
      (∀ p : M, IsStarProjection p → p ≠ 0 → 0 < D p) ∧
      (∀ p q : M, IsStarProjection p → IsStarProjection q → p * q = 0 → D (p + q) = D p + D q) ∧
      (∀ p q : M, IsStarProjection p → IsStarProjection q →
        MurrayVonNeumannEquiv p q → D p = D q) ∧
      (∀ p : M, IsFiniteProjection p → D p < ⊤)) := rfl

/-- Defining equivalence for `StarProjection.IsDimensionFunction`. -/
@[grind =]
lemma isDimensionFunction_iff [Add M] [Mul M] [Star M] [Zero M] {D : M → ℝ≥0∞} :
    IsDimensionFunction D ↔ D 0 = 0 ∧
      (∀ p : M, IsStarProjection p → p ≠ 0 → 0 < D p) ∧
      (∀ p q : M, IsStarProjection p → IsStarProjection q → p * q = 0 → D (p + q) = D p + D q) ∧
      (∀ p q : M, IsStarProjection p → IsStarProjection q →
        MurrayVonNeumannEquiv p q → D p = D q) ∧
      (∀ p : M, IsFiniteProjection p → D p < ⊤) := Iff.rfl

section
variable [Add M] [Mul M] [Star M] [Zero M] {D : M → ℝ≥0∞}

/-- A Murray–von Neumann dimension function vanishes at $0$. -/
lemma IsDimensionFunction.apply_zero (hD : IsDimensionFunction D) : D 0 = 0 := hD.1

/-- A Murray–von Neumann dimension function is strictly positive on nonzero $*$-projections. -/
lemma IsDimensionFunction.pos_of_ne_zero (hD : IsDimensionFunction D) {p : M}
    (hp : IsStarProjection p) (hp0 : p ≠ 0) : 0 < D p := hD.2.1 p hp hp0

/-- Orthogonal additivity $D(p + q) = D(p) + D(q)$ of a Murray–von Neumann dimension function. -/
lemma IsDimensionFunction.map_add_of_mul_eq_zero (hD : IsDimensionFunction D) {p q : M}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : p * q = 0) :
    D (p + q) = D p + D q := hD.2.2.1 p q hp hq hpq

/-- Murray–von Neumann invariance $p \sim q \implies D(p) = D(q)$ of a dimension function. -/
lemma IsDimensionFunction.congr_of_murrayVonNeumannEquiv (hD : IsDimensionFunction D) {p q : M}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (heq : MurrayVonNeumannEquiv p q) :
    D p = D q := hD.2.2.2.1 p q hp hq heq

/-- Every Murray–von Neumann finite projection has finite dimension $D(p) < \infty$. -/
lemma IsDimensionFunction.lt_top_of_isFiniteProjection (hD : IsDimensionFunction D) {p : M}
    (hp : IsFiniteProjection p) : D p < ⊤ := hD.2.2.2.2 p hp

end

/-- Faithfulness characterization: for a $*$-projection $p$, $D(p) = 0$ iff $p = 0$. -/
lemma IsDimensionFunction.eq_zero_iff [Add M] [Mul M] [Star M] [Zero M] {D : M → ℝ≥0∞}
    (hD : IsDimensionFunction D) {p : M} (hp : IsStarProjection p) : D p = 0 ↔ p = 0 :=
  ⟨fun h0 ↦ by by_contra hne; exact (hD.pos_of_ne_zero hp hne).ne' h0,
    fun hp0 ↦ hp0 ▸ hD.apply_zero⟩

/-- The projection dimension range $\mathrm{ran}_{\mathcal{P}}(D) = \{D(p) : p \in \mathcal{P}(M)\}
\subseteq [0, \infty]$. -/
def dimensionRange (M : Type*) [Mul M] [Star M] (D : M → ℝ≥0∞) : Set ℝ≥0∞ :=
  D '' starProjectionSet M

/-- Definitional unfolding of `StarProjection.dimensionRange`. -/
lemma dimensionRange_def (M : Type*) [Mul M] [Star M] (D : M → ℝ≥0∞) :
    dimensionRange M D = D '' starProjectionSet M := rfl

/-- Membership characterization for `StarProjection.dimensionRange`. -/
@[simp, grind =] lemma mem_dimensionRange_iff [Mul M] [Star M] {D : M → ℝ≥0∞} {x : ℝ≥0∞} :
    x ∈ dimensionRange M D ↔ ∃ p : M, IsStarProjection p ∧ D p = x := by simp [dimensionRange_def]

/-- Canonical dimension range $\{0, 1, \dots, n\}$ of a Type $\mathrm{I}_n$ factor. -/
def typeInRange (n : ℕ) : Set ℝ≥0∞ := (fun k : ℕ ↦ (k : ℝ≥0∞)) '' {k : ℕ | k ≤ n}

/-- Definitional unfolding of `StarProjection.typeInRange`. -/
lemma typeInRange_def (n : ℕ) : typeInRange n = (fun k : ℕ ↦ (k : ℝ≥0∞)) '' {k : ℕ | k ≤ n} := rfl

/-- Membership characterization for `StarProjection.typeInRange`. -/
@[simp, grind =] lemma mem_typeInRange_iff {n : ℕ} {x : ℝ≥0∞} :
    x ∈ typeInRange n ↔ ∃ k : ℕ, k ≤ n ∧ (k : ℝ≥0∞) = x := Iff.rfl

/-- Canonical dimension range $\mathbb{N} \cup \{\infty\}$ of a Type $\mathrm{I}_\infty$ factor. -/
def typeIInftyRange : Set ℝ≥0∞ := Set.range (fun k : ℕ ↦ (k : ℝ≥0∞)) ∪ {⊤}

/-- Definitional unfolding of `StarProjection.typeIInftyRange`. -/
lemma typeIInftyRange_def : typeIInftyRange = Set.range (fun k : ℕ ↦ (k : ℝ≥0∞)) ∪ {⊤} := rfl

/-- Membership characterization for `StarProjection.typeIInftyRange`. -/
@[simp, grind =] lemma mem_typeIInftyRange_iff {x : ℝ≥0∞} :
    x ∈ typeIInftyRange ↔ (∃ k : ℕ, (k : ℝ≥0∞) = x) ∨ x = ⊤ := Iff.rfl

/-- Canonical dimension range $[0, 1]$ of a Type $\mathrm{II}_1$ factor. -/
def typeII1Range : Set ℝ≥0∞ := Set.Icc 0 1

/-- Definitional unfolding of `StarProjection.typeII1Range`. -/
lemma typeII1Range_def : typeII1Range = Set.Icc 0 1 := rfl

/-- Membership characterization for `StarProjection.typeII1Range`. -/
@[simp, grind =] lemma mem_typeII1Range_iff {x : ℝ≥0∞} : x ∈ typeII1Range ↔ x ≤ 1 := by
  simp [typeII1Range]

/-- Canonical dimension range $[0, \infty]$ of a Type $\mathrm{II}_\infty$ factor. -/
def typeIIInftyRange : Set ℝ≥0∞ := Set.Icc 0 ⊤

/-- Definitional unfolding of `StarProjection.typeIIInftyRange`. -/
lemma typeIIInftyRange_def : typeIIInftyRange = Set.Icc 0 ⊤ := rfl

/-- Every extended nonnegative real belongs to `typeIIInftyRange`. -/
@[simp] lemma mem_typeIIInftyRange (x : ℝ≥0∞) : x ∈ typeIIInftyRange := by simp [typeIIInftyRange]

/-- Canonical dimension range $\{0, \infty\}$ of a Type $\mathrm{III}$ factor. -/
def typeIIIRange : Set ℝ≥0∞ := {0, ⊤}

/-- Definitional unfolding of `StarProjection.typeIIIRange`. -/
lemma typeIIIRange_def : typeIIIRange = {0, ⊤} := rfl

/-- Membership characterization for `StarProjection.typeIIIRange`. -/
@[simp, grind =] lemma mem_typeIIIRange_iff {x : ℝ≥0∞} : x ∈ typeIIIRange ↔ x = 0 ∨ x = ⊤ := by
  simp [typeIIIRange]

section FactorTypes
variable [Add M] [Mul M] [Star M] [Zero M] [One M]

variable (M) in
/-- A pair $(M, D)$ has Type $\mathrm{I}_n$ ($n \ge 1$) if $M$ is projection-central, $D$ is a
Murray–von Neumann dimension function on $M$, and $\mathrm{ran}_{\mathcal{P}}(D) = \{0, \dots, n\}$.
-/
def IsTypeInFactor (D : M → ℝ≥0∞) (n : ℕ) : Prop :=
  IsProjectionCentral M ∧ IsDimensionFunction D ∧ 1 ≤ n ∧ dimensionRange M D = typeInRange n

/-- Definitional unfolding of `StarProjection.IsTypeInFactor`. -/
lemma isTypeInFactor_def (D : M → ℝ≥0∞) (n : ℕ) :
    IsTypeInFactor M D n = (IsProjectionCentral M ∧ IsDimensionFunction D ∧ 1 ≤ n ∧
      dimensionRange M D = typeInRange n) := rfl

/-- Defining equivalence for `StarProjection.IsTypeInFactor`. -/
@[grind =] lemma isTypeInFactor_iff {D : M → ℝ≥0∞} {n : ℕ} :
    IsTypeInFactor M D n ↔ IsProjectionCentral M ∧ IsDimensionFunction D ∧ 1 ≤ n ∧
      dimensionRange M D = typeInRange n := Iff.rfl

variable (M) in
/-- A pair $(M, D)$ has Type $\mathrm{I}_\infty$ if $M$ is projection-central, $D$ is a Murray–von
Neumann dimension function on $M$, and $\mathrm{ran}_{\mathcal{P}}(D) = \mathbb{N} \cup \{\infty\}$.
-/
def IsTypeIInftyFactor (D : M → ℝ≥0∞) : Prop :=
  IsProjectionCentral M ∧ IsDimensionFunction D ∧ dimensionRange M D = typeIInftyRange

/-- Definitional unfolding of `StarProjection.IsTypeIInftyFactor`. -/
lemma isTypeIInftyFactor_def (D : M → ℝ≥0∞) :
    IsTypeIInftyFactor M D =
      (IsProjectionCentral M ∧ IsDimensionFunction D ∧ dimensionRange M D = typeIInftyRange) := rfl

/-- Defining equivalence for `StarProjection.IsTypeIInftyFactor`. -/
@[grind =] lemma isTypeIInftyFactor_iff {D : M → ℝ≥0∞} :
    IsTypeIInftyFactor M D ↔
      IsProjectionCentral M ∧ IsDimensionFunction D ∧ dimensionRange M D = typeIInftyRange :=
  Iff.rfl

variable (M) in
/-- A pair $(M, D)$ has Type $\mathrm{II}_1$ if $M$ is projection-central and diffuse, $D$ is a
Murray–von Neumann dimension function on $M$, and $\mathrm{ran}_{\mathcal{P}}(D) = [0, 1]$. -/
def IsTypeII1Factor (D : M → ℝ≥0∞) : Prop :=
  IsProjectionCentral M ∧ IsDiffuse M ∧ IsDimensionFunction D ∧ dimensionRange M D = typeII1Range

/-- Definitional unfolding of `StarProjection.IsTypeII1Factor`. -/
lemma isTypeII1Factor_def (D : M → ℝ≥0∞) :
    IsTypeII1Factor M D = (IsProjectionCentral M ∧ IsDiffuse M ∧ IsDimensionFunction D ∧
      dimensionRange M D = typeII1Range) := rfl

/-- Defining equivalence for `StarProjection.IsTypeII1Factor`. -/
@[grind =] lemma isTypeII1Factor_iff {D : M → ℝ≥0∞} :
    IsTypeII1Factor M D ↔ IsProjectionCentral M ∧ IsDiffuse M ∧ IsDimensionFunction D ∧
      dimensionRange M D = typeII1Range := Iff.rfl

variable (M) in
/-- A pair $(M, D)$ has Type $\mathrm{II}_\infty$ if $M$ is projection-central and diffuse, $D$ is
a Murray–von Neumann dimension function on $M$, and $\mathrm{ran}_{\mathcal{P}}(D) = [0, \infty]$.
-/
def IsTypeIIInftyFactor (D : M → ℝ≥0∞) : Prop :=
  IsProjectionCentral M ∧ IsDiffuse M ∧ IsDimensionFunction D ∧
    dimensionRange M D = typeIIInftyRange

/-- Definitional unfolding of `StarProjection.IsTypeIIInftyFactor`. -/
lemma isTypeIIInftyFactor_def (D : M → ℝ≥0∞) :
    IsTypeIIInftyFactor M D = (IsProjectionCentral M ∧ IsDiffuse M ∧ IsDimensionFunction D ∧
      dimensionRange M D = typeIIInftyRange) := rfl

/-- Defining equivalence for `StarProjection.IsTypeIIInftyFactor`. -/
@[grind =] lemma isTypeIIInftyFactor_iff {D : M → ℝ≥0∞} :
    IsTypeIIInftyFactor M D ↔ IsProjectionCentral M ∧ IsDiffuse M ∧ IsDimensionFunction D ∧
      dimensionRange M D = typeIIInftyRange := Iff.rfl

variable (M) in
/-- A pair $(M, D)$ has Type $\mathrm{III}$ if $M$ is projection-central, every nonzero
$*$-projection in $M$ is Murray–von Neumann infinite, $D$ is a Murray–von Neumann dimension function
on $M$, and $\mathrm{ran}_{\mathcal{P}}(D) = \{0, \infty\}$. -/
def IsTypeIIIFactor (D : M → ℝ≥0∞) : Prop :=
  IsProjectionCentral M ∧
    (∀ p : M, IsStarProjection p → p ≠ 0 → IsInfiniteProjection p) ∧
    IsDimensionFunction D ∧
    dimensionRange M D = typeIIIRange

/-- Definitional unfolding of `StarProjection.IsTypeIIIFactor`. -/
lemma isTypeIIIFactor_def (D : M → ℝ≥0∞) :
    IsTypeIIIFactor M D = (IsProjectionCentral M ∧
      (∀ p : M, IsStarProjection p → p ≠ 0 → IsInfiniteProjection p) ∧
      IsDimensionFunction D ∧
      dimensionRange M D = typeIIIRange) := rfl

/-- Defining equivalence for `StarProjection.IsTypeIIIFactor`. -/
@[grind =] lemma isTypeIIIFactor_iff {D : M → ℝ≥0∞} :
    IsTypeIIIFactor M D ↔ IsProjectionCentral M ∧
      (∀ p : M, IsStarProjection p → p ≠ 0 → IsInfiniteProjection p) ∧
      IsDimensionFunction D ∧
      dimensionRange M D = typeIIIRange := Iff.rfl

/-- Every nonzero $*$-projection in a Type $\mathrm{III}$ factor is Murray–von Neumann infinite. -/
lemma IsTypeIIIFactor.isInfiniteProjection_of_ne_zero {D : M → ℝ≥0∞} (h : IsTypeIIIFactor M D)
    {p : M} (hp : IsStarProjection p) (hp0 : p ≠ 0) : IsInfiniteProjection p :=
  h.2.1 p hp hp0

/-- Any projection-central structure admitting a Murray–von Neumann dimension function with range
$\{0, \infty\}$ automatically has every nonzero $*$-projection infinite, and is therefore a
Type $\mathrm{III}$ factor. -/
lemma isTypeIIIFactor_of_dimensionRange_eq {D : M → ℝ≥0∞} (hM : IsProjectionCentral M)
    (hD : IsDimensionFunction D) (hrng : dimensionRange M D = typeIIIRange) :
    IsTypeIIIFactor M D := by
  refine ⟨hM, fun p hp hp0 ↦ ⟨hp, fun hfin ↦ ?_⟩, hD, hrng⟩
  have hmem : D p ∈ dimensionRange M D := mem_dimensionRange_iff.mpr ⟨p, hp, rfl⟩
  rw [hrng, mem_typeIIIRange_iff] at hmem
  exact (hD.lt_top_of_isFiniteProjection hfin).ne
    (hmem.resolve_left (hD.pos_of_ne_zero hp hp0).ne')

end FactorTypes

end DimensionFunctionsAndFactorTypes

/-! ### Dimension Monotonicity, Finite Cancellation, and Pairwise Type Disjointness -/

section MonotonicityAndDisjointness

variable {M : Type*}

section RingCalculus
variable [NonUnitalNonAssocRing M] [StarRing M] {D : M → ℝ≥0∞}

/-- Subtraction formula: if $p, q \in \mathcal{P}(M)$ satisfy $q \le_{\mathrm{proj}} p$, then
$D(p) = D(q) + D(p - q)$. -/
theorem IsDimensionFunction.apply_eq_add_sub (hD : IsDimensionFunction D) {p q : M}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hqp : ProjLe q p) :
    D p = D q + D (p - q) :=
  (congrArg D (add_sub_cancel q p).symm).trans <|
    hD.map_add_of_mul_eq_zero hq (hqp.isStarProjection_sub hq hp) (hqp.mul_sub hq)

/-- Monotonicity along $\le_{\mathrm{proj}}$: $q \le_{\mathrm{proj}} p$ implies $D(q) \le D(p)$. -/
theorem IsDimensionFunction.mono_of_projLe (hD : IsDimensionFunction D) {p q : M}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hqp : ProjLe q p) : D q ≤ D p := by
  rw [hD.apply_eq_add_sub hp hq hqp]; exact le_self_add

/-- Monotonicity along Murray–von Neumann subequivalence $q \precsim_M p$. -/
theorem IsDimensionFunction.mono_of_murrayVonNeumannSubequiv (hD : IsDimensionFunction D) {p q : M}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hqp : MurrayVonNeumannSubequiv q p) :
    D q ≤ D p := by
  rcases murrayVonNeumannSubequiv_iff.mp hqp with ⟨r, hr, hrp, hqr⟩
  exact (hD.congr_of_murrayVonNeumannEquiv hq hr hqr).trans_le (hD.mono_of_projLe hp hr hrp)

/-- Finite cancellation: $q \le_{\mathrm{proj}} p$, $D(p) < \infty$, and $D(q) = D(p)$ imply
$q = p$. -/
theorem IsDimensionFunction.eq_of_projLe_of_eq (hD : IsDimensionFunction D) {p q : M}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hqp : ProjLe q p) (hfin : D p < ⊤)
    (heq : D q = D p) : q = p := by
  have hle : D p + D (p - q) ≤ D p + 0 := by
    rw [add_zero, ← heq, ← hD.apply_eq_add_sub hp hq hqp, heq]
  have h0 : D (p - q) = 0 := nonpos_iff_eq_zero.mp (ENNReal.le_of_add_le_add_left hfin.ne hle)
  exact (sub_eq_zero.mp ((hD.eq_zero_iff (hqp.isStarProjection_sub hq hp)).mp h0)).symm

/-- Every $*$-projection $p \in \mathcal{P}(M)$ with $D(p) < \infty$ is Murray–von Neumann finite.
-/
theorem IsDimensionFunction.isFiniteProjection_of_lt_top (hD : IsDimensionFunction D) {p : M}
    (hp : IsStarProjection p) (hfin : D p < ⊤) : IsFiniteProjection p :=
  isFiniteProjection_iff.mpr ⟨hp, fun _ hq hqp heq ↦
    hD.eq_of_projLe_of_eq hp hq hqp hfin (hD.congr_of_murrayVonNeumannEquiv hp hq heq).symm⟩

/-- A $*$-projection has finite dimension $D(p) < \infty$ if and only if it is Murray–von Neumann
finite. -/
theorem IsDimensionFunction.lt_top_iff_isFiniteProjection (hD : IsDimensionFunction D) {p : M}
    (hp : IsStarProjection p) : D p < ⊤ ↔ IsFiniteProjection p :=
  ⟨hD.isFiniteProjection_of_lt_top hp, hD.lt_top_of_isFiniteProjection⟩

/-- Every Murray–von Neumann infinite projection has dimension $D(p) = \infty$. -/
theorem IsDimensionFunction.eq_top_of_isInfiniteProjection (hD : IsDimensionFunction D) {p : M}
    (hp : IsInfiniteProjection p) : D p = ⊤ :=
  Classical.byContradiction fun hne ↦
    hp.not_isFiniteProjection
      (hD.isFiniteProjection_of_lt_top hp.isStarProjection (lt_top_iff_ne_top.mpr hne))

end RingCalculus

/-- Every $*$-projection has dimension at most $D(1)$. -/
lemma IsDimensionFunction.apply_le_apply_one [NonAssocRing M] [StarRing M] {D : M → ℝ≥0∞}
    (hD : IsDimensionFunction D) {p : M} (hp : IsStarProjection p) : D p ≤ D 1 :=
  hD.mono_of_projLe (.one M) hp (projLe_one_right p)

/-- In a Type $\mathrm{II}_1$ factor $(M, D)$, the unit projection has dimension $D(1) = 1$. -/
lemma IsTypeII1Factor.apply_one_eq_one [NonAssocRing M] [StarRing M] {D : M → ℝ≥0∞}
    (h : IsTypeII1Factor M D) : D 1 = 1 := by
  have h1_mem : D 1 ∈ dimensionRange M D := mem_dimensionRange_iff.mpr ⟨1, .one M, rfl⟩
  rw [h.2.2.2, mem_typeII1Range_iff] at h1_mem
  have hone_in : (1 : ℝ≥0∞) ∈ dimensionRange M D := by rw [h.2.2.2, mem_typeII1Range_iff]
  rcases mem_dimensionRange_iff.mp hone_in with ⟨p, hp, hp1⟩
  exact le_antisymm h1_mem (hp1 ▸ h.2.2.1.apply_le_apply_one hp)

/-- In a Type $\mathrm{III}$ factor $(M, D)$, every nonzero $*$-projection has dimension $\infty$.
-/
lemma IsTypeIIIFactor.apply_eq_top_of_ne_zero [Add M] [Mul M] [Star M] [Zero M] [One M]
    {D : M → ℝ≥0∞} (h : IsTypeIIIFactor M D) {p : M} (hp : IsStarProjection p) (hp0 : p ≠ 0) :
    D p = ⊤ := by
  have hmem : D p ∈ dimensionRange M D := mem_dimensionRange_iff.mpr ⟨p, hp, rfl⟩
  rw [h.2.2.2, mem_typeIIIRange_iff] at hmem
  exact hmem.resolve_left (h.2.2.1.pos_of_ne_zero hp hp0).ne'

/-- Injectivity of the canonical Type $\mathrm{I}_n$ range family $n \mapsto \{0, \dots, n\}$. -/
theorem typeInRange_injective : Function.Injective typeInRange := by
  intro m n hmn
  have hmem (k l : ℕ) : (k : ℝ≥0∞) ∈ typeInRange l ↔ k ≤ l :=
    ⟨fun ⟨j, hj, hjk⟩ ↦ Nat.cast_injective hjk ▸ hj, fun hk ↦ ⟨k, hk, rfl⟩⟩
  exact le_antisymm ((hmem m n).mp (hmn ▸ (hmem m m).mpr le_rfl))
    ((hmem n m).mp (hmn.symm ▸ (hmem n n).mpr le_rfl))

section IntrinsicInvariants
variable [NonAssocRing M] [StarRing M] {D : M → ℝ≥0∞}

/-- In a Type $\mathrm{I}_n$ factor $(M, D)$, the unit projection has dimension $D(1) = n$. -/
lemma IsTypeInFactor.apply_one_eq {n : ℕ} (h : IsTypeInFactor M D n) : D 1 = n := by
  have h1_mem : D 1 ∈ dimensionRange M D := mem_dimensionRange_iff.mpr ⟨1, .one M, rfl⟩
  rw [h.2.2.2, mem_typeInRange_iff] at h1_mem
  rcases h1_mem with ⟨k, hkn, hk⟩
  have hn_in : (n : ℝ≥0∞) ∈ dimensionRange M D := by
    rw [h.2.2.2, mem_typeInRange_iff]; exact ⟨n, le_rfl, rfl⟩
  rcases mem_dimensionRange_iff.mp hn_in with ⟨p, hp, hpn⟩
  exact le_antisymm (hk ▸ Nat.cast_le.mpr hkn) (hpn ▸ h.2.1.apply_le_apply_one hp)

/-- Every Type $\mathrm{I}_n$ factor is projection-finite. -/
theorem IsTypeInFactor.isProjectionFinite {n : ℕ} (h : IsTypeInFactor M D n) :
    IsProjectionFinite M :=
  h.2.1.isFiniteProjection_of_lt_top (.one M) (h.apply_one_eq ▸ ENNReal.natCast_lt_top n)

/-- Every Type $\mathrm{I}_n$ factor admits a minimal $*$-projection (realized at dimension $1$). -/
theorem IsTypeInFactor.exists_isMinimalProjection {n : ℕ} (h : IsTypeInFactor M D n) :
    ∃ p : M, IsMinimalProjection p := by
  have h1_in : (1 : ℝ≥0∞) ∈ dimensionRange M D := by
    rw [h.2.2.2, mem_typeInRange_iff]; exact ⟨1, h.2.2.1, Nat.cast_one⟩
  rcases mem_dimensionRange_iff.mp h1_in with ⟨p, hp, hp1⟩
  refine ⟨p, ?_, hp, fun q hq hqp ↦ ?_⟩
  · intro hp0; rw [hp0, h.2.1.apply_zero] at hp1; exact zero_ne_one hp1
  · have hq_mem : D q ∈ dimensionRange M D := mem_dimensionRange_iff.mpr ⟨q, hq, rfl⟩
    rw [h.2.2.2, mem_typeInRange_iff] at hq_mem
    rcases hq_mem with ⟨k, _, hkq⟩
    have hle : D q ≤ 1 := hp1 ▸ h.2.1.mono_of_projLe hp hq hqp
    rw [← hkq] at hle
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by exact_mod_cast hle) with rfl | rfl
    · exact Or.inl ((h.2.1.eq_zero_iff hq).mp (hkq.symm.trans Nat.cast_zero))
    · exact Or.inr (h.2.1.eq_of_projLe_of_eq hp hq hqp (hp1 ▸ ENNReal.one_lt_top)
        (hkq.symm.trans (Nat.cast_one.trans hp1.symm)))

/-- No Type $\mathrm{I}_n$ factor is diffuse. -/
theorem IsTypeInFactor.not_isDiffuse {n : ℕ} (h : IsTypeInFactor M D n) : ¬ IsDiffuse M := by
  rcases h.exists_isMinimalProjection with ⟨p, hp⟩
  exact not_isDiffuse_of_isMinimalProjection hp

/-- Every Type $\mathrm{I}_\infty$ factor admits a minimal $*$-projection (at dimension $1$). -/
theorem IsTypeIInftyFactor.exists_isMinimalProjection (h : IsTypeIInftyFactor M D) :
    ∃ p : M, IsMinimalProjection p := by
  have h1_in : (1 : ℝ≥0∞) ∈ dimensionRange M D := by
    rw [h.2.2, mem_typeIInftyRange_iff]; exact Or.inl ⟨1, Nat.cast_one⟩
  rcases mem_dimensionRange_iff.mp h1_in with ⟨p, hp, hp1⟩
  refine ⟨p, ?_, hp, fun q hq hqp ↦ ?_⟩
  · intro hp0; rw [hp0, h.2.1.apply_zero] at hp1; exact zero_ne_one hp1
  · have hle : D q ≤ 1 := hp1 ▸ h.2.1.mono_of_projLe hp hq hqp
    have hq_mem : D q ∈ dimensionRange M D := mem_dimensionRange_iff.mpr ⟨q, hq, rfl⟩
    rw [h.2.2, mem_typeIInftyRange_iff] at hq_mem
    rcases hq_mem with ⟨k, hkq⟩ | htop
    · rw [← hkq] at hle
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by exact_mod_cast hle) with rfl | rfl
      · exact Or.inl ((h.2.1.eq_zero_iff hq).mp (hkq.symm.trans Nat.cast_zero))
      · exact Or.inr (h.2.1.eq_of_projLe_of_eq hp hq hqp (hp1 ▸ ENNReal.one_lt_top)
          (hkq.symm.trans (Nat.cast_one.trans hp1.symm)))
    · exact absurd (htop ▸ hle) (not_le_of_gt ENNReal.one_lt_top)

/-- No Type $\mathrm{I}_\infty$ factor is diffuse. -/
theorem IsTypeIInftyFactor.not_isDiffuse (h : IsTypeIInftyFactor M D) : ¬ IsDiffuse M := by
  rcases h.exists_isMinimalProjection with ⟨p, hp⟩
  exact not_isDiffuse_of_isMinimalProjection hp

/-- Every Type $\mathrm{I}_\infty$ factor admits a nonzero finite projection. -/
theorem IsTypeIInftyFactor.exists_isFiniteProjection_ne_zero (h : IsTypeIInftyFactor M D) :
    ∃ p : M, IsFiniteProjection p ∧ p ≠ 0 := by
  have h1_in : (1 : ℝ≥0∞) ∈ dimensionRange M D := by
    rw [h.2.2, mem_typeIInftyRange_iff]; exact Or.inl ⟨1, Nat.cast_one⟩
  rcases mem_dimensionRange_iff.mp h1_in with ⟨p, hp, hp1⟩
  refine ⟨p, h.2.1.isFiniteProjection_of_lt_top hp (hp1 ▸ ENNReal.one_lt_top), fun hp0 ↦ ?_⟩
  rw [hp0, h.2.1.apply_zero] at hp1; exact zero_ne_one hp1

/-- No Type $\mathrm{I}_\infty$ factor is projection-finite. -/
theorem IsTypeIInftyFactor.not_isProjectionFinite (h : IsTypeIInftyFactor M D) :
    ¬ IsProjectionFinite M := by
  intro hfin
  have htop_in : (⊤ : ℝ≥0∞) ∈ dimensionRange M D := by
    rw [h.2.2, mem_typeIInftyRange_iff]; exact Or.inr rfl
  rcases mem_dimensionRange_iff.mp htop_in with ⟨p, hp, hptop⟩
  have h1top : D 1 = ⊤ := top_unique (hptop ▸ h.2.1.apply_le_apply_one hp)
  exact (h.2.1.lt_top_of_isFiniteProjection hfin).ne h1top

/-- Every Type $\mathrm{II}_1$ factor is projection-finite. -/
theorem IsTypeII1Factor.isProjectionFinite (h : IsTypeII1Factor M D) : IsProjectionFinite M :=
  h.2.2.1.isFiniteProjection_of_lt_top (.one M) (h.apply_one_eq_one ▸ ENNReal.one_lt_top)

/-- Every Type $\mathrm{II}_\infty$ factor admits a nonzero finite projection. -/
theorem IsTypeIIInftyFactor.exists_isFiniteProjection_ne_zero (h : IsTypeIIInftyFactor M D) :
    ∃ p : M, IsFiniteProjection p ∧ p ≠ 0 := by
  have h1_in : (1 : ℝ≥0∞) ∈ dimensionRange M D := by
    rw [h.2.2.2]; exact mem_typeIIInftyRange 1
  rcases mem_dimensionRange_iff.mp h1_in with ⟨p, hp, hp1⟩
  refine ⟨p, h.2.2.1.isFiniteProjection_of_lt_top hp (hp1 ▸ ENNReal.one_lt_top), fun hp0 ↦ ?_⟩
  rw [hp0, h.2.2.1.apply_zero] at hp1; exact zero_ne_one hp1

/-- No Type $\mathrm{II}_\infty$ factor is projection-finite. -/
theorem IsTypeIIInftyFactor.not_isProjectionFinite (h : IsTypeIIInftyFactor M D) :
    ¬ IsProjectionFinite M := by
  intro hfin
  have htop_in : (⊤ : ℝ≥0∞) ∈ dimensionRange M D := by
    rw [h.2.2.2]; exact mem_typeIIInftyRange ⊤
  rcases mem_dimensionRange_iff.mp htop_in with ⟨p, hp, hptop⟩
  have h1top : D 1 = ⊤ := top_unique (hptop ▸ h.2.2.1.apply_le_apply_one hp)
  exact (h.2.2.1.lt_top_of_isFiniteProjection hfin).ne h1top

/-- No Type $\mathrm{III}$ factor is projection-finite. -/
theorem IsTypeIIIFactor.not_isProjectionFinite (h : IsTypeIIIFactor M D) :
    ¬ IsProjectionFinite M :=
  (h.isInfiniteProjection_of_ne_zero (.one M) h.1.one_ne_zero).not_isFiniteProjection

end IntrinsicInvariants

section Disjointness

/-- Uniqueness of the Type $\mathrm{I}_n$ index for a given dimension function: Type $\mathrm{I}_m$
and Type $\mathrm{I}_n$ imply $m = n$. -/
theorem IsTypeInFactor.eq_of_isTypeInFactor [Add M] [Mul M] [Star M] [Zero M] [One M]
    {D : M → ℝ≥0∞} {m n : ℕ} (hm : IsTypeInFactor M D m) (hn : IsTypeInFactor M D n) : m = n :=
  typeInRange_injective (hm.2.2.2.symm.trans hn.2.2.2)

section PairwiseDisjointness
variable [NonAssocRing M] [StarRing M] {D₁ D₂ : M → ℝ≥0∞}

/-- A Type $\mathrm{I}_n$ factor is not of Type $\mathrm{I}_\infty$ (for any dimension functions).
-/
theorem IsTypeInFactor.not_isTypeIInftyFactor {n : ℕ} (h : IsTypeInFactor M D₁ n) :
    ¬ IsTypeIInftyFactor M D₂ := fun h' ↦
  h'.not_isProjectionFinite h.isProjectionFinite

/-- A Type $\mathrm{I}_n$ factor is not of Type $\mathrm{II}_1$ (for any dimension functions). -/
theorem IsTypeInFactor.not_isTypeII1Factor {n : ℕ} (h : IsTypeInFactor M D₁ n) :
    ¬ IsTypeII1Factor M D₂ := fun h' ↦
  h.not_isDiffuse h'.2.1

/-- A Type $\mathrm{I}_n$ factor is not of Type $\mathrm{II}_\infty$ (for any dimension functions).
-/
theorem IsTypeInFactor.not_isTypeIIInftyFactor {n : ℕ} (h : IsTypeInFactor M D₁ n) :
    ¬ IsTypeIIInftyFactor M D₂ := fun h' ↦
  h.not_isDiffuse h'.2.1

/-- A Type $\mathrm{I}_n$ factor is not of Type $\mathrm{III}$ (for any dimension functions). -/
theorem IsTypeInFactor.not_isTypeIIIFactor {n : ℕ} (h : IsTypeInFactor M D₁ n) :
    ¬ IsTypeIIIFactor M D₂ := fun h' ↦
  h'.not_isProjectionFinite h.isProjectionFinite

/-- A Type $\mathrm{I}_\infty$ factor is not of Type $\mathrm{II}_1$ (for any dimension functions).
-/
theorem IsTypeIInftyFactor.not_isTypeII1Factor (h : IsTypeIInftyFactor M D₁) :
    ¬ IsTypeII1Factor M D₂ := fun h' ↦
  h.not_isDiffuse h'.2.1

/-- A Type $\mathrm{I}_\infty$ factor is not of Type $\mathrm{II}_\infty$ (for any dimension
functions). -/
theorem IsTypeIInftyFactor.not_isTypeIIInftyFactor (h : IsTypeIInftyFactor M D₁) :
    ¬ IsTypeIIInftyFactor M D₂ := fun h' ↦
  h.not_isDiffuse h'.2.1

/-- A Type $\mathrm{I}_\infty$ factor is not of Type $\mathrm{III}$ (for any dimension functions).
-/
theorem IsTypeIInftyFactor.not_isTypeIIIFactor (h : IsTypeIInftyFactor M D₁) :
    ¬ IsTypeIIIFactor M D₂ := fun h' ↦ by
  rcases h.exists_isFiniteProjection_ne_zero with ⟨p, hpfin, hp0⟩
  exact (h'.isInfiniteProjection_of_ne_zero hpfin.isStarProjection hp0).not_isFiniteProjection hpfin

/-- A Type $\mathrm{II}_1$ factor is not of Type $\mathrm{II}_\infty$ (for any dimension
functions). -/
theorem IsTypeII1Factor.not_isTypeIIInftyFactor (h : IsTypeII1Factor M D₁) :
    ¬ IsTypeIIInftyFactor M D₂ := fun h' ↦
  h'.not_isProjectionFinite h.isProjectionFinite

/-- A Type $\mathrm{II}_1$ factor is not of Type $\mathrm{III}$ (for any dimension functions). -/
theorem IsTypeII1Factor.not_isTypeIIIFactor (h : IsTypeII1Factor M D₁) :
    ¬ IsTypeIIIFactor M D₂ := fun h' ↦
  h'.not_isProjectionFinite h.isProjectionFinite

/-- A Type $\mathrm{II}_\infty$ factor is not of Type $\mathrm{III}$ (for any dimension
functions). -/
theorem IsTypeIIInftyFactor.not_isTypeIIIFactor (h : IsTypeIIInftyFactor M D₁) :
    ¬ IsTypeIIIFactor M D₂ := fun h' ↦ by
  rcases h.exists_isFiniteProjection_ne_zero with ⟨p, hpfin, hp0⟩
  exact (h'.isInfiniteProjection_of_ne_zero hpfin.isStarProjection hp0).not_isFiniteProjection hpfin

end PairwiseDisjointness

end Disjointness

end MonotonicityAndDisjointness

end StarProjection

/-! ### Extended Subspace Dimension -/

namespace Submodule

/-- Extended-real dimension $\dim_{\mathbb{K}}(U) \in \mathbb{N} \cup \{\infty\}$ of a submodule
$U$ over a division ring $\mathbb{K}$, equal to `Module.finrank 𝕜 U` when finite and $\top$
otherwise. -/
noncomputable def extendedDim (𝕜 : Type*) {H : Type*} [DivisionRing 𝕜] [AddCommGroup H]
    [Module 𝕜 H] (U : Submodule 𝕜 H) : ℝ≥0∞ := by
  classical exact if Module.Finite 𝕜 U then (Module.finrank 𝕜 U : ℝ≥0∞) else ⊤

/-- For a finite-dimensional submodule $U$, `extendedDim 𝕜 U` equals `Module.finrank 𝕜 U`. -/
lemma extendedDim_of_finite (𝕜 : Type*) {H : Type*} [DivisionRing 𝕜] [AddCommGroup H]
    [Module 𝕜 H] (U : Submodule 𝕜 H) [Module.Finite 𝕜 U] :
    extendedDim 𝕜 U = (Module.finrank 𝕜 U : ℝ≥0∞) := by
  classical simp [extendedDim, ‹Module.Finite 𝕜 U›]

/-- For an infinite-dimensional submodule $U$, `extendedDim 𝕜 U` equals $\infty$. -/
lemma extendedDim_of_not_finite (𝕜 : Type*) {H : Type*} [DivisionRing 𝕜] [AddCommGroup H]
    [Module 𝕜 H] {U : Submodule 𝕜 H} (hU : ¬ Module.Finite 𝕜 U) : extendedDim 𝕜 U = ⊤ := by
  classical simp [extendedDim, hU]

/-- The trivial submodule `⊥` has extended dimension $0$. -/
@[simp, grind =] lemma extendedDim_bot (𝕜 H : Type*) [DivisionRing 𝕜] [AddCommGroup H]
    [Module 𝕜 H] :
    extendedDim 𝕜 (⊥ : Submodule 𝕜 H) = 0 := by simp [extendedDim_of_finite]

/-- Linearly isomorphic submodules have the same extended dimension. -/
lemma extendedDim_congr {𝕜 H₁ H₂ : Type*} [DivisionRing 𝕜] [AddCommGroup H₁] [Module 𝕜 H₁]
    [AddCommGroup H₂] [Module 𝕜 H₂] {U : Submodule 𝕜 H₁} {V : Submodule 𝕜 H₂} (e : U ≃ₗ[𝕜] V) :
    extendedDim 𝕜 U = extendedDim 𝕜 V := by
  classical
  by_cases hU : Module.Finite 𝕜 U
  · simp [extendedDim, hU, Module.Finite.equiv e, e.finrank_eq]
  · simp [extendedDim, hU, show ¬ Module.Finite 𝕜 V from fun h ↦ hU (Module.Finite.equiv e.symm)]

/-- A linear equivalence $W \simeq_{\mathbb{K}} U \times V$ implies
`extendedDim 𝕜 W = extendedDim 𝕜 U + extendedDim 𝕜 V`. -/
lemma extendedDim_prod_congr {𝕜 H : Type*} [DivisionRing 𝕜] [AddCommGroup H] [Module 𝕜 H]
    {W U V : Submodule 𝕜 H} (e : W ≃ₗ[𝕜] U × V) :
    extendedDim 𝕜 W = extendedDim 𝕜 U + extendedDim 𝕜 V := by
  classical
  by_cases hU : Module.Finite 𝕜 U
  · by_cases hV : Module.Finite 𝕜 V
    · simp [extendedDim, Module.Finite.equiv e.symm, hU, hV, e.finrank_eq, Module.finrank_prod]
    · have hW : ¬ Module.Finite 𝕜 W := fun _ ↦ hV <|
        Module.Finite.of_surjective (LinearMap.snd 𝕜 U V ∘ₗ e.toLinearMap)
          (Prod.snd_surjective.comp e.surjective)
      simp [extendedDim, hW, hV]
  · have hW : ¬ Module.Finite 𝕜 W := fun _ ↦ hU <|
      Module.Finite.of_surjective (LinearMap.fst 𝕜 U V ∘ₗ e.toLinearMap)
        (Prod.fst_surjective.comp e.surjective)
    simp [extendedDim, hW, hU]

end Submodule

/-! ### Matrix Algebra Type $\mathrm{I}_n$ Realization and Non-Vacuity Witnesses -/

namespace Matrix

open StarProjection

/-- For every nonzero dimension $n \ge 1$, the complex matrix algebra $M_n(\mathbb{C})$ is
projection-central. -/
theorem isProjectionCentral (n : ℕ) [NeZero n] :
    IsProjectionCentral (Matrix (Fin n) (Fin n) ℂ) := by
  let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  refine ⟨fun h10 ↦ one_ne_zero (by
      simpa only [Matrix.one_apply_eq, Matrix.zero_apply] using congrFun (congrFun h10 i0) i0),
    fun z hz ↦ ?_⟩
  have hoff (i j : Fin n) (hij : i ≠ j) : z i j = 0 := by
    simpa [Matrix.mul_apply, Matrix.single_apply, hij, hij.symm] using
      congrFun (congrFun (hz.mul_comm (Matrix.single i i (1 : ℂ))) i) j
  have hdiag (i : Fin n) : z i i = z i0 i0 := by
    simpa [Matrix.mul_apply, Matrix.single_apply] using
      congrFun (congrFun (hz.mul_comm (Matrix.single i0 i (1 : ℂ))) i0) i
  have hidem : z i0 i0 * z i0 i0 = z i0 i0 := by
    have hsq := congrFun (congrFun hz.isStarProjection.isIdempotentElem.eq i0) i0
    rwa [Matrix.mul_apply, Finset.sum_eq_single i0 (fun b _ hb ↦ by simp [hoff i0 b hb.symm])
      (by simp)] at hsq
  rcases mul_eq_zero.mp (by linear_combination hidem : z i0 i0 * (z i0 i0 - 1) = 0) with hz0 | hz1
  · left; ext i j
    by_cases hij : i = j
    · rw [hij, hdiag j, hz0, Matrix.zero_apply]
    · rw [hoff i j hij, Matrix.zero_apply]
  · right; ext i j
    by_cases hij : i = j
    · rw [hij, hdiag j, sub_eq_zero.mp hz1, Matrix.one_apply_eq]
    · rw [hoff i j hij, Matrix.one_apply_ne hij]

/-- The matrix trace dimension function
$D(A) = \mathrm{ENNReal.ofReal}(\mathrm{Re}\,\mathrm{tr}\,A)$ on $M_n(\mathbb{C})$. -/
noncomputable def traceDimension {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (Matrix.trace A).re

/-- Definitional unfolding of `Matrix.traceDimension`. -/
lemma traceDimension_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    traceDimension A = ENNReal.ofReal (Matrix.trace A).re := rfl

/-- The zero matrix has trace dimension $0$. -/
@[simp, grind =] lemma traceDimension_zero (n : ℕ) :
    traceDimension (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by simp [traceDimension]

/-- The identity matrix $I_n$ has trace dimension $n$. -/
@[simp, grind =] lemma traceDimension_one (n : ℕ) :
    traceDimension (1 : Matrix (Fin n) (Fin n) ℂ) = n := by simp [traceDimension]

private lemma trace_eq_finrank_range_of_isIdempotentElem {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsIdempotentElem A) :
    A.trace = (Module.finrank ℂ (LinearMap.range A.toLin') : ℂ) := by
  have he : IsIdempotentElem A.toLin' := hA.map (Matrix.toLinAlgEquiv' : _ ≃ₐ[ℂ] _)
  rw [← Matrix.trace_toLin'_eq,
    LinearMap.IsProj.trace (LinearMap.IsIdempotentElem.isProj_range A.toLin' he)]

/-- For an idempotent matrix $A \in M_n(\mathbb{C})$, `traceDimension A` equals the complex rank of
$A$. -/
lemma traceDimension_of_isIdempotentElem {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsIdempotentElem A) :
    traceDimension A = (Module.finrank ℂ (LinearMap.range A.toLin') : ℝ≥0∞) := by
  simp [traceDimension, trace_eq_finrank_range_of_isIdempotentElem hA]

/-- For every $*$-projection $p \in M_n(\mathbb{C})$, its trace dimension equals the complex vector
space rank $\dim_{\mathbb{C}}(\mathrm{ran}\,p) \in \{0, \dots, n\}$. -/
theorem traceDimension_of_isStarProjection {n : ℕ} {p : Matrix (Fin n) (Fin n) ℂ}
    (hp : IsStarProjection p) :
    traceDimension p = (Module.finrank ℂ (LinearMap.range (Matrix.toLin' p)) : ℝ≥0∞) :=
  traceDimension_of_isIdempotentElem hp.isIdempotentElem

/-- The matrix trace map `Matrix.traceDimension` is a Murray–von Neumann dimension function on
$M_n(\mathbb{C})$. -/
theorem isDimensionFunction_traceDimension (n : ℕ) :
    IsDimensionFunction (traceDimension (n := n)) := by
  refine ⟨traceDimension_zero n, fun p hp hp0 ↦ ?_, fun p q hp hq hpq ↦ ?_,
    fun p q _ _ heq ↦ ?_, fun _ _ ↦ ENNReal.ofReal_lt_top⟩
  · rw [traceDimension_of_isStarProjection hp, Nat.cast_pos, Module.finrank_pos_iff,
      Submodule.nontrivial_iff_ne_bot, ne_eq, LinearMap.range_eq_bot]
    exact fun h ↦ hp0 (Matrix.toLin'.injective (h.trans (map_zero _).symm))
  · have hpq_proj : IsStarProjection (p + q) := hp.add hq hpq
    have htr : (p + q).trace = p.trace + q.trace := Matrix.trace_add p q
    rw [trace_eq_finrank_range_of_isIdempotentElem hpq_proj.isIdempotentElem,
      trace_eq_finrank_range_of_isIdempotentElem hp.isIdempotentElem,
      trace_eq_finrank_range_of_isIdempotentElem hq.isIdempotentElem, ← Nat.cast_add] at htr
    rw [traceDimension_of_isStarProjection hpq_proj, traceDimension_of_isStarProjection hp,
      traceDimension_of_isStarProjection hq, ← Nat.cast_add, Nat.cast_injective htr]
  · rcases murrayVonNeumannEquiv_iff.mp heq with ⟨v, hv1, hv2⟩
    have htr : p.trace = q.trace := by rw [← hv1, Matrix.trace_mul_comm, hv2]
    simp [traceDimension, htr]

/-- For every integer $n \ge 1$, the complex matrix algebra $M_n(\mathbb{C})$ equipped with
`Matrix.traceDimension` is a Type $\mathrm{I}_n$ factor. -/
theorem isTypeInFactor_traceDimension (n : ℕ) [NeZero n] :
    IsTypeInFactor (Matrix (Fin n) (Fin n) ℂ) traceDimension n := by
  refine ⟨isProjectionCentral n, isDimensionFunction_traceDimension n,
    Nat.one_le_iff_ne_zero.mpr (NeZero.ne n), ?_⟩
  ext x
  rw [mem_dimensionRange_iff, mem_typeInRange_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨Module.finrank ℂ (LinearMap.range p.toLin'),
      (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℂ),
      (traceDimension_of_isStarProjection hp).symm⟩
  · rintro ⟨k, hk, rfl⟩
    by_cases hkn : k = n
    · subst hkn; exact ⟨1, .one _, traceDimension_one k⟩
    · let k0 : Fin n := ⟨k, lt_of_le_of_ne hk hkn⟩
      let P : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i : Fin n ↦ if i < k0 then 1 else 0
      have hP : IsStarProjection P :=
        ⟨by rw [IsIdempotentElem, Matrix.diagonal_mul_diagonal]
            congr 1; ext i; by_cases hi : i < k0 <;> simp [hi],
          by rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
             congr 1; ext i; by_cases hi : i < k0 <;> simp [hi]⟩
      have htr : P.trace = (k : ℂ) := by
        rw [Matrix.trace_diagonal, Finset.sum_boole,
          show (Finset.univ.filter (· < k0)) = Finset.Iio k0 by ext; simp, Fin.card_Iio]
      exact ⟨P, hP, by simp [traceDimension, htr]⟩

/-- Explicit `1 ≤ n` formulation of `Matrix.isTypeInFactor_traceDimension`. -/
theorem isTypeInFactor_traceDimension_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    IsTypeInFactor (Matrix (Fin n) (Fin n) ℂ) traceDimension n := by
  have : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
  exact isTypeInFactor_traceDimension n

/-- Every complex matrix algebra $M_n(\mathbb{C})$ is projection-finite. -/
theorem isProjectionFinite (n : ℕ) : IsProjectionFinite (Matrix (Fin n) (Fin n) ℂ) := by
  rw [isProjectionFinite_iff]
  exact (isDimensionFunction_traceDimension n).isFiniteProjection_of_lt_top (.one _) (by simp)

/-! #### Concrete $M_2(\mathbb{C})$ Matrix Units and Non-Vacuity Witnesses -/

/-- The rank-one matrix unit $E_{11}$ (`Matrix.single 0 0 1`) in $M_2(\mathbb{C})$. -/
def projE11 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1

/-- The rank-one matrix unit $E_{22}$ (`Matrix.single 1 1 1`) in $M_2(\mathbb{C})$. -/
def projE22 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 1 1

/-- The off-diagonal matrix unit $E_{21}$ (`Matrix.single 1 0 1`) in $M_2(\mathbb{C})$. -/
def unitE21 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1

/-- Definitional unfolding of `Matrix.projE11`. -/
lemma projE11_def : projE11 = Matrix.single 0 0 1 := rfl

/-- Definitional unfolding of `Matrix.projE22`. -/
lemma projE22_def : projE22 = Matrix.single 1 1 1 := rfl

/-- Definitional unfolding of `Matrix.unitE21`. -/
lemma unitE21_def : unitE21 = Matrix.single 1 0 1 := rfl

/-- The matrix unit `projE11` is a $*$-projection in $M_2(\mathbb{C})$. -/
@[simp] lemma isStarProjection_projE11 : IsStarProjection projE11 :=
  ⟨by simp [IsIdempotentElem, projE11], by
    rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, projE11, Matrix.conjTranspose_single,
      star_one]⟩

/-- The matrix unit `projE22` is a $*$-projection in $M_2(\mathbb{C})$. -/
@[simp] lemma isStarProjection_projE22 : IsStarProjection projE22 :=
  ⟨by simp [IsIdempotentElem, projE22], by
    rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, projE22, Matrix.conjTranspose_single,
      star_one]⟩

/-- The matrix unit `projE11` is nonzero. -/
@[simp] lemma projE11_ne_zero : projE11 ≠ 0 := fun h ↦ by
  simpa [projE11] using congrFun (congrFun h 0) 0

/-- The matrix unit `unitE21` is nonzero. -/
@[simp] lemma unitE21_ne_zero : unitE21 ≠ 0 := fun h ↦ by
  simpa [unitE21] using congrFun (congrFun h 1) 0

/-- `projE11` and `projE22` are Murray–von Neumann equivalent in $M_2(\mathbb{C})$. -/
lemma murrayVonNeumannEquiv_projE11_projE22 : MurrayVonNeumannEquiv projE11 projE22 := by
  rw [murrayVonNeumannEquiv_iff]
  refine ⟨unitE21, ?_, ?_⟩ <;>
    rw [Matrix.star_eq_conjTranspose, unitE21, Matrix.conjTranspose_single, star_one,
      Matrix.single_mul_single_same, mul_one] <;> rfl

/-- `projE11` has trace dimension $1$. -/
@[simp, grind =] lemma traceDimension_projE11 : traceDimension projE11 = 1 := by
  simp [traceDimension, projE11, Matrix.trace]

/-- Positive witness for `IsFiniteProjection` on $M_2(\mathbb{C})$. -/
theorem isFiniteProjection_projE11 : IsFiniteProjection projE11 :=
  (isDimensionFunction_traceDimension 2).isFiniteProjection_of_lt_top isStarProjection_projE11
    (by simp)

/-- Negative witness for `IsFiniteProjection` on $M_2(\mathbb{C})$. -/
theorem not_isFiniteProjection_unitE21 : ¬ IsFiniteProjection unitE21 := by
  intro h
  have hsq : unitE21 * unitE21 = 0 := by rw [unitE21, Matrix.single_mul_single_of_ne]; decide
  exact unitE21_ne_zero (h.isStarProjection.isIdempotentElem.eq.symm.trans hsq)

/-- Positive witness for `IsMinimalProjection` on $M_2(\mathbb{C})$. -/
theorem isMinimalProjection_projE11 : IsMinimalProjection projE11 := by
  rw [isMinimalProjection_iff]
  refine ⟨projE11_ne_zero, isStarProjection_projE11, fun q hq hqp ↦ ?_⟩
  have hle := (isDimensionFunction_traceDimension 2).mono_of_projLe
    isStarProjection_projE11 hq hqp
  rw [traceDimension_projE11, traceDimension_of_isStarProjection hq] at hle
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by exact_mod_cast hle) with h0 | h1
  · left
    exact ((isDimensionFunction_traceDimension 2).eq_zero_iff hq).mp
      (by rw [traceDimension_of_isStarProjection hq, h0, Nat.cast_zero])
  · right
    exact (isDimensionFunction_traceDimension 2).eq_of_projLe_of_eq
      isStarProjection_projE11 hq hqp (by simp)
      (by rw [traceDimension_of_isStarProjection hq, h1, Nat.cast_one, traceDimension_projE11])

/-- Negative witness for `IsMinimalProjection` on $M_2(\mathbb{C})$: the identity $I_2$ is a
nonzero $*$-projection that is not minimal. -/
theorem not_isMinimalProjection_one_fin_two :
    ¬ IsMinimalProjection (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro h
  rcases h.eq_zero_or_eq_of_projLe isStarProjection_projE11 (projLe_one_right _) with h0 | h1
  · exact projE11_ne_zero h0
  · have h11 := congrFun (congrFun h1 1) 1; simp [projE11] at h11

/-- Positive witness for `IsAbelianProjection` on $M_2(\mathbb{C})$. -/
theorem isAbelianProjection_projE11 : IsAbelianProjection projE11 := by
  rw [isAbelianProjection_iff]
  refine ⟨isStarProjection_projE11, fun x y ↦ ?_⟩
  have hcorner : ∀ a : Matrix (Fin 2) (Fin 2) ℂ, projE11 * a * projE11 = a 0 0 • projE11 :=
    fun a ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [projE11, Matrix.mul_apply]
  rw [hcorner x, hcorner y, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (x 0 0) (y 0 0)]

private lemma projE11_mul_unitE21 : projE11 * unitE21 = 0 := by
  rw [projE11, unitE21, Matrix.single_mul_single_of_ne]; decide

private lemma unitE21_mul_projE11 : unitE21 * projE11 = unitE21 := by
  simp [projE11, unitE21]

/-- Negative witness for `IsAbelianProjection` on $M_2(\mathbb{C})$. -/
theorem not_isAbelianProjection_one_fin_two :
    ¬ IsAbelianProjection (1 : Matrix (Fin 2) (Fin 2) ℂ) := fun h ↦
  unitE21_ne_zero <| by
    simpa only [one_mul, mul_one, projE11_mul_unitE21, unitE21_mul_projE11] using
      (h.corner_mul_comm projE11 unitE21).symm

/-- Positive witness for `IsCentralStarProjection` on $M_2(\mathbb{C})$. -/
theorem isCentralStarProjection_one_fin_two :
    IsCentralStarProjection (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  isCentralStarProjection_one

/-- Negative witness for `IsCentralStarProjection` on $M_2(\mathbb{C})$. -/
theorem not_isCentralStarProjection_projE11 : ¬ IsCentralStarProjection projE11 := fun h ↦
  unitE21_ne_zero <| by
    simpa only [projE11_mul_unitE21, unitE21_mul_projE11] using h.mul_comm unitE21

/-- Strict subequivalence witness $E_{11} \prec_{M_2(\mathbb{C})} I_2$ on $M_2(\mathbb{C})$. -/
theorem projLt_projE11_one : ProjLt projE11 (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [projLt_iff]
  refine ⟨(projLe_one_right projE11).murrayVonNeumannSubequiv isStarProjection_projE11, fun h ↦ ?_⟩
  have hdim := (isDimensionFunction_traceDimension 2).congr_of_murrayVonNeumannEquiv
    isStarProjection_projE11 (.one _) h
  rw [traceDimension_projE11, traceDimension_one] at hdim
  norm_num at hdim

/-- Negative witness for `IsDiffuse` on $M_2(\mathbb{C})$. -/
theorem not_isDiffuse_fin_two : ¬ IsDiffuse (Matrix (Fin 2) (Fin 2) ℂ) :=
  not_isDiffuse_of_isMinimalProjection isMinimalProjection_projE11

/-- Negative `[Nontrivial]` witness for `IsProjectionCentral` on $\mathbb{C} \times \mathbb{C}$. -/
theorem not_isProjectionCentral_prod_complex : ¬ IsProjectionCentral (ℂ × ℂ) := by
  intro h
  have hz : IsCentralStarProjection ((1 : ℂ), (0 : ℂ)) :=
    isCentralStarProjection_iff.mpr ⟨⟨by ext <;> simp, by ext <;> simp⟩, fun _ ↦ mul_comm _ _⟩
  rcases h.eq_zero_or_eq_one hz with h0 | h1
  · exact one_ne_zero (congrArg Prod.fst h0)
  · exact zero_ne_one (congrArg Prod.snd h1)

/-- Negative witness for `IsDimensionFunction` on $M_2(\mathbb{C})$. -/
theorem not_isDimensionFunction_const_one :
    ¬ IsDimensionFunction (fun _ : Matrix (Fin 2) (Fin 2) ℂ ↦ (1 : ℝ≥0∞)) :=
  fun h ↦ one_ne_zero h.apply_zero

/-- Negative witness for the finiteness axiom of `IsDimensionFunction` on $M_2(\mathbb{C})$:
the degenerate $\{0, \infty\}$-valued map fails to assign finite dimension to $E_{11}$. -/
theorem not_isDimensionFunction_zero_top :
    ¬ IsDimensionFunction
      (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ if A = 0 then (0 : ℝ≥0∞) else ⊤) := fun h ↦ by
  have hlt := h.lt_top_of_isFiniteProjection isFiniteProjection_projE11
  simp [projE11_ne_zero] at hlt

/-- For every $n \ge 1$, $M_n(\mathbb{C})$ is not a Type $\mathrm{III}$ factor for any map $D$. -/
theorem not_isTypeIIIFactor (n : ℕ) [NeZero n]
    (D : Matrix (Fin n) (Fin n) ℂ → ℝ≥0∞) :
    ¬ IsTypeIIIFactor (Matrix (Fin n) (Fin n) ℂ) D :=
  (isTypeInFactor_traceDimension n).not_isTypeIIIFactor

end Matrix

/-! ### Unilateral Right Shift and Type $\mathrm{I}_\infty$ Realization on $\ell^2(\mathbb{N})$ -/

namespace lp

/-- The unilateral right shift linear isometry $(x_0, x_1, \dots) \mapsto (0, x_0, x_1, \dots)$ on
$\ell^2(\mathbb{N}, \mathbb{C})$. -/
noncomputable def rightShift : lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun x := ⟨fun | 0 => 0 | n + 1 => x n, by
    apply memℓp_gen
    have hx := (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    rw [← summable_nat_add_iff 1]
    simpa using hx⟩
  map_add' x y := Subtype.ext <| funext fun | 0 => (add_zero 0).symm | _ + 1 => rfl
  map_smul' c x := Subtype.ext <| funext fun | 0 => (smul_zero c).symm | _ + 1 => rfl
  norm_map' x := by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
    congr 1
    rw [(lp.memℓp _).summable h2 |>.tsum_eq_zero_add]
    simp

/-- Coordinate $0$ of `lp.rightShift x` is $0$. -/
@[simp, grind =] lemma rightShift_apply_zero (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    rightShift x 0 = 0 := rfl

/-- Coordinate $n + 1$ of `lp.rightShift x` equals $x_n$. -/
@[simp, grind =] lemma rightShift_apply_succ (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    rightShift x (n + 1) = x n := rfl

end lp

namespace ContinuousLinearMap

open StarProjection

/-- For every nontrivial complex Hilbert space $\mathcal{H}$, $\mathcal{B}(\mathcal{H})$ is
projection-central. -/
theorem isProjectionCentral {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] : IsProjectionCentral (H →L[ℂ] H) := by
  refine ⟨one_ne_zero, fun z hz ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let c : ℂ := ⟪v, z v⟫_ℂ / ⟪v, v⟫_ℂ
  have hzv (w : H) : z w = c • w := by
    have hc := DFunLike.congr_fun (hz.mul_comm (InnerProductSpace.rankOne ℂ w v)).symm v
    simp only [mul_def, comp_apply, InnerProductSpace.rankOne_apply, map_smul] at hc
    have hvv : ⟪v, v⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hv
    rw [← inv_smul_smul₀ hvv (z w), hc, smul_smul, inv_mul_eq_div]
  have hzeq : z = c • (1 : H →L[ℂ] H) := ext hzv
  have hcsq : c * c = c := by
    have hsq := DFunLike.congr_fun hz.isStarProjection.isIdempotentElem.eq v
    rw [mul_def, comp_apply, hzv (z v), hzv v, smul_smul] at hsq
    exact smul_left_injective ℂ hv hsq
  rcases mul_eq_zero.mp (by linear_combination hcsq : c * (c - 1) = 0) with hc0 | hc1
  · left; rw [hzeq, hc0, zero_smul]
  · right; rw [hzeq, sub_eq_zero.mp hc1, one_smul]

/-- The unilateral right shift on $\ell^2(\mathbb{N}, \mathbb{C})$ witnesses that the identity
projection $1 \in \mathcal{B}(\ell^2(\mathbb{N}, \mathbb{C}))$ is Murray–von Neumann infinite. -/
theorem isInfiniteProjection_one_lp_two :
    IsInfiniteProjection (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) := by
  let S : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := lp.rightShift.toContinuousLinearMap
  have hS : star S * S = 1 := ext fun x ↦ ext_inner_right ℂ fun y ↦ by
    rw [mul_def, comp_apply, star_eq_adjoint, adjoint_inner_left, one_def, id_apply]
    exact lp.rightShift.inner_map_map x y
  have hq : IsStarProjection (S * star S) :=
    (TauCeti.IsPartialIsometry.of_star_mul_self_eq_one hS).isStarProjection_mul_star_self
  rw [isInfiniteProjection_iff_exists]
  refine ⟨.one _, S * star S, hq, projLe_one_right _,
    murrayVonNeumannEquiv_iff.mpr ⟨S, hS, rfl⟩, fun h ↦ ?_⟩
  let e0 : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 1
  have hst : star S e0 = 0 := ext_inner_left ℂ fun y ↦ by
    rw [star_eq_adjoint, adjoint_inner_right, inner_zero_right, lp.inner_eq_tsum]
    simp_rw [show ∀ i : ℕ, ⟪S y i, e0 i⟫_ℂ = 0 by rintro (_ | _) <;> simp [S, e0], tsum_zero]
  have h0 : (S * star S) e0 = 0 := by rw [mul_def, comp_apply, hst, map_zero]
  have h00 := congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v 0) (h ▸ h0)
  simp [e0] at h00

/-- The Hilbert-space range dimension function
$D(T) = \dim_{\mathbb{C}}(\mathrm{ran}\,T) \in \mathbb{N} \cup \{\infty\}$ on
$\mathcal{B}(\mathcal{H})$. -/
noncomputable def rangeDimension {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) : ℝ≥0∞ :=
  Submodule.extendedDim ℂ (LinearMap.range T.toLinearMap)

/-- Definitional unfolding of `ContinuousLinearMap.rangeDimension`. -/
lemma rangeDimension_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) :
    rangeDimension T = Submodule.extendedDim ℂ (LinearMap.range T.toLinearMap) := rfl

/-- The zero operator has range dimension $0$. -/
@[simp, grind =] lemma rangeDimension_zero (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] :
    rangeDimension (0 : H →L[ℂ] H) = 0 := by simp [rangeDimension]

section RangeEquiv
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section Complete
variable [CompleteSpace H] {p q : H →L[ℂ] H}

/-- Linear isomorphism $\mathrm{ran}\,p \simeq_{\mathbb{C}} \mathrm{ran}\,q$ induced by the
normalized partial-isometry witness of $p \sim_{\mathcal{B}(\mathcal{H})} q$. -/
noncomputable def rangeEquivOfMurrayVonNeumannEquiv
    (hp : IsStarProjection p) (hq : IsStarProjection q) (h : MurrayVonNeumannEquiv p q) :
    LinearMap.range p.toLinearMap ≃ₗ[ℂ] LinearMap.range q.toLinearMap where
  toFun x := ⟨h.normalizedWitness x.1, h.normalizedWitness x.1,
    DFunLike.congr_fun (h.left_mul_normalizedWitness hq) x.1⟩
  map_add' x y := Subtype.ext (map_add h.normalizedWitness x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul h.normalizedWitness c x.1)
  invFun y := ⟨star h.normalizedWitness y.1, star h.normalizedWitness y.1, by
    have hs := congrArg star (h.normalizedWitness_mul_right hp)
    rw [star_mul, hp.isSelfAdjoint.star_eq] at hs
    exact DFunLike.congr_fun hs y.1⟩
  left_inv := fun ⟨_, x, rfl⟩ ↦ Subtype.ext <|
    (DFunLike.congr_fun (h.star_normalizedWitness_mul_self hp hq) (p x)).trans
      (DFunLike.congr_fun hp.isIdempotentElem.eq x)
  right_inv := fun ⟨_, y, rfl⟩ ↦ Subtype.ext <|
    (DFunLike.congr_fun (h.normalizedWitness_mul_star_self hp hq) (q y)).trans
      (DFunLike.congr_fun hq.isIdempotentElem.eq y)

/-- Underlying vector of `rangeEquivOfMurrayVonNeumannEquiv hp hq h x`. -/
@[simp] lemma rangeEquivOfMurrayVonNeumannEquiv_apply_coe
    (hp : IsStarProjection p) (hq : IsStarProjection q) (h : MurrayVonNeumannEquiv p q)
    (x : LinearMap.range p.toLinearMap) :
    (rangeEquivOfMurrayVonNeumannEquiv hp hq h x : H) = h.normalizedWitness x.1 := rfl

/-- Underlying vector of `(rangeEquivOfMurrayVonNeumannEquiv hp hq h).symm y`. -/
@[simp] lemma rangeEquivOfMurrayVonNeumannEquiv_symm_apply_coe
    (hp : IsStarProjection p) (hq : IsStarProjection q) (h : MurrayVonNeumannEquiv p q)
    (y : LinearMap.range q.toLinearMap) :
    ((rangeEquivOfMurrayVonNeumannEquiv hp hq h).symm y : H) = star h.normalizedWitness y.1 := rfl

end Complete

/-- Linear isomorphism $\mathrm{ran}(p + q) \simeq_{\mathbb{C}} \mathrm{ran}\,p \times
\mathrm{ran}\,q$ for orthogonal idempotent operators $p, q \in \mathcal{B}(\mathcal{H})$. -/
noncomputable def rangeAddEquivOfOrthogonal {p q : H →L[ℂ] H}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (hpq : p * q = 0) (hqp : q * p = 0) :
    LinearMap.range (p.toLinearMap + q.toLinearMap) ≃ₗ[ℂ]
      LinearMap.range p.toLinearMap × LinearMap.range q.toLinearMap :=
  have hp_add (u v : H) : p (p u + q v) = p u := by
    rw [map_add, ← mul_apply_eq_comp, ← mul_apply_eq_comp, hp.eq, hpq, zero_apply, add_zero]
  have hq_add (u v : H) : q (p u + q v) = q v := by
    rw [map_add, ← mul_apply_eq_comp, ← mul_apply_eq_comp, hqp, hq.eq, zero_apply, zero_add]
  { toFun := fun z ↦ (⟨p z.1, z.1, rfl⟩, ⟨q z.1, z.1, rfl⟩)
    map_add' := fun x y ↦
      Prod.ext (Subtype.ext (map_add p x.1 y.1)) (Subtype.ext (map_add q x.1 y.1))
    map_smul' := fun c x ↦
      Prod.ext (Subtype.ext (map_smul p c x.1)) (Subtype.ext (map_smul q c x.1))
    invFun := fun uv ↦ ⟨uv.1.1 + uv.2.1, uv.1.1 + uv.2.1, by
      rcases uv with ⟨⟨_, u, rfl⟩, ⟨_, v, rfl⟩⟩
      exact congrArg₂ (· + ·) (hp_add u v) (hq_add u v)⟩
    left_inv := fun ⟨_, x, rfl⟩ ↦ Subtype.ext (congrArg₂ (· + ·) (hp_add x x) (hq_add x x))
    right_inv := fun ⟨⟨_, u, rfl⟩, ⟨_, v, rfl⟩⟩ ↦
      Prod.ext (Subtype.ext (hp_add u v)) (Subtype.ext (hq_add u v)) }

/-- Forward evaluation of `rangeAddEquivOfOrthogonal`. -/
@[simp] lemma rangeAddEquivOfOrthogonal_apply {p q : H →L[ℂ] H} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) (hpq : p * q = 0) (hqp : q * p = 0)
    (z : LinearMap.range (p.toLinearMap + q.toLinearMap)) :
    rangeAddEquivOfOrthogonal hp hq hpq hqp z = (⟨p z.1, z.1, rfl⟩, ⟨q z.1, z.1, rfl⟩) := rfl

/-- Underlying vector of `(rangeAddEquivOfOrthogonal hp hq hpq hqp).symm uv`. -/
@[simp] lemma rangeAddEquivOfOrthogonal_symm_apply_coe {p q : H →L[ℂ] H} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) (hpq : p * q = 0) (hqp : q * p = 0)
    (uv : LinearMap.range p.toLinearMap × LinearMap.range q.toLinearMap) :
    ((rangeAddEquivOfOrthogonal hp hq hpq hqp).symm uv : H) = uv.1.1 + uv.2.1 := rfl

end RangeEquiv

private noncomputable def lpShift {ι : Type*} [Infinite ι] :
    lp (fun _ : ι ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ι ↦ ℂ) 2 := by
  classical
  let e : ℕ ↪ ι := Infinite.natEmbedding ι
  let f : ι → ι := fun i ↦ if h : ∃ n : ℕ, e n = i then e (h.choose + 1) else i
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_cases hi : ∃ n : ℕ, e n = i <;> by_cases hj : ∃ m : ℕ, e m = j
    · simp only [f, hi, hj, ↓reduceDIte] at hij
      rw [← hi.choose_spec, ← hj.choose_spec, Nat.succ.inj (e.injective hij)]
    · simp only [f, hi, hj, ↓reduceDIte] at hij
      exact absurd ⟨hi.choose + 1, hij⟩ hj
    · simp only [f, hi, hj, ↓reduceDIte] at hij
      exact absurd ⟨hj.choose + 1, hij.symm⟩ hi
    · simpa only [f, hi, hj, ↓reduceDIte] using hij
  let g (x : lp (fun _ : ι ↦ ℂ) 2) (i : ι) : ℂ :=
    if h : ∃ k : ι, f k = i then x h.choose else 0
  have hg_comp (x : lp (fun _ : ι ↦ ℂ) 2) (j : ι) : g x (f j) = x j := by
    have hex : ∃ k : ι, f k = f j := ⟨j, rfl⟩
    simp only [g, hex, ↓reduceDIte, hf_inj hex.choose_spec]
  have hg_zero (x : lp (fun _ : ι ↦ ℂ) 2) {i : ι} (hi : i ∉ Set.range f) : g x i = 0 := by
    have hne : ¬ ∃ k : ι, f k = i := hi
    simp only [g, hne, ↓reduceDIte]
  have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hg_mem (x : lp (fun _ : ι ↦ ℂ) 2) : Memℓp (g x) 2 := by
    apply memℓp_gen
    have h0 : ∀ i ∉ Set.range f, ‖g x i‖ ^ (2 : ℝ≥0∞).toReal = 0 := fun i hi ↦ by
      rw [hg_zero x hi, norm_zero, Real.zero_rpow h2pos.ne']
    rw [← Function.Injective.summable_iff hf_inj h0]
    exact ((lp.memℓp x).summable h2pos).congr fun j ↦ by simp [hg_comp]
  exact
    { toFun := fun x ↦ ⟨g x, hg_mem x⟩
      map_add' := fun x y ↦ Subtype.ext <| funext fun i ↦ by
        change g (x + y) i = g x i + g y i
        by_cases h : ∃ k : ι, f k = i
        · simp only [g, h, ↓reduceDIte]; rfl
        · simp only [g, h, ↓reduceDIte, add_zero]
      map_smul' := fun c x ↦ Subtype.ext <| funext fun i ↦ by
        change g (c • x) i = c * g x i
        by_cases h : ∃ k : ι, f k = i
        · simp only [g, h, ↓reduceDIte]; rfl
        · simp only [g, h, ↓reduceDIte, mul_zero]
      norm_map' := fun x ↦ by
        rw [lp.norm_eq_tsum_rpow h2pos, lp.norm_eq_tsum_rpow h2pos]
        congr 1
        have h0 : ∀ i ∉ Set.range f, ‖g x i‖ ^ (2 : ℝ≥0∞).toReal = 0 := fun i hi ↦ by
          rw [hg_zero x hi, norm_zero, Real.zero_rpow h2pos.ne']
        have hsupp : Function.support (fun i ↦ ‖g x i‖ ^ (2 : ℝ≥0∞).toReal) ⊆ Set.range f :=
          fun i hi ↦ Classical.byContradiction fun hnot ↦ hi (h0 i hnot)
        have hts : ∑' j : ι, ‖g x (f j)‖ ^ (2 : ℝ≥0∞).toReal =
            ∑' i : ι, ‖g x i‖ ^ (2 : ℝ≥0∞).toReal := Function.Injective.tsum_eq hf_inj hsupp
        change ∑' i : ι, ‖g x i‖ ^ (2 : ℝ≥0∞).toReal = ∑' i : ι, ‖x i‖ ^ (2 : ℝ≥0∞).toReal
        exact hts.symm.trans (tsum_congr fun j ↦ by rw [hg_comp]) }

private lemma lpShift_apply_zero {ι : Type*} [Infinite ι] (x : lp (fun _ : ι ↦ ℂ) 2) :
    lpShift x (Infinite.natEmbedding ι 0) = 0 := by
  classical
  dsimp only [lpShift]
  have hne : ¬ ∃ k : ι,
      (if h : ∃ n : ℕ, Infinite.natEmbedding ι n = k then
        Infinite.natEmbedding ι (h.choose + 1) else k) = Infinite.natEmbedding ι 0 := by
    rintro ⟨k, hk⟩
    by_cases h : ∃ n : ℕ, Infinite.natEmbedding ι n = k
    · simp only [h, ↓reduceDIte] at hk
      exact Nat.succ_ne_zero _ ((Infinite.natEmbedding ι).injective hk)
    · simp only [h, ↓reduceDIte] at hk
      exact h ⟨0, hk.symm⟩
  exact dite_eq_right hne

private lemma finite_range_of_isFiniteProjection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {p : H →L[ℂ] H}
    (hp : IsFiniteProjection p) : Module.Finite ℂ (LinearMap.range p.toLinearMap) := by
  classical
  by_contra hinf
  let K : Submodule ℂ H := LinearMap.range p.toLinearMap
  have hK_mem (x : H) : x ∈ K ↔ p x = x :=
    ⟨fun ⟨y, hy⟩ ↦ by
        rw [← hy]; change p (p y) = p y
        rw [← mul_apply_eq_comp, hp.isStarProjection.isIdempotentElem.eq],
      fun hx ↦ ⟨x, hx⟩⟩
  have hK_closed : IsClosed (K : Set H) := by
    have hset : (K : Set H) = {x : H | p x = x} := Set.ext hK_mem
    exact hset ▸ isClosed_eq p.continuous continuous_id
  have : CompleteSpace K := hK_closed.completeSpace_coe
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ K
  have : Infinite w := by
    rw [← not_finite_iff_infinite]
    intro hwfin
    let _ : Fintype w := Fintype.ofFinite w
    let coeLin : lp (fun _ : w ↦ ℂ) 2 →ₗ[ℂ] (w → ℂ) :=
      { toFun := fun x ↦ x
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have : Module.Finite ℂ (lp (fun _ : w ↦ ℂ) 2) :=
      Module.Finite.of_injective coeLin Subtype.val_injective
    exact hinf (Module.Finite.equiv b.repr.toLinearEquiv.symm)
  let U : K →ₗᵢ[ℂ] K :=
    b.repr.symm.toLinearIsometry.comp (lpShift.comp b.repr.toLinearIsometry)
  let pK : H →L[ℂ] K := p.codRestrict K fun x ↦ ⟨x, rfl⟩
  let V : H →L[ℂ] H := K.subtypeL.comp (U.toContinuousLinearMap.comp pK)
  have hV_src : star V * V = p := ext fun x ↦ ext_inner_right ℂ fun y ↦ by
    rw [mul_def, comp_apply, star_eq_adjoint, adjoint_inner_left]
    change ⟪U (pK x), U (pK y)⟫_ℂ = ⟪p x, y⟫_ℂ
    rw [U.inner_map_map]
    change ⟪p x, p y⟫_ℂ = ⟪p x, y⟫_ℂ
    rw [← adjoint_inner_left, ← star_eq_adjoint, hp.isStarProjection.isSelfAdjoint.star_eq,
      ← mul_apply_eq_comp, hp.isStarProjection.isIdempotentElem.eq]
  have hV_right : V * p = V := ext fun x ↦ by
    change (U (pK (p x)) : H) = (U (pK x) : H)
    have hpx : pK (p x) = pK x := Subtype.ext <| by
      change p (p x) = p x
      rw [← mul_apply_eq_comp, hp.isStarProjection.isIdempotentElem.eq]
    rw [hpx]
  have hV_left : p * V = V := ext fun x ↦ by
    rw [mul_def, comp_apply]
    exact (hK_mem (V x)).mp (U (pK x)).2
  let q : H →L[ℂ] H := V * star V
  have hq : IsStarProjection q := ⟨by
    change (V * star V) * (V * star V) = V * star V
    calc (V * star V) * (V * star V) = V * ((star V * V) * star V) := by simp only [mul_assoc]
      _ = (V * p) * star V := by rw [hV_src, mul_assoc]
      _ = V * star V := by rw [hV_right],
    IsSelfAdjoint.mul_star_self V⟩
  have hqp : ProjLe q p := (projLe_iff_mul_eq_right hq hp.isStarProjection).mpr <| by
    rw [← mul_assoc, hV_left]
  have hqp_eq : q = p := hp.eq_of_projLe_of_equiv hq hqp ⟨V, hV_src, rfl⟩
  let i₀ : w := Infinite.natEmbedding w 0
  let v₀ : H := (b i₀ : H)
  have hv₀_star : star V v₀ = 0 := ext_inner_left ℂ fun x ↦ by
    rw [star_eq_adjoint, adjoint_inner_right, inner_zero_right]
    change ⟪U (pK x), b i₀⟫_ℂ = 0
    rw [← b.repr.inner_map_map]
    have hU : b.repr (U (pK x)) = lpShift (b.repr (pK x)) := by simp [U]
    rw [hU, b.repr_self, lp.inner_single_right, lpShift_apply_zero]
    simp
  have hqv₀ : q v₀ = 0 := by
    rw [show q = V * star V from rfl, mul_def, comp_apply, hv₀_star, map_zero]
  have hpv₀ : p v₀ = v₀ := (hK_mem v₀).mp (b i₀).2
  have hv₀_eq : v₀ = 0 := by rw [← hpv₀, ← hqp_eq, hqv₀]
  have hnorm : ‖b i₀‖ = 1 := b.orthonormal.1 i₀
  have hnorm0 : ‖b i₀‖ = 0 := by change ‖v₀‖ = 0; rw [hv₀_eq, norm_zero]
  exact one_ne_zero (hnorm.symm.trans hnorm0)

/-- The Hilbert-space range dimension `ContinuousLinearMap.rangeDimension` is a Murray–von Neumann
dimension function on $\mathcal{B}(\mathcal{H})$. -/
theorem isDimensionFunction_rangeDimension {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] :
    IsDimensionFunction (rangeDimension (H := H)) := by
  refine ⟨rangeDimension_zero H, fun p _ hp0 ↦ ?_, fun p q hp hq hpq ↦ ?_,
    fun p q hp hq heq ↦ Submodule.extendedDim_congr (rangeEquivOfMurrayVonNeumannEquiv hp hq heq),
    fun p hp ↦ ?_⟩
  · classical
    by_cases hfin : Module.Finite ℂ (LinearMap.range p.toLinearMap)
    · simp only [rangeDimension, Submodule.extendedDim, hfin, ↓reduceIte, Nat.cast_pos]
      rw [Module.finrank_pos_iff, Submodule.nontrivial_iff_ne_bot, ne_eq, LinearMap.range_eq_bot]
      exact fun h ↦ hp0 (ext fun x ↦ DFunLike.congr_fun h x)
    · simp [rangeDimension, Submodule.extendedDim, hfin]
  · exact Submodule.extendedDim_prod_congr (rangeAddEquivOfOrthogonal hp.isIdempotentElem
      hq.isIdempotentElem hpq (mul_eq_zero_symm_of_isStarProjection hp hq hpq))
  · have : Module.Finite ℂ (LinearMap.range p.toLinearMap) := finite_range_of_isFiniteProjection hp
    rw [rangeDimension_def, Submodule.extendedDim_of_finite]
    exact ENNReal.natCast_lt_top _

private lemma rangeDimension_rankOne {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {u : H} (hu : ‖u‖ = 1) : rangeDimension (InnerProductSpace.rankOne ℂ u u) = 1 := by
  let e : ℂ ≃ₗ[ℂ] LinearMap.range (InnerProductSpace.rankOne ℂ u u).toLinearMap :=
    { toFun := fun c ↦ ⟨c • u, c • u, by simp [InnerProductSpace.rankOne_apply, hu]⟩
      map_add' := fun a b ↦ Subtype.ext (add_smul a b u)
      map_smul' := fun a b ↦ Subtype.ext (mul_smul a b u)
      invFun := fun y ↦ ⟪u, y.1⟫_ℂ
      left_inv := fun c ↦ by simp [inner_smul_right, hu]
      right_inv := fun ⟨_, x, rfl⟩ ↦ Subtype.ext <| by
        simp [InnerProductSpace.rankOne_apply, inner_smul_right, hu] }
  have := Module.Finite.equiv e
  simp [rangeDimension_def, Submodule.extendedDim_of_finite, ← e.finrank_eq]

/-- On $\ell^2(\mathbb{N}, \mathbb{C})$, $\mathcal{B}(\ell^2(\mathbb{N}, \mathbb{C}))$ equipped
with `ContinuousLinearMap.rangeDimension` is a Type $\mathrm{I}_\infty$ factor. -/
theorem isTypeIInftyFactor_rangeDimension_lp_two :
    IsTypeIInftyFactor (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) rangeDimension := by
  have : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) :=
    ⟨0, lp.single 2 0 1,
      fun h ↦ one_ne_zero (congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v 0) h).symm⟩
  have hex (k : ℕ) :
      ∃ P : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
        IsStarProjection P ∧
        (∀ i ≥ k, P *
          InnerProductSpace.rankOne ℂ (lp.single 2 i (1 : ℂ)) (lp.single 2 i (1 : ℂ)) = 0) ∧
        rangeDimension P = (k : ℝ≥0∞) := by
    induction k with
    | zero =>
      exact ⟨0, .zero _, fun _ _ ↦ zero_mul _, (rangeDimension_zero _).trans Nat.cast_zero.symm⟩
    | succ k ih =>
      obtain ⟨P, hP, horth, hdim⟩ := ih
      let ek : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 k 1
      let Q := InnerProductSpace.rankOne ℂ ek ek
      have hnorm : ‖ek‖ = 1 := by simp [ek]
      have hQ : IsStarProjection Q := InnerProductSpace.isStarProjection_rankOne_self hnorm
      have hPQ : P * Q = 0 := horth k le_rfl
      refine ⟨P + Q, hP.add hQ hPQ, fun i hi ↦ ?_, ?_⟩
      · rw [add_mul, horth i (Nat.le_of_succ_le hi), zero_add]
        have hne : k ≠ i := Nat.ne_of_lt hi
        exact ext fun x ↦ by
          simp [Q, ek, mul_def, InnerProductSpace.rankOne_apply, lp.inner_single_left, hne]
      · rw [isDimensionFunction_rangeDimension.map_add_of_mul_eq_zero hP hQ hPQ, hdim,
          rangeDimension_rankOne hnorm, Nat.cast_add, Nat.cast_one]
  refine ⟨isProjectionCentral, isDimensionFunction_rangeDimension, Set.ext fun x ↦ ?_⟩
  rw [mem_dimensionRange_iff, mem_typeIInftyRange_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨P, _, rfl⟩; classical
    by_cases hfin : Module.Finite ℂ (LinearMap.range P.toLinearMap)
    · exact Or.inl ⟨Module.finrank ℂ (LinearMap.range P.toLinearMap),
        by simp [rangeDimension, Submodule.extendedDim, hfin]⟩
    · exact Or.inr (by simp [rangeDimension, Submodule.extendedDim, hfin])
  · rintro (⟨k, rfl⟩ | rfl)
    · obtain ⟨P, hP, _, hdim⟩ := hex k; exact ⟨P, hP, hdim⟩
    · refine ⟨1, .one _, Classical.byContradiction fun hne ↦
        isInfiniteProjection_one_lp_two.not_isFiniteProjection <|
          isDimensionFunction_rangeDimension.isFiniteProjection_of_lt_top (.one _)
            (lt_top_iff_ne_top.mpr hne)⟩

/-- $\mathcal{B}(\ell^2(\mathbb{N}, \mathbb{C}))$ is not a Type $\mathrm{III}$ factor for any
map $D$. -/
theorem not_isTypeIIIFactor_lp_two
    (D : (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) → ℝ≥0∞) :
    ¬ IsTypeIIIFactor (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) D :=
  isTypeIInftyFactor_rangeDimension_lp_two.not_isTypeIIIFactor

end ContinuousLinearMap
