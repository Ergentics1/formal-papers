module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Jacobson.Radical

import Mathlib.Algebra.Star.BigOperators
import Mathlib.Data.ZMod.Basic
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Bak's Form Parameters, Conjugate Duals, Scalar Subrings, and Star-Closed Quotients

This module develops Bak's algebraic formalism of symmetry elements and form parameters on unital
associative star rings of arbitrary characteristic: central norm-one symmetry elements
(`StarAlgebra.IsLambdaSymmetry`), minimal and maximal symmetry additive subgroups
(`AddSubgroup.minSymm` and `AddSubgroup.maxSymm`), Bak form parameters
(`AddSubgroup.IsFormParameter`), conjugate-dual subgroups (`AddSubgroup.starDual`), central
self-adjoint stabilizing scalar subrings (`AddSubgroup.formScalarSubring`) with central
partition-of-unity squaring, star-closed left and two-sided ideals (`Ideal.IsStarClosed`), induced
quotient star rings, star-stability of the Jacobson radical `Ring.jacobson`, and surjective and
quotient pushforwards of form parameters.

## Main declarations

* `StarAlgebra.IsLambdaSymmetry`: central norm-one symmetry elements `ε ∈ Subring.center R` with
  `ε * star ε = 1`.
* `AddSubgroup.minSymm`, `AddSubgroup.maxSymm`: Bak's minimal and maximal `ε`-symmetry additive
  subgroups `{a - ε * star a | a : R}` and `{a : R | a = -(ε * star a)}`.
* `AddSubgroup.IsFormParameter`, `AddSubgroup.starDual`, `AddSubgroup.formScalarSubring`: Bak's
  `ε`-form parameter predicate, conjugate-dual subgroup `{a : R | star a ∈ Λ}`, and central
  self-adjoint stabilizing scalar subring.
* `Ideal.IsStarClosed`, `PaperLib.Algebra.Star.instQuotientStar`,
  `PaperLib.Algebra.Star.instQuotientStarRing`, `Ring.instIsStarClosedJacobson`: star-closed
  ideals, induced star-ring structure on `R ⧸ I`, and star-closure of `Ring.jacobson R`.
* `AddSubgroup.IsFormParameter.map_of_surjective`, `AddSubgroup.IsFormParameter.quotientMk`,
  `AddSubgroup.IsFormParameter.quotientJacobson`: pushforward of form parameters along surjective
  star-preserving ring homomorphisms and quotients modulo star-closed two-sided ideals.
-/

@[expose] public section

section LambdaSymmetry

namespace StarAlgebra

/-- An element `ε` of a unital star ring `R` is a *symmetry element* (so that `star` is a Bak
`ε`-involution) if `ε` lies in `Subring.center R` and satisfies `ε * star ε = 1`. -/
def IsLambdaSymmetry (R : Type*) [Ring R] [StarRing R] (ε : R) : Prop :=
  ε ∈ Subring.center R ∧ ε * star ε = 1

section Basic

variable {R : Type*} [Ring R] [StarRing R]

/-- Explicit definition of `StarAlgebra.IsLambdaSymmetry`. -/
lemma isLambdaSymmetry_def (ε : R) :
    IsLambdaSymmetry R ε = (ε ∈ Subring.center R ∧ ε * star ε = 1) :=
  rfl

/-- Characterization of `StarAlgebra.IsLambdaSymmetry` by centrality and unit norm
`ε * star ε = 1`. -/
@[simp, grind =]
lemma isLambdaSymmetry_iff {ε : R} :
    IsLambdaSymmetry R ε ↔ ε ∈ Subring.center R ∧ ε * star ε = 1 :=
  Iff.rfl

namespace IsLambdaSymmetry

/-- A symmetry element belongs to the center `Subring.center R`. -/
lemma mem_center {ε : R} (hε : IsLambdaSymmetry R ε) : ε ∈ Subring.center R :=
  hε.1

/-- A symmetry element satisfies `ε * star ε = 1`. -/
lemma mul_star {ε : R} (hε : IsLambdaSymmetry R ε) : ε * star ε = 1 :=
  hε.2

/-- A symmetry element commutes with every element of `R`. -/
lemma comm {ε : R} (hε : IsLambdaSymmetry R ε) (a : R) : ε * a = a * ε :=
  (Subring.mem_center_iff.mp hε.mem_center a).symm

/-- A symmetry element satisfies `star ε * ε = 1`. -/
lemma star_mul {ε : R} (hε : IsLambdaSymmetry R ε) : star ε * ε = 1 := by
  rw [← hε.comm (star ε), hε.mul_star]

/-- The adjoint `star ε` of a symmetry element belongs to `Subring.center R`. -/
lemma star_mem_center {ε : R} (hε : IsLambdaSymmetry R ε) : star ε ∈ Subring.center R := by
  refine Subring.mem_center_iff.mpr fun a ↦ star_injective ?_
  rw [StarMul.star_mul, StarMul.star_mul, star_star, hε.comm (star a)]

/-- The adjoint `star ε` of a symmetry element commutes with every element of `R`. -/
lemma star_comm {ε : R} (hε : IsLambdaSymmetry R ε) (a : R) : star ε * a = a * star ε :=
  (Subring.mem_center_iff.mp hε.star_mem_center a).symm

/-- Every symmetry element is a two-sided unit in `R`. -/
lemma isUnit {ε : R} (hε : IsLambdaSymmetry R ε) : IsUnit ε :=
  isUnit_iff_exists.mpr ⟨star ε, hε.mul_star, hε.star_mul⟩

/-- Conjugating any `a : R` by `ε` and `star ε` fixes `a`: `ε * a * star ε = a`. -/
lemma conj_eq {ε : R} (hε : IsLambdaSymmetry R ε) (a : R) : ε * a * star ε = a := by
  rw [hε.comm a, mul_assoc, hε.mul_star, mul_one]

/-- When `ε` is a symmetry element, `ε * star (star x * a * z) = star z * (ε * star a) * x`. -/
lemma mul_star_conj_eq {ε : R} (hε : IsLambdaSymmetry R ε) (x a z : R) :
    ε * star (star x * a * z) = star z * (ε * star a) * x := by
  rw [StarMul.star_mul, StarMul.star_mul, star_star]
  calc ε * (star z * (star a * x)) = (ε * star z) * star a * x := by noncomm_ring
    _ = star z * (ε * star a) * x := by rw [hε.comm (star z)]; noncomm_ring

/-- Negating a symmetry element yields a symmetry element. -/
protected lemma neg {ε : R} (hε : IsLambdaSymmetry R ε) : IsLambdaSymmetry R (-ε) :=
  ⟨(Subring.center R).neg_mem hε.mem_center, by rw [star_neg, neg_mul_neg, hε.mul_star]⟩

/-- Taking `star` of a symmetry element yields a symmetry element. -/
protected lemma star {ε : R} (hε : IsLambdaSymmetry R ε) : IsLambdaSymmetry R (star ε) :=
  ⟨hε.star_mem_center, by rw [star_star, hε.star_mul]⟩

/-- Any two symmetry elements on `R` differ by multiplication by a central element `c` satisfying
`c * star c = 1`. -/
theorem exists_central_norm_one_mul_eq {ε₁ ε₂ : R}
    (h₁ : IsLambdaSymmetry R ε₁) (h₂ : IsLambdaSymmetry R ε₂) :
    ∃ c ∈ Subring.center R, c * star c = 1 ∧ ε₂ = c * ε₁ :=
  ⟨ε₂ * star ε₁, (Subring.center R).mul_mem h₂.mem_center h₁.star_mem_center,
    by rw [StarMul.star_mul, star_star, mul_assoc, ← mul_assoc (star ε₁), h₁.star_mul, one_mul,
      h₂.mul_star],
    by rw [mul_assoc, h₁.star_mul, mul_one]⟩

end IsLambdaSymmetry

/-- Equivalence between `StarAlgebra.IsLambdaSymmetry` and Bak's conjugation characterization
`(∀ a : R, ε * a * star ε = a) ∧ star ε * ε = 1`. -/
theorem isLambdaSymmetry_iff_forall_conj {ε : R} :
    IsLambdaSymmetry R ε ↔ (∀ a : R, ε * a * star ε = a) ∧ star ε * ε = 1 := by
  refine ⟨fun hε ↦ ⟨hε.conj_eq, hε.star_mul⟩, fun ⟨hconj, hsmul⟩ ↦ ?_⟩
  refine ⟨Subring.mem_center_iff.mpr fun a ↦ ?_, by simpa using hconj 1⟩
  calc a * ε = (ε * a * star ε) * ε := by rw [hconj a]
    _ = ε * a * (star ε * ε) := by rw [mul_assoc]
    _ = ε * a := by rw [hsmul, mul_one]

/-- In any unital star ring `R`, `1` is a symmetry element. -/
lemma isLambdaSymmetry_one : IsLambdaSymmetry R (1 : R) :=
  ⟨(Subring.center R).one_mem, by rw [star_one, mul_one]⟩

/-- In any unital star ring `R`, `-1` is a symmetry element. -/
lemma isLambdaSymmetry_neg_one : IsLambdaSymmetry R (-1 : R) :=
  isLambdaSymmetry_one.neg

end Basic

/-- Positive non-vacuity witness for `StarAlgebra.IsLambdaSymmetry` on `ℤ`: `-1 ≠ 1` is a symmetry
element. -/
theorem exists_isLambdaSymmetry : ∃ ε : ℤ, ε ≠ 1 ∧ IsLambdaSymmetry ℤ ε :=
  ⟨-1, by decide, isLambdaSymmetry_neg_one⟩

/-- Negative non-tautology witness for `StarAlgebra.IsLambdaSymmetry` on `ℤ`: `2` is not a symmetry
element. -/
theorem exists_not_isLambdaSymmetry : ∃ ε : ℤ, ¬ IsLambdaSymmetry ℤ ε := by
  refine ⟨2, fun h ↦ ?_⟩
  have hmul := h.mul_star
  rw [star_trivial] at hmul
  omega

end StarAlgebra

end LambdaSymmetry

section MinMaxSymmSubgroups

namespace AddSubgroup

/-- Bak's minimal `ε`-symmetry additive subgroup `{a - ε * star a | a : R}` of a star ring `R`. -/
def minSymm (R : Type*) [Ring R] [StarRing R] (ε : R) : AddSubgroup R where
  carrier := {x : R | ∃ a : R, a - ε * star a = x}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, by rw [star_add, mul_add]; abel⟩
  neg_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨-a, by rw [star_neg, mul_neg]; abel⟩

/-- Bak's maximal `ε`-symmetry additive subgroup `{a : R | a = -(ε * star a)}` of a star
ring `R`. -/
def maxSymm (R : Type*) [Ring R] [StarRing R] (ε : R) : AddSubgroup R where
  carrier := {a : R | a = -(ε * star a)}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [star_add, mul_add, neg_add, ← ha, ← hb]
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [star_neg, mul_neg, neg_neg]
    exact neg_eq_iff_eq_neg.mpr ha

section RingStarRing

variable {R : Type*} [Ring R] [StarRing R]

/-- Explicit carrier description of `AddSubgroup.minSymm`. -/
lemma minSymm_def (ε : R) :
    (minSymm R ε : Set R) = {x : R | ∃ a : R, a - ε * star a = x} :=
  rfl

/-- Membership in `AddSubgroup.minSymm R ε` holds iff the element has the form `a - ε * star a`. -/
@[simp, grind =]
lemma mem_minSymm_iff {ε x : R} :
    x ∈ minSymm R ε ↔ ∃ a : R, a - ε * star a = x :=
  Iff.rfl

/-- Every expression `a - ε * star a` belongs to `AddSubgroup.minSymm R ε`. -/
lemma sub_mul_star_mem_minSymm (ε a : R) :
    a - ε * star a ∈ minSymm R ε :=
  ⟨a, rfl⟩

/-- Explicit carrier description of `AddSubgroup.maxSymm`. -/
lemma maxSymm_def (ε : R) :
    (maxSymm R ε : Set R) = {a : R | a = -(ε * star a)} :=
  rfl

/-- Membership in `AddSubgroup.maxSymm R ε` holds iff `a = -(ε * star a)`. -/
@[simp, grind =]
lemma mem_maxSymm_iff {ε a : R} :
    a ∈ maxSymm R ε ↔ a = -(ε * star a) :=
  Iff.rfl

/-- Membership in `AddSubgroup.maxSymm R ε` is equivalent to `a + ε * star a = 0`. -/
lemma mem_maxSymm_iff_add_eq_zero {ε a : R} :
    a ∈ maxSymm R ε ↔ a + ε * star a = 0 := by
  rw [mem_maxSymm_iff, add_eq_zero_iff_eq_neg]

/-- Doubling maps `AddSubgroup.maxSymm R ε` into `AddSubgroup.minSymm R ε`: if `a = -(ε * star a)`,
then `2 * a = a - ε * star a ∈ minSymm R ε`. -/
theorem two_mul_mem_minSymm_of_mem_maxSymm {ε a : R} (ha : a ∈ maxSymm R ε) :
    2 * a ∈ minSymm R ε :=
  ⟨a, by rw [sub_eq_add_neg, ← mem_maxSymm_iff.mp ha, two_mul]⟩

/-- Membership in the opposite-sign minimal subgroup `AddSubgroup.minSymm R (-ε)` characterizes
elements of the form `a + ε * star a`. -/
theorem mem_minSymm_neg_iff {ε x : R} :
    x ∈ minSymm R (-ε) ↔ ∃ a : R, a + ε * star a = x := by
  simp [sub_eq_add_neg]

end RingStarRing

section TrivialStar

variable {R : Type*} [CommRing R] [StarRing R] [TrivialStar R]

/-- Over a commutative ring with trivial involution, `AddSubgroup.maxSymm R (-1) = ⊤`. -/
@[simp]
theorem maxSymm_neg_one_eq_top : maxSymm R (-1 : R) = ⊤ := by
  ext a
  simp

/-- Over a commutative ring with trivial involution, `AddSubgroup.minSymm R 1 = ⊥`. -/
@[simp]
theorem minSymm_one_eq_bot : minSymm R (1 : R) = ⊥ := by
  ext x
  simp [eq_comm]

end TrivialStar

end AddSubgroup

namespace StarAlgebra.IsLambdaSymmetry

variable {R : Type*} [Ring R] [StarRing R]

/-- When `ε` is a symmetry element on `R`, `AddSubgroup.minSymm R ε ≤ AddSubgroup.maxSymm R ε`. -/
theorem minSymm_le_maxSymm {ε : R} (hε : IsLambdaSymmetry R ε) :
    AddSubgroup.minSymm R ε ≤ AddSubgroup.maxSymm R ε := by
  rintro _ ⟨a, rfl⟩
  rw [AddSubgroup.mem_maxSymm_iff, star_sub, StarMul.star_mul, star_star, mul_sub,
    ← mul_assoc ε a (star ε), hε.conj_eq a, neg_sub]

/-- Sesquilinear conjugation `y ↦ star x * y * x` preserves `AddSubgroup.minSymm R ε` when `ε` is a
symmetry element. -/
theorem conj_mem_minSymm {ε : R} (hε : IsLambdaSymmetry R ε) {y : R}
    (hy : y ∈ AddSubgroup.minSymm R ε) (x : R) :
    star x * y * x ∈ AddSubgroup.minSymm R ε := by
  rcases hy with ⟨a, rfl⟩
  refine ⟨star x * a * x, ?_⟩
  rw [hε.mul_star_conj_eq x a x]
  noncomm_ring

/-- Sesquilinear conjugation `a ↦ star x * a * x` preserves `AddSubgroup.maxSymm R ε` when `ε` is a
symmetry element. -/
theorem conj_mem_maxSymm {ε : R} (hε : IsLambdaSymmetry R ε) {a : R}
    (ha : a ∈ AddSubgroup.maxSymm R ε) (x : R) :
    star x * a * x ∈ AddSubgroup.maxSymm R ε := by
  rw [AddSubgroup.mem_maxSymm_iff] at ha ⊢
  rw [hε.mul_star_conj_eq x a x]
  calc star x * a * x = star x * -(ε * star a) * x := congrArg (fun z ↦ star x * z * x) ha
    _ = -(star x * (ε * star a) * x) := by noncomm_ring

/-- Sesquilinear conjugation `y ↦ star x * y * x` preserves `AddSubgroup.minSymm R (-ε)` when `ε`
is a symmetry element. -/
theorem conj_mem_minSymm_neg {ε : R} (hε : IsLambdaSymmetry R ε) {y : R}
    (hy : y ∈ AddSubgroup.minSymm R (-ε)) (x : R) :
    star x * y * x ∈ AddSubgroup.minSymm R (-ε) :=
  hε.neg.conj_mem_minSymm hy x

end StarAlgebra.IsLambdaSymmetry

end MinMaxSymmSubgroups

section FormParameters

namespace AddSubgroup

/-- An additive subgroup `Λ` of a unital star ring `R` is a *Bak `ε`-form parameter* if `ε` is a
symmetry element on `R`, `minSymm R ε ≤ Λ ≤ maxSymm R ε`, and `Λ` is stable under sesquilinear
conjugation `a ↦ star x * a * x` for all `x : R`. -/
def IsFormParameter {R : Type*} [Ring R] [StarRing R] (ε : R) (Λ : AddSubgroup R) : Prop :=
  StarAlgebra.IsLambdaSymmetry R ε ∧ minSymm R ε ≤ Λ ∧ Λ ≤ maxSymm R ε ∧
    ∀ a ∈ Λ, ∀ x : R, star x * a * x ∈ Λ

/-- The *conjugate-dual additive subgroup* `{a : R | star a ∈ Λ}` of an additive subgroup `Λ` of a
star additive group `R`. -/
def starDual {R : Type*} [AddGroup R] [StarAddMonoid R] (Λ : AddSubgroup R) :
    AddSubgroup R where
  carrier := {a : R | star a ∈ Λ}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [star_add]
    exact Λ.add_mem ha hb
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [star_neg]
    exact Λ.neg_mem ha

/-- The subring of central self-adjoint scalars `c ∈ Subring.center R` stabilizing an additive
subgroup `Λ ≤ R` under left multiplication. -/
def formScalarSubring {R : Type*} [Ring R] [StarRing R] (Λ : AddSubgroup R) : Subring R where
  carrier := {c : R | c ∈ Subring.center R ∧ star c = c ∧ ∀ a ∈ Λ, c * a ∈ Λ}
  mul_mem' := by
    rintro c₁ c₂ ⟨hc₁, hs₁, hm₁⟩ ⟨hc₂, hs₂, hm₂⟩
    refine ⟨(Subring.center R).mul_mem hc₁ hc₂, ?_, fun a ha ↦ ?_⟩
    · rw [StarMul.star_mul, hs₁, hs₂, Subring.mem_center_iff.mp hc₁ c₂]
    · rw [mul_assoc]
      exact hm₁ (c₂ * a) (hm₂ a ha)
  one_mem' := ⟨(Subring.center R).one_mem, star_one R, fun a ha ↦ by rwa [one_mul]⟩
  add_mem' := by
    rintro c₁ c₂ ⟨hc₁, hs₁, hm₁⟩ ⟨hc₂, hs₂, hm₂⟩
    refine ⟨(Subring.center R).add_mem hc₁ hc₂, by rw [star_add, hs₁, hs₂], fun a ha ↦ ?_⟩
    rw [add_mul]
    exact Λ.add_mem (hm₁ a ha) (hm₂ a ha)
  zero_mem' := ⟨(Subring.center R).zero_mem, star_zero R, fun a _ ↦ by
    rw [zero_mul]
    exact Λ.zero_mem⟩
  neg_mem' := by
    rintro c ⟨hc, hs, hm⟩
    refine ⟨(Subring.center R).neg_mem hc, by rw [star_neg, hs], fun a ha ↦ ?_⟩
    rw [neg_mul]
    exact Λ.neg_mem (hm a ha)

section StarDualAPI

variable {R : Type*} [AddGroup R] [StarAddMonoid R]

/-- Explicit carrier description of `AddSubgroup.starDual`. -/
lemma starDual_def (Λ : AddSubgroup R) : (Λ.starDual : Set R) = {a : R | star a ∈ Λ} :=
  rfl

/-- An element `a` belongs to `Λ.starDual` if and only if `star a ∈ Λ`. -/
@[simp, grind =]
lemma mem_starDual_iff {Λ : AddSubgroup R} {a : R} :
    a ∈ Λ.starDual ↔ star a ∈ Λ :=
  Iff.rfl

/-- Conjugate duality on additive subgroups is involutive: `Λ.starDual.starDual = Λ`. -/
@[simp, grind =]
lemma starDual_starDual (Λ : AddSubgroup R) : Λ.starDual.starDual = Λ := by
  ext a
  simp

end StarDualAPI

section FormParameterProperties

variable {R : Type*} [Ring R] [StarRing R]

/-- Explicit definition of `AddSubgroup.IsFormParameter`. -/
lemma isFormParameter_def (ε : R) (Λ : AddSubgroup R) :
    Λ.IsFormParameter ε =
      (StarAlgebra.IsLambdaSymmetry R ε ∧ minSymm R ε ≤ Λ ∧ Λ ≤ maxSymm R ε ∧
        ∀ a ∈ Λ, ∀ x : R, star x * a * x ∈ Λ) :=
  rfl

/-- Characterization of `AddSubgroup.IsFormParameter`. -/
@[simp, grind =]
lemma isFormParameter_iff {ε : R} {Λ : AddSubgroup R} :
    Λ.IsFormParameter ε ↔
      StarAlgebra.IsLambdaSymmetry R ε ∧ minSymm R ε ≤ Λ ∧ Λ ≤ maxSymm R ε ∧
        ∀ a ∈ Λ, ∀ x : R, star x * a * x ∈ Λ :=
  Iff.rfl

/-- Explicit carrier description of `AddSubgroup.formScalarSubring`. -/
lemma formScalarSubring_def (Λ : AddSubgroup R) :
    (Λ.formScalarSubring : Set R) =
      {c : R | c ∈ Subring.center R ∧ star c = c ∧ ∀ a ∈ Λ, c * a ∈ Λ} :=
  rfl

/-- Membership characterization for `AddSubgroup.formScalarSubring`. -/
@[simp, grind =]
lemma mem_formScalarSubring_iff {Λ : AddSubgroup R} {c : R} :
    c ∈ Λ.formScalarSubring ↔ c ∈ Subring.center R ∧ star c = c ∧ ∀ a ∈ Λ, c * a ∈ Λ :=
  Iff.rfl

namespace IsFormParameter

/-- Extracts `StarAlgebra.IsLambdaSymmetry R ε` from `Λ.IsFormParameter ε`. -/
lemma isLambdaSymmetry {ε : R} {Λ : AddSubgroup R} (hΛ : Λ.IsFormParameter ε) :
    StarAlgebra.IsLambdaSymmetry R ε :=
  hΛ.1

/-- An `ε`-form parameter contains `AddSubgroup.minSymm R ε`. -/
lemma min_le {ε : R} {Λ : AddSubgroup R} (hΛ : Λ.IsFormParameter ε) :
    minSymm R ε ≤ Λ :=
  hΛ.2.1

/-- An `ε`-form parameter is contained in `AddSubgroup.maxSymm R ε`. -/
lemma le_max {ε : R} {Λ : AddSubgroup R} (hΛ : Λ.IsFormParameter ε) :
    Λ ≤ maxSymm R ε :=
  hΛ.2.2.1

/-- An `ε`-form parameter is closed under sesquilinear conjugation `a ↦ star x * a * x`. -/
lemma conj_mem {ε : R} {Λ : AddSubgroup R} (hΛ : Λ.IsFormParameter ε) {a : R} (ha : a ∈ Λ)
    (x : R) : star x * a * x ∈ Λ :=
  hΛ.2.2.2 a ha x

/-- Every element of the form `a - ε * star a` belongs to an `ε`-form parameter `Λ`. -/
lemma sub_mul_star_mem {ε : R} {Λ : AddSubgroup R} (hΛ : Λ.IsFormParameter ε) (a : R) :
    a - ε * star a ∈ Λ :=
  hΛ.min_le (sub_mul_star_mem_minSymm ε a)

/-- Every element `a` of an `ε`-form parameter satisfies `a = -(ε * star a)`. -/
lemma eq_neg_mul_star {ε : R} {Λ : AddSubgroup R} (hΛ : Λ.IsFormParameter ε) {a : R}
    (ha : a ∈ Λ) : a = -(ε * star a) :=
  mem_maxSymm_iff.mp (hΛ.le_max ha)

/-- Every element `a` of an `ε`-form parameter satisfies `a + ε * star a = 0`. -/
lemma add_mul_star_eq_zero {ε : R} {Λ : AddSubgroup R} (hΛ : Λ.IsFormParameter ε) {a : R}
    (ha : a ∈ Λ) : a + ε * star a = 0 :=
  mem_maxSymm_iff_add_eq_zero.mp (hΛ.le_max ha)

/-- For any element `a` of an `ε`-form parameter `Λ`, `2 * a` lies in `AddSubgroup.minSymm R ε`. -/
lemma two_mul_mem_min {ε : R} {Λ : AddSubgroup R} (hΛ : Λ.IsFormParameter ε) {a : R}
    (ha : a ∈ Λ) : 2 * a ∈ minSymm R ε :=
  two_mul_mem_minSymm_of_mem_maxSymm (hΛ.le_max ha)

/-- For an `ε`-form parameter `Λ`, `-(ε * star a) ∈ Λ` holds if and only if `a ∈ Λ`. -/
theorem neg_mul_star_mem_iff {ε : R} {Λ : AddSubgroup R} (hΛ : Λ.IsFormParameter ε) {a : R} :
    -(ε * star a) ∈ Λ ↔ a ∈ Λ := by
  refine ⟨fun h ↦ ?_, fun ha ↦ (hΛ.eq_neg_mul_star ha) ▸ ha⟩
  have hdiff : a = (a - ε * star a) - -(ε * star a) := by abel
  rw [hdiff]
  exact Λ.sub_mem (hΛ.sub_mul_star_mem a) h

/-- For an `ε`-form parameter `Λ`, `b ∈ Λ.starDual` holds if and only if `-(ε * b) ∈ Λ`. -/
theorem mem_starDual_iff_neg_mul_mem {ε : R} {Λ : AddSubgroup R} (hΛ : Λ.IsFormParameter ε)
    {b : R} : b ∈ Λ.starDual ↔ -(ε * b) ∈ Λ := by
  rw [mem_starDual_iff, ← hΛ.neg_mul_star_mem_iff, star_star]

/-- If `Λ` is an `ε`-form parameter on `R`, then `Λ.starDual` is a `star ε`-form parameter
on `R`. -/
theorem starDual {ε : R} {Λ : AddSubgroup R} (hΛ : Λ.IsFormParameter ε) :
    Λ.starDual.IsFormParameter (star ε) := by
  refine ⟨hΛ.isLambdaSymmetry.star, ?_, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    rw [mem_starDual_iff, star_sub, StarMul.star_mul, star_star, star_star,
      ← hΛ.isLambdaSymmetry.comm a]
    have hmem : star a - ε * star (star a) ∈ Λ := hΛ.sub_mul_star_mem (star a)
    rwa [star_star] at hmem
  · intro b hb
    rw [mem_maxSymm_iff]
    have hb' : star b = -(ε * star (star b)) := hΛ.eq_neg_mul_star hb
    rw [star_star] at hb'
    have hneg : ε * b = -star b := by rw [← neg_neg (ε * b), ← hb']
    calc b = star ε * (ε * b) := by rw [← mul_assoc, hΛ.isLambdaSymmetry.star_mul, one_mul]
      _ = -(star ε * star b) := by rw [hneg, mul_neg]
  · intro b hb x
    rw [mem_starDual_iff, StarMul.star_mul, StarMul.star_mul, star_star]
    simpa only [mul_assoc] using hΛ.conj_mem hb x

/-- Jordan-square closure: for any central self-adjoint element `u ∈ Subring.center R`, its square
`u ^ 2` belongs to `Λ.formScalarSubring` for any `ε`-form parameter `Λ`. -/
theorem sq_mem_formScalarSubring {ε : R} {Λ : AddSubgroup R} (hΛ : Λ.IsFormParameter ε) {u : R}
    (hu_cent : u ∈ Subring.center R) (hu_sa : star u = u) :
    u ^ 2 ∈ Λ.formScalarSubring := by
  refine ⟨(Subring.center R).pow_mem hu_cent 2, by rw [star_pow, hu_sa], fun a ha ↦ ?_⟩
  have heq : u ^ 2 * a = star u * a * u := by
    rw [sq, mul_assoc, (Subring.mem_center_iff.mp hu_cent a).symm, hu_sa, mul_assoc]
  exact heq ▸ hΛ.conj_mem ha u

/-- Doubling closure: for any central self-adjoint element `u ∈ Subring.center R`, `2 * u` belongs
to `Λ.formScalarSubring` for any `ε`-form parameter `Λ`. -/
theorem two_mul_mem_formScalarSubring {ε : R} {Λ : AddSubgroup R} (hΛ : Λ.IsFormParameter ε)
    {u : R} (hu_cent : u ∈ Subring.center R) (hu_sa : star u = u) :
    2 * u ∈ Λ.formScalarSubring := by
  have h2cent : (2 : R) ∈ Subring.center R := Subring.mem_center_iff.mpr fun x ↦ by noncomm_ring
  refine ⟨(Subring.center R).mul_mem h2cent hu_cent, ?_, fun a ha ↦ ?_⟩
  · rw [StarMul.star_mul, star_ofNat, hu_sa]
    noncomm_ring
  · rcases hΛ.two_mul_mem_min ha with ⟨w, hw⟩
    have heq : (2 * u) * a = (u * w) - ε * star (u * w) := by
      calc (2 * u) * a = u * w - (u * ε) * star w := by
            rw [(by noncomm_ring : (2 * u) * a = u * (2 * a)), ← hw]
            noncomm_ring
        _ = (u * w) - ε * star (u * w) := by
            rw [← hΛ.isLambdaSymmetry.comm u, mul_assoc ε u (star w),
              (Subring.mem_center_iff.mp hu_cent (star w)).symm, StarMul.star_mul, hu_sa]
    rw [heq]
    exact hΛ.sub_mul_star_mem (u * w)

/-- Squaring a central self-adjoint partition relation `∑ i, c i * s i = 1` yields scalars
`b i = q i * s i ∈ Λ.formScalarSubring` with central self-adjoint `q i` and `∑ i, b i = 1`. -/
theorem exists_partition_mem_formScalarSubring {ε : R} {Λ : AddSubgroup R}
    (hΛ : Λ.IsFormParameter ε) {m : ℕ} (c s : Fin m → R)
    (hc_cent : ∀ i, c i ∈ Subring.center R) (hc_sa : ∀ i, star (c i) = c i)
    (hs_cent : ∀ i, s i ∈ Subring.center R) (hs_sa : ∀ i, star (s i) = s i)
    (hsum : ∑ i : Fin m, c i * s i = 1) :
    ∃ b q : Fin m → R, (∀ i, b i ∈ Λ.formScalarSubring) ∧ (∀ i, q i ∈ Subring.center R) ∧
      (∀ i, star (q i) = q i) ∧ (∀ i, b i = q i * s i) ∧ ∑ i : Fin m, b i = 1 := by
  let u : Fin m → R := fun i ↦ c i * s i
  have hu_cent : ∀ i, u i ∈ Subring.center R := fun i ↦
    (Subring.center R).mul_mem (hc_cent i) (hs_cent i)
  have hu_sa : ∀ i, star (u i) = u i := fun i ↦ by
    dsimp only [u]
    rw [StarMul.star_mul, hs_sa i, hc_sa i, Subring.mem_center_iff.mp (hc_cent i) _]
  let q : Fin m → R := fun i ↦
    c i * c i * s i + ∑ j ∈ Finset.univ.filter (· < i), 2 * (c j * s j * c i)
  let b : Fin m → R := fun i ↦ u i ^ 2 + ∑ j ∈ Finset.univ.filter (· < i), 2 * (u j * u i)
  refine ⟨b, q, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Λ.formScalarSubring.add_mem (hΛ.sq_mem_formScalarSubring (hu_cent i) (hu_sa i)) ?_
    refine Subring.sum_mem Λ.formScalarSubring fun j _ ↦ ?_
    refine hΛ.two_mul_mem_formScalarSubring
      ((Subring.center R).mul_mem (hu_cent j) (hu_cent i)) ?_
    rw [StarMul.star_mul, hu_sa i, hu_sa j, Subring.mem_center_iff.mp (hu_cent j) (u i)]
  · intro i
    have h2 : (2 : R) ∈ Subring.center R := Subring.mem_center_iff.mpr fun x ↦ by noncomm_ring
    exact (Subring.center R).add_mem
      ((Subring.center R).mul_mem ((Subring.center R).mul_mem (hc_cent i) (hc_cent i)) (hs_cent i))
      (Subring.sum_mem (Subring.center R) fun j _ ↦ (Subring.center R).mul_mem h2
        ((Subring.center R).mul_mem (hu_cent j) (hc_cent i)))
  · intro i
    dsimp only [q]
    rw [star_add, star_sum, StarMul.star_mul, StarMul.star_mul, hs_sa i, hc_sa i,
      Subring.mem_center_iff.mp ((Subring.center R).mul_mem (hc_cent i) (hc_cent i)) (s i)]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [StarMul.star_mul, star_ofNat, StarMul.star_mul, StarMul.star_mul, hc_sa i, hs_sa j, hc_sa j]
    rw [Subring.mem_center_iff.mp (hc_cent j) (s j), Subring.mem_center_iff.mp (hu_cent j) (c i)]
    dsimp only [u]
    noncomm_ring
  · intro i
    dsimp only [b, q, u]
    rw [add_mul, Finset.sum_mul]
    congr 1
    · rw [sq, (by noncomm_ring : c i * s i * (c i * s i) = c i * (s i * c i) * s i),
        Subring.mem_center_iff.mp (hc_cent i) (s i)]
      noncomm_ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by noncomm_ring
  · have hsq : (∑ i : Fin m, u i) * (∑ j : Fin m, u j) = 1 := by rw [hsum, mul_one]
    rw [← hsq, Finset.sum_mul]
    symm
    simp_rw [Finset.mul_sum]
    have hsplit : ∀ j : Fin m, ∑ k : Fin m, u j * u k =
        u j ^ 2 + ∑ k ∈ Finset.univ.filter (j < ·), u j * u k +
          ∑ k ∈ Finset.univ.filter (· < j), u j * u k := fun j ↦ by
      have huniv : (Finset.univ : Finset (Fin m)) =
          insert j (Finset.univ.filter (j < ·) ∪ Finset.univ.filter (· < j)) := by
        ext k
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
          true_and, true_iff]
        rcases lt_trichotomy j k with hlt | rfl | hgt
        · exact Or.inr (Or.inl hlt)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hgt)
      have hdisj : Disjoint (Finset.univ.filter (j < ·)) (Finset.univ.filter (· < j)) :=
        Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
          exact lt_asymm hk1 hk2
      conv_lhs => rw [huniv]
      rw [Finset.sum_insert (by simp), Finset.sum_union hdisj, sq, add_assoc]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hswap : ∑ j : Fin m, ∑ k ∈ Finset.univ.filter (j < ·), u j * u k =
        ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (· < i), u j * u i := by
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    have hcomm_sum : ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (· < i), u i * u j =
        ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (· < i), u j * u i :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Subring.mem_center_iff.mp (hu_cent j) (u i)
    rw [hswap, hcomm_sum, add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [b]
    rw [← Finset.sum_add_distrib]
    exact congrArg (u i ^ 2 + ·) (Finset.sum_congr rfl fun j _ ↦ (two_mul (u j * u i)).symm)

end IsFormParameter

end FormParameterProperties

end AddSubgroup

end FormParameters

section FormParameterInstances

namespace StarAlgebra.IsLambdaSymmetry

variable {R : Type*} [Ring R] [StarRing R]

/-- For any symmetry element `ε` on `R`, `AddSubgroup.minSymm R ε` is an `ε`-form parameter. -/
theorem isFormParameter_minSymm {ε : R} (hε : IsLambdaSymmetry R ε) :
    (AddSubgroup.minSymm R ε).IsFormParameter ε :=
  ⟨hε, le_rfl, hε.minSymm_le_maxSymm, fun _ ha x ↦ hε.conj_mem_minSymm ha x⟩

/-- For any symmetry element `ε` on `R`, `AddSubgroup.maxSymm R ε` is an `ε`-form parameter. -/
theorem isFormParameter_maxSymm {ε : R} (hε : IsLambdaSymmetry R ε) :
    (AddSubgroup.maxSymm R ε).IsFormParameter ε :=
  ⟨hε, hε.minSymm_le_maxSymm, le_rfl, fun _ ha x ↦ hε.conj_mem_maxSymm ha x⟩

end StarAlgebra.IsLambdaSymmetry

namespace AddSubgroup

/-- Symplectic form parameter: over any commutative ring `R` with trivial involution (in arbitrary
characteristic), `⊤` is a `(-1)`-form parameter. -/
theorem isFormParameter_top_neg_one (R : Type*) [CommRing R] [StarRing R] [TrivialStar R] :
    (⊤ : AddSubgroup R).IsFormParameter (-1 : R) :=
  maxSymm_neg_one_eq_top (R := R) ▸
    StarAlgebra.isLambdaSymmetry_neg_one.isFormParameter_maxSymm

/-- Orthogonal form parameter: over any commutative ring `R` with trivial involution (in arbitrary
characteristic), `⊥` is a `1`-form parameter. -/
theorem isFormParameter_bot_one (R : Type*) [CommRing R] [StarRing R] [TrivialStar R] :
    (⊥ : AddSubgroup R).IsFormParameter (1 : R) :=
  minSymm_one_eq_bot (R := R) ▸
    StarAlgebra.isLambdaSymmetry_one.isFormParameter_minSymm

/-- Over any commutative ring `R` of characteristic `2` with trivial involution, `⊤` is also a
`1`-form parameter. -/
theorem isFormParameter_top_one (R : Type*) [CommRing R] [StarRing R] [TrivialStar R]
    [CharP R 2] :
    (⊤ : AddSubgroup R).IsFormParameter (1 : R) :=
  CharTwo.neg_eq (1 : R) ▸ isFormParameter_top_neg_one R

/-- Over any nontrivial commutative ring `R` of characteristic `2` with trivial involution, the
minimal and maximal `1`-symmetry subgroups `minSymm R 1` and `maxSymm R 1` are distinct. -/
theorem minSymm_one_ne_maxSymm_one (R : Type*) [CommRing R] [StarRing R] [TrivialStar R]
    [CharP R 2] [Nontrivial R] :
    minSymm R (1 : R) ≠ maxSymm R (1 : R) := by
  rw [minSymm_one_eq_bot, ← CharTwo.neg_eq (1 : R), maxSymm_neg_one_eq_top]
  exact bot_ne_top

/-- Positive non-vacuity witness for `AddSubgroup.IsFormParameter` on `ZMod 2`: `⊤` is a nontrivial
`1`-form parameter under the trivial star-ring structure. -/
theorem exists_isFormParameter :
    ∃ (inst : StarRing (ZMod 2)) (ε : ZMod 2) (Λ : AddSubgroup (ZMod 2)),
      Nontrivial Λ ∧ @IsFormParameter (ZMod 2) _ inst ε Λ := by
  let sR : StarRing (ZMod 2) := starRingOfComm
  let tR : @TrivialStar (ZMod 2) sR.toStar := ⟨fun _ ↦ rfl⟩
  have h01 : (⟨0, trivial⟩ : (⊤ : AddSubgroup (ZMod 2))) ≠ ⟨1, trivial⟩ := fun h ↦
    zero_ne_one (congrArg Subtype.val h)
  exact ⟨sR, 1, ⊤, ⟨⟨⟨0, trivial⟩, ⟨1, trivial⟩, h01⟩⟩,
    @isFormParameter_top_one (ZMod 2) _ sR tR inferInstance⟩

/-- Negative non-tautology witness for `AddSubgroup.IsFormParameter` on `ℤ`: `⊤` is not a `1`-form
parameter because `1 ≠ -(1 * star 1)`. -/
theorem exists_not_isFormParameter :
    ∃ (ε : ℤ) (Λ : AddSubgroup ℤ), ¬ Λ.IsFormParameter ε := by
  refine ⟨1, ⊤, fun hΛ ↦ ?_⟩
  have h1 := hΛ.eq_neg_mul_star (a := (1 : ℤ)) trivial
  rw [star_one, mul_one] at h1
  omega

end AddSubgroup

end FormParameterInstances

section StarClosedIdealsAndQuotients

/-- A left (or two-sided) ideal `I` of a ring `R` equipped with a `Star` operation is *star-closed*
if `x ∈ I` implies `star x ∈ I` for all `x : R`. -/
class Ideal.IsStarClosed {R : Type*} [Ring R] [Star R] (I : Ideal R) : Prop where
  /-- Closure of the ideal under the star operation. -/
  star_mem' : ∀ {x : R}, x ∈ I → star x ∈ I

section IdealStarClosedAPI

variable {R : Type*} [Ring R] [Star R]

/-- Characterization of `Ideal.IsStarClosed` by elementwise closure under `star`. -/
@[simp, grind =]
lemma Ideal.isStarClosed_iff {I : Ideal R} :
    I.IsStarClosed ↔ ∀ x ∈ I, star x ∈ I :=
  ⟨fun h _ hx ↦ h.star_mem' hx, fun h ↦ ⟨fun hx ↦ h _ hx⟩⟩

/-- Every element of a star-closed ideal `I` has its adjoint `star x` in `I`. -/
lemma Ideal.star_mem (I : Ideal R) [I.IsStarClosed] {x : R} (hx : x ∈ I) : star x ∈ I :=
  Ideal.IsStarClosed.star_mem' hx

end IdealStarClosedAPI

section QuotientStarRing

variable {R : Type*} [Ring R]

namespace PaperLib.Algebra.Star

/-- Star operation on the quotient `R ⧸ I` modulo a star-closed ideal `I`, induced by representative
conjugation. -/
instance instQuotientStar [StarAddMonoid R] (I : Ideal R) [I.IsStarClosed] :
    Star (R ⧸ I) where
  star := Quotient.map' star fun a b hab ↦ by
    rw [Submodule.quotientRel_def] at hab ⊢
    rw [← star_sub]
    exact I.star_mem hab

/-- Canonical `StarRing` structure on `R ⧸ I` for a star-closed two-sided ideal `I` of a star
ring `R`. -/
instance instQuotientStarRing [StarRing R] (I : Ideal R) [I.IsTwoSided] [I.IsStarClosed] :
    StarRing (R ⧸ I) where
  star_involutive x := Quotient.inductionOn' x fun a ↦
    congrArg (Ideal.Quotient.mk I) (star_star a)
  star_mul x y := Quotient.inductionOn₂' x y fun a b ↦
    congrArg (Ideal.Quotient.mk I) (StarMul.star_mul a b)
  star_add x y := Quotient.inductionOn₂' x y fun a b ↦
    congrArg (Ideal.Quotient.mk I) (star_add a b)

end PaperLib.Algebra.Star

namespace Ideal.Quotient

/-- The quotient projection `Ideal.Quotient.mk I` commutes with `star` for any star-closed
two-sided ideal `I`. -/
@[simp, grind =]
lemma mk_star [StarAddMonoid R] (I : Ideal R) [I.IsTwoSided] [I.IsStarClosed]
    (r : R) :
    Ideal.Quotient.mk I (star r) = star (Ideal.Quotient.mk I r) :=
  rfl

end Ideal.Quotient

namespace Ring

/-- The Jacobson radical `Ring.jacobson R` of any unital star ring `R` is closed under `star`. -/
instance instIsStarClosedJacobson [StarRing R] : (Ring.jacobson R).IsStarClosed where
  star_mem' {x} hx := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun y ↦ by
    simpa only [star_add, star_one, StarMul.star_mul, star_star] using
      (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp hx (star y)).star

end Ring

/-- Positive non-vacuity witness for `Ideal.IsStarClosed` on `ℤ`: the proper nonzero ideal `2ℤ` is
star-closed. -/
theorem Ideal.exists_isStarClosed :
    ∃ I : Ideal ℤ, I ≠ ⊥ ∧ I ≠ ⊤ ∧ I.IsStarClosed := by
  refine ⟨Ideal.span {(2 : ℤ)}, ?_, ?_, ⟨fun hx ↦ by rwa [star_trivial]⟩⟩
  · intro hbot
    have hmem : (2 : ℤ) ∈ Ideal.span {(2 : ℤ)} := Ideal.subset_span rfl
    rw [hbot, Submodule.mem_bot] at hmem
    omega
  · intro htop
    rcases Ideal.mem_span_singleton.mp (htop ▸ Submodule.mem_top : (1 : ℤ) ∈ _) with ⟨_, _⟩
    omega

/-- Negative non-tautology witness for `Ideal.IsStarClosed` on `ℤ × ℤ`: under the coordinate-swap
involution `(a, b) ↦ (b, a)`, the proper nonzero first-factor ideal `ℤ × {0}` is not star-closed. -/
theorem Ideal.exists_not_isStarClosed :
    ∃ (inst : StarRing (ℤ × ℤ)) (I : Ideal (ℤ × ℤ)),
      I ≠ ⊥ ∧ I ≠ ⊤ ∧ ¬ @Ideal.IsStarClosed (ℤ × ℤ) _ inst.toStar I := by
  let swapStar : StarRing (ℤ × ℤ) :=
    { star := Prod.swap
      star_involutive := Prod.swap_swap
      star_mul := fun _ _ ↦ by ext <;> simp [mul_comm]
      star_add := fun _ _ ↦ by ext <;> simp }
  let I : Ideal (ℤ × ℤ) := RingHom.ker (RingHom.snd ℤ ℤ)
  refine ⟨swapStar, I, ?_, ?_, fun hI ↦ ?_⟩
  · intro hbot
    have hmem : ((1, 0) : ℤ × ℤ) ∈ I := by simp [I]
    rw [hbot, Submodule.mem_bot] at hmem
    injection hmem with h10 _
    exact one_ne_zero h10
  · intro htop
    have hmem : ((0, 1) : ℤ × ℤ) ∈ I := htop ▸ Submodule.mem_top
    simp [I] at hmem
  · have hmem : ((1, 0) : ℤ × ℤ) ∈ I := by simp [I]
    have hs := @Ideal.IsStarClosed.star_mem' (ℤ × ℤ) _ swapStar.toStar I hI (1, 0) hmem
    have hs_eq : @Star.star (ℤ × ℤ) swapStar.toStar (1, 0) = (0, 1) := rfl
    rw [hs_eq] at hs
    simp [I] at hs

end QuotientStarRing

section SurjectiveStarHomPushforward

variable {R T : Type*} [Ring R] [StarRing R] [Ring T] [StarRing T]

/-- Along any surjective star-preserving ring homomorphism `π : R →+* T`, `π ε` is a symmetry
element on `T` whenever `ε` is a symmetry element on `R`. -/
theorem StarAlgebra.IsLambdaSymmetry.map_of_surjective {ε : R}
    (hε : StarAlgebra.IsLambdaSymmetry R ε) (π : R →+* T)
    (hπ_surj : Function.Surjective π) (hπ_star : ∀ r : R, π (star r) = star (π r)) :
    StarAlgebra.IsLambdaSymmetry T (π ε) := by
  refine ⟨Subring.mem_center_iff.mpr fun y ↦ ?_,
    by rw [← hπ_star, ← map_mul, hε.mul_star, map_one]⟩
  obtain ⟨x, rfl⟩ := hπ_surj y
  rw [← map_mul, ← map_mul, (hε.comm x).symm]

/-- Along any surjective star-preserving ring homomorphism `π : R →+* T`, the additive subgroup
image `Λ.map π.toAddMonoidHom` is a `(π ε)`-form parameter on `T` whenever `Λ` is an `ε`-form
parameter on `R`. -/
theorem AddSubgroup.IsFormParameter.map_of_surjective {ε : R} {Λ : AddSubgroup R}
    (hΛ : Λ.IsFormParameter ε) (π : R →+* T)
    (hπ_surj : Function.Surjective π) (hπ_star : ∀ r : R, π (star r) = star (π r)) :
    (Λ.map π.toAddMonoidHom).IsFormParameter (π ε) := by
  refine ⟨hΛ.isLambdaSymmetry.map_of_surjective π hπ_surj hπ_star, ?_, ?_, ?_⟩
  · rintro _ ⟨b, rfl⟩
    obtain ⟨a, rfl⟩ := hπ_surj b
    refine ⟨a - ε * star a, hΛ.sub_mul_star_mem a, ?_⟩
    simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, map_sub, map_mul, hπ_star]
  · rintro _ ⟨a, ha, rfl⟩
    rw [AddSubgroup.mem_maxSymm_iff]
    simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, ← hπ_star, ← map_mul,
      ← map_neg]
    exact congrArg π (hΛ.eq_neg_mul_star ha)
  · rintro _ ⟨a, ha, rfl⟩ y
    obtain ⟨x, rfl⟩ := hπ_surj y
    refine ⟨star x * a * x, hΛ.conj_mem ha x, ?_⟩
    simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, map_mul, hπ_star]

end SurjectiveStarHomPushforward

section QuotientPushforward

variable {R : Type*} [Ring R] [StarRing R]

/-- Modulo any star-closed two-sided ideal `I`, the image of an `ε`-form parameter `Λ` in `R ⧸ I`
is an `(Ideal.Quotient.mk I ε)`-form parameter. -/
theorem AddSubgroup.IsFormParameter.quotientMk {ε : R} {Λ : AddSubgroup R}
    (hΛ : Λ.IsFormParameter ε) (I : Ideal R) [I.IsTwoSided] [I.IsStarClosed] :
    (Λ.map (Ideal.Quotient.mk I).toAddMonoidHom).IsFormParameter (Ideal.Quotient.mk I ε) :=
  hΛ.map_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    (Ideal.Quotient.mk_star I)

/-- Specialization to the Jacobson radical `Ring.jacobson R`: the image of an `ε`-form parameter
`Λ` in `R ⧸ Ring.jacobson R` is an `(Ideal.Quotient.mk (Ring.jacobson R) ε)`-form parameter. -/
theorem AddSubgroup.IsFormParameter.quotientJacobson {ε : R} {Λ : AddSubgroup R}
    (hΛ : Λ.IsFormParameter ε) :
    (Λ.map (Ideal.Quotient.mk (Ring.jacobson R)).toAddMonoidHom).IsFormParameter
      (Ideal.Quotient.mk (Ring.jacobson R) ε) :=
  hΛ.quotientMk (Ring.jacobson R)

end QuotientPushforward

end StarClosedIdealsAndQuotients
