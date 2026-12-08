/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Module.Defs
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import TauCeti.Analysis.CStarAlgebra.Module.Basic

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.NonUnital
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Adjointable Operators and the Unital `C*`-Algebra on Hilbert `C*`-Modules

This module develops the core operator-algebraic foundations of adjointable maps between Hilbert
`C*`-modules (`CStarModule A E`), covering simultaneously right Hilbert `B`-modules (`A = Bᵐᵒᵖ`)
and complex Hilbert spaces (`A = ℂ`).

## Main declarations

* `CStarModule.inner_op_smul_self_le` and `CStarModule.norm_right_smul_le`: scalar action
  positivity and right-module norm bound `‖op b • x‖ ≤ ‖x‖ * ‖b‖`, plus automatic module identities.
* `CStarModule.IsAdjointPair` and `CStarModule.IsAdjointable`: unbundled adjointness predicates on
  arbitrary maps between `CStarModule`s, with automatic `ℂ`-linearity, automatic `A`-linearity,
  uniqueness of adjoints, automatic continuity via the closed graph theorem on complete modules,
  and norm equality `‖T‖ = ‖S‖`.
* `CStarModule.AdjointableMap` and `CStarModule.AdjointableEnd`: bundled continuous `ℂ`-linear maps
  carrying their bounded adjoint, forming a Banach space and—when `E = F` is complete—a unital
  complex `C*`-algebra satisfying `⟪T x, T x⟫_A ≤ ‖T‖ ^ 2 • ⟪x, x⟫_A` and
  `unop (inner Bᵐᵒᵖ (T x) (T x)) ≤ ‖T‖ ^ 2 • unop (inner Bᵐᵒᵖ x x)`.

## Source correspondence

* `def:ka-adjointable-rank-one` — `CStarModule.IsAdjointPair`, `CStarModule.IsAdjointable`,
  `CStarModule.AdjointableMap`, `CStarModule.AdjointableEnd`.
* `lem:ka-automatic-continuity-uniqueness` — `CStarModule.IsAdjointPair.map_add`,
  `CStarModule.IsAdjointPair.map_smul_complex`, `CStarModule.IsAdjointPair.map_op_smul`,
  `CStarModule.IsAdjointPair.map_right_smul`, `CStarModule.IsAdjointPair.unique`,
  `CStarModule.IsAdjointPair.continuous`, `CStarModule.IsAdjointPair.norm_eq`,
  `CStarModule.AdjointableMap.ofIsAdjointPair`.
* `thm:ka-adjointable-cstar-compact-ideal` — `CStarModule.AdjointableMap.instCStarAlgebra`,
  `CStarModule.AdjointableMap.inner_map_self_le`,
  `CStarModule.AdjointableMap.unop_inner_map_self_le`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder CStarAlgebra
open MulOpposite Filter Topology

namespace CStarModule

/-! ### Scalar action identities and norm bound on `CStarModule A E` -/

section AlgebraicIdentities
variable (A : Type*) {E : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
  [PartialOrder A] [Norm A] [AddCommGroup E] [Module ℂ E] [SMul A E] [Norm E] [CStarModule A E]

/-- A vector in a Hilbert `C*`-module whose right `A`-inner products all vanish is zero. -/
lemma eq_zero_of_forall_inner_left {x : E} (h : ∀ y : E, ⟪y, x⟫_A = 0) : x = 0 :=
  inner_self.mp (h x)

/-- A vector in a Hilbert `C*`-module whose left `A`-inner products all vanish is zero. -/
lemma eq_zero_of_forall_inner_right {x : E} (h : ∀ y : E, ⟪x, y⟫_A = 0) : x = 0 :=
  inner_self.mp (h x)

@[simp, grind =] lemma zero_op_smul (x : E) : (0 : A) • x = 0 :=
  eq_zero_of_forall_inner_left A fun _ ↦ by simp

section StarModule
variable [StarModule ℂ A]

section OpSMul
variable {A}
include A

/-- Right distributivity `(a + b) • x = a • x + b • x` of the `A`-action on a `CStarModule A E`. -/
lemma add_op_smul (a b : A) (x : E) : (a + b) • x = a • x + b • x :=
  ext_inner_left (A := A) fun _ ↦ by simp [add_mul]

/-- Left distributivity `a • (x + y) = a • x + a • y` of the `A`-action on a `CStarModule A E`. -/
lemma op_smul_add (a : A) (x y : E) : a • (x + y) = a • x + a • y :=
  ext_inner_left (A := A) fun _ ↦ by simp [mul_add]

@[simp, grind =] lemma op_smul_zero (a : A) : a • (0 : E) = 0 :=
  ext_inner_left (A := A) fun _ ↦ by simp

/-- Associativity `(a * b) • x = a • (b • x)` of the `A`-action on a `CStarModule A E`. -/
lemma mul_op_smul (a b : A) (x : E) : (a * b) • x = a • (b • x) :=
  ext_inner_left (A := A) fun _ ↦ by simp [mul_assoc]

/-- The `A`-action commutes with complex scalar multiplication on a `CStarModule A E`. -/
lemma op_smul_comm_complex [SMulCommClass ℂ A A] (a : A) (c : ℂ) (x : E) :
    a • (c • x) = c • (a • x) := ext_inner_left (A := A) fun _ ↦ by simp [mul_smul_comm]

/-- Compatibility `(c • a) • x = c • (a • x)` of complex and `A`-scalar actions on `E`. -/
lemma complex_smul_op_smul [IsScalarTower ℂ A A] (c : ℂ) (a : A) (x : E) :
    (c • a) • x = c • (a • x) := ext_inner_left (A := A) fun _ ↦ by simp [smul_mul_assoc]
end OpSMul

end StarModule
end AlgebraicIdentities

section NormOpSMul
variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [AddCommGroup E] [Module ℂ E] [SMul A E] [Norm E] [CStarModule A E]

/-- Positivity bound `⟪a • x, a • x⟫_A ≤ ‖x‖ ^ 2 • (a * star a)` in a Hilbert `C*`-module. -/
lemma inner_op_smul_self_le (a : A) (x : E) :
    ⟪a • x, a • x⟫_A ≤ ‖x‖ ^ 2 • (a * star a) := by
  rw [inner_op_smul_right, inner_op_smul_left, ← mul_assoc, norm_sq_eq A]
  exact CStarAlgebra.star_right_conjugate_le_norm_smul a ⟪x, x⟫_A

end NormOpSMul

section RightModuleNorm
variable {B E : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [AddCommGroup E] [Module ℂ E] [SMul Bᵐᵒᵖ E] [Norm E] [CStarModule Bᵐᵒᵖ E]

/-- Right Hilbert `B`-module norm bound `‖op b • x‖ ≤ ‖x‖ * ‖b‖`. -/
lemma norm_right_smul_le (b : B) (x : E) : ‖op b • x‖ ≤ ‖x‖ * ‖b‖ :=
  CStarModule.norm_op_smul_le b x

end RightModuleNorm

/-! ### Unbundled adjoint pairs, automatic linearity, automatic continuity, and uniqueness -/

/-- Two maps `T : E → F` and `S : F → E` (not assumed a priori linear or continuous) form an
`A`-adjoint pair if `⟪T x, y⟫_A = ⟪x, S y⟫_A` for all `x : E` and `y : F`. -/
def IsAdjointPair (A : Type*) {E F : Type*} [Inner A E] [Inner A F] (T : E → F) (S : F → E) :
    Prop := ∀ x y, ⟪T x, y⟫_A = ⟪x, S y⟫_A

/-- A map `T : E → F` (not assumed a priori linear or continuous) is `A`-adjointable if it admits
an adjoint `S : F → E` satisfying `IsAdjointPair A T S`. -/
def IsAdjointable (A : Type*) {E F : Type*} [Inner A E] [Inner A F] (T : E → F) : Prop :=
  ∃ S : F → E, IsAdjointPair A T S

lemma isAdjointPair_def (A : Type*) {E F : Type*} [Inner A E] [Inner A F]
    (T : E → F) (S : F → E) : IsAdjointPair A T S = ∀ x y, ⟪T x, y⟫_A = ⟪x, S y⟫_A := rfl

lemma isAdjointable_def (A : Type*) {E F : Type*} [Inner A E] [Inner A F] (T : E → F) :
    IsAdjointable A T = ∃ S : F → E, IsAdjointPair A T S := rfl

@[simp, grind =] lemma isAdjointPair_iff {A E F : Type*} [Inner A E] [Inner A F] {T : E → F}
    {S : F → E} : IsAdjointPair A T S ↔ ∀ x y, ⟪T x, y⟫_A = ⟪x, S y⟫_A := Iff.rfl

@[simp, grind =] lemma isAdjointable_iff {A E F : Type*} [Inner A E] [Inner A F] {T : E → F} :
    IsAdjointable A T ↔ ∃ S : F → E, IsAdjointPair A T S := Iff.rfl

section AutomaticLinearity
variable {A E F : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A] [PartialOrder A] [Norm A]
  [AddCommGroup E] [Module ℂ E] [SMul A E] [Norm E] [CStarModule A E]
  [AddCommGroup F] [Module ℂ F] [SMul A F] [Norm F] [CStarModule A F]

/-- Symmetry of the adjoint relation: if `S` is an adjoint of `T`, then `T` is an adjoint of `S`. -/
lemma IsAdjointPair.symm {T : E → F} {S : F → E} (h : IsAdjointPair A T S) :
    IsAdjointPair A S T := fun y x ↦ by rw [← star_inner (A := A) x (S y), ← h x y, star_inner]

/-- `IsAdjointPair A T S` implies `IsAdjointable A T`. -/
lemma IsAdjointPair.isAdjointable {T : E → F} {S : F → E} (h : IsAdjointPair A T S) :
    IsAdjointable A T := ⟨S, h⟩

variable [StarModule ℂ A]

/-- Uniqueness of adjoints: any two maps `S, S' : F → E` adjoint to `T : E → F` are equal. -/
theorem IsAdjointPair.unique {T : E → F} {S S' : F → E} (h : IsAdjointPair A T S)
    (h' : IsAdjointPair A T S') : S = S' :=
  funext fun y ↦ ext_inner_left (A := A) fun x ↦ by rw [← h x y, ← h' x y]

/-- Automatic additivity of any map admitting an `A`-adjoint. -/
theorem IsAdjointPair.map_add {T : E → F} {S : F → E} (h : IsAdjointPair A T S) (x₁ x₂ : E) :
    T (x₁ + x₂) = T x₁ + T x₂ :=
  ext_inner_right (A := A) fun y ↦ by rw [h, inner_add_left, ← h, ← h, inner_add_left]

/-- Automatic `ℂ`-homogeneity of any map admitting an `A`-adjoint. -/
theorem IsAdjointPair.map_smul_complex {T : E → F} {S : F → E} (h : IsAdjointPair A T S)
    (c : ℂ) (x : E) : T (c • x) = c • T x :=
  ext_inner_right (A := A) fun y ↦ by rw [h, inner_smul_left_complex, ← h, inner_smul_left_complex]

/-- Automatic `A`-linearity (`T (a • x) = a • T x`) of any map admitting an `A`-adjoint. -/
theorem IsAdjointPair.map_op_smul {T : E → F} {S : F → E} (h : IsAdjointPair A T S)
    (a : A) (x : E) : T (a • x) = a • T x :=
  ext_inner_right (A := A) fun y ↦ by rw [h, inner_op_smul_left, ← h, inner_op_smul_left]

/-- Automatic `ℂ`-linear map bundled from an `A`-adjoint pair. -/
def IsAdjointPair.linearMap {T : E → F} {S : F → E} (h : IsAdjointPair A T S) : E →ₗ[ℂ] F :=
  { toFun := T, map_add' := h.map_add, map_smul' := h.map_smul_complex }

@[simp, grind =] lemma IsAdjointPair.linearMap_apply {T : E → F} {S : F → E}
    (h : IsAdjointPair A T S) (x : E) : h.linearMap x = T x := rfl

end AutomaticLinearity

section RightModuleAutomaticLinearity
variable {B E F : Type*} [NonUnitalSeminormedRing B] [StarRing B] [Module ℂ B] [StarModule ℂ B]
  [PartialOrder B] [AddCommGroup E] [Module ℂ E] [SMul Bᵐᵒᵖ E] [Norm E] [CStarModule Bᵐᵒᵖ E]
  [AddCommGroup F] [Module ℂ F] [SMul Bᵐᵒᵖ F] [Norm F] [CStarModule Bᵐᵒᵖ F]

/-- Automatic right `B`-linearity `T (op b • x) = op b • T x` of an adjointable map on right
Hilbert `B`-modules (`CStarModule Bᵐᵒᵖ E`). -/
theorem IsAdjointPair.map_right_smul {T : E → F} {S : F → E} (h : IsAdjointPair Bᵐᵒᵖ T S)
    (b : B) (x : E) : T (op b • x) = op b • T x := h.map_op_smul (op b) x

end RightModuleAutomaticLinearity

section AutomaticContinuity

private lemma opNorm_le_of_inner_adjoint {A E F : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]
    {f : E →L[ℂ] F} {g : F →L[ℂ] E} (hfg : ∀ x y, ⟪f x, y⟫_A = ⟪x, g y⟫_A) : ‖f‖ ≤ ‖g‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  by_cases hx : f x = 0
  · rw [hx, norm_zero]; positivity
  · have hpos : 0 < ‖f x‖ := norm_pos_iff.mpr hx
    have hsq : ‖f x‖ ^ 2 ≤ ‖g‖ * ‖x‖ * ‖f x‖ := by
      calc ‖f x‖ ^ 2 = ‖⟪f x, f x⟫_A‖ := norm_sq_eq A
        _ = ‖⟪x, g (f x)⟫_A‖ := by rw [hfg]
        _ ≤ ‖x‖ * ‖g (f x)‖ := norm_inner_le E
        _ ≤ ‖x‖ * (‖g‖ * ‖f x‖) := by gcongr; exact g.le_opNorm _
        _ = ‖g‖ * ‖x‖ * ‖f x‖ := by ring
    nlinarith

variable {A E F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F] [CompleteSpace F]

/-- Automatic continuity of any map admitting an `A`-adjoint between complete Hilbert
`C*`-modules, proved via the closed graph theorem. -/
theorem IsAdjointPair.continuous {T : E → F} {S : F → E} (h : IsAdjointPair A T S) :
    Continuous T := by
  change Continuous h.linearMap
  refine h.linearMap.continuous_of_seq_closed_graph fun u x y hu hy ↦
    ext_inner_right (A := A) fun z ↦ ?_
  have hlim₁ : Tendsto (fun n ↦ ⟪T (u n), z⟫_A) atTop (𝓝 ⟪y, z⟫_A) :=
    (continuous_inner.tendsto (y, z)).comp (hy.prodMk_nhds tendsto_const_nhds)
  have hlim₂ : Tendsto (fun n ↦ ⟪u n, S z⟫_A) atTop (𝓝 ⟪x, S z⟫_A) :=
    (continuous_inner.tendsto (x, S z)).comp (hu.prodMk_nhds tendsto_const_nhds)
  have heq : (fun n ↦ ⟪T (u n), z⟫_A) = fun n ↦ ⟪u n, S z⟫_A := funext fun n ↦ h (u n) z
  exact (tendsto_nhds_unique hlim₁ (heq ▸ hlim₂)).trans (h x z).symm

/-- Continuous `ℂ`-linear map bundled from an `A`-adjoint pair on complete Hilbert `C*`-modules. -/
def IsAdjointPair.continuousLinearMap {T : E → F} {S : F → E} (h : IsAdjointPair A T S) :
    E →L[ℂ] F := ⟨h.linearMap, h.continuous⟩

@[simp, grind =] lemma IsAdjointPair.continuousLinearMap_apply {T : E → F} {S : F → E}
    (h : IsAdjointPair A T S) (x : E) : h.continuousLinearMap x = T x := rfl

/-- Operator norm equality `‖T‖ = ‖S‖` for an `A`-adjoint pair on complete Hilbert `C*`-modules. -/
theorem IsAdjointPair.norm_eq {T : E → F} {S : F → E} (h : IsAdjointPair A T S) :
    ‖h.continuousLinearMap‖ = ‖h.symm.continuousLinearMap‖ :=
  le_antisymm (opNorm_le_of_inner_adjoint h) (opNorm_le_of_inner_adjoint h.symm)

end AutomaticContinuity

/-! ### Bundled Adjointable Operators and the Unital `C*`-Algebra `AdjointableEnd A E` -/

/-- A bundled continuous `ℂ`-linear adjointable operator `T : E → F` between Hilbert `C*`-modules
over `A`, carrying its continuous `ℂ`-linear adjoint `T.adjoint : F →L[ℂ] E` satisfying
`⟪T x, y⟫_A = ⟪x, T.adjoint y⟫_A`. -/
structure AdjointableMap (A E F : Type*) [Inner A E] [Inner A F]
    [TopologicalSpace E] [AddCommMonoid E] [Module ℂ E]
    [TopologicalSpace F] [AddCommMonoid F] [Module ℂ F] where
  /-- The underlying continuous `ℂ`-linear map `E →L[ℂ] F`. -/
  toContinuousLinearMap : E →L[ℂ] F
  /-- The continuous `ℂ`-linear adjoint map `F →L[ℂ] E`. -/
  adjoint : F →L[ℂ] E
  /-- Adjointness relation `⟪T x, y⟫_A = ⟪x, T* y⟫_A`. -/
  inner_map_left' : ∀ x y, ⟪toContinuousLinearMap x, y⟫_A = ⟪x, adjoint y⟫_A

/-- Bundled adjointable endomorphisms `𝓛_A(E) := AdjointableMap A E E`. -/
abbrev AdjointableEnd (A E : Type*) [Inner A E] [TopologicalSpace E] [AddCommMonoid E]
    [Module ℂ E] := AdjointableMap A E E

namespace AdjointableMap

section Normed
variable {A E F G : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul A G] [CStarModule A G]

/-- Pointwise coercion of `AdjointableMap A E F` to functions `E → F`. -/
instance instFunLike : FunLike (AdjointableMap A E F) E F where
  coe T := T.toContinuousLinearMap
  coe_injective T₁ T₂ h := by
    have hclm : T₁.toContinuousLinearMap = T₂.toContinuousLinearMap := DFunLike.coe_injective h
    have hadj : T₁.adjoint = T₂.adjoint := by
      ext y
      exact ext_inner_left (A := A) fun x ↦ by
        rw [← T₁.inner_map_left', ← T₂.inner_map_left', hclm]
    cases T₁; cases T₂; congr

/-- `AdjointableMap A E F` is a class of continuous `ℂ`-linear maps. -/
instance instContinuousLinearMapClass :
    ContinuousLinearMapClass (AdjointableMap A E F) ℂ E F where
  map_add T := map_add T.toContinuousLinearMap
  map_smulₛₗ T := map_smul T.toContinuousLinearMap
  map_continuous T := T.toContinuousLinearMap.continuous

@[ext] lemma ext {T₁ T₂ : AdjointableMap A E F} (h : ∀ x, T₁ x = T₂ x) : T₁ = T₂ :=
  DFunLike.ext T₁ T₂ h

@[simp, grind =] lemma coe_toContinuousLinearMap (T : AdjointableMap A E F) :
    ⇑T.toContinuousLinearMap = ⇑T := rfl

@[simp, grind =] lemma toContinuousLinearMap_apply (T : AdjointableMap A E F) (x : E) :
    T.toContinuousLinearMap x = T x := rfl

/-- Adjointness relation `⟪T x, y⟫_A = ⟪x, T.adjoint y⟫_A`. -/
lemma inner_map_left (T : AdjointableMap A E F) (x : E) (y : F) :
    ⟪T x, y⟫_A = ⟪x, T.adjoint y⟫_A := T.inner_map_left' x y

/-- Forgetful map `AdjointableMap.toContinuousLinearMap` is injective (adjoints are unique). -/
lemma toContinuousLinearMap_injective :
    Function.Injective (toContinuousLinearMap : AdjointableMap A E F → E →L[ℂ] F) :=
  fun _ _ h ↦ ext fun x ↦ congrArg (fun f : E →L[ℂ] F ↦ f x) h

/-- Every bundled `T : AdjointableMap A E F` forms an `A`-adjoint pair with `T.adjoint`. -/
lemma isAdjointPair (T : AdjointableMap A E F) : IsAdjointPair A T T.adjoint := T.inner_map_left

/-- The underlying function of any bundled `T : AdjointableMap A E F` is `A`-adjointable. -/
lemma isAdjointable (T : AdjointableMap A E F) : IsAdjointable A (T : E → F) :=
  ⟨T.adjoint, T.isAdjointPair⟩

/-- Right-slot adjointness identity `⟪x, T y⟫_A = ⟪T.adjoint x, y⟫_A` for an adjointable map. -/
lemma inner_map_right (T : AdjointableMap A E F) (x : F) (y : E) :
    ⟪x, T y⟫_A = ⟪T.adjoint x, y⟫_A := (T.isAdjointPair.symm x y).symm

@[simp, grind =] lemma map_op_smul (T : AdjointableMap A E F) (a : A) (x : E) :
    T (a • x) = a • T x := T.isAdjointPair.map_op_smul a x

/-- Construct an `AdjointableMap` from bare functions `T : E → F` and `S : F → E` satisfying
`IsAdjointPair A T S` on complete Hilbert `C*`-modules. -/
def ofIsAdjointPair [StarOrderedRing A] [CompleteSpace E] [CompleteSpace F]
    (T : E → F) (S : F → E) (h : IsAdjointPair A T S) : AdjointableMap A E F :=
  ⟨h.continuousLinearMap, h.symm.continuousLinearMap, h⟩

lemma ofIsAdjointPair_def [StarOrderedRing A] [CompleteSpace E] [CompleteSpace F]
    (T : E → F) (S : F → E) (h : IsAdjointPair A T S) :
    ofIsAdjointPair T S h = ⟨h.continuousLinearMap, h.symm.continuousLinearMap, h⟩ := rfl

@[simp, grind =] lemma ofIsAdjointPair_apply [StarOrderedRing A] [CompleteSpace E] [CompleteSpace F]
    (T : E → F) (S : F → E) (h : IsAdjointPair A T S) (x : E) :
    ofIsAdjointPair T S h x = T x := rfl

@[simp, grind =] lemma adjoint_ofIsAdjointPair_apply [StarOrderedRing A] [CompleteSpace E]
    [CompleteSpace F] (T : E → F) (S : F → E) (h : IsAdjointPair A T S) (y : F) :
    (ofIsAdjointPair T S h).adjoint y = S y := rfl

/-- The identity operator as a bundled `AdjointableMap`. -/
def id : AdjointableMap A E E := ⟨.id ℂ E, .id ℂ E, fun _ _ ↦ rfl⟩

lemma id_def : (id : AdjointableMap A E E) = ⟨.id ℂ E, .id ℂ E, fun _ _ ↦ rfl⟩ := rfl

@[simp, grind =] lemma id_apply (x : E) : (id : AdjointableMap A E E) x = x := rfl

@[simp, grind =] lemma toContinuousLinearMap_id :
    (id : AdjointableMap A E E).toContinuousLinearMap = .id ℂ E := rfl

@[simp, grind =] lemma adjoint_id : (id : AdjointableMap A E E).adjoint = .id ℂ E := rfl

/-- Composition of bundled `AdjointableMap`s, with `(S.comp T).adjoint = T.adjoint ∘L S.adjoint`. -/
def comp (S : AdjointableMap A F G) (T : AdjointableMap A E F) : AdjointableMap A E G :=
  ⟨S.toContinuousLinearMap ∘L T.toContinuousLinearMap, T.adjoint ∘L S.adjoint,
    fun x z ↦ (S.inner_map_left (T x) z).trans (T.inner_map_left x (S.adjoint z))⟩

lemma comp_def (S : AdjointableMap A F G) (T : AdjointableMap A E F) :
    S.comp T = ⟨S.toContinuousLinearMap ∘L T.toContinuousLinearMap, T.adjoint ∘L S.adjoint,
      fun x z ↦ (S.inner_map_left (T x) z).trans (T.inner_map_left x (S.adjoint z))⟩ := rfl

@[simp, grind =] lemma comp_apply (S : AdjointableMap A F G) (T : AdjointableMap A E F) (x : E) :
    S.comp T x = S (T x) := rfl

@[simp, grind =] lemma toContinuousLinearMap_comp (S : AdjointableMap A F G)
    (T : AdjointableMap A E F) :
    (S.comp T).toContinuousLinearMap = S.toContinuousLinearMap ∘L T.toContinuousLinearMap := rfl

@[simp, grind =] lemma adjoint_comp (S : AdjointableMap A F G) (T : AdjointableMap A E F) :
    (S.comp T).adjoint = T.adjoint ∘L S.adjoint := rfl

@[simp, grind =] lemma id_comp (T : AdjointableMap A E F) :
    (id : AdjointableMap A F F).comp T = T := ext fun _ ↦ rfl

@[simp, grind =] lemma comp_id (T : AdjointableMap A E F) :
    T.comp (id : AdjointableMap A E E) = T := ext fun _ ↦ rfl

/-- Associativity of composition for bundled adjointable maps. -/
lemma comp_assoc {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul A H]
    [CStarModule A H] (R : AdjointableMap A G H) (S : AdjointableMap A F G)
    (T : AdjointableMap A E F) : (R.comp S).comp T = R.comp (S.comp T) := ext fun _ ↦ rfl

/-- The adjoint of `T : AdjointableMap A E F` bundled as an `AdjointableMap A F E`. -/
def symm (T : AdjointableMap A E F) : AdjointableMap A F E :=
  ⟨T.adjoint, T.toContinuousLinearMap, fun y x ↦ (T.inner_map_right y x).symm⟩

lemma symm_def (T : AdjointableMap A E F) :
    T.symm = ⟨T.adjoint, T.toContinuousLinearMap, fun y x ↦ (T.inner_map_right y x).symm⟩ := rfl

@[simp, grind =] lemma symm_apply (T : AdjointableMap A E F) (y : F) : T.symm y = T.adjoint y := rfl

@[simp, grind =] lemma toContinuousLinearMap_symm (T : AdjointableMap A E F) :
    T.symm.toContinuousLinearMap = T.adjoint := rfl

@[simp, grind =] lemma adjoint_symm (T : AdjointableMap A E F) :
    T.symm.adjoint = T.toContinuousLinearMap := rfl

@[simp, grind =] lemma symm_symm (T : AdjointableMap A E F) : T.symm.symm = T := ext fun _ ↦ rfl

@[simp, grind =] lemma symm_id : (id : AdjointableMap A E E).symm = id := ext fun _ ↦ rfl

@[simp, grind =] lemma symm_comp (S : AdjointableMap A F G) (T : AdjointableMap A E F) :
    (S.comp T).symm = T.symm.comp S.symm := ext fun _ ↦ rfl

/-- Zero adjointable map. -/
instance instZero : Zero (AdjointableMap A E F) where zero := ⟨0, 0, fun _ _ ↦ by simp⟩

/-- Pointwise addition of adjointable maps. -/
instance instAdd : Add (AdjointableMap A E F) where
  add T S := ⟨T.toContinuousLinearMap + S.toContinuousLinearMap, T.adjoint + S.adjoint, fun x y ↦ by
    rw [add_apply, add_apply, inner_add_left, inner_add_right,
      T.inner_map_left', S.inner_map_left']⟩

/-- Pointwise negation of adjointable maps. -/
instance instNeg : Neg (AdjointableMap A E F) where
  neg T := ⟨-T.toContinuousLinearMap, -T.adjoint, fun x y ↦ by
    rw [neg_apply, neg_apply, inner_neg_left, inner_neg_right, T.inner_map_left']⟩

/-- Pointwise subtraction of adjointable maps. -/
instance instSub : Sub (AdjointableMap A E F) where
  sub T S := ⟨T.toContinuousLinearMap - S.toContinuousLinearMap, T.adjoint - S.adjoint, fun x y ↦ by
    rw [sub_apply, sub_apply, inner_sub_left, inner_sub_right,
      T.inner_map_left', S.inner_map_left']⟩

/-- Natural-number scalar action on adjointable maps. -/
instance instSMulNat : SMul ℕ (AdjointableMap A E F) where
  smul n T := ⟨n • T.toContinuousLinearMap, n • T.adjoint, fun x y ↦ by
    rw [smul_apply, smul_apply, ← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ,
      inner_smul_left_complex, inner_smul_right_complex, T.inner_map_left']; simp⟩

/-- Integer scalar action on adjointable maps. -/
instance instSMulInt : SMul ℤ (AdjointableMap A E F) where
  smul n T := ⟨n • T.toContinuousLinearMap, n • T.adjoint, fun x y ↦ by
    rw [smul_apply, smul_apply, ← Int.cast_smul_eq_zsmul ℂ, ← Int.cast_smul_eq_zsmul ℂ,
      inner_smul_left_complex, inner_smul_right_complex, T.inner_map_left']; simp⟩

/-- Complex scalar multiplication on `AdjointableMap A E F` (conjugate-linear on `adjoint`). -/
instance instSMulComplex : SMul ℂ (AdjointableMap A E F) where
  smul c T := ⟨c • T.toContinuousLinearMap, star c • T.adjoint, fun x y ↦ by
    rw [smul_apply, smul_apply, inner_smul_left_complex, inner_smul_right_complex,
      T.inner_map_left']⟩

@[simp, grind =] lemma zero_apply (x : E) : (0 : AdjointableMap A E F) x = 0 := rfl

@[simp, grind =] lemma add_apply (T S : AdjointableMap A E F) (x : E) : (T + S) x = T x + S x := rfl

@[simp, grind =] lemma neg_apply (T : AdjointableMap A E F) (x : E) : (-T) x = -T x := rfl

@[simp, grind =] lemma sub_apply' (T S : AdjointableMap A E F) (x : E) :
    (T - S) x = T x - S x := rfl

@[simp, grind =] lemma smul_apply' (c : ℂ) (T : AdjointableMap A E F) (x : E) :
    (c • T) x = c • T x := rfl

@[simp, grind =] lemma toContinuousLinearMap_zero :
    (0 : AdjointableMap A E F).toContinuousLinearMap = 0 := rfl

@[simp, grind =] lemma toContinuousLinearMap_add (T S : AdjointableMap A E F) :
    (T + S).toContinuousLinearMap = T.toContinuousLinearMap + S.toContinuousLinearMap := rfl

@[simp, grind =] lemma toContinuousLinearMap_neg (T : AdjointableMap A E F) :
    (-T).toContinuousLinearMap = -T.toContinuousLinearMap := rfl

@[simp, grind =] lemma toContinuousLinearMap_sub (T S : AdjointableMap A E F) :
    (T - S).toContinuousLinearMap = T.toContinuousLinearMap - S.toContinuousLinearMap := rfl

@[simp, grind =] lemma toContinuousLinearMap_smul (c : ℂ) (T : AdjointableMap A E F) :
    (c • T).toContinuousLinearMap = c • T.toContinuousLinearMap := rfl

@[simp, grind =] lemma adjoint_zero : (0 : AdjointableMap A E F).adjoint = 0 := rfl

@[simp, grind =] lemma adjoint_add (T S : AdjointableMap A E F) :
    (T + S).adjoint = T.adjoint + S.adjoint := rfl

@[simp, grind =] lemma adjoint_neg (T : AdjointableMap A E F) : (-T).adjoint = -T.adjoint := rfl

@[simp, grind =] lemma adjoint_sub (T S : AdjointableMap A E F) :
    (T - S).adjoint = T.adjoint - S.adjoint := rfl

@[simp, grind =] lemma adjoint_smul (c : ℂ) (T : AdjointableMap A E F) :
    (c • T).adjoint = star c • T.adjoint := rfl

/-- Additive group structure on `AdjointableMap A E F`. -/
instance instAddCommGroup : AddCommGroup (AdjointableMap A E F) :=
  toContinuousLinearMap_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Forgetful additive homomorphism `AdjointableMap A E F →+ (E →L[ℂ] F)`. -/
def toContinuousLinearMapAddHom : AdjointableMap A E F →+ (E →L[ℂ] F) :=
  ⟨⟨toContinuousLinearMap, rfl⟩, fun _ _ ↦ rfl⟩

@[simp, grind =] lemma toContinuousLinearMapAddHom_apply (T : AdjointableMap A E F) :
    toContinuousLinearMapAddHom T = T.toContinuousLinearMap := rfl

/-- Complex vector space structure on `AdjointableMap A E F`. -/
instance instModuleComplex : Module ℂ (AdjointableMap A E F) :=
  Function.Injective.module ℂ toContinuousLinearMapAddHom toContinuousLinearMap_injective
    fun _ _ ↦ rfl

/-- Operator norm on `AdjointableMap A E F`, induced isometrically from `E →L[ℂ] F`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (AdjointableMap A E F) :=
  NormedAddCommGroup.induced (AdjointableMap A E F) (E →L[ℂ] F)
    toContinuousLinearMapAddHom toContinuousLinearMap_injective

lemma norm_def (T : AdjointableMap A E F) : ‖T‖ = ‖T.toContinuousLinearMap‖ := rfl

@[simp, grind =] lemma norm_toContinuousLinearMap (T : AdjointableMap A E F) :
    ‖T.toContinuousLinearMap‖ = ‖T‖ := rfl

/-- Normed `ℂ`-vector space structure on `AdjointableMap A E F`. -/
noncomputable instance instNormedSpaceComplex : NormedSpace ℂ (AdjointableMap A E F) where
  norm_smul_le c T := norm_smul_le c T.toContinuousLinearMap

/-- Operator norm bound `‖T x‖ ≤ ‖T‖ * ‖x‖` for a bundled adjointable map `T`. -/
lemma le_opNorm (T : AdjointableMap A E F) (x : E) : ‖T x‖ ≤ ‖T‖ * ‖x‖ :=
  T.toContinuousLinearMap.le_opNorm x

/-- Upper bound criterion for the operator norm `‖T‖` of a bundled adjointable map `T`. -/
lemma opNorm_le_bound (T : AdjointableMap A E F) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x, ‖T x‖ ≤ M * ‖x‖) : ‖T‖ ≤ M := T.toContinuousLinearMap.opNorm_le_bound hM h

/-- Isometric norm equality `‖T.adjoint‖ = ‖T‖`. -/
@[simp, grind =] lemma norm_adjoint [StarOrderedRing A] (T : AdjointableMap A E F) :
    ‖T.adjoint‖ = ‖T‖ := by
  rw [norm_def]
  exact le_antisymm (opNorm_le_of_inner_adjoint T.isAdjointPair.symm)
    (opNorm_le_of_inner_adjoint T.isAdjointPair)

@[simp, grind =] lemma norm_symm [StarOrderedRing A] (T : AdjointableMap A E F) :
    ‖T.symm‖ = ‖T‖ := T.norm_adjoint

/-- Submultiplicativity `‖S.comp T‖ ≤ ‖S‖ * ‖T‖` of the operator norm on adjointable maps. -/
lemma norm_comp_le (S : AdjointableMap A F G) (T : AdjointableMap A E F) :
    ‖S.comp T‖ ≤ ‖S‖ * ‖T‖ := S.toContinuousLinearMap.opNorm_comp_le T.toContinuousLinearMap

private def toProdCLM (T : AdjointableMap A E F) : (E →L[ℂ] F) × (F →L[ℂ] E) :=
  (T.toContinuousLinearMap, T.adjoint)

/-- Completeness of `AdjointableMap A E F` when both `E` and `F` are complete. -/
instance instCompleteSpace [StarOrderedRing A] [CompleteSpace E] [CompleteSpace F] :
    CompleteSpace (AdjointableMap A E F) := by
  have hiso : Isometry (toProdCLM : AdjointableMap A E F → (E →L[ℂ] F) × (F →L[ℂ] E)) := by
    refine Isometry.of_dist_eq fun T S ↦ ?_
    change dist (T.toContinuousLinearMap, T.adjoint) (S.toContinuousLinearMap, S.adjoint) =
      dist T S
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm, ← adjoint_sub,
      ← toContinuousLinearMap_sub, norm_adjoint (T - S)]
    exact max_self ‖T - S‖
  rw [completeSpace_iff_isComplete_range hiso.isUniformInducing]
  apply IsClosed.isComplete
  have hrng : Set.range (toProdCLM : AdjointableMap A E F → (E →L[ℂ] F) × (F →L[ℂ] E)) =
      {p | ∀ x y, ⟪p.1 x, y⟫_A = ⟪x, p.2 y⟫_A} := by
    ext p
    exact ⟨by rintro ⟨T, rfl⟩; exact T.inner_map_left, fun hp ↦ ⟨⟨p.1, p.2, hp⟩, rfl⟩⟩
  rw [hrng]; simp only [Set.ofPred_forall]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_eq (by fun_prop) (by fun_prop)

end Normed

section CStarEnd
variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

/-- Multiplicative identity `1 = id` on `AdjointableEnd A E`. -/
instance instOne : One (AdjointableEnd A E) where one := id

/-- Operator multiplication (composition) on `AdjointableEnd A E`. -/
instance instMul : Mul (AdjointableEnd A E) where mul := comp

/-- Natural-number powers on `AdjointableEnd A E`. -/
instance instPowNat : Pow (AdjointableEnd A E) ℕ where
  pow T n := ⟨T.toContinuousLinearMap ^ n, T.adjoint ^ n, fun x y ↦ by
    induction n generalizing x y with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ' T.toContinuousLinearMap, pow_succ T.adjoint]
      exact (T.inner_map_left _ _).trans (ih _ _)⟩

/-- Natural-number cast into `AdjointableEnd A E`. -/
instance instNatCast : NatCast (AdjointableEnd A E) where natCast n := n • (1 : AdjointableEnd A E)

/-- Integer cast into `AdjointableEnd A E`. -/
instance instIntCast : IntCast (AdjointableEnd A E) where intCast n := n • (1 : AdjointableEnd A E)

lemma one_def : (1 : AdjointableEnd A E) = id := rfl

lemma mul_def (T S : AdjointableEnd A E) : T * S = T.comp S := rfl

@[simp, grind =] lemma one_apply (x : E) : (1 : AdjointableEnd A E) x = x := rfl

@[simp, grind =] lemma mul_apply (T S : AdjointableEnd A E) (x : E) : (T * S) x = T (S x) := rfl

@[simp, grind =] lemma toContinuousLinearMap_one :
    (1 : AdjointableEnd A E).toContinuousLinearMap = 1 := rfl

@[simp, grind =] lemma toContinuousLinearMap_mul (T S : AdjointableEnd A E) :
    (T * S).toContinuousLinearMap = T.toContinuousLinearMap * S.toContinuousLinearMap := rfl

@[simp, grind =] lemma adjoint_one : (1 : AdjointableEnd A E).adjoint = 1 := rfl

@[simp, grind =] lemma adjoint_mul (T S : AdjointableEnd A E) :
    (T * S).adjoint = S.adjoint * T.adjoint := rfl

/-- Unital ring structure on `AdjointableEnd A E`. -/
instance instRing : Ring (AdjointableEnd A E) :=
  toContinuousLinearMap_injective.ring _ rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun n ↦ (Nat.smul_one_eq_cast n).symm) (fun n ↦ (Int.smul_one_eq_cast n).symm)

/-- Complex algebra structure on `AdjointableEnd A E`. -/
instance instAlgebraComplex : Algebra ℂ (AdjointableEnd A E) where
  algebraMap :=
    { toFun c := c • (1 : AdjointableEnd A E)
      map_one' := one_smul ℂ (1 : AdjointableEnd A E)
      map_mul' c₁ c₂ := by ext x; exact mul_smul c₁ c₂ x
      map_zero' := zero_smul ℂ (1 : AdjointableEnd A E)
      map_add' c₁ c₂ := add_smul c₁ c₂ (1 : AdjointableEnd A E) }
  commutes' c T := by ext x; exact (map_smul T c x).symm
  smul_def' _ _ := by ext; rfl

/-- Normed ring structure on `AdjointableEnd A E`. -/
noncomputable instance instNormedRing : NormedRing (AdjointableEnd A E) where
  dist_eq := NormedAddCommGroup.dist_eq
  norm_mul_le T S := norm_mul_le T.toContinuousLinearMap S.toContinuousLinearMap

/-- Normed `ℂ`-algebra structure on `AdjointableEnd A E`. -/
noncomputable instance instNormedAlgebraComplex : NormedAlgebra ℂ (AdjointableEnd A E) where
  norm_smul_le c T := norm_smul_le c T.toContinuousLinearMap

/-- The adjoint involution `star T = T.symm` on `AdjointableEnd A E`. -/
instance instStar : Star (AdjointableEnd A E) where star := symm

lemma star_def (T : AdjointableEnd A E) : star T = T.symm := rfl

@[simp, grind =] lemma star_apply (T : AdjointableEnd A E) (x : E) : (star T) x = T.adjoint x := rfl

@[simp, grind =] lemma toContinuousLinearMap_star (T : AdjointableEnd A E) :
    (star T).toContinuousLinearMap = T.adjoint := rfl

@[simp, grind =] lemma adjoint_star (T : AdjointableEnd A E) :
    (star T).adjoint = T.toContinuousLinearMap := rfl

/-- `⋆`-ring structure on `AdjointableEnd A E`. -/
instance instStarRing : StarRing (AdjointableEnd A E) where
  star_involutive _ := ext fun _ ↦ rfl
  star_mul _ _ := ext fun _ ↦ rfl
  star_add _ _ := ext fun _ ↦ rfl

/-- `⋆`-module structure over `ℂ` on `AdjointableEnd A E`. -/
instance instStarModuleComplex : StarModule ℂ (AdjointableEnd A E) where
  star_smul _ _ := ext fun _ ↦ rfl

/-- Forgetful unital `ℂ`-algebra homomorphism `AdjointableEnd A E →ₐ[ℂ] (E →L[ℂ] E)`. -/
def toContinuousLinearMapAlgHom : AdjointableEnd A E →ₐ[ℂ] (E →L[ℂ] E) :=
  { toFun := toContinuousLinearMap, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
    map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }

@[simp, grind =] lemma toContinuousLinearMapAlgHom_apply (T : AdjointableEnd A E) :
    toContinuousLinearMapAlgHom T = T.toContinuousLinearMap := rfl

/-- The `C*`-identity `‖star T * T‖ = ‖T‖ * ‖T‖` on `AdjointableEnd A E`. -/
instance instCStarRing [StarOrderedRing A] : CStarRing (AdjointableEnd A E) where
  norm_mul_self_le T := by
    rw [← sq, ← Real.sqrt_le_sqrt_iff (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    refine opNorm_le_bound T (Real.sqrt_nonneg _) fun x ↦ ?_
    have hsq : ‖T x‖ ^ 2 ≤ (Real.sqrt ‖star T * T‖ * ‖x‖) ^ 2 := by
      calc ‖T x‖ ^ 2 = ‖⟪T x, T x⟫_A‖ := norm_sq_eq A
        _ = ‖⟪x, (star T * T) x⟫_A‖ := by rw [T.inner_map_left]; rfl
        _ ≤ ‖x‖ * ‖(star T * T) x‖ := norm_inner_le E
        _ ≤ ‖x‖ * (‖star T * T‖ * ‖x‖) := by gcongr; exact (star T * T).le_opNorm x
        _ = ‖star T * T‖ * ‖x‖ ^ 2 := by ring
        _ = (Real.sqrt ‖star T * T‖ * ‖x‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- When `E` is complete, `AdjointableEnd A E` is a unital complex `C*`-algebra. -/
noncomputable instance instCStarAlgebra [StarOrderedRing A] [CompleteSpace E] :
    CStarAlgebra (AdjointableEnd A E) where

/-- The `A`-valued positivity inequality `⟪T x, T x⟫_A ≤ ‖T‖ ^ 2 • ⟪x, x⟫_A` for any adjointable
endomorphism `T` on a complete Hilbert `C*`-module `E`. -/
theorem inner_map_self_le [StarOrderedRing A] [CompleteSpace E]
    (T : AdjointableEnd A E) (x : E) : ⟪T x, T x⟫_A ≤ ‖T‖ ^ 2 • ⟪x, x⟫_A := by
  let _ : PartialOrder (AdjointableEnd A E) := CStarAlgebra.spectralOrder (AdjointableEnd A E)
  have _ : StarOrderedRing (AdjointableEnd A E) :=
    CStarAlgebra.spectralOrderedRing (AdjointableEnd A E)
  have hle : star T * T ≤ algebraMap ℝ (AdjointableEnd A E) (‖T‖ ^ 2) :=
    CStarAlgebra.star_mul_le_algebraMap_norm_sq T
  have hnonneg : (0 : AdjointableEnd A E) ≤
      algebraMap ℝ (AdjointableEnd A E) (‖T‖ ^ 2) - star T * T := sub_nonneg.mpr hle
  let S : AdjointableEnd A E :=
    CFC.sqrt (algebraMap ℝ (AdjointableEnd A E) (‖T‖ ^ 2) - star T * T)
  have hS : star S * S = algebraMap ℝ (AdjointableEnd A E) (‖T‖ ^ 2) - star T * T := by
    rw [(CFC.sqrt_nonneg _).star_eq, CFC.sqrt_mul_sqrt_self _ hnonneg]
  have hdiff : ‖T‖ ^ 2 • ⟪x, x⟫_A - ⟪T x, T x⟫_A = ⟪S x, S x⟫_A := by
    calc ‖T‖ ^ 2 • ⟪x, x⟫_A - ⟪T x, T x⟫_A
        = ⟪x, (algebraMap ℝ (AdjointableEnd A E) (‖T‖ ^ 2) - star T * T) x⟫_A := by
          rw [sub_apply', mul_apply, star_apply, inner_sub_right, ← T.inner_map_left]
          have halg : (algebraMap ℝ (AdjointableEnd A E) (‖T‖ ^ 2)) x = (‖T‖ ^ 2 : ℝ) • x := by
            rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, smul_apply', one_apply,
              Complex.coe_smul]
          rw [halg, inner_smul_right_real]
      _ = ⟪S x, S x⟫_A := by rw [← hS, mul_apply, star_apply, ← S.inner_map_left]
  exact sub_nonneg.mp (hdiff.symm ▸ inner_self_nonneg)

end CStarEnd

section RightModuleEnd
variable {B E F : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F]

/-- Right `B`-linearity `T (op b • x) = op b • T x` of bundled adjointable maps on right Hilbert
`B`-modules. -/
@[grind =] lemma map_right_smul (T : AdjointableMap Bᵐᵒᵖ E F) (b : B) (x : E) :
    T (op b • x) = op b • T x := T.map_op_smul (op b) x

/-- Right Hilbert `B`-module positivity inequality
`unop (inner Bᵐᵒᵖ (T x) (T x)) ≤ ‖T‖ ^ 2 • unop (inner Bᵐᵒᵖ x x)`. -/
theorem unop_inner_map_self_le [StarOrderedRing B] [CompleteSpace E]
    (T : AdjointableEnd Bᵐᵒᵖ E) (x : E) :
    unop (inner Bᵐᵒᵖ (T x) (T x)) ≤ ‖T‖ ^ 2 • unop (inner Bᵐᵒᵖ x x) :=
  unop_le_unop.mpr (T.inner_map_self_le x)

end RightModuleEnd
end AdjointableMap
end CStarModule
