/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KasparovAssembly.Adjointable.Basic
public import PaperLib.Analysis.OperatorAlgebraClassification.OrderedK0
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Operator.Extend
public import TauCeti.Analysis.CStarAlgebra.Module.Self

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Imprimitivity Bimodules, Completions, Parseval Frames, and $K_0$-Classes

This module develops Rieffel's theory of $B$--$A$ imprimitivity bimodules (strong Morita
equivalence bimodules) between complex $C^*$-algebras, their completion from dense pre-imprimitivity
bimodules, finite Parseval frames over unital $C^*$-algebras, the canonical Gram-projection
$K_0$-class, homomorphism/fiber naturality, and Rieffel's trace-scaling formula.

## Main declarations

- `CStarAlgebra.leftInner`, `CStarAlgebra.rightInner`: left $B$-valued and right $A$-valued inner
  products on `[CStarModule B E]` and `[CStarModule Aᵐᵒᵖ E]`.
- `CStarAlgebra.ImprimitivityBimodule`: Rieffel $B$--$A$ imprimitivity bimodule mixin (`Prop`),
  with associativity `assoc`, fullness `full_right` / `full_left`, norm equality
  `norm_leftInner_self_eq_norm_rightInner_self`, adjointability `rightInner_left_smul` /
  `leftInner_right_smul`, and self-bimodule instance `imprimitivityBimodule_self`.
- `CStarAlgebra.PreImprimitivityBimodule`: dense pre-imprimitivity bimodule over dense
  $*$-subalgebras `B₀`, `A₀`, with completion `PreImprimitivityBimodule.Completion`, embedding
  `toCompletion`, Banach `ImprimitivityBimodule` instance, and pre-imprimitivity trace-scaling.
- `CStarAlgebra.ImprimitivityBimodule.IsParsevalFrame`, `exists_parsevalFrame`, `gramProj`,
  `isStarProjection_gramProj`, `k0OfProj_gramProj_eq`, `k0Class`,
  `k0Class_eq_k0OfProj_gramProj`: finite Parseval frames, Gram star-projection, frame independence,
  and canonical $K_0$-class in `StarProjection.OrderedK0 A`.
- `CStarAlgebra.ImprimitivityBimodule.orderedK0_map_k0Class`: functoriality / fiber naturality of
  `k0Class` along inner-product-preserving $*$-homomorphism triples.
- `CStarAlgebra.ImprimitivityBimodule.k0TraceHom_k0Class`,
  `CStarAlgebra.PreImprimitivityBimodule.k0TraceHom_k0Class`: Rieffel trace-scaling identity
  $K_0(\tau_A)([E]_0) = c$.
- `CStarAlgebra.ImprimitivityBimodule.k0Class_self`, `k0Class_complex`,
  `not_isParsevalFrame_zero_complex`: self-bimodule $K_0$-class and positive/negative witnesses.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder Matrix
open MulOpposite Filter Topology

namespace CStarAlgebra

/-! ### Left and right inner products and `ImprimitivityBimodule` -/

section InnerDefs
variable (B A : Type*) {E : Type*}

/-- Left `B`-valued inner product `leftInner B x y = ⟪y, x⟫_B` on a left Hilbert `B`-module,
linear in the first variable and conjugate-linear in the second. -/
def leftInner [Inner B E] (x y : E) : B := inner B y x
/-- Definitional equation for `CStarAlgebra.leftInner`. -/
lemma leftInner_def [Inner B E] (x y : E) : leftInner B x y = inner B y x := rfl

/-- Right `A`-valued inner product `rightInner A x y = unop ⟪x, y⟫_{Aᵐᵒᵖ}` on a right Hilbert
`A`-module, conjugate-linear in the first variable and linear in the second. -/
def rightInner [Inner Aᵐᵒᵖ E] (x y : E) : A := unop (inner Aᵐᵒᵖ x y)
/-- Definitional equation for `CStarAlgebra.rightInner`. -/
lemma rightInner_def [Inner Aᵐᵒᵖ E] (x y : E) : rightInner A x y = unop (inner Aᵐᵒᵖ x y) := rfl
end InnerDefs

section InnerAPI
variable {B A E : Type*}

section LeftAlg
variable [NonUnitalRing B] [StarRing B] [Module ℂ B] [PartialOrder B] [Norm B]
  [AddCommGroup E] [Module ℂ E] [SMul B E] [Norm E] [CStarModule B E]

@[simp, grind =] lemma leftInner_add_left (x y z : E) :
    leftInner B (x + y) z = leftInner B x z + leftInner B y z := by simp [leftInner_def]
@[simp, grind =] lemma leftInner_add_right (x y z : E) :
    leftInner B x (y + z) = leftInner B x y + leftInner B x z := by simp [leftInner_def]
@[simp, grind =] lemma leftInner_smul_left (b : B) (x y : E) :
    leftInner B (b • x) y = b * leftInner B x y := by simp [leftInner_def]
@[simp, grind =] lemma leftInner_smul_right (b : B) (x y : E) :
    leftInner B x (b • y) = leftInner B x y * star b := by simp [leftInner_def]
@[simp, grind =] lemma leftInner_smul_left_complex (c : ℂ) (x y : E) :
    leftInner B (c • x) y = c • leftInner B x y := by simp [leftInner_def]
@[simp, grind =] lemma star_leftInner (x y : E) : star (leftInner B x y) = leftInner B y x := by
  simp [leftInner_def]
/-- Positivity `0 ≤ leftInner B x x` of the left inner product. -/
lemma leftInner_self_nonneg (x : E) : 0 ≤ leftInner B x x := CStarModule.inner_self_nonneg
@[simp, grind =] lemma leftInner_self_eq_zero_iff (x : E) : leftInner B x x = 0 ↔ x = 0 :=
  CStarModule.inner_self

section LeftStarModule
variable [StarModule ℂ B]
@[simp, grind =] lemma leftInner_zero_left (y : E) : leftInner B (0 : E) y = 0 := by
  simp [leftInner_def]
@[simp, grind =] lemma leftInner_zero_right (x : E) : leftInner B x (0 : E) = 0 := by
  simp [leftInner_def]
@[simp, grind =] lemma leftInner_neg_left (x y : E) : leftInner B (-x) y = -leftInner B x y := by
  simp [leftInner_def]
@[simp, grind =] lemma leftInner_neg_right (x y : E) : leftInner B x (-y) = -leftInner B x y := by
  simp [leftInner_def]
@[simp, grind =] lemma leftInner_sub_left (x y z : E) :
    leftInner B (x - y) z = leftInner B x z - leftInner B y z := by simp [leftInner_def]
@[simp, grind =] lemma leftInner_sub_right (x y z : E) :
    leftInner B x (y - z) = leftInner B x y - leftInner B x z := by simp [leftInner_def]
@[simp, grind =] lemma leftInner_smul_right_complex (c : ℂ) (x y : E) :
    leftInner B x (c • y) = star c • leftInner B x y := by simp [leftInner_def]
@[simp] lemma leftInner_sum_left {ι : Type*} (s : Finset ι) (x : ι → E) (y : E) :
    leftInner B (∑ i ∈ s, x i) y = ∑ i ∈ s, leftInner B (x i) y := by simp [leftInner_def]
@[simp] lemma leftInner_sum_right {ι : Type*} (s : Finset ι) (x : E) (y : ι → E) :
    leftInner B x (∑ i ∈ s, y i) = ∑ i ∈ s, leftInner B x (y i) := by simp [leftInner_def]
end LeftStarModule
end LeftAlg

section RightAlg
variable [NonUnitalSeminormedRing A] [StarRing A] [Module ℂ A] [PartialOrder A]
  [AddCommGroup E] [Module ℂ E] [SMul Aᵐᵒᵖ E] [Norm E] [CStarModule Aᵐᵒᵖ E]

@[simp, grind =] lemma rightInner_add_left (x y z : E) :
    rightInner A (x + y) z = rightInner A x z + rightInner A y z := by simp [rightInner_def]
@[simp, grind =] lemma rightInner_add_right (x y z : E) :
    rightInner A x (y + z) = rightInner A x y + rightInner A x z := by simp [rightInner_def]
@[simp, grind =] lemma rightInner_smul_right (a : A) (x y : E) :
    rightInner A x (op a • y) = rightInner A x y * a := by simp [rightInner_def]
@[simp, grind =] lemma rightInner_smul_left (a : A) (x y : E) :
    rightInner A (op a • x) y = star a * rightInner A x y := by simp [rightInner_def]
@[simp, grind =] lemma rightInner_smul_right_complex (c : ℂ) (x y : E) :
    rightInner A x (c • y) = c • rightInner A x y := by simp [rightInner_def]
@[simp, grind =] lemma star_rightInner (x y : E) : star (rightInner A x y) = rightInner A y x := by
  rw [rightInner_def, rightInner_def, ← unop_star, CStarModule.star_inner]
/-- Positivity `0 ≤ rightInner A x x` of the right inner product. -/
lemma rightInner_self_nonneg (x : E) : 0 ≤ rightInner A x x :=
  MulOpposite.unop_nonneg.mpr CStarModule.inner_self_nonneg
@[simp, grind =] lemma rightInner_self_eq_zero_iff (x : E) :
    rightInner A x x = 0 ↔ x = 0 := by rw [rightInner_def, unop_eq_zero_iff, CStarModule.inner_self]

section RightStarModule
variable [StarModule ℂ A]
@[simp, grind =] lemma rightInner_zero_left (y : E) : rightInner A (0 : E) y = 0 := by
  simp [rightInner_def]
@[simp, grind =] lemma rightInner_zero_right (x : E) : rightInner A x (0 : E) = 0 := by
  simp [rightInner_def]
@[simp, grind =] lemma rightInner_neg_left (x y : E) : rightInner A (-x) y = -rightInner A x y := by
  simp [rightInner_def]
@[simp, grind =] lemma rightInner_neg_right (x y : E) :
    rightInner A x (-y) = -rightInner A x y := by simp [rightInner_def]
@[simp, grind =] lemma rightInner_sub_left (x y z : E) :
    rightInner A (x - y) z = rightInner A x z - rightInner A y z := by simp [rightInner_def]
@[simp, grind =] lemma rightInner_sub_right (x y z : E) :
    rightInner A x (y - z) = rightInner A x y - rightInner A x z := by simp [rightInner_def]
@[simp, grind =] lemma rightInner_smul_left_complex (c : ℂ) (x y : E) :
    rightInner A (c • x) y = star c • rightInner A x y := by simp [rightInner_def]
@[simp] lemma rightInner_sum_left {ι : Type*} (s : Finset ι) (x : ι → E) (y : E) :
    rightInner A (∑ i ∈ s, x i) y = ∑ i ∈ s, rightInner A (x i) y := by simp [rightInner_def]
@[simp] lemma rightInner_sum_right {ι : Type*} (s : Finset ι) (x : E) (y : ι → E) :
    rightInner A x (∑ i ∈ s, y i) = ∑ i ∈ s, rightInner A x (y i) := by simp [rightInner_def]
end RightStarModule
end RightAlg

section ContinuousInner
variable [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Cauchy–Schwarz norm bound for the left inner product. -/
lemma norm_leftInner_le [SMul B E] [CStarModule B E] (x y : E) : ‖leftInner B x y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [leftInner_def, mul_comm]; exact CStarModule.norm_inner_le E
/-- Cauchy–Schwarz norm bound for the right inner product. -/
lemma norm_rightInner_le [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] (x y : E) :
    ‖rightInner A x y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [rightInner_def, MulOpposite.norm_unop]; exact CStarModule.norm_inner_le E
@[continuity, fun_prop] lemma continuous_leftInner [SMul B E] [CStarModule B E] :
    Continuous (fun p : E × E ↦ leftInner B p.1 p.2) :=
  (CStarModule.continuous_inner (A := B) (E := E)).comp continuous_swap
@[continuity, fun_prop] lemma continuous_rightInner [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] :
    Continuous (fun p : E × E ↦ rightInner A p.1 p.2) :=
  MulOpposite.continuous_unop.comp (CStarModule.continuous_inner (A := Aᵐᵒᵖ) (E := E))
end ContinuousInner
end InnerAPI

/-- A Rieffel $B$--$A$ *imprimitivity bimodule* is a Banach complex $B$--$A$ bimodule `E`
equipped with full left $B$-valued and right $A$-valued Hilbert $C^*$-module structures sharing
the same norm and linked by `leftInner B x y • z = op (rightInner A y z) • x`. -/
class ImprimitivityBimodule (B A E : Type*)
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [SMul B E] [IsScalarTower ℂ B E] [CStarModule B E]
    [SMul Aᵐᵒᵖ E] [IsScalarTower ℂ Aᵐᵒᵖ E] [SMulCommClass B Aᵐᵒᵖ E]
    [CStarModule Aᵐᵒᵖ E] : Prop where
  /-- Rieffel associativity `⟨x, y⟩_B • z = x • ⟨y, z⟩_A`. -/
  assoc : ∀ x y z : E, leftInner B x y • z = op (rightInner A y z) • x
  /-- Right fullness: the closed complex linear span of `{rightInner A x y}` is `⊤`. -/
  full_right :
    (Submodule.span ℂ (Set.range fun p : E × E ↦ rightInner A p.1 p.2)).topologicalClosure = ⊤
  /-- Left fullness: the closed complex linear span of `{leftInner B x y}` is `⊤`. -/
  full_left :
    (Submodule.span ℂ (Set.range fun p : E × E ↦ leftInner B p.1 p.2)).topologicalClosure = ⊤

namespace ImprimitivityBimodule

section NormCompat
variable {B A E : Type*}
  [NonUnitalCStarAlgebra B] [PartialOrder B] [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [SMul B E] [CStarModule B E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E]

/-- Equality of left and right self-inner-product norms
`‖leftInner B x x‖ = ‖rightInner A x x‖`, expressing norm compatibility on a bimodule. -/
lemma norm_leftInner_self_eq_norm_rightInner_self (x : E) :
    ‖leftInner B x x‖ = ‖rightInner A x x‖ := by
  rw [leftInner_def, ← CStarModule.norm_sq_eq B, rightInner_def, MulOpposite.norm_unop,
    ← CStarModule.norm_sq_eq Aᵐᵒᵖ]
end NormCompat

section General
variable {B A E : Type*}
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [SMul B E] [IsScalarTower ℂ B E] [CStarModule B E]
  [SMul Aᵐᵒᵖ E] [IsScalarTower ℂ Aᵐᵒᵖ E] [SMulCommClass B Aᵐᵒᵖ E]
  [CStarModule Aᵐᵒᵖ E]

/-- Adjointability of the left action with respect to the right inner product:
`rightInner A (b • x) y = rightInner A x (star b • y)`. -/
lemma rightInner_left_smul [ImprimitivityBimodule B A E] (b : B) (x y : E) :
    rightInner A (b • x) y = rightInner A x (star b • y) := by
  let S : Submodule ℂ B :=
    { carrier := {b : B | rightInner A (b • x) y = rightInner A x (star b • y)}
      add_mem' := fun {b₁ b₂} h₁ h₂ ↦ by
        simp only [Set.mem_ofPred_eq, CStarModule.add_op_smul, star_add, rightInner_add_left,
          rightInner_add_right] at h₁ h₂ ⊢; rw [h₁, h₂]
      zero_mem' := by simp
      smul_mem' := fun c b hb ↦ by
        simp only [Set.mem_ofPred_eq] at hb ⊢
        rw [CStarModule.complex_smul_op_smul, star_smul, CStarModule.complex_smul_op_smul,
          rightInner_smul_left_complex, rightInner_smul_right_complex, hb] }
  have hact : ∀ u : E, Continuous fun b : B ↦ b • u := fun u ↦
    (LinearMap.mkContinuous
      ({ toFun := fun b : B ↦ b • u
         map_add' := fun b₁ b₂ ↦ CStarModule.add_op_smul b₁ b₂ u
         map_smul' := fun c b ↦ by
           simpa only [RingHom.id_apply] using CStarModule.complex_smul_op_smul c b u } :
        B →ₗ[ℂ] E)
      ‖u‖ fun b ↦ by rw [mul_comm]; exact CStarModule.norm_smul_le b u).continuous
  have hS_closed : IsClosed (S : Set B) :=
    isClosed_eq ((continuous_rightInner (A := A) (E := E)).comp ((hact x).prodMk continuous_const))
      ((continuous_rightInner (A := A) (E := E)).comp
        (continuous_const.prodMk ((hact y).comp continuous_star)))
  have hle : Submodule.span ℂ (Set.range fun p : E × E ↦ leftInner B p.1 p.2) ≤ S := by
    refine Submodule.span_le.mpr ?_; rintro _ ⟨⟨z, w⟩, rfl⟩
    change rightInner A (leftInner B z w • x) y = rightInner A x (star (leftInner B z w) • y)
    rw [ImprimitivityBimodule.assoc (B := B) (A := A), star_leftInner,
      ImprimitivityBimodule.assoc (B := B) (A := A), rightInner_smul_left, rightInner_smul_right,
      star_rightInner]
  have htop : S = ⊤ := eq_top_iff.mpr <| by
    rw [← ImprimitivityBimodule.full_left (B := B) (A := A) (E := E)]
    exact Submodule.topologicalClosure_minimal _ hle hS_closed
  exact show b ∈ S from htop.symm ▸ Submodule.mem_top

/-- Adjointability of the right action with respect to the left inner product:
`leftInner B (op a • x) y = leftInner B x (op (star a) • y)`. -/
lemma leftInner_right_smul [ImprimitivityBimodule B A E] (a : A) (x y : E) :
    leftInner B (op a • x) y = leftInner B x (op (star a) • y) := by
  let S : Submodule ℂ A :=
    { carrier := {a : A | leftInner B (op a • x) y = leftInner B x (op (star a) • y)}
      add_mem' := fun {a₁ a₂} h₁ h₂ ↦ by
        simp only [Set.mem_ofPred_eq, op_add, CStarModule.add_op_smul, star_add,
          leftInner_add_left, leftInner_add_right] at h₁ h₂ ⊢; rw [h₁, h₂]
      zero_mem' := by simp
      smul_mem' := fun c a ha ↦ by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [op_smul, CStarModule.complex_smul_op_smul, star_smul, op_smul,
          CStarModule.complex_smul_op_smul, leftInner_smul_left_complex,
          leftInner_smul_right_complex, star_star, ha] }
  have hact : ∀ u : E, Continuous fun a : A ↦ op a • u := fun u ↦
    (LinearMap.mkContinuous
      ({ toFun := fun a : A ↦ op a • u
         map_add' := fun a₁ a₂ ↦ by rw [op_add, CStarModule.add_op_smul]
         map_smul' := fun c a ↦ by
           simpa only [RingHom.id_apply, op_smul] using
             CStarModule.complex_smul_op_smul c (op a) u } :
        A →ₗ[ℂ] E)
      ‖u‖ fun a ↦ CStarModule.norm_right_smul_le a u).continuous
  have hS_closed : IsClosed (S : Set A) :=
    isClosed_eq ((continuous_leftInner (B := B) (E := E)).comp ((hact x).prodMk continuous_const))
      ((continuous_leftInner (B := B) (E := E)).comp
        (continuous_const.prodMk ((hact y).comp continuous_star)))
  have hle : Submodule.span ℂ (Set.range fun p : E × E ↦ rightInner A p.1 p.2) ≤ S := by
    refine Submodule.span_le.mpr ?_; rintro _ ⟨⟨z, w⟩, rfl⟩
    change leftInner B (op (rightInner A z w) • x) y =
      leftInner B x (op (star (rightInner A z w)) • y)
    rw [← ImprimitivityBimodule.assoc (B := B) (A := A), star_rightInner,
      ← ImprimitivityBimodule.assoc (B := B) (A := A), leftInner_smul_left, leftInner_smul_right,
      star_leftInner]
  have htop : S = ⊤ := eq_top_iff.mpr <| by
    rw [← ImprimitivityBimodule.full_right (B := B) (A := A) (E := E)]
    exact Submodule.topologicalClosure_minimal _ hle hS_closed
  exact show a ∈ S from htop.symm ▸ Submodule.mem_top
end General

section Self
variable (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Every complex $C^*$-algebra `A` is canonically an $A$--$A$ imprimitivity bimodule over
itself, with `leftInner A x y = x * star y` and `rightInner A x y = star x * y`. -/
instance imprimitivityBimodule_self : ImprimitivityBimodule A A A where
  assoc x y z := by change (x * star y) * z = x * (star y * z); rw [mul_assoc]
  full_right := CStarModule.topologicalClosure_span_range_unop_inner_mulOpposite
  full_left := by
    have hdense : Dense (Set.range fun p : A × A ↦ leftInner A p.1 p.2) := by
      have hl := CStarAlgebra.increasingApproximateUnit A
      have := hl.neBot
      refine fun y ↦ mem_closure_of_tendsto (hl.tendsto_mul_left y) ?_
      filter_upwards [hl.eventually_star_eq] with e he
      exact ⟨(y, e), by change y * star e = y * e; rw [he]⟩
    exact Submodule.dense_iff_topologicalClosure_eq_top.mp (hdense.mono Submodule.subset_span)
end Self

end ImprimitivityBimodule

/-! ### Pre-imprimitivity bimodules and completion engine -/

/-- A *pre-imprimitivity bimodule* over dense unital $*$-subalgebras `B₀ : StarSubalgebra ℂ B`
and `A₀ : StarSubalgebra ℂ A` of unital $C^*$-algebras `B` and `A` is a complex `B₀`--`A₀`
bimodule `E₀` equipped with compatible `B₀`-valued and `A₀`-valued inner products satisfying
Rieffel associativity, boundedness of both actions, and dense fullness in `B` and `A`. -/
structure PreImprimitivityBimodule
    (B A : Type*) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (B₀ : StarSubalgebra ℂ B) (A₀ : StarSubalgebra ℂ A)
    (E₀ : Type*) [AddCommGroup E₀] [Module ℂ E₀] where
  /-- Density of the $*$-subalgebra `B₀` in `B`. -/
  dense_B₀ : Dense (B₀ : Set B)
  /-- Density of the $*$-subalgebra `A₀` in `A`. -/
  dense_A₀ : Dense (A₀ : Set A)
  /-- Left `B₀`-module structure on `E₀`. -/
  leftModule : Module B₀ E₀
  /-- Compatibility of `ℂ` and `B₀` actions on `E₀`. -/
  leftTower : @IsScalarTower ℂ B₀ E₀ _ leftModule.toSMul _
  /-- Right `A₀`-module structure on `E₀` (via `A₀ᵐᵒᵖ`). -/
  rightModule : Module A₀ᵐᵒᵖ E₀
  /-- Compatibility of `ℂ` and `A₀ᵐᵒᵖ` actions on `E₀`. -/
  rightTower : @IsScalarTower ℂ A₀ᵐᵒᵖ E₀ _ rightModule.toSMul _
  /-- Commutativity of the left `B₀` and right `A₀ᵐᵒᵖ` actions on `E₀`. -/
  bimoduleComm : @SMulCommClass B₀ A₀ᵐᵒᵖ E₀ leftModule.toSMul rightModule.toSMul
  /-- Left `B₀`-valued inner product (linear in first slot, conjugate-linear in second). -/
  leftInner₀ : E₀ → E₀ → B₀
  /-- Right `A₀`-valued inner product (conjugate-linear in first slot, linear in second). -/
  rightInner₀ : E₀ → E₀ → A₀
  /-- Additivity of `leftInner₀` in its first argument. -/
  leftInner₀_add_left : ∀ x y z, leftInner₀ (x + y) z = leftInner₀ x z + leftInner₀ y z
  /-- `B₀`-linearity of `leftInner₀` in its first argument. -/
  leftInner₀_smul_left : ∀ (b : B₀) (x y : E₀),
    leftInner₀ (@HSMul.hSMul _ _ _ (@instHSMul _ _ leftModule.toSMul) b x) y = b * leftInner₀ x y
  /-- `ℂ`-linearity of `leftInner₀` in its first argument. -/
  leftInner₀_smul_left_complex : ∀ (c : ℂ) (x y : E₀), leftInner₀ (c • x) y = c • leftInner₀ x y
  /-- Adjoint symmetry of `leftInner₀`. -/
  star_leftInner₀ : ∀ x y, star (leftInner₀ x y) = leftInner₀ y x
  /-- Positivity of `leftInner₀ x x` in `B`. -/
  leftInner₀_self_nonneg : ∀ x, (0 : B) ≤ (leftInner₀ x x : B)
  /-- Additivity of `rightInner₀` in its second argument. -/
  rightInner₀_add_right : ∀ x y z, rightInner₀ x (y + z) = rightInner₀ x y + rightInner₀ x z
  /-- `A₀`-linearity of `rightInner₀` in its second argument. -/
  rightInner₀_smul_right : ∀ (a : A₀) (x y : E₀),
    rightInner₀ x (@HSMul.hSMul _ _ _ (@instHSMul _ _ rightModule.toSMul) (op a) y) =
      rightInner₀ x y * a
  /-- `ℂ`-linearity of `rightInner₀` in its second argument. -/
  rightInner₀_smul_right_complex : ∀ (c : ℂ) (x y : E₀),
    rightInner₀ x (c • y) = c • rightInner₀ x y
  /-- Adjoint symmetry of `rightInner₀`. -/
  star_rightInner₀ : ∀ x y, star (rightInner₀ x y) = rightInner₀ y x
  /-- Positivity of `rightInner₀ x x` in `A`. -/
  rightInner₀_self_nonneg : ∀ x, (0 : A) ≤ (rightInner₀ x x : A)
  /-- Rieffel associativity on `E₀`. -/
  assoc₀ : ∀ x y z : E₀,
    @HSMul.hSMul _ _ _ (@instHSMul _ _ leftModule.toSMul) (leftInner₀ x y) z =
      @HSMul.hSMul _ _ _ (@instHSMul _ _ rightModule.toSMul) (op (rightInner₀ y z)) x
  /-- Boundedness of the left `B₀`-action in the right inner product. -/
  rightInner₀_left_smul_le : ∀ (b : B₀) (x : E₀),
    (rightInner₀ (@HSMul.hSMul _ _ _ (@instHSMul _ _ leftModule.toSMul) b x)
      (@HSMul.hSMul _ _ _ (@instHSMul _ _ leftModule.toSMul) b x) : A) ≤
      ‖(b : B)‖ ^ 2 • (rightInner₀ x x : A)
  /-- Boundedness of the right `A₀`-action in the left inner product. -/
  leftInner₀_right_smul_le : ∀ (a : A₀) (x : E₀),
    (leftInner₀ (@HSMul.hSMul _ _ _ (@instHSMul _ _ rightModule.toSMul) (op a) x)
      (@HSMul.hSMul _ _ _ (@instHSMul _ _ rightModule.toSMul) (op a) x) : B) ≤
      ‖(a : A)‖ ^ 2 • (leftInner₀ x x : B)
  /-- Right fullness of `{rightInner₀ x y}` in `A`. -/
  full_right₀ :
    (Submodule.span ℂ (Set.range fun p : E₀ × E₀ ↦ (rightInner₀ p.1 p.2 : A))).topologicalClosure =
      ⊤
  /-- Left fullness of `{leftInner₀ x y}` in `B`. -/
  full_left₀ :
    (Submodule.span ℂ (Set.range fun p : E₀ × E₀ ↦ (leftInner₀ p.1 p.2 : B))).topologicalClosure = ⊤

namespace PreImprimitivityBimodule

variable {B A : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {B₀ : StarSubalgebra ℂ B} {A₀ : StarSubalgebra ℂ A}
  {E₀ : Type*} [AddCommGroup E₀] [Module ℂ E₀]
  (P : PreImprimitivityBimodule B A B₀ A₀ E₀)

/-- Type synonym of `E₀` equipped with the pre-imprimitivity seminorm `√‖rightInner₀ x x‖`. -/
@[nolint unusedArguments]
def PreSpace (_P : PreImprimitivityBimodule B A B₀ A₀ E₀) : Type _ := E₀

instance instAddCommGroupPreSpace : AddCommGroup P.PreSpace := inferInstanceAs (AddCommGroup E₀)
instance instModuleComplexPreSpace : Module ℂ P.PreSpace := inferInstanceAs (Module ℂ E₀)

/-- Canonical `ℂ`-linear identification `E₀ ≃ₗ[ℂ] P.PreSpace`. -/
def toPreSpace : E₀ ≃ₗ[ℂ] P.PreSpace := LinearEquiv.refl ℂ E₀
/-- Definitional equation for `PreImprimitivityBimodule.toPreSpace`. -/
lemma toPreSpace_def : P.toPreSpace = LinearEquiv.refl ℂ E₀ := rfl

private lemma leftInner₀_add_right (x y z : E₀) :
    P.leftInner₀ x (y + z) = P.leftInner₀ x y + P.leftInner₀ x z := by
  rw [← star_star (P.leftInner₀ x _), P.star_leftInner₀, P.leftInner₀_add_left,
    star_add, P.star_leftInner₀, P.star_leftInner₀]
private lemma leftInner₀_smul_right_complex (c : ℂ) (x y : E₀) :
    P.leftInner₀ x (c • y) = star c • P.leftInner₀ x y := by
  rw [← star_star (P.leftInner₀ x _), P.star_leftInner₀, P.leftInner₀_smul_left_complex,
    star_smul, P.star_leftInner₀]
private lemma leftInner₀_smul_right (b : B₀) (x y : E₀) :
    P.leftInner₀ x (@HSMul.hSMul _ _ _ (@instHSMul _ _ P.leftModule.toSMul) b y) =
      P.leftInner₀ x y * star b := by
  rw [← star_star (P.leftInner₀ x _), P.star_leftInner₀, P.leftInner₀_smul_left, star_mul,
    P.star_leftInner₀]
private lemma rightInner₀_add_left (x y z : E₀) :
    P.rightInner₀ (x + y) z = P.rightInner₀ x z + P.rightInner₀ y z := by
  rw [← star_star (P.rightInner₀ _ z), P.star_rightInner₀, P.rightInner₀_add_right,
    star_add, P.star_rightInner₀, P.star_rightInner₀]
private lemma rightInner₀_smul_left_complex (c : ℂ) (x y : E₀) :
    P.rightInner₀ (c • x) y = star c • P.rightInner₀ x y := by
  rw [← star_star (P.rightInner₀ _ y), P.star_rightInner₀, P.rightInner₀_smul_right_complex,
    star_smul, P.star_rightInner₀]
private lemma rightInner₀_smul_left (a : A₀) (x y : E₀) :
    P.rightInner₀ (@HSMul.hSMul _ _ _ (@instHSMul _ _ P.rightModule.toSMul) (op a) x) y =
      star a * P.rightInner₀ x y := by
  rw [← star_star (P.rightInner₀ _ y), P.star_rightInner₀, P.rightInner₀_smul_right,
    star_mul, P.star_rightInner₀]

private lemma eq_zero_of_forall_pos_smul_le {C : Type*} [NonUnitalCStarAlgebra C]
    [PartialOrder C] [StarOrderedRing C] {a b : C} (ha : 0 ≤ a)
    (hbd : ∀ t : ℝ, 0 < t → (2 * t) • a ≤ b) : a = 0 := by
  refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _))
  rw [zero_add]
  let t : ℝ := (‖b‖ + 1) / (2 * ε); have h2t : 0 < 2 * t := by positivity
  have hle : a ≤ (2 * t)⁻¹ • b := by
    have := smul_le_smul_of_nonneg_left (hbd t (by positivity)) (inv_nonneg.mpr h2t.le)
    rwa [smul_smul, inv_mul_cancel₀ h2t.ne', one_smul] at this
  calc ‖a‖ ≤ ‖(2 * t)⁻¹ • b‖ := CStarAlgebra.norm_le_norm_of_le_of_nonneg hle ha
    _ = (2 * t)⁻¹ * ‖b‖ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    _ ≤ (2 * t)⁻¹ * (‖b‖ + 1) := by gcongr; linarith
    _ = ε := by dsimp [t]; field_simp

private lemma preInner_cauchy_schwarz {C C₀ E : Type*} [NonUnitalCStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] [SMul ℂ C₀] [AddCommGroup E] [Module ℂ E]
    (ι : C₀ → C) (hι_smul : ∀ (c : ℂ) (a : C₀), ι (c • a) = c • ι a)
    (s : C₀ → E → E) (f : E → E → C₀)
    (hadd_l : ∀ x y z, ι (f (x + y) z) = ι (f x z) + ι (f y z))
    (hadd_r : ∀ x y z, ι (f x (y + z)) = ι (f x y) + ι (f x z))
    (hsmul_l_c : ∀ (c : ℂ) x y, ι (f (c • x) y) = star c • ι (f x y))
    (hsmul_r_c : ∀ (c : ℂ) x y, ι (f x (c • y)) = c • ι (f x y))
    (hsmul_l : ∀ c x y, ι (f (s c x) y) = star (ι c) * ι (f x y))
    (hsmul_r : ∀ c x y, ι (f x (s c y)) = ι (f x y) * ι c)
    (hstar : ∀ x y, star (ι (f x y)) = ι (f y x)) (hnn : ∀ x, 0 ≤ ι (f x x))
    (x y : E) : ‖ι (f x y)‖ ≤ √‖ι (f x x)‖ * √‖ι (f y y)‖ := by
  have hsub_l : ∀ u v w, ι (f (u - v) w) = ι (f u w) - ι (f v w) := fun u v w ↦ by
    have h : ι (f (-v) w) = -ι (f v w) := by simpa using hsmul_l_c (-1) v w
    rw [sub_eq_add_neg, hadd_l, h, ← sub_eq_add_neg]
  have hsub_r : ∀ u v w, ι (f u (v - w)) = ι (f u v) - ι (f u w) := fun u v w ↦ by
    have h : ι (f u (-w)) = -ι (f u w) := by simpa using hsmul_r_c (-1) u w
    rw [sub_eq_add_neg, hadd_r, h, ← sub_eq_add_neg]
  have hmul_le : ι (f y x) * ι (f x y) ≤ ‖ι (f x x)‖ • ι (f y y) := by
    by_cases hx : ‖ι (f x x)‖ = 0
    · have hx0 : ι (f x x) = 0 := norm_eq_zero.mp hx
      have hpos_prod : 0 ≤ ι (f y x) * ι (f x y) := by
        rw [← hstar x y]; exact star_mul_self_nonneg _
      have hzero : ι (f y x) * ι (f x y) = 0 := by
        refine eq_zero_of_forall_pos_smul_le hpos_prod (b := ι (f y y)) fun t _ ↦ ?_
        have hpos := hnn (s ((-t : ℂ) • f x y) x + y)
        rw [hadd_l, hadd_r, hadd_r, hsmul_l, hsmul_l, hsmul_r, hsmul_r, hx0, zero_mul, mul_zero,
          zero_add, hι_smul, star_smul, Complex.star_def, ← Complex.ofReal_neg,
          Complex.conj_ofReal, hstar, smul_mul_assoc, mul_smul_comm, Complex.coe_smul,
          ← add_assoc, ← add_smul,
          show (-t + -t) • (ι (f y x) * ι (f x y)) = -((2 * t) • (ι (f y x) * ι (f x y))) by
            rw [← neg_smul]; congr 1; ring,
          neg_add_eq_sub, sub_nonneg] at hpos
        exact hpos
      rw [hzero, hx, zero_smul]
    · have hxpos : 0 < ‖ι (f x x)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
      let r : ℝ := ‖ι (f x x)‖
      have hpos := hnn (s (f x y) x - (r : ℂ) • y)
      rw [hsub_l, hsub_r, hsub_r, hsmul_l, hsmul_l, hsmul_r, hsmul_r_c, hsmul_l_c, hsmul_l_c,
        hsmul_r, hsmul_r_c] at hpos
      simp only [Complex.star_def, Complex.conj_ofReal, Complex.coe_smul, mul_smul_comm] at hpos
      have hconj : star (ι (f x y)) * (ι (f x x) * ι (f x y)) ≤
          r • (star (ι (f x y)) * ι (f x y)) := by
        rw [← mul_assoc]
        exact CStarAlgebra.star_left_conjugate_le_norm_smul (ι (f x y)) (ι (f x x))
          (IsSelfAdjoint.of_nonneg (hnn x))
      have hle : (0 : C) ≤ r • (star (ι (f x y)) * ι (f x y)) -
          r • (star (ι (f x y)) * ι (f x y)) -
          (r • (ι (f y x) * ι (f x y)) - r • (r • ι (f y y))) := hpos.trans (by gcongr)
      rw [hstar] at hle
      have hsimpl : r • (ι (f y x) * ι (f x y)) - r • (ι (f y x) * ι (f x y)) -
          (r • (ι (f y x) * ι (f x y)) - r • (r • ι (f y y))) =
          r • (r • ι (f y y)) - r • (ι (f y x) * ι (f x y)) := by abel
      rw [hsimpl, sub_nonneg] at hle
      exact (smul_le_smul_iff_of_pos_left hxpos).mp hle
  have hsq : ‖ι (f x y)‖ ^ 2 ≤ (√‖ι (f x x)‖ * √‖ι (f y y)‖) ^ 2 := by
    calc ‖ι (f x y)‖ ^ 2 = ‖ι (f y x) * ι (f x y)‖ := by
          rw [← hstar x y, CStarRing.norm_star_mul_self, sq]
      _ ≤ ‖‖ι (f x x)‖ • ι (f y y)‖ :=
          CStarAlgebra.norm_le_norm_of_le_of_nonneg hmul_le
            (by rw [← hstar x y]; exact star_mul_self_nonneg _)
      _ = (√‖ι (f x x)‖ * √‖ι (f y y)‖) ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), mul_pow,
            Real.sq_sqrt (norm_nonneg _), Real.sq_sqrt (norm_nonneg _)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- Cauchy–Schwarz norm bound for `P.rightInner₀`. -/
lemma norm_rightInner₀_le (x y : E₀) :
    ‖(P.rightInner₀ x y : A)‖ ≤ √‖(P.rightInner₀ x x : A)‖ * √‖(P.rightInner₀ y y : A)‖ := by
  let _ : Module A₀ᵐᵒᵖ E₀ := P.rightModule
  exact preInner_cauchy_schwarz (C := A) (C₀ := A₀) (fun a ↦ (a : A)) (fun _ _ ↦ rfl)
    (fun a u ↦ op a • u) P.rightInner₀
    (fun _ _ _ ↦ by rw [P.rightInner₀_add_left]; rfl)
    (fun _ _ _ ↦ by rw [P.rightInner₀_add_right]; rfl)
    (fun _ _ _ ↦ by rw [P.rightInner₀_smul_left_complex]; rfl)
    (fun _ _ _ ↦ by rw [P.rightInner₀_smul_right_complex]; rfl)
    (fun _ _ _ ↦ by rw [P.rightInner₀_smul_left]; rfl)
    (fun _ _ _ ↦ by rw [P.rightInner₀_smul_right]; rfl)
    (fun _ _ ↦ by rw [← StarMemClass.coe_star, P.star_rightInner₀])
    P.rightInner₀_self_nonneg x y

private lemma norm_le_of_cube_le {C : Type*} [NonUnitalCStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] {a : C} {c : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hcube : a * a * a ≤ c ^ 2 • a) (hnn3 : 0 ≤ a * a * a) : ‖a‖ ≤ c := by
  have hsa : IsSelfAdjoint a := IsSelfAdjoint.of_nonneg ha
  have hsa2 : IsSelfAdjoint (a * a) := by rw [IsSelfAdjoint, star_mul, hsa.star_eq]
  have h3 : ‖a * a * a‖ ≤ c ^ 2 * ‖a‖ := by
    calc ‖a * a * a‖ ≤ ‖c ^ 2 • a‖ := CStarAlgebra.norm_le_norm_of_le_of_nonneg hcube hnn3
      _ = c ^ 2 * ‖a‖ := by rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  have hpow4 : ‖a‖ ^ 4 ≤ c ^ 2 * ‖a‖ ^ 2 := by
    calc ‖a‖ ^ 4 = (‖a‖ ^ 2) ^ 2 := by ring
      _ = ‖a * a‖ ^ 2 := by rw [hsa.norm_mul_self, sq]
      _ = ‖(a * a) * (a * a)‖ := by rw [hsa2.norm_mul_self, sq]
      _ = ‖(a * a * a) * a‖ := by simp only [mul_assoc]
      _ ≤ ‖a * a * a‖ * ‖a‖ := norm_mul_le _ _
      _ ≤ (c ^ 2 * ‖a‖) * ‖a‖ := by gcongr
      _ = c ^ 2 * ‖a‖ ^ 2 := by ring
  by_cases ha0 : ‖a‖ = 0
  · rw [ha0]; exact hc
  · have hapos : 0 < ‖a‖ ^ 2 := pow_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha0)) 2
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hc two_ne_zero).mp (by nlinarith)

/-- Automatic equality of the left and right pre-norms on a pre-imprimitivity bimodule:
`‖(P.leftInner₀ x x : B)‖ = ‖(P.rightInner₀ x x : A)‖`. -/
lemma norm_leftInner₀_self_eq_norm_rightInner₀_self (x : E₀) :
    ‖(P.leftInner₀ x x : B)‖ = ‖(P.rightInner₀ x x : A)‖ := by
  let _ : Module B₀ E₀ := P.leftModule; let _ : Module A₀ᵐᵒᵖ E₀ := P.rightModule
  have hle₁ : ‖(P.rightInner₀ x x : A)‖ ≤ ‖(P.leftInner₀ x x : B)‖ := by
    have heq : (P.rightInner₀ (op (P.rightInner₀ x x) • x) (op (P.rightInner₀ x x) • x) : A) =
        (P.rightInner₀ x x : A) * (P.rightInner₀ x x : A) * (P.rightInner₀ x x : A) := by
      rw [P.rightInner₀_smul_left, P.rightInner₀_smul_right, P.star_rightInner₀]; push_cast
      rw [mul_assoc]
    refine norm_le_of_cube_le (norm_nonneg _) (P.rightInner₀_self_nonneg x) ?_
      (heq ▸ P.rightInner₀_self_nonneg _)
    rw [← heq, ← P.assoc₀ x x x]; exact P.rightInner₀_left_smul_le (P.leftInner₀ x x) x
  have hle₂ : ‖(P.leftInner₀ x x : B)‖ ≤ ‖(P.rightInner₀ x x : A)‖ := by
    have heq : (P.leftInner₀ (P.leftInner₀ x x • x) (P.leftInner₀ x x • x) : B) =
        (P.leftInner₀ x x : B) * (P.leftInner₀ x x : B) * (P.leftInner₀ x x : B) := by
      rw [P.leftInner₀_smul_left, P.leftInner₀_smul_right, P.star_leftInner₀]; push_cast
      rw [mul_assoc]
    refine norm_le_of_cube_le (norm_nonneg _) (P.leftInner₀_self_nonneg x) ?_
      (heq ▸ P.leftInner₀_self_nonneg _)
    rw [← heq, P.assoc₀ x x x]; exact P.leftInner₀_right_smul_le (P.rightInner₀ x x) x
  exact le_antisymm hle₂ hle₁

/-- Cauchy–Schwarz norm bound for `P.leftInner₀`. -/
lemma norm_leftInner₀_le (x y : E₀) :
    ‖(P.leftInner₀ x y : B)‖ ≤ √‖(P.rightInner₀ x x : A)‖ * √‖(P.rightInner₀ y y : A)‖ := by
  let _ : Module B₀ E₀ := P.leftModule
  have h := preInner_cauchy_schwarz (C := Bᵐᵒᵖ) (C₀ := B₀) (fun b ↦ op (b : B))
    (fun _ _ ↦ rfl) (fun b u ↦ b • u) (fun u v ↦ P.leftInner₀ v u)
    (fun _ _ _ ↦ by rw [P.leftInner₀_add_right]; rfl)
    (fun _ _ _ ↦ by rw [P.leftInner₀_add_left]; rfl)
    (fun _ _ _ ↦ by rw [P.leftInner₀_smul_right_complex]; rfl)
    (fun _ _ _ ↦ by rw [P.leftInner₀_smul_left_complex]; rfl)
    (fun _ _ _ ↦ by
      rw [P.leftInner₀_smul_right]; change op (_ * star _) = _; rw [op_mul, op_star])
    (fun _ _ _ ↦ by rw [P.leftInner₀_smul_left]; change op (_ * _) = _; rw [op_mul])
    (fun _ _ ↦ by rw [← op_star, ← StarMemClass.coe_star, P.star_leftInner₀])
    (fun u ↦ MulOpposite.op_nonneg.mpr (P.leftInner₀_self_nonneg u)) y x
  simpa only [MulOpposite.norm_op, P.norm_leftInner₀_self_eq_norm_rightInner₀_self, mul_comm]
    using h

/-- Seminorm on `P.PreSpace` defined by `‖x‖ = √‖rightInner₀ x x‖`. -/
noncomputable instance instNormPreSpace : Norm P.PreSpace where
  norm x := √‖(P.rightInner₀ (P.toPreSpace.symm x) (P.toPreSpace.symm x) : A)‖
/-- Pre-norm formula `‖P.toPreSpace x‖ = √‖(P.rightInner₀ x x : A)‖`. -/
lemma norm_toPreSpace (x : E₀) : ‖P.toPreSpace x‖ = √‖(P.rightInner₀ x x : A)‖ := rfl
/-- Left pre-norm formula `‖P.toPreSpace x‖ = √‖(P.leftInner₀ x x : B)‖`. -/
lemma norm_toPreSpace_left (x : E₀) : ‖P.toPreSpace x‖ = √‖(P.leftInner₀ x x : B)‖ := by
  rw [norm_toPreSpace, P.norm_leftInner₀_self_eq_norm_rightInner₀_self]

/-- Seminormed space core on `P.PreSpace`. -/
theorem preSpaceCore : SeminormedSpace.Core ℂ P.PreSpace where
  norm_nonneg _ := Real.sqrt_nonneg _
  norm_smul c x := by
    change √‖(P.rightInner₀ (c • P.toPreSpace.symm x) (c • P.toPreSpace.symm x) : A)‖ =
      ‖c‖ * √‖(P.rightInner₀ (P.toPreSpace.symm x) (P.toPreSpace.symm x) : A)‖
    rw [P.rightInner₀_smul_left_complex, P.rightInner₀_smul_right_complex, smul_smul]
    change √‖(star c * c) • (P.rightInner₀ (P.toPreSpace.symm x) (P.toPreSpace.symm x) : A)‖ = _
    rw [norm_smul, norm_mul, norm_star, ← sq, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _)]
  norm_triangle x y := by
    let x₀ : E₀ := P.toPreSpace.symm x; let y₀ : E₀ := P.toPreSpace.symm y
    have hsq : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := by
      have hx : ‖x‖ ^ 2 = ‖(P.rightInner₀ x₀ x₀ : A)‖ := Real.sq_sqrt (norm_nonneg _)
      have hy : ‖y‖ ^ 2 = ‖(P.rightInner₀ y₀ y₀ : A)‖ := Real.sq_sqrt (norm_nonneg _)
      have hxy : ‖x + y‖ ^ 2 = ‖(P.rightInner₀ (x₀ + y₀) (x₀ + y₀) : A)‖ :=
        Real.sq_sqrt (norm_nonneg _)
      rw [hxy, P.rightInner₀_add_left, P.rightInner₀_add_right, P.rightInner₀_add_right]; push_cast
      calc ‖(P.rightInner₀ x₀ x₀ : A) + (P.rightInner₀ x₀ y₀ : A) +
              ((P.rightInner₀ y₀ x₀ : A) + (P.rightInner₀ y₀ y₀ : A))‖
          ≤ (‖(P.rightInner₀ x₀ x₀ : A)‖ + ‖(P.rightInner₀ x₀ y₀ : A)‖) +
              (‖(P.rightInner₀ y₀ x₀ : A)‖ + ‖(P.rightInner₀ y₀ y₀ : A)‖) :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
        _ ≤ (‖(P.rightInner₀ x₀ x₀ : A)‖ + ‖x‖ * ‖y‖) +
              (‖y‖ * ‖x‖ + ‖(P.rightInner₀ y₀ y₀ : A)‖) := by
            gcongr
            · exact P.norm_rightInner₀_le x₀ y₀
            · exact P.norm_rightInner₀_le y₀ x₀
        _ = (‖x‖ + ‖y‖) ^ 2 := by rw [← hx, ← hy]; ring
    exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _)
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) two_ne_zero).mp hsq

/-- `SeminormedAddCommGroup` structure on `P.PreSpace`. -/
noncomputable instance instSeminormedAddCommGroupPreSpace : SeminormedAddCommGroup P.PreSpace :=
  SeminormedAddCommGroup.ofCore P.preSpaceCore
/-- `NormedSpace ℂ` structure on `P.PreSpace`. -/
noncomputable instance instNormedSpaceComplexPreSpace : NormedSpace ℂ P.PreSpace where
  norm_smul_le c x := (P.preSpaceCore.norm_smul c x).le

/-- The separated Banach completion of a pre-imprimitivity bimodule `P`. -/
abbrev Completion : Type _ := UniformSpace.Completion P.PreSpace

/-- Canonical `ℂ`-linear map `E₀ →ₗ[ℂ] P.Completion` into the completion. -/
noncomputable def toCompletion : E₀ →ₗ[ℂ] P.Completion :=
  (UniformSpace.Completion.toComplL : P.PreSpace →L[ℂ] P.Completion).toLinearMap.comp
    P.toPreSpace.toLinearMap
/-- Definitional equation for `PreImprimitivityBimodule.toCompletion`. -/
lemma toCompletion_def (x : E₀) : P.toCompletion x = (P.toPreSpace x : P.Completion) := rfl
/-- The image of `E₀` under `P.toCompletion` is dense in `P.Completion`. -/
lemma denseRange_toCompletion : DenseRange P.toCompletion :=
  UniformSpace.Completion.denseRange_coe.comp P.toPreSpace.surjective.denseRange
    (UniformSpace.Completion.continuous_coe P.PreSpace)
/-- Norm formula on the image of `E₀` in `P.Completion`. -/
@[simp] lemma norm_toCompletion (x : E₀) : ‖P.toCompletion x‖ = √‖(P.rightInner₀ x x : A)‖ := by
  rw [toCompletion_def, UniformSpace.Completion.norm_coe, norm_toPreSpace]
/-- Left norm formula on the image of `E₀` in `P.Completion`. -/
lemma norm_toCompletion_left (x : E₀) : ‖P.toCompletion x‖ = √‖(P.leftInner₀ x x : B)‖ := by
  rw [norm_toCompletion, P.norm_leftInner₀_self_eq_norm_rightInner₀_self]

/-- Helper extending a contractive sesquilinear map on `P.PreSpace` to `P.Completion`. -/
noncomputable def extendSesqui {C : Type*} [NormedAddCommGroup C] [NormedSpace ℂ C]
    [CompleteSpace C] (f : P.PreSpace →ₗ⋆[ℂ] P.PreSpace →ₗ[ℂ] C)
    (hbd : ∀ x y, ‖f x y‖ ≤ ‖x‖ * ‖y‖) : P.Completion →L⋆[ℂ] P.Completion →L[ℂ] C :=
  let pre : P.PreSpace →L⋆[ℂ] P.PreSpace →L[ℂ] C :=
    LinearMap.mkContinuous₂ f 1 fun x y ↦ by rw [one_mul]; exact hbd x y
  let step1 : P.PreSpace →L⋆[ℂ] P.Completion →L[ℂ] C :=
    LinearMap.mkContinuous
      ({ toFun := fun x ↦ (pre x).fromCompletion
         map_add' := fun _ _ ↦ ContinuousLinearMap.fromCompletion_unique _ _ fun y ↦ by
           simp [ContinuousLinearMap.fromCompletion_apply_coe]
         map_smul' := fun _ _ ↦ ContinuousLinearMap.fromCompletion_unique _ _ fun y ↦ by
           simp [ContinuousLinearMap.fromCompletion_apply_coe] } :
        P.PreSpace →ₗ⋆[ℂ] P.Completion →L[ℂ] C)
      1 fun x ↦ by
        rw [one_mul]; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun y ↦ ?_
        induction y using UniformSpace.Completion.induction_on with
        | hp => exact isClosed_le (by fun_prop) (by fun_prop)
        | ih y₀ =>
          have h1 : (pre x).fromCompletion (y₀ : P.Completion) = f x y₀ :=
            ContinuousLinearMap.fromCompletion_apply_coe _ _
          change ‖(pre x).fromCompletion (y₀ : P.Completion)‖ ≤ _
          rw [h1, UniformSpace.Completion.norm_coe]; exact hbd x y₀
  step1.fromCompletion

/-- Continuous sesquilinear right inner product on `P.Completion`. -/
noncomputable def complRightInnerCLM : P.Completion →L⋆[ℂ] P.Completion →L[ℂ] A :=
  P.extendSesqui
    { toFun := fun x ↦
        { toFun := fun y ↦ (P.rightInner₀ (P.toPreSpace.symm x) (P.toPreSpace.symm y) : A)
          map_add' := fun _ _ ↦ by
            simp only [map_add, P.rightInner₀_add_right]; push_cast; rfl
          map_smul' := fun _ _ ↦ by
            simp only [map_smul, P.rightInner₀_smul_right_complex, RingHom.id_apply]; rfl }
      map_add' := fun _ _ ↦ by
        ext y; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
          P.rightInner₀_add_left]; push_cast; rfl
      map_smul' := fun _ _ ↦ by
        ext y; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
          P.rightInner₀_smul_left_complex, Complex.star_def]; rfl }
    fun x y ↦ P.norm_rightInner₀_le _ _

/-- Continuous sesquilinear left inner product on `P.Completion` (in `CStarModule` order). -/
noncomputable def complLeftInnerCLM : P.Completion →L⋆[ℂ] P.Completion →L[ℂ] B :=
  P.extendSesqui
    { toFun := fun x ↦
        { toFun := fun y ↦ (P.leftInner₀ (P.toPreSpace.symm y) (P.toPreSpace.symm x) : B)
          map_add' := fun _ _ ↦ by simp only [map_add, P.leftInner₀_add_left]; push_cast; rfl
          map_smul' := fun _ _ ↦ by
            simp only [map_smul, P.leftInner₀_smul_left_complex, RingHom.id_apply]; rfl }
      map_add' := fun _ _ ↦ by
        ext y; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
          P.leftInner₀_add_right]; push_cast; rfl
      map_smul' := fun _ _ ↦ by
        ext y; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
          P.leftInner₀_smul_right_complex, Complex.star_def]; rfl }
    fun x y ↦ by rw [mul_comm]; exact P.norm_leftInner₀_le _ _

private lemma complRightInnerCLM_coe (x y : E₀) :
    P.complRightInnerCLM (P.toCompletion x) (P.toCompletion y) = (P.rightInner₀ x y : A) := by
  simp [complRightInnerCLM, extendSesqui, toCompletion_def,
    ContinuousLinearMap.fromCompletion_apply_coe]
private lemma complLeftInnerCLM_coe (x y : E₀) :
    P.complLeftInnerCLM (P.toCompletion x) (P.toCompletion y) = (P.leftInner₀ y x : B) := by
  simp [complLeftInnerCLM, extendSesqui, toCompletion_def,
    ContinuousLinearMap.fromCompletion_apply_coe]

/-- Linear map from a dense $*$-subalgebra `C₀` into `P.Completion →L[ℂ] P.Completion` induced
by a bounded bilinear action on `E₀`. -/
noncomputable def extendActionLM {C : Type*} [CStarAlgebra C] {C₀ : StarSubalgebra ℂ C}
    (act : C₀ → E₀ → E₀) (hadd_x : ∀ c x y, act c (x + y) = act c x + act c y)
    (hsmul_x : ∀ c (z : ℂ) x, act c (z • x) = z • act c x)
    (hadd_c : ∀ c₁ c₂ x, act (c₁ + c₂) x = act c₁ x + act c₂ x)
    (hsmul_c : ∀ (z : ℂ) c x, act (z • c) x = z • act c x)
    (hbd : ∀ c (x : P.PreSpace),
      ‖P.toPreSpace (act c (P.toPreSpace.symm x))‖ ≤ ‖(c : C)‖ * ‖x‖) :
    C₀ →ₗ[ℂ] (P.Completion →L[ℂ] P.Completion) :=
  let pre (c : C₀) : P.PreSpace →L[ℂ] P.PreSpace :=
    LinearMap.mkContinuous
      ({ toFun := fun x ↦ P.toPreSpace (act c (P.toPreSpace.symm x))
         map_add' := fun _ _ ↦ by rw [map_add, hadd_x, map_add]
         map_smul' := fun z x ↦ by
           simp only [RingHom.id_apply, map_smul, hsmul_x] } : P.PreSpace →ₗ[ℂ] P.PreSpace)
      ‖(c : C)‖ (hbd c)
  { toFun := fun c ↦ (pre c).completion
    map_add' := fun c₁ c₂ ↦ by
      ext z; induction z using UniformSpace.Completion.induction_on with
      | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
      | ih x =>
        simp only [ContinuousLinearMap.completion_apply_coe, add_apply,
          ← UniformSpace.Completion.coe_add]
        congr 1; change P.toPreSpace (act (c₁ + c₂) _) = _; rw [hadd_c, map_add]; rfl
    map_smul' := fun w c ↦ by
      ext z; induction z using UniformSpace.Completion.induction_on with
      | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
      | ih x =>
        simp only [ContinuousLinearMap.completion_apply_coe, smul_apply,
          RingHom.id_apply, ← UniformSpace.Completion.coe_smul]
        congr 1; change P.toPreSpace (act (w • c) _) = _; rw [hsmul_c, map_smul]; rfl }

/-- Helper extending a bounded bilinear action of a dense $*$-subalgebra `C₀` on `E₀` to a
continuous linear action `C →L[ℂ] (P.Completion →L[ℂ] P.Completion)`. -/
noncomputable def extendAction {C : Type*} [CStarAlgebra C] {C₀ : StarSubalgebra ℂ C}
    (act : C₀ → E₀ → E₀) (hadd_x : ∀ c x y, act c (x + y) = act c x + act c y)
    (hsmul_x : ∀ c (z : ℂ) x, act c (z • x) = z • act c x)
    (hadd_c : ∀ c₁ c₂ x, act (c₁ + c₂) x = act c₁ x + act c₂ x)
    (hsmul_c : ∀ (z : ℂ) c x, act (z • c) x = z • act c x)
    (hbd : ∀ c (x : P.PreSpace),
      ‖P.toPreSpace (act c (P.toPreSpace.symm x))‖ ≤ ‖(c : C)‖ * ‖x‖) :
    C →L[ℂ] (P.Completion →L[ℂ] P.Completion) :=
  (P.extendActionLM act hadd_x hsmul_x hadd_c hsmul_c hbd).extendOfNorm C₀.subtype.toLinearMap

private lemma extendAction_coe_apply_coe {C : Type*} [CStarAlgebra C] {C₀ : StarSubalgebra ℂ C}
    (hdense : Dense (C₀ : Set C)) (act : C₀ → E₀ → E₀)
    (hadd_x : ∀ c x y, act c (x + y) = act c x + act c y)
    (hsmul_x : ∀ c (z : ℂ) x, act c (z • x) = z • act c x)
    (hadd_c : ∀ c₁ c₂ x, act (c₁ + c₂) x = act c₁ x + act c₂ x)
    (hsmul_c : ∀ (z : ℂ) c x, act (z • c) x = z • act c x)
    (hbd : ∀ c (x : P.PreSpace),
      ‖P.toPreSpace (act c (P.toPreSpace.symm x))‖ ≤ ‖(c : C)‖ * ‖x‖)
    (c : C₀) (x : E₀) :
    P.extendAction act hadd_x hsmul_x hadd_c hsmul_c hbd (c : C) (P.toCompletion x) =
      P.toCompletion (act c x) := by
  have hd : DenseRange (C₀.subtype.toLinearMap : C₀ →ₗ[ℂ] C) := by
    simpa [DenseRange, Subtype.range_coe] using hdense
  set lm := P.extendActionLM act hadd_x hsmul_x hadd_c hsmul_c hbd
  have hnorm : ∃ K : ℝ, ∀ c₀ : C₀, ‖lm c₀‖ ≤ K * ‖C₀.subtype.toLinearMap c₀‖ := by
    refine ⟨1, fun c₀ ↦ ?_⟩; rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (c₀ : C)) fun z ↦ ?_
    induction z using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih z₀ =>
      simp only [lm, extendActionLM, LinearMap.coe_mk, AddHom.coe_mk]
      rw [ContinuousLinearMap.completion_apply_coe, UniformSpace.Completion.norm_coe,
        UniformSpace.Completion.norm_coe]
      exact hbd c₀ z₀
  change lm.extendOfNorm C₀.subtype.toLinearMap (C₀.subtype.toLinearMap c) (P.toCompletion x) = _
  rw [LinearMap.extendOfNorm_eq hd hnorm c]
  simp [lm, extendActionLM, toCompletion_def, ContinuousLinearMap.completion_apply_coe]

/-- Continuous left action `B →L[ℂ] (P.Completion →L[ℂ] P.Completion)`. -/
noncomputable def complLeftActionCLM : B →L[ℂ] (P.Completion →L[ℂ] P.Completion) :=
  P.extendAction
    (fun b x ↦ @HSMul.hSMul _ _ _ (@instHSMul _ _ P.leftModule.toSMul) b x)
    (fun _ _ _ ↦ by let _ : Module B₀ E₀ := P.leftModule; exact smul_add ..)
    (fun b z x ↦ by
      let _ : Module B₀ E₀ := P.leftModule; let _ : IsScalarTower ℂ B₀ E₀ := P.leftTower
      calc b • (z • x) = b • ((z • (1 : B₀)) • x) := by rw [smul_assoc, one_smul]
        _ = (b * (z • (1 : B₀))) • x := (mul_smul ..).symm
        _ = (z • b) • x := by rw [mul_smul_comm, mul_one]
        _ = z • (b • x) := smul_assoc z b x)
    (fun _ _ _ ↦ by let _ : Module B₀ E₀ := P.leftModule; exact add_smul ..)
    (fun _ _ _ ↦ by
      let _ : Module B₀ E₀ := P.leftModule; let _ : IsScalarTower ℂ B₀ E₀ := P.leftTower
      exact smul_assoc ..)
    (fun b x ↦ by
      let _ : Module B₀ E₀ := P.leftModule
      have hsq : ‖P.toPreSpace (b • P.toPreSpace.symm x)‖ ^ 2 ≤ (‖(b : B)‖ * ‖x‖) ^ 2 := by
        change (√‖(P.rightInner₀ (b • P.toPreSpace.symm x)
          (b • P.toPreSpace.symm x) : A)‖) ^ 2 ≤ _
        rw [Real.sq_sqrt (norm_nonneg _), mul_pow]
        calc ‖(P.rightInner₀ (b • P.toPreSpace.symm x) (b • P.toPreSpace.symm x) : A)‖
            ≤ ‖‖(b : B)‖ ^ 2 • (P.rightInner₀ (P.toPreSpace.symm x) (P.toPreSpace.symm x) : A)‖ :=
              CStarAlgebra.norm_le_norm_of_le_of_nonneg (P.rightInner₀_left_smul_le b _)
                (P.rightInner₀_self_nonneg _)
          _ = ‖(b : B)‖ ^ 2 * ‖x‖ ^ 2 := by
              rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
              congr 1; exact (Real.sq_sqrt (norm_nonneg _)).symm
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq)

/-- Continuous right action `A →L[ℂ] (P.Completion →L[ℂ] P.Completion)`. -/
noncomputable def complRightActionCLM : A →L[ℂ] (P.Completion →L[ℂ] P.Completion) :=
  P.extendAction
    (fun a x ↦ @HSMul.hSMul _ _ _ (@instHSMul _ _ P.rightModule.toSMul) (op a) x)
    (fun _ _ _ ↦ by let _ : Module A₀ᵐᵒᵖ E₀ := P.rightModule; exact smul_add ..)
    (fun a z x ↦ by
      let _ : Module A₀ᵐᵒᵖ E₀ := P.rightModule; let _ : IsScalarTower ℂ A₀ᵐᵒᵖ E₀ := P.rightTower
      calc op a • (z • x) = op a • ((z • (1 : A₀ᵐᵒᵖ)) • x) := by rw [smul_assoc, one_smul]
        _ = (op a * (z • (1 : A₀ᵐᵒᵖ))) • x := (mul_smul ..).symm
        _ = (z • op a) • x := by rw [mul_smul_comm, mul_one]
        _ = z • (op a • x) := smul_assoc z (op a) x)
    (fun _ _ _ ↦ by let _ : Module A₀ᵐᵒᵖ E₀ := P.rightModule; rw [op_add, add_smul])
    (fun _ _ _ ↦ by
      let _ : Module A₀ᵐᵒᵖ E₀ := P.rightModule; let _ : IsScalarTower ℂ A₀ᵐᵒᵖ E₀ := P.rightTower
      rw [op_smul, smul_assoc])
    (fun a x ↦ by
      let _ : Module A₀ᵐᵒᵖ E₀ := P.rightModule
      have hsq : ‖P.toPreSpace (op a • P.toPreSpace.symm x)‖ ^ 2 ≤ (‖(a : A)‖ * ‖x‖) ^ 2 := by
        rw [P.norm_toPreSpace_left, Real.sq_sqrt (norm_nonneg _), mul_pow]
        calc ‖(P.leftInner₀ (op a • P.toPreSpace.symm x) (op a • P.toPreSpace.symm x) : B)‖
            ≤ ‖‖(a : A)‖ ^ 2 • (P.leftInner₀ (P.toPreSpace.symm x) (P.toPreSpace.symm x) : B)‖ :=
              CStarAlgebra.norm_le_norm_of_le_of_nonneg (P.leftInner₀_right_smul_le a _)
                (P.leftInner₀_self_nonneg _)
          _ = ‖(a : A)‖ ^ 2 * ‖x‖ ^ 2 := by
              rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]; congr 1
              have hx : ‖x‖ =
                  √‖(P.leftInner₀ (P.toPreSpace.symm x) (P.toPreSpace.symm x) : B)‖ := by
                simpa using P.norm_toPreSpace_left (P.toPreSpace.symm x)
              rw [hx]; exact (Real.sq_sqrt (norm_nonneg _)).symm
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq)

private lemma denseRange_B₀ (P : PreImprimitivityBimodule B A B₀ A₀ E₀) :
    DenseRange ((↑) : B₀ → B) := by simpa [DenseRange, Subtype.range_coe] using P.dense_B₀
private lemma denseRange_A₀ (P : PreImprimitivityBimodule B A B₀ A₀ E₀) :
    DenseRange ((↑) : A₀ → A) := by simpa [DenseRange, Subtype.range_coe] using P.dense_A₀

private lemma complLeftActionCLM_coe_apply_coe (b : B₀) (x : E₀) :
    P.complLeftActionCLM (b : B) (P.toCompletion x) =
      P.toCompletion (@HSMul.hSMul _ _ _ (@instHSMul _ _ P.leftModule.toSMul) b x) :=
  P.extendAction_coe_apply_coe P.dense_B₀ _ _ _ _ _ _ b x

private lemma complRightActionCLM_coe_apply_coe (a : A₀) (x : E₀) :
    P.complRightActionCLM (a : A) (P.toCompletion x) =
      P.toCompletion (@HSMul.hSMul _ _ _ (@instHSMul _ _ P.rightModule.toSMul) (op a) x) :=
  P.extendAction_coe_apply_coe P.dense_A₀ _ _ _ _ _ _ a x

private lemma continuous_diag_sesqui {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (F : X →L⋆[ℂ] X →L[ℂ] Y) :
    Continuous (fun z : X ↦ F z z) :=
  (ContinuousLinearMap.id ℂ (X →L[ℂ] Y)).continuous₂.comp (F.continuous.prodMk continuous_id)

private lemma dense_eq₂ {X₁ X₂ Y₁ Y₂ Z : Type*} [TopologicalSpace Y₁]
    [TopologicalSpace Y₂] [TopologicalSpace Z] [T2Space Z] {i₁ : X₁ → Y₁} {i₂ : X₂ → Y₂}
    (h₁ : DenseRange i₁) (h₂ : DenseRange i₂) {f g : Y₁ → Y₂ → Z}
    (hf₁ : ∀ y₂, Continuous fun y₁ ↦ f y₁ y₂) (hg₁ : ∀ y₂, Continuous fun y₁ ↦ g y₁ y₂)
    (hf₂ : ∀ x₁, Continuous fun y₂ ↦ f (i₁ x₁) y₂) (hg₂ : ∀ x₁, Continuous fun y₂ ↦ g (i₁ x₁) y₂)
    (h0 : ∀ x₁ x₂, f (i₁ x₁) (i₂ x₂) = g (i₁ x₁) (i₂ x₂)) (y₁ : Y₁) (y₂ : Y₂) :
    f y₁ y₂ = g y₁ y₂ := by
  refine h₁.induction ?_ (isClosed_eq (hf₁ y₂) (hg₁ y₂)) y₁; rintro _ ⟨x₁, rfl⟩
  refine h₂.induction ?_ (isClosed_eq (hf₂ x₁) (hg₂ x₁)) y₂; rintro _ ⟨x₂, rfl⟩; exact h0 x₁ x₂

private lemma dense_eq₃ {X₁ X₂ X₃ Y₁ Y₂ Y₃ Z : Type*} [TopologicalSpace Y₁]
    [TopologicalSpace Y₂] [TopologicalSpace Y₃] [TopologicalSpace Z] [T2Space Z]
    {i₁ : X₁ → Y₁} {i₂ : X₂ → Y₂} {i₃ : X₃ → Y₃}
    (h₁ : DenseRange i₁) (h₂ : DenseRange i₂) (h₃ : DenseRange i₃) {f g : Y₁ → Y₂ → Y₃ → Z}
    (hf₁ : ∀ y₂ y₃, Continuous fun y₁ ↦ f y₁ y₂ y₃) (hg₁ : ∀ y₂ y₃, Continuous fun y₁ ↦ g y₁ y₂ y₃)
    (hf₂ : ∀ x₁ y₃, Continuous fun y₂ ↦ f (i₁ x₁) y₂ y₃)
    (hg₂ : ∀ x₁ y₃, Continuous fun y₂ ↦ g (i₁ x₁) y₂ y₃)
    (hf₃ : ∀ x₁ x₂, Continuous fun y₃ ↦ f (i₁ x₁) (i₂ x₂) y₃)
    (hg₃ : ∀ x₁ x₂, Continuous fun y₃ ↦ g (i₁ x₁) (i₂ x₂) y₃)
    (h0 : ∀ x₁ x₂ x₃, f (i₁ x₁) (i₂ x₂) (i₃ x₃) = g (i₁ x₁) (i₂ x₂) (i₃ x₃))
    (y₁ : Y₁) (y₂ : Y₂) (y₃ : Y₃) : f y₁ y₂ y₃ = g y₁ y₂ y₃ := by
  refine h₁.induction ?_ (isClosed_eq (hf₁ y₂ y₃) (hg₁ y₂ y₃)) y₁; rintro _ ⟨x₁, rfl⟩
  exact dense_eq₂ h₂ h₃ (hf₂ x₁) (hg₂ x₁) (hf₃ x₁) (hg₃ x₁) (h0 x₁) y₂ y₃

private lemma continuous_eval_leftAction (w : P.Completion) :
    Continuous fun b : B ↦ P.complLeftActionCLM b w :=
  (ContinuousLinearMap.apply ℂ P.Completion w).continuous.comp P.complLeftActionCLM.continuous
private lemma continuous_eval_rightAction (w : P.Completion) :
    Continuous fun a : A ↦ P.complRightActionCLM a w :=
  (ContinuousLinearMap.apply ℂ P.Completion w).continuous.comp P.complRightActionCLM.continuous
private lemma continuous_eval_leftInner (w : P.Completion) :
    Continuous fun z : P.Completion ↦ P.complLeftInnerCLM z w :=
  (ContinuousLinearMap.apply ℂ B w).continuous.comp P.complLeftInnerCLM.continuous
private lemma continuous_eval_rightInner (w : P.Completion) :
    Continuous fun z : P.Completion ↦ P.complRightInnerCLM z w :=
  (ContinuousLinearMap.apply ℂ A w).continuous.comp P.complRightInnerCLM.continuous

private lemma norm_eq_sqrt_complLeftInner (z : P.Completion) :
    ‖z‖ = √‖P.complLeftInnerCLM z z‖ := by
  refine P.denseRange_toCompletion.induction ?_
    (isClosed_eq continuous_norm
      (Real.continuous_sqrt.comp (continuous_norm.comp
        (continuous_diag_sesqui P.complLeftInnerCLM)))) z
  rintro _ ⟨x, rfl⟩; rw [P.complLeftInnerCLM_coe, P.norm_toCompletion_left]

private lemma norm_eq_sqrt_complRightInner (z : P.Completion) :
    ‖z‖ = √‖op (P.complRightInnerCLM z z)‖ := by
  refine P.denseRange_toCompletion.induction ?_
    (isClosed_eq continuous_norm
      (Real.continuous_sqrt.comp (continuous_norm.comp
        (MulOpposite.continuous_op.comp (continuous_diag_sesqui P.complRightInnerCLM))))) z
  rintro _ ⟨x, rfl⟩; rw [P.complRightInnerCLM_coe, MulOpposite.norm_op, P.norm_toCompletion]

/-- Left `B`-module structure on `P.Completion`. -/
noncomputable instance instModuleLeftCompletion : Module B P.Completion where
  smul b z := P.complLeftActionCLM b z
  one_smul z := by
    let _ : Module B₀ E₀ := P.leftModule
    refine P.denseRange_toCompletion.induction ?_
      (isClosed_eq (P.complLeftActionCLM 1).continuous continuous_id) z
    rintro _ ⟨x, rfl⟩
    change P.complLeftActionCLM ((1 : B₀) : B) (P.toCompletion x) = P.toCompletion x
    rw [P.complLeftActionCLM_coe_apply_coe, one_smul]
  mul_smul b₁ b₂ z := by
    let _ : Module B₀ E₀ := P.leftModule
    exact dense_eq₃ P.denseRange_B₀ P.denseRange_B₀ P.denseRange_toCompletion
      (f := fun b₁ b₂ z ↦ P.complLeftActionCLM (b₁ * b₂) z)
      (g := fun b₁ b₂ z ↦ P.complLeftActionCLM b₁ (P.complLeftActionCLM b₂ z))
      (fun b₂ z ↦ (P.continuous_eval_leftAction z).comp (continuous_id.mul continuous_const))
      (fun b₂ z ↦ P.continuous_eval_leftAction (P.complLeftActionCLM b₂ z))
      (fun b₁ z ↦ (P.continuous_eval_leftAction z).comp (continuous_const.mul continuous_id))
      (fun b₁ z ↦ (P.complLeftActionCLM b₁).continuous.comp (P.continuous_eval_leftAction z))
      (fun b₁ b₂ ↦ (P.complLeftActionCLM ((b₁ : B) * b₂)).continuous)
      (fun b₁ b₂ ↦ (P.complLeftActionCLM b₁).continuous.comp (P.complLeftActionCLM b₂).continuous)
      (fun b₁ b₂ x ↦ by
        change P.complLeftActionCLM ((b₁ * b₂ : B₀) : B) (P.toCompletion x) = _
        rw [P.complLeftActionCLM_coe_apply_coe, P.complLeftActionCLM_coe_apply_coe,
          P.complLeftActionCLM_coe_apply_coe, mul_smul]) b₁ b₂ z
  smul_zero b := by exact map_zero (P.complLeftActionCLM b)
  smul_add b z₁ z₂ := by exact map_add (P.complLeftActionCLM b) z₁ z₂
  add_smul b₁ b₂ z := by
    change P.complLeftActionCLM (b₁ + b₂) z = P.complLeftActionCLM b₁ z + P.complLeftActionCLM b₂ z
    rw [map_add, add_apply]
  zero_smul z := by change P.complLeftActionCLM 0 z = 0; rw [map_zero, zero_apply]

/-- Compatibility of `ℂ` and `B` actions on `P.Completion`. -/
noncomputable instance instIsScalarTowerLeftCompletion : IsScalarTower ℂ B P.Completion where
  smul_assoc c b z := by
    change P.complLeftActionCLM (c • b) z = c • P.complLeftActionCLM b z; rw [map_smul, smul_apply]

/-- Right `A`-module structure (`Module Aᵐᵒᵖ`) on `P.Completion`. -/
noncomputable instance instModuleRightCompletion : Module Aᵐᵒᵖ P.Completion where
  smul a z := P.complRightActionCLM (unop a) z
  one_smul z := by
    let _ : Module A₀ᵐᵒᵖ E₀ := P.rightModule
    refine P.denseRange_toCompletion.induction ?_
      (isClosed_eq (P.complRightActionCLM 1).continuous continuous_id) z
    rintro _ ⟨x, rfl⟩
    change P.complRightActionCLM ((1 : A₀) : A) (P.toCompletion x) = P.toCompletion x
    rw [P.complRightActionCLM_coe_apply_coe]; exact congrArg P.toCompletion (one_smul A₀ᵐᵒᵖ x)
  mul_smul a₁ a₂ z := by
    let _ : Module A₀ᵐᵒᵖ E₀ := P.rightModule
    rcases MulOpposite.op_surjective a₁ with ⟨a₁, rfl⟩
    rcases MulOpposite.op_surjective a₂ with ⟨a₂, rfl⟩
    exact dense_eq₃ P.denseRange_A₀ P.denseRange_A₀ P.denseRange_toCompletion
      (f := fun a₁ a₂ z ↦ P.complRightActionCLM (a₂ * a₁) z)
      (g := fun a₁ a₂ z ↦ P.complRightActionCLM a₁ (P.complRightActionCLM a₂ z))
      (fun a₂ z ↦ (P.continuous_eval_rightAction z).comp (continuous_const.mul continuous_id))
      (fun a₂ z ↦ P.continuous_eval_rightAction (P.complRightActionCLM a₂ z))
      (fun a₁ z ↦ (P.continuous_eval_rightAction z).comp (continuous_id.mul continuous_const))
      (fun a₁ z ↦ (P.complRightActionCLM a₁).continuous.comp (P.continuous_eval_rightAction z))
      (fun a₁ a₂ ↦ (P.complRightActionCLM ((a₂ : A) * a₁)).continuous)
      (fun a₁ a₂ ↦ (P.complRightActionCLM a₁).continuous.comp (P.complRightActionCLM a₂).continuous)
      (fun a₁ a₂ x ↦ by
        change P.complRightActionCLM ((a₂ * a₁ : A₀) : A) (P.toCompletion x) = _
        rw [P.complRightActionCLM_coe_apply_coe, P.complRightActionCLM_coe_apply_coe,
          P.complRightActionCLM_coe_apply_coe, op_mul, mul_smul]) a₁ a₂ z
  smul_zero a := by exact map_zero (P.complRightActionCLM (unop a))
  smul_add a z₁ z₂ := by exact map_add (P.complRightActionCLM (unop a)) z₁ z₂
  add_smul a₁ a₂ z := by
    change P.complRightActionCLM (unop a₁ + unop a₂) z =
      P.complRightActionCLM (unop a₁) z + P.complRightActionCLM (unop a₂) z
    rw [map_add, add_apply]
  zero_smul z := by change P.complRightActionCLM 0 z = 0; rw [map_zero, zero_apply]

/-- Compatibility of `ℂ` and `Aᵐᵒᵖ` actions on `P.Completion`. -/
noncomputable instance instIsScalarTowerRightCompletion : IsScalarTower ℂ Aᵐᵒᵖ P.Completion where
  smul_assoc c a z := by
    change P.complRightActionCLM (c • unop a) z = c • P.complRightActionCLM (unop a) z
    rw [map_smul, smul_apply]

/-- Commutativity of the left `B` and right `Aᵐᵒᵖ` actions on `P.Completion`. -/
noncomputable instance instSMulCommClassCompletion : SMulCommClass B Aᵐᵒᵖ P.Completion where
  smul_comm b a z := by
    let _ : Module B₀ E₀ := P.leftModule; let _ : Module A₀ᵐᵒᵖ E₀ := P.rightModule
    let _ : SMulCommClass B₀ A₀ᵐᵒᵖ E₀ := P.bimoduleComm
    rcases MulOpposite.op_surjective a with ⟨a, rfl⟩
    exact dense_eq₃ P.denseRange_B₀ P.denseRange_A₀ P.denseRange_toCompletion
      (f := fun b a z ↦ P.complLeftActionCLM b (P.complRightActionCLM a z))
      (g := fun b a z ↦ P.complRightActionCLM a (P.complLeftActionCLM b z))
      (fun a z ↦ P.continuous_eval_leftAction (P.complRightActionCLM a z))
      (fun a z ↦ (P.complRightActionCLM a).continuous.comp (P.continuous_eval_leftAction z))
      (fun b z ↦ (P.complLeftActionCLM b).continuous.comp (P.continuous_eval_rightAction z))
      (fun b z ↦ P.continuous_eval_rightAction (P.complLeftActionCLM b z))
      (fun b a ↦ (P.complLeftActionCLM b).continuous.comp (P.complRightActionCLM a).continuous)
      (fun b a ↦ (P.complRightActionCLM a).continuous.comp (P.complLeftActionCLM b).continuous)
      (fun b a x ↦ by
        rw [P.complRightActionCLM_coe_apply_coe, P.complLeftActionCLM_coe_apply_coe,
          P.complLeftActionCLM_coe_apply_coe, P.complRightActionCLM_coe_apply_coe, smul_comm]) b a z

/-- Left Hilbert `B`-module structure on `P.Completion`. -/
noncomputable instance instCStarModuleLeftCompletion : CStarModule B P.Completion where
  inner x y := P.complLeftInnerCLM x y
  inner_add_right {x y z} := by exact map_add (P.complLeftInnerCLM x) y z
  inner_self_nonneg {z} := by
    refine P.denseRange_toCompletion.induction ?_
      (isClosed_le continuous_const (continuous_diag_sesqui P.complLeftInnerCLM)) z
    rintro _ ⟨x, rfl⟩; rw [P.complLeftInnerCLM_coe]; exact P.leftInner₀_self_nonneg x
  inner_self {z} := by
    refine ⟨fun h ↦ norm_eq_zero.mp ?_, fun h ↦ by subst h; simp⟩
    rw [P.norm_eq_sqrt_complLeftInner, h, norm_zero, Real.sqrt_zero]
  inner_op_smul_right {b x y} := by
    exact dense_eq₃ P.denseRange_B₀ P.denseRange_toCompletion P.denseRange_toCompletion
      (f := fun b x y ↦ P.complLeftInnerCLM x (P.complLeftActionCLM b y))
      (g := fun b x y ↦ b * P.complLeftInnerCLM x y)
      (fun x y ↦ (P.complLeftInnerCLM x).continuous.comp (P.continuous_eval_leftAction y))
      (fun _ _ ↦ continuous_id.mul continuous_const)
      (fun b y ↦ P.continuous_eval_leftInner (P.complLeftActionCLM b y))
      (fun _ y ↦ continuous_const.mul (P.continuous_eval_leftInner y))
      (fun b u ↦ (P.complLeftInnerCLM (P.toCompletion u)).continuous.comp
        (P.complLeftActionCLM b).continuous)
      (fun _ u ↦ continuous_const.mul (P.complLeftInnerCLM (P.toCompletion u)).continuous)
      (fun b u v ↦ by
        rw [P.complLeftActionCLM_coe_apply_coe, P.complLeftInnerCLM_coe, P.complLeftInnerCLM_coe,
          P.leftInner₀_smul_left]; rfl) b x y
  inner_smul_right_complex {c x y} := by exact map_smul (P.complLeftInnerCLM x) c y
  star_inner x y := by
    exact dense_eq₂ P.denseRange_toCompletion P.denseRange_toCompletion
      (f := fun x y ↦ star (P.complLeftInnerCLM x y))
      (g := fun x y ↦ P.complLeftInnerCLM y x)
      (fun y ↦ continuous_star.comp (P.continuous_eval_leftInner y))
      (fun y ↦ (P.complLeftInnerCLM y).continuous)
      (fun u ↦ continuous_star.comp (P.complLeftInnerCLM (P.toCompletion u)).continuous)
      (fun u ↦ P.continuous_eval_leftInner (P.toCompletion u))
      (fun u v ↦ by
        rw [P.complLeftInnerCLM_coe, P.complLeftInnerCLM_coe, ← StarMemClass.coe_star,
          P.star_leftInner₀]) x y
  norm_eq_sqrt_norm_inner_self z := by exact P.norm_eq_sqrt_complLeftInner z

/-- Right Hilbert `A`-module structure (`CStarModule Aᵐᵒᵖ`) on `P.Completion`. -/
noncomputable instance instCStarModuleRightCompletion : CStarModule Aᵐᵒᵖ P.Completion where
  inner x y := op (P.complRightInnerCLM x y)
  inner_add_right {x y z} := by rw [map_add, op_add]
  inner_self_nonneg {z} := MulOpposite.op_nonneg.mpr <| by
    refine P.denseRange_toCompletion.induction ?_
      (isClosed_le continuous_const (continuous_diag_sesqui P.complRightInnerCLM)) z
    rintro _ ⟨x, rfl⟩; rw [P.complRightInnerCLM_coe]; exact P.rightInner₀_self_nonneg x
  inner_self {z} := by
    refine ⟨fun h ↦ norm_eq_zero.mp ?_, fun h ↦ by subst h; simp⟩
    rw [P.norm_eq_sqrt_complRightInner, h, norm_zero, Real.sqrt_zero]
  inner_op_smul_right {a x y} := by
    rcases MulOpposite.op_surjective a with ⟨a, rfl⟩
    change op (P.complRightInnerCLM x (P.complRightActionCLM a y)) =
      op a * op (P.complRightInnerCLM x y)
    rw [← op_mul]; congr 1
    exact dense_eq₃ P.denseRange_A₀ P.denseRange_toCompletion P.denseRange_toCompletion
      (f := fun a x y ↦ P.complRightInnerCLM x (P.complRightActionCLM a y))
      (g := fun a x y ↦ P.complRightInnerCLM x y * a)
      (fun x y ↦ (P.complRightInnerCLM x).continuous.comp (P.continuous_eval_rightAction y))
      (fun _ _ ↦ continuous_const.mul continuous_id)
      (fun a y ↦ P.continuous_eval_rightInner (P.complRightActionCLM a y))
      (fun _ y ↦ (P.continuous_eval_rightInner y).mul continuous_const)
      (fun a u ↦ (P.complRightInnerCLM (P.toCompletion u)).continuous.comp
        (P.complRightActionCLM a).continuous)
      (fun _ u ↦ (P.complRightInnerCLM (P.toCompletion u)).continuous.mul continuous_const)
      (fun a u v ↦ by
        rw [P.complRightActionCLM_coe_apply_coe, P.complRightInnerCLM_coe,
          P.complRightInnerCLM_coe, P.rightInner₀_smul_right]; rfl) a x y
  inner_smul_right_complex {c x y} := by rw [map_smul, op_smul]
  star_inner x y := by
    rw [← op_star]; congr 1
    exact dense_eq₂ P.denseRange_toCompletion P.denseRange_toCompletion
      (f := fun x y ↦ star (P.complRightInnerCLM x y))
      (g := fun x y ↦ P.complRightInnerCLM y x)
      (fun y ↦ continuous_star.comp (P.continuous_eval_rightInner y))
      (fun y ↦ (P.complRightInnerCLM y).continuous)
      (fun u ↦ continuous_star.comp (P.complRightInnerCLM (P.toCompletion u)).continuous)
      (fun u ↦ P.continuous_eval_rightInner (P.toCompletion u))
      (fun u v ↦ by
        rw [P.complRightInnerCLM_coe, P.complRightInnerCLM_coe, ← StarMemClass.coe_star,
          P.star_rightInner₀]) x y
  norm_eq_sqrt_norm_inner_self z := by exact P.norm_eq_sqrt_complRightInner z

/-- Preservation of `leftInner` by `P.toCompletion`. -/
@[simp, grind =] lemma leftInner_toCompletion (x y : E₀) :
    leftInner B (P.toCompletion x) (P.toCompletion y) = (P.leftInner₀ x y : B) :=
  P.complLeftInnerCLM_coe y x
/-- Preservation of `rightInner` by `P.toCompletion`. -/
@[simp, grind =] lemma rightInner_toCompletion (x y : E₀) :
    rightInner A (P.toCompletion x) (P.toCompletion y) = (P.rightInner₀ x y : A) :=
  P.complRightInnerCLM_coe x y
/-- Preservation of the left `B₀`-action by `P.toCompletion`. -/
@[simp, grind =] lemma toCompletion_left_smul (b : B₀) (x : E₀) :
    P.toCompletion (@HSMul.hSMul _ _ _ (@instHSMul _ _ P.leftModule.toSMul) b x) =
      (b : B) • P.toCompletion x :=
  (P.complLeftActionCLM_coe_apply_coe b x).symm
/-- Preservation of the right `A₀`-action by `P.toCompletion`. -/
@[simp, grind =] lemma toCompletion_right_smul (a : A₀) (x : E₀) :
    P.toCompletion (@HSMul.hSMul _ _ _ (@instHSMul _ _ P.rightModule.toSMul) (op a) x) =
      op (a : A) • P.toCompletion x :=
  (P.complRightActionCLM_coe_apply_coe a x).symm

/-- The completion `P.Completion` of a pre-imprimitivity bimodule is a full `B`--`A`
`ImprimitivityBimodule`. -/
instance instImprimitivityBimoduleCompletion : ImprimitivityBimodule B A P.Completion where
  assoc x y z := by
    exact dense_eq₃ P.denseRange_toCompletion P.denseRange_toCompletion P.denseRange_toCompletion
      (f := fun x y z ↦ leftInner B x y • z) (g := fun x y z ↦ op (rightInner A y z) • x)
      (fun y z ↦ (P.continuous_eval_leftAction z).comp (P.complLeftInnerCLM y).continuous)
      (fun y z ↦ (P.complRightActionCLM (rightInner A y z)).continuous)
      (fun u z ↦ (P.continuous_eval_leftAction z).comp
        (P.continuous_eval_leftInner (P.toCompletion u)))
      (fun u z ↦ (P.continuous_eval_rightAction (P.toCompletion u)).comp
        (P.continuous_eval_rightInner z))
      (fun u v ↦
        (P.complLeftActionCLM (leftInner B (P.toCompletion u) (P.toCompletion v))).continuous)
      (fun u v ↦ (P.continuous_eval_rightAction (P.toCompletion u)).comp
        (P.complRightInnerCLM (P.toCompletion v)).continuous)
      (fun u v w ↦ by
        rw [P.leftInner_toCompletion, P.rightInner_toCompletion,
          ← P.toCompletion_left_smul, ← P.toCompletion_right_smul, P.assoc₀]) x y z
  full_right := by
    refine eq_top_iff.mpr ?_; rw [← P.full_right₀]
    refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
    rintro _ ⟨⟨x, y⟩, rfl⟩
    exact ⟨(P.toCompletion x, P.toCompletion y), P.rightInner_toCompletion x y⟩
  full_left := by
    refine eq_top_iff.mpr ?_; rw [← P.full_left₀]
    refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
    rintro _ ⟨⟨x, y⟩, rfl⟩
    exact ⟨(P.toCompletion x, P.toCompletion y), P.leftInner_toCompletion x y⟩

end PreImprimitivityBimodule

/-! ### Parseval frames, Gram star-projection, $K_0$-class, naturality, and trace scaling -/

namespace ImprimitivityBimodule

section GramAndFrameDefs
/-- Gram matrix `gramProj A ξ : Matrix (Fin m) (Fin m) A` with `(i, j)`-entry
`rightInner A (ξ i) (ξ j)`. -/
def gramProj (A : Type*) {E : Type*} [Inner Aᵐᵒᵖ E] {m : ℕ} (ξ : Fin m → E) :
    Matrix (Fin m) (Fin m) A := Matrix.of fun i j ↦ rightInner A (ξ i) (ξ j)
/-- Definitional equation for `ImprimitivityBimodule.gramProj`. -/
lemma gramProj_def (A : Type*) {E : Type*} [Inner Aᵐᵒᵖ E] {m : ℕ} (ξ : Fin m → E) :
    gramProj A ξ = Matrix.of fun i j ↦ rightInner A (ξ i) (ξ j) := rfl
/-- Entrywise evaluation of `gramProj A ξ`. -/
@[simp, grind =] lemma gramProj_apply (A : Type*) {E : Type*} [Inner Aᵐᵒᵖ E] {m : ℕ}
    (ξ : Fin m → E) (i j : Fin m) : gramProj A ξ i j = rightInner A (ξ i) (ξ j) := rfl

/-- A finite family `ξ : Fin m → E` is a *Parseval frame* if
`∑ i : Fin m, leftInner B (ξ i) (ξ i) = 1`. -/
def IsParsevalFrame (B : Type*) [AddCommMonoid B] [One B] {E : Type*} [Inner B E] {m : ℕ}
    (ξ : Fin m → E) : Prop := ∑ i : Fin m, leftInner B (ξ i) (ξ i) = 1
/-- Definitional equation for `ImprimitivityBimodule.IsParsevalFrame`. -/
lemma isParsevalFrame_def (B : Type*) [AddCommMonoid B] [One B] {E : Type*} [Inner B E] {m : ℕ}
    (ξ : Fin m → E) : IsParsevalFrame B ξ = (∑ i : Fin m, leftInner B (ξ i) (ξ i) = 1) := rfl
/-- Characterization of `IsParsevalFrame`. -/
@[grind =] lemma isParsevalFrame_iff (B : Type*) [AddCommMonoid B] [One B] {E : Type*}
    [Inner B E] {m : ℕ} (ξ : Fin m → E) :
    IsParsevalFrame B ξ ↔ ∑ i : Fin m, leftInner B (ξ i) (ξ i) = 1 := Iff.rfl
end GramAndFrameDefs

section UnitalFrames
variable {B A E : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [Module B E] [IsScalarTower ℂ B E] [CStarModule B E]
  [Module Aᵐᵒᵖ E] [IsScalarTower ℂ Aᵐᵒᵖ E] [SMulCommClass B Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E]

/-- Frame reconstruction identity: for any Parseval frame `ξ`, every `z : E` decomposes as
`z = ∑ i : Fin m, op (rightInner A (ξ i) z) • ξ i`. -/
lemma frame_reconstruct [ImprimitivityBimodule B A E] {m : ℕ} {ξ : Fin m → E}
    (hξ : IsParsevalFrame B ξ) (z : E) : ∑ i : Fin m, op (rightInner A (ξ i) z) • ξ i = z := by
  calc ∑ i : Fin m, op (rightInner A (ξ i) z) • ξ i
      = ∑ i : Fin m, leftInner B (ξ i) (ξ i) • z :=
        Finset.sum_congr rfl fun i _ ↦ (ImprimitivityBimodule.assoc (B := B) (A := A) _ _ _).symm
    _ = (∑ i : Fin m, leftInner B (ξ i) (ξ i)) • z := (Finset.sum_smul ..).symm
    _ = (1 : B) • z := by rw [(isParsevalFrame_iff B ξ).mp hξ]
    _ = z := one_smul B z

private lemma sum_rightInner_mul_rightInner [ImprimitivityBimodule B A E] {k : ℕ}
    {η : Fin k → E} (hη : IsParsevalFrame B η) (x y : E) :
    ∑ r : Fin k, rightInner A x (η r) * rightInner A (η r) y = rightInner A x y := by
  calc ∑ r : Fin k, rightInner A x (η r) * rightInner A (η r) y
      = ∑ r : Fin k, rightInner A x (op (rightInner A (η r) y) • η r) :=
        Finset.sum_congr rfl fun r _ ↦ (rightInner_smul_right ..).symm
    _ = rightInner A x (∑ r : Fin k, op (rightInner A (η r) y) • η r) :=
        (rightInner_sum_right ..).symm
    _ = rightInner A x y := by rw [frame_reconstruct (B := B) hη y]

/-- The Gram matrix of a Parseval frame is a matrix $*$-projection in `M_m(A)`. -/
theorem isStarProjection_gramProj [ImprimitivityBimodule B A E] {m : ℕ} {ξ : Fin m → E}
    (hξ : IsParsevalFrame B ξ) : IsStarProjection (gramProj A ξ) := by
  refine ⟨?_, ?_⟩
  · ext i j; rw [Matrix.mul_apply, gramProj_apply]
    exact sum_rightInner_mul_rightInner (B := B) hξ (ξ i) (ξ j)
  · ext i j; change star (gramProj A ξ j i) = gramProj A ξ i j
    rw [gramProj_apply, gramProj_apply, star_rightInner]

omit [StarOrderedRing B] [CompleteSpace E] [IsScalarTower ℂ B E] in
private lemma exists_fin_sum_leftInner {u : B}
    (hu : u ∈ Submodule.span ℂ (Set.range fun p : E × E ↦ leftInner B p.1 p.2)) :
    ∃ (m : ℕ) (x y : Fin m → E), u = ∑ i : Fin m, leftInner B (x i) (y i) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨⟨x, y⟩, rfl⟩; exact ⟨1, fun _ ↦ x, fun _ ↦ y, by simp⟩
  · exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  · rintro _ _ _ _ ⟨m₁, x₁, y₁, rfl⟩ ⟨m₂, x₂, y₂, rfl⟩
    refine ⟨m₁ + m₂, Fin.addCases x₁ x₂, Fin.addCases y₁ y₂, ?_⟩; rw [Fin.sum_univ_add]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by simp)
      (Finset.sum_congr rfl fun _ _ ↦ by simp)
  · rintro c _ _ ⟨m, x, y, rfl⟩
    refine ⟨m, fun i ↦ c • x i, y, ?_⟩; rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (leftInner_smul_left_complex c (x i) (y i)).symm

/-- Existence of a finite Parseval frame in every unital imprimitivity bimodule
`ImprimitivityBimodule B A E`. -/
theorem exists_parsevalFrame [ImprimitivityBimodule B A E] :
    ∃ (m : ℕ) (ξ : Fin m → E), IsParsevalFrame B ξ := by
  have h1_mem : (1 : B) ∈
      (Submodule.span ℂ (Set.range fun p : E × E ↦ leftInner B p.1 p.2)).topologicalClosure := by
    rw [ImprimitivityBimodule.full_left (B := B) (A := A) (E := E)]; trivial
  obtain ⟨u, hu_span, hu_dist⟩ := Metric.mem_closure_iff.mp h1_mem (1 / 2) (by norm_num)
  rw [dist_eq_norm] at hu_dist
  obtain ⟨m, x, y, rfl⟩ := exists_fin_sum_leftInner (B := B) (E := E) hu_span
  let u : B := ∑ i : Fin m, leftInner B (x i) (y i)
  have hu_unit : IsUnit u := by
    have hlt : ‖(1 : B) - u‖ < 1 := hu_dist.trans (by norm_num)
    simpa only [Units.val_oneSub, sub_sub_cancel] using (Units.oneSub ((1 : B) - u) hlt).isUnit
  let X : WithCStarModule B (Fin m → E) := (WithCStarModule.equiv B (Fin m → E)).symm x
  let Y : WithCStarModule B (Fin m → E) := (WithCStarModule.equiv B (Fin m → E)).symm y
  have hcs : u * star u ≤ ‖Y‖ ^ 2 • ∑ i : Fin m, leftInner B (x i) (x i) := by
    have hYX : inner B Y X = u := rfl
    have hXY : inner B X Y = star u := by rw [← hYX, CStarModule.star_inner]
    have hXX : inner B X X = ∑ i : Fin m, leftInner B (x i) (x i) := rfl
    simpa only [hYX, hXY, hXX] using CStarModule.inner_mul_inner_swap_le (A := B) (x := Y) (y := X)
  let h : B := ∑ i : Fin m, leftInner B (x i) (x i)
  have hh_nonneg : 0 ≤ h := Finset.sum_nonneg fun i _ ↦ leftInner_self_nonneg (x i)
  have huu_pos : IsStrictlyPositive (u * star u) :=
    (hu_unit.mul hu_unit.star).isStrictlyPositive (mul_star_self_nonneg u)
  let c : ℝ := ‖Y‖ ^ 2 + 1; have hc : 0 < c := by positivity
  have hle_scale : u * star u ≤ c • h :=
    hcs.trans (by rw [add_smul, one_smul]; exact le_add_of_nonneg_right hh_nonneg)
  have hh_pos : IsStrictlyPositive h := by
    refine ⟨hh_nonneg, ?_⟩
    have hunit : IsUnit (c • h) := (huu_pos.of_le hle_scale).isUnit
    have hinv : IsUnit (algebraMap ℂ B (c⁻¹ : ℝ) * (c • h)) :=
      (IsUnit.map (algebraMap ℂ B)
        (isUnit_iff_ne_zero.mpr (by exact_mod_cast (inv_ne_zero hc.ne')))).mul hunit
    have heq : algebraMap ℂ B (c⁻¹ : ℝ) * (c • h) = h := by
      rw [← Algebra.smul_def, Complex.coe_smul, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    rwa [heq] at hinv
  let b : B := h ^ (-(1 / 2) : ℝ)
  have hb_sa : star b = b :=
    (IsSelfAdjoint.of_nonneg (CFC.rpow_nonneg (a := h) (y := -(1 / 2)))).star_eq
  refine ⟨m, fun i ↦ b • x i, ?_⟩; rw [isParsevalFrame_iff]
  calc ∑ i : Fin m, leftInner B (b • x i) (b • x i)
      = ∑ i : Fin m, b * leftInner B (x i) (x i) * star b :=
        Finset.sum_congr rfl fun i _ ↦ by rw [leftInner_smul_left, leftInner_smul_right, mul_assoc]
    _ = b * h * b := by rw [hb_sa, ← Finset.sum_mul, ← Finset.mul_sum]
    _ = 1 := CFC.conjugate_rpow_neg_one_half h hh_pos

/-- Frame independence of the $K_0$-class of the Gram projection: any two finite Parseval frames
in `ImprimitivityBimodule B A E` yield stably equivalent Gram matrices and therefore the same
class in `StarProjection.OrderedK0 A`. -/
theorem k0OfProj_gramProj_eq [ImprimitivityBimodule B A E] {m k : ℕ}
    {ξ : Fin m → E} {η : Fin k → E}
    (hξ : IsParsevalFrame B ξ) (hη : IsParsevalFrame B η) :
    StarProjection.k0OfProj (gramProj A ξ) (isStarProjection_gramProj (B := B) hξ) =
      StarProjection.k0OfProj (gramProj A η) (isStarProjection_gramProj (B := B) hη) := by
  rw [StarProjection.k0OfProj_def, StarProjection.k0OfProj_def]
  refine congrArg StarProjection.toOrderedK0
    (StarProjection.ProjectionMonoid.ofProj_eq_ofProj_iff.mpr ?_)
  let V : Matrix (Fin k) (Fin m) A := Matrix.of fun i j ↦ rightInner A (η i) (ξ j)
  refine ⟨V, ?_, ?_⟩
  · have h1 : Vᴴ * V = gramProj A ξ := by
      ext i j; rw [Matrix.mul_apply, gramProj_apply]
      simpa only [V, Matrix.conjTranspose_apply, Matrix.of_apply, star_rightInner] using
        sum_rightInner_mul_rightInner (B := B) hη (ξ i) (ξ j)
    exact h1
  · have h2 : V * Vᴴ = gramProj A η := by
      ext i j; rw [Matrix.mul_apply, gramProj_apply]
      simpa only [V, Matrix.conjTranspose_apply, Matrix.of_apply, star_rightInner] using
        sum_rightInner_mul_rightInner (B := B) hξ (η i) (η j)
    exact h2

variable (B A E) in
/-- Canonical $K_0$-class `[E]_0 ∈ StarProjection.OrderedK0 A` of a unital $B$--$A$ imprimitivity
bimodule, defined as the class of the Gram projection of any finite Parseval frame. -/
noncomputable def k0Class [ImprimitivityBimodule B A E] : StarProjection.OrderedK0 A :=
  let ξ := (exists_parsevalFrame (B := B) (A := A) (E := E)).choose_spec.choose
  let hξ := (exists_parsevalFrame (B := B) (A := A) (E := E)).choose_spec.choose_spec
  StarProjection.k0OfProj (gramProj A ξ) (isStarProjection_gramProj (B := B) hξ)

/-- For every finite Parseval frame `ξ`, `k0Class B A E` equals the $K_0$-class of
`gramProj A ξ`. -/
theorem k0Class_eq_k0OfProj_gramProj [ImprimitivityBimodule B A E] {m : ℕ} {ξ : Fin m → E}
    (hξ : IsParsevalFrame B ξ) :
    k0Class B A E =
      StarProjection.k0OfProj (gramProj A ξ) (isStarProjection_gramProj (B := B) hξ) :=
  k0OfProj_gramProj_eq (B := B)
    (exists_parsevalFrame (B := B) (A := A) (E := E)).choose_spec.choose_spec hξ

/-- **Rieffel trace-scaling theorem**: if tracial states `τA : A →ₚ[ℂ] ℂ` and `τB : B →ₚ[ℂ] ℂ`
satisfy `τA (rightInner A x x) = (c : ℂ) * τB (leftInner B x x)` for all `x : E`, then
`hτA.k0TraceHom (k0Class B A E) = c`. -/
theorem k0TraceHom_k0Class [ImprimitivityBimodule B A E]
    {τA : A →ₚ[ℂ] ℂ} (hτA : τA.IsTracialState)
    {τB : B →ₚ[ℂ] ℂ} (hτB : τB.IsTracialState) {c : ℝ}
    (hscale : ∀ x : E, τA (rightInner A x x) = (c : ℂ) * τB (leftInner B x x)) :
    hτA.k0TraceHom (k0Class B A E) = c := by
  obtain ⟨m, ξ, hξ⟩ := exists_parsevalFrame (B := B) (A := A) (E := E)
  rw [k0Class_eq_k0OfProj_gramProj hξ, hτA.k0TraceHom_k0OfProj,
    PositiveLinearMap.matrixTraceSum_def]
  have hsum : ∑ i : Fin m, τA (gramProj A ξ i i) = (c : ℂ) := by
    calc ∑ i : Fin m, τA (gramProj A ξ i i)
        = ∑ i : Fin m, (c : ℂ) * τB (leftInner B (ξ i) (ξ i)) :=
          Finset.sum_congr rfl fun i _ ↦ hscale (ξ i)
      _ = (c : ℂ) * τB (∑ i : Fin m, leftInner B (ξ i) (ξ i)) := by rw [← Finset.mul_sum, map_sum]
      _ = (c : ℂ) * τB 1 := by rw [(isParsevalFrame_iff B ξ).mp hξ]
      _ = (c : ℂ) := by rw [hτB.map_one, mul_one]
  rw [hsum, Complex.ofReal_re]

end UnitalFrames

section Naturality

variable {B A E B' A' E' : Type*}
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [Module B E] [IsScalarTower ℂ B E] [CStarModule B E]
  [Module Aᵐᵒᵖ E] [IsScalarTower ℂ Aᵐᵒᵖ E] [SMulCommClass B Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E]
  [CStarAlgebra B'] [PartialOrder B'] [StarOrderedRing B']
  [CStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A']
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [CompleteSpace E']
  [Module B' E'] [IsScalarTower ℂ B' E'] [CStarModule B' E']
  [Module A'ᵐᵒᵖ E'] [IsScalarTower ℂ A'ᵐᵒᵖ E'] [SMulCommClass B' A'ᵐᵒᵖ E'] [CStarModule A'ᵐᵒᵖ E']

/-- **Homomorphism / fiber naturality of `k0Class`**: if `φ : A →⋆ₐ[ℂ] A'`, `ψ : B →⋆ₐ[ℂ] B'`,
and `f : E → E'` preserve both inner products along `φ` and `ψ`, then
`StarProjection.OrderedK0.map` along `φ` sends `k0Class B A E` to `k0Class B' A' E'`. -/
theorem orderedK0_map_k0Class [ImprimitivityBimodule B A E] [ImprimitivityBimodule B' A' E']
    (φ : A →⋆ₐ[ℂ] A') (ψ : B →⋆ₐ[ℂ] B') (f : E → E')
    (hleft : ∀ x y : E, leftInner B' (f x) (f y) = ψ (leftInner B x y))
    (hright : ∀ x y : E, rightInner A' (f x) (f y) = φ (rightInner A x y)) :
    StarProjection.OrderedK0.map φ (k0Class B A E) = k0Class B' A' E' := by
  obtain ⟨m, ξ, hξ⟩ := exists_parsevalFrame (B := B) (A := A) (E := E)
  have hfξ : IsParsevalFrame B' (fun i ↦ f (ξ i)) := by
    rw [isParsevalFrame_iff]
    calc ∑ i : Fin m, leftInner B' (f (ξ i)) (f (ξ i))
        = ∑ i : Fin m, ψ (leftInner B (ξ i) (ξ i)) :=
          Finset.sum_congr rfl fun i _ ↦ hleft (ξ i) (ξ i)
      _ = ψ (∑ i : Fin m, leftInner B (ξ i) (ξ i)) := (map_sum ψ ..).symm
      _ = ψ 1 := by rw [(isParsevalFrame_iff B ξ).mp hξ]
      _ = 1 := map_one ψ
  rw [k0Class_eq_k0OfProj_gramProj hξ, StarProjection.OrderedK0.map_k0OfProj,
    k0Class_eq_k0OfProj_gramProj (B := B') (A := A') hfξ]
  have hmat : (gramProj A ξ).map φ = gramProj A' (fun i ↦ f (ξ i)) := by
    ext i j; simp only [Matrix.map_apply, gramProj_apply, hright]
  refine StarProjection.k0OfProj_eq_of_murrayVonNeumannEquiv ?_
  rw [hmat]
  exact StarProjection.murrayVonNeumannEquiv_refl (isStarProjection_gramProj (B := B') hfξ)

end Naturality

section SelfWitnesses

/-- The $K_0$-class of the self-imprimitivity bimodule `A` over a unital $C^*$-algebra `A`
equals the canonical unit class `StarProjection.k0Unit A`. -/
theorem k0Class_self (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    k0Class A A A = StarProjection.k0Unit A := by
  let ξ : Fin 1 → A := fun _ ↦ (1 : A)
  have hξ : IsParsevalFrame A ξ := by
    rw [isParsevalFrame_iff, Fin.sum_univ_one]; change (1 : A) * star (1 : A) = 1; simp
  rw [k0Class_eq_k0OfProj_gramProj hξ, StarProjection.k0Unit_eq_k0OfLevelOne_one,
    StarProjection.k0OfLevelOne_def]
  have hmat : gramProj A ξ = Matrix.of (fun _ _ : Fin 1 ↦ (1 : A)) := by
    ext i j; change star (1 : A) * (1 : A) = 1; simp
  refine StarProjection.k0OfProj_eq_of_murrayVonNeumannEquiv ?_
  rw [hmat]
  exact StarProjection.murrayVonNeumannEquiv_refl
    (StarProjection.MatrixProjection.isStarProjection_finOne (.one A))

/-- Positive non-vacuity witness on `ℂ`: `k0Class ℂ ℂ ℂ = StarProjection.k0Unit ℂ`. -/
theorem k0Class_complex : k0Class ℂ ℂ ℂ = StarProjection.k0Unit ℂ := k0Class_self ℂ

/-- Negative non-vacuity witness on `ℂ`: the zero vector is not a Parseval frame. -/
theorem not_isParsevalFrame_zero_complex :
    ¬ IsParsevalFrame ℂ (fun _ : Fin 1 ↦ (0 : ℂ)) := by
  rw [isParsevalFrame_iff, Fin.sum_univ_one]; change (0 : ℂ) * star (0 : ℂ) ≠ 1; simp

end SelfWitnesses

end ImprimitivityBimodule

/-! ### Companion trace-scaling theorem for pre-imprimitivity bimodules -/

namespace PreImprimitivityBimodule

variable {B A : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {B₀ : StarSubalgebra ℂ B} {A₀ : StarSubalgebra ℂ A}
  {E₀ : Type*} [AddCommGroup E₀] [Module ℂ E₀]

/-- **Pre-imprimitivity trace-scaling theorem**: if tracial states `τA : A →ₚ[ℂ] ℂ` and
`τB : B →ₚ[ℂ] ℂ` satisfy `τA (P.rightInner₀ x x) = (c : ℂ) * τB (P.leftInner₀ x x)`
on the dense pre-imprimitivity bimodule `E₀`, then
`hτA.k0TraceHom (k0Class B A P.Completion) = c`. -/
theorem k0TraceHom_k0Class (P : PreImprimitivityBimodule B A B₀ A₀ E₀)
    {τA : A →ₚ[ℂ] ℂ} (hτA : τA.IsTracialState)
    {τB : B →ₚ[ℂ] ℂ} (hτB : τB.IsTracialState) {c : ℝ}
    (hscale₀ : ∀ x : E₀,
      τA (P.rightInner₀ x x : A) = (c : ℂ) * τB (P.leftInner₀ x x : B)) :
    hτA.k0TraceHom (ImprimitivityBimodule.k0Class B A P.Completion) = c := by
  refine ImprimitivityBimodule.k0TraceHom_k0Class hτA hτB fun z ↦ ?_
  have hcont_lhs : Continuous fun w : P.Completion ↦ τA (rightInner A w w) :=
    (map_continuous τA).comp
      ((continuous_rightInner (A := A) (E := P.Completion)).comp
        (continuous_id.prodMk continuous_id))
  have hcont_rhs : Continuous fun w : P.Completion ↦ (c : ℂ) * τB (leftInner B w w) :=
    continuous_const.mul <| (map_continuous τB).comp
      ((continuous_leftInner (B := B) (E := P.Completion)).comp
        (continuous_id.prodMk continuous_id))
  refine P.denseRange_toCompletion.induction ?_ (isClosed_eq hcont_lhs hcont_rhs) z
  rintro _ ⟨x, rfl⟩; rw [P.rightInner_toCompletion, P.leftInner_toCompletion]; exact hscale₀ x

end PreImprimitivityBimodule

end CStarAlgebra
