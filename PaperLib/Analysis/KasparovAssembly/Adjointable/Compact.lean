/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KasparovAssembly.Adjointable.RankOne
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.CStarAlgebra.Module.Self
public import TauCeti.Analysis.CStarAlgebra.Multiplier.Basic
public import TauCeti.Topology.Algebra.Ring.TwoSidedIdeal

import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Analysis.Normed.Operator.Compact.Orthonormal
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Finite-Rank and Compact Ideals, Self-Module Isomorphisms, and Complex Hilbert Spaces

This module defines the finite-rank and closed compact ideals `𝓕_A(E)` and `𝓚_A(E)` inside
`AdjointableEnd A E`, establishes sandwiching, unitary, and direct-sum stability, proves the
canonical self-module isomorphisms `B ≃⋆ₐ[ℂ] 𝓚_B(B)` and `𝓜(ℂ, B) ≃⋆ₐ[ℂ] 𝓛_B(B)` for any
possibly nonunital `C*`-algebra `B`, identifies `𝓛_ℂ(H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)` and `𝓚_ℂ(H)` with
`IsCompactOperator` on complex Hilbert spaces, and supplies nontrivial positive and negative
witnesses on `ℓ²(ℕ, ℂ)`.

## Main declarations

* `CStarModule.AdjointableEnd.finiteRankSubmodule`,
  `CStarModule.AdjointableEnd.finiteRankSubalgebra`,
  `CStarModule.AdjointableEnd.finiteRankIdeal`, `CStarModule.AdjointableEnd.compactIdeal`, and
  `CStarModule.AdjointableEnd.compactSubalgebra`: finite-rank and closed compact ideals, with
  sandwiching (`comp_mem_compactIdeal`), unitary invariance
  (`conjStarAlgEquiv_mem_compactIdeal_iff`), and block-diagonal stability
  (`prodMap_mem_compactIdeal`).
* `CStarModule.AdjointableEnd.leftMul`, `CStarModule.AdjointableEnd.leftMulHom`,
  `CStarModule.AdjointableEnd.compactSelfEquiv`,
  `CStarModule.AdjointableEnd.ofDoubleCentralizer`,
  `CStarModule.AdjointableEnd.toDoubleCentralizer`, and
  `CStarModule.AdjointableEnd.multiplierSelfEquiv`: isometric `⋆`-isomorphisms `B ≃⋆ₐ[ℂ] 𝓚_B(B)`
  and `𝓜(ℂ, B) ≃⋆ₐ[ℂ] 𝓛_B(B)`.
* `CStarModule.AdjointableEnd.ofContinuousLinearMapComplex`,
  `CStarModule.AdjointableEnd.complexToCLMStarAlgEquiv`,
  `CStarModule.AdjointableEnd.mem_compactIdeal_complex_iff`,
  `CStarModule.AdjointableEnd.lpNatBasisZero`,
  `CStarModule.AdjointableEnd.exists_ne_zero_mem_compactIdeal_lp_nat`, and
  `CStarModule.AdjointableEnd.one_notMem_compactIdeal_lp_nat`: Hilbert-space identification
  `𝓛_ℂ(H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)` and `ℓ²(ℕ, ℂ)` non-vacuity and non-tautology witnesses.

## Source correspondence

* `def:ka-adjointable-rank-one` — `CStarModule.AdjointableEnd.finiteRankSubalgebra`,
  `CStarModule.AdjointableEnd.finiteRankIdeal`, `CStarModule.AdjointableEnd.compactIdeal`,
  `CStarModule.AdjointableEnd.compactSubalgebra`.
* `thm:ka-adjointable-cstar-compact-ideal` — `CStarModule.AdjointableEnd.isClosed_compactIdeal`,
  `CStarModule.AdjointableEnd.compactSelfEquiv`,
  `CStarModule.AdjointableEnd.multiplierSelfEquiv`,
  `CStarModule.AdjointableEnd.complexToCLMStarAlgEquiv`,
  `CStarModule.AdjointableEnd.mem_compactIdeal_complex_iff`,
  `CStarModule.AdjointableEnd.exists_ne_zero_mem_compactIdeal_lp_nat`,
  `CStarModule.AdjointableEnd.one_notMem_compactIdeal_lp_nat`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder CStarAlgebra MultiplierAlgebra InnerProduct
open MulOpposite Filter Topology

namespace CStarModule
namespace AdjointableEnd

/-! ### Finite-Rank and Compact Ideals -/

section CompactIdealDefs
variable (A E : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

/-- Complex linear span `𝓕_A(E)` of generalized rank-one endomorphisms `θ_{ξ, η}` inside
`AdjointableEnd A E`. -/
noncomputable def finiteRankSubmodule : Submodule ℂ (AdjointableEnd A E) :=
  Submodule.span ℂ (Set.range fun p : E × E ↦ AdjointableMap.rankOne A p.1 p.2)

variable {A E}

/-- Every generalized rank-one operator `θ_{ξ, η}` lies in `finiteRankSubmodule A E`. -/
lemma rankOne_mem_finiteRankSubmodule (ξ η : E) :
    AdjointableMap.rankOne A ξ η ∈ finiteRankSubmodule A E := Submodule.subset_span ⟨(ξ, η), rfl⟩

/-- `finiteRankSubmodule A E` is closed under left multiplication by adjointable endomorphisms. -/
lemma mul_mem_finiteRankSubmodule_left (T : AdjointableEnd A E) {K : AdjointableEnd A E}
    (hK : K ∈ finiteRankSubmodule A E) : T * K ∈ finiteRankSubmodule A E := by
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [mul_add]; exact Submodule.add_mem _ hx hy)
    (fun c x _ hx ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx) hK
  rintro _ ⟨⟨ξ, η⟩, rfl⟩; rw [AdjointableMap.mul_rankOne]; exact rankOne_mem_finiteRankSubmodule _ _

/-- `finiteRankSubmodule A E` is closed under right multiplication by adjointable endomorphisms. -/
lemma mul_mem_finiteRankSubmodule_right {K : AdjointableEnd A E}
    (hK : K ∈ finiteRankSubmodule A E) (T : AdjointableEnd A E) :
    K * T ∈ finiteRankSubmodule A E := by
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [add_mul]; exact Submodule.add_mem _ hx hy)
    (fun c x _ hx ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx) hK
  rintro _ ⟨⟨ξ, η⟩, rfl⟩; rw [AdjointableMap.rankOne_mul]; exact rankOne_mem_finiteRankSubmodule _ _

/-- `finiteRankSubmodule A E` is closed under the adjoint involution `star`. -/
lemma star_mem_finiteRankSubmodule {K : AdjointableEnd A E}
    (hK : K ∈ finiteRankSubmodule A E) : star K ∈ finiteRankSubmodule A E := by
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [star_add]; exact Submodule.add_mem _ hx hy)
    (fun c x _ hx ↦ by rw [star_smul]; exact Submodule.smul_mem _ (star c) hx) hK
  rintro _ ⟨⟨ξ, η⟩, rfl⟩; rw [AdjointableMap.star_rankOne]
  exact rankOne_mem_finiteRankSubmodule η ξ

variable (A E)

/-- The nonunital `⋆`-subalgebra `𝓕_A(E)` of finite-rank Hilbert `C*`-module operators. -/
noncomputable def finiteRankSubalgebra : NonUnitalStarSubalgebra ℂ (AdjointableEnd A E) where
  __ := finiteRankSubmodule A E
  mul_mem' hx _ := mul_mem_finiteRankSubmodule_right hx _
  star_mem' hx := star_mem_finiteRankSubmodule hx

/-- The two-sided ideal `𝓕_A(E)` of finite-rank Hilbert `C*`-module operators in
`AdjointableEnd A E`. -/
noncomputable def finiteRankIdeal : TwoSidedIdeal (AdjointableEnd A E) :=
  TwoSidedIdeal.mk' (finiteRankSubmodule A E : Set (AdjointableEnd A E))
    (finiteRankSubmodule A E).zero_mem (fun hx hy ↦ (finiteRankSubmodule A E).add_mem hx hy)
    (fun hx ↦ (finiteRankSubmodule A E).neg_mem hx)
    (fun {x _} hy ↦ mul_mem_finiteRankSubmodule_left x hy)
    (fun {_ y} hx ↦ mul_mem_finiteRankSubmodule_right hx y)

@[simp, grind =] lemma coe_finiteRankSubalgebra :
    (finiteRankSubalgebra A E : Set (AdjointableEnd A E)) = finiteRankSubmodule A E := rfl

@[simp, grind =] lemma coe_finiteRankIdeal :
    (finiteRankIdeal A E : Set (AdjointableEnd A E)) = finiteRankSubmodule A E := by
  simp [finiteRankIdeal]

/-- The closed two-sided ideal `𝓚_A(E) := closure(𝓕_A(E))` of compact Hilbert `C*`-module
operators inside `AdjointableEnd A E`. When `E` is complete, the Calkin quotient
`AdjointableEnd A E ⧸ compactIdeal A E` automatically inherits `CStarAlgebra` via
`TwoSidedIdeal.Quotient.cstarAlgebra`. -/
noncomputable def compactIdeal : TwoSidedIdeal (AdjointableEnd A E) :=
  (finiteRankIdeal A E).topologicalClosure

/-- `compactIdeal A E` is closed in the operator norm topology. -/
instance isClosed_compactIdeal : IsClosed (compactIdeal A E : Set (AdjointableEnd A E)) :=
  TwoSidedIdeal.isClosed_topologicalClosure _

/-- The closed nonunital `⋆`-subalgebra `𝓚_A(E)` of compact Hilbert `C*`-module operators inside
`AdjointableEnd A E` (inheriting `NonUnitalCStarAlgebra` when `E` is complete). -/
noncomputable def compactSubalgebra : NonUnitalStarSubalgebra ℂ (AdjointableEnd A E) :=
  (finiteRankSubalgebra A E).topologicalClosure

/-- `compactSubalgebra A E` is closed in the operator norm topology. -/
instance isClosed_compactSubalgebra :
    IsClosed (compactSubalgebra A E : Set (AdjointableEnd A E)) :=
  NonUnitalStarSubalgebra.isClosed_topologicalClosure _

/-- Complex scalar action on `compactSubalgebra A E` (direct shortcut for `SetLike.smul`). -/
noncomputable instance instSMulComplexCompactSubalgebra : SMul ℂ (compactSubalgebra A E) :=
  SetLike.smul (compactSubalgebra A E)

@[simp, grind =] lemma coe_compactIdeal :
    (compactIdeal A E : Set (AdjointableEnd A E)) = closure (finiteRankSubmodule A E) := by
  rw [compactIdeal, TwoSidedIdeal.coe_topologicalClosure, coe_finiteRankIdeal]

@[simp, grind =] lemma coe_compactSubalgebra :
    (compactSubalgebra A E : Set (AdjointableEnd A E)) = closure (finiteRankSubmodule A E) := rfl

variable {A E}

@[simp, grind =] lemma mem_finiteRankSubalgebra {T : AdjointableEnd A E} :
    T ∈ finiteRankSubalgebra A E ↔ T ∈ finiteRankSubmodule A E := Iff.rfl

@[simp, grind =] lemma mem_finiteRankIdeal {T : AdjointableEnd A E} :
    T ∈ finiteRankIdeal A E ↔ T ∈ finiteRankSubmodule A E := by
  rw [← SetLike.mem_coe, coe_finiteRankIdeal, SetLike.mem_coe]

lemma mem_compactIdeal_iff {T : AdjointableEnd A E} :
    T ∈ compactIdeal A E ↔ T ∈ closure (finiteRankSubmodule A E : Set (AdjointableEnd A E)) := by
  rw [← SetLike.mem_coe, coe_compactIdeal]

@[simp, grind =] lemma mem_compactSubalgebra_iff {T : AdjointableEnd A E} :
    T ∈ compactSubalgebra A E ↔ T ∈ compactIdeal A E := by
  rw [← SetLike.mem_coe, coe_compactSubalgebra, ← coe_compactIdeal, SetLike.mem_coe]

/-- Every generalized rank-one endomorphism belongs to `compactIdeal A E`. -/
theorem rankOne_mem_compactIdeal (ξ η : E) :
    AdjointableMap.rankOne A ξ η ∈ compactIdeal A E :=
  mem_compactIdeal_iff.mpr (subset_closure (rankOne_mem_finiteRankSubmodule ξ η))

/-- Every finite-rank Hilbert `C*`-module endomorphism belongs to `compactIdeal A E`. -/
lemma finiteRank_le_compactIdeal : finiteRankIdeal A E ≤ compactIdeal A E :=
  TwoSidedIdeal.le_topologicalClosure _

/-- `compactIdeal A E` is closed under the adjoint involution `star`. -/
@[simp, grind =] lemma star_mem_compactIdeal_iff {T : AdjointableEnd A E} :
    star T ∈ compactIdeal A E ↔ T ∈ compactIdeal A E := by
  rw [← mem_compactSubalgebra_iff, ← mem_compactSubalgebra_iff]; exact star_mem_iff

/-- Sandwiching any compact operator `T ∈ compactIdeal A E` by `P : AdjointableMap A E F` and
`Q : AdjointableMap A F E` produces a compact operator `(P.comp T).comp Q ∈ compactIdeal A F`. -/
theorem comp_mem_compactIdeal {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]
    (P : AdjointableMap A E F) (Q : AdjointableMap A F E)
    {T : AdjointableEnd A E} (hT : T ∈ compactIdeal A E) :
    (P.comp T).comp Q ∈ compactIdeal A F := by
  rw [mem_compactIdeal_iff] at hT ⊢
  have hzero : sandwichCLM P Q 0 ∈ finiteRankSubmodule A F := by
    rw [map_zero]; exact (finiteRankSubmodule A F).zero_mem
  refine map_mem_closure (f := sandwichCLM P Q) (sandwichCLM P Q).continuous hT fun K hK ↦ ?_
  refine Submodule.span_induction ?_ hzero
    (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hK
  rintro _ ⟨⟨ξ, η⟩, rfl⟩
  rw [sandwichCLM_apply, AdjointableMap.comp_rankOne, AdjointableMap.rankOne_comp]
  exact rankOne_mem_finiteRankSubmodule (P ξ) (Q.adjoint η)

/-- Unitary equivalences preserve the compact ideal: `U T U⁻¹ ∈ 𝓚_A(F) ↔ T ∈ 𝓚_A(E)`. -/
@[grind =] theorem conjStarAlgEquiv_mem_compactIdeal_iff {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]
    (U : UnitaryEquiv A E F) (T : AdjointableEnd A E) :
    U.conjStarAlgEquiv T ∈ compactIdeal A F ↔ T ∈ compactIdeal A E :=
  ⟨fun h ↦ by
    have h' := comp_mem_compactIdeal U.symm.toAdjointableMap U.symm.invAdjointableMap h
    have heq : (U.symm.toAdjointableMap.comp (U.conjStarAlgEquiv T)).comp U.symm.invAdjointableMap =
        T := U.conjStarAlgEquiv.left_inv T
    rwa [heq] at h',
   comp_mem_compactIdeal U.toAdjointableMap U.invAdjointableMap⟩

open WithCStarModule in
/-- Block-diagonal direct sums preserve the compact ideal on `C⋆ᵐᵒᵈ(A, E₁ × E₂)`. -/
theorem prodMap_mem_compactIdeal {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul A E₁] [CStarModule A E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul A E₂] [CStarModule A E₂]
    {T₁ : AdjointableEnd A E₁} {T₂ : AdjointableEnd A E₂}
    (hT₁ : T₁ ∈ compactIdeal A E₁) (hT₂ : T₂ ∈ compactIdeal A E₂) :
    AdjointableMap.prodMap T₁ T₂ ∈ compactIdeal A C⋆ᵐᵒᵈ(A, E₁ × E₂) := by
  rw [AdjointableMap.prodMap_def]
  exact (compactIdeal A C⋆ᵐᵒᵈ(A, E₁ × E₂)).add_mem
    (comp_mem_compactIdeal _ _ hT₁) (comp_mem_compactIdeal _ _ hT₂)

end CompactIdealDefs

/-! ### Self-Module Isomorphisms `𝓚_B(B) ≃⋆ₐ[ℂ] B` and `𝓛_B(B) ≃⋆ₐ[ℂ] 𝓜(ℂ, B)` -/

section SelfModule
variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Left multiplication `L_b(y) = b * y` on `B` as an `AdjointableEnd Bᵐᵒᵖ B` (`L_b* = L_{b*}`). -/
noncomputable def leftMul (b : B) : AdjointableEnd Bᵐᵒᵖ B :=
  ⟨.mul ℂ B b, .mul ℂ B (star b), fun _ _ ↦ unop_injective (by simp [mul_assoc])⟩

@[simp, grind =] lemma leftMul_apply (b x : B) : leftMul b x = b * x := rfl

@[simp, grind =] lemma toContinuousLinearMap_leftMul (b : B) :
    (leftMul b).toContinuousLinearMap = .mul ℂ B b := rfl

@[simp, grind =] lemma adjoint_leftMul (b : B) : (leftMul b).adjoint = .mul ℂ B (star b) := rfl

/-- Left multiplication `b ↦ L_b` as a `⋆`-homomorphism `B →⋆ₙₐ[ℂ] AdjointableEnd Bᵐᵒᵖ B`. -/
noncomputable def leftMulHom : B →⋆ₙₐ[ℂ] AdjointableEnd Bᵐᵒᵖ B where
  toFun := leftMul
  map_smul' c b := by ext x; exact smul_mul_assoc c b x
  map_zero' := by ext x; exact zero_mul x
  map_add' b₁ b₂ := by ext x; exact add_mul b₁ b₂ x
  map_mul' b₁ b₂ := by ext x; exact mul_assoc b₁ b₂ x
  map_star' _ := by ext; rfl

@[simp, grind =] lemma leftMulHom_apply (b x : B) : leftMulHom b x = b * x := rfl

/-- On the right self-module `B`, every generalized rank-one operator `θ_{x, y}` equals left
multiplication `L_{x * star y}`. -/
theorem rankOne_mulOpposite_eq_leftMulHom (x y : B) :
    AdjointableMap.rankOne Bᵐᵒᵖ x y = leftMulHom (x * star y) := by
  ext z
  rw [AdjointableMap.rankOne_apply, leftMulHom_apply, inner_mulOpposite,
    MulOpposite.smul_eq_mul_unop, unop_op, mul_assoc]

/-- Left multiplication `leftMulHom : B →⋆ₙₐ[ℂ] AdjointableEnd Bᵐᵒᵖ B` is norm-preserving. -/
@[simp, grind =] theorem norm_leftMulHom (b : B) : ‖leftMulHom b‖ = ‖b‖ :=
  ContinuousLinearMap.opNorm_mul_apply ℂ B b

variable (B) in
/-- Left multiplication `leftMulHom : B →⋆ₙₐ[ℂ] AdjointableEnd Bᵐᵒᵖ B` is an isometry. -/
theorem isometry_leftMulHom : Isometry (leftMulHom : B → AdjointableEnd Bᵐᵒᵖ B) :=
  AddMonoidHomClass.isometry_of_norm (leftMulHom (B := B)) norm_leftMulHom

/-- The range of `leftMulHom : B →⋆ₙₐ[ℂ] AdjointableEnd Bᵐᵒᵖ B` equals `compactIdeal Bᵐᵒᵖ B`
(and `compactSubalgebra Bᵐᵒᵖ B`). -/
theorem setRange_leftMulHom_eq_compactIdeal :
    Set.range (leftMulHom : B → AdjointableEnd Bᵐᵒᵖ B) = compactIdeal Bᵐᵒᵖ B := by
  apply Set.Subset.antisymm
  · rintro _ ⟨b, rfl⟩
    rw [SetLike.mem_coe, mem_compactIdeal_iff]
    have hl := CStarAlgebra.increasingApproximateUnit B
    have := hl.neBot
    have hlim : Tendsto (fun e : B ↦ leftMulHom (b * star e))
        (CStarAlgebra.approximateUnit B) (𝓝 (leftMulHom b)) := by
      have hmul : Tendsto (fun e : B ↦ b * star e) (CStarAlgebra.approximateUnit B) (𝓝 b) := by
        refine (hl.tendsto_mul_left b).congr' ?_
        filter_upwards [hl.eventually_star_eq] with e he
        rw [he]
      exact ((isometry_leftMulHom B).continuous.tendsto b).comp hmul
    refine mem_closure_of_tendsto hlim (Eventually.of_forall fun e ↦ ?_)
    rw [← rankOne_mulOpposite_eq_leftMulHom]
    exact rankOne_mem_finiteRankSubmodule b e
  · rw [coe_compactIdeal]
    refine closure_minimal ?_ (isometry_leftMulHom B).isClosedEmbedding.isClosed_range
    intro K hK
    refine Submodule.span_induction ?_ ⟨0, map_zero leftMulHom⟩
      (fun x y _ _ ⟨bx, hbx⟩ ⟨by', hby⟩ ↦ ⟨bx + by', by rw [map_add, hbx, hby]⟩)
      (fun c x _ ⟨bx, hbx⟩ ↦ ⟨c • bx, by rw [map_smul, hbx]⟩) hK
    rintro _ ⟨⟨x, y⟩, rfl⟩
    exact ⟨x * star y, (rankOne_mulOpposite_eq_leftMulHom x y).symm⟩

/-- Every `leftMulHom b` lies in `compactSubalgebra Bᵐᵒᵖ B` (and `compactIdeal Bᵐᵒᵖ B`). -/
lemma leftMulHom_mem_compactSubalgebra (b : B) :
    leftMulHom b ∈ compactSubalgebra Bᵐᵒᵖ B := by
  rw [mem_compactSubalgebra_iff, ← SetLike.mem_coe, ← setRange_leftMulHom_eq_compactIdeal]
  exact ⟨b, rfl⟩

/-- Canonical `⋆`-algebra isomorphism `B ≃⋆ₐ[ℂ] ↥(compactSubalgebra Bᵐᵒᵖ B)` (`𝓚_B(B) ≅ B`). -/
noncomputable def compactSelfEquiv : B ≃⋆ₐ[ℂ] compactSubalgebra Bᵐᵒᵖ B :=
  StarAlgEquiv.ofBijective
    (leftMulHom.codRestrict (compactSubalgebra Bᵐᵒᵖ B) leftMulHom_mem_compactSubalgebra)
    ⟨fun _ _ h ↦ (isometry_leftMulHom B).injective (congrArg Subtype.val h), fun T ↦ by
      have hT : (T : AdjointableEnd Bᵐᵒᵖ B) ∈ Set.range (leftMulHom : B → AdjointableEnd Bᵐᵒᵖ B) :=
        by rw [setRange_leftMulHom_eq_compactIdeal, SetLike.mem_coe, ← mem_compactSubalgebra_iff]
           exact T.2
      obtain ⟨b, hb⟩ := hT
      exact ⟨b, Subtype.ext hb⟩⟩

@[simp, grind =] lemma coe_compactSelfEquiv_apply (b : B) :
    ((compactSelfEquiv b : compactSubalgebra Bᵐᵒᵖ B) : AdjointableEnd Bᵐᵒᵖ B) = leftMulHom b := rfl

/-- Map a double centralizer `m ∈ 𝓜(ℂ, B)` to its left centralizer viewed as an adjointable
endomorphism of `B` over itself (`(m.fst, star ∘ m.snd ∘ star)`). -/
noncomputable def ofDoubleCentralizer (m : 𝓜(ℂ, B)) : AdjointableEnd Bᵐᵒᵖ B where
  toContinuousLinearMap := m.fst
  adjoint := (star m).fst
  inner_map_left' x y := by
    apply unop_injective
    simp only [unop_inner_mulOpposite, DoubleCentralizer.star_fst]
    calc star (m.fst x) * y = star (star y * m.fst x) := by simp
      _ = star (m.snd (star y) * x) := by rw [m.central (star y) x]
      _ = star x * star (m.snd (star y)) := by simp

@[simp, grind =] lemma ofDoubleCentralizer_apply (m : 𝓜(ℂ, B)) (x : B) :
    ofDoubleCentralizer m x = m.fst x := rfl

/-- Map an adjointable endomorphism `T ∈ 𝓛_B(B)` to the double centralizer
`DoubleCentralizer.ofAdjoint T T*` in `𝓜(ℂ, B)`. -/
noncomputable def toDoubleCentralizer (T : AdjointableEnd Bᵐᵒᵖ B) : 𝓜(ℂ, B) :=
  DoubleCentralizer.ofAdjoint T.toContinuousLinearMap T.adjoint fun x y ↦ by
    have h := congrArg unop (T.inner_map_right x y)
    rw [unop_inner_mulOpposite, unop_inner_mulOpposite] at h; exact h.symm

@[simp, grind =] lemma toDoubleCentralizer_fst (T : AdjointableEnd Bᵐᵒᵖ B) :
    (toDoubleCentralizer T).fst = T.toContinuousLinearMap := DoubleCentralizer.ofAdjoint_fst

/-- Canonical unital isometric `⋆`-algebra isomorphism `𝓜(ℂ, B) ≃⋆ₐ[ℂ] AdjointableEnd Bᵐᵒᵖ B`
(`𝓜(B) ≅ 𝓛_B(B)`). -/
noncomputable def multiplierSelfEquiv : 𝓜(ℂ, B) ≃⋆ₐ[ℂ] AdjointableEnd Bᵐᵒᵖ B where
  toFun := ofDoubleCentralizer
  invFun := toDoubleCentralizer
  left_inv _ := DoubleCentralizer.ext_fst fun _ ↦ by simp
  right_inv _ := AdjointableMap.ext fun _ ↦ by simp
  map_mul' _ _ := AdjointableMap.ext fun _ ↦ rfl
  map_add' _ _ := AdjointableMap.ext fun _ ↦ rfl
  map_smul' _ _ := AdjointableMap.ext fun _ ↦ rfl
  map_star' _ := AdjointableMap.ext fun _ ↦ rfl

@[simp, grind =] lemma multiplierSelfEquiv_apply_apply (m : 𝓜(ℂ, B)) (x : B) :
    multiplierSelfEquiv m x = m.fst x := rfl

@[simp, grind =] lemma multiplierSelfEquiv_symm_fst (T : AdjointableEnd Bᵐᵒᵖ B) :
    (multiplierSelfEquiv.symm T).fst = T.toContinuousLinearMap := DoubleCentralizer.ofAdjoint_fst

@[simp, grind =] lemma multiplierSelfEquiv_coe (b : B) :
    multiplierSelfEquiv (b : 𝓜(ℂ, B)) = leftMulHom b := AdjointableMap.ext fun _ ↦ rfl

end SelfModule

/-! ### Complex Hilbert Space Isomorphism `𝓛_ℂ(H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)` and `ℓ²(ℕ, ℂ)` Witnesses -/

section ComplexHilbertSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

@[simp, grind =] lemma toContinuousLinearMap_rankOne_complex (ξ η : H) :
    (AdjointableMap.rankOne ℂ ξ η).toContinuousLinearMap = InnerProductSpace.rankOne ℂ ξ η := by
  ext ζ; rfl

variable [CompleteSpace H]

/-- Every continuous linear operator `T : H →L[ℂ] H` on a complex Hilbert space is adjointable
over `ℂ`, with adjoint given by the Hilbert-space adjoint `T†`. -/
noncomputable def ofContinuousLinearMapComplex (T : H →L[ℂ] H) : AdjointableEnd ℂ H :=
  ⟨T, T†, fun x y ↦ (T.adjoint_inner_right x y).symm⟩

/-- Canonical unital isometric `⋆`-algebra isomorphism
`AdjointableEnd ℂ H ≃⋆ₐ[ℂ] (H →L[ℂ] H)` (`𝓛_ℂ(H) ≅ 𝓑(H)`). -/
noncomputable def complexToCLMStarAlgEquiv : AdjointableEnd ℂ H ≃⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun T := T.toContinuousLinearMap
  invFun := ofContinuousLinearMapComplex
  left_inv _ := AdjointableMap.ext fun _ ↦ rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' T := by
    ext x; refine ext_inner_left (A := ℂ) fun y ↦ ?_
    change ⟪y, T.adjoint x⟫_ℂ = ⟪y, (T.toContinuousLinearMap†) x⟫_ℂ
    rw [← T.inner_map_left, ContinuousLinearMap.adjoint_inner_right]; rfl

@[simp, grind =] lemma complexToCLMStarAlgEquiv_apply (T : AdjointableEnd ℂ H) :
    complexToCLMStarAlgEquiv T = T.toContinuousLinearMap := rfl

@[simp, grind =] lemma complexToCLMStarAlgEquiv_symm_apply (T : H →L[ℂ] H) (x : H) :
    complexToCLMStarAlgEquiv.symm T x = T x := rfl

/-- Under `complexToCLMStarAlgEquiv`, the generalized rank-one operator `AdjointableMap.rankOne ℂ`
maps to the standard Hilbert-space rank-one operator `InnerProductSpace.rankOne ℂ`. -/
@[grind =] theorem complexToCLMStarAlgEquiv_rankOne (ξ η : H) :
    complexToCLMStarAlgEquiv (AdjointableMap.rankOne ℂ ξ η) =
      InnerProductSpace.rankOne ℂ ξ η := toContinuousLinearMap_rankOne_complex ξ η

/-- On a complex Hilbert space `H`, `compactIdeal ℂ H` coincides with the classical ideal of
compact operators (`IsCompactOperator T.toContinuousLinearMap`). -/
theorem mem_compactIdeal_complex_iff (T : AdjointableEnd ℂ H) :
    T ∈ compactIdeal ℂ H ↔ IsCompactOperator T.toContinuousLinearMap := by
  constructor
  · intro hT
    rw [mem_compactIdeal_iff] at hT
    have hcont : Continuous (complexToCLMStarAlgEquiv : AdjointableEnd ℂ H → (H →L[ℂ] H)) :=
      (StarAlgEquiv.isometry complexToCLMStarAlgEquiv).continuous
    have hcl : T.toContinuousLinearMap ∈
        closure ((complexToCLMStarAlgEquiv : AdjointableEnd ℂ H → (H →L[ℂ] H)) ''
          (finiteRankSubmodule ℂ H)) :=
      image_closure_subset_closure_image hcont (Set.mem_image_of_mem _ hT)
    refine isClosed_setOfPred_isCompactOperator.closure_subset_iff.mpr ?_ hcl
    rintro _ ⟨K, hK, rfl⟩
    refine Submodule.span_induction ?_ isCompactOperator_zero
      (fun x y _ _ hx hy ↦ hx.add hy) (fun c x _ hx ↦ hx.smul c) hK
    rintro _ ⟨⟨ξ, η⟩, rfl⟩
    change IsCompactOperator (InnerProductSpace.rankOne ℂ ξ η)
    rw [InnerProductSpace.rankOne_def']
    exact LinearMap.HasFiniteRange.isCompactOperator
      (LinearMap.HasFiniteRange.of_finite_dom.comp_right _)
  · intro hT
    obtain ⟨ι, e, f, σ, _, _, _, _, _, hsum, _⟩ := hT.exists_orthonormal_hasSum_rankOne
    let φ : (H →L[ℂ] H) ≃L[ℂ] AdjointableEnd ℂ H :=
      complexToCLMStarAlgEquiv.symm.toContinuousLinearEquiv
    have hsum' : HasSum
        (fun i ↦ (σ i : ℂ) • AdjointableMap.rankOne ℂ (f i) (e i)) T := by
      have hterm : (fun i ↦ φ ((σ i : ℂ) • InnerProductSpace.rankOne ℂ (f i) (e i))) =
          fun i ↦ (σ i : ℂ) • AdjointableMap.rankOne ℂ (f i) (e i) := by
        funext i
        rw [map_smul, StarAlgEquiv.coe_toContinuousLinearEquiv, ← complexToCLMStarAlgEquiv_rankOne,
          complexToCLMStarAlgEquiv.symm_apply_apply]
      have hφT : φ T.toContinuousLinearMap = T := by
        rw [StarAlgEquiv.coe_toContinuousLinearEquiv, ← complexToCLMStarAlgEquiv_apply]
        exact complexToCLMStarAlgEquiv.symm_apply_apply T
      rw [← hterm, ← hφT]; exact hsum.map φ φ.continuous
    rw [mem_compactIdeal_iff]
    refine mem_closure_of_tendsto hsum' (Eventually.of_forall fun s ↦ ?_)
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    exact Submodule.smul_mem _ _ (rankOne_mem_finiteRankSubmodule (f i) (e i))

/-- Standard `0`-th basis vector `e₀ ∈ ℓ²(ℕ, ℂ)` (`lp (fun _ : ℕ ↦ ℂ) 2`). -/
noncomputable def lpNatBasisZero : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)

lemma lpNatBasisZero_def : lpNatBasisZero = lp.single 2 0 (1 : ℂ) := rfl

@[simp, grind =] lemma norm_lpNatBasisZero : ‖lpNatBasisZero‖ = 1 := by
  simp [lpNatBasisZero, lp.norm_single]

/-- The `0`-th standard basis vector `lpNatBasisZero` in `ℓ²(ℕ, ℂ)` has unit self-inner product. -/
@[grind =] lemma inner_lpNatBasisZero_self : ⟪lpNatBasisZero, lpNatBasisZero⟫_ℂ = 1 := by
  simp [lpNatBasisZero]

@[simp] lemma lpNatBasisZero_ne_zero : lpNatBasisZero ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_lpNatBasisZero]; exact one_ne_zero

/-- Non-vacuity positive witness on `ℓ²(ℕ, ℂ)`: `θ_{e₀, e₀} ∈ 𝓚_ℂ(ℓ²(ℕ))` and `θ_{e₀, e₀} ≠ 0`. -/
theorem rankOne_lpNatBasisZero_mem_and_ne_zero :
    AdjointableMap.rankOne ℂ lpNatBasisZero lpNatBasisZero ∈
        compactIdeal ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      AdjointableMap.rankOne ℂ lpNatBasisZero lpNatBasisZero ≠ 0 := by
  refine ⟨rankOne_mem_compactIdeal _ _, fun h0 ↦ lpNatBasisZero_ne_zero ?_⟩
  simpa using DFunLike.congr_fun h0 lpNatBasisZero

/-- Existential non-vacuity witness: `compactIdeal ℂ (lp (fun _ : ℕ ↦ ℂ) 2)` contains a nonzero
operator. -/
theorem exists_ne_zero_mem_compactIdeal_lp_nat :
    ∃ T : AdjointableEnd ℂ (lp (fun _ : ℕ ↦ ℂ) 2),
      T ∈ compactIdeal ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧ T ≠ 0 :=
  ⟨_, rankOne_lpNatBasisZero_mem_and_ne_zero⟩

/-- Non-tautology negative witness on `ℓ²(ℕ, ℂ)`: the identity operator `1` belongs to
`AdjointableEnd ℂ (lp (fun _ : ℕ ↦ ℂ) 2)` and does NOT lie in
`compactIdeal ℂ (lp (fun _ : ℕ ↦ ℂ) 2)`. -/
theorem one_notMem_compactIdeal_lp_nat :
    (1 : AdjointableEnd ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) ∉
      compactIdeal ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
  rw [mem_compactIdeal_complex_iff, AdjointableMap.toContinuousLinearMap_one]
  intro hcomp
  have hfin := IsCompactOperator.finite_setOf_le_norm_of_orthonormal
    (T := (LinearMap.id : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] _)) hcomp
    (default : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2)).orthonormal
    (μ := fun _ : ℕ ↦ (1 : ℂ)) (fun _ ↦ by simp) (δ := 1) one_pos
  exact Set.infinite_univ (hfin.subset fun _ _ ↦ by simp)

end ComplexHilbertSpace
end AdjointableEnd
end CStarModule
