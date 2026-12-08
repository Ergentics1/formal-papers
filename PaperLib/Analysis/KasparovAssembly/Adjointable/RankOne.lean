/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KasparovAssembly.Adjointable.Basic
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions

/-!
# Unitary Equivalences, Direct Sums, and Generalized Rank-One Operators

This module builds unitary equivalences, block-diagonal direct sums on `C⋆ᵐᵒᵈ(A, E₁ × E₂)`,
generalized rank-one operators `θ_{ξ, η}(ζ) = ⟪η, ζ⟫_A • ξ`, and continuous sandwiching maps on top
of `PaperLib.Analysis.KasparovAssembly.Adjointable.Basic`.

## Main declarations

* `CStarModule.UnitaryEquiv`: unitary isomorphisms `U : E → F` (`U* U = 1`, `U U* = 1`) preserving
  `A`-valued inner products and norms, with `refl`, `symm`, `trans`, and
  `conjStarAlgEquiv : AdjointableEnd A E ≃⋆ₐ[ℂ] AdjointableEnd A F`.
* `CStarModule.AdjointableMap.inl`, `CStarModule.AdjointableMap.inr`,
  `CStarModule.AdjointableMap.fst`, `CStarModule.AdjointableMap.snd`,
  `CStarModule.AdjointableMap.prodMap`, and `CStarModule.AdjointableMap.prodMapStarAlgHom`:
  coordinate inclusions/projections and block-diagonal direct sums of adjointable maps on
  `C⋆ᵐᵒᵈ(A, E₁ × E₂)`.
* `CStarModule.AdjointableMap.rankOneCLM` and `CStarModule.AdjointableMap.rankOne`: generalized
  rank-one operators `ζ ↦ ⟪η, ζ⟫_A • ξ` with norm bound `norm_rankOne_le`, adjoint identity
  `adjoint_rankOne`, two-sided absorption (`comp_rankOne`, `rankOne_comp`), and composition laws
  (`rankOne_comp_rankOne`, `rankOne_comp_rankOne'`).
* `CStarModule.AdjointableEnd.sandwichCLM`: continuous `ℂ`-linear sandwiching operator
  `T ↦ (P.comp T).comp Q`.

## Source correspondence

* `def:ka-adjointable-rank-one` — `CStarModule.AdjointableMap.rankOne`.
* `thm:ka-adjointable-cstar-compact-ideal` — `CStarModule.AdjointableMap.norm_rankOne_le`,
  `CStarModule.AdjointableMap.adjoint_rankOne`, `CStarModule.AdjointableMap.comp_rankOne`,
  `CStarModule.AdjointableMap.rankOne_comp`, `CStarModule.AdjointableMap.rankOne_comp_rankOne`,
  `CStarModule.AdjointableMap.rankOne_comp_rankOne'`.
-/

@[expose] public section

open scoped InnerProductSpace CStarAlgebra

namespace CStarModule

/-! ### Unitary Equivalences and Block-Diagonal Direct Sums -/

/-- A right-module unitary equivalence `U : E → F` between Hilbert `C*`-modules over `A`, bundling
adjointable maps `toAdjointableMap : AdjointableMap A E F` and
`invAdjointableMap : AdjointableMap A F E` with `U⁻¹ ∘ U = id`, `U ∘ U⁻¹ = id`, and `U* = U⁻¹`. -/
structure UnitaryEquiv (A E F : Type*) [Inner A E] [Inner A F]
    [TopologicalSpace E] [AddCommMonoid E] [Module ℂ E]
    [TopologicalSpace F] [AddCommMonoid F] [Module ℂ F] where
  /-- Forward adjointable operator `E → F`. -/
  toAdjointableMap : AdjointableMap A E F
  /-- Inverse (and adjoint) operator `F → E`. -/
  invAdjointableMap : AdjointableMap A F E
  /-- Left-inverse law `U⁻¹ (U x) = x`. -/
  left_inv' : ∀ x : E,
    invAdjointableMap.toContinuousLinearMap (toAdjointableMap.toContinuousLinearMap x) = x
  /-- Right-inverse law `U (U⁻¹ y) = y`. -/
  right_inv' : ∀ y : F,
    toAdjointableMap.toContinuousLinearMap (invAdjointableMap.toContinuousLinearMap y) = y
  /-- Unitarity condition `U* = U⁻¹`. -/
  adjoint_eq_inv : toAdjointableMap.adjoint = invAdjointableMap.toContinuousLinearMap

namespace UnitaryEquiv
section Basic
variable {A E F G : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul A G] [CStarModule A G]

/-- Coercion of `UnitaryEquiv A E F` to functions `E → F`. -/
instance instFunLike : FunLike (UnitaryEquiv A E F) E F where
  coe U := U.toAdjointableMap
  coe_injective U₁ U₂ h := by
    have hto : U₁.toAdjointableMap = U₂.toAdjointableMap := DFunLike.coe_injective h
    have hinv : U₁.invAdjointableMap = U₂.invAdjointableMap := by
      apply AdjointableMap.toContinuousLinearMap_injective
      rw [← U₁.adjoint_eq_inv, ← U₂.adjoint_eq_inv, hto]
    cases U₁; cases U₂; congr

/-- `UnitaryEquiv A E F` is a class of continuous `ℂ`-linear maps. -/
instance instContinuousLinearMapClass :
    ContinuousLinearMapClass (UnitaryEquiv A E F) ℂ E F where
  map_add U := map_add U.toAdjointableMap
  map_smulₛₗ U := map_smul U.toAdjointableMap
  map_continuous U := map_continuous U.toAdjointableMap

@[ext] lemma ext {U₁ U₂ : UnitaryEquiv A E F} (h : ∀ x, U₁ x = U₂ x) : U₁ = U₂ :=
  DFunLike.ext U₁ U₂ h

@[simp, grind =] lemma toAdjointableMap_apply (U : UnitaryEquiv A E F) (x : E) :
    U.toAdjointableMap x = U x := rfl

@[simp, grind =] lemma left_inv (U : UnitaryEquiv A E F) (x : E) :
    U.invAdjointableMap (U x) = x := U.left_inv' x

@[simp, grind =] lemma right_inv (U : UnitaryEquiv A E F) (y : F) :
    U (U.invAdjointableMap y) = y := U.right_inv' y

@[simp, grind =] lemma adjoint_toAdjointableMap (U : UnitaryEquiv A E F) :
    U.toAdjointableMap.adjoint = U.invAdjointableMap.toContinuousLinearMap := U.adjoint_eq_inv

@[simp, grind =] lemma symm_toAdjointableMap (U : UnitaryEquiv A E F) :
    U.toAdjointableMap.symm = U.invAdjointableMap :=
  AdjointableMap.toContinuousLinearMap_injective U.adjoint_eq_inv

@[simp, grind =] lemma inv_comp_self (U : UnitaryEquiv A E F) :
    U.invAdjointableMap.comp U.toAdjointableMap = .id := AdjointableMap.ext U.left_inv

@[simp, grind =] lemma self_comp_inv (U : UnitaryEquiv A E F) :
    U.toAdjointableMap.comp U.invAdjointableMap = .id := AdjointableMap.ext U.right_inv

/-- Every unitary equivalence preserves the `A`-valued inner product: `⟪U x, U y⟫_A = ⟪x, y⟫_A`. -/
@[simp, grind =] lemma inner_map_map (U : UnitaryEquiv A E F) (x y : E) :
    ⟪U x, U y⟫_A = ⟪x, y⟫_A := by
  calc ⟪U x, U y⟫_A
      = ⟪x, U.toAdjointableMap.adjoint (U y)⟫_A := U.toAdjointableMap.inner_map_left x (U y)
    _ = ⟪x, U.invAdjointableMap (U y)⟫_A := by rw [U.adjoint_eq_inv]; rfl
    _ = ⟪x, y⟫_A := by rw [U.left_inv]

/-- Every unitary equivalence is norm-preserving: `‖U x‖ = ‖x‖`. -/
@[simp, grind =] lemma norm_map (U : UnitaryEquiv A E F) (x : E) : ‖U x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_norm_inner_self (A := A), norm_eq_sqrt_norm_inner_self (A := A) (x := x),
    U.inner_map_map]

/-- Every unitary equivalence automatically intertwines the `A`-action. -/
@[simp, grind =] lemma map_op_smul (U : UnitaryEquiv A E F) (a : A) (x : E) : U (a • x) = a • U x :=
  U.toAdjointableMap.map_op_smul a x

/-- Identity unitary equivalence on `E`. -/
def refl : UnitaryEquiv A E E := ⟨.id, .id, fun _ ↦ rfl, fun _ ↦ rfl, rfl⟩

@[simp, grind =] lemma refl_apply (x : E) : (refl : UnitaryEquiv A E E) x = x := rfl

@[simp, grind =] lemma toAdjointableMap_refl :
    (refl : UnitaryEquiv A E E).toAdjointableMap = .id := rfl

/-- Inverse unitary equivalence `U.symm : UnitaryEquiv A F E`. -/
def symm (U : UnitaryEquiv A E F) : UnitaryEquiv A F E :=
  ⟨U.invAdjointableMap, U.toAdjointableMap, U.right_inv', U.left_inv',
    by rw [← U.symm_toAdjointableMap]; rfl⟩

@[simp, grind =] lemma symm_apply_apply (U : UnitaryEquiv A E F) (x : E) :
    U.symm (U x) = x := U.left_inv x

@[simp, grind =] lemma apply_symm_apply (U : UnitaryEquiv A E F) (y : F) :
    U (U.symm y) = y := U.right_inv y

@[simp, grind =] lemma toAdjointableMap_symm (U : UnitaryEquiv A E F) :
    U.symm.toAdjointableMap = U.invAdjointableMap := rfl

@[simp, grind =] lemma invAdjointableMap_symm (U : UnitaryEquiv A E F) :
    U.symm.invAdjointableMap = U.toAdjointableMap := rfl

@[simp, grind =] lemma symm_symm (U : UnitaryEquiv A E F) : U.symm.symm = U := ext fun _ ↦ rfl

/-- Composition of unitary equivalences `U.trans V : UnitaryEquiv A E G`. -/
def trans (U : UnitaryEquiv A E F) (V : UnitaryEquiv A F G) : UnitaryEquiv A E G :=
  ⟨V.toAdjointableMap.comp U.toAdjointableMap, U.invAdjointableMap.comp V.invAdjointableMap,
    fun x ↦ by
      change U.invAdjointableMap (V.invAdjointableMap (V (U x))) = x; rw [V.left_inv, U.left_inv],
    fun z ↦ by
      change V (U (U.invAdjointableMap (V.invAdjointableMap z))) = z; rw [U.right_inv, V.right_inv],
    by rw [AdjointableMap.adjoint_comp, AdjointableMap.toContinuousLinearMap_comp,
      U.adjoint_eq_inv, V.adjoint_eq_inv]⟩

@[simp, grind =] lemma trans_apply (U : UnitaryEquiv A E F) (V : UnitaryEquiv A F G) (x : E) :
    U.trans V x = V (U x) := rfl

/-- Unitary conjugation `T ↦ U ∘ T ∘ U⁻¹` as a unital `⋆`-algebra isomorphism. -/
def conjStarAlgEquiv (U : UnitaryEquiv A E F) : AdjointableEnd A E ≃⋆ₐ[ℂ] AdjointableEnd A F where
  toFun T := (U.toAdjointableMap.comp T).comp U.invAdjointableMap
  invFun S := (U.invAdjointableMap.comp S).comp U.toAdjointableMap
  left_inv T := by
    ext x; change U.invAdjointableMap (U (T (U.invAdjointableMap (U x)))) = T x
    rw [U.left_inv, U.left_inv]
  right_inv S := by
    ext y; change U (U.invAdjointableMap (S (U (U.invAdjointableMap y)))) = S y
    rw [U.right_inv, U.right_inv]
  map_mul' T₁ T₂ := by
    ext y; change U (T₁ (T₂ (U.invAdjointableMap y))) =
      U (T₁ (U.invAdjointableMap (U (T₂ (U.invAdjointableMap y))))); rw [U.left_inv]
  map_add' _ _ := by ext; simp [map_add]
  map_smul' _ _ := by ext; simp [map_smul]
  map_star' T := by
    ext y; change U (T.adjoint (U.invAdjointableMap y)) =
      U.invAdjointableMap.adjoint (T.adjoint (U.toAdjointableMap.adjoint y))
    rw [U.adjoint_eq_inv, ← U.symm_toAdjointableMap]; rfl

@[simp, grind =] lemma conjStarAlgEquiv_apply (U : UnitaryEquiv A E F) (T : AdjointableEnd A E) :
    U.conjStarAlgEquiv T = (U.toAdjointableMap.comp T).comp U.invAdjointableMap := rfl

@[simp, grind =] lemma conjStarAlgEquiv_symm (U : UnitaryEquiv A E F) :
    U.conjStarAlgEquiv.symm = U.symm.conjStarAlgEquiv := rfl

end Basic
end UnitaryEquiv

namespace AdjointableMap

section ProdMapCoords
open WithCStarModule
variable (A E₁ E₂ : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul A E₁] [CStarModule A E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul A E₂] [CStarModule A E₂]

/-- Coordinate inclusion `x₁ ↦ (x₁, 0)` into `C⋆ᵐᵒᵈ(A, E₁ × E₂)` with adjoint `(y₁, y₂) ↦ y₁`. -/
noncomputable def inl : AdjointableMap A E₁ C⋆ᵐᵒᵈ(A, E₁ × E₂) :=
  ⟨((equivL (R := ℂ) (A := A) (E := E₁ × E₂)).symm : (E₁ × E₂) →L[ℂ] _) ∘L .inl ℂ E₁ E₂,
    (.fst ℂ E₁ E₂) ∘L ((equivL (R := ℂ) (A := A) (E := E₁ × E₂)) : C⋆ᵐᵒᵈ(A, E₁ × E₂) →L[ℂ] _),
    fun _ _ ↦ by simp [WithCStarModule.prod_inner]⟩

/-- Coordinate inclusion `x₂ ↦ (0, x₂)` into `C⋆ᵐᵒᵈ(A, E₁ × E₂)` with adjoint `(y₁, y₂) ↦ y₂`. -/
noncomputable def inr : AdjointableMap A E₂ C⋆ᵐᵒᵈ(A, E₁ × E₂) :=
  ⟨((equivL (R := ℂ) (A := A) (E := E₁ × E₂)).symm : (E₁ × E₂) →L[ℂ] _) ∘L .inr ℂ E₁ E₂,
    (.snd ℂ E₁ E₂) ∘L ((equivL (R := ℂ) (A := A) (E := E₁ × E₂)) : C⋆ᵐᵒᵈ(A, E₁ × E₂) →L[ℂ] _),
    fun _ _ ↦ by simp [WithCStarModule.prod_inner]⟩

/-- First coordinate projection `(x₁, x₂) ↦ x₁` out of `C⋆ᵐᵒᵈ(A, E₁ × E₂)`. -/
noncomputable def fst : AdjointableMap A C⋆ᵐᵒᵈ(A, E₁ × E₂) E₁ := (inl A E₁ E₂).symm

/-- Second coordinate projection `(x₁, x₂) ↦ x₂` out of `C⋆ᵐᵒᵈ(A, E₁ × E₂)`. -/
noncomputable def snd : AdjointableMap A C⋆ᵐᵒᵈ(A, E₁ × E₂) E₂ := (inr A E₁ E₂).symm

variable {A E₁ E₂}
@[simp, grind =] lemma inl_fst (x₁ : E₁) : (inl A E₁ E₂ x₁).fst = x₁ := rfl

@[simp, grind =] lemma inl_snd (x₁ : E₁) : (inl A E₁ E₂ x₁).snd = 0 := rfl

@[simp, grind =] lemma inr_fst (x₂ : E₂) : (inr A E₁ E₂ x₂).fst = 0 := rfl

@[simp, grind =] lemma inr_snd (x₂ : E₂) : (inr A E₁ E₂ x₂).snd = x₂ := rfl

@[simp, grind =] lemma fst_apply (x : C⋆ᵐᵒᵈ(A, E₁ × E₂)) : fst A E₁ E₂ x = x.fst := rfl

@[simp, grind =] lemma snd_apply (x : C⋆ᵐᵒᵈ(A, E₁ × E₂)) : snd A E₁ E₂ x = x.snd := rfl

end ProdMapCoords

section ProdMap
open WithCStarModule
variable {A E₁ E₂ F₁ F₂ : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul A E₁] [CStarModule A E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul A E₂] [CStarModule A E₂]
  [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [SMul A F₁] [CStarModule A F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [SMul A F₂] [CStarModule A F₂]

/-- Block-diagonal direct sum `T₁ ⊕ T₂` of adjointable maps on `C⋆ᵐᵒᵈ(A, E₁ × E₂)`. -/
noncomputable def prodMap (T₁ : AdjointableMap A E₁ F₁) (T₂ : AdjointableMap A E₂ F₂) :
    AdjointableMap A C⋆ᵐᵒᵈ(A, E₁ × E₂) C⋆ᵐᵒᵈ(A, F₁ × F₂) :=
  ((inl A F₁ F₂).comp T₁).comp (fst A E₁ E₂) + ((inr A F₁ F₂).comp T₂).comp (snd A E₁ E₂)

lemma prodMap_def (T₁ : AdjointableMap A E₁ F₁) (T₂ : AdjointableMap A E₂ F₂) :
    prodMap T₁ T₂ =
      ((inl A F₁ F₂).comp T₁).comp (fst A E₁ E₂) +
        ((inr A F₁ F₂).comp T₂).comp (snd A E₁ E₂) := rfl

@[simp, grind =] lemma prodMap_fst (T₁ : AdjointableMap A E₁ F₁) (T₂ : AdjointableMap A E₂ F₂)
    (x : C⋆ᵐᵒᵈ(A, E₁ × E₂)) : (prodMap T₁ T₂ x).fst = T₁ x.fst := by simp [prodMap_def]

@[simp, grind =] lemma prodMap_snd (T₁ : AdjointableMap A E₁ F₁) (T₂ : AdjointableMap A E₂ F₂)
    (x : C⋆ᵐᵒᵈ(A, E₁ × E₂)) : (prodMap T₁ T₂ x).snd = T₂ x.snd := by simp [prodMap_def]

@[simp, grind =] lemma prodMap_symm (T₁ : AdjointableMap A E₁ F₁) (T₂ : AdjointableMap A E₂ F₂) :
    (prodMap T₁ T₂).symm = prodMap T₁.symm T₂.symm := by
  ext y; apply (equiv A (E₁ × E₂)).injective; ext <;> rfl

@[simp, grind =] lemma prodMap_id :
    prodMap (id : AdjointableEnd A E₁) (id : AdjointableEnd A E₂) = id := by
  ext x; apply (equiv A (E₁ × E₂)).injective; ext <;> simp

@[simp, grind =] lemma prodMap_comp {G₁ G₂ : Type*}
    [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [SMul A G₁] [CStarModule A G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [SMul A G₂] [CStarModule A G₂]
    (S₁ : AdjointableMap A F₁ G₁) (S₂ : AdjointableMap A F₂ G₂)
    (T₁ : AdjointableMap A E₁ F₁) (T₂ : AdjointableMap A E₂ F₂) :
    (prodMap S₁ S₂).comp (prodMap T₁ T₂) = prodMap (S₁.comp T₁) (S₂.comp T₂) := by
  ext x; apply (equiv A (G₁ × G₂)).injective; ext <;> simp

/-- Block-diagonal direct sum as a unital `⋆`-algebra homomorphism
`AdjointableEnd A E₁ × AdjointableEnd A E₂ →⋆ₐ[ℂ] AdjointableEnd A C⋆ᵐᵒᵈ(A, E₁ × E₂)`. -/
noncomputable def prodMapStarAlgHom :
    AdjointableEnd A E₁ × AdjointableEnd A E₂ →⋆ₐ[ℂ] AdjointableEnd A C⋆ᵐᵒᵈ(A, E₁ × E₂) where
  toFun p := prodMap p.1 p.2
  map_one' := prodMap_id
  map_mul' p q := (prodMap_comp p.1 p.2 q.1 q.2).symm
  map_zero' := by ext x; apply (equiv A (E₁ × E₂)).injective; ext <;> simp
  map_add' p q := by ext x; apply (equiv A (E₁ × E₂)).injective; ext <;> simp
  commutes' c := by
    ext x; apply (equiv A (E₁ × E₂)).injective; ext <;> simp [Algebra.algebraMap_eq_smul_one]
  map_star' p := prodMap_symm p.1 p.2

@[simp, grind =] lemma prodMapStarAlgHom_apply (p : AdjointableEnd A E₁ × AdjointableEnd A E₂) :
    prodMapStarAlgHom p = prodMap p.1 p.2 := rfl

end ProdMap

/-! ### Generalized Rank-One Operators -/

section RankOneDef
variable (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]

/-- Underlying continuous `ℂ`-linear map of the generalized rank-one operator `ζ ↦ ⟪η, ζ⟫_A • ξ`. -/
noncomputable def rankOneCLM (ξ : F) (η : E) : E →L[ℂ] F :=
  LinearMap.mkContinuous
    { toFun := fun ζ ↦ ⟪η, ζ⟫_A • ξ
      map_add' := fun ζ₁ ζ₂ ↦ by rw [inner_add_right, add_op_smul]
      map_smul' := fun c ζ ↦ by
        rw [inner_smul_right_complex, RingHom.id_apply, complex_smul_op_smul] }
    (‖ξ‖ * ‖η‖) fun ζ ↦ (CStarModule.norm_smul_le _ _).trans <| by
      nlinarith [norm_inner_le (A := A) E (x := η) (y := ζ), norm_nonneg ξ]

/-- The generalized rank-one operator `θ_{ξ, η} : AdjointableMap A E F` defined by
`θ_{ξ, η}(ζ) = ⟪η, ζ⟫_A • ξ` (`ξ · ⟨η, ζ⟩_B` when `A = Bᵐᵒᵖ`), with adjoint `θ_{η, ξ}`. -/
noncomputable def rankOne (ξ : F) (η : E) : AdjointableMap A E F where
  toContinuousLinearMap := rankOneCLM A ξ η
  adjoint := rankOneCLM A η ξ
  inner_map_left' ζ ω := by
    change ⟪⟪η, ζ⟫_A • ξ, ω⟫_A = ⟪ζ, ⟪ξ, ω⟫_A • η⟫_A
    rw [inner_op_smul_left, inner_op_smul_right, star_inner]

end RankOneDef

section RankOne
variable {A E F G : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul A G] [CStarModule A G]

lemma rankOne_def (ξ : F) (η : E) : ⇑(rankOne A ξ η) = fun ζ ↦ ⟪η, ζ⟫_A • ξ := rfl

@[simp, grind =] lemma rankOne_apply (ξ : F) (η ζ : E) : rankOne A ξ η ζ = ⟪η, ζ⟫_A • ξ := rfl

@[simp, grind =] lemma symm_rankOne (ξ : F) (η : E) :
    (rankOne A ξ η).symm = rankOne A η ξ := ext fun _ ↦ rfl

/-- The continuous linear adjoint of `θ_{ξ, η}` is `θ_{η, ξ}`. -/
@[simp, grind =] lemma adjoint_rankOne (ξ : F) (η : E) :
    (rankOne A ξ η).adjoint = (rankOne A η ξ).toContinuousLinearMap := rfl

@[simp, grind =] lemma star_rankOne (ξ η : E) :
    star (rankOne A ξ η : AdjointableEnd A E) = rankOne A η ξ := ext fun _ ↦ rfl

/-- Operator norm bound `‖θ_{ξ, η}‖ ≤ ‖ξ‖ * ‖η‖` for generalized rank-one operators. -/
theorem norm_rankOne_le (ξ : F) (η : E) : ‖rankOne A ξ η‖ ≤ ‖ξ‖ * ‖η‖ :=
  opNorm_le_bound _ (by positivity) fun ζ ↦ (CStarModule.norm_smul_le _ _).trans <| by
    nlinarith [norm_inner_le (A := A) E (x := η) (y := ζ), norm_nonneg ξ]

@[simp, grind =] lemma rankOne_zero_left (η : E) : rankOne A (0 : F) η = 0 := ext fun _ ↦ by simp

@[simp, grind =] lemma rankOne_zero_right (ξ : F) : rankOne A ξ (0 : E) = 0 := ext fun _ ↦ by simp

/-- Additivity of generalized rank-one operators `θ_{ξ, η}` in the first argument `ξ`. -/
lemma rankOne_add_left (ξ₁ ξ₂ : F) (η : E) :
    rankOne A (ξ₁ + ξ₂) η = rankOne A ξ₁ η + rankOne A ξ₂ η := ext fun _ ↦ op_smul_add _ _ _

/-- Additivity of generalized rank-one operators `θ_{ξ, η}` in the second argument `η`. -/
lemma rankOne_add_right (ξ : F) (η₁ η₂ : E) :
    rankOne A ξ (η₁ + η₂) = rankOne A ξ η₁ + rankOne A ξ η₂ :=
  ext fun _ ↦ by rw [rankOne_apply, inner_add_left, add_op_smul]; rfl

/-- Complex linearity of generalized rank-one operators `θ_{ξ, η}` in the first argument `ξ`. -/
lemma rankOne_smul_left (c : ℂ) (ξ : F) (η : E) :
    rankOne A (c • ξ) η = c • rankOne A ξ η := ext fun _ ↦ op_smul_comm_complex _ _ _

/-- Complex conjugate-linearity of `θ_{ξ, η}` in the second argument `η`. -/
lemma rankOne_smul_right (c : ℂ) (ξ : F) (η : E) :
    rankOne A ξ (c • η) = star c • rankOne A ξ η :=
  ext fun _ ↦ by rw [rankOne_apply, inner_smul_left_complex, complex_smul_op_smul]; rfl

/-- Left absorption `T ∘ θ_{ξ, η} = θ_{T ξ, η}` for any adjointable operator `T`. -/
@[simp, grind =] theorem comp_rankOne (T : AdjointableMap A F G) (ξ : F) (η : E) :
    T.comp (rankOne A ξ η) = rankOne A (T ξ) η := ext fun _ ↦ by simp

/-- Right absorption `θ_{ξ, η} ∘ T = θ_{ξ, T* η}` for any adjointable operator `T`. -/
@[simp, grind =] theorem rankOne_comp (ξ : G) (η : F) (T : AdjointableMap A E F) :
    (rankOne A ξ η).comp T = rankOne A ξ (T.adjoint η) := ext fun _ ↦ by simp [T.inner_map_right]

@[simp, grind =] lemma mul_rankOne (T : AdjointableEnd A E) (ξ η : E) :
    T * rankOne A ξ η = rankOne A (T ξ) η := comp_rankOne T ξ η

@[simp, grind =] lemma rankOne_mul (ξ η : E) (T : AdjointableEnd A E) :
    rankOne A ξ η * T = rankOne A ξ (T.adjoint η) := rankOne_comp ξ η T

/-- Composition of generalized rank-one operators: `θ_{ξ, η} ∘ θ_{ζ, ω} = θ_{⟪η, ζ⟫_A • ξ, ω}`. -/
theorem rankOne_comp_rankOne (ξ : G) (η ζ : F) (ω : E) :
    (rankOne A ξ η).comp (rankOne A ζ ω) = rankOne A (⟪η, ζ⟫_A • ξ) ω := by
  rw [comp_rankOne, rankOne_apply]

/-- Dual form of rank-one composition: `θ_{ξ, η} ∘ θ_{ζ, ω} = θ_{ξ, ⟪ζ, η⟫_A • ω}`. -/
theorem rankOne_comp_rankOne' (ξ : G) (η ζ : F) (ω : E) :
    (rankOne A ξ η).comp (rankOne A ζ ω) = rankOne A ξ (⟪ζ, η⟫_A • ω) := by
  rw [rankOne_comp, adjoint_rankOne, toContinuousLinearMap_apply, rankOne_apply]

end RankOne
end AdjointableMap

/-! ### Continuous Sandwiching Maps on `AdjointableEnd` -/

namespace AdjointableEnd

section Sandwich
variable {A E F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]

/-- Continuous `ℂ`-linear sandwiching operator `T ↦ (P.comp T).comp Q` from `AdjointableEnd A E`
to `AdjointableEnd A F`. -/
noncomputable def sandwichCLM (P : AdjointableMap A E F) (Q : AdjointableMap A F E) :
    AdjointableEnd A E →L[ℂ] AdjointableEnd A F :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ (P.comp T).comp Q
      map_add' := fun T₁ T₂ ↦ by ext y; simp [map_add]
      map_smul' := fun c T ↦ by ext y; simp [map_smul] }
    (‖P‖ * ‖Q‖) fun T ↦ by
      calc ‖(P.comp T).comp Q‖ ≤ ‖P.comp T‖ * ‖Q‖ := AdjointableMap.norm_comp_le _ _
        _ ≤ (‖P‖ * ‖T‖) * ‖Q‖ := by gcongr; exact AdjointableMap.norm_comp_le _ _
        _ = ‖P‖ * ‖Q‖ * ‖T‖ := by ring

lemma sandwichCLM_def (P : AdjointableMap A E F) (Q : AdjointableMap A F E) :
    ⇑(sandwichCLM P Q) = fun T ↦ (P.comp T).comp Q := rfl

@[simp, grind =] lemma sandwichCLM_apply (P : AdjointableMap A E F) (Q : AdjointableMap A F E)
    (T : AdjointableEnd A E) : sandwichCLM P Q T = (P.comp T).comp Q := rfl

end Sandwich
end AdjointableEnd
end CStarModule
