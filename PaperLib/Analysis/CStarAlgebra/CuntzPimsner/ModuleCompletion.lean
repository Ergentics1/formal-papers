/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KasparovAssembly.Adjointable.Basic
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import Mathlib.Analysis.Normed.Module.Completion

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Banach Completion of Pre-Hilbert `C*`-Modules

This module constructs the Banach completion `PaperLib.CStarModule.Completion A E₀` of any
(not necessarily complete) Hilbert `C*`-module `E₀` over a `C*`-algebra `A` (including right
Hilbert `B`-modules via `A = Bᵐᵒᵖ`), equips it with a complete Hilbert `C*`-module structure,
and provides universal continuous linear and adjointable operator extensions out of `E₀`.

## Main definitions

* `PaperLib.CStarModule.Completion`: wrapper around `UniformSpace.Completion E₀` tracking the
  coefficient `C*`-algebra `A` to avoid typeclass diamonds with
  `SMul ℂ (UniformSpace.Completion E₀)`.
* `PaperLib.CStarModule.Completion.ofCompletion` and
  `PaperLib.CStarModule.Completion.toUniformCompletion`: canonical equivalences between
  `UniformSpace.Completion E₀` and `PaperLib.CStarModule.Completion A E₀`.
* `PaperLib.CStarModule.coeCLM`: canonical isometric `ℂ`-linear embedding
  `E₀ →L[ℂ] Completion A E₀`.
* `PaperLib.CStarModule.Completion.instSMul`, `PaperLib.CStarModule.Completion.instInner`,
  `PaperLib.CStarModule.Completion.instCStarModule`: complete Hilbert `C*`-module structure on
  `Completion A E₀`.
* `PaperLib.CStarModule.Completion.extendLinear` and
  `PaperLib.CStarModule.Completion.extendAdjointableEnd`: universal continuous `ℂ`-linear and
  adjointable operator extensions out of `E₀` onto `Completion A E₀`.

## Main results

* `PaperLib.CStarModule.isometry_coeCLM`, `PaperLib.CStarModule.norm_coeCLM`,
  `PaperLib.CStarModule.denseRange_coeCLM`, `PaperLib.CStarModule.Completion.induction_on`,
  `PaperLib.CStarModule.ext_continuous`: isometric dense embedding and closed-set induction.
* `PaperLib.CStarModule.smul_coeCLM`, `PaperLib.CStarModule.inner_coeCLM`: compatibility of the
  extended `A`-action and `A`-valued inner product with `coeCLM`.
* `PaperLib.CStarModule.Completion.extendLinear_coeCLM`,
  `PaperLib.CStarModule.Completion.opNorm_extendLinear_le`,
  `PaperLib.CStarModule.Completion.extendLinear_unique`,
  `PaperLib.CStarModule.Completion.extendAdjointableEnd_coeCLM`,
  `PaperLib.CStarModule.Completion.adjoint_extendAdjointableEnd_coeCLM`,
  `PaperLib.CStarModule.Completion.opNorm_extendAdjointableEnd_le`: universal properties and
  operator norm bounds for linear and adjointable extensions.

## References

* W. L. Paschke, *Inner product modules over $B^*$-algebras*, Trans. Amer. Math. Soc. **182**
  (1973), 443–468, `doi:10.2307/1996542`.
* E. C. Lance, *Hilbert $C^*$-Modules: A Toolkit for Operator Algebraists*, London Math. Soc.
  Lecture Note Ser. **210**, Cambridge University Press (1995), `doi:10.1017/cbo9780511526206`.
* N. J. Fowler, *Discrete product systems of Hilbert bimodules*, Pacific J. Math. **204**
  (2002), 335–375, `doi:10.2140/pjm.2002.204.335`.
* T. Katsura, *On $C^*$-algebras associated with $C^*$-correspondences*, J. Funct. Anal. **217**
  (2004), 366–401, `doi:10.1016/j.jfa.2004.03.010`.
* D. P. Blecher and C. Le Merdy, *Operator Algebras and Their Modules*, Oxford University Press
  (2004), `doi:10.1093/acprof:oso/9780198526599.001.0001`.
-/

public section

open scoped InnerProductSpace ComplexOrder CStarAlgebra
open Topology
open _root_.CStarModule

namespace PaperLib.CStarModule

/-! ### Wrapper Type and Banach Space Structure -/

/-- Banach completion of a pre-Hilbert `C*`-module `E₀` over `A`, wrapping
`UniformSpace.Completion E₀` while explicitly tracking `A` to avoid typeclass diamonds. -/
@[ext]
structure Completion (A E₀ : Type*) [UniformSpace E₀] : Type _ where
  /-- Underlying point in `UniformSpace.Completion E₀`. -/
  val : UniformSpace.Completion E₀

namespace Completion

section WrapperEquivs
variable {A E₀ : Type*} [UniformSpace E₀]

/-- Canonical equivalence from `UniformSpace.Completion E₀` to
`PaperLib.CStarModule.Completion A E₀`. -/
@[expose] def ofCompletion : UniformSpace.Completion E₀ ≃ Completion A E₀ where
  toFun := Completion.mk
  invFun := Completion.val
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical equivalence from `PaperLib.CStarModule.Completion A E₀` to
`UniformSpace.Completion E₀`. -/
@[expose] def toUniformCompletion : Completion A E₀ ≃ UniformSpace.Completion E₀ :=
  ofCompletion.symm

@[simp, grind =] lemma ofCompletion_toUniformCompletion (x : Completion A E₀) :
    ofCompletion (toUniformCompletion x) = x := rfl

@[simp, grind =] lemma toUniformCompletion_ofCompletion (x : UniformSpace.Completion E₀) :
    toUniformCompletion (ofCompletion x : Completion A E₀) = x := rfl

@[simp, grind =] lemma val_eq_toUniformCompletion (x : Completion A E₀) :
    x.val = toUniformCompletion x := rfl

end WrapperEquivs

section NormedInstances
variable {A E₀ : Type*} [NormedAddCommGroup E₀]

/-- Zero element of `PaperLib.CStarModule.Completion A E₀`. -/
noncomputable instance instZero : Zero (Completion A E₀) where zero := ofCompletion 0

/-- Addition on `PaperLib.CStarModule.Completion A E₀`. -/
noncomputable instance instAdd : Add (Completion A E₀) where
  add x y := ofCompletion (x.toUniformCompletion + y.toUniformCompletion)

/-- Negation on `PaperLib.CStarModule.Completion A E₀`. -/
noncomputable instance instNeg : Neg (Completion A E₀) where
  neg x := ofCompletion (-x.toUniformCompletion)

/-- Subtraction on `PaperLib.CStarModule.Completion A E₀`. -/
noncomputable instance instSub : Sub (Completion A E₀) where
  sub x y := ofCompletion (x.toUniformCompletion - y.toUniformCompletion)

/-- Natural-number scalar multiplication on `PaperLib.CStarModule.Completion A E₀`. -/
noncomputable instance instSMulNat : SMul ℕ (Completion A E₀) where
  smul n x := ofCompletion (n • x.toUniformCompletion)

/-- Integer scalar multiplication on `PaperLib.CStarModule.Completion A E₀`. -/
noncomputable instance instSMulInt : SMul ℤ (Completion A E₀) where
  smul n x := ofCompletion (n • x.toUniformCompletion)

/-- Additive commutative group structure on `PaperLib.CStarModule.Completion A E₀`. -/
noncomputable instance instAddCommGroup : AddCommGroup (Completion A E₀) :=
  toUniformCompletion.injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Additive equivalence between `Completion A E₀` and `UniformSpace.Completion E₀`. -/
@[expose] noncomputable def toUniformAddEquiv : Completion A E₀ ≃+ UniformSpace.Completion E₀ where
  toEquiv := toUniformCompletion
  map_add' _ _ := rfl

@[simp, grind =] lemma toUniformAddEquiv_apply (x : Completion A E₀) :
    toUniformAddEquiv x = x.toUniformCompletion := rfl

/-- Normed additive commutative group structure on `PaperLib.CStarModule.Completion A E₀`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (Completion A E₀) :=
  NormedAddCommGroup.induced (Completion A E₀) (UniformSpace.Completion E₀)
    toUniformAddEquiv.toAddMonoidHom toUniformCompletion.injective

lemma norm_def (x : Completion A E₀) : ‖x‖ = ‖x.toUniformCompletion‖ := rfl

@[simp, grind =] lemma norm_toUniformCompletion (x : Completion A E₀) :
    ‖x.toUniformCompletion‖ = ‖x‖ := rfl

@[simp, grind =] lemma norm_ofCompletion (x : UniformSpace.Completion E₀) :
    ‖(ofCompletion x : Completion A E₀)‖ = ‖x‖ := rfl

/-- Completeness of `PaperLib.CStarModule.Completion A E₀`. -/
instance instCompleteSpace : CompleteSpace (Completion A E₀) := by
  have hiso : Isometry (toUniformCompletion : Completion A E₀ → UniformSpace.Completion E₀) :=
    Isometry.of_dist_eq fun _ _ ↦ rfl
  let e : Completion A E₀ ≃ᵤ UniformSpace.Completion E₀ :=
    toUniformCompletion.toUniformEquivOfIsUniformInducing hiso.isUniformInducing
  exact e.completeSpace_iff.mpr inferInstance

end NormedInstances

section ComplexNormedSpace
variable {A E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℂ E₀]

/-- Complex scalar multiplication on `PaperLib.CStarModule.Completion A E₀`, matching
`Completion.map` so that `SMul ℂ` is definitionally compatible with `SMul A` when `A = ℂ`. -/
noncomputable instance instSMulComplex : SMul ℂ (Completion A E₀) where
  smul c x := ofCompletion (UniformSpace.Completion.map (c • ·) x.toUniformCompletion)

/-- Complex vector space structure on `PaperLib.CStarModule.Completion A E₀`. -/
noncomputable instance instModuleComplex : Module ℂ (Completion A E₀) where
  one_smul x := congrArg ofCompletion (one_smul ℂ x.toUniformCompletion)
  mul_smul c₁ c₂ x := congrArg ofCompletion (mul_smul c₁ c₂ x.toUniformCompletion)
  smul_zero c := congrArg ofCompletion (smul_zero (M := ℂ) (A := UniformSpace.Completion E₀) c)
  smul_add c x y := congrArg ofCompletion (smul_add c x.toUniformCompletion y.toUniformCompletion)
  add_smul c₁ c₂ x := congrArg ofCompletion (add_smul c₁ c₂ x.toUniformCompletion)
  zero_smul x := congrArg ofCompletion (zero_smul ℂ x.toUniformCompletion)

/-- Linear isometric equivalence between `Completion A E₀` and `UniformSpace.Completion E₀`. -/
@[expose] noncomputable def toUniformLinearIsometryEquiv :
    Completion A E₀ ≃ₗᵢ[ℂ] UniformSpace.Completion E₀ where
  toEquiv := toUniformCompletion
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp, grind =] lemma toUniformLinearIsometryEquiv_apply (x : Completion A E₀) :
    toUniformLinearIsometryEquiv x = x.toUniformCompletion := rfl

/-- Complex normed space structure on `PaperLib.CStarModule.Completion A E₀`. -/
noncomputable instance instNormedSpaceComplex : NormedSpace ℂ (Completion A E₀) :=
  NormedSpace.induced ℂ (Completion A E₀) (UniformSpace.Completion E₀)
    toUniformLinearIsometryEquiv

@[continuity, fun_prop]
lemma continuous_toUniformCompletion :
    Continuous (toUniformCompletion : Completion A E₀ → UniformSpace.Completion E₀) :=
  toUniformLinearIsometryEquiv.continuous

@[continuity, fun_prop]
lemma continuous_ofCompletion :
    Continuous (ofCompletion : UniformSpace.Completion E₀ → Completion A E₀) :=
  toUniformLinearIsometryEquiv.symm.continuous

end ComplexNormedSpace

end Completion

/-! ### Canonical Isometric Embedding and Induction Principles -/

section CoeCLM
variable (A : Type*) {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℂ E₀]

/-- Canonical isometric `ℂ`-linear embedding of `E₀` into
`PaperLib.CStarModule.Completion A E₀`. -/
@[expose] noncomputable def coeCLM : E₀ →L[ℂ] Completion A E₀ where
  toFun x := Completion.ofCompletion (x : UniformSpace.Completion E₀)
  map_add' x y := by ext; exact UniformSpace.Completion.coe_add x y
  map_smul' c x := by
    ext
    exact UniformSpace.Completion.coe_smul c x
  cont := Completion.continuous_ofCompletion.comp (UniformSpace.Completion.continuous_coe E₀)

/-- Pointwise action of `coeCLM A`. -/
lemma coeCLM_apply (x : E₀) :
    coeCLM A x = Completion.ofCompletion (x : UniformSpace.Completion E₀) := rfl

@[simp, grind =] lemma toUniformCompletion_coeCLM (x : E₀) :
    (coeCLM A x).toUniformCompletion = (x : UniformSpace.Completion E₀) := rfl

variable {A}

/-- The canonical embedding `coeCLM A : E₀ →L[ℂ] Completion A E₀` is an isometry. -/
lemma isometry_coeCLM : Isometry (coeCLM A : E₀ → Completion A E₀) :=
  Completion.toUniformLinearIsometryEquiv.symm.isometry.comp
    (UniformSpace.Completion.toComplₗᵢ : E₀ →ₗᵢ[ℂ] UniformSpace.Completion E₀).isometry

@[simp, grind =] lemma norm_coeCLM (x : E₀) : ‖coeCLM A x‖ = ‖x‖ :=
  UniformSpace.Completion.norm_coe x

/-- The image of `coeCLM A : E₀ →L[ℂ] Completion A E₀` is dense in `Completion A E₀`. -/
lemma denseRange_coeCLM : DenseRange (coeCLM A : E₀ → Completion A E₀) :=
  Completion.toUniformLinearIsometryEquiv.symm.surjective.denseRange.comp
    UniformSpace.Completion.denseRange_coe Completion.continuous_ofCompletion

/-- The embedding `coeCLM A` is a dense inducing map. -/
lemma isDenseInducing_coeCLM : IsDenseInducing (coeCLM A : E₀ → Completion A E₀) :=
  { isometry_coeCLM.isUniformInducing.isInducing with dense := denseRange_coeCLM }

/-- Induction principle for closed predicates on `PaperLib.CStarModule.Completion A E₀`. -/
@[elab_as_elim]
theorem Completion.induction_on {p : Completion A E₀ → Prop} (x : Completion A E₀)
    (hp : IsClosed {y | p y}) (ih : ∀ y : E₀, p (coeCLM A y)) : p x :=
  isClosed_property denseRange_coeCLM hp ih x

/-- Two-variable induction principle for closed predicates on
`PaperLib.CStarModule.Completion A E₀`. -/
@[elab_as_elim]
theorem Completion.induction_on₂ {p : Completion A E₀ → Completion A E₀ → Prop}
    (x y : Completion A E₀)
    (hp : IsClosed {q : Completion A E₀ × Completion A E₀ | p q.1 q.2})
    (ih : ∀ a b : E₀, p (coeCLM A a) (coeCLM A b)) : p x y :=
  isClosed_property (denseRange_coeCLM.prodMap denseRange_coeCLM) hp (fun ⟨a, b⟩ ↦ ih a b) (x, y)

/-- Three-variable induction principle for closed predicates on
`PaperLib.CStarModule.Completion A E₀`. -/
@[elab_as_elim]
theorem Completion.induction_on₃
    {p : Completion A E₀ → Completion A E₀ → Completion A E₀ → Prop}
    (x y z : Completion A E₀)
    (hp : IsClosed {q : Completion A E₀ × Completion A E₀ × Completion A E₀ | p q.1 q.2.1 q.2.2})
    (ih : ∀ a b c : E₀, p (coeCLM A a) (coeCLM A b) (coeCLM A c)) : p x y z :=
  isClosed_property
    (denseRange_coeCLM.prodMap (denseRange_coeCLM.prodMap denseRange_coeCLM)) hp
    (fun ⟨a, b, c⟩ ↦ ih a b c) (x, y, z)

/-- Two continuous maps out of `Completion A E₀` into a Hausdorff space that agree on `coeCLM A`
are equal. -/
theorem ext_continuous {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f g : Completion A E₀ → Y} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x : E₀, f (coeCLM A x) = g (coeCLM A x)) : f = g :=
  funext fun x ↦ Completion.induction_on x (isClosed_eq hf hg) h

end CoeCLM

/-! ### Hilbert `C*`-Module Structure on `Completion A E₀` -/

section HilbertCStarModule
variable {A E₀ : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [SMul A E₀] [CStarModule A E₀]

private lemma uniformContinuous_op_smul (a : A) : UniformContinuous (fun x : E₀ ↦ a • x) := by
  let f : E₀ →+ E₀ := ⟨⟨fun x ↦ a • x, op_smul_zero a⟩, op_smul_add a⟩
  exact (AddMonoidHomClass.lipschitz_of_bound f ‖a‖
    (CStarModule.norm_smul_le a)).uniformContinuous

/-- Action of `A` on `Completion A E₀` extending `x ↦ a • x` by continuity. -/
noncomputable instance Completion.instSMul : SMul A (Completion A E₀) where
  smul a x := Completion.ofCompletion
    (UniformSpace.Completion.map (a • ·) x.toUniformCompletion)

@[simp, grind =] lemma smul_coeCLM (a : A) (x : E₀) : a • coeCLM A x = coeCLM A (a • x) := by
  ext
  exact UniformSpace.Completion.map_coe (uniformContinuous_op_smul a) x

/-- Continuity of scalar multiplication by a fixed element `a : A` on `Completion A E₀`. -/
instance Completion.instContinuousConstSMul :
    ContinuousConstSMul A (Completion A E₀) where
  continuous_const_smul _ := Completion.continuous_ofCompletion.comp <|
    UniformSpace.Completion.continuous_map.comp Completion.continuous_toUniformCompletion

/-- `A`-valued inner product on `Completion A E₀` extending `_root_.CStarModule.innerSL` by
continuity. -/
noncomputable instance Completion.instInner : Inner A (Completion A E₀) where
  inner := Function.curry <|
    ((isDenseInducing_coeCLM (A := A)).prodMap (isDenseInducing_coeCLM (A := A))).extend
      (fun p : E₀ × E₀ ↦ ⟪p.1, p.2⟫_A)

@[simp, grind =] lemma inner_coeCLM (x y : E₀) :
    ⟪coeCLM A x, coeCLM A y⟫_A = ⟪x, y⟫_A :=
  ((isDenseInducing_coeCLM (A := A)).prodMap (isDenseInducing_coeCLM (A := A))).extend_eq
    _root_.CStarModule.continuous_inner (x, y)

private lemma continuous_inner_completion :
    Continuous (fun p : Completion A E₀ × Completion A E₀ ↦ ⟪p.1, p.2⟫_A) := by
  let innerAdd : E₀ →+ E₀ →+ A :=
    { toFun x := (_root_.CStarModule.innerSL (A := A) x).toAddMonoidHom
      map_zero' := by ext y; exact inner_zero_left
      map_add' x y := by ext z; exact inner_add_left }
  have hcont : Continuous (fun p : E₀ × E₀ ↦ innerAdd p.1 p.2) :=
    _root_.CStarModule.continuous_inner
  let di : IsDenseInducing ⇑(coeCLM A (E₀ := E₀)).toAddMonoidHom :=
    isDenseInducing_coeCLM (A := A)
  exact di.extend_Z_bilin di hcont

/-- Complete Hilbert `C*`-module structure on `PaperLib.CStarModule.Completion A E₀`. -/
noncomputable instance Completion.instCStarModule :
    CStarModule A (Completion A E₀) where
  inner_add_right {x y z} := by
    refine Completion.induction_on₃ x y z ?_ fun a b c ↦ ?_
    · exact isClosed_eq
        (continuous_inner_completion.comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd |>.add
            (continuous_snd.comp continuous_snd))))
        ((continuous_inner_completion.comp
            (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).add
          (continuous_inner_completion.comp
            (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
    · simp only [← map_add, inner_coeCLM, _root_.CStarModule.inner_add_right]
  inner_self_nonneg {x} := by
    refine Completion.induction_on x ?_ fun a ↦ ?_
    · exact CStarAlgebra.isClosed_nonneg.preimage
        (continuous_inner_completion.comp (continuous_id.prodMk continuous_id))
    · simp only [inner_coeCLM, _root_.CStarModule.inner_self_nonneg]
  inner_self {x} := by
    have hnorm : ‖x‖ = √‖⟪x, x⟫_A‖ := by
      refine Completion.induction_on x ?_ fun a ↦ ?_
      · exact isClosed_eq continuous_norm
          (Real.continuous_sqrt.comp (continuous_norm.comp
            (continuous_inner_completion.comp (continuous_id.prodMk continuous_id))))
      · rw [norm_coeCLM, inner_coeCLM,
          _root_.CStarModule.norm_eq_sqrt_norm_inner_self (A := A) a]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← norm_eq_zero, hnorm, h, norm_zero, Real.sqrt_zero]
    · subst h
      have hsmul : ∀ (z : ℂ) (u v : Completion A E₀), ⟪u, z • v⟫_A = z • ⟪u, v⟫_A := by
        intro z u v
        refine Completion.induction_on₂ u v ?_ fun a b ↦ ?_
        · exact isClosed_eq
            (continuous_inner_completion.comp
              (continuous_fst.prodMk (continuous_snd.const_smul z)))
            (continuous_inner_completion.const_smul z)
        · simp only [← map_smul, inner_coeCLM, inner_smul_right_complex]
      have hzero : (0 : Completion A E₀) = (0 : ℂ) • (0 : Completion A E₀) := (zero_smul ℂ _).symm
      rw [hzero, hsmul, zero_smul]
  inner_op_smul_right {a x y} := by
    refine Completion.induction_on₂ x y ?_ fun u v ↦ ?_
    · exact isClosed_eq
        (continuous_inner_completion.comp (continuous_fst.prodMk (continuous_snd.const_smul a)))
        (continuous_const_mul a |>.comp continuous_inner_completion)
    · simp only [smul_coeCLM, inner_coeCLM, inner_op_smul_right]
  inner_smul_right_complex {z x y} := by
    refine Completion.induction_on₂ x y ?_ fun a b ↦ ?_
    · exact isClosed_eq
        (continuous_inner_completion.comp (continuous_fst.prodMk (continuous_snd.const_smul z)))
        (continuous_inner_completion.const_smul z)
    · simp only [← map_smul, inner_coeCLM, inner_smul_right_complex]
  star_inner x y := by
    refine Completion.induction_on₂ x y ?_ fun a b ↦ ?_
    · exact isClosed_eq (continuous_star.comp continuous_inner_completion)
        (continuous_inner_completion.comp continuous_swap)
    · simp only [inner_coeCLM, star_inner]
  norm_eq_sqrt_norm_inner_self x := by
    refine Completion.induction_on x ?_ fun a ↦ ?_
    · exact isClosed_eq continuous_norm
        (Real.continuous_sqrt.comp (continuous_norm.comp
          (continuous_inner_completion.comp (continuous_id.prodMk continuous_id))))
    · rw [norm_coeCLM, inner_coeCLM, _root_.CStarModule.norm_eq_sqrt_norm_inner_self (A := A) a]

end HilbertCStarModule

/-! ### Universal Continuous Linear and Adjointable Extensions -/

namespace Completion

section ExtendLinear
variable {A E₀ F : Type*} [NormedAddCommGroup E₀] [NormedSpace ℂ E₀]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Universal continuous `ℂ`-linear extension of a bounded `ℂ`-linear map `f : E₀ →ₗ[ℂ] F`
to `Completion A E₀ →L[ℂ] F`. -/
@[expose] noncomputable def extendLinear (f : E₀ →ₗ[ℂ] F) (C : ℝ)
    (hf : ∀ x, ‖f x‖ ≤ C * ‖x‖) : Completion A E₀ →L[ℂ] F :=
  (f.mkContinuous C hf).fromCompletion.comp
    toUniformLinearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap

@[simp, grind =] lemma extendLinear_coeCLM (f : E₀ →ₗ[ℂ] F) (C : ℝ)
    (hf : ∀ x, ‖f x‖ ≤ C * ‖x‖) (x : E₀) :
    extendLinear (A := A) f C hf (coeCLM A x) = f x := by
  change (f.mkContinuous C hf).fromCompletion (x : UniformSpace.Completion E₀) = f x
  rw [ContinuousLinearMap.fromCompletion_apply_coe, LinearMap.mkContinuous_apply]

/-- Operator norm bound `‖extendLinear f C hf‖ ≤ C` on the extended linear map. -/
theorem opNorm_extendLinear_le (f : E₀ →ₗ[ℂ] F) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ x, ‖f x‖ ≤ C * ‖x‖) : ‖extendLinear (A := A) f C hf‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  refine Completion.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) fun y ↦ ?_
  rw [extendLinear_coeCLM, norm_coeCLM]
  exact hf y

/-- Uniqueness of the continuous `ℂ`-linear extension `extendLinear`. -/
theorem extendLinear_unique (f : E₀ →ₗ[ℂ] F) (C : ℝ)
    (hf : ∀ x, ‖f x‖ ≤ C * ‖x‖) {g : Completion A E₀ →L[ℂ] F}
    (hg : ∀ x, g (coeCLM A x) = f x) : g = extendLinear (A := A) f C hf := by
  ext x
  exact congrFun
    (ext_continuous g.continuous (extendLinear (A := A) f C hf).continuous
      fun y ↦ (hg y).trans (extendLinear_coeCLM f C hf y).symm) x

end ExtendLinear

section ExtendAdjointable
variable {A E₀ : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [SMul A E₀] [CStarModule A E₀]

/-- Universal extension of a bounded adjointable pair `T, S : E₀ →ₗ[ℂ] E₀` to a bundled
adjointable endomorphism on `Completion A E₀`. -/
@[expose] noncomputable def extendAdjointableEnd (T S : E₀ →ₗ[ℂ] E₀) (C : ℝ)
    (hT : ∀ x, ‖T x‖ ≤ C * ‖x‖) (hS : ∀ x, ‖S x‖ ≤ C * ‖x‖)
    (hadj : ∀ x y, ⟪T x, y⟫_A = ⟪x, S y⟫_A) : AdjointableEnd A (Completion A E₀) :=
  let Tbar : Completion A E₀ →L[ℂ] Completion A E₀ :=
    extendLinear (A := A) ((coeCLM A).toLinearMap.comp T) C fun x ↦ by
      simpa [norm_coeCLM] using hT x
  let Sbar : Completion A E₀ →L[ℂ] Completion A E₀ :=
    extendLinear (A := A) ((coeCLM A).toLinearMap.comp S) C fun x ↦ by
      simpa [norm_coeCLM] using hS x
  { toContinuousLinearMap := Tbar
    adjoint := Sbar
    inner_map_left' := fun x y ↦ by
      refine Completion.induction_on₂ x y ?_ fun u v ↦ ?_
      · exact isClosed_eq
          (_root_.CStarModule.continuous_inner.comp
            ((Tbar.continuous.comp continuous_fst).prodMk continuous_snd))
          (_root_.CStarModule.continuous_inner.comp
            (continuous_fst.prodMk (Sbar.continuous.comp continuous_snd)))
      · simp only [Tbar, Sbar, extendLinear_coeCLM, LinearMap.comp_apply,
          ContinuousLinearMap.coe_coe, inner_coeCLM, hadj u v] }

@[simp, grind =] lemma extendAdjointableEnd_coeCLM (T S : E₀ →ₗ[ℂ] E₀) (C : ℝ)
    (hT : ∀ x, ‖T x‖ ≤ C * ‖x‖) (hS : ∀ x, ‖S x‖ ≤ C * ‖x‖)
    (hadj : ∀ x y, ⟪T x, y⟫_A = ⟪x, S y⟫_A) (x : E₀) :
    extendAdjointableEnd (A := A) T S C hT hS hadj (coeCLM A x) = coeCLM A (T x) :=
  extendLinear_coeCLM ((coeCLM A).toLinearMap.comp T) C
    (fun z ↦ by simpa [norm_coeCLM] using hT z) x

@[simp, grind =] lemma adjoint_extendAdjointableEnd_coeCLM (T S : E₀ →ₗ[ℂ] E₀) (C : ℝ)
    (hT : ∀ x, ‖T x‖ ≤ C * ‖x‖) (hS : ∀ x, ‖S x‖ ≤ C * ‖x‖)
    (hadj : ∀ x y, ⟪T x, y⟫_A = ⟪x, S y⟫_A) (y : E₀) :
    (extendAdjointableEnd (A := A) T S C hT hS hadj).adjoint (coeCLM A y) = coeCLM A (S y) :=
  extendLinear_coeCLM ((coeCLM A).toLinearMap.comp S) C
    (fun z ↦ by simpa [norm_coeCLM] using hS z) y

/-- Operator norm bound `‖extendAdjointableEnd ...‖ ≤ C` on the extended adjointable operator. -/
theorem opNorm_extendAdjointableEnd_le (T S : E₀ →ₗ[ℂ] E₀) (C : ℝ) (hC : 0 ≤ C)
    (hT : ∀ x, ‖T x‖ ≤ C * ‖x‖) (hS : ∀ x, ‖S x‖ ≤ C * ‖x‖)
    (hadj : ∀ x y, ⟪T x, y⟫_A = ⟪x, S y⟫_A) :
    ‖extendAdjointableEnd (A := A) T S C hT hS hadj‖ ≤ C :=
  opNorm_extendLinear_le ((coeCLM A).toLinearMap.comp T) C hC
    fun x ↦ by simpa [norm_coeCLM] using hT x

end ExtendAdjointable

end Completion

/-! ### Non-Vacuity Witnesses on `ℂ` -/

private theorem nontrivial_completion_witness :
    ∃ x : Completion ℂ ℂ, x ≠ 0 ∧ ⟪x, x⟫_ℂ ≠ 0 := by
  refine ⟨coeCLM ℂ (1 : ℂ), ?_, ?_⟩
  · intro h
    have hnorm : ‖coeCLM ℂ (1 : ℂ)‖ = 0 := by rw [h, norm_zero]
    rw [norm_coeCLM, norm_one] at hnorm
    exact one_ne_zero hnorm
  · rw [inner_coeCLM, WithCStarModule.inner_def]
    simp

private theorem nontrivial_extendAdjointableEnd_witness :
    ∃ T : AdjointableEnd ℂ (Completion ℂ ℂ), T ≠ 0 ∧ ‖T‖ = 1 := by
  let T := Completion.extendAdjointableEnd (A := ℂ) (E₀ := ℂ) (.id) (.id) 1
    (fun x ↦ by simp) (fun x ↦ by simp) (fun _ _ ↦ rfl)
  refine ⟨T, ?_, ?_⟩
  · intro h
    have h1 : T (coeCLM ℂ (1 : ℂ)) = 0 := by rw [h]; rfl
    rw [Completion.extendAdjointableEnd_coeCLM, LinearMap.id_apply] at h1
    have hnorm : ‖coeCLM ℂ (1 : ℂ)‖ = 0 := by rw [h1, norm_zero]
    rw [norm_coeCLM, norm_one] at hnorm
    exact one_ne_zero hnorm
  · refine le_antisymm (Completion.opNorm_extendAdjointableEnd_le _ _ 1 zero_le_one _ _ _) ?_
    have h1 : ‖T (coeCLM ℂ (1 : ℂ))‖ ≤ ‖T‖ * ‖coeCLM ℂ (1 : ℂ)‖ := T.le_opNorm _
    simpa [T, norm_coeCLM] using h1

example : (Completion.instSMul : SMul ℂ (Completion ℂ ℂ)) = Completion.instSMulComplex := by
  with_reducible_and_instances rfl

end PaperLib.CStarModule
