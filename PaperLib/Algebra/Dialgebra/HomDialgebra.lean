module

public import Mathlib.Algebra.Algebra.Bilinear

/-!
# Associative Dialgebras, Hom-Dialgebras, Morphisms, and Structure Transport

This module develops Loday's associative dialgebras and Hom-associative dialgebras over commutative
semirings and commutative rings, including opposite involutions, bar-units, Loday's right Leibniz
commutator bracket, Yau twisting and untwisting bridges, bundled homomorphisms and linear
equivalences, automorphism groups, structure transport, and concrete product realizations.

## Main declarations

- `IsDialgebraPair`, `Dialgebra`, `Dialgebra.zero`, `Dialgebra.op`, `Dialgebra.ofAssoc`,
  `Dialgebra.IsBarUnit`: associative dialgebras, constructions, and bar-units.
- `Dialgebra.diCommutator`, `Dialgebra.diCommutator_right_leibniz`: dialgebra commutator
  $[x, y]_D = x \dashv y - y \vdash x$ and Loday's right Leibniz identity.
- `IsDialgebraHom`, `Dialgebra.Hom`: unbundled and bundled $R$-linear dialgebra homomorphisms.
- `IsHomDialgebra`, `HomDialgebra`, `HomDialgebra.IsMultiplicative`: Hom-associative dialgebras,
  multiplicativity of $\alpha$, and power preservation $\alpha^k$.
- `Dialgebra.toHomDialgebra`, `Dialgebra.yauTwist`, `HomDialgebra.IsUntwist`,
  `Dialgebra.isUntwist_yauTwist`, `HomDialgebra.untwist`, `HomDialgebra.yauTwist_untwist`,
  `HomDialgebra.untwist_yauTwist`, `HomDialgebra.IsHomBarUnit`, `HomDialgebra.IsStrictBarUnit`:
  untwisted embedding, Yau's twist, untwisting relation and bridge, and Hom/strict bar-units.
- `IsHomDialgebraHom`, `HomDialgebraHom`, `HomDialgebraEquiv`, `HomDialgebra.Aut`: Hom-dialgebra
  morphisms, linear equivalences, and automorphism group structure.
- `HomDialgebra.transport`, `HomDialgebra.transportEquiv`, `HomDialgebraEquiv.conjTransport`,
  `HomDialgebra.autConjMulEquiv`: structure transport and automorphism conjugation isomorphism.
- `Prod.projDialgebra`, `not_isDialgebraPair_swap_mul`: positive and negative product witnesses.
-/

@[expose] public section

/-! ### 1. Loday's associative dialgebras and morphisms -/

section DialgebraSemiring

variable {R A B C : Type*} [CommSemiring R]
  [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B] [AddCommMonoid C] [Module R C]

/-- Two $R$-bilinear operations `leftMul` ($\dashv$) and `rightMul` ($\vdash$) on an $R$-module $A$
satisfy Loday's five associative dialgebra identities. -/
def IsDialgebraPair (leftMul rightMul : A →ₗ[R] A →ₗ[R] A) : Prop :=
  (∀ x y z : A, leftMul (leftMul x y) z = leftMul x (leftMul y z)) ∧
    (∀ x y z : A, leftMul (leftMul x y) z = leftMul x (rightMul y z)) ∧
    (∀ x y z : A, leftMul (rightMul x y) z = rightMul x (leftMul y z)) ∧
    (∀ x y z : A, rightMul (leftMul x y) z = rightMul x (rightMul y z)) ∧
    (∀ x y z : A, rightMul (rightMul x y) z = rightMul x (rightMul y z))

theorem isDialgebraPair_def (leftMul rightMul : A →ₗ[R] A →ₗ[R] A) :
    IsDialgebraPair leftMul rightMul =
    ((∀ x y z : A, leftMul (leftMul x y) z = leftMul x (leftMul y z)) ∧
      (∀ x y z : A, leftMul (leftMul x y) z = leftMul x (rightMul y z)) ∧
      (∀ x y z : A, leftMul (rightMul x y) z = rightMul x (leftMul y z)) ∧
      (∀ x y z : A, rightMul (leftMul x y) z = rightMul x (rightMul y z)) ∧
      (∀ x y z : A, rightMul (rightMul x y) z = rightMul x (rightMul y z))) := rfl

@[simp, grind =] lemma isDialgebraPair_iff {leftMul rightMul : A →ₗ[R] A →ₗ[R] A} :
    IsDialgebraPair leftMul rightMul ↔
      (∀ x y z : A, leftMul (leftMul x y) z = leftMul x (leftMul y z)) ∧
        (∀ x y z : A, leftMul (leftMul x y) z = leftMul x (rightMul y z)) ∧
        (∀ x y z : A, leftMul (rightMul x y) z = rightMul x (leftMul y z)) ∧
        (∀ x y z : A, rightMul (leftMul x y) z = rightMul x (rightMul y z)) ∧
        (∀ x y z : A, rightMul (rightMul x y) z = rightMul x (rightMul y z)) := Iff.rfl

/-- The pair of zero bilinear maps on any $R$-module forms an associative dialgebra pair. -/
theorem isDialgebraPair_zero :
    IsDialgebraPair (0 : A →ₗ[R] A →ₗ[R] A) (0 : A →ₗ[R] A →ₗ[R] A) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Scaling both operations of an associative dialgebra pair by $r \in R$ preserves the axioms. -/
theorem IsDialgebraPair.smul {leftMul rightMul : A →ₗ[R] A →ₗ[R] A}
    (h : IsDialgebraPair leftMul rightMul) (r : R) :
    IsDialgebraPair (r • leftMul) (r • rightMul) := by
  rcases h with ⟨h₁, h₂, h₃, h₄, h₅⟩
  exact ⟨fun x y z ↦ by simp only [LinearMap.smul_apply, map_smul, h₁ x y z],
    fun x y z ↦ by simp only [LinearMap.smul_apply, map_smul, h₂ x y z],
    fun x y z ↦ by simp only [LinearMap.smul_apply, map_smul, h₃ x y z],
    fun x y z ↦ by simp only [LinearMap.smul_apply, map_smul, h₄ x y z],
    fun x y z ↦ by simp only [LinearMap.smul_apply, map_smul, h₅ x y z]⟩

/-- Swapping and flipping the operations of an associative dialgebra pair yields the opposite
dialgebra pair $(y \vdash x, y \dashv x)$. -/
theorem IsDialgebraPair.op {leftMul rightMul : A →ₗ[R] A →ₗ[R] A}
    (h : IsDialgebraPair leftMul rightMul) : IsDialgebraPair rightMul.flip leftMul.flip := by
  rcases h with ⟨h₁, h₂, h₃, h₄, h₅⟩
  exact ⟨fun x y z ↦ (h₅ z y x).symm, fun x y z ↦ (h₄ z y x).symm, fun x y z ↦ (h₃ z y x).symm,
    fun x y z ↦ (h₂ z y x).symm, fun x y z ↦ (h₁ z y x).symm⟩

variable (R A) in
/-- Loday's associative dialgebra structure on an $R$-module $A$ over a commutative semiring $R$. -/
@[ext] structure Dialgebra where
  /-- Left dialgebra product $\dashv : A \to_R A \to_R A$. -/
  leftMul : A →ₗ[R] A →ₗ[R] A
  /-- Right dialgebra product $\vdash : A \to_R A \to_R A$. -/
  rightMul : A →ₗ[R] A →ₗ[R] A
  /-- First dialgebra identity $(x \dashv y) \dashv z = x \dashv (y \dashv z)$. -/
  left_left_assoc' : ∀ x y z : A, leftMul (leftMul x y) z = leftMul x (leftMul y z)
  /-- Second dialgebra identity $(x \dashv y) \dashv z = x \dashv (y \vdash z)$. -/
  left_right_assoc' : ∀ x y z : A, leftMul (leftMul x y) z = leftMul x (rightMul y z)
  /-- Third dialgebra identity $(x \vdash y) \dashv z = x \vdash (y \dashv z)$. -/
  right_left_assoc' : ∀ x y z : A, leftMul (rightMul x y) z = rightMul x (leftMul y z)
  /-- Fourth dialgebra identity $(x \dashv y) \vdash z = x \vdash (y \vdash z)$. -/
  left_right_right_assoc' : ∀ x y z : A, rightMul (leftMul x y) z = rightMul x (rightMul y z)
  /-- Fifth dialgebra identity $(x \vdash y) \vdash z = x \vdash (y \vdash z)$. -/
  right_right_assoc' : ∀ x y z : A, rightMul (rightMul x y) z = rightMul x (rightMul y z)

namespace Dialgebra

/-- First dialgebra identity $(x \dashv y) \dashv z = x \dashv (y \dashv z)$. -/
theorem left_left_assoc (D : Dialgebra R A) (x y z : A) :
    D.leftMul (D.leftMul x y) z = D.leftMul x (D.leftMul y z) := D.left_left_assoc' x y z

/-- Second dialgebra identity $(x \dashv y) \dashv z = x \dashv (y \vdash z)$. -/
theorem left_right_assoc (D : Dialgebra R A) (x y z : A) :
    D.leftMul (D.leftMul x y) z = D.leftMul x (D.rightMul y z) := D.left_right_assoc' x y z

/-- Third dialgebra identity $(x \vdash y) \dashv z = x \vdash (y \dashv z)$. -/
theorem right_left_assoc (D : Dialgebra R A) (x y z : A) :
    D.leftMul (D.rightMul x y) z = D.rightMul x (D.leftMul y z) := D.right_left_assoc' x y z

/-- Fourth dialgebra identity $(x \dashv y) \vdash z = x \vdash (y \vdash z)$. -/
theorem left_right_right_assoc (D : Dialgebra R A) (x y z : A) :
    D.rightMul (D.leftMul x y) z = D.rightMul x (D.rightMul y z) := D.left_right_right_assoc' x y z

/-- Fifth dialgebra identity $(x \vdash y) \vdash z = x \vdash (y \vdash z)$. -/
theorem right_right_assoc (D : Dialgebra R A) (x y z : A) :
    D.rightMul (D.rightMul x y) z = D.rightMul x (D.rightMul y z) := D.right_right_assoc' x y z

/-- The underlying bilinear operations of a `Dialgebra` satisfy `IsDialgebraPair`. -/
theorem isDialgebraPair (D : Dialgebra R A) : IsDialgebraPair D.leftMul D.rightMul :=
  ⟨D.left_left_assoc', D.left_right_assoc', D.right_left_assoc',
    D.left_right_right_assoc', D.right_right_assoc'⟩

/-- Trivial associative dialgebra structure on $A$ with $\dashv = 0$ and $\vdash = 0$. -/
def zero : Dialgebra R A :=
  ⟨0, 0, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

@[simp, grind =] theorem zero_leftMul : (zero : Dialgebra R A).leftMul = 0 := rfl

@[simp, grind =] theorem zero_rightMul : (zero : Dialgebra R A).rightMul = 0 := rfl

/-- `Zero` instance on `Dialgebra R A` given by `Dialgebra.zero`. -/
instance instZero : Zero (Dialgebra R A) := ⟨zero⟩

/-- Default `Inhabited` instance on `Dialgebra R A` given by `Dialgebra.zero`. -/
instance instInhabited : Inhabited (Dialgebra R A) := ⟨zero⟩

@[simp, grind =] theorem coe_zero_leftMul : (0 : Dialgebra R A).leftMul = 0 := rfl

@[simp, grind =] theorem coe_zero_rightMul : (0 : Dialgebra R A).rightMul = 0 := rfl

/-- Opposite associative dialgebra $D^{\mathrm{op}}$ with $x \dashv^{\mathrm{op}} y = y \vdash x$
and $x \vdash^{\mathrm{op}} y = y \dashv x$. -/
def op (D : Dialgebra R A) : Dialgebra R A :=
  ⟨D.rightMul.flip, D.leftMul.flip, D.isDialgebraPair.op.1, D.isDialgebraPair.op.2.1,
    D.isDialgebraPair.op.2.2.1, D.isDialgebraPair.op.2.2.2.1, D.isDialgebraPair.op.2.2.2.2⟩

@[simp, grind =] theorem op_leftMul_apply (D : Dialgebra R A) (x y : A) :
    D.op.leftMul x y = D.rightMul y x := rfl

@[simp, grind =] theorem op_rightMul_apply (D : Dialgebra R A) (x y : A) :
    D.op.rightMul x y = D.leftMul y x := rfl

@[simp, grind =] theorem op_op (D : Dialgebra R A) : D.op.op = D := by ext x y <;> rfl

/-- An element $e \in A$ is a bar-unit of $D$ if $x \dashv e = x$ and $e \vdash x = x$. -/
def IsBarUnit (D : Dialgebra R A) (e : A) : Prop :=
  ∀ x : A, D.leftMul x e = x ∧ D.rightMul e x = x

theorem isBarUnit_def (D : Dialgebra R A) (e : A) :
    D.IsBarUnit e = ∀ x : A, D.leftMul x e = x ∧ D.rightMul e x = x := rfl

@[simp, grind =] lemma isBarUnit_iff {D : Dialgebra R A} {e : A} :
    D.IsBarUnit e ↔ ∀ x : A, D.leftMul x e = x ∧ D.rightMul e x = x := Iff.rfl
end Dialgebra

/-- Predicate asserting that $f : A \to_R B$ preserves both associative dialgebra products. -/
def IsDialgebraHom (D₁ : Dialgebra R A) (D₂ : Dialgebra R B) (f : A →ₗ[R] B) : Prop :=
  (∀ x y : A, f (D₁.leftMul x y) = D₂.leftMul (f x) (f y)) ∧
    ∀ x y : A, f (D₁.rightMul x y) = D₂.rightMul (f x) (f y)

theorem isDialgebraHom_def (D₁ : Dialgebra R A) (D₂ : Dialgebra R B) (f : A →ₗ[R] B) :
    IsDialgebraHom D₁ D₂ f =
      ((∀ x y : A, f (D₁.leftMul x y) = D₂.leftMul (f x) (f y)) ∧
        ∀ x y : A, f (D₁.rightMul x y) = D₂.rightMul (f x) (f y)) := rfl

@[simp, grind =] lemma isDialgebraHom_iff {D₁ : Dialgebra R A} {D₂ : Dialgebra R B}
    {f : A →ₗ[R] B} :
    IsDialgebraHom D₁ D₂ f ↔
      (∀ x y : A, f (D₁.leftMul x y) = D₂.leftMul (f x) (f y)) ∧
        ∀ x y : A, f (D₁.rightMul x y) = D₂.rightMul (f x) (f y) := Iff.rfl

/-- The zero $R$-linear map is a dialgebra homomorphism between any two associative dialgebras. -/
theorem isDialgebraHom_zero (D₁ : Dialgebra R A) (D₂ : Dialgebra R B) :
    IsDialgebraHom D₁ D₂ (0 : A →ₗ[R] B) :=
  ⟨fun _ _ ↦ (D₂.leftMul.map_zero₂ 0).symm, fun _ _ ↦ (D₂.rightMul.map_zero₂ 0).symm⟩

/-- The identity $R$-linear map is a dialgebra homomorphism on any associative dialgebra. -/
theorem isDialgebraHom_id (D : Dialgebra R A) :
    IsDialgebraHom D D (LinearMap.id : A →ₗ[R] A) := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Composition of $R$-linear maps preserves `IsDialgebraHom`. -/
theorem IsDialgebraHom.comp {D₁ : Dialgebra R A} {D₂ : Dialgebra R B} {D₃ : Dialgebra R C}
    {g : B →ₗ[R] C} {f : A →ₗ[R] B}
    (hg : IsDialgebraHom D₂ D₃ g) (hf : IsDialgebraHom D₁ D₂ f) :
    IsDialgebraHom D₁ D₃ (g.comp f) :=
  ⟨fun x y ↦ by rw [LinearMap.comp_apply, hf.1 x y, hg.1 (f x) (f y)]; rfl,
    fun x y ↦ by rw [LinearMap.comp_apply, hf.2 x y, hg.2 (f x) (f y)]; rfl⟩

namespace Dialgebra

/-- Bundled $R$-linear homomorphism between associative dialgebras $D_1$ and $D_2$. -/
structure Hom (D₁ : Dialgebra R A) (D₂ : Dialgebra R B) extends A →ₗ[R] B where
  /-- Compatibility with the left dialgebra product $\dashv$. -/
  map_leftMul' : ∀ x y : A, toFun (D₁.leftMul x y) = D₂.leftMul (toFun x) (toFun y)
  /-- Compatibility with the right dialgebra product $\vdash$. -/
  map_rightMul' : ∀ x y : A, toFun (D₁.rightMul x y) = D₂.rightMul (toFun x) (toFun y)

namespace Hom

variable {D₁ : Dialgebra R A} {D₂ : Dialgebra R B} {D₃ : Dialgebra R C}
attribute [coe] Hom.toLinearMap

/-- Function-like coercion from `Dialgebra.Hom D₁ D₂` to functions $A \to B$. -/
instance instFunLike : FunLike (Hom D₁ D₂) A B where
  coe f := f.toFun
  coe_injective f g h := by
    rcases f with ⟨fₗ, _, _⟩; rcases g with ⟨gₗ, _, _⟩
    obtain rfl : fₗ = gₗ := DFunLike.coe_injective h; rfl

/-- $R$-linear map class instance on `Dialgebra.Hom D₁ D₂`. -/
instance instLinearMapClass : LinearMapClass (Hom D₁ D₂) R A B where
  map_add f := f.map_add'
  map_smulₛₗ f := f.map_smul'

/-- Coercion from `Dialgebra.Hom D₁ D₂` to $R$-linear maps `A →ₗ[R] B`. -/
instance instCoeOut : CoeOut (Hom D₁ D₂) (A →ₗ[R] B) := ⟨Hom.toLinearMap⟩

/-- Two dialgebra homomorphisms are equal if they agree pointwise. -/
@[ext] theorem ext {f g : Hom D₁ D₂} (h : ∀ x : A, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, norm_cast] theorem coe_toLinearMap (f : Hom D₁ D₂) : ⇑f.toLinearMap = f := rfl

@[simp, grind =] theorem mk_apply (f : A →ₗ[R] B)
    (hL : ∀ x y : A, f (D₁.leftMul x y) = D₂.leftMul (f x) (f y))
    (hR : ∀ x y : A, f (D₁.rightMul x y) = D₂.rightMul (f x) (f y)) (x : A) :
    (Hom.mk f hL hR) x = f x := rfl

@[simp, grind =] theorem map_leftMul (f : Hom D₁ D₂) (x y : A) :
    f (D₁.leftMul x y) = D₂.leftMul (f x) (f y) := f.map_leftMul' x y

@[simp, grind =] theorem map_rightMul (f : Hom D₁ D₂) (x y : A) :
    f (D₁.rightMul x y) = D₂.rightMul (f x) (f y) := f.map_rightMul' x y

/-- The underlying $R$-linear map of a `Dialgebra.Hom` satisfies `IsDialgebraHom`. -/
theorem isDialgebraHom (f : Hom D₁ D₂) : IsDialgebraHom D₁ D₂ f.toLinearMap :=
  ⟨f.map_leftMul, f.map_rightMul⟩

/-- Zero dialgebra homomorphism sending every element to $0$. -/
instance instZero : Zero (Hom D₁ D₂) :=
  ⟨⟨0, (isDialgebraHom_zero D₁ D₂).1, (isDialgebraHom_zero D₁ D₂).2⟩⟩

/-- Default inhabited instance on `Dialgebra.Hom D₁ D₂` given by the zero homomorphism. -/
instance instInhabited : Inhabited (Hom D₁ D₂) := ⟨0⟩

@[simp, grind =] theorem zero_apply (x : A) : (0 : Hom D₁ D₂) x = 0 := rfl

variable (D₁) in
/-- Identity dialgebra homomorphism on $D_1$. -/
def id : Hom D₁ D₁ := ⟨LinearMap.id, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

@[simp, grind =] theorem id_apply (x : A) : id D₁ x = x := rfl

/-- Composition of associative dialgebra homomorphisms. -/
def comp (g : Hom D₂ D₃) (f : Hom D₁ D₂) : Hom D₁ D₃ :=
  ⟨g.toLinearMap.comp f.toLinearMap, (g.isDialgebraHom.comp f.isDialgebraHom).1,
    (g.isDialgebraHom.comp f.isDialgebraHom).2⟩

@[simp, grind =] theorem comp_apply (g : Hom D₂ D₃) (f : Hom D₁ D₂) (x : A) :
    g.comp f x = g (f x) := rfl

@[simp, grind =] theorem id_comp (f : Hom D₁ D₂) : (id D₂).comp f = f := ext fun _ ↦ rfl

@[simp, grind =] theorem comp_id (f : Hom D₁ D₂) : f.comp (id D₁) = f := ext fun _ ↦ rfl

end Hom
end Dialgebra
end DialgebraSemiring
section DialgebraOfAssoc

variable {R A : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

namespace Dialgebra

/-- Every non-unital associative $R$-algebra $A$ defines an associative dialgebra with both
products equal to multiplication on $A$. -/
def ofAssoc : Dialgebra R A :=
  ⟨LinearMap.mul R A, LinearMap.mul R A, mul_assoc, mul_assoc, mul_assoc, mul_assoc, mul_assoc⟩

@[simp, grind =] theorem ofAssoc_leftMul :
    (ofAssoc : Dialgebra R A).leftMul = LinearMap.mul R A := rfl

@[simp, grind =] theorem ofAssoc_rightMul :
    (ofAssoc : Dialgebra R A).rightMul = LinearMap.mul R A := rfl

end Dialgebra

end DialgebraOfAssoc

section DialgebraLeibniz

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

namespace Dialgebra

/-- Loday's dialgebra commutator $[x, y]_D = x \dashv y - y \vdash x$ over a commutative ring. -/
def diCommutator (D : Dialgebra R A) : A →ₗ[R] A →ₗ[R] A := D.leftMul - D.rightMul.flip

theorem diCommutator_def (D : Dialgebra R A) : D.diCommutator = D.leftMul - D.rightMul.flip := rfl

@[simp, grind =] theorem diCommutator_apply (D : Dialgebra R A) (x y : A) :
    D.diCommutator x y = D.leftMul x y - D.rightMul y x := rfl

/-- Loday's right Leibniz identity $[[x, y]_D, z]_D = [[x, z]_D, y]_D + [x, [y, z]_D]_D$ for the
dialgebra commutator. -/
theorem diCommutator_right_leibniz (D : Dialgebra R A) (x y z : A) :
    D.diCommutator (D.diCommutator x y) z =
      D.diCommutator (D.diCommutator x z) y + D.diCommutator x (D.diCommutator y z) := by
  simp only [diCommutator_apply, map_sub, LinearMap.sub_apply]
  rw [D.left_left_assoc x y z, D.right_left_assoc y x z, D.right_left_assoc z x y,
    D.right_right_assoc z y x, D.left_right_assoc x z y, D.left_right_right_assoc y z x]
  abel
end Dialgebra
end DialgebraLeibniz

/-! ### 2. Hom-associative dialgebras, multiplicativity, and Yau twisting -/

section HomDialgebraSemiring

variable {R A B C : Type*} [CommSemiring R]
  [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B] [AddCommMonoid C] [Module R C]

/-- Two $R$-bilinear operations `leftMul` ($\dashv$) and `rightMul` ($\vdash$) together with an
$R$-linear map `homMap` ($\alpha$) on $A$ satisfy the five Hom-associative dialgebra axioms. -/
def IsHomDialgebra (leftMul rightMul : A →ₗ[R] A →ₗ[R] A) (homMap : A →ₗ[R] A) : Prop :=
  (∀ x y z : A, leftMul (leftMul x y) (homMap z) = leftMul (homMap x) (leftMul y z)) ∧
    (∀ x y z : A, leftMul (leftMul x y) (homMap z) = leftMul (homMap x) (rightMul y z)) ∧
    (∀ x y z : A, leftMul (rightMul x y) (homMap z) = rightMul (homMap x) (leftMul y z)) ∧
    (∀ x y z : A, rightMul (leftMul x y) (homMap z) = rightMul (homMap x) (rightMul y z)) ∧
    (∀ x y z : A, rightMul (rightMul x y) (homMap z) = rightMul (homMap x) (rightMul y z))

theorem isHomDialgebra_def (leftMul rightMul : A →ₗ[R] A →ₗ[R] A) (homMap : A →ₗ[R] A) :
    IsHomDialgebra leftMul rightMul homMap =
      ((∀ x y z : A, leftMul (leftMul x y) (homMap z) = leftMul (homMap x) (leftMul y z)) ∧
        (∀ x y z : A, leftMul (leftMul x y) (homMap z) = leftMul (homMap x) (rightMul y z)) ∧
        (∀ x y z : A, leftMul (rightMul x y) (homMap z) = rightMul (homMap x) (leftMul y z)) ∧
        (∀ x y z : A, rightMul (leftMul x y) (homMap z) = rightMul (homMap x) (rightMul y z)) ∧
        (∀ x y z : A, rightMul (rightMul x y) (homMap z) = rightMul (homMap x) (rightMul y z))) :=
  rfl

@[simp, grind =] lemma isHomDialgebra_iff {leftMul rightMul : A →ₗ[R] A →ₗ[R] A}
    {homMap : A →ₗ[R] A} :
    IsHomDialgebra leftMul rightMul homMap ↔
      (∀ x y z : A, leftMul (leftMul x y) (homMap z) = leftMul (homMap x) (leftMul y z)) ∧
        (∀ x y z : A, leftMul (leftMul x y) (homMap z) = leftMul (homMap x) (rightMul y z)) ∧
        (∀ x y z : A, leftMul (rightMul x y) (homMap z) = rightMul (homMap x) (leftMul y z)) ∧
        (∀ x y z : A, rightMul (leftMul x y) (homMap z) = rightMul (homMap x) (rightMul y z)) ∧
        (∀ x y z : A, rightMul (rightMul x y) (homMap z) = rightMul (homMap x) (rightMul y z)) :=
  Iff.rfl

/-- Any pair of $R$-bilinear products with $\alpha = 0$ forms a Hom-associative dialgebra. -/
theorem isHomDialgebra_of_homMap_zero (leftMul rightMul : A →ₗ[R] A →ₗ[R] A) :
    IsHomDialgebra leftMul rightMul (0 : A →ₗ[R] A) := by
  refine ⟨fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_⟩ <;> simp

/-- The triple of zero maps `(0, 0, 0)` on any $R$-module satisfies `IsHomDialgebra`. -/
theorem isHomDialgebra_zero :
    IsHomDialgebra (0 : A →ₗ[R] A →ₗ[R] A) (0 : A →ₗ[R] A →ₗ[R] A) (0 : A →ₗ[R] A) :=
  isHomDialgebra_of_homMap_zero 0 0

/-- Swapping and flipping the products of a Hom-dialgebra yields the opposite Hom-dialgebra. -/
theorem IsHomDialgebra.op {leftMul rightMul : A →ₗ[R] A →ₗ[R] A} {homMap : A →ₗ[R] A}
    (h : IsHomDialgebra leftMul rightMul homMap) :
    IsHomDialgebra rightMul.flip leftMul.flip homMap := by
  rcases h with ⟨h₁, h₂, h₃, h₄, h₅⟩
  exact ⟨fun x y z ↦ (h₅ z y x).symm, fun x y z ↦ (h₄ z y x).symm, fun x y z ↦ (h₃ z y x).symm,
    fun x y z ↦ (h₂ z y x).symm, fun x y z ↦ (h₁ z y x).symm⟩

variable (R A) in
/-- A Hom-associative dialgebra structure on an $R$-module $A$ over a commutative semiring $R$. -/
@[ext] structure HomDialgebra where
  /-- Left Hom-dialgebra product $\dashv : A \to_R A \to_R A$. -/
  leftMul : A →ₗ[R] A →ₗ[R] A
  /-- Right Hom-dialgebra product $\vdash : A \to_R A \to_R A$. -/
  rightMul : A →ₗ[R] A →ₗ[R] A
  /-- Twisting $R$-linear endomorphism $\alpha : A \to_R A$. -/
  homMap : A →ₗ[R] A
  /-- First Hom-dialgebra axiom $(x \dashv y) \dashv \alpha(z) = \alpha(x) \dashv (y \dashv z)$. -/
  left_left_homAssoc' : ∀ x y z : A,
    leftMul (leftMul x y) (homMap z) = leftMul (homMap x) (leftMul y z)
  /-- Second Hom-dialgebra axiom $(x \dashv y) \dashv \alpha(z) = \alpha(x) \dashv (y \vdash z)$. -/
  left_right_homAssoc' : ∀ x y z : A,
    leftMul (leftMul x y) (homMap z) = leftMul (homMap x) (rightMul y z)
  /-- Third Hom-dialgebra axiom $(x \vdash y) \dashv \alpha(z) = \alpha(x) \vdash (y \dashv z)$. -/
  right_left_homAssoc' : ∀ x y z : A,
    leftMul (rightMul x y) (homMap z) = rightMul (homMap x) (leftMul y z)
  /-- Fourth Hom-dialgebra axiom $(x \dashv y) \vdash \alpha(z) = \alpha(x) \vdash (y \vdash z)$. -/
  left_right_right_homAssoc' : ∀ x y z : A,
    rightMul (leftMul x y) (homMap z) = rightMul (homMap x) (rightMul y z)
  /-- Fifth Hom-dialgebra axiom $(x \vdash y) \vdash \alpha(z) = \alpha(x) \vdash (y \vdash z)$. -/
  right_right_homAssoc' : ∀ x y z : A,
    rightMul (rightMul x y) (homMap z) = rightMul (homMap x) (rightMul y z)

namespace HomDialgebra

/-- First Hom-dialgebra axiom $(x \dashv y) \dashv \alpha(z) = \alpha(x) \dashv (y \dashv z)$. -/
theorem left_left_homAssoc (H : HomDialgebra R A) (x y z : A) :
    H.leftMul (H.leftMul x y) (H.homMap z) = H.leftMul (H.homMap x) (H.leftMul y z) :=
  H.left_left_homAssoc' x y z

/-- Second Hom-dialgebra axiom $(x \dashv y) \dashv \alpha(z) = \alpha(x) \dashv (y \vdash z)$. -/
theorem left_right_homAssoc (H : HomDialgebra R A) (x y z : A) :
    H.leftMul (H.leftMul x y) (H.homMap z) = H.leftMul (H.homMap x) (H.rightMul y z) :=
  H.left_right_homAssoc' x y z

/-- Third Hom-dialgebra axiom $(x \vdash y) \dashv \alpha(z) = \alpha(x) \vdash (y \dashv z)$. -/
theorem right_left_homAssoc (H : HomDialgebra R A) (x y z : A) :
    H.leftMul (H.rightMul x y) (H.homMap z) = H.rightMul (H.homMap x) (H.leftMul y z) :=
  H.right_left_homAssoc' x y z

/-- Fourth Hom-dialgebra axiom $(x \dashv y) \vdash \alpha(z) = \alpha(x) \vdash (y \vdash z)$. -/
theorem left_right_right_homAssoc (H : HomDialgebra R A) (x y z : A) :
    H.rightMul (H.leftMul x y) (H.homMap z) = H.rightMul (H.homMap x) (H.rightMul y z) :=
  H.left_right_right_homAssoc' x y z

/-- Fifth Hom-dialgebra axiom $(x \vdash y) \vdash \alpha(z) = \alpha(x) \vdash (y \vdash z)$. -/
theorem right_right_homAssoc (H : HomDialgebra R A) (x y z : A) :
    H.rightMul (H.rightMul x y) (H.homMap z) = H.rightMul (H.homMap x) (H.rightMul y z) :=
  H.right_right_homAssoc' x y z

/-- The underlying operations of a `HomDialgebra` satisfy `IsHomDialgebra`. -/
theorem isHomDialgebra (H : HomDialgebra R A) : IsHomDialgebra H.leftMul H.rightMul H.homMap :=
  ⟨H.left_left_homAssoc', H.left_right_homAssoc', H.right_left_homAssoc',
    H.left_right_right_homAssoc', H.right_right_homAssoc'⟩

/-- Trivial Hom-associative dialgebra on $A$ with $\dashv = 0$, $\vdash = 0$, and $\alpha = 0$. -/
def zero : HomDialgebra R A :=
  ⟨0, 0, 0, isHomDialgebra_zero.1, isHomDialgebra_zero.2.1, isHomDialgebra_zero.2.2.1,
    isHomDialgebra_zero.2.2.2.1, isHomDialgebra_zero.2.2.2.2⟩

@[simp, grind =] theorem zero_leftMul : (zero : HomDialgebra R A).leftMul = 0 := rfl

@[simp, grind =] theorem zero_rightMul : (zero : HomDialgebra R A).rightMul = 0 := rfl

@[simp, grind =] theorem zero_homMap : (zero : HomDialgebra R A).homMap = 0 := rfl

/-- `Zero` instance on `HomDialgebra R A` given by `HomDialgebra.zero`. -/
instance instZero : Zero (HomDialgebra R A) := ⟨zero⟩

/-- Default `Inhabited` instance on `HomDialgebra R A` given by `HomDialgebra.zero`. -/
instance instInhabited : Inhabited (HomDialgebra R A) := ⟨zero⟩

@[simp, grind =] theorem coe_zero_leftMul : (0 : HomDialgebra R A).leftMul = 0 := rfl

@[simp, grind =] theorem coe_zero_rightMul : (0 : HomDialgebra R A).rightMul = 0 := rfl

@[simp, grind =] theorem coe_zero_homMap : (0 : HomDialgebra R A).homMap = 0 := rfl

/-- Opposite Hom-associative dialgebra $H^{\mathrm{op}}$ with $x \dashv^{\mathrm{op}} y =
y \vdash x$, $x \vdash^{\mathrm{op}} y = y \dashv x$, and unchanged twisting map $\alpha$. -/
def op (H : HomDialgebra R A) : HomDialgebra R A :=
  ⟨H.rightMul.flip, H.leftMul.flip, H.homMap, H.isHomDialgebra.op.1, H.isHomDialgebra.op.2.1,
    H.isHomDialgebra.op.2.2.1, H.isHomDialgebra.op.2.2.2.1, H.isHomDialgebra.op.2.2.2.2⟩

@[simp, grind =] theorem op_leftMul_apply (H : HomDialgebra R A) (x y : A) :
    H.op.leftMul x y = H.rightMul y x := rfl

@[simp, grind =] theorem op_rightMul_apply (H : HomDialgebra R A) (x y : A) :
    H.op.rightMul x y = H.leftMul y x := rfl

@[simp, grind =] theorem op_homMap (H : HomDialgebra R A) : H.op.homMap = H.homMap := rfl

@[simp, grind =] theorem op_op (H : HomDialgebra R A) : H.op.op = H := by ext x y <;> rfl

/-- A Hom-associative dialgebra $H$ is multiplicative if $\alpha$ preserves both products. -/
def IsMultiplicative (H : HomDialgebra R A) : Prop :=
  (∀ x y : A, H.homMap (H.leftMul x y) = H.leftMul (H.homMap x) (H.homMap y)) ∧
    ∀ x y : A, H.homMap (H.rightMul x y) = H.rightMul (H.homMap x) (H.homMap y)

theorem isMultiplicative_def (H : HomDialgebra R A) :
    H.IsMultiplicative =
      ((∀ x y : A, H.homMap (H.leftMul x y) = H.leftMul (H.homMap x) (H.homMap y)) ∧
        ∀ x y : A, H.homMap (H.rightMul x y) = H.rightMul (H.homMap x) (H.homMap y)) := rfl

@[simp, grind =] lemma isMultiplicative_iff {H : HomDialgebra R A} :
    H.IsMultiplicative ↔
      (∀ x y : A, H.homMap (H.leftMul x y) = H.leftMul (H.homMap x) (H.homMap y)) ∧
        ∀ x y : A, H.homMap (H.rightMul x y) = H.rightMul (H.homMap x) (H.homMap y) := Iff.rfl

/-- The zero Hom-dialgebra is multiplicative. -/
theorem isMultiplicative_zero : (zero : HomDialgebra R A).IsMultiplicative :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- In a multiplicative Hom-dialgebra, every iterate $\alpha^k$ preserves `leftMul`. -/
theorem IsMultiplicative.pow_leftMul {H : HomDialgebra R A} (hH : H.IsMultiplicative)
    (k : ℕ) (x y : A) :
    (H.homMap ^ k) (H.leftMul x y) = H.leftMul ((H.homMap ^ k) x) ((H.homMap ^ k) y) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Module.End.iterate_succ', LinearMap.comp_apply, ih, hH.1]; rfl

/-- In a multiplicative Hom-dialgebra, every iterate $\alpha^k$ preserves `rightMul`. -/
theorem IsMultiplicative.pow_rightMul {H : HomDialgebra R A} (hH : H.IsMultiplicative)
    (k : ℕ) (x y : A) :
    (H.homMap ^ k) (H.rightMul x y) = H.rightMul ((H.homMap ^ k) x) ((H.homMap ^ k) y) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Module.End.iterate_succ', LinearMap.comp_apply, ih, hH.2]; rfl

/-- Untwisting relation $H = \alpha \circ D$: the Hom-dialgebra products of $H$ arise from the
associative dialgebra $D$ by composing with $\alpha = H.\mathrm{homMap}$. -/
def IsUntwist (H : HomDialgebra R A) (D : Dialgebra R A) : Prop :=
  (∀ x y : A, H.leftMul x y = H.homMap (D.leftMul x y)) ∧
    ∀ x y : A, H.rightMul x y = H.homMap (D.rightMul x y)

theorem isUntwist_def (H : HomDialgebra R A) (D : Dialgebra R A) :
    H.IsUntwist D =
      ((∀ x y : A, H.leftMul x y = H.homMap (D.leftMul x y)) ∧
        ∀ x y : A, H.rightMul x y = H.homMap (D.rightMul x y)) := rfl

@[simp, grind =] lemma isUntwist_iff {H : HomDialgebra R A} {D : Dialgebra R A} :
    H.IsUntwist D ↔
      (∀ x y : A, H.leftMul x y = H.homMap (D.leftMul x y)) ∧
        ∀ x y : A, H.rightMul x y = H.homMap (D.rightMul x y) := Iff.rfl

/-- An element $e \in A$ is a Hom-bar-unit of $H$ if $x \dashv e = \alpha(x) = e \vdash x$. -/
def IsHomBarUnit (H : HomDialgebra R A) (e : A) : Prop :=
  ∀ x : A, H.leftMul x e = H.homMap x ∧ H.rightMul e x = H.homMap x

theorem isHomBarUnit_def (H : HomDialgebra R A) (e : A) :
    H.IsHomBarUnit e = ∀ x : A, H.leftMul x e = H.homMap x ∧ H.rightMul e x = H.homMap x := rfl

@[simp, grind =] lemma isHomBarUnit_iff {H : HomDialgebra R A} {e : A} :
    H.IsHomBarUnit e ↔ ∀ x : A, H.leftMul x e = H.homMap x ∧ H.rightMul e x = H.homMap x :=
  Iff.rfl

/-- An element $e \in A$ is a strict bar-unit of $H$ if $x \dashv e = x$, $e \vdash x = x$, and
$\alpha(x) = x$ for all $x \in A$. -/
def IsStrictBarUnit (H : HomDialgebra R A) (e : A) : Prop :=
  ∀ x : A, H.leftMul x e = x ∧ H.rightMul e x = x ∧ H.homMap x = x

theorem isStrictBarUnit_def (H : HomDialgebra R A) (e : A) :
    H.IsStrictBarUnit e = ∀ x : A, H.leftMul x e = x ∧ H.rightMul e x = x ∧ H.homMap x = x := rfl

@[simp, grind =] lemma isStrictBarUnit_iff {H : HomDialgebra R A} {e : A} :
    H.IsStrictBarUnit e ↔ ∀ x : A, H.leftMul x e = x ∧ H.rightMul e x = x ∧ H.homMap x = x :=
  Iff.rfl

/-- Every strict bar-unit of a Hom-dialgebra is in particular a Hom-bar-unit. -/
theorem IsStrictBarUnit.isHomBarUnit {H : HomDialgebra R A} {e : A}
    (he : H.IsStrictBarUnit e) : H.IsHomBarUnit e :=
  fun x ↦ ⟨(he x).1.trans (he x).2.2.symm, (he x).2.1.trans (he x).2.2.symm⟩

/-- If $D$ is an untwist of $H$, then every bar-unit of $D$ is a Hom-bar-unit of $H$. -/
theorem IsUntwist.isHomBarUnit {H : HomDialgebra R A} {D : Dialgebra R A} {e : A}
    (h : H.IsUntwist D) (he : D.IsBarUnit e) : H.IsHomBarUnit e :=
  fun x ↦ ⟨by rw [h.1, (he x).1], by rw [h.2, (he x).2]⟩

/-- When $H.\mathrm{homMap}$ is injective and $D$ is an untwist of $H$, bar-units of $D$ coincide
with Hom-bar-units of $H$. -/
theorem IsUntwist.isBarUnit_iff_of_injective {H : HomDialgebra R A} {D : Dialgebra R A} {e : A}
    (h : H.IsUntwist D) (hinj : Function.Injective H.homMap) :
    D.IsBarUnit e ↔ H.IsHomBarUnit e :=
  ⟨h.isHomBarUnit, fun he x ↦
    ⟨hinj (by rw [← h.1, (he x).1]), hinj (by rw [← h.2, (he x).2])⟩⟩

/-- When $H.\mathrm{homMap}$ is injective, any untwist of $H$ is unique. -/
theorem IsUntwist.eq_of_injective {H : HomDialgebra R A} {D₁ D₂ : Dialgebra R A}
    (h₁ : H.IsUntwist D₁) (h₂ : H.IsUntwist D₂) (hinj : Function.Injective H.homMap) :
    D₁ = D₂ := by
  refine Dialgebra.ext (LinearMap.ext₂ fun x y ↦ hinj ?_) (LinearMap.ext₂ fun x y ↦ hinj ?_)
  · rw [← h₁.1 x y, ← h₂.1 x y]
  · rw [← h₁.2 x y, ← h₂.2 x y]

/-- If $H$ is multiplicative with injective twisting map $\alpha$ and $D$ is an untwist of $H$,
then $\alpha$ is a dialgebra endomorphism of $D$. -/
theorem IsUntwist.isDialgebraHom_homMap_of_injective {H : HomDialgebra R A} {D : Dialgebra R A}
    (h : H.IsUntwist D) (hH : H.IsMultiplicative) (hinj : Function.Injective H.homMap) :
    IsDialgebraHom D D H.homMap := by
  refine ⟨fun x y ↦ hinj ?_, fun x y ↦ hinj ?_⟩
  · rw [← h.1 x y, hH.1, h.1]
  · rw [← h.2 x y, hH.2, h.2]
end HomDialgebra
namespace Dialgebra

/-- Views an associative dialgebra $D$ as a Hom-dialgebra with $\alpha = \mathrm{id}_A$. -/
def toHomDialgebra (D : Dialgebra R A) : HomDialgebra R A :=
  ⟨D.leftMul, D.rightMul, LinearMap.id, D.left_left_assoc', D.left_right_assoc',
    D.right_left_assoc', D.left_right_right_assoc', D.right_right_assoc'⟩

@[simp, grind =] theorem toHomDialgebra_leftMul (D : Dialgebra R A) :
    D.toHomDialgebra.leftMul = D.leftMul := rfl

@[simp, grind =] theorem toHomDialgebra_rightMul (D : Dialgebra R A) :
    D.toHomDialgebra.rightMul = D.rightMul := rfl

@[simp, grind =] theorem toHomDialgebra_homMap (D : Dialgebra R A) :
    D.toHomDialgebra.homMap = LinearMap.id := rfl

/-- The Hom-dialgebra `D.toHomDialgebra` is multiplicative. -/
theorem isMultiplicative_toHomDialgebra (D : Dialgebra R A) :
    D.toHomDialgebra.IsMultiplicative := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Every associative dialgebra $D$ is an untwist of `D.toHomDialgebra`. -/
theorem isUntwist_toHomDialgebra (D : Dialgebra R A) :
    D.toHomDialgebra.IsUntwist D := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Yau's twisting construction $(A, \alpha \circ \dashv, \alpha \circ \vdash, \alpha)$ on an
associative dialgebra $D$ along an endomorphism $\alpha$. -/
def yauTwist (D : Dialgebra R A) (α : A →ₗ[R] A) (hα : IsDialgebraHom D D α) :
    HomDialgebra R A where
  leftMul := LinearMap.mk₂ R (fun x y ↦ α (D.leftMul x y))
    (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul])
    (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul])
  rightMul := LinearMap.mk₂ R (fun x y ↦ α (D.rightMul x y))
    (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul])
    (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul])
  homMap := α
  left_left_homAssoc' x y z := by
    dsimp; rw [← hα.1 (D.leftMul x y) z, D.left_left_assoc x y z, hα.1 x (D.leftMul y z)]
  left_right_homAssoc' x y z := by
    dsimp; rw [← hα.1 (D.leftMul x y) z, D.left_right_assoc x y z, hα.1 x (D.rightMul y z)]
  right_left_homAssoc' x y z := by
    dsimp; rw [← hα.1 (D.rightMul x y) z, D.right_left_assoc x y z, hα.2 x (D.leftMul y z)]
  left_right_right_homAssoc' x y z := by
    dsimp; rw [← hα.2 (D.leftMul x y) z, D.left_right_right_assoc x y z, hα.2 x (D.rightMul y z)]
  right_right_homAssoc' x y z := by
    dsimp; rw [← hα.2 (D.rightMul x y) z, D.right_right_assoc x y z, hα.2 x (D.rightMul y z)]

@[simp, grind =] theorem yauTwist_leftMul_apply (D : Dialgebra R A) (α : A →ₗ[R] A)
    (hα : IsDialgebraHom D D α) (x y : A) :
    (D.yauTwist α hα).leftMul x y = α (D.leftMul x y) := rfl

@[simp, grind =] theorem yauTwist_rightMul_apply (D : Dialgebra R A) (α : A →ₗ[R] A)
    (hα : IsDialgebraHom D D α) (x y : A) :
    (D.yauTwist α hα).rightMul x y = α (D.rightMul x y) := rfl

@[simp, grind =] theorem yauTwist_homMap (D : Dialgebra R A) (α : A →ₗ[R] A)
    (hα : IsDialgebraHom D D α) : (D.yauTwist α hα).homMap = α := rfl

/-- Every Yau twist `D.yauTwist α hα` is multiplicative. -/
theorem isMultiplicative_yauTwist (D : Dialgebra R A) (α : A →ₗ[R] A)
    (hα : IsDialgebraHom D D α) : (D.yauTwist α hα).IsMultiplicative :=
  ⟨fun x y ↦ congrArg α (hα.1 x y), fun x y ↦ congrArg α (hα.2 x y)⟩

/-- Every associative dialgebra $D$ is an untwist of its Yau twist `D.yauTwist α hα`. -/
theorem isUntwist_yauTwist (D : Dialgebra R A) (α : A →ₗ[R] A)
    (hα : IsDialgebraHom D D α) : (D.yauTwist α hα).IsUntwist D :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

end Dialgebra

namespace HomDialgebra

/-- When `H.homMap` is a dialgebra endomorphism of $D$, $D$ is an untwist of $H$ if and only if
$H$ equals the Yau twist `D.yauTwist H.homMap hα`. -/
theorem isUntwist_iff_eq_yauTwist {H : HomDialgebra R A} {D : Dialgebra R A}
    (hα : IsDialgebraHom D D H.homMap) :
    H.IsUntwist D ↔ H = D.yauTwist H.homMap hα := by
  constructor
  · intro h
    exact HomDialgebra.ext (LinearMap.ext₂ h.1) (LinearMap.ext₂ h.2) rfl
  · intro h
    exact ⟨fun x y ↦ by rw [h]; rfl, fun x y ↦ by rw [h]; rfl⟩

private theorem symm_leftMul_of_isMultiplicative {H : HomDialgebra R A} (hH : H.IsMultiplicative)
    (e : A ≃ₗ[R] A) (he : e.toLinearMap = H.homMap) (x y : A) :
    e.symm (H.leftMul x y) = H.leftMul (e.symm x) (e.symm y) := by
  have he_apply : ∀ a, e a = H.homMap a := fun a ↦ DFunLike.congr_fun he a
  apply e.injective
  rw [e.apply_symm_apply, he_apply, hH.1, ← he_apply, ← he_apply,
    e.apply_symm_apply, e.apply_symm_apply]

private theorem symm_rightMul_of_isMultiplicative {H : HomDialgebra R A} (hH : H.IsMultiplicative)
    (e : A ≃ₗ[R] A) (he : e.toLinearMap = H.homMap) (x y : A) :
    e.symm (H.rightMul x y) = H.rightMul (e.symm x) (e.symm y) := by
  have he_apply : ∀ a, e a = H.homMap a := fun a ↦ DFunLike.congr_fun he a
  apply e.injective
  rw [e.apply_symm_apply, he_apply, hH.2, ← he_apply, ← he_apply,
    e.apply_symm_apply, e.apply_symm_apply]

/-- Untwisting construction for a regular (multiplicative with invertible $\alpha$) Hom-dialgebra:
given `e : A ≃ₗ[R] A` with `e.toLinearMap = H.homMap`, defines the associative dialgebra
$(A, e^{-1} \circ \dashv, e^{-1} \circ \vdash)$. -/
def untwist (H : HomDialgebra R A) (hH : H.IsMultiplicative) (e : A ≃ₗ[R] A)
    (he : e.toLinearMap = H.homMap) : Dialgebra R A where
  leftMul := LinearMap.mk₂ R (fun x y ↦ e.symm (H.leftMul x y))
    (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul])
    (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul])
  rightMul := LinearMap.mk₂ R (fun x y ↦ e.symm (H.rightMul x y))
    (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul])
    (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul])
  left_left_assoc' x y z := by
    have he_apply : ∀ a, e a = H.homMap a := fun a ↦ DFunLike.congr_fun he a
    dsimp
    rw [symm_leftMul_of_isMultiplicative hH e he x y]
    conv_lhs => rw [show z = H.homMap (e.symm z) by rw [← he_apply, e.apply_symm_apply]]
    rw [H.left_left_homAssoc (e.symm x) (e.symm y) (e.symm z),
      ← he_apply (e.symm x), e.apply_symm_apply x,
      ← symm_leftMul_of_isMultiplicative hH e he y z]
  left_right_assoc' x y z := by
    have he_apply : ∀ a, e a = H.homMap a := fun a ↦ DFunLike.congr_fun he a
    dsimp
    rw [symm_leftMul_of_isMultiplicative hH e he x y]
    conv_lhs => rw [show z = H.homMap (e.symm z) by rw [← he_apply, e.apply_symm_apply]]
    rw [H.left_right_homAssoc (e.symm x) (e.symm y) (e.symm z),
      ← he_apply (e.symm x), e.apply_symm_apply x,
      ← symm_rightMul_of_isMultiplicative hH e he y z]
  right_left_assoc' x y z := by
    have he_apply : ∀ a, e a = H.homMap a := fun a ↦ DFunLike.congr_fun he a
    dsimp
    rw [symm_rightMul_of_isMultiplicative hH e he x y]
    conv_lhs => rw [show z = H.homMap (e.symm z) by rw [← he_apply, e.apply_symm_apply]]
    rw [H.right_left_homAssoc (e.symm x) (e.symm y) (e.symm z),
      ← he_apply (e.symm x), e.apply_symm_apply x,
      ← symm_leftMul_of_isMultiplicative hH e he y z]
  left_right_right_assoc' x y z := by
    have he_apply : ∀ a, e a = H.homMap a := fun a ↦ DFunLike.congr_fun he a
    dsimp
    rw [symm_leftMul_of_isMultiplicative hH e he x y]
    conv_lhs => rw [show z = H.homMap (e.symm z) by rw [← he_apply, e.apply_symm_apply]]
    rw [H.left_right_right_homAssoc (e.symm x) (e.symm y) (e.symm z),
      ← he_apply (e.symm x), e.apply_symm_apply x,
      ← symm_rightMul_of_isMultiplicative hH e he y z]
  right_right_assoc' x y z := by
    have he_apply : ∀ a, e a = H.homMap a := fun a ↦ DFunLike.congr_fun he a
    dsimp
    rw [symm_rightMul_of_isMultiplicative hH e he x y]
    conv_lhs => rw [show z = H.homMap (e.symm z) by rw [← he_apply, e.apply_symm_apply]]
    rw [H.right_right_homAssoc (e.symm x) (e.symm y) (e.symm z),
      ← he_apply (e.symm x), e.apply_symm_apply x,
      ← symm_rightMul_of_isMultiplicative hH e he y z]

@[simp, grind =] theorem untwist_leftMul_apply (H : HomDialgebra R A) (hH : H.IsMultiplicative)
    (e : A ≃ₗ[R] A) (he : e.toLinearMap = H.homMap) (x y : A) :
    (H.untwist hH e he).leftMul x y = e.symm (H.leftMul x y) := rfl

@[simp, grind =] theorem untwist_rightMul_apply (H : HomDialgebra R A) (hH : H.IsMultiplicative)
    (e : A ≃ₗ[R] A) (he : e.toLinearMap = H.homMap) (x y : A) :
    (H.untwist hH e he).rightMul x y = e.symm (H.rightMul x y) := rfl

/-- The associative dialgebra `H.untwist hH e he` satisfies the untwisting relation for $H$. -/
theorem isUntwist_untwist (H : HomDialgebra R A) (hH : H.IsMultiplicative)
    (e : A ≃ₗ[R] A) (he : e.toLinearMap = H.homMap) :
    H.IsUntwist (H.untwist hH e he) := by
  have he_apply : ∀ a, e a = H.homMap a := fun a ↦ DFunLike.congr_fun he a
  exact ⟨fun x y ↦ by rw [untwist_leftMul_apply, ← he_apply, e.apply_symm_apply],
    fun x y ↦ by rw [untwist_rightMul_apply, ← he_apply, e.apply_symm_apply]⟩

/-- The twisting map `H.homMap` is a dialgebra endomorphism of `H.untwist hH e he`. -/
theorem isDialgebraHom_untwist_homMap (H : HomDialgebra R A) (hH : H.IsMultiplicative)
    (e : A ≃ₗ[R] A) (he : e.toLinearMap = H.homMap) :
    IsDialgebraHom (H.untwist hH e he) (H.untwist hH e he) H.homMap :=
  (H.isUntwist_untwist hH e he).isDialgebraHom_homMap_of_injective hH (he ▸ e.injective)

/-- Yau-twisting `H.untwist hH e he` along `H.homMap` recovers the original Hom-dialgebra $H$. -/
theorem yauTwist_untwist (H : HomDialgebra R A) (hH : H.IsMultiplicative)
    (e : A ≃ₗ[R] A) (he : e.toLinearMap = H.homMap) :
    (H.untwist hH e he).yauTwist H.homMap (H.isDialgebraHom_untwist_homMap hH e he) = H :=
  ((isUntwist_iff_eq_yauTwist (H.isDialgebraHom_untwist_homMap hH e he)).mp
    (H.isUntwist_untwist hH e he)).symm

/-- Untwisting the Yau twist of an associative dialgebra $D$ along an invertible dialgebra
endomorphism `e` recovers $D$. -/
theorem untwist_yauTwist (D : Dialgebra R A) (e : A ≃ₗ[R] A)
    (hα : IsDialgebraHom D D e.toLinearMap) :
    (D.yauTwist e.toLinearMap hα).untwist
      (D.isMultiplicative_yauTwist e.toLinearMap hα) e rfl = D := by
  refine Dialgebra.ext (LinearMap.ext₂ fun x y ↦ ?_) (LinearMap.ext₂ fun x y ↦ ?_)
  · exact e.symm_apply_apply (D.leftMul x y)
  · exact e.symm_apply_apply (D.rightMul x y)

/-- Any untwist of a regular multiplicative Hom-dialgebra coincides with `H.untwist hH e he`. -/
theorem IsUntwist.eq_untwist {H : HomDialgebra R A} {D : Dialgebra R A}
    (h : H.IsUntwist D) (hH : H.IsMultiplicative) (e : A ≃ₗ[R] A)
    (he : e.toLinearMap = H.homMap) : D = H.untwist hH e he :=
  h.eq_of_injective (H.isUntwist_untwist hH e he) (he ▸ e.injective)

/-- A multiplicative Hom-dialgebra whose twisting map is realized by a linear equivalence
`e : A ≃ₗ[R] A` admits a unique associative dialgebra untwist. -/
theorem existsUnique_isUntwist (H : HomDialgebra R A) (hH : H.IsMultiplicative)
    (e : A ≃ₗ[R] A) (he : e.toLinearMap = H.homMap) :
    ∃! D : Dialgebra R A, H.IsUntwist D :=
  ⟨H.untwist hH e he, H.isUntwist_untwist hH e he, fun _ hD ↦ hD.eq_untwist hH e he⟩

/-- Every multiplicative Hom-dialgebra with bijective twisting map admits a unique associative
dialgebra untwist. -/
theorem existsUnique_isUntwist_of_bijective (H : HomDialgebra R A) (hH : H.IsMultiplicative)
    (hbij : Function.Bijective H.homMap) :
    ∃! D : Dialgebra R A, H.IsUntwist D :=
  H.existsUnique_isUntwist hH (LinearEquiv.ofBijective H.homMap hbij) rfl

end HomDialgebra

/-! ### 3. Morphisms, equivalences, transport of structure, and automorphism conjugation -/

/-- Predicate asserting that $f : A \to_R B$ preserves both Hom-dialgebra products and intertwines
$f \circ \alpha_1 = \alpha_2 \circ f$. -/
def IsHomDialgebraHom (H₁ : HomDialgebra R A) (H₂ : HomDialgebra R B) (f : A →ₗ[R] B) : Prop :=
  (∀ x y : A, f (H₁.leftMul x y) = H₂.leftMul (f x) (f y)) ∧
    (∀ x y : A, f (H₁.rightMul x y) = H₂.rightMul (f x) (f y)) ∧
    f.comp H₁.homMap = H₂.homMap.comp f

theorem isHomDialgebraHom_def (H₁ : HomDialgebra R A) (H₂ : HomDialgebra R B) (f : A →ₗ[R] B) :
    IsHomDialgebraHom H₁ H₂ f =
      ((∀ x y : A, f (H₁.leftMul x y) = H₂.leftMul (f x) (f y)) ∧
        (∀ x y : A, f (H₁.rightMul x y) = H₂.rightMul (f x) (f y)) ∧
        f.comp H₁.homMap = H₂.homMap.comp f) := rfl

@[simp, grind =] lemma isHomDialgebraHom_iff {H₁ : HomDialgebra R A} {H₂ : HomDialgebra R B}
    {f : A →ₗ[R] B} :
    IsHomDialgebraHom H₁ H₂ f ↔
      (∀ x y : A, f (H₁.leftMul x y) = H₂.leftMul (f x) (f y)) ∧
        (∀ x y : A, f (H₁.rightMul x y) = H₂.rightMul (f x) (f y)) ∧
        f.comp H₁.homMap = H₂.homMap.comp f := Iff.rfl

/-- The zero $R$-linear map is a Hom-dialgebra homomorphism between any two Hom-dialgebras. -/
theorem isHomDialgebraHom_zero (H₁ : HomDialgebra R A) (H₂ : HomDialgebra R B) :
    IsHomDialgebraHom H₁ H₂ (0 : A →ₗ[R] B) :=
  ⟨fun _ _ ↦ (H₂.leftMul.map_zero₂ 0).symm, fun _ _ ↦ (H₂.rightMul.map_zero₂ 0).symm, by ext; simp⟩

/-- The identity $R$-linear map is a Hom-dialgebra homomorphism on any Hom-dialgebra. -/
theorem isHomDialgebraHom_id (H : HomDialgebra R A) :
    IsHomDialgebraHom H H (LinearMap.id : A →ₗ[R] A) := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl⟩

/-- Composition of $R$-linear maps preserves `IsHomDialgebraHom`. -/
theorem IsHomDialgebraHom.comp {H₁ : HomDialgebra R A} {H₂ : HomDialgebra R B}
    {H₃ : HomDialgebra R C} {g : B →ₗ[R] C} {f : A →ₗ[R] B}
    (hg : IsHomDialgebraHom H₂ H₃ g) (hf : IsHomDialgebraHom H₁ H₂ f) :
    IsHomDialgebraHom H₁ H₃ (g.comp f) :=
  ⟨fun x y ↦ by rw [LinearMap.comp_apply, hf.1 x y, hg.1 (f x) (f y)]; rfl,
    fun x y ↦ by rw [LinearMap.comp_apply, hf.2.1 x y, hg.2.1 (f x) (f y)]; rfl,
    by rw [LinearMap.comp_assoc, hf.2.2, ← LinearMap.comp_assoc, hg.2.2, LinearMap.comp_assoc]⟩

/-- Bundled $R$-linear homomorphism between Hom-associative dialgebras $H_1$ and $H_2$. -/
structure HomDialgebraHom (H₁ : HomDialgebra R A) (H₂ : HomDialgebra R B) extends A →ₗ[R] B where
  /-- Compatibility with the left Hom-dialgebra product $\dashv$. -/
  map_leftMul' : ∀ x y : A, toFun (H₁.leftMul x y) = H₂.leftMul (toFun x) (toFun y)
  /-- Compatibility with the right Hom-dialgebra product $\vdash$. -/
  map_rightMul' : ∀ x y : A, toFun (H₁.rightMul x y) = H₂.rightMul (toFun x) (toFun y)
  /-- Intertwining compatibility with the twisting maps $\alpha_1, \alpha_2$. -/
  map_homMap' : ∀ x : A, toFun (H₁.homMap x) = H₂.homMap (toFun x)

namespace HomDialgebraHom

variable {H₁ : HomDialgebra R A} {H₂ : HomDialgebra R B} {H₃ : HomDialgebra R C}
attribute [coe] HomDialgebraHom.toLinearMap

/-- Function-like coercion from `HomDialgebraHom H₁ H₂` to functions $A \to B$. -/
instance instFunLike : FunLike (HomDialgebraHom H₁ H₂) A B where
  coe f := f.toFun
  coe_injective f g h := by
    rcases f with ⟨fₗ, _, _, _⟩; rcases g with ⟨gₗ, _, _, _⟩
    obtain rfl : fₗ = gₗ := DFunLike.coe_injective h; rfl

/-- $R$-linear map class instance on `HomDialgebraHom H₁ H₂`. -/
instance instLinearMapClass : LinearMapClass (HomDialgebraHom H₁ H₂) R A B where
  map_add f := f.map_add'
  map_smulₛₗ f := f.map_smul'

/-- Coercion from `HomDialgebraHom H₁ H₂` to $R$-linear maps `A →ₗ[R] B`. -/
instance instCoeOut : CoeOut (HomDialgebraHom H₁ H₂) (A →ₗ[R] B) := ⟨HomDialgebraHom.toLinearMap⟩

/-- Two Hom-dialgebra homomorphisms are equal if they agree pointwise. -/
@[ext] theorem ext {f g : HomDialgebraHom H₁ H₂} (h : ∀ x : A, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, norm_cast] theorem coe_toLinearMap (f : HomDialgebraHom H₁ H₂) : ⇑f.toLinearMap = f := rfl

@[simp, grind =] theorem mk_apply (f : A →ₗ[R] B)
    (hL : ∀ x y : A, f (H₁.leftMul x y) = H₂.leftMul (f x) (f y))
    (hR : ∀ x y : A, f (H₁.rightMul x y) = H₂.rightMul (f x) (f y))
    (hα : ∀ x : A, f (H₁.homMap x) = H₂.homMap (f x)) (x : A) :
    (HomDialgebraHom.mk f hL hR hα) x = f x := rfl

@[simp, grind =] theorem map_leftMul (f : HomDialgebraHom H₁ H₂) (x y : A) :
    f (H₁.leftMul x y) = H₂.leftMul (f x) (f y) := f.map_leftMul' x y

@[simp, grind =] theorem map_rightMul (f : HomDialgebraHom H₁ H₂) (x y : A) :
    f (H₁.rightMul x y) = H₂.rightMul (f x) (f y) := f.map_rightMul' x y

@[simp, grind =] theorem map_homMap (f : HomDialgebraHom H₁ H₂) (x : A) :
    f (H₁.homMap x) = H₂.homMap (f x) := f.map_homMap' x

/-- Every Hom-dialgebra homomorphism intertwines all powers $\alpha^k$ of the twisting maps. -/
theorem map_homMap_pow (f : HomDialgebraHom H₁ H₂) (k : ℕ) (x : A) :
    f ((H₁.homMap ^ k) x) = (H₂.homMap ^ k) (f x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Module.End.iterate_succ', LinearMap.comp_apply, map_homMap, ih,
      ← LinearMap.comp_apply, ← Module.End.iterate_succ']

/-- The underlying $R$-linear map of a `HomDialgebraHom` satisfies `IsHomDialgebraHom`. -/
theorem isHomDialgebraHom (f : HomDialgebraHom H₁ H₂) : IsHomDialgebraHom H₁ H₂ f.toLinearMap :=
  ⟨f.map_leftMul, f.map_rightMul, LinearMap.ext f.map_homMap⟩

/-- Zero Hom-dialgebra homomorphism sending every element to $0$. -/
instance instZero : Zero (HomDialgebraHom H₁ H₂) :=
  ⟨⟨0, (isHomDialgebraHom_zero H₁ H₂).1, (isHomDialgebraHom_zero H₁ H₂).2.1, fun _ ↦ by simp⟩⟩

/-- Default inhabited instance on `HomDialgebraHom H₁ H₂` given by the zero homomorphism. -/
instance instInhabited : Inhabited (HomDialgebraHom H₁ H₂) := ⟨0⟩

@[simp, grind =] theorem zero_apply (x : A) : (0 : HomDialgebraHom H₁ H₂) x = 0 := rfl

variable (H₁) in
/-- Identity Hom-dialgebra homomorphism on $H_1$. -/
def id : HomDialgebraHom H₁ H₁ := ⟨LinearMap.id, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem id_apply (x : A) : id H₁ x = x := rfl

/-- Composition of Hom-dialgebra homomorphisms. -/
def comp (g : HomDialgebraHom H₂ H₃) (f : HomDialgebraHom H₁ H₂) : HomDialgebraHom H₁ H₃ :=
  ⟨g.toLinearMap.comp f.toLinearMap, (g.isHomDialgebraHom.comp f.isHomDialgebraHom).1,
    (g.isHomDialgebraHom.comp f.isHomDialgebraHom).2.1, fun _ ↦ by simp⟩

@[simp, grind =] theorem comp_apply (g : HomDialgebraHom H₂ H₃) (f : HomDialgebraHom H₁ H₂)
    (x : A) : g.comp f x = g (f x) := rfl

@[simp, grind =] theorem id_comp (f : HomDialgebraHom H₁ H₂) : (id H₂).comp f = f := ext fun _ ↦ rfl

@[simp, grind =] theorem comp_id (f : HomDialgebraHom H₁ H₂) : f.comp (id H₁) = f := ext fun _ ↦ rfl

end HomDialgebraHom

/-- Bundled $R$-linear isomorphism between Hom-associative dialgebras $H_1$ and $H_2$. -/
structure HomDialgebraEquiv (H₁ : HomDialgebra R A) (H₂ : HomDialgebra R B)
    extends A ≃ₗ[R] B where
  /-- Compatibility with the left Hom-dialgebra product $\dashv$. -/
  map_leftMul' : ∀ x y : A, toFun (H₁.leftMul x y) = H₂.leftMul (toFun x) (toFun y)
  /-- Compatibility with the right Hom-dialgebra product $\vdash$. -/
  map_rightMul' : ∀ x y : A, toFun (H₁.rightMul x y) = H₂.rightMul (toFun x) (toFun y)
  /-- Intertwining compatibility with the twisting maps $\alpha_1, \alpha_2$. -/
  map_homMap' : ∀ x : A, toFun (H₁.homMap x) = H₂.homMap (toFun x)

namespace HomDialgebraEquiv

variable {H₁ : HomDialgebra R A} {H₂ : HomDialgebra R B} {H₃ : HomDialgebra R C}
attribute [coe] HomDialgebraEquiv.toLinearEquiv

/-- Reinterprets a `HomDialgebraEquiv` as a `HomDialgebraHom`. -/
def toHomDialgebraHom (e : HomDialgebraEquiv H₁ H₂) : HomDialgebraHom H₁ H₂ :=
  ⟨e.toLinearEquiv.toLinearMap, e.map_leftMul', e.map_rightMul', e.map_homMap'⟩

/-- Coercion from `HomDialgebraEquiv H₁ H₂` to `A ≃ₗ[R] B`. -/
instance instCoeOut : CoeOut (HomDialgebraEquiv H₁ H₂) (A ≃ₗ[R] B) :=
  ⟨HomDialgebraEquiv.toLinearEquiv⟩

/-- `EquivLike` instance on `HomDialgebraEquiv H₁ H₂`. -/
instance instEquivLike : EquivLike (HomDialgebraEquiv H₁ H₂) A B where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    rcases e₁ with ⟨e₁ₗ, _, _, _⟩; rcases e₂ with ⟨e₂ₗ, _, _, _⟩
    obtain rfl : e₁ₗ = e₂ₗ := DFunLike.coe_injective h₁; rfl

/-- `LinearEquivClass` instance on `HomDialgebraEquiv H₁ H₂`. -/
instance instLinearEquivClass : LinearEquivClass (HomDialgebraEquiv H₁ H₂) R A B where
  map_add e := e.map_add'
  map_smulₛₗ e := e.map_smul'

/-- Two Hom-dialgebra equivalences are equal if they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : HomDialgebraEquiv H₁ H₂} (h : ∀ x : A, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, norm_cast] theorem coe_toLinearEquiv (e : HomDialgebraEquiv H₁ H₂) :
    ⇑e.toLinearEquiv = e := rfl

@[simp, grind =] theorem toHomDialgebraHom_apply (e : HomDialgebraEquiv H₁ H₂) (x : A) :
    e.toHomDialgebraHom x = e x := rfl

@[simp, grind =] theorem mk_apply (e : A ≃ₗ[R] B)
    (hL : ∀ x y : A, e (H₁.leftMul x y) = H₂.leftMul (e x) (e y))
    (hR : ∀ x y : A, e (H₁.rightMul x y) = H₂.rightMul (e x) (e y))
    (hα : ∀ x : A, e (H₁.homMap x) = H₂.homMap (e x)) (x : A) :
    (HomDialgebraEquiv.mk e hL hR hα) x = e x := rfl

@[simp, grind =] theorem map_leftMul (e : HomDialgebraEquiv H₁ H₂) (x y : A) :
    e (H₁.leftMul x y) = H₂.leftMul (e x) (e y) := e.map_leftMul' x y

@[simp, grind =] theorem map_rightMul (e : HomDialgebraEquiv H₁ H₂) (x y : A) :
    e (H₁.rightMul x y) = H₂.rightMul (e x) (e y) := e.map_rightMul' x y

@[simp, grind =] theorem map_homMap (e : HomDialgebraEquiv H₁ H₂) (x : A) :
    e (H₁.homMap x) = H₂.homMap (e x) := e.map_homMap' x

/-- Every Hom-dialgebra equivalence intertwines all powers $\alpha^k$ of the twisting maps. -/
theorem map_homMap_pow (e : HomDialgebraEquiv H₁ H₂) (k : ℕ) (x : A) :
    e ((H₁.homMap ^ k) x) = (H₂.homMap ^ k) (e x) := e.toHomDialgebraHom.map_homMap_pow k x

variable (H₁) in
/-- Identity Hom-dialgebra equivalence on $H_1$. -/
@[refl] def refl : HomDialgebraEquiv H₁ H₁ :=
  ⟨LinearEquiv.refl R A, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem refl_apply (x : A) : refl H₁ x = x := rfl

/-- Inverse of a Hom-dialgebra equivalence. -/
@[symm] def symm (e : HomDialgebraEquiv H₁ H₂) : HomDialgebraEquiv H₂ H₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  map_leftMul' x y := e.toLinearEquiv.injective <| by
    have hr : ∀ b : B, e (e.toLinearEquiv.symm b) = b := e.right_inv
    change e (e.toLinearEquiv.symm (H₂.leftMul x y)) =
      e (H₁.leftMul (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
    rw [hr, map_leftMul, hr, hr]
  map_rightMul' x y := e.toLinearEquiv.injective <| by
    have hr : ∀ b : B, e (e.toLinearEquiv.symm b) = b := e.right_inv
    change e (e.toLinearEquiv.symm (H₂.rightMul x y)) =
      e (H₁.rightMul (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
    rw [hr, map_rightMul, hr, hr]
  map_homMap' x := e.toLinearEquiv.injective <| by
    have hr : ∀ b : B, e (e.toLinearEquiv.symm b) = b := e.right_inv
    change e (e.toLinearEquiv.symm (H₂.homMap x)) = e (H₁.homMap (e.toLinearEquiv.symm x))
    rw [hr, map_homMap, hr]

@[simp, grind =] theorem symm_apply_apply (e : HomDialgebraEquiv H₁ H₂) (x : A) :
    e.symm (e x) = x := e.left_inv x

@[simp, grind =] theorem apply_symm_apply (e : HomDialgebraEquiv H₁ H₂) (y : B) :
    e (e.symm y) = y := e.right_inv y

@[simp, grind =] theorem symm_symm (e : HomDialgebraEquiv H₁ H₂) : e.symm.symm = e := rfl

@[simp, grind =] theorem refl_symm : (refl H₁).symm = refl H₁ := rfl

/-- Composition of Hom-dialgebra equivalences in diagrammatic order. -/
@[trans] def trans (e₁ : HomDialgebraEquiv H₁ H₂) (e₂ : HomDialgebraEquiv H₂ H₃) :
    HomDialgebraEquiv H₁ H₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_leftMul' x y := by dsimp; rw [e₁.map_leftMul, e₂.map_leftMul]
  map_rightMul' x y := by dsimp; rw [e₁.map_rightMul, e₂.map_rightMul]
  map_homMap' x := by dsimp; rw [e₁.map_homMap, e₂.map_homMap]

@[simp, grind =] theorem trans_apply (e₁ : HomDialgebraEquiv H₁ H₂) (e₂ : HomDialgebraEquiv H₂ H₃)
    (x : A) : e₁.trans e₂ x = e₂ (e₁ x) := rfl

private theorem isMultiplicative_mp (e : HomDialgebraEquiv H₁ H₂) (h : H₁.IsMultiplicative) :
    H₂.IsMultiplicative := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · obtain ⟨x, rfl⟩ : ∃ a, e a = x := ⟨e.symm x, e.apply_symm_apply x⟩
    obtain ⟨y, rfl⟩ : ∃ a, e a = y := ⟨e.symm y, e.apply_symm_apply y⟩
    rw [← map_leftMul, ← map_homMap, h.1, map_leftMul, map_homMap, map_homMap]
  · obtain ⟨x, rfl⟩ : ∃ a, e a = x := ⟨e.symm x, e.apply_symm_apply x⟩
    obtain ⟨y, rfl⟩ : ∃ a, e a = y := ⟨e.symm y, e.apply_symm_apply y⟩
    rw [← map_rightMul, ← map_homMap, h.2, map_rightMul, map_homMap, map_homMap]

/-- Multiplicativity of Hom-dialgebras is invariant under Hom-dialgebra isomorphism. -/
theorem isMultiplicative_iff (e : HomDialgebraEquiv H₁ H₂) :
    H₁.IsMultiplicative ↔ H₂.IsMultiplicative :=
  ⟨e.isMultiplicative_mp, e.symm.isMultiplicative_mp⟩
end HomDialgebraEquiv
namespace HomDialgebra
/-- The group of $R$-linear Hom-dialgebra automorphisms of $H$. -/
abbrev Aut (H : HomDialgebra R A) := HomDialgebraEquiv H H
namespace Aut
variable {H : HomDialgebra R A}
/-- Group structure on `HomDialgebra.Aut H` with $(e_1 * e_2)(x) = e_1(e_2(x))$. -/
instance instGroup : Group (Aut H) where
  one := HomDialgebraEquiv.refl H
  mul e₁ e₂ := e₂.trans e₁
  inv e := e.symm
  mul_assoc _ _ _ := HomDialgebraEquiv.ext fun _ ↦ rfl
  one_mul _ := HomDialgebraEquiv.ext fun _ ↦ rfl
  mul_one _ := HomDialgebraEquiv.ext fun _ ↦ rfl
  inv_mul_cancel e := HomDialgebraEquiv.ext e.symm_apply_apply

@[simp, grind =] theorem one_apply (x : A) : (1 : Aut H) x = x := rfl

@[simp, grind =] theorem mul_apply (e₁ e₂ : Aut H) (x : A) : (e₁ * e₂) x = e₁ (e₂ x) := rfl

@[simp, grind =] theorem inv_apply (e : Aut H) (x : A) : e⁻¹ x = e.symm x := rfl
end Aut

/-- Transports a Hom-associative dialgebra structure $H$ on $A$ along $e : A \simeq_R B$. -/
def transport (H : HomDialgebra R A) (e : A ≃ₗ[R] B) : HomDialgebra R B where
  leftMul := LinearMap.mk₂ R (fun x y ↦ e (H.leftMul (e.symm x) (e.symm y)))
    (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul])
    (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul])
  rightMul := LinearMap.mk₂ R (fun x y ↦ e (H.rightMul (e.symm x) (e.symm y)))
    (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul])
    (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul])
  homMap := e.toLinearMap.comp (H.homMap.comp e.symm.toLinearMap)
  left_left_homAssoc' _ _ _ := by
    dsimp; simp only [LinearEquiv.symm_apply_apply, H.left_left_homAssoc]
  left_right_homAssoc' _ _ _ := by
    dsimp; simp only [LinearEquiv.symm_apply_apply, H.left_right_homAssoc]
  right_left_homAssoc' _ _ _ := by
    dsimp; simp only [LinearEquiv.symm_apply_apply, H.right_left_homAssoc]
  left_right_right_homAssoc' _ _ _ := by
    dsimp; simp only [LinearEquiv.symm_apply_apply, H.left_right_right_homAssoc]
  right_right_homAssoc' _ _ _ := by
    dsimp; simp only [LinearEquiv.symm_apply_apply, H.right_right_homAssoc]

@[simp, grind =] theorem transport_leftMul_apply (H : HomDialgebra R A) (e : A ≃ₗ[R] B) (x y : B) :
    (H.transport e).leftMul x y = e (H.leftMul (e.symm x) (e.symm y)) := rfl

@[simp, grind =] theorem transport_rightMul_apply (H : HomDialgebra R A) (e : A ≃ₗ[R] B)
    (x y : B) : (H.transport e).rightMul x y = e (H.rightMul (e.symm x) (e.symm y)) := rfl

@[simp, grind =] theorem transport_homMap_apply (H : HomDialgebra R A) (e : A ≃ₗ[R] B) (x : B) :
    (H.transport e).homMap x = e (H.homMap (e.symm x)) := rfl

/-- Canonical Hom-dialgebra isomorphism $H \simeq H.\mathrm{transport}(e)$ along $e$. -/
def transportEquiv (H : HomDialgebra R A) (e : A ≃ₗ[R] B) :
    HomDialgebraEquiv H (H.transport e) where
  toLinearEquiv := e
  map_leftMul' _ _ := by dsimp; simp only [LinearEquiv.symm_apply_apply]
  map_rightMul' _ _ := by dsimp; simp only [LinearEquiv.symm_apply_apply]
  map_homMap' _ := by dsimp; simp only [LinearEquiv.symm_apply_apply]

@[simp, grind =] theorem transportEquiv_apply (H : HomDialgebra R A) (e : A ≃ₗ[R] B) (x : A) :
    H.transportEquiv e x = e x := rfl

@[simp, grind =] theorem transportEquiv_symm_apply (H : HomDialgebra R A) (e : A ≃ₗ[R] B) (y : B) :
    (H.transportEquiv e).symm y = e.symm y := rfl

/-- Transport along a linear equivalence preserves multiplicativity of Hom-dialgebras. -/
@[simp high, grind =] theorem isMultiplicative_transport_iff (H : HomDialgebra R A)
    (e : A ≃ₗ[R] B) : (H.transport e).IsMultiplicative ↔ H.IsMultiplicative :=
  (H.transportEquiv e).isMultiplicative_iff.symm

end HomDialgebra

namespace HomDialgebraEquiv

/-- Conjugates $\psi \in \mathrm{Aut}(H)$ along $e : A \simeq_R B$ to $e \circ \psi \circ e^{-1}$
in `Aut (H.transport e)`. -/
def conjTransport {H : HomDialgebra R A} (e : A ≃ₗ[R] B) (ψ : HomDialgebra.Aut H) :
    HomDialgebra.Aut (H.transport e) :=
  ((H.transportEquiv e).symm.trans ψ).trans (H.transportEquiv e)

@[simp, grind =] theorem conjTransport_apply {H : HomDialgebra R A} (e : A ≃ₗ[R] B)
    (ψ : HomDialgebra.Aut H) (x : B) : (ψ.conjTransport e) x = e (ψ (e.symm x)) := rfl

@[simp, grind =] theorem conjTransport_symm_apply {H : HomDialgebra R A} (e : A ≃ₗ[R] B)
    (ψ : HomDialgebra.Aut H) (x : B) : (ψ.conjTransport e).symm x = e (ψ.symm (e.symm x)) := rfl

end HomDialgebraEquiv

namespace HomDialgebra

/-- Canonical group isomorphism $\mathrm{Aut}(H) \simeq^* \mathrm{Aut}(H.\mathrm{transport}(e))$
given by conjugation $\psi \mapsto e \circ \psi \circ e^{-1}$. -/
def autConjMulEquiv (H : HomDialgebra R A) (e : A ≃ₗ[R] B) :
    Aut H ≃* Aut (H.transport e) where
  toFun := HomDialgebraEquiv.conjTransport e
  invFun φ := ((H.transportEquiv e).trans φ).trans (H.transportEquiv e).symm
  left_inv ψ := HomDialgebraEquiv.ext fun x ↦ by
    change e.symm (e (ψ (e.symm (e x)))) = ψ x; simp only [LinearEquiv.symm_apply_apply]
  right_inv φ := HomDialgebraEquiv.ext fun y ↦ by
    change e (e.symm (φ (e (e.symm y)))) = φ y; simp only [LinearEquiv.apply_symm_apply]
  map_mul' ψ₁ ψ₂ := HomDialgebraEquiv.ext fun y ↦ by
    change e (ψ₁ (ψ₂ (e.symm y))) = e (ψ₁ (e.symm (e (ψ₂ (e.symm y)))))
    simp only [LinearEquiv.symm_apply_apply]

@[simp, grind =] theorem autConjMulEquiv_apply (H : HomDialgebra R A) (e : A ≃ₗ[R] B)
    (ψ : Aut H) (y : B) : H.autConjMulEquiv e ψ y = e (ψ (e.symm y)) := rfl

@[simp, grind =] theorem autConjMulEquiv_symm_apply (H : HomDialgebra R A) (e : A ≃ₗ[R] B)
    (φ : Aut (H.transport e)) (x : A) :
    (H.autConjMulEquiv e).symm φ x = e.symm (φ (e x)) := rfl
end HomDialgebra
end HomDialgebraSemiring
/-! ### 4. Concrete realizations and negative counterexamples on $R \times R$ -/
namespace Prod
section ProjDialgebra
variable {R : Type*} [CommSemiring R]

/-- Loday's canonical non-associative projection dialgebra on $R \times R$, with
$(x_1, x_2) \dashv (y_1, y_2) = (x_1 y_1, x_2 y_1)$ and
$(x_1, x_2) \vdash (y_1, y_2) = (x_1 y_1, x_1 y_2)$. -/
def projDialgebra : Dialgebra R (R × R) where
  leftMul := LinearMap.mk₂ R (fun x y : R × R ↦ (x.1 * y.1, x.2 * y.1))
    (fun _ _ _ ↦ by ext <;> simp [add_mul]) (fun _ _ _ ↦ by ext <;> simp [mul_assoc])
    (fun _ _ _ ↦ by ext <;> simp [mul_add]) (fun _ _ _ ↦ by ext <;> simp [mul_left_comm])
  rightMul := LinearMap.mk₂ R (fun x y : R × R ↦ (x.1 * y.1, x.1 * y.2))
    (fun _ _ _ ↦ by ext <;> simp [add_mul]) (fun _ _ _ ↦ by ext <;> simp [mul_assoc])
    (fun _ _ _ ↦ by ext <;> simp [mul_add]) (fun _ _ _ ↦ by ext <;> simp [mul_left_comm])
  left_left_assoc' _ _ _ := Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  left_right_assoc' _ _ _ := Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  right_left_assoc' _ _ _ := Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  left_right_right_assoc' _ _ _ := Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  right_right_assoc' _ _ _ := Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _)

@[simp, grind =] theorem projDialgebra_leftMul_apply (x y : R × R) :
    (projDialgebra : Dialgebra R (R × R)).leftMul x y = (x.1 * y.1, x.2 * y.1) := rfl

@[simp, grind =] theorem projDialgebra_rightMul_apply (x y : R × R) :
    (projDialgebra : Dialgebra R (R × R)).rightMul x y = (x.1 * y.1, x.1 * y.2) := rfl

/-- The element $(1, 0) \in R \times R$ is a bar-unit of `Prod.projDialgebra`. -/
theorem isBarUnit_projDialgebra_one_zero :
    (projDialgebra : Dialgebra R (R × R)).IsBarUnit (1, 0) :=
  fun x ↦ ⟨Prod.ext (mul_one x.1) (mul_one x.2), Prod.ext (one_mul x.1) (one_mul x.2)⟩

/-- Over any nontrivial commutative semiring $R$, `Prod.projDialgebra` has `leftMul ≠ rightMul`. -/
theorem projDialgebra_leftMul_ne_rightMul [Nontrivial R] :
    (projDialgebra : Dialgebra R (R × R)).leftMul ≠
      (projDialgebra : Dialgebra R (R × R)).rightMul := by
  intro h
  have h2 := congrArg (fun m : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) ↦ (m (0, 1) (1, 0)).2) h
  simp only [projDialgebra_leftMul_apply, projDialgebra_rightMul_apply, mul_one, mul_zero] at h2
  exact one_ne_zero h2

/-- Coordinate-swapped bilinear multiplication $(x_2 y_2, x_1 y_1)$ on $R \times R$. -/
def swapMul : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
  LinearMap.mk₂ R (fun x y : R × R ↦ (x.2 * y.2, x.1 * y.1))
    (fun _ _ _ ↦ by ext <;> simp [add_mul]) (fun _ _ _ ↦ by ext <;> simp [mul_assoc])
    (fun _ _ _ ↦ by ext <;> simp [mul_add]) (fun _ _ _ ↦ by ext <;> simp [mul_left_comm])

@[simp, grind =] theorem swapMul_apply (x y : R × R) : swapMul x y = (x.2 * y.2, x.1 * y.1) := rfl

end ProjDialgebra

end Prod

section DialgebraCounterexample

variable {R : Type*} [CommSemiring R] [Nontrivial R]

/-- Over a nontrivial commutative semiring $R$, `Prod.swapMul` on $R \times R$ fails Loday's
associative dialgebra axioms. -/
theorem not_isDialgebraPair_swap_mul :
    ¬ IsDialgebraPair (Prod.swapMul : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R)) Prod.swapMul := by
  intro h
  have h1 := congrArg Prod.snd (h.1 (1, 0) (0, 1) (0, 1))
  simp only [Prod.swapMul_apply, mul_zero, mul_one] at h1
  exact zero_ne_one h1

end DialgebraCounterexample
