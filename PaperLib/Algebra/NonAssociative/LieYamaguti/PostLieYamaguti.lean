module

public import PaperLib.Algebra.NonAssociative.LieYamaguti.RelativeRotaBaxter

/-!
# Post-Lie–Yamaguti Algebras, Sub-Adjacent Algebras, and Relative Rota–Baxter Descent

This module defines post-Lie–Yamaguti algebras over an arbitrary commutative ring `R`, constructs
their sub-adjacent Lie–Yamaguti algebras and canonical weight-`1` relative Rota–Baxter identity
operators, and establishes the converse construction of a post-Lie–Yamaguti algebra and descent
Lie–Yamaguti algebra from any weight-`1` relative Rota–Baxter operator.

## Main declarations

- `LieYamaguti.PostAlgebra`, `LieYamaguti.PostAlgebra.starAssoc`, `LieYamaguti.PostAlgebra.postD`,
  `LieYamaguti.PostAlgebra.subBracket`, `LieYamaguti.PostAlgebra.subTriple`,
  `LieYamaguti.PostAlgebra.ofIsAbelian`, `LieYamaguti.PostAlgebra.ofPostLie`,
  `LieYamaguti.PostAlgebra.ofLieNegBracket`, `LieYamaguti.PostAlgebra.exists_centerless_nontrivial`,
  `LieYamaguti.PostAlgebra.trivial`: bundled post-Lie–Yamaguti algebras over `R`, associated
  multilinear operations, abelian-underlying and post-Lie constructors, and centerless witness.
- `LieYamaguti.PostHom`, `LieYamaguti.PostEquiv`: homomorphisms and equivalences preserving all
  four operations, with full `FunLike`/`LinearMapClass`/`EquivLike`/`LinearEquivClass`,
  extensionality, identity/reflexivity, composition/transitivity, and inversion APIs.
- `LieYamaguti.PostAlgebra.subAdjacent`, `LieYamaguti.PostAlgebra.subAdjacentAction`,
  `LieYamaguti.PostAlgebra.isRelativeRotaBaxterOp_id`,
  `LieYamaguti.PostHom.toSubAdjacentHom`, `LieYamaguti.PostEquiv.toSubAdjacentEquiv`:
  sub-adjacent Lie–Yamaguti algebra, canonical action, weight-`1` relative Rota–Baxter property of
  the identity map, and functoriality.
- `LieYamaguti.Action.rboPostAlgebra`, `LieYamaguti.Action.descentAlgebra`,
  `LieYamaguti.Action.descentHom`, `LieYamaguti.PostAlgebra.rboPostAlgebra_subAdjacentAction_id`,
  `LieYamaguti.RBOHom.toPostHom`, `LieYamaguti.RBOHom.toDescentHom`,
  `LieYamaguti.RBOHom.descentHom_comp_toDescentHom`, `LieYamaguti.RBOEquiv.toPostEquiv`,
  `LieYamaguti.RBOEquiv.toDescentEquiv`: post-Lie–Yamaguti and descent Lie–Yamaguti algebras of a
  weight-`1` relative Rota–Baxter operator, exact round-trip recovery, intertwining homomorphism
  into `G`, and functoriality.
-/

public section

universe u v w w₁

namespace LieYamaguti

/-! ### 1. Post-Lie–Yamaguti algebras -/

/-- A *post-Lie–Yamaguti algebra* over a commutative ring `R` is a bundled Lie–Yamaguti algebra
`(A, bracket, triple)` equipped with an `R`-bilinear binary product `postMul` and an `R`-trilinear
ternary product `postTriple` satisfying compatibility laws `(PLY1)`–`(PLY5)`, derivation and
ternary compatibility `(PLY6)`–`(PLY7)` for `postMul` (matching standard post-Lie algebras when
`triple = 0` and `postTriple = 0`), and center/annihilation laws `(PLY8)` for `postTriple`. -/
@[ext]
structure PostAlgebra (R : Type u) (A : Type v) [CommRing R] [AddCommGroup A] [Module R A]
    extends Algebra R A where
  /-- Additional `R`-bilinear binary product `x * y`. -/
  postMul : A →ₗ[R] A →ₗ[R] A
  /-- Additional `R`-trilinear ternary product `{x, y, z}`. -/
  postTriple : A →ₗ[R] A →ₗ[R] A →ₗ[R] A
  /-- Axiom `(PLY1)`: middle-slot sub-adjacent binary bracket identity for `postTriple`. -/
  postTriple_subBracket_mid' : ∀ x y z w : A,
    postTriple z (postMul x y - postMul y x + bracket x y) w =
      postTriple (postMul y z) x w - postTriple (postMul x z) y w
  /-- Axiom `(PLY2)`: right-slot sub-adjacent binary bracket identity for `postTriple`. -/
  postTriple_subBracket_right' : ∀ x y z w : A,
    postTriple x y (postMul z w - postMul w z + bracket z w) =
      postMul z (postTriple x y w) - postMul w (postTriple x y z)
  /-- Axiom `(PLY3)`: commutator law for `postMul` on the sub-adjacent ternary bracket. -/
  subTriple_postMul' : ∀ x y z w : A,
    let d := fun u ↦ postTriple u y x - postTriple u x y +
      (postMul (postMul y x) u - postMul y (postMul x u)) -
      (postMul (postMul x y) u - postMul x (postMul y u)) - postMul (bracket x y) u
    postMul (d z + postTriple x y z - postTriple y x z + triple x y z) w =
      d (postMul z w) - postMul z (d w)
  /-- Axiom `(PLY4)`: right-slot sub-adjacent ternary bracket identity for `postTriple`. -/
  postTriple_subTriple_right' : ∀ x y z w t : A,
    let d := fun u ↦ postTriple u w z - postTriple u z w +
      (postMul (postMul w z) u - postMul w (postMul z u)) -
      (postMul (postMul z w) u - postMul z (postMul w u)) - postMul (bracket z w) u
    postTriple x y (d t + postTriple z w t - postTriple w z t + triple z w t) =
      postTriple (postTriple x y z) w t - postTriple (postTriple x y w) z t + d (postTriple x y t)
  /-- Axiom `(PLY5)`: derivation law of `postD` over `postTriple`. -/
  postD_postTriple' : ∀ x y z w t : A,
    let d := fun u ↦ postTriple u y x - postTriple u x y +
      (postMul (postMul y x) u - postMul y (postMul x u)) -
      (postMul (postMul x y) u - postMul x (postMul y u)) - postMul (bracket x y) u
    let st := fun u ↦ d u + postTriple x y u - postTriple y x u + triple x y u
    d (postTriple z w t) =
      postTriple (d z) w t + postTriple z (st w) t + postTriple z w (st t)
  /-- Axiom `(PLY6)`: `postMul x` is a derivation of the underlying binary bracket `bracket`. -/
  postMul_bracket' : ∀ x y z : A,
    postMul x (bracket y z) = bracket (postMul x y) z + bracket y (postMul x z)
  /-- Axiom `(PLY7a)`: left-slot ternary skew-compatibility for `postMul x` on `triple`. -/
  triple_postMul_left_add' : ∀ x y z w : A,
    triple (postMul x y) z w + triple y (postMul x z) w = 0
  /-- Axiom `(PLY7b)`: right-slot commutation of `postMul x` with `triple`. -/
  postMul_triple' : ∀ x y z w : A,
    postMul x (triple y z w) = triple y z (postMul x w)
  /-- Axiom `(PLY8a)`: every product `postTriple x y z` lies in `toAlgebra.center`. -/
  postTriple_mem_center' : ∀ x y z : A, postTriple x y z ∈ toAlgebra.center
  /-- Axiom `(PLY8b)`: `postTriple` annihilates underlying binary brackets in the first slot. -/
  postTriple_bracket_left' : ∀ x y z w : A, postTriple (bracket x y) z w = 0
  /-- Axiom `(PLY8c)`: `postTriple` annihilates underlying ternary brackets in the first slot. -/
  postTriple_triple_left' : ∀ x y z w t : A, postTriple (triple x y z) w t = 0

namespace PostAlgebra

section BasicLaws

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

/-- Associator `(x * y) * z - x * (y * z)` of `P.postMul`, bundled as an `R`-trilinear map. -/
def starAssoc (P : PostAlgebra R A) : A →ₗ[R] A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R
    (fun x y ↦
      { toFun := fun z ↦ P.postMul (P.postMul x y) z - P.postMul x (P.postMul y z)
        map_add' := fun _ _ ↦ by simp only [map_add]; abel
        map_smul' := fun _ _ ↦ by simp only [map_smul, RingHom.id_apply, smul_sub] })
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp; abel)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [smul_sub])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp; abel)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [smul_sub])

/-- Evaluation formula for the associator `P.starAssoc`. -/
@[grind =] theorem starAssoc_apply (P : PostAlgebra R A) (x y z : A) :
    P.starAssoc x y z = P.postMul (P.postMul x y) z - P.postMul x (P.postMul y z) := by rfl

/-- Derived `R`-bilinear endomorphism
`D(x, y) z = {z, y, x} - {z, x, y} + (y, x, z)_* - (x, y, z)_* - [x, y] * z`. -/
def postD (P : PostAlgebra R A) : A →ₗ[R] A →ₗ[R] Module.End R A :=
  LinearMap.mk₂ R
    (fun x y ↦
      { toFun := fun z ↦
          P.postTriple z y x - P.postTriple z x y + P.starAssoc y x z - P.starAssoc x y z -
            P.postMul (P.bracket x y) z
        map_add' := fun _ _ ↦ by simp; abel
        map_smul' := fun _ _ ↦ by simp [smul_add, smul_sub] })
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp; abel)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [smul_add, smul_sub])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp; abel)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [smul_add, smul_sub])

/-- Evaluation formula for the derived operator `P.postD`. -/
@[grind =] theorem postD_apply (P : PostAlgebra R A) (x y z : A) :
    P.postD x y z =
      P.postTriple z y x - P.postTriple z x y + P.starAssoc y x z - P.starAssoc x y z -
        P.postMul (P.bracket x y) z := by rfl

/-- Sub-adjacent binary bracket `[x, y]_C = x * y - y * x + [x, y]`, as an `R`-bilinear map. -/
def subBracket (P : PostAlgebra R A) : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun x y ↦ P.postMul x y - P.postMul y x + P.bracket x y)
    (fun _ _ _ ↦ by simp; abel) (fun _ _ _ ↦ by simp [smul_add, smul_sub])
    (fun _ _ _ ↦ by simp; abel) (fun _ _ _ ↦ by simp [smul_add, smul_sub])

/-- Evaluation formula for the sub-adjacent binary bracket `P.subBracket`. -/
@[grind =] theorem subBracket_apply (P : PostAlgebra R A) (x y : A) :
    P.subBracket x y = P.postMul x y - P.postMul y x + P.bracket x y := by rfl

/-- Sub-adjacent ternary bracket `{x, y, z}_C = D(x, y) z + {x, y, z} - {y, x, z} + ⟪x, y, z⟫`,
as an `R`-trilinear map. -/
def subTriple (P : PostAlgebra R A) : A →ₗ[R] A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R
    (fun x y ↦
      { toFun := fun z ↦
          P.postD x y z + P.postTriple x y z - P.postTriple y x z + P.triple x y z
        map_add' := fun _ _ ↦ by simp; abel
        map_smul' := fun _ _ ↦ by simp [smul_add, smul_sub] })
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp; abel)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [smul_add, smul_sub])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp; abel)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [smul_add, smul_sub])

/-- Evaluation formula for the sub-adjacent ternary bracket `P.subTriple`. -/
@[grind =] theorem subTriple_apply (P : PostAlgebra R A) (x y z : A) :
    P.subTriple x y z =
      P.postD x y z + P.postTriple x y z - P.postTriple y x z + P.triple x y z := by rfl

/-- Right ternary operator `R(x, y) z = {z, x, y}`, as an `R`-bilinear map into `Module.End R A`. -/
def postRightTriple (P : PostAlgebra R A) : A →ₗ[R] A →ₗ[R] Module.End R A :=
  LinearMap.mk₂ R
    (fun x y ↦
      { toFun := fun z ↦ P.postTriple z x y
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp })
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp) (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp) (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp)

/-- Evaluation formula for `P.postRightTriple`. -/
@[simp, grind =] theorem postRightTriple_apply (P : PostAlgebra R A) (x y z : A) :
    P.postRightTriple x y z = P.postTriple z x y := by rfl

/-- Axiom `(PLY1)` in a post-Lie–Yamaguti algebra. -/
theorem postTriple_subBracket_mid (P : PostAlgebra R A) (x y z w : A) :
    P.postTriple z (P.subBracket x y) w =
      P.postTriple (P.postMul y z) x w - P.postTriple (P.postMul x z) y w :=
  P.postTriple_subBracket_mid' x y z w

/-- Axiom `(PLY2)` in a post-Lie–Yamaguti algebra. -/
theorem postTriple_subBracket_right (P : PostAlgebra R A) (x y z w : A) :
    P.postTriple x y (P.subBracket z w) =
      P.postMul z (P.postTriple x y w) - P.postMul w (P.postTriple x y z) :=
  P.postTriple_subBracket_right' x y z w

/-- Axiom `(PLY3)` in a post-Lie–Yamaguti algebra. -/
theorem subTriple_postMul (P : PostAlgebra R A) (x y z w : A) :
    P.postMul (P.subTriple x y z) w = P.postD x y (P.postMul z w) - P.postMul z (P.postD x y w) :=
  P.subTriple_postMul' x y z w

/-- Axiom `(PLY4)` in a post-Lie–Yamaguti algebra. -/
theorem postTriple_subTriple_right (P : PostAlgebra R A) (x y z w t : A) :
    P.postTriple x y (P.subTriple z w t) =
      P.postTriple (P.postTriple x y z) w t - P.postTriple (P.postTriple x y w) z t +
        P.postD z w (P.postTriple x y t) :=
  P.postTriple_subTriple_right' x y z w t

/-- Axiom `(PLY5)` in a post-Lie–Yamaguti algebra. -/
theorem postD_postTriple (P : PostAlgebra R A) (x y z w t : A) :
    P.postD x y (P.postTriple z w t) =
      P.postTriple (P.postD x y z) w t + P.postTriple z (P.subTriple x y w) t +
        P.postTriple z w (P.subTriple x y t) :=
  P.postD_postTriple' x y z w t

/-- Axiom `(PLY6)`: `P.postMul x` is a derivation of `P.bracket`. -/
theorem postMul_bracket (P : PostAlgebra R A) (x y z : A) :
    P.postMul x (P.bracket y z) = P.bracket (P.postMul x y) z + P.bracket y (P.postMul x z) :=
  P.postMul_bracket' x y z
/-- Axiom `(PLY7a)`: left-slot ternary skew-compatibility for `P.postMul x` on `P.triple`. -/
theorem triple_postMul_left_add (P : PostAlgebra R A) (x y z w : A) :
    P.triple (P.postMul x y) z w + P.triple y (P.postMul x z) w = 0 :=
  P.triple_postMul_left_add' x y z w
/-- Axiom `(PLY7b)`: right-slot commutation of `P.postMul x` with `P.triple`. -/
theorem postMul_triple (P : PostAlgebra R A) (x y z w : A) :
    P.postMul x (P.triple y z w) = P.triple y z (P.postMul x w) :=
  P.postMul_triple' x y z w
/-- `P.postMul x` is a derivation of `P.triple`. -/
theorem postMul_triple_deriv (P : PostAlgebra R A) (x y z w : A) :
    P.postMul x (P.triple y z w) =
      P.triple (P.postMul x y) z w + P.triple y (P.postMul x z) w +
        P.triple y z (P.postMul x w) := by
  rw [P.triple_postMul_left_add x y z w, zero_add, P.postMul_triple x y z w]

/-- Axiom `(PLY8a)`: `P.postTriple x y z` belongs to `P.toAlgebra.center`. -/
theorem postTriple_mem_center (P : PostAlgebra R A) (x y z : A) :
    P.postTriple x y z ∈ P.toAlgebra.center := P.postTriple_mem_center' x y z
/-- Axiom `(PLY8b)`: `P.postTriple` annihilates underlying binary brackets in the first slot. -/
@[simp] theorem postTriple_bracket_left (P : PostAlgebra R A) (x y z w : A) :
    P.postTriple (P.bracket x y) z w = 0 := P.postTriple_bracket_left' x y z w
/-- Axiom `(PLY8c)`: `P.postTriple` annihilates underlying ternary brackets in the first slot. -/
@[simp] theorem postTriple_triple_left (P : PostAlgebra R A) (x y z w t : A) :
    P.postTriple (P.triple x y z) w t = 0 := P.postTriple_triple_left' x y z w t

/-- Left binary bracket annihilation by `P.postTriple x y z`. -/
@[simp] theorem bracket_postTriple_left (P : PostAlgebra R A) (x y z w : A) :
    P.bracket (P.postTriple x y z) w = 0 :=
  P.toAlgebra.bracket_eq_zero_of_mem_center (P.postTriple_mem_center x y z) w
/-- Right binary bracket annihilation by `P.postTriple x y z`. -/
@[simp] theorem bracket_postTriple_right (P : PostAlgebra R A) (x y z w : A) :
    P.bracket w (P.postTriple x y z) = 0 :=
  P.toAlgebra.bracket_eq_zero_right_of_mem_center (P.postTriple_mem_center x y z) w
/-- Left ternary bracket annihilation by `P.postTriple x y z`. -/
@[simp] theorem triple_postTriple_left (P : PostAlgebra R A) (x y z w t : A) :
    P.triple (P.postTriple x y z) w t = 0 :=
  P.toAlgebra.triple_eq_zero_left_of_mem_center (P.postTriple_mem_center x y z) w t
/-- Middle ternary bracket annihilation by `P.postTriple x y z`. -/
@[simp] theorem triple_postTriple_mid (P : PostAlgebra R A) (x y z w t : A) :
    P.triple w (P.postTriple x y z) t = 0 :=
  P.toAlgebra.triple_eq_zero_mid_of_mem_center (P.postTriple_mem_center x y z) w t
/-- Right ternary bracket annihilation by `P.postTriple x y z`. -/
@[simp] theorem triple_postTriple_right (P : PostAlgebra R A) (x y z w t : A) :
    P.triple w t (P.postTriple x y z) = 0 :=
  P.toAlgebra.triple_eq_zero_right_of_mem_center (P.postTriple_mem_center x y z) w t

/-- `P.postD x y` is a derivation of `P.bracket`. -/
theorem postD_bracket (P : PostAlgebra R A) (x y z w : A) :
    P.postD x y (P.bracket z w) =
      P.bracket (P.postD x y z) w + P.bracket z (P.postD x y w) := by
  simp only [P.postD_apply, P.starAssoc_apply, P.postTriple_bracket_left, P.postMul_bracket,
    map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
    P.bracket_postTriple_left, P.bracket_postTriple_right]
  abel

/-- Left-slot ternary skew-compatibility for `P.postD x y` on `P.triple`. -/
theorem triple_postD_left_add (P : PostAlgebra R A) (x y z w t : A) :
    P.triple (P.postD x y z) w t + P.triple z (P.postD x y w) t = 0 := by
  have hxy : P.triple (P.postMul x (P.postMul y z)) w t =
      P.triple z (P.postMul y (P.postMul x w)) t := by
    have h1 := P.triple_postMul_left_add x (P.postMul y z) w t
    have h2 := P.triple_postMul_left_add y z (P.postMul x w) t
    apply eq_of_sub_eq_zero; convert sub_eq_zero.mpr (h1.trans h2.symm) using 1; abel
  have hyx : P.triple (P.postMul y (P.postMul x z)) w t =
      P.triple z (P.postMul x (P.postMul y w)) t := by
    have h1 := P.triple_postMul_left_add y (P.postMul x z) w t
    have h2 := P.triple_postMul_left_add x z (P.postMul y w) t
    apply eq_of_sub_eq_zero; convert sub_eq_zero.mpr (h1.trans h2.symm) using 1; abel
  have h1 := P.triple_postMul_left_add (P.postMul y x) z w t
  have h2 := P.triple_postMul_left_add (P.postMul x y) z w t
  have h3 := P.triple_postMul_left_add (P.bracket x y) z w t
  simp only [P.postD_apply, P.starAssoc_apply, map_add, map_sub, LinearMap.add_apply,
    LinearMap.sub_apply, P.triple_postTriple_left, P.triple_postTriple_mid, hxy, hyx]
  have hsum :
      (P.triple (P.postMul (P.postMul y x) z) w t + P.triple z (P.postMul (P.postMul y x) w) t) -
      (P.triple (P.postMul (P.postMul x y) z) w t + P.triple z (P.postMul (P.postMul x y) w) t) -
      (P.triple (P.postMul (P.bracket x y) z) w t + P.triple z (P.postMul (P.bracket x y) w) t) =
      0 := by rw [h1, h2, h3, sub_self, sub_self]
  apply eq_of_sub_eq_zero; convert hsum using 1; abel

/-- Right-slot commutation of `P.postD x y` with `P.triple`. -/
theorem postD_triple (P : PostAlgebra R A) (x y z w t : A) :
    P.postD x y (P.triple z w t) = P.triple z w (P.postD x y t) := by
  simp only [P.postD_apply, P.starAssoc_apply, P.postTriple_triple_left, P.postMul_triple,
    map_add, map_sub, P.triple_postTriple_right]

/-- `P.postD x y` is a derivation of `P.triple`. -/
theorem postD_triple_deriv (P : PostAlgebra R A) (x y z w t : A) :
    P.postD x y (P.triple z w t) =
      P.triple (P.postD x y z) w t + P.triple z (P.postD x y w) t +
        P.triple z w (P.postD x y t) := by
  rw [P.triple_postD_left_add x y z w t, zero_add, P.postD_triple x y z w t]

/-! #### Skew-symmetry and sub-adjacent Lie–Yamaguti identities -/

/-- Skew-symmetry of `P.postD` in its first two arguments. -/
theorem postD_skew (P : PostAlgebra R A) (x y z : A) : P.postD x y z = -P.postD y x z := by
  simp only [P.postD_apply, P.bracket_skew x y, map_neg, LinearMap.neg_apply]; abel

/-- Reformulation of `P.postD` in terms of `P.subBracket`, matching `D_{L,R}(x, y) z`. -/
theorem postD_eq_subBracket (P : PostAlgebra R A) (x y z : A) :
    P.postD x y z =
      P.postTriple z y x - P.postTriple z x y + P.postMul x (P.postMul y z) -
        P.postMul y (P.postMul x z) - P.postMul (P.subBracket x y) z := by
  simp only [P.postD_apply, P.starAssoc_apply, P.subBracket_apply, map_add, map_sub,
    LinearMap.add_apply, LinearMap.sub_apply]; abel

/-- Skew-symmetry of the sub-adjacent binary bracket `P.subBracket`. -/
theorem subBracket_skew (P : PostAlgebra R A) (x y : A) :
    P.subBracket x y = -P.subBracket y x := by
  simp only [P.subBracket_apply, P.bracket_skew x y]; abel

/-- Left skew-symmetry of the sub-adjacent ternary bracket `P.subTriple`. -/
theorem subTriple_skew_left (P : PostAlgebra R A) (x y z : A) :
    P.subTriple x y z = -P.subTriple y x z := by
  simp only [P.subTriple_apply, P.postD_skew x y z, P.triple_skew_left x y z]; abel

/-- Sub-adjacent Lie–Yamaguti identity `(LY1)` on a post-Lie–Yamaguti algebra. -/
theorem subBracket_jacobi_add_subTriple (P : PostAlgebra R A) (x y z : A) :
    P.subBracket (P.subBracket x y) z + P.subBracket (P.subBracket y z) x +
      P.subBracket (P.subBracket z x) y +
      (P.subTriple x y z + P.subTriple y z x + P.subTriple z x y) = 0 := by
  have expand_sb : ∀ a b c : A, P.subBracket (P.subBracket a b) c + P.subTriple a b c =
      (P.postMul a (P.postMul b c) - P.postMul b (P.postMul a c) -
        P.postMul c (P.postMul a b) + P.postMul c (P.postMul b a)) +
      (P.postTriple c b a - P.postTriple c a b + P.postTriple a b c - P.postTriple b a c) +
      (P.bracket (P.postMul a b) c - P.bracket (P.postMul b a) c -
        P.bracket (P.postMul c a) b + P.bracket (P.postMul c b) a) +
      P.bracket (P.bracket a b) c + P.triple a b c := fun a b c ↦ by
    simp only [P.subBracket_apply, P.subTriple_apply, P.postD_apply, P.starAssoc_apply,
      map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, P.postMul_bracket,
      P.bracket_skew a (P.postMul c b)]
    abel
  have hsum : (P.subBracket (P.subBracket x y) z + P.subTriple x y z) +
      (P.subBracket (P.subBracket y z) x + P.subTriple y z x) +
      (P.subBracket (P.subBracket z x) y + P.subTriple z x y) =
      P.bracket (P.bracket x y) z + P.bracket (P.bracket y z) x + P.bracket (P.bracket z x) y +
        (P.triple x y z + P.triple y z x + P.triple z x y) := by
    rw [expand_sb x y z, expand_sb y z x, expand_sb z x y]; abel
  rw [P.jacobi_add_triple x y z] at hsum
  apply eq_of_sub_eq_zero; convert hsum using 1; abel

/-- Cyclic identity `postD [x, y]_C z w + postD [y, z]_C x w + postD [z, x]_C y w = 0`. -/
theorem postD_subBracket_cyclic (P : PostAlgebra R A) (x y z w : A) :
    P.postD (P.subBracket x y) z w + P.postD (P.subBracket y z) x w +
      P.postD (P.subBracket z x) y w = 0 := by
  have hpm : ∀ a b u : A, P.postMul (P.subBracket a b) u = P.postTriple u b a - P.postTriple u a b +
      P.postMul a (P.postMul b u) - P.postMul b (P.postMul a u) - P.postD a b u := fun a b u ↦ by
    apply eq_of_sub_eq_zero; convert sub_eq_zero.mpr (P.postD_eq_subBracket a b u) using 1; abel
  have hrd : ∀ a b c : A, P.postD a b (P.postMul c w) =
      P.postMul (P.subTriple a b c) w + P.postMul c (P.postD a b w) := fun a b c ↦ by
    apply eq_of_sub_eq_zero
    convert neg_eq_zero.mpr (sub_eq_zero.mpr (P.subTriple_postMul a b c w)) using 1; abel
  have hexp : ∀ a b c : A, P.postD (P.subBracket a b) c w =
      P.postMul a (P.postTriple w c b) - P.postMul b (P.postTriple w c a) -
        P.postTriple (P.postMul b w) a c + P.postTriple (P.postMul a w) b c +
        P.postTriple (P.postMul c w) b a - P.postTriple (P.postMul c w) a b +
        P.postMul a (P.postMul b (P.postMul c w)) - P.postMul b (P.postMul a (P.postMul c w)) -
        P.postMul c (P.postTriple w b a) + P.postMul c (P.postTriple w a b) -
        P.postMul c (P.postMul a (P.postMul b w)) + P.postMul c (P.postMul b (P.postMul a w)) -
        P.postMul (P.subBracket (P.subBracket a b) c) w - P.postMul (P.subTriple a b c) w :=
    fun a b c ↦ by
      rw [P.postD_eq_subBracket (P.subBracket a b) c w, P.postTriple_subBracket_right w c a b,
        P.postTriple_subBracket_mid a b w c, hpm a b (P.postMul c w), hpm a b w, hrd a b c]
      simp only [map_sub, map_add]; abel
  have hl1 := congrArg (fun u ↦ P.postMul u w) (P.subBracket_jacobi_add_subTriple x y z)
  simp only [map_add, map_zero, LinearMap.add_apply, LinearMap.zero_apply] at hl1
  rw [hexp x y z, hexp y z x, hexp z x y]
  apply eq_of_sub_eq_zero; convert neg_eq_zero.mpr hl1 using 1; abel

/-- Sub-adjacent Lie–Yamaguti identity `(LY2)` on a post-Lie–Yamaguti algebra. -/
theorem subTriple_subBracket_cycle (P : PostAlgebra R A) (x y z w : A) :
    P.subTriple (P.subBracket x y) z w + P.subTriple (P.subBracket y z) x w +
      P.subTriple (P.subBracket z x) y w = 0 := by
  have hp1 : ∀ a b c : A, P.postTriple (P.subBracket a b) c w =
      P.postTriple (P.postMul a b) c w - P.postTriple (P.postMul b a) c w := fun _ _ _ ↦ by
    simp [P.subBracket_apply]
  have hp2 : ∀ a b c : A, P.triple (P.subBracket a b) c w =
      P.triple (P.postMul a b) c w - P.triple (P.postMul b a) c w +
        P.triple (P.bracket a b) c w := fun _ _ _ ↦ by
    simp [P.subBracket_apply]
  have ht1 : P.triple (P.postMul x y) z w = -P.triple y (P.postMul x z) w :=
    eq_neg_of_add_eq_zero_left (P.triple_postMul_left_add x y z w)
  have ht2 : P.triple (P.postMul y z) x w = -P.triple z (P.postMul y x) w :=
    eq_neg_of_add_eq_zero_left (P.triple_postMul_left_add y z x w)
  have ht3 : P.triple (P.postMul z x) y w = -P.triple x (P.postMul z y) w :=
    eq_neg_of_add_eq_zero_left (P.triple_postMul_left_add z x y w)
  simp only [P.subTriple_apply, hp1, P.postTriple_subBracket_mid, hp2]
  have hd : P.postD (P.subBracket x y) z w =
      -P.postD (P.subBracket y z) x w - P.postD (P.subBracket z x) y w := by
    apply eq_of_sub_eq_zero; convert P.postD_subBracket_cyclic x y z w using 1; abel
  rw [hd, ht1, ht2, ht3, P.triple_skew_left (P.postMul x z) y w,
    P.triple_skew_left (P.postMul y x) z w, P.triple_skew_left (P.postMul z y) x w]
  convert P.triple_bracket_cycle x y z w using 1; abel

/-- Sub-adjacent Lie–Yamaguti identity `(LY3)` on a post-Lie–Yamaguti algebra. -/
theorem subTriple_subBracket_right (P : PostAlgebra R A) (x y z w : A) :
    P.subTriple x y (P.subBracket z w) =
      P.subBracket (P.subTriple x y z) w + P.subBracket z (P.subTriple x y w) := by
  have hd : ∀ a b : A, P.postD x y (P.postMul a b) =
      P.postMul (P.subTriple x y a) b + P.postMul a (P.postD x y b) := fun a b ↦ by
    apply eq_of_sub_eq_zero
    convert neg_eq_zero.mpr (sub_eq_zero.mpr (P.subTriple_postMul x y a b)) using 1; abel
  have hdzw : P.postD x y (P.subBracket z w) =
      P.postD x y (P.postMul z w) - P.postD x y (P.postMul w z) +
        P.bracket (P.postD x y z) w + P.bracket z (P.postD x y w) := by
    rw [P.subBracket_apply z w, map_add, map_sub, P.postD_bracket]; abel
  have hly : P.triple x y (P.subBracket z w) =
      P.postMul z (P.triple x y w) - P.postMul w (P.triple x y z) +
        P.bracket (P.triple x y z) w + P.bracket z (P.triple x y w) := by
    rw [P.subBracket_apply z w, map_add, map_sub, ← P.postMul_triple z x y w,
      ← P.postMul_triple w x y z, P.triple_bracket_right]; abel
  have hpm_st : ∀ u a b c : A, P.postMul u (P.subTriple a b c) =
      P.postMul u (P.postD a b c) + P.postMul u (P.postTriple a b c) -
        P.postMul u (P.postTriple b a c) + P.postMul u (P.triple a b c) := fun _ _ _ _ ↦ by
    simp [P.subTriple_apply]
  have hbr1 : P.bracket (P.subTriple x y z) w =
      P.bracket (P.postD x y z) w + P.bracket (P.triple x y z) w := by
    simp [P.subTriple_apply]
  have hbr2 : P.bracket z (P.subTriple x y w) =
      P.bracket z (P.postD x y w) + P.bracket z (P.triple x y w) := by
    simp [P.subTriple_apply]
  rw [P.subTriple_apply x y (P.subBracket z w), P.postTriple_subBracket_right x y z w,
    P.postTriple_subBracket_right y x z w, hly, hdzw, hd z w, hd w z,
    P.subBracket_apply (P.subTriple x y z) w, P.subBracket_apply z (P.subTriple x y w),
    hpm_st w x y z, hpm_st z x y w, hbr1, hbr2]
  abel

/-- Commutator law `postD {x, y, z}_C w t + postD z {x, y, w}_C t = [postD x y, postD z w] t`. -/
theorem postD_subTriple_add (P : PostAlgebra R A) (x y z w t : A) :
    P.postD (P.subTriple x y z) w t + P.postD z (P.subTriple x y w) t =
      P.postD x y (P.postD z w t) - P.postD z w (P.postD x y t) := by
  have hm : ∀ a b : A, P.postTriple t a (P.subTriple x y b) + P.postTriple t (P.subTriple x y a) b =
      P.postD x y (P.postTriple t a b) - P.postTriple (P.postD x y t) a b := fun a b ↦ by
    apply eq_of_sub_eq_zero
    convert neg_eq_zero.mpr (sub_eq_zero.mpr (P.postD_postTriple x y t a b)) using 1; abel
  have hm1 := eq_sub_of_add_eq' (hm z w)
  have hm2 := eq_sub_of_add_eq (hm w z)
  have r1 := P.subTriple_postMul x y z (P.postMul w t)
  have r2 : P.postMul w (P.postMul (P.subTriple x y z) t) =
      P.postMul w (P.postD x y (P.postMul z t)) - P.postMul w (P.postMul z (P.postD x y t)) := by
    rw [P.subTriple_postMul x y z t, map_sub]
  have r3 := P.subTriple_postMul x y w (P.postMul z t)
  have r4 : P.postMul z (P.postMul (P.subTriple x y w) t) =
      P.postMul z (P.postD x y (P.postMul w t)) - P.postMul z (P.postMul w (P.postD x y t)) := by
    rw [P.subTriple_postMul x y w t, map_sub]
  have hr5 : P.postMul (P.subBracket (P.subTriple x y z) w) t =
      P.postD x y (P.postMul (P.subBracket z w) t) - P.postMul (P.subBracket z w) (P.postD x y t) -
        P.postMul (P.subBracket z (P.subTriple x y w)) t := eq_sub_of_add_eq <| by
    rw [← LinearMap.add_apply, ← map_add, ← P.subTriple_subBracket_right x y z w,
      P.subTriple_postMul x y (P.subBracket z w) t]
  rw [P.postD_eq_subBracket (P.subTriple x y z) w t, P.postD_eq_subBracket z (P.subTriple x y w) t,
    P.postD_eq_subBracket z w t, P.postD_eq_subBracket z w (P.postD x y t)]
  simp only [map_sub, map_add]
  rw [hm1, hm2, r1, r2, r3, r4, hr5]; abel

/-- Sub-adjacent Lie–Yamaguti identity `(LY4)` on a post-Lie–Yamaguti algebra. -/
theorem subTriple_subTriple (P : PostAlgebra R A) (x y z w t : A) :
    P.subTriple x y (P.subTriple z w t) =
      P.subTriple (P.subTriple x y z) w t + P.subTriple z (P.subTriple x y w) t +
        P.subTriple z w (P.subTriple x y t) := by
  have hd' := eq_sub_of_add_eq (P.postD_subTriple_add x y z w t)
  have htD : P.triple (P.postD x y z) w t = -P.triple z (P.postD x y w) t :=
    eq_neg_of_add_eq_zero_left (P.triple_postD_left_add x y z w t)
  have hdst : ∀ p q a b c : A, P.postD p q (P.subTriple a b c) =
      P.postD p q (P.postD a b c) + P.postD p q (P.postTriple a b c) -
        P.postD p q (P.postTriple b a c) + P.triple a b (P.postD p q c) := fun p q a b c ↦ by
    rw [P.subTriple_apply a b c, map_add, map_sub, map_add, P.postD_triple]
  have hpt_st : ∀ a b c u v : A, P.postTriple (P.subTriple a b c) u v =
      P.postTriple (P.postD a b c) u v + P.postTriple (P.postTriple a b c) u v -
        P.postTriple (P.postTriple b a c) u v := fun _ _ _ _ _ ↦ by simp [P.subTriple_apply]
  have htr1 : P.triple (P.subTriple x y z) w t =
      P.triple (P.postD x y z) w t + P.triple (P.triple x y z) w t := by simp [P.subTriple_apply]
  have htr2 : P.triple z (P.subTriple x y w) t =
      P.triple z (P.postD x y w) t + P.triple z (P.triple x y w) t := by simp [P.subTriple_apply]
  have htr3 : ∀ a b c u v : A, P.triple u v (P.subTriple a b c) =
      P.triple u v (P.postD a b c) + P.triple u v (P.triple a b c) := fun _ _ _ _ _ ↦ by
    simp [P.subTriple_apply]
  rw [P.subTriple_apply x y (P.subTriple z w t), hdst x y z w t, P.postD_postTriple x y z w t,
    P.postD_postTriple x y w z t, P.postTriple_subTriple_right x y z w t,
    P.postTriple_subTriple_right y x z w t, htr3 z w t x y, P.triple_triple x y z w t,
    P.subTriple_apply (P.subTriple x y z) w t, P.subTriple_apply z (P.subTriple x y w) t,
    P.subTriple_apply z w (P.subTriple x y t), hdst z w x y t, hpt_st x y z w t, hpt_st x y w z t,
    htr1, htr2, htr3 x y t z w, hd', htD]
  abel

/-! #### Abelian-underlying, post-Lie, and trivial specializations -/

/-- When the underlying Lie–Yamaguti algebra is abelian, `P.postD` drops `- P.postMul [x, y] z`. -/
theorem postD_of_isAbelian (P : PostAlgebra R A) (hA : P.toAlgebra.IsAbelian) (x y z : A) :
    P.postD x y z =
      P.postTriple z y x - P.postTriple z x y + P.starAssoc y x z - P.starAssoc x y z := by
  rw [P.postD_apply, hA.bracket_eq_zero x y, map_zero, LinearMap.zero_apply, sub_zero]
/-- When the underlying algebra is abelian, `P.subBracket` is the commutator of `P.postMul`. -/
theorem subBracket_of_isAbelian (P : PostAlgebra R A) (hA : P.toAlgebra.IsAbelian) (x y : A) :
    P.subBracket x y = P.postMul x y - P.postMul y x := by
  rw [P.subBracket_apply, hA.bracket_eq_zero x y, add_zero]
/-- When the underlying algebra is abelian, `P.subTriple` drops `P.triple x y z`. -/
theorem subTriple_of_isAbelian (P : PostAlgebra R A) (hA : P.toAlgebra.IsAbelian) (x y z : A) :
    P.subTriple x y z = P.postD x y z + P.postTriple x y z - P.postTriple y x z := by
  rw [P.subTriple_apply, hA.triple_eq_zero x y z, add_zero]

/-- Constructor for a post-Lie–Yamaguti algebra whose underlying Lie–Yamaguti algebra `LY` is
abelian: `(PLY6)`–`(PLY8)` hold automatically, leaving only `(PLY1)`–`(PLY5)`. -/
def ofIsAbelian {LY : Algebra R A} (hLY : LY.IsAbelian)
    (postMul : A →ₗ[R] A →ₗ[R] A) (postTriple : A →ₗ[R] A →ₗ[R] A →ₗ[R] A)
    (hply1 : ∀ x y z w : A,
      postTriple z (postMul x y - postMul y x) w =
        postTriple (postMul y z) x w - postTriple (postMul x z) y w)
    (hply2 : ∀ x y z w : A,
      postTriple x y (postMul z w - postMul w z) =
        postMul z (postTriple x y w) - postMul w (postTriple x y z))
    (hply3 : ∀ x y z w : A,
      let d := fun u ↦ postTriple u y x - postTriple u x y +
        (postMul (postMul y x) u - postMul y (postMul x u)) -
        (postMul (postMul x y) u - postMul x (postMul y u))
      postMul (d z + postTriple x y z - postTriple y x z) w = d (postMul z w) - postMul z (d w))
    (hply4 : ∀ x y z w t : A,
      let d := fun u ↦ postTriple u w z - postTriple u z w +
        (postMul (postMul w z) u - postMul w (postMul z u)) -
        (postMul (postMul z w) u - postMul z (postMul w u))
      postTriple x y (d t + postTriple z w t - postTriple w z t) =
        postTriple (postTriple x y z) w t - postTriple (postTriple x y w) z t +
          d (postTriple x y t))
    (hply5 : ∀ x y z w t : A,
      let d := fun u ↦ postTriple u y x - postTriple u x y +
        (postMul (postMul y x) u - postMul y (postMul x u)) -
        (postMul (postMul x y) u - postMul x (postMul y u))
      let st := fun u ↦ d u + postTriple x y u - postTriple y x u
      d (postTriple z w t) =
        postTriple (d z) w t + postTriple z (st w) t + postTriple z w (st t)) :
    PostAlgebra R A where
  toAlgebra := LY
  postMul := postMul
  postTriple := postTriple
  postTriple_subBracket_mid' x y z w := by
    rw [hLY.bracket_eq_zero x y, add_zero]; exact hply1 x y z w
  postTriple_subBracket_right' x y z w := by
    rw [hLY.bracket_eq_zero z w, add_zero]; exact hply2 x y z w
  subTriple_postMul' x y z w := by
    dsimp only
    simp only [hLY.bracket_eq_zero x y, hLY.triple_eq_zero x y z, map_zero, LinearMap.zero_apply,
      sub_zero, add_zero]
    exact hply3 x y z w
  postTriple_subTriple_right' x y z w t := by
    dsimp only
    simp only [hLY.bracket_eq_zero z w, hLY.triple_eq_zero z w t, map_zero, LinearMap.zero_apply,
      sub_zero, add_zero]
    exact hply4 x y z w t
  postD_postTriple' x y z w t := by
    dsimp only
    simp only [hLY.bracket_eq_zero x y, hLY.triple_eq_zero x y w, hLY.triple_eq_zero x y t,
      map_zero, LinearMap.zero_apply, sub_zero, add_zero]
    exact hply5 x y z w t
  postMul_bracket' _ y z := by
    rw [hLY.bracket_eq_zero y z, hLY.bracket_eq_zero, hLY.bracket_eq_zero, map_zero, add_zero]
  triple_postMul_left_add' _ _ _ _ := by
    rw [hLY.triple_eq_zero, hLY.triple_eq_zero, add_zero]
  postMul_triple' _ y z w := by rw [hLY.triple_eq_zero y z w, hLY.triple_eq_zero, map_zero]
  postTriple_mem_center' _ _ _ := by rw [LY.isAbelian_iff_center_eq_top.mp hLY]; trivial
  postTriple_bracket_left' x y _ _ := by
    rw [hLY.bracket_eq_zero x y, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  postTriple_triple_left' x y z _ _ := by
    rw [hLY.triple_eq_zero x y z, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]

/-- Underlying Lie–Yamaguti algebra of `PostAlgebra.ofIsAbelian`. -/
@[simp] theorem ofIsAbelian_toAlgebra {LY : Algebra R A} (hLY : LY.IsAbelian)
    (postMul postTriple hply1 hply2 hply3 hply4 hply5) :
    (ofIsAbelian hLY postMul postTriple hply1 hply2 hply3 hply4 hply5).toAlgebra = LY := by rfl
/-- Binary product of `PostAlgebra.ofIsAbelian`. -/
@[simp] theorem ofIsAbelian_postMul {LY : Algebra R A} (hLY : LY.IsAbelian)
    (postMul postTriple hply1 hply2 hply3 hply4 hply5) :
    (ofIsAbelian hLY postMul postTriple hply1 hply2 hply3 hply4 hply5).postMul = postMul := by rfl
/-- Ternary product of `PostAlgebra.ofIsAbelian`. -/
@[simp] theorem ofIsAbelian_postTriple {LY : Algebra R A} (hLY : LY.IsAbelian)
    (postMul postTriple hply1 hply2 hply3 hply4 hply5) :
    (ofIsAbelian hLY postMul postTriple hply1 hply2 hply3 hply4 hply5).postTriple =
      postTriple := by rfl

/-- Every standard **post-Lie algebra** (a Lie algebra `LY` with `LY.triple = 0` and an `R`-bilinear
product `postMul` satisfying the derivation law `x * [y, z] = [x * y, z] + [y, x * z]` and the
associator identity `(y, x, z)_* - (x, y, z)_* = [x, y] * z`) is a `PostAlgebra R A` with
`postTriple = 0`. -/
def ofPostLie {LY : Algebra R A} (h_tr : ∀ x y z : A, LY.triple x y z = 0)
    (postMul : A →ₗ[R] A →ₗ[R] A)
    (hderiv : ∀ x y z : A,
      postMul x (LY.bracket y z) = LY.bracket (postMul x y) z + LY.bracket y (postMul x z))
    (hassoc : ∀ x y z : A,
      (postMul (postMul y x) z - postMul y (postMul x z)) -
        (postMul (postMul x y) z - postMul x (postMul y z)) = postMul (LY.bracket x y) z) :
    PostAlgebra R A where
  toAlgebra := LY
  postMul := postMul
  postTriple := 0
  postTriple_subBracket_mid' _ _ _ _ := by simp
  postTriple_subBracket_right' _ _ _ _ := by simp
  subTriple_postMul' x y z w := by
    have hd : ∀ u : A, (postMul (postMul y x) u - postMul y (postMul x u)) -
        (postMul (postMul x y) u - postMul x (postMul y u)) - postMul (LY.bracket x y) u = 0 :=
      fun u ↦ sub_eq_zero.mpr (hassoc x y u)
    dsimp only
    simp only [LinearMap.zero_apply, sub_zero, zero_add, h_tr, add_zero, hd, map_zero]
  postTriple_subTriple_right' _ _ _ _ _ := by simp
  postD_postTriple' _ _ _ _ _ := by simp
  postMul_bracket' := hderiv
  triple_postMul_left_add' _ _ _ _ := by rw [h_tr, h_tr, add_zero]
  postMul_triple' _ _ _ _ := by rw [h_tr, h_tr, map_zero]
  postTriple_mem_center' _ _ _ := by simp
  postTriple_bracket_left' _ _ _ _ := by simp
  postTriple_triple_left' _ _ _ _ _ := by simp

/-- Any Lie algebra (`LY.triple = 0`) carries a canonical post-Lie structure `x * y = -[x, y]`
(without any centrality assumption on `LY`). -/
def ofLieNegBracket {LY : Algebra R A} (h_tr : ∀ x y z : A, LY.triple x y z = 0) :
    PostAlgebra R A :=
  ofPostLie h_tr (-LY.bracket)
    (fun x y z ↦ by
      simp only [LinearMap.neg_apply, map_neg]
      have hj := LY.jacobi_add_triple x y z
      rw [h_tr, h_tr, h_tr, add_zero, add_zero, add_zero, LY.bracket_skew (LY.bracket y z) x,
        LY.bracket_skew (LY.bracket z x) y, LY.bracket_skew z x, map_neg] at hj
      apply eq_of_sub_eq_zero; convert hj using 1; abel)
    (fun x y z ↦ by
      simp only [LinearMap.neg_apply, map_neg, LY.bracket_skew y x, neg_neg]
      have hj := LY.jacobi_add_triple x y z
      rw [h_tr, h_tr, h_tr, add_zero, add_zero, add_zero, LY.bracket_skew (LY.bracket y z) x,
        LY.bracket_skew (LY.bracket z x) y, LY.bracket_skew z x, map_neg] at hj
      apply eq_of_sub_eq_zero; convert neg_eq_zero.mpr hj using 1; abel)

/-- Non-degeneracy witness: over any nontrivial commutative ring `R`, the 2-dimensional affine Lie
algebra on `R × R` carries a `PostAlgebra R (R × R)` with trivial center (`center = ⊥`) and
nonzero `postMul`. -/
theorem exists_centerless_nontrivial [Nontrivial R] :
    ∃ P : PostAlgebra R (R × R), P.toAlgebra.center = ⊥ ∧ P.postMul ≠ 0 := by
  let br : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
    LinearMap.mk₂ R (fun p q ↦ (0, p.1 * q.2 - p.2 * q.1))
      (fun _ _ _ ↦ Prod.ext (by simp) (by dsimp; ring))
      (fun _ _ _ ↦ Prod.ext (by simp) (by dsimp; ring))
      (fun _ _ _ ↦ Prod.ext (by simp) (by dsimp; ring))
      (fun _ _ _ ↦ Prod.ext (by simp) (by dsimp; ring))
  let aff : Algebra R (R × R) :=
    { bracket := br
      triple := 0
      bracket_skew := fun p q ↦ Prod.ext (by simp [br])
        (by change p.1 * q.2 - p.2 * q.1 = -(q.1 * p.2 - q.2 * p.1); ring)
      triple_skew_left := fun _ _ _ ↦ by simp
      jacobi_add_triple := fun p q r ↦ Prod.ext (by simp [br])
        (by change (0 * r.2 - (p.1 * q.2 - p.2 * q.1) * r.1) +
              (0 * p.2 - (q.1 * r.2 - q.2 * r.1) * p.1) +
              (0 * q.2 - (r.1 * p.2 - r.2 * p.1) * q.1) + (0 + 0 + 0) = 0; ring)
      triple_bracket_cycle := fun _ _ _ _ ↦ by simp
      triple_bracket_right := fun _ _ _ _ ↦ by simp
      triple_triple := fun _ _ _ _ _ ↦ by simp }
  refine ⟨ofLieNegBracket (LY := aff) (fun _ _ _ ↦ rfl), ?_, ?_⟩
  · change aff.center = ⊥
    ext ⟨a, b⟩
    simp only [Ideal.mem_bot, aff.mem_center_iff, Prod.mk_eq_zero]
    refine ⟨fun ⟨h, _, _⟩ ↦ ⟨?_, ?_⟩, fun ⟨ha, hb⟩ ↦ by subst ha; subst hb; simp [aff, br]⟩
    · have h1 := congrArg Prod.snd (h (0, 1))
      simpa [aff, br] using h1
    · have h2 := congrArg Prod.snd (h (1, 0))
      simpa [aff, br] using h2
  · intro h0
    have hv := congrArg (fun f : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) ↦ (f (1, 0) (0, 1)).2) h0
    simp [ofLieNegBracket, ofPostLie, aff, br] at hv

end BasicLaws

/-- The trivial post-Lie–Yamaguti algebra on an `R`-module `A`, with all four operations zero. -/
def trivial (R : Type u) (A : Type v) [CommRing R] [AddCommGroup A] [Module R A] :
    PostAlgebra R A :=
  ofIsAbelian (Algebra.isAbelian_trivial (R := R) (G := A)) 0 0
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ _ _ ↦ by simp) (fun _ _ _ _ _ ↦ by simp)

section TrivialAPI

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

/-- Every `PostAlgebra R A` type is inhabited by the trivial post-Lie–Yamaguti structure. -/
instance instInhabited : Inhabited (PostAlgebra R A) := ⟨trivial R A⟩
/-- Underlying Lie–Yamaguti algebra of `PostAlgebra.trivial R A`. -/
@[simp] theorem trivial_toAlgebra : (trivial R A).toAlgebra = Algebra.trivial R A := by rfl
/-- Binary product of `PostAlgebra.trivial R A`. -/
@[simp] theorem trivial_postMul : (trivial R A).postMul = 0 := by rfl
/-- Ternary product of `PostAlgebra.trivial R A`. -/
@[simp] theorem trivial_postTriple : (trivial R A).postTriple = 0 := by rfl

end TrivialAPI

end PostAlgebra

/-! ### 2. Homomorphisms and equivalences of post-Lie–Yamaguti algebras -/

/-- An `R`-linear homomorphism of post-Lie–Yamaguti algebras preserving both underlying
Lie–Yamaguti brackets as well as `postMul` and `postTriple`. -/
structure PostHom {R : Type u} {A₁ : Type v} {A₂ : Type w}
    [CommRing R] [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]
    (P₁ : PostAlgebra R A₁) (P₂ : PostAlgebra R A₂) extends Hom P₁.toAlgebra P₂.toAlgebra where
  /-- Compatibility with `postMul`. -/
  map_postMul' : ∀ x y : A₁, toFun (P₁.postMul x y) = P₂.postMul (toFun x) (toFun y)
  /-- Compatibility with `postTriple`. -/
  map_postTriple' : ∀ x y z : A₁,
    toFun (P₁.postTriple x y z) = P₂.postTriple (toFun x) (toFun y) (toFun z)

namespace PostHom

variable {R : Type u} {A₁ : Type v} {A₂ : Type w} {A₃ : Type w₁}
variable [CommRing R] [AddCommGroup A₁] [Module R A₁]
variable [AddCommGroup A₂] [Module R A₂] [AddCommGroup A₃] [Module R A₃]
variable {P₁ : PostAlgebra R A₁} {P₂ : PostAlgebra R A₂} {P₃ : PostAlgebra R A₃}

attribute [coe] PostHom.toHom

/-- Coercion from a `PostHom` to its underlying Lie–Yamaguti homomorphism. -/
instance instCoeOutHom : CoeOut (PostHom P₁ P₂) (Hom P₁.toAlgebra P₂.toAlgebra) := ⟨PostHom.toHom⟩
/-- `FunLike` instance on `LieYamaguti.PostHom`. -/
instance instFunLike : FunLike (PostHom P₁ P₂) A₁ A₂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact Hom.ext (congrFun h)
/-- `LinearMapClass` instance on `LieYamaguti.PostHom`. -/
instance instLinearMapClass : LinearMapClass (PostHom P₁ P₂) R A₁ A₂ where
  map_add f x y := f.toLinearMap.map_add x y
  map_smulₛₗ f r x := f.toLinearMap.map_smul r x

/-- The underlying function `f.toFun` of a `PostHom` agrees with its coercion `⇑f`. -/
@[simp] theorem toFun_eq_coe (f : PostHom P₁ P₂) : f.toFun = ⇑f := rfl
/-- Coercing `f : PostHom P₁ P₂` via its underlying `Hom` gives the same function. -/
@[simp, norm_cast] theorem coe_toHom (f : PostHom P₁ P₂) :
    ⇑(f : Hom P₁.toAlgebra P₂.toAlgebra) = f := rfl
/-- Evaluating a constructed `PostHom` agrees with its underlying `Hom`. -/
@[simp] theorem mk_apply (f : Hom P₁.toAlgebra P₂.toAlgebra) (hm) (ht) (x : A₁) :
    (⟨f, hm, ht⟩ : PostHom P₁ P₂) x = f x := rfl
/-- The underlying `Hom` of a constructed `PostHom` is `f`. -/
@[simp] theorem toHom_mk (f : Hom P₁.toAlgebra P₂.toAlgebra) (hm) (ht) :
    ((⟨f, hm, ht⟩ : PostHom P₁ P₂) : Hom P₁.toAlgebra P₂.toAlgebra) = f := rfl
/-- A `PostHom` preserves the underlying binary bracket. -/
@[simp, grind =] theorem map_bracket (f : PostHom P₁ P₂) (x y : A₁) :
    f (P₁.bracket x y) = P₂.bracket (f x) (f y) := f.toHom.map_bracket x y
/-- A `PostHom` preserves the underlying ternary bracket. -/
@[simp, grind =] theorem map_triple (f : PostHom P₁ P₂) (x y z : A₁) :
    f (P₁.triple x y z) = P₂.triple (f x) (f y) (f z) := f.toHom.map_triple x y z
/-- A `PostHom` preserves `postMul`. -/
@[simp, grind =] theorem map_postMul (f : PostHom P₁ P₂) (x y : A₁) :
    f (P₁.postMul x y) = P₂.postMul (f x) (f y) := f.map_postMul' x y
/-- A `PostHom` preserves `postTriple`. -/
@[simp, grind =] theorem map_postTriple (f : PostHom P₁ P₂) (x y z : A₁) :
    f (P₁.postTriple x y z) = P₂.postTriple (f x) (f y) (f z) := f.map_postTriple' x y z
/-- A `PostHom` preserves `starAssoc`. -/
@[simp, grind =] theorem map_starAssoc (f : PostHom P₁ P₂) (x y z : A₁) :
    f (P₁.starAssoc x y z) = P₂.starAssoc (f x) (f y) (f z) := by
  simp [PostAlgebra.starAssoc_apply]
/-- A `PostHom` preserves `postD`. -/
@[simp, grind =] theorem map_postD (f : PostHom P₁ P₂) (x y z : A₁) :
    f (P₁.postD x y z) = P₂.postD (f x) (f y) (f z) := by simp [PostAlgebra.postD_apply]
/-- A `PostHom` preserves the sub-adjacent binary bracket `subBracket`. -/
@[simp, grind =] theorem map_subBracket (f : PostHom P₁ P₂) (x y : A₁) :
    f (P₁.subBracket x y) = P₂.subBracket (f x) (f y) := by simp [PostAlgebra.subBracket_apply]
/-- A `PostHom` preserves the sub-adjacent ternary bracket `subTriple`. -/
@[simp, grind =] theorem map_subTriple (f : PostHom P₁ P₂) (x y z : A₁) :
    f (P₁.subTriple x y z) = P₂.subTriple (f x) (f y) (f z) := by simp [PostAlgebra.subTriple_apply]
/-- Two `PostHom`s agreeing pointwise are equal. -/
@[ext] theorem ext {f g : PostHom P₁ P₂} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- The identity homomorphism of a post-Lie–Yamaguti algebra. -/
def id : PostHom P₁ P₁ where
  toHom := Hom.id
  map_postMul' _ _ := by simp only [Hom.toFun_eq_coe, Hom.id_apply]
  map_postTriple' _ _ _ := by simp only [Hom.toFun_eq_coe, Hom.id_apply]

/-- Applying `PostHom.id` leaves every element unchanged. -/
@[simp] theorem id_apply (x : A₁) : (id : PostHom P₁ P₁) x = x := by
  change (Hom.id : Hom P₁.toAlgebra P₁.toAlgebra) x = x
  exact Hom.id_apply x
/-- The underlying `Hom` of `PostHom.id` is `Hom.id`. -/
@[simp] theorem toHom_id : ((id : PostHom P₁ P₁) : Hom P₁.toAlgebra P₁.toAlgebra) = Hom.id := by rfl

/-- The zero homomorphism between post-Lie–Yamaguti algebras. -/
instance instZero : Zero (PostHom P₁ P₂) :=
  ⟨{ toHom := 0, map_postMul' := fun _ _ ↦ by simp, map_postTriple' := fun _ _ _ ↦ by simp }⟩
/-- Applying the zero `PostHom` yields `0`. -/
@[simp] theorem zero_apply (x : A₁) : (0 : PostHom P₁ P₂) x = 0 := by rfl
/-- `PostHom P₁ P₂` is inhabited by the zero homomorphism. -/
instance instInhabited : Inhabited (PostHom P₁ P₂) := ⟨0⟩

/-- Composition of post-Lie–Yamaguti homomorphisms. -/
def comp (f : PostHom P₂ P₃) (g : PostHom P₁ P₂) : PostHom P₁ P₃ where
  toHom := f.toHom.comp g.toHom
  map_postMul' _ _ := by simp only [Hom.toFun_eq_coe, Hom.comp_apply, coe_toHom, map_postMul]
  map_postTriple' _ _ _ := by
    simp only [Hom.toFun_eq_coe, Hom.comp_apply, coe_toHom, map_postTriple]

/-- Evaluating `f.comp g` at `x` yields `f (g x)`. -/
@[simp] theorem comp_apply (f : PostHom P₂ P₃) (g : PostHom P₁ P₂) (x : A₁) :
    f.comp g x = f (g x) := by
  change (f.toHom.comp g.toHom) x = f (g x)
  exact Hom.comp_apply f.toHom g.toHom x
/-- Composition of `PostHom`s coerces to function composition. -/
theorem coe_comp (f : PostHom P₂ P₃) (g : PostHom P₁ P₂) : ⇑(f.comp g) = f ∘ g :=
  funext (comp_apply f g)
/-- The underlying `Hom` of `f.comp g` is `f.toHom.comp g.toHom`. -/
@[simp] theorem toHom_comp (f : PostHom P₂ P₃) (g : PostHom P₁ P₂) :
    (f.comp g : Hom P₁.toAlgebra P₃.toAlgebra) =
      (f : Hom P₂.toAlgebra P₃.toAlgebra).comp (g : Hom P₁.toAlgebra P₂.toAlgebra) := by rfl
/-- Right-composing with `PostHom.id` leaves a homomorphism unchanged. -/
@[simp] theorem comp_id (f : PostHom P₁ P₂) : f.comp id = f := by ext x; simp
/-- Left-composing with `PostHom.id` leaves a homomorphism unchanged. -/
@[simp] theorem id_comp (f : PostHom P₁ P₂) : id.comp f = f := by ext x; simp
/-- Associativity of composition of post-Lie–Yamaguti homomorphisms. -/
theorem comp_assoc {A₄ : Type*} [AddCommGroup A₄] [Module R A₄] {P₄ : PostAlgebra R A₄}
    (f : PostHom P₃ P₄) (g : PostHom P₂ P₃) (h : PostHom P₁ P₂) :
    (f.comp g).comp h = f.comp (g.comp h) := by ext x; simp

end PostHom

/-- An `R`-linear equivalence of post-Lie–Yamaguti algebras preserving both underlying
Lie–Yamaguti brackets as well as `postMul` and `postTriple`. -/
structure PostEquiv {R : Type u} {A₁ : Type v} {A₂ : Type w}
    [CommRing R] [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]
    (P₁ : PostAlgebra R A₁) (P₂ : PostAlgebra R A₂) extends
    toLYEquiv : Equiv P₁.toAlgebra P₂.toAlgebra where
  /-- Compatibility with `postMul`. -/
  map_postMul' : ∀ x y : A₁, toFun (P₁.postMul x y) = P₂.postMul (toFun x) (toFun y)
  /-- Compatibility with `postTriple`. -/
  map_postTriple' : ∀ x y z : A₁,
    toFun (P₁.postTriple x y z) = P₂.postTriple (toFun x) (toFun y) (toFun z)

namespace PostEquiv

variable {R : Type u} {A₁ : Type v} {A₂ : Type w} {A₃ : Type w₁}
variable [CommRing R] [AddCommGroup A₁] [Module R A₁]
variable [AddCommGroup A₂] [Module R A₂] [AddCommGroup A₃] [Module R A₃]
variable {P₁ : PostAlgebra R A₁} {P₂ : PostAlgebra R A₂} {P₃ : PostAlgebra R A₃}

/-- Reinterprets a `PostEquiv` as a `PostHom`. -/
def toPostHom (e : PostEquiv P₁ P₂) : PostHom P₁ P₂ where
  toHom := e.toLYEquiv.toHom
  map_postMul' x y := by
    simp only [Hom.toFun_eq_coe, Equiv.coe_toHom]
    exact e.map_postMul' x y
  map_postTriple' x y z := by
    simp only [Hom.toFun_eq_coe, Equiv.coe_toHom]
    exact e.map_postTriple' x y z

attribute [coe] PostEquiv.toLYEquiv

/-- Coercion from a `PostEquiv` to its underlying Lie–Yamaguti equivalence. -/
instance instCoeOutEquiv : CoeOut (PostEquiv P₁ P₂) (Equiv P₁.toAlgebra P₂.toAlgebra) :=
  ⟨PostEquiv.toLYEquiv⟩
/-- `EquivLike` instance on `LieYamaguti.PostEquiv`. -/
instance instEquivLike : EquivLike (PostEquiv P₁ P₂) A₁ A₂ where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact Equiv.ext (congrFun h₁)
/-- `LinearEquivClass` instance on `LieYamaguti.PostEquiv`. -/
instance instLinearEquivClass : LinearEquivClass (PostEquiv P₁ P₂) R A₁ A₂ where
  map_add e x y := e.toLinearEquiv.map_add x y
  map_smulₛₗ e r x := e.toLinearEquiv.map_smul r x

/-- The underlying function `e.toFun` of a `PostEquiv` agrees with `⇑e`. -/
@[simp] theorem toFun_eq_coe (e : PostEquiv P₁ P₂) : e.toFun = ⇑e := rfl
/-- Coercing `e : PostEquiv P₁ P₂` via its underlying `Equiv` gives the same function. -/
@[simp, norm_cast] theorem coe_toLYEquiv (e : PostEquiv P₁ P₂) :
    ⇑(e : Equiv P₁.toAlgebra P₂.toAlgebra) = e := rfl
/-- Coercing `e.toPostHom` to a function agrees with `⇑e`. -/
@[simp] theorem coe_toPostHom (e : PostEquiv P₁ P₂) : ⇑e.toPostHom = e :=
  funext fun x ↦ Equiv.toHom_apply e.toLYEquiv x
/-- Evaluating `e.toPostHom` at `x` yields `e x`. -/
theorem toPostHom_apply (e : PostEquiv P₁ P₂) (x : A₁) : e.toPostHom x = e x :=
  Equiv.toHom_apply e.toLYEquiv x
/-- Evaluating a constructed `PostEquiv` agrees with its underlying `Equiv`. -/
@[simp] theorem mk_apply (e : Equiv P₁.toAlgebra P₂.toAlgebra) (hm) (ht) (x : A₁) :
    (⟨e, hm, ht⟩ : PostEquiv P₁ P₂) x = e x := rfl
/-- The underlying `Equiv` of a constructed `PostEquiv` is `e`. -/
@[simp] theorem toLYEquiv_mk (e : Equiv P₁.toAlgebra P₂.toAlgebra) (hm) (ht) :
    ((⟨e, hm, ht⟩ : PostEquiv P₁ P₂) : Equiv P₁.toAlgebra P₂.toAlgebra) = e := rfl
/-- A `PostEquiv` preserves the underlying binary bracket. -/
@[simp, grind =] theorem map_bracket (e : PostEquiv P₁ P₂) (x y : A₁) :
    e (P₁.bracket x y) = P₂.bracket (e x) (e y) := e.toLYEquiv.map_bracket x y
/-- A `PostEquiv` preserves the underlying ternary bracket. -/
@[simp, grind =] theorem map_triple (e : PostEquiv P₁ P₂) (x y z : A₁) :
    e (P₁.triple x y z) = P₂.triple (e x) (e y) (e z) := e.toLYEquiv.map_triple x y z
/-- A `PostEquiv` preserves `postMul`. -/
@[simp, grind =] theorem map_postMul (e : PostEquiv P₁ P₂) (x y : A₁) :
    e (P₁.postMul x y) = P₂.postMul (e x) (e y) := e.map_postMul' x y
/-- A `PostEquiv` preserves `postTriple`. -/
@[simp, grind =] theorem map_postTriple (e : PostEquiv P₁ P₂) (x y z : A₁) :
    e (P₁.postTriple x y z) = P₂.postTriple (e x) (e y) (e z) := e.map_postTriple' x y z
/-- A `PostEquiv` preserves `subBracket`. -/
@[simp, grind =] theorem map_subBracket (e : PostEquiv P₁ P₂) (x y : A₁) :
    e (P₁.subBracket x y) = P₂.subBracket (e x) (e y) := by
  simpa only [toPostHom_apply] using e.toPostHom.map_subBracket x y
/-- A `PostEquiv` preserves `subTriple`. -/
@[simp, grind =] theorem map_subTriple (e : PostEquiv P₁ P₂) (x y z : A₁) :
    e (P₁.subTriple x y z) = P₂.subTriple (e x) (e y) (e z) := by
  simpa only [toPostHom_apply] using e.toPostHom.map_subTriple x y z
/-- Two `PostEquiv`s agreeing pointwise are equal. -/
@[ext] theorem ext {e₁ e₂ : PostEquiv P₁ P₂} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- The identity equivalence of a post-Lie–Yamaguti algebra. -/
def refl : PostEquiv P₁ P₁ where
  toLYEquiv := Equiv.refl
  map_postMul' _ _ := by simp only [Equiv.toFun_eq_coe, Equiv.refl_apply]
  map_postTriple' _ _ _ := by simp only [Equiv.toFun_eq_coe, Equiv.refl_apply]

/-- Applying `PostEquiv.refl` leaves every element unchanged. -/
@[simp] theorem refl_apply (x : A₁) : (refl : PostEquiv P₁ P₁) x = x :=
  Equiv.refl_apply x
/-- The underlying `PostHom` of `PostEquiv.refl` is `PostHom.id`. -/
@[simp] theorem toPostHom_refl : (refl : PostEquiv P₁ P₁).toPostHom = PostHom.id := by
  ext x; simp [toPostHom_apply]
/-- `PostEquiv P₁ P₁` is inhabited by `refl`. -/
instance instInhabited : Inhabited (PostEquiv P₁ P₁) := ⟨refl⟩

/-- Inverse of a post-Lie–Yamaguti equivalence. -/
@[symm]
def symm (e : PostEquiv P₁ P₂) : PostEquiv P₂ P₁ where
  toLYEquiv := e.toLYEquiv.symm
  map_postMul' x y := e.toLYEquiv.toLinearEquiv.injective <| by
    simp only [Equiv.toFun_eq_coe, Equiv.coe_toLinearEquiv]
    change e (e.toLYEquiv.symm (P₂.postMul x y)) =
      e (P₁.postMul (e.toLYEquiv.symm x) (e.toLYEquiv.symm y))
    simp only [map_postMul, ← coe_toLYEquiv, Equiv.apply_symm_apply]
  map_postTriple' x y z := e.toLYEquiv.toLinearEquiv.injective <| by
    simp only [Equiv.toFun_eq_coe, Equiv.coe_toLinearEquiv]
    change e (e.toLYEquiv.symm (P₂.postTriple x y z)) =
      e (P₁.postTriple (e.toLYEquiv.symm x) (e.toLYEquiv.symm y) (e.toLYEquiv.symm z))
    simp only [map_postTriple, ← coe_toLYEquiv, Equiv.apply_symm_apply]

/-- Left-inverse cancellation `e.symm (e x) = x`. -/
@[simp] theorem symm_apply_apply (e : PostEquiv P₁ P₂) (x : A₁) : e.symm (e x) = x :=
  e.toLYEquiv.symm_apply_apply x
/-- Right-inverse cancellation `e (e.symm x) = x`. -/
@[simp] theorem apply_symm_apply (e : PostEquiv P₁ P₂) (x : A₂) : e (e.symm x) = x :=
  e.toLYEquiv.apply_symm_apply x
/-- The underlying `Equiv` of `e.symm` is `e.toLYEquiv.symm`. -/
@[simp] theorem toLYEquiv_symm (e : PostEquiv P₁ P₂) :
    (e.symm : Equiv P₂.toAlgebra P₁.toAlgebra) = (e : Equiv P₁.toAlgebra P₂.toAlgebra).symm := by
  rfl
/-- Double inversion recovers the original `PostEquiv`. -/
@[simp] theorem symm_symm (e : PostEquiv P₁ P₂) : e.symm.symm = e := by
  ext x; change e.toLYEquiv.symm.symm x = e.toLYEquiv x; rw [Equiv.symm_symm]
/-- The inverse of `PostEquiv.refl` is `PostEquiv.refl`. -/
@[simp] theorem symm_refl : (refl : PostEquiv P₁ P₁).symm = refl := by
  ext x
  change (Equiv.refl : Equiv P₁.toAlgebra P₁.toAlgebra).symm x =
    (Equiv.refl : Equiv P₁.toAlgebra P₁.toAlgebra) x
  rw [Equiv.symm_refl]

/-- Composition of post-Lie–Yamaguti equivalences. -/
@[trans]
def trans (e₁ : PostEquiv P₁ P₂) (e₂ : PostEquiv P₂ P₃) : PostEquiv P₁ P₃ where
  toLYEquiv := e₁.toLYEquiv.trans e₂.toLYEquiv
  map_postMul' _ _ := by simp only [Equiv.toFun_eq_coe, Equiv.trans_apply, coe_toLYEquiv,
    map_postMul]
  map_postTriple' _ _ _ := by
    simp only [Equiv.toFun_eq_coe, Equiv.trans_apply, coe_toLYEquiv, map_postTriple]

/-- Evaluating `e₁.trans e₂` at `x` yields `e₂ (e₁ x)`. -/
@[simp] theorem trans_apply (e₁ : PostEquiv P₁ P₂) (e₂ : PostEquiv P₂ P₃) (x : A₁) :
    (e₁.trans e₂) x = e₂ (e₁ x) :=
  Equiv.trans_apply e₁.toLYEquiv e₂.toLYEquiv x
/-- The underlying `PostHom` of `e₁.trans e₂` is `e₂.toPostHom.comp e₁.toPostHom`. -/
@[simp] theorem toPostHom_trans (e₁ : PostEquiv P₁ P₂) (e₂ : PostEquiv P₂ P₃) :
    (e₁.trans e₂).toPostHom = e₂.toPostHom.comp e₁.toPostHom := by
  ext x; simp [toPostHom_apply]
/-- Left-composing `PostEquiv.refl` with `e` yields `e`. -/
@[simp] theorem refl_trans (e : PostEquiv P₁ P₂) : refl.trans e = e := by ext x; simp
/-- Right-composing `e` with `PostEquiv.refl` yields `e`. -/
@[simp] theorem trans_refl (e : PostEquiv P₁ P₂) : e.trans refl = e := by ext x; simp
/-- Composing `e` with `e.symm` yields `PostEquiv.refl`. -/
@[simp] theorem self_trans_symm (e : PostEquiv P₁ P₂) : e.trans e.symm = refl := by ext x; simp
/-- Composing `e.symm` with `e` yields `PostEquiv.refl`. -/
@[simp] theorem symm_trans_self (e : PostEquiv P₁ P₂) : e.symm.trans e = refl := by ext x; simp

/-- Promotes a bijective `PostHom` to a `PostEquiv`. -/
noncomputable def ofBijective (f : PostHom P₁ P₂) (hf : Function.Bijective f) :
    PostEquiv P₁ P₂ where
  toLYEquiv :=
    { toLinearEquiv := LinearEquiv.ofBijective f.toHom.toLinearMap hf
      map_bracket' := fun x y ↦ f.map_bracket x y
      map_triple' := fun x y z ↦ f.map_triple x y z }
  map_postMul' x y := f.map_postMul x y
  map_postTriple' x y z := f.map_postTriple x y z

/-- Evaluating `PostEquiv.ofBijective f hf` at `x` yields `f x`. -/
@[simp] theorem ofBijective_apply (f : PostHom P₁ P₂) (hf : Function.Bijective f) (x : A₁) :
    ofBijective f hf x = f x := by rfl
/-- The underlying `PostHom` of `PostEquiv.ofBijective f hf` is `f`. -/
@[simp] theorem toPostHom_ofBijective (f : PostHom P₁ P₂) (hf : Function.Bijective f) :
    (ofBijective f hf).toPostHom = f := by
  ext x; simp [toPostHom_apply]

end PostEquiv

/-! ### 3. Sub-adjacent Lie–Yamaguti algebra, canonical action, and identity RBO -/

namespace PostAlgebra

section SubAdjacent

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

/-- The sub-adjacent Lie–Yamaguti algebra `A^c = (A, P.subBracket, P.subTriple)` of a
post-Lie–Yamaguti algebra `P`, defined directly on the carrier `A`. -/
def subAdjacent (P : PostAlgebra R A) : Algebra R A where
  bracket := P.subBracket
  triple := P.subTriple
  bracket_skew := P.subBracket_skew
  triple_skew_left := P.subTriple_skew_left
  jacobi_add_triple := P.subBracket_jacobi_add_subTriple
  triple_bracket_cycle := P.subTriple_subBracket_cycle
  triple_bracket_right := P.subTriple_subBracket_right
  triple_triple := P.subTriple_subTriple

/-- Definitional equality for the binary bracket of `P.subAdjacent`. -/
theorem subAdjacent_bracket (P : PostAlgebra R A) : P.subAdjacent.bracket = P.subBracket := by rfl
/-- Definitional equality for the ternary bracket of `P.subAdjacent`. -/
theorem subAdjacent_triple (P : PostAlgebra R A) : P.subAdjacent.triple = P.subTriple := by rfl
/-- Evaluating the binary bracket of `P.subAdjacent` yields `P.subBracket x y`. -/
@[simp, grind =] theorem subAdjacent_bracket_apply (P : PostAlgebra R A) (x y : A) :
    P.subAdjacent.bracket x y = P.subBracket x y := by rfl
/-- Evaluating the ternary bracket of `P.subAdjacent` yields `P.subTriple x y z`. -/
@[simp, grind =] theorem subAdjacent_triple_apply (P : PostAlgebra R A) (x y z : A) :
    P.subAdjacent.triple x y z = P.subTriple x y z := by rfl

/-- Canonical action `(L, R)` of the sub-adjacent Lie–Yamaguti algebra `P.subAdjacent` on
`P.toAlgebra`, given by `ρ(x) z = P.postMul x z`, `θ(x, y) z = P.postTriple z x y`, and
`D(x, y) z = P.postD x y z`. -/
def subAdjacentAction (P : PostAlgebra R A) : Action P.subAdjacent P.toAlgebra where
  rho := P.postMul
  theta := P.postRightTriple
  derivOp := P.postD
  r1 x y := LinearMap.ext fun z ↦ by
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply,
      P.postRightTriple_apply, P.subAdjacent_bracket_apply, P.postD_eq_subBracket]
    abel
  r2 x y z := LinearMap.ext fun w ↦ by
    simp only [LinearMap.add_apply, LinearMap.zero_apply, P.subAdjacent_bracket_apply]
    exact P.postD_subBracket_cyclic x y z w
  r3 x y z := LinearMap.ext fun w ↦ by
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, P.postRightTriple_apply,
      P.subAdjacent_bracket_apply]
    exact P.postTriple_subBracket_mid x y w z
  r4 x y z := LinearMap.ext fun w ↦ by
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, P.subAdjacent_triple_apply]
    exact (P.subTriple_postMul x y z w).symm
  r5 x y z := LinearMap.ext fun w ↦ by
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, P.postRightTriple_apply,
      P.subAdjacent_bracket_apply]
    exact P.postTriple_subBracket_right w x y z
  r6 u v x y := LinearMap.ext fun w ↦ by
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      P.postRightTriple_apply, P.subAdjacent_triple_apply]
    apply eq_of_sub_eq_zero
    convert sub_eq_zero.mpr (P.postD_postTriple u v w x y) using 1; abel
  r7 u x y z := LinearMap.ext fun w ↦ by
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      P.postRightTriple_apply, P.subAdjacent_triple_apply]
    exact P.postTriple_subTriple_right w u x y z
  rho_bracket' := P.postMul_bracket
  triple_rho_left_add' := P.triple_postMul_left_add
  rho_triple' := P.postMul_triple
  theta_mem_center' x y z := P.postTriple_mem_center z x y
  theta_bracket_eq_zero' x y u v := P.postTriple_bracket_left u v x y
  theta_triple_eq_zero' x y u v w := P.postTriple_triple_left u v w x y

/-- Definitional equality for `rho` of `P.subAdjacentAction`. -/
theorem subAdjacentAction_rho (P : PostAlgebra R A) :
    P.subAdjacentAction.rho = P.postMul := by rfl
/-- Definitional equality for `theta` of `P.subAdjacentAction`. -/
theorem subAdjacentAction_theta (P : PostAlgebra R A) :
    P.subAdjacentAction.theta = P.postRightTriple := by rfl
/-- Definitional equality for `derivOp` of `P.subAdjacentAction`. -/
theorem subAdjacentAction_derivOp (P : PostAlgebra R A) :
    P.subAdjacentAction.derivOp = P.postD := by rfl
/-- Evaluating `rho` of `P.subAdjacentAction` yields `P.postMul x z`. -/
@[simp, grind =] theorem subAdjacentAction_rho_apply (P : PostAlgebra R A) (x z : A) :
    P.subAdjacentAction.rho x z = P.postMul x z := by rfl
/-- Evaluating `theta` of `P.subAdjacentAction` yields `P.postTriple z x y`. -/
@[simp, grind =] theorem subAdjacentAction_theta_apply (P : PostAlgebra R A) (x y z : A) :
    P.subAdjacentAction.theta x y z = P.postTriple z x y := by rfl
/-- Evaluating `derivOp` of `P.subAdjacentAction` yields `P.postD x y z`. -/
@[simp, grind =] theorem subAdjacentAction_derivOp_apply (P : PostAlgebra R A) (x y z : A) :
    P.subAdjacentAction.derivOp x y z = P.postD x y z := by rfl

/-- The identity linear map `LinearMap.id : A →ₗ[R] A` is a weight-`1` relative Rota–Baxter
operator with respect to the canonical action `P.subAdjacentAction`. -/
theorem isRelativeRotaBaxterOp_id (P : PostAlgebra R A) :
    IsRelativeRotaBaxterOp P.subAdjacentAction 1 LinearMap.id := by
  rw [isRelativeRotaBaxterOp_iff]
  exact ⟨fun _ _ ↦ by simp [P.subBracket_apply], fun _ _ _ ↦ by simp [P.subTriple_apply]⟩

end SubAdjacent

end PostAlgebra

namespace PostHom

section Functoriality

variable {R : Type u} {A₁ : Type v} {A₂ : Type w} {A₃ : Type w₁}
variable [CommRing R] [AddCommGroup A₁] [Module R A₁]
variable [AddCommGroup A₂] [Module R A₂] [AddCommGroup A₃] [Module R A₃]
variable {P₁ : PostAlgebra R A₁} {P₂ : PostAlgebra R A₂} {P₃ : PostAlgebra R A₃}

/-- Functorial action of a `PostHom` on sub-adjacent Lie–Yamaguti algebras. -/
def toSubAdjacentHom (ψ : PostHom P₁ P₂) : Hom P₁.subAdjacent P₂.subAdjacent where
  toLinearMap := ψ.toHom.toLinearMap
  map_bracket' x y := ψ.map_subBracket x y
  map_triple' x y z := ψ.map_subTriple x y z

/-- Evaluating `ψ.toSubAdjacentHom` at `x` yields `ψ x`. -/
@[simp, grind =] theorem toSubAdjacentHom_apply (ψ : PostHom P₁ P₂) (x : A₁) :
    ψ.toSubAdjacentHom x = ψ x := by rfl
/-- `toSubAdjacentHom` preserves the identity homomorphism. -/
@[simp] theorem toSubAdjacentHom_id :
    (PostHom.id : PostHom P₁ P₁).toSubAdjacentHom = Hom.id := by
  ext x; simp [Hom.id_apply]
/-- `toSubAdjacentHom` preserves composition of homomorphisms. -/
@[simp] theorem toSubAdjacentHom_comp (ψ : PostHom P₂ P₃) (φ : PostHom P₁ P₂) :
    (ψ.comp φ).toSubAdjacentHom = ψ.toSubAdjacentHom.comp φ.toSubAdjacentHom := by
  ext x; simp [Hom.comp_apply]

end Functoriality

end PostHom

namespace PostEquiv

section Functoriality

variable {R : Type u} {A₁ : Type v} {A₂ : Type w} {A₃ : Type w₁}
variable [CommRing R] [AddCommGroup A₁] [Module R A₁]
variable [AddCommGroup A₂] [Module R A₂] [AddCommGroup A₃] [Module R A₃]
variable {P₁ : PostAlgebra R A₁} {P₂ : PostAlgebra R A₂} {P₃ : PostAlgebra R A₃}

/-- Functorial action of a `PostEquiv` on sub-adjacent Lie–Yamaguti algebras. -/
def toSubAdjacentEquiv (e : PostEquiv P₁ P₂) : Equiv P₁.subAdjacent P₂.subAdjacent where
  toLinearEquiv := e.toLYEquiv.toLinearEquiv
  map_bracket' x y := e.map_subBracket x y
  map_triple' x y z := e.map_subTriple x y z

/-- Evaluating `e.toSubAdjacentEquiv` at `x` yields `e x`. -/
@[simp, grind =] theorem toSubAdjacentEquiv_apply (e : PostEquiv P₁ P₂) (x : A₁) :
    e.toSubAdjacentEquiv x = e x := by rfl
/-- Evaluating `e.toSubAdjacentEquiv.symm` at `y` yields `e.symm y`. -/
@[simp, grind =] theorem toSubAdjacentEquiv_symm_apply (e : PostEquiv P₁ P₂) (y : A₂) :
    e.toSubAdjacentEquiv.symm y = e.symm y := by
  apply EquivLike.injective e.toSubAdjacentEquiv
  rw [Equiv.apply_symm_apply, toSubAdjacentEquiv_apply, PostEquiv.apply_symm_apply]
/-- The underlying `Hom` of `e.toSubAdjacentEquiv` is `e.toPostHom.toSubAdjacentHom`. -/
@[simp] theorem toSubAdjacentEquiv_toHom (e : PostEquiv P₁ P₂) :
    e.toSubAdjacentEquiv.toHom = e.toPostHom.toSubAdjacentHom := by
  ext x; simp [Equiv.toHom_apply, toPostHom_apply]
/-- `toSubAdjacentEquiv` sends `PostEquiv.refl` to `Equiv.refl`. -/
@[simp] theorem toSubAdjacentEquiv_refl :
    (PostEquiv.refl : PostEquiv P₁ P₁).toSubAdjacentEquiv = Equiv.refl := by ext x; simp
/-- `toSubAdjacentEquiv` commutes with `symm`. -/
@[simp] theorem toSubAdjacentEquiv_symm (e : PostEquiv P₁ P₂) :
    e.symm.toSubAdjacentEquiv = e.toSubAdjacentEquiv.symm := by ext y; simp
/-- `toSubAdjacentEquiv` commutes with `trans`. -/
@[simp] theorem toSubAdjacentEquiv_trans (e₁ : PostEquiv P₁ P₂) (e₂ : PostEquiv P₂ P₃) :
    (e₁.trans e₂).toSubAdjacentEquiv = e₁.toSubAdjacentEquiv.trans e₂.toSubAdjacentEquiv := by
  ext x; simp

end Functoriality

end PostEquiv

/-! ### 4. Post-Lie–Yamaguti and descent algebras from a weight-1 RBO -/

namespace Action

section RBOConstruction

variable {R : Type u} {G : Type v} {H : Type w}
variable [CommRing R] [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
variable {LYG : Algebra R G} {LYH : Algebra R H}

private theorem rbo_d_eq (act : Action LYG LYH) (T : H →ₗ[R] G)
    (hT : IsRelativeRotaBaxterOp act 1 T) (x y z : H) :
    act.theta (T y) (T x) z - act.theta (T x) (T y) z +
      (act.rho (T (act.rho (T y) x)) z - act.rho (T y) (act.rho (T x) z)) -
      (act.rho (T (act.rho (T x) y)) z - act.rho (T x) (act.rho (T y) z)) -
      act.rho (T (LYH.bracket x y)) z = act.derivOp (T x) (T y) z := by
  have hbr := hT.map_bracket x y
  rw [one_smul] at hbr
  have hrho : act.rho (LYG.bracket (T x) (T y)) z = act.rho (T (act.rho (T x) y)) z -
      act.rho (T (act.rho (T y) x)) z + act.rho (T (LYH.bracket x y)) z := by
    rw [hbr]; simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  rw [act.toRepresentation.derivOp_apply (T x) (T y) z, hrho]; abel

private theorem rbo_T_st_eq (act : Action LYG LYH) (T : H →ₗ[R] G)
    (hT : IsRelativeRotaBaxterOp act 1 T) (x y z : H) :
    T (act.derivOp (T x) (T y) z + act.theta (T y) (T z) x - act.theta (T x) (T z) y +
      LYH.triple x y z) = LYG.triple (T x) (T y) (T z) := by
  have htr := hT.map_triple x y z
  rw [one_mul, one_smul] at htr; exact htr.symm

private def rboPostTriple (act : Action LYG LYH) (T : H →ₗ[R] G) :
    H →ₗ[R] H →ₗ[R] H →ₗ[R] H :=
  LinearMap.mk₂ R
    (fun u v ↦
      { toFun := fun w ↦ act.theta (T v) (T w) u
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp })
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp) (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp) (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp)

private theorem rboPostTriple_apply (act : Action LYG LYH) (T : H →ₗ[R] G) (u v w : H) :
    rboPostTriple act T u v w = act.theta (T v) (T w) u := rfl

/-- Induced post-Lie–Yamaguti algebra on `H` associated to a weight-`1` relative Rota–Baxter
operator `T : H →ₗ[R] G` with respect to an action `act : Action LYG LYH`, with underlying
Lie–Yamaguti algebra `LYH`, binary product `u *_T v = act.rho (T u) v`, and ternary product
`{u, v, w}_T = act.theta (T v) (T w) u`. -/
def rboPostAlgebra (act : Action LYG LYH) (T : H →ₗ[R] G)
    (hT : IsRelativeRotaBaxterOp act 1 T) : PostAlgebra R H where
  toAlgebra := LYH
  postMul := act.rho.comp T
  postTriple := rboPostTriple act T
  postTriple_subBracket_mid' x y z w := by
    have hbr := hT.map_bracket x y
    rw [one_smul] at hbr
    simp only [LinearMap.comp_apply, rboPostTriple_apply, ← hbr]
    exact congrArg (· z) (act.r3 (T x) (T y) (T w))
  postTriple_subBracket_right' x y z w := by
    have hbr := hT.map_bracket z w
    rw [one_smul] at hbr
    simp only [LinearMap.comp_apply, rboPostTriple_apply, ← hbr]
    exact congrArg (· x) (act.r5 (T y) (T z) (T w))
  subTriple_postMul' x y z w := by
    dsimp only
    simp only [LinearMap.comp_apply, rboPostTriple_apply, rbo_d_eq act T hT, rbo_T_st_eq act T hT]
    exact (congrArg (· w) (act.r4 (T x) (T y) (T z))).symm
  postTriple_subTriple_right' x y z w t := by
    dsimp only
    simp only [LinearMap.comp_apply, rboPostTriple_apply, rbo_d_eq act T hT, rbo_T_st_eq act T hT]
    exact congrArg (· x) (act.r7 (T y) (T z) (T w) (T t))
  postD_postTriple' x y z w t := by
    dsimp only
    simp only [LinearMap.comp_apply, rboPostTriple_apply, rbo_d_eq act T hT, rbo_T_st_eq act T hT]
    have h6 := congrArg (· z) (act.r6 (T x) (T y) (T w) (T t))
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply] at h6
    apply eq_of_sub_eq_zero; convert sub_eq_zero.mpr h6 using 1; abel
  postMul_bracket' x y z := act.rho_bracket (T x) y z
  triple_postMul_left_add' x y z w := act.triple_rho_left_add (T x) y z w
  postMul_triple' x y z w := act.rho_triple (T x) y z w
  postTriple_mem_center' x y z := act.theta_mem_center (T y) (T z) x
  postTriple_bracket_left' x y z w := act.theta_bracket_eq_zero (T z) (T w) x y
  postTriple_triple_left' x y z w t := act.theta_triple_eq_zero (T w) (T t) x y z

/-- Underlying Lie–Yamaguti algebra of `act.rboPostAlgebra T hT` is `LYH`. -/
@[simp] theorem rboPostAlgebra_toAlgebra (act : Action LYG LYH) (T : H →ₗ[R] G)
    (hT : IsRelativeRotaBaxterOp act 1 T) : (act.rboPostAlgebra T hT).toAlgebra = LYH := by rfl
/-- Evaluating `postMul` of `act.rboPostAlgebra T hT` yields `act.rho (T u) v`. -/
@[simp, grind =] theorem rboPostAlgebra_postMul_apply (act : Action LYG LYH) (T : H →ₗ[R] G)
    (hT : IsRelativeRotaBaxterOp act 1 T) (u v : H) :
    (act.rboPostAlgebra T hT).postMul u v = act.rho (T u) v := by rfl
/-- Evaluating `postTriple` of `act.rboPostAlgebra T hT` yields `act.theta (T v) (T w) u`. -/
@[simp, grind =] theorem rboPostAlgebra_postTriple_apply (act : Action LYG LYH) (T : H →ₗ[R] G)
    (hT : IsRelativeRotaBaxterOp act 1 T) (u v w : H) :
    (act.rboPostAlgebra T hT).postTriple u v w = act.theta (T v) (T w) u := by rfl
/-- Evaluating `postD` of `act.rboPostAlgebra T hT` yields `act.derivOp (T u) (T v) w`. -/
@[simp, grind =] theorem rboPostAlgebra_postD_apply (act : Action LYG LYH) (T : H →ₗ[R] G)
    (hT : IsRelativeRotaBaxterOp act 1 T) (u v w : H) :
    (act.rboPostAlgebra T hT).postD u v w = act.derivOp (T u) (T v) w := by
  simpa only [PostAlgebra.postD_apply, PostAlgebra.starAssoc_apply, rboPostAlgebra_postTriple_apply,
    rboPostAlgebra_postMul_apply, rboPostAlgebra_toAlgebra] using rbo_d_eq act T hT u v w

/-- Descent Lie–Yamaguti algebra `H_T` associated to a weight-`1` relative Rota–Baxter operator
`T : H →ₗ[R] G`, defined directly on `H` as the sub-adjacent Lie–Yamaguti algebra of
`act.rboPostAlgebra T hT`. -/
def descentAlgebra (act : Action LYG LYH) (T : H →ₗ[R] G)
    (hT : IsRelativeRotaBaxterOp act 1 T) : Algebra R H :=
  (act.rboPostAlgebra T hT).subAdjacent

/-- Definitional equality relating `descentAlgebra` to `subAdjacent` of `rboPostAlgebra`. -/
theorem descentAlgebra_def (act : Action LYG LYH) (T : H →ₗ[R] G)
    (hT : IsRelativeRotaBaxterOp act 1 T) :
    act.descentAlgebra T hT = (act.rboPostAlgebra T hT).subAdjacent := by rfl

/-- Evaluating the binary bracket of `act.descentAlgebra T hT` yields
`act.rho (T u) v - act.rho (T v) u + LYH.bracket u v`. -/
@[simp, grind =] theorem descentAlgebra_bracket_apply (act : Action LYG LYH) (T : H →ₗ[R] G)
    (hT : IsRelativeRotaBaxterOp act 1 T) (u v : H) :
    (act.descentAlgebra T hT).bracket u v =
      act.rho (T u) v - act.rho (T v) u + LYH.bracket u v := by
  rw [descentAlgebra_def, PostAlgebra.subAdjacent_bracket_apply, PostAlgebra.subBracket_apply]
  rfl

/-- Evaluating the ternary bracket of `act.descentAlgebra T hT` yields
`act.derivOp (T u) (T v) w + act.theta (T v) (T w) u - act.theta (T u) (T w) v + LYH.triple u v w`.
-/
@[simp, grind =] theorem descentAlgebra_triple_apply (act : Action LYG LYH) (T : H →ₗ[R] G)
    (hT : IsRelativeRotaBaxterOp act 1 T) (u v w : H) :
    (act.descentAlgebra T hT).triple u v w =
      act.derivOp (T u) (T v) w + act.theta (T v) (T w) u - act.theta (T u) (T w) v +
        LYH.triple u v w := by
  rw [descentAlgebra_def, PostAlgebra.subAdjacent_triple_apply, PostAlgebra.subTriple_apply,
    rboPostAlgebra_postD_apply]
  rfl

/-- A weight-`1` relative Rota–Baxter operator `T : H →ₗ[R] G` is a Lie–Yamaguti homomorphism from
`act.descentAlgebra T hT` into `LYG`. -/
def descentHom (act : Action LYG LYH) (T : H →ₗ[R] G)
    (hT : IsRelativeRotaBaxterOp act 1 T) : Hom (act.descentAlgebra T hT) LYG where
  toLinearMap := T
  map_bracket' u v := by
    rw [descentAlgebra_bracket_apply]
    simpa [one_smul] using (hT.map_bracket u v).symm
  map_triple' u v w := by
    rw [descentAlgebra_triple_apply]
    simpa [one_mul, one_smul] using (hT.map_triple u v w).symm

/-- Evaluating `act.descentHom T hT` at `u` yields `T u`. -/
@[simp, grind =] theorem descentHom_apply (act : Action LYG LYH) (T : H →ₗ[R] G)
    (hT : IsRelativeRotaBaxterOp act 1 T) (u : H) : act.descentHom T hT u = T u := by rfl
/-- The underlying `R`-linear map of `act.descentHom T hT` is `T`. -/
@[simp] theorem descentHom_toLinearMap (act : Action LYG LYH) (T : H →ₗ[R] G)
    (hT : IsRelativeRotaBaxterOp act 1 T) : (act.descentHom T hT : H →ₗ[R] G) = T := by rfl

end RBOConstruction

end Action

/-- Round-trip identity: applying `Action.rboPostAlgebra` to the canonical weight-`1` identity
operator `LinearMap.id` on `P.subAdjacentAction` recovers `P` identically. -/
@[simp] theorem PostAlgebra.rboPostAlgebra_subAdjacentAction_id {R : Type u} {A : Type v}
    [CommRing R] [AddCommGroup A] [Module R A] (P : PostAlgebra R A) :
    P.subAdjacentAction.rboPostAlgebra LinearMap.id P.isRelativeRotaBaxterOp_id = P := by
  ext x y z <;> simp

/-! ### 5. Functoriality of `rboPostAlgebra` and `descentAlgebra` -/

namespace RBOHom

section Functoriality

variable {R : Type u} {G : Type v} {H : Type w}
variable [CommRing R] [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
variable {LYG : Algebra R G} {LYH : Algebra R H}
variable {act : Action LYG LYH} {T' T : H →ₗ[R] G}

/-- A homomorphism `φ : RBOHom act T' T` between weight-`1` relative Rota–Baxter operators induces
a homomorphism `act.rboPostAlgebra T' hT' → act.rboPostAlgebra T hT` of post-Lie–Yamaguti algebras
via `φ.psiH`. -/
def toPostHom (φ : RBOHom act T' T) (hT' : IsRelativeRotaBaxterOp act 1 T')
    (hT : IsRelativeRotaBaxterOp act 1 T) :
    PostHom (act.rboPostAlgebra T' hT') (act.rboPostAlgebra T hT) where
  toHom := φ.psiH
  map_postMul' u v := by
    change φ.psiH (act.rho (T' u) v) = act.rho (T (φ.psiH u)) (φ.psiH v)
    rw [φ.map_rho, φ.comm_op_apply]
  map_postTriple' u v w := by
    change φ.psiH (act.theta (T' v) (T' w) u) = act.theta (T (φ.psiH v)) (T (φ.psiH w)) (φ.psiH u)
    rw [φ.map_theta, φ.comm_op_apply, φ.comm_op_apply]

/-- Evaluating `φ.toPostHom hT' hT` at `u` yields `φ.psiH u`. -/
@[simp, grind =] theorem toPostHom_apply (φ : RBOHom act T' T)
    (hT' : IsRelativeRotaBaxterOp act 1 T') (hT : IsRelativeRotaBaxterOp act 1 T) (u : H) :
    φ.toPostHom hT' hT u = φ.psiH u := by rfl
/-- `RBOHom.toPostHom` preserves the identity morphism. -/
@[simp] theorem toPostHom_id (hT : IsRelativeRotaBaxterOp act 1 T) :
    (RBOHom.id act T).toPostHom hT hT = PostHom.id := by ext u; simp
/-- `RBOHom.toPostHom` preserves composition of morphisms. -/
theorem toPostHom_comp {T₁ T₂ T₃ : H →ₗ[R] G}
    (φ : RBOHom act T₂ T₃) (ψ : RBOHom act T₁ T₂)
    (hT₁ : IsRelativeRotaBaxterOp act 1 T₁) (hT₂ : IsRelativeRotaBaxterOp act 1 T₂)
    (hT₃ : IsRelativeRotaBaxterOp act 1 T₃) :
    (φ.comp ψ).toPostHom hT₁ hT₃ = (φ.toPostHom hT₂ hT₃).comp (ψ.toPostHom hT₁ hT₂) := by
  ext u; simp

/-- A homomorphism `φ : RBOHom act T' T` between weight-`1` relative Rota–Baxter operators induces
a homomorphism `act.descentAlgebra T' hT' → act.descentAlgebra T hT` of descent Lie–Yamaguti
algebras via `φ.psiH`. -/
def toDescentHom (φ : RBOHom act T' T) (hT' : IsRelativeRotaBaxterOp act 1 T')
    (hT : IsRelativeRotaBaxterOp act 1 T) :
    Hom (act.descentAlgebra T' hT') (act.descentAlgebra T hT) :=
  (φ.toPostHom hT' hT).toSubAdjacentHom

/-- Evaluating `φ.toDescentHom hT' hT` at `u` yields `φ.psiH u`. -/
@[simp, grind =] theorem toDescentHom_apply (φ : RBOHom act T' T)
    (hT' : IsRelativeRotaBaxterOp act 1 T') (hT : IsRelativeRotaBaxterOp act 1 T) (u : H) :
    φ.toDescentHom hT' hT u = φ.psiH u := by rfl

/-- Intertwining square `descentHom T hT ∘ φ.toDescentHom = φ.psiG ∘ descentHom T' hT'`. -/
theorem descentHom_comp_toDescentHom (φ : RBOHom act T' T)
    (hT' : IsRelativeRotaBaxterOp act 1 T') (hT : IsRelativeRotaBaxterOp act 1 T) :
    (act.descentHom T hT).comp (φ.toDescentHom hT' hT) =
      φ.psiG.comp (act.descentHom T' hT') := by
  ext u
  simp only [Hom.comp_apply, Action.descentHom_apply, toDescentHom_apply]
  exact (φ.comm_op_apply u).symm

end Functoriality

end RBOHom

namespace RBOEquiv

section Functoriality

variable {R : Type u} {G : Type v} {H : Type w}
variable [CommRing R] [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
variable {LYG : Algebra R G} {LYH : Algebra R H}
variable {act : Action LYG LYH} {T' T : H →ₗ[R] G}

/-- An equivalence `e : RBOEquiv act T' T` between weight-`1` relative Rota–Baxter operators
induces an equivalence `act.rboPostAlgebra T' hT' ≃ act.rboPostAlgebra T hT` of post-Lie–Yamaguti
algebras via `e.psiH`. -/
def toPostEquiv (e : RBOEquiv act T' T) (hT' : IsRelativeRotaBaxterOp act 1 T')
    (hT : IsRelativeRotaBaxterOp act 1 T) :
    PostEquiv (act.rboPostAlgebra T' hT') (act.rboPostAlgebra T hT) where
  toLYEquiv := e.psiH
  map_postMul' u v := by
    change e.psiH (act.rho (T' u) v) = act.rho (T (e.psiH u)) (e.psiH v)
    rw [e.map_rho, e.comm_op_apply]
  map_postTriple' u v w := by
    change e.psiH (act.theta (T' v) (T' w) u) = act.theta (T (e.psiH v)) (T (e.psiH w)) (e.psiH u)
    rw [e.map_theta, e.comm_op_apply, e.comm_op_apply]

/-- Evaluating `e.toPostEquiv hT' hT` at `u` yields `e.psiH u`. -/
@[simp, grind =] theorem toPostEquiv_apply (e : RBOEquiv act T' T)
    (hT' : IsRelativeRotaBaxterOp act 1 T') (hT : IsRelativeRotaBaxterOp act 1 T) (u : H) :
    e.toPostEquiv hT' hT u = e.psiH u := by rfl
/-- Evaluating `(e.toPostEquiv hT' hT).symm` at `u` yields `e.psiH.symm u`. -/
@[simp, grind =] theorem toPostEquiv_symm_apply (e : RBOEquiv act T' T)
    (hT' : IsRelativeRotaBaxterOp act 1 T') (hT : IsRelativeRotaBaxterOp act 1 T) (u : H) :
    (e.toPostEquiv hT' hT).symm u = e.psiH.symm u := by
  apply EquivLike.injective (e.toPostEquiv hT' hT)
  rw [PostEquiv.apply_symm_apply, toPostEquiv_apply, Equiv.apply_symm_apply]
/-- The underlying `PostHom` of `e.toPostEquiv hT' hT` is `e.toRBOHom.toPostHom hT' hT`. -/
@[simp] theorem toPostEquiv_toPostHom (e : RBOEquiv act T' T)
    (hT' : IsRelativeRotaBaxterOp act 1 T') (hT : IsRelativeRotaBaxterOp act 1 T) :
    (e.toPostEquiv hT' hT).toPostHom = e.toRBOHom.toPostHom hT' hT := by
  ext u; simp [PostEquiv.toPostHom_apply]

/-- An equivalence `e : RBOEquiv act T' T` between weight-`1` relative Rota–Baxter operators
induces an equivalence `act.descentAlgebra T' hT' ≃ act.descentAlgebra T hT` of descent
Lie–Yamaguti algebras via `e.psiH`. -/
def toDescentEquiv (e : RBOEquiv act T' T) (hT' : IsRelativeRotaBaxterOp act 1 T')
    (hT : IsRelativeRotaBaxterOp act 1 T) :
    Equiv (act.descentAlgebra T' hT') (act.descentAlgebra T hT) :=
  (e.toPostEquiv hT' hT).toSubAdjacentEquiv

/-- Evaluating `e.toDescentEquiv hT' hT` at `u` yields `e.psiH u`. -/
@[simp, grind =] theorem toDescentEquiv_apply (e : RBOEquiv act T' T)
    (hT' : IsRelativeRotaBaxterOp act 1 T') (hT : IsRelativeRotaBaxterOp act 1 T) (u : H) :
    e.toDescentEquiv hT' hT u = e.psiH u := by rfl
/-- Evaluating `(e.toDescentEquiv hT' hT).symm` at `u` yields `e.psiH.symm u`. -/
@[simp, grind =] theorem toDescentEquiv_symm_apply (e : RBOEquiv act T' T)
    (hT' : IsRelativeRotaBaxterOp act 1 T') (hT : IsRelativeRotaBaxterOp act 1 T) (u : H) :
    (e.toDescentEquiv hT' hT).symm u = e.psiH.symm u := by
  apply EquivLike.injective (e.toDescentEquiv hT' hT)
  rw [Equiv.apply_symm_apply, toDescentEquiv_apply, Equiv.apply_symm_apply]
/-- The underlying `Hom` of `e.toDescentEquiv hT' hT` is `e.toRBOHom.toDescentHom hT' hT`. -/
@[simp] theorem toDescentEquiv_toHom (e : RBOEquiv act T' T)
    (hT' : IsRelativeRotaBaxterOp act 1 T') (hT : IsRelativeRotaBaxterOp act 1 T) :
    (e.toDescentEquiv hT' hT).toHom = e.toRBOHom.toDescentHom hT' hT := by
  ext u; simp [Equiv.toHom_apply]

end Functoriality

end RBOEquiv

end LieYamaguti
