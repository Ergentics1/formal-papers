module

public import PaperLib.Algebra.NonAssociative.LieYamaguti.Representation
public import PaperLib.Algebra.NonAssociative.LieYamaguti.Ideal
public import PaperLib.Geometry.Lie.ComplexProduct

/-!
# Nijenhuis Operators, Actions, Semidirect Products, and Relative Rota-Baxter Operators

This module develops the theory of Nijenhuis operators, Lie-Yamaguti algebra actions, semidirect
products, and relative Rota-Baxter operators of arbitrary weight on the bundled carrier
`LieYamaguti.Algebra R G` over an arbitrary commutative ring `R`:

1. **Nijenhuis operators**: `LieYamaguti.IsNijenhuisOp`, combining binary Nijenhuis torsion
   vanishing (`LinearMap.nijenhuisTorsion`) with the cubic ternary Nijenhuis identity.
2. **Actions**: `LieYamaguti.Action`, representations of `LYG` on `H` where `rho x` acts by
   derivations of `LYH.bracket` with ternary compatibility (`triple (rho x u) v w +
   triple u (rho x v) w = 0` and `rho x (triple u v w) = triple u v (rho x w)`), while `theta`
   lands in `LYH.center` and annihilates both brackets of `LYH`, including `Action.ofIsAbelian`,
   `Action.adjointAction`, `Action.adjointActionOfLie`, and `Action.adjoint_isAction_iff`.
3. **Semidirect products**: `Action.semidirect` and `Representation.semidirect` directly on
   `G × H` and `G × V`, together with `Action.semidirect_exists_algebra_iff` and
   `Representation.semidirect_exists_algebra_iff` characterizing actions and representations via
   semidirect product Lie-Yamaguti structures.
4. **Relative Rota-Baxter operators and morphisms**: `LieYamaguti.IsRelativeRotaBaxterOp` of
   arbitrary weight `wt : R`, together with `LieYamaguti.RBOHom` (including automatic `derivOp`
   equivariance `RBOHom.map_derivOp`) and `LieYamaguti.RBOEquiv`.
5. **Graph, Nijenhuis lift, and projection characterizations**: `Action.graphSubmodule`,
   `Action.graphSubalgebra`, `isRelativeRotaBaxterOp_one_iff_graphSubmodule`,
   `Action.nijenhuisLift`, `isNijenhuisOp_nijenhuisLift_iff`, `Action.positiveNijenhuisLift`,
   `isNijenhuisOp_positiveNijenhuisLift_iff_of_isAbelian`, and
   `isRelativeRotaBaxterOp_projection_of_isCompl`.

All results are proved under standard Lean axioms.

## Main declarations

- `LieYamaguti.IsNijenhuisOp`, `LieYamaguti.isNijenhuisOp_iff_nijenhuisTorsion`,
  `LieYamaguti.isNijenhuisOp_zero`, `LieYamaguti.isNijenhuisOp_id`.
- `LieYamaguti.Action`, `LieYamaguti.Action.ofIsAbelian`, `LieYamaguti.Action.adjointAction`,
  `LieYamaguti.Action.adjointActionOfLie`, `LieYamaguti.Action.adjoint_isAction_iff`.
- `LieYamaguti.Action.semidirect`, `LieYamaguti.Action.semidirect_exists_algebra_iff`,
  `LieYamaguti.Representation.semidirect`,
  `LieYamaguti.Representation.semidirect_exists_algebra_iff`.
- `LieYamaguti.IsRelativeRotaBaxterOp`, `LieYamaguti.RBOHom`, `LieYamaguti.RBOHom.map_derivOp`,
  `LieYamaguti.RBOEquiv`, `LieYamaguti.RBOEquiv.ofBijective`.
- `LieYamaguti.Action.graphSubmodule`, `LieYamaguti.Action.graphSubalgebra`,
  `LieYamaguti.isRelativeRotaBaxterOp_one_iff_graphSubmodule`.
- `LieYamaguti.Action.nijenhuisLift`, `LieYamaguti.isNijenhuisOp_nijenhuisLift_iff`,
  `LieYamaguti.Action.positiveNijenhuisLift`,
  `LieYamaguti.isNijenhuisOp_positiveNijenhuisLift_iff`,
  `LieYamaguti.isNijenhuisOp_positiveNijenhuisLift_iff_of_isAbelian`,
  `LieYamaguti.isRelativeRotaBaxterOp_projection_of_isCompl`.
-/

public section

universe u v w

namespace LieYamaguti

/-! ### 1. Nijenhuis operators on Lie-Yamaguti algebras -/

section Nijenhuis

variable {R : Type u} {G : Type v} [CommRing R] [AddCommGroup G] [Module R G]

/-- An `R`-linear endomorphism `N : Module.End R G` is a *Nijenhuis operator* on a Lie-Yamaguti
algebra `LY : Algebra R G` if it satisfies both the binary Nijenhuis torsion identity and the
cubic ternary Nijenhuis identity. -/
def IsNijenhuisOp (LY : Algebra R G) (N : Module.End R G) : Prop :=
  (∀ x y : G,
    LY.bracket (N x) (N y) =
      N (LY.bracket (N x) y + LY.bracket x (N y) - N (LY.bracket x y))) ∧
  (∀ x y z : G,
    LY.triple (N x) (N y) (N z) =
      N (LY.triple (N x) (N y) z + LY.triple (N x) y (N z) + LY.triple x (N y) (N z) -
        N (LY.triple (N x) y z + LY.triple x (N y) z + LY.triple x y (N z)) +
        N (N (LY.triple x y z))))

/-- Definitional characterization of `LieYamaguti.IsNijenhuisOp`. -/
theorem isNijenhuisOp_def (LY : Algebra R G) (N : Module.End R G) :
    IsNijenhuisOp LY N ↔
      (∀ x y : G,
        LY.bracket (N x) (N y) =
          N (LY.bracket (N x) y + LY.bracket x (N y) - N (LY.bracket x y))) ∧
      (∀ x y z : G,
        LY.triple (N x) (N y) (N z) =
          N (LY.triple (N x) (N y) z + LY.triple (N x) y (N z) + LY.triple x (N y) (N z) -
            N (LY.triple (N x) y z + LY.triple x (N y) z + LY.triple x y (N z)) +
            N (N (LY.triple x y z)))) :=
  Iff.rfl

/-- Simplification characterization of `LieYamaguti.IsNijenhuisOp`. -/
@[simp] theorem isNijenhuisOp_iff (LY : Algebra R G) (N : Module.End R G) :
    IsNijenhuisOp LY N ↔
      (∀ x y : G,
        LY.bracket (N x) (N y) =
          N (LY.bracket (N x) y + LY.bracket x (N y) - N (LY.bracket x y))) ∧
      (∀ x y z : G,
        LY.triple (N x) (N y) (N z) =
          N (LY.triple (N x) (N y) z + LY.triple (N x) y (N z) + LY.triple x (N y) (N z) -
            N (LY.triple (N x) y z + LY.triple x (N y) z + LY.triple x y (N z)) +
            N (N (LY.triple x y z)))) :=
  Iff.rfl

/-- Equivalence expressing the binary condition of `IsNijenhuisOp` via
`LinearMap.nijenhuisTorsion`. -/
theorem isNijenhuisOp_iff_nijenhuisTorsion (LY : Algebra R G) (N : Module.End R G) :
    IsNijenhuisOp LY N ↔
      LinearMap.nijenhuisTorsion LY.bracket N = 0 ∧
      (∀ x y z : G,
        LY.triple (N x) (N y) (N z) =
          N (LY.triple (N x) (N y) z + LY.triple (N x) y (N z) + LY.triple x (N y) (N z) -
            N (LY.triple (N x) y z + LY.triple x (N y) z + LY.triple x y (N z)) +
            N (N (LY.triple x y z)))) := by
  rw [isNijenhuisOp_def, and_congr_left_iff]
  intro _
  refine ⟨fun h ↦ LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_, fun h x y ↦ ?_⟩
  · simp only [LinearMap.nijenhuisTorsion_apply, LinearMap.zero_apply, h x y, map_sub, map_add]
    abel
  · have hxy := LinearMap.congr_fun₂ h x y
    simp only [LinearMap.nijenhuisTorsion_apply, LinearMap.zero_apply] at hxy
    rw [← sub_eq_zero, ← hxy, map_sub, map_add]
    abel

/-- The zero endomorphism is a Nijenhuis operator on any Lie-Yamaguti algebra. -/
theorem isNijenhuisOp_zero (LY : Algebra R G) : IsNijenhuisOp LY (0 : Module.End R G) := by
  simp [isNijenhuisOp_iff]

/-- The identity endomorphism is a Nijenhuis operator on any Lie-Yamaguti algebra. -/
theorem isNijenhuisOp_id (LY : Algebra R G) : IsNijenhuisOp LY (LinearMap.id : Module.End R G) := by
  rw [isNijenhuisOp_iff]
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩ <;> simp

end Nijenhuis

/-! ### 2. Actions of a Lie-Yamaguti algebra on another -/

/-- An *action* of a Lie-Yamaguti algebra `LYG : Algebra R G` on a Lie-Yamaguti algebra
`LYH : Algebra R H` is a representation of `LYG` on `H` such that each `rho x` is a derivation of
`LYH.bracket` satisfying ternary compatibility (`triple (rho x u) v w + triple u (rho x v) w = 0`
and `rho x (triple u v w) = triple u v (rho x w)`), while `theta x y` lands in `LYH.center` and
annihilates both brackets of `LYH`. These are the exact necessary and sufficient conditions for
the semidirect product `Action.semidirect` on `G × H` to be a Lie-Yamaguti algebra. -/
structure Action {R : Type u} {G : Type v} {H : Type w} [CommRing R]
    [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
    (LYG : Algebra R G) (LYH : Algebra R H) extends Representation LYG H where
  /-- `rho x` is a derivation of the binary bracket `LYH.bracket`. -/
  rho_bracket' : ∀ (x : G) (u v : H),
    rho x (LYH.bracket u v) = LYH.bracket (rho x u) v + LYH.bracket u (rho x v)
  /-- Left-slot ternary skew-compatibility for `rho x` on `LYH.triple`. -/
  triple_rho_left_add' : ∀ (x : G) (u v w : H),
    LYH.triple (rho x u) v w + LYH.triple u (rho x v) w = 0
  /-- Right-slot commutation of `rho x` with `LYH.triple`. -/
  rho_triple' : ∀ (x : G) (u v w : H),
    rho x (LYH.triple u v w) = LYH.triple u v (rho x w)
  /-- Image of `theta x y` lies in `LYH.center`. -/
  theta_mem_center' : ∀ (x y : G) (u : H), theta x y u ∈ LYH.center
  /-- `theta x y` annihilates binary brackets on `LYH`. -/
  theta_bracket_eq_zero' : ∀ (x y : G) (u v : H), theta x y (LYH.bracket u v) = 0
  /-- `theta x y` annihilates ternary brackets on `LYH`. -/
  theta_triple_eq_zero' : ∀ (x y : G) (u v w : H), theta x y (LYH.triple u v w) = 0

namespace Action

section Basic

variable {R : Type u} {G : Type v} {H : Type w} [CommRing R]
variable [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
variable {LYG : Algebra R G} {LYH : Algebra R H}

/-- Two actions with equal `rho` and `theta` maps are equal. -/
@[ext] theorem ext {act₁ act₂ : Action LYG LYH}
    (hρ : act₁.rho = act₂.rho) (hθ : act₁.theta = act₂.theta) : act₁ = act₂ := by
  have hrep : act₁.toRepresentation = act₂.toRepresentation := Representation.ext hρ hθ
  cases act₁; cases act₂; congr

/-- `act.rho x` is a derivation of `LYH.bracket`. -/
theorem rho_bracket (act : Action LYG LYH) (x : G) (u v : H) :
    act.rho x (LYH.bracket u v) = LYH.bracket (act.rho x u) v + LYH.bracket u (act.rho x v) :=
  act.rho_bracket' x u v
/-- Left-slot ternary skew-compatibility for `act.rho x` on `LYH.triple`. -/
theorem triple_rho_left_add (act : Action LYG LYH) (x : G) (u v w : H) :
    LYH.triple (act.rho x u) v w + LYH.triple u (act.rho x v) w = 0 :=
  act.triple_rho_left_add' x u v w
/-- Right-slot commutation of `act.rho x` with `LYH.triple`. -/
theorem rho_triple (act : Action LYG LYH) (x : G) (u v w : H) :
    act.rho x (LYH.triple u v w) = LYH.triple u v (act.rho x w) :=
  act.rho_triple' x u v w
/-- `act.rho x` is a derivation of `LYH.triple`. -/
theorem rho_triple_deriv (act : Action LYG LYH) (x : G) (u v w : H) :
    act.rho x (LYH.triple u v w) =
      LYH.triple (act.rho x u) v w + LYH.triple u (act.rho x v) w +
        LYH.triple u v (act.rho x w) := by
  rw [act.triple_rho_left_add x u v w, zero_add, act.rho_triple x u v w]
/-- Image of `act.theta x y` lies in `LYH.center`. -/
theorem theta_mem_center (act : Action LYG LYH) (x y : G) (u : H) :
    act.theta x y u ∈ LYH.center :=
  act.theta_mem_center' x y u
/-- `act.theta x y` annihilates binary brackets on `LYH`. -/
@[simp] theorem theta_bracket_eq_zero (act : Action LYG LYH) (x y : G) (u v : H) :
    act.theta x y (LYH.bracket u v) = 0 := act.theta_bracket_eq_zero' x y u v
/-- `act.theta x y` annihilates ternary brackets on `LYH`. -/
@[simp] theorem theta_triple_eq_zero (act : Action LYG LYH) (x y : G) (u v w : H) :
    act.theta x y (LYH.triple u v w) = 0 := act.theta_triple_eq_zero' x y u v w
/-- Binary bracket with `act.theta x y u` on the left vanishes. -/
@[simp] theorem bracket_theta_left (act : Action LYG LYH) (x y : G) (u v : H) :
    LYH.bracket (act.theta x y u) v = 0 :=
  LYH.bracket_eq_zero_of_mem_center (act.theta_mem_center x y u) v
/-- Binary bracket with `act.theta x y v` on the right vanishes. -/
@[simp] theorem bracket_theta_right (act : Action LYG LYH) (x y : G) (u v : H) :
    LYH.bracket u (act.theta x y v) = 0 :=
  LYH.bracket_eq_zero_right_of_mem_center (act.theta_mem_center x y v) u
/-- Ternary bracket with `act.theta x y u` in the first slot vanishes. -/
@[simp] theorem triple_theta_left (act : Action LYG LYH) (x y : G) (u v w : H) :
    LYH.triple (act.theta x y u) v w = 0 :=
  LYH.triple_eq_zero_left_of_mem_center (act.theta_mem_center x y u) v w
/-- Ternary bracket with `act.theta x y v` in the middle slot vanishes. -/
@[simp] theorem triple_theta_mid (act : Action LYG LYH) (x y : G) (u v w : H) :
    LYH.triple u (act.theta x y v) w = 0 :=
  LYH.triple_eq_zero_mid_of_mem_center (act.theta_mem_center x y v) u w
/-- Ternary bracket with `act.theta x y w` in the third slot vanishes. -/
@[simp] theorem triple_theta_right (act : Action LYG LYH) (x y : G) (u v w : H) :
    LYH.triple u v (act.theta x y w) = 0 :=
  LYH.triple_eq_zero_right_of_mem_center (act.theta_mem_center x y w) u v

/-- `act.derivOp x y` is a derivation of `LYH.bracket`. -/
theorem derivOp_bracket (act : Action LYG LYH) (x y : G) (u v : H) :
    act.derivOp x y (LYH.bracket u v) =
      LYH.bracket (act.derivOp x y u) v + LYH.bracket u (act.derivOp x y v) := by
  simp only [act.derivOp_apply, act.theta_bracket_eq_zero, act.rho_bracket, map_add, map_sub,
    LinearMap.add_apply, LinearMap.sub_apply, act.bracket_theta_left, act.bracket_theta_right]
  abel

/-- Left-slot ternary skew-compatibility for `act.derivOp x y` on `LYH.triple`. -/
theorem triple_derivOp_left_add (act : Action LYG LYH) (x y : G) (u v w : H) :
    LYH.triple (act.derivOp x y u) v w + LYH.triple u (act.derivOp x y v) w = 0 := by
  have hxy : LYH.triple (act.rho x (act.rho y u)) v w =
      LYH.triple u (act.rho y (act.rho x v)) w := by
    have h1 := act.triple_rho_left_add x (act.rho y u) v w
    have h2 := act.triple_rho_left_add y u (act.rho x v) w
    apply eq_of_sub_eq_zero
    convert sub_eq_zero.mpr (h1.trans h2.symm) using 1
    abel
  have hyx : LYH.triple (act.rho y (act.rho x u)) v w =
      LYH.triple u (act.rho x (act.rho y v)) w := by
    have h1 := act.triple_rho_left_add y (act.rho x u) v w
    have h2 := act.triple_rho_left_add x u (act.rho y v) w
    apply eq_of_sub_eq_zero
    convert sub_eq_zero.mpr (h1.trans h2.symm) using 1
    abel
  have hbr := act.triple_rho_left_add (LYG.bracket x y) u v w
  simp only [act.derivOp_apply, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
    act.triple_theta_left, act.triple_theta_mid, hxy, hyx]
  apply eq_of_sub_eq_zero
  convert neg_eq_zero.mpr hbr using 1
  abel

/-- Right-slot commutation of `act.derivOp x y` with `LYH.triple`. -/
theorem derivOp_triple (act : Action LYG LYH) (x y : G) (u v w : H) :
    act.derivOp x y (LYH.triple u v w) = LYH.triple u v (act.derivOp x y w) := by
  simp only [act.derivOp_apply, act.theta_triple_eq_zero, act.rho_triple, map_add, map_sub,
    act.triple_theta_right]

/-- `act.derivOp x y` is a derivation of `LYH.triple`. -/
theorem derivOp_triple_deriv (act : Action LYG LYH) (x y : G) (u v w : H) :
    act.derivOp x y (LYH.triple u v w) =
      LYH.triple (act.derivOp x y u) v w + LYH.triple u (act.derivOp x y v) w +
        LYH.triple u v (act.derivOp x y w) := by
  rw [act.triple_derivOp_left_add x y u v w, zero_add, act.derivOp_triple x y u v w]

/-- Any representation of `LYG` on an abelian Lie-Yamaguti algebra `LYH` is an action. -/
def ofIsAbelian (hH : LYH.IsAbelian) (rep : Representation LYG H) : Action LYG LYH where
  toRepresentation := rep
  rho_bracket' _ u v := by
    rw [hH.bracket_eq_zero u v, hH.bracket_eq_zero, hH.bracket_eq_zero, map_zero, add_zero]
  triple_rho_left_add' _ _ _ _ := by rw [hH.triple_eq_zero, hH.triple_eq_zero, add_zero]
  rho_triple' _ u v w := by rw [hH.triple_eq_zero u v w, hH.triple_eq_zero, map_zero]
  theta_mem_center' _ _ _ := by
    rw [LYH.isAbelian_iff_center_eq_top.mp hH]; exact Ideal.mem_top _
  theta_bracket_eq_zero' _ _ u v := by rw [hH.bracket_eq_zero u v, map_zero]
  theta_triple_eq_zero' _ _ u v w := by rw [hH.triple_eq_zero u v w, map_zero]

/-- The underlying representation of `Action.ofIsAbelian hH rep` is `rep`. -/
@[simp] theorem ofIsAbelian_toRepresentation (hH : LYH.IsAbelian) (rep : Representation LYG H) :
    (ofIsAbelian hH rep).toRepresentation = rep := by rfl

/-- The adjoint representation `Representation.adjoint LY` is an action of `LY` on itself whenever
`LY.derived ≤ LY.center`. -/
def adjointAction {LY : Algebra R G} (h : LY.derived ≤ LY.center) : Action LY LY where
  toRepresentation := Representation.adjoint LY
  rho_bracket' x u v := by
    simp only [Representation.adjoint_rho_apply]
    rw [LY.bracket_eq_zero_right_of_mem_center (h (LY.bracket_mem_derived u v)) x,
      LY.bracket_eq_zero_of_mem_center (h (LY.bracket_mem_derived x u)) v,
      LY.bracket_eq_zero_right_of_mem_center (h (LY.bracket_mem_derived x v)) u, add_zero]
  triple_rho_left_add' x u v w := by
    simp only [Representation.adjoint_rho_apply]
    rw [LY.triple_eq_zero_left_of_mem_center (h (LY.bracket_mem_derived x u)) v w,
      LY.triple_eq_zero_mid_of_mem_center (h (LY.bracket_mem_derived x v)) u w, add_zero]
  rho_triple' x u v w := by
    simp only [Representation.adjoint_rho_apply]
    rw [LY.bracket_eq_zero_right_of_mem_center (h (LY.triple_mem_derived u v w)) x,
      LY.triple_eq_zero_right_of_mem_center (h (LY.bracket_mem_derived x w)) u v]
  theta_mem_center' x y u := by
    rw [Representation.adjoint_theta_apply]; exact h (LY.triple_mem_derived u x y)
  theta_bracket_eq_zero' x y u v := by
    rw [Representation.adjoint_theta_apply]
    exact LY.triple_eq_zero_left_of_mem_center (h (LY.bracket_mem_derived u v)) x y
  theta_triple_eq_zero' x y u v w := by
    rw [Representation.adjoint_theta_apply]
    exact LY.triple_eq_zero_left_of_mem_center (h (LY.triple_mem_derived u v w)) x y

/-- The underlying representation of `Action.adjointAction h` is `Representation.adjoint LY`. -/
@[simp] theorem adjointAction_toRepresentation {LY : Algebra R G} (h : LY.derived ≤ LY.center) :
    (adjointAction h).toRepresentation = Representation.adjoint LY := by rfl
/-- Evaluating `(Action.adjointAction h).rho` gives `LY.bracket`. -/
theorem adjointAction_rho_apply {LY : Algebra R G} (h : LY.derived ≤ LY.center) (x y : G) :
    (adjointAction h).rho x y = LY.bracket x y := by simp
/-- Evaluating `(Action.adjointAction h).theta` gives `LY.triple z x y`. -/
theorem adjointAction_theta_apply {LY : Algebra R G} (h : LY.derived ≤ LY.center)
    (x y z : G) : (adjointAction h).theta x y z = LY.triple z x y := by simp
/-- Evaluating `(Action.adjointAction h).derivOp` gives `LY.triple x y z`. -/
theorem adjointAction_derivOp_apply {LY : Algebra R G} (h : LY.derived ≤ LY.center)
    (x y z : G) : (adjointAction h).derivOp x y z = LY.triple x y z := by simp

/-- On any Lie algebra (a Lie-Yamaguti algebra with vanishing ternary bracket), the adjoint
representation `Representation.adjoint LY` is an `Action LY LY`, with no centrality assumption. -/
def adjointActionOfLie {LY : Algebra R G} (h : ∀ x y z : G, LY.triple x y z = 0) :
    Action LY LY where
  toRepresentation := Representation.adjoint LY
  rho_bracket' x u v := by
    simp only [Representation.adjoint_rho_apply]
    have hj := LY.jacobi_add_triple x u v
    rw [h x u v, h u v x, h v x u, add_zero, add_zero, add_zero,
      LY.bracket_skew (LY.bracket u v) x, LY.bracket_skew (LY.bracket v x) u,
      LY.bracket_skew v x, map_neg] at hj
    apply eq_of_sub_eq_zero
    convert neg_eq_zero.mpr hj using 1
    abel
  triple_rho_left_add' _ _ _ _ := by rw [h, h, add_zero]
  rho_triple' _ u v w := by rw [h u v w, h, map_zero]
  theta_mem_center' x y u := by
    rw [Representation.adjoint_theta_apply, h u x y]
    exact zero_mem _
  theta_bracket_eq_zero' x y u v := by rw [Representation.adjoint_theta_apply, h]
  theta_triple_eq_zero' x y u v w := by rw [Representation.adjoint_theta_apply, h]

/-- The underlying representation of `Action.adjointActionOfLie h` is
`Representation.adjoint LY`. -/
@[simp] theorem adjointActionOfLie_toRepresentation {LY : Algebra R G}
    (h : ∀ x y z : G, LY.triple x y z = 0) :
    (adjointActionOfLie h).toRepresentation = Representation.adjoint LY := by rfl

/-- The adjoint representation `Representation.adjoint LY` extends to an `Action LY LY` if and
only if every ternary bracket lies in `LY.center`, ternary brackets annihilate binary brackets in
the first slot, and the cyclic ternary sum vanishes (equivalently `LY.bracket` satisfies the
Jacobi identity). -/
theorem adjoint_isAction_iff (LY : Algebra R G) :
    (∃ act : Action LY LY, act.toRepresentation = Representation.adjoint LY) ↔
      (∀ u v w : G, LY.triple u v w ∈ LY.center) ∧
      (∀ u v x y : G, LY.triple (LY.bracket u v) x y = 0) ∧
      (∀ u v w : G, LY.triple u v w + LY.triple v w u + LY.triple w u v = 0) := by
  constructor
  · rintro ⟨act, hrep⟩
    refine ⟨fun u v w ↦ ?_, fun u v x y ↦ ?_, fun u v w ↦ ?_⟩
    · have h := act.theta_mem_center v w u
      rwa [hrep, Representation.adjoint_theta_apply] at h
    · have h := act.theta_bracket_eq_zero x y u v
      rwa [hrep, Representation.adjoint_theta_apply] at h
    · have h := act.rho_bracket u v w
      simp only [hrep, Representation.adjoint_rho_apply] at h
      have hj := LY.jacobi_add_triple u v w
      rw [LY.bracket_skew (LY.bracket v w) u, LY.bracket_skew (LY.bracket w u) v,
        LY.bracket_skew w u, map_neg, h] at hj
      convert hj using 1
      abel
  · rintro ⟨hc, htb, hcyc⟩
    refine ⟨{
      toRepresentation := Representation.adjoint LY
      rho_bracket' := fun x u v ↦ by
        simp only [Representation.adjoint_rho_apply]
        have hj := LY.jacobi_add_triple x u v
        rw [hcyc x u v, add_zero, LY.bracket_skew (LY.bracket u v) x,
          LY.bracket_skew (LY.bracket v x) u, LY.bracket_skew v x, map_neg] at hj
        apply eq_of_sub_eq_zero
        convert neg_eq_zero.mpr hj using 1
        abel
      triple_rho_left_add' := fun x u v w ↦ by
        simp only [Representation.adjoint_rho_apply]
        have hc2 := LY.triple_bracket_cycle x u v w
        rw [htb u v x w, add_zero, LY.triple_skew_left (LY.bracket v x) u w,
          LY.bracket_skew v x, map_neg] at hc2
        simpa [neg_neg] using hc2
      rho_triple' := fun x u v w ↦ by
        simp only [Representation.adjoint_rho_apply]
        have h3 := LY.triple_bracket_right u v x w
        rw [LY.bracket_eq_zero_of_mem_center (hc u v x) w, zero_add] at h3
        exact h3.symm
      theta_mem_center' := fun x y u ↦ by
        rw [Representation.adjoint_theta_apply]; exact hc u x y
      theta_bracket_eq_zero' := fun x y u v ↦ by
        rw [Representation.adjoint_theta_apply]; exact htb u v x y
      theta_triple_eq_zero' := fun x y u v w ↦ by
        rw [Representation.adjoint_theta_apply]
        exact LY.triple_eq_zero_left_of_mem_center (hc u v w) x y }, rfl⟩

end Basic

/-! ### 3. Semidirect product Lie-Yamaguti algebras -/

section Semidirect

variable {R : Type u} {G : Type v} {H : Type w} [CommRing R]
variable [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
variable {LYG : Algebra R G} {LYH : Algebra R H}

private lemma derivOp_triple_add_aux (rep : Representation LYG H) (u v x y : G) :
    rep.derivOp (LYG.triple u v x) y + rep.derivOp x (LYG.triple u v y) =
      rep.derivOp u v ∘ₗ rep.derivOp x y - rep.derivOp x y ∘ₗ rep.derivOp u v := by
  ext w
  have m1 := congrArg (fun f : Module.End R H ↦ f w) (rep.r6 u v x y)
  have m2 := congrArg (fun f : Module.End R H ↦ f w) (rep.r6 u v y x)
  have r1 := congrArg (fun f : Module.End R H ↦ f (rep.rho y w)) (rep.r4 u v x)
  have r2 := congrArg (fun f : Module.End R H ↦ f w) (rep.r4 u v x)
  have r3 := congrArg (fun f : Module.End R H ↦ f (rep.rho x w)) (rep.r4 u v y)
  have r4 := congrArg (fun f : Module.End R H ↦ f w) (rep.r4 u v y)
  have r5 := congrArg (fun f : Module.End R H ↦ f w) (rep.r4 u v (LYG.bracket x y))
  have l3 := congrArg (fun g ↦ rep.rho g w) (LYG.triple_bracket_right u v x y)
  rw [map_add] at l3
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply]
    at m1 m2 r1 r2 r3 r4 r5 l3 ⊢
  have rw1 : rep.rho (LYG.triple u v x) (rep.rho y w) =
      rep.derivOp u v (rep.rho x (rep.rho y w)) - rep.rho x (rep.derivOp u v (rep.rho y w)) :=
    r1.symm
  have rw2 : rep.rho x (rep.rho (LYG.triple u v y) w) =
      rep.rho x (rep.derivOp u v (rep.rho y w)) - rep.rho x (rep.rho y (rep.derivOp u v w)) := by
    rw [← r4, map_sub]
  have rw3 : rep.rho (LYG.triple u v y) (rep.rho x w) =
      rep.derivOp u v (rep.rho y (rep.rho x w)) - rep.rho y (rep.derivOp u v (rep.rho x w)) :=
    r3.symm
  have rw4 : rep.rho y (rep.rho (LYG.triple u v x) w) =
      rep.rho y (rep.derivOp u v (rep.rho x w)) - rep.rho y (rep.rho x (rep.derivOp u v w)) := by
    rw [← r2, map_sub]
  have rw5 : rep.rho (LYG.bracket (LYG.triple u v x) y) w +
      rep.rho (LYG.bracket x (LYG.triple u v y)) w =
      rep.derivOp u v (rep.rho (LYG.bracket x y) w) -
        rep.rho (LYG.bracket x y) (rep.derivOp u v w) := by
    rw [← l3, ← r5]
  have hm1 : rep.theta (LYG.triple u v x) y w =
      rep.derivOp u v (rep.theta x y w) - rep.theta x y (rep.derivOp u v w) -
        rep.theta x (LYG.triple u v y) w := eq_sub_of_add_eq m1.symm
  have hm2 : rep.theta y (LYG.triple u v x) w =
      rep.derivOp u v (rep.theta y x w) - rep.theta y x (rep.derivOp u v w) -
        rep.theta (LYG.triple u v y) x w := eq_sub_of_add_eq' m2.symm
  have hrw5 : rep.rho (LYG.bracket (LYG.triple u v x) y) w =
      rep.derivOp u v (rep.rho (LYG.bracket x y) w) -
        rep.rho (LYG.bracket x y) (rep.derivOp u v w) -
        rep.rho (LYG.bracket x (LYG.triple u v y)) w := eq_sub_of_add_eq rw5
  simp only [rep.derivOp_apply, map_sub, map_add] at hm1 hm2 rw1 rw2 rw3 rw4 hrw5 ⊢
  rw [hm1, hm2, rw1, rw2, rw3, rw4, hrw5]
  abel

/-- The *semidirect product* Lie-Yamaguti algebra structure on `G × H` associated to an action
`act : Action LYG LYH`, with brackets
`[(x, u), (y, v)] = ([x, y], ρ(x) v - ρ(y) u + [u, v])` and
`{(x, u), (y, v), (z, w)} = ({x, y, z}, D(x, y) w + θ(y, z) u - θ(x, z) v + {u, v, w})`. -/
def semidirect (act : Action LYG LYH) : Algebra R (G × H) where
  bracket := LinearMap.mk₂ R
    (fun p q : G × H ↦
      (LYG.bracket p.1 q.1, act.rho p.1 q.2 - act.rho q.1 p.2 + LYH.bracket p.2 q.2))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp; abel))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp [smul_add, smul_sub]))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp; abel))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp [smul_add, smul_sub]))
  triple := LinearMap.mk₂ R
    (fun p q : G × H ↦
      { toFun := fun r : G × H ↦
          (LYG.triple p.1 q.1 r.1,
            act.derivOp p.1 q.1 r.2 + act.theta q.1 r.1 p.2 - act.theta p.1 r.1 q.2 +
              LYH.triple p.2 q.2 r.2)
        map_add' := fun _ _ ↦ Prod.ext (by simp) (by simp; abel)
        map_smul' := fun _ _ ↦ Prod.ext (by simp) (by simp [smul_add, smul_sub]) })
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ Prod.ext (by simp) (by simp; abel))
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ Prod.ext (by simp) (by simp [smul_add, smul_sub]))
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ Prod.ext (by simp) (by simp; abel))
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ Prod.ext (by simp) (by simp [smul_add, smul_sub]))
  bracket_skew p q := Prod.ext (LYG.bracket_skew p.1 q.1) (by
    change act.rho p.1 q.2 - act.rho q.1 p.2 + LYH.bracket p.2 q.2 =
      -(act.rho q.1 p.2 - act.rho p.1 q.2 + LYH.bracket q.2 p.2)
    rw [LYH.bracket_skew p.2 q.2]; abel)
  triple_skew_left p q r := Prod.ext (LYG.triple_skew_left p.1 q.1 r.1) (by
    change act.derivOp p.1 q.1 r.2 + act.theta q.1 r.1 p.2 - act.theta p.1 r.1 q.2 +
        LYH.triple p.2 q.2 r.2 =
      -(act.derivOp q.1 p.1 r.2 + act.theta p.1 r.1 q.2 - act.theta q.1 r.1 p.2 +
        LYH.triple q.2 p.2 r.2)
    have hD := congrArg (fun f : Module.End R H ↦ f r.2) (act.derivOp_skew p.1 q.1)
    simp only [LinearMap.neg_apply] at hD
    rw [hD, LYH.triple_skew_left p.2 q.2 r.2]; abel)
  jacobi_add_triple p q r := Prod.ext (LYG.jacobi_add_triple p.1 q.1 r.1) (by
    have hr1 := act.derivOp_apply p.1 q.1 r.2
    have hr2 := act.derivOp_apply q.1 r.1 p.2
    have hr3 := act.derivOp_apply r.1 p.1 q.2
    have hlH := LYH.jacobi_add_triple p.2 q.2 r.2
    change (act.rho (LYG.bracket p.1 q.1) r.2 -
        act.rho r.1 (act.rho p.1 q.2 - act.rho q.1 p.2 + LYH.bracket p.2 q.2) +
        LYH.bracket (act.rho p.1 q.2 - act.rho q.1 p.2 + LYH.bracket p.2 q.2) r.2) +
      (act.rho (LYG.bracket q.1 r.1) p.2 -
        act.rho p.1 (act.rho q.1 r.2 - act.rho r.1 q.2 + LYH.bracket q.2 r.2) +
        LYH.bracket (act.rho q.1 r.2 - act.rho r.1 q.2 + LYH.bracket q.2 r.2) p.2) +
      (act.rho (LYG.bracket r.1 p.1) q.2 -
        act.rho q.1 (act.rho r.1 p.2 - act.rho p.1 r.2 + LYH.bracket r.2 p.2) +
        LYH.bracket (act.rho r.1 p.2 - act.rho p.1 r.2 + LYH.bracket r.2 p.2) q.2) +
      ((act.derivOp p.1 q.1 r.2 + act.theta q.1 r.1 p.2 - act.theta p.1 r.1 q.2 +
        LYH.triple p.2 q.2 r.2) +
      (act.derivOp q.1 r.1 p.2 + act.theta r.1 p.1 q.2 - act.theta q.1 p.1 r.2 +
        LYH.triple q.2 r.2 p.2) +
      (act.derivOp r.1 p.1 q.2 + act.theta p.1 q.1 r.2 - act.theta r.1 q.1 p.2 +
        LYH.triple r.2 p.2 q.2)) = 0
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, act.rho_bracket]
    rw [hr1, hr2, hr3, LYH.bracket_skew (act.rho q.1 p.2) r.2,
      LYH.bracket_skew (act.rho r.1 q.2) p.2, LYH.bracket_skew (act.rho p.1 r.2) q.2]
    convert hlH using 1
    abel)
  triple_bracket_cycle p q r s := Prod.ext (LYG.triple_bracket_cycle p.1 q.1 r.1 s.1) (by
    have h1 := congrArg (fun f : Module.End R H ↦ f s.2) (act.r2 p.1 q.1 r.1)
    have h2 := congrArg (fun f : Module.End R H ↦ f p.2) (act.r3 q.1 r.1 s.1)
    have h3 := congrArg (fun f : Module.End R H ↦ f q.2) (act.r3 r.1 p.1 s.1)
    have h4 := congrArg (fun f : Module.End R H ↦ f r.2) (act.r3 p.1 q.1 s.1)
    simp only [LinearMap.add_apply, LinearMap.zero_apply, LinearMap.sub_apply,
      LinearMap.comp_apply] at h1 h2 h3 h4
    have hlH := LYH.triple_bracket_cycle p.2 q.2 r.2 s.2
    have ht1 : LYH.triple (act.rho p.1 q.2) r.2 s.2 = -LYH.triple q.2 (act.rho p.1 r.2) s.2 :=
      eq_neg_of_add_eq_zero_left (act.triple_rho_left_add p.1 q.2 r.2 s.2)
    have ht2 : LYH.triple (act.rho q.1 r.2) p.2 s.2 = -LYH.triple r.2 (act.rho q.1 p.2) s.2 :=
      eq_neg_of_add_eq_zero_left (act.triple_rho_left_add q.1 r.2 p.2 s.2)
    have ht3 : LYH.triple (act.rho r.1 p.2) q.2 s.2 = -LYH.triple p.2 (act.rho r.1 q.2) s.2 :=
      eq_neg_of_add_eq_zero_left (act.triple_rho_left_add r.1 p.2 q.2 s.2)
    change (act.derivOp (LYG.bracket p.1 q.1) r.1 s.2 +
        act.theta r.1 s.1 (act.rho p.1 q.2 - act.rho q.1 p.2 + LYH.bracket p.2 q.2) -
        act.theta (LYG.bracket p.1 q.1) s.1 r.2 +
        LYH.triple (act.rho p.1 q.2 - act.rho q.1 p.2 + LYH.bracket p.2 q.2) r.2 s.2) +
      (act.derivOp (LYG.bracket q.1 r.1) p.1 s.2 +
        act.theta p.1 s.1 (act.rho q.1 r.2 - act.rho r.1 q.2 + LYH.bracket q.2 r.2) -
        act.theta (LYG.bracket q.1 r.1) s.1 p.2 +
        LYH.triple (act.rho q.1 r.2 - act.rho r.1 q.2 + LYH.bracket q.2 r.2) p.2 s.2) +
      (act.derivOp (LYG.bracket r.1 p.1) q.1 s.2 +
        act.theta q.1 s.1 (act.rho r.1 p.2 - act.rho p.1 r.2 + LYH.bracket r.2 p.2) -
        act.theta (LYG.bracket r.1 p.1) s.1 q.2 +
        LYH.triple (act.rho r.1 p.2 - act.rho p.1 r.2 + LYH.bracket r.2 p.2) q.2 s.2) = 0
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      act.theta_bracket_eq_zero, add_zero]
    have h1' : act.derivOp (LYG.bracket p.1 q.1) r.1 s.2 =
        -act.derivOp (LYG.bracket q.1 r.1) p.1 s.2 -
          act.derivOp (LYG.bracket r.1 p.1) q.1 s.2 := by
      apply eq_of_sub_eq_zero; convert h1 using 1; abel
    rw [h1', h2, h3, h4, ht1, ht2, ht3,
      LYH.triple_skew_left (act.rho p.1 r.2) q.2 s.2,
      LYH.triple_skew_left (act.rho q.1 p.2) r.2 s.2,
      LYH.triple_skew_left (act.rho r.1 q.2) p.2 s.2]
    convert hlH using 1
    abel)
  triple_bracket_right p q r s := Prod.ext (LYG.triple_bracket_right p.1 q.1 r.1 s.1) (by
    have hr := congrArg (fun f : Module.End R H ↦ f s.2) (act.r4 p.1 q.1 r.1)
    have hs := congrArg (fun f : Module.End R H ↦ f r.2) (act.r4 p.1 q.1 s.1)
    have hm1 := congrArg (fun f : Module.End R H ↦ f p.2) (act.r5 q.1 r.1 s.1)
    have hm2 := congrArg (fun f : Module.End R H ↦ f q.2) (act.r5 p.1 r.1 s.1)
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hr hs hm1 hm2
    have hlH := LYH.triple_bracket_right p.2 q.2 r.2 s.2
    change act.derivOp p.1 q.1 (act.rho r.1 s.2 - act.rho s.1 r.2 + LYH.bracket r.2 s.2) +
        act.theta q.1 (LYG.bracket r.1 s.1) p.2 - act.theta p.1 (LYG.bracket r.1 s.1) q.2 +
        LYH.triple p.2 q.2 (act.rho r.1 s.2 - act.rho s.1 r.2 + LYH.bracket r.2 s.2) =
      (act.rho (LYG.triple p.1 q.1 r.1) s.2 -
        act.rho s.1 (act.derivOp p.1 q.1 r.2 + act.theta q.1 r.1 p.2 - act.theta p.1 r.1 q.2 +
          LYH.triple p.2 q.2 r.2) +
        LYH.bracket (act.derivOp p.1 q.1 r.2 + act.theta q.1 r.1 p.2 - act.theta p.1 r.1 q.2 +
          LYH.triple p.2 q.2 r.2) s.2) +
      (act.rho r.1 (act.derivOp p.1 q.1 s.2 + act.theta q.1 s.1 p.2 - act.theta p.1 s.1 q.2 +
          LYH.triple p.2 q.2 s.2) -
        act.rho (LYG.triple p.1 q.1 s.1) r.2 +
        LYH.bracket r.2 (act.derivOp p.1 q.1 s.2 + act.theta q.1 s.1 p.2 - act.theta p.1 s.1 q.2 +
          LYH.triple p.2 q.2 s.2))
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      act.derivOp_bracket, act.rho_triple, act.bracket_theta_left, act.bracket_theta_right,
      add_zero, sub_zero]
    rw [← hr, ← hs, hm1, hm2, hlH]
    abel)
  triple_triple p q r s t := Prod.ext (LYG.triple_triple p.1 q.1 r.1 s.1 t.1) (by
    have hd := congrArg (fun f : Module.End R H ↦ f t.2)
      (derivOp_triple_add_aux act.toRepresentation p.1 q.1 r.1 s.1)
    have ha := congrArg (fun f : Module.End R H ↦ f p.2) (act.r7 q.1 r.1 s.1 t.1)
    have hb := congrArg (fun f : Module.End R H ↦ f q.2) (act.r7 p.1 r.1 s.1 t.1)
    have hc := congrArg (fun f : Module.End R H ↦ f s.2) (act.r6 p.1 q.1 r.1 t.1)
    have he := congrArg (fun f : Module.End R H ↦ f r.2) (act.r6 p.1 q.1 s.1 t.1)
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply] at hd ha hb hc he
    have hlH := LYH.triple_triple p.2 q.2 r.2 s.2 t.2
    have htD : LYH.triple (act.derivOp p.1 q.1 r.2) s.2 t.2 =
        -LYH.triple r.2 (act.derivOp p.1 q.1 s.2) t.2 :=
      eq_neg_of_add_eq_zero_left (act.triple_derivOp_left_add p.1 q.1 r.2 s.2 t.2)
    change act.derivOp p.1 q.1 (act.derivOp r.1 s.1 t.2 + act.theta s.1 t.1 r.2 -
          act.theta r.1 t.1 s.2 + LYH.triple r.2 s.2 t.2) +
        act.theta q.1 (LYG.triple r.1 s.1 t.1) p.2 -
        act.theta p.1 (LYG.triple r.1 s.1 t.1) q.2 +
        LYH.triple p.2 q.2 (act.derivOp r.1 s.1 t.2 + act.theta s.1 t.1 r.2 -
          act.theta r.1 t.1 s.2 + LYH.triple r.2 s.2 t.2) =
      (act.derivOp (LYG.triple p.1 q.1 r.1) s.1 t.2 +
        act.theta s.1 t.1 (act.derivOp p.1 q.1 r.2 + act.theta q.1 r.1 p.2 -
          act.theta p.1 r.1 q.2 + LYH.triple p.2 q.2 r.2) -
        act.theta (LYG.triple p.1 q.1 r.1) t.1 s.2 +
        LYH.triple (act.derivOp p.1 q.1 r.2 + act.theta q.1 r.1 p.2 -
          act.theta p.1 r.1 q.2 + LYH.triple p.2 q.2 r.2) s.2 t.2) +
      (act.derivOp r.1 (LYG.triple p.1 q.1 s.1) t.2 +
        act.theta (LYG.triple p.1 q.1 s.1) t.1 r.2 -
        act.theta r.1 t.1 (act.derivOp p.1 q.1 s.2 + act.theta q.1 s.1 p.2 -
          act.theta p.1 s.1 q.2 + LYH.triple p.2 q.2 s.2) +
        LYH.triple r.2 (act.derivOp p.1 q.1 s.2 + act.theta q.1 s.1 p.2 -
          act.theta p.1 s.1 q.2 + LYH.triple p.2 q.2 s.2) t.2) +
      (act.derivOp r.1 s.1 (act.derivOp p.1 q.1 t.2 + act.theta q.1 t.1 p.2 -
          act.theta p.1 t.1 q.2 + LYH.triple p.2 q.2 t.2) +
        act.theta s.1 (LYG.triple p.1 q.1 t.1) r.2 -
        act.theta r.1 (LYG.triple p.1 q.1 t.1) s.2 +
        LYH.triple r.2 s.2 (act.derivOp p.1 q.1 t.2 + act.theta q.1 t.1 p.2 -
          act.theta p.1 t.1 q.2 + LYH.triple p.2 q.2 t.2))
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      act.theta_triple_eq_zero, act.derivOp_triple,
      act.triple_theta_left, act.triple_theta_mid, act.triple_theta_right,
      add_zero, sub_zero]
    have hd' : act.derivOp (LYG.triple p.1 q.1 r.1) s.1 t.2 =
        act.derivOp p.1 q.1 (act.derivOp r.1 s.1 t.2) -
          act.derivOp r.1 s.1 (act.derivOp p.1 q.1 t.2) -
          act.derivOp r.1 (LYG.triple p.1 q.1 s.1) t.2 := eq_sub_of_add_eq hd
    have hc' : act.theta (LYG.triple p.1 q.1 r.1) t.1 s.2 =
        act.derivOp p.1 q.1 (act.theta r.1 t.1 s.2) -
          act.theta r.1 t.1 (act.derivOp p.1 q.1 s.2) -
          act.theta r.1 (LYG.triple p.1 q.1 t.1) s.2 := eq_sub_of_add_eq hc.symm
    have he' : act.theta (LYG.triple p.1 q.1 s.1) t.1 r.2 =
        act.derivOp p.1 q.1 (act.theta s.1 t.1 r.2) -
          act.theta s.1 t.1 (act.derivOp p.1 q.1 r.2) -
          act.theta s.1 (LYG.triple p.1 q.1 t.1) r.2 := eq_sub_of_add_eq he.symm
    rw [hd', ha, hb, hc', he', hlH, htD]
    abel)

/-- Evaluating the binary bracket of `act.semidirect`. -/
@[simp, grind =] theorem semidirect_bracket_apply (act : Action LYG LYH) (p q : G × H) :
    act.semidirect.bracket p q =
      (LYG.bracket p.1 q.1, act.rho p.1 q.2 - act.rho q.1 p.2 + LYH.bracket p.2 q.2) := by rfl

/-- Evaluating the ternary bracket of `act.semidirect`. -/
@[simp, grind =] theorem semidirect_triple_apply (act : Action LYG LYH) (p q r : G × H) :
    act.semidirect.triple p q r =
      (LYG.triple p.1 q.1 r.1,
        act.derivOp p.1 q.1 r.2 + act.theta q.1 r.1 p.2 - act.theta p.1 r.1 q.2 +
          LYH.triple p.2 q.2 r.2) := by rfl

/-- **Semidirect product characterization of actions**: given `R`-linear
`rho : G →ₗ[R] Module.End R H` and `theta : G →ₗ[R] G →ₗ[R] Module.End R H`, setting
`d x y = theta y x - theta x y - rho [x, y] + [rho x, rho y]`, the semidirect product brackets
on `G × H` define a Lie-Yamaguti algebra structure `Algebra R (G × H)` if and only if
`(rho, theta)` extends to an `Action LYG LYH`. -/
theorem semidirect_exists_algebra_iff (LYG : Algebra R G) (LYH : Algebra R H)
    (rho : G →ₗ[R] Module.End R H) (theta : G →ₗ[R] G →ₗ[R] Module.End R H) :
    let d : G →ₗ[R] G →ₗ[R] Module.End R H :=
      LinearMap.mk₂ R
        (fun x y ↦ theta y x - theta x y - rho (LYG.bracket x y) +
          (rho x ∘ₗ rho y - rho y ∘ₗ rho x))
        (fun _ _ _ ↦ by ext _; simp; abel)
        (fun _ _ _ ↦ by ext _; simp [smul_add, smul_sub])
        (fun _ _ _ ↦ by ext _; simp; abel)
        (fun _ _ _ ↦ by ext _; simp [smul_add, smul_sub])
    (∃ LY : Algebra R (G × H),
      (∀ p q : G × H, LY.bracket p q =
        (LYG.bracket p.1 q.1, rho p.1 q.2 - rho q.1 p.2 + LYH.bracket p.2 q.2)) ∧
      (∀ p q r : G × H, LY.triple p q r =
        (LYG.triple p.1 q.1 r.1,
          d p.1 q.1 r.2 + theta q.1 r.1 p.2 - theta p.1 r.1 q.2 + LYH.triple p.2 q.2 r.2))) ↔
      ∃ act : Action LYG LYH, act.rho = rho ∧ act.theta = theta := by
  intro d
  constructor
  · rintro ⟨LY, hbr, htr⟩
    have hth_r : ∀ (x y : G) (u v w : H), LYH.triple v w (theta x y u) = 0 := fun x y u v w ↦ by
      simpa [htr] using congrArg Prod.snd (LY.triple_triple (x, 0) (0, u) (0, v) (0, w) (y, 0))
    refine ⟨{
      rho := rho, theta := theta, derivOp := d
      r1 := fun x y ↦ by ext v; simp [d]; abel
      r2 := fun x y z ↦ by
        ext v; simpa [hbr, htr] using
          congrArg Prod.snd (LY.triple_bracket_cycle (x, 0) (y, 0) (z, 0) (0, v))
      r3 := fun x y z ↦ by
        ext v
        have h := congrArg Prod.snd (LY.triple_bracket_cycle (x, 0) (y, 0) (0, v) (z, 0))
        simp only [hbr, htr, map_zero, LinearMap.zero_apply, sub_zero, zero_sub, add_zero,
          zero_add, Prod.snd_add, Prod.snd_zero, map_neg] at h
        simp only [LinearMap.sub_apply, LinearMap.comp_apply]
        apply eq_of_sub_eq_zero; convert neg_eq_zero.mpr h using 1; abel
      r4 := fun x y z ↦ by
        ext v
        have h := congrArg Prod.snd (LY.triple_bracket_right (x, 0) (y, 0) (z, 0) (0, v))
        simp only [hbr, htr, map_zero, LinearMap.zero_apply, sub_zero, add_zero, Prod.snd_add] at h
        simp only [LinearMap.sub_apply, LinearMap.comp_apply]
        apply eq_of_sub_eq_zero; convert sub_eq_zero.mpr h using 1; abel
      r5 := fun x y z ↦ by
        ext v
        have h := congrArg Prod.snd (LY.triple_bracket_right (0, v) (x, 0) (y, 0) (z, 0))
        simp only [hbr, htr, map_zero, LinearMap.zero_apply, sub_zero, zero_sub, add_zero,
          zero_add, Prod.snd_add] at h
        simp only [LinearMap.sub_apply, LinearMap.comp_apply]
        apply eq_of_sub_eq_zero; convert sub_eq_zero.mpr h using 1; abel
      r6 := fun u v x y ↦ by
        ext w
        have h := congrArg Prod.snd (LY.triple_triple (u, 0) (v, 0) (x, 0) (0, w) (y, 0))
        simp only [htr, map_zero, map_neg, LinearMap.zero_apply, sub_zero, zero_sub, add_zero,
          Prod.snd_add] at h
        simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply]
        apply eq_of_sub_eq_zero; convert sub_eq_zero.mpr h.symm using 1; abel
      r7 := fun u x y z ↦ by
        ext w
        have h := congrArg Prod.snd (LY.triple_triple (0, w) (u, 0) (x, 0) (y, 0) (z, 0))
        simp only [htr, map_zero, LinearMap.zero_apply, sub_zero, zero_sub, add_zero, zero_add,
          Prod.snd_add] at h
        simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply]
        apply eq_of_sub_eq_zero; convert sub_eq_zero.mpr h using 1; abel
      rho_bracket' := fun x u v ↦ by
        have h := congrArg Prod.snd (LY.jacobi_add_triple (x, 0) (0, u) (0, v))
        simp only [hbr, htr, map_zero, LinearMap.zero_apply, sub_zero, zero_sub, add_zero,
          zero_add, Prod.snd_add, Prod.snd_zero, map_neg, LinearMap.neg_apply,
          LYH.bracket_skew (rho x v) u, neg_neg] at h
        apply eq_of_sub_eq_zero; convert neg_eq_zero.mpr h using 1; abel
      triple_rho_left_add' := fun x u v w ↦ by
        simpa [hbr, htr, LYH.triple_skew_left (rho x v) u w] using
          congrArg Prod.snd (LY.triple_bracket_cycle (x, 0) (0, u) (0, v) (0, w))
      rho_triple' := fun x u v w ↦ by
        simpa [hbr, htr] using
          (congrArg Prod.snd (LY.triple_bracket_right (0, u) (0, v) (x, 0) (0, w))).symm
      theta_mem_center' := fun x y u ↦ LYH.mem_center_iff.mpr ⟨fun v ↦ by
        simpa [hbr, htr] using
          congrArg Prod.snd (LY.triple_bracket_right (x, 0) (0, u) (y, 0) (0, v)), fun v w ↦ by
        simpa [htr] using
          congrArg Prod.snd (LY.triple_triple (x, 0) (0, u) (y, 0) (0, v) (0, w)),
        fun v w ↦ hth_r x y u v w⟩
      theta_bracket_eq_zero' := fun x y u v ↦ by
        simpa [hbr, htr] using
          congrArg Prod.snd (LY.triple_bracket_cycle (x, 0) (0, u) (0, v) (y, 0))
      theta_triple_eq_zero' := fun x y u v w ↦ by
        simpa [htr, hth_r x y w u v] using
          congrArg Prod.snd (LY.triple_triple (0, u) (0, v) (x, 0) (0, w) (y, 0)) }, rfl, rfl⟩
  · rintro ⟨act, rfl, rfl⟩
    refine ⟨act.semidirect, fun p q ↦ act.semidirect_bracket_apply p q, fun p q r ↦ ?_⟩
    rw [act.semidirect_triple_apply, act.derivOp_eq p.1 q.1]
    rfl

end Semidirect

end Action

namespace Representation

section SemidirectRep

variable {R : Type u} {G : Type v} {V : Type w} [CommRing R]
variable [AddCommGroup G] [Module R G] [AddCommGroup V] [Module R V]
variable {LYG : Algebra R G}

/-- The semidirect product Lie-Yamaguti algebra structure on `G × V` associated to a
representation `rep : Representation LYG V`, obtained by viewing `V` as the trivial (abelian)
Lie-Yamaguti algebra. -/
def semidirect (rep : Representation LYG V) : Algebra R (G × V) :=
  (Action.ofIsAbelian (Algebra.isAbelian_trivial (R := R) (G := V)) rep).semidirect

/-- Evaluating the binary bracket of `rep.semidirect`. -/
@[simp, grind =] theorem semidirect_bracket_apply (rep : Representation LYG V) (p q : G × V) :
    rep.semidirect.bracket p q =
      (LYG.bracket p.1 q.1, rep.rho p.1 q.2 - rep.rho q.1 p.2) := by
  change (LYG.bracket p.1 q.1,
    rep.rho p.1 q.2 - rep.rho q.1 p.2 + (Algebra.trivial R V).bracket p.2 q.2) = _
  simp

/-- Evaluating the ternary bracket of `rep.semidirect`. -/
@[simp, grind =] theorem semidirect_triple_apply (rep : Representation LYG V) (p q r : G × V) :
    rep.semidirect.triple p q r =
      (LYG.triple p.1 q.1 r.1,
        rep.derivOp p.1 q.1 r.2 + rep.theta q.1 r.1 p.2 - rep.theta p.1 r.1 q.2) := by
  change (LYG.triple p.1 q.1 r.1,
    rep.derivOp p.1 q.1 r.2 + rep.theta q.1 r.1 p.2 - rep.theta p.1 r.1 q.2 +
      (Algebra.trivial R V).triple p.2 q.2 r.2) = _
  simp

/-- **Semidirect product characterization of representations**: given `R`-linear
`rho : G →ₗ[R] Module.End R V` and `theta : G →ₗ[R] G →ₗ[R] Module.End R V`, setting
`d x y = theta y x - theta x y - rho [x, y] + [rho x, rho y]`, the semidirect product brackets
on `G × V` define a Lie-Yamaguti algebra structure `Algebra R (G × V)` if and only if
`(rho, theta)` extends to a `Representation LYG V`. -/
theorem semidirect_exists_algebra_iff (LYG : Algebra R G)
    (rho : G →ₗ[R] Module.End R V) (theta : G →ₗ[R] G →ₗ[R] Module.End R V) :
    let d : G →ₗ[R] G →ₗ[R] Module.End R V :=
      LinearMap.mk₂ R
        (fun x y ↦ theta y x - theta x y - rho (LYG.bracket x y) +
          (rho x ∘ₗ rho y - rho y ∘ₗ rho x))
        (fun _ _ _ ↦ by ext _; simp; abel)
        (fun _ _ _ ↦ by ext _; simp [smul_add, smul_sub])
        (fun _ _ _ ↦ by ext _; simp; abel)
        (fun _ _ _ ↦ by ext _; simp [smul_add, smul_sub])
    (∃ LY : Algebra R (G × V),
      (∀ p q : G × V, LY.bracket p q = (LYG.bracket p.1 q.1, rho p.1 q.2 - rho q.1 p.2)) ∧
      (∀ p q r : G × V, LY.triple p q r =
        (LYG.triple p.1 q.1 r.1, d p.1 q.1 r.2 + theta q.1 r.1 p.2 - theta p.1 r.1 q.2))) ↔
      ∃ rep : Representation LYG V, rep.rho = rho ∧ rep.theta = theta := by
  have h := Action.semidirect_exists_algebra_iff LYG (Algebra.trivial R V) rho theta
  simp only [Algebra.trivial_bracket_apply, Algebra.trivial_triple_apply, add_zero] at h
  exact h.trans ⟨fun ⟨act, hρ, hθ⟩ ↦ ⟨act.toRepresentation, hρ, hθ⟩,
    fun ⟨rep, hρ, hθ⟩ ↦ ⟨Action.ofIsAbelian (Algebra.isAbelian_trivial (R := R) (G := V)) rep,
      hρ, hθ⟩⟩

end SemidirectRep

end Representation

/-! ### 4. Relative Rota-Baxter operators, morphisms, and equivalences -/

section RBO

variable {R : Type u} {G : Type v} {H : Type w} [CommRing R]
variable [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
variable {LYG : Algebra R G} {LYH : Algebra R H}

/-- A linear map `T : H →ₗ[R] G` is a *relative Rota-Baxter operator of weight `wt : R`* with
respect to an action `act : Action LYG LYH` if it intertwines both brackets according to the
weighted descent identities on `LYH`. -/
def IsRelativeRotaBaxterOp (act : Action LYG LYH) (wt : R) (T : H →ₗ[R] G) : Prop :=
  (∀ u v : H,
    LYG.bracket (T u) (T v) = T (act.rho (T u) v - act.rho (T v) u + wt • LYH.bracket u v)) ∧
  (∀ u v w : H,
    LYG.triple (T u) (T v) (T w) =
      T (act.derivOp (T u) (T v) w + act.theta (T v) (T w) u - act.theta (T u) (T w) v +
        (wt * wt) • LYH.triple u v w))

/-- Definitional characterization of `LieYamaguti.IsRelativeRotaBaxterOp`. -/
theorem isRelativeRotaBaxterOp_def (act : Action LYG LYH) (wt : R) (T : H →ₗ[R] G) :
    IsRelativeRotaBaxterOp act wt T ↔
      (∀ u v : H,
        LYG.bracket (T u) (T v) =
          T (act.rho (T u) v - act.rho (T v) u + wt • LYH.bracket u v)) ∧
      (∀ u v w : H,
        LYG.triple (T u) (T v) (T w) =
          T (act.derivOp (T u) (T v) w + act.theta (T v) (T w) u - act.theta (T u) (T w) v +
            (wt * wt) • LYH.triple u v w)) :=
  Iff.rfl

/-- Simplification characterization of `LieYamaguti.IsRelativeRotaBaxterOp`. -/
@[simp, grind =] theorem isRelativeRotaBaxterOp_iff (act : Action LYG LYH) (wt : R)
    (T : H →ₗ[R] G) :
    IsRelativeRotaBaxterOp act wt T ↔
      (∀ u v : H,
        LYG.bracket (T u) (T v) =
          T (act.rho (T u) v - act.rho (T v) u + wt • LYH.bracket u v)) ∧
      (∀ u v w : H,
        LYG.triple (T u) (T v) (T w) =
          T (act.derivOp (T u) (T v) w + act.theta (T v) (T w) u - act.theta (T u) (T w) v +
            (wt * wt) • LYH.triple u v w)) :=
  Iff.rfl

/-- Binary relative Rota-Baxter identity for `T`. -/
theorem IsRelativeRotaBaxterOp.map_bracket {act : Action LYG LYH} {wt : R} {T : H →ₗ[R] G}
    (hT : IsRelativeRotaBaxterOp act wt T) (u v : H) :
    LYG.bracket (T u) (T v) = T (act.rho (T u) v - act.rho (T v) u + wt • LYH.bracket u v) :=
  hT.1 u v
/-- Ternary relative Rota-Baxter identity for `T`. -/
theorem IsRelativeRotaBaxterOp.map_triple {act : Action LYG LYH} {wt : R} {T : H →ₗ[R] G}
    (hT : IsRelativeRotaBaxterOp act wt T) (u v w : H) :
    LYG.triple (T u) (T v) (T w) =
      T (act.derivOp (T u) (T v) w + act.theta (T v) (T w) u - act.theta (T u) (T w) v +
        (wt * wt) • LYH.triple u v w) :=
  hT.2 u v w
/-- When `LYH` is abelian, the relative Rota-Baxter condition is independent of the weight. -/
theorem isRelativeRotaBaxterOp_iff_of_isAbelian {act : Action LYG LYH} (hH : LYH.IsAbelian)
    (wt₁ wt₂ : R) (T : H →ₗ[R] G) :
    IsRelativeRotaBaxterOp act wt₁ T ↔ IsRelativeRotaBaxterOp act wt₂ T := by
  simp [isRelativeRotaBaxterOp_iff, hH.bracket_eq_zero, hH.triple_eq_zero]

/-- A homomorphism from relative Rota-Baxter operator `T'` to `T` (both with respect to `act`) is
a pair of Lie-Yamaguti endomorphisms `(psiG, psiH)` satisfying `psiG ∘ T' = T ∘ psiH` and
equivariance with respect to `act.rho` and `act.theta`. -/
@[ext]
structure RBOHom (act : Action LYG LYH) (T' T : H →ₗ[R] G) where
  /-- Lie-Yamaguti endomorphism of `LYG`. -/
  psiG : Hom LYG LYG
  /-- Lie-Yamaguti endomorphism of `LYH`. -/
  psiH : Hom LYH LYH
  /-- Intertwining condition `psiG ∘ T' = T ∘ psiH`. -/
  comm_op : psiG.toLinearMap ∘ₗ T' = T ∘ₗ psiH.toLinearMap
  /-- Equivariance with respect to `act.rho`. -/
  map_rho' : ∀ (x : G) (u : H), psiH (act.rho x u) = act.rho (psiG x) (psiH u)
  /-- Equivariance with respect to `act.theta`. -/
  map_theta' : ∀ (x y : G) (u : H), psiH (act.theta x y u) = act.theta (psiG x) (psiG y) (psiH u)

namespace RBOHom

/-- Pointwise intertwining equation `φ.psiG (T' u) = T (φ.psiH u)`. -/
@[simp, grind =] theorem comm_op_apply {act : Action LYG LYH} {T' T : H →ₗ[R] G}
    (φ : RBOHom act T' T) (u : H) : φ.psiG (T' u) = T (φ.psiH u) :=
  LinearMap.congr_fun φ.comm_op u
/-- Equivariance of `φ : RBOHom act T' T` with respect to `act.rho`. -/
@[simp, grind =] theorem map_rho {act : Action LYG LYH} {T' T : H →ₗ[R] G}
    (φ : RBOHom act T' T) (x : G) (u : H) :
    φ.psiH (act.rho x u) = act.rho (φ.psiG x) (φ.psiH u) := φ.map_rho' x u
/-- Equivariance of `φ : RBOHom act T' T` with respect to `act.theta`. -/
@[simp, grind =] theorem map_theta {act : Action LYG LYH} {T' T : H →ₗ[R] G}
    (φ : RBOHom act T' T) (x y : G) (u : H) :
    φ.psiH (act.theta x y u) = act.theta (φ.psiG x) (φ.psiG y) (φ.psiH u) := φ.map_theta' x y u
/-- Equivariance of `φ : RBOHom act T' T` with respect to `act.derivOp` follows automatically
from (R1) together with `map_rho`, `map_theta`, and `psiG.map_bracket`. -/
@[simp, grind =] theorem map_derivOp {act : Action LYG LYH} {T' T : H →ₗ[R] G}
    (φ : RBOHom act T' T) (x y : G) (u : H) :
    φ.psiH (act.derivOp x y u) = act.derivOp (φ.psiG x) (φ.psiG y) (φ.psiH u) := by
  simp only [act.derivOp_apply, map_sub, map_add, φ.map_theta, φ.map_rho, φ.psiG.map_bracket]

/-- Identity homomorphism on a relative Rota-Baxter operator. -/
def id (act : Action LYG LYH) (T : H →ₗ[R] G) : RBOHom act T T where
  psiG := Hom.id
  psiH := Hom.id
  comm_op := by ext u; simp
  map_rho' _ _ := by simp [Hom.id_apply]
  map_theta' _ _ _ := by simp [Hom.id_apply]

/-- First component of `RBOHom.id`. -/
@[simp] theorem id_psiG (act : Action LYG LYH) (T : H →ₗ[R] G) :
    (id act T).psiG = Hom.id := by rfl
/-- Second component of `RBOHom.id`. -/
@[simp] theorem id_psiH (act : Action LYG LYH) (T : H →ₗ[R] G) :
    (id act T).psiH = Hom.id := by rfl
/-- `RBOHom act T T` is inhabited by `RBOHom.id`. -/
instance instInhabited (act : Action LYG LYH) (T : H →ₗ[R] G) : Inhabited (RBOHom act T T) :=
  ⟨id act T⟩

/-- Composition of relative Rota-Baxter operator homomorphisms. -/
def comp {act : Action LYG LYH} {T₁ T₂ T₃ : H →ₗ[R] G}
    (φ : RBOHom act T₂ T₃) (ψ : RBOHom act T₁ T₂) : RBOHom act T₁ T₃ where
  psiG := φ.psiG.comp ψ.psiG
  psiH := φ.psiH.comp ψ.psiH
  comm_op := by ext u; simp
  map_rho' x u := by simp [Hom.comp_apply]
  map_theta' x y u := by simp [Hom.comp_apply]

/-- First component of `φ.comp ψ`. -/
@[simp] theorem comp_psiG {act : Action LYG LYH} {T₁ T₂ T₃ : H →ₗ[R] G}
    (φ : RBOHom act T₂ T₃) (ψ : RBOHom act T₁ T₂) :
    (φ.comp ψ).psiG = φ.psiG.comp ψ.psiG := by rfl
/-- Second component of `φ.comp ψ`. -/
@[simp] theorem comp_psiH {act : Action LYG LYH} {T₁ T₂ T₃ : H →ₗ[R] G}
    (φ : RBOHom act T₂ T₃) (ψ : RBOHom act T₁ T₂) :
    (φ.comp ψ).psiH = φ.psiH.comp ψ.psiH := by rfl
/-- Right identity law for `RBOHom.comp`. -/
@[simp] theorem comp_id {act : Action LYG LYH} {T' T : H →ₗ[R] G} (φ : RBOHom act T' T) :
    φ.comp (id act T') = φ := by ext <;> simp
/-- Left identity law for `RBOHom.comp`. -/
@[simp] theorem id_comp {act : Action LYG LYH} {T' T : H →ₗ[R] G} (φ : RBOHom act T' T) :
    (id act T).comp φ = φ := by ext <;> simp
/-- Associativity of `RBOHom.comp`. -/
theorem comp_assoc {act : Action LYG LYH} {T₁ T₂ T₃ T₄ : H →ₗ[R] G}
    (φ : RBOHom act T₃ T₄) (ψ : RBOHom act T₂ T₃) (χ : RBOHom act T₁ T₂) :
    (φ.comp ψ).comp χ = φ.comp (ψ.comp χ) := by
  ext <;> simp [Hom.comp_assoc]

end RBOHom

/-- An isomorphism (equivalence) of relative Rota-Baxter operators `T'` and `T`, packaging
invertible Lie-Yamaguti automorphisms `psiG` and `psiH` satisfying intertwining and equivariance. -/
@[ext]
structure RBOEquiv (act : Action LYG LYH) (T' T : H →ₗ[R] G) where
  /-- Lie-Yamaguti automorphism of `LYG`. -/
  psiG : Equiv LYG LYG
  /-- Lie-Yamaguti automorphism of `LYH`. -/
  psiH : Equiv LYH LYH
  /-- Intertwining condition `psiG ∘ T' = T ∘ psiH`. -/
  comm_op : (psiG : G ≃ₗ[R] G).toLinearMap ∘ₗ T' = T ∘ₗ (psiH : H ≃ₗ[R] H).toLinearMap
  /-- Equivariance with respect to `act.rho`. -/
  map_rho' : ∀ (x : G) (u : H), psiH (act.rho x u) = act.rho (psiG x) (psiH u)
  /-- Equivariance with respect to `act.theta`. -/
  map_theta' : ∀ (x y : G) (u : H), psiH (act.theta x y u) = act.theta (psiG x) (psiG y) (psiH u)

namespace RBOEquiv

/-- Pointwise intertwining equation `e.psiG (T' u) = T (e.psiH u)`. -/
@[simp, grind =] theorem comm_op_apply {act : Action LYG LYH} {T' T : H →ₗ[R] G}
    (e : RBOEquiv act T' T) (u : H) : e.psiG (T' u) = T (e.psiH u) :=
  LinearMap.congr_fun e.comm_op u
/-- Equivariance of `e : RBOEquiv act T' T` with respect to `act.rho`. -/
@[simp, grind =] theorem map_rho {act : Action LYG LYH} {T' T : H →ₗ[R] G}
    (e : RBOEquiv act T' T) (x : G) (u : H) :
    e.psiH (act.rho x u) = act.rho (e.psiG x) (e.psiH u) := e.map_rho' x u
/-- Equivariance of `e : RBOEquiv act T' T` with respect to `act.theta`. -/
@[simp, grind =] theorem map_theta {act : Action LYG LYH} {T' T : H →ₗ[R] G}
    (e : RBOEquiv act T' T) (x y : G) (u : H) :
    e.psiH (act.theta x y u) = act.theta (e.psiG x) (e.psiG y) (e.psiH u) := e.map_theta' x y u
/-- Equivariance of `e : RBOEquiv act T' T` with respect to `act.derivOp`. -/
@[simp, grind =] theorem map_derivOp {act : Action LYG LYH} {T' T : H →ₗ[R] G}
    (e : RBOEquiv act T' T) (x y : G) (u : H) :
    e.psiH (act.derivOp x y u) = act.derivOp (e.psiG x) (e.psiG y) (e.psiH u) := by
  simp only [act.derivOp_apply, map_sub, map_add, e.map_theta, e.map_rho, e.psiG.map_bracket]

/-- Reinterpret an `RBOEquiv` as an `RBOHom`. -/
def toRBOHom {act : Action LYG LYH} {T' T : H →ₗ[R] G} (e : RBOEquiv act T' T) :
    RBOHom act T' T where
  psiG := e.psiG.toHom
  psiH := e.psiH.toHom
  comm_op := by ext u; simp
  map_rho' x u := by simp
  map_theta' x y u := by simp

/-- First component of `e.toRBOHom`. -/
@[simp] theorem toRBOHom_psiG {act : Action LYG LYH} {T' T : H →ₗ[R] G}
    (e : RBOEquiv act T' T) : e.toRBOHom.psiG = e.psiG.toHom := by rfl
/-- Second component of `e.toRBOHom`. -/
@[simp] theorem toRBOHom_psiH {act : Action LYG LYH} {T' T : H →ₗ[R] G}
    (e : RBOEquiv act T' T) : e.toRBOHom.psiH = e.psiH.toHom := by rfl

/-- Identity equivalence on a relative Rota-Baxter operator. -/
def refl (act : Action LYG LYH) (T : H →ₗ[R] G) : RBOEquiv act T T where
  psiG := Equiv.refl
  psiH := Equiv.refl
  comm_op := by ext u; simp
  map_rho' _ _ := by simp
  map_theta' _ _ _ := by simp

/-- First component of `RBOEquiv.refl`. -/
@[simp] theorem refl_psiG (act : Action LYG LYH) (T : H →ₗ[R] G) :
    (refl act T).psiG = Equiv.refl := by rfl
/-- Second component of `RBOEquiv.refl`. -/
@[simp] theorem refl_psiH (act : Action LYG LYH) (T : H →ₗ[R] G) :
    (refl act T).psiH = Equiv.refl := by rfl
/-- `RBOEquiv act T T` is inhabited by `RBOEquiv.refl`. -/
instance instInhabited (act : Action LYG LYH) (T : H →ₗ[R] G) : Inhabited (RBOEquiv act T T) :=
  ⟨refl act T⟩

/-- Inverse of a relative Rota-Baxter operator equivalence. -/
@[symm]
def symm {act : Action LYG LYH} {T' T : H →ₗ[R] G} (e : RBOEquiv act T' T) :
    RBOEquiv act T T' where
  psiG := e.psiG.symm
  psiH := e.psiH.symm
  comm_op := by
    ext u
    apply e.psiG.toLinearEquiv.injective
    change e.psiG (e.psiG.symm (T u)) = e.psiG (T' (e.psiH.symm u))
    simp
  map_rho' x u := by
    apply e.psiH.toLinearEquiv.injective
    change e.psiH (e.psiH.symm (act.rho x u)) = e.psiH (act.rho (e.psiG.symm x) (e.psiH.symm u))
    simp
  map_theta' x y u := by
    apply e.psiH.toLinearEquiv.injective
    change e.psiH (e.psiH.symm (act.theta x y u)) =
      e.psiH (act.theta (e.psiG.symm x) (e.psiG.symm y) (e.psiH.symm u))
    simp

/-- First component of `e.symm`. -/
@[simp] theorem symm_psiG {act : Action LYG LYH} {T' T : H →ₗ[R] G} (e : RBOEquiv act T' T) :
    e.symm.psiG = e.psiG.symm := by rfl
/-- Second component of `e.symm`. -/
@[simp] theorem symm_psiH {act : Action LYG LYH} {T' T : H →ₗ[R] G} (e : RBOEquiv act T' T) :
    e.symm.psiH = e.psiH.symm := by rfl
/-- Double inversion of `RBOEquiv`. -/
@[simp] theorem symm_symm {act : Action LYG LYH} {T' T : H →ₗ[R] G} (e : RBOEquiv act T' T) :
    e.symm.symm = e := by ext <;> simp

/-- Composition of relative Rota-Baxter operator equivalences. -/
@[trans]
def trans {act : Action LYG LYH} {T₁ T₂ T₃ : H →ₗ[R] G}
    (e₁ : RBOEquiv act T₁ T₂) (e₂ : RBOEquiv act T₂ T₃) : RBOEquiv act T₁ T₃ where
  psiG := e₁.psiG.trans e₂.psiG
  psiH := e₁.psiH.trans e₂.psiH
  comm_op := by ext u; simp
  map_rho' x u := by simp
  map_theta' x y u := by simp

/-- First component of `e₁.trans e₂`. -/
@[simp] theorem trans_psiG {act : Action LYG LYH} {T₁ T₂ T₃ : H →ₗ[R] G}
    (e₁ : RBOEquiv act T₁ T₂) (e₂ : RBOEquiv act T₂ T₃) :
    (e₁.trans e₂).psiG = e₁.psiG.trans e₂.psiG := by rfl
/-- Second component of `e₁.trans e₂`. -/
@[simp] theorem trans_psiH {act : Action LYG LYH} {T₁ T₂ T₃ : H →ₗ[R] G}
    (e₁ : RBOEquiv act T₁ T₂) (e₂ : RBOEquiv act T₂ T₃) :
    (e₁.trans e₂).psiH = e₁.psiH.trans e₂.psiH := by rfl

/-- Promote a bijective `RBOHom` to an `RBOEquiv`. -/
noncomputable def ofBijective {act : Action LYG LYH} {T' T : H →ₗ[R] G}
    (φ : RBOHom act T' T) (hG : Function.Bijective φ.psiG) (hH : Function.Bijective φ.psiH) :
    RBOEquiv act T' T where
  psiG :=
    { toLinearEquiv := LinearEquiv.ofBijective φ.psiG.toLinearMap hG
      map_bracket' := fun x y ↦ φ.psiG.map_bracket x y
      map_triple' := fun x y z ↦ φ.psiG.map_triple x y z }
  psiH :=
    { toLinearEquiv := LinearEquiv.ofBijective φ.psiH.toLinearMap hH
      map_bracket' := fun u v ↦ φ.psiH.map_bracket u v
      map_triple' := fun u v w ↦ φ.psiH.map_triple u v w }
  comm_op := by ext u; exact φ.comm_op_apply u
  map_rho' := φ.map_rho'
  map_theta' := φ.map_theta'

/-- Underlying `RBOHom` of `RBOEquiv.ofBijective φ hG hH` is `φ`. -/
@[simp] theorem toRBOHom_ofBijective {act : Action LYG LYH} {T' T : H →ₗ[R] G}
    (φ : RBOHom act T' T) (hG : Function.Bijective φ.psiG) (hH : Function.Bijective φ.psiH) :
    (ofBijective φ hG hH).toRBOHom = φ := by
  ext x <;> simp [ofBijective] <;> rfl

end RBOEquiv

end RBO

/-! ### 5. Graph characterization, Nijenhuis lifts, and projection RBOs -/

namespace Action

section GraphAndNijenhuis

variable {R : Type u} {G : Type v} {H : Type w} [CommRing R]
variable [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
variable {LYG : Algebra R G} {LYH : Algebra R H}

/-- The graph submodule `{(T u, u) | u ∈ H}` of a linear map `T : H →ₗ[R] G` inside `G × H`. -/
def graphSubmodule (_act : Action LYG LYH) (T : H →ₗ[R] G) : Submodule R (G × H) where
  carrier := {p : G × H | p.1 = T p.2}
  zero_mem' := (map_zero T).symm
  add_mem' {p q} hp hq := by
    change p.1 + q.1 = T (p.2 + q.2)
    rw [map_add, ← hp, ← hq]
  smul_mem' r p hp := by
    change r • p.1 = T (r • p.2)
    rw [map_smul, ← hp]

/-- Membership in `act.graphSubmodule T`. -/
@[simp, grind =] theorem mem_graphSubmodule (act : Action LYG LYH) (T : H →ₗ[R] G) (p : G × H) :
    p ∈ act.graphSubmodule T ↔ p.1 = T p.2 := Iff.rfl

end GraphAndNijenhuis

end Action

section GraphAndNijenhuisTheorems

variable {R : Type u} {G : Type v} {H : Type w} [CommRing R]
variable [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
variable {LYG : Algebra R G} {LYH : Algebra R H}

/-- **Graph characterization**: a linear map `T : H →ₗ[R] G` is a relative Rota-Baxter operator of
weight `1` with respect to `act` if and only if its graph submodule is closed under both brackets
of the semidirect product `act.semidirect`. -/
theorem isRelativeRotaBaxterOp_one_iff_graphSubmodule (act : Action LYG LYH) (T : H →ₗ[R] G) :
    IsRelativeRotaBaxterOp act 1 T ↔
      (∀ p ∈ act.graphSubmodule T, ∀ q ∈ act.graphSubmodule T,
        act.semidirect.bracket p q ∈ act.graphSubmodule T) ∧
      (∀ p ∈ act.graphSubmodule T, ∀ q ∈ act.graphSubmodule T, ∀ r ∈ act.graphSubmodule T,
        act.semidirect.triple p q r ∈ act.graphSubmodule T) := by
  rw [isRelativeRotaBaxterOp_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun p hp q hq ↦ ?_, fun p hp q hq r hr ↦ ?_⟩
    · simp only [Action.mem_graphSubmodule] at hp hq ⊢
      rw [Action.semidirect_bracket_apply, hp, hq]
      simpa using h1 p.2 q.2
    · simp only [Action.mem_graphSubmodule] at hp hq hr ⊢
      rw [Action.semidirect_triple_apply, hp, hq, hr]
      simpa using h2 p.2 q.2 r.2
  · rintro ⟨h1, h2⟩
    refine ⟨fun u v ↦ ?_, fun u v w ↦ ?_⟩
    · have hc := h1 (T u, u) rfl (T v, v) rfl
      simpa using hc
    · have hc := h2 (T u, u) rfl (T v, v) rfl (T w, w) rfl
      simpa using hc

/-- The graph of a weight-`1` relative Rota-Baxter operator bundled as a `Subalgebra` of
`act.semidirect`. -/
def Action.graphSubalgebra (act : Action LYG LYH) (T : H →ₗ[R] G)
    (hT : IsRelativeRotaBaxterOp act 1 T) : Subalgebra act.semidirect where
  toSubmodule := act.graphSubmodule T
  bracket_mem' hp hq :=
    ((isRelativeRotaBaxterOp_one_iff_graphSubmodule act T).mp hT).1 _ hp _ hq
  triple_mem' hp hq hr :=
    ((isRelativeRotaBaxterOp_one_iff_graphSubmodule act T).mp hT).2 _ hp _ hq _ hr

/-- Underlying submodule of `act.graphSubalgebra T hT`. -/
@[simp] theorem Action.graphSubalgebra_toSubmodule (act : Action LYG LYH) (T : H →ₗ[R] G)
    (hT : IsRelativeRotaBaxterOp act 1 T) :
    (act.graphSubalgebra T hT).toSubmodule = act.graphSubmodule T := by rfl

/-- The block-matrix endomorphism `N_{wt, T}(x, u) = (-(wt • x) + T u, 0)` on `G × H`, which is a
Nijenhuis operator on `act.semidirect` if and only if `T` is a relative Rota-Baxter operator of
weight `wt`. -/
def Action.nijenhuisLift (_act : Action LYG LYH) (wt : R) (T : H →ₗ[R] G) :
    Module.End R (G × H) where
  toFun p := (-(wt • p.1) + T p.2, 0)
  map_add' p q := by ext <;> simp [smul_add]; abel
  map_smul' r p := by ext <;> simp [smul_add, smul_comm wt r]

/-- Evaluating `act.nijenhuisLift wt T` at `p : G × H`. -/
@[simp, grind =] theorem Action.nijenhuisLift_apply (act : Action LYG LYH) (wt : R)
    (T : H →ₗ[R] G) (p : G × H) : act.nijenhuisLift wt T p = (-(wt • p.1) + T p.2, 0) := by rfl

private lemma nijenhuisLift_self_aux (act : Action LYG LYH) (wt : R) (T : H →ₗ[R] G)
    (p : G × H) :
    act.nijenhuisLift wt T (-(wt • p) - act.nijenhuisLift wt T p) = 0 := by
  ext <;> simp [smul_neg]

private lemma nijenhuisLift_inl (act : Action LYG LYH) (wt : R) (T : H →ₗ[R] G) (x : G) :
    act.nijenhuisLift wt T (x, (0 : H)) = -(wt • ((x, (0 : H)) : G × H)) := by
  ext <;> simp

private lemma nijenhuisLift_binary_inl_left (act : Action LYG LYH) (wt : R) (T : H →ₗ[R] G)
    (x : G) (q : G × H) :
    let N := act.nijenhuisLift wt T
    let p : G × H := (x, 0)
    act.semidirect.bracket (N p) (N q) =
      N (act.semidirect.bracket (N p) q + act.semidirect.bracket p (N q) -
        N (act.semidirect.bracket p q)) := by
  intro N p
  have hNp : N p = -(wt • p) := nijenhuisLift_inl act wt T x
  have hcomm : act.semidirect.bracket (N p) (N q) = -(wt • act.semidirect.bracket p (N q)) := by
    rw [hNp, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply]
  have hN1 : N (-(wt • act.semidirect.bracket p q) - N (act.semidirect.bracket p q)) = 0 :=
    nijenhuisLift_self_aux act wt T (act.semidirect.bracket p q)
  have hrep : act.semidirect.bracket (N p) q + act.semidirect.bracket p (N q) -
        N (act.semidirect.bracket p q) =
      (-(wt • act.semidirect.bracket p q) - N (act.semidirect.bracket p q)) +
        act.semidirect.bracket p (N q) := by
    rw [hNp, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply]; abel
  have hPN : N (act.semidirect.bracket p (N q)) = -(wt • act.semidirect.bracket p (N q)) := by
    ext <;> simp [p, N]
  rw [hrep, map_add, hN1, zero_add, hPN, hcomm]

private lemma nijenhuisLift_binary_inl_right (act : Action LYG LYH) (wt : R) (T : H →ₗ[R] G)
    (p : G × H) (y : G) :
    let N := act.nijenhuisLift wt T
    let q : G × H := (y, 0)
    act.semidirect.bracket (N p) (N q) =
      N (act.semidirect.bracket (N p) q + act.semidirect.bracket p (N q) -
        N (act.semidirect.bracket p q)) := by
  intro N q
  have hNq : N q = -(wt • q) := nijenhuisLift_inl act wt T y
  have hcomm : act.semidirect.bracket (N p) (N q) = -(wt • act.semidirect.bracket (N p) q) := by
    rw [hNq, map_neg, map_smul]
  have hN1 : N (-(wt • act.semidirect.bracket p q) - N (act.semidirect.bracket p q)) = 0 :=
    nijenhuisLift_self_aux act wt T (act.semidirect.bracket p q)
  have hrep : act.semidirect.bracket (N p) q + act.semidirect.bracket p (N q) -
        N (act.semidirect.bracket p q) =
      (-(wt • act.semidirect.bracket p q) - N (act.semidirect.bracket p q)) +
        act.semidirect.bracket (N p) q := by
    rw [hNq, map_neg, map_smul]; abel
  have hPN : N (act.semidirect.bracket (N p) q) = -(wt • act.semidirect.bracket (N p) q) := by
    ext <;> simp [q, N]
  rw [hrep, map_add, hN1, zero_add, hPN, hcomm]

private def nijTorTer (act : Action LYG LYH) (wt : R) (T : H →ₗ[R] G) (p q r : G × H) : G × H :=
  let N := act.nijenhuisLift wt T
  let S := act.semidirect
  S.triple (N p) (N q) (N r) -
    N (S.triple (N p) (N q) r + S.triple (N p) q (N r) + S.triple p (N q) (N r) -
      N (S.triple (N p) q r + S.triple p (N q) r + S.triple p q (N r)) +
      N (N (S.triple p q r)))

private lemma nijTorTer_add_left (act : Action LYG LYH) (wt : R) (T : H →ₗ[R] G)
    (p₁ p₂ q r : G × H) :
    nijTorTer act wt T (p₁ + p₂) q r =
      nijTorTer act wt T p₁ q r + nijTorTer act wt T p₂ q r := by
  simp only [nijTorTer, map_add, map_sub, LinearMap.add_apply]; abel

private lemma nijTorTer_add_mid (act : Action LYG LYH) (wt : R) (T : H →ₗ[R] G)
    (p q₁ q₂ r : G × H) :
    nijTorTer act wt T p (q₁ + q₂) r =
      nijTorTer act wt T p q₁ r + nijTorTer act wt T p q₂ r := by
  simp only [nijTorTer, map_add, map_sub, LinearMap.add_apply]; abel

private lemma nijTorTer_add_right (act : Action LYG LYH) (wt : R) (T : H →ₗ[R] G)
    (p q r₁ r₂ : G × H) :
    nijTorTer act wt T p q (r₁ + r₂) =
      nijTorTer act wt T p q r₁ + nijTorTer act wt T p q r₂ := by
  simp only [nijTorTer, map_add, map_sub]; abel

private lemma nijTorTer_inl_left (act : Action LYG LYH) (wt : R) (T : H →ₗ[R] G)
    (x : G) (q r : G × H) : nijTorTer act wt T (x, 0) q r = 0 := by
  dsimp only [nijTorTer]
  set N := act.nijenhuisLift wt T; set S := act.semidirect; set p : G × H := (x, 0)
  have hNp : N p = -(wt • p) := nijenhuisLift_inl act wt T x
  have hPN : N (S.triple p (N q) (N r)) = -(wt • S.triple p (N q) (N r)) := by
    ext <;> simp [p, N, S]
  have hsplit :
      S.triple (N p) (N q) r + S.triple (N p) q (N r) + S.triple p (N q) (N r) -
        N (S.triple (N p) q r + S.triple p (N q) r + S.triple p q (N r)) +
        N (N (S.triple p q r)) =
      S.triple p (N q) (N r) + (-(wt • S.triple p (N q) r) - N (S.triple p (N q) r)) +
        (-(wt • S.triple p q (N r)) - N (S.triple p q (N r))) -
        N (-(wt • S.triple p q r) - N (S.triple p q r)) := by
    simp only [hNp, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, map_add, map_sub]
    abel
  rw [hsplit, map_sub, map_add, map_add, hPN, nijenhuisLift_self_aux, nijenhuisLift_self_aux,
    nijenhuisLift_self_aux, map_zero, sub_zero, add_zero, add_zero, hNp, map_neg, map_smul,
    LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.smul_apply, sub_self]

private lemma nijTorTer_inl_mid (act : Action LYG LYH) (wt : R) (T : H →ₗ[R] G)
    (p : G × H) (y : G) (r : G × H) : nijTorTer act wt T p (y, 0) r = 0 := by
  dsimp only [nijTorTer]
  set N := act.nijenhuisLift wt T; set S := act.semidirect; set q : G × H := (y, 0)
  have hNq : N q = -(wt • q) := nijenhuisLift_inl act wt T y
  have hPN : N (S.triple (N p) q (N r)) = -(wt • S.triple (N p) q (N r)) := by
    ext <;> simp [q, N, S]
  have hsplit :
      S.triple (N p) (N q) r + S.triple (N p) q (N r) + S.triple p (N q) (N r) -
        N (S.triple (N p) q r + S.triple p (N q) r + S.triple p q (N r)) +
        N (N (S.triple p q r)) =
      S.triple (N p) q (N r) + (-(wt • S.triple (N p) q r) - N (S.triple (N p) q r)) +
        (-(wt • S.triple p q (N r)) - N (S.triple p q (N r))) -
        N (-(wt • S.triple p q r) - N (S.triple p q r)) := by
    simp only [hNq, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, map_add, map_sub]
    abel
  rw [hsplit, map_sub, map_add, map_add, hPN, nijenhuisLift_self_aux, nijenhuisLift_self_aux,
    nijenhuisLift_self_aux, map_zero, sub_zero, add_zero, add_zero, hNq, map_neg, map_smul,
    LinearMap.neg_apply, LinearMap.smul_apply, sub_self]

private lemma nijTorTer_inl_right (act : Action LYG LYH) (wt : R) (T : H →ₗ[R] G)
    (p q : G × H) (z : G) : nijTorTer act wt T p q (z, 0) = 0 := by
  dsimp only [nijTorTer]
  set N := act.nijenhuisLift wt T; set S := act.semidirect; set r : G × H := (z, 0)
  have hNr : N r = -(wt • r) := nijenhuisLift_inl act wt T z
  have hPN : N (S.triple (N p) (N q) r) = -(wt • S.triple (N p) (N q) r) := by
    ext <;> simp [r, N, S]
  have hsplit :
      S.triple (N p) (N q) r + S.triple (N p) q (N r) + S.triple p (N q) (N r) -
        N (S.triple (N p) q r + S.triple p (N q) r + S.triple p q (N r)) +
        N (N (S.triple p q r)) =
      S.triple (N p) (N q) r + (-(wt • S.triple (N p) q r) - N (S.triple (N p) q r)) +
        (-(wt • S.triple p (N q) r) - N (S.triple p (N q) r)) -
        N (-(wt • S.triple p q r) - N (S.triple p q r)) := by
    simp only [hNr, map_neg, map_smul, map_add, map_sub]; abel
  rw [hsplit, map_sub, map_add, map_add, hPN, nijenhuisLift_self_aux, nijenhuisLift_self_aux,
    nijenhuisLift_self_aux, map_zero, sub_zero, add_zero, add_zero, hNr, map_neg, map_smul,
    sub_self]

private lemma nijenhuisLift_binary_inr (act : Action LYG LYH) (wt : R) (T : H →ₗ[R] G)
    (u v : H) :
    let N := act.nijenhuisLift wt T
    let S := act.semidirect
    (N (S.bracket (N (0, u)) (0, v) + S.bracket (0, u) (N (0, v)) -
      N (S.bracket (0, u) (0, v)))).1 =
      T (act.rho (T u) v - act.rho (T v) u + wt • LYH.bracket u v) := by
  simp only [Action.nijenhuisLift_apply, Action.semidirect_bracket_apply, Prod.fst_add,
    Prod.fst_sub, map_zero, LinearMap.zero_apply, smul_zero, neg_zero,
    zero_add, add_zero, sub_zero, zero_sub, map_add, map_sub, map_neg, map_smul]
  abel

private lemma nijenhuisLift_ternary_inr (act : Action LYG LYH) (wt : R) (T : H →ₗ[R] G)
    (u v w : H) :
    let N := act.nijenhuisLift wt T
    let S := act.semidirect
    (N (S.triple (N (0, u)) (N (0, v)) (0, w) + S.triple (N (0, u)) (0, v) (N (0, w)) +
        S.triple (0, u) (N (0, v)) (N (0, w)) -
      N (S.triple (N (0, u)) (0, v) (0, w) + S.triple (0, u) (N (0, v)) (0, w) +
        S.triple (0, u) (0, v) (N (0, w))) +
      N (N (S.triple (0, u) (0, v) (0, w))))).1 =
      T (act.derivOp (T u) (T v) w + act.theta (T v) (T w) u - act.theta (T u) (T w) v +
        (wt * wt) • LYH.triple u v w) := by
  simp only [Action.nijenhuisLift_apply, Action.semidirect_triple_apply, Prod.fst_add,
    Prod.fst_sub, map_zero, LinearMap.zero_apply, smul_zero, neg_zero,
    zero_add, add_zero, sub_zero, zero_sub, map_add, map_sub, map_neg, map_smul, smul_neg]
  rw [neg_neg, smul_smul]
  abel

/-- **Nijenhuis lift characterization**: a linear map `T : H →ₗ[R] G` is a relative Rota-Baxter
operator of weight `wt` with respect to `act` if and only if `act.nijenhuisLift wt T` is a
Nijenhuis operator on `act.semidirect`. -/
theorem isNijenhuisOp_nijenhuisLift_iff (act : Action LYG LYH) (wt : R) (T : H →ₗ[R] G) :
    IsNijenhuisOp act.semidirect (act.nijenhuisLift wt T) ↔ IsRelativeRotaBaxterOp act wt T := by
  rw [isNijenhuisOp_iff, isRelativeRotaBaxterOp_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun u v ↦ ?_, fun u v w ↦ ?_⟩
    · have h := congrArg Prod.fst (h1 (0, u) (0, v))
      rw [nijenhuisLift_binary_inr act wt T u v] at h
      simpa using h
    · have h := congrArg Prod.fst (h2 (0, u) (0, v) (0, w))
      rw [nijenhuisLift_ternary_inr act wt T u v w] at h
      simpa using h
  · rintro ⟨h1, h2⟩
    let N := act.nijenhuisLift wt T
    let S := act.semidirect
    refine ⟨fun p q ↦ ?_, fun p q r ↦ ?_⟩
    · have hp : p = (p.1, (0 : H)) + ((0 : G), p.2) := by ext <;> simp
      have hq : q = (q.1, (0 : H)) + ((0 : G), q.2) := by ext <;> simp
      rw [hp, hq]
      simp only [map_add, LinearMap.add_apply]
      rw [nijenhuisLift_binary_inl_left act wt T p.1 (q.1, 0),
        nijenhuisLift_binary_inl_left act wt T p.1 (0, q.2),
        nijenhuisLift_binary_inl_right act wt T (0, p.2) q.1]
      have h00 : S.bracket (N (0, p.2)) (N (0, q.2)) =
          N (S.bracket (N (0, p.2)) (0, q.2) + S.bracket (0, p.2) (N (0, q.2)) -
            N (S.bracket (0, p.2) (0, q.2))) := by
        ext
        · dsimp only [N, S]
          rw [nijenhuisLift_binary_inr act wt T p.2 q.2]
          simpa using h1 p.2 q.2
        · simp [N, S]
      rw [h00]
      simp only [map_add, map_sub]
      abel
    · apply sub_eq_zero.mp
      change nijTorTer act wt T p q r = 0
      have hp : p = (p.1, (0 : H)) + ((0 : G), p.2) := by ext <;> simp
      have hq : q = (q.1, (0 : H)) + ((0 : G), q.2) := by ext <;> simp
      have hr : r = (r.1, (0 : H)) + ((0 : G), r.2) := by ext <;> simp
      rw [hp, nijTorTer_add_left, nijTorTer_inl_left, zero_add,
        hq, nijTorTer_add_mid, nijTorTer_inl_mid, zero_add,
        hr, nijTorTer_add_right, nijTorTer_inl_right, zero_add]
      apply sub_eq_zero.mpr
      ext
      · rw [nijenhuisLift_ternary_inr act wt T p.2 q.2 r.2]
        simpa using h2 p.2 q.2 r.2
      · simp

/-- The positive-sign block endomorphism `N⁺_T(x, u) = (x + T u, 0)` on `G × H`, which coincides
with `act.nijenhuisLift (-1) T`. -/
def Action.positiveNijenhuisLift (_act : Action LYG LYH) (T : H →ₗ[R] G) :
    Module.End R (G × H) where
  toFun p := (p.1 + T p.2, 0)
  map_add' p q := by ext <;> simp; abel
  map_smul' r p := by ext <;> simp [smul_add]

/-- Evaluating `act.positiveNijenhuisLift T` at `p : G × H`. -/
@[simp, grind =] theorem Action.positiveNijenhuisLift_apply (act : Action LYG LYH) (T : H →ₗ[R] G)
    (p : G × H) : act.positiveNijenhuisLift T p = (p.1 + T p.2, 0) := by rfl

/-- `act.positiveNijenhuisLift T` equals `act.nijenhuisLift (-1) T`. -/
theorem Action.positiveNijenhuisLift_eq_nijenhuisLift_neg_one (act : Action LYG LYH)
    (T : H →ₗ[R] G) : act.positiveNijenhuisLift T = act.nijenhuisLift (-1) T := by
  ext p <;> simp

/-- `act.positiveNijenhuisLift T` is a Nijenhuis operator on `act.semidirect` if and only if `T`
is a relative Rota-Baxter operator of weight `-1`. -/
theorem isNijenhuisOp_positiveNijenhuisLift_iff (act : Action LYG LYH) (T : H →ₗ[R] G) :
    IsNijenhuisOp act.semidirect (act.positiveNijenhuisLift T) ↔
      IsRelativeRotaBaxterOp act (-1) T := by
  rw [Action.positiveNijenhuisLift_eq_nijenhuisLift_neg_one, isNijenhuisOp_nijenhuisLift_iff]

/-- When `LYH` is abelian, `act.positiveNijenhuisLift T` is a Nijenhuis operator on
`act.semidirect` if and only if `T` is a relative Rota-Baxter operator of any weight `wt`. -/
theorem isNijenhuisOp_positiveNijenhuisLift_iff_of_isAbelian (act : Action LYG LYH)
    (hH : LYH.IsAbelian) (wt : R) (T : H →ₗ[R] G) :
    IsNijenhuisOp act.semidirect (act.positiveNijenhuisLift T) ↔
      IsRelativeRotaBaxterOp act wt T := by
  rw [isNijenhuisOp_positiveNijenhuisLift_iff, isRelativeRotaBaxterOp_iff_of_isAbelian hH (-1) wt]

end GraphAndNijenhuisTheorems

section ProjectionRBO

variable {R : Type u} {G : Type v} [CommRing R] [AddCommGroup G] [Module R G]

/-- **Projection relative Rota-Baxter operator**: if `LY : Algebra R G` satisfies
`LY.derived ≤ LY.center` (so its adjoint representation is an action), `S` is an abelian
subalgebra, `T_sub` is a complementary submodule (`IsCompl S.toSubmodule T_sub`), and
`LY.derived.toSubmodule ≤ T_sub`, then the projection `P` onto `S` along `T_sub` is a relative
Rota-Baxter operator of weight `1` for `Action.adjointAction`. -/
theorem isRelativeRotaBaxterOp_projection_of_isCompl {LY : Algebra R G}
    {S : Subalgebra LY} {T_sub : Submodule R G}
    (hadj : LY.derived ≤ LY.center) (hS : S.IsAbelian)
    (hST : IsCompl S.toSubmodule T_sub) (hder : LY.derived.toSubmodule ≤ T_sub) :
    let P : Module.End R G :=
      S.toSubmodule.subtype.comp
        (LinearMap.linearProjOfIsCompl T_sub S.toSubmodule.subtype Subtype.val_injective
          (by simpa using hST))
    IsRelativeRotaBaxterOp (Action.adjointAction hadj) 1 P := by
  intro P
  have hP_ker : ∀ x : G, x ∈ LY.derived.toSubmodule → P x = 0 := fun x hx ↦ by
    simp only [P, LinearMap.comp_apply, Submodule.coe_subtype]
    rw [LinearMap.linearProjOfIsCompl_apply_right' T_sub S.toSubmodule.subtype
      Subtype.val_injective (by simpa using hST) x (hder hx), ZeroMemClass.coe_zero]
  have hP_mem : ∀ x : G, P x ∈ S := fun x ↦ Submodule.coe_mem _
  have hS' := S.isAbelian_iff.mp hS
  rw [isRelativeRotaBaxterOp_iff]
  refine ⟨fun u v ↦ ?_, fun u v w ↦ ?_⟩
  · rw [hS'.1 (P u) (hP_mem u) (P v) (hP_mem v), one_smul,
      Action.adjointAction_rho_apply, Action.adjointAction_rho_apply]
    symm
    refine hP_ker _ (Submodule.add_mem _ (Submodule.sub_mem _ ?_ ?_) ?_)
    · exact LY.bracket_mem_derived (P u) v
    · exact LY.bracket_mem_derived (P v) u
    · exact LY.bracket_mem_derived u v
  · rw [hS'.2 (P u) (hP_mem u) (P v) (hP_mem v) (P w) (hP_mem w), one_mul, one_smul,
      Action.adjointAction_derivOp_apply, Action.adjointAction_theta_apply,
      Action.adjointAction_theta_apply]
    symm
    refine hP_ker _ (Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_)
    · exact LY.triple_mem_derived (P u) (P v) w
    · exact LY.triple_mem_derived u (P v) (P w)
    · exact LY.triple_mem_derived v (P u) (P w)
    · exact LY.triple_mem_derived u v w

end ProjectionRBO

end LieYamaguti
