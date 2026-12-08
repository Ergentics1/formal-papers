module

public import PaperLib.Logic.NonClassical.OrthomodularLattice
public import PaperLib.Order.Lattice.Orthoposet.Constructions

/-!
# Quasi-Implication Algebras and Orthomodular Lattices

Hardegree (1981) introduced quasi-implication algebras as the implicational fragment of
orthomodular quantum logic, axiomatizing the Sasaki hook $x \to_S y = x^\perp \sqcup (x \sqcap y)$
purely by three equational identities:
- `(QI1)` $(x \cdot y) \cdot x = x$,
- `(QI2)` $(x \cdot y) \cdot (x \cdot z) = (y \cdot x) \cdot (y \cdot z)$,
- `(QI3)` $((x \cdot y) \cdot (y \cdot x)) \cdot x = ((y \cdot x) \cdot (x \cdot y)) \cdot y$.

Every nonempty quasi-implication algebra carries a canonical constant top element $x \cdot x$ and a
partial order $x \le y \iff x \cdot y = x \cdot x$. When bounded by $0$ and $1$ satisfying
$x \cdot x = 1$ and $0 \cdot x = 1$, bounded quasi-implication algebras are definitionally
cryptomorphic to complementation-based orthomodular lattices (`ComplOrthomodularLattice`) via
$x^\perp = x \cdot 0$, $x \sqcup y = ((x \cdot y) \cdot (y \cdot x)) \cdot x$, and
$x \sqcap y = ((x \cdot y) \cdot (x \cdot 0)) \cdot 0$.

## Main declarations

- `QuasiImplicationAlgebra`, `QuasiImplicationAlgebra.ext`: typeclass of Hardegree
  quasi-implication algebras and extensionality.
- `QuasiImplicationAlgebra.qImp_self_qImp`, `QuasiImplicationAlgebra.qImp_self_eq_qImp_qImp`,
  `QuasiImplicationAlgebra.qImp_self_eq`, `QuasiImplicationAlgebra.qImp_qImp_eq_qImp_qImp`,
  `QuasiImplicationAlgebra.topElem`, `QuasiImplicationAlgebra.qLe`,
  `QuasiImplicationAlgebra.toPartialOrder`,
  `QuasiImplicationAlgebra.qImp_qImp_eq_self_of_qImp_eq_self`: elementary identities, constant
  top element, and induced partial order.
- `BoundedQuasiImplicationAlgebra`, `BoundedQuasiImplicationAlgebra.ext`,
  `BoundedQuasiImplicationAlgebra.one_qImp`, `BoundedQuasiImplicationAlgebra.qImp_one`,
  `BoundedQuasiImplicationAlgebra.qImp_zero_qImp_zero`, `BoundedQuasiImplicationAlgebra.qCompl`,
  `BoundedQuasiImplicationAlgebra.qSup`, `BoundedQuasiImplicationAlgebra.qInf`,
  `BoundedQuasiImplicationAlgebra.toComplOrthomodularLattice`,
  `BoundedQuasiImplicationAlgebra.inf_eq_qImp_qImp_zero`: bounded quasi-implication algebras and
  their induced orthomodular lattice structure.
- `ComplOrthomodularLattice.toQuasiImplicationAlgebra`,
  `ComplOrthomodularLattice.toBoundedQuasiImplicationAlgebra`,
  `ComplOrthomodularLattice.sasakiHook_sasakiHook_compl_compl`,
  `ComplOrthomodularLattice.toBoundedQuasiImplicationAlgebra_toComplOrthomodularLattice`,
  `BoundedQuasiImplicationAlgebra.toComplOrthomodularLattice_toBoundedQuasiImplicationAlgebra`:
  Sasaki-hook quasi-implication structure on orthomodular lattices and exact round-trip theorems.
- `BooleanAlgebra.toBoundedQuasiImplicationAlgebra`, `Bool.instBoundedQuasiImplicationAlgebra`,
  `ModularM.instBoundedQuasiImplicationAlgebraSum`,
  `ModularM.not_qImp_exchange_of_nontrivial`: Boolean and non-Boolean orthomodular witnesses.
-/

@[expose] public section

/-- A *quasi-implication algebra* in the sense of Hardegree (1981) is a set equipped with a
binary operation `qImp` (`·`) satisfying `(x · y) · x = x`,
`(x · y) · (x · z) = (y · x) · (y · z)`, and
`((x · y) · (y · x)) · x = ((y · x) · (x · y)) · y`. -/
class QuasiImplicationAlgebra (A : Type*) where
  /-- Quasi-implication operation `x · y`. -/
  qImp : A → A → A
  /-- Absorption axiom `(QI1)`: `(x · y) · x = x`. -/
  qImp_qImp_self (x y : A) : qImp (qImp x y) x = x
  /-- Exchange-distribution axiom `(QI2)`: `(x · y) · (x · z) = (y · x) · (y · z)`. -/
  qImp_qImp_comm (x y z : A) : qImp (qImp x y) (qImp x z) = qImp (qImp y x) (qImp y z)
  /-- Join-symmetry axiom `(QI3)`: `((x · y) · (y · x)) · x = ((y · x) · (x · y)) · y`. -/
  qImp_sup_symm (x y : A) :
    qImp (qImp (qImp x y) (qImp y x)) x = qImp (qImp (qImp y x) (qImp x y)) y

namespace QuasiImplicationAlgebra

/-- Extensionality for `QuasiImplicationAlgebra` structures on the same carrier `A`. -/
@[ext]
theorem ext {A : Type*} {I J : QuasiImplicationAlgebra A}
    (hq : ∀ x y : A, @qImp A I x y = @qImp A J x y) : I = J := by
  cases I; cases J; congr; funext x y; exact hq x y

section Elementary

variable {A : Type*} [QuasiImplicationAlgebra A]

/-- Left idempotence of quasi-implication: `x · (x · y) = x · y`. -/
theorem qImp_self_qImp (x y : A) : qImp x (qImp x y) = qImp x y := by
  have h1 : qImp (qImp (qImp x y) x) (qImp x y) = qImp x y := qImp_qImp_self (qImp x y) x
  rwa [qImp_qImp_self x y] at h1

/-- Self-implication equality `x · x = (x · y) · (x · y)`. -/
theorem qImp_self_eq_qImp_qImp (x y : A) : qImp x x = qImp (qImp x y) (qImp x y) := by
  have h1 := qImp_sup_symm x (qImp x y)
  rw [qImp_self_qImp x y, qImp_qImp_self x y, qImp_qImp_self x y, qImp_self_qImp x y] at h1
  exact h1

/-- Constancy of diagonal quasi-implications: `x · x = y · y`. -/
theorem qImp_self_eq (x y : A) : qImp x x = qImp y y :=
  calc qImp x x
    _ = qImp (qImp x y) (qImp x y) := qImp_self_eq_qImp_qImp x y
    _ = qImp (qImp x y) (qImp (qImp x y) (qImp x y)) :=
        (qImp_self_qImp (qImp x y) (qImp x y)).symm
    _ = qImp (qImp x y) (qImp x x) := by rw [← qImp_self_eq_qImp_qImp x y]
    _ = qImp (qImp y x) (qImp y x) := qImp_qImp_comm x y x
    _ = qImp y y := (qImp_self_eq_qImp_qImp y x).symm

/-- Import-export identity `(x · y) · (x · z) = x · ((x · y) · z)`. -/
theorem qImp_qImp_eq_qImp_qImp (x y z : A) :
    qImp (qImp x y) (qImp x z) = qImp x (qImp (qImp x y) z) :=
  calc qImp (qImp x y) (qImp x z)
    _ = qImp (qImp x (qImp x y)) (qImp x z) := by rw [qImp_self_qImp]
    _ = qImp (qImp (qImp x y) x) (qImp (qImp x y) z) := qImp_qImp_comm x (qImp x y) z
    _ = qImp x (qImp (qImp x y) z) := by rw [qImp_qImp_self]

/-- Intrinsic partial order `x ≤ y` defined by `x · y = x · x`. -/
def qLe (x y : A) : Prop := qImp x y = qImp x x

/-- Definitional equality unfolding `QuasiImplicationAlgebra.qLe`. -/
lemma qLe_def (x y : A) : qLe x y = (qImp x y = qImp x x) := rfl

/-- Characterization of `QuasiImplicationAlgebra.qLe x y`. -/
@[simp, grind =] lemma qLe_iff {x y : A} : qLe x y ↔ qImp x y = qImp x x := Iff.rfl

/-- Reflexivity of `QuasiImplicationAlgebra.qLe`. -/
theorem qLe_refl (x : A) : qLe x x := rfl

/-- Antisymmetry of `QuasiImplicationAlgebra.qLe`. -/
theorem qLe_antisymm {x y : A} (hxy : qLe x y) (hyx : qLe y x) : x = y := by
  have hx : qImp (qImp (qImp x y) (qImp y x)) x = x := by
    rw [qLe_iff.mp hxy, qLe_iff.mp hyx, ← qImp_self_eq x y,
      ← qImp_self_eq_qImp_qImp x x, qImp_qImp_self x x]
  have hy : qImp (qImp (qImp y x) (qImp x y)) y = y := by
    rw [qLe_iff.mp hxy, qLe_iff.mp hyx, ← qImp_self_eq y x,
      ← qImp_self_eq_qImp_qImp y y, qImp_qImp_self y y]
  exact hx.symm.trans ((qImp_sup_symm x y).trans hy)

/-- Left-monotonicity: `y · z = y · y` implies `(x · y) · (x · z) = (x · y) · (x · y)`. -/
theorem qImp_qImp_eq_self_of_qImp_eq_self {x y z : A} (h : qImp y z = qImp y y) :
    qImp (qImp x y) (qImp x z) = qImp (qImp x y) (qImp x y) :=
  calc qImp (qImp x y) (qImp x z)
    _ = qImp (qImp y x) (qImp y z) := qImp_qImp_comm x y z
    _ = qImp (qImp y x) (qImp y y) := by rw [h]
    _ = qImp (qImp y x) (qImp (qImp y x) (qImp y x)) := by rw [← qImp_self_eq_qImp_qImp y x]
    _ = qImp (qImp y x) (qImp y x) := qImp_self_qImp _ _
    _ = qImp y y := (qImp_self_eq_qImp_qImp y x).symm
    _ = qImp x x := qImp_self_eq y x
    _ = qImp (qImp x y) (qImp x y) := qImp_self_eq_qImp_qImp x y

/-- Transitivity of `QuasiImplicationAlgebra.qLe`. -/
theorem qLe_trans {x y z : A} (hxy : qLe x y) (hyz : qLe y z) : qLe x z := by
  have h1 := qImp_qImp_eq_self_of_qImp_eq_self (x := x) hyz
  rw [qLe_iff.mp hxy, ← qImp_self_eq_qImp_qImp x x] at h1
  have h2 : qImp (qImp x x) (qImp x z) = qImp x z := by
    rw [qImp_self_eq_qImp_qImp x z, qImp_qImp_self]
  exact h2.symm.trans h1

end Elementary

/-- Canonical constant top element `x · x` in a nonempty quasi-implication algebra. -/
noncomputable def topElem (A : Type*) [QuasiImplicationAlgebra A] [Nonempty A] : A :=
  qImp (Classical.arbitrary A) (Classical.arbitrary A)

/-- For every `x : A`, `topElem A = qImp x x`. -/
theorem topElem_eq {A : Type*} [QuasiImplicationAlgebra A] [Nonempty A] (x : A) :
    topElem A = qImp x x := qImp_self_eq (Classical.arbitrary A) x

/-- Left identity law `topElem A · x = x`. -/
@[simp, grind =]
theorem topElem_qImp {A : Type*} [QuasiImplicationAlgebra A] [Nonempty A] (x : A) :
    qImp (topElem A) x = x := by rw [topElem_eq x]; exact qImp_qImp_self x x

/-- Right absorption law `x · topElem A = topElem A`. -/
@[simp, grind =]
theorem qImp_topElem {A : Type*} [QuasiImplicationAlgebra A] [Nonempty A] (x : A) :
    qImp x (topElem A) = topElem A := by rw [topElem_eq x, qImp_self_qImp]

/-- Canonical `PartialOrder` structure induced by `QuasiImplicationAlgebra.qLe`. -/
@[instance_reducible]
def toPartialOrder (A : Type*) [QuasiImplicationAlgebra A] : PartialOrder A where
  le := qLe
  le_refl := qLe_refl
  le_trans _ _ _ := qLe_trans
  le_antisymm _ _ := qLe_antisymm

/-- Order relation of `QuasiImplicationAlgebra.toPartialOrder` agrees with `qLe`. -/
@[simp]
theorem toPartialOrder_le (A : Type*) [QuasiImplicationAlgebra A] (x y : A) :
    (toPartialOrder A).toLE.le x y ↔ qLe x y := Iff.rfl

end QuasiImplicationAlgebra

/-- A *bounded quasi-implication algebra* is a quasi-implication algebra equipped with `0` and `1`
such that `x · x = 1` and `0 · x = 1` for all `x`. -/
class BoundedQuasiImplicationAlgebra (A : Type*) extends
    QuasiImplicationAlgebra A, Zero A, One A where
  /-- Diagonal quasi-implications equal `1`. -/
  qImp_self (x : A) : qImp x x = 1
  /-- Zero implies every element: `0 · x = 1`. -/
  zero_qImp (x : A) : qImp 0 x = 1

namespace BoundedQuasiImplicationAlgebra

open QuasiImplicationAlgebra

/-- Extensionality for `BoundedQuasiImplicationAlgebra` structures on the same carrier `A`. -/
@[ext]
theorem ext {A : Type*} {I J : BoundedQuasiImplicationAlgebra A}
    (h0 : @Zero.zero A I.toZero = @Zero.zero A J.toZero)
    (h1 : @One.one A I.toOne = @One.one A J.toOne)
    (hq : ∀ x y : A, @qImp A I.toQuasiImplicationAlgebra x y =
      @qImp A J.toQuasiImplicationAlgebra x y) : I = J := by
  have hz : ∀ (z1 z2 : Zero A), @Zero.zero A z1 = @Zero.zero A z2 → z1 = z2 :=
    fun ⟨_⟩ ⟨_⟩ h ↦ congrArg Zero.mk h
  have ho : ∀ (o1 o2 : One A), @One.one A o1 = @One.one A o2 → o1 = o2 :=
    fun ⟨_⟩ ⟨_⟩ h ↦ congrArg One.mk h
  cases I; cases J; congr
  · exact QuasiImplicationAlgebra.ext hq
  · exact hz _ _ h0
  · exact ho _ _ h1

section OperationsAndLaws

variable {A : Type*} [BoundedQuasiImplicationAlgebra A]

attribute [simp, grind =] qImp_self zero_qImp

/-- Left identity `1 · x = x` in a bounded quasi-implication algebra. -/
@[simp, grind =] theorem one_qImp (x : A) : qImp 1 x = x := by rw [← qImp_self x, qImp_qImp_self]

/-- Right absorption `x · 1 = 1` in a bounded quasi-implication algebra. -/
@[simp, grind =] theorem qImp_one (x : A) : qImp x 1 = 1 := by
  rw [← qImp_self x, qImp_self_qImp, qImp_self]

/-- Double-negation involution `(x · 0) · 0 = x`. -/
@[simp, grind =] theorem qImp_zero_qImp_zero (x : A) : qImp (qImp x 0) 0 = x := by
  have h := qImp_sup_symm x 0
  rw [zero_qImp, qImp_one, one_qImp, one_qImp] at h; exact h.symm

/-- Order characterization `qLe x y ↔ x · y = 1`. -/
@[grind =] theorem qLe_iff_qImp_eq_one {x y : A} : qLe x y ↔ qImp x y = 1 := by
  rw [qLe_iff, qImp_self]

/-- Left-monotonicity `(x · y) · (x · z) = 1` whenever `y · z = 1`. -/
theorem qImp_qImp_eq_one_of_qImp_eq_one {x y z : A} (h : qImp y z = 1) :
    qImp (qImp x y) (qImp x z) = 1 := by
  rw [qImp_qImp_eq_self_of_qImp_eq_self (x := x) (h.trans (qImp_self y).symm), qImp_self]

/-- Derived orthocomplementation `x · 0` in a bounded quasi-implication algebra. -/
def qCompl (x : A) : A := qImp x 0

/-- Definitional equality unfolding `BoundedQuasiImplicationAlgebra.qCompl`. -/
lemma qCompl_def (x : A) : qCompl x = qImp x 0 := rfl

/-- Derived join `((x · y) · (y · x)) · x` in a bounded quasi-implication algebra. -/
def qSup (x y : A) : A := qImp (qImp (qImp x y) (qImp y x)) x

/-- Definitional equality unfolding `BoundedQuasiImplicationAlgebra.qSup`. -/
lemma qSup_def (x y : A) : qSup x y = qImp (qImp (qImp x y) (qImp y x)) x := rfl

/-- Derived meet `((x · y) · (x · 0)) · 0` in a bounded quasi-implication algebra. -/
def qInf (x y : A) : A := qImp (qImp (qImp x y) (qImp x 0)) 0

/-- Definitional equality unfolding `BoundedQuasiImplicationAlgebra.qInf`. -/
lemma qInf_def (x y : A) : qInf x y = qImp (qImp (qImp x y) (qImp x 0)) 0 := rfl

private theorem qImp_qImp_swap_eq_one {a b : A} (h : qImp a b = 1) : qImp a (qImp b a) = 1 := by
  have h1 := qImp_qImp_comm a b (qImp b a)
  rw [h, one_qImp, qImp_self_qImp, qImp_self] at h1; exact h1

private theorem qImp_zero_qImp_self (x : A) : qImp (qImp x 0) x = x :=
  calc qImp (qImp x 0) x
    _ = qImp (qImp x 0) (qImp (qImp x 0) 0) := by rw [qImp_zero_qImp_zero]
    _ = qImp (qImp x 0) 0 := qImp_self_qImp (qImp x 0) 0
    _ = x := qImp_zero_qImp_zero x

private theorem qCompl_qCompl (x : A) : qCompl (qCompl x) = x := qImp_zero_qImp_zero x

/-- Order-reversing contraposition for `qCompl`: `x · y = 1 → (y · 0) · (x · 0) = 1`. -/
theorem qCompl_anti {x y : A} (h : qImp x y = 1) : qImp (qCompl y) (qCompl x) = 1 := by
  have h1 := qImp_qImp_comm x y 0; rw [h, one_qImp] at h1
  have h2 : qImp (qCompl y) (qImp y x) = 1 := by
    rw [qCompl_def, qImp_qImp_comm y 0 x, zero_qImp, zero_qImp, one_qImp]
  have h3 := qImp_qImp_swap_eq_one h2
  rw [qCompl_def] at h3 ⊢; rwa [← h1] at h3

/-- Commutativity of `qSup`. -/
theorem qSup_comm (x y : A) : qSup x y = qSup y x := qImp_sup_symm x y

/-- Left upper-bound law `x · (qSup x y) = 1`. -/
theorem qLe_qSup_left (x y : A) : qImp x (qSup x y) = 1 := by
  have h1 : qImp x (qImp (qImp x y) (qImp y x)) = 1 :=
    calc qImp x (qImp (qImp x y) (qImp y x))
      _ = qImp (qImp x y) (qImp x (qImp y x)) := (qImp_qImp_eq_qImp_qImp x y (qImp y x)).symm
      _ = qImp (qImp y x) (qImp y (qImp y x)) := qImp_qImp_comm x y (qImp y x)
      _ = qImp (qImp y x) (qImp y x) := by rw [qImp_self_qImp]
      _ = 1 := qImp_self _
  exact qImp_qImp_swap_eq_one h1

/-- Right upper-bound law `y · (qSup x y) = 1`. -/
theorem qLe_qSup_right (x y : A) : qImp y (qSup x y) = 1 := by
  rw [qSup_comm]; exact qLe_qSup_left y x

private theorem qImp_qImp_self_of_qImp_zero_qImp {w z : A} (h : qImp (qImp w 0) z = 1) :
    qImp (qImp w z) z = 1 := by
  have ha0 : qImp (qImp w 0) 0 = qImp (qImp z (qImp w 0)) (qImp z 0) := by
    have := qImp_qImp_comm (qImp w 0) z 0; rwa [h, one_qImp] at this
  have hza : qImp (qImp z (qImp w 0)) (qImp w 0) = z := by
    have := qImp_sup_symm (qImp w 0) z; rwa [h, one_qImp, qImp_one, one_qImp] at this
  have hwz : qImp w z = z :=
    calc qImp w z
      _ = qImp (qImp (qImp w 0) 0) z := by rw [qImp_zero_qImp_zero]
      _ = qImp (qImp (qImp z (qImp w 0)) (qImp z 0)) (qImp (qImp z (qImp w 0)) (qImp w 0)) := by
          rw [ha0, hza]
      _ = qImp (qImp z (qImp w 0)) (qImp (qImp (qImp z (qImp w 0)) (qImp z 0)) (qImp w 0)) :=
          qImp_qImp_eq_qImp_qImp _ _ _
      _ = qImp (qImp z (qImp w 0)) (qImp (qImp (qImp w 0) 0) (qImp w 0)) := by rw [← ha0]
      _ = qImp (qImp z (qImp w 0)) (qImp w 0) := by rw [qImp_zero_qImp_self]
      _ = z := hza
  rw [hwz, qImp_self]

/-- Least upper bound property for `qSup`. -/
theorem qSup_le_of_qImp {x y z : A} (hxz : qImp x z = 1) (hyz : qImp y z = 1) :
    qImp (qSup x y) z = 1 := by
  have hx0xy : qImp (qCompl x) (qImp x y) = 1 := by
    rw [qCompl_def, qImp_qImp_comm x 0 y, zero_qImp, zero_qImp, one_qImp]
  have hy0yx : qImp (qCompl y) (qImp y x) = 1 := by
    rw [qCompl_def, qImp_qImp_comm y 0 x, zero_qImp, zero_qImp, one_qImp]
  have hca := qLe_iff_qImp_eq_one.mp
    (qLe_trans (qLe_iff_qImp_eq_one.mpr (qCompl_anti hxz)) (qLe_iff_qImp_eq_one.mpr hx0xy))
  have hcb := qLe_iff_qImp_eq_one.mp
    (qLe_trans (qLe_iff_qImp_eq_one.mpr (qCompl_anti hyz)) (qLe_iff_qImp_eq_one.mpr hy0yx))
  let w := qImp (qImp x y) (qImp y x)
  have hcw : qImp (qCompl z) w = 1 := qLe_iff_qImp_eq_one.mp
    (qLe_trans (qLe_iff_qImp_eq_one.mpr (qImp_qImp_swap_eq_one hca))
      (qLe_iff_qImp_eq_one.mpr (qImp_qImp_eq_one_of_qImp_eq_one hcb)))
  have hw0z : qImp (qImp w 0) z = 1 := by
    have := qCompl_anti hcw; rwa [qCompl_qCompl] at this
  exact qLe_iff_qImp_eq_one.mp
    (qLe_trans (qLe_iff_qImp_eq_one.mpr (qImp_qImp_eq_one_of_qImp_eq_one (x := w) hxz))
      (qLe_iff_qImp_eq_one.mpr (qImp_qImp_self_of_qImp_zero_qImp hw0z)))

private theorem dInf_eq_qInf (x y : A) : qCompl (qSup (qCompl x) (qCompl y)) = qInf x y := by
  suffices h : qSup (qCompl x) (qCompl y) = qImp (qImp x y) (qImp x 0) by
    rw [qCompl_def, h, qInf_def]
  apply qLe_antisymm
  · apply qLe_iff_qImp_eq_one.mpr
    apply qSup_le_of_qImp
    · apply qImp_qImp_swap_eq_one
      rw [qCompl_def, qImp_qImp_comm x 0 y, zero_qImp, zero_qImp, one_qImp]
    · rw [qImp_qImp_comm x y 0]; apply qImp_qImp_swap_eq_one
      rw [qCompl_def, qImp_qImp_comm y 0 x, zero_qImp, zero_qImp, one_qImp]
  · apply qLe_iff_qImp_eq_one.mpr
    let s := qSup (qCompl x) (qCompl y)
    have hcsx : qImp (qCompl s) x = 1 := by
      have := qCompl_anti (qLe_qSup_left (qCompl x) (qCompl y)); rwa [qCompl_qCompl] at this
    have hcsy : qImp (qCompl s) y = 1 := by
      have := qCompl_anti (qLe_qSup_right (qCompl x) (qCompl y)); rwa [qCompl_qCompl] at this
    have hcsxy := qLe_iff_qImp_eq_one.mp
      (qLe_trans (qLe_iff_qImp_eq_one.mpr (qImp_qImp_swap_eq_one hcsx))
        (qLe_iff_qImp_eq_one.mpr (qImp_qImp_eq_one_of_qImp_eq_one hcsy)))
    have hxy0s : qImp (qImp (qImp x y) 0) s = 1 := by
      have := qCompl_anti hcsxy; rwa [qCompl_qCompl] at this
    exact qLe_iff_qImp_eq_one.mp
      (qLe_trans (qLe_iff_qImp_eq_one.mpr
          (qImp_qImp_eq_one_of_qImp_eq_one (qLe_qSup_left (qCompl x) (qCompl y))))
        (qLe_iff_qImp_eq_one.mpr (qImp_qImp_self_of_qImp_zero_qImp hxy0s)))

/-- Complement join law `qSup x (qCompl x) = 1`. -/
theorem qSup_qCompl_eq_one (x : A) : qSup x (qCompl x) = 1 := by
  have h1 : qImp x (qImp x 0) = qImp x 0 := qImp_self_qImp x 0
  rw [qSup_def, qCompl_def, h1, qImp_zero_qImp_self x, qImp_zero_qImp_self x, qImp_self x]

/-- Husimi's orthomodular law in a bounded quasi-implication algebra. -/
theorem orthomodular_of_qImp_eq_one {x y : A} (hxy : qImp x y = 1) :
    y = qSup x (qCompl (qSup (qCompl y) (qCompl (qCompl x)))) := by
  have hx0 : qImp x 0 = qImp (qImp y x) (qImp y 0) := by
    have h1 := qImp_qImp_comm x y 0; rwa [hxy, one_qImp] at h1
  have hyx0 : qImp y (qImp x 0) = qImp x 0 := by
    rw [hx0, (qImp_qImp_eq_qImp_qImp y x (qImp y 0)).symm, qImp_self_qImp]
  have hd := dInf_eq_qInf y (qCompl x)
  rw [hd]
  let d := qInf y (qCompl x)
  have hd0 : qImp d 0 = qImp (qImp x 0) (qImp y 0) := by
    change qImp (qImp (qImp (qImp y (qCompl x)) (qImp y 0)) 0) 0 = qImp (qImp x 0) (qImp y 0)
    rw [qImp_zero_qImp_zero, qCompl_def, hyx0]
  have hdx0 : qImp d (qImp x 0) = 1 := by
    have := qCompl_anti (qLe_qSup_right (qCompl y) (qCompl (qCompl x)))
    rw [hd, qCompl_qCompl] at this; exact this
  have hxd : qImp x d = qImp x 0 := by
    apply qLe_antisymm
    · apply qLe_iff_qImp_eq_one.mpr
      have := qImp_qImp_eq_one_of_qImp_eq_one (x := x) hdx0; rwa [qImp_self_qImp] at this
    · apply qLe_iff_qImp_eq_one.mpr
      rw [qImp_qImp_comm x 0 d, zero_qImp, zero_qImp, one_qImp]
  have hdx : qImp d x = qImp d 0 := by
    apply qLe_antisymm
    · apply qLe_iff_qImp_eq_one.mpr; rw [qImp_qImp_comm d x 0, hxd, qImp_self]
    · apply qLe_iff_qImp_eq_one.mpr; rw [qImp_qImp_comm d 0 x, zero_qImp, zero_qImp, one_qImp]
  have hcxy : qImp (qCompl y) (qCompl x) = 1 := qCompl_anti hxy
  rw [qCompl_def, qCompl_def] at hcxy
  calc y
    _ = qImp (qImp (qImp y 0) (qImp x 0)) (qImp (qImp y 0) 0) := by
        rw [hcxy, one_qImp, qImp_zero_qImp_zero]
    _ = qImp (qImp (qImp x 0) (qImp y 0)) (qImp (qImp x 0) 0) := by
        rw [qImp_qImp_comm (qImp y 0) (qImp x 0) 0]
    _ = qImp (qImp (qImp x 0) (qImp d 0)) x := by
        rw [hd0, qImp_self_qImp, qImp_zero_qImp_zero]
    _ = qSup x d := by rw [qSup_def, hxd, hdx]

end OperationsAndLaws

/-- Canonical `ComplOrthomodularLattice` structure on any `BoundedQuasiImplicationAlgebra`
with `xᶜ = x · 0`, `x ⊔ y = ((x · y) · (y · x)) · x`, `x ⊓ y = (xᶜ ⊔ yᶜ)ᶜ`, `⊥ = 0`, `⊤ = 1`,
and `x ≤ y ↔ x · y = 1`. -/
@[instance_reducible]
def toComplOrthomodularLattice (A : Type*) [BoundedQuasiImplicationAlgebra A] :
    ComplOrthomodularLattice A where
  le x y := qImp x y = 1
  le_refl := qImp_self
  le_trans _ _ _ hxy hyz :=
    qLe_iff_qImp_eq_one.mp (qLe_trans (qLe_iff_qImp_eq_one.mpr hxy) (qLe_iff_qImp_eq_one.mpr hyz))
  le_antisymm _ _ hxy hyx :=
    qLe_antisymm (qLe_iff_qImp_eq_one.mpr hxy) (qLe_iff_qImp_eq_one.mpr hyx)
  sup := qSup
  le_sup_left := qLe_qSup_left
  le_sup_right := qLe_qSup_right
  sup_le _ _ _ hxz hyz := qSup_le_of_qImp hxz hyz
  inf x y := qCompl (qSup (qCompl x) (qCompl y))
  inf_le_left x y := by
    have := qCompl_anti (qLe_qSup_left (qCompl x) (qCompl y)); rwa [qCompl_qCompl] at this
  inf_le_right x y := by
    have := qCompl_anti (qLe_qSup_right (qCompl x) (qCompl y)); rwa [qCompl_qCompl] at this
  le_inf _ _ _ hzx hzy := by
    have := qCompl_anti (qSup_le_of_qImp (qCompl_anti hzx) (qCompl_anti hzy))
    rwa [qCompl_qCompl] at this
  top := 1
  le_top := qImp_one
  bot := 0
  bot_le := zero_qImp
  compl := qCompl
  compl_compl := qImp_zero_qImp_zero
  compl_anti := qCompl_anti
  inf_compl_eq_bot x := by
    change qCompl (qSup (qCompl x) (qCompl (qCompl x))) = 0
    rw [qCompl_qCompl, qSup_comm, qSup_qCompl_eq_one, qCompl_def, one_qImp]
  sup_compl_eq_top := qSup_qCompl_eq_one
  orthomodular hxy := orthomodular_of_qImp_eq_one hxy

/-- The order of `toComplOrthomodularLattice A` agrees with `QuasiImplicationAlgebra.qLe`. -/
@[simp] theorem toComplOrthomodularLattice_le (A : Type*) [BoundedQuasiImplicationAlgebra A]
    (x y : A) : (toComplOrthomodularLattice A).toLE.le x y ↔ qLe x y := qLe_iff_qImp_eq_one.symm

/-- Order characterization `x ≤ y ↔ x · y = 1` in `toComplOrthomodularLattice A`. -/
theorem toComplOrthomodularLattice_le_iff_qImp_eq_one
    (A : Type*) [BoundedQuasiImplicationAlgebra A] (x y : A) :
    (toComplOrthomodularLattice A).toLE.le x y ↔ qImp x y = 1 := Iff.rfl

/-- Complementation in `toComplOrthomodularLattice A` agrees with `qCompl`. -/
@[simp] theorem toComplOrthomodularLattice_compl
    (A : Type*) [BoundedQuasiImplicationAlgebra A] (x : A) :
    (toComplOrthomodularLattice A).toCompl.compl x = qCompl x := rfl

/-- Join in `toComplOrthomodularLattice A` agrees with `qSup`. -/
@[simp] theorem toComplOrthomodularLattice_sup
    (A : Type*) [BoundedQuasiImplicationAlgebra A] (x y : A) :
    (toComplOrthomodularLattice A).toMax.max x y = qSup x y := rfl

/-- Meet in `toComplOrthomodularLattice A` agrees with `qInf`. -/
@[simp] theorem toComplOrthomodularLattice_inf
    (A : Type*) [BoundedQuasiImplicationAlgebra A] (x y : A) :
    (toComplOrthomodularLattice A).toMin.min x y = qInf x y := dInf_eq_qInf x y

/-- Top element of `toComplOrthomodularLattice A` is `1`. -/
@[simp] theorem toComplOrthomodularLattice_top (A : Type*) [BoundedQuasiImplicationAlgebra A] :
    (toComplOrthomodularLattice A).toTop.top = (1 : A) := rfl

/-- Bottom element of `toComplOrthomodularLattice A` is `0`. -/
@[simp] theorem toComplOrthomodularLattice_bot (A : Type*) [BoundedQuasiImplicationAlgebra A] :
    (toComplOrthomodularLattice A).toBot.bot = (0 : A) := rfl

/-- Hardegree's explicit formula `x ⊓ y = ((x · y) · (x · 0)) · 0` for the lattice meet in
`toComplOrthomodularLattice A`. -/
theorem inf_eq_qImp_qImp_zero {A : Type*} [BoundedQuasiImplicationAlgebra A] (x y : A) :
    (toComplOrthomodularLattice A).toMin.min x y = qImp (qImp (qImp x y) (qImp x 0)) 0 :=
  dInf_eq_qInf x y

end BoundedQuasiImplicationAlgebra

namespace ComplOrthomodularLattice

open Ortholattice

private theorem compl_sasakiHook {L : Type*} [ComplOrthomodularLattice L] (x y : L) :
    (sasakiHook x y)ᶜ = x ⊓ (xᶜ ⊔ yᶜ) := by
  calc (sasakiHook x y)ᶜ
    _ = (sasakiHook x yᶜᶜ)ᶜ := by rw [Ortholattice.compl_compl]
    _ = sasakiProj x yᶜ := compl_sasakiHook_compl x yᶜ
    _ = x ⊓ (xᶜ ⊔ yᶜ) := sasakiProj_def x yᶜ

/-- Absorption identity `(x →_S y) →_S x = x` for the Sasaki hook in an orthomodular lattice. -/
theorem sasakiHook_sasakiHook_self {L : Type*} [ComplOrthomodularLattice L] (x y : L) :
    sasakiHook (sasakiHook x y) x = x := by
  have hinf : sasakiHook x y ⊓ x = x ⊓ y := by
    rw [sasakiHook_def, sup_comm, inf_comm]
    exact (orthomodular_dual (inf_le_left : x ⊓ y ≤ x)).symm
  rw [sasakiHook_def, compl_sasakiHook, hinf, ← Ortholattice.compl_inf, sup_comm]
  exact (orthomodular (inf_le_left : x ⊓ y ≤ x)).symm

private theorem sasakiHook_sasakiHook_symm
    {L : Type*} [ComplOrthomodularLattice L] (x y z : L) :
    sasakiHook (sasakiHook x y) (sasakiHook x z) = (xᶜ ⊔ yᶜ) ⊔ (x ⊓ y ⊓ z) := by
  have hcom1 : Commutes xᶜ (x ⊓ y) := (Commutes.of_le inf_le_left).symm.compl_left
  have hcom2 : Commutes xᶜ (x ⊓ z) := (Commutes.of_le inf_le_left).symm.compl_left
  have hab : sasakiHook x y ⊓ sasakiHook x z = xᶜ ⊔ (x ⊓ y ⊓ z) :=
    calc (xᶜ ⊔ (x ⊓ y)) ⊓ (xᶜ ⊔ (x ⊓ z))
      _ = xᶜ ⊔ ((x ⊓ y) ⊓ (x ⊓ z)) := (sup_inf_eq_of_commutes hcom1 hcom2).symm
      _ = xᶜ ⊔ (x ⊓ y ⊓ z) := by ac_rfl
  have hom : (x ⊓ (xᶜ ⊔ yᶜ)) ⊔ xᶜ = xᶜ ⊔ yᶜ := by
    have h1 : xᶜ ⊔ (xᶜ ⊔ yᶜ) ⊓ xᶜᶜ = xᶜ ⊔ yᶜ :=
      (orthomodular (le_sup_left : xᶜ ≤ xᶜ ⊔ yᶜ)).symm
    rw [Ortholattice.compl_compl, inf_comm, sup_comm] at h1; exact h1
  rw [sasakiHook_def, compl_sasakiHook, hab, ← sup_assoc, hom]

/-- Exchange-distribution identity `(x →_S y) →_S (x →_S z) = (y →_S x) →_S (y →_S z)`
in an orthomodular lattice. -/
theorem sasakiHook_sasakiHook_comm
    {L : Type*} [ComplOrthomodularLattice L] (x y z : L) :
    sasakiHook (sasakiHook x y) (sasakiHook x z) =
      sasakiHook (sasakiHook y x) (sasakiHook y z) := by
  rw [sasakiHook_sasakiHook_symm, sasakiHook_sasakiHook_symm, sup_comm xᶜ yᶜ, inf_comm x y]

private theorem sasakiHook_sasakiHook_sasakiHook_self
    {L : Type*} [ComplOrthomodularLattice L] (x y : L) :
    sasakiHook (sasakiHook (sasakiHook x y) (sasakiHook y x)) x = x ⊔ y := by
  let u := sasakiHook x y
  let v := sasakiHook y x
  have huc : uᶜ = x ⊓ (xᶜ ⊔ yᶜ) := compl_sasakiHook x y
  have hvc : vᶜ = y ⊓ (xᶜ ⊔ yᶜ) := by rw [compl_sasakiHook y x, sup_comm]
  have hcomx : Commutes (xᶜ ⊔ yᶜ) x := by
    simpa only [Ortholattice.compl_compl] using
      (Commutes.of_le (le_sup_left : xᶜ ≤ xᶜ ⊔ yᶜ)).symm.compl_right
  have hcomy : Commutes (xᶜ ⊔ yᶜ) y := by
    simpa only [Ortholattice.compl_compl] using
      (Commutes.of_le (le_sup_right : yᶜ ≤ xᶜ ⊔ yᶜ)).symm.compl_right
  have hucvc : uᶜ ⊔ vᶜ = (xᶜ ⊔ yᶜ) ⊓ (x ⊔ y) := by
    rw [huc, hvc, inf_comm x, inf_comm y, inf_sup_eq_of_commutes hcomx hcomy]
  have huv : u ⊓ v = (x ⊓ y) ⊔ (xᶜ ⊓ yᶜ) := by
    have := congrArg Compl.compl hucvc
    simpa only [Ortholattice.compl_sup, Ortholattice.compl_inf, Ortholattice.compl_compl,
      sup_comm] using this
  have hw : sasakiHook u v = x ⊔ (xᶜ ⊓ yᶜ) := by
    rw [sasakiHook_def, huc, huv, ← sup_assoc, ← Ortholattice.compl_inf, sup_comm (x ⊓ _)]
    have hom : (x ⊓ y) ⊔ (x ⊓ (x ⊓ y)ᶜ) = x := (orthomodular (inf_le_left : x ⊓ y ≤ x)).symm
    rw [hom]
  rw [sasakiHook_def, hw, inf_eq_right.mpr (le_sup_left : x ≤ x ⊔ (xᶜ ⊓ yᶜ)),
    Ortholattice.compl_sup, Ortholattice.compl_inf, Ortholattice.compl_compl,
    Ortholattice.compl_compl, sup_comm, inf_comm]
  exact (orthomodular (le_sup_left : x ≤ x ⊔ y)).symm

/-- Join-symmetry identity `((x →_S y) →_S (y →_S x)) →_S x = ((y →_S x) →_S (x →_S y)) →_S y`
in an orthomodular lattice. -/
theorem sasakiHook_sup_symm
    {L : Type*} [ComplOrthomodularLattice L] (x y : L) :
    sasakiHook (sasakiHook (sasakiHook x y) (sasakiHook y x)) x =
      sasakiHook (sasakiHook (sasakiHook y x) (sasakiHook x y)) y := by
  rw [sasakiHook_sasakiHook_sasakiHook_self, sasakiHook_sasakiHook_sasakiHook_self, sup_comm]

/-- Every `ComplOrthomodularLattice` carries a canonical `QuasiImplicationAlgebra` structure
with `qImp := Ortholattice.sasakiHook`. -/
@[instance_reducible]
def toQuasiImplicationAlgebra (L : Type*) [ComplOrthomodularLattice L] :
    QuasiImplicationAlgebra L where
  qImp := sasakiHook
  qImp_qImp_self := sasakiHook_sasakiHook_self
  qImp_qImp_comm := sasakiHook_sasakiHook_comm
  qImp_sup_symm := sasakiHook_sup_symm

/-- Quasi-implication in `ComplOrthomodularLattice.toQuasiImplicationAlgebra` is `sasakiHook`. -/
@[simp] theorem toQuasiImplicationAlgebra_qImp (L : Type*) [ComplOrthomodularLattice L] (x y : L) :
    (toQuasiImplicationAlgebra L).qImp x y = sasakiHook x y := rfl

/-- Every `ComplOrthomodularLattice` carries a canonical `BoundedQuasiImplicationAlgebra`
structure with `qImp := Ortholattice.sasakiHook`, `zero := ⊥`, and `one := ⊤`. -/
@[instance_reducible]
def toBoundedQuasiImplicationAlgebra (L : Type*) [ComplOrthomodularLattice L] :
    BoundedQuasiImplicationAlgebra L where
  toQuasiImplicationAlgebra := toQuasiImplicationAlgebra L
  zero := ⊥
  one := ⊤
  qImp_self := sasakiHook_self
  zero_qImp := sasakiHook_bot_left

/-- Quasi-implication in `toBoundedQuasiImplicationAlgebra` is `sasakiHook`. -/
@[simp] theorem toBoundedQuasiImplicationAlgebra_qImp
    (L : Type*) [ComplOrthomodularLattice L] (x y : L) :
    (toBoundedQuasiImplicationAlgebra L).toQuasiImplicationAlgebra.qImp x y = sasakiHook x y := rfl

/-- Zero element of `toBoundedQuasiImplicationAlgebra` is `⊥`. -/
@[simp] theorem toBoundedQuasiImplicationAlgebra_zero (L : Type*) [ComplOrthomodularLattice L] :
    (toBoundedQuasiImplicationAlgebra L).toZero.zero = (⊥ : L) := rfl

/-- One element of `toBoundedQuasiImplicationAlgebra` is `⊤`. -/
@[simp] theorem toBoundedQuasiImplicationAlgebra_one (L : Type*) [ComplOrthomodularLattice L] :
    (toBoundedQuasiImplicationAlgebra L).toOne.one = (⊤ : L) := rfl

/-- Sasaki-hook recovery of binary meets in any orthomodular lattice:
`((x →_S y) →_S xᶜ)ᶜ = x ⊓ y`. -/
theorem sasakiHook_sasakiHook_compl_compl
    {L : Type*} [ComplOrthomodularLattice L] (x y : L) :
    (sasakiHook (sasakiHook x y) xᶜ)ᶜ = x ⊓ y := by
  have hinf : sasakiHook x y ⊓ x = x ⊓ y := by
    rw [sasakiHook_def, sup_comm, inf_comm]
    exact (orthomodular_dual (inf_le_left : x ⊓ y ≤ x)).symm
  rw [compl_sasakiHook_compl, sasakiProj_def, compl_sasakiHook,
    sup_eq_right.mpr (inf_le_left : x ⊓ (xᶜ ⊔ yᶜ) ≤ x), hinf]

private theorem compl_eq {L : Type*} {C1 C2 : Compl L}
    (hc : ∀ x : L, @Compl.compl L C1 x = @Compl.compl L C2 x) : C1 = C2 := by
  cases C1; cases C2; congr; funext x; exact hc x

private theorem lattice_eq {L : Type*} {L1 L2 : Lattice L}
    (hle : ∀ x y : L, @LE.le L L1.toLE x y ↔ @LE.le L L2.toLE x y)
    (hsup : ∀ x y : L, @Max.max L L1.toMax x y = @Max.max L L2.toMax x y)
    (hinf : ∀ x y : L, @Min.min L L1.toMin x y = @Min.min L L2.toMin x y) : L1 = L2 := by
  cases L1; cases L2; congr
  · cases ‹SemilatticeSup L›; cases ‹SemilatticeSup L›; congr
    · exact PartialOrder.ext hle
    · funext x y; exact hsup x y
  · funext x y; exact hinf x y

private theorem boundedOrder_eq {L : Type*} [PartialOrder L] {B1 B2 : BoundedOrder L}
    (htop : @Top.top L B1.toTop = @Top.top L B2.toTop)
    (hbot : @Bot.bot L B1.toBot = @Bot.bot L B2.toBot) : B1 = B2 := by
  cases B1; cases B2; congr
  · cases ‹OrderTop L›; cases ‹OrderTop L›; congr; cases ‹Top L›; cases ‹Top L›; congr
  · cases ‹OrderBot L›; cases ‹OrderBot L›; congr; cases ‹Bot L›; cases ‹Bot L›; congr

private theorem complOrthomodularLattice_eq {L : Type*} {I J : ComplOrthomodularLattice L}
    (hle : ∀ x y : L, @LE.le L I.toLE x y ↔ @LE.le L J.toLE x y)
    (hsup : ∀ x y : L, @Max.max L I.toMax x y = @Max.max L J.toMax x y)
    (hinf : ∀ x y : L, @Min.min L I.toMin x y = @Min.min L J.toMin x y)
    (htop : @Top.top L I.toTop = @Top.top L J.toTop)
    (hbot : @Bot.bot L I.toBot = @Bot.bot L J.toBot)
    (hcompl : ∀ x : L, @Compl.compl L I.toCompl x = @Compl.compl L J.toCompl x) : I = J := by
  cases I; cases J; congr
  cases ‹Ortholattice L›; cases ‹Ortholattice L›
  have hL := lattice_eq hle hsup hinf
  cases hL; congr
  · exact boundedOrder_eq htop hbot
  · exact compl_eq hcompl

/-- Round-trip theorem: converting a `ComplOrthomodularLattice` to a
`BoundedQuasiImplicationAlgebra` and back recovers the original `ComplOrthomodularLattice`. -/
theorem toBoundedQuasiImplicationAlgebra_toComplOrthomodularLattice
    (L : Type*) [inst : ComplOrthomodularLattice L] :
    @BoundedQuasiImplicationAlgebra.toComplOrthomodularLattice L
      (toBoundedQuasiImplicationAlgebra L) = inst := by
  apply complOrthomodularLattice_eq
  · intro x y
    change sasakiHook x y = ⊤ ↔ x ≤ y
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hle' : x ≤ sasakiHook x y := h ▸ le_top
      simpa only [sasakiProj_self] using sasakiProj_le_iff.mpr hle'
    · rw [sasakiHook_def, inf_eq_left.mpr h, Ortholattice.compl_sup_eq_top]
  · intro x y; exact sasakiHook_sasakiHook_sasakiHook_self x y
  · intro x y
    change sasakiHook (sasakiHook (sasakiHook (sasakiHook (sasakiHook x ⊥) (sasakiHook y ⊥))
      (sasakiHook (sasakiHook y ⊥) (sasakiHook x ⊥))) (sasakiHook x ⊥)) ⊥ = x ⊓ y
    rw [sasakiHook_bot, sasakiHook_bot, sasakiHook_bot,
      sasakiHook_sasakiHook_sasakiHook_self, Ortholattice.compl_sup,
      Ortholattice.compl_compl, Ortholattice.compl_compl]
  · rfl
  · rfl
  · intro x; exact sasakiHook_bot x

end ComplOrthomodularLattice

namespace BoundedQuasiImplicationAlgebra

/-- Round-trip theorem: converting a `BoundedQuasiImplicationAlgebra` to a
`ComplOrthomodularLattice` and back recovers the original `BoundedQuasiImplicationAlgebra`. -/
theorem toComplOrthomodularLattice_toBoundedQuasiImplicationAlgebra
    (A : Type*) [inst : BoundedQuasiImplicationAlgebra A] :
    @ComplOrthomodularLattice.toBoundedQuasiImplicationAlgebra A
      (toComplOrthomodularLattice A) = inst := by
  apply BoundedQuasiImplicationAlgebra.ext
    (I := @ComplOrthomodularLattice.toBoundedQuasiImplicationAlgebra A
      (toComplOrthomodularLattice A))
    (J := inst) rfl rfl
  intro x y
  let L := toComplOrthomodularLattice A
  have hom : QuasiImplicationAlgebra.qImp x y =
      L.toMax.max (qCompl x)
        (L.toMin.min (QuasiImplicationAlgebra.qImp x y) (L.toCompl.compl (qCompl x))) := by
    have hle : L.toLE.le (qCompl x) (QuasiImplicationAlgebra.qImp x y) := by
      rw [toComplOrthomodularLattice_le_iff_qImp_eq_one, qCompl_def,
        QuasiImplicationAlgebra.qImp_qImp_comm x 0 y, zero_qImp, zero_qImp, one_qImp]
    exact @ComplOrthomodularLattice.orthomodular A L (qCompl x)
      (QuasiImplicationAlgebra.qImp x y) hle
  rw [toComplOrthomodularLattice_sup, toComplOrthomodularLattice_inf,
    toComplOrthomodularLattice_compl, qCompl_qCompl, qInf_def,
    QuasiImplicationAlgebra.qImp_qImp_comm (QuasiImplicationAlgebra.qImp x y) x 0,
    QuasiImplicationAlgebra.qImp_self_qImp, ← qInf_def, ← dInf_eq_qInf] at hom
  exact hom.symm

end BoundedQuasiImplicationAlgebra

namespace BooleanAlgebra

/-- Every Boolean algebra induces a bounded quasi-implication algebra via its orthomodular
lattice structure (where `qImp x y = xᶜ ⊔ y`). -/
@[instance_reducible]
def toBoundedQuasiImplicationAlgebra (B : Type*) [BooleanAlgebra B] :
    BoundedQuasiImplicationAlgebra B :=
  @ComplOrthomodularLattice.toBoundedQuasiImplicationAlgebra B
    (@BooleanAlgebra.toComplOrthomodularLattice B _)

end BooleanAlgebra

namespace Bool

/-- Canonical bounded quasi-implication algebra structure on `Bool`. -/
instance instBoundedQuasiImplicationAlgebra : BoundedQuasiImplicationAlgebra Bool :=
  BooleanAlgebra.toBoundedQuasiImplicationAlgebra Bool

end Bool

namespace ModularM

open PaperLib.ModularM

/-- Canonical bounded quasi-implication algebra structure on the horizontal sum `ModularM (κ ⊕ κ)`
(`MO_κ`). -/
noncomputable instance instBoundedQuasiImplicationAlgebraSum {κ : Type*} :
    BoundedQuasiImplicationAlgebra (ModularM (κ ⊕ κ)) :=
  ComplOrthomodularLattice.toBoundedQuasiImplicationAlgebra (ModularM (κ ⊕ κ))

/-- Whenever `[Nontrivial κ]`, the horizontal sum `ModularM (κ ⊕ κ)` fails the classical
exchange identity `x · (y · z) = y · (x · z)` (separating bounded quasi-implication algebras
from Boolean implication / Hilbert algebras). -/
theorem not_qImp_exchange_of_nontrivial {κ : Type*} [Nontrivial κ] :
    ¬ ∀ x y z : ModularM (κ ⊕ κ),
      QuasiImplicationAlgebra.qImp x (QuasiImplicationAlgebra.qImp y z) =
        QuasiImplicationAlgebra.qImp y (QuasiImplicationAlgebra.qImp x z) := by
  intro hex
  obtain ⟨i, j, hij⟩ := exists_pair_ne κ
  let a : ModularM (κ ⊕ κ) := atom (Sum.inl i)
  let b : ModularM (κ ⊕ κ) := atom (Sum.inl j)
  have h := hex a b bot
  have ha0 : QuasiImplicationAlgebra.qImp a bot = atom (Sum.inr i) := by
    change Ortholattice.sasakiHook a bot = atom (Sum.inr i)
    exact Ortholattice.sasakiHook_bot a
  have hb0 : QuasiImplicationAlgebra.qImp b bot = atom (Sum.inr j) := by
    change Ortholattice.sasakiHook b bot = atom (Sum.inr j)
    exact Ortholattice.sasakiHook_bot b
  have h1 : QuasiImplicationAlgebra.qImp a (atom (Sum.inr j) : ModularM (κ ⊕ κ)) =
      atom (Sum.inr i) := by
    change Ortholattice.sasakiHook a (atom (Sum.inr j)) = atom (Sum.inr i)
    dsimp only [a]
    rw [Ortholattice.sasakiHook_def, compl_atom_inl,
      atom_inf_atom_of_ne Sum.inl_ne_inr, sup_bot]
  have h2 : QuasiImplicationAlgebra.qImp b (atom (Sum.inr i) : ModularM (κ ⊕ κ)) =
      atom (Sum.inr j) := by
    change Ortholattice.sasakiHook b (atom (Sum.inr i)) = atom (Sum.inr j)
    dsimp only [b]
    rw [Ortholattice.sasakiHook_def, compl_atom_inl,
      atom_inf_atom_of_ne Sum.inl_ne_inr, sup_bot]
  rw [hb0, ha0, h1, h2] at h
  exact hij (Sum.inr.inj (atom.inj h))

end ModularM
