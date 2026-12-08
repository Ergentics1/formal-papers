module

public import PaperLib.Order.Lattice.PointedLattice
public import Mathlib.Algebra.Group.End
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Order.GaloisConnection.Defs

import Mathlib.Order.GaloisConnection.Basic

/-!
# Partially Ordered Residuated Semigroups and Residuated Lattices

This module develops the algebraic and order-theoretic foundations of partially ordered residuated
semigroups $\langle L; \le, \cdot, \backslash, / \rangle$ and commutative and noncommutative
residuated lattices $\langle A; \sqcap, \sqcup, \cdot, 1, \backslash, / \rangle$, their
Galois-connection residuation calculus, the forgetful bridge from residuated lattices to partially
ordered residuated semigroups, equational cancellativity, and concrete and product models
($\mathbb{Z}_{< 0}$, $\mathbb{Z}$, $\mathbb{Z}^-$, power-set residuated lattices
$\mathcal{P}(M)$ of monoids, and binary and indexed direct products).

## Main definitions

- `ResiduatedSemigroup`, `ResiduatedSemigroup.IsResiduated`, `ResiduatedSemigroup.IsComm`:
  partially ordered residuated semigroups and characteristic residuation and commutativity
  predicates.
- `ResiduatedSemigroup.NegIntRS`: the strictly negative integers $\mathbb{Z}_{< 0}$, forming a
  commutative nontrivial partially ordered residuated semigroup with no multiplicative unit.
- `ResiduatedLatticeOps`, `ResiduatedLattice`, `ResiduatedLattice.toResiduatedSemigroup`:
  residuated lattice signature, axioms, and low-priority forgetful reduct to
  `ResiduatedSemigroup`.
- `ResiduatedLattice.IsResiduated`, `ResiduatedLattice.IsComm`, `ResiduatedLattice.IsIntegral`,
  `ResiduatedLattice.IsCancellative`: characteristic predicates for residuated, commutative,
  integral, and cancellative residuated lattices.
- `ResiduatedLattice.IntRL`, `ResiduatedLattice.NonposIntRL`, `ResiduatedLattice.PowerMonoid`:
  integer, non-positive integer, and monoid power-set residuated lattices.

## Main results

- `ResiduatedSemigroup.galoisConnection_mul_left`,
  `ResiduatedSemigroup.galoisConnection_mul_right`, `ResiduatedSemigroup.ldiv_ldiv`,
  `ResiduatedSemigroup.rdiv_rdiv`, `ResiduatedSemigroup.rdiv_ldiv_comm`,
  `ResiduatedSemigroup.IsComm.ldiv_eq_rdiv`: Galois-connection residuation calculus, currying and
  exchange laws, and coincidence of left and right residuals under commutativity.
- `Prod.instResiduatedSemigroup`, `Pi.instResiduatedSemigroup`,
  `ResiduatedSemigroup.NegIntRS.not_exists_unit`: product residuated semigroups and non-unitality
  of $\mathbb{Z}_{< 0}$.
- `ResiduatedLattice.galoisConnection_mul_left`, `ResiduatedLattice.galoisConnection_mul_right`,
  `ResiduatedLattice.sup_mul`, `ResiduatedLattice.mul_sup`, `ResiduatedLattice.ldiv_inf`,
  `ResiduatedLattice.rdiv_inf`, `ResiduatedLattice.sup_ldiv`, `ResiduatedLattice.rdiv_sup`,
  `ResiduatedLattice.IsComm.ldiv_eq_rdiv`,
  `ResiduatedLattice.isCancellative_iff_ldiv_mul_and_rdiv_mul`: adjointness, distributivity,
  residual exchange laws, and equational cancellativity in residuated lattices.
- `ResiduatedLattice.NonposIntRL.isoNegativeConeIntRL`,
  `ResiduatedLattice.PowerMonoid.not_isComm_end_int`,
  `ResiduatedLattice.PowerMonoid.not_isCancellative_end_int`, `Prod.instResiduatedLattice`,
  `Pi.instResiduatedLattice`, `ResiduatedLattice.exists_isResiduated`,
  `ResiduatedLattice.exists_not_isResiduated`: concrete models, product lattices, and
  non-vacuity and sharpness witnesses.

## References

- N. Galatos, P. Jipsen, T. Kowalski, and H. Ono, *Residuated Lattices: An Algebraic Glimpse at
  Substructural Logics*, Studies in Logic and the Foundations of Mathematics, vol. 151, Elsevier,
  Amsterdam, 2007.
- M. Ward and R. P. Dilworth, *Residuated Lattices*, Birkhäuser, Boston, 1938.
- K. K. Blount and C. Tsinakis, *The Structure of Residuated Lattices*, International Journal of
  Algebra and Computation, 2003.
- T. S. Blyth and M. F. Janowitz, *Residuation Theory*, Pergamon Press, Oxford, 1972.
- L. Fuchs, *Partially ordered algebraic systems*, Pergamon Press, Oxford, 1963.

## Tags

residuated semigroup, residuated lattice, Galois connection, substructural logic
-/

public section

section ResiduatedSemigroupDefs

/-- A *partially ordered residuated semigroup* $\langle L; \le, \cdot, \backslash, / \rangle$
is a partially ordered type equipped with an associative multiplication $\cdot$ and left/right
division operations $\backslash$ and $/$ satisfying the two-sided residuation laws
$x \cdot y \le z \iff x \le z / y \iff y \le x \backslash z$. -/
@[ext]
class ResiduatedSemigroup (L : Type*) extends PartialOrder L, Semigroup L where
  /-- Left division $x \backslash y$ in a partially ordered residuated semigroup. -/
  ldiv : L → L → L
  /-- Right division $x / y$ in a partially ordered residuated semigroup. -/
  rdiv : L → L → L
  /-- Right residuation law: $x \cdot y \le z \iff x \le z / y$. -/
  mul_le_iff_le_rdiv : ∀ x y z : L, x * y ≤ z ↔ x ≤ rdiv z y
  /-- Left residuation law: $x \cdot y \le z \iff y \le x \backslash z$. -/
  mul_le_iff_le_ldiv : ∀ x y z : L, x * y ≤ z ↔ y ≤ ldiv x z

end ResiduatedSemigroupDefs

namespace ResiduatedSemigroup

section Predicates

section Residuated

variable (L : Type*) [PartialOrder L] [Semigroup L]

/-- Characteristic residuation predicate for given operations `ldiv` and `rdiv` on a partially
ordered semigroup `L`. -/
@[expose]
def IsResiduated (ldiv rdiv : L → L → L) : Prop :=
  (∀ x y z : L, x * y ≤ z ↔ x ≤ rdiv z y) ∧ (∀ x y z : L, x * y ≤ z ↔ y ≤ ldiv x z)

variable {L}

lemma isResiduated_def (ldiv rdiv : L → L → L) :
    IsResiduated L ldiv rdiv =
      ((∀ x y z : L, x * y ≤ z ↔ x ≤ rdiv z y) ∧ (∀ x y z : L, x * y ≤ z ↔ y ≤ ldiv x z)) :=
  rfl

@[simp, grind =]
lemma isResiduated_iff {ldiv rdiv : L → L → L} :
    IsResiduated L ldiv rdiv ↔
      (∀ x y z : L, x * y ≤ z ↔ x ≤ rdiv z y) ∧ (∀ x y z : L, x * y ≤ z ↔ y ≤ ldiv x z) :=
  Iff.rfl

end Residuated

section Comm

variable (L : Type*) [Semigroup L]

/-- A partially ordered residuated semigroup is *commutative* if $x \cdot y = y \cdot x$ for all
$x, y \in L$. -/
@[expose]
def IsComm : Prop := ∀ x y : L, x * y = y * x

variable {L}

lemma isComm_def : IsComm L = ∀ x y : L, x * y = y * x := rfl

@[simp, grind =]
lemma isComm_iff : IsComm L ↔ ∀ x y : L, x * y = y * x := Iff.rfl

end Comm

end Predicates

section Calculus

variable {L : Type*} [ResiduatedSemigroup L]

/-- Every `ResiduatedSemigroup` satisfies `IsResiduated`. -/
theorem isResiduated : IsResiduated L ldiv rdiv :=
  ⟨mul_le_iff_le_rdiv, mul_le_iff_le_ldiv⟩

/-- Right residuation oriented with `rdiv` on the left: $x \le z / y \iff x \cdot y \le z$. -/
lemma le_rdiv_iff {x y z : L} : x ≤ rdiv z y ↔ x * y ≤ z :=
  (mul_le_iff_le_rdiv x y z).symm

/-- Left residuation oriented with `ldiv` on the left:
$y \le x \backslash z \iff x \cdot y \le z$. -/
lemma le_ldiv_iff {x y z : L} : y ≤ ldiv x z ↔ x * y ≤ z :=
  (mul_le_iff_le_ldiv x y z).symm

/-- Left multiplication by $x$ and left division by $x$ form a Galois connection. -/
theorem galoisConnection_mul_left (x : L) : GaloisConnection (x * ·) (ldiv x ·) :=
  fun y z ↦ mul_le_iff_le_ldiv x y z

/-- Right multiplication by $y$ and right division by $y$ form a Galois connection. -/
theorem galoisConnection_mul_right (y : L) : GaloisConnection (· * y) (rdiv · y) :=
  fun x z ↦ mul_le_iff_le_rdiv x y z

/-- Counit of left residuation: $x \cdot (x \backslash y) \le y$. -/
@[simp]
lemma mul_ldiv_le (x y : L) : x * ldiv x y ≤ y :=
  (galoisConnection_mul_left x).l_u_le y

/-- Counit of right residuation: $(y / x) \cdot x \le y$. -/
@[simp]
lemma rdiv_mul_le (x y : L) : rdiv y x * x ≤ y :=
  (galoisConnection_mul_right x).l_u_le y

/-- Unit of left residuation: $y \le x \backslash (x \cdot y)$. -/
lemma le_ldiv_mul (x y : L) : y ≤ ldiv x (x * y) :=
  (galoisConnection_mul_left x).le_u_l y

/-- Unit of right residuation: $x \le (x \cdot y) / y$. -/
lemma le_rdiv_mul (x y : L) : x ≤ rdiv (x * y) y :=
  (galoisConnection_mul_right y).le_u_l x

/-- Left multiplication by $z$ is monotone. -/
lemma mul_le_mul_left {x y : L} (h : x ≤ y) (z : L) : z * x ≤ z * y :=
  (galoisConnection_mul_left z).monotone_l h

/-- Right multiplication by $z$ is monotone. -/
lemma mul_le_mul_right {x y : L} (h : x ≤ y) (z : L) : x * z ≤ y * z :=
  (galoisConnection_mul_right z).monotone_l h

/-- Multiplication is monotone in both arguments. -/
lemma mul_le_mul {x₁ x₂ y₁ y₂ : L} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) : x₁ * y₁ ≤ x₂ * y₂ :=
  le_trans (mul_le_mul_right hx y₁) (mul_le_mul_left hy x₂)

/-- Left division is antitone in its first argument. -/
lemma ldiv_anti_left {x y : L} (h : x ≤ y) (z : L) : ldiv y z ≤ ldiv x z :=
  le_ldiv_iff.mpr (le_trans (mul_le_mul_right h (ldiv y z)) (mul_ldiv_le y z))

/-- Left division is monotone in its second argument. -/
lemma ldiv_mono_right (x : L) {y z : L} (h : y ≤ z) : ldiv x y ≤ ldiv x z :=
  (galoisConnection_mul_left x).monotone_u h

/-- Right division is monotone in its first argument. -/
lemma rdiv_mono_left {x y : L} (h : x ≤ y) (z : L) : rdiv x z ≤ rdiv y z :=
  (galoisConnection_mul_right z).monotone_u h

/-- Right division is antitone in its second argument. -/
lemma rdiv_anti_right (x : L) {y z : L} (h : y ≤ z) : rdiv x z ≤ rdiv x y :=
  le_rdiv_iff.mpr (le_trans (mul_le_mul_left h (rdiv x z)) (rdiv_mul_le z x))

/-- Left residual currying identity: $y \backslash (x \backslash z) = (x \cdot y) \backslash z$. -/
@[simp]
theorem ldiv_ldiv (x y z : L) : ldiv y (ldiv x z) = ldiv (x * y) z :=
  le_antisymm
    (by rw [le_ldiv_iff, mul_assoc, mul_le_iff_le_ldiv]; exact mul_ldiv_le y (ldiv x z))
    (by rw [le_ldiv_iff, le_ldiv_iff, ← mul_assoc]; exact mul_ldiv_le (x * y) z)

/-- Right residual currying identity: $(z / y) / x = z / (x \cdot y)$. -/
@[simp]
theorem rdiv_rdiv (x y z : L) : rdiv (rdiv z y) x = rdiv z (x * y) :=
  le_antisymm
    (by rw [le_rdiv_iff, ← mul_assoc, mul_le_iff_le_rdiv]; exact rdiv_mul_le x (rdiv z y))
    (by rw [le_rdiv_iff, le_rdiv_iff, mul_assoc]; exact rdiv_mul_le (x * y) z)

/-- Left-right residual exchange identity: $(x \backslash z) / y = x \backslash (z / y)$. -/
theorem rdiv_ldiv_comm (x y z : L) : rdiv (ldiv x z) y = ldiv x (rdiv z y) :=
  le_antisymm
    (by rw [le_ldiv_iff, le_rdiv_iff, mul_assoc, mul_le_iff_le_ldiv]; exact rdiv_mul_le y _)
    (by rw [le_rdiv_iff, le_ldiv_iff, ← mul_assoc, mul_le_iff_le_rdiv]; exact mul_ldiv_le x _)

/-- Uniqueness of left division: any $q$ with $\forall y,\; x \cdot y \le z \iff y \le q$
equals $x \backslash z$. -/
theorem ldiv_eq_of_forall_le_iff {x z q : L} (h : ∀ y : L, x * y ≤ z ↔ y ≤ q) : ldiv x z = q :=
  le_antisymm ((h (ldiv x z)).mp (mul_ldiv_le x z)) (le_ldiv_iff.mpr ((h q).mpr le_rfl))

/-- Uniqueness of right division: any $q$ with $\forall x,\; x \cdot y \le z \iff x \le q$
equals $z / y$. -/
theorem rdiv_eq_of_forall_le_iff {z y q : L} (h : ∀ x : L, x * y ≤ z ↔ x ≤ q) : rdiv z y = q :=
  le_antisymm ((h (rdiv z y)).mp (rdiv_mul_le y z)) (le_rdiv_iff.mpr ((h q).mpr le_rfl))

/-- In a commutative partially ordered residuated semigroup, $x \backslash y = y / x$. -/
theorem IsComm.ldiv_eq_rdiv (h : IsComm L) (x y : L) : ldiv x y = rdiv y x :=
  ldiv_eq_of_forall_le_iff fun z ↦ by rw [h x z, mul_le_iff_le_rdiv]

end Calculus

section Products

/-- Binary product of partially ordered residuated semigroups. -/
instance _root_.Prod.instResiduatedSemigroup {L₁ L₂ : Type*}
    [ResiduatedSemigroup L₁] [ResiduatedSemigroup L₂] : ResiduatedSemigroup (L₁ × L₂) where
  ldiv p q := (ldiv p.1 q.1, ldiv p.2 q.2)
  rdiv q p := (rdiv q.1 p.1, rdiv q.2 p.2)
  mul_le_iff_le_rdiv x y z :=
    ⟨fun h ↦ ⟨(mul_le_iff_le_rdiv x.1 y.1 z.1).mp h.1,
        (mul_le_iff_le_rdiv x.2 y.2 z.2).mp h.2⟩,
     fun h ↦ ⟨(mul_le_iff_le_rdiv x.1 y.1 z.1).mpr h.1,
        (mul_le_iff_le_rdiv x.2 y.2 z.2).mpr h.2⟩⟩
  mul_le_iff_le_ldiv x y z :=
    ⟨fun h ↦ ⟨(mul_le_iff_le_ldiv x.1 y.1 z.1).mp h.1,
        (mul_le_iff_le_ldiv x.2 y.2 z.2).mp h.2⟩,
     fun h ↦ ⟨(mul_le_iff_le_ldiv x.1 y.1 z.1).mpr h.1,
        (mul_le_iff_le_ldiv x.2 y.2 z.2).mpr h.2⟩⟩

@[simp, grind =]
lemma prod_ldiv_fst {L₁ L₂ : Type*} [ResiduatedSemigroup L₁] [ResiduatedSemigroup L₂]
    (p q : L₁ × L₂) : (ldiv p q).1 = ldiv p.1 q.1 := rfl

@[simp, grind =]
lemma prod_ldiv_snd {L₁ L₂ : Type*} [ResiduatedSemigroup L₁] [ResiduatedSemigroup L₂]
    (p q : L₁ × L₂) : (ldiv p q).2 = ldiv p.2 q.2 := rfl

@[simp, grind =]
lemma prod_rdiv_fst {L₁ L₂ : Type*} [ResiduatedSemigroup L₁] [ResiduatedSemigroup L₂]
    (p q : L₁ × L₂) : (rdiv p q).1 = rdiv p.1 q.1 := rfl

@[simp, grind =]
lemma prod_rdiv_snd {L₁ L₂ : Type*} [ResiduatedSemigroup L₁] [ResiduatedSemigroup L₂]
    (p q : L₁ × L₂) : (rdiv p q).2 = rdiv p.2 q.2 := rfl

/-- Indexed product of partially ordered residuated semigroups. -/
instance _root_.Pi.instResiduatedSemigroup {ι : Type*} {L : ι → Type*}
    [∀ i, ResiduatedSemigroup (L i)] : ResiduatedSemigroup (∀ i, L i) where
  ldiv f g i := ldiv (f i) (g i)
  rdiv g f i := rdiv (g i) (f i)
  mul_le_iff_le_rdiv f g h :=
    ⟨fun hle i ↦ (mul_le_iff_le_rdiv (f i) (g i) (h i)).mp (hle i),
     fun hle i ↦ (mul_le_iff_le_rdiv (f i) (g i) (h i)).mpr (hle i)⟩
  mul_le_iff_le_ldiv f g h :=
    ⟨fun hle i ↦ (mul_le_iff_le_ldiv (f i) (g i) (h i)).mp (hle i),
     fun hle i ↦ (mul_le_iff_le_ldiv (f i) (g i) (h i)).mpr (hle i)⟩

@[simp, grind =]
lemma pi_ldiv_apply {ι : Type*} {L : ι → Type*} [∀ i, ResiduatedSemigroup (L i)]
    (f g : ∀ i, L i) (i : ι) : ldiv f g i = ldiv (f i) (g i) := rfl

@[simp, grind =]
lemma pi_rdiv_apply {ι : Type*} {L : ι → Type*} [∀ i, ResiduatedSemigroup (L i)]
    (f g : ∀ i, L i) (i : ι) : rdiv f g i = rdiv (f i) (g i) := rfl

end Products

section ConcreteWitnesses

/-- The strictly negative integers $\mathbb{Z}_{< 0} = \{z \in \mathbb{Z} \mid z < 0\}$, forming
a commutative partially ordered residuated semigroup under integer addition and
$x \backslash z = z / x = \min(-x + z, -1)$ that possesses no multiplicative identity. -/
@[ext]
structure NegIntRS where
  /-- The underlying negative integer. -/
  val : ℤ
  /-- Strict negativity witness. -/
  neg : val < 0

namespace NegIntRS

/-- Decidable equality on `NegIntRS` inherited from `ℤ`. -/
instance instDecidableEq : DecidableEq NegIntRS :=
  fun x y ↦ decidable_of_iff (x.val = y.val) ⟨fun h ↦ NegIntRS.ext h, congrArg val⟩

/-- Partially ordered residuated semigroup structure on negative integers `ℤ_{< 0}` under integer
addition and `x \ z = z / x = min (-1) (-x + z)`. -/
instance instResiduatedSemigroup : ResiduatedSemigroup NegIntRS where
  le x y := x.val ≤ y.val
  lt x y := x.val < y.val
  le_refl x := le_refl x.val
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := NegIntRS.ext (le_antisymm h₁ h₂)
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  mul x y := ⟨x.val + y.val, Int.add_neg x.neg y.neg⟩
  mul_assoc x y z := NegIntRS.ext (Int.add_assoc x.val y.val z.val)
  ldiv x z := ⟨min (-1) (-x.val + z.val), min_lt_iff.mpr (Or.inl (by decide))⟩
  rdiv z y := ⟨min (-1) (z.val - y.val), min_lt_iff.mpr (Or.inl (by decide))⟩
  mul_le_iff_le_rdiv x y z := by
    have hx := x.neg
    change x.val + y.val ≤ z.val ↔ x.val ≤ min (-1) (z.val - y.val)
    omega
  mul_le_iff_le_ldiv x y z := by
    have hy := y.neg
    change x.val + y.val ≤ z.val ↔ y.val ≤ min (-1) (-x.val + z.val)
    omega

@[simp, grind =]
lemma val_mul (x y : NegIntRS) : (x * y).val = x.val + y.val := rfl

@[simp, grind =]
lemma val_ldiv (x z : NegIntRS) : (ldiv x z).val = min (-1) (-x.val + z.val) := rfl

@[simp, grind =]
lemma val_rdiv (z y : NegIntRS) : (rdiv z y).val = min (-1) (z.val - y.val) := rfl

@[simp, grind =]
lemma le_iff_val_le {x y : NegIntRS} : x ≤ y ↔ x.val ≤ y.val := Iff.rfl

/-- `NegIntRS` is nontrivial (`-1 ≠ -2`). -/
@[expose]
instance instNontrivial : Nontrivial NegIntRS :=
  ⟨⟨-1, by decide⟩, ⟨-2, by decide⟩, fun h ↦ absurd (congrArg val h) (by decide)⟩

/-- `NegIntRS` is commutative. -/
theorem isComm : IsComm NegIntRS := fun x y ↦ NegIntRS.ext (Int.add_comm x.val y.val)

/-- `NegIntRS` has no multiplicative identity, separating partially ordered residuated
semigroups from residuated lattices. -/
theorem not_exists_unit : ¬ ∃ e : NegIntRS, ∀ x : NegIntRS, e * x = x := by
  rintro ⟨e, he⟩
  have h := congrArg val (he ⟨-1, by decide⟩)
  have hneg := e.neg
  simp only [val_mul] at h
  omega

end NegIntRS

end ConcreteWitnesses

end ResiduatedSemigroup

section ResiduatedLatticeOpsDefs

/-- Primitive operations of a residuated lattice $\langle A; \sqcap, \sqcup, \cdot, 1, \backslash,
/ \rangle$, extending a lattice $\langle A; \sqcap, \sqcup \rangle$ and a monoid
$\langle A; \cdot, 1 \rangle$ with left division $\mathrm{ldiv}\;x\;y = x \backslash y$ and right
division $\mathrm{rdiv}\;x\;y = x / y$. -/
@[ext]
class ResiduatedLatticeOps (A : Type*) extends Lattice A, Monoid A where
  /-- Left division $x \backslash y$ in a residuated lattice. -/
  ldiv : A → A → A
  /-- Right division $x / y$ in a residuated lattice. -/
  rdiv : A → A → A

export ResiduatedLatticeOps (ldiv rdiv)

/-- A residuated lattice is an algebra $\langle A; \sqcap, \sqcup, \cdot, 1, \backslash, / \rangle$
such that $\langle A; \sqcap, \sqcup \rangle$ is a lattice, $\langle A; \cdot, 1 \rangle$ is a
monoid, and the left and right division operations $\backslash$ and $/$ satisfy the residuation
laws $x \cdot y \le z \iff x \le z / y \iff y \le x \backslash z$. -/
@[ext]
class ResiduatedLattice (A : Type*) extends ResiduatedLatticeOps A where
  /-- Right residuation law: $x \cdot y \le z \iff x \le z / y$. -/
  mul_le_iff_le_rdiv : ∀ x y z : A, x * y ≤ z ↔ x ≤ rdiv z y
  /-- Left residuation law: $x \cdot y \le z \iff y \le x \backslash z$. -/
  mul_le_iff_le_ldiv : ∀ x y z : A, x * y ≤ z ↔ y ≤ ldiv x z

/-- Every `ResiduatedLattice` induces a `ResiduatedSemigroup` on the same order and
multiplication. -/
instance (priority := low) ResiduatedLattice.toResiduatedSemigroup
    (A : Type*) [ResiduatedLattice A] : ResiduatedSemigroup A where
  ldiv := ResiduatedLatticeOps.ldiv
  rdiv := ResiduatedLatticeOps.rdiv
  mul_le_iff_le_rdiv := ResiduatedLattice.mul_le_iff_le_rdiv
  mul_le_iff_le_ldiv := ResiduatedLattice.mul_le_iff_le_ldiv

@[simp, grind =]
lemma ResiduatedSemigroup.ldiv_of_residuatedLattice {A : Type*} [ResiduatedLattice A] (x y : A) :
    ResiduatedSemigroup.ldiv x y = ResiduatedLatticeOps.ldiv x y := rfl

@[simp, grind =]
lemma ResiduatedSemigroup.rdiv_of_residuatedLattice {A : Type*} [ResiduatedLattice A] (x y : A) :
    ResiduatedSemigroup.rdiv x y = ResiduatedLatticeOps.rdiv x y := rfl

end ResiduatedLatticeOpsDefs

section ResiduatedLatticePredicates

namespace ResiduatedLattice

variable (A : Type*) [ResiduatedLatticeOps A]

/-- Characteristic predicate for a residuated lattice: an algebra equipped with
`ResiduatedLatticeOps` satisfies the residuation laws
$x \cdot y \le z \iff x \le z / y \iff y \le x \backslash z$ for all $x, y, z \in A$. -/
@[expose]
def IsResiduated : Prop :=
  (∀ x y z : A, x * y ≤ z ↔ x ≤ rdiv z y) ∧ (∀ x y z : A, x * y ≤ z ↔ y ≤ ldiv x z)

/-- A residuated lattice is commutative if its monoidal multiplication satisfies
$x \cdot y = y \cdot x$ for all $x, y \in A$. -/
@[expose]
def IsComm : Prop := ∀ x y : A, x * y = y * x

/-- A residuated lattice is integral if the monoidal unit $1$ is the greatest element:
$x \le 1$ for all $x \in A$. -/
@[expose]
def IsIntegral : Prop := ∀ x : A, x ≤ 1

/-- A residuated lattice is cancellative if its monoidal reduct is both left and right
cancellative: $x \cdot y = x \cdot z \implies y = z$ and $y \cdot x = z \cdot x \implies y = z$ for
all $x, y, z \in A$. -/
@[expose]
def IsCancellative : Prop :=
  ∀ x y z : A, (x * y = x * z → y = z) ∧ (y * x = z * x → y = z)

variable {A}

/-- Definitional unfolding of `ResiduatedLattice.IsResiduated`. -/
@[simp, grind =]
lemma isResiduated_iff :
    IsResiduated A ↔
      (∀ x y z : A, x * y ≤ z ↔ x ≤ rdiv z y) ∧ (∀ x y z : A, x * y ≤ z ↔ y ≤ ldiv x z) :=
  Iff.rfl

/-- Definitional unfolding of `ResiduatedLattice.IsComm`. -/
@[simp, grind =]
lemma isComm_iff : IsComm A ↔ ∀ x y : A, x * y = y * x := Iff.rfl

/-- Definitional unfolding of `ResiduatedLattice.IsIntegral`. -/
@[simp, grind =]
lemma isIntegral_iff : IsIntegral A ↔ ∀ x : A, x ≤ 1 := Iff.rfl

/-- Integrality of a residuated lattice coincides with pointed-lattice integrality. -/
lemma isIntegral_iff_isIntegralPointed : IsIntegral A ↔ PointedLattice.IsIntegral A := Iff.rfl

/-- Definitional unfolding of `ResiduatedLattice.IsCancellative`. -/
@[simp, grind =]
lemma isCancellative_iff :
    IsCancellative A ↔ ∀ x y z : A, (x * y = x * z → y = z) ∧ (y * x = z * x → y = z) :=
  Iff.rfl

/-- Left cancellation in a cancellative residuated lattice. -/
lemma IsCancellative.mul_left_cancel (h : IsCancellative A) {x y z : A} (hxy : x * y = x * z) :
    y = z := (h x y z).1 hxy

/-- Right cancellation in a cancellative residuated lattice. -/
lemma IsCancellative.mul_right_cancel (h : IsCancellative A) {x y z : A} (hxy : y * x = z * x) :
    y = z := (h x y z).2 hxy

end ResiduatedLattice

end ResiduatedLatticePredicates

section ResiduatedLatticeCalculus

namespace ResiduatedLattice

variable {A : Type*} [ResiduatedLattice A]

/-- Every `ResiduatedLattice` satisfies the `ResiduatedLattice.IsResiduated` predicate. -/
lemma isResiduated : IsResiduated A := ⟨mul_le_iff_le_rdiv, mul_le_iff_le_ldiv⟩

/-- Right residuation equivalence oriented with `rdiv` on the left:
$x \le z / y \iff x \cdot y \le z$. -/
lemma le_rdiv_iff {x y z : A} : x ≤ rdiv z y ↔ x * y ≤ z := ResiduatedSemigroup.le_rdiv_iff

/-- Left residuation equivalence oriented with `ldiv` on the left:
$y \le x \backslash z \iff x \cdot y \le z$. -/
lemma le_ldiv_iff {x y z : A} : y ≤ ldiv x z ↔ x * y ≤ z := ResiduatedSemigroup.le_ldiv_iff

/-- Left multiplication by $x$ and left division by $x$ form a Galois connection. -/
theorem galoisConnection_mul_left (x : A) : GaloisConnection (x * ·) (ldiv x ·) :=
  ResiduatedSemigroup.galoisConnection_mul_left x

/-- Right multiplication by $y$ and right division by $y$ form a Galois connection. -/
theorem galoisConnection_mul_right (y : A) : GaloisConnection (· * y) (rdiv · y) :=
  ResiduatedSemigroup.galoisConnection_mul_right y

/-- Counit of left residuation: $x \cdot (x \backslash y) \le y$. -/
@[simp]
lemma mul_ldiv_le (x y : A) : x * ldiv x y ≤ y := ResiduatedSemigroup.mul_ldiv_le x y

/-- Counit of right residuation: $(y / x) \cdot x \le y$. -/
@[simp]
lemma rdiv_mul_le (x y : A) : rdiv y x * x ≤ y := ResiduatedSemigroup.rdiv_mul_le x y

/-- Unit of left residuation: $y \le x \backslash (x \cdot y)$. -/
lemma le_ldiv_mul (x y : A) : y ≤ ldiv x (x * y) := ResiduatedSemigroup.le_ldiv_mul x y

/-- Unit of right residuation: $x \le (x \cdot y) / y$. -/
lemma le_rdiv_mul (x y : A) : x ≤ rdiv (x * y) y := ResiduatedSemigroup.le_rdiv_mul x y

/-- Left multiplication by `z` is monotone in a residuated lattice. -/
lemma mul_le_mul_left {x y : A} (h : x ≤ y) (z : A) : z * x ≤ z * y :=
  ResiduatedSemigroup.mul_le_mul_left h z

/-- Right multiplication by `z` is monotone in a residuated lattice. -/
lemma mul_le_mul_right {x y : A} (h : x ≤ y) (z : A) : x * z ≤ y * z :=
  ResiduatedSemigroup.mul_le_mul_right h z

/-- Multiplication is monotone in both arguments in a residuated lattice. -/
lemma mul_le_mul {x₁ x₂ y₁ y₂ : A} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) : x₁ * y₁ ≤ x₂ * y₂ :=
  ResiduatedSemigroup.mul_le_mul hx hy

/-- Multiplication distributes over binary joins on the right:
$(x \sqcup y) \cdot z = x \cdot z \sqcup y \cdot z$. -/
@[simp, grind =]
theorem sup_mul (x y z : A) : (x ⊔ y) * z = x * z ⊔ y * z := (galoisConnection_mul_right z).l_sup

/-- Multiplication distributes over binary joins on the left:
$x \cdot (y \sqcup z) = x \cdot y \sqcup x \cdot z$. -/
@[simp, grind =]
theorem mul_sup (x y z : A) : x * (y ⊔ z) = x * y ⊔ x * z := (galoisConnection_mul_left x).l_sup

/-- Order characterization via left division: $1 \le x \backslash y \iff x \le y$. -/
@[simp, grind =]
lemma one_le_ldiv_iff {x y : A} : 1 ≤ ldiv x y ↔ x ≤ y := by
  rw [← mul_le_iff_le_ldiv, mul_one]

/-- Order characterization via right division: $1 \le y / x \iff x \le y$. -/
@[simp, grind =]
lemma one_le_rdiv_iff {x y : A} : 1 ≤ rdiv y x ↔ x ≤ y := by
  rw [← mul_le_iff_le_rdiv, one_mul]

/-- Reflexivity inequality for left division: $1 \le x \backslash x$. -/
lemma one_le_ldiv_self (x : A) : 1 ≤ ldiv x x := one_le_ldiv_iff.mpr le_rfl

/-- Reflexivity inequality for right division: $1 \le x / x$. -/
lemma one_le_rdiv_self (x : A) : 1 ≤ rdiv x x := one_le_rdiv_iff.mpr le_rfl

/-- Left division by the monoidal unit is the identity: $1 \backslash x = x$. -/
@[simp, grind =]
theorem ldiv_one_left (x : A) : ldiv 1 x = x :=
  le_antisymm (by simpa using mul_ldiv_le 1 x) (by rw [← mul_le_iff_le_ldiv, one_mul])

/-- Right division by the monoidal unit is the identity: $x / 1 = x$. -/
@[simp, grind =]
theorem rdiv_one_right (x : A) : rdiv x 1 = x :=
  le_antisymm (by simpa using rdiv_mul_le 1 x) (by rw [← mul_le_iff_le_rdiv, mul_one])

/-- Transitivity inequality for left division:
$(x \backslash y) \cdot (y \backslash z) \le x \backslash z$. -/
lemma ldiv_mul_ldiv_le (x y z : A) : ldiv x y * ldiv y z ≤ ldiv x z := by
  rw [← mul_le_iff_le_ldiv, ← mul_assoc]
  exact le_trans (mul_le_mul_right (mul_ldiv_le x y) (ldiv y z)) (mul_ldiv_le y z)

/-- Transitivity inequality for right division: $(z / y) \cdot (y / x) \le z / x$. -/
lemma rdiv_mul_rdiv_le (x y z : A) : rdiv z y * rdiv y x ≤ rdiv z x := by
  rw [← mul_le_iff_le_rdiv, mul_assoc]
  exact le_trans (mul_le_mul_left (rdiv_mul_le x y) (rdiv z y)) (rdiv_mul_le y z)

/-- Left residual currying identity: $y \backslash (x \backslash z) = (x \cdot y) \backslash z$. -/
theorem ldiv_ldiv (x y z : A) : ldiv y (ldiv x z) = ldiv (x * y) z :=
  ResiduatedSemigroup.ldiv_ldiv x y z

/-- Right residual currying identity: $(z / y) / x = z / (x \cdot y)$. -/
theorem rdiv_rdiv (x y z : A) : rdiv (rdiv z y) x = rdiv z (x * y) :=
  ResiduatedSemigroup.rdiv_rdiv x y z

/-- Left-right residual exchange identity: $(x \backslash z) / y = x \backslash (z / y)$. -/
theorem rdiv_ldiv_comm (x y z : A) : rdiv (ldiv x z) y = ldiv x (rdiv z y) :=
  ResiduatedSemigroup.rdiv_ldiv_comm x y z

/-- Left division is antitone in its first argument. -/
lemma ldiv_anti_left {x y : A} (h : x ≤ y) (z : A) : ldiv y z ≤ ldiv x z :=
  ResiduatedSemigroup.ldiv_anti_left h z

/-- Left division is monotone in its second argument. -/
lemma ldiv_mono_right (x : A) {y z : A} (h : y ≤ z) : ldiv x y ≤ ldiv x z :=
  ResiduatedSemigroup.ldiv_mono_right x h

/-- Right division is monotone in its first argument. -/
lemma rdiv_mono_left {x y : A} (h : x ≤ y) (z : A) : rdiv x z ≤ rdiv y z :=
  ResiduatedSemigroup.rdiv_mono_left h z

/-- Right division is antitone in its second argument. -/
lemma rdiv_anti_right (x : A) {y z : A} (h : y ≤ z) : rdiv x z ≤ rdiv x y :=
  ResiduatedSemigroup.rdiv_anti_right x h

/-- Left division preserves binary meets in its second argument. -/
@[simp, grind =]
theorem ldiv_inf (x y z : A) : ldiv x (y ⊓ z) = ldiv x y ⊓ ldiv x z :=
  (galoisConnection_mul_left x).u_inf

/-- Right division preserves binary meets in its first argument. -/
@[simp, grind =]
theorem rdiv_inf (x y z : A) : rdiv (x ⊓ y) z = rdiv x z ⊓ rdiv y z :=
  (galoisConnection_mul_right z).u_inf

/-- Left division converts binary joins in its first argument into meets. -/
@[simp, grind =]
theorem sup_ldiv (x y z : A) : ldiv (x ⊔ y) z = ldiv x z ⊓ ldiv y z := by
  refine le_antisymm (le_inf (ldiv_anti_left le_sup_left z) (ldiv_anti_left le_sup_right z)) ?_
  rw [le_ldiv_iff, sup_mul]
  exact sup_le (le_trans (mul_le_mul_left inf_le_left x) (mul_ldiv_le x z))
    (le_trans (mul_le_mul_left inf_le_right y) (mul_ldiv_le y z))

/-- Right division converts binary joins in its second argument into meets. -/
@[simp, grind =]
theorem rdiv_sup (x y z : A) : rdiv x (y ⊔ z) = rdiv x y ⊓ rdiv x z := by
  refine le_antisymm (le_inf (rdiv_anti_right x le_sup_left) (rdiv_anti_right x le_sup_right)) ?_
  rw [le_rdiv_iff, mul_sup]
  exact sup_le (le_trans (mul_le_mul_right inf_le_left y) (rdiv_mul_le y x))
    (le_trans (mul_le_mul_right inf_le_right z) (rdiv_mul_le z x))

/-- Uniqueness of left division: any element $q$ satisfying
$\forall y,\; x \cdot y \le z \iff y \le q$ equals $x \backslash z$. -/
theorem ldiv_eq_of_forall_le_iff {x z q : A} (h : ∀ y : A, x * y ≤ z ↔ y ≤ q) : ldiv x z = q :=
  ResiduatedSemigroup.ldiv_eq_of_forall_le_iff h

/-- Uniqueness of right division: any element $q$ satisfying
$\forall x,\; x \cdot y \le z \iff x \le q$ equals $z / y$. -/
theorem rdiv_eq_of_forall_le_iff {z y q : A} (h : ∀ x : A, x * y ≤ z ↔ x ≤ q) : rdiv z y = q :=
  ResiduatedSemigroup.rdiv_eq_of_forall_le_iff h

/-- In a commutative residuated lattice, left division $x \backslash y$ and right division $y / x$
coincide. -/
theorem IsComm.ldiv_eq_rdiv (h : IsComm A) (x y : A) : ldiv x y = rdiv y x :=
  ResiduatedSemigroup.IsComm.ldiv_eq_rdiv h x y

/-- Equational characterization of cancellative residuated lattices: a residuated lattice is
cancellative if and only if $x \backslash (x \cdot y) = y$ and $(y \cdot x) / x = y$ hold for all
$x, y \in A$. -/
theorem isCancellative_iff_ldiv_mul_and_rdiv_mul :
    IsCancellative A ↔
      (∀ x y : A, ldiv x (x * y) = y) ∧ (∀ x y : A, rdiv (y * x) x = y) :=
  ⟨fun h ↦
    ⟨fun x y ↦ h.mul_left_cancel
      (le_antisymm (mul_ldiv_le x (x * y)) (mul_le_mul_left (le_ldiv_mul x y) x)),
     fun x y ↦ h.mul_right_cancel
      (le_antisymm (rdiv_mul_le x (y * x)) (mul_le_mul_right (le_rdiv_mul y x) x))⟩,
   fun ⟨hl, hr⟩ x y z ↦
    ⟨fun hxy ↦ by rw [← hl x y, hxy, hl x z], fun hxy ↦ by rw [← hr x y, hxy, hr x z]⟩⟩

end ResiduatedLattice

end ResiduatedLatticeCalculus

section ConcreteAndProductResiduatedLattices

namespace ResiduatedLattice

/-- The additive integers $\mathbb{Z}$ viewed as a commutative cancellative residuated lattice with
standard order, addition as monoidal multiplication, $0$ as monoidal unit, and $-x + z$ and $z - y$
as left and right residuals. -/
structure IntRL where
  /-- The underlying integer. -/
  val : ℤ

namespace IntRL

/-- Two elements of `IntRL` are equal iff their underlying integers coincide. -/
@[ext]
lemma ext {x y : IntRL} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

/-- Decidable equality on `IntRL` induced by `Int`. -/
instance instDecidableEq : DecidableEq IntRL :=
  fun x y ↦ decidable_of_iff (x.val = y.val) ⟨ext, congrArg val⟩

/-- Residuated lattice structure on `IntRL` ($\mathbb{Z}$) with standard order, addition as
monoidal multiplication, $0$ as unit, and $-x + z$ and $z - y$ as residuals. -/
instance instResiduatedLattice : ResiduatedLattice IntRL where
  le x y := x.val ≤ y.val
  lt x y := x.val < y.val
  le_refl x := le_refl x.val
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := ext (le_antisymm h₁ h₂)
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  sup x y := ⟨x.val ⊔ y.val⟩
  le_sup_left x y := le_max_left x.val y.val
  le_sup_right x y := le_max_right x.val y.val
  sup_le _ _ _ := max_le
  inf x y := ⟨x.val ⊓ y.val⟩
  inf_le_left x y := min_le_left x.val y.val
  inf_le_right x y := min_le_right x.val y.val
  le_inf _ _ _ := le_min
  mul x y := ⟨x.val + y.val⟩
  one := ⟨0⟩
  mul_assoc x y z := ext (Int.add_assoc x.val y.val z.val)
  one_mul x := ext (Int.zero_add x.val)
  mul_one x := ext (Int.add_zero x.val)
  ldiv x z := ⟨-x.val + z.val⟩
  rdiv z y := ⟨z.val - y.val⟩
  mul_le_iff_le_rdiv x y z :=
    ⟨fun h : x.val + y.val ≤ z.val ↦ show x.val ≤ z.val - y.val by omega,
     fun h : x.val ≤ z.val - y.val ↦ show x.val + y.val ≤ z.val by omega⟩
  mul_le_iff_le_ldiv x y z :=
    ⟨fun h : x.val + y.val ≤ z.val ↦ show y.val ≤ -x.val + z.val by omega,
     fun h : y.val ≤ -x.val + z.val ↦ show x.val + y.val ≤ z.val by omega⟩

/-- Order comparison on `IntRL` agrees with the standard order on $\mathbb{Z}$. -/
@[simp, grind =]
lemma mk_le_mk {a b : ℤ} : (⟨a⟩ : IntRL) ≤ ⟨b⟩ ↔ a ≤ b := Iff.rfl

/-- Underlying integer of a join in `IntRL`. -/
@[simp, grind =]
lemma val_sup (x y : IntRL) : (x ⊔ y).val = x.val ⊔ y.val := rfl

/-- Underlying integer of a meet in `IntRL`. -/
@[simp, grind =]
lemma val_inf (x y : IntRL) : (x ⊓ y).val = x.val ⊓ y.val := rfl

/-- Underlying integer of a product in `IntRL`. -/
@[simp, grind =]
lemma val_mul (x y : IntRL) : (x * y).val = x.val + y.val := rfl

/-- Underlying integer of the unit `1` in `IntRL`. -/
@[simp, grind =]
lemma val_one : (1 : IntRL).val = 0 := rfl

/-- Underlying integer of left division in `IntRL`. -/
@[simp, grind =]
lemma val_ldiv (x z : IntRL) : (ldiv x z).val = -x.val + z.val := rfl

/-- Underlying integer of right division in `IntRL`. -/
@[simp, grind =]
lemma val_rdiv (z y : IntRL) : (rdiv z y).val = z.val - y.val := rfl

/-- `IntRL` is nontrivial, witnessed by $0 \ne 1$. -/
@[expose]
instance instNontrivial : Nontrivial IntRL := ⟨⟨0⟩, ⟨1⟩, by decide⟩

/-- The additive integer residuated lattice `IntRL` is commutative. -/
theorem isComm : IsComm IntRL := fun x y ↦ ext (Int.add_comm x.val y.val)

/-- The additive integer residuated lattice `IntRL` is cancellative. -/
theorem isCancellative : IsCancellative IntRL := fun x y z ↦
  ⟨fun h ↦ ext (by have hv := congrArg val h; simp only [val_mul] at hv; omega),
   fun h ↦ ext (by have hv := congrArg val h; simp only [val_mul] at hv; omega)⟩

/-- The additive integer residuated lattice `IntRL` is not integral, since $1 \not\le 0$. -/
theorem not_isIntegral : ¬ IsIntegral IntRL :=
  fun h ↦ absurd (mk_le_mk.mp (h ⟨1⟩)) (by decide)

end IntRL

/-- `[Nontrivial]` witnesses bridging `ResiduatedLattice` (`ResiduatedLattice.IntRL`) and
separating `ResiduatedSemigroup` (`ResiduatedSemigroup.NegIntRS`) from unital residuated
lattices. -/
private theorem exists_nontrivial_residuatedSemigroup_witnesses :
    (ResiduatedSemigroup.rdiv
        (ResiduatedSemigroup.ldiv (⟨2⟩ : IntRL) ⟨7⟩) ⟨3⟩ =
      ResiduatedSemigroup.ldiv (⟨2⟩ : IntRL)
        (ResiduatedSemigroup.rdiv ⟨7⟩ ⟨3⟩)) ∧
      (Nontrivial ResiduatedSemigroup.NegIntRS ∧
        ¬ ∃ e : ResiduatedSemigroup.NegIntRS, ∀ x : ResiduatedSemigroup.NegIntRS, e * x = x) :=
  ⟨ResiduatedSemigroup.rdiv_ldiv_comm (⟨2⟩ : IntRL) ⟨3⟩ ⟨7⟩,
    ResiduatedSemigroup.NegIntRS.instNontrivial,
    ResiduatedSemigroup.NegIntRS.not_exists_unit⟩

/-- The non-positive integers $\mathbb{Z}^- = \{z \in \mathbb{Z} \mid z \le 0\}$, which form an
integral cancellative commutative residuated lattice with standard order, addition as monoidal
multiplication, $0$ as unit, and residual $x \backslash z = \min(-x + z, 0)$. -/
@[expose]
def NonposIntRL : Type := {z : ℤ // z ≤ 0}

namespace NonposIntRL

/-- Definitional expansion of `ResiduatedLattice.NonposIntRL`. -/
lemma nonposIntRL_def : NonposIntRL = {z : ℤ // z ≤ 0} := rfl

/-- Two elements of `NonposIntRL` are equal iff their underlying integers coincide. -/
@[ext]
lemma ext {x y : NonposIntRL} (h : x.1 = y.1) : x = y := Subtype.ext h

/-- Decidable equality on `NonposIntRL` induced by `Int`. -/
instance instDecidableEq : DecidableEq NonposIntRL :=
  fun x y ↦ decidable_of_iff (x.1 = y.1) Subtype.ext_iff.symm

/-- Residuated lattice structure on `NonposIntRL` ($\mathbb{Z}^-$) with standard order, addition as
monoidal multiplication, $0$ as unit, and $\min(-x + z, 0)$ as residual. -/
instance instResiduatedLattice : ResiduatedLattice NonposIntRL where
  le x y := x.1 ≤ y.1
  lt x y := x.1 < y.1
  le_refl x := le_refl x.1
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := Subtype.ext (le_antisymm h₁ h₂)
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  sup x y := ⟨x.1 ⊔ y.1, max_le x.2 y.2⟩
  le_sup_left x y := le_max_left x.1 y.1
  le_sup_right x y := le_max_right x.1 y.1
  sup_le _ _ _ := max_le
  inf x y := ⟨x.1 ⊓ y.1, le_trans (min_le_left x.1 y.1) x.2⟩
  inf_le_left x y := min_le_left x.1 y.1
  inf_le_right x y := min_le_right x.1 y.1
  le_inf _ _ _ := le_min
  mul x y := ⟨x.1 + y.1, Int.add_nonpos x.2 y.2⟩
  one := ⟨0, le_rfl⟩
  mul_assoc x y z := Subtype.ext (Int.add_assoc x.1 y.1 z.1)
  one_mul x := Subtype.ext (Int.zero_add x.1)
  mul_one x := Subtype.ext (Int.add_zero x.1)
  ldiv x z := ⟨(-x.1 + z.1) ⊓ 0, min_le_right _ _⟩
  rdiv z y := ⟨(z.1 - y.1) ⊓ 0, min_le_right _ _⟩
  mul_le_iff_le_rdiv x y z := by
    have hx : x.1 ≤ 0 := x.2
    exact ⟨fun h : x.1 + y.1 ≤ z.1 ↦ le_inf (by omega) hx,
      fun h : x.1 ≤ (z.1 - y.1) ⊓ 0 ↦
        show x.1 + y.1 ≤ z.1 by have h1 := le_trans h (min_le_left _ _); omega⟩
  mul_le_iff_le_ldiv x y z := by
    have hy : y.1 ≤ 0 := y.2
    exact ⟨fun h : x.1 + y.1 ≤ z.1 ↦ le_inf (by omega) hy,
      fun h : y.1 ≤ (-x.1 + z.1) ⊓ 0 ↦
        show x.1 + y.1 ≤ z.1 by have h1 := le_trans h (min_le_left _ _); omega⟩

/-- Order comparison on `NonposIntRL` agrees with the standard order on $\mathbb{Z}$. -/
@[grind =]
lemma mk_le_mk {a b : ℤ} (ha : a ≤ 0) (hb : b ≤ 0) :
    (⟨a, ha⟩ : NonposIntRL) ≤ ⟨b, hb⟩ ↔ a ≤ b := Iff.rfl

/-- Underlying integer of a join in `NonposIntRL`. -/
@[simp, grind =]
lemma val_sup (x y : NonposIntRL) : (x ⊔ y).1 = x.1 ⊔ y.1 := rfl

/-- Underlying integer of a meet in `NonposIntRL`. -/
@[simp, grind =]
lemma val_inf (x y : NonposIntRL) : (x ⊓ y).1 = x.1 ⊓ y.1 := rfl

/-- Underlying integer of a product in `NonposIntRL`. -/
@[simp, grind =]
lemma val_mul (x y : NonposIntRL) : (x * y).1 = x.1 + y.1 := rfl

/-- Underlying integer of the unit `1` in `NonposIntRL`. -/
@[simp, grind =]
lemma val_one : (1 : NonposIntRL).1 = 0 := rfl

/-- Underlying integer of left division in `NonposIntRL`. -/
@[simp, grind =]
lemma val_ldiv (x z : NonposIntRL) : (ldiv x z).1 = (-x.1 + z.1) ⊓ 0 := rfl

/-- Underlying integer of right division in `NonposIntRL`. -/
@[simp, grind =]
lemma val_rdiv (z y : NonposIntRL) : (rdiv z y).1 = (z.1 - y.1) ⊓ 0 := rfl

/-- `NonposIntRL` is nontrivial, witnessed by $0 \ne -1$. -/
@[expose]
instance instNontrivial : Nontrivial NonposIntRL :=
  ⟨⟨0, le_rfl⟩, ⟨-1, by decide⟩, fun h ↦ absurd (congrArg Subtype.val h) (by decide)⟩

/-- Canonical pointed lattice isomorphism identifying `NonposIntRL` with the negative cone of
`IntRL`. -/
@[expose]
def isoNegativeConeIntRL : PointedLatticeIso NonposIntRL (PointedLattice.NegativeCone IntRL) :=
  PointedLatticeIso.mk
    { toFun := fun x ↦ ⟨⟨x.1⟩, x.2⟩
      invFun := fun y ↦ ⟨y.1.val, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl⟩

/-- Underlying integer of the forward map `isoNegativeConeIntRL`. -/
@[simp, grind =]
lemma isoNegativeConeIntRL_apply_val (x : NonposIntRL) :
    (isoNegativeConeIntRL x).1.val = x.1 := rfl

/-- Underlying integer of the inverse map `isoNegativeConeIntRL.symm`. -/
@[simp, grind =]
lemma isoNegativeConeIntRL_symm_apply_val (y : PointedLattice.NegativeCone IntRL) :
    (isoNegativeConeIntRL.symm y).1 = y.1.val := rfl

/-- The non-positive integer residuated lattice $\mathbb{Z}^-$ (`NonposIntRL`) is commutative. -/
theorem isComm : IsComm NonposIntRL := fun x y ↦ Subtype.ext (Int.add_comm x.1 y.1)

/-- The non-positive integer residuated lattice $\mathbb{Z}^-$ (`NonposIntRL`) is integral. -/
theorem isIntegral : IsIntegral NonposIntRL := fun x ↦ x.2

/-- The non-positive integer residuated lattice $\mathbb{Z}^-$ (`NonposIntRL`) is cancellative. -/
theorem isCancellative : IsCancellative NonposIntRL := fun x y z ↦
  ⟨fun h ↦ Subtype.ext (by have hv := congrArg Subtype.val h; simp only [val_mul] at hv; omega),
   fun h ↦ Subtype.ext (by have hv := congrArg Subtype.val h; simp only [val_mul] at hv; omega)⟩

end NonposIntRL

/-- The power-set residuated lattice $\mathcal{P}(M)$ of a monoid $M$, ordered by inclusion with
elementwise complex product $S \cdot T = \{a \cdot b \mid a \in S,\, b \in T\}$, unit $\{1\}$, and
subset residuals $S \backslash U = \{b \mid \forall a \in S,\, a \cdot b \in U\}$ and
$U / T = \{a \mid \forall b \in T,\, a \cdot b \in U\}$. -/
structure PowerMonoid (M : Type*) where
  /-- The underlying subset of `M`. -/
  carrier : Set M

namespace PowerMonoid

variable {M : Type*}

/-- Two elements of `PowerMonoid M` are equal iff their underlying subsets of `M` coincide. -/
@[ext]
lemma ext {S T : PowerMonoid M} (h : S.carrier = T.carrier) : S = T := by
  cases S; cases T; cases h; rfl

/-- `SetLike` instance on `PowerMonoid M` identifying an element with its underlying subset. -/
instance instSetLike : SetLike (PowerMonoid M) M where
  coe := carrier
  coe_injective _ _ h := ext h

/-- Membership in `PowerMonoid.mk s` coincides with membership in `s`. -/
@[simp, grind =]
lemma mem_mk {s : Set M} {x : M} : x ∈ (⟨s⟩ : PowerMonoid M) ↔ x ∈ s := Iff.rfl

/-- Residuated lattice structure on `PowerMonoid M` for any monoid `M`. -/
instance instResiduatedLattice [Monoid M] : ResiduatedLattice (PowerMonoid M) where
  le S T := S.carrier ⊆ T.carrier
  lt S T := S.carrier ⊆ T.carrier ∧ ¬ T.carrier ⊆ S.carrier
  le_refl _ _ h := h
  le_trans _ _ _ h₁ h₂ _ h := h₂ (h₁ h)
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ h₁ h₂ := ext (Set.Subset.antisymm h₁ h₂)
  sup S T := ⟨S.carrier ∪ T.carrier⟩
  le_sup_left _ _ _ h := Or.inl h
  le_sup_right _ _ _ h := Or.inr h
  sup_le _ _ _ h₁ h₂ _ h := h.elim (h₁ ·) (h₂ ·)
  inf S T := ⟨S.carrier ∩ T.carrier⟩
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ h := ⟨h₁ h, h₂ h⟩
  mul S T := ⟨{z : M | ∃ x ∈ S.carrier, ∃ y ∈ T.carrier, x * y = z}⟩
  one := ⟨{1}⟩
  mul_assoc S T U := ext <| Set.ext fun w ↦
    ⟨by rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, z, hz, rfl⟩
        exact ⟨x, hx, y * z, ⟨y, hy, z, hz, rfl⟩, (mul_assoc x y z).symm⟩,
     by rintro ⟨x, hx, _, ⟨y, hy, z, hz, rfl⟩, rfl⟩
        exact ⟨x * y, ⟨x, hx, y, hy, rfl⟩, z, hz, mul_assoc x y z⟩⟩
  one_mul S := ext <| Set.ext fun z ↦
    ⟨by rintro ⟨x, rfl : x = 1, y, hy, rfl⟩; simpa using hy,
     fun hz ↦ ⟨1, rfl, z, hz, one_mul z⟩⟩
  mul_one S := ext <| Set.ext fun z ↦
    ⟨by rintro ⟨x, hx, y, rfl : y = 1, rfl⟩; simpa using hx,
     fun hz ↦ ⟨z, hz, 1, rfl, mul_one z⟩⟩
  ldiv S U := ⟨{y : M | ∀ x ∈ S.carrier, x * y ∈ U.carrier}⟩
  rdiv U T := ⟨{x : M | ∀ y ∈ T.carrier, x * y ∈ U.carrier}⟩
  mul_le_iff_le_rdiv S T U :=
    ⟨fun h x hx y hy ↦ h ⟨x, hx, y, hy, rfl⟩,
     by rintro h _ ⟨x, hx, y, hy, rfl⟩; exact h hx y hy⟩
  mul_le_iff_le_ldiv S T U :=
    ⟨fun h y hy x hx ↦ h ⟨x, hx, y, hy, rfl⟩,
     by rintro h _ ⟨x, hx, y, hy, rfl⟩; exact h hy x hx⟩

/-- Membership criterion for binary joins in `PowerMonoid M`. -/
@[simp, grind =]
lemma mem_sup_iff [Monoid M] {S T : PowerMonoid M} {z : M} :
    z ∈ S ⊔ T ↔ z ∈ S ∨ z ∈ T := Iff.rfl

/-- Membership criterion for binary meets in `PowerMonoid M`. -/
@[simp, grind =]
lemma mem_inf_iff [Monoid M] {S T : PowerMonoid M} {z : M} :
    z ∈ S ⊓ T ↔ z ∈ S ∧ z ∈ T := Iff.rfl

/-- Membership criterion for complex multiplication in `PowerMonoid M`. -/
@[simp, grind =]
lemma mem_mul_iff [Monoid M] {S T : PowerMonoid M} {z : M} :
    z ∈ S * T ↔ ∃ x ∈ S, ∃ y ∈ T, x * y = z := Iff.rfl

/-- Membership criterion for the unit `1` in `PowerMonoid M`. -/
@[simp, grind =]
lemma mem_one_iff [Monoid M] {z : M} : z ∈ (1 : PowerMonoid M) ↔ z = 1 := Iff.rfl

/-- Membership criterion for left division in `PowerMonoid M`. -/
@[simp, grind =]
lemma mem_ldiv_iff [Monoid M] {S U : PowerMonoid M} {y : M} :
    y ∈ ldiv S U ↔ ∀ x ∈ S, x * y ∈ U := Iff.rfl

/-- Membership criterion for right division in `PowerMonoid M`. -/
@[simp, grind =]
lemma mem_rdiv_iff [Monoid M] {U T : PowerMonoid M} {x : M} :
    x ∈ rdiv U T ↔ ∀ y ∈ T, x * y ∈ U := Iff.rfl

/-- `PowerMonoid M` is nontrivial whenever `M` is nonempty, witnessed by $\emptyset \ne M$. -/
@[expose]
instance instNontrivial [Nonempty M] : Nontrivial (PowerMonoid M) :=
  ⟨⟨∅⟩, ⟨Set.univ⟩, fun h ↦ by
    obtain ⟨m⟩ := ‹Nonempty M›
    have hm : m ∈ (⟨∅⟩ : PowerMonoid M) := h.symm ▸ trivial
    exact hm⟩

/-- Non-commutativity witness: `PowerMonoid (Function.End ℤ)` is not commutative. -/
lemma not_isComm_end_int : ¬ IsComm (PowerMonoid (Function.End ℤ)) := by
  intro h
  let f : Function.End ℤ := fun n ↦ n + 1
  let g : Function.End ℤ := fun n ↦ -n
  have hfg : f * g ∈ (⟨{f}⟩ : PowerMonoid (Function.End ℤ)) * ⟨{g}⟩ :=
    ⟨f, rfl, g, rfl, rfl⟩
  rw [h] at hfg
  rcases hfg with ⟨x, rfl : x = g, y, rfl : y = f, heq⟩
  have h0 : (g * f : Function.End ℤ) 0 = (f * g : Function.End ℤ) 0 := congrFun heq 0
  exact absurd h0 (by decide)

/-- Non-cancellativity witness: `PowerMonoid (Function.End ℤ)` is not cancellative. -/
lemma not_isCancellative_end_int : ¬ IsCancellative (PowerMonoid (Function.End ℤ)) := by
  intro h
  have hmul : (⟨∅⟩ : PowerMonoid (Function.End ℤ)) * ⟨∅⟩ = ⟨∅⟩ * ⟨Set.univ⟩ :=
    SetLike.ext fun x ↦ by
      simp only [mem_mul_iff, mem_mk, Set.mem_empty_iff_false, false_and, exists_false]
  have heq := h.mul_left_cancel hmul
  have hid : (1 : Function.End ℤ) ∈ (⟨∅⟩ : PowerMonoid (Function.End ℤ)) := heq.symm ▸ trivial
  exact hid

end PowerMonoid

end ResiduatedLattice

namespace Prod

/-- Binary product of two residuated lattices $A$ and $B$ with coordinatewise operations. -/
instance instResiduatedLattice {A B : Type*} [ResiduatedLattice A] [ResiduatedLattice B] :
    ResiduatedLattice (A × B) where
  mul x y := (x.1 * y.1, x.2 * y.2)
  one := (1, 1)
  mul_assoc x y z := Prod.ext (mul_assoc x.1 y.1 z.1) (mul_assoc x.2 y.2 z.2)
  one_mul x := Prod.ext (one_mul x.1) (one_mul x.2)
  mul_one x := Prod.ext (mul_one x.1) (mul_one x.2)
  npow n x := (x.1 ^ n, x.2 ^ n)
  npow_zero x := Prod.ext (pow_zero x.1) (pow_zero x.2)
  npow_succ n x := Prod.ext (pow_succ x.1 n) (pow_succ x.2 n)
  ldiv x z := (ldiv x.1 z.1, ldiv x.2 z.2)
  rdiv z y := (rdiv z.1 y.1, rdiv z.2 y.2)
  mul_le_iff_le_rdiv x y z := and_congr (ResiduatedLattice.mul_le_iff_le_rdiv x.1 y.1 z.1)
    (ResiduatedLattice.mul_le_iff_le_rdiv x.2 y.2 z.2)
  mul_le_iff_le_ldiv x y z := and_congr (ResiduatedLattice.mul_le_iff_le_ldiv x.1 y.1 z.1)
    (ResiduatedLattice.mul_le_iff_le_ldiv x.2 y.2 z.2)

end Prod

namespace ResiduatedLattice

/-- First projection of left division in a binary product of residuated lattices. -/
@[simp, grind =]
lemma prod_ldiv_fst {A B : Type*} [ResiduatedLattice A] [ResiduatedLattice B] (x z : A × B) :
    (ldiv x z).1 = ldiv x.1 z.1 := rfl

/-- Second projection of left division in a binary product of residuated lattices. -/
@[simp, grind =]
lemma prod_ldiv_snd {A B : Type*} [ResiduatedLattice A] [ResiduatedLattice B] (x z : A × B) :
    (ldiv x z).2 = ldiv x.2 z.2 := rfl

/-- First projection of right division in a binary product of residuated lattices. -/
@[simp, grind =]
lemma prod_rdiv_fst {A B : Type*} [ResiduatedLattice A] [ResiduatedLattice B] (z y : A × B) :
    (rdiv z y).1 = rdiv z.1 y.1 := rfl

/-- Second projection of right division in a binary product of residuated lattices. -/
@[simp, grind =]
lemma prod_rdiv_snd {A B : Type*} [ResiduatedLattice A] [ResiduatedLattice B] (z y : A × B) :
    (rdiv z y).2 = rdiv z.2 y.2 := rfl

end ResiduatedLattice

namespace Pi

/-- Indexed direct product $\prod_{i : \iota} A_i$ of residuated lattices with coordinatewise
operations. -/
instance instResiduatedLattice {ι : Type*} {A : ι → Type*} [∀ i, ResiduatedLattice (A i)] :
    ResiduatedLattice (∀ i, A i) where
  mul x y i := x i * y i
  one _ := 1
  mul_assoc x y z := funext fun i ↦ mul_assoc (x i) (y i) (z i)
  one_mul x := funext fun i ↦ one_mul (x i)
  mul_one x := funext fun i ↦ mul_one (x i)
  npow n x i := x i ^ n
  npow_zero x := funext fun i ↦ pow_zero (x i)
  npow_succ n x := funext fun i ↦ pow_succ (x i) n
  ldiv x z i := ldiv (x i) (z i)
  rdiv z y i := rdiv (z i) (y i)
  mul_le_iff_le_rdiv x y z :=
    forall_congr' fun i ↦ ResiduatedLattice.mul_le_iff_le_rdiv (x i) (y i) (z i)
  mul_le_iff_le_ldiv x y z :=
    forall_congr' fun i ↦ ResiduatedLattice.mul_le_iff_le_ldiv (x i) (y i) (z i)

/-- Coordinate evaluation of left division in an indexed product of residuated lattices. -/
@[simp, grind =]
lemma ldiv_apply {ι : Type*} {A : ι → Type*} [∀ i, ResiduatedLattice (A i)]
    (x z : ∀ i, A i) (i : ι) : ldiv x z i = ldiv (x i) (z i) := rfl

/-- Coordinate evaluation of right division in an indexed product of residuated lattices. -/
@[simp, grind =]
lemma rdiv_apply {ι : Type*} {A : ι → Type*} [∀ i, ResiduatedLattice (A i)]
    (z y : ∀ i, A i) (i : ι) : rdiv z y i = rdiv (z i) (y i) := rfl

end Pi

end ConcreteAndProductResiduatedLattices

section ResiduatedLatticeWitnesses

namespace ResiduatedLattice

private structure BadIntOps where
  val : ℤ

private instance instResiduatedLatticeOpsBadIntOps : ResiduatedLatticeOps BadIntOps where
  le x y := x.val ≤ y.val
  lt x y := x.val < y.val
  le_refl x := le_refl x.val
  le_trans _ _ _ := le_trans
  le_antisymm x y h₁ h₂ := by cases x; cases y; congr; exact le_antisymm h₁ h₂
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  sup x y := ⟨x.val ⊔ y.val⟩
  le_sup_left x y := le_max_left x.val y.val
  le_sup_right x y := le_max_right x.val y.val
  sup_le _ _ _ := max_le
  inf x y := ⟨x.val ⊓ y.val⟩
  inf_le_left x y := min_le_left x.val y.val
  inf_le_right x y := min_le_right x.val y.val
  le_inf _ _ _ := le_min
  mul x y := ⟨x.val + y.val⟩
  one := ⟨0⟩
  mul_assoc x y z := congrArg BadIntOps.mk (Int.add_assoc x.val y.val z.val)
  one_mul x := congrArg BadIntOps.mk (Int.zero_add x.val)
  mul_one x := congrArg BadIntOps.mk (Int.add_zero x.val)
  ldiv _ _ := ⟨0⟩
  rdiv _ _ := ⟨0⟩

private instance instNontrivialBadIntOps : Nontrivial BadIntOps :=
  ⟨⟨0⟩, ⟨1⟩, fun h ↦ absurd (congrArg BadIntOps.val h) (by decide)⟩

/-- Non-vacuity witness: there exists a nontrivial residuated lattice. -/
lemma exists_isResiduated :
    ∃ (A : Type) (instOps : ResiduatedLatticeOps A), Nontrivial A ∧ @IsResiduated A instOps :=
  ⟨IntRL, inferInstance, inferInstance, isResiduated⟩

/-- Non-tautology witness: there exists a nontrivial `ResiduatedLatticeOps` algebra failing
`ResiduatedLattice.IsResiduated`. -/
lemma exists_not_isResiduated :
    ∃ (A : Type) (instOps : ResiduatedLatticeOps A), Nontrivial A ∧ ¬ @IsResiduated A instOps := by
  refine ⟨BadIntOps, inferInstance, inferInstance, fun h ↦ ?_⟩
  have h1 : (⟨0⟩ : BadIntOps) * ⟨1⟩ ≤ ⟨2⟩ := by decide
  have h2 : (⟨1⟩ : BadIntOps) ≤ ldiv ⟨0⟩ ⟨2⟩ := (h.2 ⟨0⟩ ⟨1⟩ ⟨2⟩).mp h1
  exact absurd h2 (by decide)

end ResiduatedLattice

end ResiduatedLatticeWitnesses
