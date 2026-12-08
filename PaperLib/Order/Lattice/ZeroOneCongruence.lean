module

public import Mathlib.Order.Atoms
public import Mathlib.Order.Lattice.Congruence
public import Mathlib.Order.Sublattice
public import Mathlib.SetTheory.Cardinal.Order

import PaperLib.Order.Lattice.FilterIdeal
import Mathlib.SetTheory.Cardinal.Basic

/-!
# Lattice Congruences, Chain Joins, Zero-One Congruences, and Simple Lattices

This module develops the complete lattice structure on the type `LatticeCon L` of lattice
congruences of a lattice `L`, Grätzer's ascending chain characterization of arbitrary congruence
joins, order-duality and sublattice restriction of congruences, the complete lattices of $0$-,
$1$-, and $01$-congruences on bounded lattices, $0$-regularity, simple lattices, and cardinal
characterizations.

## Main declarations

- `LatticeCon.instFunLike`, `LatticeCon.ext`, `LatticeCon.instPartialOrder`,
  `LatticeCon.instBoundedOrder`, `LatticeCon.instCompleteLattice`: relation coercion,
  extensionality, relational-inclusion partial order, bounded order, and complete lattice structure
  on `LatticeCon L`.
- `LatticeCon.SupChain`, `LatticeCon.sSup_iff_chain`, `LatticeCon.dualOrderIso`,
  `LatticeCon.restrict`: Grätzer's finite ascending chain characterization of congruence joins,
  order duality $\mathrm{Con}(L^{\mathrm{op}}) \simeq_o \mathrm{Con}(L)$, and sublattice
  restriction.
- `LatticeCon.IsZeroCon`, `LatticeCon.IsOneCon`, `LatticeCon.IsZeroOneCon`,
  `LatticeCon.instCompleteLatticeSubtypeIsZeroCon`,
  `LatticeCon.instCompleteLatticeSubtypeIsOneCon`,
  `LatticeCon.instCompleteLatticeSubtypeIsZeroOneCon`: $0$-, $1$-, and $01$-congruences and their
  complete lattice structures.
- `IsZeroRegular`, `IsSimpleLattice`, `LatticeCon.isSimpleOrder_iff`,
  `isSimpleLattice_iff_card_le_two`, `isSimpleLattice_iff_card_eq_two`: $0$-regular and simple
  lattices and their cardinal characterizations.
-/

@[expose] public section

section LatticeCongruenceFoundations

namespace LatticeCon

variable {L : Type*} [Lattice L]

/-- `FunLike` instance coercing a lattice congruence `c : LatticeCon L` to its binary relation. -/
instance instFunLike : FunLike (LatticeCon L) L (L → Prop) where
  coe c := c.r
  coe_injective c₁ c₂ h := by
    rcases c₁ with ⟨⟨r₁, _⟩, _, _⟩; rcases c₂ with ⟨⟨r₂, _⟩, _, _⟩
    subst h; rfl

/-- The underlying relation `c.r` of a lattice congruence coincides with its `FunLike` coercion. -/
@[simp]
lemma rel_eq_coe (c : LatticeCon L) : c.r = c := rfl

/-- Two lattice congruences on `L` are equal if and only if they relate the same pairs of
elements. -/
@[ext]
theorem ext {c₁ c₂ : LatticeCon L} (h : ∀ x y : L, c₁ x y ↔ c₂ x y) : c₁ = c₂ :=
  DFunLike.ext c₁ c₂ fun x ↦ funext fun y ↦ propext (h x y)

/-- The forgetful map `LatticeCon.toSetoid : LatticeCon L → Setoid L` is injective. -/
theorem toSetoid_injective : Function.Injective (LatticeCon.toSetoid : LatticeCon L → Setoid L) :=
  fun _ _ h ↦ ext fun x y ↦ Setoid.ext_iff.mp h x y

/-- Partial order on `LatticeCon L` by inclusion of binary relations. -/
instance instPartialOrder : PartialOrder (LatticeCon L) where
  le c₁ c₂ := ∀ ⦃x y : L⦄, c₁ x y → c₂ x y
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁ h₂ _ _ h := h₂ (h₁ h)
  le_antisymm _ _ h₁ h₂ := ext fun _ _ ↦ ⟨fun h ↦ h₁ h, fun h ↦ h₂ h⟩

/-- Relational inclusion characterization of `c₁ ≤ c₂` in `LatticeCon L`. -/
@[simp, grind =]
lemma le_def {c₁ c₂ : LatticeCon L} : c₁ ≤ c₂ ↔ ∀ ⦃x y : L⦄, c₁ x y → c₂ x y := Iff.rfl

/-- The bottom (diagonal) and top (universal) lattice congruences on `L`. -/
instance instBoundedOrder : BoundedOrder (LatticeCon L) where
  bot :=
    { r := Eq
      iseqv := eq_equivalence
      inf := fun h₁ h₂ ↦ congrArg₂ (· ⊓ ·) h₁ h₂
      sup := fun h₁ h₂ ↦ congrArg₂ (· ⊔ ·) h₁ h₂ }
  bot_le c x _ h := h ▸ c.refl x
  top :=
    { r := fun _ _ ↦ True
      iseqv := ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩
      inf := fun _ _ ↦ trivial
      sup := fun _ _ ↦ trivial }
  le_top _ _ _ _ := trivial

/-- The bottom lattice congruence `⊥ : LatticeCon L` is the equality relation. -/
@[simp, grind =]
theorem bot_apply (x y : L) : (⊥ : LatticeCon L) x y ↔ x = y := Iff.rfl

/-- The top lattice congruence `⊤ : LatticeCon L` relates all pairs of elements. -/
@[simp, grind =]
theorem top_apply (x y : L) : (⊤ : LatticeCon L) x y ↔ True := Iff.rfl

/-- The underlying setoid of `⊥ : LatticeCon L` is `⊥ : Setoid L`. -/
@[simp, grind =]
lemma toSetoid_bot : (⊥ : LatticeCon L).toSetoid = ⊥ := rfl

/-- The underlying setoid of `⊤ : LatticeCon L` is `⊤ : Setoid L`. -/
@[simp, grind =]
lemma toSetoid_top : (⊤ : LatticeCon L).toSetoid = ⊤ := Setoid.ext fun _ _ ↦ Iff.rfl

end LatticeCon

end LatticeCongruenceFoundations

section LatticeCongruenceCompleteLattice

open Set Order OrderDual Cardinal

variable {L : Type*} [Lattice L]

namespace LatticeCon

/-- Binary meet (intersection) of lattice congruences. -/
instance instMin : Min (LatticeCon L) where
  min c₁ c₂ :=
    { toSetoid := c₁.toSetoid ⊓ c₂.toSetoid
      inf := fun h₁ h₂ ↦ ⟨c₁.inf h₁.1 h₂.1, c₂.inf h₁.2 h₂.2⟩
      sup := fun h₁ h₂ ↦ ⟨c₁.sup h₁.1 h₂.1, c₂.sup h₁.2 h₂.2⟩ }

/-- Arbitrary infimum (intersection) of a set of lattice congruences. -/
instance instInfSet : InfSet (LatticeCon L) where
  sInf S :=
    { r := fun x y ↦ ∀ c ∈ S, c x y
      iseqv :=
        { refl := fun x c _ ↦ c.refl x
          symm := fun h c hc ↦ c.symm (h c hc)
          trans := fun h₁ h₂ c hc ↦ c.trans (h₁ c hc) (h₂ c hc) }
      inf := fun h₁ h₂ c hc ↦ c.inf (h₁ c hc) (h₂ c hc)
      sup := fun h₁ h₂ c hc ↦ c.sup (h₁ c hc) (h₂ c hc) }

/-- Relational characterization of the binary meet of two lattice congruences. -/
@[simp, grind =]
lemma inf_rel (c₁ c₂ : LatticeCon L) (x y : L) : (c₁ ⊓ c₂) x y ↔ c₁ x y ∧ c₂ x y := Iff.rfl

/-- Relational characterization of the infimum of a set of lattice congruences. -/
@[simp, grind =]
lemma sInf_rel (S : Set (LatticeCon L)) (x y : L) : sInf S x y ↔ ∀ c ∈ S, c x y := Iff.rfl

/-- The complete lattice structure on `LatticeCon L`. -/
instance instCompleteLattice : CompleteLattice (LatticeCon L) where
  inf := Min.min
  inf_le_left _ _ _ _ h := h.1
  inf_le_right _ _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ _ h := ⟨h₁ h, h₂ h⟩
  top := ⊤
  le_top _ _ _ _ := trivial
  bot := ⊥
  bot_le c x _ h := h ▸ c.refl x
  __ := completeLatticeOfInf (LatticeCon L) fun _ ↦
    ⟨fun c hc _ _ h ↦ h c hc, fun _ hb _ _ h _ hc ↦ hb hc h⟩

/-- Finite ascending chains in `L` whose adjacent steps belong to congruences in `S`. -/
inductive SupChain (S : Set (LatticeCon L)) : L → L → Prop
  /-- Zero-step chain at an element `x`. -/
  | refl (x : L) : SupChain S x x
  /-- Prepend an ascending congruence step `c x y` with `c ∈ S` and `x ≤ y ≤ z`. -/
  | step {x y z : L} {c : LatticeCon L} (hxy : x ≤ y) (hyz : y ≤ z)
      (hc : c ∈ S) (hrel : c x y) (hchain : SupChain S y z) : SupChain S x z

private lemma SupChain.le {S : Set (LatticeCon L)} {x y : L} (h : SupChain S x y) : x ≤ y := by
  induction h with
  | refl => exact le_rfl
  | step hxy hyz _ _ _ => exact le_trans hxy hyz

private lemma SupChain.trans {S : Set (LatticeCon L)} {x y z : L}
    (h₁ : SupChain S x y) (h₂ : SupChain S y z) : SupChain S x z := by
  induction h₁ with
  | refl => exact h₂
  | step hxw _ hc hrel _ ih =>
    have hwz := ih h₂
    exact SupChain.step hxw hwz.le hc hrel hwz

private lemma SupChain.inf_right {S : Set (LatticeCon L)} {x y : L} (t : L)
    (h : SupChain S x y) : SupChain S (x ⊓ t) (y ⊓ t) := by
  induction h with
  | refl x => exact SupChain.refl (x ⊓ t)
  | @step _ _ _ c hxw hwy hc hrel _ ih =>
    exact SupChain.step (inf_le_inf_right t hxw) (inf_le_inf_right t hwy) hc
      (c.inf hrel (c.refl t)) ih

private lemma SupChain.sup_right {S : Set (LatticeCon L)} {x y : L} (t : L)
    (h : SupChain S x y) : SupChain S (x ⊔ t) (y ⊔ t) := by
  induction h with
  | refl x => exact SupChain.refl (x ⊔ t)
  | @step _ _ _ c hxw hwy hc hrel _ ih =>
    exact SupChain.step (sup_le_sup_right hxw t) (sup_le_sup_right hwy t) hc
      (c.sup hrel (c.refl t)) ih

private lemma SupChain.subinterval {S : Set (LatticeCon L)} {a b c d : L}
    (hab : a ≤ b) (hbd : b ≤ d) (hac : a ≤ c) (hcd : c ≤ d) (had : SupChain S a d) :
    SupChain S (b ⊓ c) (b ⊔ c) := by
  have h₁ : SupChain S (b ⊓ c) d := by
    simpa [sup_eq_right.mpr (le_inf hab hac),
      sup_eq_left.mpr (le_trans inf_le_left hbd)] using had.sup_right (b ⊓ c)
  simpa [inf_eq_left.mpr inf_le_sup,
    inf_eq_right.mpr (sup_le hbd hcd)] using h₁.inf_right (b ⊔ c)

private lemma SupChain.rel_trans {S : Set (LatticeCon L)} {x y z : L}
    (hxy : SupChain S (x ⊓ y) (x ⊔ y)) (hyz : SupChain S (y ⊓ z) (y ⊔ z)) :
    SupChain S (x ⊓ z) (x ⊔ z) := by
  refine SupChain.subinterval (a := x ⊓ y ⊓ z) (b := x) (c := z) (d := x ⊔ y ⊔ z)
    (le_trans inf_le_left inf_le_left) (le_sup_of_le_left le_sup_left)
    inf_le_right le_sup_right ?_
  have h1 : SupChain S (x ⊓ y ⊓ z) (y ⊓ z) := by
    simpa [inf_assoc, inf_eq_right.mpr ((inf_le_left : y ⊓ z ≤ y).trans le_sup_right)] using
      hxy.inf_right (y ⊓ z)
  have h3 : SupChain S (y ⊔ z) (x ⊔ y ⊔ z) := by
    simpa [sup_assoc, sup_eq_right.mpr ((inf_le_right : x ⊓ y ≤ y).trans le_sup_left)] using
      hxy.sup_right (y ⊔ z)
  exact h1.trans (hyz.trans h3)

private def supChainCon (S : Set (LatticeCon L)) : LatticeCon L where
  r x y := SupChain S (x ⊓ y) (x ⊔ y)
  iseqv :=
    { refl := fun x ↦ by simp [SupChain.refl]
      symm := fun {x y} h ↦ by simpa [inf_comm, sup_comm] using h
      trans := fun h₁ h₂ ↦ h₁.rel_trans h₂ }
  inf {w x y z} hwx hyz :=
    (SupChain.subinterval (inf_le_inf_right y inf_le_left) (inf_le_inf_right y le_sup_left)
      (inf_le_inf_right y inf_le_right) (inf_le_inf_right y le_sup_right)
      (hwx.inf_right y)).rel_trans <| by
      simpa [inf_comm x] using
        SupChain.subinterval (inf_le_inf_right x inf_le_left) (inf_le_inf_right x le_sup_left)
          (inf_le_inf_right x inf_le_right) (inf_le_inf_right x le_sup_right) (hyz.inf_right x)
  sup {w x y z} hwx hyz :=
    (SupChain.subinterval (sup_le_sup_right inf_le_left y) (sup_le_sup_right le_sup_left y)
      (sup_le_sup_right inf_le_right y) (sup_le_sup_right le_sup_right y)
      (hwx.sup_right y)).rel_trans <| by
      simpa [sup_comm x] using
        SupChain.subinterval (sup_le_sup_right inf_le_left x) (sup_le_sup_right le_sup_left x)
          (sup_le_sup_right inf_le_right x) (sup_le_sup_right le_sup_right x) (hyz.sup_right x)

private lemma SupChain.rel_of_upperBounds {S : Set (LatticeCon L)} {a b : L}
    (hchain : SupChain S a b) {d : LatticeCon L} (hd : d ∈ upperBounds S) : d a b := by
  induction hchain with
  | refl x => exact d.refl x
  | step _ _ hc hrel _ ih => exact d.trans (hd hc hrel) ih

private lemma sSup_eq_supChainCon (S : Set (LatticeCon L)) : sSup S = supChainCon S := by
  refine le_antisymm (sSup_le fun c hc x y hxy ↦ ?_) fun x y hchain d hd ↦
    (d.r_inf_sup_iff).mp (SupChain.rel_of_upperBounds hchain hd)
  exact SupChain.step inf_le_sup le_rfl hc ((c.r_inf_sup_iff).mpr hxy) (SupChain.refl (x ⊔ y))

/-- Grätzer's characterization of the join of a family of lattice congruences: `(x, y) ∈ sSup S` if
and only if `x ⊓ y` and `x ⊔ y` are connected by a finite ascending chain of steps from `S`. -/
theorem sSup_iff_chain (S : Set (LatticeCon L)) {x y : L} :
    sSup S x y ↔ SupChain S (x ⊓ y) (x ⊔ y) := by
  rw [sSup_eq_supChainCon]; rfl

variable (L) in
/-- The canonical order isomorphism $\mathrm{Con}(L^{\mathrm{op}}) \simeq_o \mathrm{Con}(L)$ between
lattice congruences of the dual lattice $L^{\mathrm{op}}$ and lattice congruences of $L$. -/
def dualOrderIso : LatticeCon Lᵒᵈ ≃o LatticeCon L where
  toFun c :=
    { r := fun x y ↦ c (toDual x) (toDual y)
      iseqv := ⟨fun x ↦ c.refl (toDual x), fun h ↦ c.symm h, fun h₁ h₂ ↦ c.trans h₁ h₂⟩
      inf := fun h₁ h₂ ↦ c.sup h₁ h₂
      sup := fun h₁ h₂ ↦ c.inf h₁ h₂ }
  invFun c :=
    { r := fun x y ↦ c (ofDual x) (ofDual y)
      iseqv := ⟨fun x ↦ c.refl (ofDual x), fun h ↦ c.symm h, fun h₁ h₂ ↦ c.trans h₁ h₂⟩
      inf := fun h₁ h₂ ↦ c.sup h₁ h₂
      sup := fun h₁ h₂ ↦ c.inf h₁ h₂ }
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Relational characterization of `LatticeCon.dualOrderIso`. -/
@[simp, grind =]
lemma dualOrderIso_apply_rel (c : LatticeCon Lᵒᵈ) (x y : L) :
    dualOrderIso L c x y ↔ c (toDual x) (toDual y) := Iff.rfl

/-- Relational characterization of `(LatticeCon.dualOrderIso L).symm`. -/
@[simp, grind =]
lemma dualOrderIso_symm_apply_rel (c : LatticeCon L) (x y : Lᵒᵈ) :
    (dualOrderIso L).symm c x y ↔ c (ofDual x) (ofDual y) := Iff.rfl

/-- The restriction $\theta \cap S^2$ of a lattice congruence `c : LatticeCon L` to a sublattice
`S : Sublattice L`. -/
def restrict (S : Sublattice L) (c : LatticeCon L) : LatticeCon S where
  r x y := c x.1 y.1
  iseqv := ⟨fun x ↦ c.refl x.1, fun h ↦ c.symm h, fun h₁ h₂ ↦ c.trans h₁ h₂⟩
  inf h₁ h₂ := c.inf h₁ h₂
  sup h₁ h₂ := c.sup h₁ h₂

/-- Definitional unfolding of `LatticeCon.restrict` on a sublattice `S`. -/
lemma restrict_def (S : Sublattice L) (c : LatticeCon L) :
    c.restrict S =
      { r := fun x y ↦ c x.1 y.1
        iseqv := ⟨fun x ↦ c.refl x.1, fun h ↦ c.symm h, fun h₁ h₂ ↦ c.trans h₁ h₂⟩
        inf := fun h₁ h₂ ↦ c.inf h₁ h₂
        sup := fun h₁ h₂ ↦ c.sup h₁ h₂ } := rfl

/-- Relational characterization of `LatticeCon.restrict`. -/
@[simp, grind =]
lemma restrict_rel (S : Sublattice L) (c : LatticeCon L) (x y : S) :
    c.restrict S x y ↔ c x.1 y.1 := Iff.rfl

end LatticeCon

end LatticeCongruenceCompleteLattice

section ZeroOneCongruences

open Set Order OrderDual Cardinal

variable {L : Type*} [Lattice L]

namespace LatticeCon

/-- A lattice congruence `c` on a lattice with `⊥` is a $0$-congruence
($\theta \in \mathrm{Con}_0(L)$) if the congruence class of `⊥` is the singleton `{⊥}`. -/
def IsZeroCon [OrderBot L] (c : LatticeCon L) : Prop :=
  ∀ x : L, c ⊥ x → x = ⊥

/-- Definitional characterization of `LatticeCon.IsZeroCon`. -/
@[simp, grind =]
lemma isZeroCon_iff [OrderBot L] {c : LatticeCon L} :
    c.IsZeroCon ↔ ∀ x : L, c ⊥ x → x = ⊥ := Iff.rfl

/-- A lattice congruence `c` on a lattice with `⊤` is a $1$-congruence
($\theta \in \mathrm{Con}_1(L)$) if the congruence class of `⊤` is the singleton `{⊤}`. -/
def IsOneCon [OrderTop L] (c : LatticeCon L) : Prop :=
  ∀ x : L, c ⊤ x → x = ⊤

/-- Definitional characterization of `LatticeCon.IsOneCon`. -/
@[simp, grind =]
lemma isOneCon_iff [OrderTop L] {c : LatticeCon L} :
    c.IsOneCon ↔ ∀ x : L, c ⊤ x → x = ⊤ := Iff.rfl

/-- A lattice congruence `c` on a bounded lattice is a $01$-congruence
($\theta \in \mathrm{Con}_{01}(L)$) if both `⊥` and `⊤` have singleton congruence classes. -/
def IsZeroOneCon [BoundedOrder L] (c : LatticeCon L) : Prop :=
  c.IsZeroCon ∧ c.IsOneCon

/-- Definitional characterization of `LatticeCon.IsZeroOneCon`. -/
@[simp, grind =]
lemma isZeroOneCon_iff [BoundedOrder L] {c : LatticeCon L} :
    c.IsZeroOneCon ↔ c.IsZeroCon ∧ c.IsOneCon := Iff.rfl

/-- The bottom congruence `⊥` is a $0$-congruence. -/
lemma isZeroCon_bot [OrderBot L] : (⊥ : LatticeCon L).IsZeroCon := fun _ h ↦ h.symm

/-- The bottom congruence `⊥` is a $1$-congruence. -/
lemma isOneCon_bot [OrderTop L] : (⊥ : LatticeCon L).IsOneCon := fun _ h ↦ h.symm

/-- The bottom congruence `⊥` is a $01$-congruence. -/
lemma isZeroOneCon_bot [BoundedOrder L] : (⊥ : LatticeCon L).IsZeroOneCon :=
  ⟨isZeroCon_bot, isOneCon_bot⟩

/-- On a nontrivial bounded lattice, `⊤` is not a $0$-congruence. -/
lemma not_isZeroCon_top [BoundedOrder L] [Nontrivial L] : ¬ (⊤ : LatticeCon L).IsZeroCon :=
  fun h ↦ bot_ne_top (h ⊤ trivial).symm

/-- On a nontrivial bounded lattice, `⊤` is not a $1$-congruence. -/
lemma not_isOneCon_top [BoundedOrder L] [Nontrivial L] : ¬ (⊤ : LatticeCon L).IsOneCon :=
  fun h ↦ bot_ne_top (h ⊥ trivial)

/-- Downward closure of `LatticeCon.IsZeroCon` under congruence refinement. -/
lemma IsZeroCon.of_le [OrderBot L] {c₁ c₂ : LatticeCon L} (hle : c₁ ≤ c₂) (hc₂ : c₂.IsZeroCon) :
    c₁.IsZeroCon := fun x hx ↦ hc₂ x (hle hx)

/-- Downward closure of `LatticeCon.IsOneCon` under congruence refinement. -/
lemma IsOneCon.of_le [OrderTop L] {c₁ c₂ : LatticeCon L} (hle : c₁ ≤ c₂) (hc₂ : c₂.IsOneCon) :
    c₁.IsOneCon := fun x hx ↦ hc₂ x (hle hx)

/-- Downward closure of `LatticeCon.IsZeroOneCon` under congruence refinement. -/
lemma IsZeroOneCon.of_le [BoundedOrder L] {c₁ c₂ : LatticeCon L} (hle : c₁ ≤ c₂)
    (hc₂ : c₂.IsZeroOneCon) : c₁.IsZeroOneCon := ⟨hc₂.1.of_le hle, hc₂.2.of_le hle⟩

/-- Meet of a $0$-congruence with any lattice congruence is a $0$-congruence. -/
lemma IsZeroCon.inf [OrderBot L] {c₁ c₂ : LatticeCon L} (hc₁ : c₁.IsZeroCon) :
    (c₁ ⊓ c₂).IsZeroCon := hc₁.of_le inf_le_left

/-- Meet of a $1$-congruence with any lattice congruence is a $1$-congruence. -/
lemma IsOneCon.inf [OrderTop L] {c₁ c₂ : LatticeCon L} (hc₁ : c₁.IsOneCon) :
    (c₁ ⊓ c₂).IsOneCon := hc₁.of_le inf_le_left

/-- Meet of a $01$-congruence with any lattice congruence is a $01$-congruence. -/
lemma IsZeroOneCon.inf [BoundedOrder L] {c₁ c₂ : LatticeCon L} (hc₁ : c₁.IsZeroOneCon) :
    (c₁ ⊓ c₂).IsZeroOneCon := hc₁.of_le inf_le_left

/-- Any nonempty infimum (intersection) of $0$-congruences in `LatticeCon L` is a
$0$-congruence. -/
theorem IsZeroCon.sInf [OrderBot L] {S : Set (LatticeCon L)} (hne : S.Nonempty)
    (hS : ∀ θ ∈ S, θ.IsZeroCon) : (sInf S).IsZeroCon := by
  obtain ⟨θ₀, hθ₀⟩ := hne
  exact (hS θ₀ hθ₀).of_le (sInf_le hθ₀)

/-- Any nonempty infimum (intersection) of $1$-congruences in `LatticeCon L` is a
$1$-congruence. -/
theorem IsOneCon.sInf [OrderTop L] {S : Set (LatticeCon L)} (hne : S.Nonempty)
    (hS : ∀ θ ∈ S, θ.IsOneCon) : (sInf S).IsOneCon := by
  obtain ⟨θ₀, hθ₀⟩ := hne
  exact (hS θ₀ hθ₀).of_le (sInf_le hθ₀)

/-- Any nonempty infimum (intersection) of $01$-congruences in `LatticeCon L` is a
$01$-congruence. -/
theorem IsZeroOneCon.sInf [BoundedOrder L] {S : Set (LatticeCon L)} (hne : S.Nonempty)
    (hS : ∀ θ ∈ S, θ.IsZeroOneCon) : (sInf S).IsZeroOneCon :=
  ⟨IsZeroCon.sInf hne fun θ hθ ↦ (hS θ hθ).1, IsOneCon.sInf hne fun θ hθ ↦ (hS θ hθ).2⟩

private lemma SupChain.eq_bot_of_isZeroCon [OrderBot L] {S : Set (LatticeCon L)}
    (hS : ∀ c ∈ S, c.IsZeroCon) {a b : L} (hchain : SupChain S a b) (ha : a = ⊥) : b = ⊥ := by
  induction hchain with
  | refl => exact ha
  | step _ _ hc hrel _ ih => subst ha; exact ih (hS _ hc _ hrel)

/-- Any supremum of $0$-congruences in `LatticeCon L` is a $0$-congruence. -/
theorem IsZeroCon.sSup [OrderBot L] {S : Set (LatticeCon L)} (hS : ∀ c ∈ S, c.IsZeroCon) :
    (sSup S).IsZeroCon := by
  intro x hx
  rw [sSup_iff_chain, bot_inf_eq, bot_sup_eq] at hx
  exact hx.eq_bot_of_isZeroCon hS rfl

private lemma SupChain.eq_top_of_isOneCon [OrderTop L] {S : Set (LatticeCon L)}
    (hS : ∀ c ∈ S, c.IsOneCon) {a b : L} (hchain : SupChain S a b) (hb : b = ⊤) : a = ⊤ := by
  induction hchain with
  | refl => exact hb
  | @step x y z c _ _ hc hrel _ ih => exact hS c hc x (ih hb ▸ c.symm hrel)

/-- Any supremum of $1$-congruences in `LatticeCon L` is a $1$-congruence. -/
theorem IsOneCon.sSup [OrderTop L] {S : Set (LatticeCon L)} (hS : ∀ c ∈ S, c.IsOneCon) :
    (sSup S).IsOneCon := by
  intro x hx
  rw [sSup_iff_chain, top_inf_eq, top_sup_eq] at hx
  exact hx.eq_top_of_isOneCon hS rfl

/-- Any supremum of $01$-congruences in `LatticeCon L` is a $01$-congruence. -/
theorem IsZeroOneCon.sSup [BoundedOrder L] {S : Set (LatticeCon L)}
    (hS : ∀ c ∈ S, c.IsZeroOneCon) : (sSup S).IsZeroOneCon :=
  ⟨IsZeroCon.sSup fun c hc ↦ (hS c hc).1, IsOneCon.sSup fun c hc ↦ (hS c hc).2⟩

/-- Binary join of two $0$-congruences is a $0$-congruence. -/
lemma IsZeroCon.sup [OrderBot L] {c₁ c₂ : LatticeCon L} (hc₁ : c₁.IsZeroCon)
    (hc₂ : c₂.IsZeroCon) : (c₁ ⊔ c₂).IsZeroCon := by
  rw [← sSup_pair]; exact IsZeroCon.sSup (by rintro c (rfl | rfl) <;> assumption)

/-- Binary join of two $1$-congruences is a $1$-congruence. -/
lemma IsOneCon.sup [OrderTop L] {c₁ c₂ : LatticeCon L} (hc₁ : c₁.IsOneCon)
    (hc₂ : c₂.IsOneCon) : (c₁ ⊔ c₂).IsOneCon := by
  rw [← sSup_pair]; exact IsOneCon.sSup (by rintro c (rfl | rfl) <;> assumption)

/-- Binary join of two $01$-congruences is a $01$-congruence. -/
lemma IsZeroOneCon.sup [BoundedOrder L] {c₁ c₂ : LatticeCon L} (hc₁ : c₁.IsZeroOneCon)
    (hc₂ : c₂.IsZeroOneCon) : (c₁ ⊔ c₂).IsZeroOneCon :=
  ⟨hc₁.1.sup hc₂.1, hc₁.2.sup hc₂.2⟩

/-- Supremum of a set of $0$-congruences in `{c : LatticeCon L // c.IsZeroCon}`. -/
instance instSupSetSubtypeIsZeroCon [OrderBot L] :
    SupSet {c : LatticeCon L // c.IsZeroCon} where
  sSup S := ⟨sSup (Subtype.val '' S), IsZeroCon.sSup (by rintro _ ⟨c, _, rfl⟩; exact c.2)⟩

/-- The complete lattice structure on `{c : LatticeCon L // c.IsZeroCon}` ($\mathrm{Con}_0(L)$). -/
instance instCompleteLatticeSubtypeIsZeroCon [OrderBot L] :
    CompleteLattice {c : LatticeCon L // c.IsZeroCon} :=
  completeLatticeOfSup {c : LatticeCon L // c.IsZeroCon} fun S ↦
    ⟨fun c hc ↦ le_sSup (α := LatticeCon L) ⟨c, hc, rfl⟩,
      fun _ hc ↦ sSup_le (α := LatticeCon L) (by rintro _ ⟨d, hd, rfl⟩; exact hc hd)⟩

/-- Supremum of a set of $1$-congruences in `{c : LatticeCon L // c.IsOneCon}`. -/
instance instSupSetSubtypeIsOneCon [OrderTop L] :
    SupSet {c : LatticeCon L // c.IsOneCon} where
  sSup S := ⟨sSup (Subtype.val '' S), IsOneCon.sSup (by rintro _ ⟨c, _, rfl⟩; exact c.2)⟩

/-- The complete lattice structure on `{c : LatticeCon L // c.IsOneCon}` ($\mathrm{Con}_1(L)$). -/
instance instCompleteLatticeSubtypeIsOneCon [OrderTop L] :
    CompleteLattice {c : LatticeCon L // c.IsOneCon} :=
  completeLatticeOfSup {c : LatticeCon L // c.IsOneCon} fun S ↦
    ⟨fun c hc ↦ le_sSup (α := LatticeCon L) ⟨c, hc, rfl⟩,
      fun _ hc ↦ sSup_le (α := LatticeCon L) (by rintro _ ⟨d, hd, rfl⟩; exact hc hd)⟩

/-- Supremum of a set of $01$-congruences in `{c : LatticeCon L // c.IsZeroOneCon}`. -/
instance instSupSetSubtypeIsZeroOneCon [BoundedOrder L] :
    SupSet {c : LatticeCon L // c.IsZeroOneCon} where
  sSup S := ⟨sSup (Subtype.val '' S), IsZeroOneCon.sSup (by rintro _ ⟨c, _, rfl⟩; exact c.2)⟩

/-- The complete lattice structure on `{c : LatticeCon L // c.IsZeroOneCon}`
($\mathrm{Con}_{01}(L)$). -/
instance instCompleteLatticeSubtypeIsZeroOneCon [BoundedOrder L] :
    CompleteLattice {c : LatticeCon L // c.IsZeroOneCon} :=
  completeLatticeOfSup {c : LatticeCon L // c.IsZeroOneCon} fun S ↦
    ⟨fun c hc ↦ le_sSup (α := LatticeCon L) ⟨c, hc, rfl⟩,
      fun _ hc ↦ sSup_le (α := LatticeCon L) (by rintro _ ⟨d, hd, rfl⟩; exact hc hd)⟩

/-- On a nontrivial lattice, the bottom and top congruences are distinct. -/
lemma bot_ne_top [Nontrivial L] : (⊥ : LatticeCon L) ≠ ⊤ := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne L
  exact fun h ↦ hxy ((bot_apply x y).mp (by rw [h]; trivial))

/-- A nontrivial lattice `L` has at least two distinct lattice congruences (`⊥` and `⊤`). -/
instance instNontrivial [Nontrivial L] : Nontrivial (LatticeCon L) :=
  ⟨⟨⊥, ⊤, bot_ne_top⟩⟩

/-- Non-vacuity witness: `LatticeCon.IsZeroCon` holds for `⊥` on `Bool`. -/
theorem exists_nontrivial_isZeroCon :
    ∃ (L : Type) (_ : Lattice L) (_ : OrderBot L) (_ : Nontrivial L) (c : LatticeCon L),
      c.IsZeroCon :=
  ⟨Bool, inferInstance, inferInstance, inferInstance, ⊥, isZeroCon_bot⟩

/-- Non-tautology witness: `LatticeCon.IsZeroCon` does not hold for `⊤` on `Bool`. -/
theorem exists_nontrivial_not_isZeroCon :
    ∃ (L : Type) (_ : Lattice L) (_ : OrderBot L) (_ : Nontrivial L) (c : LatticeCon L),
      ¬ c.IsZeroCon :=
  ⟨Bool, inferInstance, inferInstance, inferInstance, ⊤, not_isZeroCon_top⟩

/-- Non-vacuity witness: `LatticeCon.IsOneCon` holds for `⊥` on `Bool`. -/
theorem exists_nontrivial_isOneCon :
    ∃ (L : Type) (_ : Lattice L) (_ : OrderTop L) (_ : Nontrivial L) (c : LatticeCon L),
      c.IsOneCon :=
  ⟨Bool, inferInstance, inferInstance, inferInstance, ⊥, isOneCon_bot⟩

/-- Non-tautology witness: `LatticeCon.IsOneCon` does not hold for `⊤` on `Bool`. -/
theorem exists_nontrivial_not_isOneCon :
    ∃ (L : Type) (_ : Lattice L) (_ : OrderTop L) (_ : Nontrivial L) (c : LatticeCon L),
      ¬ c.IsOneCon :=
  ⟨Bool, inferInstance, inferInstance, inferInstance, ⊤, not_isOneCon_top⟩

/-- Non-vacuity witness: `LatticeCon.IsZeroOneCon` holds for `⊥` on `Bool`. -/
theorem exists_nontrivial_isZeroOneCon :
    ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (_ : Nontrivial L) (c : LatticeCon L),
      c.IsZeroOneCon :=
  ⟨Bool, inferInstance, inferInstance, inferInstance, ⊥, isZeroOneCon_bot⟩

/-- Non-tautology witness: `LatticeCon.IsZeroOneCon` does not hold for `⊤` on `Bool`. -/
theorem exists_nontrivial_not_isZeroOneCon :
    ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (_ : Nontrivial L) (c : LatticeCon L),
      ¬ c.IsZeroOneCon :=
  ⟨Bool, inferInstance, inferInstance, inferInstance, ⊤, fun h ↦ not_isZeroCon_top h.1⟩

end LatticeCon

variable (L) in
/-- A lattice `L` with `⊥` is $0$-regular if every lattice congruence on `L` is uniquely
determined by its congruence class of `⊥`: `[⊥]c₁ = [⊥]c₂ → c₁ = c₂`. -/
def IsZeroRegular [OrderBot L] : Prop :=
  ∀ c₁ c₂ : LatticeCon L, (∀ x : L, c₁ ⊥ x ↔ c₂ ⊥ x) → c₁ = c₂

/-- Definitional characterization of `IsZeroRegular`. -/
@[simp, grind =]
lemma isZeroRegular_iff [OrderBot L] :
    IsZeroRegular L ↔
      ∀ c₁ c₂ : LatticeCon L, (∀ x : L, c₁ ⊥ x ↔ c₂ ⊥ x) → c₁ = c₂ := Iff.rfl

/-- A lattice `L` with `⊥` is $0$-regular if and only if any two comparable congruences with the
same `⊥`-class are equal. -/
lemma isZeroRegular_iff_of_le [OrderBot L] :
    IsZeroRegular L ↔
      ∀ c₁ c₂ : LatticeCon L, c₁ ≤ c₂ → (∀ x : L, c₂ ⊥ x → c₁ ⊥ x) → c₁ = c₂ := by
  refine ⟨fun h c₁ c₂ hle h0 ↦ h c₁ c₂ fun x ↦ ⟨fun hx ↦ hle hx, h0 x⟩, fun h c₁ c₂ h0 ↦ ?_⟩
  have h₁ : c₁ ⊓ c₂ = c₁ := h (c₁ ⊓ c₂) c₁ inf_le_left fun x hx ↦ ⟨hx, (h0 x).mp hx⟩
  have h₂ : c₁ ⊓ c₂ = c₂ := h (c₁ ⊓ c₂) c₂ inf_le_right fun x hx ↦ ⟨(h0 x).mpr hx, hx⟩
  exact h₁.symm.trans h₂

/-- Every $0$-congruence on a $0$-regular lattice is `⊥` ($\mathrm{Con}_0(L) = \{\Delta_L\}$). -/
lemma IsZeroRegular.eq_bot_of_isZeroCon [OrderBot L] (h : IsZeroRegular L)
    {c : LatticeCon L} (hc : c.IsZeroCon) : c = ⊥ :=
  h c ⊥ fun x ↦ ⟨fun hcx ↦ (hc x hcx).symm, fun hbx ↦ hbx ▸ c.refl ⊥⟩

variable (L) in
/-- A lattice `L` is simple if its only lattice congruences are `⊥` ($\Delta_L$) and `⊤`
($\nabla_L$). -/
def IsSimpleLattice : Prop := ∀ c : LatticeCon L, c = ⊥ ∨ c = ⊤

/-- Definitional characterization of `IsSimpleLattice`. -/
@[simp, grind =]
lemma isSimpleLattice_iff :
    IsSimpleLattice L ↔ ∀ c : LatticeCon L, c = ⊥ ∨ c = ⊤ := Iff.rfl

/-- On a nontrivial lattice `L`, the congruence lattice `LatticeCon L` is a simple bounded order if
and only if `L` is a simple lattice (`IsSimpleLattice L`). -/
@[simp, grind =]
theorem LatticeCon.isSimpleOrder_iff [Nontrivial L] :
    IsSimpleOrder (LatticeCon L) ↔ IsSimpleLattice L :=
  ⟨fun h ↦ h.eq_bot_or_eq_top, fun h ↦ ⟨h⟩⟩

/-- Every simple lattice with `⊥` is $0$-regular. -/
lemma IsSimpleLattice.isZeroRegular [OrderBot L] (h : IsSimpleLattice L) :
    IsZeroRegular L := by
  intro c₁ c₂ h0
  by_cases hnt : Nontrivial L
  · obtain ⟨x, hx⟩ := exists_ne (⊥ : L)
    rcases h c₁ with rfl | rfl <;> rcases h c₂ with rfl | rfl
    · rfl
    · exact absurd ((h0 x).mpr trivial).symm hx
    · exact absurd ((h0 x).mp trivial).symm hx
    · rfl
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact LatticeCon.ext fun x y ↦ by
      rw [Subsingleton.elim x y]; exact ⟨fun _ ↦ c₂.refl y, fun _ ↦ c₁.refl y⟩

variable (L) in
/-- For any lattice `L`, `#(LatticeCon L) ≤ #(Setoid L)`. -/
theorem Cardinal.mk_latticeCon_le_setoid :
    #(LatticeCon L) ≤ #(Setoid L) :=
  Cardinal.mk_le_of_injective LatticeCon.toSetoid_injective

variable (L) in
/-- For any lattice `L`, `#(LatticeCon L) ≤ 2 ^ (#L * #L)`. -/
theorem Cardinal.mk_latticeCon_le_two_power_mul :
    #(LatticeCon L) ≤ 2 ^ (#L * #L) :=
  (Cardinal.mk_latticeCon_le_setoid L).trans (Cardinal.mk_setoid_le_two_power_mul L)

variable (L) in
/-- For any infinite lattice `L`, `#(LatticeCon L) ≤ 2 ^ #L`. -/
theorem Cardinal.mk_latticeCon_le_two_power [Infinite L] :
    #(LatticeCon L) ≤ 2 ^ #L :=
  (Cardinal.mk_latticeCon_le_setoid L).trans (Cardinal.mk_setoid_le_two_power L)

/-- Non-vacuity witness: `Bool` is a simple lattice. -/
theorem isSimpleLattice_bool : IsSimpleLattice Bool := by
  intro c; classical
  by_cases h : c false true
  · right; ext (_ | _) (_ | _) <;> simp only [LatticeCon.top_apply, iff_true]
    exacts [c.refl false, h, c.symm h, c.refl true]
  · left; ext (_ | _) (_ | _) <;>
      simp only [LatticeCon.bot_apply, Bool.false_eq_true, Bool.true_eq_false, iff_true, iff_false]
    exacts [c.refl false, h, fun h' ↦ h (c.symm h'), c.refl true]

/-- Non-vacuity witness: `Bool` is $0$-regular. -/
theorem isZeroRegular_bool : IsZeroRegular Bool := isSimpleLattice_bool.isZeroRegular

private def withBotBoolUpperCon : LatticeCon (WithBot Bool) where
  r x y := x = ⊥ ↔ y = ⊥
  iseqv := ⟨fun _ ↦ Iff.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
  inf := by intro w x y z h₁ h₂; cases w <;> cases x <;> cases y <;> cases z <;> simp_all
  sup := by intro w x y z h₁ h₂; cases w <;> cases x <;> cases y <;> cases z <;> simp_all

@[simp, grind =]
private lemma withBotBoolUpperCon_rel (x y : WithBot Bool) :
    withBotBoolUpperCon x y ↔ (x = ⊥ ↔ y = ⊥) := Iff.rfl

/-- Non-tautology witness: on `WithBot Bool` (the $3$-element chain), `IsSimpleLattice` does not
hold. -/
theorem exists_nontrivial_not_isSimpleLattice :
    ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (_ : Nontrivial L),
      ¬ IsSimpleLattice L := by
  refine ⟨WithBot Bool, inferInstance, inferInstance, inferInstance, fun h ↦ ?_⟩
  rcases h withBotBoolUpperCon with hc | hc
  · have hrel : withBotBoolUpperCon (↑false) (↑true) := by simp
    rw [hc] at hrel; exact Bool.false_ne_true (WithBot.coe_inj.mp hrel)
  · have hrel : withBotBoolUpperCon ⊥ (↑false) := by rw [hc]; trivial
    exact WithBot.coe_ne_bot (hrel.mp rfl)

/-- Non-tautology witness: on `WithBot Bool` (the $3$-element chain), `IsZeroRegular` does not
hold. -/
theorem exists_nontrivial_not_isZeroRegular :
    ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (_ : Nontrivial L),
      ¬ IsZeroRegular L := by
  refine ⟨WithBot Bool, inferInstance, inferInstance, inferInstance, fun h ↦ ?_⟩
  have hcbot := h.eq_bot_of_isZeroCon (c := withBotBoolUpperCon) (fun x hx ↦ hx.mp rfl)
  have hrel : withBotBoolUpperCon (↑false) (↑true) := by simp
  rw [hcbot] at hrel; exact Bool.false_ne_true (WithBot.coe_inj.mp hrel)

private def evenNatSet : Set ℕ := Set.range (2 * ·)

private lemma evenNatSet_infinite : evenNatSet.Infinite :=
  Set.infinite_range_of_injective fun _ _ h ↦ by omega

private lemma compl_evenNatSet_infinite : (Set.univ \ evenNatSet).Infinite := by
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n + 1) := fun _ _ h ↦ by dsimp only at h; omega
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨Set.mem_univ _, fun ⟨m, hm⟩ ↦ by dsimp only at hm; omega⟩

private def finEvenUnivSublattice : Sublattice (Set ℕ) where
  carrier := {A : Set ℕ | A.Finite ∨ (evenNatSet ⊆ A ∧ (A \ evenNatSet).Finite) ∨ A = Set.univ}
  supClosed' := by
    rintro A (hA | ⟨hAe, hAf⟩ | rfl) B (hB | ⟨hBe, hBf⟩ | rfl)
    · exact Or.inl (hA.union hB)
    · exact Or.inr (Or.inl ⟨hBe.trans Set.subset_union_right, by
        rw [Set.union_sdiff_distrib]; exact hA.sdiff.union hBf⟩)
    · exact Or.inr (Or.inr (Set.union_univ A))
    · exact Or.inr (Or.inl ⟨hAe.trans Set.subset_union_left, by
        rw [Set.union_sdiff_distrib]; exact hAf.union hB.sdiff⟩)
    · exact Or.inr (Or.inl ⟨hAe.trans Set.subset_union_left, by
        rw [Set.union_sdiff_distrib]; exact hAf.union hBf⟩)
    · exact Or.inr (Or.inr (Set.union_univ A))
    · exact Or.inr (Or.inr (Set.univ_union B))
    · exact Or.inr (Or.inr (Set.univ_union B))
    · exact Or.inr (Or.inr (Set.univ_union Set.univ))
  infClosed' := by
    rintro A (hA | ⟨hAe, hAf⟩ | rfl) B (hB | ⟨hBe, hBf⟩ | rfl)
    · exact Or.inl (hA.subset Set.inter_subset_left)
    · exact Or.inl (hA.subset Set.inter_subset_left)
    · exact Or.inl (hA.subset Set.inter_subset_left)
    · exact Or.inl (hB.subset Set.inter_subset_right)
    · exact Or.inr (Or.inl ⟨Set.subset_inter hAe hBe,
        hAf.subset (Set.sdiff_subset_sdiff_left Set.inter_subset_left)⟩)
    · simpa [Set.inter_univ] using Or.inr (Or.inl ⟨hAe, hAf⟩)
    · simpa [Set.univ_inter] using Or.inl hB
    · simpa [Set.univ_inter] using Or.inr (Or.inl ⟨hBe, hBf⟩)
    · exact Or.inr (Or.inr (Set.univ_inter Set.univ))

private instance : BoundedOrder finEvenUnivSublattice where
  bot := ⟨∅, Or.inl Set.finite_empty⟩
  bot_le _ := Set.empty_subset _
  top := ⟨Set.univ, Or.inr (Or.inr rfl)⟩
  le_top _ := Set.subset_univ _

private instance : Nontrivial finEvenUnivSublattice :=
  ⟨⟨⊥, ⊤, fun h ↦ by
    have : (∅ : Set ℕ) = Set.univ := congrArg Subtype.val h
    exact Set.empty_ne_univ this⟩⟩

private lemma finEvenUniv_inter_finite_iff (a b : finEvenUnivSublattice) :
    (a ⊓ b).1.Finite ↔ a.1.Finite ∨ b.1.Finite := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun ha ↦ ha.subset Set.inter_subset_left)
    (fun hb ↦ hb.subset Set.inter_subset_right)⟩
  by_contra! hab
  rcases a.2 with ha | ⟨hae, _⟩ | ha
  · exact hab.1 ha
  · rcases b.2 with hb | ⟨hbe, _⟩ | hb
    · exact hab.2 hb
    · exact evenNatSet_infinite (h.subset (Set.subset_inter hae hbe))
    · exact evenNatSet_infinite (h.subset (Set.subset_inter hae (hb ▸ Set.subset_univ _)))
  · rcases b.2 with hb | ⟨hbe, _⟩ | hb
    · exact hab.2 hb
    · exact evenNatSet_infinite (h.subset (Set.subset_inter (ha ▸ Set.subset_univ _) hbe))
    · exact evenNatSet_infinite (h.subset (Set.subset_inter (ha ▸ Set.subset_univ _)
        (hb ▸ Set.subset_univ _)))

private lemma finEvenUniv_union_eq_univ_iff (a b : finEvenUnivSublattice) :
    (a ⊔ b).1 = Set.univ ↔ a.1 = Set.univ ∨ b.1 = Set.univ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim
    (fun ha ↦ by change a.1 ∪ b.1 = Set.univ; rw [ha, Set.univ_union])
    (fun hb ↦ by change a.1 ∪ b.1 = Set.univ; rw [hb, Set.union_univ])⟩
  by_contra! hab
  have ha : (a.1 \ evenNatSet).Finite := by
    rcases a.2 with h1 | ⟨_, h2⟩ | h3
    · exact h1.sdiff
    · exact h2
    · exact absurd h3 hab.1
  have hb : (b.1 \ evenNatSet).Finite := by
    rcases b.2 with h1 | ⟨_, h2⟩ | h3
    · exact h1.sdiff
    · exact h2
    · exact absurd h3 hab.2
  have hunion : ((a ⊔ b).1 \ evenNatSet).Finite := by
    change ((a.1 ∪ b.1) \ evenNatSet).Finite
    rw [Set.union_sdiff_distrib]
    exact ha.union hb
  exact compl_evenNatSet_infinite (h ▸ hunion)

private def finEvenUnivFinCon : LatticeCon finEvenUnivSublattice where
  r a b := a.1.Finite ↔ b.1.Finite
  iseqv := ⟨fun _ ↦ Iff.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
  inf {w x y z} h₁ h₂ := by
    rw [finEvenUniv_inter_finite_iff, finEvenUniv_inter_finite_iff, h₁, h₂]
  sup {w x y z} h₁ h₂ := by
    change (w.1 ∪ y.1).Finite ↔ (x.1 ∪ z.1).Finite
    rw [Set.finite_union, Set.finite_union, h₁, h₂]

private def finEvenUnivTopCon : LatticeCon finEvenUnivSublattice where
  r a b := a.1 = Set.univ ↔ b.1 = Set.univ
  iseqv := ⟨fun _ ↦ Iff.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
  inf {w x y z} h₁ h₂ := by
    change w.1 ⊓ y.1 = ⊤ ↔ x.1 ⊓ z.1 = ⊤
    rw [inf_eq_top_iff, inf_eq_top_iff]
    exact and_congr h₁ h₂
  sup {w x y z} h₁ h₂ := by
    rw [finEvenUniv_union_eq_univ_iff, finEvenUniv_union_eq_univ_iff, h₁, h₂]

/-- Separation witness: having only trivial $0$-congruences ($\mathrm{Con}_0(L) = \{\Delta_L\}$)
does not imply $0$-regularity for a single bounded lattice. The bounded distributive sublattice
$\mathrm{Fin}(\mathbb{N}) \cup \{2\mathbb{N} \cup F : F \in \mathrm{Fin}(\mathbb{N})\} \cup
\{\mathbb{N}\} \subseteq \mathcal{P}(\mathbb{N})$ has $\mathrm{Con}_0(L) = \{\Delta_L\}$ yet
admits two distinct congruences sharing the $\bot$-class $\mathrm{Fin}(\mathbb{N})$. -/
theorem exists_trivial_isZeroCon_not_isZeroRegular :
    ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (_ : Nontrivial L),
      (∀ c : LatticeCon L, c.IsZeroCon → c = ⊥) ∧ ¬ IsZeroRegular L := by
  refine ⟨finEvenUnivSublattice, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · intro c hc
    refine LatticeCon.ext fun a b ↦ ⟨fun hab ↦ ?_, fun hab ↦ hab ▸ c.refl a⟩
    apply Subtype.ext
    ext n
    let s : finEvenUnivSublattice := ⟨{n}, Or.inl (Set.finite_singleton n)⟩
    have hcs : c (a ⊓ s) (b ⊓ s) := c.inf hab (c.refl s)
    constructor
    · intro hna
      by_contra hnb
      have hb0 : b ⊓ s = ⊥ := Subtype.ext <| by
        change b.1 ∩ {n} = ∅
        ext k; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false, not_and]
        rintro hkb rfl; exact hnb hkb
      have ha0 : a ⊓ s = ⊥ := hc (a ⊓ s) (hb0 ▸ c.symm hcs)
      have hmem : n ∈ (a ⊓ s).1 := ⟨hna, Set.mem_singleton n⟩
      rw [ha0] at hmem
      exact hmem
    · intro hnb
      by_contra hna
      have ha0 : a ⊓ s = ⊥ := Subtype.ext <| by
        change a.1 ∩ {n} = ∅
        ext k; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false, not_and]
        rintro hka rfl; exact hna hka
      have hb0 : b ⊓ s = ⊥ := hc (b ⊓ s) (ha0 ▸ hcs)
      have hmem : n ∈ (b ⊓ s).1 := ⟨hnb, Set.mem_singleton n⟩
      rw [hb0] at hmem
      exact hmem
  · intro hreg
    let c₁ : LatticeCon finEvenUnivSublattice := finEvenUnivFinCon ⊓ finEvenUnivTopCon
    let c₂ : LatticeCon finEvenUnivSublattice := finEvenUnivFinCon
    have h0 : ∀ x : finEvenUnivSublattice, c₁ ⊥ x ↔ c₂ ⊥ x := fun x ↦ by
      refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
      change ((∅ : Set ℕ) = Set.univ ↔ x.1 = Set.univ)
      have hxf : x.1.Finite := h.mp Set.finite_empty
      exact ⟨fun he ↦ absurd he Set.empty_ne_univ,
        fun hx ↦ absurd (hx ▸ hxf) Set.infinite_univ⟩
    have heq : c₁ = c₂ := hreg c₁ c₂ h0
    let e : finEvenUnivSublattice :=
      ⟨evenNatSet, Or.inr (Or.inl ⟨Subset.rfl, by simp⟩)⟩
    have h2 : c₂ e ⊤ := by
      change evenNatSet.Finite ↔ (Set.univ : Set ℕ).Finite
      exact ⟨fun h ↦ absurd h evenNatSet_infinite, fun h ↦ absurd h Set.infinite_univ⟩
    rw [← heq] at h2
    have htop : evenNatSet = Set.univ := h2.2.mpr rfl
    exact compl_evenNatSet_infinite (by rw [htop, Set.sdiff_self]; exact Set.finite_empty)

end ZeroOneCongruences

section SimpleLatticeCardinal

open Cardinal

/- The universe parameter `u` is named explicitly to lift `Bool` and `Bool ⊕ Unit` into `Type u`
via `ULift.{u}` when comparing `#(LatticeCon L)` with `2`. -/
universe u

variable (L : Type u) [Lattice L]

/-- A lattice `L` is simple if and only if `#(LatticeCon L) ≤ 2`. -/
theorem isSimpleLattice_iff_card_le_two :
    IsSimpleLattice L ↔ #(LatticeCon L) ≤ 2 := by
  constructor
  · intro h
    have hsurj : Function.Surjective
        (fun b : ULift.{u} Bool ↦ if b.down then (⊤ : LatticeCon L) else ⊥) := fun c ↦
      (h c).elim (fun hbot ↦ ⟨⟨false⟩, hbot.symm⟩) (fun htop ↦ ⟨⟨true⟩, htop.symm⟩)
    exact (Cardinal.mk_le_of_surjective hsurj).trans_eq (by simp)
  · intro h c
    by_contra! hc
    have hbt : (⊥ : LatticeCon L) ≠ ⊤ := fun hbt ↦
      hc.1 (LatticeCon.ext fun x y ↦ ⟨fun _ ↦ hbt ▸ trivial, fun hxy ↦ hxy ▸ c.refl x⟩)
    let f : ULift.{u} (Bool ⊕ Unit) → LatticeCon L := fun x ↦
      match x.down with | Sum.inl false => ⊥ | Sum.inl true => ⊤ | Sum.inr () => c
    have hinj : Function.Injective f := by
      rintro ⟨(⟨⟩ | ⟨⟩) | ⟨⟩⟩ ⟨(⟨⟩ | ⟨⟩) | ⟨⟩⟩ hab <;>
        simp_all [f, hbt.symm, hc.1, hc.1.symm, hc.2, hc.2.symm]
    have hle : ((2 + 1 : ℕ) : Cardinal.{u}) ≤ #(LatticeCon L) :=
      (by simp : ((2 + 1 : ℕ) : Cardinal.{u}) = #(ULift.{u} (Bool ⊕ Unit))).trans_le
        (Cardinal.mk_le_of_injective hinj)
    exact absurd (Nat.cast_le.mp (hle.trans h)) (by decide)

/-- A nontrivial lattice `L` is simple if and only if `#(LatticeCon L) = 2`. -/
theorem isSimpleLattice_iff_card_eq_two [Nontrivial L] :
    IsSimpleLattice L ↔ #(LatticeCon L) = 2 := by
  rw [isSimpleLattice_iff_card_le_two]
  refine ⟨fun hle ↦ le_antisymm hle ?_, le_of_eq⟩
  have hinj : Function.Injective
      (fun b : ULift.{u} Bool ↦ if b.down then (⊤ : LatticeCon L) else ⊥) := by
    rintro ⟨b₁⟩ ⟨b₂⟩ h
    cases b₁ <;> cases b₂ <;> simp_all [LatticeCon.bot_ne_top.symm]
  exact (by simp : (2 : Cardinal.{u}) = #(ULift.{u} Bool)).trans_le
    (Cardinal.mk_le_of_injective hinj)

end SimpleLatticeCardinal
